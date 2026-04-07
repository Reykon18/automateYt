// ==UserScript==
// @name         Sora Prompt Bridge
// @namespace    local.prompt.manager
// @version      1.15.15
// @description  Receives prompts from prompt-manager.html and inserts them into the Sora prompt field.
// @match        https://sora.com/*
// @match        https://sora.chatgpt.com/*
// @run-at       document-idle
// @grant        unsafeWindow
// ==/UserScript==

(function () {
  "use strict";

  const MESSAGE_TYPE = "prompt-manager.fill";
  const STATUS_REQUEST_TYPE = "prompt-manager.status_request";
  const EVENT_TYPE = "prompt-manager.event";
  const BRIDGE_NAME = "prompt-manager";
  const MANAGER_WINDOW_NAME = "promptManagerSora";
  const GENERATION_STATUS_INTERVAL_MS = 3000;
  const RETRY_DELAYS_MS = [300, 800, 1500, 2500, 4000, 6000];
  const SUBMIT_RETRY_DELAYS_MS = [250, 500, 900, 1400, 2200, 3200, 4500, 6500];
  const SUBMIT_BUTTON_DELAY_MS = 250;
  const SUBMIT_CONFIRM_DELAY_MS = 700;
  const SUBMIT_ACCEPT_TIMEOUT_MS = 10000;
  const SUBMIT_POLL_INTERVAL_MS = 150;
  const SUBMIT_READY_STABLE_MS = 500;
  const SUBMIT_HANDOFF_TIMEOUT_MS = 3000;
  const SUBMIT_HANDOFF_POLL_INTERVAL_MS = 120;
  const SUBMIT_SUCCESS_PATTERNS = [
    "added to queue",
    "added to queque",
    "queued",
    "in queue",
    "added to drafts"
  ];
  const DRAFT_POST_PATTERNS = [
    "post video",
    "post"
  ];
  const DRAFT_POST_CONFIRM_PATTERNS = [
    "post",
    "publish",
    "post video"
  ];
  const DRAFT_POST_BLOCK_PATTERNS = [
    "delete",
    "remove",
    "trash"
  ];
  const DOWNLOAD_MENU_PATTERNS = [
    "download video",
    "download"
  ];
  const DOWNLOAD_RATE_LIMIT_PATTERNS = [
    "too many requests",
    "rate limit",
    "rate limited",
    "too many download requests",
    "please try again later",
    "try again later",
    "slow down"
  ];
  const DOWNLOAD_RATE_LIMIT_BACKOFF_MS = [5000, 10000, 20000, 30000, 45000, 60000];
  const DOWNLOAD_CONFIRM_WAIT_MS = 2200;
  const DOWNLOAD_OBSERVER_BRIDGE_NAME = "sora-download-observer";
  const DOWNLOAD_OBSERVER_REQUEST_TYPE = "sora-download-observer.request";
  const DOWNLOAD_OBSERVER_EVENT_TYPE = "sora-download-observer.event";
  const DOWNLOAD_OBSERVER_ARM_TIMEOUT_MS = 1200;
  const DOWNLOAD_OBSERVER_START_TIMEOUT_MS = 15000;
  const DOWNLOAD_SUCCESS_DELAY_MS = 900;
  const DOWNLOAD_BATCH_PAUSE_EVERY = 6;
  const DOWNLOAD_RESUME_STORAGE_KEY = "sora-prompt-bridge-download-resume-v1";
  const MANAGER_BINDING_STORAGE_KEY = "sora-prompt-bridge-manager-binding-v1";
  const PROMPT_FLOW_STORAGE_KEY = "sora-prompt-bridge-prompt-flow-v1";
  const PROMPT_FLOW_MAX_AGE_MS = 15 * 60 * 1000;
  const DELETE_MENU_PATTERNS = [
    "delete video",
    "delete draft",
    "delete post",
    "delete"
  ];
  const DELETE_CONFIRM_PATTERNS = [
    "delete",
    "remove",
    "confirm"
  ];
  const OUT_OF_GENS_PATTERNS = [
    "you're out of video gens",
    "wait until free access resets",
    "earn more video gens",
    "invite a friend to earn more video gens"
  ];
  const GENERATION_LIMIT_PATTERNS = [
    "you can only have 3 generations at one time",
    "you can have only 3 generations one time",
    "3 generations at one time",
    "3 generations at a time",
    "maximum of 3 generations",
    "only 3 jobs can run at a time",
    "3 jobs can run at a time",
    "only 3 jobs running at a time",
    "3 jobs running at a time",
    "you can only have 3 jobs at a time",
    "maximum of 3 jobs"
  ];
  const KNOWN_PROMPT_SELECTORS = [
    'textarea[placeholder="Describe your video..."]',
    'textarea[placeholder*="Describe your video"]',
    'textarea[placeholder*="Describe"]',
    'textarea[placeholder*="video"]'
  ];

  const pageWindow = typeof unsafeWindow !== "undefined" ? unsafeWindow : window;
  const state = {
    loadedAt: new Date().toISOString(),
    lastStatus: "Bridge booted.",
    lastMessageAt: null,
    lastFieldCheckAt: null,
    lastGenerationCheckAt: null,
    fieldFound: false,
    fieldDetails: "No checks yet.",
    generationStatus: "unknown",
    generationDetails: "Drafts status not checked yet.",
    draftsPostStatus: "Draft posting idle.",
    downloadStatus: "Profile download idle.",
    deleteStatus: "Profile delete idle.",
    lastPromptLabel: "",
    lastPromptLength: 0,
    lastLog: ""
  };

  let pendingPayload = null;
  let toastTimer = 0;
  let lastPathname = location.pathname;
  let generationPollTimer = 0;
  let submitRetryTimer = 0;
  let submitConfirmTimer = 0;
  let managerWindowRef = null;
  let managerBridgeSessionToken = "";
  let managerTargetOrigin = "*";
  let activeSubmitPayload = null;
  let lastAcceptedSubmit = null;
  const recentRequestIds = new Set();
  const payloadQueue = [];
  const queuedRequestIds = new Set();
  const deleteRun = {
    active: false,
    targetCount: 0,
    deletedCount: 0,
    token: 0,
    profilePath: "/profile",
    deleteAll: false,
    skippedPaths: new Set()
  };
  const downloadRun = {
    active: false,
    targetCount: 0,
    downloadedCount: 0,
    token: 0,
    profilePath: "/profile",
    completedPaths: new Set(),
    batchDeletePaths: [],
    downloadAll: false,
    skippedPaths: new Set(),
    deferredSkippedPaths: new Set(),
    retryingSkipped: false,
    rateLimitStreak: 0
  };
  const draftsPostRun = {
    active: false,
    targetCount: 0,
    postedCount: 0,
    token: 0,
    draftsPath: "/drafts",
    postAll: false,
    completedKeys: new Set(),
    skippedKeys: new Set()
  };

  function formatTime(value) {
    if (!value) return "never";
    try {
      return new Date(value).toLocaleTimeString();
    } catch (err) {
      return String(value);
    }
  }

  function readSessionJson(key) {
    try {
      const raw = sessionStorage.getItem(key);
      return raw ? JSON.parse(raw) : null;
    } catch (err) {
      console.warn("[Sora Prompt Bridge] Failed to read session state", key, err);
      return null;
    }
  }

  function writeSessionJson(key, value) {
    try {
      sessionStorage.setItem(key, JSON.stringify(value));
      return true;
    } catch (err) {
      console.warn("[Sora Prompt Bridge] Failed to write session state", key, err);
      return false;
    }
  }

  function removeSessionValue(key) {
    try {
      sessionStorage.removeItem(key);
      return true;
    } catch (err) {
      console.warn("[Sora Prompt Bridge] Failed to clear session state", key, err);
      return false;
    }
  }

  function clonePayloadForStorage(payload) {
    if (!payload || typeof payload.prompt !== "string" || !payload.prompt.trim()) return null;

    return {
      bridge: BRIDGE_NAME,
      type: MESSAGE_TYPE,
      requestId: getPayloadRequestId(payload),
      promptId: typeof payload.promptId === "string" ? payload.promptId : "",
      prompt: payload.prompt,
      label: typeof payload.label === "string" ? payload.label : "",
      bridgeSessionToken: typeof payload.bridgeSessionToken === "string"
        ? payload.bridgeSessionToken
        : "",
      sentAt: Number.isFinite(payload.sentAt) ? payload.sentAt : Date.now()
    };
  }

  function cloneAcceptedSubmit(payload, details = "") {
    if (!payload) return null;

    const requestId = getPayloadRequestId(payload);
    if (!requestId) return null;

    return {
      requestId,
      promptId: typeof payload.promptId === "string" ? payload.promptId : "",
      label: typeof payload.label === "string" ? payload.label : "",
      details: typeof details === "string" ? details : "",
      acceptedAt: Date.now()
    };
  }

  function isRecentPromptFlowState(savedAt) {
    return Number.isFinite(savedAt) && Date.now() - savedAt <= PROMPT_FLOW_MAX_AGE_MS;
  }

  function rebuildQueuedRequestIds() {
    queuedRequestIds.clear();

    [pendingPayload, activeSubmitPayload, ...payloadQueue].forEach(payload => {
      const requestId = getPayloadRequestId(payload);
      if (requestId) {
        queuedRequestIds.add(requestId);
      }
    });
  }

  function persistManagerBindingState() {
    if (!managerBridgeSessionToken) {
      removeSessionValue(MANAGER_BINDING_STORAGE_KEY);
      return;
    }

    writeSessionJson(MANAGER_BINDING_STORAGE_KEY, {
      bridgeSessionToken: managerBridgeSessionToken,
      targetOrigin: managerTargetOrigin,
      savedAt: Date.now()
    });
  }

  function restoreManagerBindingState() {
    const saved = readSessionJson(MANAGER_BINDING_STORAGE_KEY);
    if (!saved || !isRecentPromptFlowState(saved.savedAt)) {
      removeSessionValue(MANAGER_BINDING_STORAGE_KEY);
      return false;
    }

    if (typeof saved.bridgeSessionToken !== "string" || !saved.bridgeSessionToken.trim()) {
      removeSessionValue(MANAGER_BINDING_STORAGE_KEY);
      return false;
    }

    managerBridgeSessionToken = saved.bridgeSessionToken.trim();
    managerTargetOrigin = typeof saved.targetOrigin === "string" && saved.targetOrigin
      ? saved.targetOrigin
      : "*";

    if (pageWindow.opener && !pageWindow.opener.closed) {
      managerWindowRef = pageWindow.opener;
    }

    return true;
  }

  function persistPromptFlowState() {
    const payloads = {
      pendingPayload: clonePayloadForStorage(pendingPayload),
      activeSubmitPayload: clonePayloadForStorage(activeSubmitPayload),
      payloadQueue: payloadQueue.map(clonePayloadForStorage).filter(Boolean),
      recentRequestIds: [...recentRequestIds].slice(-100),
      lastAcceptedSubmit,
      savedAt: Date.now()
    };

    if (
      !payloads.pendingPayload &&
      !payloads.activeSubmitPayload &&
      !payloads.payloadQueue.length &&
      !payloads.lastAcceptedSubmit &&
      !payloads.recentRequestIds.length
    ) {
      removeSessionValue(PROMPT_FLOW_STORAGE_KEY);
      return;
    }

    writeSessionJson(PROMPT_FLOW_STORAGE_KEY, payloads);
  }

  function restorePromptFlowState() {
    const saved = readSessionJson(PROMPT_FLOW_STORAGE_KEY);
    if (!saved || !isRecentPromptFlowState(saved.savedAt)) {
      removeSessionValue(PROMPT_FLOW_STORAGE_KEY);
      return false;
    }

    pendingPayload = clonePayloadForStorage(saved.pendingPayload);
    activeSubmitPayload = clonePayloadForStorage(saved.activeSubmitPayload);

    payloadQueue.length = 0;
    if (Array.isArray(saved.payloadQueue)) {
      saved.payloadQueue
        .map(clonePayloadForStorage)
        .filter(Boolean)
        .forEach(payload => payloadQueue.push(payload));
    }

    recentRequestIds.clear();
    if (Array.isArray(saved.recentRequestIds)) {
      saved.recentRequestIds
        .filter(requestId => typeof requestId === "string" && requestId)
        .slice(-100)
        .forEach(requestId => recentRequestIds.add(requestId));
    }

    lastAcceptedSubmit = saved.lastAcceptedSubmit && typeof saved.lastAcceptedSubmit.requestId === "string"
      ? saved.lastAcceptedSubmit
      : null;

    rebuildQueuedRequestIds();

    const restoredPayload = activeSubmitPayload || pendingPayload || payloadQueue[0] || null;
    if (restoredPayload) {
      state.lastPromptLabel = restoredPayload.label || "";
      state.lastPromptLength = restoredPayload.prompt ? restoredPayload.prompt.length : 0;
      state.lastMessageAt = Date.now();
    }

    if (lastAcceptedSubmit) {
      state.lastStatus = "Recovered accepted prompt after page reload. Resyncing manager...";
    } else if (activeSubmitPayload) {
      state.lastStatus = "Recovered active submit after page reload. Rechecking Sora response...";
    } else if (pendingPayload) {
      state.lastStatus = "Recovered pending prompt after page reload. Retrying insert...";
    } else if (payloadQueue.length) {
      state.lastStatus = "Recovered queued prompts after page reload.";
    }

    return Boolean(lastAcceptedSubmit || activeSubmitPayload || pendingPayload || payloadQueue.length);
  }

  function replayAcceptedSubmitToManager() {
    if (!lastAcceptedSubmit || !isRecentPromptFlowState(lastAcceptedSubmit.acceptedAt)) {
      if (lastAcceptedSubmit) {
        lastAcceptedSubmit = null;
        persistPromptFlowState();
      }
      return false;
    }

    const synced = notifyManager("submitted", {
      requestId: lastAcceptedSubmit.requestId,
      promptId: lastAcceptedSubmit.promptId,
      label: lastAcceptedSubmit.label
    });

    if (synced) {
      state.lastStatus = "Recovered submit synced with manager after page reload.";
      renderDebug();
    }

    return synced;
  }

  function resumePromptFlowAfterReload() {
    if (
      activeSubmitPayload &&
      lastAcceptedSubmit &&
      getPayloadRequestId(activeSubmitPayload) === lastAcceptedSubmit.requestId
    ) {
      state.lastStatus = "Recovered accepted submit after page reload. Waiting for composer handoff...";
      renderDebug();
      setTimeout(() => {
        void finalizeAcceptedSubmit(activeSubmitPayload);
      }, SUBMIT_BUTTON_DELAY_MS);
      return true;
    }

    if (activeSubmitPayload) {
      state.lastStatus = "Recovered active submit after page reload. Rechecking Sora response...";
      renderDebug();
      clearTimeout(submitConfirmTimer);
      submitConfirmTimer = setTimeout(() => {
        void confirmSubmitOutcome(activeSubmitPayload);
      }, SUBMIT_CONFIRM_DELAY_MS);
      return true;
    }

    if (pendingPayload) {
      state.lastStatus = "Recovered pending prompt after page reload. Retrying insert...";
      renderDebug();
      setTimeout(() => {
        tryInsertPayload(pendingPayload, 0);
      }, SUBMIT_BUTTON_DELAY_MS);
      return true;
    }

    if (payloadQueue.length) {
      state.lastStatus = "Recovered queued prompts after page reload.";
      renderDebug();
      setTimeout(() => {
        processNextPayload();
      }, SUBMIT_BUTTON_DELAY_MS);
      return true;
    }

    return replayAcceptedSubmitToManager();
  }

  function logDebug(message, extra) {
    state.lastLog = extra ? `${message} ${extra}` : message;
    console.log("[Sora Prompt Bridge]", message, extra || "");
    renderDebug();
  }

  function rememberRequestId(requestId) {
    if (!requestId) return;

    if (
      lastAcceptedSubmit &&
      requestId !== lastAcceptedSubmit.requestId &&
      (
        !activeSubmitPayload ||
        getPayloadRequestId(activeSubmitPayload) !== lastAcceptedSubmit.requestId
      )
    ) {
      lastAcceptedSubmit = null;
    }

    recentRequestIds.add(requestId);
    if (recentRequestIds.size > 100) {
      const oldest = recentRequestIds.values().next().value;
      recentRequestIds.delete(oldest);
    }

    persistPromptFlowState();
  }

  function isSameRequestPayload(left, right) {
    if (!left || !right) return false;
    if (left.requestId && right.requestId) {
      return left.requestId === right.requestId;
    }
    return left === right;
  }

  function getPayloadRequestId(payload) {
    return payload && typeof payload.requestId === "string"
      ? payload.requestId
      : "";
  }

  function removeQueuedRequestId(payload) {
    const requestId = getPayloadRequestId(payload);
    if (requestId) {
      queuedRequestIds.delete(requestId);
    }
  }

  function isActiveSubmitForPayload(payload) {
    return isSameRequestPayload(activeSubmitPayload, payload);
  }

  function clearActiveSubmitForPayload(payload) {
    if (isActiveSubmitForPayload(payload)) {
      activeSubmitPayload = null;
      persistPromptFlowState();
    }
  }

  function canBindManagerMessage(event, data) {
    const bridgeSessionToken = typeof data.bridgeSessionToken === "string"
      ? data.bridgeSessionToken.trim()
      : "";
    if (!event.source || event.source === window || !bridgeSessionToken) return false;

    if (!managerWindowRef || managerWindowRef.closed || !managerBridgeSessionToken) {
      managerWindowRef = event.source;
      managerBridgeSessionToken = bridgeSessionToken;
      managerTargetOrigin = event.origin && event.origin !== "null" ? event.origin : "*";
      persistManagerBindingState();
      if (lastAcceptedSubmit) {
        setTimeout(() => {
          replayAcceptedSubmitToManager();
        }, 0);
      }
      return true;
    }

    const accepted = (
      event.source === managerWindowRef &&
      bridgeSessionToken === managerBridgeSessionToken
    );

    if (accepted) {
      persistManagerBindingState();
      if (lastAcceptedSubmit) {
        setTimeout(() => {
          replayAcceptedSubmitToManager();
        }, 0);
      }
    }

    return accepted;
  }

  function setCurrentPayload(payload, statusMessage = "Prompt received. Trying to insert...") {
    pendingPayload = payload;
    state.lastMessageAt = Date.now();
    state.lastPromptLabel = payload && payload.label ? payload.label : "";
    state.lastPromptLength = payload && payload.prompt ? payload.prompt.length : 0;
    state.lastStatus = statusMessage;
    togglePanel(true);
    renderDebug();
    persistPromptFlowState();
  }

  function processNextPayload() {
    if (pendingPayload || activeSubmitPayload || !payloadQueue.length) return false;

    const nextPayload = payloadQueue.shift();
    removeQueuedRequestId(nextPayload);
    if (!nextPayload) return false;

    setCurrentPayload(nextPayload);
    tryInsertPayload(nextPayload, 0);
    return true;
  }

  function finalizePayload(payload, options = {}) {
    const { processNext = true } = options;

    clearTimeout(submitRetryTimer);
    clearTimeout(submitConfirmTimer);
    clearActiveSubmitForPayload(payload);

    if (isSameRequestPayload(pendingPayload, payload)) {
      pendingPayload = null;
    }

    removeQueuedRequestId(payload);
    rebuildQueuedRequestIds();
    persistPromptFlowState();

    if (processNext) {
      setTimeout(() => {
        processNextPayload();
      }, 0);
    }
  }

  function notifyManager(eventName, extra = {}) {
    const targetWindow = managerWindowRef && !managerWindowRef.closed
      ? managerWindowRef
      : pageWindow.opener;
    if (!targetWindow || targetWindow.closed || !managerBridgeSessionToken) return false;

    try {
      targetWindow.postMessage({
        bridge: BRIDGE_NAME,
        type: EVENT_TYPE,
        event: eventName,
        bridgeSessionToken: managerBridgeSessionToken,
        sentAt: Date.now(),
        ...extra
      }, managerTargetOrigin);
      return true;
    } catch (err) {
      console.warn("[Sora Prompt Bridge] Failed to notify manager", eventName, err);
      return false;
    }
  }

  function sendStatusSnapshot(targetWindow = null, targetOrigin = "*") {
    const resolvedTarget = targetWindow && !targetWindow.closed
      ? targetWindow
      : (managerWindowRef && !managerWindowRef.closed ? managerWindowRef : pageWindow.opener);
    if (!resolvedTarget || resolvedTarget.closed || !managerBridgeSessionToken) return false;

    const resolvedOrigin = targetOrigin && targetOrigin !== "null"
      ? targetOrigin
      : managerTargetOrigin;

    try {
      resolvedTarget.postMessage({
        bridge: BRIDGE_NAME,
        type: EVENT_TYPE,
        event: "bridge_status",
        bridgeSessionToken: managerBridgeSessionToken,
        sentAt: Date.now(),
        route: location.pathname,
        version: document.documentElement.getAttribute("data-sora-prompt-bridge-version") || "unknown",
        generationStatus: state.generationStatus,
        generationDetails: state.generationDetails,
        lastStatus: state.lastStatus,
        fieldFound: state.fieldFound,
        fieldDetails: state.fieldDetails,
        pendingRequestId: getPayloadRequestId(pendingPayload),
        activeSubmitRequestId: getPayloadRequestId(activeSubmitPayload),
        queuedRequestCount: payloadQueue.length,
        lastAcceptedRequestId: lastAcceptedSubmit ? lastAcceptedSubmit.requestId : "",
        lastAcceptedPromptId: lastAcceptedSubmit ? lastAcceptedSubmit.promptId : "",
        lastAcceptedAt: lastAcceptedSubmit ? lastAcceptedSubmit.acceptedAt : 0
      }, resolvedOrigin || "*");
      return true;
    } catch (err) {
      console.warn("[Sora Prompt Bridge] Failed to send status snapshot", err);
      return false;
    }
  }

  function showToast(message) {
    if (!document.body) return;

    let toast = document.getElementById("sora-prompt-bridge-toast");
    if (!toast) {
      toast = document.createElement("div");
      toast.id = "sora-prompt-bridge-toast";
      toast.style.position = "fixed";
      toast.style.right = "16px";
      toast.style.bottom = "16px";
      toast.style.zIndex = "2147483647";
      toast.style.maxWidth = "340px";
      toast.style.padding = "10px 12px";
      toast.style.borderRadius = "12px";
      toast.style.background = "rgba(15, 23, 42, 0.94)";
      toast.style.color = "#e5e7eb";
      toast.style.font = "13px/1.4 system-ui, sans-serif";
      toast.style.boxShadow = "0 10px 30px rgba(0, 0, 0, 0.35)";
      toast.style.opacity = "0";
      toast.style.transition = "opacity 0.18s ease";
      document.body.appendChild(toast);
    }

    toast.textContent = message;
    toast.style.opacity = "1";

    clearTimeout(toastTimer);
    toastTimer = setTimeout(() => {
      toast.style.opacity = "0";
    }, 2200);
  }

  function ensureBadge() {
    if (!document.body) return null;

    let badge = document.getElementById("sora-prompt-bridge-badge");
    if (badge) return badge;

    badge = document.createElement("button");
    badge.id = "sora-prompt-bridge-badge";
    badge.type = "button";
    badge.style.position = "fixed";
    badge.style.left = "16px";
    badge.style.top = "16px";
    badge.style.zIndex = "2147483646";
    badge.style.border = "0";
    badge.style.borderRadius = "999px";
    badge.style.padding = "8px 12px";
    badge.style.background = "#166534";
    badge.style.color = "#fff";
    badge.style.font = "12px/1.2 system-ui, sans-serif";
    badge.style.cursor = "pointer";
    badge.style.boxShadow = "0 10px 24px rgba(0, 0, 0, 0.28)";
    badge.textContent = "Bridge active";
    badge.addEventListener("click", () => togglePanel());
    document.body.appendChild(badge);
    return badge;
  }

  function setBadgeColor() {
    const badge = ensureBadge();
    if (!badge) return;

    if (pendingPayload) {
      badge.style.background = "#2563eb";
      return;
    }

    badge.style.background = state.fieldFound ? "#166534" : "#92400e";
  }

  function ensurePanel() {
    if (!document.body) return null;

    let panel = document.getElementById("sora-prompt-bridge-panel");
    if (panel) return panel;

    panel = document.createElement("div");
    panel.id = "sora-prompt-bridge-panel";
    panel.style.position = "fixed";
    panel.style.left = "16px";
    panel.style.top = "56px";
    panel.style.zIndex = "2147483645";
    panel.style.width = "340px";
    panel.style.maxWidth = "calc(100vw - 32px)";
    panel.style.padding = "12px";
    panel.style.borderRadius = "14px";
    panel.style.background = "rgba(15, 23, 42, 0.97)";
    panel.style.border = "1px solid rgba(148, 163, 184, 0.2)";
    panel.style.boxShadow = "0 10px 30px rgba(0, 0, 0, 0.35)";
    panel.style.color = "#e5e7eb";
    panel.style.font = "13px/1.4 system-ui, sans-serif";
    panel.style.display = "none";
    panel.innerHTML = `
      <div style="font-weight:700;margin-bottom:8px;">Sora Prompt Bridge</div>
      <div id="sora-prompt-bridge-status" style="color:#cbd5e1;margin-bottom:8px;">Waiting...</div>
      <div id="sora-prompt-bridge-meta" style="color:#93c5fd;margin-bottom:8px;"></div>
      <div id="sora-prompt-bridge-field-status-row" style="margin-bottom:8px;">
        <div id="sora-prompt-bridge-field" style="color:#e2e8f0;"></div>
      </div>
      <div id="sora-prompt-bridge-generation-status-row" style="margin-bottom:8px;">
        <div id="sora-prompt-bridge-generation" style="color:#fcd34d;"></div>
      </div>
      <div id="sora-prompt-bridge-drafts-post-status-row" style="margin-bottom:8px;">
        <div id="sora-prompt-bridge-drafts-post-status" style="color:#86efac;"></div>
      </div>
      <div id="sora-prompt-bridge-download-status-row" style="margin-bottom:8px;">
        <div id="sora-prompt-bridge-download-status" style="color:#93c5fd;"></div>
      </div>
      <div id="sora-prompt-bridge-delete-status-row" style="margin-bottom:8px;">
        <div id="sora-prompt-bridge-delete-status" style="color:#fda4af;"></div>
      </div>
      <div id="sora-prompt-bridge-preview" style="max-height:90px;overflow:auto;white-space:pre-wrap;background:rgba(30,41,59,0.8);border-radius:10px;padding:8px 10px;margin-bottom:10px;"></div>
      <div id="sora-prompt-bridge-prompt-controls" style="display:flex;gap:8px;flex-wrap:wrap;">
        <button id="sora-prompt-bridge-check" type="button" style="border:0;border-radius:10px;padding:8px 10px;background:#0f766e;color:#fff;cursor:pointer;">Check field</button>
        <button id="sora-prompt-bridge-paste" type="button" style="border:0;border-radius:10px;padding:8px 10px;background:#2563eb;color:#fff;cursor:pointer;">Paste prompt</button>
        <button id="sora-prompt-bridge-clipboard" type="button" style="border:0;border-radius:10px;padding:8px 10px;background:#475569;color:#fff;cursor:pointer;">Paste clipboard</button>
        <button id="sora-prompt-bridge-test" type="button" style="border:0;border-radius:10px;padding:8px 10px;background:#7c3aed;color:#fff;cursor:pointer;">Test paste</button>
        <button id="sora-prompt-bridge-hide" type="button" style="border:0;border-radius:10px;padding:8px 10px;background:#1f2937;color:#fff;cursor:pointer;">Hide</button>
      </div>
      <div id="sora-prompt-bridge-section-drafts" style="margin-top:10px;padding-top:10px;border-top:1px solid rgba(148, 163, 184, 0.18);">
        <div style="font-weight:700;margin-bottom:8px;">Drafts Post</div>
        <div style="display:flex;gap:8px;flex-wrap:wrap;align-items:center;">
          <input id="sora-prompt-bridge-post-count" type="number" min="1" value="1" style="width:88px;border:1px solid rgba(148,163,184,0.2);background:rgba(30,41,59,0.8);color:#e5e7eb;border-radius:10px;padding:8px 10px;" />
          <button id="sora-prompt-bridge-post-start" type="button" style="border:0;border-radius:10px;padding:8px 10px;background:#15803d;color:#fff;cursor:pointer;">Post drafts</button>
          <button id="sora-prompt-bridge-post-all" type="button" style="border:0;border-radius:10px;padding:8px 10px;background:#166534;color:#fff;cursor:pointer;">Post all</button>
          <button id="sora-prompt-bridge-post-stop" type="button" style="border:0;border-radius:10px;padding:8px 10px;background:#475569;color:#fff;cursor:pointer;">Stop post</button>
          <button id="sora-prompt-bridge-post-scan" type="button" style="border:0;border-radius:10px;padding:8px 10px;background:#0f766e;color:#fff;cursor:pointer;">Scan drafts</button>
        </div>
      </div>
      <div id="sora-prompt-bridge-section-download" style="margin-top:10px;padding-top:10px;border-top:1px solid rgba(148, 163, 184, 0.18);">
        <div style="font-weight:700;margin-bottom:8px;">Profile Download</div>
        <div style="display:flex;gap:8px;flex-wrap:wrap;align-items:center;">
          <input id="sora-prompt-bridge-download-count" type="number" min="1" value="1" style="width:88px;border:1px solid rgba(148,163,184,0.2);background:rgba(30,41,59,0.8);color:#e5e7eb;border-radius:10px;padding:8px 10px;" />
          <button id="sora-prompt-bridge-download-start" type="button" style="border:0;border-radius:10px;padding:8px 10px;background:#2563eb;color:#fff;cursor:pointer;">Download videos</button>
          <button id="sora-prompt-bridge-download-all" type="button" style="border:0;border-radius:10px;padding:8px 10px;background:#1d4ed8;color:#fff;cursor:pointer;">Download all</button>
          <button id="sora-prompt-bridge-download-stop" type="button" style="border:0;border-radius:10px;padding:8px 10px;background:#475569;color:#fff;cursor:pointer;">Stop download</button>
          <button id="sora-prompt-bridge-download-scan" type="button" style="border:0;border-radius:10px;padding:8px 10px;background:#0f766e;color:#fff;cursor:pointer;">Scan videos</button>
        </div>
      </div>
      <div id="sora-prompt-bridge-section-delete" style="margin-top:10px;padding-top:10px;border-top:1px solid rgba(148, 163, 184, 0.18);">
        <div style="font-weight:700;margin-bottom:8px;">Profile Delete</div>
        <div style="display:flex;gap:8px;flex-wrap:wrap;align-items:center;">
          <input id="sora-prompt-bridge-delete-count" type="number" min="1" value="1" style="width:88px;border:1px solid rgba(148,163,184,0.2);background:rgba(30,41,59,0.8);color:#e5e7eb;border-radius:10px;padding:8px 10px;" />
          <button id="sora-prompt-bridge-delete-start" type="button" style="border:0;border-radius:10px;padding:8px 10px;background:#dc2626;color:#fff;cursor:pointer;">Delete videos</button>
          <button id="sora-prompt-bridge-delete-all" type="button" style="border:0;border-radius:10px;padding:8px 10px;background:#991b1b;color:#fff;cursor:pointer;">Delete all</button>
          <button id="sora-prompt-bridge-delete-stop" type="button" style="border:0;border-radius:10px;padding:8px 10px;background:#475569;color:#fff;cursor:pointer;">Stop delete</button>
          <button id="sora-prompt-bridge-delete-scan" type="button" style="border:0;border-radius:10px;padding:8px 10px;background:#0f766e;color:#fff;cursor:pointer;">Scan videos</button>
        </div>
      </div>
      <div id="sora-prompt-bridge-route-note" style="margin-top:8px;color:#94a3b8;">If you are on Explore, switch to Library/editor first.</div>
    `;

    document.body.appendChild(panel);

    panel.querySelector("#sora-prompt-bridge-check").addEventListener("click", () => {
      const field = checkField();
      showToast(field ? "Prompt field found." : "Prompt field not found.");
    });

    panel.querySelector("#sora-prompt-bridge-paste").addEventListener("click", () => {
      if (!pendingPayload || !pendingPayload.prompt) {
        state.lastStatus = "No prompt is queued.";
        renderDebug();
        showToast("No prompt is queued.");
        return;
      }

      const inserted = fillPrompt(pendingPayload.prompt, { autoSubmit: true });
      state.lastStatus = inserted ? "Prompt inserted." : "Prompt field was not found.";
      renderDebug();
      showToast(state.lastStatus);
    });

    panel.querySelector("#sora-prompt-bridge-clipboard").addEventListener("click", async () => {
      try {
        const text = await navigator.clipboard.readText();
        if (!text || !text.trim()) {
          state.lastStatus = "Clipboard is empty.";
          renderDebug();
          showToast("Clipboard is empty.");
          return;
        }

        pendingPayload = {
          bridge: BRIDGE_NAME,
          type: MESSAGE_TYPE,
          prompt: text,
          label: "Clipboard"
        };
        state.lastPromptLabel = "Clipboard";
        state.lastPromptLength = text.length;

        const inserted = fillPrompt(text, { autoSubmit: true });
        state.lastStatus = inserted ? "Clipboard inserted." : "Clipboard loaded, field not found.";
        renderDebug();
        showToast(state.lastStatus);
      } catch (err) {
        state.lastStatus = "Clipboard read failed.";
        logDebug("Clipboard read failed", String(err));
        showToast("Clipboard read failed.");
      }
    });

    panel.querySelector("#sora-prompt-bridge-test").addEventListener("click", () => {
      const sample = `Bridge test ${new Date().toLocaleTimeString()}`;
      pendingPayload = {
        bridge: BRIDGE_NAME,
        type: MESSAGE_TYPE,
        prompt: sample,
        label: "Test"
      };
      state.lastPromptLabel = "Test";
      state.lastPromptLength = sample.length;
      const inserted = fillPrompt(sample);
      state.lastStatus = inserted ? "Test text inserted." : "Test failed: field not found.";
      renderDebug();
      showToast(state.lastStatus);
    });

    panel.querySelector("#sora-prompt-bridge-hide").addEventListener("click", () => {
      panel.style.display = "none";
    });

    panel.querySelector("#sora-prompt-bridge-delete-scan").addEventListener("click", () => {
      const count = findVideoDeleteMenuButtons().length;
      state.deleteStatus = count
        ? `Profile delete scan: found ${count} visible video candidates.`
        : "Profile delete scan: no visible video candidates found.";
      renderDebug();
      showToast(count ? `Found ${count} videos.` : "No videos found.");
    });

    panel.querySelector("#sora-prompt-bridge-post-scan").addEventListener("click", () => {
      const count = findDraftPostTargets().length;
      state.draftsPostStatus = count
        ? `Drafts post scan: found ${count} visible draft candidates.`
        : "Drafts post scan: no visible draft candidates found.";
      renderDebug();
      showToast(count ? `Found ${count} drafts.` : "No drafts found.");
    });

    panel.querySelector("#sora-prompt-bridge-post-start").addEventListener("click", () => {
      const countInput = panel.querySelector("#sora-prompt-bridge-post-count");
      const targetCount = Math.max(1, Number(countInput.value) || 1);
      startDraftPosting(targetCount);
    });

    panel.querySelector("#sora-prompt-bridge-post-all").addEventListener("click", () => {
      startDraftPostingAll();
    });

    panel.querySelector("#sora-prompt-bridge-post-stop").addEventListener("click", () => {
      stopDraftPosting("Draft posting stopped.");
    });

    panel.querySelector("#sora-prompt-bridge-download-scan").addEventListener("click", () => {
      const count = findDeleteTargets().length;
      state.downloadStatus = count
        ? `Profile download scan: found ${count} visible video candidates.`
        : "Profile download scan: no visible video candidates found.";
      renderDebug();
      showToast(count ? `Found ${count} videos.` : "No videos found.");
    });

    panel.querySelector("#sora-prompt-bridge-download-start").addEventListener("click", () => {
      const countInput = panel.querySelector("#sora-prompt-bridge-download-count");
      const targetCount = Math.max(1, Number(countInput.value) || 1);
      startProfileDownload(targetCount);
    });

    panel.querySelector("#sora-prompt-bridge-download-all").addEventListener("click", () => {
      startProfileDownloadAll();
    });

    panel.querySelector("#sora-prompt-bridge-download-stop").addEventListener("click", () => {
      stopProfileDownload("Profile download stopped.");
    });

    panel.querySelector("#sora-prompt-bridge-delete-start").addEventListener("click", () => {
      const countInput = panel.querySelector("#sora-prompt-bridge-delete-count");
      const targetCount = Math.max(1, Number(countInput.value) || 1);
      startProfileDelete(targetCount);
    });

    panel.querySelector("#sora-prompt-bridge-delete-all").addEventListener("click", () => {
      startProfileDeleteAll();
    });

    panel.querySelector("#sora-prompt-bridge-delete-stop").addEventListener("click", () => {
      stopProfileDelete("Profile delete stopped.");
    });

    return panel;
  }

  function togglePanel(forceShow) {
    const panel = ensurePanel();
    if (!panel) return;
    if (forceShow === true) {
      panel.style.display = "block";
      return;
    }
    panel.style.display = panel.style.display === "none" ? "block" : "none";
  }

  function setPanelItemVisibility(panel, id, visible, displayValue = "block") {
    const element = panel.querySelector(`#${id}`);
    if (!element) return;
    element.style.display = visible ? displayValue : "none";
  }

  function updatePanelVisibility() {
    const panel = ensurePanel();
    if (!panel) return;

    const promptMode = shouldCheckPromptField();
    const draftsMode = isDraftsPage();
    const profileMode = isProfilePage();
    const routeNote = panel.querySelector("#sora-prompt-bridge-route-note");

    setPanelItemVisibility(panel, "sora-prompt-bridge-prompt-controls", promptMode, "flex");
    setPanelItemVisibility(panel, "sora-prompt-bridge-field-status-row", promptMode);
    setPanelItemVisibility(panel, "sora-prompt-bridge-generation-status-row", promptMode);
    setPanelItemVisibility(panel, "sora-prompt-bridge-section-drafts", draftsMode);
    setPanelItemVisibility(panel, "sora-prompt-bridge-drafts-post-status-row", draftsMode);
    setPanelItemVisibility(panel, "sora-prompt-bridge-section-download", profileMode);
    setPanelItemVisibility(panel, "sora-prompt-bridge-download-status-row", profileMode);
    setPanelItemVisibility(panel, "sora-prompt-bridge-section-delete", profileMode);
    setPanelItemVisibility(panel, "sora-prompt-bridge-delete-status-row", profileMode);

    if (routeNote) {
      routeNote.textContent = profileMode
        ? "Profile tools are shown on this page."
        : draftsMode
          ? "Draft tools are shown on this page."
          : "Prompt tools are shown on this page.";
    }
  }

  function renderDebug() {
    ensureBadge();
    const panel = ensurePanel();
    if (!panel) return;

    panel.querySelector("#sora-prompt-bridge-status").textContent = state.lastStatus;
    panel.querySelector("#sora-prompt-bridge-meta").textContent = [
      `Loaded: ${formatTime(state.loadedAt)}`,
      `Message: ${formatTime(state.lastMessageAt)}`,
      `Prompt: ${state.lastPromptLabel || "none"} (${state.lastPromptLength || 0} chars)`
    ].join(" | ");
    panel.querySelector("#sora-prompt-bridge-field").textContent = [
      `Field check: ${formatTime(state.lastFieldCheckAt)}`,
      `Found: ${state.fieldFound ? "yes" : "no"}`,
      state.fieldDetails
    ].join(" | ");
    panel.querySelector("#sora-prompt-bridge-generation").textContent = [
      `Drafts: ${formatTime(state.lastGenerationCheckAt)}`,
      state.generationStatus,
      state.generationDetails
    ].join(" | ");
    panel.querySelector("#sora-prompt-bridge-drafts-post-status").textContent = [
      "Post",
      state.draftsPostStatus
    ].join(": ");
    panel.querySelector("#sora-prompt-bridge-download-status").textContent = [
      "Download",
      state.downloadStatus
    ].join(": ");
    panel.querySelector("#sora-prompt-bridge-delete-status").textContent = [
      "Delete",
      state.deleteStatus
    ].join(": ");
    panel.querySelector("#sora-prompt-bridge-preview").textContent =
      pendingPayload && pendingPayload.prompt
        ? pendingPayload.prompt
        : `Last log: ${state.lastLog || "none"}`;

    updatePanelVisibility();
    setBadgeColor();
  }

  function isProfilePage() {
    return location.pathname.startsWith("/profile");
  }

  function isPostPage() {
    return location.pathname.startsWith("/p/");
  }

  function isDraftsPage() {
    return location.pathname === "/drafts" || location.pathname.startsWith("/drafts/");
  }

  function isDraftsListPage() {
    return location.pathname === "/drafts";
  }

  function shouldCheckPromptField() {
    return !(isProfilePage() || isPostPage() || isDraftsPage());
  }

  function wait(ms) {
    return new Promise(resolve => setTimeout(resolve, ms));
  }

  async function waitWithCountdown(totalMs, options = {}) {
    const stepMs = Math.max(250, Number(options.stepMs) || 1000);
    const shouldContinue = typeof options.shouldContinue === "function"
      ? options.shouldContinue
      : () => true;
    const onTick = typeof options.onTick === "function"
      ? options.onTick
      : () => {};

    let remainingMs = Math.max(0, totalMs);

    while (remainingMs > 0) {
      if (!shouldContinue()) return false;

      onTick(Math.ceil(remainingMs / 1000));

      const currentDelay = Math.min(stepMs, remainingMs);
      await wait(currentDelay);
      remainingMs -= currentDelay;
    }

    return shouldContinue();
  }

  function clearDownloadResumeState() {
    try {
      sessionStorage.removeItem(DOWNLOAD_RESUME_STORAGE_KEY);
    } catch (err) {
      logDebug("Failed to clear download resume state", String(err));
    }
  }

  function scrollWindowTo(top) {
    try {
      window.scrollTo({ top, left: 0, behavior: "auto" });
    } catch (err) {
      window.scrollTo(0, top);
    }
  }

  function clickElement(element) {
    if (!(element instanceof HTMLElement)) return false;
    try {
      element.scrollIntoView({ block: "center", inline: "center", behavior: "auto" });
    } catch (err) {
      // Ignore scroll issues and continue with click fallback.
    }

    try {
      element.focus({ preventScroll: true });
    } catch (err) {
      element.focus();
    }

    try {
      if (typeof PointerEvent === "function") {
        element.dispatchEvent(new PointerEvent("pointerdown", { bubbles: true, cancelable: true, pointerType: "mouse", isPrimary: true }));
        element.dispatchEvent(new PointerEvent("pointerup", { bubbles: true, cancelable: true, pointerType: "mouse", isPrimary: true }));
      }

      element.dispatchEvent(new MouseEvent("mousedown", { bubbles: true, cancelable: true, view: window }));
      element.dispatchEvent(new MouseEvent("mouseup", { bubbles: true, cancelable: true, view: window }));
    } catch (err) {
      // Fall back to click below.
    }
    element.click();
    return true;
  }

  function isInsideBridgeUi(element) {
    return Boolean(
      element &&
      element instanceof HTMLElement &&
      (
        element.closest("#sora-prompt-bridge-panel") ||
        element.closest("#sora-prompt-bridge-badge") ||
        element.closest("#sora-prompt-bridge-toast")
      )
    );
  }

  function getElementLabel(element) {
    if (!(element instanceof HTMLElement)) return "";

    const srOnly = element.querySelector(".sr-only");
    return [
      element.getAttribute("aria-label"),
      element.getAttribute("title"),
      srOnly ? srOnly.textContent : "",
      element.innerText,
      element.textContent
    ]
      .filter(Boolean)
      .join(" ")
      .replace(/\s+/g, " ")
      .trim()
      .toLowerCase();
  }

  function getVideoIdentity(video) {
    if (!(video instanceof HTMLVideoElement)) return "";
    return [
      video.currentSrc,
      video.getAttribute("src"),
      video.getAttribute("poster")
    ]
      .filter(Boolean)
      .join(" | ");
  }

  function isThreeDotsButton(button) {
    if (!(button instanceof HTMLButtonElement)) return false;

    const paths = [...button.querySelectorAll("svg path")]
      .map(path => (path.getAttribute("d") || "").toLowerCase())
      .filter(Boolean);

    return paths.some(d =>
      d.includes("m3 12a2") &&
      d.includes("m7 0a2")
    );
  }

  function isExactDraftPostButton(node) {
    if (!(node instanceof HTMLButtonElement)) return false;

    const label = getElementLabel(node);
    const className = typeof node.className === "string" ? node.className.toLowerCase() : "";

    return (
      label === "post" &&
      node.getAttribute("data-disabled") === "false" &&
      className.includes("bg-token-bg-inverse") &&
      className.includes("rounded-full") &&
      className.includes("w-full")
    );
  }

  function isBlockedDraftPostLabel(label) {
    return DRAFT_POST_BLOCK_PATTERNS.some(pattern => label.includes(pattern));
  }

  function isAllowedDraftPostLabel(label) {
    if (!label || isBlockedDraftPostLabel(label)) return false;

    return (
      DRAFT_POST_PATTERNS.includes(label) ||
      label === "publish" ||
      label.startsWith("post ") ||
      label.startsWith("publish ")
    );
  }

  function isAllowedDraftPostConfirmLabel(label) {
    if (!label || isBlockedDraftPostLabel(label)) return false;

    return (
      DRAFT_POST_CONFIRM_PATTERNS.includes(label) ||
      label.startsWith("post ") ||
      label.startsWith("publish ")
    );
  }

  function getVisibleMenuButtons(root, options = {}) {
    const allowDialogs = options.allowDialogs === true;
    if (!(root instanceof HTMLElement) && !(root instanceof Document)) return [];

    return [...root.querySelectorAll('button[aria-haspopup="menu"]')]
      .filter(button => {
        if (!(button instanceof HTMLButtonElement)) return false;
        if (!isVisible(button) || isInsideBridgeUi(button)) return false;
        if (!allowDialogs && button.closest('[role="dialog"], [aria-modal="true"]')) return false;
        return true;
      });
  }

  function getVisibleThreeDotsButtons(root, options = {}) {
    const allowDialogs = options.allowDialogs === true;
    if (!(root instanceof HTMLElement) && !(root instanceof Document)) return [];

    return [...root.querySelectorAll("button")]
      .filter(button => {
        if (!(button instanceof HTMLButtonElement)) return false;
        if (!isVisible(button) || isInsideBridgeUi(button)) return false;
        if (!allowDialogs && button.closest('[role="dialog"], [aria-modal="true"]')) return false;
        return isThreeDotsButton(button);
      });
  }

  function findVisibleProfileVideos() {
    if (!isProfilePage()) return [];

    return [...document.querySelectorAll("video")]
      .filter(video => {
        if (!(video instanceof HTMLVideoElement)) return false;
        if (!isVisible(video) || isInsideBridgeUi(video)) return false;
        const rect = video.getBoundingClientRect();
        return rect.width > 120 && rect.height > 120;
      })
      .sort((a, b) => {
        const aRect = a.getBoundingClientRect();
        const bRect = b.getBoundingClientRect();
        if (aRect.top !== bRect.top) return aRect.top - bRect.top;
        return aRect.left - bRect.left;
      });
  }

  function findVisibleDraftVideos() {
    if (!isDraftsListPage()) return [];

    return [...document.querySelectorAll("video")]
      .filter(video => {
        if (!(video instanceof HTMLVideoElement)) return false;
        if (!isVisible(video) || isInsideBridgeUi(video)) return false;
        const rect = video.getBoundingClientRect();
        return rect.width > 120 && rect.height > 120;
      })
      .sort((a, b) => {
        const aRect = a.getBoundingClientRect();
        const bRect = b.getBoundingClientRect();
        if (aRect.top !== bRect.top) return aRect.top - bRect.top;
        return aRect.left - bRect.left;
      });
  }

  function findPostLinkForVideo(video) {
    if (!(video instanceof HTMLVideoElement)) return null;

    const link = video.closest('a[href^="/p/"]');
    return link instanceof HTMLAnchorElement ? link : null;
  }

  function findDraftOpenTarget(video) {
    if (!(video instanceof HTMLVideoElement)) return null;

    const directLink = video.closest("a[href]");
    if (
      directLink instanceof HTMLAnchorElement &&
      isVisible(directLink) &&
      !isInsideBridgeUi(directLink) &&
      !directLink.getAttribute("href")?.startsWith("/profile")
    ) {
      return directLink;
    }

    let current = video.parentElement;
    while (current && current !== document.body) {
      if (
        (current.matches("button") || current.matches('[role="button"]')) &&
        isVisible(current) &&
        !isInsideBridgeUi(current)
      ) {
        return current;
      }
      current = current.parentElement;
    }

    return video;
  }

  function findDeleteTargets() {
    const seenPaths = new Set();

    return findVisibleProfileVideos()
      .map(video => {
        const link = findPostLinkForVideo(video);
        if (!link || !isVisible(link)) return null;

        const path = link.getAttribute("href") || "";
        if (!path || seenPaths.has(path)) return null;
        seenPaths.add(path);

        return { video, link, path };
      })
      .filter(Boolean)
      .sort((a, b) => {
        const aRect = a.link.getBoundingClientRect();
        const bRect = b.link.getBoundingClientRect();
        if (aRect.top !== bRect.top) return aRect.top - bRect.top;
        return aRect.left - bRect.left;
      });
  }

  function findPendingDeleteTargets() {
    return findDeleteTargets().filter(target => !deleteRun.skippedPaths.has(target.path));
  }

  function findProfileDownloadTargets() {
    return findDeleteTargets().filter(target => {
      if (downloadRun.completedPaths.has(target.path)) return false;
      if (downloadRun.skippedPaths.has(target.path)) return false;

      if (downloadRun.retryingSkipped) {
        return downloadRun.deferredSkippedPaths.has(target.path);
      }

      return !downloadRun.deferredSkippedPaths.has(target.path);
    });
  }

  function findDraftPostTargets() {
    const seenKeys = new Set();

    return findVisibleDraftVideos()
      .map(video => {
        const opener = findDraftOpenTarget(video);
        if (!(opener instanceof HTMLElement) || !isVisible(opener)) return null;

        const href = opener instanceof HTMLAnchorElement
          ? (opener.getAttribute("href") || "")
          : "";
        const key = href || getVideoIdentity(video);
        if (!key || seenKeys.has(key)) return null;
        seenKeys.add(key);

        return {
          video,
          opener,
          href
        };
      })
      .filter(Boolean)
      .sort((a, b) => {
        const aRect = a.video.getBoundingClientRect();
        const bRect = b.video.getBoundingClientRect();
        if (aRect.top !== bRect.top) return aRect.top - bRect.top;
        return aRect.left - bRect.left;
      });
  }

  function getDraftTargetKey(target) {
    if (!target) return "";
    return target.href || getVideoIdentity(target.video) || "";
  }

  function findPendingDraftPostTargets() {
    return findDraftPostTargets().filter(target => {
      const key = getDraftTargetKey(target);
      return key && !draftsPostRun.completedKeys.has(key) && !draftsPostRun.skippedKeys.has(key);
    });
  }

  function findPostPageMenuButton() {
    if (!isPostPage()) return null;

    const menuButtons = getVisibleMenuButtons(document, { allowDialogs: true });
    const dotButtons = getVisibleThreeDotsButtons(document, { allowDialogs: true });
    const allButtons = [...new Set([...menuButtons, ...dotButtons])];

    const candidates = allButtons
      .map(button => {
        const rect = button.getBoundingClientRect();
        const label = getElementLabel(button);
        let score = rect.top + (window.innerWidth - rect.right);

        if (button.closest('[role="dialog"], [aria-modal="true"]')) score -= 80;
        if (button.closest("main, article, section")) score -= 50;
        if (label.includes("more") || label.includes("menu")) score -= 25;
        if (button.getAttribute("aria-haspopup") === "menu") score -= 40;
        if (isThreeDotsButton(button)) score -= 30;

        return {
          button,
          score
        };
      })
      .sort((a, b) => a.score - b.score);

    return candidates[0] ? candidates[0].button : null;
  }

  function getVisibleActionRoots(selectors, root = document) {
    if (!(root instanceof HTMLElement) && !(root instanceof Document)) return [];

    return [...root.querySelectorAll(selectors)]
      .filter(node =>
        node instanceof HTMLElement &&
        isVisible(node) &&
        !isInsideBridgeUi(node)
      );
  }

  function getVisibleMenuRoots(root = document) {
    return [...new Set([
      ...getVisibleActionRoots('[role="menu"]', root),
      ...getVisibleActionRoots('[data-radix-menu-content]', root),
      ...getVisibleActionRoots('[data-radix-popper-content-wrapper]', root)
    ])];
  }

  function getVisibleDialogRoots(root = document) {
    return [...new Set([
      ...getVisibleActionRoots('[role="dialog"]', root),
      ...getVisibleActionRoots('[aria-modal="true"]', root)
    ])];
  }

  function findNewVisibleRoot(beforeRoots, currentRoots) {
    return currentRoots.find(root => !beforeRoots.includes(root)) || null;
  }

  function getPrimaryContentRoot() {
    return document.querySelector("main, [role='main'], article, section") || document.body;
  }

  function getDraftActionRoot(target) {
    if (target && target.opener instanceof HTMLElement) {
      const scopedContainer = target.opener.closest('[role="dialog"], [aria-modal="true"], article, section, li, main, div');
      if (scopedContainer instanceof HTMLElement) {
        return scopedContainer;
      }
    }

    return getPrimaryContentRoot();
  }

  function findDraftPostButton(root = document) {
    const candidates = [...root.querySelectorAll('button, [role="button"]')]
      .filter(node => {
        if (!(node instanceof HTMLElement)) return false;
        if (!isVisible(node) || isInsideBridgeUi(node)) return false;
        const label = getElementLabel(node);
        return isExactDraftPostButton(node) || isAllowedDraftPostLabel(label);
      })
      .map(node => {
        const label = getElementLabel(node);
        const className = typeof node.className === "string" ? node.className.toLowerCase() : "";
        let score = 0;

        if (isExactDraftPostButton(node)) score += 300;
        if (label === "post") score += 180;
        if (label === "post video") score += 170;
        if (label === "publish") score += 120;
        if (label.startsWith("post ")) score += 80;
        if (label.startsWith("publish ")) score += 60;
        if (className.includes("bg-token-bg-inverse")) score += 25;
        if (className.includes("rounded-full")) score += 15;
        if (className.includes("w-full")) score += 15;
        if (node.getAttribute("data-disabled") === "false") score += 20;
        if (node.closest('[role="dialog"], [aria-modal="true"]')) score += 25;
        if (node instanceof HTMLButtonElement && isButtonEnabled(node)) score += 10;

        return {
          node,
          score
        };
      })
      .filter(item => item.score > 0)
      .sort((a, b) => b.score - a.score);

    return candidates[0] ? candidates[0].node : null;
  }

  function findDraftPostConfirmButton(postButton, root = document) {
    const candidates = [...root.querySelectorAll('button, [role="button"]')]
      .filter(node => {
        if (!(node instanceof HTMLElement)) return false;
        if (node === postButton) return false;
        if (!isVisible(node) || isInsideBridgeUi(node)) return false;
        if (!node.closest('[role="dialog"], [aria-modal="true"]')) return false;
        return isAllowedDraftPostConfirmLabel(getElementLabel(node));
      })
      .map(node => {
        const label = getElementLabel(node);
        let score = 0;

        if (label === "post") score += 180;
        if (label === "post video") score += 170;
        if (label === "publish") score += 160;
        if (label.startsWith("post ")) score += 90;
        if (label.startsWith("publish ")) score += 80;
        if (node instanceof HTMLButtonElement && isButtonEnabled(node)) score += 10;

        return { node, score };
      })
      .filter(item => item.score > 0)
      .sort((a, b) => b.score - a.score);

    return candidates[0] ? candidates[0].node : null;
  }

  function findProfileDownloadAction(root = document) {
    const candidates = [...root.querySelectorAll('button, [role="menuitem"], [role="button"], a')]
      .filter(node => {
        if (!(node instanceof HTMLElement)) return false;
        if (!isVisible(node) || isInsideBridgeUi(node)) return false;
        return true;
      })
      .map(node => {
        const label = getElementLabel(node);
        let score = 0;

        if (label === "download video") score += 220;
        if (label === "download") score += 200;
        if (label.includes("download video")) score += 160;
        if (label.includes("download")) score += 100;
        if (node.closest('[role="menu"], [data-radix-popper-content-wrapper], [data-side], [data-radix-menu-content]')) score += 30;

        return { node, score };
      })
      .filter(item => item.score > 0)
      .sort((a, b) => b.score - a.score);

    return candidates[0] ? candidates[0].node : null;
  }

  function findVideoDeleteMenuButtons() {
    return findDeleteTargets().map(target => target.link);
  }

  function findDraftPostOpeners() {
    return findDraftPostTargets().map(target => target.opener);
  }

  function getActiveProfilePath() {
    if (deleteRun.active && deleteRun.profilePath) return deleteRun.profilePath;
    if (downloadRun.active && downloadRun.profilePath) return downloadRun.profilePath;
    return "/profile";
  }

  async function navigateBackToProfile() {
    if (isProfilePage()) return Promise.resolve(true);

    try {
      history.back();
    } catch (err) {
      // Ignore and rely on wait result below.
    }

    let returned = await waitFor(
      () => {
        if (isProfilePage()) return true;
        const expectedPath = getActiveProfilePath().split(/[?#]/)[0];
        return location.pathname === expectedPath;
      },
      { timeoutMs: 5000, intervalMs: 150 }
    );

    if (returned) return true;

    try {
      location.assign(getActiveProfilePath());
    } catch (err) {
      return false;
    }

    returned = await waitFor(
      () => {
        if (isProfilePage()) return true;
        const expectedPath = getActiveProfilePath().split(/[?#]/)[0];
        return location.pathname === expectedPath;
      },
      { timeoutMs: 5000, intervalMs: 150 }
    );

    return Boolean(returned);
  }

  async function navigateBackToDrafts() {
    if (isDraftsListPage()) return true;

    try {
      history.back();
    } catch (err) {
      // Ignore and use direct navigation fallback below.
    }

    let returned = await waitFor(() => isDraftsListPage(), { timeoutMs: 4000, intervalMs: 150 });
    if (returned) return true;

    try {
      location.assign(draftsPostRun.draftsPath || "/drafts");
    } catch (err) {
      return false;
    }

    returned = await waitFor(() => isDraftsListPage(), { timeoutMs: 5000, intervalMs: 150 });
    return Boolean(returned);
  }

  function findActionByPatterns(patterns, options = {}) {
    const {
      preferDialogs = false,
      preferMenus = false,
      root = document
    } = options;

    const candidates = [...root.querySelectorAll('button, [role="menuitem"], [role="button"]')]
      .filter(node => {
        if (!(node instanceof HTMLElement)) return false;
        if (!isVisible(node) || isInsideBridgeUi(node)) return false;
        return true;
      })
      .map(node => {
        const label = getElementLabel(node);
        let score = 0;

        patterns.forEach(pattern => {
          if (label.includes(pattern)) {
            score += pattern.length * 2;
          }
        });

        if (preferDialogs && node.closest('[role="dialog"], [aria-modal="true"]')) score += 25;
        if (preferMenus && node.closest('[role="menu"], [data-radix-popper-content-wrapper], [data-side], [data-radix-menu-content]')) score += 25;

        return { node, score };
      })
      .filter(item => item.score > 0)
      .sort((a, b) => b.score - a.score);

    return candidates[0] ? candidates[0].node : null;
  }

  function waitFor(fn, options = {}) {
    const timeoutMs = options.timeoutMs || 4000;
    const intervalMs = options.intervalMs || 200;
    const startedAt = Date.now();

    return new Promise(resolve => {
      const tick = () => {
        const result = fn();
        if (result) {
          resolve(result);
          return;
        }

        if (Date.now() - startedAt >= timeoutMs) {
          resolve(null);
          return;
        }

        setTimeout(tick, intervalMs);
      };

      tick();
    });
  }

  function createLocalRequestId(prefix) {
    return `${prefix}-${Date.now()}-${Math.random().toString(36).slice(2, 10)}`;
  }

  function waitForWindowMessage(match, timeoutMs) {
    return new Promise(resolve => {
      let settled = false;

      const finish = result => {
        if (settled) return;
        settled = true;
        clearTimeout(timer);
        window.removeEventListener("message", onMessage);
        resolve(result);
      };

      const onMessage = event => {
        const result = match(event);
        if (result) {
          finish(result);
        }
      };

      const timer = setTimeout(() => {
        finish(null);
      }, timeoutMs);

      window.addEventListener("message", onMessage);
    });
  }

  function postDownloadObserverRequest(action, payload = {}) {
    pageWindow.postMessage({
      bridge: DOWNLOAD_OBSERVER_BRIDGE_NAME,
      type: DOWNLOAD_OBSERVER_REQUEST_TYPE,
      action,
      sentAt: Date.now(),
      ...payload
    }, location.origin);
  }

  function waitForDownloadObserverEvent(requestId, expectedEvents, timeoutMs) {
    return waitForWindowMessage(event => {
      const data = event.data;
      if (!data || data.bridge !== DOWNLOAD_OBSERVER_BRIDGE_NAME) return null;
      if (data.type !== DOWNLOAD_OBSERVER_EVENT_TYPE) return null;
      if (requestId && data.requestId !== requestId) return null;
      if (expectedEvents && expectedEvents.length && !expectedEvents.includes(data.event)) return null;
      return data;
    }, timeoutMs);
  }

  async function armBrowserDownloadWatch(postPath) {
    const requestId = createLocalRequestId("download-watch");
    const responsePromise = waitForDownloadObserverEvent(
      requestId,
      ["watch_armed", "watch_arm_failed"],
      DOWNLOAD_OBSERVER_ARM_TIMEOUT_MS
    );

    postDownloadObserverRequest("watch_download", {
      requestId,
      timeoutMs: DOWNLOAD_OBSERVER_START_TIMEOUT_MS,
      postPath,
      pageHref: location.href
    });

    const response = await responsePromise;
    if (!response || response.event !== "watch_armed") {
      return null;
    }

    return requestId;
  }

  function cancelBrowserDownloadWatch(requestId) {
    if (!requestId) return;

    postDownloadObserverRequest("cancel_watch", {
      requestId
    });
  }

  function waitForBrowserDownloadStart(requestId) {
    if (!requestId) return Promise.resolve(null);

    return waitForDownloadObserverEvent(
      requestId,
      ["download_started", "download_timeout"],
      DOWNLOAD_OBSERVER_START_TIMEOUT_MS + 1000
    );
  }

  function getDraftPostingStopMessage(base) {
    const skippedCount = draftsPostRun.skippedKeys.size;
    return skippedCount
      ? `${base} Skipped ${skippedCount} problematic drafts.`
      : base;
  }

  function getProfileRunStopMessage(base, skippedCount) {
    return skippedCount
      ? `${base} Skipped ${skippedCount} problematic videos.`
      : base;
  }

  function getDownloadRateLimitBackoffMs() {
    const index = Math.min(
      Math.max(downloadRun.rateLimitStreak - 1, 0),
      DOWNLOAD_RATE_LIMIT_BACKOFF_MS.length - 1
    );
    return DOWNLOAD_RATE_LIMIT_BACKOFF_MS[index];
  }

  async function ensureProfileDeleteTargetsAvailable(token) {
    let targets = findPendingDeleteTargets();
    if (targets.length) return true;
    if (!deleteRun.deleteAll) return false;

    async function scanFromCurrentPosition(prefix, attempts) {
      for (let attempt = 0; attempt < attempts; attempt += 1) {
        if (!deleteRun.active || token !== deleteRun.token || !isProfilePage()) return false;

        state.deleteStatus = `${prefix} ${attempt + 1}/${attempts}`;
        renderDebug();

        const startY = window.scrollY;
        const maxScrollY = Math.max(0, document.documentElement.scrollHeight - window.innerHeight);
        const nextY = Math.min(
          maxScrollY,
          startY + Math.max(360, Math.floor(window.innerHeight * 0.9))
        );

        if (nextY === startY) {
          await wait(1100);
          targets = findPendingDeleteTargets();
          if (targets.length) return true;
          break;
        }

        scrollWindowTo(nextY);
        await wait(1100);

        targets = findPendingDeleteTargets();
        if (targets.length) return true;
      }

      return false;
    }

    const foundFromCurrentPosition = await scanFromCurrentPosition("Delete all: searching for more videos...", 10);
    if (foundFromCurrentPosition) return true;

    if (!deleteRun.active || token !== deleteRun.token || !isProfilePage()) return false;

    if (window.scrollY > 0) {
      state.deleteStatus = "Delete all: rechecking from the top...";
      renderDebug();
      scrollWindowTo(0);
      await wait(1100);

      targets = findPendingDeleteTargets();
      if (targets.length) return true;

      return scanFromCurrentPosition("Delete all: scanning again...", 12);
    }

    return false;
  }

  async function ensureProfileDownloadTargetsAvailable(token) {
    let targets = findProfileDownloadTargets();
    if (targets.length) return true;
    if (!downloadRun.downloadAll) return false;

    async function scanFromCurrentPosition(prefix, attempts) {
      for (let attempt = 0; attempt < attempts; attempt += 1) {
        if (!downloadRun.active || token !== downloadRun.token || !isProfilePage()) return false;

        state.downloadStatus = `${prefix} ${attempt + 1}/${attempts}`;
        renderDebug();

        const startY = window.scrollY;
        const maxScrollY = Math.max(0, document.documentElement.scrollHeight - window.innerHeight);
        const nextY = Math.min(
          maxScrollY,
          startY + Math.max(360, Math.floor(window.innerHeight * 0.9))
        );

        if (nextY === startY) {
          await wait(1100);
          targets = findProfileDownloadTargets();
          if (targets.length) return true;
          break;
        }

        scrollWindowTo(nextY);
        await wait(1100);

        targets = findProfileDownloadTargets();
        if (targets.length) return true;
      }

      return false;
    }

    const foundFromCurrentPosition = await scanFromCurrentPosition("Download all: searching for more videos...", 10);
    if (foundFromCurrentPosition) return true;

    if (!downloadRun.active || token !== downloadRun.token || !isProfilePage()) return false;

    if (window.scrollY > 0) {
      state.downloadStatus = "Download all: rechecking from the top...";
      renderDebug();
      scrollWindowTo(0);
      await wait(1100);

      targets = findProfileDownloadTargets();
      if (targets.length) return true;

      return scanFromCurrentPosition("Download all: scanning again...", 12);
    }

    return false;
  }

  async function ensureDraftPostTargetsAvailable(token) {
    let targets = findPendingDraftPostTargets();
    if (targets.length) return true;

    async function scanFromCurrentPosition(prefix, attempts) {
      for (let attempt = 0; attempt < attempts; attempt += 1) {
        if (!draftsPostRun.active || token !== draftsPostRun.token || !isDraftsListPage()) return false;

        state.draftsPostStatus = `${prefix} ${attempt + 1}/${attempts}`;
        renderDebug();

        const startY = window.scrollY;
        const maxScrollY = Math.max(0, document.documentElement.scrollHeight - window.innerHeight);
        const nextY = Math.min(
          maxScrollY,
          startY + Math.max(360, Math.floor(window.innerHeight * 0.9))
        );

        if (nextY === startY) {
          await wait(1100);
          targets = findPendingDraftPostTargets();
          if (targets.length) return true;
          break;
        }

        scrollWindowTo(nextY);
        await wait(1100);

        targets = findPendingDraftPostTargets();
        if (targets.length) return true;
      }

      return false;
    }

    const foundFromCurrentPosition = await scanFromCurrentPosition("Searching for more drafts...", 10);
    if (foundFromCurrentPosition) return true;

    if (!draftsPostRun.active || token !== draftsPostRun.token || !isDraftsListPage()) return false;

    if (window.scrollY > 0) {
      state.draftsPostStatus = "Rechecking drafts from the top...";
      renderDebug();
      scrollWindowTo(0);
      await wait(1100);

      targets = findPendingDraftPostTargets();
      if (targets.length) return true;

      return scanFromCurrentPosition("Scanning drafts again...", 12);
    }

    return false;
  }

  function stopProfileDelete(message) {
    deleteRun.active = false;
    deleteRun.targetCount = 0;
    deleteRun.deletedCount = 0;
    deleteRun.token += 1;
    deleteRun.deleteAll = false;
    deleteRun.skippedPaths.clear();
    state.deleteStatus = message || "Profile delete idle.";
    renderDebug();

    if (message) {
      showToast(message);
    }
  }

  function stopProfileDownload(message) {
    downloadRun.active = false;
    downloadRun.targetCount = 0;
    downloadRun.downloadedCount = 0;
    downloadRun.token += 1;
    downloadRun.downloadAll = false;
    downloadRun.completedPaths.clear();
    downloadRun.batchDeletePaths = [];
    downloadRun.skippedPaths.clear();
    downloadRun.deferredSkippedPaths.clear();
    downloadRun.retryingSkipped = false;
    downloadRun.rateLimitStreak = 0;
    clearDownloadResumeState();
    state.downloadStatus = message || "Profile download idle.";
    renderDebug();

    if (message) {
      showToast(message);
    }
  }

  function stopDraftPosting(message) {
    draftsPostRun.active = false;
    draftsPostRun.targetCount = 0;
    draftsPostRun.postedCount = 0;
    draftsPostRun.token += 1;
    draftsPostRun.postAll = false;
    draftsPostRun.completedKeys.clear();
    draftsPostRun.skippedKeys.clear();
    state.draftsPostStatus = message || "Draft posting idle.";
    renderDebug();

    if (message) {
      showToast(message);
    }
  }

  async function deleteOneProfileVideo(token) {
    if (!deleteRun.active || token !== deleteRun.token) return "failed";
    if (!isProfilePage()) {
      const returnedToProfile = await navigateBackToProfile();
      if (!returnedToProfile || !deleteRun.active || token !== deleteRun.token) {
        state.deleteStatus = "Open /profile to use video deletion.";
        renderDebug();
        return "failed";
      }
    }

    const targets = findPendingDeleteTargets();
    const beforeCount = targets.length;
    if (!beforeCount) {
      state.deleteStatus = deleteRun.deleteAll
        ? "Visible videos changed. Retrying..."
        : "No visible video candidates found on /profile.";
      renderDebug();
      return deleteRun.deleteAll ? "retry" : "failed";
    }

    const target = targets[0];
    const targetVideo = target.video;
    const targetLink = target.link;
    const targetPath = target.path;
    const targetIdentity = getVideoIdentity(targetVideo);

    function skipOrFail(reason) {
      if (deleteRun.deleteAll && targetPath) {
        deleteRun.skippedPaths.add(targetPath);
        state.deleteStatus = `${reason} Skipping this video.`;
        renderDebug();
        return "skipped";
      }

      state.deleteStatus = reason;
      renderDebug();
      return "failed";
    }

    clickElement(targetLink);

    const openedPost = await waitFor(
      () => isPostPage() && location.pathname === targetPath,
      { timeoutMs: 5000, intervalMs: 150 }
    );

    if (!openedPost || !deleteRun.active || token !== deleteRun.token) {
      return skipOrFail("Post page did not open from /profile.");
    }

    const menuButton = await waitFor(
      () => findPostPageMenuButton(),
      { timeoutMs: 4000, intervalMs: 150 }
    );

    if (!menuButton || !deleteRun.active || token !== deleteRun.token) {
      return skipOrFail("Post menu button was not found.");
    }

    const menuRootsBeforeOpen = getVisibleMenuRoots();
    clickElement(menuButton);

    const menuRoot = await waitFor(
      () => {
        const currentRoots = getVisibleMenuRoots();
        return findNewVisibleRoot(menuRootsBeforeOpen, currentRoots)
          || (menuButton.getAttribute("aria-expanded") === "true" ? currentRoots[0] || null : null);
      },
      { timeoutMs: 2500, intervalMs: 150 }
    );

    if (!menuRoot || !deleteRun.active || token !== deleteRun.token) {
      return skipOrFail("Post menu did not open.");
    }

    const deleteAction = await waitFor(
      () => findActionByPatterns(DELETE_MENU_PATTERNS, { preferMenus: true, root: menuRoot }),
      { timeoutMs: 3000, intervalMs: 150 }
    );

    if (!deleteAction || !deleteRun.active || token !== deleteRun.token) {
      return skipOrFail("Delete action was not found.");
    }

    const dialogRootsBeforeOpen = getVisibleDialogRoots();
    clickElement(deleteAction);

    const confirmRoot = await waitFor(
      () => findNewVisibleRoot(dialogRootsBeforeOpen, getVisibleDialogRoots()),
      { timeoutMs: 2500, intervalMs: 150 }
    );

    const confirmAction = confirmRoot
      ? await waitFor(
        () => findActionByPatterns(DELETE_CONFIRM_PATTERNS, { preferDialogs: true, root: confirmRoot }),
        { timeoutMs: 2500, intervalMs: 150 }
      )
      : null;

    if (confirmAction && confirmAction !== deleteAction) {
      clickElement(confirmAction);
    }

    const deletionConfirmed = await waitFor(
      () => {
        if (location.pathname !== targetPath) return true;
        if (!targetIdentity) return false;

        const currentVideos = [...document.querySelectorAll("video")]
          .filter(video => video instanceof HTMLVideoElement);

        return !currentVideos.some(video => getVideoIdentity(video) === targetIdentity);
      },
      { timeoutMs: 8000, intervalMs: 250 }
    );

    if (!deletionConfirmed) {
      return skipOrFail("Post did not change after delete attempt.");
    }

    const returnedToProfile = await navigateBackToProfile();
    if (!returnedToProfile || !deleteRun.active || token !== deleteRun.token) {
      return skipOrFail("Deleted post, but failed to return to /profile.");
    }

    return "success";
  }

  async function runProfileDelete(token) {
    while (
      deleteRun.active &&
      token === deleteRun.token &&
      (deleteRun.deleteAll || deleteRun.deletedCount < deleteRun.targetCount)
    ) {
      const hasTargets = await ensureProfileDeleteTargetsAvailable(token);
      if (!hasTargets || !deleteRun.active || token !== deleteRun.token) {
        if (deleteRun.active && token === deleteRun.token) {
          stopProfileDelete(
            deleteRun.deleteAll
              ? getProfileRunStopMessage(`Deleted all videos found (${deleteRun.deletedCount}).`, deleteRun.skippedPaths.size)
              : `Stopped after deleting ${deleteRun.deletedCount} videos.`
          );
        }
        return;
      }

      state.deleteStatus = deleteRun.deleteAll
        ? `Deleting all videos... deleted ${deleteRun.deletedCount} so far.`
        : `Deleting ${deleteRun.deletedCount + 1}/${deleteRun.targetCount}...`;
      renderDebug();

      const result = await deleteOneProfileVideo(token);
      if (result === "skipped") {
        await wait(700);
        continue;
      }

      if (result === "retry") {
        await wait(700);
        continue;
      }

      if (result !== "success" || !deleteRun.active || token !== deleteRun.token) {
        if (deleteRun.active && token === deleteRun.token) {
          stopProfileDelete(getProfileRunStopMessage(`Stopped after deleting ${deleteRun.deletedCount} videos.`, deleteRun.skippedPaths.size));
        }
        return;
      }

      deleteRun.deletedCount += 1;
      state.deleteStatus = `Deleted ${deleteRun.deletedCount}/${deleteRun.targetCount} videos.`;
      if (deleteRun.deleteAll) {
        state.deleteStatus = `Deleted ${deleteRun.deletedCount} videos so far.`;
      }
      renderDebug();
      await wait(900);
    }

    if (deleteRun.active && token === deleteRun.token) {
      stopProfileDelete(
        deleteRun.deleteAll
          ? getProfileRunStopMessage(`Deleted all videos found (${deleteRun.deletedCount}).`, deleteRun.skippedPaths.size)
          : `Deleted ${deleteRun.deletedCount} videos.`
      );
    }
  }

  async function deleteDownloadedProfileVideo(targetPath, token) {
    if (!downloadRun.active || token !== downloadRun.token) return false;

    if (!isProfilePage()) {
      const returnedToProfile = await navigateBackToProfile();
      if (!returnedToProfile || !downloadRun.active || token !== downloadRun.token) {
        state.downloadStatus = "Open /profile to continue batch delete after download.";
        renderDebug();
        return false;
      }
    }

    scrollWindowTo(0);
    await wait(700);

    const target = await waitFor(
      () => findDeleteTargets().find(item => item.path === targetPath) || null,
      { timeoutMs: 3000, intervalMs: 150 }
    );

    if (!target || !downloadRun.active || token !== downloadRun.token) {
      state.downloadStatus = `Downloaded video is no longer visible for delete: ${targetPath}`;
      renderDebug();
      return false;
    }

    const targetIdentity = getVideoIdentity(target.video);
    clickElement(target.link);

    const openedPost = await waitFor(
      () => isPostPage() && location.pathname === targetPath,
      { timeoutMs: 5000, intervalMs: 150 }
    );

    if (!openedPost || !downloadRun.active || token !== downloadRun.token) {
      state.downloadStatus = `Downloaded video post did not open for delete: ${targetPath}`;
      renderDebug();
      return false;
    }

    const menuButton = await waitFor(
      () => findPostPageMenuButton(),
      { timeoutMs: 4000, intervalMs: 150 }
    );

    if (!menuButton || !downloadRun.active || token !== downloadRun.token) {
      state.downloadStatus = "Downloaded video delete menu button was not found.";
      renderDebug();
      return false;
    }

    const menuRootsBeforeOpen = getVisibleMenuRoots();
    clickElement(menuButton);

    const menuRoot = await waitFor(
      () => {
        const currentRoots = getVisibleMenuRoots();
        return findNewVisibleRoot(menuRootsBeforeOpen, currentRoots)
          || (menuButton.getAttribute("aria-expanded") === "true" ? currentRoots[0] || null : null);
      },
      { timeoutMs: 2500, intervalMs: 150 }
    );

    if (!menuRoot || !downloadRun.active || token !== downloadRun.token) {
      state.downloadStatus = "Downloaded video delete menu did not open.";
      renderDebug();
      return false;
    }

    const deleteAction = await waitFor(
      () => findActionByPatterns(DELETE_MENU_PATTERNS, { preferMenus: true, root: menuRoot }),
      { timeoutMs: 3000, intervalMs: 150 }
    );

    if (!deleteAction || !downloadRun.active || token !== downloadRun.token) {
      state.downloadStatus = "Downloaded video delete action was not found.";
      renderDebug();
      return false;
    }

    const dialogRootsBeforeOpen = getVisibleDialogRoots();
    clickElement(deleteAction);

    const confirmRoot = await waitFor(
      () => findNewVisibleRoot(dialogRootsBeforeOpen, getVisibleDialogRoots()),
      { timeoutMs: 2500, intervalMs: 150 }
    );

    const confirmAction = confirmRoot
      ? await waitFor(
        () => findActionByPatterns(DELETE_CONFIRM_PATTERNS, { preferDialogs: true, root: confirmRoot }),
        { timeoutMs: 2500, intervalMs: 150 }
      )
      : null;

    if (confirmAction && confirmAction !== deleteAction) {
      clickElement(confirmAction);
    }

    const deletionConfirmed = await waitFor(
      () => {
        if (location.pathname !== targetPath) return true;
        if (!targetIdentity) return false;

        const currentVideos = [...document.querySelectorAll("video")]
          .filter(video => video instanceof HTMLVideoElement);

        return !currentVideos.some(video => getVideoIdentity(video) === targetIdentity);
      },
      { timeoutMs: 8000, intervalMs: 250 }
    );

    if (!deletionConfirmed) {
      state.downloadStatus = `Downloaded video did not change after delete attempt: ${targetPath}`;
      renderDebug();
      return false;
    }

    const returnedToProfile = await navigateBackToProfile();
    if (!returnedToProfile || !downloadRun.active || token !== downloadRun.token) {
      state.downloadStatus = "Deleted downloaded video, but failed to return to /profile.";
      renderDebug();
      return false;
    }

    return true;
  }

  async function deleteDownloadedBatch(token) {
    const batchPaths = [...new Set(downloadRun.batchDeletePaths.filter(Boolean))];
    if (!batchPaths.length) return true;

    for (let index = 0; index < batchPaths.length; index += 1) {
      if (!downloadRun.active || token !== downloadRun.token) return false;

      state.downloadStatus = `Download all: deleting downloaded videos ${index + 1}/${batchPaths.length}...`;
      renderDebug();

      const deleted = await deleteDownloadedProfileVideo(batchPaths[index], token);
      if (!deleted || !downloadRun.active || token !== downloadRun.token) {
        return false;
      }

      await wait(900);
    }

    const deletedPaths = new Set(batchPaths);
    downloadRun.batchDeletePaths = downloadRun.batchDeletePaths.filter(path => !deletedPaths.has(path));
    state.downloadStatus = `Deleted ${batchPaths.length} downloaded videos. Continuing download all...`;
    renderDebug();
    return true;
  }

  async function downloadOneProfileVideo(token) {
    if (!downloadRun.active || token !== downloadRun.token) return "failed";
    if (!isProfilePage()) {
      const returnedToProfile = await navigateBackToProfile();
      if (!returnedToProfile || !downloadRun.active || token !== downloadRun.token) {
        state.downloadStatus = "Open /profile to use video download.";
        renderDebug();
        return "failed";
      }
    }

    const targets = findProfileDownloadTargets();
    const beforeCount = targets.length;
    if (!beforeCount) {
      state.downloadStatus = downloadRun.downloadAll
        ? "Visible videos changed. Retrying..."
        : "No new visible video candidates found on /profile.";
      renderDebug();
      return downloadRun.downloadAll ? "retry" : "failed";
    }

    const target = targets[0];
    const targetLink = target.link;
    const targetPath = target.path;
    let downloadWatchRequestId = "";

    function skipOrFail(reason) {
      cancelBrowserDownloadWatch(downloadWatchRequestId);

      if (downloadRun.downloadAll && targetPath) {
        if (downloadRun.retryingSkipped) {
          downloadRun.deferredSkippedPaths.delete(targetPath);
          downloadRun.skippedPaths.add(targetPath);
          state.downloadStatus = `${reason} Skipping this video for this run.`;
        } else {
          downloadRun.deferredSkippedPaths.add(targetPath);
          state.downloadStatus = `${reason} Will retry this video after the main pass.`;
        }
        renderDebug();
        return "skipped";
      }

      state.downloadStatus = reason;
      renderDebug();
      return "failed";
    }

    clickElement(targetLink);

    const openedPost = await waitFor(
      () => isPostPage() && location.pathname === targetPath,
      { timeoutMs: 5000, intervalMs: 150 }
    );

    if (!openedPost || !downloadRun.active || token !== downloadRun.token) {
      return skipOrFail("Post page did not open from /profile.");
    }

    const menuButton = await waitFor(
      () => findPostPageMenuButton(),
      { timeoutMs: 4000, intervalMs: 150 }
    );

    if (!menuButton || !downloadRun.active || token !== downloadRun.token) {
      return skipOrFail("Post menu button was not found.");
    }

    const menuRootsBeforeOpen = getVisibleMenuRoots();
    clickElement(menuButton);

    const menuRoot = await waitFor(
      () => {
        const currentRoots = getVisibleMenuRoots();
        return findNewVisibleRoot(menuRootsBeforeOpen, currentRoots)
          || (menuButton.getAttribute("aria-expanded") === "true" ? currentRoots[0] || null : null);
      },
      { timeoutMs: 2500, intervalMs: 150 }
    );

    if (!menuRoot || !downloadRun.active || token !== downloadRun.token) {
      return skipOrFail("Post menu did not open.");
    }

    const downloadAction = await waitFor(
      () => findProfileDownloadAction(menuRoot),
      { timeoutMs: 3000, intervalMs: 150 }
    );

    if (!downloadAction || !downloadRun.active || token !== downloadRun.token) {
      return skipOrFail("Download action was not found.");
    }

    const existingRateLimitMessages = getStatusMessages(DOWNLOAD_RATE_LIMIT_PATTERNS);
    downloadWatchRequestId = await armBrowserDownloadWatch(targetPath);
    const downloadStartPromise = downloadWatchRequestId
      ? waitForBrowserDownloadStart(downloadWatchRequestId)
      : Promise.resolve(null);

    state.downloadStatus = downloadWatchRequestId
      ? "Clicking Download and waiting for browser confirmation..."
      : "Clicking Download without extension confirmation...";
    renderDebug();
    clickElement(downloadAction);

    const rateLimitMessage = await waitFor(
      () => {
        const currentMessages = getStatusMessages(DOWNLOAD_RATE_LIMIT_PATTERNS);
        if (!currentMessages.length) return null;

        if (!existingRateLimitMessages.length) {
          return currentMessages[0];
        }

        return currentMessages.find(message => !existingRateLimitMessages.includes(message))
          || null;
      },
      { timeoutMs: DOWNLOAD_CONFIRM_WAIT_MS, intervalMs: 150 }
    );

    if (rateLimitMessage && downloadRun.active && token === downloadRun.token) {
      cancelBrowserDownloadWatch(downloadWatchRequestId);
      downloadRun.rateLimitStreak += 1;
      const backoffMs = getDownloadRateLimitBackoffMs();
      const backoffSeconds = Math.ceil(backoffMs / 1000);

      state.downloadStatus = `Download rate limited. Waiting ${backoffSeconds}s before retrying this video.`;
      renderDebug();

      const returnedAfterLimit = await navigateBackToProfile();
      if (!returnedAfterLimit || !downloadRun.active || token !== downloadRun.token) {
        return skipOrFail("Download rate limited, but failed to return to /profile.");
      }

      await wait(backoffMs);
      return "retry";
    }

    if (downloadWatchRequestId) {
      const downloadEvent = await downloadStartPromise;
      if (!downloadRun.active || token !== downloadRun.token) {
        cancelBrowserDownloadWatch(downloadWatchRequestId);
        return "failed";
      }

      if (!downloadEvent || downloadEvent.event !== "download_started") {
        const returnedAfterTimeout = await navigateBackToProfile();
        if (!returnedAfterTimeout || !downloadRun.active || token !== downloadRun.token) {
          return skipOrFail("Browser download watch timed out and failed to return to /profile.");
        }

        return skipOrFail(downloadEvent && downloadEvent.reason
          ? `Browser did not start the download. ${downloadEvent.reason}`
          : "Browser did not start the download.");
      }

      state.downloadStatus = downloadEvent.filename
        ? `Browser download started: ${downloadEvent.filename}`
        : "Browser download started.";
      renderDebug();
    }

    const returnedToProfile = await navigateBackToProfile();
    if (!returnedToProfile || !downloadRun.active || token !== downloadRun.token) {
      return skipOrFail("Downloaded video, but failed to return to /profile.");
    }

    if (!downloadWatchRequestId) {
      const lateRateLimitMessage = getStatusMessage(DOWNLOAD_RATE_LIMIT_PATTERNS);
      if (lateRateLimitMessage && downloadRun.active && token === downloadRun.token) {
        downloadRun.rateLimitStreak += 1;
        const backoffMs = getDownloadRateLimitBackoffMs();
        const backoffSeconds = Math.ceil(backoffMs / 1000);

        state.downloadStatus = `Download rate limited after return. Waiting ${backoffSeconds}s before retrying this video.`;
        renderDebug();
        await wait(backoffMs);
        return "retry";
      }
    }

    downloadRun.rateLimitStreak = 0;
    downloadRun.completedPaths.add(targetPath);
    if (downloadRun.downloadAll) {
      downloadRun.deferredSkippedPaths.delete(targetPath);
      downloadRun.batchDeletePaths.push(targetPath);
    }
    return "success";
  }

  async function runProfileDownload(token) {
    while (
      downloadRun.active &&
      token === downloadRun.token &&
      (downloadRun.downloadAll || downloadRun.downloadedCount < downloadRun.targetCount)
    ) {
      const hasTargets = await ensureProfileDownloadTargetsAvailable(token);
      if (!hasTargets || !downloadRun.active || token !== downloadRun.token) {
        if (downloadRun.active && token === downloadRun.token) {
          if (
            downloadRun.downloadAll &&
            !downloadRun.retryingSkipped &&
            downloadRun.deferredSkippedPaths.size
          ) {
            if (downloadRun.batchDeletePaths.length) {
              const deletedRemainingBatch = await deleteDownloadedBatch(token);
              if (!deletedRemainingBatch || !downloadRun.active || token !== downloadRun.token) {
                stopProfileDownload(`Stopped after downloading ${downloadRun.downloadedCount} videos.`);
                return;
              }
            }

            downloadRun.retryingSkipped = true;
            state.downloadStatus = `Retrying ${downloadRun.deferredSkippedPaths.size} skipped videos...`;
            renderDebug();
            scrollWindowTo(0);
            await wait(1100);
            continue;
          }

          if (downloadRun.retryingSkipped && downloadRun.deferredSkippedPaths.size) {
            downloadRun.deferredSkippedPaths.forEach(path => {
              downloadRun.skippedPaths.add(path);
            });
            downloadRun.deferredSkippedPaths.clear();
          }

          if (downloadRun.downloadAll && downloadRun.batchDeletePaths.length) {
            const deletedRemainingBatch = await deleteDownloadedBatch(token);
            if (!deletedRemainingBatch || !downloadRun.active || token !== downloadRun.token) {
              stopProfileDownload(`Stopped after downloading ${downloadRun.downloadedCount} videos.`);
              return;
            }
          }

          stopProfileDownload(
            downloadRun.downloadAll
              ? getProfileRunStopMessage(`Downloaded all videos found (${downloadRun.downloadedCount}).`, downloadRun.skippedPaths.size)
              : `Stopped after downloading ${downloadRun.downloadedCount} videos.`
          );
        }
        return;
      }

      state.downloadStatus = downloadRun.downloadAll
        ? (
          downloadRun.retryingSkipped
            ? `Retrying skipped videos... downloaded ${downloadRun.downloadedCount} so far.`
            : `Downloading all videos... downloaded ${downloadRun.downloadedCount} so far.`
        )
        : `Downloading ${downloadRun.downloadedCount + 1}/${downloadRun.targetCount}...`;
      renderDebug();

      const result = await downloadOneProfileVideo(token);
      if (result === "skipped") {
        await wait(700);
        continue;
      }

      if (result === "retry") {
        await wait(700);
        continue;
      }

      if (result !== "success" || !downloadRun.active || token !== downloadRun.token) {
        if (downloadRun.active && token === downloadRun.token) {
          stopProfileDownload(getProfileRunStopMessage(`Stopped after downloading ${downloadRun.downloadedCount} videos.`, downloadRun.skippedPaths.size));
        }
        return;
      }

      downloadRun.downloadedCount += 1;
      state.downloadStatus = downloadRun.downloadAll
        ? `Downloaded ${downloadRun.downloadedCount} videos so far.`
        : `Downloaded ${downloadRun.downloadedCount}/${downloadRun.targetCount} videos.`;
      renderDebug();

      const shouldDeleteBatch =
        downloadRun.downloadAll &&
        downloadRun.batchDeletePaths.length >= DOWNLOAD_BATCH_PAUSE_EVERY;

      if (shouldDeleteBatch) {
        const deletedBatch = await deleteDownloadedBatch(token);
        if (!deletedBatch || !downloadRun.active || token !== downloadRun.token) {
          if (downloadRun.active && token === downloadRun.token) {
            stopProfileDownload(`Stopped after downloading ${downloadRun.downloadedCount} videos.`);
          }
          return;
        }
      }

      await wait(DOWNLOAD_SUCCESS_DELAY_MS);
    }

    if (downloadRun.active && token === downloadRun.token) {
      stopProfileDownload(
        downloadRun.downloadAll
          ? getProfileRunStopMessage(`Downloaded all videos found (${downloadRun.downloadedCount}).`, downloadRun.skippedPaths.size)
          : `Downloaded ${downloadRun.downloadedCount} videos.`
      );
    }
  }

  async function postOneDraft(token) {
    if (!draftsPostRun.active || token !== draftsPostRun.token) return "failed";
    if (!isDraftsListPage()) {
      const returnedToDrafts = await navigateBackToDrafts();
      if (!returnedToDrafts || !draftsPostRun.active || token !== draftsPostRun.token) {
        state.draftsPostStatus = "Open /drafts to use draft posting.";
        renderDebug();
        return "failed";
      }
    }

    const targets = findPendingDraftPostTargets();
    const beforeCount = targets.length;
    if (!beforeCount) {
      state.draftsPostStatus = draftsPostRun.postAll
        ? "Visible drafts changed. Retrying..."
        : "No visible draft candidates found on /drafts.";
      renderDebug();
      return draftsPostRun.postAll ? "retry" : "failed";
    }

    const target = targets[0];
    const targetVideo = target.video;
    const targetOpener = target.opener;
    const targetHref = target.href;
    const targetIdentity = getVideoIdentity(targetVideo);
    const targetKey = getDraftTargetKey(target);

    function skipOrFail(reason) {
      if (draftsPostRun.postAll && targetKey) {
        draftsPostRun.skippedKeys.add(targetKey);
        state.draftsPostStatus = `${reason} Skipping this draft.`;
        renderDebug();
        return "skipped";
      }

      state.draftsPostStatus = reason;
      renderDebug();
      return "failed";
    }

    const dialogRootsBeforeOpen = getVisibleDialogRoots();
    clickElement(targetOpener);

    const draftActionRoot = await waitFor(
      () => {
        const dialogRoot = findNewVisibleRoot(dialogRootsBeforeOpen, getVisibleDialogRoots());
        if (dialogRoot) return dialogRoot;

        const scopedRoot = getDraftActionRoot(target);
        return findDraftPostButton(scopedRoot) ? scopedRoot : null;
      },
      { timeoutMs: 5000, intervalMs: 150 }
    );

    const postButton = draftActionRoot
      ? await waitFor(
        () => findDraftPostButton(draftActionRoot),
        { timeoutMs: 5000, intervalMs: 150 }
      )
      : null;

    if (!postButton || !draftsPostRun.active || token !== draftsPostRun.token) {
      return skipOrFail("Draft Post button was not found.");
    }

    state.draftsPostStatus = "Draft opened. Clicking Post...";
    renderDebug();
    const confirmDialogRootsBeforeOpen = getVisibleDialogRoots();
    clickElement(postButton);

    const confirmRoot = await waitFor(
      () => {
        const dialogRoot = findNewVisibleRoot(confirmDialogRootsBeforeOpen, getVisibleDialogRoots());
        if (dialogRoot) return dialogRoot;

        return draftActionRoot instanceof HTMLElement &&
          draftActionRoot.matches('[role="dialog"], [aria-modal="true"]')
          ? draftActionRoot
          : null;
      },
      { timeoutMs: 2000, intervalMs: 150 }
    );

    const confirmAction = confirmRoot
      ? await waitFor(
        () => findDraftPostConfirmButton(postButton, confirmRoot),
        { timeoutMs: 2000, intervalMs: 150 }
      )
      : null;

    if (confirmAction && confirmAction !== postButton) {
      clickElement(confirmAction);
    }

    const posted = await waitFor(
      () => {
        if (!postButton.isConnected || !isVisible(postButton)) return true;
        if (!getElementLabel(postButton).includes("post")) return true;

        if (isDraftsListPage()) {
          const currentTargets = findDraftPostTargets();
          if (currentTargets.length < beforeCount) return true;
          if (targetHref && !currentTargets.some(item => item.href === targetHref)) return true;
          if (targetIdentity && !currentTargets.some(item => getVideoIdentity(item.video) === targetIdentity)) return true;
        }

        return false;
      },
      { timeoutMs: 8000, intervalMs: 250 }
    );

    if (!isDraftsListPage()) {
      const returnedToDrafts = await navigateBackToDrafts();
      if (!returnedToDrafts || !draftsPostRun.active || token !== draftsPostRun.token) {
        return skipOrFail("Posted draft, but failed to return to /drafts.");
      }
    }

    if (!posted) {
      const currentTargets = findPendingDraftPostTargets();
      const removed = targetHref
        ? !currentTargets.some(item => item.href === targetHref)
        : !currentTargets.some(item => getVideoIdentity(item.video) === targetIdentity);

      if (!removed) {
        return skipOrFail("Draft did not change after post attempt.");
      }
    }

    if (targetKey) {
      draftsPostRun.completedKeys.add(targetKey);
    }

    return "success";
  }

  async function runDraftPosting(token) {
    while (
      draftsPostRun.active &&
      token === draftsPostRun.token &&
      (draftsPostRun.postAll || draftsPostRun.postedCount < draftsPostRun.targetCount)
    ) {
      const hasTargets = await ensureDraftPostTargetsAvailable(token);
      if (!hasTargets || !draftsPostRun.active || token !== draftsPostRun.token) {
        if (draftsPostRun.active && token === draftsPostRun.token) {
          stopDraftPosting(
            draftsPostRun.postAll
              ? getDraftPostingStopMessage(`Posted all drafts found (${draftsPostRun.postedCount}).`)
              : `Stopped after posting ${draftsPostRun.postedCount} drafts.`
          );
        }
        return;
      }

      state.draftsPostStatus = draftsPostRun.postAll
        ? `Posting all drafts... posted ${draftsPostRun.postedCount} so far.`
        : `Posting ${draftsPostRun.postedCount + 1}/${draftsPostRun.targetCount} drafts...`;
      renderDebug();

      const result = await postOneDraft(token);
      if (result === "skipped") {
        await wait(700);
        continue;
      }

      if (result === "retry") {
        await wait(700);
        continue;
      }

      if (result !== "success" || !draftsPostRun.active || token !== draftsPostRun.token) {
        if (draftsPostRun.active && token === draftsPostRun.token) {
          stopDraftPosting(getDraftPostingStopMessage(`Stopped after posting ${draftsPostRun.postedCount} drafts.`));
        }
        return;
      }

      draftsPostRun.postedCount += 1;
      state.draftsPostStatus = draftsPostRun.postAll
        ? `Posted ${draftsPostRun.postedCount} drafts so far.`
        : `Posted ${draftsPostRun.postedCount}/${draftsPostRun.targetCount} drafts.`;
      renderDebug();
      await wait(900);
    }

    if (draftsPostRun.active && token === draftsPostRun.token) {
      stopDraftPosting(
        draftsPostRun.postAll
          ? getDraftPostingStopMessage(`Posted all drafts found (${draftsPostRun.postedCount}).`)
          : `Posted ${draftsPostRun.postedCount} drafts.`
      );
    }
  }

  function startProfileDelete(targetCount) {
    if (!isProfilePage()) {
      state.deleteStatus = "Open /profile to use video deletion.";
      renderDebug();
      showToast("Open /profile first.");
      return;
    }

    if (downloadRun.active) {
      state.deleteStatus = "Stop profile download before starting delete.";
      renderDebug();
      showToast("Stop download first.");
      return;
    }

    const candidates = findDeleteTargets().length;
    if (!candidates) {
      state.deleteStatus = "No visible video candidates found on /profile.";
      renderDebug();
      showToast("No visible videos found.");
      return;
    }

    deleteRun.active = true;
    deleteRun.targetCount = targetCount;
    deleteRun.deletedCount = 0;
    deleteRun.token += 1;
    deleteRun.profilePath = location.pathname + location.search + location.hash;
    deleteRun.deleteAll = false;
    deleteRun.skippedPaths.clear();
    state.deleteStatus = `Starting profile delete for up to ${targetCount} videos. Found ${candidates} visible candidates.`;
    renderDebug();
    showToast(`Deleting up to ${targetCount} videos.`);
    void runProfileDelete(deleteRun.token);
  }

  function startProfileDeleteAll() {
    if (!isProfilePage()) {
      state.deleteStatus = "Open /profile to use video deletion.";
      renderDebug();
      showToast("Open /profile first.");
      return;
    }

    if (downloadRun.active) {
      state.deleteStatus = "Stop profile download before starting delete.";
      renderDebug();
      showToast("Stop download first.");
      return;
    }

    scrollWindowTo(0);

    const candidates = findDeleteTargets().length;
    if (!candidates) {
      state.deleteStatus = "No visible video candidates found on /profile.";
      renderDebug();
      showToast("No visible videos found.");
      return;
    }

    deleteRun.active = true;
    deleteRun.targetCount = Number.POSITIVE_INFINITY;
    deleteRun.deletedCount = 0;
    deleteRun.token += 1;
    deleteRun.profilePath = location.pathname + location.search + location.hash;
    deleteRun.deleteAll = true;
    deleteRun.skippedPaths.clear();
    state.deleteStatus = `Starting delete all mode. Found ${candidates} visible candidates at the top of /profile.`;
    renderDebug();
    showToast("Delete all started.");
    void runProfileDelete(deleteRun.token);
  }

  function startProfileDownload(targetCount) {
    if (!isProfilePage()) {
      state.downloadStatus = "Open /profile to use video download.";
      renderDebug();
      showToast("Open /profile first.");
      return;
    }

    if (deleteRun.active) {
      state.downloadStatus = "Stop profile delete before starting download.";
      renderDebug();
      showToast("Stop delete first.");
      return;
    }

    clearDownloadResumeState();
    downloadRun.completedPaths.clear();
    downloadRun.batchDeletePaths = [];
    downloadRun.skippedPaths.clear();
    downloadRun.deferredSkippedPaths.clear();
    downloadRun.retryingSkipped = false;
    downloadRun.rateLimitStreak = 0;

    const candidates = findProfileDownloadTargets().length;
    if (!candidates) {
      state.downloadStatus = "No visible video candidates found on /profile.";
      renderDebug();
      showToast("No visible videos found.");
      return;
    }

    downloadRun.active = true;
    downloadRun.targetCount = targetCount;
    downloadRun.downloadedCount = 0;
    downloadRun.token += 1;
    downloadRun.profilePath = location.pathname + location.search + location.hash;
    downloadRun.downloadAll = false;
    state.downloadStatus = `Starting profile download for up to ${targetCount} videos. Found ${candidates} visible candidates.`;
    renderDebug();
    showToast(`Downloading up to ${targetCount} videos.`);
    void runProfileDownload(downloadRun.token);
  }

  function startProfileDownloadAll() {
    if (!isProfilePage()) {
      state.downloadStatus = "Open /profile to use video download.";
      renderDebug();
      showToast("Open /profile first.");
      return;
    }

    if (deleteRun.active) {
      state.downloadStatus = "Stop profile delete before starting download.";
      renderDebug();
      showToast("Stop delete first.");
      return;
    }

    scrollWindowTo(0);
    clearDownloadResumeState();
    downloadRun.completedPaths.clear();
    downloadRun.batchDeletePaths = [];
    downloadRun.skippedPaths.clear();
    downloadRun.deferredSkippedPaths.clear();
    downloadRun.retryingSkipped = false;
    downloadRun.rateLimitStreak = 0;

    const candidates = findProfileDownloadTargets().length;
    if (!candidates) {
      state.downloadStatus = "No visible video candidates found on /profile.";
      renderDebug();
      showToast("No visible videos found.");
      return;
    }

    downloadRun.active = true;
    downloadRun.targetCount = Number.POSITIVE_INFINITY;
    downloadRun.downloadedCount = 0;
    downloadRun.token += 1;
    downloadRun.profilePath = location.pathname + location.search + location.hash;
    downloadRun.downloadAll = true;
    state.downloadStatus = `Starting download all mode. Found ${candidates} visible videos at the top of /profile.`;
    renderDebug();
    showToast("Download all started.");
    void runProfileDownload(downloadRun.token);
  }

  function startDraftPosting(targetCount) {
    if (!isDraftsListPage()) {
      state.draftsPostStatus = "Open /drafts to use draft posting.";
      renderDebug();
      showToast("Open /drafts first.");
      return;
    }

    const candidates = findDraftPostTargets().length;
    if (!candidates) {
      state.draftsPostStatus = "No visible draft candidates found on /drafts.";
      renderDebug();
      showToast("No drafts found.");
      return;
    }

    draftsPostRun.active = true;
    draftsPostRun.targetCount = targetCount;
    draftsPostRun.postedCount = 0;
    draftsPostRun.token += 1;
    draftsPostRun.draftsPath = location.pathname + location.search + location.hash;
    draftsPostRun.postAll = false;
    draftsPostRun.completedKeys.clear();
    draftsPostRun.skippedKeys.clear();
    state.draftsPostStatus = `Starting draft posting for up to ${targetCount} items. Found ${candidates} visible candidates.`;
    renderDebug();
    showToast(`Posting up to ${targetCount} drafts.`);
    void runDraftPosting(draftsPostRun.token);
  }

  function startDraftPostingAll() {
    if (!isDraftsListPage()) {
      state.draftsPostStatus = "Open /drafts to use draft posting.";
      renderDebug();
      showToast("Open /drafts first.");
      return;
    }

    scrollWindowTo(0);

    const candidates = findDraftPostTargets().length;
    if (!candidates) {
      state.draftsPostStatus = "No visible draft candidates found on /drafts.";
      renderDebug();
      showToast("No drafts found.");
      return;
    }

    draftsPostRun.active = true;
    draftsPostRun.targetCount = Number.POSITIVE_INFINITY;
    draftsPostRun.postedCount = 0;
    draftsPostRun.token += 1;
    draftsPostRun.draftsPath = location.pathname + location.search + location.hash;
    draftsPostRun.postAll = true;
    draftsPostRun.completedKeys.clear();
    draftsPostRun.skippedKeys.clear();
    state.draftsPostStatus = `Starting post all mode. Found ${candidates} visible drafts at the top of /drafts.`;
    renderDebug();
    showToast("Post all started.");
    void runDraftPosting(draftsPostRun.token);
  }

  function isVisible(element) {
    if (!(element instanceof HTMLElement)) return false;
    const style = window.getComputedStyle(element);
    const rect = element.getBoundingClientRect();
    return style.display !== "none" && style.visibility !== "hidden" && rect.width > 0 && rect.height > 0;
  }

  function isEditable(element) {
    return Boolean(
      element &&
      element instanceof HTMLElement &&
      (
        element.matches("textarea") ||
        element.matches("input[type='text']") ||
        element.matches("[role='textbox']") ||
        element.matches("[contenteditable]:not([contenteditable='false'])")
      )
    );
  }

  function describeElement(element) {
    if (!element || !(element instanceof Element)) return "none";

    const parts = [element.tagName.toLowerCase()];
    if (element.id) parts.push(`#${element.id}`);
    if (element.className && typeof element.className === "string") {
      const firstClass = element.className.trim().split(/\s+/)[0];
      if (firstClass) parts.push(`.${firstClass}`);
    }
    const placeholder = element.getAttribute("placeholder");
    if (placeholder) parts.push(`placeholder="${placeholder}"`);
    return parts.join(" ");
  }

  function getActiveEditable() {
    const active = document.activeElement;
    return isEditable(active) && isVisible(active) ? active : null;
  }

  function getPromptComposerRoot() {
    const submitButton = findSubmitButtonCandidate();
    if (!(submitButton instanceof HTMLButtonElement)) return null;

    let current = submitButton.parentElement;
    while (current && current !== document.body) {
      const hasEditableDescendant = [...current.querySelectorAll("textarea, [role='textbox'], [contenteditable]:not([contenteditable='false']), input[type='text']")]
        .some(node => isEditable(node) && isVisible(node));
      if (hasEditableDescendant) {
        return current;
      }
      current = current.parentElement;
    }

    return null;
  }

  function findPromptField() {
    const composerRoot = getPromptComposerRoot();
    if (!composerRoot) return null;

    const active = getActiveEditable();
    if (active && composerRoot.contains(active)) return active;

    for (const selector of KNOWN_PROMPT_SELECTORS) {
      const known = composerRoot.querySelector(selector);
      if (isEditable(known) && isVisible(known)) return known;
    }

    const fallback = composerRoot.querySelector("textarea, [role='textbox'], [contenteditable]:not([contenteditable='false']), input[type='text']");
    return isEditable(fallback) && isVisible(fallback) ? fallback : null;
  }

  function getEditableValue(element) {
    if (!element) return "";

    if (element instanceof HTMLTextAreaElement || element instanceof HTMLInputElement) {
      return element.value || "";
    }

    return element.textContent || "";
  }

  function normalizePromptText(value) {
    return String(value || "").replace(/\s+/g, " ").trim();
  }

  function isComposerStillShowingPrompt(prompt) {
    if (typeof prompt !== "string" || !prompt.trim()) return false;

    const field = findPromptField();
    if (!field) return false;

    const currentValue = normalizePromptText(getEditableValue(field));
    if (!currentValue) return false;

    return currentValue === normalizePromptText(prompt);
  }

  function getButtonText(button) {
    if (!(button instanceof HTMLElement)) return "";
    return (button.innerText || button.textContent || "").replace(/\s+/g, " ").trim().toLowerCase();
  }

  function isButtonEnabled(button) {
    if (!(button instanceof HTMLButtonElement)) return false;
    if (button.disabled) return false;
    if (button.getAttribute("aria-disabled") === "true") return false;
    if (button.getAttribute("data-disabled") === "true") return false;
    return true;
  }

  function hasBusySpinner(element) {
    if (!(element instanceof HTMLElement)) return false;

    return Boolean(
      element.querySelector(".animate-spin, [class*='animate-spin'], [data-icon='spinner'], [aria-busy='true']")
    );
  }

  function isSubmitButtonBusy(button) {
    if (!(button instanceof HTMLButtonElement)) return false;
    if (!isVisible(button)) return false;
    if (!isButtonEnabled(button)) return true;
    if (button.getAttribute("aria-busy") === "true") return true;
    if (hasBusySpinner(button)) return true;

    const label = getElementLabel(button);
    return (
      label.includes("creating video") ||
      label.includes("loading")
    );
  }

  function isSubmitButtonReady(button) {
    return Boolean(
      button &&
      button instanceof HTMLButtonElement &&
      isVisible(button) &&
      !isSubmitButtonBusy(button)
    );
  }

  function findSubmitButtonCandidate() {
    const buttons = [...document.querySelectorAll("button")];

    for (const button of buttons) {
      if (!isVisible(button)) continue;

      const srOnlyText = getButtonText(button.querySelector(".sr-only"));
      const text = getButtonText(button);
      const ariaLabel = (button.getAttribute("aria-label") || "").trim().toLowerCase();
      const title = (button.getAttribute("title") || "").trim().toLowerCase();

      if (
        srOnlyText === "create video" ||
        text === "create video" ||
        ariaLabel === "create video" ||
        title === "create video"
      ) {
        return button;
      }
    }

    return null;
  }

  function failSubmit(payload, reason) {
    state.lastStatus = reason;
    renderDebug();
    showToast(reason);
    notifyManager("submit_failed", {
      requestId: payload && payload.requestId,
      promptId: payload && payload.promptId,
      label: payload && payload.label,
      reason
    });
    finalizePayload(payload);
  }

  function markSubmitAccepted(payload, details = "Waiting for Drafts spinner.") {
    state.lastStatus = "Prompt inserted and Create video accepted.";
    state.generationStatus = "submitted";
    state.generationDetails = details;
    lastAcceptedSubmit = cloneAcceptedSubmit(payload, details);
    persistPromptFlowState();
    renderDebug();
    showToast("Create video accepted.");
    notifyManager("submitted", {
      requestId: payload.requestId,
      promptId: payload.promptId,
      label: payload.label
    });
    scheduleGenerationStatusPoll(600);
    void finalizeAcceptedSubmit(payload);
  }

  async function finalizeAcceptedSubmit(payload) {
    if (!payload || !isActiveSubmitForPayload(payload)) return;

    const startedAt = Date.now();

    while (Date.now() - startedAt < SUBMIT_HANDOFF_TIMEOUT_MS) {
      if (!payload || !isActiveSubmitForPayload(payload)) return;

      if (!isComposerStillShowingPrompt(payload.prompt)) {
        break;
      }

      state.lastStatus = "Create video accepted. Waiting for Sora to release the composer before the next prompt...";
      renderDebug();
      await wait(SUBMIT_HANDOFF_POLL_INTERVAL_MS);
    }

    if (!payload || !isActiveSubmitForPayload(payload)) return;

    finalizePayload(payload);
  }

  function getStatusMessages(patterns) {
    const selectors = [
      '[role="alert"]',
      '[role="tooltip"]',
      '[aria-live="assertive"]',
      '[aria-live="polite"]',
      '[data-state="delayed-open"]',
      '[data-sonner-toast]',
      '[data-radix-toast-root]',
      '[data-radix-toast-viewport] *',
      '[class*="popover"]',
      '[class*="tooltip"]'
    ];

    const texts = new Set();
    selectors.forEach(selector => {
      document.querySelectorAll(selector).forEach(node => {
        if (!(node instanceof HTMLElement) || !isVisible(node)) return;
        const text = (node.innerText || node.textContent || "").replace(/\s+/g, " ").trim().toLowerCase();
        if (text) texts.add(text);
      });
    });

    return [...texts].filter(text => patterns.some(pattern => text.includes(pattern)));
  }

  function getStatusMessage(patterns) {
    const messages = getStatusMessages(patterns);
    return messages[0] || "";
  }

  async function confirmSubmitOutcome(payload) {
    if (!payload || !isActiveSubmitForPayload(payload)) return;

    const startedAt = Date.now();
    const initialGenerationStatus = getGenerationStatusSnapshot().status;
    let sawBusy = false;
    let sawBusyAt = 0;
    let readySince = 0;
    let composerReleasedSince = 0;

    while (Date.now() - startedAt < SUBMIT_ACCEPT_TIMEOUT_MS) {
      if (!payload || !isActiveSubmitForPayload(payload)) return;

      const outOfGensMessage = getStatusMessage(OUT_OF_GENS_PATTERNS);
      if (outOfGensMessage) {
        state.lastStatus = "Sora is out of video gens. Auto run should stop.";
        state.generationStatus = "blocked";
        state.generationDetails = outOfGensMessage;
        renderDebug();
        showToast("Out of video gens.");
        notifyManager("generation_exhausted", {
          requestId: payload.requestId,
          promptId: payload.promptId,
          label: payload.label,
          reason: outOfGensMessage
        });
        finalizePayload(payload, { processNext: false });
        return;
      }

      const limitMessage = getStatusMessage(GENERATION_LIMIT_PATTERNS);
      if (limitMessage) {
        state.lastStatus = "Sora generation limit reached. Waiting for a free slot.";
        state.generationStatus = "limit";
        state.generationDetails = limitMessage;
        renderDebug();
        showToast("Sora limit reached.");
        notifyManager("generation_limit", {
          requestId: payload.requestId,
          promptId: payload.promptId,
          label: payload.label,
          reason: limitMessage
        });
        scheduleGenerationStatusPoll(600);
        finalizePayload(payload, { processNext: false });
        return;
      }

      const successMessage = getStatusMessage(SUBMIT_SUCCESS_PATTERNS);
      if (successMessage) {
        markSubmitAccepted(payload, successMessage);
        return;
      }

      const generationSnapshot = getGenerationStatusSnapshot();
      const composerStillShowsPrompt = isComposerStillShowingPrompt(payload.prompt);

      if (initialGenerationStatus === "generating") {
        if (!composerStillShowsPrompt) {
          if (!composerReleasedSince) {
            composerReleasedSince = Date.now();
          }

          if (Date.now() - composerReleasedSince >= SUBMIT_READY_STABLE_MS) {
            markSubmitAccepted(
              payload,
              "Create video accepted while Drafts was already generating and the composer released the prompt."
            );
            return;
          }
        } else {
          composerReleasedSince = 0;
        }
      } else {
        composerReleasedSince = 0;
      }

      if (
        generationSnapshot.status === "generating" &&
        initialGenerationStatus !== "generating"
      ) {
        markSubmitAccepted(payload, generationSnapshot.details);
        return;
      }

      const button = findSubmitButtonCandidate();
      if (button && isVisible(button)) {
        if (isSubmitButtonBusy(button)) {
          if (!sawBusy) {
            sawBusy = true;
            sawBusyAt = Date.now();
          }
          readySince = 0;
          state.lastStatus = initialGenerationStatus === "generating"
            ? "Create video click detected. Waiting for a stable unlock before the next prompt..."
            : "Create video is processing the prompt...";
          state.generationDetails = "Waiting for Create video to unlock.";
          renderDebug();
        } else if (sawBusy) {
          if (!readySince) {
            readySince = Date.now();
          }

          if (Date.now() - readySince >= SUBMIT_READY_STABLE_MS) {
            markSubmitAccepted(
              payload,
              initialGenerationStatus === "generating"
                ? "Create video accepted while Drafts was already generating."
                : "Create video accepted the prompt."
            );
            return;
          }
        } else {
          readySince = 0;
        }
      } else {
        readySince = 0;

        if (
          sawBusy &&
          sawBusyAt &&
          initialGenerationStatus === "generating" &&
          generationSnapshot.status === "generating" &&
          Date.now() - sawBusyAt >= SUBMIT_READY_STABLE_MS * 2
        ) {
          markSubmitAccepted(
            payload,
            "Create video accepted while Drafts was already generating."
          );
          return;
        }
      }

      await wait(SUBMIT_POLL_INTERVAL_MS);
    }

    const button = findSubmitButtonCandidate();
    if (button && isSubmitButtonBusy(button)) {
      failSubmit(payload, "Create video stayed busy for too long after click.");
      return;
    }

    failSubmit(payload, "Sora did not provide a reliable submit confirmation.");
  }

  function finalizeSubmit(payload) {
    clearTimeout(submitConfirmTimer);
    submitConfirmTimer = setTimeout(() => {
      void confirmSubmitOutcome(payload);
    }, SUBMIT_CONFIRM_DELAY_MS);
  }

  function tryAutoSubmit(payload, attempt = 0) {
    if (!payload || pendingPayload !== payload) return false;

    const button = findSubmitButtonCandidate();
    if (button && isSubmitButtonReady(button)) {
      clearTimeout(submitRetryTimer);
      activeSubmitPayload = payload;
      persistPromptFlowState();
      button.click();
      state.lastStatus = "Create video clicked. Waiting for Sora to accept the prompt...";
      state.generationDetails = "Waiting for Create video state change.";
      renderDebug();
      showToast("Checking Sora response...");
      finalizeSubmit(payload);
      return true;
    }

    if (attempt >= SUBMIT_RETRY_DELAYS_MS.length) {
      failSubmit(
        payload,
        button
          ? "Create video button stayed busy for too long."
          : "Create video button was not found."
      );
      return false;
    }

    state.lastStatus = button
      ? `Create video is busy or spinning. Waiting... retry ${attempt + 1}/${SUBMIT_RETRY_DELAYS_MS.length}`
      : `Create video button not found. Retry ${attempt + 1}/${SUBMIT_RETRY_DELAYS_MS.length}`;
    renderDebug();

    clearTimeout(submitRetryTimer);
    submitRetryTimer = setTimeout(() => {
      tryAutoSubmit(payload, attempt + 1);
    }, attempt === 0 ? SUBMIT_BUTTON_DELAY_MS : SUBMIT_RETRY_DELAYS_MS[attempt]);

    return false;
  }

  function findDraftsLink() {
    const link = document.querySelector('a[aria-label="Drafts"][href="/drafts"]')
      || document.querySelector('a[href="/drafts"]');
    return link instanceof HTMLAnchorElement ? link : null;
  }

  function getDraftsGenerationIndicator(link) {
    if (!(link instanceof HTMLAnchorElement)) return "";

    const spinner = link.querySelector(".animate-spin, [class*='animate-spin']");
    if (spinner instanceof HTMLElement) {
      return "spinner";
    }

    const progressCircle = [...link.querySelectorAll("circle")]
      .find(circle => {
        const className = (circle.getAttribute("class") || "").toLowerCase();
        const dashArrayValue = circle.getAttribute("stroke-dasharray") || "";
        const dashOffsetValue = circle.getAttribute("stroke-dashoffset") || "";
        const dashArray = Number.parseFloat(dashArrayValue.split(/[ ,]/)[0]);
        const dashOffset = Number.parseFloat(dashOffsetValue);
        const looksLikeProgressArc =
          className.includes("stroke-dashoffset") ||
          className.includes("rotate-90") ||
          (circle.getAttribute("stroke-linecap") || "").toLowerCase() === "round";

        return (
          looksLikeProgressArc &&
          Number.isFinite(dashArray) &&
          dashArray > 0 &&
          Number.isFinite(dashOffset) &&
          dashOffset >= 0 &&
          dashOffset < dashArray - 0.5
        );
      });

    return progressCircle ? "progress-ring" : "";
  }

  function getGenerationStatusSnapshot() {
    const draftsLink = findDraftsLink();
    if (!draftsLink || !isVisible(draftsLink)) {
      return {
        status: "unknown",
        details: "Drafts link not visible."
      };
    }

    const generationIndicator = getDraftsGenerationIndicator(draftsLink);
    if (generationIndicator) {
      return {
        status: "generating",
        details: generationIndicator === "progress-ring"
          ? "Drafts progress ring is active."
          : "Drafts spinner is active."
      };
    }

    return {
      status: "idle",
      details: "Drafts generation indicator is not active."
    };
  }

  function checkGenerationStatus() {
    const previousStatus = state.generationStatus;
    const snapshot = getGenerationStatusSnapshot();

    state.lastGenerationCheckAt = Date.now();

    if (snapshot.status === "unknown") {
      state.generationStatus = snapshot.status;
      state.generationDetails = snapshot.details;
      renderDebug();
      return state.generationStatus;
    }

    if (snapshot.status === "generating") {
      if (previousStatus !== "generating") {
        notifyManager("generation_start", {
          promptId: pendingPayload && pendingPayload.promptId,
          label: pendingPayload && pendingPayload.label
        });
      }
      state.generationStatus = snapshot.status;
      state.generationDetails = snapshot.details;
      renderDebug();
      return state.generationStatus;
    }

    state.generationStatus = snapshot.status;
    state.generationDetails = snapshot.details;

    if (previousStatus !== "idle" && previousStatus !== "unknown") {
      state.lastStatus = previousStatus === "limit"
        ? "Drafts are idle after limit. Auto run can continue."
        : "Drafts are idle. Auto run can continue.";
      showToast("Video likely ready.");
      notifyManager("generation_idle", {
        promptId: pendingPayload && pendingPayload.promptId,
        label: pendingPayload && pendingPayload.label,
        previousStatus
      });
    }

    renderDebug();
    if (!pendingPayload && !activeSubmitPayload && payloadQueue.length) {
      processNextPayload();
    }
    return state.generationStatus;
  }

  function scheduleGenerationStatusPoll(delay = GENERATION_STATUS_INTERVAL_MS) {
    clearTimeout(generationPollTimer);
    generationPollTimer = setTimeout(() => {
      checkGenerationStatus();
      scheduleGenerationStatusPoll(GENERATION_STATUS_INTERVAL_MS);
    }, delay);
  }

  function checkField() {
    if (!shouldCheckPromptField()) {
      state.lastFieldCheckAt = Date.now();
      state.fieldFound = false;
      state.fieldDetails = isProfilePage()
        ? "Prompt field check skipped on /profile."
        : isDraftsPage()
          ? "Prompt field check skipped on /drafts."
          : "Prompt field check skipped on post page.";
      if (!state.lastLog || state.lastLog.startsWith("Field check")) {
        state.lastLog = isProfilePage()
          ? "Profile delete mode ready."
          : isDraftsListPage()
            ? "Draft posting mode ready."
          : `Post page ready: ${location.pathname}`;
      }
      renderDebug();
      return null;
    }

    const field = findPromptField();
    state.lastFieldCheckAt = Date.now();
    state.fieldFound = Boolean(field);
    state.fieldDetails = field ? describeElement(field) : "No editable prompt field found.";
    renderDebug();
    logDebug("Field check", state.fieldDetails);
    return field;
  }

  function dispatchTextEvents(element, value) {
    try {
      element.dispatchEvent(new InputEvent("beforeinput", {
        bubbles: true,
        cancelable: true,
        data: value,
        inputType: "insertText"
      }));
    } catch (err) {
      // Older browsers may not support beforeinput here.
    }

    element.dispatchEvent(new Event("input", { bubbles: true }));
    element.dispatchEvent(new Event("change", { bubbles: true }));
  }

  function setNativeValue(element, value) {
    const previousValue = element.value;
    const prototype = element instanceof HTMLTextAreaElement
      ? HTMLTextAreaElement.prototype
      : HTMLInputElement.prototype;
    const descriptor = Object.getOwnPropertyDescriptor(prototype, "value");

    if (descriptor && descriptor.set) {
      descriptor.set.call(element, value);
    } else {
      element.value = value;
    }

    if (typeof element.setSelectionRange === "function") {
      element.setSelectionRange(value.length, value.length);
    }

    if (element._valueTracker) {
      element._valueTracker.setValue(previousValue);
    }

    dispatchTextEvents(element, value);
  }

  function setEditableValue(element, value) {
    element.focus();
    element.textContent = value;
    dispatchTextEvents(element, value);
  }

  function fillIntoElement(element, value) {
    if (!element) return false;

    element.focus();

    if (element instanceof HTMLTextAreaElement || element instanceof HTMLInputElement) {
      setNativeValue(element, value);
      return true;
    }

    if (element instanceof HTMLElement) {
      setEditableValue(element, value);
      return true;
    }

    return false;
  }

  function fillPrompt(value, options = {}) {
    const field = findPromptField();
    if (!field) return false;

    const inserted = fillIntoElement(field, value);
    if (!inserted) return false;

    if (options.autoSubmit) {
      tryAutoSubmit(options.payload || pendingPayload, 0);
    }

    return true;
  }

  function isReadyForPromptInsert() {
    return !getPromptInsertBlockReason();
  }

  function getPromptInsertBlockReason() {
    if (activeSubmitPayload) {
      return "Previous prompt is still being accepted by Sora.";
    }

    const limitMessage = getStatusMessage(GENERATION_LIMIT_PATTERNS);
    if (limitMessage) {
      return "Sora is at the generation limit.";
    }

    const outOfGensMessage = getStatusMessage(OUT_OF_GENS_PATTERNS);
    if (outOfGensMessage) {
      return "Sora is out of video gens.";
    }

    const button = findSubmitButtonCandidate();
    if (
      button &&
      (
        button.getAttribute("aria-busy") === "true" ||
        hasBusySpinner(button) ||
        getElementLabel(button).includes("creating video") ||
        getElementLabel(button).includes("loading")
      )
    ) {
      return "Create video is still busy.";
    }

    return "";
  }

  function tryInsertPayload(payload, attempt) {
    if (!payload || pendingPayload !== payload) return;

    const insertBlockReason = getPromptInsertBlockReason();
    if (insertBlockReason) {
      if (attempt >= RETRY_DELAYS_MS.length) {
        if (insertBlockReason === "Sora is at the generation limit.") {
          state.lastStatus = "Sora generation limit reached. Waiting for a free slot.";
          state.generationStatus = "limit";
          state.generationDetails = insertBlockReason;
          renderDebug();
          notifyManager("generation_limit", {
            requestId: payload.requestId,
            promptId: payload.promptId,
            label: payload.label,
            reason: insertBlockReason
          });
          scheduleGenerationStatusPoll(600);
          finalizePayload(payload, { processNext: false });
          return;
        }

        if (insertBlockReason === "Sora is out of video gens.") {
          state.lastStatus = "Sora is out of video gens. Auto run should stop.";
          state.generationStatus = "blocked";
          state.generationDetails = insertBlockReason;
          renderDebug();
          notifyManager("generation_exhausted", {
            requestId: payload.requestId,
            promptId: payload.promptId,
            label: payload.label,
            reason: insertBlockReason
          });
          finalizePayload(payload, { processNext: false });
          return;
        }

        failSubmit(payload, insertBlockReason);
        return;
      }

      state.lastStatus = `${insertBlockReason} Retry ${attempt + 1}/${RETRY_DELAYS_MS.length}`;
      renderDebug();
      setTimeout(() => tryInsertPayload(payload, attempt + 1), RETRY_DELAYS_MS[attempt]);
      return;
    }

    const inserted = fillPrompt(payload.prompt, { autoSubmit: true, payload });
    if (inserted) {
      state.lastStatus = "Prompt inserted.";
      renderDebug();
      showToast("Prompt inserted into Sora.");
      return;
    }

    if (attempt >= RETRY_DELAYS_MS.length) {
      failSubmit(payload, "Prompt field was not found.");
      return;
    }

    state.lastStatus = `Waiting for prompt field... retry ${attempt + 1}/${RETRY_DELAYS_MS.length}`;
    renderDebug();
    setTimeout(() => tryInsertPayload(payload, attempt + 1), RETRY_DELAYS_MS[attempt]);
  }

  function queuePayload(payload) {
    const requestId = getPayloadRequestId(payload);
    if (requestId) {
      if (
        requestId === getPayloadRequestId(pendingPayload) ||
        requestId === getPayloadRequestId(activeSubmitPayload) ||
        queuedRequestIds.has(requestId)
      ) {
        return;
      }

      queuedRequestIds.add(requestId);
    }

    if (!pendingPayload && !activeSubmitPayload && !payloadQueue.length) {
      removeQueuedRequestId(payload);
      rebuildQueuedRequestIds();
      setCurrentPayload(payload);
      tryInsertPayload(payload, 0);
      return;
    }

    payloadQueue.push(payload);
    rebuildQueuedRequestIds();
    state.lastMessageAt = Date.now();
    state.lastStatus = "Prompt queued. Waiting for the current prompt flow to finish.";
    togglePanel(true);
    renderDebug();
    persistPromptFlowState();
  }

  function onRouteChange() {
    if (location.pathname === lastPathname) return;
    lastPathname = location.pathname;
    state.lastStatus = `Route changed to ${location.pathname}`;
    renderDebug();
    checkField();
    checkGenerationStatus();
  }

  function installRouteHooks() {
    const originalPushState = history.pushState;
    const originalReplaceState = history.replaceState;

    history.pushState = function (...args) {
      const result = originalPushState.apply(this, args);
      setTimeout(onRouteChange, 50);
      return result;
    };

    history.replaceState = function (...args) {
      const result = originalReplaceState.apply(this, args);
      setTimeout(onRouteChange, 50);
      return result;
    };

    window.addEventListener("popstate", onRouteChange);
  }

  function boot() {
    try {
      if (!document.body) {
        setTimeout(boot, 120);
        return;
      }

      document.documentElement.setAttribute("data-sora-prompt-bridge", "active");
      document.documentElement.setAttribute("data-sora-prompt-bridge-version", "1.15.15");
      pageWindow.name = MANAGER_WINDOW_NAME;
      ensureBadge();
      ensurePanel();
      restoreManagerBindingState();
      restorePromptFlowState();
      renderDebug();
      showToast("Sora Prompt Bridge active.");
      logDebug("BOOT OK", location.href);

      if (location.pathname.startsWith("/explore")) {
        state.lastStatus = "Explore page detected. Open Library/editor to get the prompt field.";
        renderDebug();
      }

      if (isProfilePage()) {
        state.downloadStatus = "Profile page detected. Choose count and run download mode.";
        state.deleteStatus = "Profile page detected. Choose count and run delete mode.";
        downloadRun.profilePath = location.pathname + location.search + location.hash;
        deleteRun.profilePath = location.pathname + location.search + location.hash;
        clearDownloadResumeState();
        renderDebug();
      }

      if (isDraftsListPage()) {
        state.draftsPostStatus = "Drafts page detected. Choose count and run post mode.";
        draftsPostRun.draftsPath = location.pathname + location.search + location.hash;
        renderDebug();
      }

      checkField();
      checkGenerationStatus();
      scheduleGenerationStatusPoll();
      installRouteHooks();

      setTimeout(() => {
        resumePromptFlowAfterReload();
      }, SUBMIT_BUTTON_DELAY_MS);
    } catch (err) {
      console.error("[Sora Prompt Bridge] BOOT FAILED", err);
    }
  }

  window.addEventListener("message", event => {
    const data = event.data;
    if (!data || data.bridge !== BRIDGE_NAME) return;
    if (!canBindManagerMessage(event, data)) return;

    if (data.type === STATUS_REQUEST_TYPE) {
      checkGenerationStatus();
      sendStatusSnapshot(event.source, event.origin);
      return;
    }

    if (data.type !== MESSAGE_TYPE) return;
    if (typeof data.prompt !== "string" || !data.prompt.trim()) return;
    if (data.requestId && recentRequestIds.has(data.requestId)) return;

    rememberRequestId(data.requestId);
    logDebug("Prompt received from manager", `${data.label || ""} (${data.prompt.length} chars)`);
    showToast("Prompt received from manager.");
    queuePayload(data);
  });

  window.addEventListener("keydown", event => {
    if (!(event.ctrlKey && event.shiftKey && event.key.toLowerCase() === "d")) return;
    togglePanel(true);
    checkField();
    showToast("Debug panel opened.");
  });

  window.SoraPromptBridgeDebug = {
    state,
    checkField,
    checkGenerationStatus,
    fillPrompt,
    queuePayload,
    findVideoDeleteMenuButtons,
    findDraftPostOpeners,
    startProfileDownload,
    startProfileDownloadAll,
    startProfileDelete,
    startProfileDeleteAll,
    startDraftPosting,
    startDraftPostingAll,
    stopDraftPosting,
    stopProfileDownload,
    stopProfileDelete
  };
  pageWindow.SoraPromptBridgeDebug = window.SoraPromptBridgeDebug;

  boot();
})();
