// worker.js — ES Module Worker：后台执行证明引擎并实时回传阶段进度
// 主线程通过 workerClient.runInWorker 调度；收到 {id, task, payload}，
// 回传 {id, type:'stage', stage} 与 {id, type:'result'|'error', ...}。
import { executeTask } from './workerClient.js?sharecode=ZYJUMM427X';

const post = (msg) => self.postMessage(msg);

self.onmessage = async (ev) => {
  const { id, task, payload } = ev.data || {};
  try {
    const result = await executeTask(task, payload || {}, (stage) => post({ id, type: 'stage', stage }));
    post({ id, type: 'result', result });
  } catch (err) {
    post({ id, type: 'error', error: (err && err.message) || String(err) });
  }
};
