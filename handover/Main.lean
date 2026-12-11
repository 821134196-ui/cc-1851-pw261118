/-
  交接核验与汇总 —— 可执行检查入口

  子命令：
    handover small                          小用例（重传/同值双测/同值跨班/归属矛盾）
    handover handover                       截尾-补回演示（未决区间与结算值，按班次）
    handover selfcheck                      列表模型 vs 数组实现对拍
    handover bench retransmit <事件数>      同值重传数据集（运行预算核对）
    handover bench distinct <事件数>        同值不同来源数据集（运行预算核对）
-/

import Handover

open Handover

/-- 打印一组检查项并汇总退出码 -/
def report (checks : List (String × Bool)) : IO UInt32 := do
  let mut ok := true
  for (name, passed) in checks do
    IO.println s!"  [{if passed then "PASS" else "FAIL"}] {name}"
    if !passed then ok := false
  IO.println (if ok then "ALL PASS" else "SOME FAILED")
  return if ok then 0 else 1

/-- 小用例：两台计量器各一批小记录 -/
def runSmall : IO UInt32 := do
  let s := run .empty smallStream
  IO.println "== 小用例：两台计量器 / 两个班次 =="
  IO.println s!"  输入 {smallStream.length} 条（含同事件号同值重传、同值双测、同值跨班、归属矛盾）"
  IO.println s!"  结算总量={settledTotal s}  M1={settledByMeter s .m1}  M2={settledByMeter s .m2}"
  IO.println s!"  班次1={settledByShift s 1}  班次2={settledByShift s 2}  未决={s.pending.length}  矛盾={s.conflicts.length}"
  for (p, q) in s.conflicts do
    IO.println s!"  归属矛盾 事件{p.event}: 来源A={readingStr p} 来源B={readingStr q}"
  report [
    ("总量=370", settledTotal s == 370),
    ("M1=300", settledByMeter s .m1 == 300),
    ("M2=70", settledByMeter s .m2 == 70),
    ("班次1=200", settledByShift s 1 == 200),
    ("班次2=170", settledByShift s 2 == 170),
    ("矛盾=1", s.conflicts.length == 1),
    ("未决=0", s.pending.isEmpty),
    ("整流重传为不动点", run .empty (smallStream ++ smallStream) == s)
  ]

/-- 截尾-补回演示：用同一个生成器分别截去、补回移交侧末尾 -/
def runHandoverDemo : IO UInt32 := do
  let n := demoN; let k := demoK; let seed := demoSeed
  let full := genStream n seed .full
  let trunc := genStream n seed (.truncateTail k)
  let back := genStream n seed (.backfillTail k)
  let sFull := run .empty full
  let sT := run .empty trunc
  let sTB := run sT back
  let sTBB := run sTB back
  IO.println s!"== 移交侧截尾（缺末尾 {k} 条，另一侧照常消费）=="
  IO.println s!"  已结算={sT.settled.length} 未决={sT.pending.length}"
  for sh in [1, 2] do
    let evs := pendingEventsByShift sT sh
    IO.println s!"  班次{sh}: 已结算值={settledByShift sT sh} 未决事件={evs} 未决范围={listMin evs}..{listMax evs}"
  IO.println "== 补回移交侧末尾后 =="
  IO.println s!"  已结算={sTB.settled.length} 未决={sTB.pending.length} 总量={settledTotal sTB}"
  report [
    ("补回后总量=全量", settledTotal sTB == settledTotal sFull),
    ("补回后班次1=全量", settledByShift sTB 1 == settledByShift sFull 1),
    ("补回后班次2=全量", settledByShift sTB 2 == settledByShift sFull 2),
    ("补回后M1=全量", settledByMeter sTB .m1 == settledByMeter sFull .m1),
    ("补回后M2=全量", settledByMeter sTB .m2 == settledByMeter sFull .m2),
    ("补回后无未决", sTB.pending.isEmpty),
    ("再次补到不重计", settledTotal sTBB == settledTotal sTB &&
      sTBB.pending.isEmpty && sTBB.conflicts.length == sTB.conflicts.length)
  ]

/-- 单组对拍：列表模型（被证明的语义） vs 数组实现（可执行检查） -/
def selfcheckOne (label : String) (xs : List Reading) (cap : Nat) : IO Bool := do
  let sm := run .empty xs
  let fs := fastRun xs.toArray cap
  let ok := fs.total == (settledTotal sm).toUInt64
        && fs.meterTotal1 == (settledByMeter sm .m1).toUInt64
        && fs.meterTotal2 == (settledByMeter sm .m2).toUInt64
        && fs.conflicts == sm.conflicts.length
        && fs.pendingCount == sm.pending.length
        && fs.outOfRange == 0
  IO.println s!"  [{if ok then "PASS" else "FAIL"}] {label}: total={fs.total} M1={fs.meterTotal1} M2={fs.meterTotal2} pending={fs.pendingCount} conflicts={fs.conflicts}"
  return ok

def runSelfCheck : IO UInt32 := do
  IO.println "== 列表模型 vs 数组实现 对拍（2000 事件）=="
  let trunc := genStream 2000 11 (.truncateTail 137)
  let back := genStream 2000 11 (.backfillTail 137)
  let mut oks : List Bool := []
  oks := (← selfcheckOne "full" (genStream 2000 11 .full) 2000) :: oks
  oks := (← selfcheckOne "retransmit" (genStream 2000 11 .retransmit) 2000) :: oks
  oks := (← selfcheckOne "sameValueDistinct" (genStream 2000 11 .sameValueDistinct) 2000) :: oks
  oks := (← selfcheckOne "truncateTail" trunc 2000) :: oks
  oks := (← selfcheckOne "truncate+backfill" (trunc ++ back) 2000) :: oks
  if oks.all id then
    IO.println "ALL PASS"
    return 0
  else
    IO.println "SOME FAILED"
    return 1

/-- 运行预算核对：十万条输入，两组数据集 -/
def runBench (mode : String) (n : Nat) : IO UInt32 := do
  if mode != "retransmit" && mode != "distinct" then
    IO.println s!"未知 bench 模式: {mode}（应为 retransmit 或 distinct）"
    return 1
  let seed := 20261211
  let gm := if mode == "retransmit" then StreamMode.retransmit else StreamMode.sameValueDistinct
  let xs := genStream n seed gm
  let arr := xs.toArray
  let t0 ← IO.monoMsNow
  let fs := fastRun arr (n + 1)
  let expected : Nat :=
    if mode == "retransmit"
    then (List.range n).foldl (fun a i => a + genValue seed i) 0
    else 42 * n
  let summary := s!"records={arr.size} total={fs.total} M1={fs.meterTotal1} M2={fs.meterTotal2} pending={fs.pendingCount} conflicts={fs.conflicts} outOfRange={fs.outOfRange} expected={expected}"
  let t1 ← IO.monoMsNow
  IO.println s!"bench[{mode}] {summary}"
  IO.println s!"  耗时 {t1 - t0} ms"
  let ok := fs.total == expected.toUInt64 && fs.conflicts == 0 && fs.pendingCount == 0 && fs.outOfRange == 0
  IO.println (if ok then "PASS" else "FAIL")
  return if ok then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["small"] => runSmall
  | ["handover"] => runHandoverDemo
  | ["selfcheck"] => runSelfCheck
  | ["bench", mode, n] => runBench mode n.toNat!
  | _ => do
      IO.println "用法: handover (small | handover | selfcheck | bench <retransmit|distinct> <事件数>)"
      return 1
