/-
  交接核验与汇总 —— 用例（小记录 + 截尾/补回演示参数）

  小用例覆盖：
  - 同一源事件号的同值重传（不计两次）；
  - 同值但源事件号不同的真实读数（两条都计）；
  - 同值但班次不同的真实读数（计入各自班次）；
  - 交接双方归属矛盾（指出双方来源，其他读数保留）。

  本文件中的 `example ... := by decide` 在构建期即完成内核求值核对，
  与 Main.lean 的可执行检查共用 Model.lean 的同一版输入定义。
-/

import Handover.Model
import Handover.Gen

namespace Handover

/-- 移交侧上报的简写 -/
def hr (m : Meter) (sh : Shift) (e : EventId) (v : Nat) : Reading := ⟨m, .handover, sh, e, v⟩
/-- 接收侧上报的简写 -/
def rr (m : Meter) (sh : Shift) (e : EventId) (v : Nat) : Reading := ⟨m, .receiver, sh, e, v⟩

/-- 两台计量器、两个班次的小记录流 -/
def smallStream : List Reading :=
  [ hr .m1 1 1 100, hr .m1 1 1 100, rr .m1 1 1 100,   -- 事件1：同事件号同值重传 + 正常配对
    hr .m1 1 2 100, rr .m1 1 2 100,                   -- 事件2：同值不同事件号（确实测了两次）
    hr .m1 2 3 100, rr .m1 2 3 100,                   -- 事件3：同值不同班次
    hr .m2 1 4 250, rr .m2 2 4 250,                   -- 事件4：交接双方归属矛盾（班次1 vs 班次2）
    hr .m2 2 5 70,  rr .m2 2 5 70 ]                   -- 事件5：正常配对

-- ===== 构建期内核核对（小用例） =====

example : settledTotal (run .empty smallStream) = 370 := by decide
example : settledByShift (run .empty smallStream) 1 = 200 := by decide
example : settledByShift (run .empty smallStream) 2 = 170 := by decide
example : settledByMeter (run .empty smallStream) .m1 = 300 := by decide
example : settledByMeter (run .empty smallStream) .m2 = 70 := by decide
example : (run .empty smallStream).conflicts.length = 1 := by decide
example : (run .empty smallStream).pending = [] := by decide
example : run .empty (smallStream ++ smallStream) = run .empty smallStream := by decide

-- ===== 截尾/补回演示参数（同一个生成器、同一个种子） =====

def demoN := 12
def demoK := 3
def demoSeed := 7

-- ===== 构建期内核核对（截尾/补回） =====

/-- 截尾后：末尾 3 个事件只有接收侧上报，留在未决 -/
example : (run .empty (genStream demoN demoSeed (.truncateTail demoK))).pending.length = demoK := by
  decide

/-- 补回后：未决清空 -/
example : (run (run .empty (genStream demoN demoSeed (.truncateTail demoK)))
              (genStream demoN demoSeed (.backfillTail demoK))).pending = [] := by
  decide

/-- 补回后：结算总量与全量一致 -/
example : settledTotal (run (run .empty (genStream demoN demoSeed (.truncateTail demoK)))
              (genStream demoN demoSeed (.backfillTail demoK)))
        = settledTotal (run .empty (genStream demoN demoSeed .full)) := by
  decide

/-- 再次补到：不重计已结算的值 -/
example : settledTotal (run (run (run .empty (genStream demoN demoSeed (.truncateTail demoK)))
              (genStream demoN demoSeed (.backfillTail demoK)))
              (genStream demoN demoSeed (.backfillTail demoK)))
        = settledTotal (run .empty (genStream demoN demoSeed .full)) := by
  decide

-- ===== 展示辅助 =====

def meterStr : Meter → String
  | .m1 => "M1"
  | .m2 => "M2"

def sideStr : Side → String
  | .handover => "移交"
  | .receiver => "接收"

def readingStr (x : Reading) : String :=
  s!"[meter={meterStr x.meter} side={sideStr x.side} shift={x.shift} event={x.event} value={x.value}]"

def listMin : List Nat → Option Nat
  | [] => none
  | x :: xs => some (xs.foldl Nat.min x)

def listMax : List Nat → Option Nat
  | [] => none
  | x :: xs => some (xs.foldl Nat.max x)

end Handover
