/-
  交接核验与汇总 —— 本地确定性事件生成器

  同一个生成器、同一个种子产出一致的事件序列；
  通过模式选择分别得到：全量、同值重传、同值不同来源、
  移交侧截尾、移交侧末尾补回 五种输入流。
-/

import Handover.Model

namespace Handover

/-- 事件 i 归属的计量器（两台交替） -/
def genMeter (i : Nat) : Meter := if i % 2 = 0 then .m1 else .m2

/-- 事件 i 归属的班次（1、2 两班成对交替） -/
def genShift (i : Nat) : Shift := (i / 2) % 2 + 1

/-- 事件 i 的读数（确定性的伪随机值，1..1000） -/
def genValue (seed : Nat) (i : Nat) : Nat := (seed + i) * 6364136223846793005 % 1000 + 1

/-- 输入流模式 -/
inductive StreamMode where
  | full                 -- 每个事件：移交侧 + 接收侧
  | retransmit           -- 每个事件：移交侧 + 接收侧 + 移交侧重传（同值同事件号）
  | sameValueDistinct    -- 每个事件读数同为 42，但事件号各不相同（同值不同来源）
  | truncateTail (k : Nat)   -- 截去移交侧末尾 k 条（另一侧照常上报）
  | backfillTail (k : Nat)   -- 仅补回移交侧末尾 k 条
deriving Repr

/-- 生成 n 个事件的输入流；事件号即下标 0..n-1 -/
def genStream (n : Nat) (seed : Nat) (mode : StreamMode) : List Reading :=
  (List.range n).flatMap fun i =>
    let v := match mode with
      | .sameValueDistinct => 42
      | _ => genValue seed i
    let hv : Reading := ⟨genMeter i, .handover, genShift i, i, v⟩
    let rv : Reading := ⟨genMeter i, .receiver, genShift i, i, v⟩
    match mode with
    | .full => [hv, rv]
    | .retransmit => [hv, rv, hv]
    | .sameValueDistinct => [hv, rv]
    | .truncateTail k => if i + k < n then [hv, rv] else [rv]
    | .backfillTail k => if i + k < n then [] else [hv]

end Handover
