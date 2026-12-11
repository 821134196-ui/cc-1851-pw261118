/-
  交接核验与汇总 —— 共享输入定义与纯模型

  本文件是证明（Proofs.lean）与可执行检查（Fast.lean / Main.lean）
  共同使用的唯一一版输入定义与状态机语义。
-/

namespace Handover

/-- 计量器（两台） -/
inductive Meter where
  | m1
  | m2
deriving Repr, DecidableEq, BEq

/-- 上报侧：移交侧 / 接收侧 -/
inductive Side where
  | handover
  | receiver
deriving Repr, DecidableEq, BEq

abbrev Shift := Nat
abbrev EventId := Nat

/-- 输入记录：计量器、上报侧、所属班次、源事件编号、读数 -/
structure Reading where
  meter : Meter
  side : Side
  shift : Shift
  event : EventId
  value : Nat
deriving Repr, DecidableEq, BEq

def Side.flip : Side → Side
  | .handover => .receiver
  | .receiver => .handover

/-- 同一事件的另一侧上报（内容不变，仅换侧） -/
def Reading.counterpart (r : Reading) : Reading := { r with side := r.side.flip }

/-- 列表中是否已存在某事件号的读数 -/
def hasEvent : List Reading → EventId → Bool
  | [], _ => false
  | p :: ps, e => if p.event = e then true else hasEvent ps e

/-- 在未决列表中查找某事件号的第一条读数 -/
def findEvent : List Reading → EventId → Option Reading
  | [], _ => none
  | p :: ps, e => if p.event = e then some p else findEvent ps e

/-- 从未决列表中移除某事件号的全部读数 -/
def removeEvent : List Reading → EventId → List Reading
  | [], _ => []
  | p :: ps, e => if p.event = e then removeEvent ps e else p :: removeEvent ps e

/-- 矛盾列表中是否已隔离某事件号 -/
def hasConflict : List (Reading × Reading) → EventId → Bool
  | [], _ => false
  | (p, _) :: ps, e => if p.event = e then true else hasConflict ps e

/-- 核验状态：已结算读数、未决读数（未决区间状态）、已隔离的矛盾对（含双方来源） -/
structure VState where
  settled : List Reading
  pending : List Reading
  conflicts : List (Reading × Reading)
deriving Repr, DecidableEq, BEq

def VState.empty : VState := ⟨[], [], []⟩

/-- 在未决中找到同事件号记录 `p` 后，处理新到记录 `r`：
    - 同侧且内容相同：纯重传，状态不变；
    - 同侧但内容不同：同一来源自相矛盾，隔离并指出双方来源；
    - 异侧且计量器/班次/读数一致：核验通过，结算一次；
    - 异侧但归属不一致：交接双方归属矛盾，隔离并指出双方来源。 -/
def stepFound (s : VState) (r p : Reading) : VState :=
  if p.side = r.side then
    if p = r then s
    else { s with pending := removeEvent s.pending r.event,
                  conflicts := (p, r) :: s.conflicts }
  else
    if p.meter = r.meter ∧ p.shift = r.shift ∧ p.value = r.value then
      { s with pending := removeEvent s.pending r.event,
               settled := r :: s.settled }
    else
      { s with pending := removeEvent s.pending r.event,
               conflicts := (p, r) :: s.conflicts }

/-- 单条输入的核验转移：
    1. 事件已结算 → 忽略（重传无影响；补到后不重计）；
    2. 事件已隔离 → 忽略；
    3. 未决中有同事件号记录 → 按 `stepFound` 处理；
    4. 否则进入未决（移交侧缺末尾读数时，另一侧照常消费，未决区间保留在状态中）。 -/
def step (s : VState) (r : Reading) : VState :=
  if hasEvent s.settled r.event = true then s
  else if hasConflict s.conflicts r.event = true then s
  else
    match findEvent s.pending r.event with
    | none => { s with pending := r :: s.pending }
    | some p => stepFound s r p

/-- 顺序消费整个输入流 -/
def run (s : VState) (xs : List Reading) : VState := xs.foldl step s

/-- 读数求和 -/
def valuesSum (l : List Reading) : Nat := (l.map Reading.value).sum

/-- 汇总：已结算总量 -/
def settledTotal (s : VState) : Nat := valuesSum s.settled

/-- 汇总：按班次的已结算值 -/
def settledByShift (s : VState) (sh : Shift) : Nat :=
  valuesSum (s.settled.filter (fun p => decide (p.shift = sh)))

/-- 汇总：按计量器的已结算值 -/
def settledByMeter (s : VState) (m : Meter) : Nat :=
  valuesSum (s.settled.filter (fun p => decide (p.meter = m)))

/-- 汇总：按班次的未决事件号（未决范围） -/
def pendingEventsByShift (s : VState) (sh : Shift) : List EventId :=
  (s.pending.filter (fun p => decide (p.shift = sh))).map Reading.event

/-- 良构不变量：
    未决/已结算各自事件号唯一；未决、已结算、已隔离三类事件号两两不交。 -/
structure WF (s : VState) : Prop where
  pendNodup : (s.pending.map Reading.event).Nodup
  settledNodup : (s.settled.map Reading.event).Nodup
  pendSettled : ∀ p ∈ s.pending, ∀ q ∈ s.settled, p.event ≠ q.event
  pendConflict : ∀ p ∈ s.pending, ∀ c ∈ s.conflicts, p.event ≠ c.1.event
  settledConflict : ∀ q ∈ s.settled, ∀ c ∈ s.conflicts, q.event ≠ c.1.event

end Handover
