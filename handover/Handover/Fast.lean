/-
  交接核验与汇总 —— 数组实现的可执行核验器

  与 Model.lean 的 `step` 同一套判定逻辑，但用定长数组做事件号索引，
  单条 O(1)，十万条输入的常驻内存为 MiB 量级（详见 README 的预算核算）。
  输入记录类型复用 Model.lean 的 `Reading`，与证明共用同一版输入定义。
-/

import Handover.Model

namespace Handover

def meterCode : Meter → UInt8
  | .m1 => 1
  | .m2 => 2

def sideCode : Side → UInt8
  | .handover => 1
  | .receiver => 2

/-- 可执行核验状态：按事件号定长索引 -/
structure FastState where
  settledFlag : Array Bool      -- 事件已结算
  conflictFlag : Array Bool     -- 事件已隔离（归属矛盾）
  pendOcc : Array Bool          -- 事件有未决读数
  pendSide : Array UInt8        -- 未决读数的上报侧
  pendMeter : Array UInt8       -- 未决读数的计量器
  pendShift : Array UInt64      -- 未决读数的班次
  pendValue : Array UInt64      -- 未决读数的读数值
  total : UInt64                -- 已结算总量
  meterTotal1 : UInt64          -- M1 已结算量
  meterTotal2 : UInt64          -- M2 已结算量
  conflicts : Nat               -- 归属矛盾起数
  outOfRange : Nat              -- 越界事件号计数（应为 0）

def FastState.init (cap : Nat) : FastState where
  settledFlag := Array.mkArray cap false
  conflictFlag := Array.mkArray cap false
  pendOcc := Array.mkArray cap false
  pendSide := Array.mkArray cap 0
  pendMeter := Array.mkArray cap 0
  pendShift := Array.mkArray cap 0
  pendValue := Array.mkArray cap 0
  total := 0
  meterTotal1 := 0
  meterTotal2 := 0
  conflicts := 0
  outOfRange := 0

/-- 与 `Model.step` 对应的单条转移（数组版） -/
def fastStep (s : FastState) (x : Reading) : FastState :=
  let e := x.event
  if e < s.settledFlag.size then
    if s.settledFlag.get! e then s                       -- 已结算：重传/重复补到，忽略
    else if s.conflictFlag.get! e then s                 -- 已隔离：忽略
    else if s.pendOcc.get! e then                        -- 未决中有同事件号记录
      let ps := s.pendSide.get! e
      let pm := s.pendMeter.get! e
      let psh := s.pendShift.get! e
      let pv := s.pendValue.get! e
      let sameContent := pm == meterCode x.meter && psh == x.shift.toUInt64 && pv == x.value.toUInt64
      if ps == sideCode x.side then
        if sameContent then s                            -- 同侧同文重传：忽略
        else { s with                                    -- 同侧自相矛盾：隔离
          pendOcc := s.pendOcc.set! e false
          conflictFlag := s.conflictFlag.set! e true
          conflicts := s.conflicts + 1 }
      else
        if sameContent then                              -- 异侧一致：结算一次
          let (m1', m2') :=
            match x.meter with
            | .m1 => (s.meterTotal1 + x.value.toUInt64, s.meterTotal2)
            | .m2 => (s.meterTotal1, s.meterTotal2 + x.value.toUInt64)
          { s with
            pendOcc := s.pendOcc.set! e false
            settledFlag := s.settledFlag.set! e true
            total := s.total + x.value.toUInt64
            meterTotal1 := m1'
            meterTotal2 := m2' }
        else { s with                                    -- 异侧归属矛盾：隔离
          pendOcc := s.pendOcc.set! e false
          conflictFlag := s.conflictFlag.set! e true
          conflicts := s.conflicts + 1 }
    else                                                 -- 全新事件：进入未决
      { s with
        pendOcc := s.pendOcc.set! e true
        pendSide := s.pendSide.set! e (sideCode x.side)
        pendMeter := s.pendMeter.set! e (meterCode x.meter)
        pendShift := s.pendShift.set! e x.shift.toUInt64
        pendValue := s.pendValue.set! e x.value.toUInt64 }
  else { s with outOfRange := s.outOfRange + 1 }

/-- 顺序消费整个输入流 -/
def fastRun (xs : Array Reading) (cap : Nat) : FastState :=
  xs.foldl fastStep (FastState.init cap)

/-- 未决读数条数 -/
def FastState.pendingCount (s : FastState) : Nat :=
  s.pendOcc.foldl (fun n b => if b then n + 1 else n) 0

end Handover
