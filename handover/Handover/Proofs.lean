/-
  交接核验与汇总 —— 证明

  定理总览：
  - `step_settled_noop` / `step_conflict_noop` / `step_pending_self_noop`：
    三类重传（已结算、已隔离、未决中的同文重传）对状态无影响；
  - `wf_empty` / `wf_step` / `wf_run`：良构不变量保持；
  - `run_retrans_fixpoint`：`run s (xs ++ xs) = run s xs`，整流重传是不动点
    —— 重传对核验结果（含汇总总量）无影响；
  - `run_covers`：每个被消费的读数必落入 已结算/未决/已隔离 三者之一
    —— 不同真实事件不会被吞；
  - `two_distinct_events_counted`：同值但源事件号不同的两条真实读数都计入总量；
  - `backfill_settles_once`：补到后未决结算且总量恰好增加一个读数，此后重传无效；
  - `step_conflict_preserves` / `conflict_total_unchanged` / `conflict_keeps_pending`：
    归属矛盾仅隔离该事件并记录双方来源，其他合法读数保留。
-/

import Handover.Model

namespace Handover

-- ============ Bool 辅助 ============

theorem of_eq_false {b : Bool} (h : b = false) : ¬ (b = true) := by
  intro h'
  rw [h] at h'
  exact Bool.noConfusion h'

theorem to_eq_false {b : Bool} (h : ¬ (b = true)) : b = false := by
  cases b with
  | true => exact absurd rfl h
  | false => rfl

-- ============ hasEvent / hasConflict 引理 ============

theorem hasEvent_eq_true {l : List Reading} {e : EventId} :
    hasEvent l e = true → ∃ p ∈ l, p.event = e := by
  induction l with
  | nil => intro h; exact Bool.noConfusion h
  | cons p ps ih =>
      intro h
      simp only [hasEvent] at h
      by_cases hp : p.event = e
      · exact ⟨p, List.Mem.head _, hp⟩
      · rw [if_neg hp] at h
        obtain ⟨q, hq, hqe⟩ := ih h
        exact ⟨q, List.Mem.tail _ hq, hqe⟩

theorem hasEvent_eq_false {l : List Reading} {e : EventId} :
    hasEvent l e = false → ∀ p ∈ l, p.event ≠ e := by
  induction l with
  | nil => intro _ p hp _; exact List.not_mem_nil hp
  | cons q qs ih =>
      intro h p hp hpe
      simp only [hasEvent] at h
      by_cases hq : q.event = e
      · rw [if_pos hq] at h; exact Bool.noConfusion h
      · rw [if_neg hq] at h
        cases List.mem_cons.mp hp with
        | inl h1 => subst h1; exact hq hpe
        | inr h2 => exact ih h p h2 hpe

theorem hasConflict_eq_true {l : List (Reading × Reading)} {e : EventId} :
    hasConflict l e = true → ∃ c ∈ l, c.1.event = e := by
  induction l with
  | nil => intro h; exact Bool.noConfusion h
  | cons c cs ih =>
      obtain ⟨p, q⟩ := c
      intro h
      simp only [hasConflict] at h
      by_cases hp : p.event = e
      · exact ⟨(p, q), List.Mem.head _, hp⟩
      · rw [if_neg hp] at h
        obtain ⟨c', hc', hce⟩ := ih h
        exact ⟨c', List.Mem.tail _ hc', hce⟩

theorem hasConflict_eq_false {l : List (Reading × Reading)} {e : EventId} :
    hasConflict l e = false → ∀ c ∈ l, c.1.event ≠ e := by
  induction l with
  | nil => intro _ c hc _; exact List.not_mem_nil hc
  | cons c cs ih =>
      obtain ⟨p, q⟩ := c
      intro h c' hc' hce
      simp only [hasConflict] at h
      by_cases hp : p.event = e
      · rw [if_pos hp] at h; exact Bool.noConfusion h
      · rw [if_neg hp] at h
        cases List.mem_cons.mp hc' with
        | inl h1 => subst h1; exact hp hce
        | inr h2 => exact ih h c' h2 hce

-- ============ findEvent 引理 ============

theorem findEvent_eq_some {l : List Reading} {e : EventId} {p : Reading} :
    findEvent l e = some p → p ∈ l ∧ p.event = e := by
  induction l with
  | nil => intro h; exact Option.noConfusion h
  | cons q qs ih =>
      intro h
      simp only [findEvent] at h
      by_cases hq : q.event = e
      · rw [if_pos hq] at h
        injection h with hqp
        subst hqp
        exact ⟨List.Mem.head _, hq⟩
      · rw [if_neg hq] at h
        obtain ⟨hm, he⟩ := ih h
        exact ⟨List.Mem.tail _ hm, he⟩

theorem findEvent_eq_none {l : List Reading} {e : EventId} :
    findEvent l e = none → ∀ p ∈ l, p.event ≠ e := by
  induction l with
  | nil => intro _ p hp; exact absurd hp List.not_mem_nil
  | cons q qs ih =>
      intro h p hp hpe
      simp only [findEvent] at h
      by_cases hq : q.event = e
      · rw [if_pos hq] at h; exact Option.noConfusion h
      · rw [if_neg hq] at h
        cases List.mem_cons.mp hp with
        | inl h1 => subst h1; exact hq hpe
        | inr h2 => exact ih h p h2 hpe

/-- 事件号唯一的未决列表中，按事件号找到的就是该读数本身 -/
theorem findEvent_eq_of_mem {l : List Reading} {r : Reading}
    (hm : r ∈ l) (hnd : (l.map Reading.event).Nodup) :
    findEvent l r.event = some r := by
  induction l with
  | nil => exact absurd hm List.not_mem_nil
  | cons q qs ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hqnot, hndtail⟩ := hnd
      simp only [findEvent]
      by_cases hq : q.event = r.event
      · rw [if_pos hq]
        cases List.mem_cons.mp hm with
        | inl h => subst h; rfl
        | inr h =>
            exfalso
            apply hqnot
            rw [hq]
            exact List.mem_map_of_mem h
      · rw [if_neg hq]
        apply ih
        · cases List.mem_cons.mp hm with
          | inl h => subst h; exact absurd rfl hq
          | inr h => exact h
        · exact hndtail

-- ============ removeEvent 引理 ============

theorem mem_removeEvent {l : List Reading} {e : EventId} {p : Reading} :
    p ∈ removeEvent l e → p ∈ l ∧ p.event ≠ e := by
  induction l with
  | nil => intro h; exact absurd h List.not_mem_nil
  | cons q qs ih =>
      intro h
      simp only [removeEvent] at h
      by_cases hq : q.event = e
      · rw [if_pos hq] at h
        obtain ⟨hm, hne⟩ := ih h
        exact ⟨List.Mem.tail _ hm, hne⟩
      · rw [if_neg hq] at h
        cases List.mem_cons.mp h with
        | inl h1 => subst h1; exact ⟨List.Mem.head _, hq⟩
        | inr h2 =>
            obtain ⟨hm, hne⟩ := ih h2
            exact ⟨List.Mem.tail _ hm, hne⟩

theorem mem_removeEvent_of_ne {l : List Reading} {e : EventId} {p : Reading} :
    p ∈ l → p.event ≠ e → p ∈ removeEvent l e := by
  induction l with
  | nil => intro hm _; exact absurd hm List.not_mem_nil
  | cons q qs ih =>
      intro hm hne
      simp only [removeEvent]
      by_cases hq : q.event = e
      · rw [if_pos hq]
        apply ih
        · cases List.mem_cons.mp hm with
          | inl h => subst h; exact absurd hq hne
          | inr h => exact h
        · exact hne
      · rw [if_neg hq]
        cases List.mem_cons.mp hm with
        | inl h => subst h; exact List.Mem.head _
        | inr h => exact List.Mem.tail _ (ih h hne)

theorem nodup_removeEvent {l : List Reading} {e : EventId} :
    (l.map Reading.event).Nodup → ((removeEvent l e).map Reading.event).Nodup := by
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons q qs ih =>
      intro h
      rw [List.map_cons, List.nodup_cons] at h
      obtain ⟨hqnot, htail⟩ := h
      simp only [removeEvent]
      by_cases hq : q.event = e
      · rw [if_pos hq]
        exact ih htail
      · rw [if_neg hq]
        rw [List.map_cons, List.nodup_cons]
        constructor
        · intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨p, hp, hpe⟩ := hmem
          obtain ⟨hpin, _⟩ := mem_removeEvent hp
          apply hqnot
          rw [← hpe]
          exact List.mem_map_of_mem hpin
        · exact ih htail

-- ============ 覆盖（不被吞）的定义 ============

/-- 读数被妥善记账：已结算、仍在未决、或已隔离为矛盾 —— 三者必居其一 -/
def Covered (s : VState) (r : Reading) : Prop :=
  hasEvent s.settled r.event = true ∨ r ∈ s.pending ∨ hasConflict s.conflicts r.event = true

-- ============ 单步转移的基本定理 ============

/-- 已结算事件的重传不改变状态（补到后不重计） -/
theorem step_settled_noop (s : VState) (r : Reading)
    (h : hasEvent s.settled r.event = true) : step s r = s := by
  unfold step
  rw [if_pos h]

/-- 已隔离事件的重传不改变状态 -/
theorem step_conflict_noop (s : VState) (r : Reading)
    (h1 : hasEvent s.settled r.event = false) (h2 : hasConflict s.conflicts r.event = true) :
    step s r = s := by
  unfold step
  rw [if_neg (of_eq_false h1), if_pos h2]

/-- 未决读数的同文重传不改变状态 -/
theorem step_pending_self_noop (s : VState) (r : Reading)
    (hwf : WF s) (hmem : r ∈ s.pending) : step s r = s := by
  have hset : hasEvent s.settled r.event = false := by
    cases h : hasEvent s.settled r.event with
    | false => rfl
    | true =>
        obtain ⟨q, hq, hqe⟩ := hasEvent_eq_true h
        exact absurd hqe.symm (hwf.pendSettled r hmem q hq)
  have hcon : hasConflict s.conflicts r.event = false := by
    cases h : hasConflict s.conflicts r.event with
    | false => rfl
    | true =>
        obtain ⟨c, hc, hce⟩ := hasConflict_eq_true h
        exact absurd hce.symm (hwf.pendConflict r hmem c hc)
  have hfind : findEvent s.pending r.event = some r :=
    findEvent_eq_of_mem hmem hwf.pendNodup
  unfold step
  rw [if_neg (of_eq_false hset), if_neg (of_eq_false hcon), hfind]
  show stepFound s r r = s
  unfold stepFound
  rw [if_pos rfl, if_pos rfl]

/-- 全新事件进入未决（移交侧缺末尾读数时，另一侧照常消费） -/
theorem step_pend_new (s : VState) (r : Reading)
    (hset : hasEvent s.settled r.event = false) (hcon : hasConflict s.conflicts r.event = false)
    (hfind : findEvent s.pending r.event = none) :
    step s r = { s with pending := r :: s.pending } := by
  unfold step
  rw [if_neg (of_eq_false hset), if_neg (of_eq_false hcon)]
  simp only [hfind]

/-- 另一侧的匹配读数到达：核验通过并结算 -/
theorem step_settles (s : VState) (p r : Reading)
    (hmem : p ∈ s.pending) (hev : p.event = r.event) (hside : p.side ≠ r.side)
    (hm : p.meter = r.meter) (hsh : p.shift = r.shift) (hv : p.value = r.value)
    (hset : hasEvent s.settled r.event = false) (hcon : hasConflict s.conflicts r.event = false)
    (hnd : (s.pending.map Reading.event).Nodup) :
    step s r = { s with pending := removeEvent s.pending r.event,
                        settled := r :: s.settled } := by
  have hf : findEvent s.pending r.event = some p := by
    rw [← hev]
    exact findEvent_eq_of_mem hmem hnd
  unfold step
  rw [if_neg (of_eq_false hset), if_neg (of_eq_false hcon)]
  simp only [hf]
  unfold stepFound
  rw [if_neg hside, if_pos ⟨hm, hsh, hv⟩]

/-- 归属矛盾：隔离该事件并记录双方来源 -/
theorem step_conflict_preserves (s : VState) (p r : Reading)
    (hmem : p ∈ s.pending) (hev : p.event = r.event)
    (hset : hasEvent s.settled r.event = false) (hcon : hasConflict s.conflicts r.event = false)
    (hnd : (s.pending.map Reading.event).Nodup)
    (hconflict : (p.side = r.side ∧ p ≠ r) ∨
                 (p.side ≠ r.side ∧ ¬ (p.meter = r.meter ∧ p.shift = r.shift ∧ p.value = r.value))) :
    step s r = { s with pending := removeEvent s.pending r.event,
                        conflicts := (p, r) :: s.conflicts } := by
  have hf : findEvent s.pending r.event = some p := by
    rw [← hev]
    exact findEvent_eq_of_mem hmem hnd
  unfold step
  rw [if_neg (of_eq_false hset), if_neg (of_eq_false hcon)]
  simp only [hf]
  unfold stepFound
  rcases hconflict with ⟨hside, hne⟩ | ⟨hside, hnc⟩
  · rw [if_pos hside, if_neg hne]
  · rw [if_neg hside, if_neg hnc]

-- ============ 良构性保持 ============

theorem wf_empty : WF .empty := by
  constructor
  · exact List.nodup_nil
  · exact List.nodup_nil
  · intro p hp; exact absurd hp List.not_mem_nil
  · intro p hp; exact absurd hp List.not_mem_nil
  · intro q hq; exact absurd hq List.not_mem_nil

theorem wf_conflict_branch {s : VState} {p r : Reading} (hwf : WF s)
    (hpmem : p ∈ s.pending) (hpev : p.event = r.event) :
    WF { s with pending := removeEvent s.pending r.event,
                conflicts := (p, r) :: s.conflicts } := by
  constructor
  · exact nodup_removeEvent hwf.pendNodup
  · exact hwf.settledNodup
  · intro x hx q hq
    obtain ⟨hxin, _⟩ := mem_removeEvent hx
    exact hwf.pendSettled x hxin q hq
  · intro x hx c hc
    obtain ⟨hxin, hxne⟩ := mem_removeEvent hx
    cases List.mem_cons.mp hc with
    | inl h =>
        subst h
        show x.event ≠ p.event
        rw [hpev]
        exact hxne
    | inr h => exact hwf.pendConflict x hxin c h
  · intro q hq c hc
    cases List.mem_cons.mp hc with
    | inl h =>
        subst h
        show q.event ≠ p.event
        exact (hwf.pendSettled p hpmem q hq).symm
    | inr h => exact hwf.settledConflict q hq c h

theorem wf_settle_branch {s : VState} {p r : Reading} (hwf : WF s)
    (_hpmem : p ∈ s.pending) (_hpev : p.event = r.event)
    (hset : hasEvent s.settled r.event = false) (hcon : hasConflict s.conflicts r.event = false) :
    WF { s with pending := removeEvent s.pending r.event,
                settled := r :: s.settled } := by
  constructor
  · exact nodup_removeEvent hwf.pendNodup
  · show ((r :: s.settled).map Reading.event).Nodup
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨q, hq, hqe⟩ := hmem
      exact hasEvent_eq_false hset q hq hqe
    · exact hwf.settledNodup
  · intro x hx q hq
    obtain ⟨hxin, hxne⟩ := mem_removeEvent hx
    cases List.mem_cons.mp hq with
    | inl h => subst h; exact hxne
    | inr h => exact hwf.pendSettled x hxin q h
  · intro x hx c hc
    obtain ⟨hxin, _⟩ := mem_removeEvent hx
    exact hwf.pendConflict x hxin c hc
  · intro q hq c hc
    cases List.mem_cons.mp hq with
    | inl h => subst h; exact (hasConflict_eq_false hcon c hc).symm
    | inr h => exact hwf.settledConflict q h c hc

theorem wf_step {s : VState} {r : Reading} (hwf : WF s) : WF (step s r) := by
  unfold step
  by_cases hset : hasEvent s.settled r.event = true
  · rw [if_pos hset]; exact hwf
  · rw [if_neg hset]
    by_cases hcon : hasConflict s.conflicts r.event = true
    · rw [if_pos hcon]; exact hwf
    · rw [if_neg hcon]
      split
      · next hf =>
          have hne : ∀ p ∈ s.pending, p.event ≠ r.event := findEvent_eq_none hf
          constructor
          · show ((r :: s.pending).map Reading.event).Nodup
            rw [List.map_cons, List.nodup_cons]
            constructor
            · intro hmem
              rw [List.mem_map] at hmem
              obtain ⟨p, hp, hpe⟩ := hmem
              exact hne p hp hpe
            · exact hwf.pendNodup
          · exact hwf.settledNodup
          · intro p hp q hq
            cases List.mem_cons.mp hp with
            | inl h => subst h; exact (hasEvent_eq_false (to_eq_false hset) q hq).symm
            | inr h => exact hwf.pendSettled p h q hq
          · intro p hp c hc
            cases List.mem_cons.mp hp with
            | inl h => subst h; exact (hasConflict_eq_false (to_eq_false hcon) c hc).symm
            | inr h => exact hwf.pendConflict p h c hc
          · intro q hq c hc
            exact hwf.settledConflict q hq c hc
      · next p hf =>
          obtain ⟨hpmem, hpev⟩ := findEvent_eq_some hf
          unfold stepFound
          by_cases hside : p.side = r.side
          · rw [if_pos hside]
            by_cases heq : p = r
            · rw [if_pos heq]; exact hwf
            · rw [if_neg heq]
              exact wf_conflict_branch hwf hpmem hpev
          · rw [if_neg hside]
            by_cases hc : p.meter = r.meter ∧ p.shift = r.shift ∧ p.value = r.value
            · rw [if_pos hc]
              exact wf_settle_branch hwf hpmem hpev (to_eq_false hset) (to_eq_false hcon)
            · rw [if_neg hc]
              exact wf_conflict_branch hwf hpmem hpev

theorem wf_run {s : VState} (hwf : WF s) (xs : List Reading) : WF (run s xs) := by
  induction xs generalizing s with
  | nil => exact hwf
  | cons x xs ih => exact ih (wf_step hwf)

-- ============ 覆盖性：不同真实事件不会被吞 ============

/-- 处理完 `r` 之后，`r` 必被妥善记账 -/
theorem covered_step_self (s : VState) (r : Reading) : Covered (step s r) r := by
  unfold step
  by_cases hset : hasEvent s.settled r.event = true
  · rw [if_pos hset]; exact Or.inl hset
  · rw [if_neg hset]
    by_cases hcon : hasConflict s.conflicts r.event = true
    · rw [if_pos hcon]; exact Or.inr (Or.inr hcon)
    · rw [if_neg hcon]
      split
      · next hf =>
          exact Or.inr (Or.inl (List.Mem.head _))
      · next p hf =>
          obtain ⟨hpmem, hpev⟩ := findEvent_eq_some hf
          unfold stepFound
          by_cases hside : p.side = r.side
          · rw [if_pos hside]
            by_cases heq : p = r
            · rw [if_pos heq]
              subst heq
              exact Or.inr (Or.inl hpmem)
            · rw [if_neg heq]
              exact Or.inr (Or.inr (by
                show hasConflict ((p, r) :: s.conflicts) r.event = true
                simp only [hasConflict]
                rw [if_pos hpev]))
          · rw [if_neg hside]
            by_cases hc : p.meter = r.meter ∧ p.shift = r.shift ∧ p.value = r.value
            · rw [if_pos hc]
              exact Or.inl (by
                show hasEvent (r :: s.settled) r.event = true
                simp [hasEvent])
            · rw [if_neg hc]
              exact Or.inr (Or.inr (by
                show hasConflict ((p, r) :: s.conflicts) r.event = true
                simp only [hasConflict]
                rw [if_pos hpev]))

/-- 已记账的读数不会被后续输入吞掉 -/
theorem covered_step_preserved (s : VState) (x r : Reading) :
    Covered s x → Covered (step s r) x := by
  intro hcov
  unfold step
  by_cases hset : hasEvent s.settled r.event = true
  · rw [if_pos hset]; exact hcov
  · rw [if_neg hset]
    by_cases hcon : hasConflict s.conflicts r.event = true
    · rw [if_pos hcon]; exact hcov
    · rw [if_neg hcon]
      split
      · next hf =>
          rcases hcov with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (List.Mem.tail _ h))
          · exact Or.inr (Or.inr h)
      · next p hf =>
          obtain ⟨hpmem, hpev⟩ := findEvent_eq_some hf
          unfold stepFound
          by_cases hside : p.side = r.side
          · rw [if_pos hside]
            by_cases heq : p = r
            · rw [if_pos heq]; exact hcov
            · rw [if_neg heq]
              rcases hcov with h | h | h
              · exact Or.inl h
              · by_cases hxe : x.event = r.event
                · exact Or.inr (Or.inr (by
                    show hasConflict ((p, r) :: s.conflicts) x.event = true
                    simp only [hasConflict]
                    rw [if_pos (hpev.trans hxe.symm)]))
                · exact Or.inr (Or.inl (mem_removeEvent_of_ne h hxe))
              · exact Or.inr (Or.inr (by
                  show hasConflict ((p, r) :: s.conflicts) x.event = true
                  simp only [hasConflict]
                  by_cases hpq : p.event = x.event
                  · rw [if_pos hpq]
                  · rw [if_neg hpq]; exact h))
          · rw [if_neg hside]
            by_cases hc2 : p.meter = r.meter ∧ p.shift = r.shift ∧ p.value = r.value
            · rw [if_pos hc2]
              rcases hcov with h | h | h
              · exact Or.inl (by
                  show hasEvent (r :: s.settled) x.event = true
                  simp only [hasEvent]
                  by_cases hrx : r.event = x.event
                  · rw [if_pos hrx]
                  · rw [if_neg hrx]; exact h)
              · by_cases hxe : x.event = r.event
                · exact Or.inl (by
                    show hasEvent (r :: s.settled) x.event = true
                    simp only [hasEvent]
                    rw [if_pos hxe.symm])
                · exact Or.inr (Or.inl (mem_removeEvent_of_ne h hxe))
              · exact Or.inr (Or.inr h)
            · rw [if_neg hc2]
              rcases hcov with h | h | h
              · exact Or.inl h
              · by_cases hxe : x.event = r.event
                · exact Or.inr (Or.inr (by
                    show hasConflict ((p, r) :: s.conflicts) x.event = true
                    simp only [hasConflict]
                    rw [if_pos (hpev.trans hxe.symm)]))
                · exact Or.inr (Or.inl (mem_removeEvent_of_ne h hxe))
              · exact Or.inr (Or.inr (by
                  show hasConflict ((p, r) :: s.conflicts) x.event = true
                  simp only [hasConflict]
                  by_cases hpq : p.event = x.event
                  · rw [if_pos hpq]
                  · rw [if_neg hpq]; exact h))

theorem covered_run_preserved (s : VState) (x : Reading) (xs : List Reading) :
    Covered s x → Covered (run s xs) x := by
  induction xs generalizing s with
  | nil => intro h; exact h
  | cons y ys ih =>
      intro h
      show Covered (run (step s y) ys) x
      exact ih (step s y) (covered_step_preserved s x y h)

/-- 每个被消费的读数都落入 已结算/未决/已隔离 之一 —— 不会被吞 -/
theorem run_covers (s : VState) (xs : List Reading) :
    ∀ r ∈ xs, Covered (run s xs) r := by
  induction xs generalizing s with
  | nil => intro r hr; exact absurd hr List.not_mem_nil
  | cons x xs ih =>
      intro r hr
      show Covered (run (step s x) xs) r
      cases List.mem_cons.mp hr with
      | inl h =>
          rw [← h]
          exact covered_run_preserved _ _ _ (covered_step_self s r)
      | inr h =>
          exact ih (step s x) r h

-- ============ 重传是不动点：对总量无影响 ============

theorem foldl_step_eq_of_covered {s : VState} (xs : List Reading)
    (hwf : WF s) (hcov : ∀ r ∈ xs, Covered s r) : xs.foldl step s = s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
      show xs.foldl step (step s x) = s
      have hx : Covered s x := hcov x (List.Mem.head _)
      have hstep : step s x = s := by
        rcases hx with h | h | h
        · exact step_settled_noop s x h
        · exact step_pending_self_noop s x hwf h
        · have hsetF : hasEvent s.settled x.event = false := by
            cases hs : hasEvent s.settled x.event with
            | false => rfl
            | true =>
                obtain ⟨q, hq, hqe⟩ := hasEvent_eq_true hs
                obtain ⟨c, hc, hce⟩ := hasConflict_eq_true h
                exact absurd (hqe.trans hce.symm) (hwf.settledConflict q hq c hc)
          exact step_conflict_noop s x hsetF h
      rw [hstep]
      exact ih hwf (fun r hr => hcov r (List.Mem.tail _ hr))

/-- 整流重传是不动点：重传对核验结果（含汇总总量）无影响 -/
theorem run_retrans_fixpoint (s : VState) (xs : List Reading) (hwf : WF s) :
    run s (xs ++ xs) = run s xs := by
  show (xs ++ xs).foldl step s = xs.foldl step s
  rw [List.foldl_append]
  exact foldl_step_eq_of_covered xs (wf_run hwf xs) (run_covers s xs)

theorem run_empty_retrans_fixpoint (xs : List Reading) :
    run .empty (xs ++ xs) = run .empty xs :=
  run_retrans_fixpoint _ xs wf_empty

-- ============ 同值不同源：两条真实读数都计入 ============

theorem counterpart_event (r : Reading) : r.counterpart.event = r.event := rfl
theorem counterpart_value (r : Reading) : r.counterpart.value = r.value := rfl
theorem counterpart_meter (r : Reading) : r.counterpart.meter = r.meter := rfl
theorem counterpart_shift (r : Reading) : r.counterpart.shift = r.shift := rfl

theorem side_flip_ne (r : Reading) : r.side ≠ r.counterpart.side := by
  obtain ⟨m, sd, sh, e, v⟩ := r
  cases sd
  · show (Side.handover : Side) ≠ Side.receiver
    exact Side.noConfusion
  · show (Side.receiver : Side) ≠ Side.handover
    exact Side.noConfusion

theorem nodup_singleton_event (r : Reading) : ([r].map Reading.event).Nodup := by
  rw [List.map_cons, List.map_nil, List.nodup_cons]
  exact ⟨List.not_mem_nil, List.nodup_nil⟩

/-- 同值但源事件号不同的两条真实读数（各自双侧齐报）都计入总量 -/
theorem two_distinct_events_counted (r₁ r₂ : Reading) (hne : r₁.event ≠ r₂.event) :
    settledTotal (run .empty [r₁, r₁.counterpart, r₂, r₂.counterpart]) = r₁.value + r₂.value := by
  have h1 : r₁.event = r₁.counterpart.event := rfl
  have h2 : r₂.event = r₂.counterpart.event := rfl
  have e1 : step .empty r₁ = ⟨[], [r₁], []⟩ := rfl
  have hrem1 : removeEvent (⟨[], [r₁], []⟩ : VState).pending r₁.counterpart.event = [] := by
    show removeEvent [r₁] r₁.counterpart.event = []
    simp only [removeEvent]
    rw [if_pos h1]
  have hrem2 : removeEvent (⟨[r₁.counterpart], [r₂], []⟩ : VState).pending r₂.counterpart.event = [] := by
    show removeEvent [r₂] r₂.counterpart.event = []
    simp only [removeEvent]
    rw [if_pos h2]
  have hset3 : hasEvent [r₁.counterpart] r₂.event = false := by
    simp only [hasEvent, counterpart_event]
    rw [if_neg hne]
  have hset4 : hasEvent [r₁.counterpart] r₂.counterpart.event = false := by
    simp only [hasEvent, counterpart_event]
    rw [if_neg hne]
  have e2 : step ⟨[], [r₁], []⟩ r₁.counterpart = ⟨[r₁.counterpart], [], []⟩ := by
    rw [step_settles ⟨[], [r₁], []⟩ r₁ r₁.counterpart (List.Mem.head _) h1 (side_flip_ne r₁)
        rfl rfl rfl rfl rfl (nodup_singleton_event r₁), hrem1]
  have e3 : step ⟨[r₁.counterpart], [], []⟩ r₂ = ⟨[r₁.counterpart], [r₂], []⟩ := by
    rw [step_pend_new ⟨[r₁.counterpart], [], []⟩ r₂ hset3 rfl rfl]
  have e4 : step ⟨[r₁.counterpart], [r₂], []⟩ r₂.counterpart
      = ⟨[r₂.counterpart, r₁.counterpart], [], []⟩ := by
    rw [step_settles ⟨[r₁.counterpart], [r₂], []⟩ r₂ r₂.counterpart (List.Mem.head _) h2
        (side_flip_ne r₂) rfl rfl rfl hset4 rfl (nodup_singleton_event r₂), hrem2]
  have hrun : run .empty [r₁, r₁.counterpart, r₂, r₂.counterpart]
      = ⟨[r₂.counterpart, r₁.counterpart], [], []⟩ := by
    show step (step (step (step .empty r₁) r₁.counterpart) r₂) r₂.counterpart = _
    rw [e1, e2, e3, e4]
  rw [hrun]
  show valuesSum [r₂.counterpart, r₁.counterpart] = r₁.value + r₂.value
  simp only [valuesSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    counterpart_value]
  omega

-- ============ 补到后不重计 ============

/-- 补到后：未决结算且总量恰好增加一个读数；此后该事件已在已结算集合中，
    再由 `step_settled_noop` 保证任何重传/重复补到都不重计 -/
theorem backfill_settles_once (s : VState) (p r : Reading)
    (hmem : p ∈ s.pending) (hev : p.event = r.event) (hside : p.side ≠ r.side)
    (hm : p.meter = r.meter) (hsh : p.shift = r.shift) (hv : p.value = r.value)
    (hset : hasEvent s.settled r.event = false) (hcon : hasConflict s.conflicts r.event = false)
    (hnd : (s.pending.map Reading.event).Nodup) :
    settledTotal (step s r) = settledTotal s + r.value ∧
    hasEvent (step s r).settled r.event = true := by
  rw [step_settles s p r hmem hev hside hm hsh hv hset hcon hnd]
  constructor
  · show valuesSum (r :: s.settled) = valuesSum s.settled + r.value
    simp only [valuesSum, List.map_cons, List.sum_cons]
    omega
  · show hasEvent (r :: s.settled) r.event = true
    simp [hasEvent]

-- ============ 归属矛盾：指出来源，保留其他合法读数 ============

/-- 矛盾只隔离该事件，结算总量不变 -/
theorem conflict_total_unchanged (s : VState) (p r : Reading)
    (hmem : p ∈ s.pending) (hev : p.event = r.event)
    (hset : hasEvent s.settled r.event = false) (hcon : hasConflict s.conflicts r.event = false)
    (hnd : (s.pending.map Reading.event).Nodup)
    (hconflict : (p.side = r.side ∧ p ≠ r) ∨
                 (p.side ≠ r.side ∧ ¬ (p.meter = r.meter ∧ p.shift = r.shift ∧ p.value = r.value))) :
    settledTotal (step s r) = settledTotal s := by
  simp only [step_conflict_preserves s p r hmem hev hset hcon hnd hconflict, settledTotal]

/-- 矛盾不影响其他事件的未决读数（其他合法读数保留） -/
theorem conflict_keeps_pending (s : VState) (p r x : Reading)
    (hmem : p ∈ s.pending) (hev : p.event = r.event)
    (hset : hasEvent s.settled r.event = false) (hcon : hasConflict s.conflicts r.event = false)
    (hnd : (s.pending.map Reading.event).Nodup)
    (hconflict : (p.side = r.side ∧ p ≠ r) ∨
                 (p.side ≠ r.side ∧ ¬ (p.meter = r.meter ∧ p.shift = r.shift ∧ p.value = r.value)))
    (hx : x ∈ s.pending) (hxe : x.event ≠ r.event) :
    x ∈ (step s r).pending := by
  rw [step_conflict_preserves s p r hmem hev hset hcon hnd hconflict]
  show x ∈ removeEvent s.pending r.event
  exact mem_removeEvent_of_ne hx hxe

end Handover
