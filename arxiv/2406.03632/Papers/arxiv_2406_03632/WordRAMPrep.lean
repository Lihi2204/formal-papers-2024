module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therese Biedl, Prashant Gokhale, "Finding
   maximum matchings in RDV graphs efficiently", arXiv:2406.03632,
   https://arxiv.org/abs/2406.03632. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03632.WordRAMLayout
import CslibFrontier.Tactic.Realize
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM preprocessing: top-node marking, capacity rounding, and bottom-up bucket sort

This module implements and certifies three `O(|T| + n)` Word-RAM preprocessing subroutines:

1. `markTopProg`: marks all tree nodes `u = top(v)` in `isTop[0..m-1]`.
2. `computePow2Prog`: computes `(P, h)` with `P = 2 ^ h ≥ 2 * K` and `h = Nat.clog 2 (2 * K)`.
3. `bucketSortProg`: linear-time counting/bucket sort ordering vertices `0..n-1` into `ord[0..n-1]`
   in bottom-up (non-increasing `depth(top(v))`) order.

The iterative compressed Euler DFS (`dfsProg`) lives in `Papers.arxiv_2406_03632.WordRAMDFS`.

## Main definitions

- `Papers.arxiv_2406_03632.markTopProg`: marks top nodes of all vertices in `isTop`.
- `Papers.arxiv_2406_03632.computePow2Prog`: power-of-two capacity finder `(P, h)`.
- `Papers.arxiv_2406_03632.bucketSortProg`: bottom-up bucket sort producing `ord[0..n-1]`.

## Main results

- `Papers.arxiv_2406_03632.markTopProg_realizes`, `Papers.arxiv_2406_03632.markTopProg_spec`,
  `Papers.arxiv_2406_03632.validHistory_markTopProg`,
  `Papers.arxiv_2406_03632.memoryCost_markTopProg_le`
- `Papers.arxiv_2406_03632.computePow2Prog_realizes`,
  `Papers.arxiv_2406_03632.computePow2Prog_spec`,
  `Papers.arxiv_2406_03632.validHistory_computePow2Prog`,
  `Papers.arxiv_2406_03632.memoryCost_computePow2Prog_le`
- `Papers.arxiv_2406_03632.bucketSortProg_realizes`,
  `Papers.arxiv_2406_03632.bucketSortProg_spec`,
  `Papers.arxiv_2406_03632.validHistory_bucketSortProg`,
  `Papers.arxiv_2406_03632.memoryCost_bucketSortProg_le`
-/

public section

namespace Papers.arxiv_2406_03632

open SimpleGraph
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

/-! ## Subroutine 1: Top-node marking (`markTopProg`) -/

/-- Single step of `markTopProg`: mark `isTop[top[v]] := 1` and advance `v`. -/
@[expose] def markTopStep (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let base := d.1.1
  let m := d.1.2
  let v := d.2
  let t ← Memory.read (inTopBase m + v)
  Memory.write (isTopBase base + t) 1
  pure (v + 1)

/-- Zero `isTop[0..m-1]` and mark every `top[v]` (`v < n`) as `1`. Input `((base, m), n)`. -/
@[expose] def markTopProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let base := d.1.1
  let m := d.1.2
  let n := d.2
  fillRangeProg ((isTopBase base, 0), m)
  let _ ← iterate markTopStep (base, m) n 0
  pure ()

theorem markTopStep_realizes :
    Realizes .exact markTopStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let ((base, m), v) := d
        Fits w (inTopBase m + v + 1) ∧ Fits w (base + m) ∧
        s.mem (inTopBase m + v) < m)
      (fun _ _ ↦ 0) := by
  unfold markTopStep
  realize
  all_goals
    rcases d with ⟨⟨base, m⟩, v⟩
    obtain ⟨hf1, hf2, hlt⟩ := h
    try dsimp only at *
    have : inTopBase m = 5 + 2 * m := rfl
    have : isTopBase base = base := rfl
    first
    | (refine hf1.of_le ?_; omega)
    | (refine hf2.of_le ?_; omega)

theorem markTopProg_realizes :
    Realizes .exact markTopProg (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d s ↦
        let ((base, m), n) := d
        inTopBase m + n ≤ base ∧ Fits w (base + m) ∧
        ∀ v < n, s.mem (inTopBase m + v) < m)
      (fun _ _ ↦ 0) := by
  unfold markTopProg
  realize [fillRangeProg_realizes, markTopStep_realizes]
  · rcases d with ⟨⟨base, m⟩, n⟩
    exact h.2.1
  · rcases d with ⟨⟨base, m⟩, n⟩
    obtain ⟨hsep, hfit, hlt⟩ := h
    have : isTopBase base = base := rfl
    have hs1_out := (fillRangeProg_mem_eq (base := isTopBase base) (val := 0) (len := m) s).2.2
    refine iterationSafe_repack markTopStep
      (fun w d s ↦ Fits w (inTopBase d.1.2 + d.2 + 1) ∧ Fits w (d.1.1 + d.1.2) ∧
        s.mem (inTopBase d.1.2 + d.2) < d.1.2)
      (fun p : ((ℕ × ℕ) × ℕ) × Unit ↦ (p.1.1.1, p.1.1.2)) ?_
    refine iterationSafe_of_stepInv markTopStep _ w (base, m)
      (fun rem v t ↦ v + rem = n ∧ ∀ u < n, t.mem (inTopBase m + u) = s.mem (inTopBase m + u))
      ?_ ⟨Nat.zero_add _, fun u hu ↦ hs1_out (inTopBase m + u) (by omega)⟩
    intro rem v t ⟨hsum, hmem⟩
    dsimp only
    refine ⟨⟨hfit.of_le (by omega), hfit, by rw [hmem v (by omega)]; exact hlt v (by omega)⟩, ?_⟩
    unfold markTopStep
    dsimp only
    rw [clientResult_bind_read, clientResult_bind_write, clientResult_pure,
      clientState_bind_read, clientState_bind_write, clientState_pure]
    refine ⟨by omega, fun u hu ↦ ?_⟩
    dsimp only
    rw [Function.update_of_ne (by omega), hmem u hu]

theorem markTopProg_spec (inst : BoundedLeafInstance) {s : Memory.State}
    (hL : InputLoaded inst s) :
    let base := scratchBase inst.m inst.n inst.L
    let s' := (Memory.spec 0).clientState s (markTopProg ((base, inst.m), inst.n))
    s'.frontier = s.frontier ∧
    (∀ u : Fin inst.m, s'.mem (isTopBase base + u.1) = if inst.isTopBool u then 1 else 0) ∧
    (∀ a, (a < isTopBase base ∨ isTopBase base + inst.m ≤ a) → s'.mem a = s.mem a) := by
  set base := scratchBase inst.m inst.n inst.L
  have hbase : base = 6 + 2 * inst.m + 2 * inst.n + inst.L := rfl
  have his : isTopBase base = base := rfl
  have hin : inTopBase inst.m = 5 + 2 * inst.m := rfl
  dsimp only
  unfold markTopProg
  dsimp only
  rw [clientState_bind, clientState_bind]
  set s1 := (Memory.spec 0).clientState s (fillRangeProg ((isTopBase base, 0), inst.m))
  obtain ⟨hfr1, hset1, hout1⟩ :=
    fillRangeProg_mem_eq (base := isTopBase base) (val := 0) (len := inst.m) s
  have hinv := iterate_invariant_of markTopStep (base, inst.m)
    (fun rem (v : ℕ) t ↦
      v + rem = inst.n ∧
      t.frontier = s.frontier ∧
      (∀ u : Fin inst.m, t.mem (isTopBase base + u.1) =
        if ∃ k : Fin inst.n, k.1 < v ∧ inst.rep.top k = u then 1 else 0) ∧
      (∀ a, (a < isTopBase base ∨ isTopBase base + inst.m ≤ a) → t.mem a = s.mem a))
    (fun rem v t ⟨hsum, hfr, hval, hout⟩ ↦ by
      unfold markTopStep
      dsimp only
      rw [clientResult_bind_read, clientResult_bind_write, clientResult_pure,
        clientState_bind_read, clientState_bind_write, clientState_pure]
      have htop_v : t.mem (inTopBase inst.m + v) = (inst.rep.top ⟨v, by omega⟩).1 := by
        rw [hout (inTopBase inst.m + v) (by omega)]
        exact hL.2.2.2.2.2.2.1 ⟨v, by omega⟩
      rw [htop_v]
      refine ⟨by omega, hfr, fun u ↦ ?_, fun a ha ↦ ?_⟩
      · dsimp only
        by_cases hu : inst.rep.top ⟨v, by omega⟩ = u
        · have heq : isTopBase base + u.1 = isTopBase base + (inst.rep.top ⟨v, by omega⟩).1 := by
            rw [hu]
          rw [heq, Function.update_self,
            ite_eq_left ⟨⟨v, by omega⟩, by dsimp only; omega, hu⟩]
        · have hne : isTopBase base + u.1 ≠ isTopBase base + (inst.rep.top ⟨v, by omega⟩).1 := by
            intro h; exact hu (Fin.ext (by omega))
          rw [Function.update_of_ne hne, hval u]
          have hiff : (∃ k : Fin inst.n, k.1 < v ∧ inst.rep.top k = u) ↔
              (∃ k : Fin inst.n, k.1 < v + 1 ∧ inst.rep.top k = u) := by
            constructor
            · rintro ⟨k, hk, htop⟩; exact ⟨k, by omega, htop⟩
            · rintro ⟨k, hk, htop⟩
              by_cases hkv : k.1 = v
              · have hk' : k = ⟨v, by omega⟩ := Fin.ext hkv
                have : inst.rep.top ⟨v, by omega⟩ = u := by rwa [← hk']
                exact (hu this).elim
              · exact ⟨k, by omega, htop⟩
          simp only [hiff]
      · dsimp only
        have hlt : (inst.rep.top ⟨v, by omega⟩).1 < inst.m := (inst.rep.top ⟨v, by omega⟩).2
        rw [Function.update_of_ne (by omega)]
        exact hout a ha)
    (n := inst.n) (a := 0) (s := s1)
    ⟨Nat.zero_add _, hfr1, fun u ↦ by
      rw [hset1 u.1 u.2]
      have : ¬∃ k : Fin inst.n, k.1 < 0 ∧ inst.rep.top k = u := by rintro ⟨_, hk, _⟩; omega
      rw [ite_eq_right this], hout1⟩
  obtain ⟨hsum, hfr, hval, hout⟩ := hinv
  rw [clientState_pure]
  refine ⟨hfr, fun u ↦ ?_, hout⟩
  rw [hval u]
  have hiff : (∃ k : Fin inst.n, k.1 < ((Memory.spec 0).clientResult s1
      (iterate markTopStep (base, inst.m) inst.n 0)) ∧ inst.rep.top k = u) ↔
      inst.isTopBool u = true := by
    rw [inst.isTopBool_eq_true_iff]
    constructor
    · rintro ⟨k, _, htop⟩; exact ⟨k, htop⟩
    · rintro ⟨k, htop⟩; exact ⟨k, by omega, htop⟩
  by_cases hT : inst.isTopBool u = true
  · rw [ite_eq_left (hiff.mpr hT), ite_eq_left hT]
  · rw [ite_eq_right (fun hc ↦ hT (hiff.mp hc)), ite_eq_right hT]

theorem validHistory_markTopProg {w : ℕ} (inst : BoundedLeafInstance) {s : Memory.State}
    (hs : Memory.WellFormed w s ∧ rdvWorkspace inst.m inst.n inst.L ≤ s.frontier)
    (hL : InputLoaded inst s) :
    let base := scratchBase inst.m inst.n inst.L
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (markTopProg ((base, inst.m), inst.n))) := by
  set base := scratchBase inst.m inst.n inst.L
  have hbase : base = 6 + 2 * inst.m + 2 * inst.n + inst.L := rfl
  have his : isTopBase base = base := rfl
  have hin : inTopBase inst.m = 5 + 2 * inst.m := rfl
  have hws : rdvWorkspace inst.m inst.n inst.L = 12 * inst.m + 24 * inst.n + inst.L + 11 := rfl
  unfold markTopProg
  dsimp only
  have hv1 := validHistory_fillRangeProg (F := rdvWorkspace inst.m inst.n inst.L)
    (base := isTopBase base) (val := 0) (len := inst.m) hs
    (by omega) (hs.1.frontier_fits.of_le (Nat.zero_le _))
  set s1 := (Memory.spec 0).clientState s (fillRangeProg ((isTopBase base, 0), inst.m))
  have hs1 : Memory.WellFormed w s1 ∧ rdvWorkspace inst.m inst.n inst.L ≤ s1.frontier :=
    ⟨wellFormed_clientState hs.1 hv1,
      MonotoneMemInv.pres (Inv := fun t ↦ rdvWorkspace inst.m inst.n inst.L ≤ t.frontier) hs.2 hv1⟩
  have hL1 : InputLoaded inst s1 := inputLoaded_of_mem_eq hL fun a ha ↦
    (fillRangeProg_mem_eq (base := isTopBase base) (val := 0) (len := inst.m) s).2.2 a (by omega)
  refine validHistory_bind_step hv1 (validHistory_bind_step ?_ (validHistory_pure _ _ _))
  have h1fit : Fits w 1 := hs.1.frontier_fits.of_le (by omega)
  refine validHistory_iterate_stepInv
    (Inv := fun rem (v : ℕ) t ↦
      v + rem = inst.n ∧ Memory.WellFormed w t ∧
      rdvWorkspace inst.m inst.n inst.L ≤ t.frontier ∧ InputLoaded inst t)
    markTopStep (base, inst.m) inst.n 0 s1
    ⟨Nat.zero_add _, hs1.1, hs1.2, hL1⟩
    fun rem v t ⟨hsum, hwf, hfr, hLt⟩ ↦ ?_
  have htop_v : t.mem (inTopBase inst.m + v) = (inst.rep.top ⟨v, by omega⟩).1 :=
    hLt.2.2.2.2.2.2.1 ⟨v, by omega⟩
  have hlt : t.mem (inTopBase inst.m + v) < inst.m := by
    rw [htop_v]; exact (inst.rep.top ⟨v, by omega⟩).2
  have hvstep : (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (markTopStep ((base, inst.m), v))) := by
    unfold markTopStep
    dsimp only
    exact validHistory_read_bind (by omega)
      (validHistory_write_bind (by omega) h1fit (validHistory_pure _ _ _))
  refine ⟨hvstep, ?_⟩
  have hres : (Memory.spec 0).clientResult t (markTopStep ((base, inst.m), v)) = v + 1 := by
    unfold markTopStep; dsimp only
    rw [clientResult_bind_read, clientResult_bind_write, clientResult_pure]
  have hst : (Memory.spec 0).clientState t (markTopStep ((base, inst.m), v)) =
      ⟨Function.update t.mem (isTopBase base + t.mem (inTopBase inst.m + v)) 1, t.frontier⟩ := by
    unfold markTopStep; dsimp only
    rw [clientState_bind_read, clientState_bind_write, clientState_pure]
  rw [hres]
  refine ⟨by omega, wellFormed_clientState hwf hvstep,
    MonotoneMemInv.pres (Inv := fun u ↦ rdvWorkspace inst.m inst.n inst.L ≤ u.frontier) hfr hvstep,
    inputLoaded_of_mem_eq hLt fun a ha ↦ ?_⟩
  rw [hst]; dsimp only; exact Function.update_of_ne (by omega) _ t.mem

theorem memoryCost_markTopProg_le (base m n : ℕ) (s : Memory.State) :
    memoryCost (markTopProg ((base, m), n)) s ≤ m + 2 * n := by
  unfold markTopProg
  dsimp only
  have h1 := memoryCost_fillRangeProg_le ((isTopBase base, 0), m) s
  have h2 : ∀ t, memoryCost (iterate markTopStep (base, m) n 0 >>= fun _ ↦ pure ()) t ≤ 2 * n :=
    fun t ↦ by
      have hit := memoryCost_iterate_le_of markTopStep 2 (base, m)
        (fun v u ↦ by
          unfold markTopStep; dsimp only
          exact memoryCost_read_bind_le fun _ u' ↦
            memoryCost_write_bind_le fun _ u'' ↦ (memoryCost_pure _ u'').le)
        n 0 t
      exact le_trans (memoryCost_bind_le hit fun _ u ↦ (memoryCost_pure () u).le) (by omega)
  exact le_trans (memoryCost_bind_le h1 fun _ t ↦ h2 t) (by omega)

/-! ## Subroutine 3: Power-of-two segment-tree capacity (`computePow2Prog`) -/

/-- Single step of `computePow2Prog`: double `P` and increment `h` while `P < target`. -/
@[expose] def computePow2Step (d : ℕ × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let target := d.1
  let P := d.2.1
  let h := d.2.2
  let _ ← Memory.read 0
  if P < target then
    pure (2 * P, h + 1)
  else
    pure (P, h)

/-- Compute `(P, h)` with `P = 2 ^ h ≥ target` and `h = Nat.clog 2 target` in `target` read-only
steps. -/
@[expose] def computePow2Prog (target : ℕ) : Memory.Prog (ℕ × ℕ) :=
  iterate computePow2Step target target (1, 0)

theorem computePow2Step_realizes :
    Realizes .exact computePow2Step (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ ↦
        let (target, (P, h)) := d
        Fits w (2 * target + 1) ∧ (P < target → P < target ∧ h < target))
      (fun _ _ ↦ 0) := by
  unfold computePow2Step
  realize
  all_goals
    rcases d with ⟨target, ⟨P, h0⟩⟩
    obtain ⟨hfit, hcond⟩ := h
    dsimp only at *
    first
    | omega
    | (refine hfit.of_le ?_; omega)

theorem clientState_computePow2Step (d : ℕ × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (computePow2Step d) = s := by
  unfold computePow2Step; dsimp only
  rw [clientState_bind_read]
  split_ifs <;> rfl

theorem clientState_computePow2Prog (target : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (computePow2Prog target) = s :=
  clientState_iterate_eq_of computePow2Step target (fun _ t ↦ clientState_computePow2Step _ t)
    target (1, 0) s

private theorem computePow2_inv (target : ℕ) (s : Memory.State) :
    let Ph := (Memory.spec 0).clientResult s (computePow2Prog target)
    Ph.1 = 2 ^ Ph.2 ∧ target ≤ Ph.1 ∧ Ph.1 ≤ 2 * target + 1 ∧
    Ph.2 = Nat.clog 2 target ∧
    (∀ w, Fits w (2 * target + 1) →
      iterationSafe computePow2Step
        (fun w d _ ↦ Fits w (2 * d.1 + 1) ∧ (d.2.1 < d.1 → d.2.1 < d.1 ∧ d.2.2 < d.1))
        w target target (1, 0) s) := by
  have hpow_ge : ∀ k : ℕ, k + 1 ≤ 2 ^ k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ']; omega
  have hstep : ∀ rem (Ph : ℕ × ℕ) (t : Memory.State),
      (t = s ∧ Ph.1 = 2 ^ Ph.2 ∧ (Ph.1 < target → Ph.2 + rem + 1 = target) ∧
        (Ph.2 > 0 → 2 ^ (Ph.2 - 1) < target) ∧ Ph.1 ≤ 2 * target + 1) →
      let res := (Memory.spec 0).clientResult t (computePow2Step (target, Ph))
      let t' := (Memory.spec 0).clientState t (computePow2Step (target, Ph))
      (Ph.1 < target → Ph.1 < target ∧ Ph.2 < target) ∧
      (t' = s ∧ res.1 = 2 ^ res.2 ∧ (res.1 < target → res.2 + rem = target) ∧
        (res.2 > 0 → 2 ^ (res.2 - 1) < target) ∧ res.1 ≤ 2 * target + 1) := by
    intro rem ⟨P, h⟩ t ⟨ht, hP, hrem, hprev, hle⟩
    dsimp only at hP hrem hprev hle
    subst ht
    rw [clientState_computePow2Step]
    refine ⟨fun hlt ↦ ⟨hlt, by have := hrem hlt; omega⟩, ?_⟩
    unfold computePow2Step; dsimp only
    rw [clientResult_bind_read]
    by_cases hlt : P < target
    · rw [ite_eq_left hlt, clientResult_pure]
      have hrem' := hrem hlt
      refine ⟨rfl, by dsimp only; rw [hP, pow_succ'], fun _ ↦ by dsimp only; omega,
        fun _ ↦ by dsimp only; simpa [← hP] using hlt, by dsimp only; omega⟩
    · rw [ite_eq_right hlt, clientResult_pure]
      exact ⟨rfl, hP, fun hc ↦ (hlt hc).elim, hprev, hle⟩
  have hinit : s = s ∧ (1 : ℕ) = 2 ^ 0 ∧ ((1 : ℕ) < target → 0 + target = target) ∧
      ((0 : ℕ) > 0 → 2 ^ (0 - 1) < target) ∧ 1 ≤ 2 * target + 1 :=
    ⟨rfl, rfl, fun _ ↦ Nat.zero_add target, fun h ↦ by omega, by omega⟩
  have hfin := iterate_invariant_of computePow2Step target
    (fun rem Ph t ↦ t = s ∧ Ph.1 = 2 ^ Ph.2 ∧ (Ph.1 < target → Ph.2 + rem = target) ∧
      (Ph.2 > 0 → 2 ^ (Ph.2 - 1) < target) ∧ Ph.1 ≤ 2 * target + 1)
    (fun rem Ph t hi ↦ (hstep rem Ph t hi).2)
    (n := target) (a := (1, 0)) (s := s) hinit
  obtain ⟨_, hP, hrem0, hprev, hle⟩ := hfin
  change let Ph := (Memory.spec 0).clientResult s (iterate computePow2Step target target (1, 0)); _
  set Ph := (Memory.spec 0).clientResult s (iterate computePow2Step target target (1, 0))
  have hge : target ≤ Ph.1 := by
    by_contra hlt
    push Not at hlt
    have heq : Ph.2 = target := by have := hrem0 hlt; omega
    have hbig := hpow_ge target
    rw [← heq, ← hP] at hbig
    omega
  have hclog : Ph.2 = Nat.clog 2 target := by
    apply le_antisymm
    · by_cases h0 : Ph.2 = 0
      · omega
      · have hlt := hprev (by omega)
        have hle' := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hlt
        omega
    · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (hP ▸ hge)
  refine ⟨hP, hge, hle, hclog, fun w hfit ↦ ?_⟩
  refine iterationSafe_of_stepInv computePow2Step _ w target
    (fun rem Ph t ↦ t = s ∧ Ph.1 = 2 ^ Ph.2 ∧ (Ph.1 < target → Ph.2 + rem = target) ∧
      (Ph.2 > 0 → 2 ^ (Ph.2 - 1) < target) ∧ Ph.1 ≤ 2 * target + 1)
    (fun rem Ph t hi ↦ ⟨⟨hfit, (hstep rem Ph t hi).1⟩, (hstep rem Ph t hi).2⟩) hinit

theorem computePow2Prog_spec (target : ℕ) (s : Memory.State) :
    let Ph := (Memory.spec 0).clientResult s (computePow2Prog target)
    let s' := (Memory.spec 0).clientState s (computePow2Prog target)
    s' = s ∧ Ph.1 = 2 ^ Ph.2 ∧ target ≤ Ph.1 ∧ Ph.1 ≤ 2 * target + 1 ∧
    Ph.2 = Nat.clog 2 target := by
  obtain ⟨h1, h2, h3, h4, _⟩ := computePow2_inv target s
  exact ⟨clientState_computePow2Prog target s, h1, h2, h3, h4⟩

theorem computePow2Prog_realizes :
    Realizes .exact computePow2Prog (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w target _ ↦ Fits w (2 * target + 1)) (fun _ _ ↦ 0) := by
  unfold computePow2Prog
  realize [computePow2Step_realizes]
  · exact h.of_le (by omega)
  · exact (computePow2_inv d s).2.2.2.2 w h

theorem validHistory_computePow2Prog {w target : ℕ} {s : Memory.State}
    (hs : 1 ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (computePow2Prog target)) := by
  unfold computePow2Prog
  refine validHistory_iterate_stepInv (Inv := fun _ _ t ↦ 1 ≤ t.frontier)
    computePow2Step target target (1, 0) s hs fun _ Ph t ht ↦ ?_
  have hv : (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (computePow2Step (target, Ph))) := by
    unfold computePow2Step; dsimp only
    refine validHistory_read_bind (by omega) ?_
    split_ifs <;> exact validHistory_pure _ _ _
  exact ⟨hv, by rw [clientState_computePow2Step]; exact ht⟩

theorem memoryCost_computePow2Prog_le (target : ℕ) (s : Memory.State) :
    memoryCost (computePow2Prog target) s ≤ target := by
  unfold computePow2Prog
  have h1 := memoryCost_iterate_le_of computePow2Step 1 target
    (fun Ph t ↦ by
      unfold computePow2Step; dsimp only
      exact memoryCost_read_bind_le fun _ t' ↦
        memoryCost_ite_le (k := 0) (memoryCost_pure _ t').le (memoryCost_pure _ t').le)
    target (1, 0) s
  omega

/-! ## Subroutine 4: Bottom-up bucket sort (`bucketSortProg`) -/

/-- Insert vertex `v` at the head of bucket `depth[top[v]]` and advance `v`. -/
@[expose] def bucketInsertStep (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let base := d.1.1.1
  let m := d.1.1.2
  let v := d.2
  let t ← Memory.read (inTopBase m + v)
  let dep ← Memory.read (depthBase base m + t)
  let old ← Memory.read (bucketHeadBase base m + dep)
  Memory.write (bucketNextBase base m + v) old
  Memory.write (bucketHeadBase base m + dep) v
  pure (v + 1)

/-- Single flat extraction step across all `m` buckets (`m - 1` down to `0`) and `n` vertices. -/
@[expose] def bucketExtractStep (d : ((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))) :
    Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let base := d.1.1.1
  let m := d.1.1.2
  let n := d.1.2
  let remD := d.2.1
  let cur := d.2.2.1
  let pos := d.2.2.2
  let _ ← Memory.read 0
  if cur < n then
    Memory.write (ordBase base m n + pos) cur
    let nxt ← Memory.read (bucketNextBase base m + cur)
    pure (remD, (nxt, pos + 1))
  else if 0 < remD then
    let dIdx := remD - 1
    let hd ← Memory.read (bucketHeadBase base m + dIdx)
    pure (dIdx, (hd, pos))
  else
    pure (0, (n, pos))

/-- Linear-time bottom-up bucket sort into `ord[0..n-1]`. Input `((base, m), n)`. -/
@[expose] def bucketSortProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let base := d.1.1
  let m := d.1.2
  let n := d.2
  fillRangeProg ((bucketHeadBase base m, n), m)
  let _ ← iterate bucketInsertStep ((base, m), n) n 0
  let _ ← iterate bucketExtractStep ((base, m), n) (m + n) (m, (n, 0))
  pure ()

theorem bucketInsertStep_realizes :
    Realizes .exact bucketInsertStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let (((base, m), n), v) := d
        6 + 2 * m + n ≤ base ∧ Fits w (ordBase base m n + n) ∧ v < n ∧
        s.mem (inTopBase m + v) < m ∧
        s.mem (depthBase base m + s.mem (inTopBase m + v)) < m)
      (fun _ _ ↦ 0) := by
  unfold bucketInsertStep
  realize
  all_goals
    rcases d with ⟨⟨⟨base, m⟩, n⟩, v⟩
    obtain ⟨hsep, hfit, hv, ht, hd⟩ := h
    try dsimp only at *
    have : inTopBase m = 5 + 2 * m := rfl
    have : depthBase base m = base + m := rfl
    have : bucketHeadBase base m = base + 7 * m := rfl
    have : bucketNextBase base m = base + 10 * m := rfl
    have : ordBase base m n = base + 10 * m + n := rfl
    refine hfit.of_le ?_; omega

theorem bucketExtractStep_realizes :
    Realizes .exact bucketExtractStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ ↦
        let (((base, m), n), (remD, (cur, pos))) := d
        1 ≤ m ∧ Fits w (ordBase base m n + n) ∧ remD ≤ m ∧ (cur < n → pos < n))
      (fun _ _ ↦ 0) := by
  unfold bucketExtractStep
  realize
  all_goals
    rcases d with ⟨⟨⟨base, m⟩, n⟩, ⟨remD, ⟨cur, pos⟩⟩⟩
    obtain ⟨hm1, hfit, hrem, hpos⟩ := h
    dsimp only at *
    have : bucketHeadBase base m = base + 7 * m := rfl
    have : bucketNextBase base m = base + 10 * m := rfl
    have : ordBase base m n = base + 10 * m + n := rfl
    first
    | omega
    | (refine hfit.of_le ?_; omega)

/-- Addresses outside all arrays written by `bucketSortProg`. -/
@[expose] def BucketOutside (base m n a : ℕ) : Prop :=
  (a < bucketHeadBase base m ∨ bucketHeadBase base m + m ≤ a) ∧
  (a < bucketNextBase base m ∨ ordBase base m n + n ≤ a)

/-- Pure list of vertices in bucket `d` after inserting vertices `0 .. k - 1` at the front. -/
private noncomputable def bucketList (inst : BoundedLeafInstance) (k : ℕ) (d : Fin inst.m) :
    List (Fin inst.n) :=
  (((List.finRange inst.n).take k).filter
    (fun v ↦ inst.T.dist inst.root (inst.rep.top v) = d.1)).reverse

/-- Concatenation of all buckets `m - 1` down to `0`. -/
private noncomputable def bucketSortedList (inst : BoundedLeafInstance) : List (Fin inst.n) :=
  ((List.finRange inst.m).reverse.map (bucketList inst inst.n)).flatten

private theorem bucketList_zero (inst : BoundedLeafInstance) (d : Fin inst.m) :
    bucketList inst 0 d = [] := rfl

private theorem bucketList_succ (inst : BoundedLeafInstance) {k : ℕ} (hk : k < inst.n)
    (d : Fin inst.m) :
    bucketList inst (k + 1) d =
      if inst.T.dist inst.root (inst.rep.top ⟨k, hk⟩) = d.1 then
        ⟨k, hk⟩ :: bucketList inst k d
      else bucketList inst k d := by
  unfold bucketList
  have htake : (List.finRange inst.n).take (k + 1) =
      (List.finRange inst.n).take k ++ [⟨k, hk⟩] := by
    rw [List.take_succ_eq_append_getElem (by simpa using hk)]
    simp
  rw [htake, List.filter_append, List.reverse_append]
  simp only [List.filter_cons, List.filter_nil]
  split_ifs <;> simp_all

private theorem mem_bucketList_iff (inst : BoundedLeafInstance) {k : ℕ} (hk : k ≤ inst.n)
    (d : Fin inst.m) (v : Fin inst.n) :
    v ∈ bucketList inst k d ↔ v.1 < k ∧ inst.T.dist inst.root (inst.rep.top v) = d.1 := by
  unfold bucketList
  simp only [List.mem_reverse, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hv, hd⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    simp only [List.length_take, List.length_finRange, Nat.min_eq_left hk] at hi
    simp only [List.getElem_take, List.getElem_finRange] at hd ⊢
    exact ⟨hi, hd⟩
  · rintro ⟨hvk, hd⟩
    refine ⟨?_, hd⟩
    have hmem : ((List.finRange inst.n).take k)[v.1]'(by simp; omega) = v := by
      simp
    rw [← hmem]
    exact List.getElem_mem _

private theorem bucketList_nodup (inst : BoundedLeafInstance) (k : ℕ) (d : Fin inst.m) :
    (bucketList inst k d).Nodup :=
  List.nodup_reverse.mpr ((List.nodup_finRange inst.n).take.filter _)

private theorem bucketSortedList_count (inst : BoundedLeafInstance) (v : Fin inst.n) :
    (bucketSortedList inst).count v = 1 := by
  unfold bucketSortedList
  rw [List.count_flatten]
  set d₀ : Fin inst.m := ⟨inst.T.dist inst.root (inst.rep.top v), by
    simpa only [Fintype.card_fin] using inst.toOrderedRootedTree.dist_lt_card (inst.rep.top v)⟩
  have hcnt : ∀ d : Fin inst.m, (bucketList inst inst.n d).count v = if d = d₀ then 1 else 0 := by
    intro d
    by_cases hd : d = d₀
    · subst hd
      rw [ite_eq_left rfl, List.count_eq_one_of_mem (bucketList_nodup inst inst.n d₀)]
      exact (mem_bucketList_iff inst le_rfl d₀ v).mpr ⟨v.2, rfl⟩
    · rw [ite_eq_right hd, List.count_eq_zero]
      intro hmem
      have h1 := ((mem_bucketList_iff inst le_rfl d v).mp hmem).2
      exact hd (Fin.ext h1.symm)
  rw [List.map_map]
  have hfn : (List.count v ∘ bucketList inst inst.n) = fun d ↦ if d = d₀ then 1 else 0 :=
    funext hcnt
  rw [hfn, List.map_reverse, List.sum_reverse]
  have hsum : ((List.finRange inst.m).map (fun d ↦ if d = d₀ then 1 else 0)).sum =
      ∑ d : Fin inst.m, (if d = d₀ then 1 else 0) :=
    (Fin.sum_univ_def (fun d : Fin inst.m ↦ if d = d₀ then 1 else 0)).symm
  rw [hsum]
  simp

private theorem bucketSortedList_nodup (inst : BoundedLeafInstance) :
    (bucketSortedList inst).Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro v; rw [bucketSortedList_count inst v]

private theorem bucketSortedList_length (inst : BoundedLeafInstance) :
    (bucketSortedList inst).length = inst.n := by
  have hperm : (bucketSortedList inst).Perm (List.finRange inst.n) := by
    rw [List.perm_iff_count]
    intro v
    rw [bucketSortedList_count inst v, List.count_eq_one_of_mem (List.nodup_finRange inst.n)
      (List.mem_finRange v)]
  rw [hperm.length_eq, List.length_finRange]

private theorem bucketSortedList_pairwise (inst : BoundedLeafInstance) :
    (bucketSortedList inst).Pairwise fun u v ↦
      inst.T.dist inst.root (inst.rep.top v) ≤ inst.T.dist inst.root (inst.rep.top u) := by
  unfold bucketSortedList
  rw [List.pairwise_flatten]
  refine ⟨?_, ?_⟩
  · intro l hl
    rw [List.mem_map] at hl
    obtain ⟨d, _, rfl⟩ := hl
    refine List.pairwise_iff_getElem.mpr fun i j hi hj _ ↦ ?_
    have h1 := ((mem_bucketList_iff inst le_rfl d _).mp (List.getElem_mem hi)).2
    have h2 := ((mem_bucketList_iff inst le_rfl d _).mp (List.getElem_mem hj)).2
    omega
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_
      (List.pairwise_reverse.mpr (List.pairwise_lt_finRange inst.m))
    intro d₁ d₂ _ _ hgt u hu v hv
    have h1 := ((mem_bucketList_iff inst le_rfl d₁ u).mp hu).2
    have h2 := ((mem_bucketList_iff inst le_rfl d₂ v).mp hv).2
    have hgt' : d₂.1 < d₁.1 := hgt
    omega

/-- Linked-list representation of a list `l : List (Fin n)` inside `bucketNextBase` starting at
head word `hd`. -/
private def NextChainMatches (base m n : ℕ) (hd : ℕ) (l : List (Fin n)) (t : Memory.State) :
    Prop :=
  match l with
  | [] => hd = n
  | v :: rest => hd = v.1 ∧ NextChainMatches base m n (t.mem (bucketNextBase base m + v.1)) rest t

private theorem nextChainMatches_of_mem_eq {base m n hd : ℕ} {l : List (Fin n)}
    {t₁ t₂ : Memory.State}
    (h : NextChainMatches base m n hd l t₁)
    (heq : ∀ v ∈ l, t₂.mem (bucketNextBase base m + v.1) = t₁.mem (bucketNextBase base m + v.1)) :
    NextChainMatches base m n hd l t₂ := by
  induction l generalizing hd with
  | nil => exact h
  | cons v rest ih =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨h1, ?_⟩
    rw [heq v List.mem_cons_self]
    exact ih h2 fun u hu ↦ heq u (List.mem_cons_of_mem v hu)

/-- Remaining suffix list for bucket extraction at `remD` with current bucket tail `curTail`. -/
private noncomputable def bucketRemList (inst : BoundedLeafInstance) (remD : ℕ)
    (curTail : List (Fin inst.n)) : List (Fin inst.n) :=
  curTail ++ (((List.finRange inst.m).take remD).reverse.map (bucketList inst inst.n)).flatten

/-- Loop invariant for `bucketExtractStep`. -/
private def BucketExtInv (inst : BoundedLeafInstance) (s s2 : Memory.State)
    (rem : ℕ) (st : ℕ × (ℕ × ℕ)) (t : Memory.State) : Prop :=
  let base := scratchBase inst.m inst.n inst.L
  let m := inst.m
  let n := inst.n
  ∃ curTail : List (Fin n),
    st.1 ≤ m ∧ st.2.2 + (bucketRemList inst st.1 curTail).length = n ∧
    rem = st.1 + (bucketRemList inst st.1 curTail).length ∧
    t.frontier = s.frontier ∧
    (∀ a, BucketOutside base m n a → t.mem a = s.mem a) ∧
    (∀ d : Fin m, t.mem (bucketHeadBase base m + d.1) = s2.mem (bucketHeadBase base m + d.1)) ∧
    (∀ v : Fin n, t.mem (bucketNextBase base m + v.1) = s2.mem (bucketNextBase base m + v.1)) ∧
    NextChainMatches base m n st.2.1 curTail t ∧
    (∀ i : Fin n, i.1 < st.2.2 → t.mem (ordBase base m n + i.1) =
      ((bucketSortedList inst)[i.1]'(by rw [bucketSortedList_length]; exact i.2)).1) ∧
    (bucketSortedList inst).take st.2.2 ++ bucketRemList inst st.1 curTail =
      bucketSortedList inst

private theorem bucketExtract_step (inst : BoundedLeafInstance) {s s2 : Memory.State}
    (hch2 : ∀ d : Fin inst.m,
      NextChainMatches (scratchBase inst.m inst.n inst.L) inst.m inst.n
        (s2.mem (bucketHeadBase (scratchBase inst.m inst.n inst.L) inst.m + d.1))
        (bucketList inst inst.n d) s2)
    (rem : ℕ) (st : ℕ × (ℕ × ℕ)) (t : Memory.State)
    (hi : BucketExtInv inst s s2 (rem + 1) st t) :
    let base := scratchBase inst.m inst.n inst.L
    let r' := (Memory.spec 0).clientResult t (bucketExtractStep (((base, inst.m), inst.n), st))
    let t' := (Memory.spec 0).clientState t (bucketExtractStep (((base, inst.m), inst.n), st))
    (st.1 ≤ inst.m ∧ (st.2.1 < inst.n → st.2.2 < inst.n)) ∧
    BucketExtInv inst s s2 rem r' t' ∧
    (∀ w, Memory.WellFormed w t → rdvWorkspace inst.m inst.n inst.L ≤ t.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (bucketExtractStep (((base, inst.m), inst.n), st)))) := by
  dsimp only [BucketExtInv] at hi ⊢
  have hm := inst.hm
  have hbase : scratchBase inst.m inst.n inst.L = 6 + 2 * inst.m + 2 * inst.n + inst.L := rfl
  have hws : rdvWorkspace inst.m inst.n inst.L = 12 * inst.m + 24 * inst.n + inst.L + 11 := rfl
  have hbhB : bucketHeadBase (scratchBase inst.m inst.n inst.L) inst.m =
      scratchBase inst.m inst.n inst.L + 7 * inst.m := rfl
  have hbnB : bucketNextBase (scratchBase inst.m inst.n inst.L) inst.m =
      scratchBase inst.m inst.n inst.L + 10 * inst.m := rfl
  have hordB : ordBase (scratchBase inst.m inst.n inst.L) inst.m inst.n =
      scratchBase inst.m inst.n inst.L + 10 * inst.m + inst.n := rfl
  rcases st with ⟨remD, ⟨cur, pos⟩⟩
  obtain ⟨curTail, hremD, hlen_eq, hrem_eq, hfr, hout, hbh, hbn, hchT, hord, hcat⟩ := hi
  dsimp only at hremD hlen_eq hrem_eq hchT hord hcat
  cases curTail with
  | cons v rest =>
    obtain ⟨hcur_eq, hch_rest⟩ := hchT
    have hcur_lt : cur < inst.n := by rw [hcur_eq]; exact v.2
    have hpos_lt : pos < inst.n := by
      dsimp only [bucketRemList] at hlen_eq
      simp only [List.length_append, List.length_cons] at hlen_eq; omega
    have hlen_take : ((bucketSortedList inst).take pos).length = pos := by
      rw [List.length_take, bucketSortedList_length]; omega
    have hv_eq_ord : (bucketSortedList inst)[pos]'(by rw [bucketSortedList_length]; omega) = v := by
      have h := congrArg (fun l : List (Fin inst.n) ↦ l[pos]?) hcat
      rw [List.getElem?_append_right (by rw [hlen_take]), hlen_take, Nat.sub_self] at h
      conv_rhs at h => rw [List.getElem?_eq_getElem (by rw [bucketSortedList_length]; omega)]
      dsimp only [bucketRemList] at h
      rw [List.cons_append, List.getElem?_cons_zero] at h
      exact (Option.some.inj h).symm
    refine ⟨⟨hremD, fun _ ↦ hpos_lt⟩, ?_, ?_⟩
    · refine ⟨rest, ?_⟩
      unfold bucketExtractStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read, ite_eq_left hcur_lt,
        clientResult_bind_write, clientResult_bind_read, clientResult_pure,
        clientState_bind_write, clientState_bind_read, clientState_pure]
      dsimp only
      rw [Function.update_of_ne (by omega)]
      have hlen_rest : (bucketRemList inst remD (v :: rest)).length =
          (bucketRemList inst remD rest).length + 1 := by
        dsimp only [bucketRemList]; simp
      refine ⟨hremD, by omega, by omega, hfr, fun a ha ↦ ?_, fun d ↦ ?_, fun u ↦ ?_, ?_,
        fun i hi ↦ ?_, ?_⟩
      · unfold BucketOutside at ha; rw [Function.update_of_ne (by omega)]; exact hout a ha
      · rw [Function.update_of_ne (by omega)]; exact hbh d
      · rw [Function.update_of_ne (by omega)]; exact hbn u
      · rw [hcur_eq]
        exact nextChainMatches_of_mem_eq hch_rest fun u _ ↦
          Function.update_of_ne (by omega) _ t.mem
      · by_cases hip : i.1 = pos
        · have hi_eq : i = ⟨pos, hpos_lt⟩ := Fin.ext hip
          subst hi_eq; dsimp only; rw [Function.update_self, hv_eq_ord, hcur_eq]
        · rw [Function.update_of_ne (by omega)]; exact hord i (by omega)
      · rw [List.take_succ_eq_append_getElem (by rw [bucketSortedList_length]; omega),
          hv_eq_ord, List.append_assoc]
        simpa only [bucketRemList, List.cons_append, List.singleton_append, List.nil_append]
          using hcat
    · intro w hwf hfr_t
      unfold bucketExtractStep; dsimp only
      refine validHistory_read_bind (by omega) ?_
      rw [ite_eq_left hcur_lt]
      refine validHistory_write_bind (by omega) (hwf.frontier_fits.of_le (by omega)) ?_
      exact validHistory_read_bind (by dsimp only; omega) (validHistory_pure _ _ _)
  | nil =>
    have hcur_eq : cur = inst.n := hchT
    have hnot_lt : ¬(cur < inst.n) := by omega
    have hremD_pos : 0 < remD := by
      by_contra h0
      have hremD0 : remD = 0 := by omega
      subst hremD0
      dsimp only [bucketRemList] at hrem_eq
      simp at hrem_eq
    set d₀ : Fin inst.m := ⟨remD - 1, by omega⟩
    refine ⟨⟨hremD, fun hc ↦ (hnot_lt hc).elim⟩, ?_, ?_⟩
    · refine ⟨bucketList inst inst.n d₀, ?_⟩
      unfold bucketExtractStep; dsimp only
      rw [clientResult_bind_read, clientState_bind_read, ite_eq_right hnot_lt,
        ite_eq_left hremD_pos, clientResult_bind_read, clientResult_pure,
        clientState_bind_read, clientState_pure]
      have hrem_split : bucketRemList inst remD [] =
          bucketRemList inst (remD - 1) (bucketList inst inst.n d₀) := by
        dsimp only [bucketRemList]
        have htake : (List.finRange inst.m).take remD =
            (List.finRange inst.m).take (remD - 1) ++ [d₀] := by
          conv_lhs => rw [show remD = (remD - 1) + 1 by omega]
          rw [List.take_succ_eq_append_getElem (by simp; omega)]
          simp [d₀]
        rw [htake, List.reverse_append, List.map_append, List.flatten_append]
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
          List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      refine ⟨by omega, by rw [← hrem_split]; exact hlen_eq,
        by rw [← hrem_split]; omega, hfr, hout, hbh, hbn, ?_, hord,
          by rw [← hrem_split]; exact hcat⟩
      rw [hbh d₀]
      exact nextChainMatches_of_mem_eq (hch2 d₀) fun u _ ↦ hbn u
    · intro w hwf hfr_t
      unfold bucketExtractStep; dsimp only
      refine validHistory_read_bind (by omega) ?_
      rw [ite_eq_right hnot_lt, ite_eq_left hremD_pos]
      exact validHistory_read_bind (by omega) (validHistory_pure _ _ _)

private theorem bucketSortProg_run (inst : BoundedLeafInstance) {s : Memory.State}
    (hL : InputLoaded inst s)
    (hdep : ∀ u : Fin inst.m,
      s.mem (depthBase (scratchBase inst.m inst.n inst.L) inst.m + u.1) =
        inst.T.dist inst.root u) :
    let base := scratchBase inst.m inst.n inst.L
    let s' := (Memory.spec 0).clientState s (bucketSortProg ((base, inst.m), inst.n))
    s'.frontier = s.frontier ∧
    (∀ a, BucketOutside base inst.m inst.n a → s'.mem a = s.mem a) ∧
    (∃ σ : Fin inst.n ≃ Fin inst.n,
      inst.rep.IsBottomUpOrder σ ∧
      ∀ i : Fin inst.n, s'.mem (ordBase base inst.m inst.n + i.1) = (σ i).1) ∧
    (∀ w, Fits w (ordBase base inst.m inst.n + inst.n) →
      let s1 := (Memory.spec 0).clientState s (fillRangeProg ((bucketHeadBase base inst.m, inst.n),
        inst.m))
      let s2 := (Memory.spec 0).clientState s1
        (iterate bucketInsertStep ((base, inst.m), inst.n) inst.n 0)
      iterationSafe bucketInsertStep
        (fun w d t ↦
          let (((b, m), n), v) := d
          6 + 2 * m + n ≤ b ∧ Fits w (ordBase b m n + n) ∧ v < n ∧
          t.mem (inTopBase m + v) < m ∧
          t.mem (depthBase b m + t.mem (inTopBase m + v)) < m)
        w ((base, inst.m), inst.n) inst.n 0 s1 ∧
      iterationSafe bucketExtractStep
        (fun w d _ ↦
          let (((b, m), n), (remD, (cur, pos))) := d
          1 ≤ m ∧ Fits w (ordBase b m n + n) ∧ remD ≤ m ∧ (cur < n → pos < n))
        w ((base, inst.m), inst.n) (inst.m + inst.n) (inst.m, (inst.n, 0)) s2) ∧
    (∀ w, Memory.WellFormed w s → rdvWorkspace inst.m inst.n inst.L ≤ s.frontier →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (bucketSortProg ((base, inst.m), inst.n)))) := by
  set base := scratchBase inst.m inst.n inst.L
  set m := inst.m
  set n := inst.n
  have hm := inst.hm
  have hbase : base = 6 + 2 * m + 2 * n + inst.L := rfl
  have hws : rdvWorkspace m n inst.L = 12 * m + 24 * n + inst.L + 11 := rfl
  have hinTop : inTopBase m = 5 + 2 * m := rfl
  have hdepB : depthBase base m = base + m := rfl
  have hbhB : bucketHeadBase base m = base + 7 * m := rfl
  have hbnB : bucketNextBase base m = base + 10 * m := rfl
  have hordB : ordBase base m n = base + 10 * m + n := rfl
  set s1 := (Memory.spec 0).clientState s (fillRangeProg ((bucketHeadBase base m, n), m))
  obtain ⟨hfr1, hset1, hout1⟩ :=
    fillRangeProg_mem_eq (base := bucketHeadBase base m) (val := n) (len := m) s
  have hins_step : ∀ rem (v : ℕ) (t : Memory.State),
      (v + rem + 1 = n ∧ t.frontier = s.frontier ∧
        (∀ a, BucketOutside base m n a → t.mem a = s.mem a) ∧
        (∀ d : Fin m, NextChainMatches base m n (t.mem (bucketHeadBase base m + d.1))
          (bucketList inst v d) t)) →
      let t' := (Memory.spec 0).clientState t (bucketInsertStep (((base, m), n), v))
      let r' := (Memory.spec 0).clientResult t (bucketInsertStep (((base, m), n), v))
      (t.mem (inTopBase m + v) < m ∧ t.mem (depthBase base m + t.mem (inTopBase m + v)) < m) ∧
      (r' = v + 1 ∧ t'.frontier = s.frontier ∧
        (∀ a, BucketOutside base m n a → t'.mem a = s.mem a) ∧
        (∀ d : Fin m, NextChainMatches base m n (t'.mem (bucketHeadBase base m + d.1))
          (bucketList inst (v + 1) d) t')) ∧
      (∀ w, Memory.WellFormed w t → rdvWorkspace m n inst.L ≤ t.frontier →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (bucketInsertStep (((base, m), n), v)))) := by
    intro rem v t ⟨hsum, hfr, hout, hch⟩
    have hv_lt : v < n := by omega
    set vFin : Fin n := ⟨v, hv_lt⟩
    have htop_v : t.mem (inTopBase m + v) = (inst.rep.top vFin).1 := by
      rw [hout _ ⟨Or.inl (by omega), Or.inl (by omega)⟩]
      exact hL.2.2.2.2.2.2.1 vFin
    have hdep_v : t.mem (depthBase base m + (inst.rep.top vFin).1) =
        inst.T.dist inst.root (inst.rep.top vFin) := by
      rw [hout _ ⟨Or.inl (by omega), Or.inl (by omega)⟩]
      exact hdep (inst.rep.top vFin)
    have hdep_lt : inst.T.dist inst.root (inst.rep.top vFin) < m := by
      simpa only [Fintype.card_fin] using inst.toOrderedRootedTree.dist_lt_card (inst.rep.top vFin)
    set d₀ : Fin m := ⟨inst.T.dist inst.root (inst.rep.top vFin), hdep_lt⟩
    refine ⟨⟨by rw [htop_v]; exact (inst.rep.top vFin).2, by rw [htop_v, hdep_v]; exact hdep_lt⟩,
      ?_, ?_⟩
    · unfold bucketInsertStep; dsimp only
      rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
        clientResult_bind_write, clientResult_bind_write, clientResult_pure,
        clientState_bind_read, clientState_bind_read, clientState_bind_read,
        clientState_bind_write, clientState_bind_write, clientState_pure,
        htop_v, hdep_v]
      refine ⟨rfl, hfr, fun a ha ↦ ?_, fun d ↦ ?_⟩
      · dsimp only; unfold BucketOutside at ha
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hout a ha
      · rw [bucketList_succ inst hv_lt d]
        have hv_nmem : ∀ u ∈ bucketList inst v d, u ≠ vFin := fun u hu hEq ↦ by
          have h1 := ((mem_bucketList_iff inst (by omega) d u).mp hu).1
          rw [hEq] at h1; exact Nat.lt_irrefl v h1
        have hch_pres : ∀ hd, NextChainMatches base m n hd (bucketList inst v d) t →
            NextChainMatches base m n hd (bucketList inst v d)
              ⟨Function.update (Function.update t.mem (bucketNextBase base m + v)
                (t.mem (bucketHeadBase base m + d₀.1))) (bucketHeadBase base m + d₀.1) v,
                t.frontier⟩ := fun hd h ↦
          nextChainMatches_of_mem_eq h fun u hu ↦ by
            dsimp only
            have hne1 : bucketNextBase base m + u.1 ≠ bucketHeadBase base m + d₀.1 := by omega
            have hne2 : bucketNextBase base m + u.1 ≠ bucketNextBase base m + v := by
              intro hEq; exact hv_nmem u hu (Fin.ext (by dsimp only [vFin]; omega))
            rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
        by_cases hd0 : d = d₀
        · subst hd0
          rw [ite_eq_left rfl]
          dsimp only [NextChainMatches]
          refine ⟨by rw [Function.update_self], ?_⟩
          rw [Function.update_of_ne (by omega), Function.update_self]
          exact hch_pres _ (hch d₀)
        · have hne_d : inst.T.dist inst.root (inst.rep.top vFin) ≠ d.1 := fun h ↦
            hd0 (Fin.ext h.symm)
          rw [ite_eq_right hne_d]
          dsimp only
          have hne_addr : bucketHeadBase base m + d.1 ≠ bucketHeadBase base m + d₀.1 := fun h ↦
            hd0 (Fin.ext (by omega))
          rw [Function.update_of_ne hne_addr, Function.update_of_ne (by omega)]
          exact hch_pres _ (hch d)
    · intro w hwf hfr_t
      unfold bucketInsertStep; dsimp only
      refine validHistory_read_bind (by omega) ?_; rw [htop_v]
      refine validHistory_read_bind (by omega) ?_; rw [hdep_v]
      refine validHistory_read_bind (by omega) ?_
      refine validHistory_write_bind (by omega) (hwf.mem_fits _) ?_
      exact validHistory_write_bind (by dsimp only; omega) (hwf.frontier_fits.of_le (by omega))
        (validHistory_pure _ _ _)
  have hins_init : 0 + n = n ∧ s1.frontier = s.frontier ∧
      (∀ a, BucketOutside base m n a → s1.mem a = s.mem a) ∧
      (∀ d : Fin m, NextChainMatches base m n (s1.mem (bucketHeadBase base m + d.1))
        (bucketList inst 0 d) s1) :=
    ⟨Nat.zero_add n, hfr1, fun a ha ↦ hout1 a ha.1, fun d ↦ by
      rw [bucketList_zero]; exact hset1 d.1 d.2⟩
  set s2 := (Memory.spec 0).clientState s1 (iterate bucketInsertStep ((base, m), n) n 0)
  have hins_fin := iterate_invariant_of bucketInsertStep ((base, m), n)
    (fun rem v t ↦ v + rem = n ∧ t.frontier = s.frontier ∧
      (∀ a, BucketOutside base m n a → t.mem a = s.mem a) ∧
      (∀ d : Fin m, NextChainMatches base m n (t.mem (bucketHeadBase base m + d.1))
        (bucketList inst v d) t))
    (fun rem v t hi ↦ by
      obtain ⟨_, ⟨hr, hfr', hout', hch'⟩, _⟩ := hins_step rem v t hi
      exact ⟨by rw [hr]; omega, hfr', hout', by rw [hr]; exact hch'⟩)
    hins_init
  obtain ⟨hv_end, hfr2, hout2, hch2⟩ := hins_fin
  have hv_eq_n : (Memory.spec 0).clientResult s1 (iterate bucketInsertStep ((base, m), n) n 0) =
    n := by omega
  rw [hv_eq_n] at hch2
  have hext_init : BucketExtInv inst s s2 (m + n) (m, (n, 0)) s2 := by
    dsimp only [BucketExtInv]
    refine ⟨[], le_rfl, ?_, ?_, hfr2, hout2, fun _ ↦ rfl, fun _ ↦ rfl, rfl,
      fun _ h ↦ by omega, ?_⟩
    · dsimp only [bucketRemList]
      rw [List.take_of_length_le (by simp [m]), List.nil_append]
      exact (Nat.zero_add _).trans (bucketSortedList_length inst)
    · dsimp only [bucketRemList]
      rw [List.take_of_length_le (by simp [m]), List.nil_append]
      change m + n = m + (bucketSortedList inst).length
      rw [bucketSortedList_length inst]
    · dsimp only [bucketRemList]
      rw [List.take_zero, List.nil_append, List.take_of_length_le (by simp [m]), List.nil_append]
      rfl
  set s3 := (Memory.spec 0).clientState s2
    (iterate bucketExtractStep ((base, m), n) (m + n) (m, (n, 0)))
  have hext_fin := iterate_invariant_of bucketExtractStep ((base, m), n)
    (BucketExtInv inst s s2)
    (fun rem st t hi ↦ (bucketExtract_step inst hch2 rem st t hi).2.1)
    (n := m + n) (a := (m, (n, 0))) (s := s2) hext_init
  dsimp only [BucketExtInv] at hext_fin
  obtain ⟨curTailEnd, _, hlen_end, hrem0, hfr3, hout3, _, _, _, hord3, _⟩ := hext_fin
  have hpos_end : ((Memory.spec 0).clientResult s2
      (iterate bucketExtractStep ((base, m), n) (m + n) (m, (n, 0)))).2.2 = n := by omega
  let σFun : Fin n → Fin n := fun i ↦
    (bucketSortedList inst)[i.1]'(by rw [bucketSortedList_length]; exact i.2)
  have hσ_inj : Function.Injective σFun := fun i j hEq ↦ by
    have hnod := bucketSortedList_nodup inst
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp hEq)
  let σ : Fin n ≃ Fin n := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
  have hσ_bu : inst.rep.IsBottomUpOrder σ := by
    rw [RootedCliqueTreeRep.isBottomUpOrder_iff]
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hpw := List.pairwise_iff_getElem.mp (bucketSortedList_pairwise inst)
      exact hpw i.1 j.1 (by rw [bucketSortedList_length]; exact i.2)
        (by rw [bucketSortedList_length]; exact j.2) hlt
  have hmem_s' : (Memory.spec 0).clientState s (bucketSortProg ((base, m), n)) = s3 := by
    unfold bucketSortProg; dsimp only
    rw [clientState_bind, clientState_bind, clientState_bind, clientState_pure]
  refine ⟨by rw [hmem_s']; exact hfr3, by rw [hmem_s']; exact hout3,
    ⟨σ, hσ_bu, fun i ↦ by rw [hmem_s']; exact hord3 i (by rw [hpos_end]; exact i.2)⟩, ?_, ?_⟩
  · intro w hfit
    refine ⟨?_, ?_⟩
    · refine iterationSafe_of_stepInv bucketInsertStep _ w ((base, m), n)
        (fun rem v t ↦ v + rem = n ∧ t.frontier = s.frontier ∧
          (∀ a, BucketOutside base m n a → t.mem a = s.mem a) ∧
          (∀ d : Fin m, NextChainMatches base m n (t.mem (bucketHeadBase base m + d.1))
            (bucketList inst v d) t))
        (fun rem v t hi ↦ by
          obtain ⟨⟨h1, h2⟩, ⟨hr, hfr', hout', hch'⟩, _⟩ := hins_step rem v t hi
          exact ⟨⟨by omega, hfit, by omega, h1, h2⟩,
            ⟨by rw [hr]; omega, hfr', hout', by rw [hr]; exact hch'⟩⟩)
        hins_init
    · refine iterationSafe_of_stepInv bucketExtractStep _ w ((base, m), n)
        (BucketExtInv inst s s2)
        (fun rem st t hi ↦ by
          obtain ⟨⟨h1, h2⟩, hi', _⟩ := bucketExtract_step inst hch2 rem st t hi
          exact ⟨⟨hm, hfit, h1, h2⟩, hi'⟩)
        hext_init
  · intro w hwf hfr_s
    unfold bucketSortProg; dsimp only
    have hws' : rdvWorkspace inst.m inst.n inst.L = 12 * inst.m + 24 * inst.n + inst.L + 11 := rfl
    have hv1 := validHistory_fillRangeProg (F := rdvWorkspace m n inst.L)
      (base := bucketHeadBase base m) (val := n) (len := m) ⟨hwf, hfr_s⟩
      (by omega) (hwf.frontier_fits.of_le (by omega))
    have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwf hv1
    have hfr1' : rdvWorkspace m n inst.L ≤ s1.frontier := by rw [hfr1]; exact hfr_s
    have hv2 : (Memory.spec w).ValidHistory s1
        ((Memory.spec w).clientHistory s1 (iterate bucketInsertStep ((base, m), n) n 0)) := by
      refine validHistory_iterate_stepInv
        (Inv := fun rem v t ↦
          Memory.WellFormed w t ∧ rdvWorkspace m n inst.L ≤ t.frontier ∧
          v + rem = n ∧ t.frontier = s.frontier ∧
          (∀ a, BucketOutside base m n a → t.mem a = s.mem a) ∧
          (∀ d : Fin m, NextChainMatches base m n (t.mem (bucketHeadBase base m + d.1))
            (bucketList inst v d) t))
        bucketInsertStep ((base, m), n) n 0 s1 ⟨hwf1, hfr1', hins_init⟩
        fun rem v t ⟨hwft, hfrt, hi⟩ ↦ by
          obtain ⟨_, ⟨hr, hfr', hout', hch'⟩, hvstep⟩ := hins_step rem v t hi
          have hv := hvstep w hwft hfrt
          exact ⟨hv, wellFormed_clientState hwft hv, by rw [hfr']; exact hfr_s,
            by rw [hr]; omega, hfr', hout', by rw [hr]; exact hch'⟩
    have hwf2 : Memory.WellFormed w s2 := wellFormed_clientState hwf1 hv2
    have hfr2' : rdvWorkspace m n inst.L ≤ s2.frontier := by rw [hfr2]; exact hfr_s
    have hv3 : (Memory.spec w).ValidHistory s2
        ((Memory.spec w).clientHistory s2
          (iterate bucketExtractStep ((base, m), n) (m + n) (m, (n, 0)))) := by
      refine validHistory_iterate_stepInv
        (Inv := fun rem st t ↦
          Memory.WellFormed w t ∧ rdvWorkspace m n inst.L ≤ t.frontier ∧
          BucketExtInv inst s s2 rem st t)
        bucketExtractStep ((base, m), n) (m + n) (m, (n, 0)) s2 ⟨hwf2, hfr2', hext_init⟩
        fun rem st t ⟨hwft, hfrt, hi⟩ ↦ by
          obtain ⟨_, hi', hvstep⟩ := bucketExtract_step inst hch2 rem st t hi
          have hv := hvstep w hwft hfrt
          exact ⟨hv, wellFormed_clientState hwft hv,
            MonotoneMemInv.pres (Inv := fun u ↦ rdvWorkspace m n inst.L ≤ u.frontier) hfrt hv, hi'⟩
    exact validHistory_bind_step hv1 (validHistory_bind_step hv2
      (validHistory_bind_step hv3 (validHistory_pure _ _ _)))

theorem bucketSortProg_spec (inst : BoundedLeafInstance) {s : Memory.State}
    (hL : InputLoaded inst s)
    (hdep : ∀ u : Fin inst.m,
      s.mem (depthBase (scratchBase inst.m inst.n inst.L) inst.m + u.1) =
        inst.T.dist inst.root u) :
    let base := scratchBase inst.m inst.n inst.L
    let s' := (Memory.spec 0).clientState s (bucketSortProg ((base, inst.m), inst.n))
    s'.frontier = s.frontier ∧
    (∀ a, BucketOutside base inst.m inst.n a → s'.mem a = s.mem a) ∧
    ∃ σ : Fin inst.n ≃ Fin inst.n,
      inst.rep.IsBottomUpOrder σ ∧
      ∀ i : Fin inst.n, s'.mem (ordBase base inst.m inst.n + i.1) = (σ i).1 := by
  obtain ⟨h1, h2, h3, _, _⟩ := bucketSortProg_run inst hL hdep
  exact ⟨h1, h2, h3⟩

theorem bucketSortProg_realizes :
    Realizes .exact bucketSortProg (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d s ↦
        ∃ inst : BoundedLeafInstance,
          d = ((scratchBase inst.m inst.n inst.L, inst.m), inst.n) ∧
          Fits w (ordBase (scratchBase inst.m inst.n inst.L) inst.m inst.n + inst.n) ∧
          InputLoaded inst s ∧
          ∀ u : Fin inst.m,
            s.mem (depthBase (scratchBase inst.m inst.n inst.L) inst.m + u.1) =
              inst.T.dist inst.root u)
      (fun _ _ ↦ 0) := by
  unfold bucketSortProg
  realize [fillRangeProg_realizes, bucketInsertStep_realizes, bucketExtractStep_realizes]
  · obtain ⟨inst, rfl, hfit, _, _⟩ := h
    dsimp only
    have : ordBase (scratchBase inst.m inst.n inst.L) inst.m inst.n =
      scratchBase inst.m inst.n inst.L + 10 * inst.m + inst.n := rfl
    have : scratchBase inst.m inst.n inst.L = 6 + 2 * inst.m + 2 * inst.n + inst.L := rfl
    exact hfit.of_le (by omega)
  · obtain ⟨inst, rfl, hfit, _, _⟩ := h
    have := inst.hm
    have : ordBase (scratchBase inst.m inst.n inst.L) inst.m inst.n =
      scratchBase inst.m inst.n inst.L + 10 * inst.m + inst.n := rfl
    have : scratchBase inst.m inst.n inst.L = 6 + 2 * inst.m + 2 * inst.n + inst.L := rfl
    exact hfit.of_le (by omega)
  · obtain ⟨inst, rfl, hfit, _, _⟩ := h
    dsimp only
    have : bucketHeadBase (scratchBase inst.m inst.n inst.L) inst.m =
      scratchBase inst.m inst.n inst.L + 7 * inst.m := rfl
    have : ordBase (scratchBase inst.m inst.n inst.L) inst.m inst.n =
      scratchBase inst.m inst.n inst.L + 10 * inst.m + inst.n := rfl
    exact hfit.of_le (by omega)
  · obtain ⟨inst, rfl, hfit, hL, hdep⟩ := h
    refine iterationSafe_repack bucketInsertStep
      (fun w d t ↦ 6 + 2 * d.1.1.2 + d.1.2 ≤ d.1.1.1 ∧
        Fits w (ordBase d.1.1.1 d.1.1.2 d.1.2 + d.1.2) ∧ d.2 < d.1.2 ∧
        t.mem (inTopBase d.1.1.2 + d.2) < d.1.1.2 ∧
        t.mem (depthBase d.1.1.1 d.1.1.2 + t.mem (inTopBase d.1.1.2 + d.2)) < d.1.1.2)
      (fun p : ((ℕ × ℕ) × ℕ) × Unit ↦ ((p.1.1.1, p.1.1.2), p.1.2)) ?_
    exact ((bucketSortProg_run inst hL hdep).2.2.2.1 w hfit).1
  · obtain ⟨inst, rfl, hfit, _, _⟩ := h
    dsimp only
    have : ordBase (scratchBase inst.m inst.n inst.L) inst.m inst.n =
      scratchBase inst.m inst.n inst.L + 10 * inst.m + inst.n := rfl
    exact hfit.of_le (by omega)
  · obtain ⟨inst, rfl, hfit, hL, hdep⟩ := h
    refine iterationSafe_repack bucketExtractStep
      (fun w d _ ↦ 1 ≤ d.1.1.2 ∧ Fits w (ordBase d.1.1.1 d.1.1.2 d.1.2 + d.1.2) ∧
        d.2.1 ≤ d.1.1.2 ∧ (d.2.2.1 < d.1.2 → d.2.2.2 < d.1.2))
      (fun p : (((ℕ × ℕ) × ℕ) × Unit) × ℕ ↦ ((p.1.1.1.1, p.1.1.1.2), p.1.1.2)) ?_
    exact ((bucketSortProg_run inst hL hdep).2.2.2.1 w hfit).2

theorem validHistory_bucketSortProg {w : ℕ} (inst : BoundedLeafInstance) {s : Memory.State}
    (hs : Memory.WellFormed w s ∧ rdvWorkspace inst.m inst.n inst.L ≤ s.frontier)
    (hL : InputLoaded inst s)
    (hdep : ∀ u : Fin inst.m,
      s.mem (depthBase (scratchBase inst.m inst.n inst.L) inst.m + u.1) =
        inst.T.dist inst.root u) :
    let base := scratchBase inst.m inst.n inst.L
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (bucketSortProg ((base, inst.m), inst.n))) :=
  (bucketSortProg_run inst hL hdep).2.2.2.2 w hs.1 hs.2

theorem memoryCost_bucketSortProg_le (base m n : ℕ) (s : Memory.State) :
    memoryCost (bucketSortProg ((base, m), n)) s ≤ 4 * m + 8 * n := by
  unfold bucketSortProg; dsimp only
  have h1 := memoryCost_fillRangeProg_le ((bucketHeadBase base m, n), m) s
  have h2 : ∀ t, memoryCost (iterate bucketInsertStep ((base, m), n) n 0) t ≤ 5 * n := fun t ↦ by
    have hit := memoryCost_iterate_le_of bucketInsertStep 5 ((base, m), n)
      (fun v u ↦ by
        unfold bucketInsertStep; dsimp only
        exact le_trans (memoryCost_read_bind_le fun _ u1 ↦
          memoryCost_read_bind_le fun _ u2 ↦
          memoryCost_read_bind_le fun _ u3 ↦
          memoryCost_write_bind_le fun _ u4 ↦
          memoryCost_write_bind_le fun _ u5 ↦ (memoryCost_pure _ u5).le) (by omega))
      n 0 t
    omega
  have h3 : ∀ t, memoryCost (iterate bucketExtractStep ((base, m), n) (m + n) (m, (n, 0))) t ≤
      3 * (m + n) := fun t ↦ by
    have hit := memoryCost_iterate_le_of bucketExtractStep 3 ((base, m), n)
      (fun st u ↦ by
        unfold bucketExtractStep; dsimp only
        exact le_trans (memoryCost_read_bind_le fun _ u1 ↦
          memoryCost_ite_le (k := 2)
            (le_trans (memoryCost_write_bind_le fun _ u2 ↦
              memoryCost_read_bind_le fun _ u3 ↦ (memoryCost_pure _ u3).le) (by omega))
            (memoryCost_ite_le (k := 2)
              (le_trans (memoryCost_read_bind_le fun _ u2 ↦ (memoryCost_pure _ u2).le) (by omega))
              (le_trans (memoryCost_pure _ u1).le (by omega)))) (by omega))
      (m + n) (m, (n, 0)) t
    omega
  refine le_trans (memoryCost_bind_le h1 fun _ t1 ↦
    memoryCost_bind_le (h2 t1) fun _ t2 ↦
    memoryCost_bind_le (h3 t2) fun _ t3 ↦ (memoryCost_pure () t3).le) ?_
  omega

end Papers.arxiv_2406_03632

end
