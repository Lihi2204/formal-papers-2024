module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Guoce Xin, "A Fast Algorithm for
   Denumerants with Three Variables", arXiv:2406.18955 (v1), https://arxiv.org/abs/2406.18955v1,
   DOI: https://doi.org/10.1016/j.jsc.2024.102414. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius
public import Papers.arxiv_2406_18955.ArithComplexity
public import Papers.arxiv_2406_18955.ReductionTreeSoundness

import Mathlib.Algebra.Group.UniqueProds.VectorSpace
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# General Multivariate Reduction Strategy, Proposition 5.1, and Open Problem

This module formalizes the complexity bounds and Open Problem of Section 5 (Concluding Remark) in
*A Fast Algorithm for Denumerants with Three Variables* (`arXiv:2406.18955v1`) by Feihu Liu and
Guoce Xin.

## Main declarations

- `Papers.arxiv_2406_18955.strategy_unit_tail_bound`: unit-multiplier (`h = 1`) term-count
  bound `(k - 2) * Nat.log 2 a₁ + 1` (hence `≤ (k - 2) * (Nat.log 2 a₁ + 1)`) for
  `(①; a₁, a₂, 1, ..., 1)`.
- `Papers.arxiv_2406_18955.strategy_le_13_bound`: unconditional `(k - 1) ^ 3` bound when
  `deg s ≤ 13`.
- `Papers.arxiv_2406_18955.strategyBoundPoly`,
  `Papers.arxiv_2406_18955.prop_general_strategy_poly`,
  `Papers.arxiv_2406_18955.prop_general_strategy`,
  `Papers.arxiv_2406_18955.prop_general_strategy_after_keyTransform`: Proposition 5.1
  polynomial-in-`k` times `log (deg s)` bounds, both starting from the transformed state and with
  an explicit initial `keyStep` transformation.
- `Papers.arxiv_2406_18955.prop_general_strategy_nonvacuous`: non-vacuity check on a
  non-degenerate `4`-variable symbolic cone (`k = 4`, `ℓ = 3`, `u = 3`).
- `Papers.arxiv_2406_18955.openProblemFastLogA`: Section 5 open problem in `Arith.ComputesIn`.

## Source correspondence

- `main.tex` (`arXiv:2406.18955v1`):
  - Section 5 (`Concluding Remark`, `f^1(\ci 1; a_1, a_2, 1, ..., 1) ≤ (k-2) log a_1`):
    `strategy_unit_tail_bound`.
  - Section 5 (`a_j ≤ 13` polynomial bound): `strategy_le_13_bound`.
  - Section 5 (`Proposition 5.1`): `prop_general_strategy_poly`, `prop_general_strategy`,
    `prop_general_strategy_after_keyTransform`.
  - Section 5 (`Open problem`): `openProblemFastLogA`.

## Formalization Notes

None.
-/

public section

open Polynomial

namespace Papers.arxiv_2406_18955

section StrategyBounds

section StrategyHelpers

private lemma list_map_finRange_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ]; simp [ih]

private lemma log2_half_add_one_le {a : ℕ} (ha : 2 ≤ a) : Nat.log 2 (a / 2) + 1 ≤ Nat.log 2 a := by
  rw [← Nat.log_mul_base Nat.one_lt_two (by omega : a / 2 ≠ 0), mul_comm]
  exact Nat.log_mono_right (b := 2) (by omega)

private lemma sremMod_one_of_two_le {a : ℕ} (ha : 2 ≤ a) : sremMod 1 a = (0, 1) := by
  rw [sremMod_def, Int.ediv_eq_zero_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega), ite_eq_left (by omega)]

private lemma reduceActiveDeg_le_deg {K : Type*} {d : ℕ} (st : CTState K d)
    (hdeg : ∀ j, 0 < st.deg j) (k : Fin st.reduceActiveList.length) :
    st.reduceActiveDeg k ≤ st.deg st.reduceActiveList[k] := by
  rw [CTState.reduceActiveDeg_def]
  simpa using sremMod_natAbs_le_shift (st.deg st.reduceActiveList[k] : ℤ) (hdeg st.s) 0

private lemma reduceActiveDeg_le_half {K : Type*} {d : ℕ} (st : CTState K d)
    (hdeg : ∀ j, 0 < st.deg j) (k : Fin st.reduceActiveList.length) :
    st.reduceActiveDeg k ≤ st.deg st.s / 2 := by
  rw [CTState.reduceActiveDeg_def]
  exact sremMod_natAbs_le_half (hdeg st.s)

private lemma reduceActiveDeg_le_abs_sub {K : Type*} {d : ℕ} (st : CTState K d)
    (hdeg : ∀ j, 0 < st.deg j) (k : Fin st.reduceActiveList.length) :
    st.reduceActiveDeg k ≤ ((st.deg st.reduceActiveList[k] : ℤ) - (st.deg st.s : ℤ)).natAbs := by
  rw [CTState.reduceActiveDeg_def]
  simpa using sremMod_natAbs_le_shift (st.deg st.reduceActiveList[k] : ℤ) (hdeg st.s) 1

variable {K : Type*} [Field K] {d : ℕ}

private lemma reduceChild_m_ge (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d)
    (r : Fin st.reduceActiveList.length) : 1 ≤ (st.reduceChild χ r).m := by
  simp

private lemma reduceChild_m_le (χ : Multiplicative (Fin d → ℚ) →* Kˣ) {st : CTState K d} {k : ℕ}
    (hm : st.m ≤ k) (r : Fin st.reduceActiveList.length) : (st.reduceChild χ r).m ≤ k := by
  have := r.isLt
  have := st.reduceActiveList_length_le
  rw [CTState.reduceChild_m]
  omega

private lemma reduceChild_deg_of_ne (χ : Multiplicative (Fin d → ℚ) →* Kˣ) {st : CTState K d}
    (r : Fin st.reduceActiveList.length) {P : ℕ → Prop}
    (hP : ∀ r' : Fin st.reduceActiveList.length, r' ≠ r → P (st.reduceActiveDeg r')) :
    ∀ x : Fin (st.reduceChild χ r).m,
      x ≠ (st.reduceChild χ r).s → x ≠ ⟨0, Nat.succ_pos _⟩ → P ((st.reduceChild χ r).deg x) :=
  fun x hxs hx0 ↦ by
  simp only [CTState.reduceChild_m, CTState.reduceChild_s, CTState.reduceChild_deg] at x hxs hx0 ⊢
  cases x using Fin.cases with
  | zero => exact (hx0 rfl).elim
  | succ r' => exact hP r' fun h ↦ hxs (by subst h; rfl)

private lemma exists_reduceStep_zero (χ : Multiplicative (Fin d → ℚ) →* Kˣ) {st : CTState K d}
    (hm : 2 ≤ st.m) (hdeg : ∀ j, 0 < st.deg j) (hlin : LinearIndependent ℚ st.exp)
    (hactive : st.reduceActiveList = []) :
    ∃ t : ReductionTree K d, t.Valid χ st ∧ t.UnitMultiplier ∧ t.termCount = 1 :=
  ⟨.reduceStep [.leafBase (st.reduceZeroState χ).baseLeaf], .reduceStepZero hm hdeg hlin hactive
    (.leafBase (st.reduceZeroState_deg_pos χ hdeg) (st.linearIndependent_reduceZeroState χ hlin)
      (.inr rfl)), by simp, by simp⟩

private lemma exists_reduceStep_branch (χ : Multiplicative (Fin d → ℚ) →* Kˣ) {st : CTState K d}
    (hm : 2 ≤ st.m) (hdeg : ∀ j, 0 < st.deg j) (hlin : LinearIndependent ℚ st.exp)
    (hactive : st.reduceActiveList ≠ []) {bound : Fin st.reduceActiveList.length → ℕ}
    (hchildren : ∀ i : Fin st.reduceActiveList.length,
      ∃ t : ReductionTree K d, t.Valid χ (st.reduceChild χ i) ∧ t.termCount ≤ bound i) :
    ∃ t : ReductionTree K d, t.Valid χ st ∧
      t.termCount ≤ ∑ i : Fin st.reduceActiveList.length, bound i := by
  choose f hf using hchildren
  refine ⟨.reduceStep ((List.finRange st.reduceActiveList.length).map f),
    .reduceStepBranch hm hdeg hlin hactive (by simp) (fun i ↦ by simpa using (hf i).1), ?_⟩
  simp only [ReductionTree.termCount_reduceStep, List.map_map]
  rw [list_map_finRange_sum]
  exact Finset.sum_le_sum fun i _ ↦ (hf i).2

private lemma exists_reduceStep_branch_unit (χ : Multiplicative (Fin d → ℚ) →* Kˣ)
    {st : CTState K d} (hm : 2 ≤ st.m) (hdeg : ∀ j, 0 < st.deg j)
    (hlin : LinearIndependent ℚ st.exp) (hactive : st.reduceActiveList ≠ [])
    {bound : Fin st.reduceActiveList.length → ℕ}
    (hchildren : ∀ i : Fin st.reduceActiveList.length,
      ∃ t : ReductionTree K d, t.Valid χ (st.reduceChild χ i) ∧ t.UnitMultiplier ∧
        t.termCount ≤ bound i) :
    ∃ t : ReductionTree K d, t.Valid χ st ∧ t.UnitMultiplier ∧
      t.termCount ≤ ∑ i : Fin st.reduceActiveList.length, bound i := by
  choose f hf using hchildren
  refine ⟨.reduceStep ((List.finRange st.reduceActiveList.length).map f),
    .reduceStepBranch hm hdeg hlin hactive (by simp) (fun i ↦ by simpa using (hf i).1),
    by simp [fun i ↦ (hf i).2.1], ?_⟩
  simp only [ReductionTree.termCount_reduceStep, List.map_map]
  rw [list_map_finRange_sum]
  exact Finset.sum_le_sum fun i _ ↦ (hf i).2.2

private lemma exists_reduceStep_branch_dist (χ : Multiplicative (Fin d → ℚ) →* Kˣ)
    {st : CTState K d} (hm : 2 ≤ st.m) (hdeg : ∀ j, 0 < st.deg j)
    (hlin : LinearIndependent ℚ st.exp) (hact : st.reduceActiveList ≠ []) (x₀ : Fin st.m)
    (B₀ B₁ : ℕ)
    (h0 : ∀ r : Fin st.reduceActiveList.length, st.reduceActiveList[r] = x₀ →
      ∃ t : ReductionTree K d, t.Valid χ (st.reduceChild χ r) ∧ t.termCount ≤ B₀)
    (h1 : ∀ r : Fin st.reduceActiveList.length, st.reduceActiveList[r] ≠ x₀ →
      ∃ t : ReductionTree K d, t.Valid χ (st.reduceChild χ r) ∧ t.termCount ≤ B₁) :
    ∃ t : ReductionTree K d, t.Valid χ st ∧ t.termCount ≤
      if x₀ ∈ st.reduceActiveList then
        B₀ + (st.reduceActiveList.length - 1) * B₁ else st.reduceActiveList.length * B₁ := by
  let bd : Fin st.reduceActiveList.length → ℕ :=
    fun r ↦ if st.reduceActiveList[r] = x₀ then B₀ else B₁
  obtain ⟨t, ht, htc⟩ := exists_reduceStep_branch χ hm hdeg hlin hact (bound := bd) fun r ↦ by
    dsimp [bd]; split_ifs with hr <;> [exact h0 r hr; exact h1 r hr]
  refine ⟨t, ht, htc.trans ?_⟩
  split_ifs with hmem
  · obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hmem
    let i₀ : Fin st.reduceActiveList.length := ⟨idx, hlt⟩
    rw [← Finset.add_sum_erase Finset.univ bd (Finset.mem_univ i₀)]
    have hs : ∑ i ∈ Finset.univ.erase i₀, bd i ≤ ∑ _ ∈ Finset.univ.erase i₀, B₁ :=
      Finset.sum_le_sum fun i hi ↦ by
        have hne : st.reduceActiveList[i] ≠ st.reduceActiveList[i₀] := fun h ↦
          (Finset.mem_erase.mp hi).1 (Fin.ext (st.reduceActiveList_nodup.getElem_inj_iff.mp h))
        dsimp [bd]; split_ifs with h <;> [exact (hne h).elim; exact le_rfl]
    exact Nat.add_le_add (by dsimp [bd, i₀]; simp)
      (hs.trans_eq (by simp [Finset.card_erase_of_mem]))
  · have hs : ∑ i : Fin st.reduceActiveList.length, bd i ≤
        ∑ _ : Fin st.reduceActiveList.length, B₁ := Finset.sum_le_sum fun i _ ↦ by
      have hne : st.reduceActiveList[i] ≠ x₀ := fun h ↦ hmem (h ▸ List.getElem_mem i.2)
      dsimp [bd]; split_ifs with h <;> [exact (hne h).elim; exact le_rfl]
    exact hs.trans_eq (by simp)

private lemma exists_reduceStep_branch_dist_unit (χ : Multiplicative (Fin d → ℚ) →* Kˣ)
    {st : CTState K d} (hm : 2 ≤ st.m) (hdeg : ∀ j, 0 < st.deg j)
    (hlin : LinearIndependent ℚ st.exp) (hact : st.reduceActiveList ≠ []) (x₀ : Fin st.m)
    (B₀ B₁ : ℕ)
    (h0 : ∀ r : Fin st.reduceActiveList.length, st.reduceActiveList[r] = x₀ →
      ∃ t : ReductionTree K d, t.Valid χ (st.reduceChild χ r) ∧ t.UnitMultiplier ∧
        t.termCount ≤ B₀)
    (h1 : ∀ r : Fin st.reduceActiveList.length, st.reduceActiveList[r] ≠ x₀ →
      ∃ t : ReductionTree K d, t.Valid χ (st.reduceChild χ r) ∧ t.UnitMultiplier ∧
        t.termCount ≤ B₁) :
    ∃ t : ReductionTree K d, t.Valid χ st ∧ t.UnitMultiplier ∧ t.termCount ≤
      if x₀ ∈ st.reduceActiveList then
        B₀ + (st.reduceActiveList.length - 1) * B₁ else st.reduceActiveList.length * B₁ := by
  let bd : Fin st.reduceActiveList.length → ℕ :=
    fun r ↦ if st.reduceActiveList[r] = x₀ then B₀ else B₁
  obtain ⟨t, ht, hum, htc⟩ := exists_reduceStep_branch_unit χ hm hdeg hlin hact
    (bound := bd) fun r ↦ by
      dsimp [bd]; split_ifs with hr <;> [exact h0 r hr; exact h1 r hr]
  refine ⟨t, ht, hum, htc.trans ?_⟩
  split_ifs with hmem
  · obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hmem
    let i₀ : Fin st.reduceActiveList.length := ⟨idx, hlt⟩
    rw [← Finset.add_sum_erase Finset.univ bd (Finset.mem_univ i₀)]
    have hs : ∑ i ∈ Finset.univ.erase i₀, bd i ≤ ∑ _ ∈ Finset.univ.erase i₀, B₁ :=
      Finset.sum_le_sum fun i hi ↦ by
        have hne : st.reduceActiveList[i] ≠ st.reduceActiveList[i₀] := fun h ↦
          (Finset.mem_erase.mp hi).1 (Fin.ext (st.reduceActiveList_nodup.getElem_inj_iff.mp h))
        dsimp [bd]; split_ifs with h <;> [exact (hne h).elim; exact le_rfl]
    exact Nat.add_le_add (by dsimp [bd, i₀]; simp)
      (hs.trans_eq (by simp [Finset.card_erase_of_mem]))
  · have hs : ∑ i : Fin st.reduceActiveList.length, bd i ≤
        ∑ _ : Fin st.reduceActiveList.length, B₁ := Finset.sum_le_sum fun i _ ↦ by
      have hne : st.reduceActiveList[i] ≠ x₀ := fun h ↦ hmem (h ▸ List.getElem_mem i.2)
      dsimp [bd]; split_ifs with h <;> [exact (hne h).elim; exact le_rfl]
    exact hs.trans_eq (by simp)

private theorem strategy_unit_tail_aux (χ : Multiplicative (Fin d → ℚ) →* Kˣ) :
    ∀ (a₁ : ℕ) (st : CTState K d) (i₂ : Fin st.m), 3 ≤ st.m → st.deg st.s = a₁ → i₂ ≠ st.s →
      (∀ j, 0 < st.deg j) → (∀ j, j ≠ st.s → j ≠ i₂ → st.deg j = 1) →
      LinearIndependent ℚ st.exp →
      ∃ t : ReductionTree K d, t.Valid χ st ∧ t.UnitMultiplier ∧
        t.termCount ≤ (st.m - 2) * Nat.log 2 a₁ + 1 := by
  intro a₁
  induction a₁ using Nat.strong_induction_on with
  | ind a₁ ih =>
    intro st i₂ hm₁ hdeg_s hi₂ hdeg_pos htail hlin
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (hdeg_s ▸ hdeg_pos st.s)) with h1 | ha₁_ge2
    · rw [← h1] at hdeg_s
      exact ⟨.leafBase st.baseLeaf, .leafBase hdeg_pos hlin (.inl hdeg_s),
        ReductionTree.unitMultiplier_leafBase _, by simp [← h1]⟩
    · have hlog_pos := Nat.log_pos Nat.one_lt_two ha₁_ge2
      have hm₂ : 2 ≤ st.m := by omega
      by_cases hact : st.reduceActiveList = []
      · obtain ⟨t, ht, hum, _⟩ := exists_reduceStep_zero χ hm₂ hdeg_pos hlin hact
        exact ⟨t, ht, hum, by omega⟩
      · have hchild_other : ∀ k : Fin st.reduceActiveList.length, st.reduceActiveList[k] ≠ i₂ →
            ∃ t : ReductionTree K d, t.Valid χ (st.reduceChild χ k) ∧ t.UnitMultiplier ∧
              t.termCount ≤ 1 := by
          intro k hk
          have hdeg_k : st.deg st.reduceActiveList[k] = 1 := by
            simpa using htail _ (CTState.mem_reduceActiveList_iff.mp (List.getElem_mem k.2)).1 hk
          have hc : (st.reduceChild χ k).deg (st.reduceChild χ k).s = 1 := by
            simp only [CTState.reduceChild_deg, CTState.reduceChild_s, Fin.cons_succ]
            rw [CTState.reduceActiveDeg_def, hdeg_k, hdeg_s, Nat.cast_one,
              sremMod_one_of_two_le ha₁_ge2]
            rfl
          exact ⟨.leafBase (st.reduceChild χ k).baseLeaf, .leafBase (st.reduceChild_deg_pos χ
            hdeg_pos k) (st.linearIndependent_reduceChild χ hlin k) (.inl hc),
            ReductionTree.unitMultiplier_leafBase _, by simp⟩
        let B₀ := (st.m - 2) * Nat.log 2 (a₁ / 2) + 1
        by_cases hi₂_mem : i₂ ∈ st.reduceActiveList
        · have hlen_eq : st.reduceActiveList.length = st.m - 1 := by
            classical
            have hsub : Finset.univ.erase st.s ⊆ st.reduceActiveList.toFinset := fun j hj ↦ by
              have hjs := (Finset.mem_erase.mp hj).1
              rw [List.mem_toFinset]
              by_cases hji : j = i₂
              · exact hji ▸ hi₂_mem
              · rw [CTState.mem_reduceActiveList_iff]
                refine ⟨hjs, ?_⟩
                rw [htail j hjs hji, hdeg_s, Nat.cast_one, sremMod_one_of_two_le ha₁_ge2]
                norm_num
            exact le_antisymm st.reduceActiveList_length_le (by
              rw [← List.toFinset_card_of_nodup st.reduceActiveList_nodup]
              simpa using Finset.card_le_card hsub)
          obtain ⟨t, ht, hum, htc⟩ := exists_reduceStep_branch_dist_unit χ hm₂ hdeg_pos hlin hact
            i₂ B₀ 1
            (fun k hk ↦ by
              let st' := st.reduceChild χ k
              have hm_eq : st'.m = st.m := by
                simp only [st', CTState.reduceChild_m]; omega
              have hhalf : st'.deg st'.s ≤ a₁ / 2 := by
                simp only [st', CTState.reduceChild_deg, CTState.reduceChild_s, Fin.cons_succ]
                rw [← hdeg_s]
                exact reduceActiveDeg_le_half st hdeg_pos k
              have htail' := reduceChild_deg_of_ne χ k (P := (· = 1)) fun r hrk ↦ by
                have hne : st.reduceActiveList[r] ≠ i₂ := fun heq ↦ hrk (Fin.ext
                  (st.reduceActiveList_nodup.getElem_inj_iff.mp (heq.trans hk.symm)))
                have hdeg_r : st.deg st.reduceActiveList[r] = 1 := by
                  simpa using htail _
                    (CTState.mem_reduceActiveList_iff.mp (List.getElem_mem r.2)).1 hne
                rw [CTState.reduceActiveDeg_def, hdeg_r, hdeg_s, Nat.cast_one,
                  sremMod_one_of_two_le ha₁_ge2]
                rfl
              obtain ⟨t, ht, hum, htc⟩ := ih (st'.deg st'.s) (by omega) st' ⟨0, by omega⟩
                (by omega) rfl (Fin.succ_ne_zero k).symm (st.reduceChild_deg_pos χ hdeg_pos k)
                htail' (st.linearIndependent_reduceChild χ hlin k)
              rw [hm_eq] at htc
              exact ⟨t, ht, hum, htc.trans (Nat.add_le_add_right
                (Nat.mul_le_mul_left _ (Nat.log_mono_right (b := 2) hhalf)) 1)⟩) hchild_other
          rw [ite_eq_left hi₂_mem] at htc
          have hmul := Nat.mul_le_mul_left (st.m - 2) (log2_half_add_one_le ha₁_ge2)
          exact ⟨t, ht, hum, htc.trans ((by omega : B₀ + (st.reduceActiveList.length - 1) * 1 ≤
            B₀ + (st.m - 2)).trans ((by dsimp [B₀]; ring :
            B₀ + (st.m - 2) = (st.m - 2) * (Nat.log 2 (a₁ / 2) + 1) + 1).trans_le
            (Nat.add_le_add_right hmul 1)))⟩
        · obtain ⟨t, ht, hum, htc⟩ := exists_reduceStep_branch_unit χ hm₂ hdeg_pos hlin hact
            fun k ↦ hchild_other k fun heq ↦ hi₂_mem (heq ▸ List.getElem_mem k.2)
          have hlen_le : st.reduceActiveList.length ≤ st.m - 2 := by
            classical
            rw [← List.toFinset_card_of_nodup st.reduceActiveList_nodup]
            have hsub : st.reduceActiveList.toFinset ⊆ (Finset.univ.erase st.s).erase i₂ :=
              fun j hj ↦ by
              rw [List.mem_toFinset] at hj
              exact Finset.mem_erase.mpr ⟨fun heq ↦ hi₂_mem (heq ▸ hj), Finset.mem_erase.mpr
                ⟨(CTState.mem_reduceActiveList_iff.mp hj).1, Finset.mem_univ j⟩⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi₂, Finset.mem_univ _⟩)] at hc
            simpa [show st.m - 1 - 1 = st.m - 2 by omega] using hc
          exact ⟨t, ht, hum, htc.trans (by
            simpa using hlen_le.trans ((Nat.le_mul_of_pos_right _ hlog_pos).trans (Nat.le_succ _)))⟩

end StrategyHelpers

/-- Complexity bound for the unit-tail case `(①; a₁, a₂, 1, ..., 1)` with `k ≥ 3` under the
unit-multiplier strategy `h = 1` (`main.tex` lines 601–603). -/
theorem strategy_unit_tail_bound {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) {k : ℕ} (hk : 3 ≤ k)
    (st : CTState K d) (hm : st.m = k) (hs : st.s.1 = 0)
    (hdeg_pos : ∀ j, 0 < st.deg j) (htail : ∀ j : Fin st.m, 2 ≤ j.1 → st.deg j = 1)
    (hlin : LinearIndependent ℚ st.exp) :
    ∃ t : ReductionTree K d, t.Valid χ st ∧ t.UnitMultiplier ∧
      t.termCount ≤ (k - 2) * Nat.log 2 (st.deg st.s) + 1 ∧
      t.termCount ≤ (k - 2) * (Nat.log 2 (st.deg st.s) + 1) ∧
      (2 ≤ st.deg st.s → t.termCount ≤ 2 * (k - 2) * Nat.log 2 (st.deg st.s)) := by
  let i₂ : Fin st.m := ⟨1, by omega⟩
  have hi₂ : i₂ ≠ st.s := fun h ↦ by have := congrArg Fin.val h; dsimp [i₂] at this; omega
  have htail' : ∀ j, j ≠ st.s → j ≠ i₂ → st.deg j = 1 := fun j hjs hji ↦ by
    have : j.1 ≠ 0 := fun h ↦ hjs (Fin.ext (h.trans hs.symm))
    have : j.1 ≠ 1 := fun h ↦ hji (Fin.ext h)
    exact htail j (by omega)
  obtain ⟨t, ht, hum, htc⟩ := strategy_unit_tail_aux χ (st.deg st.s) st i₂ (by omega) rfl hi₂
    hdeg_pos htail' hlin
  rw [hm] at htc
  refine ⟨t, ht, hum, htc, htc.trans (by rw [mul_add, mul_one]; omega), fun ha₁ ↦ ?_⟩
  have h1 := Nat.mul_pos (by omega : 0 < k - 2) (Nat.log_pos Nat.one_lt_two ha₁)
  linarith

private theorem strategy_pow2_bound {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (k : ℕ) (hk : 2 ≤ k) :
    ∀ (n : ℕ) (st : CTState K d), 1 ≤ st.m → st.m ≤ k → (∀ j, 0 < st.deg j) →
      st.deg st.s < 2 ^ (n + 1) → LinearIndependent ℚ st.exp →
      ∃ t : ReductionTree K d, t.Valid χ st ∧ t.termCount ≤ (k - 1) ^ n := by
  intro n
  induction n with
  | zero =>
    intro st _ _ hdeg_pos hlt hlin
    have h1 : st.deg st.s = 1 := by have := hdeg_pos st.s; simp at hlt; omega
    exact ⟨.leafBase st.baseLeaf, .leafBase hdeg_pos hlin (.inl h1), by simp⟩
  | succ n ih =>
    intro st hm₁ hm₂ hdeg_pos hlt hlin
    rcases eq_or_lt_of_le hm₁ with hm_one | hm_ge2
    · exact ⟨.leafBase st.baseLeaf, .leafBase hdeg_pos hlin (.inr hm_one.symm),
        by simp [Nat.one_le_pow _ _ (by omega : 1 ≤ k - 1)]⟩
    · by_cases hact : st.reduceActiveList = []
      · obtain ⟨t, ht, _, htc⟩ := exists_reduceStep_zero χ hm_ge2 hdeg_pos hlin hact
        exact ⟨t, ht, by rw [htc]; exact Nat.one_le_pow _ _ (by omega)⟩
      · obtain ⟨t, ht, htc⟩ := exists_reduceStep_branch χ hm_ge2 hdeg_pos hlin hact
          (bound := fun _ ↦ (k - 1) ^ n) fun i ↦ by
            have hhalf := reduceActiveDeg_le_half st hdeg_pos i
            have hlt' : (st.reduceChild χ i).deg (st.reduceChild χ i).s < 2 ^ (n + 1) := by
              simp only [CTState.reduceChild_deg, CTState.reduceChild_s, Fin.cons_succ]
              rw [pow_succ'] at hlt
              omega
            exact ih _ (reduceChild_m_ge χ st i) (reduceChild_m_le χ hm₂ i)
              (st.reduceChild_deg_pos χ hdeg_pos i) hlt' (st.linearIndependent_reduceChild χ hlin i)
        refine ⟨t, ht, htc.trans ?_⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        exact (Nat.mul_le_mul_right ((k - 1) ^ n) (st.reduceActiveList_length_le.trans
          (by omega : st.m - 1 ≤ k - 1))).trans_eq (pow_succ' _ _).symm

/-- Unconditional polynomial-in-`k` bound `(k - 1) ^ 3` when `deg s ≤ 13`. -/
theorem strategy_le_13_bound {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) {k : ℕ} (hk : 2 ≤ k)
    (st : CTState K d) (hm₁ : 1 ≤ st.m) (hm₂ : st.m ≤ k)
    (hdeg_pos : ∀ j, 0 < st.deg j) (hdeg_le : st.deg st.s ≤ 13)
    (hlin : LinearIndependent ℚ st.exp) :
    ∃ t : ReductionTree K d, t.Valid χ st ∧ t.termCount ≤ (k - 1) ^ 3 :=
  strategy_pow2_bound χ k hk 3 st hm₁ hm₂ hdeg_pos (by omega) hlin

private theorem prop_two_large_aux {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) {k : ℕ} (hk : 2 ≤ k) :
    ∀ (a₁ : ℕ) (st : CTState K d) (i₂ : Fin st.m), 1 ≤ st.m → st.m ≤ k → st.deg st.s = a₁ →
      i₂ ≠ st.s → (∀ j, 0 < st.deg j) → (∀ j, j ≠ st.s → j ≠ i₂ → st.deg j ≤ 13) →
      LinearIndependent ℚ st.exp →
      ∃ t : ReductionTree K d, t.Valid χ st ∧ t.termCount ≤ (k - 1) ^ 4 * Nat.log 2 a₁ + 1 := by
  intro a₁
  induction a₁ using Nat.strong_induction_on with
  | ind a₁ ih =>
    intro st i₂ hm₁ hm₂ hdeg_s hi₂ hdeg_pos hsmall hlin
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (hdeg_s ▸ hdeg_pos st.s)) with h1 | ha₁_ge2
    · rw [← h1] at hdeg_s
      exact ⟨.leafBase st.baseLeaf, .leafBase hdeg_pos hlin (.inl hdeg_s), by simp [← h1]⟩
    · have hlog_pos := Nat.log_pos Nat.one_lt_two ha₁_ge2
      have hm_ge2 : 2 ≤ st.m := by
        have : i₂.1 ≠ st.s.1 := fun h ↦ hi₂ (Fin.ext h)
        have := i₂.isLt
        have := st.s.isLt
        omega
      by_cases hact : st.reduceActiveList = []
      · obtain ⟨t, ht, _, _⟩ := exists_reduceStep_zero χ hm_ge2 hdeg_pos hlin hact
        exact ⟨t, ht, by omega⟩
      · let B₀ := (k - 1) ^ 4 * Nat.log 2 (a₁ / 2) + 1
        let B₁ := (k - 1) ^ 3
        obtain ⟨t, ht, htc⟩ := exists_reduceStep_branch_dist χ hm_ge2 hdeg_pos hlin hact i₂ B₀ B₁
          (fun r hr ↦ by
            let st' := st.reduceChild χ r
            have hhalf : st'.deg st'.s ≤ a₁ / 2 := by
              simp only [st', CTState.reduceChild_deg, CTState.reduceChild_s, Fin.cons_succ]
              rw [← hdeg_s]
              exact reduceActiveDeg_le_half st hdeg_pos r
            have hsmall' := reduceChild_deg_of_ne χ r (P := (· ≤ 13)) fun r' hrr' ↦ by
              have hne : st.reduceActiveList[r'] ≠ i₂ := fun heq ↦ hrr' (Fin.ext
                (st.reduceActiveList_nodup.getElem_inj_iff.mp (heq.trans hr.symm)))
              exact (reduceActiveDeg_le_deg st hdeg_pos r').trans
                (hsmall _ (CTState.mem_reduceActiveList_iff.mp (List.getElem_mem r'.2)).1 hne)
            obtain ⟨t, ht, htc⟩ := ih (st'.deg st'.s) (by omega) st' ⟨0, reduceChild_m_ge χ st r⟩
              (reduceChild_m_ge χ st r) (reduceChild_m_le χ hm₂ r) rfl (Fin.succ_ne_zero r).symm
              (st.reduceChild_deg_pos χ hdeg_pos r) hsmall'
              (st.linearIndependent_reduceChild χ hlin r)
            exact ⟨t, ht, htc.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
              (Nat.log_mono_right (b := 2) hhalf)) 1)⟩)
          (fun r hr ↦ strategy_le_13_bound χ hk _ (reduceChild_m_ge χ st r)
            (reduceChild_m_le χ hm₂ r) (st.reduceChild_deg_pos χ hdeg_pos r)
            ((reduceActiveDeg_le_deg st hdeg_pos r).trans (hsmall _
              (CTState.mem_reduceActiveList_iff.mp (List.getElem_mem r.2)).1 hr))
            (st.linearIndependent_reduceChild χ hlin r))
        have hlen := st.reduceActiveList_length_le
        have hlog_eq := log2_half_add_one_le ha₁_ge2
        refine ⟨t, ht, htc.trans ?_⟩
        split_ifs
        · exact ((Nat.add_le_add_left (Nat.mul_le_mul_right B₁
              (by omega : st.reduceActiveList.length - 1 ≤ k - 1)) B₀).trans_eq
            (by dsimp [B₀, B₁]; ring)).trans
            (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlog_eq) 1)
        · exact ((Nat.mul_le_mul_right B₁ (by omega : st.reduceActiveList.length ≤ k - 1)).trans_eq
            (by dsimp [B₁]; ring)).trans
            ((Nat.le_mul_of_pos_right _ hlog_pos).trans (Nat.le_succ _))

/-- Explicit bounding polynomial `X ^ 5 + X + 1` for Proposition 5.1. -/
noncomputable def strategyBoundPoly : ℕ[X] := X ^ 5 + X + 1

/-- Proposition 5.1 (explicit polynomial form): when `|a_i - a_{i'}| ≤ 13` for `1 ≤ i, i' < ℓ`
and `a_j ≤ 13` for `j ≥ ℓ`, a valid `ReductionTree` achieves `O(k^5 (log a₁ + 1))` terms. -/
theorem prop_general_strategy_poly {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) {k ℓ : ℕ}
    (st : CTState K d) (hm : st.m = k) (hs : st.s.1 = 0) (hdeg_pos : ∀ j, 0 < st.deg j)
    (hclose : ∀ i i' : Fin st.m, 1 ≤ i.1 → i.1 < ℓ → 1 ≤ i'.1 → i'.1 < ℓ →
      |(st.deg i : ℤ) - (st.deg i' : ℤ)| ≤ 13)
    (htail : ∀ j : Fin st.m, ℓ ≤ j.1 → st.deg j ≤ 13)
    (hlin : LinearIndependent ℚ st.exp) :
    ∃ t : ReductionTree K d, t.Valid χ st ∧
      t.termCount ≤ strategyBoundPoly.eval k * (Nat.log 2 (st.deg st.s) + 1) ∧
      (2 ≤ st.deg st.s →
        t.termCount ≤ (2 * strategyBoundPoly).eval k * Nat.log 2 (st.deg st.s)) := by
  rcases eq_or_lt_of_le (by have := st.s.isLt; omega : 1 ≤ k) with hk1 | hk
  · refine ⟨.leafBase st.baseLeaf, .leafBase hdeg_pos hlin (.inr (hm.trans hk1.symm)), ?_,
      fun ha₁ ↦ ?_⟩
    · simp only [← hk1, ReductionTree.termCount_leafBase, strategyBoundPoly, eval_add, eval_pow,
        eval_X, eval_one]
      omega
    · have := Nat.log_pos Nat.one_lt_two ha₁
      simp only [← hk1, ReductionTree.termCount_leafBase, strategyBoundPoly, eval_mul, eval_ofNat,
        eval_add, eval_pow, eval_X, eval_one]
      omega
  · have hk_ge1 : 1 ≤ k - 1 := by omega
    have hpow_le : (k - 1) ^ 5 ≤ strategyBoundPoly.eval k := by
      have : (k - 1) ^ 5 ≤ k ^ 5 := Nat.pow_le_pow_left (by omega) 5
      simp only [strategyBoundPoly, eval_add, eval_pow, eval_X, eval_one]
      omega
    suffices hmain : ∃ t : ReductionTree K d, t.Valid χ st ∧
        t.termCount ≤ (k - 1) ^ 5 * (Nat.log 2 (st.deg st.s) + 1) by
      rcases hmain with ⟨t, ht, htc⟩
      refine ⟨t, ht, htc.trans (Nat.mul_le_mul_right _ hpow_le), fun ha₁ ↦ ?_⟩
      have h2 : Nat.log 2 (st.deg st.s) + 1 ≤ 2 * Nat.log 2 (st.deg st.s) := by
        have := Nat.log_pos Nat.one_lt_two ha₁; omega
      exact (htc.trans (Nat.mul_le_mul_right _ hpow_le)).trans
        ((Nat.mul_le_mul_left _ h2).trans_eq (by simp [eval_mul]; ring))
    by_cases hℓ_le2 : ℓ ≤ 2
    · let i₂ : Fin st.m := ⟨1, by omega⟩
      have hi₂ : i₂ ≠ st.s := fun h ↦ by have := congrArg Fin.val h; dsimp [i₂] at this; omega
      have hsmall : ∀ j : Fin st.m, j ≠ st.s → j ≠ i₂ → st.deg j ≤ 13 := fun j hjs hji ↦ by
        have : j.1 ≠ 0 := fun h ↦ hjs (Fin.ext (h.trans hs.symm))
        have : j.1 ≠ 1 := fun h ↦ hji (Fin.ext h)
        exact htail j (by omega)
      obtain ⟨t, ht, htc⟩ := prop_two_large_aux χ hk (st.deg st.s) st i₂ (by omega) hm.le rfl hi₂
        hdeg_pos hsmall hlin
      have hpow4 := Nat.pow_le_pow_right hk_ge1 (by omega : 4 ≤ 5)
      have hpow1 := Nat.one_le_pow 5 _ hk_ge1
      exact ⟨t, ht, htc.trans (by nlinarith)⟩
    · have hm_ge2 : 2 ≤ st.m := by omega
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt (hdeg_pos st.s)) with h1 | _
      · exact ⟨.leafBase st.baseLeaf, .leafBase hdeg_pos hlin (.inl h1.symm),
          by simp [← h1, Nat.one_le_pow _ _ hk_ge1]⟩
      · by_cases hact : st.reduceActiveList = []
        · obtain ⟨t, ht, _, htc⟩ := exists_reduceStep_zero χ hm_ge2 hdeg_pos hlin hact
          exact ⟨t, ht, by rw [htc]; exact Nat.mul_pos (Nat.one_le_pow 5 _ hk_ge1) (Nat.succ_pos _)⟩
        · have hchild_r : ∀ r : Fin st.reduceActiveList.length,
              ∃ t : ReductionTree K d, t.Valid χ (st.reduceChild χ r) ∧
                t.termCount ≤ (k - 1) ^ 4 * (Nat.log 2 (st.deg st.s) + 1) := fun r ↦ by
            let j := st.reduceActiveList[r]
            let st₁ := st.reduceChild χ r
            have hm₁1 := reduceChild_m_ge χ st r
            have hm₁2 := reduceChild_m_le χ hm.le r
            have hdeg₁ := st.reduceChild_deg_pos χ hdeg_pos r
            have hlin₁ := st.linearIndependent_reduceChild χ hlin r
            by_cases hj_tail : ℓ ≤ j.1
            · obtain ⟨t, ht, htc⟩ := strategy_le_13_bound χ hk st₁ hm₁1 hm₁2 hdeg₁
                ((by simp only [st₁, CTState.reduceChild_deg, CTState.reduceChild_s, Fin.cons_succ]
                     exact (reduceActiveDeg_le_deg st hdeg_pos r).trans (htail j hj_tail))) hlin₁
              exact ⟨t, ht, htc.trans ((Nat.pow_le_pow_right hk_ge1 (by omega : 3 ≤ 4)).trans
                (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))⟩
            · have hjs := (CTState.mem_reduceActiveList_iff.mp (List.getElem_mem r.2)).1
              have hj1 : 1 ≤ j.1 := by
                have : j.1 ≠ 0 := fun h ↦ hjs (Fin.ext (h.trans hs.symm))
                omega
              have hm₁_ge2 : 2 ≤ st₁.m := by
                have := List.length_pos_iff_ne_nil.mpr hact
                simp only [st₁, CTState.reduceChild_m]
                omega
              by_cases hact₁ : st₁.reduceActiveList = []
              · obtain ⟨t, ht, _, htc⟩ := exists_reduceStep_zero χ hm₁_ge2 hdeg₁ hlin₁ hact₁
                exact ⟨t, ht, by
                  rw [htc]; exact Nat.mul_pos (Nat.one_le_pow 4 _ hk_ge1) (Nat.succ_pos _)⟩
              · let z₁ : Fin st₁.m := ⟨0, hm₁1⟩
                have hdeg_u_small : ∀ u : Fin st₁.reduceActiveList.length,
                    st₁.reduceActiveList[u] ≠ z₁ → st₁.reduceActiveDeg u ≤ 13 := fun u hu0 ↦ by
                  let y : Fin (st.reduceActiveList.length + 1) := st₁.reduceActiveList[u]
                  have hy0 : y ≠ 0 := fun h ↦ hu0 (Fin.ext (congrArg Fin.val h))
                  let r' := Fin.pred y hy0
                  let j' := st.reduceActiveList[r']
                  have hj's := (CTState.mem_reduceActiveList_iff.mp (List.getElem_mem r'.2)).1
                  have hst1_y : st₁.deg y = st.reduceActiveDeg r' := by
                    simp only [st₁, CTState.reduceChild_deg]
                    rw [← Fin.succ_pred y hy0, Fin.cons_succ]
                  by_cases hj'_tail : ℓ ≤ j'.1
                  · exact (reduceActiveDeg_le_deg st₁ hdeg₁ u).trans (hst1_y ▸
                      (reduceActiveDeg_le_deg st hdeg_pos r').trans (htail j' hj'_tail))
                  · have hj'1 : 1 ≤ j'.1 := by
                      have : j'.1 ≠ 0 := fun h ↦ hj's (Fin.ext (h.trans hs.symm))
                      omega
                    have hle13 : ((st₁.deg y : ℤ) - (st₁.deg st₁.s : ℤ)).natAbs ≤ 13 := by
                      rw [← Int.ofNat_le, Int.natCast_natAbs, hst1_y]
                      simp only [st₁, CTState.reduceChild_deg, CTState.reduceChild_s, Fin.cons_succ]
                      rw [CTState.reduceActiveDeg_def, CTState.reduceActiveDeg_def]
                      exact (sremMod_natAbs_sub_le (st.deg j' : ℤ) (st.deg j : ℤ)
                        (hdeg_pos st.s)).trans (hclose j' j hj'1 (by omega) hj1 (by omega))
                    exact (by simpa [y] using reduceActiveDeg_le_abs_sub st₁ hdeg₁ u :
                      st₁.reduceActiveDeg u ≤ _).trans hle13
                let B₀ := (k - 1) ^ 4 * Nat.log 2 (st.deg st.s) + 1
                let B₁ := (k - 1) ^ 3
                obtain ⟨t, ht, htc⟩ := exists_reduceStep_branch_dist χ hm₁_ge2 hdeg₁ hlin₁ hact₁ z₁
                  B₀ B₁ (fun u hu0 ↦ by
                    let st₂ := st₁.reduceChild χ u
                    have hle_a1 : st₂.deg st₂.s ≤ st.deg st.s := by
                      have h := reduceActiveDeg_le_deg st₁ hdeg₁ u
                      have h0 : st₁.deg st₁.reduceActiveList[u] = st.deg st.s := by
                        have hu' : st₁.reduceActiveList[u] = z₁ := hu0
                        rw [hu']
                        simp [st₁, z₁]
                      rw [h0] at h
                      simpa [st₂] using h
                    have hsmall₂ := reduceChild_deg_of_ne χ u (P := (· ≤ 13)) fun v hvu ↦
                      hdeg_u_small v fun heq ↦ hvu (Fin.ext
                        (st₁.reduceActiveList_nodup.getElem_inj_iff.mp (heq.trans hu0.symm)))
                    obtain ⟨t, ht, htc⟩ := prop_two_large_aux χ hk (st₂.deg st₂.s) st₂
                      ⟨0, reduceChild_m_ge χ st₁ u⟩ (reduceChild_m_ge χ st₁ u)
                      (reduceChild_m_le χ hm₁2 u) rfl (Fin.succ_ne_zero u).symm
                      (st₁.reduceChild_deg_pos χ hdeg₁ u) hsmall₂
                      (st₁.linearIndependent_reduceChild χ hlin₁ u)
                    exact ⟨t, ht, htc.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
                      (Nat.log_mono_right hle_a1)) 1)⟩)
                  (fun u hu0 ↦ strategy_le_13_bound χ hk _ (reduceChild_m_ge χ st₁ u)
                    (reduceChild_m_le χ hm₁2 u) (st₁.reduceChild_deg_pos χ hdeg₁ u)
                    (by simpa using hdeg_u_small u hu0)
                    (st₁.linearIndependent_reduceChild χ hlin₁ u))
                have hlen_k : st₁.reduceActiveList.length ≤ k - 1 :=
                  st₁.reduceActiveList_length_le.trans (Nat.sub_le_sub_right hm₁2 1)
                refine ⟨t, ht, htc.trans ?_⟩
                split_ifs
                · have h1pow := Nat.one_le_pow 3 _ hk_ge1
                  have : (k - 1) ^ 4 = (k - 2) * (k - 1) ^ 3 + (k - 1) ^ 3 := by
                    rw [show (k - 1) ^ 4 = (k - 1) * (k - 1) ^ 3 by ring,
                      show k - 1 = k - 2 + 1 by omega]
                    ring
                  have hB := Nat.add_le_add_left (Nat.mul_le_mul_right B₁
                    (by omega : st₁.reduceActiveList.length - 1 ≤ k - 2)) B₀
                  dsimp [B₀, B₁] at hB ⊢
                  rw [mul_add, mul_one]
                  omega
                · exact (Nat.mul_le_mul_right B₁ hlen_k).trans ((by
                    rw [show (k - 1) * B₁ = (k - 1) ^ 4 by dsimp [B₁]; ring] :
                    (k - 1) * B₁ = (k - 1) ^ 4).trans_le
                      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
          obtain ⟨t, ht, htc⟩ := exists_reduceStep_branch χ hm_ge2 hdeg_pos hlin hact hchild_r
          refine ⟨t, ht, htc.trans ?_⟩
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          exact (Nat.mul_le_mul_right ((k - 1) ^ 4 * (Nat.log 2 (st.deg st.s) + 1))
            (st.reduceActiveList_length_le.trans (by omega : st.m - 1 ≤ k - 1))).trans_eq (by ring)

/-- Proposition 5.1 of `arXiv:2406.18955v1`: there exist universal polynomials `p, q : ℕ[X]` such
that every constant-term state satisfying the proximity/tail hypotheses (`|a_i - a_{i'}| ≤ 13`
for `1 ≤ i, i' < ℓ` and `a_j ≤ 13` for `j ≥ ℓ`) admits a valid `ReductionTree` of size at most
`p.eval k * (Nat.log 2 (deg s) + 1)` (and `q.eval k * Nat.log 2 (deg s)` when `2 ≤ deg s`). -/
theorem prop_general_strategy :
    ∃ p q : ℕ[X], ∀ {K : Type*} [Field K] {d : ℕ}
      (χ : Multiplicative (Fin d → ℚ) →* Kˣ) {k ℓ : ℕ}
      (st : CTState K d), st.m = k → st.s.1 = 0 → (∀ j, 0 < st.deg j) →
      (∀ i i' : Fin st.m, 1 ≤ i.1 → i.1 < ℓ → 1 ≤ i'.1 → i'.1 < ℓ →
        |(st.deg i : ℤ) - (st.deg i' : ℤ)| ≤ 13) →
      (∀ j : Fin st.m, ℓ ≤ j.1 → st.deg j ≤ 13) → LinearIndependent ℚ st.exp →
      ∃ t : ReductionTree K d, t.Valid χ st ∧
        t.termCount ≤ p.eval k * (Nat.log 2 (st.deg st.s) + 1) ∧
        (2 ≤ st.deg st.s → t.termCount ≤ q.eval k * Nat.log 2 (st.deg st.s)) :=
  ⟨strategyBoundPoly, 2 * strategyBoundPoly, fun {_} [_] {_} χ {_ _} st hm hs hdeg hclose
      htail hlin ↦ prop_general_strategy_poly χ st hm hs hdeg hclose htail hlin⟩

/-- Proposition 5.1 with an explicit pre-transformation `keyStep u`: if applying the Xin–Zhang
key transformation (`u ≠ 0`, `gcd(|u|, deg s) = 1`) to `st₀` yields `st = st₀.keyChild u` meeting
the proximity/tail hypotheses, then `st₀` admits a valid `.keyStep u child` `ReductionTree`
with the same polynomial-in-`k` times `log (deg s)` bound. -/
theorem prop_general_strategy_after_keyTransform :
    ∃ p q : ℕ[X], ∀ {K : Type*} [Field K] {d : ℕ}
      (χ : Multiplicative (Fin d → ℚ) →* Kˣ) {k ℓ : ℕ}
      (st₀ : CTState K d) (u : ℤ), u ≠ 0 → Nat.Coprime u.natAbs (st₀.deg st₀.s) →
      let st := st₀.keyChild u
      st.m = k → st.s.1 = 0 → (∀ j, 0 < st₀.deg j) →
      (∀ i i' : Fin st.m, 1 ≤ i.1 → i.1 < ℓ → 1 ≤ i'.1 → i'.1 < ℓ →
        |(st.deg i : ℤ) - (st.deg i' : ℤ)| ≤ 13) →
      (∀ j : Fin st.m, ℓ ≤ j.1 → st.deg j ≤ 13) → LinearIndependent ℚ st₀.exp →
      ∃ t : ReductionTree K d, t.Valid χ st₀ ∧
        t.termCount ≤ p.eval k * (Nat.log 2 (st₀.deg st₀.s) + 1) ∧
        (2 ≤ st₀.deg st₀.s → t.termCount ≤ q.eval k * Nat.log 2 (st₀.deg st₀.s)) := by
  refine ⟨strategyBoundPoly, 2 * strategyBoundPoly, ?_⟩
  intro K _ d χ k ℓ st₀ u hu hcop st hm hs hdeg hclose htail hlin
  have hdeg' : ∀ j, 0 < st.deg j := CTState.keyChild_deg_pos hdeg hu
  have hlin' : LinearIndependent ℚ st.exp := CTState.linearIndependent_keyChild hlin hu
  obtain ⟨child, hvalid, hbd1, hbd2⟩ :=
    prop_general_strategy_poly χ st hm hs hdeg' hclose htail hlin'
  have hdeg_eq : st.deg st.s = st₀.deg st₀.s := by simp [st]
  rw [hdeg_eq] at hbd1 hbd2
  exact ⟨.keyStep u child, .keyStep hdeg hlin hu hcop hvalid,
    by simpa using hbd1, fun hs2 ↦ by simpa using hbd2 hs2⟩

end StrategyBounds

section NonVacuityCheck

private abbrev SymAlg4 : Type := AddMonoidAlgebra ℚ (Fin 4 → ℚ)

private abbrev SymField4 : Type := FractionRing SymAlg4

private noncomputable def symMon4Hom : Multiplicative (Fin 4 → ℚ) →* SymField4ˣ where
  toFun x := Units.mk0 (algebraMap SymAlg4 SymField4 (AddMonoidAlgebra.single x.toAdd 1))
    (fun h ↦ by
      have hi := IsFractionRing.injective SymAlg4 SymField4 (h.trans (map_zero _).symm)
      have hc := congrArg (fun f : SymAlg4 ↦ f.coeff x.toAdd) hi
      simp at hc)
  map_one' := by ext1; simp [← AddMonoidAlgebra.one_def]
  map_mul' x y := by
    ext1
    change algebraMap SymAlg4 SymField4 (AddMonoidAlgebra.single (x.toAdd + y.toAdd) 1) =
      algebraMap SymAlg4 SymField4 (AddMonoidAlgebra.single x.toAdd 1) *
        algebraMap SymAlg4 SymField4 (AddMonoidAlgebra.single y.toAdd 1)
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]

private lemma symMon4Hom_inj : ∀ v : Fin 4 → ℚ, zPowG symMon4Hom v = 1 → v = 0 := by
  intro v hv
  rw [zPowG_def] at hv
  have hAlg : (AddMonoidAlgebra.single v (1 : ℚ) : SymAlg4) = AddMonoidAlgebra.single 0 1 :=
    IsFractionRing.injective SymAlg4 SymField4
      (by simpa [symMon4Hom, ← AddMonoidAlgebra.one_def] using hv)
  have hc := congrArg (fun f : SymAlg4 ↦ f.coeff v) hAlg
  change (Finsupp.single v (1 : ℚ)) v = (Finsupp.single (0 : Fin 4 → ℚ) (1 : ℚ)) v at hc
  rw [Finsupp.single_eq_same, Finsupp.single_apply] at hc
  by_contra hv0
  simp [Ne.symm hv0] at hc

/-- Joint non-vacuity sanity check for `prop_general_strategy_after_keyTransform` and
`reductionTree_sound`: constructs a concrete non-degenerate 4-variable cone (`k = 4`, `ℓ = 3`,
degrees `(100, 10, 7, 2)`, multiplier `u = 3`) over a field `K` with injective character `χ`, and
obtains a valid, sound `ReductionTree` meeting the Proposition 5.1 polynomial-logarithmic bound. -/
theorem prop_general_strategy_nonvacuous :
    ∃ (K : Type) (_ : Field K) (χ : Multiplicative (Fin 4 → ℚ) →* Kˣ),
      (∀ v : Fin 4 → ℚ, zPowG χ v = 1 → v = 0) ∧
      let st₀ : CTState K 4 :=
        { m := 4
          s := 0
          deg := ![100, 10, 7, 2]
          exp := fun i j ↦ if j = i then 1 else 0
          coeff := 1
          num := [(0, 0, 1)] }
      ∃ t : ReductionTree K 4,
        t.Valid χ st₀ ∧
        t.evalLeaves χ = st₀.generalCT χ ∧
        t.termCount ≤ 2 * strategyBoundPoly.eval 4 * Nat.log 2 100 := by
  refine ⟨SymField4, inferInstance, symMon4Hom, symMon4Hom_inj, ?_⟩
  intro st₀
  have hlin : LinearIndependent ℚ st₀.exp := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrFun hg i
    simp only [st₀, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    simpa [Finset.sum_ite_eq'] using h
  have hst0_deg : st₀.deg = ![100, 10, 7, 2] := rfl
  have hst0_s : st₀.s = (0 : Fin 4) := rfl
  have hdeg_eq : ∀ x : Fin (st₀.keyChild 3).m,
      (st₀.keyChild 3).deg x = ![100, 30, 21, 6] ⟨x.1, x.isLt⟩ := fun x ↦ by
    fin_cases x <;> rfl
  have hclose : ∀ i i' : Fin (st₀.keyChild 3).m, 1 ≤ i.1 → i.1 < 3 → 1 ≤ i'.1 → i'.1 < 3 →
      |((st₀.keyChild 3).deg i : ℤ) - ((st₀.keyChild 3).deg i' : ℤ)| ≤ 13 := by
    intro i i' hi1 hi3 hi1' hi3'
    rw [hdeg_eq i, hdeg_eq i']
    fin_cases i <;> fin_cases i' <;>
      (try (simp only at hi1 hi3 hi1' hi3'; omega)) <;> decide
  have htail : ∀ j : Fin (st₀.keyChild 3).m, 3 ≤ j.1 → (st₀.keyChild 3).deg j ≤ 13 := by
    intro j hj
    rw [hdeg_eq j]
    fin_cases j <;> (try (simp only at hj; omega)); decide
  have hdeg0 : ∀ j, 0 < st₀.deg j := fun j ↦ by
    rw [hst0_deg]; fin_cases j <;> decide
  have hcop3 : Nat.Coprime (3 : ℤ).natAbs (st₀.deg st₀.s) := by
    rw [hst0_s, hst0_deg]; decide
  obtain ⟨child, hvalid, hbd1, _⟩ := prop_general_strategy_poly symMon4Hom
    (ℓ := 3) (st₀.keyChild 3) rfl rfl
    (CTState.keyChild_deg_pos hdeg0 (by decide)) hclose htail
    (CTState.linearIndependent_keyChild hlin (by decide))
  refine ⟨.keyStep 3 child, .keyStep hdeg0 hlin (by decide) hcop3 hvalid, ?_, ?_⟩
  · exact reductionTree_sound symMon4Hom symMon4Hom_inj
      (.keyStep hdeg0 hlin (by decide) hcop3 hvalid)
  · simp only [ReductionTree.termCount_keyStep]
    have hs100 : (st₀.keyChild 3).deg (st₀.keyChild 3).s = 100 := by
      simp only [CTState.keyChild_s, CTState.keyChild_deg, hst0_s, hst0_deg]
      decide
    rw [hs100] at hbd1
    have hmul : strategyBoundPoly.eval 4 * (Nat.log 2 100 + 1) ≤
        2 * strategyBoundPoly.eval 4 * Nat.log 2 100 := by
      have : Nat.log 2 100 + 1 ≤ 2 * Nat.log 2 100 := by
        have : Nat.log 2 100 = 6 := by decide
        omega
      nlinarith
    exact hbd1.trans hmul

end NonVacuityCheck

section OpenProblem

/-- Section 5 Open Problem of `arXiv:2406.18955v1`: existence of an arithmetic algorithm `p`
computing the three-variable denumerant `d(n; a, b, c)` in `O(log a + 1)` arithmetic operations
for all `0 < a < b < c` with `gcd(a, b, c) = 1` and `n : ℕ`. -/
def openProblemFastLogA : Prop :=
  ∃ (C : ℕ) (p : Arith (ℤ × ℤ × ℤ × ℤ) ℤ),
    ∀ (a b c n : ℕ), 0 < a → a < b → b < c → Nat.gcd a (Nat.gcd b c) = 1 →
      Arith.ComputesIn p ((a : ℤ), (b : ℤ), (c : ℤ), (n : ℤ))
        (Nat.denumerant ![a, b, c] n : ℤ) (C * (Nat.log 2 a + 1))

/-- Unfolding equivalence for `openProblemFastLogA`. -/
theorem openProblemFastLogA_iff :
    openProblemFastLogA ↔
      ∃ (C : ℕ) (p : Arith (ℤ × ℤ × ℤ × ℤ) ℤ),
        ∀ (a b c n : ℕ), 0 < a → a < b → b < c → Nat.gcd a (Nat.gcd b c) = 1 →
          Arith.ComputesIn p ((a : ℤ), (b : ℤ), (c : ℤ), (n : ℤ))
            (Nat.denumerant ![a, b, c] n : ℤ) (C * (Nat.log 2 a + 1)) :=
  Iff.rfl

end OpenProblem

end Papers.arxiv_2406_18955
