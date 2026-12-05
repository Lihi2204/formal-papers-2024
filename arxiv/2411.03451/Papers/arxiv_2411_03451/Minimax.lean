module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami,
   "Redundancy Is All You Need (for CSP Sparsification)", arXiv:2411.03451 (v1),
   https://arxiv.org/abs/2411.03451. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_03451/README.md.
-/

public import Papers.arxiv_2411_03451.ThetaSparse

import PaperLib.Optimization.GameTheory.ZeroSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimax Duality and Iterative Sparse-Code Removal (§4.4)

Formalization of §4.4 (`subsec:minimax`: `HasThetaCover`, minimax duality `prop:cover-sparse`,
and iterative sparse-code removal `lem:sparse-removal`) of `arXiv:2411.03451v1` (*Redundancy Is All
You Need (for CSP Sparsification)* by Joshua Brakensiek and Venkatesan Guruswami), proved under
standard Lean axioms.

## Main declarations

- `HasThetaCover`: a code `C ⊆ {0, 1}^ι` admits a `θ`-cover `Q : PMF ι` with `E_{i ~ Q}[c_i] ≥ θ⁻¹`
  for every `c ∈ C`.
- `exists_hasThetaCover_or_isThetaSparse` (§4.4, Proposition 4.11 / `prop:cover-sparse`): minimax
  dichotomy between `HasThetaCover C θ` and existence of a `θ`-sparse distribution supported on `C`.
- `exists_subset_card_le_exp_hasThetaCover` (§4.4, Lemma 4.12 / `lem:sparse-removal`): removing at
  most `2^{H(C, θ)}` codewords leaves a code with a `θ`-cover.
-/

@[expose] public section

namespace Papers.arxiv_2411_03451

open Finset Real
open scoped BigOperators ENNReal NNReal

private lemma sum_pmf_toReal_one {α : Type*} [Fintype α] (D : PMF α) :
    ∑ a : α, (D a).toReal = 1 := by
  have hsum : ∑ a : α, D a = 1 := by rw [← D.tsum_coe, tsum_fintype]
  rw [← ENNReal.toReal_sum (fun a _ ↦ D.apply_ne_top a), hsum, ENNReal.toReal_one]

/-! ### Section 1: `θ`-Covers and Minimax Dichotomy (§4.4, Proposition 4.11) -/

section MinimaxDuality

/-- A Boolean code `C : Finset (ι → Bool)` has a `θ`-cover if there exists `Q : PMF ι` such that
`∑_{i} c_i * Q(i) ≥ θ⁻¹` for all `c ∈ C` (§4.4). -/
def HasThetaCover {ι : Type*} [Fintype ι] (C : Finset (ι → Bool)) (θ : ℝ) : Prop :=
  ∃ Q : PMF ι, ∀ c ∈ C, θ⁻¹ ≤ ∑ i : ι, if c i then (Q i).toReal else 0

theorem hasThetaCover_def {ι : Type*} [Fintype ι] (C : Finset (ι → Bool)) (θ : ℝ) :
    HasThetaCover C θ =
      ∃ Q : PMF ι, ∀ c ∈ C, θ⁻¹ ≤ ∑ i : ι, if c i then (Q i).toReal else 0 := rfl

theorem hasThetaCover_empty {ι : Type*} [Fintype ι] [Nonempty ι] (θ : ℝ) :
    HasThetaCover (∅ : Finset (ι → Bool)) θ :=
  ⟨PMF.pure (Classical.arbitrary ι), fun _ hc ↦ absurd hc (notMem_empty _)⟩

theorem hasThetaCover_mono {ι : Type*} [Fintype ι] {C₁ C₂ : Finset (ι → Bool)} (hsub : C₁ ⊆ C₂)
    {θ : ℝ} (hcov : HasThetaCover C₂ θ) : HasThetaCover C₁ θ :=
  let ⟨Q, hQ⟩ := hcov; ⟨Q, fun c hc ↦ hQ c (hsub hc)⟩

/-- Proposition 4.11 (`prop:cover-sparse`): for every code `C` on a nonempty finite coordinate set
and every `θ : ℝ`, either `C` has a `θ`-cover or there exists a `θ`-sparse distribution `P`
supported on `C`. -/
theorem exists_hasThetaCover_or_isThetaSparse {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (C : Finset (ι → Bool)) (θ : ℝ) :
    HasThetaCover C θ ∨
      ∃ P : PMF (ι → Bool), P.support ⊆ (C : Set (ι → Bool)) ∧ IsThetaSparse θ P := by
  classical
  by_cases hC : C.Nonempty
  · have : Nonempty C := hC.coe_sort
    let A : C → ι → ℝ := fun c i ↦ if c.1 i then 1 else 0
    obtain ⟨p, q, hsaddle⟩ := GameTheory.exists_isSaddlePointOn_matrixBilinearPayoff A
    let η : ℝ := GameTheory.matrixBilinearPayoff A p q
    let fQ : ι → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (q.weights i)
    have hfQ : ∑ i : ι, fQ i = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ q.weights_nonneg i, q.total_of_fintype,
        ENNReal.ofReal_one]
    let Q : PMF ι := PMF.ofFintype fQ hfQ
    have hQ_apply : ∀ i : ι, (Q i).toReal = q.weights i := fun i ↦
      ENNReal.toReal_ofReal (q.weights_nonneg i)
    let fP : (ι → Bool) → ℝ≥0∞ := fun c ↦
      if hc : c ∈ C then ENNReal.ofReal (p.weights ⟨c, hc⟩) else 0
    have hfP : ∑ c : ι → Bool, fP c = 1 := by
      calc ∑ c : ι → Bool, fP c
          = ∑ c ∈ C, fP c := (sum_subset (subset_univ C) fun c _ hc ↦ by simp [fP, hc]).symm
        _ = ∑ c : C, fP c.1 := (Finset.sum_coe_sort C fP).symm
        _ = ∑ c : C, ENNReal.ofReal (p.weights c) := sum_congr rfl fun c _ ↦ by
            simp [fP, c.2]
        _ = ENNReal.ofReal (∑ c : C, p.weights c) :=
            (ENNReal.ofReal_sum_of_nonneg fun c _ ↦ p.weights_nonneg c).symm
        _ = 1 := by rw [p.total_of_fintype, ENNReal.ofReal_one]
    let P : PMF (ι → Bool) := PMF.ofFintype fP hfP
    have hP_supp : P.support ⊆ (C : Set (ι → Bool)) := fun c hc ↦ by
      rw [PMF.mem_support_iff] at hc
      by_contra hnot
      have hnot' : c ∉ C := hnot
      exact hc (by change fP c = 0; simp [fP, hnot'])
    have hP_toReal : ∀ c : ι → Bool,
        (P c).toReal = if hc : c ∈ C then p.weights ⟨c, hc⟩ else 0 := fun c ↦ by
      change (fP c).toReal = _
      dsimp only [fP]
      split_ifs with hc
      · exact ENNReal.toReal_ofReal (p.weights_nonneg ⟨c, hc⟩)
      · exact ENNReal.toReal_zero
    by_cases hη : θ⁻¹ ≤ η
    · refine Or.inl ⟨Q, fun c hc ↦ ?_⟩
      have hmin : η ≤ GameTheory.matrixBilinearPayoff A (Convexity.StdSimplex.single ⟨c, hc⟩) q :=
        hsaddle (Convexity.StdSimplex.single ⟨c, hc⟩) (Set.mem_univ _) q (Set.mem_univ _)
      have hval : GameTheory.matrixBilinearPayoff A (Convexity.StdSimplex.single ⟨c, hc⟩) q =
          ∑ i : ι, if c i then (Q i).toReal else 0 := by
        rw [GameTheory.matrixBilinearPayoff_single_left]
        refine sum_congr rfl fun i _ ↦ ?_
        dsimp only [A]
        by_cases hci : c i = true <;> simp [hci, hQ_apply i]
      exact hη.trans (hmin.trans_eq hval)
    · push Not at hη
      refine Or.inr ⟨P, hP_supp, fun i ↦ ?_⟩
      have hmax : GameTheory.matrixBilinearPayoff A p (Convexity.StdSimplex.single i) ≤ η :=
        hsaddle p (Set.mem_univ _) (Convexity.StdSimplex.single i) (Set.mem_univ _)
      have hval : GameTheory.matrixBilinearPayoff A p (Convexity.StdSimplex.single i) =
          coordExpect P i := by
        rw [GameTheory.matrixBilinearPayoff_single_right, coordExpect_def]
        have hstep : ∑ c : C, p.weights c * A c i =
            ∑ c : C, if c.1 i then (P c.1).toReal else 0 := by
          refine sum_congr rfl fun c _ ↦ ?_
          dsimp only [A]
          by_cases hci : c.1 i = true <;> simp [hci, hP_toReal, c.2]
        rw [hstep, Finset.sum_coe_sort C fun c ↦ if c i then (P c).toReal else 0]
        exact sum_subset (subset_univ C) fun c _ hnot ↦ by
          rw [hP_toReal c]; by_cases hci : c i = true <;> simp [hci, hnot]
      exact (hval ▸ hmax).trans hη.le
  · rw [not_nonempty_iff_eq_empty.mp hC]
    exact Or.inl (hasThetaCover_empty θ)

end MinimaxDuality

/-! ### Section 2: Iterative Sparse-Code Removal (§4.4, Lemma 4.12) -/

section SparseRemoval

private noncomputable def pmfMax {α : Type*} (C : Finset α) (ν : PMF α) : ℝ :=
  if h : C.Nonempty then C.sup' h (fun c ↦ (ν c).toReal) else 0

private lemma pmfMax_ge {α : Type*} {C : Finset α} (ν : PMF α) {c : α} (hc : c ∈ C) :
    (ν c).toReal ≤ pmfMax C ν := by
  have hne : C.Nonempty := ⟨c, hc⟩
  dsimp only [pmfMax]
  split_ifs
  exact Finset.le_sup' (fun x ↦ (ν x).toReal) hc

private lemma exists_mem_eq_pmfMax {α : Type*} {C : Finset α} (hC : C.Nonempty) (ν : PMF α) :
    ∃ c ∈ C, (ν c).toReal = pmfMax C ν := by
  dsimp only [pmfMax]
  split_ifs
  obtain ⟨c, hc, hceq⟩ := Finset.exists_mem_eq_sup' hC (fun x ↦ (ν x).toReal)
  exact ⟨c, hc, hceq.symm⟩

private noncomputable def argmaxFinset {α : Type*} (C : Finset α) (ν : PMF α) : Finset α :=
  C.filter fun c ↦ (ν c).toReal = pmfMax C ν

private lemma entropy2PMF_eq_sum_logb_inv {α : Type*} [Fintype α] (ν : PMF α) :
    entropy2PMF ν = ∑ a : α, (ν a).toReal * Real.logb 2 ((ν a).toReal⁻¹) := by
  rw [entropy2PMF_def, InformationTheory.pmfShannonEntropyReal_def, Finset.sum_div]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Real.negMulLog_def, Real.logb]
  by_cases ha : (ν a).toReal = 0
  · simp [ha]
  · rw [Real.log_inv]; ring

private lemma card_argmaxFinset_le_rpow_thetaEntropyBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Finset (ι → Bool)} {θ : ℝ} (hθ : 1 ≤ θ) {ν : PMF (ι → Bool)}
    (hsupp : ν.support ⊆ (C : Set (ι → Bool))) (hsp : IsThetaSparse θ ν) :
    (#(argmaxFinset C ν) : ℝ) ≤ (2 : ℝ) ^ thetaEntropyBound C θ := by
  let S := argmaxFinset C ν
  by_cases hS : S.Nonempty
  · have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS)
    let p_max := pmfMax C ν
    have hcard_pmax : (#S : ℝ) * p_max ≤ 1 := by
      have hsum_S : ∑ c ∈ S, (ν c).toReal = (#S : ℝ) * p_max := by
        have hconst : ∑ c ∈ S, (ν c).toReal = ∑ _c ∈ S, p_max :=
          sum_congr rfl fun c hc ↦ (mem_filter.mp hc).2
        rw [hconst, sum_const, nsmul_eq_mul]
      calc (#S : ℝ) * p_max = ∑ c ∈ S, (ν c).toReal := hsum_S.symm
        _ ≤ ∑ c : ι → Bool, (ν c).toReal :=
            sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ ↦ ENNReal.toReal_nonneg
        _ = 1 := sum_pmf_toReal_one ν
    have hpmax_pos : 0 < p_max := by
      obtain ⟨c₀, hc₀⟩ := ν.support_nonempty
      have hc₀_pos : 0 < (ν c₀).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff ν c₀).mp hc₀) (ν.apply_ne_top c₀)
      exact hc₀_pos.trans_le (pmfMax_ge ν (hsupp hc₀))
    have hpmax_le_inv : p_max ≤ (#S : ℝ)⁻¹ := by
      rw [← one_div, le_div_iff₀ hS_pos]; linarith
    have hlog_le : Real.logb 2 (#S : ℝ) ≤ entropy2PMF ν := by
      rw [entropy2PMF_eq_sum_logb_inv ν]
      have h1 : Real.logb 2 (#S : ℝ) = ∑ c : ι → Bool, (ν c).toReal * Real.logb 2 (#S : ℝ) := by
        rw [← Finset.sum_mul, sum_pmf_toReal_one, one_mul]
      rw [h1]
      refine sum_le_sum fun c _ ↦ ?_
      by_cases hc0 : (ν c).toReal = 0
      · simp [hc0]
      · have hc_pos : 0 < (ν c).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hc0)
        have hc_supp : c ∈ ν.support := (PMF.mem_support_iff ν c).mpr fun h0 ↦ hc0 (by simp [h0])
        have hc_mem : c ∈ C := hsupp hc_supp
        have hc_le : (ν c).toReal ≤ (#S : ℝ)⁻¹ := (pmfMax_ge ν hc_mem).trans hpmax_le_inv
        have hS_le_inv : (#S : ℝ) ≤ (ν c).toReal⁻¹ := (le_inv_comm₀ hc_pos hS_pos).mp hc_le
        exact mul_le_mul_of_nonneg_left
          (Real.logb_le_logb_of_le (by norm_num) hS_pos hS_le_inv) hc_pos.le
    have hbound : Real.logb 2 (#S : ℝ) ≤ thetaEntropyBound C θ :=
      hlog_le.trans (entropy2PMF_le_thetaEntropyBound hθ hsupp hsp)
    calc (#S : ℝ) = (2 : ℝ) ^ Real.logb 2 (#S : ℝ) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hS_pos).symm
      _ ≤ (2 : ℝ) ^ thetaEntropyBound C θ :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hbound
  · change (#S : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hS, card_empty, Nat.cast_zero]
    exact Real.rpow_nonneg (by norm_num) _

private lemma sparse_removal_step_aux {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (C : Finset (ι → Bool)) {θ : ℝ} (hθ : 1 ≤ θ) :
    ∀ (k : ℕ) (ν : PMF (ι → Bool)), ν.support ⊆ (C : Set (ι → Bool)) → IsThetaSparse θ ν →
      #(C \ argmaxFinset C ν) ≤ k →
      ∃ S ⊆ C, (#S : ℝ) ≤ (2 : ℝ) ^ thetaEntropyBound C θ ∧ HasThetaCover (C \ S) θ := by
  intro k
  induction k with
  | zero =>
    intro ν hsupp hsp hcard0
    have hempty : C \ argmaxFinset C ν = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard0)
    refine ⟨argmaxFinset C ν, filter_subset _ C,
      card_argmaxFinset_le_rpow_thetaEntropyBound hθ hsupp hsp, ?_⟩
    rw [hempty]; exact hasThetaCover_empty θ
  | succ k ih =>
    intro ν hsupp hsp hcard_le
    let S := argmaxFinset C ν
    change #(C \ S) ≤ k + 1 at hcard_le
    by_cases hcov : HasThetaCover (C \ S) θ
    · exact ⟨S, filter_subset _ C, card_argmaxFinset_le_rpow_thetaEntropyBound hθ hsupp hsp, hcov⟩
    · have hCS_ne : (C \ S).Nonempty := by
        by_contra he
        rw [not_nonempty_iff_eq_empty.mp he] at hcov
        exact hcov (hasThetaCover_empty θ)
      obtain hcov' | ⟨μ, hμ_supp, hμ_sp⟩ := exists_hasThetaCover_or_isThetaSparse (C \ S) θ
      · exact absurd hcov' hcov
      · have hC_ne : C.Nonempty := let ⟨c, hc⟩ := hCS_ne; ⟨c, (mem_sdiff.mp hc).1⟩
        let p_max := pmfMax C ν
        have hpmax_pos : 0 < p_max := by
          obtain ⟨c₀, hc₀⟩ := ν.support_nonempty
          have hc₀_pos : 0 < (ν c₀).toReal :=
            ENNReal.toReal_pos ((PMF.mem_support_iff ν c₀).mp hc₀) (ν.apply_ne_top c₀)
          exact hc₀_pos.trans_le (pmfMax_ge ν (hsupp hc₀))
        have hlt_pmax : ∀ c ∈ C \ S, (ν c).toReal < p_max := fun c hc ↦ by
          have hc_mem := (mem_sdiff.mp hc).1
          have hc_not := (mem_sdiff.mp hc).2
          refine lt_of_le_of_ne (pmfMax_ge ν hc_mem) fun hEq ↦ ?_
          exact hc_not (mem_filter.mpr ⟨hc_mem, hEq⟩)
        let q_fn : (ι → Bool) → ℝ := fun c ↦
          (p_max - (ν c).toReal) / (p_max - (ν c).toReal + (μ c).toReal)
        have hden_pos : ∀ c ∈ C \ S, 0 < p_max - (ν c).toReal + (μ c).toReal := fun c hc ↦ by
          have h1 : 0 < p_max - (ν c).toReal := sub_pos.mpr (hlt_pmax c hc)
          have h2 : 0 ≤ (μ c).toReal := ENNReal.toReal_nonneg
          linarith
        have hq_pos_on : ∀ c ∈ C \ S, 0 < q_fn c := fun c hc ↦
          div_pos (sub_pos.mpr (hlt_pmax c hc)) (hden_pos c hc)
        let q : ℝ := (C \ S).inf' hCS_ne q_fn
        obtain ⟨c_min, hc_min_mem, hc_min_eq⟩ := exists_mem_eq_inf' hCS_ne q_fn
        have hq_min : q = q_fn c_min := hc_min_eq
        have hq_pos : 0 < q := hq_min ▸ hq_pos_on c_min hc_min_mem
        have hq_lt1 : q < 1 := by
          obtain ⟨c₁, hc₁⟩ := μ.support_nonempty
          have hc₁_mem : c₁ ∈ C \ S := hμ_supp hc₁
          have hc₁_pos : 0 < (μ c₁).toReal :=
            ENNReal.toReal_pos ((PMF.mem_support_iff μ c₁).mp hc₁) (μ.apply_ne_top c₁)
          have hq1 : q_fn c₁ < 1 := by
            dsimp only [q_fn]
            rw [div_lt_one (hden_pos c₁ hc₁_mem)]; linarith
          exact (inf'_le q_fn hc₁_mem).trans_lt hq1
        let a : ℝ≥0 := ⟨1 - q, by linarith⟩
        let b : ℝ≥0 := ⟨q, hq_pos.le⟩
        have hab : a + b = 1 := NNReal.coe_injective (by change (1 - q) + q = 1; ring)
        let ν' : PMF (ι → Bool) := ν.mix hab μ
        have hν'_supp : ν'.support ⊆ (C : Set (ι → Bool)) := fun c hc ↦ by
          rw [PMF.mem_support_iff] at hc
          by_contra hnot
          have hν0 : ν c = 0 :=
            not_not.mp ((PMF.mem_support_iff ν c).not.mp fun hm ↦ hnot (hsupp hm))
          have hμ0 : μ c = 0 := not_not.mp ((PMF.mem_support_iff μ c).not.mp fun hm ↦
            hnot (mem_coe.mpr (mem_sdiff.mp (hμ_supp hm)).1))
          exact hc (by simp [ν', PMF.mix_apply, hν0, hμ0])
        have hν'_sp : IsThetaSparse θ ν' := hsp.mix hab hμ_sp
        have hν'_toReal : ∀ c : ι → Bool,
            (ν' c).toReal = (1 - q) * (ν c).toReal + q * (μ c).toReal := fun c ↦ by
          change (↑a * ν c + ↑b * μ c).toReal = _
          rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (ν.apply_ne_top c))
              (ENNReal.mul_ne_top ENNReal.coe_ne_top (μ.apply_ne_top c)),
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
          rfl
        have hν'_eq_on_S : ∀ c ∈ S, (ν' c).toReal = (1 - q) * p_max := fun c hc ↦ by
          have hνc : (ν c).toReal = p_max := (mem_filter.mp hc).2
          have hμc : μ c = 0 := not_not.mp ((PMF.mem_support_iff μ c).not.mp fun hm ↦
            (mem_sdiff.mp (hμ_supp hm)).2 hc)
          rw [hν'_toReal, hνc, hμc, ENNReal.toReal_zero, mul_zero, add_zero]
        have hν'_diff : ∀ c ∈ C \ S,
            (1 - q) * p_max - (ν' c).toReal =
              (q_fn c - q) * (p_max - (ν c).toReal + (μ c).toReal) := fun c hc ↦ by
          have hne : p_max - (ν c).toReal + (μ c).toReal ≠ 0 := (hden_pos c hc).ne'
          rw [hν'_toReal]
          dsimp only [q_fn]
          field_simp [hne]
          ring
        have hν'_le : ∀ c ∈ C, (ν' c).toReal ≤ (1 - q) * p_max := fun c hc ↦ by
          by_cases hcS : c ∈ S
          · exact (hν'_eq_on_S c hcS).le
          · have hc_mem : c ∈ C \ S := mem_sdiff.mpr ⟨hc, hcS⟩
            have hq_le : q ≤ q_fn c := inf'_le q_fn hc_mem
            have hdiff := hν'_diff c hc_mem
            have hnn : 0 ≤ (q_fn c - q) * (p_max - (ν c).toReal + (μ c).toReal) :=
              mul_nonneg (sub_nonneg.mpr hq_le) (hden_pos c hc_mem).le
            linarith
        have hν'_cmin : (ν' c_min).toReal = (1 - q) * p_max := by
          have hdiff := hν'_diff c_min hc_min_mem
          rw [← hq_min, sub_self, zero_mul] at hdiff
          linarith
        have hpmax' : pmfMax C ν' = (1 - q) * p_max := by
          refine le_antisymm ?_ ?_
          · obtain ⟨c, hc, hceq⟩ := exists_mem_eq_pmfMax hC_ne ν'
            exact hceq ▸ hν'_le c hc
          · exact hν'_cmin ▸ pmfMax_ge ν' (mem_sdiff.mp hc_min_mem).1
        have hS_sub : S ⊆ argmaxFinset C ν' := fun c hc ↦
          mem_filter.mpr ⟨(mem_filter.mp hc).1, (hν'_eq_on_S c hc).trans hpmax'.symm⟩
        have hcmin_mem' : c_min ∈ argmaxFinset C ν' :=
          mem_filter.mpr ⟨(mem_sdiff.mp hc_min_mem).1, hν'_cmin.trans hpmax'.symm⟩
        have hssub : C \ argmaxFinset C ν' ⊂ C \ S :=
          Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset_sdiff Subset.rfl hS_sub, fun hEq ↦ by
            have hcmin_nmem : c_min ∉ C \ argmaxFinset C ν' := fun h ↦
              (mem_sdiff.mp h).2 hcmin_mem'
            exact hcmin_nmem (hEq ▸ hc_min_mem)⟩
        have hlt_card : #(C \ argmaxFinset C ν') < #(C \ S) := card_lt_card hssub
        exact ih ν' hν'_supp hν'_sp (by omega)

/-- Lemma 4.12 (`lem:sparse-removal`): for any code `C : Finset (ι → Bool)` on a nonempty finite
coordinate set and any `θ ≥ 1`, there exists `S ⊆ C` with `|S| ≤ 2^{H(C, θ)}` such that `C \ S`
has a `θ`-cover. -/
theorem exists_subset_card_le_exp_hasThetaCover {ι : Type*} [Fintype ι] [Nonempty ι]
    (C : Finset (ι → Bool)) {θ : ℝ} (hθ : 1 ≤ θ) :
    ∃ S ⊆ C, (#S : ℝ) ≤ (2 : ℝ) ^ thetaEntropyBound C θ ∧ HasThetaCover (C \ S) θ := by
  classical
  by_cases hcov : HasThetaCover C θ
  · refine ⟨∅, empty_subset C, ?_, by simpa using hcov⟩
    rw [card_empty, Nat.cast_zero]; exact Real.rpow_nonneg (by norm_num) _
  · obtain hcov' | ⟨ν, hsupp, hsp⟩ := exists_hasThetaCover_or_isThetaSparse C θ
    · exact absurd hcov' hcov
    · exact sparse_removal_step_aux C hθ #(C \ argmaxFinset C ν) ν hsupp hsp le_rfl

end SparseRemoval

end Papers.arxiv_2411_03451
