module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Piotr Godlewski, "Some
   remarks on the Gram-Schmidt walk algorithm and consequences for Komlos conjecture",
   arXiv:2404.03534, https://arxiv.org/abs/2404.03534. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2404_03534.GSWAlgorithm
public import Papers.arxiv_2404_03534.LaplaceInequalities

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Discrepancy Bounds for the Gram-Schmidt Random Walk Algorithm

Formalization of the random variance proxies, nontrivial step rank and running-time bounds,
backward Bellman Laplace transform induction, global phase induction, existential Komlós
discrepancy bounds, and Banaszczyk and Spencer bounds from `arXiv:2404.03534v1` in Lean with
standard axioms.

## Main declarations

- `gswActiveProxy`, `gswProxy`: directional variance proxies ($\tilde{Z}_v, Z_v$), with Bessel
  bounds `gswActiveProxy_le_gswProxy`, `gswProxy_le_norm_sq`, and `gswActiveProxy_le_norm_sq`.
- `gswActiveNontrivialSteps`, `gswNontrivialSteps`: nontrivial phase counts, bounded by column rank
  (`gswNontrivialSteps_le_finrank`, `gswNontrivialSteps_le_min`), running time
  (`gswActiveNontrivialSteps_le_gswRunningTime`), and coordinate proxy sums
  (`sum_gswActiveProxy_single_le`, `sum_gswProxy_single_le`).
- `gswPivotPhaseProxy`, `gswPivotPhaseIncrement`, `sum_gswWeight_exp_pivot_phase_le`,
  `condExp_exp_pivot_phase_le_one`: single-phase conditional Laplace bound over
  `gswPivotHistoryMeasurableSpace`.
- `integral_exp_inner_mulVec_gswOutput_sub_activeProxy_le`,
  `integral_exp_mul_inner_mulVec_gswOutput_sub_activeProxy_le`,
  `integral_exp_inner_mulVec_gswOutput_sub_proxy_le`,
  `integral_exp_mul_inner_mulVec_gswOutput_sub_proxy_le`: global GSW Laplace transform bounds.
- `exists_signVector_mulVec_norm_le_active`, `exists_signVector_mulVec_norm_le`,
  `exists_signVector_sum_norm_le_active`, `exists_signVector_sum_norm_le`,
  `exists_signVector_banaszczyk`, `exists_signVector_spencer_l2`,
  `not_exists_universal_const_spencer_l2_unrestricted`, `isKomlosMatrix_komlosWitnessMatrix`:
  Komlós, Banaszczyk ($2\sqrt{2}$), Spencer, sharpness counterexample, and witness.

## Source correspondence

- Section 1 (`main.tex` ll. 130--145): `exists_signVector_banaszczyk`,
  `exists_signVector_spencer_l2`, `not_exists_universal_const_spencer_l2_unrestricted`.
- Section 2 (`main.tex` ll. 409--450): `gswActiveProxy`, `gswProxy`, `gswActiveNontrivialSteps`,
  `gswNontrivialSteps`, `gswProxy_le_norm_sq`, `gswNontrivialSteps_le_finrank`,
  `sum_gswProxy_single_le`, `gswActiveNontrivialSteps_le_gswRunningTime`,
  `exists_signVector_mulVec_norm_le_active`, `exists_signVector_mulVec_norm_le`,
  `exists_signVector_sum_norm_le_active`, `exists_signVector_sum_norm_le`.
- Section 3 (`main.tex` ll. 224--356): `gswPivotPhaseProxy`, `gswPivotPhaseIncrement`,
  `sum_gswWeight_exp_pivot_phase_le`, `condExp_exp_pivot_phase_le_one`,
  `integral_exp_inner_mulVec_gswOutput_sub_activeProxy_le`,
  `integral_exp_inner_mulVec_gswOutput_sub_proxy_le`.

## Formalization Notes

- In `arXiv:2404.03534v1`, Section 1 (`main.tex` ll. 130--136), the unlabelled $\ell_2$ Spencer
  statement omits $n \le d$; even when $1 \le d$, $1 \le n$, and $0 < 1 + \log(d / n)$, no
  universal constant $C$ satisfies the stated bound
  (`not_exists_universal_const_spencer_l2_unrestricted`); proved for $1 \le n \le d$ in
  `exists_signVector_spencer_l2`.
- The outer `max 1 (...)` floor from Lemma 4 is retained explicitly so the existential discrepancy
  bounds remain unconditional when $\mathbb{E}\hat{T} \le e$.
-/

@[expose] public section

namespace Papers.arxiv_2404_03534

open MeasureTheory Submodule InnerProductSpace
open scoped RealInnerProductSpace BigOperators ENNReal NNReal

variable {d n : ℕ}

/-! ### Section 1: Random Variance Proxies and Bessel Norm Bounds -/

/-- Active-phase directional variance proxy
$\tilde{Z}_v(\omega) = \sum_{p \in \mathcal{P}} (\sum_{s=0}^n |\tilde{\gamma}_{p,s}(v)|)^2$. -/
noncomputable def gswActiveProxy (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ p ∈ gswPivotSet M ω, (∑ s ∈ Finset.range (n + 1), |gswAdaptedCoeff M ω p s v|) ^ 2

/-- Explicit definitional formula for `gswActiveProxy`. -/
theorem gswActiveProxy_def (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (v : EuclideanSpace ℝ (Fin d)) : gswActiveProxy M ω v =
      ∑ p ∈ gswPivotSet M ω, (∑ s ∈ Finset.range (n + 1), |gswAdaptedCoeff M ω p s v|) ^ 2 := rfl

/-- Nonnegativity of `gswActiveProxy`. -/
theorem gswActiveProxy_nonneg (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ gswActiveProxy M ω v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Quadratic homogeneity of `gswActiveProxy` under scalar multiplication of $v$. -/
theorem gswActiveProxy_smul (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : gswActiveProxy M ω (c • v) = c ^ 2 * gswActiveProxy M ω v := by
  rw [gswActiveProxy_def, gswActiveProxy_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcoeff : ∀ s, |gswAdaptedCoeff M ω p s (c • v)| = |c| * |gswAdaptedCoeff M ω p s v| := by
    intro s; rw [gswAdaptedCoeff_def, gswAdaptedCoeff_def, ← abs_mul, Finset.mul_sum]
    exact congr_arg abs (Finset.sum_congr rfl fun r _ ↦ by rw [real_inner_smul_right]; ring)
  simp_rw [hcoeff, ← Finset.mul_sum, mul_pow, sq_abs]

/-- Full-phase directional variance proxy
$Z_v(\omega) = \sum_{p \in \mathcal{P}} (\sum_{s=0}^n |\sum_{r \in Q^p_s} \alpha_r \beta_r|)^2$. -/
noncomputable def gswProxy (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ p ∈ gswPivotSet M ω, (∑ s ∈ Finset.range (n + 1),
    |∑ r ∈ gswPhaseCoords M ω p s,
      ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ * ⟪gswOrthoBasis M ω r, v⟫_ℝ|) ^ 2

/-- Explicit definitional formula for `gswProxy`. -/
theorem gswProxy_def (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (v : EuclideanSpace ℝ (Fin d)) : gswProxy M ω v = ∑ p ∈ gswPivotSet M ω,
      (∑ s ∈ Finset.range (n + 1), |∑ r ∈ gswPhaseCoords M ω p s,
        ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ * ⟪gswOrthoBasis M ω r, v⟫_ℝ|) ^ 2 := rfl

/-- Nonnegativity of `gswProxy`. -/
theorem gswProxy_nonneg (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ gswProxy M ω v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Quadratic homogeneity of `gswProxy` under scalar multiplication of $v$. -/
theorem gswProxy_smul (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : gswProxy M ω (c • v) = c ^ 2 * gswProxy M ω v := by
  rw [gswProxy_def, gswProxy_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hterm : ∀ s, |∑ r ∈ gswPhaseCoords M ω p s,
        ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ * ⟪gswOrthoBasis M ω r, c • v⟫_ℝ| =
      |c| * |∑ r ∈ gswPhaseCoords M ω p s,
        ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ * ⟪gswOrthoBasis M ω r, v⟫_ℝ| := fun s ↦ by
    rw [← abs_mul, Finset.mul_sum]
    exact congr_arg abs (Finset.sum_congr rfl fun r _ ↦ by rw [real_inner_smul_right]; ring)
  simp_rw [hterm, ← Finset.mul_sum, mul_pow, sq_abs]

private lemma mem_gswPivotSteps_of_pred_mem_and_active (M : Matrix (Fin d) (Fin n) ℝ)
    (ω : GSWOutcome n) {p : Fin n} {s : ℕ} (_ : 0 < s)
    (hpred : s - 1 ∈ gswPivotSteps M ω p) (hact : p ∈ activeSet (gswState M ω s)) :
    s ∈ gswPivotSteps M ω p := by
  have hp : p ∈ gswPivotSet M ω := mem_gswPivotSet_iff.mpr ⟨s - 1, hpred⟩
  have hlo : gswPivotStart M ω p ≤ s := (gswPivotStart_le_of_mem hpred).trans (by omega)
  exact by_contra fun hnot ↦ notMem_activeSet_of_ge_gswPivotStart_notMem hp hlo hnot hact

/-- Pointwise dominance `gswActiveProxy M ω v ≤ gswProxy M ω v`. -/
theorem gswActiveProxy_le_gswProxy (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (v : EuclideanSpace ℝ (Fin d)) : gswActiveProxy M ω v ≤ gswProxy M ω v := by
  rw [gswActiveProxy_def, gswProxy_def]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hterm : ∀ s ∈ Finset.range (n + 1), |gswAdaptedCoeff M ω p s v| ≤
      |∑ r ∈ gswPhaseCoords M ω p s,
        ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ * ⟪gswOrthoBasis M ω r, v⟫_ℝ| := fun s _ ↦ by
    by_cases hc1 : p ∈ gswPivotSet M ω ∧ s = gswPivotStart M ω p
    · rw [gswAdaptedCoeff_def,
        gswActivePhaseCoords_eq_gswPhaseCoords_of_le M ω (hc1.2 ▸ gswPivotStart_mem hc1.1) le_rfl]
    · by_cases hc2 : 0 < s ∧ s - 1 ∈ gswPivotSteps M ω p ∧ p ∈ activeSet (gswState M ω s)
      · rw [gswAdaptedCoeff_def, gswActivePhaseCoords_eq_gswPhaseCoords_of_le M ω
          (mem_gswPivotSteps_of_pred_mem_and_active M ω hc2.1 hc2.2.1 hc2.2.2) le_rfl]
      · rw [gswAdaptedCoeff_eq_zero_otherwise M ω v hc1 hc2, abs_zero]; exact abs_nonneg _
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.sum_le_sum hterm) 2

private lemma sum_sq_inner_gswOrthoBasis_le (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (S : Finset (Fin n)) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ r ∈ S, ⟪gswOrthoBasis M ω r, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 := by
  classical
  let T : Finset {r : Fin n | gswOrthoBasis M ω r ≠ 0} := Finset.univ.filter fun x ↦ x.1 ∈ S
  have hsum_eq : ∑ r ∈ S, ⟪gswOrthoBasis M ω r, u⟫_ℝ ^ 2 =
      ∑ x ∈ T, ‖⟪gswOrthoBasis M ω x.1, u⟫_ℝ‖ ^ 2 := by
    rw [← Finset.sum_subset (s₁ := S.filter fun r ↦ gswOrthoBasis M ω r ≠ 0)
      (Finset.filter_subset _ S)]
    · exact Finset.sum_bij (fun r hr ↦ ⟨r, (Finset.mem_filter.mp hr).2⟩)
        (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).1⟩)
        (fun _ _ _ _ h ↦ Subtype.mk.inj h)
        (fun x hx ↦ ⟨x.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩, rfl⟩)
        (fun _ _ ↦ by simp [Real.norm_eq_abs])
    · intro r hr hnot
      simp [show gswOrthoBasis M ω r = 0 from
        by_contra fun hne ↦ hnot (Finset.mem_filter.mpr ⟨hr, hne⟩)]
  exact hsum_eq ▸ (orthonormal_gswOrthoBasis_ne_zero M ω).sum_inner_products_le u

/-- Bessel upper bound $Z_v(\omega) \le \|v\|_2^2$ on `gswProxy` for any Komlós matrix $M$. -/
theorem gswProxy_le_norm_sq {M : Matrix (Fin d) (Fin n) ℝ} (hM : IsKomlosMatrix M)
    (ω : GSWOutcome n) (v : EuclideanSpace ℝ (Fin d)) : gswProxy M ω v ≤ ‖v‖ ^ 2 := by
  rw [gswProxy_def]
  let U : Fin n → Finset (Fin n) := fun p ↦ (Finset.range (n + 1)).biUnion (gswPhaseCoords M ω p)
  have hdisj_s : ∀ p : Fin n,
      (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint (gswPhaseCoords M ω p) :=
    fun p s₁ _ s₂ _ hne ↦ pairwiseDisjoint_gswPhaseCoords M ω
      (Set.mem_univ (p, s₁)) (Set.mem_univ (p, s₂)) (fun h ↦ hne (Prod.mk.inj h).2)
  have hp_le : ∀ p ∈ gswPivotSet M ω,
      (∑ s ∈ Finset.range (n + 1), |∑ r ∈ gswPhaseCoords M ω p s,
          ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ * ⟪gswOrthoBasis M ω r, v⟫_ℝ|) ^ 2 ≤
      ∑ r ∈ U p, ⟪gswOrthoBasis M ω r, v⟫_ℝ ^ 2 := fun p _ ↦ by
    have htri : ∑ s ∈ Finset.range (n + 1), |∑ r ∈ gswPhaseCoords M ω p s,
          ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ * ⟪gswOrthoBasis M ω r, v⟫_ℝ| ≤
        ∑ r ∈ U p, |⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ| * |⟪gswOrthoBasis M ω r, v⟫_ℝ| := by
      rw [Finset.sum_biUnion (hdisj_s p)]
      exact Finset.sum_le_sum fun s _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun r _ ↦ by rw [abs_mul])
    have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) htri 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (U p)
      (fun r ↦ |⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ|) (fun r ↦ |⟪gswOrthoBasis M ω r, v⟫_ℝ|)
    simp_rw [sq_abs] at hcs
    have hcol : ∑ r ∈ U p, ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ ^ 2 ≤ 1 :=
      (sum_sq_inner_gswOrthoBasis_le M ω (U p) (matrixCol M p)).trans
        (by nlinarith [isKomlosMatrix_iff.mp hM p, norm_nonneg (matrixCol M p)])
    exact hsq.trans (hcs.trans (by
      simpa using mul_le_mul_of_nonneg_right hcol (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  have hdisj_p : (↑(gswPivotSet M ω) : Set (Fin n)).PairwiseDisjoint U := fun p₁ _ p₂ _ hne ↦ by
    simp only [Function.onFun, U, Finset.disjoint_biUnion_left, Finset.disjoint_biUnion_right]
    exact fun s₁ _ s₂ _ ↦ pairwiseDisjoint_gswPhaseCoords M ω
      (Set.mem_univ (p₁, s₂)) (Set.mem_univ (p₂, s₁)) (fun h ↦ hne (Prod.mk.inj h).1)
  exact (Finset.sum_le_sum hp_le).trans
    ((Finset.sum_biUnion hdisj_p).symm.le.trans (sum_sq_inner_gswOrthoBasis_le M ω _ v))

/-- Bessel upper bound $\tilde{Z}_v(\omega) \le \|v\|_2^2$ on `gswActiveProxy` for Komlós $M$. -/
theorem gswActiveProxy_le_norm_sq {M : Matrix (Fin d) (Fin n) ℝ} (hM : IsKomlosMatrix M)
    (ω : GSWOutcome n) (v : EuclideanSpace ℝ (Fin d)) : gswActiveProxy M ω v ≤ ‖v‖ ^ 2 :=
  (gswActiveProxy_le_gswProxy M ω v).trans (gswProxy_le_norm_sq hM ω v)

/-! ### Section 2: Nontrivial Step Counts, Rank Bound, and Coordinate Sums -/

/-- Number of active phase slices $\tilde{Q}^p_s$ containing a nonzero Gram-Schmidt vector. -/
noncomputable def gswActiveNontrivialSteps (M : Matrix (Fin d) (Fin n) ℝ)
    (ω : GSWOutcome n) : ℕ := by
  classical
  exact ((gswPivotSet M ω ×ˢ Finset.range (n + 1)).filter fun ps ↦
    ∃ r ∈ gswActivePhaseCoords M ω ps.1 ps.2, gswOrthoBasis M ω r ≠ 0).card

/-- Explicit definitional formula for `gswActiveNontrivialSteps`. -/
theorem gswActiveNontrivialSteps_def (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    [DecidablePred fun ps : Fin n × ℕ ↦
      ∃ r ∈ gswActivePhaseCoords M ω ps.1 ps.2, gswOrthoBasis M ω r ≠ 0] :
    gswActiveNontrivialSteps M ω = ((gswPivotSet M ω ×ˢ Finset.range (n + 1)).filter fun ps ↦
      ∃ r ∈ gswActivePhaseCoords M ω ps.1 ps.2, gswOrthoBasis M ω r ≠ 0).card := by
  dsimp [gswActiveNontrivialSteps]; congr!

/-- Number of phase slices $Q^p_s$ containing at least one nonzero Gram-Schmidt basis vector. -/
noncomputable def gswNontrivialSteps (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) : ℕ := by
  classical
  exact ((gswPivotSet M ω ×ˢ Finset.range (n + 1)).filter fun ps ↦
    ∃ r ∈ gswPhaseCoords M ω ps.1 ps.2, gswOrthoBasis M ω r ≠ 0).card

/-- Explicit definitional formula for `gswNontrivialSteps`. -/
theorem gswNontrivialSteps_def (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    [DecidablePred fun ps : Fin n × ℕ ↦
      ∃ r ∈ gswPhaseCoords M ω ps.1 ps.2, gswOrthoBasis M ω r ≠ 0] :
    gswNontrivialSteps M ω = ((gswPivotSet M ω ×ˢ Finset.range (n + 1)).filter fun ps ↦
      ∃ r ∈ gswPhaseCoords M ω ps.1 ps.2, gswOrthoBasis M ω r ≠ 0).card := by
  dsimp [gswNontrivialSteps]; congr!

/-- Monotonicity `gswActiveNontrivialSteps M ω ≤ gswNontrivialSteps M ω`. -/
theorem gswActiveNontrivialSteps_le_gswNontrivialSteps (M : Matrix (Fin d) (Fin n) ℝ)
    (ω : GSWOutcome n) : gswActiveNontrivialSteps M ω ≤ gswNontrivialSteps M ω := by
  classical
  refine Finset.card_le_card fun ps hps ↦ ?_
  rcases Finset.mem_filter.mp hps with ⟨hmem, r, hr, hne⟩
  exact Finset.mem_filter.mpr ⟨hmem, r, gswActivePhaseCoords_subset_gswPhaseCoords M ω _ _ hr, hne⟩

/-- The number of nontrivial phase slices is bounded by $\mathrm{dim}\,\mathrm{colSpan}(M)$. -/
theorem gswNontrivialSteps_le_finrank (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) :
    gswNontrivialSteps M ω ≤ Module.finrank ℝ (colSpan M Finset.univ) := by
  classical
  set F := (gswPivotSet M ω ×ˢ Finset.range (n + 1)).filter fun ps ↦
    ∃ r ∈ gswPhaseCoords M ω ps.1 ps.2, gswOrthoBasis M ω r ≠ 0
  change F.card ≤ Module.finrank ℝ (colSpan M Finset.univ)
  let rOf : F → Fin n := fun ps ↦ (Finset.mem_filter.mp ps.2).2.choose
  have hr_mem : ∀ ps : F, rOf ps ∈ gswPhaseCoords M ω ps.1.1 ps.1.2 :=
    fun ps ↦ (Finset.mem_filter.mp ps.2).2.choose_spec.1
  let idxOf : F → {r : Fin n | gswOrthoBasis M ω r ≠ 0} :=
    fun ps ↦ ⟨rOf ps, (Finset.mem_filter.mp ps.2).2.choose_spec.2⟩
  have hinj : Function.Injective idxOf := fun ps₁ ps₂ heq ↦ by
    have hr_eq : rOf ps₁ = rOf ps₂ := Subtype.mk.inj heq
    by_contra hne
    exact Finset.disjoint_left.mp (pairwiseDisjoint_gswPhaseCoords M ω
      (Set.mem_univ ps₁.1) (Set.mem_univ ps₂.1) fun h ↦ hne (Subtype.ext h))
      (hr_mem ps₁) (hr_eq ▸ hr_mem ps₂)
  let f : F → colSpan M Finset.univ :=
    fun ps ↦ ⟨gswOrthoBasis M ω (rOf ps), gswOrthoBasis_mem_colSpan_univ M ω (rOf ps)⟩
  have hli : LinearIndependent ℝ f := LinearIndependent.of_comp (colSpan M Finset.univ).subtype
    ((orthonormal_gswOrthoBasis_ne_zero M ω).linearIndependent.comp idxOf hinj)
  simpa [Fintype.card_coe] using hli.fintype_card_le_finrank

/-- The number of nontrivial phase slices never exceeds $\min(d, n)$. -/
theorem gswNontrivialSteps_le_min (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) :
    gswNontrivialSteps M ω ≤ min d n := by
  refine (gswNontrivialSteps_le_finrank M ω).trans (le_min
    ((Submodule.finrank_le (colSpan M Finset.univ)).trans (by simp)) ?_)
  let T : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp (Matrix.mulVecLin M)
  have hle_range : colSpan M Finset.univ ≤ LinearMap.range T := fun y hy ↦ by
    obtain ⟨w, _, hw⟩ := exists_supported_mulVec_eq_of_mem_colSpan M Finset.univ hy; exact ⟨w, hw⟩
  exact (Submodule.finrank_mono hle_range).trans ((LinearMap.finrank_range_le T).trans (by simp))

private lemma norm_sq_sum_gswOrthoBasis_le (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (Q : Finset (Fin n)) (p : Fin n) :
    ‖∑ r ∈ Q, ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ • gswOrthoBasis M ω r‖ ^ 2 ≤
      ∑ r ∈ Q, ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ ^ 2 := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | insert r₀ Q hr₀ ih =>
    rw [Finset.sum_insert hr₀, Finset.sum_insert hr₀]
    have horth : ⟪⟪gswOrthoBasis M ω r₀, matrixCol M p⟫_ℝ • gswOrthoBasis M ω r₀,
        ∑ r ∈ Q, ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ • gswOrthoBasis M ω r⟫_ℝ = 0 := by
      rw [inner_sum]; refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right,
        gswOrthoBasis_orthogonal M ω (fun h : r₀ = r ↦ hr₀ (h ▸ hr))]; ring
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_real horth, ← sq, ← sq, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    have hnorm : ‖gswOrthoBasis M ω r₀‖ ^ 2 ≤ 1 := by
      nlinarith [norm_gswOrthoBasis_le_one M ω r₀, norm_nonneg (gswOrthoBasis M ω r₀)]
    nlinarith [sq_nonneg ⟪gswOrthoBasis M ω r₀, matrixCol M p⟫_ℝ]

private lemma sum_coord_proxy_slice_le {M : Matrix (Fin d) (Fin n) ℝ} (hM : IsKomlosMatrix M)
    (ω : GSWOutcome n) (Q : Fin n → ℕ → Finset (Fin n))
    (hdisj : (Set.univ : Set (Fin n × ℕ)).PairwiseDisjoint (fun ps ↦ Q ps.1 ps.2)) :
    let cardNontrivial : ℕ := by
      classical
      exact ((gswPivotSet M ω ×ˢ Finset.range (n + 1)).filter fun ps ↦
        ∃ r ∈ Q ps.1 ps.2, gswOrthoBasis M ω r ≠ 0).card
    ∑ i : Fin d, ∑ p ∈ gswPivotSet M ω, (∑ s ∈ Finset.range (n + 1),
        |∑ r ∈ Q p s, ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ *
            ⟪gswOrthoBasis M ω r, EuclideanSpace.single i 1⟫_ℝ|) ^ 2 ≤ (cardNontrivial : ℝ) := by
  classical
  intro cardNontrivial; rw [Finset.sum_comm]
  let S : Fin n → Finset ℕ := fun p ↦
    (Finset.range (n + 1)).filter fun s ↦ ∃ r ∈ Q p s, gswOrthoBasis M ω r ≠ 0
  have hcard_eq : (cardNontrivial : ℝ) = ∑ p ∈ gswPivotSet M ω, ((S p).card : ℝ) := by
    have hnat : cardNontrivial = ∑ p ∈ gswPivotSet M ω, (S p).card := by
      dsimp [cardNontrivial]; rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [S]
    exact_mod_cast hnat
  rw [hcard_eq]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  let u : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ ∑ r ∈ Q p s, ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ • gswOrthoBasis M ω r
  have hinner_u : ∀ (s : ℕ) (i : Fin d), ∑ r ∈ Q p s, ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ *
      ⟪gswOrthoBasis M ω r, EuclideanSpace.single i 1⟫_ℝ = (u s).ofLp i := fun s i ↦ by
    have h1 : ∑ r ∈ Q p s, ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ *
          ⟪gswOrthoBasis M ω r, EuclideanSpace.single i 1⟫_ℝ =
        ⟪u s, EuclideanSpace.single i 1⟫_ℝ := by
      rw [sum_inner]; exact Finset.sum_congr rfl fun _ _ ↦ (real_inner_smul_left _ _ _).symm
    rw [h1, EuclideanSpace.inner_single_right]; simp
  have htrim : ∀ i : Fin d,
      ∑ s ∈ Finset.range (n + 1), |(u s).ofLp i| = ∑ s ∈ S p, |(u s).ofLp i| := fun i ↦ by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun s hs hnot ↦ ?_).symm
    have hall : ∀ r ∈ Q p s, gswOrthoBasis M ω r = 0 := fun r hr ↦
      by_contra fun hne ↦ hnot (Finset.mem_filter.mpr ⟨hs, r, hr, hne⟩)
    simp [show u s = 0 from Finset.sum_eq_zero fun r hr ↦ by simp [hall r hr]]
  have hcs_i : ∀ i : Fin d,
      (∑ s ∈ S p, |(u s).ofLp i|) ^ 2 ≤ ((S p).card : ℝ) * ∑ s ∈ S p, ((u s).ofLp i) ^ 2 :=
    fun i ↦ by
      simpa [sq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq (S p) (fun _ ↦ (1 : ℝ)) (fun s ↦ |(u s).ofLp i|)
  have hsum_norm : ∑ s ∈ S p, ∑ i : Fin d, ((u s).ofLp i) ^ 2 ≤ 1 := by
    have hnorm_eq : ∀ s, ∑ i : Fin d, ((u s).ofLp i) ^ 2 = ‖u s‖ ^ 2 := fun s ↦ by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs]
    simp_rw [hnorm_eq]
    have hdisj_s : (↑(S p) : Set ℕ).PairwiseDisjoint (Q p) := fun s₁ _ s₂ _ hne ↦
      hdisj (Set.mem_univ (p, s₁)) (Set.mem_univ (p, s₂)) (fun h ↦ hne (Prod.mk.inj h).2)
    exact (Finset.sum_le_sum fun s _ ↦ norm_sq_sum_gswOrthoBasis_le M ω (Q p s) p).trans
      ((Finset.sum_biUnion hdisj_s).symm.le.trans
        ((sum_sq_inner_gswOrthoBasis_le M ω _ (matrixCol M p)).trans
          (by nlinarith [isKomlosMatrix_iff.mp hM p, norm_nonneg (matrixCol M p)])))
  have heq_i : ∑ i : Fin d, (∑ s ∈ Finset.range (n + 1),
        |∑ r ∈ Q p s, ⟪gswOrthoBasis M ω r, matrixCol M p⟫_ℝ *
            ⟪gswOrthoBasis M ω r, EuclideanSpace.single i 1⟫_ℝ|) ^ 2 =
      ∑ i : Fin d, (∑ s ∈ S p, |(u s).ofLp i|) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by simp_rw [hinner_u, htrim i]
  rw [heq_i]; refine (Finset.sum_le_sum fun i _ ↦ hcs_i i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  exact (mul_le_mul_of_nonneg_left hsum_norm (Nat.cast_nonneg _)).trans_eq (mul_one _)

/-- Coordinate variance proxy sum bound
$\sum_{i=1}^d \tilde{Z}_{e_i}(\omega) \le \hat{T}_{\mathrm{act}}(\omega)$. -/
theorem sum_gswActiveProxy_single_le {M : Matrix (Fin d) (Fin n) ℝ} (hM : IsKomlosMatrix M)
    (ω : GSWOutcome n) :
    ∑ i : Fin d, gswActiveProxy M ω (EuclideanSpace.single i 1) ≤
      (gswActiveNontrivialSteps M ω : ℝ) := by
  simpa [gswActiveProxy_def, gswAdaptedCoeff_def, gswActiveNontrivialSteps] using
    sum_coord_proxy_slice_le hM ω (gswActivePhaseCoords M ω)
      (pairwiseDisjoint_gswActivePhaseCoords M ω)

/-- Coordinate variance proxy sum bound $\sum_{i=1}^d Z_{e_i}(\omega) \le \hat{T}(\omega)$. -/
theorem sum_gswProxy_single_le {M : Matrix (Fin d) (Fin n) ℝ} (hM : IsKomlosMatrix M)
    (ω : GSWOutcome n) :
    ∑ i : Fin d, gswProxy M ω (EuclideanSpace.single i 1) ≤ (gswNontrivialSteps M ω : ℝ) := by
  simpa [gswProxy_def, gswNontrivialSteps] using
    sum_coord_proxy_slice_le hM ω (gswPhaseCoords M ω) (pairwiseDisjoint_gswPhaseCoords M ω)

private lemma gswPivot_eq_max' (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) (t : ℕ)
    (hA : (activeSet (gswState M ω t)).Nonempty) :
    gswPivot M ω t hA = (activeSet (gswState M ω t)).max' hA := gswPivot_def M ω t hA
private lemma gswActivePhaseCoords_eq_ite (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (p : Fin n) (s : ℕ) : gswActivePhaseCoords M ω p s =
      if (p ∈ gswPivotSet M ω ∧ s = gswPivotStart M ω p) ∨ p ∈ activeSet (gswState M ω s) then
        gswPhaseCoords M ω p s else ∅ := gswActivePhaseCoords_def M ω p s
private lemma gswPhaseCoords_nonempty_cases (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    {p : Fin n} {s : ℕ} (hne : (gswPhaseCoords M ω p s).Nonempty) :
    (p ∈ gswPivotSet M ω ∧ s = gswPivotStart M ω p) ∨
      (0 < s ∧ s - 1 ∈ gswPivotSteps M ω p) := by
  obtain ⟨r, hr⟩ := hne
  let j : Fin n := gswPerm M ω r
  have hr_eq : (gswPerm M ω).symm j = r := (gswPerm M ω).symm_apply_apply r
  by_cases hj_piv : j ∈ gswPivotSet M ω
  · have hr_j : r ∈ gswPhaseCoords M ω j (gswPivotStart M ω j) := by
      rw [gswPhaseCoords_pivotStart M ω hj_piv, Finset.mem_singleton, hr_eq]
    have heq : (p, s) = (j, gswPivotStart M ω j) := by_contra fun hne_ps ↦
      Finset.disjoint_left.mp (pairwiseDisjoint_gswPhaseCoords M ω
        (Set.mem_univ (p, s)) (Set.mem_univ (j, gswPivotStart M ω j)) hne_ps) hr hr_j
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact Or.inl ⟨hj_piv, rfl⟩
  · have hn_pos : 0 < n := j.2.bot_lt
    let Sj : Finset ℕ := (Finset.range n).filter fun t ↦ j ∈ activeSet (gswState M ω t)
    have h0_mem : 0 ∈ Sj := by simp [Sj, hn_pos]
    let t : ℕ := Sj.max' ⟨0, h0_mem⟩
    have ht_Sj : t ∈ Sj := Finset.max'_mem Sj ⟨0, h0_mem⟩
    have ht_lt : t < n := Finset.mem_range.mp (Finset.mem_filter.mp ht_Sj).1
    have hj_in : j ∈ activeSet (gswState M ω t) := (Finset.mem_filter.mp ht_Sj).2
    have hj_out : j ∉ activeSet (gswState M ω (t + 1)) := fun hj_next ↦ by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt ht_lt) with ht1_lt | ht1_eq
      · have := Finset.le_max' Sj (t + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht1_lt, hj_next⟩)
        omega
      · change t + 1 = n at ht1_eq
        rw [ht1_eq, activeSet_gswState_eq_empty] at hj_next
        exact Finset.notMem_empty j hj_next
    have hAt : (activeSet (gswState M ω t)).Nonempty := ⟨j, hj_in⟩
    let q : Fin n := gswPivot M ω t hAt
    have ht_q : t ∈ gswPivotSteps M ω q := mem_gswPivotSteps_iff.mpr ⟨ht_lt, hAt, rfl⟩
    have hq_piv : q ∈ gswPivotSet M ω := mem_gswPivotSet_iff.mpr ⟨t, ht_q⟩
    have hjq : j ≠ q := fun h ↦ hj_piv (h ▸ hq_piv)
    have hr_q : r ∈ gswPhaseCoords M ω q (t + 1) := by
      rw [gswPhaseCoords_succ M ω ht_q, Finset.mem_image]
      exact ⟨j, Finset.mem_erase.mpr ⟨hjq, Finset.mem_sdiff.mpr ⟨hj_in, hj_out⟩⟩, hr_eq⟩
    have heq : (p, s) = (q, t + 1) := by_contra fun hne_ps ↦
      Finset.disjoint_left.mp (pairwiseDisjoint_gswPhaseCoords M ω
        (Set.mem_univ (p, s)) (Set.mem_univ (q, t + 1)) hne_ps) hr hr_q
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact Or.inr ⟨Nat.succ_pos t, by simpa using ht_q⟩

/-- The number of active nontrivial phase slices is at most the GSW running time $T(\omega)$. -/
theorem gswActiveNontrivialSteps_le_gswRunningTime (M : Matrix (Fin d) (Fin n) ℝ)
    (ω : GSWOutcome n) :
    gswActiveNontrivialSteps M ω ≤ gswRunningTime M ω := by
  classical
  set F := (gswPivotSet M ω ×ˢ Finset.range (n + 1)).filter fun ps ↦
    ∃ r ∈ gswActivePhaseCoords M ω ps.1 ps.2, gswOrthoBasis M ω r ≠ 0
  change F.card ≤ gswRunningTime M ω
  have hmem_piv : ∀ ps ∈ F, ps.2 ∈ gswPivotSteps M ω ps.1 := by
    intro ⟨p, s⟩ hps; rcases Finset.mem_filter.mp hps with ⟨_, r, hr, _⟩
    rw [gswActivePhaseCoords_eq_ite M ω p s] at hr
    split_ifs at hr with hcond
    · rcases gswPhaseCoords_nonempty_cases M ω ⟨r, hr⟩ with ⟨hp, rfl⟩ | ⟨hs_pos, hpred⟩
      · exact gswPivotStart_mem hp
      · rcases hcond with ⟨hp, rfl⟩ | hp_act
        · exact gswPivotStart_mem hp
        · exact mem_gswPivotSteps_of_pred_mem_and_active M ω hs_pos hpred hp_act
    · exact (Finset.notMem_empty r hr).elim
  have hlt_run : ∀ ps ∈ F, ps.2 ∈ Finset.range (gswRunningTime M ω) := fun ps hps ↦ by
    rcases (mem_gswPivotSteps_iff.mp (hmem_piv ps hps)).2 with ⟨hA, _⟩
    exact Finset.mem_range.mpr ((activeSet_gswState_nonempty_iff_lt_gswRunningTime M ω ps.2).mp hA)
  have hinj : Set.InjOn Prod.snd (F : Set (Fin n × ℕ)) := by
    intro ⟨p₁, s₁⟩ h1 ⟨p₂, s₂⟩ h2 hs_eq; dsimp at hs_eq; subst hs_eq
    rcases (mem_gswPivotSteps_iff.mp (hmem_piv (p₁, s₁) h1)).2 with ⟨_, hp1⟩
    rcases (mem_gswPivotSteps_iff.mp (hmem_piv (p₂, s₁) h2)).2 with ⟨_, hp2⟩
    exact Prod.ext (hp1.symm.trans hp2) rfl
  simpa using Finset.card_le_card_of_injOn Prod.snd hlt_run hinj

/-! ### Section 3: Backward Bellman Induction for Pivot Phase Laplace Transform -/

/-- Phase variance proxy
$F_p(\omega, v) = \frac{1}{2} (\sum_{s=0}^n |\tilde{\gamma}_{p,s}(v)|)^2$ for pivot $p$. -/
noncomputable def gswPivotPhaseProxy (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (p : Fin n) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2) * (∑ s ∈ Finset.range (n + 1), |gswAdaptedCoeff M ω p s v|) ^ 2

/-- Explicit definitional formula for `gswPivotPhaseProxy`. -/
theorem gswPivotPhaseProxy_def (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (p : Fin n) (v : EuclideanSpace ℝ (Fin d)) :
    gswPivotPhaseProxy M ω p v =
      (1 / 2) * (∑ s ∈ Finset.range (n + 1), |gswAdaptedCoeff M ω p s v|) ^ 2 := rfl

/-- Nonnegativity of `gswPivotPhaseProxy`. -/
theorem gswPivotPhaseProxy_nonneg (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (p : Fin n) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gswPivotPhaseProxy M ω p v :=
  mul_nonneg (by norm_num) (sq_nonneg _)

/-- Summing `gswPivotPhaseProxy` over $p \in \mathcal{P}$ yields
$\frac{1}{2} \tilde{Z}_v(\omega)$. -/
theorem sum_gswPivotPhaseProxy_eq_half_gswActiveProxy (M : Matrix (Fin d) (Fin n) ℝ)
    (ω : GSWOutcome n) (v : EuclideanSpace ℝ (Fin d)) :
    ∑ p ∈ gswPivotSet M ω, gswPivotPhaseProxy M ω p v = (1 / 2) * gswActiveProxy M ω v := by
  rw [gswActiveProxy_def, Finset.mul_sum]; rfl

/-- Directional discrepancy increment $\sum_{t \in I_p} \delta_t \langle M u_t, v \rangle$
accumulated while coordinate $p$ serves as pivot. -/
noncomputable def gswPivotPhaseIncrement (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (p : Fin n) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ t ∈ gswPivotSteps M ω p,
    gswStepSize M ω t * ⟪WithLp.toLp 2 (M.mulVec (gswStepDir M ω t)), v⟫_ℝ

/-- Explicit definitional formula for `gswPivotPhaseIncrement`. -/
theorem gswPivotPhaseIncrement_def (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    (p : Fin n) (v : EuclideanSpace ℝ (Fin d)) :
    gswPivotPhaseIncrement M ω p v =
      ∑ t ∈ gswPivotSteps M ω p,
        gswStepSize M ω t * ⟪WithLp.toLp 2 (M.mulVec (gswStepDir M ω t)), v⟫_ℝ := rfl

/-- Summing `gswPivotPhaseIncrement` over $p \in \mathcal{P}$ recovers $\langle M X, v \rangle$. -/
theorem sum_gswPivotPhaseIncrement_eq_inner_mulVec_gswOutput (M : Matrix (Fin d) (Fin n) ℝ)
    (ω : GSWOutcome n) (v : EuclideanSpace ℝ (Fin d)) :
    ∑ p ∈ gswPivotSet M ω, gswPivotPhaseIncrement M ω p v =
      ⟪WithLp.toLp 2 (M.mulVec (gswOutput M ω)), v⟫_ℝ := by
  rw [toLp_mulVec_gswOutput_eq_sum_pivots, sum_inner]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [gswPivotPhaseIncrement_def, sum_inner]
  exact Finset.sum_congr rfl fun _ _ ↦ (real_inner_smul_left _ _ _).symm

private lemma mem_gswPivotSteps_of_prefixProj_eq (M : Matrix (Fin d) (Fin n) ℝ)
    {k u : ℕ} (hu : u ≤ k) {p : Fin n} {ω₁ ω₂ : GSWOutcome n}
    (h : prefixProj k ω₁ = prefixProj k ω₂) (h1 : u ∈ gswPivotSteps M ω₁ p) :
    u ∈ gswPivotSteps M ω₂ p := by
  have hst := gswState_eq_of_prefixProj_eq_of_le M hu h
  rcases mem_gswPivotSteps_iff.mp h1 with ⟨hu_lt, hA1, hp1⟩
  have hA2 : (activeSet (gswState M ω₂ u)).Nonempty := hst ▸ hA1
  refine mem_gswPivotSteps_iff.mpr ⟨hu_lt, hA2, ?_⟩
  rw [gswPivot_eq_max' M ω₂ u hA2, ← hp1, gswPivot_eq_max' M ω₁ u hA1]
  congr 1; exact congr_arg activeSet hst.symm
private lemma mem_gswPivotSteps_iff_of_prefixProj_eq (M : Matrix (Fin d) (Fin n) ℝ)
    {k u : ℕ} (hu : u ≤ k) {p : Fin n} {ω₁ ω₂ : GSWOutcome n}
    (h : prefixProj k ω₁ = prefixProj k ω₂) :
    u ∈ gswPivotSteps M ω₁ p ↔ u ∈ gswPivotSteps M ω₂ p :=
  ⟨mem_gswPivotSteps_of_prefixProj_eq M hu h, mem_gswPivotSteps_of_prefixProj_eq M hu h.symm⟩
private lemma pivotStart_eq_of_prefixProj_eq (M : Matrix (Fin d) (Fin n) ℝ) {k : ℕ}
    {p : Fin n} {ω₁ ω₂ : GSWOutcome n} (h : prefixProj k ω₁ = prefixProj k ω₂)
    (hp₁ : p ∈ gswPivotSet M ω₁) (hstart₁ : gswPivotStart M ω₁ p = k) :
    p ∈ gswPivotSet M ω₂ ∧ gswPivotStart M ω₂ p = k := by
  have hk_mem₂ := mem_gswPivotSteps_of_prefixProj_eq M le_rfl h (hstart₁ ▸ gswPivotStart_mem hp₁)
  have hp₂ : p ∈ gswPivotSet M ω₂ := mem_gswPivotSet_iff.mpr ⟨k, hk_mem₂⟩
  refine ⟨hp₂, le_antisymm (gswPivotStart_le_of_mem hk_mem₂) (by_contra fun hlt ↦ ?_)⟩
  have := gswPivotStart_le_of_mem
    (mem_gswPivotSteps_of_prefixProj_eq M (not_le.mp hlt).le h.symm (gswPivotStart_mem hp₂))
  omega
private lemma sum_gswStepSize_filter_ge (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n)
    {p : Fin n} (hp : p ∈ gswPivotSet M ω) {m : ℕ} (hlo : gswPivotStart M ω p ≤ m)
    (hmn : m ≤ n) :
    ∑ t ∈ (gswPivotSteps M ω p).filter (fun t ↦ m ≤ t), gswStepSize M ω t =
      gswOutput M ω p - gswState M ω m p := by
  have htele : ∀ u, m ≤ u →
      ∑ t ∈ Finset.Ico m u, (gswState M ω (t + 1) p - gswState M ω t p) =
        gswState M ω u p - gswState M ω m p := fun u hmu ↦ by
    induction u, hmu using Nat.le_induction with
    | base => simp
    | succ u hmu ih => rw [Finset.sum_Ico_succ_top hmu, ih]; ring
  rw [gswOutput_def, ← htele n hmn]
  have hsub : (gswPivotSteps M ω p).filter (fun t ↦ m ≤ t) ⊆ Finset.Ico m n := fun t ht ↦
    Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp ht).2,
      (mem_gswPivotSteps_iff.mp (Finset.mem_filter.mp ht).1).1⟩
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun t ht ↦
      (gswState_succ_sub_of_mem_gswPivotSteps M ω (Finset.mem_filter.mp ht).1).symm
  · exact fun t ht hnot ↦ gswState_succ_sub_of_ge_notMem_gswPivotSteps M ω hp
      (hlo.trans (Finset.mem_Ico.mp ht).1)
      (fun h ↦ hnot (Finset.mem_filter.mpr ⟨h, (Finset.mem_Ico.mp ht).1⟩))
private lemma sum_gswWeight_cond_exp_linear (M : Matrix (Fin d) (Fin n) ℝ) {m : ℕ} (hm : m ≤ n)
    (p : Fin n) (π : Fin (min m n) → Bool) {ω₁ : GSWOutcome n} (hω₁ : prefixProj m ω₁ = π)
    (g : GSWOutcome n → ℝ) (A F c : ℝ)
    (hg : ∀ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj m ω = π),
      g ω = A + (gswOutput M ω p - gswState M ω m p) * c - F) :
    ∑ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj m ω = π), gswWeight M ω * Real.exp (g ω) =
      Real.exp (A - F) *
        ((∑ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj m ω = π), gswWeight M ω) *
          tiltedMgf (gswState M ω₁ m p) c) := by
  have hcongr : ∀ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj m ω = π),
      gswWeight M ω * Real.exp (g ω) =
        Real.exp (A - F) *
          (gswWeight M ω * Real.exp ((gswOutput M ω p - gswState M ω m p) * c)) := fun ω hω ↦ by
    rw [hg ω hω, show A + (gswOutput M ω p - gswState M ω m p) * c - F =
      (A - F) + (gswOutput M ω p - gswState M ω m p) * c by ring, Real.exp_add]; ring
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum,
    sum_gswWeight_cond_endpoint_sub M hm p π hω₁ (fun δ ↦ Real.exp (δ * c)), tiltedMgf_def]
  congr 2; ring_nf

/-- Prefix-cylinder conditional Laplace transform bound for a single GSW pivot phase:
given any prefix $\pi$ of length $k \le n$ at which coordinate $p$ enters as pivot ($t_p = k$),
the conditional expectation of $\exp(\sum_{t \in I_p} \delta_t \langle M u_t, v \rangle - F_p)$
over outcomes matching $\pi$ is at most $1$. -/
theorem sum_gswWeight_exp_pivot_phase_le (M : Matrix (Fin d) (Fin n) ℝ) {k : ℕ} (hk : k ≤ n)
    (p : Fin n) (π : Fin (min k n) → Bool) {ω₀ : GSWOutcome n}
    (hω₀ : prefixProj k ω₀ = π) (hp₀ : p ∈ gswPivotSet M ω₀)
    (hstart₀ : gswPivotStart M ω₀ p = k) (v : EuclideanSpace ℝ (Fin d)) :
    ∑ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj k ω = π),
        gswWeight M ω * Real.exp (gswPivotPhaseIncrement M ω p v - gswPivotPhaseProxy M ω p v) ≤
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj k ω = π), gswWeight M ω := by
  classical
  let S_p : GSWOutcome n → ℕ → ℝ := fun ω R ↦
    ∑ t ∈ gswPivotSteps M ω p,
      gswStepSize M ω t * ∑ s ∈ Finset.Icc k (min R t), gswAdaptedCoeff M ω p s v
  let F_p : GSWOutcome n → ℕ → ℝ := fun ω R ↦
    (1 / 2) * (∑ s ∈ Finset.Icc k R, |gswAdaptedCoeff M ω p s v|) ^ 2
  let cyl := Finset.univ.filter (fun ω : GSWOutcome n ↦ prefixProj k ω = π)
  have hp_cyl : ∀ ω ∈ cyl, p ∈ gswPivotSet M ω ∧ gswPivotStart M ω p = k := fun ω hω ↦
    pivotStart_eq_of_prefixProj_eq M (hω₀.trans (Finset.mem_filter.mp hω).2.symm) hp₀ hstart₀
  have hbase : ∑ ω ∈ cyl, gswWeight M ω * Real.exp (S_p ω k - F_p ω k) ≤
      ∑ ω ∈ cyl, gswWeight M ω := by
    let c₀ : ℝ := gswAdaptedCoeff M ω₀ p k v
    have hlin := sum_gswWeight_cond_exp_linear M hk p π hω₀ (fun ω ↦ S_p ω k - F_p ω k)
      0 (c₀ ^ 2 / 2) c₀ fun ω hω ↦ by
        obtain ⟨hp, hstart⟩ := hp_cyl ω hω
        have hc_eq : gswAdaptedCoeff M ω p k v = c₀ :=
          gswAdaptedCoeff_eq_of_prefixProj_eq M le_rfl p v
            ((Finset.mem_filter.mp hω).2.trans hω₀.symm)
        have hS_eq : S_p ω k = (gswOutput M ω p - gswState M ω k p) * c₀ := by
          rw [← sum_gswStepSize_filter_ge M ω hp (by omega) hk,
            Finset.filter_eq_self.mpr fun t ht ↦ hstart ▸ gswPivotStart_le_of_mem ht,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun t ht ↦ by
            simp [Nat.min_eq_left (hstart ▸ gswPivotStart_le_of_mem ht), hc_eq]
        have hF_eq : F_p ω k = c₀ ^ 2 / 2 := by
          dsimp [F_p]; rw [Finset.Icc_self, Finset.sum_singleton, hc_eq, sq_abs]; ring
        rw [hS_eq, hF_eq]; ring
    rw [hlin, zero_sub]
    have hz : gswState M ω₀ k p ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨(gswState_mem_Icc M ω₀ k).1 p, (gswState_mem_Icc M ω₀ k).2 p⟩
    have hw_nonneg : 0 ≤ ∑ ω ∈ cyl, gswWeight M ω :=
      Finset.sum_nonneg fun ω _ ↦ gswWeight_nonneg M ω
    calc
      Real.exp (-(c₀ ^ 2 / 2)) * ((∑ ω ∈ cyl, gswWeight M ω) * tiltedMgf (gswState M ω₀ k p) c₀)
        = (∑ ω ∈ cyl, gswWeight M ω) *
            (Real.exp (-(c₀ ^ 2 / 2)) * tiltedMgf (gswState M ω₀ k p) c₀) := by ring
      _ ≤ (∑ ω ∈ cyl, gswWeight M ω) * (Real.exp (-(c₀ ^ 2 / 2)) * Real.exp (c₀ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (tiltedMgf_le_exp_sq_div_two hz c₀) (Real.exp_pos _).le)
          hw_nonneg
      _ = ∑ ω ∈ cyl, gswWeight M ω := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hstep : ∀ R, k ≤ R → R + 1 ≤ n →
      ∑ ω ∈ cyl, gswWeight M ω * Real.exp (S_p ω (R + 1) - F_p ω (R + 1)) ≤
        ∑ ω ∈ cyl, gswWeight M ω * Real.exp (S_p ω R - F_p ω R) := by
    intro R hkR hRn
    rw [← Finset.sum_fiberwise (s := cyl) (g := prefixProj (R + 1)),
      ← Finset.sum_fiberwise (s := cyl) (g := prefixProj (R + 1))]
    refine Finset.sum_le_sum fun π' _ ↦ ?_
    set fib := cyl.filter (fun ω ↦ prefixProj (R + 1) ω = π')
    by_cases hfib : fib.Nonempty
    · obtain ⟨ω₁, hω₁_mem⟩ := hfib
      have hω₁_cyl : ω₁ ∈ cyl := (Finset.mem_filter.mp hω₁_mem).1
      have hω₁_π' : prefixProj (R + 1) ω₁ = π' := (Finset.mem_filter.mp hω₁_mem).2
      have hfib_eq : fib = Finset.univ.filter (fun ω ↦ prefixProj (R + 1) ω = π') := by
        ext ω; simp only [fib, cyl, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(prefixProj_eq_of_le (by omega : k ≤ R + 1)
          (h.trans hω₁_π'.symm)).trans (Finset.mem_filter.mp hω₁_cyl).2, h⟩⟩
      rw [hfib_eq]
      set cyl' := Finset.univ.filter (fun ω : GSWOutcome n ↦ prefixProj (R + 1) ω = π')
      let A₀ : ℝ := ∑ t ∈ (gswPivotSteps M ω₁ p).filter (fun t ↦ t ≤ R),
        gswStepSize M ω₁ t * ∑ s ∈ Finset.Icc k t, gswAdaptedCoeff M ω₁ p s v
      let a : ℝ := ∑ s ∈ Finset.Icc k R, gswAdaptedCoeff M ω₁ p s v
      let b : ℝ := gswAdaptedCoeff M ω₁ p (R + 1) v
      let F₀ : ℝ := F_p ω₁ R
      let F₁ : ℝ := F_p ω₁ (R + 1)
      have hIcc_succ : Finset.Icc k (R + 1) = insert (R + 1) (Finset.Icc k R) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hdecomp : ∀ ω ∈ cyl', ∀ u, R ≤ u → u ≤ R + 1 →
          S_p ω u = A₀ + (gswOutput M ω p - gswState M ω (R + 1) p) *
              (∑ s ∈ Finset.Icc k u, gswAdaptedCoeff M ω₁ p s v) ∧
            F_p ω u = F_p ω₁ u := by
        intro ω hω u hRu huR1
        have hpref : prefixProj (R + 1) ω = prefixProj (R + 1) ω₁ :=
          (Finset.mem_filter.mp hω).2.trans hω₁_π'.symm
        have hω_cyl : ω ∈ cyl := by rw [← hfib_eq] at hω; exact (Finset.mem_filter.mp hω).1
        obtain ⟨hp, hstart⟩ := hp_cyl ω hω_cyl
        have hfilt_le : (gswPivotSteps M ω p).filter (fun t ↦ t ≤ R) =
            (gswPivotSteps M ω₁ p).filter (fun t ↦ t ≤ R) := by
          ext t; simp only [Finset.mem_filter]
          exact and_congr_left fun _ ↦
            mem_gswPivotSteps_iff_of_prefixProj_eq M (by omega : t ≤ R + 1) hpref
        have hA_eq : ∑ t ∈ (gswPivotSteps M ω p).filter (fun t ↦ t ≤ R),
              gswStepSize M ω t * ∑ s ∈ Finset.Icc k t, gswAdaptedCoeff M ω p s v = A₀ := by
          rw [hfilt_le]; refine Finset.sum_congr rfl fun t ht ↦ ?_
          have htR : t ≤ R := (Finset.mem_filter.mp ht).2
          rw [gswStepSize_eq_of_prefixProj_eq M (by omega : t < R + 1) hpref]; congr 1
          exact Finset.sum_congr rfl fun s hs ↦
            gswAdaptedCoeff_eq_of_prefixProj_eq M ((Finset.mem_Icc.mp hs).2.trans (by omega))
              p v hpref
        have hgt : (gswPivotSteps M ω p).filter (fun t ↦ ¬ t ≤ R) =
            (gswPivotSteps M ω p).filter (fun t ↦ R + 1 ≤ t) := by
          ext t; simp only [Finset.mem_filter]; exact and_congr_right fun _ ↦ by omega
        refine ⟨?_, ?_⟩
        · dsimp [S_p]
          rw [← Finset.sum_filter_add_sum_filter_not (gswPivotSteps M ω p) (fun t ↦ t ≤ R)]
          congr 1
          · rw [← hA_eq]; exact Finset.sum_congr rfl fun t ht ↦ by
              rw [Nat.min_eq_right ((Finset.mem_filter.mp ht).2.trans hRu)]
          · rw [hgt, ← sum_gswStepSize_filter_ge M ω hp (by omega) hRn, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            have hut : u ≤ t := by have := (Finset.mem_filter.mp ht).2; omega
            rw [Nat.min_eq_left hut]; congr 1
            exact Finset.sum_congr rfl fun s hs ↦
              gswAdaptedCoeff_eq_of_prefixProj_eq M ((Finset.mem_Icc.mp hs).2.trans huR1) p v hpref
        · dsimp [F_p]; congr 2; exact Finset.sum_congr rfl fun s hs ↦ by
            rw [gswAdaptedCoeff_eq_of_prefixProj_eq M ((Finset.mem_Icc.mp hs).2.trans huR1)
              p v hpref]
      have hsum_succ : ∑ s ∈ Finset.Icc k (R + 1), gswAdaptedCoeff M ω₁ p s v = a + b := by
        rw [hIcc_succ, Finset.sum_insert (by simp), add_comm]
      have hF_diff : |a| * |b| + |b| ^ 2 / 2 ≤ F₁ - F₀ := by
        let S_abs : ℝ := ∑ s ∈ Finset.Icc k R, |gswAdaptedCoeff M ω₁ p s v|
        have hF1_eq : F₁ = (1 / 2) * (S_abs + |b|) ^ 2 := by
          dsimp [F₁, F_p, S_abs, b]; rw [hIcc_succ, Finset.sum_insert (by simp)]; ring
        have hmul : |a| * |b| ≤ S_abs * |b| :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg b)
        change |a| * |b| + |b| ^ 2 / 2 ≤ F₁ - (1 / 2) * S_abs ^ 2
        rw [hF1_eq]; linarith
      rw [sum_gswWeight_cond_exp_linear M hRn p π' hω₁_π'
          (fun ω ↦ S_p ω (R + 1) - F_p ω (R + 1)) A₀ F₁ (a + b)
          (fun ω hω ↦ by
            rcases hdecomp ω hω (R + 1) (Nat.le_succ R) le_rfl with ⟨hS1, hF1⟩
            rw [hS1, hsum_succ, hF1]),
        sum_gswWeight_cond_exp_linear M hRn p π' hω₁_π'
          (fun ω ↦ S_p ω R - F_p ω R) A₀ F₀ a
          (fun ω hω ↦ by
            rcases hdecomp ω hω R le_rfl (Nat.le_succ R) with ⟨hS0, hF0⟩; rw [hS0, hF0])]
      have hz : gswState M ω₁ (R + 1) p ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨(gswState_mem_Icc M ω₁ (R + 1)).1 p, (gswState_mem_Icc M ω₁ (R + 1)).2 p⟩
      have hmgf_le : tiltedMgf (gswState M ω₁ (R + 1) p) (a + b) ≤
          tiltedMgf (gswState M ω₁ (R + 1) p) a * Real.exp (F₁ - F₀) :=
        (tiltedMgf_add_le hz a b).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr hF_diff) (tiltedMgf_pos hz a).le)
      have hw_nonneg : 0 ≤ ∑ ω ∈ cyl', gswWeight M ω :=
        Finset.sum_nonneg fun ω _ ↦ gswWeight_nonneg M ω
      calc
        Real.exp (A₀ - F₁) *
            ((∑ ω ∈ cyl', gswWeight M ω) * tiltedMgf (gswState M ω₁ (R + 1) p) (a + b))
          ≤ Real.exp (A₀ - F₁) * ((∑ ω ∈ cyl', gswWeight M ω) *
              (tiltedMgf (gswState M ω₁ (R + 1) p) a * Real.exp (F₁ - F₀))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmgf_le hw_nonneg)
            (Real.exp_pos _).le
        _ = Real.exp (A₀ - F₀) *
              ((∑ ω ∈ cyl', gswWeight M ω) * tiltedMgf (gswState M ω₁ (R + 1) p) a) := by
          rw [show Real.exp (A₀ - F₀) = Real.exp (A₀ - F₁) * Real.exp (F₁ - F₀) by
            rw [← Real.exp_add]; congr 1; ring]
          ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hfib; simp [hfib]
  have hind : ∀ R, k ≤ R → R ≤ n →
      ∑ ω ∈ cyl, gswWeight M ω * Real.exp (S_p ω R - F_p ω R) ≤ ∑ ω ∈ cyl, gswWeight M ω := by
    intro R hkR hRn
    induction R, hkR using Nat.le_induction with
    | base => exact hbase
    | succ R hkR ih => exact (hstep R hkR hRn).trans (ih (Nat.le_of_succ_le hRn))
  have hterm_n : ∀ ω ∈ cyl,
      S_p ω n = gswPivotPhaseIncrement M ω p v ∧ F_p ω n = gswPivotPhaseProxy M ω p v := by
    intro ω hω; obtain ⟨hp, hstart⟩ := hp_cyl ω hω; refine ⟨?_, ?_⟩
    · rw [gswPivotPhaseIncrement_def, sum_gswPivotSteps_inner_mulVec_eq_activePhase_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Nat.min_eq_right (mem_gswPivotSteps_iff.mp ht).1.le, hstart]; congr 1
      exact Finset.sum_congr rfl fun s _ ↦ gswAdaptedCoeff_def M ω p s v
    · rw [gswPivotPhaseProxy_def]; dsimp [F_p]; congr 2
      refine Finset.sum_subset (fun s hs ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hs).2)) fun s hs hnot ↦ ?_
      have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hsk : s < k := by_contra fun hge ↦ hnot (Finset.mem_Icc.mpr ⟨not_lt.mp hge, hsn⟩)
      have hc1' : ¬ (p ∈ gswPivotSet M ω ∧ s = gswPivotStart M ω p) := by rintro ⟨_, _⟩; omega
      have hc2' : ¬ (0 < s ∧ s - 1 ∈ gswPivotSteps M ω p ∧ p ∈ activeSet (gswState M ω s)) := by
        rintro ⟨_, hpred, _⟩; have := gswPivotStart_le_of_mem hpred; omega
      simp [gswAdaptedCoeff_eq_zero_otherwise M ω v hc1' hc2']
  refine (le_of_eq (Finset.sum_congr rfl fun ω hω ↦ ?_)).trans (hind n hk le_rfl)
  rcases hterm_n ω hω with ⟨hSn, hFn⟩; rw [hSn, hFn]

/-- Stopped prefix history map recording $(t_p(\omega), \mathrm{prefixProj}_{t_p(\omega)}(\omega))$
when $p \in \mathcal{P}(\omega)$, and $(n + 1, \mathrm{prefixProj}_{n + 1}(\omega))$ otherwise. -/
noncomputable def gswPivotHistoryMap (M : Matrix (Fin d) (Fin n) ℝ) (p : Fin n)
    (ω : GSWOutcome n) : Σ k : Fin (n + 2), Fin (min k.1 n) → Bool :=
  if hp : p ∈ gswPivotSet M ω then
    ⟨⟨gswPivotStart M ω p,
        (mem_gswPivotSteps_iff.mp (gswPivotStart_mem hp)).1.trans (by omega)⟩,
      prefixProj (gswPivotStart M ω p) ω⟩
  else ⟨Fin.last (n + 1), prefixProj (n + 1) ω⟩

/-- Explicit definitional formula for `gswPivotHistoryMap`. -/
theorem gswPivotHistoryMap_def (M : Matrix (Fin d) (Fin n) ℝ) (p : Fin n) (ω : GSWOutcome n) :
    gswPivotHistoryMap M p ω =
      if hp : p ∈ gswPivotSet M ω then
        ⟨⟨gswPivotStart M ω p,
            (mem_gswPivotSteps_iff.mp (gswPivotStart_mem hp)).1.trans (by omega)⟩,
          prefixProj (gswPivotStart M ω p) ω⟩
      else ⟨Fin.last (n + 1), prefixProj (n + 1) ω⟩ := rfl

/-- Stopped $\sigma$-algebra $\Delta_p$ generated by the GSW trajectory strictly prior to $t_p$. -/
@[instance_reducible]
noncomputable def gswPivotHistoryMeasurableSpace (M : Matrix (Fin d) (Fin n) ℝ) (p : Fin n) :
    MeasurableSpace (GSWOutcome n) :=
  MeasurableSpace.comap (gswPivotHistoryMap M p) inferInstance

/-- Explicit definitional formula for `gswPivotHistoryMeasurableSpace`. -/
theorem gswPivotHistoryMeasurableSpace_def (M : Matrix (Fin d) (Fin n) ℝ) (p : Fin n) :
    gswPivotHistoryMeasurableSpace M p =
      MeasurableSpace.comap (gswPivotHistoryMap M p) inferInstance := rfl

/-- Sub-$\sigma$-algebra inclusion for `gswPivotHistoryMeasurableSpace`. -/
theorem gswPivotHistoryMeasurableSpace_le (M : Matrix (Fin d) (Fin n) ℝ) (p : Fin n) :
    gswPivotHistoryMeasurableSpace M p ≤ (inferInstance : MeasurableSpace (GSWOutcome n)) :=
  (Measurable.of_discrete (f := gswPivotHistoryMap M p)).comap_le

private lemma setIntegral_gswMeasure_eq_sum (M : Matrix (Fin d) (Fin n) ℝ)
    (s : Set (GSWOutcome n)) [DecidablePred (· ∈ s)] (f : GSWOutcome n → ℝ) :
    ∫ ω in s, f ω ∂(gswMeasure M) =
      ∑ ω ∈ Finset.univ.filter (· ∈ s), gswWeight M ω * f ω := by
  rw [← integral_indicator MeasurableSet.of_discrete, integral_gswMeasure_eq_sum,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : ω ∈ s <;> simp [Set.indicator, hω]

private lemma mk_fin_prefixProj_eq {N a k : ℕ} (ha : a < N) (hk : k < N) (hak : a = k)
    {ω : GSWOutcome n} {π : Fin (min k n) → Bool} :
    (⟨⟨a, ha⟩, prefixProj a ω⟩ : Σ m : Fin N, Fin (min m.1 n) → Bool) = ⟨⟨k, hk⟩, π⟩ ↔
      prefixProj k ω = π := by
  subst hak; simp

/-- Conditional expectation form of the single-phase Laplace transform bound under `gswMeasure`:
$\mathbb{E}[\exp(\sum_{t \in I_p} \delta_t \langle M u_t, v \rangle - F_p) \mid \Delta_p] \le 1$
almost everywhere. -/
theorem condExp_exp_pivot_phase_le_one (M : Matrix (Fin d) (Fin n) ℝ) (p : Fin n)
    (v : EuclideanSpace ℝ (Fin d)) :
    (gswMeasure M)[fun ω ↦
        Real.exp (gswPivotPhaseIncrement M ω p v - gswPivotPhaseProxy M ω p v) |
      gswPivotHistoryMeasurableSpace M p] ≤ᵐ[gswMeasure M] 1 := by
  classical
  have hm := gswPivotHistoryMeasurableSpace_le M p
  let μ := gswMeasure M
  let f : GSWOutcome n → ℝ :=
    fun ω ↦ Real.exp (gswPivotPhaseIncrement M ω p v - gswPivotPhaseProxy M ω p v)
  have hfin_trim : @IsFiniteMeasure _ (gswPivotHistoryMeasurableSpace M p) (μ.trim hm) :=
    @IsFiniteMeasure.mk _ (gswPivotHistoryMeasurableSpace M p) (μ.trim hm)
      (by rw [trim_measurableSet_eq hm MeasurableSet.univ]; exact measure_lt_top μ Set.univ)
  have hfib_le : ∀ y : (Σ k : Fin (n + 2), Fin (min k.1 n) → Bool),
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ gswPivotHistoryMap M p ω = y), gswWeight M ω * f ω ≤
        ∑ ω ∈ Finset.univ.filter (fun ω ↦ gswPivotHistoryMap M p ω = y), gswWeight M ω * 1 := by
    rintro ⟨⟨k, hk_lt2⟩, π⟩
    set fib := Finset.univ.filter
      (fun ω : GSWOutcome n ↦ gswPivotHistoryMap M p ω = ⟨⟨k, hk_lt2⟩, π⟩)
    by_cases hfib : fib.Nonempty
    · obtain ⟨ω₀, hω₀_mem⟩ := hfib
      have hω₀_map : gswPivotHistoryMap M p ω₀ = ⟨⟨k, hk_lt2⟩, π⟩ :=
        (Finset.mem_filter.mp hω₀_mem).2
      by_cases hkn : k ≤ n
      · have hpiv_of_map : ∀ ω, gswPivotHistoryMap M p ω = ⟨⟨k, hk_lt2⟩, π⟩ →
            p ∈ gswPivotSet M ω := fun ω hmap ↦ by
          by_contra hnp; simp only [gswPivotHistoryMap, hnp, ↓reduceDIte] at hmap
          have hk_eq : (Fin.last (n + 1)).1 = k := congr_arg (fun z ↦ z.1.1) hmap
          simp only [Fin.val_last] at hk_eq; omega
        have hp₀ := hpiv_of_map ω₀ hω₀_map
        simp only [gswPivotHistoryMap, hp₀, ↓reduceDIte] at hω₀_map
        have hk_val : gswPivotStart M ω₀ p = k := congr_arg (fun z ↦ z.1.1) hω₀_map
        have hπ₀ : prefixProj k ω₀ = π := (mk_fin_prefixProj_eq _ hk_lt2 hk_val).mp hω₀_map
        have hfib_eq : fib = Finset.univ.filter (fun ω ↦ prefixProj k ω = π) := by
          ext ω; simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun hmap ↦ ?_, fun hpref ↦ ?_⟩
          · have hpω := hpiv_of_map ω hmap
            simp only [gswPivotHistoryMap, hpω, ↓reduceDIte] at hmap
            exact (mk_fin_prefixProj_eq _ hk_lt2 (congr_arg (fun z ↦ z.1.1) hmap)).mp hmap
          · obtain ⟨hpω, hstart_ω⟩ :=
              pivotStart_eq_of_prefixProj_eq M (hπ₀.trans hpref.symm) hp₀ hk_val
            simp only [gswPivotHistoryMap, hpω, ↓reduceDIte]
            exact (mk_fin_prefixProj_eq _ hk_lt2 hstart_ω).mpr hpref
        rw [hfib_eq]
        simpa [f] using sum_gswWeight_exp_pivot_phase_le M hkn p π hπ₀ hp₀ hk_val v
      · refine Finset.sum_le_sum fun ω hω ↦ ?_
        have hmap : gswPivotHistoryMap M p ω = ⟨⟨k, hk_lt2⟩, π⟩ := (Finset.mem_filter.mp hω).2
        have hnp : p ∉ gswPivotSet M ω := fun hpω ↦ by
          simp only [gswPivotHistoryMap, hpω, ↓reduceDIte] at hmap
          have hk_eq : gswPivotStart M ω p = k := congr_arg (fun z ↦ z.1.1) hmap
          have := (mem_gswPivotSteps_iff.mp (gswPivotStart_mem hpω)).1; omega
        have hemp : gswPivotSteps M ω p = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp (mt mem_gswPivotSet_iff.mpr hnp)
        have hf_le : f ω ≤ 1 := by
          dsimp [f]; rw [gswPivotPhaseIncrement_def, hemp, Finset.sum_empty, zero_sub,
            Real.exp_le_one_iff]
          linarith [gswPivotPhaseProxy_nonneg M ω p v]
        exact mul_le_mul_of_nonneg_left hf_le (gswWeight_nonneg M ω)
    · rw [Finset.not_nonempty_iff_eq_empty] at hfib; simp [hfib]
  have hset_le : ∀ s : Set (GSWOutcome n), MeasurableSet[gswPivotHistoryMeasurableSpace M p] s →
      ∫ ω in s, f ω ∂μ ≤ ∫ ω in s, (1 : ℝ) ∂μ := by
    intro s hs; rcases hs with ⟨B, _, rfl⟩
    rw [setIntegral_gswMeasure_eq_sum, setIntegral_gswMeasure_eq_sum,
      ← Finset.sum_fiberwise (g := gswPivotHistoryMap M p),
      ← Finset.sum_fiberwise (g := gswPivotHistoryMap M p)]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hy : y ∈ B
    · have hflt : (Finset.univ.filter (· ∈ gswPivotHistoryMap M p ⁻¹' B)).filter
          (fun ω ↦ gswPivotHistoryMap M p ω = y) =
          Finset.univ.filter (fun ω ↦ gswPivotHistoryMap M p ω = y) := by
        ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hy, h⟩⟩
      rw [hflt]; exact hfib_le y
    · have hflt : (Finset.univ.filter (· ∈ gswPivotHistoryMap M p ⁻¹' B)).filter
          (fun ω ↦ gswPivotHistoryMap M p ω = y) = ∅ := by
        ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
          Finset.notMem_empty, iff_false, not_and]
        exact fun hmem heq ↦ hy (heq ▸ hmem)
      rw [hflt]; simp
  let g := μ[f | gswPivotHistoryMeasurableSpace M p]
  refine Filter.Eventually.of_forall fun ω₀ ↦ ?_
  change g ω₀ ≤ 1; by_contra! hgt
  let s : Set (GSWOutcome n) := {ω | 1 < g ω}
  have hs_meas : MeasurableSet[gswPivotHistoryMeasurableSpace M p] s :=
    @measurableSet_lt _ _ _ _ _ (gswPivotHistoryMeasurableSpace M p) _ _ _ _ _ measurable_const
      stronglyMeasurable_condExp.measurable
  let _ : @SigmaFinite _ (gswPivotHistoryMeasurableSpace M p) (μ.trim hm) :=
    @IsFiniteMeasure.toSigmaFinite _ (gswPivotHistoryMeasurableSpace M p) (μ.trim hm) hfin_trim
  have hle : ∫ ω in s, g ω ∂μ ≤ ∫ ω in s, (1 : ℝ) ∂μ :=
    (setIntegral_condExp hm Integrable.of_finite hs_meas).trans_le (hset_le s hs_meas)
  rw [setIntegral_gswMeasure_eq_sum, setIntegral_gswMeasure_eq_sum] at hle
  have hω₀_s : ω₀ ∈ Finset.univ.filter (· ∈ s) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
  have hstrict := Finset.sum_lt_sum_of_nonempty ⟨ω₀, hω₀_s⟩ fun ω hω ↦
    mul_lt_mul_of_pos_left (Finset.mem_filter.mp hω).2 (gswWeight_pos M ω)
  linarith

/-! ### Section 4: Global Phase Induction and Discrepancy Moment-Generating Function -/

private lemma sum_gswWeight_exp_phases_from_le (M : Matrix (Fin d) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∀ {k : ℕ}, k ≤ n → ∀ (π : Fin (min k n) → Bool) {ω₀ : GSWOutcome n},
      prefixProj k ω₀ = π →
      (∀ q ∈ activeSet (gswState M ω₀ k), ∀ u < k, u ∉ gswPivotSteps M ω₀ q) →
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj k ω = π),
        gswWeight M ω * Real.exp (∑ q ∈ (gswPivotSet M ω).filter (fun q ↦ k ≤ gswPivotStart M ω q),
          (gswPivotPhaseIncrement M ω q v - gswPivotPhaseProxy M ω q v)) ≤
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj k ω = π), gswWeight M ω := by
  classical
  suffices ∀ rem : ℕ, ∀ {k : ℕ}, k ≤ n → n - k = rem →
      ∀ (π : Fin (min k n) → Bool) {ω₀ : GSWOutcome n}, prefixProj k ω₀ = π →
      (∀ q ∈ activeSet (gswState M ω₀ k), ∀ u < k, u ∉ gswPivotSteps M ω₀ q) →
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj k ω = π),
        gswWeight M ω * Real.exp (∑ q ∈ (gswPivotSet M ω).filter (fun q ↦ k ≤ gswPivotStart M ω q),
          (gswPivotPhaseIncrement M ω q v - gswPivotPhaseProxy M ω q v)) ≤
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ prefixProj k ω = π), gswWeight M ω from
    fun {k} hk π {ω₀} hω₀ hinv ↦ this (n - k) hk rfl π hω₀ hinv
  intro rem; induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro k hk hrem π ω₀ hω₀ hinv
    set cyl := Finset.univ.filter (fun ω : GSWOutcome n ↦ prefixProj k ω = π)
    by_cases hA : (activeSet (gswState M ω₀ k)).Nonempty
    · have hk_lt_n : k < n := by_contra fun hge ↦ by
        rw [le_antisymm hk (not_lt.mp hge), activeSet_gswState_eq_empty] at hA
        exact Finset.not_nonempty_empty hA
      let p : Fin n := gswPivot M ω₀ k hA
      have hp_in_A : p ∈ activeSet (gswState M ω₀ k) := by
        dsimp [p]; rw [gswPivot_eq_max' M ω₀ k hA]; exact Finset.max'_mem _ hA
      have hk_mem₀ : k ∈ gswPivotSteps M ω₀ p := mem_gswPivotSteps_iff.mpr ⟨hk_lt_n, hA, rfl⟩
      have hp₀ : p ∈ gswPivotSet M ω₀ := mem_gswPivotSet_iff.mpr ⟨k, hk_mem₀⟩
      have hstart₀ : gswPivotStart M ω₀ p = k :=
        le_antisymm (gswPivotStart_le_of_mem hk_mem₀) (by_contra fun hlt ↦
          hinv p hp_in_A (gswPivotStart M ω₀ p) (not_le.mp hlt) (gswPivotStart_mem hp₀))
      let stopStep : GSWOutcome n → ℕ := fun ω ↦
        if hp : (gswPivotSteps M ω p).Nonempty then (gswPivotSteps M ω p).max' hp + 1 else n
      have hstop_le : ∀ ω, stopStep ω ≤ n := fun ω ↦ by
        dsimp [stopStep]; split_ifs with hp
        · exact Nat.succ_le_of_lt (mem_gswPivotSteps_iff.mp (Finset.max'_mem _ hp)).1
        · exact le_rfl
      let stopTag : GSWOutcome n → (Σ m : Fin (n + 1), Fin (min m.1 n) → Bool) :=
        fun ω ↦ ⟨⟨stopStep ω, Nat.lt_succ_of_le (hstop_le ω)⟩, prefixProj (stopStep ω) ω⟩
      have hstep_sum :
          ∑ ω ∈ cyl, gswWeight M ω *
              Real.exp (∑ q ∈ (gswPivotSet M ω).filter (fun q ↦ k ≤ gswPivotStart M ω q),
                (gswPivotPhaseIncrement M ω q v - gswPivotPhaseProxy M ω q v)) ≤
          ∑ ω ∈ cyl, gswWeight M ω *
              Real.exp (gswPivotPhaseIncrement M ω p v - gswPivotPhaseProxy M ω p v) := by
        rw [← Finset.sum_fiberwise (s := cyl) (g := stopTag),
          ← Finset.sum_fiberwise (s := cyl) (g := stopTag)]
        refine Finset.sum_le_sum fun ⟨⟨m, hm_lt⟩, π'⟩ _ ↦ ?_
        have hmn : m ≤ n := Nat.lt_succ_iff.mp hm_lt
        set fib := cyl.filter (fun ω ↦ stopTag ω = ⟨⟨m, hm_lt⟩, π'⟩)
        by_cases hfib : fib.Nonempty
        · obtain ⟨ω₁, hω₁_mem⟩ := hfib
          have hω₁_tag : stopTag ω₁ = ⟨⟨m, hm_lt⟩, π'⟩ := (Finset.mem_filter.mp hω₁_mem).2
          have hpref₁_k : prefixProj k ω₁ = π := (Finset.mem_filter.mp
            (Finset.mem_filter.mp hω₁_mem).1).2
          obtain ⟨hp₁, hstart₁⟩ :=
            pivotStart_eq_of_prefixProj_eq M (hω₀.trans hpref₁_k.symm) hp₀ hstart₀
          have hp₁_ne : (gswPivotSteps M ω₁ p).Nonempty := mem_gswPivotSet_iff.mp hp₁
          have hm_eq : stopStep ω₁ = m := congr_arg (fun z ↦ z.1.1) hω₁_tag
          have hm_max : (gswPivotSteps M ω₁ p).max' hp₁_ne + 1 = m := by
            simpa [stopStep, hp₁_ne] using hm_eq
          have hk_lt_m : k < m := by
            have := Finset.le_max' _ k (hstart₁ ▸ gswPivotStart_mem hp₁); omega
          have hω₁_π' : prefixProj m ω₁ = π' := (mk_fin_prefixProj_eq _ hm_lt hm_eq).mp hω₁_tag
          have hpivSteps_eq_of_π' : ∀ ω : GSWOutcome n, prefixProj m ω = π' →
              p ∈ gswPivotSet M ω ∧ gswPivotStart M ω p = k ∧
                gswPivotSteps M ω p = gswPivotSteps M ω₁ p := by
            intro ω hπ'; have hpref_m : prefixProj m ω = prefixProj m ω₁ := hπ'.trans hω₁_π'.symm
            obtain ⟨hpω, hstartω⟩ := pivotStart_eq_of_prefixProj_eq M
              (hω₀.trans ((prefixProj_eq_of_le hk_lt_m.le hpref_m).trans hpref₁_k).symm) hp₀ hstart₀
            refine ⟨hpω, hstartω, ?_⟩
            have hm_notω : m ∉ gswPivotSteps M ω p :=
              mt (mem_gswPivotSteps_iff_of_prefixProj_eq M le_rfl hpref_m).mp fun hm_in ↦ by
                have := Finset.le_max' _ m hm_in; omega
            ext t; by_cases htm : t ≤ m
            · exact mem_gswPivotSteps_iff_of_prefixProj_eq M htm hpref_m
            · exact ⟨fun htω ↦
                (hm_notω (mem_gswPivotSteps_of_Icc (u := m) htω (by omega) (by omega))).elim,
                fun ht₁ ↦ by have := Finset.le_max' _ t ht₁; omega⟩
          have hfib_eq : fib = Finset.univ.filter (fun ω ↦ prefixProj m ω = π') := by
            ext ω; simp only [fib, cyl, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun h ↦ (mk_fin_prefixProj_eq _ hm_lt (congr_arg (fun z ↦ z.1.1) h.2)).mp h.2,
              fun hπ' ↦ ?_⟩
            obtain ⟨_, _, hsteps⟩ := hpivSteps_eq_of_π' ω hπ'
            have hstop_ω : stopStep ω = m := by simp [stopStep, hsteps, hp₁_ne, hm_max]
            exact ⟨(prefixProj_eq_of_le hk_lt_m.le (hπ'.trans hω₁_π'.symm)).trans hpref₁_k,
              (mk_fin_prefixProj_eq _ hm_lt hstop_ω).mpr hπ'⟩
          rw [hfib_eq]; set cyl' := Finset.univ.filter (fun ω : GSWOutcome n ↦ prefixProj m ω = π')
          have hp_const : ∀ ω ∈ cyl',
              gswPivotPhaseIncrement M ω p v - gswPivotPhaseProxy M ω p v =
                gswPivotPhaseIncrement M ω₁ p v - gswPivotPhaseProxy M ω₁ p v := by
            intro ω hω; have hπ' : prefixProj m ω = π' := (Finset.mem_filter.mp hω).2
            have hpref_m : prefixProj m ω = prefixProj m ω₁ := hπ'.trans hω₁_π'.symm
            obtain ⟨hpω, hstartω, hsteps⟩ := hpivSteps_eq_of_π' ω hπ'; congr 1
            · rw [gswPivotPhaseIncrement_def, gswPivotPhaseIncrement_def, hsteps]
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              have htm : t < m := by have := Finset.le_max' _ t ht; omega
              rw [gswStepSize_eq_of_prefixProj_eq M htm hpref_m,
                gswStepDir_eq_of_prefixProj_eq M htm.le hpref_m]
            · rw [gswPivotPhaseProxy_def, gswPivotPhaseProxy_def]; congr 2
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              by_cases hsm : s ≤ m
              · exact congr_arg abs (gswAdaptedCoeff_eq_of_prefixProj_eq M hsm p v hpref_m)
              · have hzero : ∀ ω', gswPivotStart M ω' p = k →
                    gswPivotSteps M ω' p = gswPivotSteps M ω₁ p →
                    gswAdaptedCoeff M ω' p s v = 0 := fun ω' hst hps ↦
                  gswAdaptedCoeff_eq_zero_otherwise M ω' v (by rintro ⟨_, _⟩; omega)
                    (by rintro ⟨_, hpred, _⟩; rw [hps] at hpred
                        have := Finset.le_max' _ (s - 1) hpred; omega)
                rw [hzero ω hstartω hsteps, hzero ω₁ hstart₁ rfl]
          have hset_split : ∀ ω ∈ cyl',
              (gswPivotSet M ω).filter (fun q ↦ k ≤ gswPivotStart M ω q) =
                insert p ((gswPivotSet M ω).filter (fun q ↦ m ≤ gswPivotStart M ω q)) ∧
              p ∉ (gswPivotSet M ω).filter (fun q ↦ m ≤ gswPivotStart M ω q) := by
            intro ω hω
            obtain ⟨hpω, hstartω, hsteps⟩ := hpivSteps_eq_of_π' ω (Finset.mem_filter.mp hω).2
            refine ⟨?_, by simp only [Finset.mem_filter, not_and]; intro _; omega⟩
            ext q; simp only [Finset.mem_filter, Finset.mem_insert]
            refine ⟨fun ⟨hq_piv, hkq⟩ ↦ ?_, ?_⟩
            · by_cases hqp : q = p; · exact Or.inl hqp
              refine Or.inr ⟨hq_piv, by_contra fun hlt_m ↦ ?_⟩
              have hm1_in : m - 1 ∈ gswPivotSteps M ω p := by
                rw [hsteps, show m - 1 = (gswPivotSteps M ω₁ p).max' hp₁_ne by omega]
                exact Finset.max'_mem _ hp₁_ne
              rcases (mem_gswPivotSteps_iff.mp (gswPivotStart_mem hq_piv)).2 with ⟨_, hpq⟩
              rcases (mem_gswPivotSteps_iff.mp
                (mem_gswPivotSteps_of_Icc (u := gswPivotStart M ω q) hm1_in
                  (by omega) (by omega))).2 with ⟨_, hpp⟩
              exact hqp (hpq.symm.trans hpp)
            · rintro (rfl | ⟨hq_piv, hmq⟩); exacts [⟨hpω, by omega⟩, ⟨hq_piv, hk_lt_m.le.trans hmq⟩]
          have hinv_m : ∀ q ∈ activeSet (gswState M ω₁ m), ∀ u < m, u ∉ gswPivotSteps M ω₁ q := by
            intro q hq_in u hum hu_mem; by_cases huk : u < k
            · have hq_k : q ∈ activeSet (gswState M ω₀ k) := by
                rw [← gswState_eq_of_prefixProj_eq M (hpref₁_k.trans hω₀.symm)]
                exact activeSet_gswState_antitone M ω₁ hk_lt_m.le hq_in
              exact hinv q hq_k u huk
                ((mem_gswPivotSteps_iff_of_prefixProj_eq M huk.le
                  (hpref₁_k.trans hω₀.symm)).mp hu_mem)
            · have hm1_in : m - 1 ∈ gswPivotSteps M ω₁ p := by
                rw [show m - 1 = (gswPivotSteps M ω₁ p).max' hp₁_ne by omega]
                exact Finset.max'_mem _ hp₁_ne
              rcases (mem_gswPivotSteps_iff.mp hu_mem).2 with ⟨_, hpq⟩
              rcases (mem_gswPivotSteps_iff.mp
                (mem_gswPivotSteps_of_Icc (u := u) hm1_in (by omega) (by omega))).2 with ⟨_, hpp⟩
              subst hpq; exact notMem_activeSet_of_ge_gswPivotStart_notMem hp₁ (by omega)
                (fun hm_in ↦ by have := Finset.le_max' _ m hm_in; omega) (hpp ▸ hq_in)
          let c_p := Real.exp (gswPivotPhaseIncrement M ω₁ p v - gswPivotPhaseProxy M ω₁ p v)
          have hlhs_eq : ∑ ω ∈ cyl', gswWeight M ω *
                Real.exp (∑ q ∈ (gswPivotSet M ω).filter (fun q ↦ k ≤ gswPivotStart M ω q),
                  (gswPivotPhaseIncrement M ω q v - gswPivotPhaseProxy M ω q v)) =
              c_p * ∑ ω ∈ cyl', gswWeight M ω *
                Real.exp (∑ q ∈ (gswPivotSet M ω).filter (fun q ↦ m ≤ gswPivotStart M ω q),
                  (gswPivotPhaseIncrement M ω q v - gswPivotPhaseProxy M ω q v)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω hω ↦ ?_
            rcases hset_split ω hω with ⟨hins, hnot⟩
            rw [hins, Finset.sum_insert hnot, Real.exp_add, hp_const ω hω]; dsimp [c_p]; ring
          have hrhs_eq : ∑ ω ∈ cyl', gswWeight M ω *
                Real.exp (gswPivotPhaseIncrement M ω p v - gswPivotPhaseProxy M ω p v) =
              c_p * ∑ ω ∈ cyl', gswWeight M ω := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun ω hω ↦ by rw [hp_const ω hω]; dsimp [c_p]; ring
          rw [hlhs_eq, hrhs_eq]; exact mul_le_mul_of_nonneg_left
            (ih (n - m) (by omega) hmn rfl π' hω₁_π' hinv_m) (Real.exp_pos _).le
        · rw [Finset.not_nonempty_iff_eq_empty] at hfib; simp [hfib]
      exact hstep_sum.trans (sum_gswWeight_exp_pivot_phase_le M hk p π hω₀ hp₀ hstart₀ v)
    · rw [Finset.not_nonempty_iff_eq_empty] at hA; refine Finset.sum_le_sum fun ω hω ↦ ?_
      have hAω : activeSet (gswState M ω k) = ∅ := by
        rwa [gswState_eq_of_prefixProj_eq M ((Finset.mem_filter.mp hω).2.trans hω₀.symm)]
      have hemp : (gswPivotSet M ω).filter (fun q ↦ k ≤ gswPivotStart M ω q) = ∅ := by
        ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]; intro hq hkq
        rcases (mem_gswPivotSteps_iff.mp (gswPivotStart_mem hq)).2 with ⟨hAt, _⟩
        have hsub : activeSet (gswState M ω (gswPivotStart M ω q)) ⊆ activeSet (gswState M ω k) :=
          activeSet_gswState_antitone M ω hkq
        rw [hAω, Finset.subset_empty] at hsub; exact Finset.not_nonempty_empty (hsub ▸ hAt)
      simp [hemp]

/-- Global Laplace transform bound with `gswActiveProxy`:
$\mathbb{E}[\exp(\langle M X, v \rangle - \frac{1}{2} \tilde{Z}_v)] \le 1$. -/
theorem integral_exp_inner_mulVec_gswOutput_sub_activeProxy_le (M : Matrix (Fin d) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, Real.exp (⟪WithLp.toLp 2 (M.mulVec (gswOutput M ω)), v⟫_ℝ -
        (1 / 2) * gswActiveProxy M ω v) ∂(gswMeasure M) ≤ 1 := by
  rw [integral_gswMeasure_eq_sum]; let ω₀ : GSWOutcome n := fun _ ↦ false
  have hfilt : Finset.univ.filter (fun ω : GSWOutcome n ↦ prefixProj 0 ω = prefixProj 0 ω₀) =
      Finset.univ := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    ext i; exact Fin.elim0 (Fin.cast (by simp) i)
  have hmain := sum_gswWeight_exp_phases_from_le M v (Nat.zero_le n) (prefixProj 0 ω₀) rfl
    (fun _ _ _ hu ↦ by omega)
  rw [hfilt, sum_gswWeight] at hmain
  refine (le_of_eq (Finset.sum_congr rfl fun ω _ ↦ ?_)).trans hmain; congr 2
  rw [Finset.filter_eq_self.mpr fun _ _ ↦ Nat.zero_le _, Finset.sum_sub_distrib,
    sum_gswPivotPhaseIncrement_eq_inner_mulVec_gswOutput,
    sum_gswPivotPhaseProxy_eq_half_gswActiveProxy]

/-- Scaled Laplace transform bound with `gswActiveProxy`: for every $\lambda \in \mathbb{R}$,
$\mathbb{E}[\exp(\lambda \langle M X, v \rangle - \frac{1}{2} \lambda^2 \tilde{Z}_v)] \le 1$. -/
theorem integral_exp_mul_inner_mulVec_gswOutput_sub_activeProxy_le
    (M : Matrix (Fin d) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    ∫ ω, Real.exp (lam * ⟪WithLp.toLp 2 (M.mulVec (gswOutput M ω)), v⟫_ℝ -
        lam ^ 2 * gswActiveProxy M ω v / 2) ∂(gswMeasure M) ≤ 1 := by
  refine (le_of_eq ?_).trans (integral_exp_inner_mulVec_gswOutput_sub_activeProxy_le M (lam • v))
  congr 1; ext ω; rw [real_inner_smul_right, gswActiveProxy_smul]; congr 1; ring

/-- Global Laplace transform bound with the full phase proxy `gswProxy`:
$\mathbb{E}[\exp(\langle M X, v \rangle - \frac{1}{2} Z_v)] \le 1$. -/
theorem integral_exp_inner_mulVec_gswOutput_sub_proxy_le (M : Matrix (Fin d) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, Real.exp (⟪WithLp.toLp 2 (M.mulVec (gswOutput M ω)), v⟫_ℝ -
        (1 / 2) * gswProxy M ω v) ∂(gswMeasure M) ≤ 1 :=
  (integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦
    Real.exp_le_exp.mpr (by linarith [gswActiveProxy_le_gswProxy M ω v])).trans
    (integral_exp_inner_mulVec_gswOutput_sub_activeProxy_le M v)

/-- Scaled Laplace transform bound with the full phase proxy `gswProxy`: for every
$\lambda \in \mathbb{R}$,
$\mathbb{E}[\exp(\lambda \langle M X, v \rangle - \frac{1}{2} \lambda^2 Z_v)] \le 1$. -/
theorem integral_exp_mul_inner_mulVec_gswOutput_sub_proxy_le
    (M : Matrix (Fin d) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    ∫ ω, Real.exp (lam * ⟪WithLp.toLp 2 (M.mulVec (gswOutput M ω)), v⟫_ℝ -
        lam ^ 2 * gswProxy M ω v / 2) ∂(gswMeasure M) ≤ 1 := by
  refine (le_of_eq ?_).trans (integral_exp_inner_mulVec_gswOutput_sub_proxy_le M (lam • v))
  congr 1; ext ω; rw [real_inner_smul_right, gswProxy_smul]; congr 1; ring

/-! ### Section 5: Discrepancy Existence Bounds, Historical Results, and Domain Witness -/

/-- Matrix packing $v_0, \dots, v_{n-1} \in \mathbb{R}^d$ as its columns. -/
def matrixOfCols (v : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin n) ℝ :=
  fun i j ↦ (v j).ofLp i

/-- Explicit definitional formula for `matrixOfCols`. -/
theorem matrixOfCols_def (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    matrixOfCols v = fun i j ↦ (v j).ofLp i := rfl

/-- Entry evaluation of `matrixOfCols`. -/
@[simp, grind =] theorem matrixOfCols_apply (v : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (j : Fin n) : matrixOfCols v i j = (v j).ofLp i := rfl

/-- The $j$-th column of `matrixOfCols v` equals $v_j$. -/
@[simp, grind =] theorem matrixCol_matrixOfCols (v : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    matrixCol (matrixOfCols v) j = v j := by ext i; rw [matrixCol_def]; rfl

/-- `matrixOfCols v` is a Komlós matrix iff every vector $v_j$ has Euclidean norm at most $1$. -/
theorem isKomlosMatrix_matrixOfCols_iff {v : Fin n → EuclideanSpace ℝ (Fin d)} :
    IsKomlosMatrix (matrixOfCols v) ↔ ∀ j : Fin n, ‖v j‖ ≤ 1 := by simp [isKomlosMatrix_iff]
private lemma mulVec_matrixOfCols_eq (v : Fin n → EuclideanSpace ℝ (Fin d)) (ε : Fin n → ℝ) :
    (matrixOfCols v).mulVec ε = (∑ j : Fin n, ε j • v j).ofLp := by
  ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
private lemma exists_signVector_mulVec_of_proxy (M : Matrix (Fin d) (Fin n) ℝ)
    (Z : GSWOutcome n → EuclideanSpace ℝ (Fin d) → ℝ) (T : GSWOutcome n → ℕ)
    (hZ0 : ∀ ω v, 0 ≤ Z ω v) (hZ1 : ∀ ω v, Z ω v ≤ ‖v‖ ^ 2)
    (hsum : ∀ ω, ∑ i : Fin d, Z ω (EuclideanSpace.single i 1) ≤ (T ω : ℝ))
    (hmgf : ∀ v lam, ∫ ω, Real.exp (lam * ⟪WithLp.toLp 2 (M.mulVec (gswOutput M ω)), v⟫_ℝ -
        lam ^ 2 * Z ω v / 2) ∂(gswMeasure M) ≤ 1) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      ‖M.mulVec ε‖ ≤ 2 * max 1
        (√(2 * ∫ ω, maxCoordProxy (fun i ↦ Z ω (EuclideanSpace.single i 1)) ∂(gswMeasure M)) *
          √(Real.log (∫ ω, (T ω : ℝ) ∂(gswMeasure M)))) := by
  obtain ⟨ω, hω⟩ := exists_norm_le_of_subgaussian_proxy (gswMeasure M)
    (fun ω i ↦ M.mulVec (gswOutput M ω) i)
    (fun ω i ↦ Z ω (EuclideanSpace.single i 1)) (fun ω ↦ (T ω : ℝ))
    (fun _ ↦ Measurable.of_discrete) (fun _ ↦ Measurable.of_discrete) (fun ω _ ↦ hZ0 ω _)
    (fun ω i ↦ by
      have h1 := hZ1 ω (EuclideanSpace.single i 1)
      rwa [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i, one_pow] at h1)
    (fun _ ↦ Nat.cast_nonneg _) Integrable.of_finite hsum
    (fun i lam ↦ ⟨Integrable.of_finite, by
      have hinner : ∀ ω,
          ⟪WithLp.toLp 2 (M.mulVec (gswOutput M ω)), EuclideanSpace.single i 1⟫_ℝ =
            M.mulVec (gswOutput M ω) i := fun ω ↦ by rw [EuclideanSpace.inner_single_right]; simp
      simpa [hinner] using hmgf (EuclideanSpace.single i 1) lam⟩)
  exact ⟨gswOutput M ω, isSignVector_gswOutput M ω, hω⟩

/-- Existential GSW discrepancy bound in matrix form with `gswActiveProxy` and
`gswActiveNontrivialSteps`. -/
theorem exists_signVector_mulVec_norm_le_active {M : Matrix (Fin d) (Fin n) ℝ}
    (hM : IsKomlosMatrix M) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      ‖M.mulVec ε‖ ≤ 2 * max 1
        (√(2 * ∫ ω, maxCoordProxy (fun i ↦ gswActiveProxy M ω (EuclideanSpace.single i 1))
            ∂(gswMeasure M)) *
          √(Real.log (∫ ω, (gswActiveNontrivialSteps M ω : ℝ) ∂(gswMeasure M)))) :=
  exists_signVector_mulVec_of_proxy M (gswActiveProxy M) (gswActiveNontrivialSteps M)
    (gswActiveProxy_nonneg M) (gswActiveProxy_le_norm_sq hM) (sum_gswActiveProxy_single_le hM)
    (integral_exp_mul_inner_mulVec_gswOutput_sub_activeProxy_le M)

/-- Existential GSW discrepancy bound in matrix form with `gswProxy` and `gswNontrivialSteps`. -/
theorem exists_signVector_mulVec_norm_le {M : Matrix (Fin d) (Fin n) ℝ} (hM : IsKomlosMatrix M) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      ‖M.mulVec ε‖ ≤ 2 * max 1
        (√(2 * ∫ ω, maxCoordProxy (fun i ↦ gswProxy M ω (EuclideanSpace.single i 1))
            ∂(gswMeasure M)) *
          √(Real.log (∫ ω, (gswNontrivialSteps M ω : ℝ) ∂(gswMeasure M)))) :=
  exists_signVector_mulVec_of_proxy M (gswProxy M) (gswNontrivialSteps M)
    (gswProxy_nonneg M) (gswProxy_le_norm_sq hM) (sum_gswProxy_single_le hM)
    (integral_exp_mul_inner_mulVec_gswOutput_sub_proxy_le M)

/-- Existential GSW discrepancy bound for unit-ball vectors using `gswActiveProxy`. -/
theorem exists_signVector_sum_norm_le_active (v : Fin n → EuclideanSpace ℝ (Fin d))
    (hv : ∀ j : Fin n, ‖v j‖ ≤ 1) :
    let M := matrixOfCols v
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      ‖(∑ j : Fin n, ε j • v j).ofLp‖ ≤ 2 * max 1
        (√(2 * ∫ ω, maxCoordProxy (fun i ↦ gswActiveProxy M ω (EuclideanSpace.single i 1))
            ∂(gswMeasure M)) *
          √(Real.log (∫ ω, (gswActiveNontrivialSteps M ω : ℝ) ∂(gswMeasure M)))) := by
  intro M; obtain ⟨ε, hε, hnorm⟩ :=
    exists_signVector_mulVec_norm_le_active (isKomlosMatrix_matrixOfCols_iff.mpr hv)
  exact ⟨ε, hε, mulVec_matrixOfCols_eq v ε ▸ hnorm⟩

/-- Existential GSW discrepancy bound for unit-ball vectors using `gswProxy`. -/
theorem exists_signVector_sum_norm_le (v : Fin n → EuclideanSpace ℝ (Fin d))
    (hv : ∀ j : Fin n, ‖v j‖ ≤ 1) :
    let M := matrixOfCols v
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      ‖(∑ j : Fin n, ε j • v j).ofLp‖ ≤ 2 * max 1
        (√(2 * ∫ ω, maxCoordProxy (fun i ↦ gswProxy M ω (EuclideanSpace.single i 1))
            ∂(gswMeasure M)) *
          √(Real.log (∫ ω, (gswNontrivialSteps M ω : ℝ) ∂(gswMeasure M)))) := by
  intro M; obtain ⟨ε, hε, hnorm⟩ :=
    exists_signVector_mulVec_norm_le (isKomlosMatrix_matrixOfCols_iff.mpr hv)
  exact ⟨ε, hε, mulVec_matrixOfCols_eq v ε ▸ hnorm⟩

/-- Banaszczyk-type $\ell_\infty$ discrepancy bound with explicit constant $2\sqrt{2}$: for
$\|v_j\|_2 \le 1$, some $\varepsilon \in \{-1, 1\}^n$ has
$\|\sum_j \varepsilon_j v_j\|_\infty \le 2\sqrt{2}\sqrt{1 + \log d}$. -/
theorem exists_signVector_banaszczyk (v : Fin n → EuclideanSpace ℝ (Fin d))
    (hv : ∀ j : Fin n, ‖v j‖ ≤ 1) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      ‖(∑ j : Fin n, ε j • v j).ofLp‖ ≤ 2 * √2 * √(1 + Real.log (d : ℝ)) ∧
      ∀ i : Fin d, |(∑ j : Fin n, ε j • v j).ofLp i| ≤ 2 * √2 * √(1 + Real.log (d : ℝ)) := by
  let M := matrixOfCols v
  have hM : IsKomlosMatrix M := isKomlosMatrix_matrixOfCols_iff.mpr hv
  have hbound : 2 * max 1
        (√(2 * ∫ ω, maxCoordProxy (fun i ↦ gswProxy M ω (EuclideanSpace.single i 1))
            ∂(gswMeasure M)) *
          √(Real.log (∫ ω, (gswNontrivialSteps M ω : ℝ) ∂(gswMeasure M)))) ≤
      2 * √2 * √(1 + Real.log (d : ℝ)) := by
    have h1_le_sqrt2 : (1 : ℝ) ≤ √2 :=
      Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by norm_num))
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hmax0 : ∀ ω, maxCoordProxy (fun i : Fin 0 ↦ gswProxy M ω (EuclideanSpace.single i 1)) =
          0 := fun _ ↦ rfl
      simp only [hmax0, integral_zero, mul_zero, Real.sqrt_zero, zero_mul, max_eq_left zero_le_one,
        mul_one, Nat.cast_zero, Real.log_zero, add_zero, Real.sqrt_one]; linarith
    · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hlog_d_nonneg : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
      have h1_le_sqrt_log : (1 : ℝ) ≤ √(1 + Real.log (d : ℝ)) :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))
      have hEM_le : ∫ ω, maxCoordProxy (fun i ↦ gswProxy M ω (EuclideanSpace.single i 1))
          ∂(gswMeasure M) ≤ 1 :=
        (integral_mono Integrable.of_finite (integrable_const 1) fun ω ↦
          maxCoordProxy_le_one fun i ↦ by
            have h1 := gswProxy_le_norm_sq hM ω (EuclideanSpace.single i 1)
            rwa [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i, one_pow]
              at h1).trans (by simp)
      have hET_le_d : ∫ ω, (gswNontrivialSteps M ω : ℝ) ∂(gswMeasure M) ≤ (d : ℝ) :=
        (integral_mono Integrable.of_finite (integrable_const (d : ℝ)) fun ω ↦ by
          exact_mod_cast (gswNontrivialSteps_le_min M ω).trans (Nat.min_le_left d n)).trans
          (by simp)
      have hET_nonneg : 0 ≤ ∫ ω, (gswNontrivialSteps M ω : ℝ) ∂(gswMeasure M) :=
        integral_nonneg fun _ ↦ Nat.cast_nonneg _
      have hsqrt_M : √(2 * ∫ ω, maxCoordProxy (fun i ↦ gswProxy M ω (EuclideanSpace.single i 1))
          ∂(gswMeasure M)) ≤ √2 := Real.sqrt_le_sqrt (by linarith)
      have hsqrt_T : √(Real.log (∫ ω, (gswNontrivialSteps M ω : ℝ) ∂(gswMeasure M))) ≤
          √(1 + Real.log (d : ℝ)) := by
        set ET := ∫ ω, (gswNontrivialSteps M ω : ℝ) ∂(gswMeasure M)
        rcases le_or_gt ET 1 with hle1 | hgt1
        · rcases eq_or_lt_of_le hET_nonneg with h0 | hpos
          · rw [← h0, Real.log_zero, Real.sqrt_zero]; positivity
          · rw [Real.sqrt_eq_zero_of_nonpos (Real.log_nonpos hpos.le hle1)]; positivity
        · exact Real.sqrt_le_sqrt (by linarith [Real.log_le_log (by linarith) hET_le_d])
      have hmax_le := max_le
        (by simpa using mul_le_mul h1_le_sqrt2 h1_le_sqrt_log zero_le_one (by positivity))
        (mul_le_mul hsqrt_M hsqrt_T (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      linarith
  obtain ⟨ε, hε, hnorm⟩ := exists_signVector_sum_norm_le v hv
  have hnorm_le := hnorm.trans hbound
  exact ⟨ε, hε, hnorm_le, fun i ↦ by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm (∑ j : Fin n, ε j • v j).ofLp i).trans hnorm_le⟩

/-- Spencer's Euclidean discrepancy bound via uniform Rademacher second-moment averaging:
for $1 \le n \le d$ and $\|v_j\|_2 \le 1$, there exists $\varepsilon \in \{-1, 1\}^n$ with
$\|\sum_j \varepsilon_j v_j\|_2 \le \sqrt{n}\sqrt{1 + \log(d / n)}$. -/
theorem exists_signVector_spencer_l2 (hn : 1 ≤ n) (hnd : n ≤ d)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (hv : ∀ j : Fin n, ‖v j‖ ≤ 1) :
    ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
      ‖∑ j : Fin n, ε j • v j‖ ≤ √(n : ℝ) * √(1 + Real.log ((d : ℝ) / (n : ℝ))) := by
  have horth : ∀ j k : Fin n,
      ∑ b : Fin n → Bool, Discrepancy.signVecOfBool b j * Discrepancy.signVecOfBool b k =
        if j = k then (2 : ℝ) ^ n else 0 := by
    intro j k; split_ifs with hjk
    · subst hjk
      simp_rw [show ∀ b : Fin n → Bool,
        Discrepancy.signVecOfBool b j * Discrepancy.signVecOfBool b j = 1 from fun b ↦ by
          cases hb : b j <;> simp [Discrepancy.signVecOfBool_apply, hb]]
      simp
    · let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun b i ↦ if i = j then !b i else b i
          invFun := fun b i ↦ if i = j then !b i else b i
          left_inv := fun b ↦ by ext i; by_cases h : i = j <;> simp [h]
          right_inv := fun b ↦ by ext i; by_cases h : i = j <;> simp [h] }
      have hsum_neg :
          ∑ b : Fin n → Bool, Discrepancy.signVecOfBool b j * Discrepancy.signVecOfBool b k =
            -(∑ b : Fin n → Bool,
              Discrepancy.signVecOfBool b j * Discrepancy.signVecOfBool b k) := by
        conv_lhs => rw [← Equiv.sum_comp flip]
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hj_flip : Discrepancy.signVecOfBool (flip b) j = -Discrepancy.signVecOfBool b j := by
          cases hb : b j <;> simp [flip, Discrepancy.signVecOfBool_apply, hb]
        rw [hj_flip, show Discrepancy.signVecOfBool (flip b) k = Discrepancy.signVecOfBool b k by
          simp [flip, Ne.symm hjk, Discrepancy.signVecOfBool_apply], neg_mul]
      linarith
  have hsum_sq : ∑ b : Fin n → Bool, ‖∑ j : Fin n, Discrepancy.signVecOfBool b j • v j‖ ^ 2 =
      (2 : ℝ) ^ n * ∑ j : Fin n, ‖v j‖ ^ 2 := by
    have hexpand : ∀ b : Fin n → Bool,
        ‖∑ j : Fin n, Discrepancy.signVecOfBool b j • v j‖ ^ 2 =
          ∑ j : Fin n, ∑ k : Fin n,
            (Discrepancy.signVecOfBool b j * Discrepancy.signVecOfBool b k) * ⟪v j, v k⟫_ℝ := by
      intro b; rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [inner_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_left, real_inner_smul_right]; ring
    simp_rw [hexpand]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm, show (∑ k : Fin n, ∑ b : Fin n → Bool,
          (Discrepancy.signVecOfBool b j * Discrepancy.signVecOfBool b k) * ⟪v j, v k⟫_ℝ) =
        ∑ k : Fin n, (∑ b : Fin n → Bool,
          Discrepancy.signVecOfBool b j * Discrepancy.signVecOfBool b k) * ⟪v j, v k⟫_ℝ from
      Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm, Finset.sum_eq_single j]
    · rw [horth, real_inner_self_eq_norm_sq]; simp
    · intro k _ hkj; rw [horth]; simp [hkj.symm]
    · intro hj_not; exact (hj_not (Finset.mem_univ j)).elim
  let R : ℝ := (n : ℝ) * (1 + Real.log ((d : ℝ) / (n : ℝ)))
  have hlog_nonneg : 0 ≤ Real.log ((d : ℝ) / (n : ℝ)) :=
    Real.log_nonneg ((one_le_div (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ))).mpr
      (by exact_mod_cast hnd))
  have hn_le_R : (n : ℝ) ≤ R := by dsimp [R]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hsum_v : ∑ j : Fin n, ‖v j‖ ^ 2 ≤ (n : ℝ) :=
    (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun j _ ↦ by
      nlinarith [hv j, norm_nonneg (v j)]).trans (by simp)
  have havg : ∑ b : Fin n → Bool, ‖∑ j : Fin n, Discrepancy.signVecOfBool b j • v j‖ ^ 2 ≤
      (2 : ℝ) ^ n * R :=
    hsum_sq ▸ mul_le_mul_of_nonneg_left (hsum_v.trans hn_le_R) (by positivity)
  obtain ⟨b, hb⟩ : ∃ b : Fin n → Bool,
      ‖∑ j : Fin n, Discrepancy.signVecOfBool b j • v j‖ ^ 2 ≤ R := by
    by_contra! hgt
    have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin n → Bool)))
      ⟨fun _ ↦ false, Finset.mem_univ _⟩ (fun b _ ↦ hgt b)
    linarith [show ∑ _b : Fin n → Bool, R = (2 : ℝ) ^ n * R by simp]
  refine ⟨Discrepancy.signVecOfBool b, Discrepancy.isSignVector_signVecOfBool b, ?_⟩
  rw [← Real.sqrt_mul (Nat.cast_nonneg n)]; exact Real.le_sqrt_of_sq_le hb

/-- Sharpness of $n \le d$ in Spencer's $\ell_2$ bound: even when $1 \le d$, $1 \le n$, and
$0 < 1 + \log(d / n)$, no universal $C$ bounds $\min_{\varepsilon \in \{-1, 1\}^n}
\|\sum_j \varepsilon_j v_j\|_2$ by $C \sqrt{n}\sqrt{1 + \log(d / n)}$ when $\|v_j\|_2 \le 1$. -/
theorem not_exists_universal_const_spencer_l2_unrestricted :
    ¬ ∃ C : ℝ, ∀ (d n : ℕ), 1 ≤ d → 1 ≤ n →
      0 < 1 + Real.log ((d : ℝ) / (n : ℝ)) →
      ∀ v : Fin n → EuclideanSpace ℝ (Fin d), (∀ j : Fin n, ‖v j‖ ≤ 1) →
      ∃ ε : Fin n → ℝ, Discrepancy.IsSignVector ε ∧
        ‖∑ j : Fin n, ε j • v j‖ ≤
          C * √(n : ℝ) * √(1 + Real.log ((d : ℝ) / (n : ℝ))) := by
  rintro ⟨C, hC⟩; let M : ℝ := max 0 C; let d : ℕ := max 2 (Nat.floor (M ^ 2) + 1)
  have hd2 : 2 ≤ d := le_max_left _ _; have hd_le : Nat.floor (M ^ 2) + 1 ≤ d := le_max_right _ _
  have hd_gt : M ^ 2 < (d : ℝ) :=
    (Nat.lt_floor_add_one (M ^ 2)).trans_le (by simpa using (Nat.cast_le (α := ℝ)).mpr hd_le)
  let x : ℝ := (d : ℝ) * Real.exp 1; let n : ℕ := Nat.ceil x - 1
  have hx_ge : ((d + 2 : ℕ) : ℝ) ≤ x := by
    dsimp [x]; push_cast; nlinarith [Real.add_one_le_exp (1 : ℝ),
      (by simpa using (Nat.cast_le (α := ℝ)).mpr hd2 : (2 : ℝ) ≤ d)]
  have hc_ge : d + 2 ≤ Nat.ceil x := Nat.cast_le.mp (hx_ge.trans (Nat.le_ceil x))
  have hdn : d ≤ n := by omega
  have hn_succ : (n : ℝ) + 1 = (Nat.ceil x : ℝ) := by
    exact_mod_cast (show n + 1 = Nat.ceil x by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hlog_eq : 1 + Real.log ((d : ℝ) / (n : ℝ)) = Real.log (x / (n : ℝ)) := by
    rw [show x / (n : ℝ) = Real.exp 1 * ((d : ℝ) / (n : ℝ)) by dsimp [x]; ring,
      Real.log_mul (Real.exp_pos 1).ne' (div_pos hd_pos hn_pos).ne', Real.log_exp]
  have hlog_pos : 0 < 1 + Real.log ((d : ℝ) / (n : ℝ)) := hlog_eq ▸ Real.log_pos
    ((one_lt_div hn_pos).mpr (by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ x), hn_succ]))
  have hlog_le : 1 + Real.log ((d : ℝ) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
    rw [hlog_eq, Real.log_le_iff_le_exp (div_pos (by positivity) hn_pos)]
    refine (div_le_div_of_nonneg_right (hn_succ ▸ Nat.le_ceil x) hn_pos.le).trans ?_
    rw [show ((n : ℝ) + 1) / (n : ℝ) = 1 / (n : ℝ) + 1 by field_simp; ring]
    exact Real.add_one_le_exp _
  let v : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ if h : j.1 < d then EuclideanSpace.single ⟨j.1, h⟩ 1 else 0
  obtain ⟨ε, hε, hnorm⟩ := hC d n (by omega) (by omega) hlog_pos v
    (fun j ↦ by dsimp [v]; split_ifs <;> simp)
  have hsqrt_le : √(n : ℝ) * √(1 + Real.log ((d : ℝ) / (n : ℝ))) ≤ 1 := by
    rw [← Real.sqrt_mul hn_pos.le, Real.sqrt_le_one]
    exact (mul_le_mul_of_nonneg_left hlog_le hn_pos.le).trans_eq (mul_one_div_cancel hn_pos.ne')
  have hCM : ‖∑ j : Fin n, ε j • v j‖ ≤ M := hnorm.trans <| by
    rw [mul_assoc]; exact (mul_le_mul_of_nonneg_right (le_max_right 0 C) (by positivity)).trans
      (mul_le_of_le_one_right (le_max_left 0 C) hsqrt_le)
  have hcoord : ∀ i : Fin d, (∑ j : Fin n, ε j • v j).ofLp i = ε ⟨i.1, i.2.trans_le hdn⟩ :=
    fun i ↦ by
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single ⟨i.1, i.2.trans_le hdn⟩ (fun j _ hji ↦ ?_)
        (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
      · simp [v, i.2]
      · dsimp [v]; split_ifs with h
        · simp [show i ≠ ⟨j.1, h⟩ from fun heq ↦ hji (Fin.ext (congr_arg Fin.val heq).symm)]
        · simp
  have hnorm_sq : ‖∑ j : Fin n, ε j • v j‖ ^ 2 = (d : ℝ) := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp [Real.norm_eq_abs, hcoord, Discrepancy.isSignVector_iff_abs_eq_one.mp hε]
  nlinarith [norm_nonneg (∑ j : Fin n, ε j • v j), le_max_left 0 C]

/-- Concrete non-orthogonal $3 \times 4$ Komlós matrix with irrational and fractional entries. -/
noncomputable def komlosWitnessMatrix : Matrix (Fin 3) (Fin 4) ℝ :=
  ![![√2 / 2, 1 / 3, -1 / 2, 2 / 3],
    ![1 / 2, √3 / 3, √2 / 3, -1 / 3],
    ![1 / 2, 1 / 3, 1 / 2, √3 / 3]]

/-- Explicit definitional formula for `komlosWitnessMatrix`. -/
theorem komlosWitnessMatrix_def : komlosWitnessMatrix =
    ![![√2 / 2, 1 / 3, -1 / 2, 2 / 3],
      ![1 / 2, √3 / 3, √2 / 3, -1 / 3],
      ![1 / 2, 1 / 3, 1 / 2, √3 / 3]] := rfl

/-- Non-degenerate intended-domain verification: `komlosWitnessMatrix` ($d = 3, n = 4$) has
non-orthogonal columns, satisfies `IsKomlosMatrix`, and inhabits the discrepancy bound. -/
theorem isKomlosMatrix_komlosWitnessMatrix :
    IsKomlosMatrix komlosWitnessMatrix ∧
      ⟪matrixCol komlosWitnessMatrix 0, matrixCol komlosWitnessMatrix 1⟫_ℝ ≠ 0 ∧
      ∃ ε : Fin 4 → ℝ, Discrepancy.IsSignVector ε ∧
        ‖komlosWitnessMatrix.mulVec ε‖ ≤
          2 * max 1
            (√(2 * ∫ ω, maxCoordProxy
                (fun i ↦ gswProxy komlosWitnessMatrix ω (EuclideanSpace.single i 1))
                ∂(gswMeasure komlosWitnessMatrix)) *
              √(Real.log (∫ ω, (gswNontrivialSteps komlosWitnessMatrix ω : ℝ)
                ∂(gswMeasure komlosWitnessMatrix)))) := by
  have hM : IsKomlosMatrix komlosWitnessMatrix := by
    rw [isKomlosMatrix_iff_sum_sq_le_one]; intro j
    fin_cases j <;> simp [komlosWitnessMatrix, Fin.sum_univ_three, div_pow] <;> norm_num
  refine ⟨hM, ?_, exists_signVector_mulVec_norm_le hM⟩
  rw [matrixCol_def, matrixCol_def, PiLp.inner_apply, Fin.sum_univ_three]
  change 1 / 3 * (√2 / 2) + √3 / 3 * (1 / 2) + 1 / 3 * (1 / 2) ≠ 0
  have h2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

end Papers.arxiv_2404_03534
