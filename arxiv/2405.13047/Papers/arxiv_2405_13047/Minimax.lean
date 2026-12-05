module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Yi C. Huang, "A one-line proof of a minimax theorem (for a notion of curvature on finite
   graphs)", arXiv:2405.13047v1, https://arxiv.org/abs/2405.13047v1. Original paper copyright
   (c) 2024 Yi C. Huang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Papers.arxiv_2405_13047.GraphExamples
public import Papers.arxiv_2405_13047.OneLineChain

/-!
# Steinerberger–Huang Distance-Matrix Minimax Theorem and Signed-Curvature Extension

This module establishes the probability-measure formulations, exact von Neumann saddle-point
minimax equalities, and concrete finite connected graph witnesses for Yi C. Huang, *A one-line
proof of a minimax theorem (for a notion of curvature on finite graphs)* (`arXiv:2405.13047v1`,
https://arxiv.org/abs/2405.13047v1):

1. **Connected-graph metric properties (`SimpleGraph`)**: on a connected graph `G`, coerced
   distances `(G.dist u v : ℕ∞)` agree with `G.edist u v`, `0 < G.distanceMatrix ℝ u v ↔ u ≠ v`,
   and `G.distanceMatrix ℝ` satisfies `Connected.distanceMatrix_triangle`.
2. **`PMF V` bounds and saddle-point equalities (`PMF`, `Matrix`, `SimpleGraph`, `Metric`)**:
   binder-minimal `⨅` / `⨆` two-sided minimax bounds under `w ≥ 0` and signed-curvature upper
   bounds without any sign hypothesis on `w` (requiring neither `[Nonempty V]` nor
   `[DecidableEq V]`), `Finset.inf'` / `Finset.sup'` and `G.Connected` counterparts, Huang's
   one-line chain on `PMF V`, `Matrix.equilibriumPMF`, and exact von Neumann minimax identities
   `⨆ P, ⨅ u, ∑ v, d(u, v) P(v) = |V| / ‖w‖₁ = ⨅ P, ⨆ u, ∑ v, d(u, v) P(v)`.
3. **Measure-theoretic probability-measure formulations (`SimpleGraph`, `Metric`)**: singleton-mass
   sum (`∑ v, d(u, v) * P.real {v}`) and Bochner-integral (`∫ v, d(u, v) ∂P`) versions of the
   one-line chain, two-sided minimax bounds, and signed-curvature upper bounds for arbitrary
   `(P : MeasureTheory.Measure V) [MeasureTheory.IsProbabilityMeasure P]`.
4. **Headline non-vacuity and hypothesis-sharpness witnesses (`SimpleGraph`)**: concrete `PMF`
   distributions and benchmark theorems on `houseFinFive` (`5 / 8 < 7 / 6 < 3 / 2`), `pathFinThree`
   (`min_i w_i = 0`, `1 / 2 < 1 < 3 / 2`), and `starFinFour` (`min_i w_i = -4 / 3 < 0`, universal
   `3 / 4` upper bound and lower-bound refutation at `starFinFourLeafPMF`).

## Main declarations

- **Connected-graph metric (`SimpleGraph`)**: `SimpleGraph.Connected.coe_dist_eq_edist`,
  `SimpleGraph.Connected.distanceMatrix_pos_iff`, `SimpleGraph.Connected.distanceMatrix_triangle`.
- **`PMF V` & equilibrium saddle point (`PMF`, `Matrix`)**: `PMF.toReal_nonneg`, `PMF.sum_toReal`,
  `PMF.nonempty`, `PMF.sum_ofReal_of_nonneg`, `Matrix.bddAbove_range_ciInf_sum_pmf`,
  `Matrix.bddBelow_range_ciSup_sum_pmf`, `Matrix.equilibriumPMF`,
  `Matrix.sum_mul_equilibriumPMF_toReal`, `Matrix.isMaxOn_ciInf_sum_equilibriumPMF`,
  `Matrix.isMinOn_ciSup_sum_equilibriumPMF`, `Matrix.ciSup_ciInf_sum_pmf_eq`,
  `Matrix.ciInf_ciSup_sum_pmf_eq`, `Matrix.ciSup_ciInf_eq_ciInf_ciSup_sum_pmf`.
- **`PMF V` graph & metric minimax (`SimpleGraph`, `Metric`)**:
  `SimpleGraph.ciInf_sum_dist_pmf_le_card_div_norm_le_ciSup`,
  `SimpleGraph.ciInf_sum_dist_pmf_le_card_div_sum_abs_le_ciSup`,
  `SimpleGraph.card_div_norm_le_ciSup_sum_dist_pmf`,
  `SimpleGraph.card_div_sum_abs_le_ciSup_sum_dist_pmf`,
  `SimpleGraph.inf'_sum_dist_pmf_le_card_div_norm_le_sup'`,
  `SimpleGraph.inf'_sum_dist_pmf_le_card_div_norm_le_sup'_of_nonneg_inf'`,
  `SimpleGraph.one_line_minimax_chain_pmf`, `SimpleGraph.card_div_norm_le_sup'_sum_dist_pmf`,
  `SimpleGraph.Connected.inf'_sum_dist_pmf_le_card_div_norm_le_sup'`,
  `SimpleGraph.Connected.one_line_minimax_chain_pmf`,
  `SimpleGraph.Connected.card_div_norm_le_sup'_sum_dist_pmf`,
  `SimpleGraph.ciSup_ciInf_sum_dist_pmf_eq`, `SimpleGraph.ciInf_ciSup_sum_dist_pmf_eq`,
  `Metric.ciInf_sum_dist_pmf_le_card_div_norm_le_ciSup`,
  `Metric.inf'_sum_dist_pmf_le_card_div_norm_le_sup'`, `Metric.one_line_minimax_chain_pmf`,
  `Metric.card_div_norm_le_ciSup_sum_dist_pmf`, `Metric.ciSup_ciInf_sum_dist_pmf_eq`,
  `Metric.ciInf_ciSup_sum_dist_pmf_eq`.
- **`Measure V` (`SimpleGraph`, `Metric`)**: `SimpleGraph.integral_dist_eq_sum_mul_real`,
  `SimpleGraph.ciInf_sum_dist_measureReal_le_card_div_norm_le_ciSup`,
  `SimpleGraph.card_div_norm_le_ciSup_sum_dist_measureReal`,
  `SimpleGraph.ciInf_integral_dist_le_card_div_norm_le_ciSup`,
  `SimpleGraph.card_div_norm_le_ciSup_integral_dist`,
  `SimpleGraph.inf'_sum_dist_measureReal_le_card_div_norm_le_sup'`,
  `SimpleGraph.inf'_sum_dist_measureReal_le_card_div_norm_le_sup'_of_inf'`,
  `SimpleGraph.one_line_minimax_chain_measureReal`,
  `SimpleGraph.card_div_norm_le_sup'_sum_dist_measureReal`,
  `SimpleGraph.inf'_integral_dist_le_card_div_norm_le_sup'`,
  `SimpleGraph.inf'_integral_dist_le_card_div_norm_le_sup'_of_nonneg_inf'`,
  `SimpleGraph.one_line_minimax_chain_integral`, `SimpleGraph.card_div_norm_le_sup'_integral_dist`,
  `SimpleGraph.Connected.inf'_integral_dist_le_card_div_norm_le_sup'`,
  `SimpleGraph.Connected.one_line_minimax_chain_integral`,
  `SimpleGraph.Connected.card_div_norm_le_sup'_integral_dist`,
  `Metric.integral_dist_eq_sum_mul_real`, `Metric.ciInf_integral_dist_le_card_div_norm_le_ciSup`,
  `Metric.card_div_norm_le_ciSup_integral_dist`, `Metric.one_line_minimax_chain_integral`.
- **Concrete graph witnesses (`SimpleGraph`)**: `SimpleGraph.houseFinFivePMF`,
  `SimpleGraph.pathFinThreePMF`, `SimpleGraph.starFinFourLeafPMF`,
  `SimpleGraph.houseFinFive_minimax_witness`, `SimpleGraph.pathFinThree_boundary_minimax_witness`,
  `SimpleGraph.starFinFour_signed_upper_bound_and_sharpness`.

## Source correspondence

Corresponds to `Hua-SteinerMinMax.ltx` (`arXiv:2405.13047v1`,
lines 332–342):
- Lines 332–335 (`D = (d(v_i, v_j))`, `D w = n · 1`): `SimpleGraph.Connected.coe_dist_eq_edist`,
  `SimpleGraph.Connected.distanceMatrix_pos_iff`, `SimpleGraph.Connected.distanceMatrix_triangle`.
- Lines 337–339 (`A ≤ n / ‖w‖_{ℓ¹} ≤ B` under `min_i w_i ≥ 0`, von Neumann minimax value):
  `SimpleGraph.ciInf_sum_dist_pmf_le_card_div_norm_le_ciSup`,
  `SimpleGraph.ciSup_ciInf_sum_dist_pmf_eq`, `SimpleGraph.ciInf_ciSup_sum_dist_pmf_eq`,
  `SimpleGraph.ciInf_integral_dist_le_card_div_norm_le_ciSup`, and `Metric` counterparts.
- Line 341 (`n = (n · 1, P) = (D w, P) = (w, D P) ∈ [A ‖w‖_{ℓ¹}, B ‖w‖_{ℓ¹}]`):
  `SimpleGraph.one_line_minimax_chain_pmf`, `SimpleGraph.one_line_minimax_chain_integral`.
- Line 342 (signed upper bound and sharpness of `min_i w_i ≥ 0`):
  `SimpleGraph.card_div_norm_le_ciSup_sum_dist_pmf`,
  `SimpleGraph.starFinFour_signed_upper_bound_and_sharpness`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Papers.arxiv_2405_13047

/-! ### 1. Connected Graph Metric Properties -/

namespace SimpleGraph

/-- In a connected simple graph `G`, `(G.dist u v : ℕ∞) = G.edist u v` for all `u, v : V`. -/
theorem Connected.coe_dist_eq_edist {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (u v : V) :
    (G.dist u v : ℕ∞) = G.edist u v := (hG u v).coe_dist_eq_edist

/-- In a connected simple graph `G`, `0 < G.distanceMatrix ℝ u v ↔ u ≠ v`. -/
theorem Connected.distanceMatrix_pos_iff {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (u v : V) : 0 < G.distanceMatrix ℝ u v ↔ u ≠ v := by
  rw [SimpleGraph.distanceMatrix_apply, Nat.cast_pos, Nat.pos_iff_ne_zero, ne_eq,
    hG.dist_eq_zero_iff]

/-- Triangle inequality for `G.distanceMatrix ℝ` on a connected simple graph `G`. -/
theorem Connected.distanceMatrix_triangle {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (u v z : V) : G.distanceMatrix ℝ u z ≤ G.distanceMatrix ℝ u v + G.distanceMatrix ℝ v z := by
  simp only [SimpleGraph.distanceMatrix_apply, ← Nat.cast_add]
  exact Nat.cast_le.mpr hG.dist_triangle
end SimpleGraph

/-! ### 2. `PMF V` Helpers and Matrix Equilibrium Saddle-Point Theory -/

namespace PMF

/-- Every real point mass `(P v).toReal` of `P : PMF V` is nonnegative. -/
theorem toReal_nonneg {V : Type*} (P : PMF V) (v : V) : 0 ≤ (P v).toReal := ENNReal.toReal_nonneg

/-- On a finite type `V`, the real point masses `(P v).toReal` of `P : PMF V` sum to `1`. -/
theorem sum_toReal {V : Type*} [Fintype V] (P : PMF V) : ∑ v : V, (P v).toReal = 1 := by
  have hsum : ∑ v : V, P v = 1 :=
    (tsum_eq_sum fun v hv ↦ absurd (Finset.mem_univ v) hv).symm.trans P.tsum_coe
  rw [← ENNReal.toReal_sum (fun v _ ↦ P.apply_ne_top v), hsum, ENNReal.toReal_one]

/-- Any type admitting a probability mass function `P : PMF V` is nonempty. -/
theorem nonempty {V : Type*} (P : PMF V) : Nonempty V := P.support_nonempty.nonempty

/-- For nonnegative `p : V → ℝ` summing to `1` on `[Fintype V]`, `∑ v, ENNReal.ofReal (p v) = 1`. -/
theorem sum_ofReal_of_nonneg {V : Type*} [Fintype V] {p : V → ℝ} (hp_nonneg : ∀ v, 0 ≤ p v)
    (hp_sum : ∑ v : V, p v = 1) : ∑ v : V, ENNReal.ofReal (p v) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ hp_nonneg v), hp_sum, ENNReal.ofReal_one]
end PMF

namespace Matrix

section GeneralPMF
variable {V : Type*} [Fintype V]

private lemma ciInf_sum_pmf_le_card_div_norm_le_ciSup {D : Matrix V V ℝ} (hD_symm : D.IsSymm)
    {w : V → ℝ} (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) (P : PMF V) :
    (⨅ u : V, ∑ v : V, D u v * (P v).toReal) ≤ (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤ (⨆ u : V, ∑ v : V, D u v * (P v).toReal) := by
  have : Nonempty V := PMF.nonempty P
  rw [← inf'_univ_eq_ciInf, ← sup'_univ_eq_ciSup]
  exact inf'_mulVec_le_card_div_norm_le_sup'_mulVec hD_symm hw hw_nonneg (PMF.sum_toReal P)

private lemma card_div_norm_le_ciSup_sum_pmf {D : Matrix V V ℝ} (hD_symm : D.IsSymm)
    (hD_nonneg : ∀ u v, 0 ≤ D u v) {w : V → ℝ} (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1)
    (P : PMF V) :
    (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤ ⨆ u : V, ∑ v : V, D u v * (P v).toReal := by
  have : Nonempty V := PMF.nonempty P
  rw [← sup'_univ_eq_ciSup]
  exact card_div_norm_toLp_one_le_sup'_mulVec hD_symm hD_nonneg hw
    (PMF.toReal_nonneg P) (PMF.sum_toReal P)

/-- The range of `P ↦ ⨅ u, ∑ v, D u v * (P v).toReal` over `PMF V` is bounded above. -/
theorem bddAbove_range_ciInf_sum_pmf {D : Matrix V V ℝ} (hD_symm : D.IsSymm) {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    BddAbove (Set.range fun P : PMF V ↦ ⨅ u : V, ∑ v : V, D u v * (P v).toReal) :=
  ⟨(Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖, by
    rintro _ ⟨P, rfl⟩; exact (ciInf_sum_pmf_le_card_div_norm_le_ciSup hD_symm hw hw_nonneg P).1⟩

/-- The range of `P ↦ ⨆ u, ∑ v, D u v * (P v).toReal` over `PMF V` is bounded below. -/
theorem bddBelow_range_ciSup_sum_pmf {D : Matrix V V ℝ} (hD_symm : D.IsSymm) {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    BddBelow (Set.range fun P : PMF V ↦ ⨆ u : V, ∑ v : V, D u v * (P v).toReal) :=
  ⟨(Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖, by
    rintro _ ⟨P, rfl⟩; exact (ciInf_sum_pmf_le_card_div_norm_le_ciSup hD_symm hw hw_nonneg P).2⟩

section NonemptyPMF
variable [Nonempty V]

private lemma inf'_sum_pmf_le_card_div_norm_le_sup' {D : Matrix V V ℝ} (hD_symm : D.IsSymm)
    {w : V → ℝ} (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) (P : PMF V) :
    Finset.univ.inf' Finset.univ_nonempty (fun u : V ↦ ∑ v : V, D u v * (P v).toReal) ≤
        (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧ (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ ∑ v : V, D u v * (P v).toReal) :=
  inf'_mulVec_le_card_div_norm_le_sup'_mulVec hD_symm hw hw_nonneg (PMF.sum_toReal P)

private lemma one_line_minimax_chain_pmf {D : Matrix V V ℝ} (hD_symm : D.IsSymm) {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) (P : PMF V) :
    (Fintype.card V : ℝ) = ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ (fun v ↦ (P v).toReal) ∧
      ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ (fun v ↦ (P v).toReal) =
        (D *ᵥ w) ⬝ᵥ (fun v ↦ (P v).toReal) ∧
      (D *ᵥ w) ⬝ᵥ (fun v ↦ (P v).toReal) = w ⬝ᵥ (D *ᵥ fun v ↦ (P v).toReal) ∧
      w ⬝ᵥ (D *ᵥ fun v ↦ (P v).toReal) ∈ Set.Icc (Finset.univ.inf' Finset.univ_nonempty
          (fun u : V ↦ ∑ v : V, D u v * (P v).toReal) * ‖WithLp.toLp 1 w‖)
        (Finset.univ.sup' Finset.univ_nonempty
          (fun u : V ↦ ∑ v : V, D u v * (P v).toReal) * ‖WithLp.toLp 1 w‖) :=
  one_line_minimax_chain hD_symm hw hw_nonneg (PMF.sum_toReal P)

private lemma card_div_norm_le_sup'_sum_pmf {D : Matrix V V ℝ} (hD_symm : D.IsSymm)
    (hD_nonneg : ∀ u v, 0 ≤ D u v) {w : V → ℝ} (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1)
    (P : PMF V) : (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ ∑ v : V, D u v * (P v).toReal) :=
  card_div_norm_toLp_one_le_sup'_mulVec hD_symm hD_nonneg hw
    (PMF.toReal_nonneg P) (PMF.sum_toReal P)

/-- Normalized equilibrium `PMF V` associated with a nonnegative solution `w` of
`D *ᵥ w = (Fintype.card V : ℝ) • 1` on a nonempty finite type `V`. -/
noncomputable def equilibriumPMF {D : Matrix V V ℝ} {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) : PMF V :=
  PMF.ofFintype (fun v ↦ ENNReal.ofReal (equilibriumDist w v))
    (PMF.sum_ofReal_of_nonneg (equilibriumDist_nonneg hw_nonneg) (sum_equilibriumDist hw hw_nonneg))

/-- Definitional unfolding of `Matrix.equilibriumPMF`. -/
theorem equilibriumPMF_def {D : Matrix V V ℝ} {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    equilibriumPMF hw hw_nonneg = PMF.ofFintype (fun v ↦ ENNReal.ofReal (equilibriumDist w v))
      (PMF.sum_ofReal_of_nonneg (equilibriumDist_nonneg hw_nonneg)
        (sum_equilibriumDist hw hw_nonneg)) := rfl

@[simp, grind =] theorem equilibriumPMF_toReal {D : Matrix V V ℝ} {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) (v : V) :
    (equilibriumPMF hw hw_nonneg v).toReal = equilibriumDist w v :=
  ENNReal.toReal_ofReal (equilibriumDist_nonneg hw_nonneg v)

/-- Constant-potential identity under `Matrix.equilibriumPMF`: every row sum equals `|V| / ‖w‖₁`. -/
theorem sum_mul_equilibriumPMF_toReal {D : Matrix V V ℝ} {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) (u : V) :
    ∑ v : V, D u v * (equilibriumPMF hw hw_nonneg v).toReal =
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ := by
  simp only [equilibriumPMF_toReal]; exact mulVec_equilibriumDist_apply hw u

private lemma ciInf_sum_equilibriumPMF {D : Matrix V V ℝ} {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    (⨅ u : V, ∑ v : V, D u v * (equilibriumPMF hw hw_nonneg v).toReal) =
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ := by
  simp only [sum_mul_equilibriumPMF_toReal hw hw_nonneg, ciInf_const]

private lemma ciSup_sum_equilibriumPMF {D : Matrix V V ℝ} {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    (⨆ u : V, ∑ v : V, D u v * (equilibriumPMF hw hw_nonneg v).toReal) =
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ := by
  simp only [sum_mul_equilibriumPMF_toReal hw hw_nonneg, ciSup_const]

/-- `Matrix.equilibriumPMF` maximizes `P ↦ ⨅ u, ∑ v, D u v * (P v).toReal` on `Set.univ`. -/
theorem isMaxOn_ciInf_sum_equilibriumPMF {D : Matrix V V ℝ} (hD_symm : D.IsSymm) {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    IsMaxOn (fun P : PMF V ↦ ⨅ u : V, ∑ v : V, D u v * (P v).toReal)
      Set.univ (equilibriumPMF hw hw_nonneg) := by
  rw [isMaxOn_univ_iff]; intro P; rw [ciInf_sum_equilibriumPMF hw hw_nonneg]
  exact (ciInf_sum_pmf_le_card_div_norm_le_ciSup hD_symm hw hw_nonneg P).1

/-- `Matrix.equilibriumPMF` minimizes `P ↦ ⨆ u, ∑ v, D u v * (P v).toReal` on `Set.univ`. -/
theorem isMinOn_ciSup_sum_equilibriumPMF {D : Matrix V V ℝ} (hD_symm : D.IsSymm) {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    IsMinOn (fun P : PMF V ↦ ⨆ u : V, ∑ v : V, D u v * (P v).toReal)
      Set.univ (equilibriumPMF hw hw_nonneg) := by
  rw [isMinOn_univ_iff]; intro P; rw [ciSup_sum_equilibriumPMF hw hw_nonneg]
  exact (ciInf_sum_pmf_le_card_div_norm_le_ciSup hD_symm hw hw_nonneg P).2

/-- Exact maximin value identity `⨆ P : PMF V, ⨅ u, ∑ v, D u v * (P v).toReal = |V| / ‖w‖₁`. -/
theorem ciSup_ciInf_sum_pmf_eq {D : Matrix V V ℝ} (hD_symm : D.IsSymm) {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    (⨆ P : PMF V, ⨅ u : V, ∑ v : V, D u v * (P v).toReal) =
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ := by
  have : Nonempty (PMF V) := ⟨equilibriumPMF hw hw_nonneg⟩
  refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt
    (fun P ↦ (ciInf_sum_pmf_le_card_div_norm_le_ciSup hD_symm hw hw_nonneg P).1) fun b hb ↦
      ⟨equilibriumPMF hw hw_nonneg, hb.trans_eq (ciInf_sum_equilibriumPMF hw hw_nonneg).symm⟩

/-- Exact minimax value identity `⨅ P : PMF V, ⨆ u, ∑ v, D u v * (P v).toReal = |V| / ‖w‖₁`. -/
theorem ciInf_ciSup_sum_pmf_eq {D : Matrix V V ℝ} (hD_symm : D.IsSymm) {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    (⨅ P : PMF V, ⨆ u : V, ∑ v : V, D u v * (P v).toReal) =
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ := by
  have : Nonempty (PMF V) := ⟨equilibriumPMF hw hw_nonneg⟩
  refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
    (fun P ↦ (ciInf_sum_pmf_le_card_div_norm_le_ciSup hD_symm hw hw_nonneg P).2) fun b hb ↦
      ⟨equilibriumPMF hw hw_nonneg, (ciSup_sum_equilibriumPMF hw hw_nonneg).trans_lt hb⟩

/-- Exact von Neumann maximin-equals-minimax saddle-point identity over `PMF V`. -/
theorem ciSup_ciInf_eq_ciInf_ciSup_sum_pmf {D : Matrix V V ℝ} (hD_symm : D.IsSymm) {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    (⨆ P : PMF V, ⨅ u : V, ∑ v : V, D u v * (P v).toReal) =
      (⨅ P : PMF V, ⨆ u : V, ∑ v : V, D u v * (P v).toReal) :=
  (ciSup_ciInf_sum_pmf_eq hD_symm hw hw_nonneg).trans
    (ciInf_ciSup_sum_pmf_eq hD_symm hw hw_nonneg).symm
end NonemptyPMF
end GeneralPMF
end Matrix

/-! ### 3. `PMF V` and `Measure V` Minimax Formulations on Graphs and Metric Spaces -/

private lemma toPMF_toReal_eq_measureReal {V : Type*} [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (P : Measure V) [IsProbabilityMeasure P] (v : V) :
    (P.toPMF v).toReal = P.real {v} := by rw [Measure.toPMF_apply, measureReal_def]

private lemma integral_eq_sum_mul_measureReal {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (P : Measure V) [IsProbabilityMeasure P] (f : V → ℝ) :
    (∫ v, f v ∂P) = ∑ v : V, f v * P.real {v} := by
  rw [integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [smul_eq_mul, mul_comm]

namespace SimpleGraph

section GraphPMF
variable {V : Type*} [Fintype V]

private lemma sum_dist_mul_eq_distanceMatrix_mulVec (G : SimpleGraph V) (f : V → ℝ) :
    (fun u : V ↦ ∑ v : V, (G.dist u v : ℝ) * f v) = G.distanceMatrix ℝ *ᵥ f := by
  ext u; simp only [Matrix.mulVec, dotProduct, SimpleGraph.distanceMatrix_apply]

/-- Steinerberger–Huang two-sided minimax inequality for a finite simple graph `G` with `w ≥ 0`
satisfying `G.distanceMatrix ℝ *ᵥ w = |V| • 1` against any `P : PMF V` (zero `[Nonempty V]` or
`[DecidableEq V]` binders). -/
theorem ciInf_sum_dist_pmf_le_card_div_norm_le_ciSup (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1)
    (hw_nonneg : ∀ v, 0 ≤ w v) (P : PMF V) : (⨅ u : V, ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) ≤
        (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧ (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
        (⨆ u : V, ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) := by
  simpa only [SimpleGraph.distanceMatrix_apply] using
    Matrix.ciInf_sum_pmf_le_card_div_norm_le_ciSup (G.isSymm_distanceMatrix ℝ) hw hw_nonneg P

/-- Coordinate-sum `∑ v, |w v|` form of `ciInf_sum_dist_pmf_le_card_div_norm_le_ciSup`. -/
theorem ciInf_sum_dist_pmf_le_card_div_sum_abs_le_ciSup (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1)
    (hw_nonneg : ∀ v, 0 ≤ w v) (P : PMF V) : (⨅ u : V, ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) ≤
        (Fintype.card V : ℝ) / (∑ v : V, |w v|) ∧ (Fintype.card V : ℝ) / (∑ v : V, |w v|) ≤
        (⨆ u : V, ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) := by
  rw [← norm_toLp_one_eq_sum_abs]
  exact ciInf_sum_dist_pmf_le_card_div_norm_le_ciSup G hw hw_nonneg P

/-- Signed-curvature upper bound on a finite simple graph `G` without any sign condition on `w`. -/
theorem card_div_norm_le_ciSup_sum_dist_pmf (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (P : PMF V) :
    (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
      (⨆ u : V, ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) := by
  simpa only [SimpleGraph.distanceMatrix_apply] using
    Matrix.card_div_norm_le_ciSup_sum_pmf (G.isSymm_distanceMatrix ℝ) G.distanceMatrix_nonneg hw P

/-- Coordinate-sum `∑ v, |w v|` form of `SimpleGraph.card_div_norm_le_ciSup_sum_dist_pmf`. -/
theorem card_div_sum_abs_le_ciSup_sum_dist_pmf (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (P : PMF V) :
    (Fintype.card V : ℝ) / (∑ v : V, |w v|) ≤
      (⨆ u : V, ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) := by
  rw [← norm_toLp_one_eq_sum_abs]; exact card_div_norm_le_ciSup_sum_dist_pmf G hw P

section NonemptyGraphPMF
variable [Nonempty V]

/-- `Finset.inf'` / `Finset.sup'` two-sided minimax bound on `[Nonempty V]` for `P : PMF V`. -/
theorem inf'_sum_dist_pmf_le_card_div_norm_le_sup' (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : PMF V) :
    Finset.univ.inf' Finset.univ_nonempty (fun u : V ↦ ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) ≤
        (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun u : V ↦ ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) := by
  simpa only [SimpleGraph.distanceMatrix_apply] using
    Matrix.inf'_sum_pmf_le_card_div_norm_le_sup' (G.isSymm_distanceMatrix ℝ) hw hw_nonneg P

/-- Form of `SimpleGraph.inf'_sum_dist_pmf_le_card_div_norm_le_sup'` under `0 ≤ inf' univ w`. -/
theorem inf'_sum_dist_pmf_le_card_div_norm_le_sup'_of_nonneg_inf' (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1)
    (hw_min : 0 ≤ Finset.univ.inf' Finset.univ_nonempty w) (P : PMF V) :
    Finset.univ.inf' Finset.univ_nonempty (fun u : V ↦ ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) ≤
        (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun u : V ↦ ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) :=
  inf'_sum_dist_pmf_le_card_div_norm_le_sup' G hw (nonneg_inf'_univ_iff.mp hw_min) P

/-- Huang's four-part one-line inner-product chain on `[Nonempty V]` for `P : PMF V`. -/
theorem one_line_minimax_chain_pmf (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : PMF V) :
    (Fintype.card V : ℝ) = ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ (fun v ↦ (P v).toReal) ∧
      ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ (fun v ↦ (P v).toReal) =
        (G.distanceMatrix ℝ *ᵥ w) ⬝ᵥ (fun v ↦ (P v).toReal) ∧
      (G.distanceMatrix ℝ *ᵥ w) ⬝ᵥ (fun v ↦ (P v).toReal) =
        w ⬝ᵥ (G.distanceMatrix ℝ *ᵥ fun v ↦ (P v).toReal) ∧
      w ⬝ᵥ (G.distanceMatrix ℝ *ᵥ fun v ↦ (P v).toReal) ∈ Set.Icc
        (Finset.univ.inf' Finset.univ_nonempty
          (fun u : V ↦ ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) * ‖WithLp.toLp 1 w‖)
        (Finset.univ.sup' Finset.univ_nonempty
          (fun u : V ↦ ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) * ‖WithLp.toLp 1 w‖) := by
  simpa only [SimpleGraph.distanceMatrix_apply] using
    Matrix.one_line_minimax_chain_pmf (G.isSymm_distanceMatrix ℝ) hw hw_nonneg P

/-- Signed-curvature `Finset.sup'` upper bound on `[Nonempty V]` for `P : PMF V`. -/
theorem card_div_norm_le_sup'_sum_dist_pmf (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (P : PMF V) :
    (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun u : V ↦ ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) := by
  simpa only [SimpleGraph.distanceMatrix_apply] using
    Matrix.card_div_norm_le_sup'_sum_pmf (G.isSymm_distanceMatrix ℝ) G.distanceMatrix_nonneg hw P

/-- `Matrix.equilibriumPMF` maximizes the minimum expected distance on `PMF V`. -/
theorem isMaxOn_ciInf_sum_dist_equilibriumPMF (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    IsMaxOn (fun P : PMF V ↦ ⨅ u : V, ∑ v : V, (G.dist u v : ℝ) * (P v).toReal)
      Set.univ (Matrix.equilibriumPMF hw hw_nonneg) := by
  simpa only [SimpleGraph.distanceMatrix_apply] using
    Matrix.isMaxOn_ciInf_sum_equilibriumPMF (G.isSymm_distanceMatrix ℝ) hw hw_nonneg

/-- `Matrix.equilibriumPMF` minimizes the maximum expected distance on `PMF V`. -/
theorem isMinOn_ciSup_sum_dist_equilibriumPMF (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    IsMinOn (fun P : PMF V ↦ ⨆ u : V, ∑ v : V, (G.dist u v : ℝ) * (P v).toReal)
      Set.univ (Matrix.equilibriumPMF hw hw_nonneg) := by
  simpa only [SimpleGraph.distanceMatrix_apply] using
    Matrix.isMinOn_ciSup_sum_equilibriumPMF (G.isSymm_distanceMatrix ℝ) hw hw_nonneg

/-- Exact von Neumann maximin value `⨆ P : PMF V, ⨅ u, ∑ v, d(u, v) P(v) = |V| / ‖w‖₁`. -/
theorem ciSup_ciInf_sum_dist_pmf_eq (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    (⨆ P : PMF V, ⨅ u : V, ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) =
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ := by
  simpa only [SimpleGraph.distanceMatrix_apply] using
    Matrix.ciSup_ciInf_sum_pmf_eq (G.isSymm_distanceMatrix ℝ) hw hw_nonneg

/-- Exact von Neumann minimax value `⨅ P : PMF V, ⨆ u, ∑ v, d(u, v) P(v) = |V| / ‖w‖₁`. -/
theorem ciInf_ciSup_sum_dist_pmf_eq (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    (⨅ P : PMF V, ⨆ u : V, ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) =
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ := by
  simpa only [SimpleGraph.distanceMatrix_apply] using
    Matrix.ciInf_ciSup_sum_pmf_eq (G.isSymm_distanceMatrix ℝ) hw hw_nonneg

/-- Exact von Neumann saddle-point equality `maximin = minimax` over `PMF V` on `G`. -/
theorem ciSup_ciInf_eq_ciInf_ciSup_sum_dist_pmf (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    (⨆ P : PMF V, ⨅ u : V, ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) =
      (⨅ P : PMF V, ⨆ u : V, ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) :=
  (ciSup_ciInf_sum_dist_pmf_eq G hw hw_nonneg).trans
    (ciInf_ciSup_sum_dist_pmf_eq G hw hw_nonneg).symm
end NonemptyGraphPMF

/-- Two-sided `Finset.inf'` / `Finset.sup'` minimax bound on a connected finite graph `G`. -/
theorem Connected.inf'_sum_dist_pmf_le_card_div_norm_le_sup' {G : SimpleGraph V} (hG : G.Connected)
    {w : V → ℝ} (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1)
    (hw_nonneg : ∀ v, 0 ≤ w v) (P : PMF V) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hG.nonempty)
          (fun u : V ↦ ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) ≤
        (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧ (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.nonempty)
          (fun u : V ↦ ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) := by
  have : Nonempty V := hG.nonempty
  exact SimpleGraph.inf'_sum_dist_pmf_le_card_div_norm_le_sup' G hw hw_nonneg P

/-- Huang's four-part one-line inner-product chain on a connected finite graph `G` for `PMF V`. -/
theorem Connected.one_line_minimax_chain_pmf {G : SimpleGraph V} (hG : G.Connected) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : PMF V) :
    (Fintype.card V : ℝ) = ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ (fun v ↦ (P v).toReal) ∧
      ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ (fun v ↦ (P v).toReal) =
        (G.distanceMatrix ℝ *ᵥ w) ⬝ᵥ (fun v ↦ (P v).toReal) ∧
      (G.distanceMatrix ℝ *ᵥ w) ⬝ᵥ (fun v ↦ (P v).toReal) =
        w ⬝ᵥ (G.distanceMatrix ℝ *ᵥ fun v ↦ (P v).toReal) ∧
      w ⬝ᵥ (G.distanceMatrix ℝ *ᵥ fun v ↦ (P v).toReal) ∈ Set.Icc
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hG.nonempty)
          (fun u : V ↦ ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) * ‖WithLp.toLp 1 w‖)
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.nonempty)
          (fun u : V ↦ ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) * ‖WithLp.toLp 1 w‖) := by
  have : Nonempty V := hG.nonempty
  exact SimpleGraph.one_line_minimax_chain_pmf G hw hw_nonneg P

/-- Signed-curvature `Finset.sup'` upper bound on a connected finite graph `G` for `P : PMF V`. -/
theorem Connected.card_div_norm_le_sup'_sum_dist_pmf {G : SimpleGraph V} (hG : G.Connected)
    {w : V → ℝ} (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (P : PMF V) :
    (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.nonempty)
        (fun u : V ↦ ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) := by
  have : Nonempty V := hG.nonempty
  exact SimpleGraph.card_div_norm_le_sup'_sum_dist_pmf G hw P
end GraphPMF

section GraphMeasure
variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- On a finite measurable vertex type with measurable singletons, `∫ v, (G.dist u v : ℝ) ∂P`
under a probability measure `P` equals `∑ v, (G.dist u v : ℝ) * P.real {v}`. -/
theorem integral_dist_eq_sum_mul_real (G : SimpleGraph V) (P : Measure V)
    [IsProbabilityMeasure P] (u : V) :
    (∫ v, (G.dist u v : ℝ) ∂P) = ∑ v : V, (G.dist u v : ℝ) * P.real {v} :=
  integral_eq_sum_mul_measureReal P fun v ↦ (G.dist u v : ℝ)

/-- Binder-minimal two-sided minimax inequality in singleton-mass sum form for `P : Measure V`. -/
theorem ciInf_sum_dist_measureReal_le_card_div_norm_le_ciSup (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : Measure V) [IsProbabilityMeasure P] :
    (⨅ u : V, ∑ v : V, (G.dist u v : ℝ) * P.real {v}) ≤ (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
        (⨆ u : V, ∑ v : V, (G.dist u v : ℝ) * P.real {v}) := by
  simpa only [toPMF_toReal_eq_measureReal] using
    ciInf_sum_dist_pmf_le_card_div_norm_le_ciSup G hw hw_nonneg P.toPMF

/-- Binder-minimal signed-curvature upper bound in singleton-mass sum form for `P : Measure V`. -/
theorem card_div_norm_le_ciSup_sum_dist_measureReal (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1)
    (P : Measure V) [IsProbabilityMeasure P] : (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
      (⨆ u : V, ∑ v : V, (G.dist u v : ℝ) * P.real {v}) := by
  simpa only [toPMF_toReal_eq_measureReal] using card_div_norm_le_ciSup_sum_dist_pmf G hw P.toPMF

/-- Binder-minimal two-sided minimax inequality in Bochner-integral form for `P : Measure V`. -/
theorem ciInf_integral_dist_le_card_div_norm_le_ciSup (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : Measure V) [IsProbabilityMeasure P] :
    (⨅ u : V, ∫ v, (G.dist u v : ℝ) ∂P) ≤ (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤ (⨆ u : V, ∫ v, (G.dist u v : ℝ) ∂P) := by
  simp only [integral_dist_eq_sum_mul_real G P]
  exact ciInf_sum_dist_measureReal_le_card_div_norm_le_ciSup G hw hw_nonneg P

/-- Binder-minimal signed-curvature upper bound in Bochner-integral form for `P : Measure V`. -/
theorem card_div_norm_le_ciSup_integral_dist (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1)
    (P : Measure V) [IsProbabilityMeasure P] :
    (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤ (⨆ u : V, ∫ v, (G.dist u v : ℝ) ∂P) := by
  simp only [integral_dist_eq_sum_mul_real G P]
  exact card_div_norm_le_ciSup_sum_dist_measureReal G hw P

section NonemptyGraphMeasure
variable [Nonempty V]

/-- `Finset.inf'` / `Finset.sup'` two-sided minimax bound in singleton-mass sum form. -/
theorem inf'_sum_dist_measureReal_le_card_div_norm_le_sup' (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : Measure V) [IsProbabilityMeasure P] :
    Finset.univ.inf' Finset.univ_nonempty (fun u : V ↦ ∑ v : V, (G.dist u v : ℝ) * P.real {v}) ≤
        (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun u : V ↦ ∑ v : V, (G.dist u v : ℝ) * P.real {v}) := by
  simpa only [toPMF_toReal_eq_measureReal] using
    inf'_sum_dist_pmf_le_card_div_norm_le_sup' G hw hw_nonneg P.toPMF

/-- Form of `SimpleGraph.inf'_sum_dist_measureReal_le_card_div_norm_le_sup'` under `0 ≤ inf' w`. -/
theorem inf'_sum_dist_measureReal_le_card_div_norm_le_sup'_of_inf' (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1)
    (hw_min : 0 ≤ Finset.univ.inf' Finset.univ_nonempty w)
    (P : Measure V) [IsProbabilityMeasure P] :
    Finset.univ.inf' Finset.univ_nonempty (fun u : V ↦ ∑ v : V, (G.dist u v : ℝ) * P.real {v}) ≤
        (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun u : V ↦ ∑ v : V, (G.dist u v : ℝ) * P.real {v}) :=
  inf'_sum_dist_measureReal_le_card_div_norm_le_sup' G hw (nonneg_inf'_univ_iff.mp hw_min) P

/-- Huang's one-line inner-product chain in singleton-mass sum form for `P : Measure V`. -/
theorem one_line_minimax_chain_measureReal (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : Measure V) [IsProbabilityMeasure P] :
    (Fintype.card V : ℝ) = ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ (fun v ↦ P.real {v}) ∧
      ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ (fun v ↦ P.real {v}) =
        (G.distanceMatrix ℝ *ᵥ w) ⬝ᵥ (fun v ↦ P.real {v}) ∧
      (G.distanceMatrix ℝ *ᵥ w) ⬝ᵥ (fun v ↦ P.real {v}) =
        w ⬝ᵥ (G.distanceMatrix ℝ *ᵥ fun v ↦ P.real {v}) ∧
      w ⬝ᵥ (G.distanceMatrix ℝ *ᵥ fun v ↦ P.real {v}) ∈ Set.Icc
        (Finset.univ.inf' Finset.univ_nonempty
          (fun u : V ↦ ∑ v : V, (G.dist u v : ℝ) * P.real {v}) * ‖WithLp.toLp 1 w‖)
        (Finset.univ.sup' Finset.univ_nonempty
          (fun u : V ↦ ∑ v : V, (G.dist u v : ℝ) * P.real {v}) * ‖WithLp.toLp 1 w‖) := by
  simpa only [toPMF_toReal_eq_measureReal] using one_line_minimax_chain_pmf G hw hw_nonneg P.toPMF

/-- Signed-curvature `Finset.sup'` upper bound in singleton-mass sum form for `P : Measure V`. -/
theorem card_div_norm_le_sup'_sum_dist_measureReal (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1)
    (P : Measure V) [IsProbabilityMeasure P] :
    (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun u : V ↦ ∑ v : V, (G.dist u v : ℝ) * P.real {v}) := by
  simpa only [toPMF_toReal_eq_measureReal] using card_div_norm_le_sup'_sum_dist_pmf G hw P.toPMF

/-- `Finset.inf'` / `Finset.sup'` two-sided minimax bound in Bochner-integral form. -/
theorem inf'_integral_dist_le_card_div_norm_le_sup' (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : Measure V) [IsProbabilityMeasure P] :
    Finset.univ.inf' Finset.univ_nonempty (fun u : V ↦ ∫ v, (G.dist u v : ℝ) ∂P) ≤
        (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧ (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ ∫ v, (G.dist u v : ℝ) ∂P) := by
  simp only [integral_dist_eq_sum_mul_real G P]
  exact inf'_sum_dist_measureReal_le_card_div_norm_le_sup' G hw hw_nonneg P

/-- Form of `SimpleGraph.inf'_integral_dist_le_card_div_norm_le_sup'` under `0 ≤ inf' univ w`. -/
theorem inf'_integral_dist_le_card_div_norm_le_sup'_of_nonneg_inf' (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1)
    (hw_min : 0 ≤ Finset.univ.inf' Finset.univ_nonempty w)
    (P : Measure V) [IsProbabilityMeasure P] :
    Finset.univ.inf' Finset.univ_nonempty (fun u : V ↦ ∫ v, (G.dist u v : ℝ) ∂P) ≤
        (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧ (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ ∫ v, (G.dist u v : ℝ) ∂P) :=
  inf'_integral_dist_le_card_div_norm_le_sup' G hw (nonneg_inf'_univ_iff.mp hw_min) P

/-- Huang's one-line inner-product chain in Bochner-integral form for `P : Measure V`. -/
theorem one_line_minimax_chain_integral (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : Measure V) [IsProbabilityMeasure P] :
    (Fintype.card V : ℝ) = ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ (fun v ↦ P.real {v}) ∧
      ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ (fun v ↦ P.real {v}) =
        (G.distanceMatrix ℝ *ᵥ w) ⬝ᵥ (fun v ↦ P.real {v}) ∧
      (G.distanceMatrix ℝ *ᵥ w) ⬝ᵥ (fun v ↦ P.real {v}) =
        w ⬝ᵥ (fun u ↦ ∫ v, (G.dist u v : ℝ) ∂P) ∧
      w ⬝ᵥ (fun u ↦ ∫ v, (G.dist u v : ℝ) ∂P) ∈ Set.Icc (Finset.univ.inf' Finset.univ_nonempty
          (fun u : V ↦ ∫ v, (G.dist u v : ℝ) ∂P) * ‖WithLp.toLp 1 w‖)
        (Finset.univ.sup' Finset.univ_nonempty
          (fun u : V ↦ ∫ v, (G.dist u v : ℝ) ∂P) * ‖WithLp.toLp 1 w‖) := by
  have h := one_line_minimax_chain_measureReal G hw hw_nonneg P
  rw [← sum_dist_mul_eq_distanceMatrix_mulVec G (fun v ↦ P.real {v})] at h
  simpa only [integral_dist_eq_sum_mul_real G P] using h

/-- Signed-curvature `Finset.sup'` upper bound in Bochner-integral form for `P : Measure V`. -/
theorem card_div_norm_le_sup'_integral_dist (G : SimpleGraph V) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1)
    (P : Measure V) [IsProbabilityMeasure P] : (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ ∫ v, (G.dist u v : ℝ) ∂P) := by
  simp only [integral_dist_eq_sum_mul_real G P]
  exact card_div_norm_le_sup'_sum_dist_measureReal G hw P
end NonemptyGraphMeasure

/-- Two-sided `Finset.inf'` / `Finset.sup'` singleton-mass bound on a connected finite graph `G`. -/
theorem Connected.inf'_sum_dist_real_le_card_div_norm_le_sup' {G : SimpleGraph V} (hG : G.Connected)
    {w : V → ℝ} (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : Measure V) [IsProbabilityMeasure P] :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hG.nonempty)
          (fun u : V ↦ ∑ v : V, (G.dist u v : ℝ) * P.real {v}) ≤
        (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧ (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.nonempty)
          (fun u : V ↦ ∑ v : V, (G.dist u v : ℝ) * P.real {v}) := by
  have : Nonempty V := hG.nonempty
  exact SimpleGraph.inf'_sum_dist_measureReal_le_card_div_norm_le_sup' G hw hw_nonneg P

/-- Two-sided `Finset.inf'` / `Finset.sup'` Bochner-integral bound on a connected finite graph. -/
theorem Connected.inf'_integral_dist_le_card_div_norm_le_sup' {G : SimpleGraph V} (hG : G.Connected)
    {w : V → ℝ} (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : Measure V) [IsProbabilityMeasure P] :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hG.nonempty)
          (fun u : V ↦ ∫ v, (G.dist u v : ℝ) ∂P) ≤ (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.nonempty)
          (fun u : V ↦ ∫ v, (G.dist u v : ℝ) ∂P) := by
  have : Nonempty V := hG.nonempty
  exact SimpleGraph.inf'_integral_dist_le_card_div_norm_le_sup' G hw hw_nonneg P

/-- Huang's one-line inner-product chain in Bochner-integral form on a connected finite graph. -/
theorem Connected.one_line_minimax_chain_integral {G : SimpleGraph V} (hG : G.Connected) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : Measure V) [IsProbabilityMeasure P] :
    (Fintype.card V : ℝ) = ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ (fun v ↦ P.real {v}) ∧
      ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ (fun v ↦ P.real {v}) =
        (G.distanceMatrix ℝ *ᵥ w) ⬝ᵥ (fun v ↦ P.real {v}) ∧
      (G.distanceMatrix ℝ *ᵥ w) ⬝ᵥ (fun v ↦ P.real {v}) =
        w ⬝ᵥ (fun u ↦ ∫ v, (G.dist u v : ℝ) ∂P) ∧
      w ⬝ᵥ (fun u ↦ ∫ v, (G.dist u v : ℝ) ∂P) ∈ Set.Icc
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hG.nonempty)
          (fun u : V ↦ ∫ v, (G.dist u v : ℝ) ∂P) * ‖WithLp.toLp 1 w‖)
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.nonempty)
          (fun u : V ↦ ∫ v, (G.dist u v : ℝ) ∂P) * ‖WithLp.toLp 1 w‖) := by
  have : Nonempty V := hG.nonempty
  exact SimpleGraph.one_line_minimax_chain_integral G hw hw_nonneg P

/-- Signed-curvature `Finset.sup'` Bochner-integral bound on a connected finite graph `G`. -/
theorem Connected.card_div_norm_le_sup'_integral_dist {G : SimpleGraph V} (hG : G.Connected)
    {w : V → ℝ} (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1)
    (P : Measure V) [IsProbabilityMeasure P] : (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.nonempty)
        (fun u : V ↦ ∫ v, (G.dist u v : ℝ) ∂P) := by
  have : Nonempty V := hG.nonempty
  exact SimpleGraph.card_div_norm_le_sup'_integral_dist G hw P
end GraphMeasure
end SimpleGraph

namespace Metric

section MetricPMF
variable {V : Type*} [PseudoMetricSpace V] [Fintype V]

/-- Two-sided minimax bound for `Metric.distMatrix V` with `w ≥ 0` on `PMF V`. -/
theorem ciInf_sum_dist_pmf_le_card_div_norm_le_ciSup {w : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : PMF V) :
    (⨅ u : V, ∑ v : V, dist u v * (P v).toReal) ≤ (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤ (⨆ u : V, ∑ v : V, dist u v * (P v).toReal) := by
  simpa only [Metric.distMatrix_apply] using
    Matrix.ciInf_sum_pmf_le_card_div_norm_le_ciSup (Metric.isSymm_distMatrix V) hw hw_nonneg P

/-- Signed-curvature upper bound for `Metric.distMatrix V` on `PMF V` without `w ≥ 0`. -/
theorem card_div_norm_le_ciSup_sum_dist_pmf {w : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1) (P : PMF V) :
    (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤ (⨆ u : V, ∑ v : V, dist u v * (P v).toReal) := by
  simpa only [Metric.distMatrix_apply] using Matrix.card_div_norm_le_ciSup_sum_pmf
    (Metric.isSymm_distMatrix V) (fun u v ↦ by simp [dist_nonneg]) hw P

section NonemptyMetricPMF
variable [Nonempty V]

/-- `Finset.inf'` / `Finset.sup'` two-sided minimax bound for `Metric.distMatrix V` on `PMF V`. -/
theorem inf'_sum_dist_pmf_le_card_div_norm_le_sup' {w : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : PMF V) :
    Finset.univ.inf' Finset.univ_nonempty (fun u : V ↦ ∑ v : V, dist u v * (P v).toReal) ≤
        (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧ (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ ∑ v : V, dist u v * (P v).toReal) := by
  simpa only [Metric.distMatrix_apply] using
    Matrix.inf'_sum_pmf_le_card_div_norm_le_sup' (Metric.isSymm_distMatrix V) hw hw_nonneg P

/-- Huang's four-part one-line inner-product chain for `Metric.distMatrix V` on `PMF V`. -/
theorem one_line_minimax_chain_pmf {w : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : PMF V) :
    (Fintype.card V : ℝ) = ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ (fun v ↦ (P v).toReal) ∧
      ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ (fun v ↦ (P v).toReal) =
        (Metric.distMatrix V *ᵥ w) ⬝ᵥ (fun v ↦ (P v).toReal) ∧
      (Metric.distMatrix V *ᵥ w) ⬝ᵥ (fun v ↦ (P v).toReal) =
        w ⬝ᵥ (Metric.distMatrix V *ᵥ fun v ↦ (P v).toReal) ∧
      w ⬝ᵥ (Metric.distMatrix V *ᵥ fun v ↦ (P v).toReal) ∈ Set.Icc
        (Finset.univ.inf' Finset.univ_nonempty
          (fun u : V ↦ ∑ v : V, dist u v * (P v).toReal) * ‖WithLp.toLp 1 w‖)
        (Finset.univ.sup' Finset.univ_nonempty
          (fun u : V ↦ ∑ v : V, dist u v * (P v).toReal) * ‖WithLp.toLp 1 w‖) := by
  simpa only [Metric.distMatrix_apply] using
    Matrix.one_line_minimax_chain_pmf (Metric.isSymm_distMatrix V) hw hw_nonneg P

/-- Exact von Neumann maximin value over `PMF V` for `Metric.distMatrix V`. -/
theorem ciSup_ciInf_sum_dist_pmf_eq {w : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    (⨆ P : PMF V, ⨅ u : V, ∑ v : V, dist u v * (P v).toReal) =
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ := by
  simpa only [Metric.distMatrix_apply] using
    Matrix.ciSup_ciInf_sum_pmf_eq (Metric.isSymm_distMatrix V) hw hw_nonneg

/-- Exact von Neumann minimax value over `PMF V` for `Metric.distMatrix V`. -/
theorem ciInf_ciSup_sum_dist_pmf_eq {w : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    (⨅ P : PMF V, ⨆ u : V, ∑ v : V, dist u v * (P v).toReal) =
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ := by
  simpa only [Metric.distMatrix_apply] using
    Matrix.ciInf_ciSup_sum_pmf_eq (Metric.isSymm_distMatrix V) hw hw_nonneg
end NonemptyMetricPMF

private lemma sum_dist_mul_eq_distMatrix_mulVec (f : V → ℝ) :
    (fun u : V ↦ ∑ v : V, dist u v * f v) = Metric.distMatrix V *ᵥ f := by
  ext u; simp only [Matrix.mulVec, dotProduct, Metric.distMatrix_apply]
end MetricPMF

section MetricMeasure
variable {V : Type*} [PseudoMetricSpace V] [Fintype V] [MeasurableSpace V]
  [MeasurableSingletonClass V]

/-- On a finite pseudometric measurable space with measurable singletons, `∫ v, dist u v ∂P`
under a probability measure `P` equals `∑ v, dist u v * P.real {v}`. -/
theorem integral_dist_eq_sum_mul_real (P : Measure V) [IsProbabilityMeasure P] (u : V) :
    (∫ v, dist u v ∂P) = ∑ v : V, dist u v * P.real {v} :=
  integral_eq_sum_mul_measureReal P (dist u)

/-- Binder-minimal two-sided minimax inequality in Bochner-integral form for `distMatrix V`. -/
theorem ciInf_integral_dist_le_card_div_norm_le_ciSup {w : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : Measure V) [IsProbabilityMeasure P] :
    (⨅ u : V, ∫ v, dist u v ∂P) ≤ (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤ (⨆ u : V, ∫ v, dist u v ∂P) := by
  simp only [integral_dist_eq_sum_mul_real P, ← toPMF_toReal_eq_measureReal]
  exact ciInf_sum_dist_pmf_le_card_div_norm_le_ciSup hw hw_nonneg P.toPMF

/-- Binder-minimal signed-curvature upper bound in Bochner-integral form for `distMatrix V`. -/
theorem card_div_norm_le_ciSup_integral_dist {w : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1)
    (P : Measure V) [IsProbabilityMeasure P] :
    (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤ (⨆ u : V, ∫ v, dist u v ∂P) := by
  simp only [integral_dist_eq_sum_mul_real P, ← toPMF_toReal_eq_measureReal]
  exact card_div_norm_le_ciSup_sum_dist_pmf hw P.toPMF

section NonemptyMetricMeasure
variable [Nonempty V]

/-- `Finset.inf'` / `Finset.sup'` two-sided Bochner-integral minimax bound for `distMatrix V`. -/
theorem inf'_integral_dist_le_card_div_norm_le_sup' {w : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : Measure V) [IsProbabilityMeasure P] :
    Finset.univ.inf' Finset.univ_nonempty (fun u : V ↦ ∫ v, dist u v ∂P) ≤
        (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧ (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ ∫ v, dist u v ∂P) := by
  simp only [integral_dist_eq_sum_mul_real P, ← toPMF_toReal_eq_measureReal]
  exact inf'_sum_dist_pmf_le_card_div_norm_le_sup' hw hw_nonneg P.toPMF

/-- Huang's one-line inner-product chain in Bochner-integral form for `Metric.distMatrix V`. -/
theorem one_line_minimax_chain_integral {w : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : Measure V) [IsProbabilityMeasure P] :
    (Fintype.card V : ℝ) = ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ (fun v ↦ P.real {v}) ∧
      ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ (fun v ↦ P.real {v}) =
        (Metric.distMatrix V *ᵥ w) ⬝ᵥ (fun v ↦ P.real {v}) ∧
      (Metric.distMatrix V *ᵥ w) ⬝ᵥ (fun v ↦ P.real {v}) = w ⬝ᵥ (fun u ↦ ∫ v, dist u v ∂P) ∧
      w ⬝ᵥ (fun u ↦ ∫ v, dist u v ∂P) ∈ Set.Icc
        (Finset.univ.inf' Finset.univ_nonempty (fun u : V ↦ ∫ v, dist u v ∂P) * ‖WithLp.toLp 1 w‖)
        (Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ ∫ v, dist u v ∂P) *
          ‖WithLp.toLp 1 w‖) := by
  have h := one_line_minimax_chain_pmf hw hw_nonneg P.toPMF
  simp only [toPMF_toReal_eq_measureReal] at h
  rw [← sum_dist_mul_eq_distMatrix_mulVec (fun v ↦ P.real {v})] at h
  simpa only [integral_dist_eq_sum_mul_real P] using h

/-- Signed-curvature `Finset.sup'` Bochner-integral upper bound for `Metric.distMatrix V`. -/
theorem card_div_norm_le_sup'_integral_dist {w : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1)
    (P : Measure V) [IsProbabilityMeasure P] :
    (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ ∫ v, dist u v ∂P) := by
  simp only [integral_dist_eq_sum_mul_real P, ← toPMF_toReal_eq_measureReal]
  simpa only [Metric.distMatrix_apply] using Matrix.card_div_norm_le_sup'_sum_pmf
    (Metric.isSymm_distMatrix V) (fun u v ↦ by simp [dist_nonneg]) hw P.toPMF
end NonemptyMetricMeasure
end MetricMeasure
end Metric

/-! ### 4. Concrete Finite Connected Graph Witnesses and Hypothesis Sharpness -/

namespace SimpleGraph

/-- `PMF (Fin 5)` induced by `SimpleGraph.houseFinFiveProbVec` (`![1/2, 1/8, 1/8, 1/8, 1/8]`). -/
noncomputable def houseFinFivePMF : PMF (Fin 5) :=
  PMF.ofFintype (fun v ↦ ENNReal.ofReal (houseFinFiveProbVec v))
    (PMF.sum_ofReal_of_nonneg houseFinFiveProbVec_nonneg sum_houseFinFiveProbVec)

/-- Definitional unfolding of `SimpleGraph.houseFinFivePMF`. -/
theorem houseFinFivePMF_def :
    houseFinFivePMF = PMF.ofFintype (fun v ↦ ENNReal.ofReal (houseFinFiveProbVec v))
      (PMF.sum_ofReal_of_nonneg houseFinFiveProbVec_nonneg sum_houseFinFiveProbVec) := rfl

@[simp, grind =] theorem houseFinFivePMF_toReal (v : Fin 5) :
    (houseFinFivePMF v).toReal = houseFinFiveProbVec v :=
  ENNReal.toReal_ofReal (houseFinFiveProbVec_nonneg v)

/-- `PMF (Fin 3)` induced by `SimpleGraph.pathFinThreeProbVec` (`![1/2, 1/2, 0]`). -/
noncomputable def pathFinThreePMF : PMF (Fin 3) :=
  PMF.ofFintype (fun v ↦ ENNReal.ofReal (pathFinThreeProbVec v))
    (PMF.sum_ofReal_of_nonneg pathFinThreeProbVec_nonneg sum_pathFinThreeProbVec)

/-- Definitional unfolding of `SimpleGraph.pathFinThreePMF`. -/
theorem pathFinThreePMF_def :
    pathFinThreePMF = PMF.ofFintype (fun v ↦ ENNReal.ofReal (pathFinThreeProbVec v))
      (PMF.sum_ofReal_of_nonneg pathFinThreeProbVec_nonneg sum_pathFinThreeProbVec) := rfl

@[simp, grind =] theorem pathFinThreePMF_toReal (v : Fin 3) :
    (pathFinThreePMF v).toReal = pathFinThreeProbVec v :=
  ENNReal.toReal_ofReal (pathFinThreeProbVec_nonneg v)

/-- Leaf-uniform `PMF (Fin 4)` induced by `SimpleGraph.starFinFourLeafProbVec`. -/
noncomputable def starFinFourLeafPMF : PMF (Fin 4) :=
  PMF.ofFintype (fun v ↦ ENNReal.ofReal (starFinFourLeafProbVec v))
    (PMF.sum_ofReal_of_nonneg starFinFourLeafProbVec_nonneg sum_starFinFourLeafProbVec)

/-- Definitional unfolding of `SimpleGraph.starFinFourLeafPMF`. -/
theorem starFinFourLeafPMF_def :
    starFinFourLeafPMF = PMF.ofFintype (fun v ↦ ENNReal.ofReal (starFinFourLeafProbVec v))
      (PMF.sum_ofReal_of_nonneg starFinFourLeafProbVec_nonneg sum_starFinFourLeafProbVec) := rfl

@[simp, grind =] theorem starFinFourLeafPMF_toReal (v : Fin 4) :
    (starFinFourLeafPMF v).toReal = starFinFourLeafProbVec v :=
  ENNReal.toReal_ofReal (starFinFourLeafProbVec_nonneg v)

private lemma ciInf_sum_dist_eq_inf'_mulVec {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (P : PMF V) {p : V → ℝ} (hp : ∀ v, (P v).toReal = p v) :
    (⨅ u : V, ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) =
      Finset.univ.inf' Finset.univ_nonempty (G.distanceMatrix ℝ *ᵥ p) := by
  simp only [← inf'_univ_eq_ciInf, hp, sum_dist_mul_eq_distanceMatrix_mulVec]

private lemma ciSup_sum_dist_eq_sup'_mulVec {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (P : PMF V) {p : V → ℝ} (hp : ∀ v, (P v).toReal = p v) :
    (⨆ u : V, ∑ v : V, (G.dist u v : ℝ) * (P v).toReal) =
      Finset.univ.sup' Finset.univ_nonempty (G.distanceMatrix ℝ *ᵥ p) := by
  simp only [← sup'_univ_eq_ciSup, hp, sum_dist_mul_eq_distanceMatrix_mulVec]

/-- Interior non-vacuity witness on `SimpleGraph.houseFinFive`: certifies connectedness,
`houseFinFive ≠ ⊤`, non-regularity, strictly positive 3-valued curvature `houseFinFiveCurvature`,
strictly positive non-uniform `houseFinFivePMF`, the four-part one-line chain, `PMF` and `Measure`
minimax bounds, saddle-point attainment at `Matrix.equilibriumPMF` (`7 / 6`), and strict
inequalities `5 / 8 < 7 / 6 < 3 / 2`. -/
theorem houseFinFive_minimax_witness :
    houseFinFive.Connected ∧ houseFinFive ≠ ⊤ ∧ (¬ ∃ d : ℕ, houseFinFive.IsRegularOfDegree d) ∧
      houseFinFive.distanceMatrix ℝ *ᵥ houseFinFiveCurvature = (Fintype.card (Fin 5) : ℝ) • 1 ∧
      (∀ v : Fin 5, 0 < houseFinFiveCurvature v) ∧
      (houseFinFiveCurvature 0 ≠ houseFinFiveCurvature 2 ∧
        houseFinFiveCurvature 2 ≠ houseFinFiveCurvature 4) ∧
      (∀ v : Fin 5, 0 < (houseFinFivePMF v).toReal) ∧
      (houseFinFivePMF 0).toReal ≠ (houseFinFivePMF 1).toReal ∧ ((Fintype.card (Fin 5) : ℝ) =
          ((Fintype.card (Fin 5) : ℝ) • (1 : Fin 5 → ℝ)) ⬝ᵥ (fun v ↦ (houseFinFivePMF v).toReal) ∧
        ((Fintype.card (Fin 5) : ℝ) • (1 : Fin 5 → ℝ)) ⬝ᵥ (fun v ↦ (houseFinFivePMF v).toReal) =
          (houseFinFive.distanceMatrix ℝ *ᵥ houseFinFiveCurvature) ⬝ᵥ
            (fun v ↦ (houseFinFivePMF v).toReal) ∧
        (houseFinFive.distanceMatrix ℝ *ᵥ houseFinFiveCurvature) ⬝ᵥ
            (fun v ↦ (houseFinFivePMF v).toReal) = houseFinFiveCurvature ⬝ᵥ
            (houseFinFive.distanceMatrix ℝ *ᵥ fun v ↦ (houseFinFivePMF v).toReal) ∧
        houseFinFiveCurvature ⬝ᵥ
            (houseFinFive.distanceMatrix ℝ *ᵥ fun v ↦ (houseFinFivePMF v).toReal) ∈ Set.Icc
          (Finset.univ.inf' Finset.univ_nonempty (fun u : Fin 5 ↦
            ∑ v : Fin 5, (houseFinFive.dist u v : ℝ) * (houseFinFivePMF v).toReal) *
              ‖WithLp.toLp 1 houseFinFiveCurvature‖)
          (Finset.univ.sup' Finset.univ_nonempty (fun u : Fin 5 ↦
            ∑ v : Fin 5, (houseFinFive.dist u v : ℝ) * (houseFinFivePMF v).toReal) *
              ‖WithLp.toLp 1 houseFinFiveCurvature‖)) ∧
      ((⨅ u : Fin 5, ∑ v : Fin 5, (houseFinFive.dist u v : ℝ) * (houseFinFivePMF v).toReal) ≤
          (Fintype.card (Fin 5) : ℝ) / ‖WithLp.toLp 1 houseFinFiveCurvature‖ ∧
        (Fintype.card (Fin 5) : ℝ) / ‖WithLp.toLp 1 houseFinFiveCurvature‖ ≤
          (⨆ u : Fin 5, ∑ v : Fin 5, (houseFinFive.dist u v : ℝ) * (houseFinFivePMF v).toReal)) ∧
      ((⨅ u : Fin 5, ∫ v, (houseFinFive.dist u v : ℝ) ∂houseFinFivePMF.toMeasure) ≤
          (Fintype.card (Fin 5) : ℝ) / ‖WithLp.toLp 1 houseFinFiveCurvature‖ ∧
        (Fintype.card (Fin 5) : ℝ) / ‖WithLp.toLp 1 houseFinFiveCurvature‖ ≤
          (⨆ u : Fin 5, ∫ v, (houseFinFive.dist u v : ℝ) ∂houseFinFivePMF.toMeasure)) ∧
      (IsMaxOn (fun P : PMF (Fin 5) ↦
          ⨅ u : Fin 5, ∑ v : Fin 5, (houseFinFive.dist u v : ℝ) * (P v).toReal) Set.univ
        (Matrix.equilibriumPMF houseFinFive_distanceMatrix_mulVec
          (fun v ↦ (houseFinFiveCurvature_pos v).le)) ∧
      IsMinOn (fun P : PMF (Fin 5) ↦
          ⨆ u : Fin 5, ∑ v : Fin 5, (houseFinFive.dist u v : ℝ) * (P v).toReal) Set.univ
        (Matrix.equilibriumPMF houseFinFive_distanceMatrix_mulVec
          (fun v ↦ (houseFinFiveCurvature_pos v).le)) ∧
      (⨆ P : PMF (Fin 5), ⨅ u : Fin 5, ∑ v : Fin 5, (houseFinFive.dist u v : ℝ) * (P v).toReal) =
        7 / 6 ∧ (⨅ P : PMF (Fin 5), ⨆ u : Fin 5,
          ∑ v : Fin 5, (houseFinFive.dist u v : ℝ) * (P v).toReal) = 7 / 6) ∧
      (⨅ u : Fin 5, ∑ v : Fin 5, (houseFinFive.dist u v : ℝ) * (houseFinFivePMF v).toReal) = 5 / 8 ∧
      (Fintype.card (Fin 5) : ℝ) / ‖WithLp.toLp 1 houseFinFiveCurvature‖ = 7 / 6 ∧
      (⨆ u : Fin 5, ∑ v : Fin 5, (houseFinFive.dist u v : ℝ) * (houseFinFivePMF v).toReal) = 3 / 2 ∧
      ((5 / 8 : ℝ) < 7 / 6 ∧ (7 / 6 : ℝ) < 3 / 2) := by
  have hw_nn : ∀ v : Fin 5, 0 ≤ houseFinFiveCurvature v := fun v ↦ (houseFinFiveCurvature_pos v).le
  have hlo := (ciInf_sum_dist_eq_inf'_mulVec houseFinFive houseFinFivePMF
    houseFinFivePMF_toReal).trans inf'_houseFinFive_distanceMatrix_mulVec_probVec
  have hhi := (ciSup_sum_dist_eq_sup'_mulVec houseFinFive houseFinFivePMF
    houseFinFivePMF_toReal).trans sup'_houseFinFive_distanceMatrix_mulVec_probVec
  exact ⟨connected_houseFinFive, houseFinFive_ne_top, not_exists_isRegularOfDegree_houseFinFive,
    houseFinFive_distanceMatrix_mulVec, houseFinFiveCurvature_pos,
    houseFinFiveCurvature_nonconstant,
    fun v ↦ by simpa only [houseFinFivePMF_toReal] using houseFinFiveProbVec_pos v,
    by simpa only [houseFinFivePMF_toReal] using houseFinFiveProbVec_zero_ne_one,
    one_line_minimax_chain_pmf houseFinFive houseFinFive_distanceMatrix_mulVec
      hw_nn houseFinFivePMF,
    ciInf_sum_dist_pmf_le_card_div_norm_le_ciSup houseFinFive
      houseFinFive_distanceMatrix_mulVec hw_nn houseFinFivePMF,
    ciInf_integral_dist_le_card_div_norm_le_ciSup houseFinFive
      houseFinFive_distanceMatrix_mulVec hw_nn houseFinFivePMF.toMeasure,
    ⟨isMaxOn_ciInf_sum_dist_equilibriumPMF houseFinFive houseFinFive_distanceMatrix_mulVec hw_nn,
      isMinOn_ciSup_sum_dist_equilibriumPMF houseFinFive houseFinFive_distanceMatrix_mulVec hw_nn,
      (ciSup_ciInf_sum_dist_pmf_eq houseFinFive houseFinFive_distanceMatrix_mulVec hw_nn).trans
        card_div_norm_toLp_one_houseFinFiveCurvature,
      (ciInf_ciSup_sum_dist_pmf_eq houseFinFive houseFinFive_distanceMatrix_mulVec hw_nn).trans
        card_div_norm_toLp_one_houseFinFiveCurvature⟩,
    hlo, card_div_norm_toLp_one_houseFinFiveCurvature, hhi, by norm_num⟩

/-- Boundary `min_i w_i = 0` non-vacuity witness on `SimpleGraph.pathFinThree`: certifies
connectedness, `Finset.univ.inf' _ pathFinThreeCurvature = 0`, `PMF` and `Measure` minimax bounds,
and strict inequalities `1 / 2 < 1 < 3 / 2` at `pathFinThreePMF`. -/
theorem pathFinThree_boundary_minimax_witness :
    pathFinThree.Connected ∧
      pathFinThree.distanceMatrix ℝ *ᵥ pathFinThreeCurvature = (Fintype.card (Fin 3) : ℝ) • 1 ∧
      Finset.univ.inf' Finset.univ_nonempty pathFinThreeCurvature = 0 ∧
      (Finset.univ.inf' Finset.univ_nonempty
          (fun u : Fin 3 ↦ ∑ v : Fin 3, (pathFinThree.dist u v : ℝ) * (pathFinThreePMF v).toReal) ≤
        (Fintype.card (Fin 3) : ℝ) / ‖WithLp.toLp 1 pathFinThreeCurvature‖ ∧
        (Fintype.card (Fin 3) : ℝ) / ‖WithLp.toLp 1 pathFinThreeCurvature‖ ≤
          Finset.univ.sup' Finset.univ_nonempty (fun u : Fin 3 ↦
            ∑ v : Fin 3, (pathFinThree.dist u v : ℝ) * (pathFinThreePMF v).toReal)) ∧
      ((⨅ u : Fin 3, ∫ v, (pathFinThree.dist u v : ℝ) ∂pathFinThreePMF.toMeasure) ≤
          (Fintype.card (Fin 3) : ℝ) / ‖WithLp.toLp 1 pathFinThreeCurvature‖ ∧
        (Fintype.card (Fin 3) : ℝ) / ‖WithLp.toLp 1 pathFinThreeCurvature‖ ≤
          (⨆ u : Fin 3, ∫ v, (pathFinThree.dist u v : ℝ) ∂pathFinThreePMF.toMeasure)) ∧
      (⨅ u : Fin 3, ∑ v : Fin 3, (pathFinThree.dist u v : ℝ) * (pathFinThreePMF v).toReal) = 1 / 2 ∧
      (Fintype.card (Fin 3) : ℝ) / ‖WithLp.toLp 1 pathFinThreeCurvature‖ = 1 ∧
      (⨆ u : Fin 3, ∑ v : Fin 3, (pathFinThree.dist u v : ℝ) * (pathFinThreePMF v).toReal) = 3 / 2 ∧
      ((1 / 2 : ℝ) < 1 ∧ (1 : ℝ) < 3 / 2) := by
  have hw_min : 0 ≤ Finset.univ.inf' Finset.univ_nonempty pathFinThreeCurvature := by
    rw [inf'_pathFinThreeCurvature]
  have hlo := (ciInf_sum_dist_eq_inf'_mulVec pathFinThree pathFinThreePMF
    pathFinThreePMF_toReal).trans inf'_pathFinThree_distanceMatrix_mulVec_probVec
  have hhi := (ciSup_sum_dist_eq_sup'_mulVec pathFinThree pathFinThreePMF
    pathFinThreePMF_toReal).trans sup'_pathFinThree_distanceMatrix_mulVec_probVec
  exact ⟨connected_pathFinThree, pathFinThree_distanceMatrix_mulVec, inf'_pathFinThreeCurvature,
    inf'_sum_dist_pmf_le_card_div_norm_le_sup'_of_nonneg_inf' pathFinThree
      pathFinThree_distanceMatrix_mulVec hw_min pathFinThreePMF,
    ciInf_integral_dist_le_card_div_norm_le_ciSup pathFinThree pathFinThree_distanceMatrix_mulVec
      pathFinThreeCurvature_nonneg pathFinThreePMF.toMeasure,
    hlo, card_div_norm_toLp_one_pathFinThreeCurvature, hhi, by norm_num⟩

/-- Signed-curvature upper bound and lower-bound sharpness on `SimpleGraph.starFinFour`: certifies
connectedness, `inf' univ starFinFourCurvature = -4 / 3 < 0`, universal `3 / 4` upper bound on all
`PMF (Fin 4)` and probability measures, and lower-bound failure at `starFinFourLeafPMF`. -/
theorem starFinFour_signed_upper_bound_and_sharpness :
    starFinFour.Connected ∧
      starFinFour.distanceMatrix ℝ *ᵥ starFinFourCurvature = (Fintype.card (Fin 4) : ℝ) • 1 ∧
      Finset.univ.inf' Finset.univ_nonempty starFinFourCurvature = -4 / 3 ∧
      Finset.univ.inf' Finset.univ_nonempty starFinFourCurvature < 0 ∧ (∀ P : PMF (Fin 4),
        (3 / 4 : ℝ) ≤ ⨆ u : Fin 4, ∑ v : Fin 4, (starFinFour.dist u v : ℝ) * (P v).toReal) ∧
      (∀ (P : Measure (Fin 4)) [IsProbabilityMeasure P],
        (3 / 4 : ℝ) ≤ ⨆ u : Fin 4, ∫ v, (starFinFour.dist u v : ℝ) ∂P) ∧
      (⨅ u : Fin 4, ∑ v : Fin 4, (starFinFour.dist u v : ℝ) * (starFinFourLeafPMF v).toReal) = 1 ∧
      (Fintype.card (Fin 4) : ℝ) / ‖WithLp.toLp 1 starFinFourCurvature‖ = 3 / 4 ∧
      ¬ ((⨅ u : Fin 4, ∑ v : Fin 4, (starFinFour.dist u v : ℝ) * (starFinFourLeafPMF v).toReal) ≤
        (Fintype.card (Fin 4) : ℝ) / ‖WithLp.toLp 1 starFinFourCurvature‖) := by
  have hlo := (ciInf_sum_dist_eq_inf'_mulVec starFinFour starFinFourLeafPMF
    starFinFourLeafPMF_toReal).trans inf'_starFinFour_distanceMatrix_mulVec_leafProbVec
  refine ⟨connected_starFinFour, starFinFour_distanceMatrix_mulVec, inf'_starFinFourCurvature,
    inf'_starFinFourCurvature_lt_zero, fun P ↦ ?_, fun P _ ↦ ?_, hlo,
    card_div_norm_toLp_one_starFinFourCurvature, ?_⟩
  · simpa only [card_div_norm_toLp_one_starFinFourCurvature] using
      card_div_norm_le_ciSup_sum_dist_pmf starFinFour starFinFour_distanceMatrix_mulVec P
  · simpa only [card_div_norm_toLp_one_starFinFourCurvature] using
      card_div_norm_le_ciSup_integral_dist starFinFour starFinFour_distanceMatrix_mulVec P
  · rw [hlo, card_div_norm_toLp_one_starFinFourCurvature]; norm_num
end SimpleGraph

end Papers.arxiv_2405_13047
