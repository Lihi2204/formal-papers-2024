module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Yi C. Huang, "A one-line proof of a minimax theorem (for a notion of curvature on finite
   graphs)", arXiv:2405.13047v1, https://arxiv.org/abs/2405.13047v1. Original paper copyright
   (c) 2024 Yi C. Huang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.BigOperators
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Order.Filter.Extr
public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian

/-!
# One-Line Inner-Product Chain and Curvature Bounds on Finite Distance Matrices

This module formalizes the core linear-algebraic chain and curvature bounds from Yi C. Huang,
*A one-line proof of a minimax theorem (for a notion of curvature on finite graphs)*
(`arXiv:2405.13047v1`, https://arxiv.org/abs/2405.13047v1):

1. **`ℓ¹`-norm and finite extrema bridges**: evaluations of `‖WithLp.toLp 1 w‖` as `∑ v, |w v|`
   (and `∑ v, w v` when `w ≥ 0`), equivalence of `0 ≤ Finset.univ.inf' Finset.univ_nonempty w` with
   coordinatewise nonnegativity, and bridges from `Finset.inf'` and `Finset.sup'` over
   `Finset.univ` to `⨅` and `⨆`.
2. **Curvature system `D *ᵥ w = |V| • 1` and unconditional `ℓ¹`-positivity**: any solution `w` (of
   arbitrary sign) on a nonempty finite vertex set is nonzero with `0 < ∑ v, |w v|` and
   `0 < ‖WithLp.toLp 1 w‖`, and any zero-diagonal matrix admitting such a solution forces
   `Nontrivial V` and `2 ≤ Fintype.card V`.
3. **Huang's one-line inner-product chain and signed-curvature upper bound**: stepwise equalities
   `|V| = (|V| • 1) ⬝ᵥ P = (D *ᵥ w) ⬝ᵥ P = w ⬝ᵥ (D *ᵥ P)` (alongside `EuclideanSpace ℝ V` inner
   products), interval membership in `[A * ‖w‖₁, B * ‖w‖₁]` and the two-sided bound
   `A ≤ |V| / ‖w‖₁ ≤ B` under `w ≥ 0`, the signed-curvature upper bound `|V| / ‖w‖₁ ≤ B` without
   any sign condition on `w` when `D` and `P` are nonnegative, the normalized equilibrium
   distribution `Matrix.equilibriumDist` / `Matrix.equilibriumStdSimplex` attaining the saddle
   value `|V| / ‖w‖₁` on `StdSimplex ℝ V`, and specializations to `SimpleGraph.distanceMatrix` and
   `Metric.distMatrix`.

## Main declarations

- **`ℓ¹`-norm & finite extrema bridges**: `norm_toLp_one_eq_sum_abs`, `norm_toLp_one_of_nonneg`,
  `nonneg_inf'_univ_iff`, `inf'_univ_eq_ciInf`, `sup'_univ_eq_ciSup`.
- **Curvature linear system (`Matrix`, `SimpleGraph`, `Metric`)**:
  `Matrix.ne_zero_of_mulVec_eq_card_smul_one`, `Matrix.sum_abs_pos_of_mulVec_eq_card_smul_one`,
  `Matrix.norm_toLp_one_pos_of_mulVec_eq_card_smul_one`,
  `Matrix.nontrivial_of_diag_zero_of_mulVec_eq_card_smul_one`,
  `Matrix.two_le_card_of_diag_zero_of_mulVec_eq_card_smul_one`,
  `SimpleGraph.ne_zero_of_distanceMatrix_mulVec_eq_card_smul_one`,
  `SimpleGraph.sum_abs_pos_of_distanceMatrix_mulVec_eq_card_smul_one`,
  `SimpleGraph.norm_toLp_one_pos_of_distanceMatrix_mulVec_eq_card_smul_one`,
  `SimpleGraph.nontrivial_of_distanceMatrix_mulVec_eq_card_smul_one`,
  `SimpleGraph.two_le_card_of_distanceMatrix_mulVec_eq_card_smul_one`,
  `SimpleGraph.Connected.ne_zero_of_distanceMatrix_mulVec_eq_card_smul_one`,
  `SimpleGraph.Connected.sum_abs_pos_of_distanceMatrix_mulVec_eq_card_smul_one`,
  `SimpleGraph.Connected.norm_pos_of_distanceMatrix_mulVec_eq_card_smul_one`,
  `SimpleGraph.Connected.nontrivial_of_distanceMatrix_mulVec_eq_card_smul_one`,
  `SimpleGraph.Connected.two_le_card_of_distanceMatrix_mulVec_eq_card_smul_one`,
  `Metric.ne_zero_of_distMatrix_mulVec_eq_card_smul_one`,
  `Metric.sum_abs_pos_of_distMatrix_mulVec_eq_card_smul_one`,
  `Metric.norm_toLp_one_pos_of_distMatrix_mulVec_eq_card_smul_one`,
  `Metric.nontrivial_of_distMatrix_mulVec_eq_card_smul_one`,
  `Metric.two_le_card_of_distMatrix_mulVec_eq_card_smul_one`.
- **One-line chain & two-sided bounds (`Matrix`)**:
  `Matrix.card_eq_card_smul_one_dotProduct`, `Matrix.card_smul_one_dotProduct_eq_mulVec_dotProduct`,
  `Matrix.mulVec_dotProduct_eq_dotProduct_mulVec`, `Matrix.card_eq_inner_card_smul_one`,
  `Matrix.inner_card_smul_one_eq_inner_mulVec`, `Matrix.inner_mulVec_eq_inner_right`,
  `Matrix.card_eq_dotProduct_mulVec`, `Matrix.dotProduct_mulVec_mem_Icc`,
  `Matrix.dotProduct_mulVec_mem_Icc_of_nonneg_inf'`, `Matrix.inner_mulVec_mem_Icc`,
  `Matrix.inner_mulVec_mem_Icc_of_nonneg_inf'`, `Matrix.one_line_minimax_chain`,
  `Matrix.one_line_minimax_chain_of_nonneg_inf'`, `Matrix.one_line_minimax_chain_inner`,
  `Matrix.one_line_minimax_chain_inner_of_nonneg_inf'`,
  `Matrix.inf'_mulVec_le_card_div_norm_le_sup'_mulVec`,
  `Matrix.inf'_mulVec_le_card_div_norm_le_sup'_mulVec_of_nonneg_inf'`,
  `Matrix.inf'_mulVec_le_card_div_sum_abs_le_sup'_mulVec`.
- **Signed-curvature upper bound (`Matrix`)**:
  `Matrix.abs_dotProduct_mulVec_le_sup'_mul_norm_toLp_one`,
  `Matrix.dotProduct_mulVec_le_sup'_mul_norm_toLp_one`,
  `Matrix.card_div_norm_toLp_one_le_sup'_mulVec`, `Matrix.card_div_sum_abs_le_sup'_mulVec`.
- **`StdSimplex` & equilibrium saddle point (`StdSimplex`, `Matrix`, `SimpleGraph`, `Metric`)**:
  `StdSimplex`, `StdSimplex.weights_nonneg`, `StdSimplex.total_of_fintype`,
  `Matrix.equilibriumDist`, `Matrix.equilibriumDist_def`, `Matrix.equilibriumDist_apply`,
  `Matrix.equilibriumDist_nonneg`, `Matrix.equilibriumDist_eq_inv_norm_smul`,
  `Matrix.mulVec_equilibriumDist_apply`, `Matrix.sum_equilibriumDist`,
  `Matrix.equilibriumStdSimplex`, `Matrix.equilibriumStdSimplex_def`,
  `Matrix.coe_weights_equilibriumStdSimplex`, `Matrix.equilibriumStdSimplex_weights_apply`,
  `Matrix.mulVec_equilibriumStdSimplex_apply`, `Matrix.inf'_mulVec_equilibriumStdSimplex`,
  `Matrix.sup'_mulVec_equilibriumStdSimplex`,
  `Matrix.isMaxOn_inf'_mulVec_equilibriumStdSimplex`,
  `Matrix.isMinOn_sup'_mulVec_equilibriumStdSimplex`,
  `Matrix.one_line_minimax_chain_stdSimplex`,
  `Matrix.inf'_mulVec_le_card_div_norm_le_sup'_mulVec_stdSimplex`,
  `Matrix.card_div_norm_toLp_one_le_sup'_mulVec_stdSimplex`,
  `SimpleGraph.one_line_minimax_chain`,
  `SimpleGraph.inf'_distanceMatrix_mulVec_le_card_div_norm_le_sup'`,
  `SimpleGraph.card_div_norm_toLp_one_le_sup'_distanceMatrix_mulVec`,
  `SimpleGraph.one_line_minimax_chain_stdSimplex`,
  `SimpleGraph.inf'_distanceMatrix_mulVec_le_card_div_norm_le_sup'_stdSimplex`,
  `SimpleGraph.card_div_norm_toLp_one_le_sup'_distanceMatrix_stdSimplex`,
  `SimpleGraph.isMaxOn_inf'_distanceMatrix_equilibriumStdSimplex`,
  `SimpleGraph.isMinOn_sup'_distanceMatrix_equilibriumStdSimplex`,
  `SimpleGraph.Connected.one_line_minimax_chain`,
  `SimpleGraph.Connected.inf'_distanceMatrix_le_card_div_norm_le_sup'`,
  `SimpleGraph.Connected.card_div_norm_le_sup'_distanceMatrix_mulVec`,
  `SimpleGraph.Connected.one_line_minimax_chain_stdSimplex`,
  `SimpleGraph.Connected.inf'_distanceMatrix_le_card_div_norm_le_sup'_stdSimplex`,
  `SimpleGraph.Connected.card_div_norm_le_sup'_distanceMatrix_stdSimplex`,
  `Metric.distMatrix`, `Metric.distMatrix_def`, `Metric.distMatrix_apply`,
  `Metric.isSymm_distMatrix`, `Metric.one_line_minimax_chain`,
  `Metric.inf'_distMatrix_mulVec_le_card_div_norm_le_sup'`,
  `Metric.card_div_norm_toLp_one_le_sup'_distMatrix_mulVec`,
  `Metric.one_line_minimax_chain_stdSimplex`,
  `Metric.inf'_distMatrix_mulVec_le_card_div_norm_le_sup'_stdSimplex`,
  `Metric.card_div_norm_toLp_one_le_sup'_distMatrix_stdSimplex`,
  `Metric.isMaxOn_inf'_distMatrix_equilibriumStdSimplex`,
  `Metric.isMinOn_sup'_distMatrix_equilibriumStdSimplex`.

## Source correspondence

Corresponds to `Hua-SteinerMinMax.ltx` (`arXiv:2405.13047v1`,
lines 332–342):
- Lines 334–335 (`D w = n · 1`): `Matrix.ne_zero_of_mulVec_eq_card_smul_one`,
  `Matrix.norm_toLp_one_pos_of_mulVec_eq_card_smul_one`,
  `Matrix.two_le_card_of_diag_zero_of_mulVec_eq_card_smul_one`, and graph/metric specializations.
- Lines 337–338 (two-sided bound `A ≤ n / ‖w‖_{ℓ¹} ≤ B` under `min_i w_i ≥ 0`):
  `Matrix.inf'_mulVec_le_card_div_norm_le_sup'_mulVec`,
  `Matrix.inf'_mulVec_le_card_div_norm_le_sup'_mulVec_of_nonneg_inf'`,
  `Matrix.equilibriumDist`, `Matrix.equilibriumStdSimplex`,
  `Matrix.isMaxOn_inf'_mulVec_equilibriumStdSimplex`,
  `Matrix.isMinOn_sup'_mulVec_equilibriumStdSimplex`, and graph/metric specializations.
- Line 341 (`n = (n · 1, P) = (D w, P) = (w, D P) ∈ [A ‖w‖_{ℓ¹}, B ‖w‖_{ℓ¹}]`):
  `Matrix.one_line_minimax_chain`, `Matrix.one_line_minimax_chain_inner`, and graph/metric
  specializations.
- Line 342 (upper bound beyond `min_i w_i ≥ 0`):
  `Matrix.abs_dotProduct_mulVec_le_sup'_mul_norm_toLp_one`,
  `Matrix.dotProduct_mulVec_le_sup'_mul_norm_toLp_one`,
  `Matrix.card_div_norm_toLp_one_le_sup'_mulVec`, `Matrix.card_div_sum_abs_le_sup'_mulVec`, and
  graph/metric specializations.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2405_13047

/-! ### 1. `ℓ¹`-Norm and Finite Extrema Bridges -/

section LpAndExtremaBridges

/-- The `ℓ¹` norm of `WithLp.toLp 1 w` on a finite type equals the sum of absolute values of the
coordinates of `w`. -/
theorem norm_toLp_one_eq_sum_abs {V : Type*} [Fintype V] (w : V → ℝ) :
    ‖WithLp.toLp 1 w‖ = ∑ v : V, |w v| := by
  simp [PiLp.norm_eq_of_L1]

/-- For a coordinatewise nonnegative vector `w` on a finite type, the `ℓ¹` norm of
`WithLp.toLp 1 w` equals the sum of its coordinates. -/
theorem norm_toLp_one_of_nonneg {V : Type*} [Fintype V] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ‖WithLp.toLp 1 w‖ = ∑ v : V, w v := by
  rw [norm_toLp_one_eq_sum_abs]
  exact Finset.sum_congr rfl fun v _ ↦ abs_of_nonneg (hw v)

/-- On a nonempty finite type, nonnegativity of `Finset.univ.inf' Finset.univ_nonempty w` is
equivalent to coordinatewise nonnegativity `∀ v, 0 ≤ w v`. -/
theorem nonneg_inf'_univ_iff {V : Type*} [Fintype V] [Nonempty V] {w : V → ℝ} :
    0 ≤ Finset.univ.inf' Finset.univ_nonempty w ↔ ∀ v, 0 ≤ w v := by
  simp [Finset.le_inf'_iff]

/-- On a nonempty finite type, the `Finset.inf'` over `Finset.univ` of a real-valued function
agrees with its indexed infimum `⨅ u, f u`. -/
theorem inf'_univ_eq_ciInf {V : Type*} [Fintype V] [Nonempty V] (f : V → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = ⨅ u : V, f u :=
  Finset.inf'_univ_eq_ciInf f

/-- On a nonempty finite type, the `Finset.sup'` over `Finset.univ` of a real-valued function
agrees with its indexed supremum `⨆ u, f u`. -/
theorem sup'_univ_eq_ciSup {V : Type*} [Fintype V] [Nonempty V] (f : V → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = ⨆ u : V, f u :=
  Finset.sup'_univ_eq_ciSup f

end LpAndExtremaBridges

/-! ### Standard Probability Simplex -/

/-- Standard probability simplex of finitely supported nonnegative weight functions on `ι` summing
to `1`. -/
structure StdSimplex (R : Type*) (ι : Type*) [Semiring R] [PartialOrder R] where
  /-- The underlying finitely supported weight function. -/
  weights : ι →₀ R
  /-- Every weight is nonnegative. -/
  nonneg : ∀ i, 0 ≤ weights i
  /-- The total weight equals `1`. -/
  total : weights.sum (fun _ x ↦ x) = 1

namespace StdSimplex

/-- Every coordinate weight of `P : StdSimplex R ι` is nonnegative. -/
theorem weights_nonneg {R ι : Type*} [Semiring R] [PartialOrder R]
    (P : StdSimplex R ι) (i : ι) : 0 ≤ P.weights i :=
  P.nonneg i

/-- On a finite index type `ι`, the weights of `P : StdSimplex R ι` sum to `1`. -/
theorem total_of_fintype {R ι : Type*} [Semiring R] [PartialOrder R] [Fintype ι]
    (P : StdSimplex R ι) : ∑ i : ι, P.weights i = 1 := by
  rw [← Finsupp.sum_fintype P.weights (fun _ x ↦ x) (fun _ ↦ rfl)]
  exact P.total

end StdSimplex

/-! ### 2. Curvature Linear System `D *ᵥ w = |V| • 1` and Unconditional `ℓ¹`-Positivity -/

namespace Matrix

section CurvatureSystem

variable {V : Type*} [Fintype V] [Nonempty V] {D : Matrix V V ℝ} {w : V → ℝ}

/-- Any vector `w` satisfying `D *ᵥ w = (Fintype.card V : ℝ) • 1` on a nonempty finite type `V` is
nonzero, without any sign assumption on `w`. -/
theorem ne_zero_of_mulVec_eq_card_smul_one (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) :
    w ≠ 0 := by
  rintro rfl
  obtain ⟨u⟩ := ‹Nonempty V›
  have hu := congr_fun hw u
  simp only [Matrix.mulVec_zero, Pi.zero_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
    mul_one] at hu
  exact (Nat.cast_pos.mpr Fintype.card_pos).ne' hu.symm

/-- Any solution `w` of `D *ᵥ w = (Fintype.card V : ℝ) • 1` on a nonempty finite type `V` has
strictly positive sum of absolute coordinate values. -/
theorem sum_abs_pos_of_mulVec_eq_card_smul_one (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) :
    0 < ∑ v : V, |w v| := by
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp (ne_zero_of_mulVec_eq_card_smul_one hw)
  exact lt_of_lt_of_le (abs_pos.mpr hv₀)
    (Finset.single_le_sum (fun v _ ↦ abs_nonneg (w v)) (Finset.mem_univ v₀))

/-- Any solution `w` of `D *ᵥ w = (Fintype.card V : ℝ) • 1` on a nonempty finite type `V` has
strictly positive `ℓ¹` norm `‖WithLp.toLp 1 w‖`. -/
theorem norm_toLp_one_pos_of_mulVec_eq_card_smul_one (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) :
    0 < ‖WithLp.toLp 1 w‖ := by
  rw [norm_toLp_one_eq_sum_abs]
  exact sum_abs_pos_of_mulVec_eq_card_smul_one hw

/-- If `D` has zero diagonal and admits a solution `w` to `D *ᵥ w = (Fintype.card V : ℝ) • 1` on a
nonempty finite type `V`, then `V` is nontrivial. -/
theorem nontrivial_of_diag_zero_of_mulVec_eq_card_smul_one (hdiag : ∀ v, D v v = 0)
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) : Nontrivial V := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  obtain ⟨u⟩ := ‹Nonempty V›
  have hu := congr_fun hw u
  have hlhs : (D *ᵥ w) u = 0 := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_subsingleton _ u, hdiag u, zero_mul]
  rw [hlhs, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hu
  exact (Nat.cast_pos.mpr Fintype.card_pos).ne' hu.symm

/-- If `D` has zero diagonal and admits a solution `w` to `D *ᵥ w = (Fintype.card V : ℝ) • 1` on a
nonempty finite type `V`, then `2 ≤ Fintype.card V`. -/
theorem two_le_card_of_diag_zero_of_mulVec_eq_card_smul_one (hdiag : ∀ v, D v v = 0)
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) : 2 ≤ Fintype.card V := by
  have hnt : Nontrivial V := nontrivial_of_diag_zero_of_mulVec_eq_card_smul_one hdiag hw
  exact Fintype.one_lt_card

end CurvatureSystem

/-! ### 3. Stepwise Inner-Product Equalities, One-Line Chain, and Signed Upper Bound -/

section StepwiseChain

variable {V : Type*} [Fintype V]

/-- For any vector `P : V → ℝ` whose coordinates sum to `1`, the cardinality `(Fintype.card V : ℝ)`
equals the dot product `((Fintype.card V : ℝ) • 1) ⬝ᵥ P`. -/
theorem card_eq_card_smul_one_dotProduct {P : V → ℝ} (hP_sum : ∑ v : V, P v = 1) :
    (Fintype.card V : ℝ) = ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ P := by
  rw [smul_dotProduct, one_dotProduct, smul_eq_mul, hP_sum, mul_one]

/-- Under `D *ᵥ w = (Fintype.card V : ℝ) • 1`, taking the dot product with `P` yields
`((Fintype.card V : ℝ) • 1) ⬝ᵥ P = (D *ᵥ w) ⬝ᵥ P`. -/
theorem card_smul_one_dotProduct_eq_mulVec_dotProduct {D : Matrix V V ℝ} {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (P : V → ℝ) :
    ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ P = (D *ᵥ w) ⬝ᵥ P := by
  rw [hw]

/-- For a symmetric matrix `D`, `(D *ᵥ w) ⬝ᵥ P = w ⬝ᵥ (D *ᵥ P)` for all vectors `w` and `P`. -/
theorem mulVec_dotProduct_eq_dotProduct_mulVec {D : Matrix V V ℝ} (hD_symm : D.IsSymm)
    (w P : V → ℝ) : (D *ᵥ w) ⬝ᵥ P = w ⬝ᵥ (D *ᵥ P) := by
  rw [← hD_symm.eq, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, hD_symm.eq]

private lemma inner_toLp_two_eq_dotProduct (x y : V → ℝ) :
    inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = x ⬝ᵥ y := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact dotProduct_comm y x

/-- Euclidean `PiLp 2` inner-product form of `Matrix.card_eq_card_smul_one_dotProduct`. -/
theorem card_eq_inner_card_smul_one {P : V → ℝ} (hP_sum : ∑ v : V, P v = 1) :
    (Fintype.card V : ℝ) =
      inner ℝ (WithLp.toLp 2 ((Fintype.card V : ℝ) • (1 : V → ℝ))) (WithLp.toLp 2 P) := by
  rw [inner_toLp_two_eq_dotProduct]
  exact card_eq_card_smul_one_dotProduct hP_sum

/-- Euclidean `PiLp 2` inner-product form of
`Matrix.card_smul_one_dotProduct_eq_mulVec_dotProduct`. -/
theorem inner_card_smul_one_eq_inner_mulVec {D : Matrix V V ℝ} {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (P : V → ℝ) :
    inner ℝ (WithLp.toLp 2 ((Fintype.card V : ℝ) • (1 : V → ℝ))) (WithLp.toLp 2 P) =
      inner ℝ (WithLp.toLp 2 (D *ᵥ w)) (WithLp.toLp 2 P) := by
  rw [hw]

/-- Euclidean `PiLp 2` inner-product self-adjointness `(D w, P) = (w, D P)` for a symmetric real
matrix `D`. -/
theorem inner_mulVec_eq_inner_right {D : Matrix V V ℝ} (hD_symm : D.IsSymm) (w P : V → ℝ) :
    inner ℝ (WithLp.toLp 2 (D *ᵥ w)) (WithLp.toLp 2 P) =
      inner ℝ (WithLp.toLp 2 w) (WithLp.toLp 2 (D *ᵥ P)) := by
  rw [inner_toLp_two_eq_dotProduct, inner_toLp_two_eq_dotProduct]
  exact mulVec_dotProduct_eq_dotProduct_mulVec hD_symm w P

/-- Composed identity `(Fintype.card V : ℝ) = w ⬝ᵥ (D *ᵥ P)` for a symmetric matrix `D` with
`D *ᵥ w = (Fintype.card V : ℝ) • 1` and `∑ v, P v = 1`. -/
theorem card_eq_dotProduct_mulVec {D : Matrix V V ℝ} (hD_symm : D.IsSymm) {w P : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hP_sum : ∑ v : V, P v = 1) :
    (Fintype.card V : ℝ) = w ⬝ᵥ (D *ᵥ P) :=
  (card_eq_card_smul_one_dotProduct hP_sum).trans <|
    (card_smul_one_dotProduct_eq_mulVec_dotProduct hw P).trans
      (mulVec_dotProduct_eq_dotProduct_mulVec hD_symm w P)

end StepwiseChain

section NonnegCurvatureBounds

variable {V : Type*} [Fintype V] [Nonempty V]

/-- For a coordinatewise nonnegative vector `w`, `w ⬝ᵥ (D *ᵥ P)` lies in the closed interval
`[inf' (D *ᵥ P) * ‖w‖₁, sup' (D *ᵥ P) * ‖w‖₁]`. -/
theorem dotProduct_mulVec_mem_Icc (D : Matrix V V ℝ) {w : V → ℝ} (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : V → ℝ) :
    w ⬝ᵥ (D *ᵥ P) ∈ Set.Icc
      (Finset.univ.inf' Finset.univ_nonempty (D *ᵥ P) * ‖WithLp.toLp 1 w‖)
      (Finset.univ.sup' Finset.univ_nonempty (D *ᵥ P) * ‖WithLp.toLp 1 w‖) := by
  rw [Set.mem_Icc, norm_toLp_one_of_nonneg hw_nonneg, mul_comm _ (∑ v : V, w v),
    mul_comm _ (∑ v : V, w v), Finset.sum_mul, Finset.sum_mul, dotProduct]
  exact ⟨Finset.sum_le_sum fun u _ ↦
      mul_le_mul_of_nonneg_left (Finset.inf'_le (D *ᵥ P) (Finset.mem_univ u)) (hw_nonneg u),
    Finset.sum_le_sum fun u _ ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' (D *ᵥ P) (Finset.mem_univ u)) (hw_nonneg u)⟩

/-- Form of `Matrix.dotProduct_mulVec_mem_Icc` phrased under `0 ≤ Finset.univ.inf' _ w`. -/
theorem dotProduct_mulVec_mem_Icc_of_nonneg_inf' (D : Matrix V V ℝ) {w : V → ℝ}
    (hw_min : 0 ≤ Finset.univ.inf' Finset.univ_nonempty w) (P : V → ℝ) :
    w ⬝ᵥ (D *ᵥ P) ∈ Set.Icc
      (Finset.univ.inf' Finset.univ_nonempty (D *ᵥ P) * ‖WithLp.toLp 1 w‖)
      (Finset.univ.sup' Finset.univ_nonempty (D *ᵥ P) * ‖WithLp.toLp 1 w‖) :=
  dotProduct_mulVec_mem_Icc D (nonneg_inf'_univ_iff.mp hw_min) P

/-- Euclidean `PiLp 2` inner-product form of `Matrix.dotProduct_mulVec_mem_Icc`. -/
theorem inner_mulVec_mem_Icc (D : Matrix V V ℝ) {w : V → ℝ} (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : V → ℝ) :
    inner ℝ (WithLp.toLp 2 w) (WithLp.toLp 2 (D *ᵥ P)) ∈ Set.Icc
      (Finset.univ.inf' Finset.univ_nonempty (D *ᵥ P) * ‖WithLp.toLp 1 w‖)
      (Finset.univ.sup' Finset.univ_nonempty (D *ᵥ P) * ‖WithLp.toLp 1 w‖) := by
  rw [inner_toLp_two_eq_dotProduct]
  exact dotProduct_mulVec_mem_Icc D hw_nonneg P

/-- Form of `Matrix.inner_mulVec_mem_Icc` phrased under `0 ≤ Finset.univ.inf' _ w`. -/
theorem inner_mulVec_mem_Icc_of_nonneg_inf' (D : Matrix V V ℝ) {w : V → ℝ}
    (hw_min : 0 ≤ Finset.univ.inf' Finset.univ_nonempty w) (P : V → ℝ) :
    inner ℝ (WithLp.toLp 2 w) (WithLp.toLp 2 (D *ᵥ P)) ∈ Set.Icc
      (Finset.univ.inf' Finset.univ_nonempty (D *ᵥ P) * ‖WithLp.toLp 1 w‖)
      (Finset.univ.sup' Finset.univ_nonempty (D *ᵥ P) * ‖WithLp.toLp 1 w‖) :=
  inner_mulVec_mem_Icc D (nonneg_inf'_univ_iff.mp hw_min) P

/-- Huang's one-line inner-product chain for a symmetric matrix `D` with nonnegative curvature
vector `w` satisfying `D *ᵥ w = (Fintype.card V : ℝ) • 1` and a vector `P` with unit sum:
`|V| = (|V| • 1) ⬝ᵥ P = (D *ᵥ w) ⬝ᵥ P = w ⬝ᵥ (D *ᵥ P) ∈ [A * ‖w‖₁, B * ‖w‖₁]`. -/
theorem one_line_minimax_chain {D : Matrix V V ℝ} (hD_symm : D.IsSymm) {w P : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (hP_sum : ∑ v : V, P v = 1) :
    (Fintype.card V : ℝ) = ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ P ∧
      ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ P = (D *ᵥ w) ⬝ᵥ P ∧
      (D *ᵥ w) ⬝ᵥ P = w ⬝ᵥ (D *ᵥ P) ∧
      w ⬝ᵥ (D *ᵥ P) ∈ Set.Icc
        (Finset.univ.inf' Finset.univ_nonempty (D *ᵥ P) * ‖WithLp.toLp 1 w‖)
        (Finset.univ.sup' Finset.univ_nonempty (D *ᵥ P) * ‖WithLp.toLp 1 w‖) :=
  ⟨card_eq_card_smul_one_dotProduct hP_sum,
    card_smul_one_dotProduct_eq_mulVec_dotProduct hw P,
    mulVec_dotProduct_eq_dotProduct_mulVec hD_symm w P,
    dotProduct_mulVec_mem_Icc D hw_nonneg P⟩

/-- Form of `Matrix.one_line_minimax_chain` phrased under `0 ≤ Finset.univ.inf' _ w`. -/
theorem one_line_minimax_chain_of_nonneg_inf' {D : Matrix V V ℝ} (hD_symm : D.IsSymm)
    {w P : V → ℝ} (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1)
    (hw_min : 0 ≤ Finset.univ.inf' Finset.univ_nonempty w) (hP_sum : ∑ v : V, P v = 1) :
    (Fintype.card V : ℝ) = ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ P ∧
      ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ P = (D *ᵥ w) ⬝ᵥ P ∧
      (D *ᵥ w) ⬝ᵥ P = w ⬝ᵥ (D *ᵥ P) ∧
      w ⬝ᵥ (D *ᵥ P) ∈ Set.Icc
        (Finset.univ.inf' Finset.univ_nonempty (D *ᵥ P) * ‖WithLp.toLp 1 w‖)
        (Finset.univ.sup' Finset.univ_nonempty (D *ᵥ P) * ‖WithLp.toLp 1 w‖) :=
  one_line_minimax_chain hD_symm hw (nonneg_inf'_univ_iff.mp hw_min) hP_sum

/-- Euclidean `PiLp 2` inner-product version of `Matrix.one_line_minimax_chain`. -/
theorem one_line_minimax_chain_inner {D : Matrix V V ℝ} (hD_symm : D.IsSymm) {w P : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (hP_sum : ∑ v : V, P v = 1) :
    (Fintype.card V : ℝ) =
        inner ℝ (WithLp.toLp 2 ((Fintype.card V : ℝ) • (1 : V → ℝ))) (WithLp.toLp 2 P) ∧
      inner ℝ (WithLp.toLp 2 ((Fintype.card V : ℝ) • (1 : V → ℝ))) (WithLp.toLp 2 P) =
        inner ℝ (WithLp.toLp 2 (D *ᵥ w)) (WithLp.toLp 2 P) ∧
      inner ℝ (WithLp.toLp 2 (D *ᵥ w)) (WithLp.toLp 2 P) =
        inner ℝ (WithLp.toLp 2 w) (WithLp.toLp 2 (D *ᵥ P)) ∧
      inner ℝ (WithLp.toLp 2 w) (WithLp.toLp 2 (D *ᵥ P)) ∈ Set.Icc
        (Finset.univ.inf' Finset.univ_nonempty (D *ᵥ P) * ‖WithLp.toLp 1 w‖)
        (Finset.univ.sup' Finset.univ_nonempty (D *ᵥ P) * ‖WithLp.toLp 1 w‖) :=
  ⟨card_eq_inner_card_smul_one hP_sum,
    inner_card_smul_one_eq_inner_mulVec hw P,
    inner_mulVec_eq_inner_right hD_symm w P,
    inner_mulVec_mem_Icc D hw_nonneg P⟩

/-- Form of `Matrix.one_line_minimax_chain_inner` phrased under `0 ≤ Finset.univ.inf' _ w`. -/
theorem one_line_minimax_chain_inner_of_nonneg_inf' {D : Matrix V V ℝ} (hD_symm : D.IsSymm)
    {w P : V → ℝ} (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1)
    (hw_min : 0 ≤ Finset.univ.inf' Finset.univ_nonempty w) (hP_sum : ∑ v : V, P v = 1) :
    (Fintype.card V : ℝ) =
        inner ℝ (WithLp.toLp 2 ((Fintype.card V : ℝ) • (1 : V → ℝ))) (WithLp.toLp 2 P) ∧
      inner ℝ (WithLp.toLp 2 ((Fintype.card V : ℝ) • (1 : V → ℝ))) (WithLp.toLp 2 P) =
        inner ℝ (WithLp.toLp 2 (D *ᵥ w)) (WithLp.toLp 2 P) ∧
      inner ℝ (WithLp.toLp 2 (D *ᵥ w)) (WithLp.toLp 2 P) =
        inner ℝ (WithLp.toLp 2 w) (WithLp.toLp 2 (D *ᵥ P)) ∧
      inner ℝ (WithLp.toLp 2 w) (WithLp.toLp 2 (D *ᵥ P)) ∈ Set.Icc
        (Finset.univ.inf' Finset.univ_nonempty (D *ᵥ P) * ‖WithLp.toLp 1 w‖)
        (Finset.univ.sup' Finset.univ_nonempty (D *ᵥ P) * ‖WithLp.toLp 1 w‖) :=
  one_line_minimax_chain_inner hD_symm hw (nonneg_inf'_univ_iff.mp hw_min) hP_sum

/-- Two-sided quotient bound `inf' (D *ᵥ P) ≤ |V| / ‖w‖₁ ≤ sup' (D *ᵥ P)` deduced directly from
`Matrix.one_line_minimax_chain` and `0 < ‖WithLp.toLp 1 w‖`. -/
theorem inf'_mulVec_le_card_div_norm_le_sup'_mulVec {D : Matrix V V ℝ} (hD_symm : D.IsSymm)
    {w P : V → ℝ} (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (hP_sum : ∑ v : V, P v = 1) :
    Finset.univ.inf' Finset.univ_nonempty (D *ᵥ P) ≤
        (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
        Finset.univ.sup' Finset.univ_nonempty (D *ᵥ P) := by
  obtain ⟨h1, h2, h3, hlo, hhi⟩ := one_line_minimax_chain hD_symm hw hw_nonneg hP_sum
  have hcard : (Fintype.card V : ℝ) = w ⬝ᵥ (D *ᵥ P) := h1.trans (h2.trans h3)
  have hpos : 0 < ‖WithLp.toLp 1 w‖ := norm_toLp_one_pos_of_mulVec_eq_card_smul_one hw
  exact ⟨(le_div_iff₀ hpos).mpr (hcard ▸ hlo), (div_le_iff₀ hpos).mpr (hcard ▸ hhi)⟩

/-- Form of `Matrix.inf'_mulVec_le_card_div_norm_le_sup'_mulVec` under `0 ≤ Finset.univ.inf' _ w`.
-/
theorem inf'_mulVec_le_card_div_norm_le_sup'_mulVec_of_nonneg_inf' {D : Matrix V V ℝ}
    (hD_symm : D.IsSymm) {w P : V → ℝ} (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1)
    (hw_min : 0 ≤ Finset.univ.inf' Finset.univ_nonempty w) (hP_sum : ∑ v : V, P v = 1) :
    Finset.univ.inf' Finset.univ_nonempty (D *ᵥ P) ≤
        (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
        Finset.univ.sup' Finset.univ_nonempty (D *ᵥ P) :=
  inf'_mulVec_le_card_div_norm_le_sup'_mulVec hD_symm hw (nonneg_inf'_univ_iff.mp hw_min) hP_sum

/-- Two-sided quotient bound written in terms of `∑ v, |w v|`. -/
theorem inf'_mulVec_le_card_div_sum_abs_le_sup'_mulVec {D : Matrix V V ℝ} (hD_symm : D.IsSymm)
    {w P : V → ℝ} (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (hP_sum : ∑ v : V, P v = 1) :
    Finset.univ.inf' Finset.univ_nonempty (D *ᵥ P) ≤
        (Fintype.card V : ℝ) / (∑ v : V, |w v|) ∧
      (Fintype.card V : ℝ) / (∑ v : V, |w v|) ≤
        Finset.univ.sup' Finset.univ_nonempty (D *ᵥ P) := by
  rw [← norm_toLp_one_eq_sum_abs]
  exact inf'_mulVec_le_card_div_norm_le_sup'_mulVec hD_symm hw hw_nonneg hP_sum

end NonnegCurvatureBounds

section SignedCurvatureUpperBound

variable {V : Type*} [Fintype V] [Nonempty V]

/-- For an entrywise nonnegative matrix `D`, an arbitrary signed vector `w`, and a coordinatewise
nonnegative vector `P`, `|w ⬝ᵥ (D *ᵥ P)| ≤ sup' (D *ᵥ P) * ‖WithLp.toLp 1 w‖`. -/
theorem abs_dotProduct_mulVec_le_sup'_mul_norm_toLp_one {D : Matrix V V ℝ}
    (hD_nonneg : ∀ u v, 0 ≤ D u v) (w : V → ℝ) {P : V → ℝ} (hP_nonneg : ∀ v, 0 ≤ P v) :
    |w ⬝ᵥ (D *ᵥ P)| ≤
      Finset.univ.sup' Finset.univ_nonempty (D *ᵥ P) * ‖WithLp.toLp 1 w‖ := by
  have hDP_nonneg : ∀ u : V, 0 ≤ (D *ᵥ P) u := fun u ↦
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (hD_nonneg u v) (hP_nonneg v)
  calc |w ⬝ᵥ (D *ᵥ P)|
      = |∑ u : V, w u * (D *ᵥ P) u| := rfl
    _ ≤ ∑ u : V, |w u * (D *ᵥ P) u| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ u : V, |w u| * (D *ᵥ P) u :=
        Finset.sum_congr rfl fun u _ ↦ by rw [abs_mul, abs_of_nonneg (hDP_nonneg u)]
    _ ≤ ∑ u : V, |w u| * Finset.univ.sup' Finset.univ_nonempty (D *ᵥ P) :=
        Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' (D *ᵥ P) (Finset.mem_univ u)) (abs_nonneg _)
    _ = Finset.univ.sup' Finset.univ_nonempty (D *ᵥ P) * ∑ u : V, |w u| := by
        rw [← Finset.sum_mul, mul_comm]
    _ = Finset.univ.sup' Finset.univ_nonempty (D *ᵥ P) * ‖WithLp.toLp 1 w‖ := by
        rw [norm_toLp_one_eq_sum_abs]

/-- One-sided signed bound `w ⬝ᵥ (D *ᵥ P) ≤ sup' (D *ᵥ P) * ‖WithLp.toLp 1 w‖` for entrywise
nonnegative `D` and `P` and arbitrary `w : V → ℝ`. -/
theorem dotProduct_mulVec_le_sup'_mul_norm_toLp_one {D : Matrix V V ℝ}
    (hD_nonneg : ∀ u v, 0 ≤ D u v) (w : V → ℝ) {P : V → ℝ} (hP_nonneg : ∀ v, 0 ≤ P v) :
    w ⬝ᵥ (D *ᵥ P) ≤
      Finset.univ.sup' Finset.univ_nonempty (D *ᵥ P) * ‖WithLp.toLp 1 w‖ :=
  (le_abs_self _).trans (abs_dotProduct_mulVec_le_sup'_mul_norm_toLp_one hD_nonneg w hP_nonneg)

/-- Signed-curvature upper bound: for any symmetric entrywise nonnegative matrix `D`, any vector
`w : V → ℝ` (without sign restriction) satisfying `D *ᵥ w = (Fintype.card V : ℝ) • 1`, and any
probability vector `P : V → ℝ`, `(Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤ sup' (D *ᵥ P)`. -/
theorem card_div_norm_toLp_one_le_sup'_mulVec {D : Matrix V V ℝ} (hD_symm : D.IsSymm)
    (hD_nonneg : ∀ u v, 0 ≤ D u v) {w P : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hP_nonneg : ∀ v, 0 ≤ P v)
    (hP_sum : ∑ v : V, P v = 1) :
    (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (D *ᵥ P) := by
  have hpos : 0 < ‖WithLp.toLp 1 w‖ := norm_toLp_one_pos_of_mulVec_eq_card_smul_one hw
  rw [div_le_iff₀ hpos, card_eq_dotProduct_mulVec hD_symm hw hP_sum]
  exact dotProduct_mulVec_le_sup'_mul_norm_toLp_one hD_nonneg w hP_nonneg

/-- Signed-curvature upper bound written in terms of `∑ v, |w v|`. -/
theorem card_div_sum_abs_le_sup'_mulVec {D : Matrix V V ℝ} (hD_symm : D.IsSymm)
    (hD_nonneg : ∀ u v, 0 ≤ D u v) {w P : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hP_nonneg : ∀ v, 0 ≤ P v)
    (hP_sum : ∑ v : V, P v = 1) :
    (Fintype.card V : ℝ) / (∑ v : V, |w v|) ≤
      Finset.univ.sup' Finset.univ_nonempty (D *ᵥ P) := by
  rw [← norm_toLp_one_eq_sum_abs]
  exact card_div_norm_toLp_one_le_sup'_mulVec hD_symm hD_nonneg hw hP_nonneg hP_sum

end SignedCurvatureUpperBound

/-! ### 4. `StdSimplex ℝ V` Formulations and Equilibrium Saddle-Point Attainment -/

section EquilibriumAndStdSimplex

variable {V : Type*} [Fintype V]

/-- The normalized equilibrium distribution vector `fun v ↦ w v / ‖WithLp.toLp 1 w‖` associated
with a curvature vector `w : V → ℝ` on a finite type `V`. -/
noncomputable def equilibriumDist (w : V → ℝ) : V → ℝ :=
  fun v ↦ w v / ‖WithLp.toLp 1 w‖

/-- Definitional unfolding of `Matrix.equilibriumDist`. -/
theorem equilibriumDist_def (w : V → ℝ) :
    equilibriumDist w = fun v ↦ w v / ‖WithLp.toLp 1 w‖ := rfl

@[simp, grind =]
theorem equilibriumDist_apply (w : V → ℝ) (v : V) :
    equilibriumDist w v = w v / ‖WithLp.toLp 1 w‖ := rfl

/-- When `w` is coordinatewise nonnegative, `Matrix.equilibriumDist w` is coordinatewise
nonnegative. -/
theorem equilibriumDist_nonneg {w : V → ℝ} (hw_nonneg : ∀ v, 0 ≤ w v) (v : V) :
    0 ≤ equilibriumDist w v :=
  div_nonneg (hw_nonneg v) (norm_nonneg _)

/-- Scalar-multiple representation `equilibriumDist w = (‖WithLp.toLp 1 w‖)⁻¹ • w`. -/
theorem equilibriumDist_eq_inv_norm_smul (w : V → ℝ) :
    equilibriumDist w = (‖WithLp.toLp 1 w‖)⁻¹ • w := by
  ext v
  simp [div_eq_inv_mul]

/-- If `D *ᵥ w = (Fintype.card V : ℝ) • 1`, then `(D *ᵥ equilibriumDist w) u` equals the constant
`(Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖` at every vertex `u : V`. -/
theorem mulVec_equilibriumDist_apply {D : Matrix V V ℝ} {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (u : V) :
    (D *ᵥ equilibriumDist w) u = (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ := by
  rw [equilibriumDist_eq_inv_norm_smul, Matrix.mulVec_smul, hw, Pi.smul_apply, Pi.smul_apply,
    Pi.one_apply, smul_eq_mul, smul_eq_mul, mul_one, inv_mul_eq_div]

section Nonempty

variable [Nonempty V]

/-- When `D *ᵥ w = (Fintype.card V : ℝ) • 1` and `w` is coordinatewise nonnegative on a nonempty
finite type `V`, the coordinates of `Matrix.equilibriumDist w` sum to `1`. -/
theorem sum_equilibriumDist {D : Matrix V V ℝ} {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    ∑ v : V, equilibriumDist w v = 1 := by
  simp only [equilibriumDist_apply, ← Finset.sum_div, ← norm_toLp_one_of_nonneg hw_nonneg]
  exact div_self (norm_toLp_one_pos_of_mulVec_eq_card_smul_one hw).ne'

/-- The normalized equilibrium distribution `Matrix.equilibriumDist w` bundled as an element of
`StdSimplex ℝ V` when `D *ᵥ w = (Fintype.card V : ℝ) • 1` and `w ≥ 0` on a nonempty finite type. -/
noncomputable def equilibriumStdSimplex {D : Matrix V V ℝ} {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    StdSimplex ℝ V where
  weights := Finsupp.equivFunOnFinite.symm (equilibriumDist w)
  nonneg v := equilibriumDist_nonneg hw_nonneg v
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact sum_equilibriumDist hw hw_nonneg

/-- Definitional unfolding of `Matrix.equilibriumStdSimplex`. -/
theorem equilibriumStdSimplex_def {D : Matrix V V ℝ} {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    (equilibriumStdSimplex hw hw_nonneg).weights =
      Finsupp.equivFunOnFinite.symm (equilibriumDist w) := rfl

/-- Function coercion of `(equilibriumStdSimplex hw hw_nonneg).weights` recovers
`Matrix.equilibriumDist w`. -/
theorem coe_weights_equilibriumStdSimplex {D : Matrix V V ℝ} {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    ((equilibriumStdSimplex hw hw_nonneg).weights : V → ℝ) = equilibriumDist w :=
  rfl

@[simp, grind =]
theorem equilibriumStdSimplex_weights_apply {D : Matrix V V ℝ} {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) (v : V) :
    (equilibriumStdSimplex hw hw_nonneg).weights v = w v / ‖WithLp.toLp 1 w‖ :=
  rfl

/-- Applying `D *ᵥ ·` to `(equilibriumStdSimplex hw hw_nonneg).weights` produces the constant
vector with value `(Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖` at every vertex `u : V`. -/
theorem mulVec_equilibriumStdSimplex_apply {D : Matrix V V ℝ} {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) (u : V) :
    (D *ᵥ (equilibriumStdSimplex hw hw_nonneg).weights) u =
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ :=
  mulVec_equilibriumDist_apply hw u

/-- Exact evaluation of `inf' (D *ᵥ P_eq.weights)` at `Matrix.equilibriumStdSimplex`. -/
theorem inf'_mulVec_equilibriumStdSimplex {D : Matrix V V ℝ} {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    Finset.univ.inf' Finset.univ_nonempty (D *ᵥ (equilibriumStdSimplex hw hw_nonneg).weights) =
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ := by
  have hconst : D *ᵥ (equilibriumStdSimplex hw hw_nonneg).weights =
      fun _ ↦ (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ :=
    funext (mulVec_equilibriumStdSimplex_apply hw hw_nonneg)
  rw [hconst, Finset.inf'_const]

/-- Exact evaluation of `sup' (D *ᵥ P_eq.weights)` at `Matrix.equilibriumStdSimplex`. -/
theorem sup'_mulVec_equilibriumStdSimplex {D : Matrix V V ℝ} {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    Finset.univ.sup' Finset.univ_nonempty (D *ᵥ (equilibriumStdSimplex hw hw_nonneg).weights) =
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ := by
  have hconst : D *ᵥ (equilibriumStdSimplex hw hw_nonneg).weights =
      fun _ ↦ (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ :=
    funext (mulVec_equilibriumStdSimplex_apply hw hw_nonneg)
  rw [hconst, Finset.sup'_const]

/-- Huang's one-line inner-product chain specialized to `P : StdSimplex ℝ V`. -/
theorem one_line_minimax_chain_stdSimplex {D : Matrix V V ℝ} (hD_symm : D.IsSymm) {w : V → ℝ}
    (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : StdSimplex ℝ V) :
    (Fintype.card V : ℝ) = ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ P.weights ∧
      ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ P.weights = (D *ᵥ w) ⬝ᵥ P.weights ∧
      (D *ᵥ w) ⬝ᵥ P.weights = w ⬝ᵥ (D *ᵥ P.weights) ∧
      w ⬝ᵥ (D *ᵥ P.weights) ∈ Set.Icc
        (Finset.univ.inf' Finset.univ_nonempty (D *ᵥ P.weights) * ‖WithLp.toLp 1 w‖)
        (Finset.univ.sup' Finset.univ_nonempty (D *ᵥ P.weights) * ‖WithLp.toLp 1 w‖) :=
  one_line_minimax_chain hD_symm hw hw_nonneg P.total_of_fintype

/-- Two-sided minimax inequality specialized to `P : StdSimplex ℝ V`. -/
theorem inf'_mulVec_le_card_div_norm_le_sup'_mulVec_stdSimplex {D : Matrix V V ℝ}
    (hD_symm : D.IsSymm) {w : V → ℝ} (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1)
    (hw_nonneg : ∀ v, 0 ≤ w v) (P : StdSimplex ℝ V) :
    Finset.univ.inf' Finset.univ_nonempty (D *ᵥ P.weights) ≤
        (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
        Finset.univ.sup' Finset.univ_nonempty (D *ᵥ P.weights) :=
  inf'_mulVec_le_card_div_norm_le_sup'_mulVec hD_symm hw hw_nonneg P.total_of_fintype

/-- Signed-curvature upper bound specialized to `P : StdSimplex ℝ V` without any sign condition on
`w`. -/
theorem card_div_norm_toLp_one_le_sup'_mulVec_stdSimplex {D : Matrix V V ℝ} (hD_symm : D.IsSymm)
    (hD_nonneg : ∀ u v, 0 ≤ D u v) {w : V → ℝ} (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1)
    (P : StdSimplex ℝ V) :
    (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (D *ᵥ P.weights) :=
  card_div_norm_toLp_one_le_sup'_mulVec hD_symm hD_nonneg hw P.weights_nonneg P.total_of_fintype

/-- Exact maximin attainment: `Matrix.equilibriumStdSimplex hw hw_nonneg` maximizes
`P ↦ inf' (D *ᵥ P.weights)` over `Set.univ : Set (StdSimplex ℝ V)`. -/
theorem isMaxOn_inf'_mulVec_equilibriumStdSimplex {D : Matrix V V ℝ} (hD_symm : D.IsSymm)
    {w : V → ℝ} (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    IsMaxOn (fun P : StdSimplex ℝ V ↦ Finset.univ.inf' Finset.univ_nonempty (D *ᵥ P.weights))
      Set.univ (equilibriumStdSimplex hw hw_nonneg) := by
  rw [isMaxOn_univ_iff]
  intro P
  rw [inf'_mulVec_equilibriumStdSimplex hw hw_nonneg]
  exact (inf'_mulVec_le_card_div_norm_le_sup'_mulVec_stdSimplex hD_symm hw hw_nonneg P).1

/-- Exact minimax attainment: `Matrix.equilibriumStdSimplex hw hw_nonneg` minimizes
`P ↦ sup' (D *ᵥ P.weights)` over `Set.univ : Set (StdSimplex ℝ V)`. -/
theorem isMinOn_sup'_mulVec_equilibriumStdSimplex {D : Matrix V V ℝ} (hD_symm : D.IsSymm)
    {w : V → ℝ} (hw : D *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    IsMinOn (fun P : StdSimplex ℝ V ↦ Finset.univ.sup' Finset.univ_nonempty (D *ᵥ P.weights))
      Set.univ (equilibriumStdSimplex hw hw_nonneg) := by
  rw [isMinOn_univ_iff]
  intro P
  rw [sup'_mulVec_equilibriumStdSimplex hw hw_nonneg]
  exact (inf'_mulVec_le_card_div_norm_le_sup'_mulVec_stdSimplex hD_symm hw hw_nonneg P).2

end Nonempty

end EquilibriumAndStdSimplex

end Matrix

/-! ### 5. Specializations to `SimpleGraph.distanceMatrix` -/

namespace SimpleGraph

section GeneralGraph

variable {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)

/-- Any solution `w` of `G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1` on a nonempty finite
graph `G` is nonzero. -/
theorem ne_zero_of_distanceMatrix_mulVec_eq_card_smul_one {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) : w ≠ 0 :=
  Matrix.ne_zero_of_mulVec_eq_card_smul_one hw

/-- Any solution `w` of `G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1` on a nonempty finite
graph `G` has strictly positive sum of absolute coordinate values. -/
theorem sum_abs_pos_of_distanceMatrix_mulVec_eq_card_smul_one {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) : 0 < ∑ v : V, |w v| :=
  Matrix.sum_abs_pos_of_mulVec_eq_card_smul_one hw

/-- Any solution `w` of `G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1` on a nonempty finite
graph `G` has strictly positive `ℓ¹` norm. -/
theorem norm_toLp_one_pos_of_distanceMatrix_mulVec_eq_card_smul_one {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) : 0 < ‖WithLp.toLp 1 w‖ :=
  Matrix.norm_toLp_one_pos_of_mulVec_eq_card_smul_one hw

/-- Existence of a solution `w` to `G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1` on a
nonempty finite graph `G` forces `Nontrivial V`. -/
theorem nontrivial_of_distanceMatrix_mulVec_eq_card_smul_one {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) : Nontrivial V :=
  Matrix.nontrivial_of_diag_zero_of_mulVec_eq_card_smul_one (G.distanceMatrix_self ℝ) hw

/-- Existence of a solution `w` to `G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1` on a
nonempty finite graph `G` forces `2 ≤ Fintype.card V`. -/
theorem two_le_card_of_distanceMatrix_mulVec_eq_card_smul_one {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) : 2 ≤ Fintype.card V :=
  Matrix.two_le_card_of_diag_zero_of_mulVec_eq_card_smul_one (G.distanceMatrix_self ℝ) hw

/-- Huang's one-line inner-product chain for the distance matrix `G.distanceMatrix ℝ` of a finite
simple graph `G`. -/
theorem one_line_minimax_chain {w P : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (hP_sum : ∑ v : V, P v = 1) :
    (Fintype.card V : ℝ) = ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ P ∧
      ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ P = (G.distanceMatrix ℝ *ᵥ w) ⬝ᵥ P ∧
      (G.distanceMatrix ℝ *ᵥ w) ⬝ᵥ P = w ⬝ᵥ (G.distanceMatrix ℝ *ᵥ P) ∧
      w ⬝ᵥ (G.distanceMatrix ℝ *ᵥ P) ∈ Set.Icc
        (Finset.univ.inf' Finset.univ_nonempty (G.distanceMatrix ℝ *ᵥ P) * ‖WithLp.toLp 1 w‖)
        (Finset.univ.sup' Finset.univ_nonempty (G.distanceMatrix ℝ *ᵥ P) * ‖WithLp.toLp 1 w‖) :=
  Matrix.one_line_minimax_chain (G.isSymm_distanceMatrix ℝ) hw hw_nonneg hP_sum

/-- Two-sided Steinerberger–Huang curvature bound for `G.distanceMatrix ℝ` under `w ≥ 0`. -/
theorem inf'_distanceMatrix_mulVec_le_card_div_norm_le_sup' {w P : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (hP_sum : ∑ v : V, P v = 1) :
    Finset.univ.inf' Finset.univ_nonempty (G.distanceMatrix ℝ *ᵥ P) ≤
        (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
        Finset.univ.sup' Finset.univ_nonempty (G.distanceMatrix ℝ *ᵥ P) :=
  Matrix.inf'_mulVec_le_card_div_norm_le_sup'_mulVec
    (G.isSymm_distanceMatrix ℝ) hw hw_nonneg hP_sum

/-- Signed-curvature upper bound for `G.distanceMatrix ℝ`, requiring no sign condition on `w`. -/
theorem card_div_norm_toLp_one_le_sup'_distanceMatrix_mulVec {w P : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hP_nonneg : ∀ v, 0 ≤ P v)
    (hP_sum : ∑ v : V, P v = 1) :
    (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (G.distanceMatrix ℝ *ᵥ P) :=
  Matrix.card_div_norm_toLp_one_le_sup'_mulVec (G.isSymm_distanceMatrix ℝ) G.distanceMatrix_nonneg
    hw hP_nonneg hP_sum

/-- Huang's one-line inner-product chain for `G.distanceMatrix ℝ` on `StdSimplex ℝ V`. -/
theorem one_line_minimax_chain_stdSimplex {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : StdSimplex ℝ V) :
    (Fintype.card V : ℝ) = ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ P.weights ∧
      ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ P.weights =
        (G.distanceMatrix ℝ *ᵥ w) ⬝ᵥ P.weights ∧
      (G.distanceMatrix ℝ *ᵥ w) ⬝ᵥ P.weights = w ⬝ᵥ (G.distanceMatrix ℝ *ᵥ P.weights) ∧
      w ⬝ᵥ (G.distanceMatrix ℝ *ᵥ P.weights) ∈ Set.Icc
        (Finset.univ.inf' Finset.univ_nonempty (G.distanceMatrix ℝ *ᵥ P.weights) *
          ‖WithLp.toLp 1 w‖)
        (Finset.univ.sup' Finset.univ_nonempty (G.distanceMatrix ℝ *ᵥ P.weights) *
          ‖WithLp.toLp 1 w‖) :=
  Matrix.one_line_minimax_chain_stdSimplex (G.isSymm_distanceMatrix ℝ) hw hw_nonneg P

/-- Two-sided curvature bound for `G.distanceMatrix ℝ` on `StdSimplex ℝ V`. -/
theorem inf'_distanceMatrix_mulVec_le_card_div_norm_le_sup'_stdSimplex {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : StdSimplex ℝ V) :
    Finset.univ.inf' Finset.univ_nonempty (G.distanceMatrix ℝ *ᵥ P.weights) ≤
        (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
        Finset.univ.sup' Finset.univ_nonempty (G.distanceMatrix ℝ *ᵥ P.weights) :=
  Matrix.inf'_mulVec_le_card_div_norm_le_sup'_mulVec_stdSimplex
    (G.isSymm_distanceMatrix ℝ) hw hw_nonneg P

/-- Signed-curvature upper bound for `G.distanceMatrix ℝ` on `StdSimplex ℝ V` without any sign
condition on `w`. -/
theorem card_div_norm_toLp_one_le_sup'_distanceMatrix_stdSimplex {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (P : StdSimplex ℝ V) :
    (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (G.distanceMatrix ℝ *ᵥ P.weights) :=
  Matrix.card_div_norm_toLp_one_le_sup'_mulVec_stdSimplex (G.isSymm_distanceMatrix ℝ)
    G.distanceMatrix_nonneg hw P

/-- Exact maximin attainment on `StdSimplex ℝ V` for `G.distanceMatrix ℝ`. -/
theorem isMaxOn_inf'_distanceMatrix_equilibriumStdSimplex {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    IsMaxOn (fun P : StdSimplex ℝ V ↦
        Finset.univ.inf' Finset.univ_nonempty (G.distanceMatrix ℝ *ᵥ P.weights))
      Set.univ (Matrix.equilibriumStdSimplex hw hw_nonneg) :=
  Matrix.isMaxOn_inf'_mulVec_equilibriumStdSimplex (G.isSymm_distanceMatrix ℝ) hw hw_nonneg

/-- Exact minimax attainment on `StdSimplex ℝ V` for `G.distanceMatrix ℝ`. -/
theorem isMinOn_sup'_distanceMatrix_equilibriumStdSimplex {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    IsMinOn (fun P : StdSimplex ℝ V ↦
        Finset.univ.sup' Finset.univ_nonempty (G.distanceMatrix ℝ *ᵥ P.weights))
      Set.univ (Matrix.equilibriumStdSimplex hw hw_nonneg) :=
  Matrix.isMinOn_sup'_mulVec_equilibriumStdSimplex (G.isSymm_distanceMatrix ℝ) hw hw_nonneg

end GeneralGraph

section ConnectedGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- On a connected finite graph `G` (without a separate `[Nonempty V]` assumption), any solution `w`
of `G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1` is nonzero. -/
theorem Connected.ne_zero_of_distanceMatrix_mulVec_eq_card_smul_one (hG : G.Connected) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) : w ≠ 0 :=
  @SimpleGraph.ne_zero_of_distanceMatrix_mulVec_eq_card_smul_one V _ hG.nonempty G w hw

/-- On a connected finite graph `G`, any solution `w` of
`G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1` has strictly positive sum of absolute
coordinate values. -/
theorem Connected.sum_abs_pos_of_distanceMatrix_mulVec_eq_card_smul_one (hG : G.Connected)
    {w : V → ℝ} (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) :
    0 < ∑ v : V, |w v| :=
  @SimpleGraph.sum_abs_pos_of_distanceMatrix_mulVec_eq_card_smul_one V _ hG.nonempty G w hw

/-- On a connected finite graph `G`, any solution `w` of
`G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1` has strictly positive `ℓ¹` norm. -/
theorem Connected.norm_pos_of_distanceMatrix_mulVec_eq_card_smul_one (hG : G.Connected) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) : 0 < ‖WithLp.toLp 1 w‖ :=
  @SimpleGraph.norm_toLp_one_pos_of_distanceMatrix_mulVec_eq_card_smul_one V _ hG.nonempty G w hw

/-- On a connected finite graph `G`, existence of `w` with
`G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1` forces `Nontrivial V`. -/
theorem Connected.nontrivial_of_distanceMatrix_mulVec_eq_card_smul_one (hG : G.Connected)
    {w : V → ℝ} (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) : Nontrivial V :=
  @SimpleGraph.nontrivial_of_distanceMatrix_mulVec_eq_card_smul_one V _ hG.nonempty G w hw

/-- On a connected finite graph `G`, existence of `w` with
`G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1` forces `2 ≤ Fintype.card V`. -/
theorem Connected.two_le_card_of_distanceMatrix_mulVec_eq_card_smul_one (hG : G.Connected)
    {w : V → ℝ} (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) :
    2 ≤ Fintype.card V :=
  @SimpleGraph.two_le_card_of_distanceMatrix_mulVec_eq_card_smul_one V _ hG.nonempty G w hw

/-- Huang's one-line inner-product chain on a connected finite graph `G`, deriving nonemptiness of
`V` directly from `hG.nonempty`. -/
theorem Connected.one_line_minimax_chain (hG : G.Connected) {w P : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (hP_sum : ∑ v : V, P v = 1) :
    (Fintype.card V : ℝ) = ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ P ∧
      ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ P = (G.distanceMatrix ℝ *ᵥ w) ⬝ᵥ P ∧
      (G.distanceMatrix ℝ *ᵥ w) ⬝ᵥ P = w ⬝ᵥ (G.distanceMatrix ℝ *ᵥ P) ∧
      w ⬝ᵥ (G.distanceMatrix ℝ *ᵥ P) ∈ Set.Icc
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hG.nonempty) (G.distanceMatrix ℝ *ᵥ P) *
          ‖WithLp.toLp 1 w‖)
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.nonempty) (G.distanceMatrix ℝ *ᵥ P) *
          ‖WithLp.toLp 1 w‖) := by
  have hV : Nonempty V := hG.nonempty
  exact SimpleGraph.one_line_minimax_chain G hw hw_nonneg hP_sum

/-- Two-sided Steinerberger–Huang curvature bound on a connected finite graph `G`. -/
theorem Connected.inf'_distanceMatrix_le_card_div_norm_le_sup' (hG : G.Connected) {w P : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (hP_sum : ∑ v : V, P v = 1) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hG.nonempty) (G.distanceMatrix ℝ *ᵥ P) ≤
        (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.nonempty) (G.distanceMatrix ℝ *ᵥ P) := by
  have hV : Nonempty V := hG.nonempty
  exact SimpleGraph.inf'_distanceMatrix_mulVec_le_card_div_norm_le_sup' G hw hw_nonneg hP_sum

/-- Signed-curvature upper bound on a connected finite graph `G` without any sign condition on `w`.
-/
theorem Connected.card_div_norm_le_sup'_distanceMatrix_mulVec (hG : G.Connected) {w P : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hP_nonneg : ∀ v, 0 ≤ P v)
    (hP_sum : ∑ v : V, P v = 1) :
    (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.nonempty) (G.distanceMatrix ℝ *ᵥ P) := by
  have hV : Nonempty V := hG.nonempty
  exact SimpleGraph.card_div_norm_toLp_one_le_sup'_distanceMatrix_mulVec G hw hP_nonneg hP_sum

/-- Huang's one-line inner-product chain on `StdSimplex ℝ V` for a connected finite graph `G`. -/
theorem Connected.one_line_minimax_chain_stdSimplex (hG : G.Connected) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : StdSimplex ℝ V) :
    (Fintype.card V : ℝ) = ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ P.weights ∧
      ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ P.weights =
        (G.distanceMatrix ℝ *ᵥ w) ⬝ᵥ P.weights ∧
      (G.distanceMatrix ℝ *ᵥ w) ⬝ᵥ P.weights = w ⬝ᵥ (G.distanceMatrix ℝ *ᵥ P.weights) ∧
      w ⬝ᵥ (G.distanceMatrix ℝ *ᵥ P.weights) ∈ Set.Icc
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hG.nonempty)
          (G.distanceMatrix ℝ *ᵥ P.weights) * ‖WithLp.toLp 1 w‖)
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.nonempty)
          (G.distanceMatrix ℝ *ᵥ P.weights) * ‖WithLp.toLp 1 w‖) := by
  have hV : Nonempty V := hG.nonempty
  exact SimpleGraph.one_line_minimax_chain_stdSimplex G hw hw_nonneg P

/-- Two-sided curvature bound on `StdSimplex ℝ V` for a connected finite graph `G`. -/
theorem Connected.inf'_distanceMatrix_le_card_div_norm_le_sup'_stdSimplex (hG : G.Connected)
    {w : V → ℝ} (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1)
    (hw_nonneg : ∀ v, 0 ≤ w v) (P : StdSimplex ℝ V) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hG.nonempty)
          (G.distanceMatrix ℝ *ᵥ P.weights) ≤
        (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.nonempty)
          (G.distanceMatrix ℝ *ᵥ P.weights) := by
  have hV : Nonempty V := hG.nonempty
  exact SimpleGraph.inf'_distanceMatrix_mulVec_le_card_div_norm_le_sup'_stdSimplex G hw hw_nonneg P

/-- Signed-curvature upper bound on `StdSimplex ℝ V` for a connected finite graph `G` without any
sign condition on `w`. -/
theorem Connected.card_div_norm_le_sup'_distanceMatrix_stdSimplex (hG : G.Connected) {w : V → ℝ}
    (hw : G.distanceMatrix ℝ *ᵥ w = (Fintype.card V : ℝ) • 1) (P : StdSimplex ℝ V) :
    (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.nonempty)
        (G.distanceMatrix ℝ *ᵥ P.weights) := by
  have hV : Nonempty V := hG.nonempty
  exact SimpleGraph.card_div_norm_toLp_one_le_sup'_distanceMatrix_stdSimplex G hw P

end ConnectedGraph

end SimpleGraph

/-! ### 6. Specializations to `Metric.distMatrix` -/

namespace Metric

/-- The real distance matrix `(dist u v)_{u, v ∈ V}` of a type `V` equipped with a distance
function. -/
def distMatrix (V : Type*) [Dist V] : Matrix V V ℝ :=
  Matrix.of fun u v ↦ dist u v

/-- Definitional unfolding of `Metric.distMatrix`. -/
theorem distMatrix_def (V : Type*) [Dist V] :
    distMatrix V = Matrix.of fun u v ↦ dist u v := rfl

@[simp, grind =]
theorem distMatrix_apply (V : Type*) [Dist V] (u v : V) :
    distMatrix V u v = dist u v := rfl

/-- The distance matrix `Metric.distMatrix V` of any pseudometric space `V` is symmetric. -/
theorem isSymm_distMatrix (V : Type*) [PseudoMetricSpace V] :
    (distMatrix V).IsSymm :=
  Matrix.ext fun u v ↦ dist_comm v u

section FinitePseudoMetric

variable {V : Type*} [PseudoMetricSpace V] [Fintype V] [Nonempty V]

/-- Any solution `w` of `Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1` on a nonempty finite
pseudometric space `V` is nonzero. -/
theorem ne_zero_of_distMatrix_mulVec_eq_card_smul_one {w : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1) : w ≠ 0 :=
  Matrix.ne_zero_of_mulVec_eq_card_smul_one hw

/-- Any solution `w` of `Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1` on a nonempty finite
pseudometric space `V` has strictly positive sum of absolute coordinate values. -/
theorem sum_abs_pos_of_distMatrix_mulVec_eq_card_smul_one {w : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1) : 0 < ∑ v : V, |w v| :=
  Matrix.sum_abs_pos_of_mulVec_eq_card_smul_one hw

/-- Any solution `w` of `Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1` on a nonempty finite
pseudometric space `V` has strictly positive `ℓ¹` norm. -/
theorem norm_toLp_one_pos_of_distMatrix_mulVec_eq_card_smul_one {w : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1) : 0 < ‖WithLp.toLp 1 w‖ :=
  Matrix.norm_toLp_one_pos_of_mulVec_eq_card_smul_one hw

/-- Existence of a solution `w` to `Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1` on a
nonempty finite pseudometric space `V` forces `Nontrivial V`. -/
theorem nontrivial_of_distMatrix_mulVec_eq_card_smul_one {w : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1) : Nontrivial V :=
  Matrix.nontrivial_of_diag_zero_of_mulVec_eq_card_smul_one (fun v ↦ by simp) hw

/-- Existence of a solution `w` to `Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1` on a
nonempty finite pseudometric space `V` forces `2 ≤ Fintype.card V`. -/
theorem two_le_card_of_distMatrix_mulVec_eq_card_smul_one {w : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1) : 2 ≤ Fintype.card V :=
  Matrix.two_le_card_of_diag_zero_of_mulVec_eq_card_smul_one (fun v ↦ by simp) hw

/-- Huang's one-line inner-product chain for the distance matrix `Metric.distMatrix V` of a
nonempty finite pseudometric space `V`. -/
theorem one_line_minimax_chain {w P : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (hP_sum : ∑ v : V, P v = 1) :
    (Fintype.card V : ℝ) = ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ P ∧
      ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ P = (Metric.distMatrix V *ᵥ w) ⬝ᵥ P ∧
      (Metric.distMatrix V *ᵥ w) ⬝ᵥ P = w ⬝ᵥ (Metric.distMatrix V *ᵥ P) ∧
      w ⬝ᵥ (Metric.distMatrix V *ᵥ P) ∈ Set.Icc
        (Finset.univ.inf' Finset.univ_nonempty (Metric.distMatrix V *ᵥ P) * ‖WithLp.toLp 1 w‖)
        (Finset.univ.sup' Finset.univ_nonempty (Metric.distMatrix V *ᵥ P) * ‖WithLp.toLp 1 w‖) :=
  Matrix.one_line_minimax_chain (Metric.isSymm_distMatrix V) hw hw_nonneg hP_sum

/-- Two-sided curvature bound for `Metric.distMatrix V` under `w ≥ 0`. -/
theorem inf'_distMatrix_mulVec_le_card_div_norm_le_sup' {w P : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (hP_sum : ∑ v : V, P v = 1) :
    Finset.univ.inf' Finset.univ_nonempty (Metric.distMatrix V *ᵥ P) ≤
        (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
        Finset.univ.sup' Finset.univ_nonempty (Metric.distMatrix V *ᵥ P) :=
  Matrix.inf'_mulVec_le_card_div_norm_le_sup'_mulVec
    (Metric.isSymm_distMatrix V) hw hw_nonneg hP_sum

/-- Signed-curvature upper bound for `Metric.distMatrix V` without any sign condition on `w`. -/
theorem card_div_norm_toLp_one_le_sup'_distMatrix_mulVec {w P : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1) (hP_nonneg : ∀ v, 0 ≤ P v)
    (hP_sum : ∑ v : V, P v = 1) :
    (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (Metric.distMatrix V *ᵥ P) :=
  Matrix.card_div_norm_toLp_one_le_sup'_mulVec (Metric.isSymm_distMatrix V)
    (fun u v ↦ by simp [dist_nonneg]) hw hP_nonneg hP_sum

/-- Huang's one-line inner-product chain for `Metric.distMatrix V` on `StdSimplex ℝ V`. -/
theorem one_line_minimax_chain_stdSimplex {w : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : StdSimplex ℝ V) :
    (Fintype.card V : ℝ) = ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ P.weights ∧
      ((Fintype.card V : ℝ) • (1 : V → ℝ)) ⬝ᵥ P.weights =
        (Metric.distMatrix V *ᵥ w) ⬝ᵥ P.weights ∧
      (Metric.distMatrix V *ᵥ w) ⬝ᵥ P.weights = w ⬝ᵥ (Metric.distMatrix V *ᵥ P.weights) ∧
      w ⬝ᵥ (Metric.distMatrix V *ᵥ P.weights) ∈ Set.Icc
        (Finset.univ.inf' Finset.univ_nonempty (Metric.distMatrix V *ᵥ P.weights) *
          ‖WithLp.toLp 1 w‖)
        (Finset.univ.sup' Finset.univ_nonempty (Metric.distMatrix V *ᵥ P.weights) *
          ‖WithLp.toLp 1 w‖) :=
  Matrix.one_line_minimax_chain_stdSimplex (Metric.isSymm_distMatrix V) hw hw_nonneg P

/-- Two-sided curvature bound for `Metric.distMatrix V` on `StdSimplex ℝ V`. -/
theorem inf'_distMatrix_mulVec_le_card_div_norm_le_sup'_stdSimplex {w : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v)
    (P : StdSimplex ℝ V) :
    Finset.univ.inf' Finset.univ_nonempty (Metric.distMatrix V *ᵥ P.weights) ≤
        (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ∧
      (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
        Finset.univ.sup' Finset.univ_nonempty (Metric.distMatrix V *ᵥ P.weights) :=
  Matrix.inf'_mulVec_le_card_div_norm_le_sup'_mulVec_stdSimplex
    (Metric.isSymm_distMatrix V) hw hw_nonneg P

/-- Signed-curvature upper bound for `Metric.distMatrix V` on `StdSimplex ℝ V` without any sign
condition on `w`. -/
theorem card_div_norm_toLp_one_le_sup'_distMatrix_stdSimplex {w : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1) (P : StdSimplex ℝ V) :
    (Fintype.card V : ℝ) / ‖WithLp.toLp 1 w‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (Metric.distMatrix V *ᵥ P.weights) :=
  Matrix.card_div_norm_toLp_one_le_sup'_mulVec_stdSimplex (Metric.isSymm_distMatrix V)
    (fun u v ↦ by simp [dist_nonneg]) hw P

/-- Exact maximin attainment on `StdSimplex ℝ V` for `Metric.distMatrix V`. -/
theorem isMaxOn_inf'_distMatrix_equilibriumStdSimplex {w : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    IsMaxOn (fun P : StdSimplex ℝ V ↦
        Finset.univ.inf' Finset.univ_nonempty (Metric.distMatrix V *ᵥ P.weights))
      Set.univ (Matrix.equilibriumStdSimplex hw hw_nonneg) :=
  Matrix.isMaxOn_inf'_mulVec_equilibriumStdSimplex (Metric.isSymm_distMatrix V) hw hw_nonneg

/-- Exact minimax attainment on `StdSimplex ℝ V` for `Metric.distMatrix V`. -/
theorem isMinOn_sup'_distMatrix_equilibriumStdSimplex {w : V → ℝ}
    (hw : Metric.distMatrix V *ᵥ w = (Fintype.card V : ℝ) • 1) (hw_nonneg : ∀ v, 0 ≤ w v) :
    IsMinOn (fun P : StdSimplex ℝ V ↦
        Finset.univ.sup' Finset.univ_nonempty (Metric.distMatrix V *ᵥ P.weights))
      Set.univ (Matrix.equilibriumStdSimplex hw hw_nonneg) :=
  Matrix.isMinOn_sup'_mulVec_equilibriumStdSimplex (Metric.isSymm_distMatrix V) hw hw_nonneg

end FinitePseudoMetric

end Metric

end Papers.arxiv_2405_13047
