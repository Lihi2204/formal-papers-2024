/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinit Ranjan, Bartolomeo Stellato,
   "Verification of first-order methods for parametric quadratic optimization",
   arXiv:2403.03331, https://arxiv.org/abs/2403.03331, DOI:
   https://doi.org/10.1007/s10107-025-02261-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Optimization.Conic.RankOneLift

/-!
# Constraint Tightening via RLT, Multi-Step Bound Propagation, and PLANET Cuts

Complete formalization of Section 4.4 ("Tightening the relaxation") of Ranjan and Stellato,
*Verification of First-Order Methods for Parametric Quadratic Optimization*
(`arXiv:2403.03331`, `perf_verify_qp.tex`), built on
`PaperLib.Optimization.Conic.RankOneLift`:

1. **RLT box inequalities and converse recovery (`IsRltRelaxedBox`)**: outer-product box equivalence
   over `l ≤ u` (`l > u` counterexample), `IsRltRelaxedBox l u z M`, forward validity at
   `vecMulVec z z`, `Fin 2` degenerate-box `l = u` counterexample without `Matrix.rankOneLift`, and
   sharp converses under `l < u` or `l ≤ u` with `rankOneLift`.
2. **Initial $\ell_p$-ball bounds, dual-norm tightness, and multi-step bound propagation**:
   `[c - r, c + r]` bounds for $\ell_p$-balls ($1 \le p \le \infty$) with exactness at $p = \infty$,
   dominance of `lpAffineLower`/`lpAffineUpper` over interval bounds (equality at $p = \infty$,
   strict improvement on `Fin 2` for $p \in \{1, 2\}$), two-term affine-step combinators, and
   inductive $K$-step propagators (`propagateStepBounds`, `propagateStepBoundsLp`).
3. **Vector PLANET relaxation, RLT lifting, and varying-threshold repairs**: `planetDiagMat`,
   `planetVecOffset`, `planetRltLiftedExpr`, `Fin 2` counterexample to the naive varying-threshold
   secant, conservative `vecMax l_x u_l` repair, and joint `(x, l)` difference-variable PLANET cut
   with `(3, 2)`-block RLT trace lift strictly tightening `u_y` on `Fin 2`.

## Main declarations

In `namespace Papers.arxiv_2403_03331`:
- `mem_boxSet_iff_vecMulVec_nonneg`, `vecMulVec_nonneg_of_gt_counterexample`, `IsRltRelaxedBox`,
  `isRltRelaxedBox_vecMulVec_of_mem_boxSet`, `rlt_degenerate_box_counterexample`,
  `mem_boxSet_of_isRltRelaxedBox_of_lt`, `mem_boxSet_of_isRltRelaxedBox_of_posSemidef_rankOneLift`.
- `mem_boxSet_of_piLp_norm_sub_le`, `mem_boxSet_iff_piLp_top_norm_sub_le`,
  `intervalAffineLower_sub_add_eq_lpAffineLower_one`,
  `intervalAffineUpper_sub_add_eq_lpAffineUpper_one`,
  `intervalAffineLower_sub_add_le_lpAffineLower`, `lpAffineUpper_le_intervalAffineUpper_sub_add`,
  `lpAffine_strict_tighter_than_intervalAffine_fin_two`.
- `mulVec_eq_iff_eq_inv_mul_add`, `affineStepBoxLower`, `affineStepBoxUpper`,
  `mem_boxSet_affineStepBox`, `affineStepBoxLpLower`, `affineStepBoxLpUpper`,
  `mem_boxSet_affineStepBoxLp`, `affineStepLpLpLower`, `affineStepLpLpUpper`,
  `mem_boxSet_affineStepLpLp`, `propagateStepBounds`, `mem_boxSet_propagateStepBounds`,
  `isRltRelaxedBox_propagateStepBounds`, `propagateStepBoundsLp`,
  `mem_boxSet_propagateStepBoundsLp`, `isRltRelaxedBox_propagateStepBoundsLp`.
- `planetDiagMat`, `planetVecOffset`, `planet_vec_le`, `planet_vec_le_const`,
  `vecMulVec_planet_sub_eq`, `planet_rlt_exact_nonneg`, `planetRltLiftedExpr`,
  `vecMulVec_planet_eq_planetRltLiftedExpr`, `planetRltLiftedExpr_nonneg`,
  `planet_varying_threshold_counterexample`, `planet_vec_le_conservative_varying`,
  `planetRltLiftedExpr_nonneg_conservative_varying`, `jointPlanetSlope`, `jointPlanetOffset`,
  `jointPlanet_le`, `jointPlanetRltTraceMat`, `jointPlanetRltLiftedExpr`,
  `jointPlanet_rlt_exact_eq_lifted`, `jointPlanetRltLiftedExpr_nonneg`,
  `jointPlanet_strict_tightening_witness_fin_two`.

## Source correspondence

Formalizes `perf_verify_qp.tex`, Section 4.4
(`\label{subsec:tightening_sdp}`, lines 1060–1190):
- Lines 1063–1073: `mem_boxSet_iff_vecMulVec_nonneg`, `vecMulVec_nonneg_of_gt_counterexample`.
- `\label{eq:rltderivation}` (lines 1074–1088): `IsRltRelaxedBox`,
  `isRltRelaxedBox_vecMulVec_of_mem_boxSet`, `rlt_degenerate_box_counterexample`,
  `mem_boxSet_of_isRltRelaxedBox_of_lt`, `mem_boxSet_iff_exists_isRltRelaxedBox_of_lt`,
  `mem_boxSet_of_isRltRelaxedBox_of_posSemidef_rankOneLift`,
  `mem_boxSet_iff_exists_isRltRelaxedBox_and_posSemidef_rankOneLift`.
- Lines 1099–1106: `mem_boxSet_of_piLp_norm_sub_le`, `mem_boxSet_iff_piLp_top_norm_sub_le`.
- `\label{eq:direct_affine_step}`, `\label{eq:max_boundprop}` (lines 1109–1148):
  `intervalAffineLower_sub_add_eq_lpAffineLower_one`,
  `intervalAffineUpper_sub_add_eq_lpAffineUpper_one`,
  `intervalAffineLower_sub_add_le_lpAffineLower`, `lpAffineUpper_le_intervalAffineUpper_sub_add`,
  `lpAffine_strict_tighter_than_intervalAffine_fin_two`, `mulVec_eq_iff_eq_inv_mul_add`,
  `affineStepBoxLower`, `affineStepBoxUpper`, `mem_boxSet_affineStepBox`,
  `affineStepBoxLpLower`, `affineStepBoxLpUpper`, `mem_boxSet_affineStepBoxLp`,
  `affineStepLpLpLower`, `affineStepLpLpUpper`, `mem_boxSet_affineStepLpLp`,
  `propagateStepBounds`, `mem_boxSet_propagateStepBounds`, `isRltRelaxedBox_propagateStepBounds`,
  `propagateStepBoundsLp`, `mem_boxSet_propagateStepBoundsLp`,
  `isRltRelaxedBox_propagateStepBoundsLp`.
- `\label{eqn:planet_ineq}`,
  `\label{eq:planet_rlt_lifted}` (lines 1151–1189):
  `planetDiagMat`, `planetVecOffset`, `planet_vec_le`, `planet_vec_le_const`,
  `vecMulVec_planet_sub_eq`, `planet_rlt_exact_nonneg`, `planetRltLiftedExpr`,
  `vecMulVec_planet_eq_planetRltLiftedExpr`, `planetRltLiftedExpr_nonneg`,
  `planet_varying_threshold_counterexample`, `planet_vec_le_conservative_varying`,
  `planetRltLiftedExpr_nonneg_conservative_varying`, `jointPlanetSlope`, `jointPlanetOffset`,
  `jointPlanet_le`, `jointPlanetRltTraceMat`, `jointPlanetRltLiftedExpr`,
  `jointPlanet_rlt_exact_eq_lifted`, `jointPlanetRltLiftedExpr_nonneg`,
  `jointPlanet_strict_tightening_witness_fin_two`.

## Formalization notes

Two genuine oversights in Section 4.4 of `perf_verify_qp.tex` are
formalized with machine-checked counterexamples and sharp repaired theorems:

1. **Degenerate-box failure of standalone RLT converse (line 1085 vs Section 1.1 line 224)**:
   Line 1085 claims `\eqref{eq:rltderivation}` (`IsRltRelaxedBox`) implies
   $\underline{z} \le z \le \overline{z}$ (Sherali–Tuncbilek Proposition 1), whereas Section 1.1
   (line 224) and Section 5.1 (`z^0 = 0`) encode equalities via $\underline{z}_i = \overline{z}_i$.
   At $\underline{z} = \overline{z} = 0$ and $M = 0 \succeq 0$, all three RLT matrices vanish for
   every $z$, refuted on `Fin 2` at `z = ![1, 0]` (`rlt_degenerate_box_counterexample`). Recovery
   holds under $\underline{z}_i < \overline{z}_i$ (`mem_boxSet_of_isRltRelaxedBox_of_lt`) or on
   $\underline{z}_i \le \overline{z}_i$ with `[[M, z], [zᵀ, 1]] ⪰ 0`
   (`mem_boxSet_of_isRltRelaxedBox_of_posSemidef_rankOneLift`).
2. **Invalidity of the single-variable PLANET secant for varying $l(\theta)$ (lines 1153–1158)**:
   Lines 1153–1158 claim `\eqref{eqn:planet_ineq}` holds for $y = \max\{x, l(\theta)\}$ using
   $\underline{y} = \max\{\underline{x}, l_l\}$ and $\overline{y} = \max\{\overline{x}, u_l\}$. At
   $x = \underline{x} = 0$ and $l(\theta) = u_l = 2$ on $[0, 1] \times [0, 2]$, $y = 2$ exceeds the
   secant value $0$ (`planet_varying_threshold_counterexample`). Repaired either by replacing
   $\underline{y}$ with $\max\{\underline{x}, u_l\}$ (`planet_vec_le_conservative_varying`), or via
   the shifted difference $x_i - l_i \in [\underline{x}_i - u_{l,i}, \overline{x}_i - l_{l,i}]$ and
   its $(3, 2)$-block RLT trace lift (`jointPlanet_le`, `jointPlanetRltLiftedExpr_nonneg`,
   `jointPlanet_strict_tightening_witness_fin_two`).
-/

@[expose] public section

open scoped Matrix ENNReal

namespace Papers.arxiv_2403_03331

open Optimization

/-! ### 1. RLT box inequalities, degenerate-box counterexample, and converse recovery -/

section RltBox

/-- **Exact outer-product box equivalence**: when `∀ i, l i ≤ u i`, membership `z ∈ Set.boxSet l u`
is equivalent to entrywise nonnegativity of `vecMulVec (u - z) (u - z)`,
`vecMulVec (z - l) (z - l)`, and `vecMulVec (u - z) (z - l)`. -/
theorem mem_boxSet_iff_vecMulVec_nonneg {d : Type*} {l u : d → ℝ} (hlu : ∀ i, l i ≤ u i)
    (z : d → ℝ) :
    z ∈ Set.boxSet l u ↔
      (∀ i j, 0 ≤ Matrix.vecMulVec (u - z) (u - z) i j) ∧
        (∀ i j, 0 ≤ Matrix.vecMulVec (z - l) (z - l) i j) ∧
        (∀ i j, 0 ≤ Matrix.vecMulVec (u - z) (z - l) i j) := by
  rw [Set.mem_boxSet_iff]
  refine ⟨fun hz ↦ ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩, fun ⟨_, _, hcr⟩ i ↦ ?_⟩
  · simp only [Matrix.vecMulVec_apply, Pi.sub_apply]
    exact mul_nonneg (sub_nonneg.mpr (hz i).2) (sub_nonneg.mpr (hz j).2)
  · simp only [Matrix.vecMulVec_apply, Pi.sub_apply]
    exact mul_nonneg (sub_nonneg.mpr (hz i).1) (sub_nonneg.mpr (hz j).1)
  · simp only [Matrix.vecMulVec_apply, Pi.sub_apply]
    exact mul_nonneg (sub_nonneg.mpr (hz i).2) (sub_nonneg.mpr (hz j).1)
  · have hci := hcr i i; simp only [Matrix.vecMulVec_apply, Pi.sub_apply] at hci
    have hlu_i := hlu i
    constructor <;> by_contra! hbad
    · linarith [mul_neg_of_pos_of_neg (by linarith : 0 < u i - z i) (by linarith : z i - l i < 0)]
    · linarith [mul_neg_of_neg_of_pos (by linarith : u i - z i < 0) (by linarith : 0 < z i - l i)]

/-- **Sharpness of `∀ i, l i ≤ u i` in `mem_boxSet_iff_vecMulVec_nonneg`**: for `l = ![1]`,
`u = ![0]`, and `z = ![1 / 2]`, all three outer-product matrices are entrywise nonnegative
(`= 1 / 4`), yet `z ∉ Set.boxSet l u`. -/
theorem vecMulVec_nonneg_of_gt_counterexample :
    let l : Fin 1 → ℝ := ![1]; let u : Fin 1 → ℝ := ![0]; let z : Fin 1 → ℝ := ![1 / 2]
    u 0 < l 0 ∧ (∀ i j, 0 ≤ Matrix.vecMulVec (u - z) (u - z) i j) ∧
      (∀ i j, 0 ≤ Matrix.vecMulVec (z - l) (z - l) i j) ∧
      (∀ i j, 0 ≤ Matrix.vecMulVec (u - z) (z - l) i j) ∧ z ∉ Set.boxSet l u := by
  intro l u z
  refine ⟨by norm_num [l, u], fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun hz ↦ ?_⟩
  · fin_cases i; fin_cases j; norm_num [Matrix.vecMulVec_apply, u, z]
  · fin_cases i; fin_cases j; norm_num [Matrix.vecMulVec_apply, l, z]
  · fin_cases i; fin_cases j; norm_num [Matrix.vecMulVec_apply, l, u, z]
  · have h0 := (Set.mem_boxSet_iff.mp hz 0).1; norm_num [l, z] at h0

/-- Lifted RLT box constraint system: entrywise nonnegativity of `Matrix.rltUpperMat`,
`Matrix.rltLowerMat`, and `Matrix.rltCrossMat` together with `M.PosSemidef`. -/
def IsRltRelaxedBox {d : Type*} (l u z : d → ℝ) (M : Matrix d d ℝ) : Prop :=
  (∀ i j, 0 ≤ Matrix.rltUpperMat u z M i j) ∧ (∀ i j, 0 ≤ Matrix.rltLowerMat l z M i j) ∧
    (∀ i j, 0 ≤ Matrix.rltCrossMat l u z M i j) ∧ M.PosSemidef

lemma isRltRelaxedBox_def {d : Type*} (l u z : d → ℝ) (M : Matrix d d ℝ) :
    IsRltRelaxedBox l u z M = ((∀ i j, 0 ≤ Matrix.rltUpperMat u z M i j) ∧
      (∀ i j, 0 ≤ Matrix.rltLowerMat l z M i j) ∧
      (∀ i j, 0 ≤ Matrix.rltCrossMat l u z M i j) ∧ M.PosSemidef) := rfl

@[simp, grind =] lemma isRltRelaxedBox_iff {d : Type*} {l u z : d → ℝ} {M : Matrix d d ℝ} :
    IsRltRelaxedBox l u z M ↔ (∀ i j, 0 ≤ Matrix.rltUpperMat u z M i j) ∧
      (∀ i j, 0 ≤ Matrix.rltLowerMat l z M i j) ∧
      (∀ i j, 0 ≤ Matrix.rltCrossMat l u z M i j) ∧ M.PosSemidef := .rfl

/-- **Forward validity of the lifted RLT box system**: every `z ∈ Set.boxSet l u` satisfies
`IsRltRelaxedBox l u z (Matrix.vecMulVec z z)`. -/
theorem isRltRelaxedBox_vecMulVec_of_mem_boxSet {d : Type*} [Finite d] {l u z : d → ℝ}
    (hz : z ∈ Set.boxSet l u) : IsRltRelaxedBox l u z (Matrix.vecMulVec z z) := by
  obtain ⟨hup, hlo, hcr, hlift⟩ := Matrix.rltMat_nonneg_of_mem_boxSet hz
  exact ⟨hup, hlo, hcr, Matrix.posSemidef_of_posSemidef_rankOneLift hlift⟩

/-- **Degenerate-box counterexample to standalone RLT converse recovery on `Fin 2`**: for the
degenerate equality box `l = 0`, `u = 0` with `z = ![1, 0]` and `M = 0`, all conditions of
`IsRltRelaxedBox l u z M` and `∀ i, l i ≤ u i` hold (`M = 0` is positive semidefinite), yet
`z ∉ Set.boxSet l u` and `Matrix.rankOneLift M z` is not positive semidefinite. -/
theorem rlt_degenerate_box_counterexample :
    let l : Fin 2 → ℝ := 0; let u : Fin 2 → ℝ := 0
    let z : Fin 2 → ℝ := ![1, 0]; let M : Matrix (Fin 2) (Fin 2) ℝ := 0
    (∀ i, l i ≤ u i) ∧ IsRltRelaxedBox l u z M ∧
      ¬ (Matrix.rankOneLift M z).PosSemidef ∧ z ∉ Set.boxSet l u := by
  intro l u z M
  refine ⟨fun _ ↦ le_rfl, ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, Matrix.PosSemidef.zero⟩,
    fun hlift ↦ ?_, fun hz ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [Matrix.rltUpperMat_apply, u, z, M]
  · fin_cases i <;> fin_cases j <;> norm_num [Matrix.rltLowerMat_apply, l, z, M]
  · fin_cases i <;> fin_cases j <;> norm_num [Matrix.rltCrossMat_apply, l, u, z, M]
  · have h0 := Matrix.diag_sq_le_of_posSemidef_rankOneLift hlift 0; norm_num [z, M] at h0
  · have h0 := (Set.mem_boxSet_iff.mp hz 0).2; norm_num [u, z] at h0

/-- Non-vacuity and non-tautology witnesses for `IsRltRelaxedBox` on `Fin 2` over
`[0, 1] × [0, 2]`. -/
theorem exists_isRltRelaxedBox_and_not_fin_two :
    let l : Fin 2 → ℝ := ![0, 0]; let u : Fin 2 → ℝ := ![1, 2]
    (∃ z M, IsRltRelaxedBox l u z M) ∧ (∃ z M, ¬ IsRltRelaxedBox l u z M) := by
  intro l u
  refine ⟨⟨![1 / 2, 1], Matrix.vecMulVec ![1 / 2, 1] ![1 / 2, 1], ?_⟩, ⟨![2, 0], 0, ?_⟩⟩
  · apply isRltRelaxedBox_vecMulVec_of_mem_boxSet
    rw [Set.mem_boxSet_iff]; intro i; fin_cases i <;> norm_num [l, u]
  · rw [isRltRelaxedBox_iff]; rintro ⟨hup, -, -, -⟩
    have h00 := hup 0 0; norm_num [Matrix.rltUpperMat_apply, u] at h00

/-- **Converse RLT box recovery under strict box widths**: when `∀ i, l i < u i`,
`IsRltRelaxedBox l u z M` implies `z ∈ Set.boxSet l u` without requiring `Matrix.rankOneLift`. -/
theorem mem_boxSet_of_isRltRelaxedBox_of_lt {d : Type*} {l u z : d → ℝ} {M : Matrix d d ℝ}
    (hlu : ∀ i, l i < u i) (hrlt : IsRltRelaxedBox l u z M) : z ∈ Set.boxSet l u :=
  Matrix.mem_boxSet_of_rltMat_diag_nonneg_of_lt hlu (fun i ↦ hrlt.1 i i)
    (fun i ↦ hrlt.2.1 i i) (fun i ↦ hrlt.2.2.1 i i)

/-- **Exact projection characterization under strict box widths**: when `∀ i, l i < u i`,
`z ∈ Set.boxSet l u` holds if and only if `∃ M, IsRltRelaxedBox l u z M`. -/
theorem mem_boxSet_iff_exists_isRltRelaxedBox_of_lt {d : Type*} [Finite d] {l u z : d → ℝ}
    (hlu : ∀ i, l i < u i) : z ∈ Set.boxSet l u ↔ ∃ M, IsRltRelaxedBox l u z M :=
  ⟨fun hz ↦ ⟨Matrix.vecMulVec z z, isRltRelaxedBox_vecMulVec_of_mem_boxSet hz⟩,
    fun ⟨_, hrlt⟩ ↦ mem_boxSet_of_isRltRelaxedBox_of_lt hlu hrlt⟩

/-- **Converse RLT box recovery on general boxes (including `l i = u i`)**: when `∀ i, l i ≤ u i`
and `(Matrix.rankOneLift M z).PosSemidef`, `IsRltRelaxedBox l u z M` gives `z ∈ Set.boxSet l u`. -/
theorem mem_boxSet_of_isRltRelaxedBox_of_posSemidef_rankOneLift {d : Type*} [Finite d]
    {l u z : d → ℝ} {M : Matrix d d ℝ} (hlu : ∀ i, l i ≤ u i)
    (hrlt : IsRltRelaxedBox l u z M) (hlift : (Matrix.rankOneLift M z).PosSemidef) :
    z ∈ Set.boxSet l u :=
  Matrix.mem_boxSet_of_rltCrossMat_diag_nonneg_of_posSemidef_rankOneLift hlu hlift
    (fun i ↦ hrlt.2.2.1 i i)

/-- **Exact projection characterization on general boxes**: when `∀ i, l i ≤ u i`,
`z ∈ Set.boxSet l u` holds if and only if there exists `M` satisfying both
`IsRltRelaxedBox l u z M` and `(Matrix.rankOneLift M z).PosSemidef`. -/
theorem mem_boxSet_iff_exists_isRltRelaxedBox_and_posSemidef_rankOneLift {d : Type*} [Finite d]
    {l u z : d → ℝ} (hlu : ∀ i, l i ≤ u i) :
    z ∈ Set.boxSet l u ↔ ∃ M, IsRltRelaxedBox l u z M ∧ (Matrix.rankOneLift M z).PosSemidef :=
  ⟨fun hz ↦ ⟨Matrix.vecMulVec z z, isRltRelaxedBox_vecMulVec_of_mem_boxSet hz,
      Matrix.posSemidef_rankOneLift_self z⟩,
    fun ⟨_, hrlt, hlift⟩ ↦ mem_boxSet_of_isRltRelaxedBox_of_posSemidef_rankOneLift hlu hrlt hlift⟩

end RltBox

/-! ### 2. Initial $\ell_p$-ball bounds, dual-norm tightness, and multi-step bound propagation -/

section InitialAndTightness

/-- **Initial $\ell_p$-ball box bounds**: for every `1 ≤ p` and `z : d → ℝ` satisfying
`‖WithLp.toLp p (z - c)‖ ≤ r`, `z` lies in the coordinate box `[c - r, c + r]`. -/
theorem mem_boxSet_of_piLp_norm_sub_le {d : Type*} [Fintype d] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {c z : d → ℝ} {r : ℝ} (hz : ‖WithLp.toLp p (z - c)‖ ≤ r) :
    z ∈ Set.boxSet (fun i ↦ c i - r) (fun i ↦ c i + r) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  rw [Set.mem_boxSet_iff]; intro i
  have hi : |z i - c i| ≤ r := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (WithLp.toLp p (z - c)) i).trans hz
  rw [abs_le] at hi; exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

/-- **Exact $\ell_\infty$-ball box characterization**: for `0 ≤ r`, `z` lies in
`Set.boxSet (fun i ↦ c i - r) (fun i ↦ c i + r)` if and only if `‖WithLp.toLp ⊤ (z - c)‖ ≤ r`. -/
theorem mem_boxSet_iff_piLp_top_norm_sub_le {d : Type*} [Fintype d] {c z : d → ℝ} {r : ℝ}
    (hr : 0 ≤ r) :
    z ∈ Set.boxSet (fun i ↦ c i - r) (fun i ↦ c i + r) ↔ ‖WithLp.toLp ⊤ (z - c)‖ ≤ r := by
  refine ⟨fun hz ↦ ?_, mem_boxSet_of_piLp_norm_sub_le le_top⟩
  by_cases hd : IsEmpty d
  · have h0 : WithLp.toLp ⊤ (z - c) = 0 := Subsingleton.elim _ _
    rwa [h0, norm_zero]
  · have : Nonempty d := not_isEmpty_iff.mp hd
    rw [Set.mem_boxSet_iff] at hz; rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    rw [PiLp.toLp_apply, Real.norm_eq_abs, Pi.sub_apply, abs_le]
    exact ⟨by linarith [(hz i).1], by linarith [(hz i).2]⟩

/-- **Exact coincidence at $(p, q) = (\infty, 1)$ (lower bound)**: naive interval propagation of `A`
over `[c - r, c + r]` equals `lpAffineLower 1 A c r`. -/
theorem intervalAffineLower_sub_add_eq_lpAffineLower_one {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (c : n → ℝ) (r : ℝ) (i : m) :
    intervalAffineLower A (fun j ↦ c j - r) (fun j ↦ c j + r) i = lpAffineLower 1 A c r i := by
  rw [intervalAffineLower_apply, lpAffineLower_apply, PiLp.norm_eq_of_L1]
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.sub_apply, Matrix.map_apply,
    Real.norm_eq_abs, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Exact coincidence at $(p, q) = (\infty, 1)$ (upper bound)**: naive interval propagation of `A`
over `[c - r, c + r]` equals `lpAffineUpper 1 A c r`. -/
theorem intervalAffineUpper_sub_add_eq_lpAffineUpper_one {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (c : n → ℝ) (r : ℝ) (i : m) :
    intervalAffineUpper A (fun j ↦ c j - r) (fun j ↦ c j + r) i = lpAffineUpper 1 A c r i := by
  rw [intervalAffineUpper_apply, lpAffineUpper_apply, PiLp.norm_eq_of_L1]
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.sub_apply, Matrix.map_apply,
    Real.norm_eq_abs, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Tightness dominance (lower bound)**: for every Hölder conjugate pair `p.HolderConjugate q`
and radius `0 ≤ r`, `lpAffineLower q A c r i` dominates the interval bound on `[c - r, c + r]`. -/
theorem intervalAffineLower_sub_add_le_lpAffineLower {m n : Type*} [Fintype n] {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (A : Matrix m n ℝ) (c : n → ℝ) {r : ℝ} (hr : 0 ≤ r) (i : m) :
    intervalAffineLower A (fun j ↦ c j - r) (fun j ↦ c j + r) i ≤ lpAffineLower q A c r i := by
  obtain ⟨x, hx_lp, hx_eq⟩ := exists_piLp_norm_sub_le_mulVec_apply_eq_lpAffineLower hpq A c hr i
  have hx_box := mem_boxSet_of_piLp_norm_sub_le hpq.one_le hx_lp
  exact hx_eq ▸ (Set.mem_boxSet_iff.mp (mulVec_mem_boxSet_intervalAffine A hx_box) i).1

/-- **Tightness dominance (upper bound)**: for every Hölder conjugate pair `p.HolderConjugate q`
and radius `0 ≤ r`, `lpAffineUpper q A c r i` is at most the interval bound on `[c - r, c + r]`. -/
theorem lpAffineUpper_le_intervalAffineUpper_sub_add {m n : Type*} [Fintype n] {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (A : Matrix m n ℝ) (c : n → ℝ) {r : ℝ} (hr : 0 ≤ r) (i : m) :
    lpAffineUpper q A c r i ≤ intervalAffineUpper A (fun j ↦ c j - r) (fun j ↦ c j + r) i := by
  obtain ⟨x, hx_lp, hx_eq⟩ := exists_piLp_norm_sub_le_mulVec_apply_eq_lpAffineUpper hpq A c hr i
  have hx_box := mem_boxSet_of_piLp_norm_sub_le hpq.one_le hx_lp
  exact hx_eq ▸ (Set.mem_boxSet_iff.mp (mulVec_mem_boxSet_intervalAffine A hx_box) i).2

/-- **Strict improvement of dual-norm propagation over naive interval propagation on `Fin 2`**: for
`A = Matrix.of ![![1, 1], ![1, -1]]`, `c = 0`, and `r = 1`, dual-norm bounds strictly improve upon
interval bounds on `[-1, 1]^2` for both `p = 1` (`q = ⊤`) and `p = 2` (`q = 2`), while coinciding
at `p = ⊤` (`q = 1`). -/
theorem lpAffine_strict_tighter_than_intervalAffine_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, -1]]
    let c : Fin 2 → ℝ := 0; let l : Fin 2 → ℝ := fun j ↦ c j - 1
    let u : Fin 2 → ℝ := fun j ↦ c j + 1
    lpAffineUpper ⊤ A c 1 0 < lpAffineUpper 2 A c 1 0 ∧
      lpAffineUpper 2 A c 1 0 < intervalAffineUpper A l u 0 ∧
      lpAffineUpper 1 A c 1 0 = intervalAffineUpper A l u 0 ∧
      intervalAffineLower A l u 0 < lpAffineLower 2 A c 1 0 ∧
      lpAffineLower 2 A c 1 0 < lpAffineLower ⊤ A c 1 0 ∧
      lpAffineLower 1 A c 1 0 = intervalAffineLower A l u 0 := by
  intro A c l u
  obtain ⟨h1, h2, hinf, hlt12, hlt2i, -⟩ := lp_affine_propagation_witness_fin_two
  have hu_eq := intervalAffineUpper_sub_add_eq_lpAffineUpper_one A c 1 0
  have hl_eq := intervalAffineLower_sub_add_eq_lpAffineLower_one A c 1 0
  have hneg : ∀ q : ℝ≥0∞, lpAffineLower q A c 1 0 = -lpAffineUpper q A c 1 0 := fun q ↦ by
    rw [lpAffineLower_apply, lpAffineUpper_apply, Matrix.mulVec_zero, Pi.zero_apply]; ring
  refine ⟨hlt12, hu_eq ▸ hlt2i, hu_eq.symm, ?_, ?_, hl_eq.symm⟩
  · rw [hl_eq, hneg 1, hneg 2]; linarith
  · rw [hneg 2, hneg ⊤]; linarith

/-- Coordinatewise addition preserves `Set.boxSet` bounds. -/
theorem add_mem_boxSet {d : Type*} {x₁ x₂ l₁ u₁ l₂ u₂ : d → ℝ}
    (hx₁ : x₁ ∈ Set.boxSet l₁ u₁) (hx₂ : x₂ ∈ Set.boxSet l₂ u₂) :
    x₁ + x₂ ∈ Set.boxSet (l₁ + l₂) (u₁ + u₂) := by
  rw [Set.mem_boxSet_iff] at hx₁ hx₂ ⊢
  exact fun i ↦ ⟨add_le_add (hx₁ i).1 (hx₂ i).1, add_le_add (hx₁ i).2 (hx₂ i).2⟩

end InitialAndTightness

section TwoTermAffineSteps

variable {d d₁ m : Type*} [Fintype d] [DecidableEq d] [Fintype d₁] [Fintype m]

/-- **Direct affine-step inversion equivalence**: when `IsUnit D.det`, `D *ᵥ y = A *ᵥ x + B *ᵥ q`
holds if and only if `y = (D⁻¹ * A) *ᵥ x + (D⁻¹ * B) *ᵥ q`. -/
theorem mulVec_eq_iff_eq_inv_mul_add {D : Matrix d d ℝ} (hD : IsUnit D.det)
    (A : Matrix d d₁ ℝ) (B : Matrix d m ℝ) (y : d → ℝ) (x : d₁ → ℝ) (q : m → ℝ) :
    D *ᵥ y = A *ᵥ x + B *ᵥ q ↔ y = (D⁻¹ * A) *ᵥ x + (D⁻¹ * B) *ᵥ q := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc y = (1 : Matrix d d ℝ) *ᵥ y := (Matrix.one_mulVec y).symm
      _ = (D⁻¹ * D) *ᵥ y := by rw [Matrix.nonsing_inv_mul D hD]
      _ = D⁻¹ *ᵥ (A *ᵥ x + B *ᵥ q) := by rw [← Matrix.mulVec_mulVec, h]
      _ = (D⁻¹ * A) *ᵥ x + (D⁻¹ * B) *ᵥ q := by
          rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  · rw [h, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv_cancel_left D A hD, Matrix.mul_nonsing_inv_cancel_left D B hD]

/-- Lower box bound for `D *ᵥ y = A *ᵥ x + B *ᵥ q` on `Set.boxSet l_x u_x × Set.boxSet l_q u_q`. -/
noncomputable def affineStepBoxLower (D : Matrix d d ℝ) (A : Matrix d d₁ ℝ) (B : Matrix d m ℝ)
    (l_x u_x : d₁ → ℝ) (l_q u_q : m → ℝ) : d → ℝ :=
  intervalAffineLower (D⁻¹ * A) l_x u_x + intervalAffineLower (D⁻¹ * B) l_q u_q

/-- Upper box bound for `D *ᵥ y = A *ᵥ x + B *ᵥ q` on `Set.boxSet l_x u_x × Set.boxSet l_q u_q`. -/
noncomputable def affineStepBoxUpper (D : Matrix d d ℝ) (A : Matrix d d₁ ℝ) (B : Matrix d m ℝ)
    (l_x u_x : d₁ → ℝ) (l_q u_q : m → ℝ) : d → ℝ :=
  intervalAffineUpper (D⁻¹ * A) l_x u_x + intervalAffineUpper (D⁻¹ * B) l_q u_q

lemma affineStepBoxLower_def (D : Matrix d d ℝ) (A : Matrix d d₁ ℝ) (B : Matrix d m ℝ)
    (l_x u_x : d₁ → ℝ) (l_q u_q : m → ℝ) : affineStepBoxLower D A B l_x u_x l_q u_q =
      intervalAffineLower (D⁻¹ * A) l_x u_x + intervalAffineLower (D⁻¹ * B) l_q u_q := rfl

lemma affineStepBoxUpper_def (D : Matrix d d ℝ) (A : Matrix d d₁ ℝ) (B : Matrix d m ℝ)
    (l_x u_x : d₁ → ℝ) (l_q u_q : m → ℝ) : affineStepBoxUpper D A B l_x u_x l_q u_q =
      intervalAffineUpper (D⁻¹ * A) l_x u_x + intervalAffineUpper (D⁻¹ * B) l_q u_q := rfl

@[simp, grind =] lemma affineStepBoxLower_apply (D : Matrix d d ℝ) (A : Matrix d d₁ ℝ)
    (B : Matrix d m ℝ) (l_x u_x : d₁ → ℝ) (l_q u_q : m → ℝ) (i : d) :
    affineStepBoxLower D A B l_x u_x l_q u_q i =
      intervalAffineLower (D⁻¹ * A) l_x u_x i + intervalAffineLower (D⁻¹ * B) l_q u_q i := rfl

@[simp, grind =] lemma affineStepBoxUpper_apply (D : Matrix d d ℝ) (A : Matrix d d₁ ℝ)
    (B : Matrix d m ℝ) (l_x u_x : d₁ → ℝ) (l_q u_q : m → ℝ) (i : d) :
    affineStepBoxUpper D A B l_x u_x l_q u_q i =
      intervalAffineUpper (D⁻¹ * A) l_x u_x i + intervalAffineUpper (D⁻¹ * B) l_q u_q i := rfl

/-- **Two-term affine step bound propagation (box + box)**: `IsUnit D.det`,
`D *ᵥ y = A *ᵥ x + B *ᵥ q`, `x ∈ Set.boxSet l_x u_x`, and `q ∈ Set.boxSet l_q u_q` bound `y`. -/
theorem mem_boxSet_affineStepBox {D : Matrix d d ℝ} {A : Matrix d d₁ ℝ} {B : Matrix d m ℝ}
    {y : d → ℝ} {x l_x u_x : d₁ → ℝ} {q l_q u_q : m → ℝ} (hD : IsUnit D.det)
    (hy : D *ᵥ y = A *ᵥ x + B *ᵥ q) (hx : x ∈ Set.boxSet l_x u_x) (hq : q ∈ Set.boxSet l_q u_q) :
    y ∈ Set.boxSet (affineStepBoxLower D A B l_x u_x l_q u_q)
      (affineStepBoxUpper D A B l_x u_x l_q u_q) := by
  rw [(mulVec_eq_iff_eq_inv_mul_add hD A B y x q).mp hy, affineStepBoxLower_def,
    affineStepBoxUpper_def]
  exact add_mem_boxSet (mulVec_mem_boxSet_intervalAffine (D⁻¹ * A) hx)
    (mulVec_mem_boxSet_intervalAffine (D⁻¹ * B) hq)

/-- Lower box bound for `D *ᵥ y = A *ᵥ x + B *ᵥ q` on box `x` and $\ell_p$-ball `q`. -/
noncomputable def affineStepBoxLpLower (q_dual : ℝ≥0∞) (D : Matrix d d ℝ) (A : Matrix d d₁ ℝ)
    (B : Matrix d m ℝ) (l_x u_x : d₁ → ℝ) (c_q : m → ℝ) (r_q : ℝ) : d → ℝ :=
  intervalAffineLower (D⁻¹ * A) l_x u_x + lpAffineLower q_dual (D⁻¹ * B) c_q r_q

/-- Upper box bound for `D *ᵥ y = A *ᵥ x + B *ᵥ q` on box `x` and $\ell_p$-ball `q`. -/
noncomputable def affineStepBoxLpUpper (q_dual : ℝ≥0∞) (D : Matrix d d ℝ) (A : Matrix d d₁ ℝ)
    (B : Matrix d m ℝ) (l_x u_x : d₁ → ℝ) (c_q : m → ℝ) (r_q : ℝ) : d → ℝ :=
  intervalAffineUpper (D⁻¹ * A) l_x u_x + lpAffineUpper q_dual (D⁻¹ * B) c_q r_q

lemma affineStepBoxLpLower_def (q_dual : ℝ≥0∞) (D : Matrix d d ℝ) (A : Matrix d d₁ ℝ)
    (B : Matrix d m ℝ) (l_x u_x : d₁ → ℝ) (c_q : m → ℝ) (r_q : ℝ) :
    affineStepBoxLpLower q_dual D A B l_x u_x c_q r_q =
      intervalAffineLower (D⁻¹ * A) l_x u_x + lpAffineLower q_dual (D⁻¹ * B) c_q r_q := rfl

lemma affineStepBoxLpUpper_def (q_dual : ℝ≥0∞) (D : Matrix d d ℝ) (A : Matrix d d₁ ℝ)
    (B : Matrix d m ℝ) (l_x u_x : d₁ → ℝ) (c_q : m → ℝ) (r_q : ℝ) :
    affineStepBoxLpUpper q_dual D A B l_x u_x c_q r_q =
      intervalAffineUpper (D⁻¹ * A) l_x u_x + lpAffineUpper q_dual (D⁻¹ * B) c_q r_q := rfl

@[simp, grind =] lemma affineStepBoxLpLower_apply (q_dual : ℝ≥0∞) (D : Matrix d d ℝ)
    (A : Matrix d d₁ ℝ) (B : Matrix d m ℝ) (l_x u_x : d₁ → ℝ) (c_q : m → ℝ) (r_q : ℝ) (i : d) :
    affineStepBoxLpLower q_dual D A B l_x u_x c_q r_q i =
      intervalAffineLower (D⁻¹ * A) l_x u_x i + lpAffineLower q_dual (D⁻¹ * B) c_q r_q i := rfl

@[simp, grind =] lemma affineStepBoxLpUpper_apply (q_dual : ℝ≥0∞) (D : Matrix d d ℝ)
    (A : Matrix d d₁ ℝ) (B : Matrix d m ℝ) (l_x u_x : d₁ → ℝ) (c_q : m → ℝ) (r_q : ℝ) (i : d) :
    affineStepBoxLpUpper q_dual D A B l_x u_x c_q r_q i =
      intervalAffineUpper (D⁻¹ * A) l_x u_x i + lpAffineUpper q_dual (D⁻¹ * B) c_q r_q i := rfl

/-- **Two-term affine step bound propagation (box + $\ell_p$-ball)**: `p.HolderConjugate q_dual`,
`IsUnit D.det`, `D *ᵥ y = A *ᵥ x + B *ᵥ q`, `x ∈ Set.boxSet l_x u_x`, and
`‖WithLp.toLp p (q - c_q)‖ ≤ r_q` imply `y` lies in the hybrid propagated box. -/
theorem mem_boxSet_affineStepBoxLp {p q_dual : ℝ≥0∞} (hpq : p.HolderConjugate q_dual)
    {D : Matrix d d ℝ} {A : Matrix d d₁ ℝ} {B : Matrix d m ℝ} {y : d → ℝ} {x l_x u_x : d₁ → ℝ}
    {q c_q : m → ℝ} {r_q : ℝ} (hD : IsUnit D.det) (hy : D *ᵥ y = A *ᵥ x + B *ᵥ q)
    (hx : x ∈ Set.boxSet l_x u_x) (hq : ‖WithLp.toLp p (q - c_q)‖ ≤ r_q) :
    y ∈ Set.boxSet (affineStepBoxLpLower q_dual D A B l_x u_x c_q r_q)
      (affineStepBoxLpUpper q_dual D A B l_x u_x c_q r_q) := by
  rw [(mulVec_eq_iff_eq_inv_mul_add hD A B y x q).mp hy, affineStepBoxLpLower_def,
    affineStepBoxLpUpper_def]
  exact add_mem_boxSet (mulVec_mem_boxSet_intervalAffine (D⁻¹ * A) hx)
    (mulVec_mem_boxSet_lpAffine hpq (D⁻¹ * B) hq)

/-- Lower box bound for `D *ᵥ y = A *ᵥ x + B *ᵥ q` when both `x` and `q` lie in $\ell_p$-balls. -/
noncomputable def affineStepLpLpLower (q₁ q₂ : ℝ≥0∞) (D : Matrix d d ℝ) (A : Matrix d d₁ ℝ)
    (B : Matrix d m ℝ) (c_x : d₁ → ℝ) (r_x : ℝ) (c_q : m → ℝ) (r_q : ℝ) : d → ℝ :=
  lpAffineLower q₁ (D⁻¹ * A) c_x r_x + lpAffineLower q₂ (D⁻¹ * B) c_q r_q

/-- Upper box bound for `D *ᵥ y = A *ᵥ x + B *ᵥ q` when both `x` and `q` lie in $\ell_p$-balls. -/
noncomputable def affineStepLpLpUpper (q₁ q₂ : ℝ≥0∞) (D : Matrix d d ℝ) (A : Matrix d d₁ ℝ)
    (B : Matrix d m ℝ) (c_x : d₁ → ℝ) (r_x : ℝ) (c_q : m → ℝ) (r_q : ℝ) : d → ℝ :=
  lpAffineUpper q₁ (D⁻¹ * A) c_x r_x + lpAffineUpper q₂ (D⁻¹ * B) c_q r_q

lemma affineStepLpLpLower_def (q₁ q₂ : ℝ≥0∞) (D : Matrix d d ℝ) (A : Matrix d d₁ ℝ)
    (B : Matrix d m ℝ) (c_x : d₁ → ℝ) (r_x : ℝ) (c_q : m → ℝ) (r_q : ℝ) :
    affineStepLpLpLower q₁ q₂ D A B c_x r_x c_q r_q =
      lpAffineLower q₁ (D⁻¹ * A) c_x r_x + lpAffineLower q₂ (D⁻¹ * B) c_q r_q := rfl

lemma affineStepLpLpUpper_def (q₁ q₂ : ℝ≥0∞) (D : Matrix d d ℝ) (A : Matrix d d₁ ℝ)
    (B : Matrix d m ℝ) (c_x : d₁ → ℝ) (r_x : ℝ) (c_q : m → ℝ) (r_q : ℝ) :
    affineStepLpLpUpper q₁ q₂ D A B c_x r_x c_q r_q =
      lpAffineUpper q₁ (D⁻¹ * A) c_x r_x + lpAffineUpper q₂ (D⁻¹ * B) c_q r_q := rfl

@[simp, grind =] lemma affineStepLpLpLower_apply (q₁ q₂ : ℝ≥0∞) (D : Matrix d d ℝ)
    (A : Matrix d d₁ ℝ) (B : Matrix d m ℝ) (c_x : d₁ → ℝ) (r_x : ℝ) (c_q : m → ℝ) (r_q : ℝ)
    (i : d) : affineStepLpLpLower q₁ q₂ D A B c_x r_x c_q r_q i =
      lpAffineLower q₁ (D⁻¹ * A) c_x r_x i + lpAffineLower q₂ (D⁻¹ * B) c_q r_q i := rfl

@[simp, grind =] lemma affineStepLpLpUpper_apply (q₁ q₂ : ℝ≥0∞) (D : Matrix d d ℝ)
    (A : Matrix d d₁ ℝ) (B : Matrix d m ℝ) (c_x : d₁ → ℝ) (r_x : ℝ) (c_q : m → ℝ) (r_q : ℝ)
    (i : d) : affineStepLpLpUpper q₁ q₂ D A B c_x r_x c_q r_q i =
      lpAffineUpper q₁ (D⁻¹ * A) c_x r_x i + lpAffineUpper q₂ (D⁻¹ * B) c_q r_q i := rfl

/-- **Two-term affine step bound propagation ($\ell_{p_1}$-ball + $\ell_{p_2}$-ball)**:
`p₁.HolderConjugate q₁`, `p₂.HolderConjugate q₂`, `IsUnit D.det`, `D *ᵥ y = A *ᵥ x + B *ᵥ q`,
`‖WithLp.toLp p₁ (x - c_x)‖ ≤ r_x`, and `‖WithLp.toLp p₂ (q - c_q)‖ ≤ r_q` bound `y`. -/
theorem mem_boxSet_affineStepLpLp {p₁ q₁ p₂ q₂ : ℝ≥0∞} (hp₁ : p₁.HolderConjugate q₁)
    (hp₂ : p₂.HolderConjugate q₂) {D : Matrix d d ℝ} {A : Matrix d d₁ ℝ} {B : Matrix d m ℝ}
    {y : d → ℝ} {x c_x : d₁ → ℝ} {r_x : ℝ} {q c_q : m → ℝ} {r_q : ℝ} (hD : IsUnit D.det)
    (hy : D *ᵥ y = A *ᵥ x + B *ᵥ q) (hx : ‖WithLp.toLp p₁ (x - c_x)‖ ≤ r_x)
    (hq : ‖WithLp.toLp p₂ (q - c_q)‖ ≤ r_q) :
    y ∈ Set.boxSet (affineStepLpLpLower q₁ q₂ D A B c_x r_x c_q r_q)
      (affineStepLpLpUpper q₁ q₂ D A B c_x r_x c_q r_q) := by
  rw [(mulVec_eq_iff_eq_inv_mul_add hD A B y x q).mp hy, affineStepLpLpLower_def,
    affineStepLpLpUpper_def]
  exact add_mem_boxSet (mulVec_mem_boxSet_lpAffine hp₁ (D⁻¹ * A) hx)
    (mulVec_mem_boxSet_lpAffine hp₂ (D⁻¹ * B) hq)

end TwoTermAffineSteps

section MultiStepPropagation

variable {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m]

/-- Inductive multi-step box-bound propagator `(l^k, u^k)` across `k` alternating affine and
elementwise-`max` steps with box-bounded parameters `q k` and thresholds `l_thresh k`. -/
noncomputable def propagateStepBounds (l₀ u₀ : d → ℝ) (D A : ℕ → Matrix d d ℝ)
    (B : ℕ → Matrix d m ℝ) (l_q u_q : ℕ → m → ℝ) (l_t u_t : ℕ → d → ℝ) : ℕ → (d → ℝ) × (d → ℝ)
  | 0 => (l₀, u₀)
  | k + 1 =>
    let b := propagateStepBounds l₀ u₀ D A B l_q u_q l_t u_t k
    (vecMax (affineStepBoxLower (D k) (A k) (B k) b.1 b.2 (l_q k) (u_q k)) (l_t k),
      vecMax (affineStepBoxUpper (D k) (A k) (B k) b.1 b.2 (l_q k) (u_q k)) (u_t k))

@[simp, grind =] lemma propagateStepBounds_zero (l₀ u₀ : d → ℝ) (D A : ℕ → Matrix d d ℝ)
    (B : ℕ → Matrix d m ℝ) (l_q u_q : ℕ → m → ℝ) (l_t u_t : ℕ → d → ℝ) :
    propagateStepBounds l₀ u₀ D A B l_q u_q l_t u_t 0 = (l₀, u₀) := rfl

@[simp, grind =] lemma propagateStepBounds_succ (l₀ u₀ : d → ℝ) (D A : ℕ → Matrix d d ℝ)
    (B : ℕ → Matrix d m ℝ) (l_q u_q : ℕ → m → ℝ) (l_t u_t : ℕ → d → ℝ) (k : ℕ) :
    propagateStepBounds l₀ u₀ D A B l_q u_q l_t u_t (k + 1) =
      let b := propagateStepBounds l₀ u₀ D A B l_q u_q l_t u_t k
      (vecMax (affineStepBoxLower (D k) (A k) (B k) b.1 b.2 (l_q k) (u_q k)) (l_t k),
        vecMax (affineStepBoxUpper (D k) (A k) (B k) b.1 b.2 (l_q k) (u_q k)) (u_t k)) := rfl

/-- **Multi-step box-bound soundness**: every iterate `z k` of an alternating affine and
elementwise-`max` sequence lies in its propagated box `propagateStepBounds ... k`. -/
theorem mem_boxSet_propagateStepBounds {l₀ u₀ : d → ℝ} {D A : ℕ → Matrix d d ℝ}
    {B : ℕ → Matrix d m ℝ} {l_q u_q q : ℕ → m → ℝ} {l_t u_t l_thresh z y : ℕ → d → ℝ}
    (hz₀ : z 0 ∈ Set.boxSet l₀ u₀)
    (hstep : ∀ j, IsUnit (D j).det ∧ D j *ᵥ y j = A j *ᵥ z j + B j *ᵥ q j ∧
      z (j + 1) = vecMax (y j) (l_thresh j) ∧
      q j ∈ Set.boxSet (l_q j) (u_q j) ∧ l_thresh j ∈ Set.boxSet (l_t j) (u_t j)) (k : ℕ) :
    z k ∈ Set.boxSet (propagateStepBounds l₀ u₀ D A B l_q u_q l_t u_t k).1
      (propagateStepBounds l₀ u₀ D A B l_q u_q l_t u_t k).2 := by
  induction k with
  | zero => exact hz₀
  | succ k ih =>
    obtain ⟨hD, hy, hz_succ, hq, hlt⟩ := hstep k; rw [hz_succ, propagateStepBounds_succ]
    exact vecMax_mem_boxSet (mem_boxSet_affineStepBox hD hy ih hq) hlt

/-- **Multi-step RLT tightening soundness**: every iterate `z k` satisfies `IsRltRelaxedBox` and
`(Matrix.rankOneLift M (z k)).PosSemidef` at `M = Matrix.vecMulVec (z k) (z k)`. -/
theorem isRltRelaxedBox_propagateStepBounds {l₀ u₀ : d → ℝ} {D A : ℕ → Matrix d d ℝ}
    {B : ℕ → Matrix d m ℝ} {l_q u_q q : ℕ → m → ℝ} {l_t u_t l_thresh z y : ℕ → d → ℝ}
    (hz₀ : z 0 ∈ Set.boxSet l₀ u₀)
    (hstep : ∀ j, IsUnit (D j).det ∧ D j *ᵥ y j = A j *ᵥ z j + B j *ᵥ q j ∧
      z (j + 1) = vecMax (y j) (l_thresh j) ∧
      q j ∈ Set.boxSet (l_q j) (u_q j) ∧ l_thresh j ∈ Set.boxSet (l_t j) (u_t j)) (k : ℕ) :
    let b := propagateStepBounds l₀ u₀ D A B l_q u_q l_t u_t k
    let M := Matrix.vecMulVec (z k) (z k)
    IsRltRelaxedBox b.1 b.2 (z k) M ∧ (Matrix.rankOneLift M (z k)).PosSemidef :=
  ⟨isRltRelaxedBox_vecMulVec_of_mem_boxSet (mem_boxSet_propagateStepBounds hz₀ hstep k),
    Matrix.posSemidef_rankOneLift_self (z k)⟩

/-- Inductive multi-step box-bound propagator `(l^k, u^k)` when the shared parameter vector `q`
lies in an $\ell_p$-ball `‖WithLp.toLp p (q - c_q)‖ ≤ r_q`. -/
noncomputable def propagateStepBoundsLp (q_dual : ℝ≥0∞) (l₀ u₀ : d → ℝ) (D A : ℕ → Matrix d d ℝ)
    (B : ℕ → Matrix d m ℝ) (c_q : m → ℝ) (r_q : ℝ) (l_t u_t : ℕ → d → ℝ) : ℕ → (d → ℝ) × (d → ℝ)
  | 0 => (l₀, u₀)
  | k + 1 =>
    let b := propagateStepBoundsLp q_dual l₀ u₀ D A B c_q r_q l_t u_t k
    (vecMax (affineStepBoxLpLower q_dual (D k) (A k) (B k) b.1 b.2 c_q r_q) (l_t k),
      vecMax (affineStepBoxLpUpper q_dual (D k) (A k) (B k) b.1 b.2 c_q r_q) (u_t k))

@[simp, grind =] lemma propagateStepBoundsLp_zero (q_dual : ℝ≥0∞) (l₀ u₀ : d → ℝ)
    (D A : ℕ → Matrix d d ℝ) (B : ℕ → Matrix d m ℝ) (c_q : m → ℝ) (r_q : ℝ) (l_t u_t : ℕ → d → ℝ) :
    propagateStepBoundsLp q_dual l₀ u₀ D A B c_q r_q l_t u_t 0 = (l₀, u₀) := rfl

@[simp, grind =] lemma propagateStepBoundsLp_succ (q_dual : ℝ≥0∞) (l₀ u₀ : d → ℝ)
    (D A : ℕ → Matrix d d ℝ) (B : ℕ → Matrix d m ℝ) (c_q : m → ℝ) (r_q : ℝ) (l_t u_t : ℕ → d → ℝ)
    (k : ℕ) : propagateStepBoundsLp q_dual l₀ u₀ D A B c_q r_q l_t u_t (k + 1) =
      let b := propagateStepBoundsLp q_dual l₀ u₀ D A B c_q r_q l_t u_t k
      (vecMax (affineStepBoxLpLower q_dual (D k) (A k) (B k) b.1 b.2 c_q r_q) (l_t k),
        vecMax (affineStepBoxLpUpper q_dual (D k) (A k) (B k) b.1 b.2 c_q r_q) (u_t k)) := rfl

/-- **Multi-step hybrid $\ell_p$-ball box-bound soundness**: for `p.HolderConjugate q_dual` and
`‖WithLp.toLp p (q - c_q)‖ ≤ r_q`, every iterate `z k` lies in `propagateStepBoundsLp ... k`. -/
theorem mem_boxSet_propagateStepBoundsLp {p q_dual : ℝ≥0∞} (hpq : p.HolderConjugate q_dual)
    {l₀ u₀ : d → ℝ} {D A : ℕ → Matrix d d ℝ} {B : ℕ → Matrix d m ℝ} {q c_q : m → ℝ} {r_q : ℝ}
    {l_t u_t l_thresh z y : ℕ → d → ℝ} (hz₀ : z 0 ∈ Set.boxSet l₀ u₀)
    (hq : ‖WithLp.toLp p (q - c_q)‖ ≤ r_q)
    (hstep : ∀ j, IsUnit (D j).det ∧ D j *ᵥ y j = A j *ᵥ z j + B j *ᵥ q ∧
      z (j + 1) = vecMax (y j) (l_thresh j) ∧ l_thresh j ∈ Set.boxSet (l_t j) (u_t j)) (k : ℕ) :
    z k ∈ Set.boxSet (propagateStepBoundsLp q_dual l₀ u₀ D A B c_q r_q l_t u_t k).1
      (propagateStepBoundsLp q_dual l₀ u₀ D A B c_q r_q l_t u_t k).2 := by
  induction k with
  | zero => exact hz₀
  | succ k ih =>
    obtain ⟨hD, hy, hz_succ, hlt⟩ := hstep k; rw [hz_succ, propagateStepBoundsLp_succ]
    exact vecMax_mem_boxSet (mem_boxSet_affineStepBoxLp hpq hD hy ih hq) hlt

/-- **Multi-step hybrid $\ell_p$-ball RLT tightening soundness**: every iterate `z k` satisfies
`IsRltRelaxedBox` and `(Matrix.rankOneLift M (z k)).PosSemidef` at `M = Matrix.vecMulVec (z k) ...`
with respect to `propagateStepBoundsLp ... k`. -/
theorem isRltRelaxedBox_propagateStepBoundsLp {p q_dual : ℝ≥0∞} (hpq : p.HolderConjugate q_dual)
    {l₀ u₀ : d → ℝ} {D A : ℕ → Matrix d d ℝ} {B : ℕ → Matrix d m ℝ} {q c_q : m → ℝ} {r_q : ℝ}
    {l_t u_t l_thresh z y : ℕ → d → ℝ} (hz₀ : z 0 ∈ Set.boxSet l₀ u₀)
    (hq : ‖WithLp.toLp p (q - c_q)‖ ≤ r_q)
    (hstep : ∀ j, IsUnit (D j).det ∧ D j *ᵥ y j = A j *ᵥ z j + B j *ᵥ q ∧
      z (j + 1) = vecMax (y j) (l_thresh j) ∧ l_thresh j ∈ Set.boxSet (l_t j) (u_t j)) (k : ℕ) :
    let b := propagateStepBoundsLp q_dual l₀ u₀ D A B c_q r_q l_t u_t k
    let M := Matrix.vecMulVec (z k) (z k)
    IsRltRelaxedBox b.1 b.2 (z k) M ∧ (Matrix.rankOneLift M (z k)).PosSemidef :=
  ⟨isRltRelaxedBox_vecMulVec_of_mem_boxSet (mem_boxSet_propagateStepBoundsLp hpq hz₀ hq hstep k),
    Matrix.posSemidef_rankOneLift_self (z k)⟩

end MultiStepPropagation

/-! ### 3. Vector PLANET triangle relaxation, RLT lifting, and varying-threshold repairs -/

section PlanetDefs

/-- Diagonal matrix of coordinatewise Ehlers PLANET slopes. -/
noncomputable def planetDiagMat {d : Type*} [DecidableEq d] (l_x u_x l_y u_y : d → ℝ) :
    Matrix d d ℝ := Matrix.diagonal fun i ↦ planetSlope (l_x i) (u_x i) (l_y i) (u_y i)

lemma planetDiagMat_def {d : Type*} [DecidableEq d] (l_x u_x l_y u_y : d → ℝ) :
    planetDiagMat l_x u_x l_y u_y =
      Matrix.diagonal fun i ↦ planetSlope (l_x i) (u_x i) (l_y i) (u_y i) := rfl

@[simp, grind =] lemma planetDiagMat_apply_self {d : Type*} [DecidableEq d]
    (l_x u_x l_y u_y : d → ℝ) (i : d) :
    planetDiagMat l_x u_x l_y u_y i i = planetSlope (l_x i) (u_x i) (l_y i) (u_y i) := by
  rw [planetDiagMat_def, Matrix.diagonal_apply_eq]

@[simp, grind =] lemma planetDiagMat_apply_of_ne {d : Type*} [DecidableEq d]
    (l_x u_x l_y u_y : d → ℝ) {i j : d} (hij : i ≠ j) : planetDiagMat l_x u_x l_y u_y i j = 0 := by
  rw [planetDiagMat_def, Matrix.diagonal_apply_ne _ hij]

@[simp] lemma planetDiagMat_mulVec_apply {d : Type*} [Fintype d] [DecidableEq d]
    (l_x u_x l_y u_y x : d → ℝ) (i : d) :
    (planetDiagMat l_x u_x l_y u_y *ᵥ x) i = planetSlope (l_x i) (u_x i) (l_y i) (u_y i) * x i := by
  rw [planetDiagMat_def, Matrix.mulVec_diagonal]

/-- Coordinatewise Ehlers PLANET intercept vector. -/
noncomputable def planetVecOffset {d : Type*} (l_x u_x l_y u_y : d → ℝ) : d → ℝ :=
  fun i ↦ planetOffset (l_x i) (u_x i) (l_y i) (u_y i)

lemma planetVecOffset_def {d : Type*} (l_x u_x l_y u_y : d → ℝ) :
    planetVecOffset l_x u_x l_y u_y = fun i ↦ planetOffset (l_x i) (u_x i) (l_y i) (u_y i) := rfl

@[simp, grind =] lemma planetVecOffset_apply {d : Type*} (l_x u_x l_y u_y : d → ℝ) (i : d) :
    planetVecOffset l_x u_x l_y u_y i = planetOffset (l_x i) (u_x i) (l_y i) (u_y i) := rfl

/-- **Outer-product expansion of the PLANET–RLT product**:
`vecMulVec (E *ᵥ x + c - y) (u_x - x)` expands into the six-term bilinear matrix sum. -/
theorem vecMulVec_planet_sub_eq {d : Type*} [Fintype d] (E : Matrix d d ℝ) (c y x u_x : d → ℝ) :
    Matrix.vecMulVec (E *ᵥ x + c - y) (u_x - x) =
      E * Matrix.vecMulVec x u_x - E * Matrix.vecMulVec x x + Matrix.vecMulVec c u_x -
        Matrix.vecMulVec c x - Matrix.vecMulVec y u_x + Matrix.vecMulVec y x := by
  ext i j
  have hmul : ∀ v : d → ℝ, (E * Matrix.vecMulVec x v) i j = (E *ᵥ x) i * v j := fun v ↦ by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.sub_apply, Pi.add_apply, Pi.sub_apply,
    hmul]; ring

end PlanetDefs

section PlanetLifted

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Vector PLANET triangle inequality**: under endpoint bounds `max (l_x i) (l i) ≤ l_y i` and
`max (u_x i) (l i) ≤ u_y i`, every `x ∈ Set.boxSet l_x u_x` and `y = vecMax x l` satisfy
`y i ≤ (planetDiagMat l_x u_x l_y u_y *ᵥ x + planetVecOffset l_x u_x l_y u_y) i`. -/
theorem planet_vec_le {y x l l_x u_x l_y u_y : d → ℝ} (hy : y = vecMax x l)
    (hx : x ∈ Set.boxSet l_x u_x) (hly : ∀ i, max (l_x i) (l i) ≤ l_y i)
    (huy : ∀ i, max (u_x i) (l i) ≤ u_y i) (i : d) :
    y i ≤ (planetDiagMat l_x u_x l_y u_y *ᵥ x + planetVecOffset l_x u_x l_y u_y) i := by
  rw [hy, vecMax_apply, Pi.add_apply, planetDiagMat_mulVec_apply, planetVecOffset_apply]
  exact max_le_planetSlope_mul_add (Set.mem_boxSet_iff.mp hx i) (hly i) (huy i)

/-- **Vector PLANET triangle inequality for constant threshold `l`**: holds unconditionally on
`Set.boxSet l_x u_x` with `l_y = vecMax l_x l` and `u_y = vecMax u_x l`. -/
theorem planet_vec_le_const {y x l l_x u_x : d → ℝ} (hy : y = vecMax x l)
    (hx : x ∈ Set.boxSet l_x u_x) (i : d) :
    let l_y := vecMax l_x l; let u_y := vecMax u_x l
    y i ≤ (planetDiagMat l_x u_x l_y u_y *ᵥ x + planetVecOffset l_x u_x l_y u_y) i :=
  planet_vec_le hy hx (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) i

/-- **Exact outer-product PLANET–RLT nonnegativity**: under endpoint validity, every entry `(i, j)`
of `vecMulVec (planetDiagMat ... *ᵥ x + planetVecOffset ... - y) (u_x - x)` is nonnegative. -/
theorem planet_rlt_exact_nonneg {y x l l_x u_x l_y u_y : d → ℝ} (hy : y = vecMax x l)
    (hx : x ∈ Set.boxSet l_x u_x) (hly : ∀ i, max (l_x i) (l i) ≤ l_y i)
    (huy : ∀ i, max (u_x i) (l i) ≤ u_y i) (i j : d) :
    0 ≤ Matrix.vecMulVec
      (planetDiagMat l_x u_x l_y u_y *ᵥ x + planetVecOffset l_x u_x l_y u_y - y) (u_x - x) i j := by
  simp only [Matrix.vecMulVec_apply, Pi.sub_apply]
  exact mul_nonneg (sub_nonneg.mpr (planet_vec_le hy hx hly huy i))
    (sub_nonneg.mpr (Set.mem_boxSet_iff.mp hx j).2)

/-- Lifted `(i, j)`-th PLANET–RLT linear-trace expression on a `3d × 3d` matrix `M`. -/
noncomputable def planetRltLiftedExpr (l_x u_x l_y u_y y x : d → ℝ)
    (M : Matrix ((d ⊕ d) ⊕ d) ((d ⊕ d) ⊕ d) ℝ) (i j : d) : ℝ :=
  let E := planetDiagMat l_x u_x l_y u_y; let c := planetVecOffset l_x u_x l_y u_y
  (u_x j • E i) ⬝ᵥ x + c i * u_x j - c i * x j - u_x j * y i +
    (Matrix.planetRltTraceMat E i j * M).trace

lemma planetRltLiftedExpr_def (l_x u_x l_y u_y y x : d → ℝ)
    (M : Matrix ((d ⊕ d) ⊕ d) ((d ⊕ d) ⊕ d) ℝ) (i j : d) :
    planetRltLiftedExpr l_x u_x l_y u_y y x M i j =
      let E := planetDiagMat l_x u_x l_y u_y; let c := planetVecOffset l_x u_x l_y u_y
      (u_x j • E i) ⬝ᵥ x + c i * u_x j - c i * x j - u_x j * y i +
        (Matrix.planetRltTraceMat E i j * M).trace := rfl

@[simp, grind =] lemma planetRltLiftedExpr_apply (l_x u_x l_y u_y y x : d → ℝ)
    (M : Matrix ((d ⊕ d) ⊕ d) ((d ⊕ d) ⊕ d) ℝ) (i j : d) :
    planetRltLiftedExpr l_x u_x l_y u_y y x M i j =
      (u_x j * planetSlope (l_x i) (u_x i) (l_y i) (u_y i)) * x i +
        planetOffset (l_x i) (u_x i) (l_y i) (u_y i) * u_x j -
        planetOffset (l_x i) (u_x i) (l_y i) (u_y i) * x j - u_x j * y i +
        (Matrix.planetRltTraceMat (planetDiagMat l_x u_x l_y u_y) i j * M).trace := by
  rw [planetRltLiftedExpr_def]; dsimp only
  have hrow : planetDiagMat l_x u_x l_y u_y i ⬝ᵥ x = (planetDiagMat l_x u_x l_y u_y *ᵥ x) i := rfl
  rw [smul_dotProduct, smul_eq_mul, hrow, planetDiagMat_mulVec_apply, mul_assoc,
    planetVecOffset_apply]

/-- **Exact equivalence between outer-product and lifted trace PLANET–RLT expressions**: at
`M = vecMulVec (Sum.elim (Sum.elim y x) l) ...`, entry `(i, j)` equals `planetRltLiftedExpr`. -/
theorem vecMulVec_planet_eq_planetRltLiftedExpr (l_x u_x l_y u_y y x l : d → ℝ) (i j : d) :
    let E := planetDiagMat l_x u_x l_y u_y; let c := planetVecOffset l_x u_x l_y u_y
    let z := Sum.elim (Sum.elim y x) l
    Matrix.vecMulVec (E *ᵥ x + c - y) (u_x - x) i j =
      planetRltLiftedExpr l_x u_x l_y u_y y x (Matrix.vecMulVec z z) i j := by
  intro E c z; rw [planetRltLiftedExpr_apply, Matrix.trace_planetRltTraceMat_mul_vecMulVec]
  simp only [Matrix.vecMulVec_apply, Pi.add_apply, Pi.sub_apply, E, c, planetDiagMat_mulVec_apply,
    planetDiagMat_apply_self, planetVecOffset_apply]; ring

/-- **Lifted PLANET–RLT nonnegativity**: under endpoint validity, `planetRltLiftedExpr` is
nonnegative at `M = vecMulVec (Sum.elim (Sum.elim y x) l) ...` for all `i, j : d`. -/
theorem planetRltLiftedExpr_nonneg {y x l l_x u_x l_y u_y : d → ℝ} (hy : y = vecMax x l)
    (hx : x ∈ Set.boxSet l_x u_x) (hly : ∀ i, max (l_x i) (l i) ≤ l_y i)
    (huy : ∀ i, max (u_x i) (l i) ≤ u_y i) (i j : d) :
    let z := Sum.elim (Sum.elim y x) l
    0 ≤ planetRltLiftedExpr l_x u_x l_y u_y y x (Matrix.vecMulVec z z) i j := by
  intro z; rw [← vecMulVec_planet_eq_planetRltLiftedExpr]
  exact planet_rlt_exact_nonneg hy hx hly huy i j

/-- **Lifted PLANET–RLT nonnegativity for constant threshold `l`**: holds unconditionally on
`Set.boxSet l_x u_x` with `l_y = vecMax l_x l` and `u_y = vecMax u_x l`. -/
theorem planetRltLiftedExpr_nonneg_const {y x l l_x u_x : d → ℝ} (hy : y = vecMax x l)
    (hx : x ∈ Set.boxSet l_x u_x) (i j : d) :
    let z := Sum.elim (Sum.elim y x) l
    0 ≤ planetRltLiftedExpr l_x u_x (vecMax l_x l) (vecMax u_x l) y x (Matrix.vecMulVec z z) i j :=
  planetRltLiftedExpr_nonneg hy hx (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) i j

/-- **Repair 1 (conservative `x`-secant for varying thresholds)**: replacing `l_y` by
`vecMax l_x u_l` restores validity across `Set.boxSet l_x u_x × Set.boxSet l_l u_l`. -/
theorem planet_vec_le_conservative_varying {y x l l_x u_x l_l u_l : d → ℝ} (hy : y = vecMax x l)
    (hx : x ∈ Set.boxSet l_x u_x) (hl : l ∈ Set.boxSet l_l u_l) (i : d) :
    let l_y' := vecMax l_x u_l; let u_y := vecMax u_x u_l
    y i ≤ (planetDiagMat l_x u_x l_y' u_y *ᵥ x + planetVecOffset l_x u_x l_y' u_y) i := by
  have hul : ∀ k, l k ≤ u_l k := fun k ↦ (Set.mem_boxSet_iff.mp hl k).2
  exact planet_vec_le hy hx (fun k ↦ max_le_max le_rfl (hul k))
    (fun k ↦ max_le_max le_rfl (hul k)) i

/-- **Repair 1 lifted PLANET–RLT nonnegativity**: replacing `l_y` by `vecMax l_x u_l` restores
nonnegativity of `planetRltLiftedExpr` across `Set.boxSet l_x u_x × Set.boxSet l_l u_l`. -/
theorem planetRltLiftedExpr_nonneg_conservative_varying {y x l l_x u_x l_l u_l : d → ℝ}
    (hy : y = vecMax x l) (hx : x ∈ Set.boxSet l_x u_x) (hl : l ∈ Set.boxSet l_l u_l) (i j : d) :
    let z := Sum.elim (Sum.elim y x) l
    0 ≤ planetRltLiftedExpr l_x u_x (vecMax l_x u_l) (vecMax u_x u_l) y x
      (Matrix.vecMulVec z z) i j := by
  have hul : ∀ k, l k ≤ u_l k := fun k ↦ (Set.mem_boxSet_iff.mp hl k).2
  exact planetRltLiftedExpr_nonneg hy hx (fun k ↦ max_le_max le_rfl (hul k))
    (fun k ↦ max_le_max le_rfl (hul k)) i j

end PlanetLifted

section JointPlanetScalar

private lemma max_eq_add_max_sub_zero (a b : ℝ) : max a b = b + max (a - b) 0 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
  · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]

/-- Coordinatewise PLANET slope on `x i - l i ∈ [l_x i - u_l i, u_x i - l_l i]` vs `0`. -/
noncomputable def jointPlanetSlope {d : Type*} (l_x u_x l_l u_l : d → ℝ) : d → ℝ :=
  fun i ↦ planetSlope (l_x i - u_l i) (u_x i - l_l i) (max (l_x i - u_l i) 0)
    (max (u_x i - l_l i) 0)

/-- Coordinatewise PLANET intercept on `x i - l i ∈ [l_x i - u_l i, u_x i - l_l i]` vs `0`. -/
noncomputable def jointPlanetOffset {d : Type*} (l_x u_x l_l u_l : d → ℝ) : d → ℝ :=
  fun i ↦ planetOffset (l_x i - u_l i) (u_x i - l_l i) (max (l_x i - u_l i) 0)
    (max (u_x i - l_l i) 0)

lemma jointPlanetSlope_def {d : Type*} (l_x u_x l_l u_l : d → ℝ) :
    jointPlanetSlope l_x u_x l_l u_l = fun i ↦ planetSlope (l_x i - u_l i) (u_x i - l_l i)
      (max (l_x i - u_l i) 0) (max (u_x i - l_l i) 0) := rfl

lemma jointPlanetOffset_def {d : Type*} (l_x u_x l_l u_l : d → ℝ) :
    jointPlanetOffset l_x u_x l_l u_l = fun i ↦ planetOffset (l_x i - u_l i) (u_x i - l_l i)
      (max (l_x i - u_l i) 0) (max (u_x i - l_l i) 0) := rfl

@[simp, grind =] lemma jointPlanetSlope_apply {d : Type*} (l_x u_x l_l u_l : d → ℝ) (i : d) :
    jointPlanetSlope l_x u_x l_l u_l i = planetSlope (l_x i - u_l i) (u_x i - l_l i)
      (max (l_x i - u_l i) 0) (max (u_x i - l_l i) 0) := rfl

@[simp, grind =] lemma jointPlanetOffset_apply {d : Type*} (l_x u_x l_l u_l : d → ℝ) (i : d) :
    jointPlanetOffset l_x u_x l_l u_l i = planetOffset (l_x i - u_l i) (u_x i - l_l i)
      (max (l_x i - u_l i) 0) (max (u_x i - l_l i) 0) := rfl

/-- **Repair 2 (joint `(x, l)` difference-variable PLANET cut)**: for all `x ∈ Set.boxSet l_x u_x`,
`l ∈ Set.boxSet l_l u_l`, and `y = vecMax x l`,
`y i ≤ l i + jointPlanetSlope ... i * (x i - l i) + jointPlanetOffset ... i`. -/
theorem jointPlanet_le {d : Type*} {y x l l_x u_x l_l u_l : d → ℝ}
    (hy : y = vecMax x l) (hx : x ∈ Set.boxSet l_x u_x) (hl : l ∈ Set.boxSet l_l u_l) (i : d) :
    y i ≤ l i + jointPlanetSlope l_x u_x l_l u_l i * (x i - l i) +
      jointPlanetOffset l_x u_x l_l u_l i := by
  have hxi := Set.mem_boxSet_iff.mp hx i; have hli := Set.mem_boxSet_iff.mp hl i
  have hcut := max_le_planetSlope_mul_add_const (l := 0)
    ⟨sub_le_sub hxi.1 hli.2, sub_le_sub hxi.2 hli.1⟩
  rw [hy, vecMax_apply, max_eq_add_max_sub_zero, jointPlanetSlope_apply, jointPlanetOffset_apply]
  linarith

/-- Trace selector matrix on `(d ⊕ d) ⊕ d` extracting
`y i * x j - s i * (x i * x j) - (1 - s i) * (l i * x j)` from blocks `(1,2)`, `(2,2)`, `(3,2)`. -/
def jointPlanetRltTraceMat {d : Type*} [DecidableEq d] (s : d → ℝ) (i j : d) :
    Matrix ((d ⊕ d) ⊕ d) ((d ⊕ d) ⊕ d) ℝ :=
  Matrix.single (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) 1 -
    Matrix.single (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) (s i) -
    Matrix.single (Sum.inr i) (Sum.inl (Sum.inr j)) (1 - s i)

lemma jointPlanetRltTraceMat_def {d : Type*} [DecidableEq d] (s : d → ℝ) (i j : d) :
    jointPlanetRltTraceMat s i j =
      Matrix.single (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) 1 -
        Matrix.single (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) (s i) -
        Matrix.single (Sum.inr i) (Sum.inl (Sum.inr j)) (1 - s i) := rfl

@[simp, grind =] lemma jointPlanetRltTraceMat_apply {d : Type*} [DecidableEq d] (s : d → ℝ)
    (i j : d) (a b : (d ⊕ d) ⊕ d) :
    jointPlanetRltTraceMat s i j a b =
      Matrix.single (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) (1 : ℝ) a b -
        Matrix.single (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) (s i) a b -
        Matrix.single (Sum.inr i) (Sum.inl (Sum.inr j)) (1 - s i) a b := rfl

end JointPlanetScalar

section JointPlanetLifted

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Trace of `jointPlanetRltTraceMat s i j * M` for symmetric `M`. -/
theorem trace_jointPlanetRltTraceMat_mul_of_isSymm {s : d → ℝ}
    {M : Matrix ((d ⊕ d) ⊕ d) ((d ⊕ d) ⊕ d) ℝ} (hM : M.IsSymm) (i j : d) :
    (jointPlanetRltTraceMat s i j * M).trace =
      M (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) -
        s i * M (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) -
        (1 - s i) * M (Sum.inr i) (Sum.inl (Sum.inr j)) := by
  rw [jointPlanetRltTraceMat_def, Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_single_mul, Matrix.trace_single_mul, Matrix.trace_single_mul,
    one_smul, smul_eq_mul, smul_eq_mul, hM.apply (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inl i)),
    hM.apply (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inr i)),
    hM.apply (Sum.inl (Sum.inr j)) (Sum.inr i)]

@[simp] theorem trace_jointPlanetRltTraceMat_mul_vecMulVec (s y x l : d → ℝ) (i j : d) :
    let z := Sum.elim (Sum.elim y x) l
    (jointPlanetRltTraceMat s i j * Matrix.vecMulVec z z).trace =
      y i * x j - s i * (x i * x j) - (1 - s i) * (l i * x j) := by
  intro z
  have hsym : (Matrix.vecMulVec z z).IsSymm := by ext a b; simp [Matrix.vecMulVec_apply, mul_comm]
  rw [trace_jointPlanetRltTraceMat_mul_of_isSymm hsym i j]; simp [z, Matrix.vecMulVec_apply]

/-- Lifted `(i, j)`-th linear-trace RLT expression for the joint `(x, l)` PLANET cut on `M`. -/
noncomputable def jointPlanetRltLiftedExpr (l_x u_x l_l u_l y x l : d → ℝ)
    (M : Matrix ((d ⊕ d) ⊕ d) ((d ⊕ d) ⊕ d) ℝ) (i j : d) : ℝ :=
  let s := jointPlanetSlope l_x u_x l_l u_l; let c := jointPlanetOffset l_x u_x l_l u_l
  (u_x j * s i) * x i + (u_x j * (1 - s i)) * l i + c i * u_x j - c i * x j - u_x j * y i +
    (jointPlanetRltTraceMat s i j * M).trace

lemma jointPlanetRltLiftedExpr_def (l_x u_x l_l u_l y x l : d → ℝ)
    (M : Matrix ((d ⊕ d) ⊕ d) ((d ⊕ d) ⊕ d) ℝ) (i j : d) :
    jointPlanetRltLiftedExpr l_x u_x l_l u_l y x l M i j =
      let s := jointPlanetSlope l_x u_x l_l u_l; let c := jointPlanetOffset l_x u_x l_l u_l
      (u_x j * s i) * x i + (u_x j * (1 - s i)) * l i + c i * u_x j - c i * x j - u_x j * y i +
        (jointPlanetRltTraceMat s i j * M).trace := rfl

@[simp, grind =] lemma jointPlanetRltLiftedExpr_apply (l_x u_x l_l u_l y x l : d → ℝ)
    (M : Matrix ((d ⊕ d) ⊕ d) ((d ⊕ d) ⊕ d) ℝ) (i j : d) :
    jointPlanetRltLiftedExpr l_x u_x l_l u_l y x l M i j =
      (u_x j * jointPlanetSlope l_x u_x l_l u_l i) * x i +
        (u_x j * (1 - jointPlanetSlope l_x u_x l_l u_l i)) * l i +
        jointPlanetOffset l_x u_x l_l u_l i * u_x j -
        jointPlanetOffset l_x u_x l_l u_l i * x j - u_x j * y i +
        (jointPlanetRltTraceMat (jointPlanetSlope l_x u_x l_l u_l) i j * M).trace := rfl

/-- **Exact identity between the joint `(x, l)` PLANET–RLT product and its lifted trace form**:
at `M = vecMulVec (Sum.elim (Sum.elim y x) l) ...`, multiplying the `i`-th joint PLANET slack by
`u_x j - x j` equals `jointPlanetRltLiftedExpr`. -/
theorem jointPlanet_rlt_exact_eq_lifted (l_x u_x l_l u_l y x l : d → ℝ) (i j : d) :
    let s := jointPlanetSlope l_x u_x l_l u_l; let c := jointPlanetOffset l_x u_x l_l u_l
    let z := Sum.elim (Sum.elim y x) l
    (l i + s i * (x i - l i) + c i - y i) * (u_x j - x j) =
      jointPlanetRltLiftedExpr l_x u_x l_l u_l y x l (Matrix.vecMulVec z z) i j := by
  intro s c z
  rw [jointPlanetRltLiftedExpr_apply, trace_jointPlanetRltTraceMat_mul_vecMulVec]
  dsimp only [s, c]; ring

/-- **Repair 2 lifted PLANET–RLT nonnegativity**: for every `x ∈ Set.boxSet l_x u_x`,
`l ∈ Set.boxSet l_l u_l`, and `y = vecMax x l`, `jointPlanetRltLiftedExpr` is nonnegative at
`M = vecMulVec (Sum.elim (Sum.elim y x) l) ...` for all `i, j : d`. -/
theorem jointPlanetRltLiftedExpr_nonneg {y x l l_x u_x l_l u_l : d → ℝ}
    (hy : y = vecMax x l) (hx : x ∈ Set.boxSet l_x u_x) (hl : l ∈ Set.boxSet l_l u_l) (i j : d) :
    let z := Sum.elim (Sum.elim y x) l
    0 ≤ jointPlanetRltLiftedExpr l_x u_x l_l u_l y x l (Matrix.vecMulVec z z) i j := by
  intro z; rw [← jointPlanet_rlt_exact_eq_lifted]
  exact mul_nonneg (sub_nonneg.mpr (jointPlanet_le hy hx hl i))
    (sub_nonneg.mpr (Set.mem_boxSet_iff.mp hx j).2)

end JointPlanetLifted

section PlanetWitnesses

/-- **Varying-threshold counterexample to the naive PLANET secant on `Fin 2`**: for `l_x = 0`,
`u_x = ![1, 1]`, `l_l = 0`, `u_l = ![2, 2]`, `x = 0`, and `l = ![2, 2]`, precomputing
`l_y = vecMax l_x l_l = 0` and `u_y = vecMax u_x u_l = ![2, 2]` gives `y 0 = 2`, whereas the
PLANET secant evaluates to `0 < 2` and the lifted PLANET–RLT expression evaluates to `-2 < 0`. -/
theorem planet_varying_threshold_counterexample :
    let l_x : Fin 2 → ℝ := 0; let u_x : Fin 2 → ℝ := ![1, 1]
    let l_l : Fin 2 → ℝ := 0; let u_l : Fin 2 → ℝ := ![2, 2]
    let l_y := vecMax l_x l_l; let u_y := vecMax u_x u_l
    let x : Fin 2 → ℝ := 0; let l : Fin 2 → ℝ := ![2, 2]
    let y := vecMax x l; let z := Sum.elim (Sum.elim y x) l
    x ∈ Set.boxSet l_x u_x ∧ l ∈ Set.boxSet l_l u_l ∧ l_y 0 = 0 ∧ u_y 0 = 2 ∧ y 0 = 2 ∧
      (planetDiagMat l_x u_x l_y u_y *ᵥ x + planetVecOffset l_x u_x l_y u_y) 0 = 0 ∧
      (planetDiagMat l_x u_x l_y u_y *ᵥ x + planetVecOffset l_x u_x l_y u_y) 0 < y 0 ∧
      planetRltLiftedExpr l_x u_x l_y u_y y x (Matrix.vecMulVec z z) 0 0 = -2 ∧
      planetRltLiftedExpr l_x u_x l_y u_y y x (Matrix.vecMulVec z z) 0 0 < 0 := by
  intro l_x u_x l_l u_l l_y u_y x l y z
  have hx : x ∈ Set.boxSet l_x u_x := by
    rw [Set.mem_boxSet_iff]; intro i; fin_cases i <;> norm_num [l_x, u_x, x]
  have hl : l ∈ Set.boxSet l_l u_l := by
    rw [Set.mem_boxSet_iff]; intro i; fin_cases i <;> norm_num [l_l, u_l, l]
  have hly0 : l_y 0 = 0 := by simp [l_y, vecMax_apply, l_x, l_l]
  have huy0 : u_y 0 = 2 := by norm_num [u_y, vecMax_apply, u_x, u_l]
  have hy0 : y 0 = 2 := by norm_num [y, vecMax_apply, x, l]
  have hsec : (planetDiagMat l_x u_x l_y u_y *ᵥ x + planetVecOffset l_x u_x l_y u_y) 0 = 0 := by
    rw [Pi.add_apply, planetDiagMat_mulVec_apply, planetVecOffset_apply, planetOffset_def,
      planetSlope_of_lt (by norm_num [l_x, u_x]), hly0, huy0]; norm_num [l_x, u_x, x]
  have hrlt : planetRltLiftedExpr l_x u_x l_y u_y y x (Matrix.vecMulVec z z) 0 0 = -2 := by
    rw [← vecMulVec_planet_eq_planetRltLiftedExpr, Matrix.vecMulVec_apply, Pi.sub_apply,
      Pi.sub_apply, hsec, hy0]; norm_num [u_x, x]
  exact ⟨hx, hl, hly0, huy0, hy0, hsec, by linarith, hrlt, by linarith⟩

/-- **Strict tightening witness on `Fin 2` for the joint `(x, l)` PLANET cut**: on the varying box
`l_x = 0`, `u_x = ![1, 1]`, `l_l = 0`, `u_l = ![2, 2]`, at `x = ![1 / 2, 0]` and `l = ![1, 2]` the
joint cut evaluates to `3 / 2 < 2 = u_y 0` at index `0` (strictly tighter than both `u_y` and the
conservative `x`-secant `2`) while remaining exact (`2 = y 1`) at index `1` and satisfying all
lifted `(i, j)` RLT inequalities. -/
theorem jointPlanet_strict_tightening_witness_fin_two :
    let l_x : Fin 2 → ℝ := 0; let u_x : Fin 2 → ℝ := ![1, 1]
    let l_l : Fin 2 → ℝ := 0; let u_l : Fin 2 → ℝ := ![2, 2]
    let u_y := vecMax u_x u_l; let l_y_cons := vecMax l_x u_l
    let x : Fin 2 → ℝ := ![1 / 2, 0]; let l : Fin 2 → ℝ := ![1, 2]
    let y := vecMax x l; let z := Sum.elim (Sum.elim y x) l
    let s := jointPlanetSlope l_x u_x l_l u_l; let c := jointPlanetOffset l_x u_x l_l u_l
    x ∈ Set.boxSet l_x u_x ∧ l ∈ Set.boxSet l_l u_l ∧ y 0 = 1 ∧
      l 0 + s 0 * (x 0 - l 0) + c 0 = 3 / 2 ∧ l 0 + s 0 * (x 0 - l 0) + c 0 < u_y 0 ∧
      l 0 + s 0 * (x 0 - l 0) + c 0 <
        (planetDiagMat l_x u_x l_y_cons u_y *ᵥ x + planetVecOffset l_x u_x l_y_cons u_y) 0 ∧
      l 1 + s 1 * (x 1 - l 1) + c 1 = y 1 ∧
      (∀ i j, 0 ≤ jointPlanetRltLiftedExpr l_x u_x l_l u_l y x l (Matrix.vecMulVec z z) i j) := by
  intro l_x u_x l_l u_l u_y l_y_cons x l y z s c
  have hx : x ∈ Set.boxSet l_x u_x := by
    rw [Set.mem_boxSet_iff]; intro i; fin_cases i <;> norm_num [l_x, u_x, x]
  have hl : l ∈ Set.boxSet l_l u_l := by
    rw [Set.mem_boxSet_iff]; intro i; fin_cases i <;> norm_num [l_l, u_l, l]
  have hy0 : y 0 = 1 := by norm_num [y, vecMax_apply, x, l]
  have hy1 : y 1 = 2 := by norm_num [y, vecMax_apply, x, l]
  have hs : ∀ i : Fin 2, s i = 1 / 3 := fun i ↦ by
    dsimp only [s]; fin_cases i <;>
      (rw [jointPlanetSlope_apply, planetSlope_of_lt (by norm_num [l_x, u_l, u_x, l_l])]
       norm_num [l_x, u_l, u_x, l_l])
  have hc : ∀ i : Fin 2, c i = 2 / 3 := fun i ↦ by
    dsimp only [c]; fin_cases i <;>
      (rw [jointPlanetOffset_apply, planetOffset_def,
         planetSlope_of_lt (by norm_num [l_x, u_l, u_x, l_l])]; norm_num [l_x, u_l, u_x, l_l])
  have hcut0 : l 0 + s 0 * (x 0 - l 0) + c 0 = 3 / 2 := by rw [hs 0, hc 0]; norm_num [x, l]
  have huy0 : u_y 0 = 2 := by norm_num [u_y, vecMax_apply, u_x, u_l]
  have hlyc0 : l_y_cons 0 = 2 := by norm_num [l_y_cons, vecMax_apply, l_x, u_l]
  have hcons0 :
      (planetDiagMat l_x u_x l_y_cons u_y *ᵥ x + planetVecOffset l_x u_x l_y_cons u_y) 0 = 2 := by
    rw [Pi.add_apply, planetDiagMat_mulVec_apply, planetVecOffset_apply, planetOffset_def,
      planetSlope_of_lt (by norm_num [l_x, u_x]), hlyc0, huy0]; norm_num [l_x, u_x, x]
  have hcut1 : l 1 + s 1 * (x 1 - l 1) + c 1 = y 1 := by rw [hs 1, hc 1, hy1]; norm_num [x, l]
  exact ⟨hx, hl, hy0, hcut0, by linarith, by linarith, hcut1,
    fun i j ↦ jointPlanetRltLiftedExpr_nonneg rfl hx hl i j⟩

end PlanetWitnesses

end Papers.arxiv_2403_03331
