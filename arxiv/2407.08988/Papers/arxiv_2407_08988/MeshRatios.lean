module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hongbin Chen, Changtao Sheng, and Li-Lian Wang,
"FEM on nonuniform meshes for nonlocal Laplacian: Semi-analytic Implementation in One Dimension",
arXiv:2407.08988 (v1), https://arxiv.org/abs/2407.08988. Original paper copyright (c) 2024 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2407_08988/README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.FreeKnotSpline
public import PaperLib.Order.Interval.Subdivision
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2407_08988.Meshes

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Mesh Step Extrema and Conditioning Ratios (`arXiv:2407.08988v1`, Section 3.1)

Element step sizes `h_j`, extrema `h_max`, `h_min`, and conditioning mesh ratio `h_max / h_min`
for one-dimensional interval subdivisions and the four canonical meshes from Section 3.1 of Hongbin
Chen, Changtao Sheng, and Li-Lian Wang, *FEM on nonuniform meshes for nonlocal Laplacian:
Semi-analytic Implementation in One Dimension* (`arXiv:2407.08988v1`):

1. **Generic mesh-step API**: `meshStep`, `meshMaxStep`, `meshMinStep`, `meshStepRatio`, positivity,
   `sum_meshStep`, `1 ≤ meshStepRatio`, and reversal symmetry.
2. **Uniform mesh** (`FreeKnotSpline.uniformKnots`): constant step and unit ratio `= 1`.
3. **Boundary-graded mesh** (`boundaryGradedMesh`): reversal symmetry, left-half
   step monotonicity via MVT for `1 ≤ γ`, exact extrema, and `m ^ (γ - 1)` conditioning bounds.
4. **Geometric mesh** (`geometricMesh`): exact left-half steps, extrema,
   general ratio formula, and `(1 / q) ^ (m - 2)` simplification for `q ≥ 1 / 2`.
5. **Shishkin mesh** (`shishkinMesh`, Section 3.1(iii)): exact `max h H`, `min h H`, and
   coarse-to-fine ratio `M * (1 - 2 * η) / (N * η)`.

## Source correspondence

`arxiv-version-CSW2024.tex` (`arXiv:2407.08988v1`):
- Section 3.1, `\label{cond1}` (lines 1279–1283): `meshMaxStep`, `meshMinStep`, `meshStepRatio`.
- Section 3.1(i), `\label{GradedM1}` (lines 1287–1302): boundary-graded step monotonicity and
  `m ^ (γ - 1)` conditioning ratio bounds.
- Section 3.1(ii), `\label{GeometricM3}` (lines 1304–1317): geometric mesh step extrema and ratio.
- Section 3.1(iii) (lines 1319–1331): Shishkin mesh extrema and ratio `M * (1 - 2 * η) / (N * η)`.

## Formalization Notes

None for the mesh step and ratio bounds formalized in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_08988

/-! ### 1. Generic Mesh-Step and Conditioning-Ratio API -/

/-- Element step size `y_{j+1} - y_j` of an `(N + 2)`-node mesh `y : Fin (N + 2) → ℝ`. -/
def meshStep {N : ℕ} (y : Fin (N + 2) → ℝ) (j : Fin (N + 1)) : ℝ :=
  y j.succ - y j.castSucc

/-- Definitional expansion of `meshStep`. -/
theorem meshStep_def {N : ℕ} (y : Fin (N + 2) → ℝ) :
    meshStep y = fun j ↦ y j.succ - y j.castSucc := rfl

/-- Evaluation formula for `meshStep`. -/
@[simp, grind =]
theorem meshStep_apply {N : ℕ} (y : Fin (N + 2) → ℝ) (j : Fin (N + 1)) :
    meshStep y j = y j.succ - y j.castSucc := rfl

/-- Every element step of a strictly increasing node family `y` is positive. -/
theorem meshStep_pos {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y) (j : Fin (N + 1)) :
    0 < meshStep y j := by
  rw [meshStep_apply, sub_pos]; exact hy j.castSucc_lt_succ

/-- The element steps of any `Order.IsIntervalSubdivision y a b` sum to `b - a`. -/
theorem sum_meshStep {N : ℕ} {y : Fin (N + 2) → ℝ} {a b : ℝ}
    (hy : Order.IsIntervalSubdivision y a b) :
    (∑ j : Fin (N + 1), meshStep y j) = b - a := by
  simp_rw [meshStep_apply]
  exact Order.sum_sub_apply_of_endpoints id hy.apply_zero hy.apply_last

/-- Maximum element step `h_max = max_j (y_{j+1} - y_j)` of `y : Fin (N + 2) → ℝ`. -/
def meshMaxStep {N : ℕ} (y : Fin (N + 2) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (meshStep y)

/-- Definitional expansion of `meshMaxStep`. -/
theorem meshMaxStep_def {N : ℕ} (y : Fin (N + 2) → ℝ) :
    meshMaxStep y = Finset.univ.sup' Finset.univ_nonempty (meshStep y) := rfl

/-- Minimum element step `h_min = min_j (y_{j+1} - y_j)` of `y : Fin (N + 2) → ℝ`. -/
def meshMinStep {N : ℕ} (y : Fin (N + 2) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (meshStep y)

/-- Definitional expansion of `meshMinStep`. -/
theorem meshMinStep_def {N : ℕ} (y : Fin (N + 2) → ℝ) :
    meshMinStep y = Finset.univ.inf' Finset.univ_nonempty (meshStep y) := rfl

/-- Mesh conditioning ratio `h_max / h_min` appearing in `\label{cond1}`. -/
def meshStepRatio {N : ℕ} (y : Fin (N + 2) → ℝ) : ℝ :=
  meshMaxStep y / meshMinStep y

/-- Definitional expansion of `meshStepRatio`. -/
theorem meshStepRatio_def {N : ℕ} (y : Fin (N + 2) → ℝ) :
    meshStepRatio y = meshMaxStep y / meshMinStep y := rfl

/-- Every element step `meshStep y j` is bounded above by `meshMaxStep y`. -/
theorem le_meshMaxStep {N : ℕ} (y : Fin (N + 2) → ℝ) (j : Fin (N + 1)) :
    meshStep y j ≤ meshMaxStep y := by
  rw [meshMaxStep_def]; exact Finset.le_sup' (meshStep y) (Finset.mem_univ j)

/-- `meshMinStep y` is bounded above by every element step `meshStep y j`. -/
theorem meshMinStep_le {N : ℕ} (y : Fin (N + 2) → ℝ) (j : Fin (N + 1)) :
    meshMinStep y ≤ meshStep y j := by
  rw [meshMinStep_def]; exact Finset.inf'_le (meshStep y) (Finset.mem_univ j)

/-- Minimum step positivity `0 < meshMinStep y` for a strictly increasing node family `y`. -/
theorem meshMinStep_pos {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y) :
    0 < meshMinStep y := by
  rw [meshMinStep_def, Finset.lt_inf'_iff]; intro j _; exact meshStep_pos hy j

/-- Ordering `meshMinStep y ≤ meshMaxStep y` between minimum and maximum element steps. -/
theorem meshMinStep_le_meshMaxStep {N : ℕ} (y : Fin (N + 2) → ℝ) :
    meshMinStep y ≤ meshMaxStep y :=
  (meshMinStep_le y 0).trans (le_meshMaxStep y 0)

/-- The mesh conditioning ratio satisfies `1 ≤ meshStepRatio y` for `StrictMono y`. -/
theorem one_le_meshStepRatio {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y) :
    1 ≤ meshStepRatio y := by
  rw [meshStepRatio_def, one_le_div (meshMinStep_pos hy)]
  exact meshMinStep_le_meshMaxStep y

/-- Reversal symmetry of element steps for any node family symmetric about `c / 2`. -/
theorem meshStep_rev_of_rev {N : ℕ} {y : Fin (N + 2) → ℝ} {c : ℝ}
    (hrev : ∀ i : Fin (N + 2), y (Fin.rev i) = c - y i) (j : Fin (N + 1)) :
    meshStep y (Fin.rev j) = meshStep y j := by
  have hj : j.val ≤ N := Nat.le_of_lt_succ j.isLt
  have hsucc : (Fin.rev j).succ = Fin.rev j.castSucc := by
    apply Fin.ext; simp only [Fin.val_succ, Fin.val_rev, Fin.val_castSucc]; omega
  have hcast : (Fin.rev j).castSucc = Fin.rev j.succ := by
    apply Fin.ext; simp only [Fin.val_castSucc, Fin.val_rev, Fin.val_succ]; omega
  rw [meshStep_apply, meshStep_apply, hsucc, hcast, hrev j.castSucc, hrev j.succ]; ring

/-- Congruence of `meshMaxStep` under reindexing equal node families. -/
theorem meshMaxStep_congr {N₁ N₂ : ℕ} {y₁ : Fin (N₁ + 2) → ℝ} {y₂ : Fin (N₂ + 2) → ℝ}
    (hN : N₁ = N₂) (hy : ∀ i : Fin (N₁ + 2), y₁ i = y₂ (i.cast (congrArg (· + 2) hN))) :
    meshMaxStep y₁ = meshMaxStep y₂ := by
  subst hN; rw [show y₁ = y₂ from funext fun i ↦ by simpa using hy i]

/-- Congruence of `meshMinStep` under reindexing equal node families. -/
theorem meshMinStep_congr {N₁ N₂ : ℕ} {y₁ : Fin (N₁ + 2) → ℝ} {y₂ : Fin (N₂ + 2) → ℝ}
    (hN : N₁ = N₂) (hy : ∀ i : Fin (N₁ + 2), y₁ i = y₂ (i.cast (congrArg (· + 2) hN))) :
    meshMinStep y₁ = meshMinStep y₂ := by
  subst hN; rw [show y₁ = y₂ from funext fun i ↦ by simpa using hy i]

/-- Congruence of `meshStepRatio` under reindexing equal node families. -/
theorem meshStepRatio_congr {N₁ N₂ : ℕ} {y₁ : Fin (N₁ + 2) → ℝ} {y₂ : Fin (N₂ + 2) → ℝ}
    (hN : N₁ = N₂) (hy : ∀ i : Fin (N₁ + 2), y₁ i = y₂ (i.cast (congrArg (· + 2) hN))) :
    meshStepRatio y₁ = meshStepRatio y₂ := by
  rw [meshStepRatio_def, meshStepRatio_def, meshMaxStep_congr hN hy, meshMinStep_congr hN hy]

private lemma meshStep_rev_comp_cast {N M : ℕ} (hN : N + 2 = M + 1) {y : Fin (M + 1) → ℝ}
    {c : ℝ} (hrev : ∀ i : Fin (M + 1), y (Fin.rev i) = c - y i) (j : Fin (N + 1)) :
    meshStep (y ∘ Fin.cast hN) (Fin.rev j) = meshStep (y ∘ Fin.cast hN) j := by
  refine meshStep_rev_of_rev (c := c) (fun i ↦ ?_) j
  have hcast : Fin.cast hN (Fin.rev i) = Fin.rev (Fin.cast hN i) := by
    apply Fin.ext; simp only [Fin.val_cast, Fin.val_rev]; omega
  rw [Function.comp_apply, Function.comp_apply, hcast, hrev]

private lemma meshMaxStep_eq_of_le_of_exists {N : ℕ} {y : Fin (N + 2) → ℝ} {M : ℝ}
    (hle : ∀ j : Fin (N + 1), meshStep y j ≤ M) (hex : ∃ j : Fin (N + 1), meshStep y j = M) :
    meshMaxStep y = M :=
  let ⟨j, hj⟩ := hex
  le_antisymm (by rw [meshMaxStep_def]; exact Finset.sup'_le _ _ fun i _ ↦ hle i)
    (hj ▸ le_meshMaxStep y j)

private lemma meshMinStep_eq_of_le_of_exists {N : ℕ} {y : Fin (N + 2) → ℝ} {m : ℝ}
    (hle : ∀ j : Fin (N + 1), m ≤ meshStep y j) (hex : ∃ j : Fin (N + 1), meshStep y j = m) :
    meshMinStep y = m :=
  let ⟨j, hj⟩ := hex
  le_antisymm (hj ▸ meshMinStep_le y j)
    (by rw [meshMinStep_def]; exact Finset.le_inf' _ _ fun i _ ↦ hle i)

/-! ### 2. Uniform Mesh (`FreeKnotSpline.uniformKnots`) -/

/-- Every element step of `FreeKnotSpline.uniformKnots a b N` equals `(b - a) / (N + 1)`. -/
theorem meshStep_uniformKnots (a b : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    meshStep (FreeKnotSpline.uniformKnots a b N) j = (b - a) / (N + 1 : ℝ) := by
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [meshStep_apply, FreeKnotSpline.uniformKnots_apply, FreeKnotSpline.uniformKnots_apply]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  field_simp [hN]; ring

/-- Maximum element step `(b - a) / (N + 1)` of `FreeKnotSpline.uniformKnots a b N`. -/
theorem meshMaxStep_uniformKnots (a b : ℝ) (N : ℕ) :
    meshMaxStep (FreeKnotSpline.uniformKnots a b N) = (b - a) / (N + 1 : ℝ) :=
  meshMaxStep_eq_of_le_of_exists
    (fun j ↦ (meshStep_uniformKnots a b N j).le) ⟨0, meshStep_uniformKnots a b N 0⟩

/-- Minimum element step `(b - a) / (N + 1)` of `FreeKnotSpline.uniformKnots a b N`. -/
theorem meshMinStep_uniformKnots (a b : ℝ) (N : ℕ) :
    meshMinStep (FreeKnotSpline.uniformKnots a b N) = (b - a) / (N + 1 : ℝ) :=
  meshMinStep_eq_of_le_of_exists
    (fun j ↦ (meshStep_uniformKnots a b N j).ge) ⟨0, meshStep_uniformKnots a b N 0⟩

/-- Conditioning ratio `h_max / h_min = 1` of `FreeKnotSpline.uniformKnots a b N` for `a < b`. -/
theorem meshStepRatio_uniformKnots {a b : ℝ} (hab : a < b) (N : ℕ) :
    meshStepRatio (FreeKnotSpline.uniformKnots a b N) = 1 := by
  have hpos : 0 < (b - a) / (N + 1 : ℝ) := div_pos (sub_pos.mpr hab) (by positivity)
  rw [meshStepRatio_def, meshMaxStep_uniformKnots, meshMinStep_uniformKnots, div_self hpos.ne']

/-! ### 3. Boundary-Graded Mesh -/

private lemma rpow_mvt_slope {γ s t : ℝ} (hγ : 1 ≤ γ) (hst : s < t) :
    ∃ c ∈ Set.Ioo s t, γ * c ^ (γ - 1) = (t ^ γ - s ^ γ) / (t - s) := by
  have hderiv : ∀ x, HasDerivAt (fun x : ℝ ↦ x ^ γ) (γ * x ^ (γ - 1)) x :=
    fun x ↦ Real.hasDerivAt_rpow_const (Or.inr hγ)
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ γ) (Set.Icc s t) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt).continuousOn
  exact exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ γ) (fun x : ℝ ↦ γ * x ^ (γ - 1))
    hst hcont (fun x _ ↦ hderiv x)

private lemma one_sub_pred_div {m : ℕ} (hm : 0 < m) :
    1 - (((m - 1 : ℕ) : ℝ) / m) = 1 / (m : ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_one]
  field_simp [hm_ne]; ring

/-- Reversal symmetry of element steps for `boundaryGradedMesh`: `h_{2m - 1 - j} = h_j`. -/
theorem meshStep_boundaryGradedMesh_rev (a b : ℝ) {m : ℕ} (hm : 0 < m) (γ : ℝ)
    (j : Fin (2 * m - 1 + 1)) :
    meshStep (boundaryGradedMesh a b m γ ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1))
        (Fin.rev j) =
      meshStep (boundaryGradedMesh a b m γ ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) j :=
  meshStep_rev_comp_cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)
    (boundaryGradedMesh_rev a b hm γ) j

/-- Exact left-half element step formula of `boundaryGradedMesh` for `j.val < m`. -/
theorem meshStep_boundaryGradedMesh_of_lt (a b : ℝ) {m : ℕ} (hm : 0 < m) (γ : ℝ)
    {j : Fin (2 * m - 1 + 1)} (hj : j.val < m) :
    meshStep (boundaryGradedMesh a b m γ ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) j =
      ((b - a) / 2) * (((j.val + 1 : ℕ) : ℝ) / m) ^ γ -
        ((b - a) / 2) * ((j.val : ℝ) / m) ^ γ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [meshStep_apply, Function.comp_apply, Function.comp_apply]
  by_cases hjm : j.val + 1 < m
  · rw [boundaryGradedMesh_of_lt a b γ (by simp only [Fin.val_cast, Fin.val_succ]; exact hjm),
      boundaryGradedMesh_of_lt a b γ (by simp only [Fin.val_cast, Fin.val_castSucc]; exact hj)]
    simp only [Fin.val_cast, Fin.val_succ, Fin.val_castSucc]; ring
  · have hjeq : j.val + 1 = m := by omega
    have hsucc : Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1) j.succ = ⟨m, by omega⟩ :=
      Fin.ext (by simp [hjeq])
    rw [hsucc, boundaryGradedMesh_midpoint a b hm γ,
      boundaryGradedMesh_of_lt a b γ (by simp only [Fin.val_cast, Fin.val_castSucc]; exact hj)]
    simp only [Fin.val_cast, Fin.val_castSucc, hjeq, div_self hm_ne, Real.one_rpow]; ring

/-- Left-half element steps `j ↦ h_j` (`0 ≤ j < m`) of `boundaryGradedMesh` are monotone when
`a < b` and `1 ≤ γ`. -/
theorem monotone_left_meshStep_boundaryGradedMesh {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    {γ : ℝ} (hγ : 1 ≤ γ) :
    Monotone (fun k : Fin m ↦
      meshStep (boundaryGradedMesh a b m γ ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1))
        ⟨k.val, by omega⟩) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hij_lt
  · exact le_rfl
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hinv : 0 < (1 : ℝ) / m := one_div_pos.mpr hm_pos
    let s₁ : ℝ := (i.val : ℝ) / m
    let t₁ : ℝ := ((i.val + 1 : ℕ) : ℝ) / m
    let s₂ : ℝ := (j.val : ℝ) / m
    let t₂ : ℝ := ((j.val + 1 : ℕ) : ℝ) / m
    have hd₁ : t₁ - s₁ = 1 / m := by dsimp [s₁, t₁]; rw [Nat.cast_add, Nat.cast_one]; ring
    have hd₂ : t₂ - s₂ = 1 / m := by dsimp [s₂, t₂]; rw [Nat.cast_add, Nat.cast_one]; ring
    obtain ⟨c₁, hc₁, hslope₁⟩ := rpow_mvt_slope hγ (by linarith [hd₁] : s₁ < t₁)
    obtain ⟨c₂, hc₂, hslope₂⟩ := rpow_mvt_slope hγ (by linarith [hd₂] : s₂ < t₂)
    have ht₁s₂ : t₁ ≤ s₂ := div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Fin.lt_def.mp hij_lt)) hm_pos.le
    have hrpow : c₁ ^ (γ - 1) ≤ c₂ ^ (γ - 1) := Real.rpow_le_rpow
      (le_trans (div_nonneg (Nat.cast_nonneg _) hm_pos.le) hc₁.1.le)
      (hc₁.2.le.trans (ht₁s₂.trans hc₂.1.le)) (sub_nonneg.mpr hγ)
    have hdiff : t₁ ^ γ - s₁ ^ γ ≤ t₂ ^ γ - s₂ ^ γ := by
      refine (div_le_div_iff_of_pos_right hinv).mp ?_
      rw [show (t₁ ^ γ - s₁ ^ γ) / (1 / m) = γ * c₁ ^ (γ - 1) by rw [← hd₁, hslope₁],
        show (t₂ ^ γ - s₂ ^ γ) / (1 / m) = γ * c₂ ^ (γ - 1) by rw [← hd₂, hslope₂]]
      exact mul_le_mul_of_nonneg_left hrpow (by linarith)
    dsimp only
    rw [meshStep_boundaryGradedMesh_of_lt a b hm γ (j := ⟨i.val, by omega⟩) i.isLt,
      meshStep_boundaryGradedMesh_of_lt a b hm γ (j := ⟨j.val, by omega⟩) j.isLt]
    dsimp only; rw [← mul_sub, ← mul_sub]
    exact mul_le_mul_of_nonneg_left hdiff (half_pos (sub_pos.mpr hab)).le

private lemma exists_left_meshStep_boundaryGradedMesh (a b : ℝ) {m : ℕ} (hm : 0 < m) (γ : ℝ)
    (j : Fin (2 * m - 1 + 1)) :
    ∃ k : Fin m,
      meshStep (boundaryGradedMesh a b m γ ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) j =
        meshStep (boundaryGradedMesh a b m γ ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1))
          ⟨k.val, by omega⟩ := by
  by_cases hj : j.val < m
  · exact ⟨⟨j.val, hj⟩, rfl⟩
  · refine ⟨⟨(Fin.rev j).val, ?_⟩, (meshStep_boundaryGradedMesh_rev a b hm γ j).symm⟩
    rw [Fin.val_rev]; omega

/-- Minimum element step `((b - a) / 2) * (1 / m) ^ γ` of `boundaryGradedMesh` for `a < b`,
`0 < m`, and `1 ≤ γ`. -/
theorem meshMinStep_boundaryGradedMesh {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    {γ : ℝ} (hγ : 1 ≤ γ) :
    meshMinStep (boundaryGradedMesh a b m γ ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) =
      ((b - a) / 2) * (1 / (m : ℝ)) ^ γ := by
  have h0 : meshStep (boundaryGradedMesh a b m γ ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1))
      ⟨0, by omega⟩ = ((b - a) / 2) * (1 / (m : ℝ)) ^ γ := by
    rw [meshStep_boundaryGradedMesh_of_lt a b hm γ (j := ⟨0, by omega⟩) hm]
    simp [Real.zero_rpow (by linarith : γ ≠ 0)]
  refine meshMinStep_eq_of_le_of_exists (fun j ↦ ?_) ⟨⟨0, by omega⟩, h0⟩
  obtain ⟨k, hk⟩ := exists_left_meshStep_boundaryGradedMesh a b hm γ j
  rw [hk, ← h0]
  exact monotone_left_meshStep_boundaryGradedMesh hab hm hγ
    (Fin.mk_le_mk.mpr (Nat.zero_le k.val) : (⟨0, hm⟩ : Fin m) ≤ k)

/-- Maximum element step `((b - a) / 2) * (1 - ((m - 1 : ℕ) / m) ^ γ)` of `boundaryGradedMesh`
for `a < b`, `0 < m`, and `1 ≤ γ`. -/
theorem meshMaxStep_boundaryGradedMesh {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    {γ : ℝ} (hγ : 1 ≤ γ) :
    meshMaxStep (boundaryGradedMesh a b m γ ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) =
      ((b - a) / 2) * (1 - (((m - 1 : ℕ) : ℝ) / m) ^ γ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hlast :
      meshStep (boundaryGradedMesh a b m γ ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1))
        ⟨m - 1, by omega⟩ = ((b - a) / 2) * (1 - (((m - 1 : ℕ) : ℝ) / m) ^ γ) := by
    rw [meshStep_boundaryGradedMesh_of_lt a b hm γ (j := ⟨m - 1, by omega⟩) (by dsimp; omega)]
    dsimp only; rw [show m - 1 + 1 = m by omega, div_self hm_ne, Real.one_rpow]; ring
  refine meshMaxStep_eq_of_le_of_exists (fun j ↦ ?_) ⟨⟨m - 1, by omega⟩, hlast⟩
  obtain ⟨k, hk⟩ := exists_left_meshStep_boundaryGradedMesh a b hm γ j
  rw [hk, ← hlast]
  exact monotone_left_meshStep_boundaryGradedMesh hab hm hγ
    (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt k.isLt) : k ≤ ⟨m - 1, by omega⟩)

/-- Exact mesh conditioning ratio `(1 - ((m - 1 : ℕ) / m) ^ γ) * m ^ γ` of `boundaryGradedMesh`
for `a < b`, `0 < m`, and `1 ≤ γ`. -/
theorem meshStepRatio_boundaryGradedMesh {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    {γ : ℝ} (hγ : 1 ≤ γ) :
    meshStepRatio (boundaryGradedMesh a b m γ ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) =
      (1 - (((m - 1 : ℕ) : ℝ) / m) ^ γ) * (m : ℝ) ^ γ := by
  have hba_ne : (b - a) / 2 ≠ 0 := (half_pos (sub_pos.mpr hab)).ne'
  rw [meshStepRatio_def, meshMaxStep_boundaryGradedMesh hab hm hγ,
    meshMinStep_boundaryGradedMesh hab hm hγ, one_div, Real.inv_rpow (Nat.cast_nonneg m)]
  field_simp [hba_ne]

/-- Lower bound `m ^ (γ - 1) ≤ meshStepRatio` for `boundaryGradedMesh` when `a < b`, `0 < m`,
and `1 ≤ γ`. -/
theorem rpow_sub_one_le_meshStepRatio_boundaryGradedMesh {a b : ℝ} (hab : a < b) {m : ℕ}
    (hm : 0 < m) {γ : ℝ} (hγ : 1 ≤ γ) :
    (m : ℝ) ^ (γ - 1) ≤
      meshStepRatio
        (boundaryGradedMesh a b m γ ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let r : ℝ := ((m - 1 : ℕ) : ℝ) / m
  have hr_pow : r ^ γ ≤ r := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
      (div_nonneg (Nat.cast_nonneg _) hm_pos.le)
      ((div_le_one hm_pos).mpr (Nat.cast_le.mpr (Nat.sub_le m 1))) zero_le_one hγ
  have hsub : 1 / (m : ℝ) ≤ 1 - r ^ γ := by linarith [one_sub_pred_div hm, hr_pow]
  rw [meshStepRatio_boundaryGradedMesh hab hm hγ, Real.rpow_sub_one hm_pos.ne',
    show (m : ℝ) ^ γ / m = (1 / (m : ℝ)) * (m : ℝ) ^ γ by ring]
  exact mul_le_mul_of_nonneg_right hsub (Real.rpow_nonneg hm_pos.le γ)

/-- Upper bound `meshStepRatio ≤ γ * m ^ (γ - 1)` for `boundaryGradedMesh` when `a < b`, `0 < m`,
and `1 ≤ γ`. -/
theorem meshStepRatio_boundaryGradedMesh_le {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    {γ : ℝ} (hγ : 1 ≤ γ) :
    meshStepRatio
        (boundaryGradedMesh a b m γ ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) ≤
      γ * (m : ℝ) ^ (γ - 1) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let r : ℝ := ((m - 1 : ℕ) : ℝ) / m
  have hr_lt_one : r < 1 := (div_lt_one hm_pos).mpr (Nat.cast_lt.mpr (Nat.sub_lt hm Nat.one_pos))
  obtain ⟨c, hc, hslope⟩ := rpow_mvt_slope hγ hr_lt_one
  have hc_pow : c ^ (γ - 1) ≤ 1 := by
    simpa [Real.one_rpow] using Real.rpow_le_rpow
      (le_trans (div_nonneg (Nat.cast_nonneg _) hm_pos.le) hc.1.le) hc.2.le (sub_nonneg.mpr hγ)
  have hdiv : (1 - r ^ γ) / (1 / (m : ℝ)) ≤ γ := by
    rw [← one_sub_pred_div hm]; nth_rw 1 [← Real.one_rpow γ]; rw [← hslope]; nlinarith [hc_pow]
  have hsub : 1 - r ^ γ ≤ γ * (1 / (m : ℝ)) := (div_le_iff₀ (one_div_pos.mpr hm_pos)).mp hdiv
  rw [meshStepRatio_boundaryGradedMesh hab hm hγ, Real.rpow_sub_one hm_pos.ne',
    show γ * ((m : ℝ) ^ γ / m) = (γ * (1 / (m : ℝ))) * (m : ℝ) ^ γ by ring]
  exact mul_le_mul_of_nonneg_right hsub (Real.rpow_nonneg hm_pos.le γ)

/-- At `γ = 1`, `boundaryGradedMesh` has unit conditioning ratio `meshStepRatio = 1`. -/
theorem meshStepRatio_boundaryGradedMesh_one {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m) :
    meshStepRatio
        (boundaryGradedMesh a b m 1 ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) = 1 := by
  have hcongr := meshStepRatio_congr (by omega : 2 * m - 1 = 2 * m - 1) fun i ↦
    boundaryGradedMesh_eq_uniformKnots_of_one a b hm (Fin.cast (by omega) i)
  rwa [meshStepRatio_uniformKnots hab (2 * m - 1)] at hcongr

/-! ### 4. Geometric Mesh -/

/-- Reversal symmetry of element steps for `geometricMesh`: `h_{2m - 1 - j} = h_j`. -/
theorem meshStep_geometricMesh_rev (a b : ℝ) {m : ℕ} (hm : 0 < m) (q : ℝ)
    (j : Fin (2 * m - 1 + 1)) :
    meshStep (geometricMesh a b m q ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1))
        (Fin.rev j) =
      meshStep (geometricMesh a b m q ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) j :=
  meshStep_rev_comp_cast (by omega : 2 * m - 1 + 2 = 2 * m + 1) (geometricMesh_rev a b hm q) j

/-- Boundary element step `x₁ - x₀ = ((b - a) / 2) * q ^ (m - 1)` of `geometricMesh` for
`2 ≤ m`. -/
theorem meshStep_geometricMesh_zero (a b : ℝ) {m : ℕ} (hm : 2 ≤ m) (q : ℝ) :
    meshStep (geometricMesh a b m q ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) 0 =
      ((b - a) / 2) * q ^ (m - 1) := by
  rw [meshStep_apply, Function.comp_apply, Function.comp_apply,
    show Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1) (0 : Fin (2 * m - 1 + 1)).castSucc =
      0 from Fin.ext rfl,
    show Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1) (0 : Fin (2 * m - 1 + 1)).succ =
      ⟨1, by omega⟩ from Fin.ext rfl]
  exact geometricMesh_one_sub_zero a b hm q

/-- Interior left-half element step `((b - a) / 2) * (1 - q) * q ^ (m - 1 - j)` of
`geometricMesh` for `1 ≤ j.val` and `j.val < m`. -/
theorem meshStep_geometricMesh_of_one_le_of_lt (a b : ℝ) {m : ℕ} (hm : 2 ≤ m) (q : ℝ)
    {j : Fin (2 * m - 1 + 1)} (hj₁ : 1 ≤ j.val) (hj₂ : j.val < m) :
    meshStep (geometricMesh a b m q ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) j =
      ((b - a) / 2) * (1 - q) * q ^ (m - 1 - j.val) := by
  rw [meshStep_apply, Function.comp_apply, Function.comp_apply]
  by_cases hjm : j.val + 1 < m
  · rw [geometricMesh_of_one_le_of_lt a b q (by simp) (by simp [hjm]),
      geometricMesh_of_one_le_of_lt a b q (by simp [hj₁]) (by simp [hj₂])]
    simp only [Fin.val_cast, Fin.val_succ, Fin.val_castSucc]
    rw [show m - j.val = (m - 1 - j.val) + 1 by omega,
      show m - (j.val + 1) = m - 1 - j.val by omega, pow_succ]; ring
  · have hjeq : j.val + 1 = m := by omega
    rw [show Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1) j.succ = ⟨m, by omega⟩ from
        Fin.ext (by simp [hjeq]),
      geometricMesh_midpoint a b (by omega) q,
      geometricMesh_of_one_le_of_lt a b q (by simp [hj₁]) (by simp [hj₂])]
    simp only [Fin.val_cast, Fin.val_castSucc]
    rw [show m - j.val = 1 by omega, show m - 1 - j.val = 0 by omega, pow_one, pow_zero]; ring

private lemma exists_left_meshStep_geometricMesh (a b : ℝ) {m : ℕ} (hm : 2 ≤ m) (q : ℝ)
    (j : Fin (2 * m - 1 + 1)) :
    ∃ k : Fin (2 * m - 1 + 1), k.val < m ∧
      meshStep (geometricMesh a b m q ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) j =
        meshStep (geometricMesh a b m q ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) k := by
  by_cases hj : j.val < m
  · exact ⟨j, hj, rfl⟩
  · refine ⟨Fin.rev j, ?_, (meshStep_geometricMesh_rev a b (by omega) q j).symm⟩
    rw [Fin.val_rev]; omega

/-- Minimum element step `((b - a) / 2) * q ^ (m - 2) * min q (1 - q)` of `geometricMesh` for
`a < b`, `2 ≤ m`, and `0 < q < 1`. -/
theorem meshMinStep_geometricMesh {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 2 ≤ m)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    meshMinStep (geometricMesh a b m q ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) =
      ((b - a) / 2) * q ^ (m - 2) * min q (1 - q) := by
  have hba : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  have h0 : meshStep (geometricMesh a b m q ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) 0 =
      ((b - a) / 2) * q ^ (m - 2) * q := by
    rw [meshStep_geometricMesh_zero a b hm q, show m - 1 = (m - 2) + 1 by omega, pow_succ]; ring
  have h1 : meshStep (geometricMesh a b m q ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1))
      ⟨1, by omega⟩ = ((b - a) / 2) * q ^ (m - 2) * (1 - q) := by
    rw [meshStep_geometricMesh_of_one_le_of_lt a b hm q le_rfl (by dsimp; omega)]
    dsimp only; rw [show m - 1 - 1 = m - 2 by omega]; ring
  refine meshMinStep_eq_of_le_of_exists (fun j ↦ ?_) ?_
  · obtain ⟨k, hk_lt, hk_eq⟩ := exists_left_meshStep_geometricMesh a b hm q j
    rw [hk_eq]
    by_cases hk0 : k.val = 0
    · rw [show k = 0 from Fin.ext hk0, h0]
      exact mul_le_mul_of_nonneg_left (min_le_left q (1 - q)) (mul_pos hba (pow_pos hq₀ _)).le
    · rw [meshStep_geometricMesh_of_one_le_of_lt a b hm q (by omega) hk_lt]
      have hpow : q ^ (m - 2) ≤ q ^ (m - 1 - k.val) :=
        pow_le_pow_of_le_one hq₀.le hq₁.le (by omega : m - 1 - k.val ≤ m - 2)
      refine le_trans (mul_le_mul_of_nonneg_left (min_le_right q (1 - q))
        (mul_pos hba (pow_pos hq₀ _)).le) ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left hpow (mul_pos hba (sub_pos.mpr hq₁)).le
  · rcases le_total q (1 - q) with hq | hq
    · exact ⟨0, by rw [h0, min_eq_left hq]⟩
    · exact ⟨⟨1, by omega⟩, by rw [h1, min_eq_right hq]⟩

/-- Maximum element step `((b - a) / 2) * max (q ^ (m - 1)) (1 - q)` of `geometricMesh` for
`a < b`, `2 ≤ m`, and `0 < q < 1`. -/
theorem meshMaxStep_geometricMesh {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 2 ≤ m)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    meshMaxStep (geometricMesh a b m q ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) =
      ((b - a) / 2) * max (q ^ (m - 1)) (1 - q) := by
  have hba : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  have hlast : meshStep (geometricMesh a b m q ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1))
      ⟨m - 1, by omega⟩ = ((b - a) / 2) * (1 - q) := by
    rw [meshStep_geometricMesh_of_one_le_of_lt a b hm q (by dsimp; omega) (by dsimp; omega)]
    dsimp only; rw [Nat.sub_self, pow_zero, mul_one]
  refine meshMaxStep_eq_of_le_of_exists (fun j ↦ ?_) ?_
  · obtain ⟨k, hk_lt, hk_eq⟩ := exists_left_meshStep_geometricMesh a b hm q j
    rw [hk_eq]
    by_cases hk0 : k.val = 0
    · rw [show k = 0 from Fin.ext hk0, meshStep_geometricMesh_zero a b hm q]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hba.le
    · rw [meshStep_geometricMesh_of_one_le_of_lt a b hm q (by omega) hk_lt]
      have hmul : ((b - a) / 2) * (1 - q) * q ^ (m - 1 - k.val) ≤ ((b - a) / 2) * (1 - q) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (pow_le_one₀ hq₀.le hq₁.le : q ^ (m - 1 - k.val) ≤ 1)
          (mul_pos hba (sub_pos.mpr hq₁)).le
      exact hmul.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hba.le)
  · rcases le_total (q ^ (m - 1)) (1 - q) with hq | hq
    · exact ⟨⟨m - 1, by omega⟩, by rw [hlast, max_eq_right hq]⟩
    · exact ⟨0, by rw [meshStep_geometricMesh_zero a b hm q, max_eq_left hq]⟩

/-- Mesh conditioning ratio `max (q ^ (m - 1)) (1 - q) / (q ^ (m - 2) * min q (1 - q))` of
`geometricMesh` for `a < b`, `2 ≤ m`, and `0 < q < 1`. -/
theorem meshStepRatio_geometricMesh {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 2 ≤ m)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    meshStepRatio (geometricMesh a b m q ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) =
      max (q ^ (m - 1)) (1 - q) / (q ^ (m - 2) * min q (1 - q)) := by
  have hba_ne : (b - a) / 2 ≠ 0 := (half_pos (sub_pos.mpr hab)).ne'
  rw [meshStepRatio_def, meshMaxStep_geometricMesh hab hm hq₀ hq₁,
    meshMinStep_geometricMesh hab hm hq₀ hq₁]
  field_simp [hba_ne]

/-- When `1 / 2 ≤ q < 1` and `q ^ (m - 1) ≤ 1 - q`, the conditioning ratio of `geometricMesh`
simplifies to `(1 / q) ^ (m - 2)`. -/
theorem meshStepRatio_geometricMesh_of_ge_half {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 2 ≤ m)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hq_half : 1 / 2 ≤ q) (hle : q ^ (m - 1) ≤ 1 - q) :
    meshStepRatio (geometricMesh a b m q ∘ Fin.cast (by omega : 2 * m - 1 + 2 = 2 * m + 1)) =
      (1 / q) ^ (m - 2) := by
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq₁).ne'
  have hqpow : q ^ (m - 2) ≠ 0 := pow_ne_zero (m - 2) hq₀.ne'
  rw [meshStepRatio_geometricMesh hab hm hq₀ hq₁, max_eq_right hle,
    min_eq_right (by linarith : 1 - q ≤ q), one_div_pow]
  field_simp [h1q, hqpow]

/-! ### 5. Shishkin Piecewise-Uniform Mesh (Section 3.1(iii)) -/

private lemma meshStep_shishkinMesh_apply (a b : ℝ) {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (η : ℝ)
    (j : Fin (2 * M + N - 1 + 1)) :
    meshStep (shishkinMesh a b M N η ∘ Fin.cast (by omega : 2 * M + N - 1 + 2 = 2 * M + N + 1))
        j =
      if j.val < M ∨ M + N ≤ j.val then shishkinFineStep a b M η
      else shishkinCoarseStep a b N η := by
  let i : Fin (2 * M + N) := Fin.cast (by omega : 2 * M + N - 1 + 1 = 2 * M + N) j
  rw [meshStep_apply, Function.comp_apply, Function.comp_apply,
    show Fin.cast (by omega : 2 * M + N - 1 + 2 = 2 * M + N + 1) j.castSucc = i.castSucc from
      Fin.ext rfl,
    show Fin.cast (by omega : 2 * M + N - 1 + 2 = 2 * M + N + 1) j.succ = i.succ from Fin.ext rfl]
  simpa only [i, Fin.val_cast] using shishkinMesh_succ_sub_castSucc a b hM hN η i

/-- Every element step of `shishkinMesh` equals `shishkinFineStep` or `shishkinCoarseStep`. -/
theorem meshStep_shishkinMesh_eq_or (a b : ℝ) {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (η : ℝ)
    (j : Fin (2 * M + N - 1 + 1)) :
    meshStep (shishkinMesh a b M N η ∘ Fin.cast (by omega : 2 * M + N - 1 + 2 = 2 * M + N + 1))
        j = shishkinFineStep a b M η ∨
      meshStep (shishkinMesh a b M N η ∘ Fin.cast (by omega : 2 * M + N - 1 + 2 = 2 * M + N + 1))
          j = shishkinCoarseStep a b N η := by
  rw [meshStep_shishkinMesh_apply a b hM hN η j]
  split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Maximum element step `max h H` of `shishkinMesh` for `0 < M` and `0 < N`. -/
theorem meshMaxStep_shishkinMesh (a b : ℝ) {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (η : ℝ) :
    meshMaxStep
        (shishkinMesh a b M N η ∘ Fin.cast (by omega : 2 * M + N - 1 + 2 = 2 * M + N + 1)) =
      max (shishkinFineStep a b M η) (shishkinCoarseStep a b N η) := by
  refine meshMaxStep_eq_of_le_of_exists (fun j ↦ ?_) ?_
  · rcases meshStep_shishkinMesh_eq_or a b hM hN η j with h | h <;> rw [h]
    · exact le_max_left _ _
    · exact le_max_right _ _
  · rcases le_total (shishkinFineStep a b M η) (shishkinCoarseStep a b N η) with hle | hle
    · refine ⟨⟨M, by omega⟩, ?_⟩
      rw [meshStep_shishkinMesh_apply a b hM hN η, ite_eq_right (by dsimp; omega),
        max_eq_right hle]
    · refine ⟨0, ?_⟩
      rw [meshStep_shishkinMesh_apply a b hM hN η, ite_eq_left (Or.inl (by simp [hM])),
        max_eq_left hle]

/-- Minimum element step `min h H` of `shishkinMesh` for `0 < M` and `0 < N`. -/
theorem meshMinStep_shishkinMesh (a b : ℝ) {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (η : ℝ) :
    meshMinStep
        (shishkinMesh a b M N η ∘ Fin.cast (by omega : 2 * M + N - 1 + 2 = 2 * M + N + 1)) =
      min (shishkinFineStep a b M η) (shishkinCoarseStep a b N η) := by
  refine meshMinStep_eq_of_le_of_exists (fun j ↦ ?_) ?_
  · rcases meshStep_shishkinMesh_eq_or a b hM hN η j with h | h <;> rw [h]
    · exact min_le_left _ _
    · exact min_le_right _ _
  · rcases le_total (shishkinFineStep a b M η) (shishkinCoarseStep a b N η) with hle | hle
    · refine ⟨0, ?_⟩
      rw [meshStep_shishkinMesh_apply a b hM hN η, ite_eq_left (Or.inl (by simp [hM])),
        min_eq_left hle]
    · refine ⟨⟨M, by omega⟩, ?_⟩
      rw [meshStep_shishkinMesh_apply a b hM hN η, ite_eq_right (by dsimp; omega),
        min_eq_right hle]

/-- General conditioning ratio `max h H / min h H` of `shishkinMesh` for `0 < M` and `0 < N`. -/
theorem meshStepRatio_shishkinMesh (a b : ℝ) {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (η : ℝ) :
    meshStepRatio
        (shishkinMesh a b M N η ∘ Fin.cast (by omega : 2 * M + N - 1 + 2 = 2 * M + N + 1)) =
      max (shishkinFineStep a b M η) (shishkinCoarseStep a b N η) /
        min (shishkinFineStep a b M η) (shishkinCoarseStep a b N η) := by
  rw [meshStepRatio_def, meshMaxStep_shishkinMesh a b hM hN η, meshMinStep_shishkinMesh a b hM hN η]

/-- When `N * η ≤ M * (1 - 2 * η)` with `a < b` and `0 < η`, the conditioning ratio of
`shishkinMesh` simplifies to `M * (1 - 2 * η) / (N * η)`. -/
theorem meshStepRatio_shishkinMesh_of_le {a b : ℝ} (hab : a < b) {M N : ℕ} (hM : 0 < M)
    (hN : 0 < N) {η : ℝ} (hη : 0 < η) (hle : (N : ℝ) * η ≤ (M : ℝ) * (1 - 2 * η)) :
    meshStepRatio
        (shishkinMesh a b M N η ∘ Fin.cast (by omega : 2 * M + N - 1 + 2 = 2 * M + N + 1)) =
      (M : ℝ) * (1 - 2 * η) / ((N : ℝ) * η) := by
  have hstep : shishkinFineStep a b M η ≤ shishkinCoarseStep a b N η := by
    rw [shishkinFineStep_def, shishkinCoarseStep_def]
    refine mul_le_mul_of_nonneg_right ?_ (sub_pos.mpr hab).le
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hN)]; linarith
  rw [meshStepRatio_shishkinMesh a b hM hN η, max_eq_right hstep, min_eq_left hstep]
  exact shishkinCoarseStep_div_shishkinFineStep hab hM hN hη

end Papers.arxiv_2407_08988
