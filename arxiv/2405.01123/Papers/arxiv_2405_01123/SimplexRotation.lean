module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Uderzo, "On some global implicit
   function theorems for set-valued inclusions with applications to parametric vector
   optimization", arXiv:2405.01123, https://arxiv.org/abs/2405.01123v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01123.VectorOptimization

/-!
# Rotating Unit-Simplex Vector Optimization Family and Lipschitz Threshold Counterexample

This module formalizes the planar rotating-simplex parametric vector optimization family of
Section 4 of Amos Uderzo, *"On some global implicit function theorems for set-valued inclusions
with applications to parametric vector optimization"* (`arXiv:2405.01123v1`), in Lean 4 under
standard Lean axioms.

On `P = [0, 2π]` with constant feasible set `T = {(x₀, x₁) ∈ ℝ² : 0 ≤ x₀, 0 ≤ x₁, x₀ + x₁ ≤ 1}`,
constant ordering cone `ℝ²_+`, and planar rotation objective `f(p, x) = O_p x`, it proves:
1. **Unit-simplex and rotated-image geometry**: compactness, convexity, barycentric decomposition,
   and `ℝ²_+`-boundedness of `O_p(T)`.
2. **Exact piecewise ideal efficient solution mapping across `[0, 2π]`**: `ieSol` equals `{(0, 0)}`
   at `{0, 2π}`, `{(0, 1)}` on `[π/2, 3π/4]`, `{(1, 0)}` on `[5π/4, 3π/2]`, and `∅` otherwise,
   demonstrating failure of global ideal solvability.
3. **Exact cone-decrease rate and sharp isometric Lipschitz constant**: `dec(f(p, ·); ℝ²_+; x) =
   1/√2 + 1`, `vopDecreaseConst = 1/√2 + 1 > 1`, sharp Lipschitz constant `ℓ_f = 1` on `ℝ²` and on
   `Tᶜ`, and failure of `ℓ_f < vopDecreaseConst - 1`.

## Main declarations

- `Papers.arxiv_2405_01123.SimplexRotParam`, `Papers.arxiv_2405_01123.simplexVertex1`,
  `Papers.arxiv_2405_01123.simplexVertex2`, `Papers.arxiv_2405_01123.unitSimplex2`,
  `Papers.arxiv_2405_01123.rotSimplexObj`.
- `Papers.arxiv_2405_01123.isCompact_unitSimplex2`,
  `Papers.arxiv_2405_01123.isClosed_image_rotSimplexObj_unitSimplex2`,
  `Papers.arxiv_2405_01123.isBounded_image_rotSimplexObj_unitSimplex2_diff_nonnegOrthant`.
- `Papers.arxiv_2405_01123.ieSol_rotSimplexObj_eq`,
  `Papers.arxiv_2405_01123.ieSol_rotSimplexObj_at_pi_div_two_and_three_pi_div_two`,
  `Papers.arxiv_2405_01123.not_forall_nonempty_ieSol_rotSimplexObj`.
- `Papers.arxiv_2405_01123.exactConeDecreaseBound_rotSimplexObj_eq`,
  `Papers.arxiv_2405_01123.vopDecreaseConst_rotSimplexObj_eq`,
  `Papers.arxiv_2405_01123.one_le_of_dist_rotSimplexObj_le_on_compl`,
  `Papers.arxiv_2405_01123.not_ofReal_one_lt_vopDecreaseConst_rotSimplexObj_sub_one`,
  `Papers.arxiv_2405_01123.simplexRotation_counterexample_summary`.

## Source correspondence

- Example 4.2 (`Zasl65b.tex`, lines 1731–1786, citing Example 2.2 `\label{ex:rescarot}` and
  Proposition 4.1 `\label{pro:gloisolv}`):
  - Data `P = [0, 2π]`, `T`, `ℝ²_+`, `f(p, x) = O_p x` (lines 1736–1748): `SimplexRotParam`,
    `unitSimplex2`, `rotSimplexObj`.
  - Piecewise `\mathcal{IE}(p)` and failure of global ideal solvability (lines 1749–1762):
    `ieSol_rotSimplexObj_eq`, `ieSol_rotSimplexObj_pi_div_four_eq_empty`,
    `not_forall_nonempty_ieSol_rotSimplexObj`.
  - Closedness and boundedness of `f(p, T) = O_p(T)` for hypothesis (i) of Proposition 4.1
    (line 1763): `isClosed_image_rotSimplexObj_unitSimplex2`,
    `isBounded_image_rotSimplexObj_unitSimplex2`,
    `isBounded_image_rotSimplexObj_unitSimplex2_diff_nonnegOrthant`.
  - Exact `C`-decrease rate `1/√2 + 1` via `\label{ex:rescarot}` (lines 1764–1775):
    `exactConeDecreaseBound_rotSimplexObj_eq`, `iInf_exactConeDecreaseBound_rotSimplexObj_eq`,
    `vopDecreaseConst_rotSimplexObj_eq`, `one_lt_vopDecreaseConst_rotSimplexObj`.
  - Continuity, sphere invariance `O_p \mathbb{S} = \mathbb{S}`, sharp Lipschitz constant `ℓ_f = 1`,
    and failure of hypothesis (iii) of Proposition 4.1 `\label{pro:gloisolv}` (lines 1776–1786):
    `continuous_rotSimplexObj`, `dist_rotSimplexObj`, `lipschitzWith_rotSimplexObj`,
    `image_rotSimplexObj_sphere_zero_one`, `one_le_of_dist_rotSimplexObj_le_on_compl`,
    `toReal_vopDecreaseConst_rotSimplexObj_sub_one_eq`,
    `toReal_vopDecreaseConst_rotSimplexObj_sub_one_lt_one`,
    `not_ofReal_one_lt_vopDecreaseConst_rotSimplexObj_sub_one`,
    `simplexRotation_counterexample_summary`.

## Formalization Notes

- In Example 4.2 (`Zasl65b.tex`, lines 1752–1759, `arXiv:2405.01123v1`), the two non-origin vertex
  branches of `\mathcal{IE}(p)` are transposed: the text writes `\{(1, 0)\}` on `[\pi/2, 3\pi/4]`
  and `\{(0, 1)\}` on `[5\pi/4, 3\pi/2]`. Under `O_p` as defined on lines 1741–1745,
  `O_{\pi/2}(0, 0) = (0, 0)`, `O_{\pi/2}(1, 0) = (0, 1)`, and `O_{\pi/2}(0, 1) = (-1, 0)`, so the
  unique `\mathbb{R}^2_+`-ideal minimizer on `T` at `p = \pi/2` (and across `[\pi/2, 3\pi/4]`) is
  `(0, 1)` rather than `(1, 0)`; symmetrically, at `p = 3\pi/2` (and across `[5\pi/4, 3\pi/2]`)
  `O_{3\pi/2}(1, 0) = (0, -1)` and `O_{3\pi/2}(0, 1) = (1, 0)`, so the unique ideal minimizer is
  `(1, 0)` rather than `(0, 1)`. See `ieSol_rotSimplexObj_eq` and
  `ieSol_rotSimplexObj_at_pi_div_two_and_three_pi_div_two`. The example's main conclusion (lack of
  global ideal solvability on `[0, 2\pi]`) holds unchanged.
-/

public section

namespace Papers.arxiv_2405_01123

open Bornology Function Metric Set
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Problem Data, Unit Simplex Geometry, and Rotated Feasible Images -/

/-- Parameter space `P = [0, 2π]` for the rotating-simplex vector optimization family. -/
abbrev SimplexRotParam : Type := Set.Icc (0 : ℝ) (2 * Real.pi)

/-- First standard basis vertex `(1, 0)` of the planar unit simplex. -/
noncomputable def simplexVertex1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- Definitional equation for `simplexVertex1`. -/
theorem simplexVertex1_def : simplexVertex1 = WithLp.toLp 2 ![1, 0] := by rfl

/-- First coordinate of `simplexVertex1`. -/
@[simp, grind =] theorem simplexVertex1_zero : simplexVertex1 0 = 1 := by rfl

/-- Second coordinate of `simplexVertex1`. -/
@[simp, grind =] theorem simplexVertex1_one : simplexVertex1 1 = 0 := by rfl

/-- Second standard basis vertex `(0, 1)` of the planar unit simplex. -/
noncomputable def simplexVertex2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

/-- Definitional equation for `simplexVertex2`. -/
theorem simplexVertex2_def : simplexVertex2 = WithLp.toLp 2 ![0, 1] := by rfl

/-- First coordinate of `simplexVertex2`. -/
@[simp, grind =] theorem simplexVertex2_zero : simplexVertex2 0 = 0 := by rfl

/-- Second coordinate of `simplexVertex2`. -/
@[simp, grind =] theorem simplexVertex2_one : simplexVertex2 1 = 1 := by rfl

/-- `simplexVertex1` is nonzero. -/
theorem simplexVertex1_ne_zero : simplexVertex1 ≠ 0 := by
  intro h; have h0 := congrArg (· 0) h; simp at h0

/-- `simplexVertex2` is nonzero. -/
theorem simplexVertex2_ne_zero : simplexVertex2 ≠ 0 := by
  intro h; have h1 := congrArg (· 1) h; simp at h1

/-- The two non-origin vertices `(1, 0)` and `(0, 1)` are distinct. -/
theorem simplexVertex1_ne_simplexVertex2 : simplexVertex1 ≠ simplexVertex2 := by
  intro h; have h0 := congrArg (· 0) h; simp at h0

/-- The planar unit simplex `T = {(x₀, x₁) ∈ ℝ² : 0 ≤ x₀, 0 ≤ x₁, x₀ + x₁ ≤ 1}`. -/
def unitSimplex2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}

/-- Definitional equation for `unitSimplex2`. -/
theorem unitSimplex2_def :
    unitSimplex2 = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1} := by rfl

/-- Coordinate membership characterization for `unitSimplex2`. -/
@[simp, grind =]
theorem mem_unitSimplex2_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSimplex2 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by rfl

/-- The origin `(0, 0)` belongs to `unitSimplex2`. -/
theorem zero_mem_unitSimplex2 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitSimplex2 := by simp

/-- The vertex `(1, 0)` belongs to `unitSimplex2`. -/
theorem simplexVertex1_mem_unitSimplex2 : simplexVertex1 ∈ unitSimplex2 := by simp

/-- The vertex `(0, 1)` belongs to `unitSimplex2`. -/
theorem simplexVertex2_mem_unitSimplex2 : simplexVertex2 ∈ unitSimplex2 := by simp

/-- The planar unit simplex `unitSimplex2` is nonempty. -/
theorem nonempty_unitSimplex2 : unitSimplex2.Nonempty := ⟨0, zero_mem_unitSimplex2⟩

/-- The complement `unitSimplex2ᶜ` in `ℝ²` is nonempty. -/
theorem unitSimplex2_compl_nonempty : unitSimplex2ᶜ.Nonempty :=
  ⟨WithLp.toLp 2 ![-1, 0], by simp⟩

/-- Every vector `x : EuclideanSpace ℝ (Fin 2)` decomposes as the affine combination
`(1 - x 0 - x 1) • 0 + x 0 • simplexVertex1 + x 1 • simplexVertex2`, which is a convex combination
whenever `x ∈ unitSimplex2`. -/
theorem eq_barycentric_of_mem_unitSimplex2 (x : EuclideanSpace ℝ (Fin 2)) :
    (1 - x 0 - x 1) • (0 : EuclideanSpace ℝ (Fin 2)) + x 0 • simplexVertex1 +
      x 1 • simplexVertex2 = x := by
  ext i; fin_cases i <;> simp

/-- The planar unit simplex `unitSimplex2` is convex. -/
theorem convex_unitSimplex2 : Convex ℝ unitSimplex2 := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitSimplex2_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), by nlinarith [hx.2.2, hy.2.2]⟩

/-- The planar unit simplex `unitSimplex2` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_unitSimplex2 : IsClosed unitSimplex2 := by
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have heq : unitSimplex2 = {x | 0 ≤ x 0} ∩ ({x | 0 ≤ x 1} ∩ {x | x 0 + x 1 ≤ 1}) := by
    ext x; simp
  rw [heq]
  exact (isClosed_le continuous_const h0).inter
    ((isClosed_le continuous_const h1).inter (isClosed_le (h0.add h1) continuous_const))

/-- The planar unit simplex `unitSimplex2` is metrically bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_unitSimplex2 : IsBounded unitSimplex2 := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1, fun x hx ↦ ?_⟩
  rcases mem_unitSimplex2_iff.mp hx with ⟨hx0, hx1, hsum⟩
  have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; nlinarith
  exact (sq_le_sq₀ (norm_nonneg x) zero_le_one).mp hsq

/-- The planar unit simplex `unitSimplex2` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_unitSimplex2 : IsCompact unitSimplex2 :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_unitSimplex2, isBounded_unitSimplex2⟩

/-- Parametric planar rotation objective `f(p, x) = O_p x` for `p ∈ [0, 2π]` and `x ∈ ℝ²`. -/
noncomputable def rotSimplexObj (p : SimplexRotParam) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  matrixToEuclideanCLM (rot2Matrix p.1) x

/-- Definitional equation for `rotSimplexObj`. -/
theorem rotSimplexObj_def (p : SimplexRotParam) :
    rotSimplexObj p = fun x ↦ matrixToEuclideanCLM (rot2Matrix p.1) x := by rfl

/-- Evaluation formula for `rotSimplexObj`. -/
@[simp, grind =]
theorem rotSimplexObj_apply (p : SimplexRotParam) (x : EuclideanSpace ℝ (Fin 2)) :
    rotSimplexObj p x = matrixToEuclideanCLM (rot2Matrix p.1) x := by rfl

/-- `rotSimplexObj p` is continuous on `EuclideanSpace ℝ (Fin 2)` for every parameter `p`. -/
theorem continuous_rotSimplexObj (p : SimplexRotParam) : Continuous (rotSimplexObj p) := by
  rw [rotSimplexObj_def]; exact (matrixToEuclideanCLM (rot2Matrix p.1)).continuous

/-- `rotSimplexObj p` is norm-preserving on `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_rotSimplexObj (p : SimplexRotParam) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖rotSimplexObj p x‖ = ‖x‖ := by
  have hO : rot2Matrix p.1 ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp (rot2Matrix_mem_specialOrthogonalGroup p.1)).1
  simpa using norm_matrixToEuclideanCLM_of_mem_orthogonalGroup hO x

/-- `rotSimplexObj p` is injective for every `p : SimplexRotParam`. -/
theorem injective_rotSimplexObj (p : SimplexRotParam) :
    Function.Injective (rotSimplexObj p) := by
  intro x₁ x₂ h
  have hsub : rotSimplexObj p (x₁ - x₂) = 0 := by
    simp only [rotSimplexObj_apply, map_sub]; exact sub_eq_zero.mpr h
  have hnorm : ‖x₁ - x₂‖ = 0 := by rw [← norm_rotSimplexObj p (x₁ - x₂), hsub, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- For every `p : SimplexRotParam`, the rotated simplex `rotSimplexObj p '' unitSimplex2` is
compact. -/
theorem isCompact_image_rotSimplexObj_unitSimplex2 (p : SimplexRotParam) :
    IsCompact (rotSimplexObj p '' unitSimplex2) :=
  isCompact_unitSimplex2.image (continuous_rotSimplexObj p)

/-- For every `p : SimplexRotParam`, the rotated simplex `rotSimplexObj p '' unitSimplex2` is
closed. -/
theorem isClosed_image_rotSimplexObj_unitSimplex2 (p : SimplexRotParam) :
    IsClosed (rotSimplexObj p '' unitSimplex2) :=
  (isCompact_image_rotSimplexObj_unitSimplex2 p).isClosed

/-- For every `p : SimplexRotParam`, the rotated simplex `rotSimplexObj p '' unitSimplex2` is
metrically bounded. -/
theorem isBounded_image_rotSimplexObj_unitSimplex2 (p : SimplexRotParam) :
    IsBounded (rotSimplexObj p '' unitSimplex2) :=
  (isCompact_image_rotSimplexObj_unitSimplex2 p).isBounded

/-- For every `p : SimplexRotParam`, `(rotSimplexObj p '' unitSimplex2) \ nonnegOrthant 2` is
metrically bounded (so `rotSimplexObj p '' unitSimplex2` is `nonnegOrthant 2`-bounded). -/
theorem isBounded_image_rotSimplexObj_unitSimplex2_diff_nonnegOrthant (p : SimplexRotParam) :
    IsBounded ((rotSimplexObj p '' unitSimplex2) \ nonnegOrthant 2) :=
  (isBounded_image_rotSimplexObj_unitSimplex2 p).subset sdiff_subset

/-! ### 2. Piecewise Characterization of Ideal Efficient Solutions and Vertex-Swap Erratum -/

private theorem rotSimplexObj_zero_eq (p : SimplexRotParam) : rotSimplexObj p 0 = 0 := by simp

private theorem rotSimplexObj_simplexVertex1_coords (p : SimplexRotParam) :
    rotSimplexObj p simplexVertex1 0 = Real.cos p.1 ∧
      rotSimplexObj p simplexVertex1 1 = Real.sin p.1 := by
  simp [rot2Matrix_def, Fin.sum_univ_two]

private theorem rotSimplexObj_simplexVertex2_coords (p : SimplexRotParam) :
    rotSimplexObj p simplexVertex2 0 = -Real.sin p.1 ∧
      rotSimplexObj p simplexVertex2 1 = Real.cos p.1 := by
  simp [rot2Matrix_def, Fin.sum_univ_two]

/-- Ideal efficiency of `x ∈ unitSimplex2` for `rotSimplexObj p` reduces to dominating the three
vertices `0`, `simplexVertex1`, and `simplexVertex2`. -/
theorem mem_ieSol_rotSimplexObj_iff_vertices {p : SimplexRotParam}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ieSol (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2) p ↔
      x ∈ unitSimplex2 ∧ -rotSimplexObj p x ∈ nonnegOrthant 2 ∧
        rotSimplexObj p simplexVertex1 - rotSimplexObj p x ∈ nonnegOrthant 2 ∧
        rotSimplexObj p simplexVertex2 - rotSimplexObj p x ∈ nonnegOrthant 2 := by
  rw [mem_ieSol_iff_forall_coneLe]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨h0, hv1, hv2⟩ z hz ↦ ?_⟩
  · have h_orig := h 0 zero_mem_unitSimplex2
    rw [coneLe_iff, rotSimplexObj_zero_eq, zero_sub] at h_orig
    exact ⟨h_orig, coneLe_iff.mp (h simplexVertex1 simplexVertex1_mem_unitSimplex2),
      coneLe_iff.mp (h simplexVertex2 simplexVertex2_mem_unitSimplex2)⟩
  · rw [coneLe_iff, mem_nonnegOrthant_iff]
    rcases mem_unitSimplex2_iff.mp hz with ⟨hz0, hz1, hzsum⟩
    have hbar : rotSimplexObj p z =
        z 0 • rotSimplexObj p simplexVertex1 + z 1 • rotSimplexObj p simplexVertex2 := by
      conv_lhs => rw [← eq_barycentric_of_mem_unitSimplex2 z]
      simp [rotSimplexObj_apply, map_add, map_smul]
    intro i
    have hi0 := mem_nonnegOrthant_iff.mp h0 i
    have hiv1 := mem_nonnegOrthant_iff.mp hv1 i
    have hiv2 := mem_nonnegOrthant_iff.mp hv2 i
    simp only [hbar, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul] at hi0 hiv1 hiv2 ⊢
    nlinarith

/-- Every ideal efficient solution of `rotSimplexObj p` on `unitSimplex2` is one of the three
extreme vertices `0`, `simplexVertex1`, or `simplexVertex2`. -/
theorem mem_vertices_of_mem_ieSol_rotSimplexObj {p : SimplexRotParam}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ ieSol (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2) p) :
    x = 0 ∨ x = simplexVertex1 ∨ x = simplexVertex2 := by
  rcases mem_ieSol_rotSimplexObj_iff_vertices.mp hx with ⟨hxT, h0, hv1, hv2⟩
  rcases mem_unitSimplex2_iff.mp hxT with ⟨hx0, hx1, hxsum⟩
  have hbar : rotSimplexObj p x =
      x 0 • rotSimplexObj p simplexVertex1 + x 1 • rotSimplexObj p simplexVertex2 := by
    conv_lhs => rw [← eq_barycentric_of_mem_unitSimplex2 x]
    simp [rotSimplexObj_apply, map_add, map_smul]
  have hcomb : ∀ i : Fin 2, (1 - x 0 - x 1) * (0 - rotSimplexObj p x i) +
      x 0 * (rotSimplexObj p simplexVertex1 i - rotSimplexObj p x i) +
      x 1 * (rotSimplexObj p simplexVertex2 i - rotSimplexObj p x i) = 0 := fun i ↦ by
    have hbi := congrArg (· i) hbar
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hbi; linarith
  have hd0 : ∀ i : Fin 2, 0 ≤ 0 - rotSimplexObj p x i := fun i ↦ by
    simpa using mem_nonnegOrthant_iff.mp h0 i
  have hdv1 : ∀ i : Fin 2, 0 ≤ rotSimplexObj p simplexVertex1 i - rotSimplexObj p x i :=
    fun i ↦ mem_nonnegOrthant_iff.mp hv1 i
  have hdv2 : ∀ i : Fin 2, 0 ≤ rotSimplexObj p simplexVertex2 i - rotSimplexObj p x i :=
    fun i ↦ mem_nonnegOrthant_iff.mp hv2 i
  by_cases hw1 : 0 < x 0
  · right; left; apply injective_rotSimplexObj p; ext i
    nlinarith [hcomb i, hd0 i, hdv1 i, hdv2 i]
  · by_cases hw2 : 0 < x 1
    · right; right; apply injective_rotSimplexObj p; ext i
      nlinarith [hcomb i, hd0 i, hdv1 i, hdv2 i]
    · left
      ext i; fin_cases i <;> simp [le_antisymm (not_lt.mp hw1) hx0, le_antisymm (not_lt.mp hw2) hx1]

private theorem sin_neg_of_pi_lt_of_lt_two_pi {θ : ℝ} (h1 : Real.pi < θ)
    (h2 : θ < 2 * Real.pi) : Real.sin θ < 0 := by
  have hpos := Real.sin_pos_of_pos_of_lt_pi (x := θ - Real.pi) (by linarith) (by linarith)
  have heq : Real.sin θ = -Real.sin (θ - Real.pi) := by
    conv_lhs => rw [show θ = (θ - Real.pi) + Real.pi by ring]
    exact Real.sin_add_pi (θ - Real.pi)
  linarith

private theorem cos_nonpos_of_mem_Icc_pi_div_two_three_pi_div_two {θ : ℝ}
    (h1 : Real.pi / 2 ≤ θ) (h2 : θ ≤ 3 * Real.pi / 2) : Real.cos θ ≤ 0 := by
  have hnn : 0 ≤ Real.cos (θ - Real.pi) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have heq : Real.cos θ = -Real.cos (θ - Real.pi) := by
    conv_lhs => rw [show θ = (θ - Real.pi) + Real.pi by ring]
    exact Real.cos_add_pi (θ - Real.pi)
  linarith

private theorem cos_pos_of_three_pi_div_two_lt_of_le_two_pi {θ : ℝ}
    (h1 : 3 * Real.pi / 2 < θ) (h2 : θ ≤ 2 * Real.pi) : 0 < Real.cos θ := by
  have hpos : 0 < Real.cos (θ - 2 * Real.pi) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have heq : Real.cos θ = Real.cos (θ - 2 * Real.pi) := by
    conv_lhs => rw [show θ = (θ - 2 * Real.pi) + 2 * Real.pi by ring]
    exact Real.cos_add_two_pi (θ - 2 * Real.pi)
  linarith

private theorem sin_three_pi_div_four_sub (θ : ℝ) :
    Real.sin (3 * Real.pi / 4 - θ) = (Real.sqrt 2 / 2) * (Real.cos θ + Real.sin θ) := by
  rw [Real.sin_sub, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
    Real.cos_pi_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring

private theorem sin_sub_five_pi_div_four (θ : ℝ) :
    Real.sin (θ - 5 * Real.pi / 4) = (Real.sqrt 2 / 2) * (Real.cos θ - Real.sin θ) := by
  rw [Real.sin_sub, show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi,
    Real.cos_add_pi, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring

/-- Characterization of parameters `p ∈ [0, 2π]` for which `(0, 0)` is ideal efficient. -/
theorem zero_mem_ieSol_rotSimplexObj_iff (p : SimplexRotParam) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
        ieSol (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2) p ↔
      (p : ℝ) = 0 ∨ (p : ℝ) = 2 * Real.pi := by
  rw [mem_ieSol_rotSimplexObj_iff_vertices]
  obtain ⟨hv10, hv11⟩ := rotSimplexObj_simplexVertex1_coords p
  obtain ⟨hv20, hv21⟩ := rotSimplexObj_simplexVertex2_coords p
  constructor
  · rintro ⟨_, _, hv1, hv2⟩
    have h1 := mem_nonnegOrthant_iff.mp hv1 1
    rw [PiLp.sub_apply, rotSimplexObj_zero_eq, PiLp.zero_apply, sub_zero, hv11] at h1
    have h2 := mem_nonnegOrthant_iff.mp hv2 0
    rw [PiLp.sub_apply, rotSimplexObj_zero_eq, PiLp.zero_apply, sub_zero, hv20] at h2
    have h3 := mem_nonnegOrthant_iff.mp hv1 0
    rw [PiLp.sub_apply, rotSimplexObj_zero_eq, PiLp.zero_apply, sub_zero, hv10] at h3
    rcases p.2 with ⟨hp0, hp2pi⟩
    rcases eq_or_lt_of_le hp0 with h0 | hpos
    · exact Or.inl h0.symm
    · rcases eq_or_lt_of_le hp2pi with h2pi | hlt2pi
      · exact Or.inr h2pi
      · exfalso
        rcases lt_trichotomy p.1 Real.pi with hlt_pi | hpi_eq | hgt_pi
        · linarith [Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi]
        · rw [hpi_eq, Real.cos_pi] at h3; linarith
        · linarith [sin_neg_of_pi_lt_of_lt_two_pi hgt_pi hlt2pi]
  · intro hp
    have htrig : Real.sin p.1 = 0 ∧ Real.cos p.1 = 1 := by
      rcases hp with h0 | h2pi
      · rw [h0]; exact ⟨Real.sin_zero, Real.cos_zero⟩
      · rw [h2pi]; exact ⟨Real.sin_two_pi, Real.cos_two_pi⟩
    refine ⟨zero_mem_unitSimplex2, by simp, ?_, ?_⟩
    · rw [rotSimplexObj_zero_eq, sub_zero, mem_nonnegOrthant_iff]
      intro i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, hv10, hv11, htrig.1, htrig.2] <;> linarith
    · rw [rotSimplexObj_zero_eq, sub_zero, mem_nonnegOrthant_iff]
      intro i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, hv20, hv21, htrig.1, htrig.2] <;> linarith

/-- Characterization of parameters `p ∈ [0, 2π]` for which `simplexVertex2 = (0, 1)` is ideal
efficient: `(0, 1) ∈ ieSol ... p` if and only if `p ∈ [π/2, 3π/4]`. -/
theorem simplexVertex2_mem_ieSol_rotSimplexObj_iff (p : SimplexRotParam) :
    simplexVertex2 ∈
        ieSol (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2) p ↔
      (p : ℝ) ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 4) := by
  rw [mem_ieSol_rotSimplexObj_iff_vertices]
  obtain ⟨hv10, hv11⟩ := rotSimplexObj_simplexVertex1_coords p
  obtain ⟨hv20, hv21⟩ := rotSimplexObj_simplexVertex2_coords p
  have hsqrt_pos : 0 < Real.sqrt 2 / 2 := by positivity
  constructor
  · rintro ⟨_, h0, hv1, _⟩
    have hsin_ge := mem_nonnegOrthant_iff.mp h0 0; rw [PiLp.neg_apply, hv20, neg_neg] at hsin_ge
    have hcos_le := mem_nonnegOrthant_iff.mp h0 1; rw [PiLp.neg_apply, hv21] at hcos_le
    have hsum_ge := mem_nonnegOrthant_iff.mp hv1 0; rw [PiLp.sub_apply, hv10, hv20] at hsum_ge
    rcases p.2 with ⟨hp0, hp2pi⟩
    have hp_ge : Real.pi / 2 ≤ p.1 := by
      by_contra! hlt
      linarith [Real.cos_pos_of_mem_Ioo (x := p.1) ⟨by linarith [Real.pi_pos], hlt⟩]
    have hp_le_pi : p.1 ≤ Real.pi := by
      by_contra! hgt
      rcases eq_or_lt_of_le hp2pi with h2pi | hlt2pi
      · rw [h2pi, Real.cos_two_pi] at hcos_le; linarith
      · linarith [sin_neg_of_pi_lt_of_lt_two_pi hgt hlt2pi]
    have hp_le : p.1 ≤ 3 * Real.pi / 4 := by
      by_contra! hgt
      have hsin_pos : 0 < Real.sin (p.1 - 3 * Real.pi / 4) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
      have hsin_neg : Real.sin (3 * Real.pi / 4 - p.1) < 0 := by
        rw [show 3 * Real.pi / 4 - p.1 = -(p.1 - 3 * Real.pi / 4) by ring, Real.sin_neg]; linarith
      rw [sin_three_pi_div_four_sub] at hsin_neg; nlinarith
    exact ⟨hp_ge, hp_le⟩
  · rintro ⟨hp_ge, hp_le⟩
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsin_ge := Real.sin_nonneg_of_nonneg_of_le_pi (x := p.1) (by linarith) (by linarith)
    have hcos_le := cos_nonpos_of_mem_Icc_pi_div_two_three_pi_div_two hp_ge (by linarith)
    have hsin_diff := Real.sin_nonneg_of_nonneg_of_le_pi (x := 3 * Real.pi / 4 - p.1)
      (by linarith) (by linarith)
    rw [sin_three_pi_div_four_sub] at hsin_diff
    have hsum_ge := nonneg_of_mul_nonneg_right hsin_diff hsqrt_pos
    refine ⟨simplexVertex2_mem_unitSimplex2, ?_, ?_, ?_⟩
    · rw [mem_nonnegOrthant_iff]; intro i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, PiLp.neg_apply, hv20, hv21] <;> linarith
    · rw [mem_nonnegOrthant_iff]; intro i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, PiLp.sub_apply, hv10, hv11, hv20, hv21] <;> linarith
    · rw [sub_self]; exact (isProperNontrivialCone_nonnegOrthant 2).zero_mem

/-- Characterization of parameters `p ∈ [0, 2π]` for which `simplexVertex1 = (1, 0)` is ideal
efficient: `(1, 0) ∈ ieSol ... p` if and only if `p ∈ [5π/4, 3π/2]`. -/
theorem simplexVertex1_mem_ieSol_rotSimplexObj_iff (p : SimplexRotParam) :
    simplexVertex1 ∈
        ieSol (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2) p ↔
      (p : ℝ) ∈ Set.Icc (5 * Real.pi / 4) (3 * Real.pi / 2) := by
  rw [mem_ieSol_rotSimplexObj_iff_vertices]
  obtain ⟨hv10, hv11⟩ := rotSimplexObj_simplexVertex1_coords p
  obtain ⟨hv20, hv21⟩ := rotSimplexObj_simplexVertex2_coords p
  have hsqrt_pos : 0 < Real.sqrt 2 / 2 := by positivity
  constructor
  · rintro ⟨_, h0, _, hv2⟩
    have hcos_le := mem_nonnegOrthant_iff.mp h0 0; rw [PiLp.neg_apply, hv10] at hcos_le
    have hsin_le := mem_nonnegOrthant_iff.mp h0 1; rw [PiLp.neg_apply, hv11] at hsin_le
    have hdiff_ge := mem_nonnegOrthant_iff.mp hv2 1; rw [PiLp.sub_apply, hv21, hv11] at hdiff_ge
    rcases p.2 with ⟨hp0, hp2pi⟩
    have hp_ge_pi : Real.pi ≤ p.1 := by
      by_contra! hlt
      rcases eq_or_lt_of_le hp0 with h0_eq | hpos
      · rw [← h0_eq, Real.cos_zero] at hcos_le; linarith
      · linarith [Real.sin_pos_of_pos_of_lt_pi hpos hlt]
    have hp_le : p.1 ≤ 3 * Real.pi / 2 := by
      by_contra! hgt; linarith [cos_pos_of_three_pi_div_two_lt_of_le_two_pi hgt hp2pi]
    have hp_ge : 5 * Real.pi / 4 ≤ p.1 := by
      by_contra! hlt
      have hsin_pos : 0 < Real.sin (5 * Real.pi / 4 - p.1) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
      have hsin_neg : Real.sin (p.1 - 5 * Real.pi / 4) < 0 := by
        rw [show p.1 - 5 * Real.pi / 4 = -(5 * Real.pi / 4 - p.1) by ring, Real.sin_neg]; linarith
      rw [sin_sub_five_pi_div_four] at hsin_neg; nlinarith
    exact ⟨hp_ge, hp_le⟩
  · rintro ⟨hp_ge, hp_le⟩
    have hpi : 0 < Real.pi := Real.pi_pos
    have hcos_le := cos_nonpos_of_mem_Icc_pi_div_two_three_pi_div_two (by linarith) hp_le
    have hsin_le : Real.sin p.1 ≤ 0 := by
      have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := p.1 - Real.pi)
        (by linarith) (by linarith)
      have heq : Real.sin p.1 = -Real.sin (p.1 - Real.pi) := by
        conv_lhs => rw [show p.1 = (p.1 - Real.pi) + Real.pi by ring]
        exact Real.sin_add_pi (p.1 - Real.pi)
      linarith
    have hsin_diff := Real.sin_nonneg_of_nonneg_of_le_pi (x := p.1 - 5 * Real.pi / 4)
      (by linarith) (by linarith)
    rw [sin_sub_five_pi_div_four] at hsin_diff
    have hdiff_ge := nonneg_of_mul_nonneg_right hsin_diff hsqrt_pos
    refine ⟨simplexVertex1_mem_unitSimplex2, ?_, ?_, ?_⟩
    · rw [mem_nonnegOrthant_iff]; intro i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, PiLp.neg_apply, hv10, hv11] <;> linarith
    · rw [sub_self]; exact (isProperNontrivialCone_nonnegOrthant 2).zero_mem
    · rw [mem_nonnegOrthant_iff]; intro i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, PiLp.sub_apply, hv10, hv11, hv20, hv21] <;> linarith

/-- **Complete piecewise characterization of the ideal efficient solution mapping** for the
planar rotating-simplex vector optimization family across `P = [0, 2π]`:
`ieSol` equals `{(0, 0)}` at `{0, 2π}`, `{(0, 1)}` (`{simplexVertex2}`) on `[π/2, 3π/4]`,
`{(1, 0)}` (`{simplexVertex1}`) on `[5π/4, 3π/2]`, and `∅` everywhere else. -/
theorem ieSol_rotSimplexObj_eq (p : SimplexRotParam) :
    ieSol (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2) p =
      if (p : ℝ) = 0 ∨ (p : ℝ) = 2 * Real.pi then {(0 : EuclideanSpace ℝ (Fin 2))}
      else if (p : ℝ) ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 4) then {simplexVertex2}
      else if (p : ℝ) ∈ Set.Icc (5 * Real.pi / 4) (3 * Real.pi / 2) then {simplexVertex1}
      else ∅ := by
  ext x
  split_ifs with h0 h2 h1
  · simp only [Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ (zero_mem_ieSol_rotSimplexObj_iff p).mpr h0⟩
    exact injective_rotSimplexObj p (eq_of_mem_ieSol (C := fun _ ↦ nonnegOrthant 2)
      (isPointedCone_nonnegOrthant 2) hx ((zero_mem_ieSol_rotSimplexObj_iff p).mpr h0))
  · simp only [Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ (simplexVertex2_mem_ieSol_rotSimplexObj_iff p).mpr h2⟩
    exact injective_rotSimplexObj p (eq_of_mem_ieSol (C := fun _ ↦ nonnegOrthant 2)
      (isPointedCone_nonnegOrthant 2) hx ((simplexVertex2_mem_ieSol_rotSimplexObj_iff p).mpr h2))
  · simp only [Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ (simplexVertex1_mem_ieSol_rotSimplexObj_iff p).mpr h1⟩
    exact injective_rotSimplexObj p (eq_of_mem_ieSol (C := fun _ ↦ nonnegOrthant 2)
      (isPointedCone_nonnegOrthant 2) hx ((simplexVertex1_mem_ieSol_rotSimplexObj_iff p).mpr h1))
  · simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    rcases mem_vertices_of_mem_ieSol_rotSimplexObj hx with rfl | rfl | rfl
    · exact h0 ((zero_mem_ieSol_rotSimplexObj_iff p).mp hx)
    · exact h1 ((simplexVertex1_mem_ieSol_rotSimplexObj_iff p).mp hx)
    · exact h2 ((simplexVertex2_mem_ieSol_rotSimplexObj_iff p).mp hx)

/-- **Explicit vertex-swap disproof at `p = π/2` and `p = 3π/2`**:
at `p₁ = π/2`, the ideal efficient solution set is `{(0, 1)}` (`{simplexVertex2}`) and not
`{(1, 0)}` (`{simplexVertex1}`); at `p₂ = 3π/2`, it is `{(1, 0)}` and not `{(0, 1)}`. -/
theorem ieSol_rotSimplexObj_at_pi_div_two_and_three_pi_div_two :
    let p₁ : SimplexRotParam := ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩⟩
    let p₂ : SimplexRotParam := ⟨3 * Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩⟩
    ieSol (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2) p₁ = {simplexVertex2} ∧
      ieSol (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2) p₁ ≠ {simplexVertex1} ∧
      ieSol (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2) p₂ = {simplexVertex1} ∧
      ieSol (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2) p₂ ≠
        {simplexVertex2} := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  let p₁ : SimplexRotParam := ⟨Real.pi / 2, ⟨by positivity, by linarith⟩⟩
  let p₂ : SimplexRotParam := ⟨3 * Real.pi / 2, ⟨by positivity, by linarith⟩⟩
  have hp₁ : ieSol (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2) p₁ =
      {simplexVertex2} := by
    rw [ieSol_rotSimplexObj_eq]; split_ifs with h0 h2
    · exfalso; rcases h0 with h | h <;> dsimp [p₁] at h <;> linarith
    · rfl
    all_goals exfalso; apply h2; dsimp [p₁]; exact ⟨le_rfl, by linarith⟩
  have hp₂ : ieSol (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2) p₂ =
      {simplexVertex1} := by
    rw [ieSol_rotSimplexObj_eq]; split_ifs with h0 h2 h1
    · exfalso; rcases h0 with h | h <;> dsimp [p₂] at h <;> linarith
    · exfalso; rcases h2 with ⟨_, h⟩; dsimp [p₂] at h; linarith
    · rfl
    · exfalso; apply h1; dsimp [p₂]; exact ⟨by linarith, le_rfl⟩
  refine ⟨hp₁, ?_, hp₂, ?_⟩
  · rw [hp₁, ne_eq, Set.singleton_eq_singleton_iff]; exact simplexVertex1_ne_simplexVertex2.symm
  · rw [hp₂, ne_eq, Set.singleton_eq_singleton_iff]; exact simplexVertex1_ne_simplexVertex2

/-- At `p = π/4 ∈ [0, 2π]`, no ideal efficient solution exists (`ieSol = ∅`). -/
theorem ieSol_rotSimplexObj_pi_div_four_eq_empty :
    ieSol (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2)
        ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩⟩ = ∅ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [ieSol_rotSimplexObj_eq]; split_ifs with h0 h2 h1
  · exfalso; rcases h0 with h | h <;> linarith
  · exfalso; linarith [h2.1]
  · exfalso; linarith [h1.1]
  · rfl

/-- The rotating-simplex vector optimization family lacks global ideal solvability on `[0, 2π]`. -/
theorem not_forall_nonempty_ieSol_rotSimplexObj :
    ¬ ∀ p : SimplexRotParam,
      (ieSol (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2) p).Nonempty := by
  intro h
  have hne := h ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩⟩
  rw [ieSol_rotSimplexObj_pi_div_four_eq_empty] at hne
  exact Set.not_nonempty_empty hne

/-! ### 3. Exact Cone-Decrease Rate, Isometric Lipschitz Constant, and Threshold Failure -/

private theorem neg_rotSimplexObj_eq (p : SimplexRotParam) (y : EuclideanSpace ℝ (Fin 2)) :
    -rotSimplexObj p y = (1 : ℝ) • matrixToEuclideanCLM (rot2Matrix (p.1 + Real.pi)) y := by
  ext i
  fin_cases i <;>
    simp [rotSimplexObj_apply, rot2Matrix_def, Fin.sum_univ_two, Real.cos_add_pi,
      Real.sin_add_pi] <;>
    ring

/-- For every `p : SimplexRotParam`, `rotSimplexObj p` is globally `nonnegOrthant 2`-decreasing on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isConeDecreasing_rotSimplexObj (p : SimplexRotParam) :
    IsConeDecreasing (nonnegOrthant 2) (rotSimplexObj p) := by
  rw [isConeDecreasing_iff]; intro x; rw [isConeDecreasingAt_def]
  have hfun : (fun y ↦ ({-rotSimplexObj p y} : Set (EuclideanSpace ℝ (Fin 2)))) =
      (fun y ↦ {(1 : ℝ) • matrixToEuclideanCLM (rot2Matrix (p.1 + Real.pi)) y}) := by
    ext y z; rw [neg_rotSimplexObj_eq]
  rw [hfun]; exact (exactConeIncreaseBound_rot2Matrix_eq (p.1 + Real.pi) zero_lt_one x).1

/-- Exact bound of `nonnegOrthant 2`-decrease of `rotSimplexObj p` at every `x ∈ ℝ²`:
`exactConeDecreaseBound (nonnegOrthant 2) (rotSimplexObj p) x = ENNReal.ofReal (1 / √2 + 1)`. -/
theorem exactConeDecreaseBound_rotSimplexObj_eq (p : SimplexRotParam)
    (x : EuclideanSpace ℝ (Fin 2)) :
    exactConeDecreaseBound (nonnegOrthant 2) (rotSimplexObj p) x =
      ENNReal.ofReal (1 / Real.sqrt 2 + 1) := by
  rw [exactConeDecreaseBound_def]
  have hfun : (fun y ↦ ({-rotSimplexObj p y} : Set (EuclideanSpace ℝ (Fin 2)))) =
      (fun y ↦ {(1 : ℝ) • matrixToEuclideanCLM (rot2Matrix (p.1 + Real.pi)) y}) := by
    ext y z; rw [neg_rotSimplexObj_eq]
  rw [hfun]; exact (exactConeIncreaseBound_rot2Matrix_eq (p.1 + Real.pi) zero_lt_one x).2

/-- Unconstrained infimum of `exactConeDecreaseBound` over `[0, 2π] × ℝ²`. -/
theorem iInf_exactConeDecreaseBound_rotSimplexObj_eq :
    (⨅ (p : SimplexRotParam) (x : EuclideanSpace ℝ (Fin 2)),
      exactConeDecreaseBound (nonnegOrthant 2) (rotSimplexObj p) x) =
      ENNReal.ofReal (1 / Real.sqrt 2 + 1) := by
  have p₀ : SimplexRotParam := ⟨0, ⟨le_rfl, by positivity⟩⟩
  refine le_antisymm ?_ (le_iInf fun p ↦ le_iInf fun x ↦
    (exactConeDecreaseBound_rotSimplexObj_eq p x).ge)
  exact iInf_le_of_le p₀ (iInf_le_of_le 0 (exactConeDecreaseBound_rotSimplexObj_eq p₀ 0).le)

/-- Exact uniform cone-decrease constant `\underline{\alpha}_{f, \mathbb{R}^2_+, \mathcal{R}}` of
the rotating-simplex vector optimization family:
`vopDecreaseConst (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2) =
ENNReal.ofReal (1 / √2 + 1)`. -/
theorem vopDecreaseConst_rotSimplexObj_eq :
    vopDecreaseConst (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2) =
      ENNReal.ofReal (1 / Real.sqrt 2 + 1) := by
  refine le_antisymm ?_ ?_
  · let p₀ : SimplexRotParam := ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩⟩
    have hnot : ¬ vopMap rotSimplexObj (fun _ ↦ unitSimplex2) p₀ 0 ⊆ nonnegOrthant 2 := by
      intro hsub
      have hmem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
          ieSol (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2) p₀ :=
        mem_ieSol_iff.mpr ⟨zero_mem_unitSimplex2, hsub⟩
      rw [ieSol_rotSimplexObj_pi_div_four_eq_empty] at hmem; exact hmem
    exact (vopDecreaseConst_le_of_mem (C := fun _ ↦ nonnegOrthant 2) (f := rotSimplexObj)
      (R := fun _ ↦ unitSimplex2) hnot zero_mem_unitSimplex2).trans
      (exactConeDecreaseBound_rotSimplexObj_eq p₀ 0).le
  · rw [vopDecreaseConst_def]
    refine le_iInf fun p ↦ le_iInf fun x ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ ?_
    exact (exactConeDecreaseBound_rotSimplexObj_eq p x).ge

/-- `vopDecreaseConst` strictly exceeds `1` for the rotating-simplex problem. -/
theorem one_lt_vopDecreaseConst_rotSimplexObj :
    1 < vopDecreaseConst (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2) := by
  rw [vopDecreaseConst_rotSimplexObj_eq, ← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
  linarith [show 0 < 1 / Real.sqrt 2 by positivity]

/-- `rotSimplexObj p` is an isometry on `EuclideanSpace ℝ (Fin 2)`. -/
theorem dist_rotSimplexObj (p : SimplexRotParam) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    dist (rotSimplexObj p x₁) (rotSimplexObj p x₂) = dist x₁ x₂ := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : rotSimplexObj p x₁ - rotSimplexObj p x₂ = rotSimplexObj p (x₁ - x₂) := by
    simp [rotSimplexObj_apply, map_sub]
  rw [hsub, norm_rotSimplexObj]

/-- `rotSimplexObj p` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin 2)` for every `p`. -/
theorem lipschitzWith_rotSimplexObj (p : SimplexRotParam) :
    LipschitzWith 1 (rotSimplexObj p) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_rotSimplexObj]

/-- Planar rotations preserve the Euclidean unit sphere `Metric.sphere 0 1` (`O_p \mathbb{S} =
\mathbb{S}`). -/
theorem image_rotSimplexObj_sphere_zero_one (p : SimplexRotParam) :
    rotSimplexObj p '' Metric.sphere 0 1 = Metric.sphere 0 1 := by
  ext y
  simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right]
  constructor
  · rintro ⟨x, hx, rfl⟩; rw [norm_rotSimplexObj, hx]
  · intro hy
    let x : EuclideanSpace ℝ (Fin 2) := matrixToEuclideanCLM (rot2Matrix (-p.1)) y
    have hO : rot2Matrix (-p.1) ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
      (Matrix.mem_specialOrthogonalGroup_iff.mp (rot2Matrix_mem_specialOrthogonalGroup (-p.1))).1
    refine ⟨x, by dsimp [x]; rw [norm_matrixToEuclideanCLM_of_mem_orthogonalGroup hO, hy], ?_⟩
    dsimp [x]; rw [rotSimplexObj_apply]
    have hcomp := matrixToEuclideanCLM_mul (rot2Matrix p.1) (rot2Matrix (-p.1))
    have hmul : rot2Matrix p.1 * rot2Matrix (-p.1) = 1 := by
      rw [rot2Matrix_mul, add_neg_cancel]
      ext i j; fin_cases i <;> fin_cases j <;> simp [rot2Matrix_def]
    rw [hmul, matrixToEuclideanCLM_one] at hcomp
    exact DFunLike.congr_fun hcomp.symm y

/-- Even restricted to the complement `unitSimplex2ᶜ`, any Lipschitz constant `ℓ` for
`rotSimplexObj p` satisfies `1 ≤ ℓ`. -/
theorem one_le_of_dist_rotSimplexObj_le_on_compl (p : SimplexRotParam) {ℓ : ℝ}
    (hℓ : ∀ x₁ ∈ unitSimplex2ᶜ, ∀ x₂ ∈ unitSimplex2ᶜ,
      dist (rotSimplexObj p x₁) (rotSimplexObj p x₂) ≤ ℓ * dist x₁ x₂) :
    1 ≤ ℓ := by
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 0]
  have hdist : dist x₁ x₂ = 1 := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (x₁ - x₂)), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp [x₁, x₂]; norm_num
  have hineq := hℓ x₁ (by simp [x₁]) x₂ (by simp [x₂])
  rwa [dist_rotSimplexObj, hdist, mul_one] at hineq

/-- Any global Lipschitz constant `ℓ` for `rotSimplexObj p` on `ℝ²` satisfies `1 ≤ ℓ`. -/
theorem one_le_of_dist_rotSimplexObj_le (p : SimplexRotParam) {ℓ : ℝ}
    (hℓ : ∀ x₁ x₂ : EuclideanSpace ℝ (Fin 2),
      dist (rotSimplexObj p x₁) (rotSimplexObj p x₂) ≤ ℓ * dist x₁ x₂) :
    1 ≤ ℓ :=
  one_le_of_dist_rotSimplexObj_le_on_compl p (fun x₁ _ x₂ _ ↦ hℓ x₁ x₂)

/-- Real-valued gap `\underline{\alpha}_{f, \mathbb{R}^2_+, \mathcal{R}} - 1 = 1 / \sqrt{2}`. -/
theorem toReal_vopDecreaseConst_rotSimplexObj_sub_one_eq :
    (vopDecreaseConst (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2)).toReal - 1 =
      1 / Real.sqrt 2 := by
  rw [vopDecreaseConst_rotSimplexObj_eq, ENNReal.toReal_ofReal (by positivity)]; ring

/-- Strict inequality `\underline{\alpha}_{f, \mathbb{R}^2_+, \mathcal{R}} - 1 = 1 / \sqrt{2} < 1`,
showing that the sharp Lipschitz constant `\ell_f = 1` violates the threshold condition. -/
theorem toReal_vopDecreaseConst_rotSimplexObj_sub_one_lt_one :
    (vopDecreaseConst (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2)).toReal - 1 <
      1 := by
  rw [toReal_vopDecreaseConst_rotSimplexObj_sub_one_eq]
  have hsqrt_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  exact (div_lt_one (zero_lt_one.trans hsqrt_gt)).mpr hsqrt_gt

/-- Failure of the `ℝ≥0∞`-valued Lipschitz-decrease threshold condition
`ENNReal.ofReal 1 < vopDecreaseConst ... - 1` required by `nonempty_ieSol` and
`global_ideal_solvability`. -/
theorem not_ofReal_one_lt_vopDecreaseConst_rotSimplexObj_sub_one :
    ¬ ENNReal.ofReal 1 <
      vopDecreaseConst (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2) - 1 := by
  rw [vopDecreaseConst_rotSimplexObj_eq]
  have hsub : ENNReal.ofReal (1 / Real.sqrt 2 + 1) - 1 = ENNReal.ofReal (1 / Real.sqrt 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one]; ring_nf
  rw [hsub, not_lt]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlt := toReal_vopDecreaseConst_rotSimplexObj_sub_one_lt_one
  rw [toReal_vopDecreaseConst_rotSimplexObj_sub_one_eq] at hlt
  exact hlt.le

/-- **Complete summary of the rotating-simplex counterexample**:
every hypothesis of global ideal solvability (`IsProperNontrivialCone`, nonempty closed feasible
sets, closed `C`-bounded feasible images, `1 < vopDecreaseConst`, continuity, and `1`-Lipschitz
continuity on `(unitSimplex2)ᶜ`) holds except the strict coupling inequality
`\ell_f < \underline{\alpha}_{f, \mathbb{R}^2_+, \mathcal{R}} - 1`, and global ideal solvability
fails on `[0, 2π]`. -/
theorem simplexRotation_counterexample_summary :
    IsProperNontrivialCone (nonnegOrthant 2) ∧
      (unitSimplex2.Nonempty ∧ IsClosed unitSimplex2) ∧
      (∀ p : SimplexRotParam,
        IsClosed (rotSimplexObj p '' unitSimplex2) ∧
          IsBounded ((rotSimplexObj p '' unitSimplex2) \ nonnegOrthant 2)) ∧
      1 < vopDecreaseConst (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2) ∧
      (∀ p : SimplexRotParam, Continuous (rotSimplexObj p)) ∧
      (∀ p : SimplexRotParam, ∀ x₁ x₂ : EuclideanSpace ℝ (Fin 2),
        dist (rotSimplexObj p x₁) (rotSimplexObj p x₂) = dist x₁ x₂) ∧
      (∀ p : SimplexRotParam, ∀ ℓ : ℝ,
        (∀ x₁ ∈ unitSimplex2ᶜ, ∀ x₂ ∈ unitSimplex2ᶜ,
          dist (rotSimplexObj p x₁) (rotSimplexObj p x₂) ≤ ℓ * dist x₁ x₂) → 1 ≤ ℓ) ∧
      ¬ ENNReal.ofReal 1 <
        vopDecreaseConst (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2) - 1 ∧
      ¬ ∀ p : SimplexRotParam,
        (ieSol (fun _ ↦ nonnegOrthant 2) rotSimplexObj (fun _ ↦ unitSimplex2) p).Nonempty :=
  ⟨isProperNontrivialCone_nonnegOrthant 2,
    ⟨nonempty_unitSimplex2, isClosed_unitSimplex2⟩,
    fun p ↦ ⟨isClosed_image_rotSimplexObj_unitSimplex2 p,
      isBounded_image_rotSimplexObj_unitSimplex2_diff_nonnegOrthant p⟩,
    one_lt_vopDecreaseConst_rotSimplexObj,
    continuous_rotSimplexObj,
    dist_rotSimplexObj,
    fun p _ hℓ ↦ one_le_of_dist_rotSimplexObj_le_on_compl p hℓ,
    not_ofReal_one_lt_vopDecreaseConst_rotSimplexObj_sub_one,
    not_forall_nonempty_ieSol_rotSimplexObj⟩

end Papers.arxiv_2405_01123
