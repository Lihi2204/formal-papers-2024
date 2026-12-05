module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasile Pop, Iuliana Teodorescu, Razvan
   Teodorescu, "Restricted isometric compression of sparse datasets into low-dimensional
   varieties", arXiv:2405.06200 (v1), https://arxiv.org/abs/2405.06200. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import PaperLib.Statistics.HighDimensional.SparseMaximalCovering
public import Papers.arxiv_2405_06200.SparseBasics

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Restricted Isometry Property and Sparse Recovery

Formalizes the Restricted Isometry Property (RIP) and deterministic noiseless and noisy
compressed-sensing recovery results from Section 1.2 (Definition 1.15, Theorem 1.16, and
Theorem 1.17) of Vasile Pop, Iuliana Teodorescu, and Razvan Teodorescu, *"Restricted isometric
compression of sparse datasets into low-dimensional varieties"* (`arXiv:2405.06200v1`).

## Main declarations

- `Papers.arxiv_2405_06200.IsRestrictedIsometryConstant`:
  the `s`-th restricted isometry constant `δ ≥ 0` of a matrix `A : Matrix (Fin m) (Fin N) 𝕜`,
  bridged to `Matrix.IsComplexRestrictedIsometry` over `ℂ` and `Matrix.IsRestrictedIsometry`
  over `ℝ`, together with monotonicity (`IsRestrictedIsometryConstant.mono`) and positive/zero
  non-vacuity witnesses (`isRestrictedIsometryConstant_one`,
  `not_isRestrictedIsometryConstant_zero`).
- `Papers.arxiv_2405_06200.exists_convex_comb_isSparseVec_of_norm_le`:
  the Cai–Zhang sparse polytope decomposition lemma expressing any vector with `‖v‖_∞ ≤ α`
  and `‖v‖₁ ≤ s * α` as a strict convex combination of `s`-sparse vectors with bounded
  `ℓ_∞` and `ℓ₂` norms.
- `Papers.arxiv_2405_06200.ripRecoveryConstC`,
  `Papers.arxiv_2405_06200.ripRecoveryConstD`,
  `Papers.arxiv_2405_06200.noisy_l1_recovery_of_rip`,
  `Papers.arxiv_2405_06200.noisy_l1_recovery_of_rip_four_div_sqrt41`:
  deterministic noisy and compressible `ℓ₁`- and `ℓ₂`-error recovery bounds under `δ_{2s} < 2 / 3`
  and the sharper threshold `δ_{2s} < 4 / √41` with constants depending only on `δ`.
- `Papers.arxiv_2405_06200.isUniqueL1Minimizer_of_rip`:
  noiseless exact recovery of every `s`-sparse vector via basis pursuit under `δ_{2s} < 1 / 3`.

## Source correspondence

- `main.tex` (`arXiv:2405.06200v1`, compiled body before
  `\end{document}`):
  - Definition 1.15 (`main.tex:256–261`): `IsRestrictedIsometryConstant`,
    `isRestrictedIsometryConstant_iff_isComplexRestrictedIsometry`,
    `isRestrictedIsometryConstant_real_iff`.
  - Theorem 1.16 (`main.tex:265–266`): `isUniqueL1Minimizer_of_rip`.
  - Theorem 1.17 (`main.tex:268–274`): `exists_convex_comb_isSparseVec_of_norm_le`,
    `noisy_l1_recovery_of_rip`, `noisy_l1_recovery_of_rip_four_div_sqrt41`.

## Formalization Notes

None for Definition 1.15 and Theorems 1.16–1.17.
-/

@[expose] public section

open Finset Real
open scoped BigOperators Matrix

namespace Papers.arxiv_2405_06200

section RestrictedIsometryDefs

variable {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}

/-- The `s`-th restricted isometry constant `δ ≥ 0` of a matrix `A : Matrix (Fin m) (Fin N) 𝕜`:
every `s`-sparse vector `x : Fin N → 𝕜` satisfies
`(1 - δ) * ‖x‖₂² ≤ ‖A x‖₂² ≤ (1 + δ) * ‖x‖₂²`. -/
def IsRestrictedIsometryConstant (A : Matrix (Fin m) (Fin N) 𝕜) (s : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ x : Fin N → 𝕜, IsSparseVec s x →
    (1 - δ) * vecL2Norm x ^ 2 ≤ vecL2Norm (A *ᵥ x) ^ 2 ∧
      vecL2Norm (A *ᵥ x) ^ 2 ≤ (1 + δ) * vecL2Norm x ^ 2

/-- Definitional equation for `IsRestrictedIsometryConstant`. -/
lemma isRestrictedIsometryConstant_def (A : Matrix (Fin m) (Fin N) 𝕜) (s : ℕ) (δ : ℝ) :
    IsRestrictedIsometryConstant A s δ =
      (0 ≤ δ ∧ ∀ x : Fin N → 𝕜, IsSparseVec s x →
        (1 - δ) * vecL2Norm x ^ 2 ≤ vecL2Norm (A *ᵥ x) ^ 2 ∧
          vecL2Norm (A *ᵥ x) ^ 2 ≤ (1 + δ) * vecL2Norm x ^ 2) := rfl

/-- Equivalence unfolding `IsRestrictedIsometryConstant`. -/
@[simp, grind =]
lemma isRestrictedIsometryConstant_iff {A : Matrix (Fin m) (Fin N) 𝕜} {s : ℕ} {δ : ℝ} :
    IsRestrictedIsometryConstant A s δ ↔
      0 ≤ δ ∧ ∀ x : Fin N → 𝕜, IsSparseVec s x →
        (1 - δ) * vecL2Norm x ^ 2 ≤ vecL2Norm (A *ᵥ x) ^ 2 ∧
          vecL2Norm (A *ᵥ x) ^ 2 ≤ (1 + δ) * vecL2Norm x ^ 2 := Iff.rfl

/-- Nonnegativity of the restricted isometry constant `δ`. -/
lemma IsRestrictedIsometryConstant.delta_nonneg {A : Matrix (Fin m) (Fin N) 𝕜} {s : ℕ} {δ : ℝ}
    (h : IsRestrictedIsometryConstant A s δ) : 0 ≤ δ :=
  h.1

/-- Lower restricted isometry bound `(1 - δ) * ‖x‖₂² ≤ ‖A x‖₂²` for `s`-sparse `x`. -/
lemma IsRestrictedIsometryConstant.lower_bound {A : Matrix (Fin m) (Fin N) 𝕜} {s : ℕ} {δ : ℝ}
    (h : IsRestrictedIsometryConstant A s δ) {x : Fin N → 𝕜} (hx : IsSparseVec s x) :
    (1 - δ) * vecL2Norm x ^ 2 ≤ vecL2Norm (A *ᵥ x) ^ 2 :=
  (h.2 x hx).1

/-- Upper restricted isometry bound `‖A x‖₂² ≤ (1 + δ) * ‖x‖₂²` for `s`-sparse `x`. -/
lemma IsRestrictedIsometryConstant.upper_bound {A : Matrix (Fin m) (Fin N) 𝕜} {s : ℕ} {δ : ℝ}
    (h : IsRestrictedIsometryConstant A s δ) {x : Fin N → 𝕜} (hx : IsSparseVec s x) :
    vecL2Norm (A *ᵥ x) ^ 2 ≤ (1 + δ) * vecL2Norm x ^ 2 :=
  (h.2 x hx).2

/-- Sparse Euclidean operator bound `‖A x‖₂ ≤ √(1 + δ) * ‖x‖₂`. -/
lemma IsRestrictedIsometryConstant.vecL2Norm_mulVec_le {A : Matrix (Fin m) (Fin N) 𝕜}
    {s : ℕ} {δ : ℝ} (h : IsRestrictedIsometryConstant A s δ)
    {x : Fin N → 𝕜} (hx : IsSparseVec s x) :
    vecL2Norm (A *ᵥ x) ≤ Real.sqrt (1 + δ) * vecL2Norm x := by
  have h1δ : 0 ≤ 1 + δ := by linarith [h.delta_nonneg]
  refine (sq_le_sq₀ (vecL2Norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (vecL2Norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt h1δ]
  exact h.upper_bound hx

/-- Monotonicity of `IsRestrictedIsometryConstant` in the sparsity order `s₁ ≤ s₂`. -/
lemma IsRestrictedIsometryConstant.mono {A : Matrix (Fin m) (Fin N) 𝕜} {s₁ s₂ : ℕ} {δ : ℝ}
    (h : IsRestrictedIsometryConstant A s₂ δ) (hs : s₁ ≤ s₂) :
    IsRestrictedIsometryConstant A s₁ δ :=
  ⟨h.1, fun x hx ↦ h.2 x (hx.mono hs)⟩

/-- Bridge between `IsRestrictedIsometryConstant` over `ℂ` and
`Matrix.IsComplexRestrictedIsometry`. -/
theorem isRestrictedIsometryConstant_iff_isComplexRestrictedIsometry
    (A : Matrix (Fin m) (Fin N) ℂ) (s : ℕ) (δ : ℝ) :
    IsRestrictedIsometryConstant A s δ ↔ Matrix.IsComplexRestrictedIsometry A s δ := by
  simp only [isRestrictedIsometryConstant_iff, Matrix.isComplexRestrictedIsometry_iff,
    isSparseVec_iff_isComplexSparseVec, vecL2Norm_eq_norm_euclideanSpace]

private lemma isSparseVec_real_iff_matrix {N s : ℕ} (x : Fin N → ℝ) :
    IsSparseVec s x ↔ Matrix.IsSparseVec s x := by
  classical
  rw [isSparseVec_iff, Matrix.isSparseVec_iff_card_sparseSupport_le, l0Norm_def]
  have hset : (Finset.univ.filter fun j : Fin N ↦ x j ≠ 0) = Matrix.sparseSupport x := by
    ext j
    simp [Matrix.mem_sparseSupport_iff]
  rw [hset]

private lemma vecL2Norm_sq_real_eq_matrix {N : ℕ} (x : Fin N → ℝ) :
    vecL2Norm x ^ 2 = PaperLib.Matrix.vecL2NormSq x := by
  rw [vecL2Norm_eq_norm_euclideanSpace, ← Matrix.vecL2Norm_eq_norm_toLp, Matrix.sq_vecL2Norm]

/-- Bridge between `IsRestrictedIsometryConstant` over `ℝ` and
`Matrix.IsRestrictedIsometry`. -/
theorem isRestrictedIsometryConstant_real_iff
    (A : Matrix (Fin m) (Fin N) ℝ) (s : ℕ) (δ : ℝ) :
    IsRestrictedIsometryConstant A s δ ↔ Matrix.IsRestrictedIsometry A s δ := by
  simp only [isRestrictedIsometryConstant_iff, Matrix.isRestrictedIsometry_iff,
    isSparseVec_real_iff_matrix, vecL2Norm_sq_real_eq_matrix]

end RestrictedIsometryDefs

section Witnesses

/-- Positive witness: the `N × N` identity matrix over `𝕜` has restricted isometry constant `0`
at every sparsity order `s`. -/
theorem isRestrictedIsometryConstant_one {𝕜 : Type*} [RCLike 𝕜] (N s : ℕ) :
    IsRestrictedIsometryConstant (1 : Matrix (Fin N) (Fin N) 𝕜) s 0 := by
  rw [isRestrictedIsometryConstant_iff]
  refine ⟨le_rfl, fun x _ ↦ ?_⟩
  simp

/-- Negative witness: for `1 ≤ s`, `1 ≤ N`, and `δ < 1`, the `m × N` zero matrix fails
`IsRestrictedIsometryConstant` at order `s` and distortion `δ`. -/
theorem not_isRestrictedIsometryConstant_zero {𝕜 : Type*} [RCLike 𝕜] {m N s : ℕ}
    (hs : 1 ≤ s) (hN : 1 ≤ N) {δ : ℝ} (hδ : δ < 1) :
    ¬ IsRestrictedIsometryConstant (0 : Matrix (Fin m) (Fin N) 𝕜) s δ := by
  classical
  rw [isRestrictedIsometryConstant_iff]
  rintro ⟨_, hrip⟩
  let j₀ : Fin N := ⟨0, hN⟩
  let e₀ : Fin N → 𝕜 := fun j ↦ if j = j₀ then 1 else 0
  have he₀_sp : IsSparseVec s e₀ := by
    rw [isSparseVec_iff, l0Norm_def]
    refine (Finset.card_le_card (t := {j₀}) fun j hj ↦ ?_).trans (by simpa using hs)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e₀, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] at hj
    exact Finset.mem_singleton.mpr hj
  have he₀_norm : vecL2Norm e₀ ^ 2 = 1 := by
    rw [sq_vecL2Norm]
    have hite : ∀ j : Fin N, ‖e₀ j‖ ^ 2 = if j = j₀ then (1 : ℝ) else 0 := by
      intro j
      by_cases hj : j = j₀ <;> simp [e₀, hj]
    simp_rw [hite]
    simp
  have hlow := (hrip e₀ he₀_sp).1
  rw [Matrix.zero_mulVec, vecL2Norm_zero, he₀_norm] at hlow
  linarith

end Witnesses

section NormHelpers

variable {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}

/-- `vecL2Norm x = 0` if and only if `x = 0`. -/
@[simp, grind =]
lemma vecL2Norm_eq_zero_iff {x : Fin N → 𝕜} : vecL2Norm x = 0 ↔ x = 0 := by
  rw [vecL2Norm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

private lemma vecL2Norm_real_smul (r : ℝ) (x : Fin N → 𝕜) :
    vecL2Norm (r • x) = |r| * vecL2Norm x := by
  rw [vecL2Norm_def, vecL2Norm_def]
  have h : (∑ j : Fin N, ‖(r • x) j‖ ^ 2) = |r| ^ 2 * ∑ j : Fin N, ‖x j‖ ^ 2 := by
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, Finset.mul_sum]
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]

private lemma vecL2Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → (Fin N → 𝕜)) :
    vecL2Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, vecL2Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (vecL2Norm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma vecL2Norm_sq_add_of_disjoint_support (S : Finset (Fin N)) {u w : Fin N → 𝕜}
    (hu : ∀ j ∉ S, u j = 0) (hw : ∀ j ∈ S, w j = 0) :
    vecL2Norm (u + w) ^ 2 = vecL2Norm u ^ 2 + vecL2Norm w ^ 2 := by
  classical
  rw [sq_vecL2Norm, sq_vecL2Norm, sq_vecL2Norm, ← Finset.sum_add_sum_compl S,
    ← Finset.sum_add_sum_compl S (f := fun j ↦ ‖u j‖ ^ 2),
    ← Finset.sum_add_sum_compl S (f := fun j ↦ ‖w j‖ ^ 2)]
  have hu_compl : ∑ j ∈ Sᶜ, ‖u j‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [hu j (Finset.mem_compl.mp hj)]
  have hw_mem : ∑ j ∈ S, ‖w j‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [hw j hj]
  have hsum_mem : ∑ j ∈ S, ‖(u + w) j‖ ^ 2 = ∑ j ∈ S, ‖u j‖ ^ 2 :=
    Finset.sum_congr rfl fun j hj ↦ by simp [hw j hj]
  have hsum_compl : ∑ j ∈ Sᶜ, ‖(u + w) j‖ ^ 2 = ∑ j ∈ Sᶜ, ‖w j‖ ^ 2 :=
    Finset.sum_congr rfl fun j hj ↦ by simp [hu j (Finset.mem_compl.mp hj)]
  linarith

private lemma vecL2Norm_sq_comb_of_disjoint_support (S : Finset (Fin N)) {u w : Fin N → 𝕜}
    (hu : ∀ j ∉ S, u j = 0) (hw : ∀ j ∈ S, w j = 0) (c d : ℝ) :
    vecL2Norm (c • u + d • w) ^ 2 = c ^ 2 * vecL2Norm u ^ 2 + d ^ 2 * vecL2Norm w ^ 2 := by
  have hcu : ∀ j ∉ S, (c • u) j = 0 := fun j hj ↦ by simp [hu j hj]
  have hdw : ∀ j ∈ S, (d • w) j = 0 := fun j hj ↦ by simp [hw j hj]
  rw [vecL2Norm_sq_add_of_disjoint_support S hcu hdw, vecL2Norm_real_smul, vecL2Norm_real_smul,
    mul_pow, mul_pow, sq_abs, sq_abs]

private lemma mulVec_real_smul {m : ℕ} (A : Matrix (Fin m) (Fin N) 𝕜) (r : ℝ) (x : Fin N → 𝕜) :
    A *ᵥ (r • x) = r • (A *ᵥ x) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Algebra.smul_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end NormHelpers

section CaiZhangPolytope

variable {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}

private noncomputable def coordSupp (v : Fin N → 𝕜) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun j : Fin N ↦ v j ≠ 0

private lemma mem_coordSupp_iff {v : Fin N → 𝕜} {j : Fin N} :
    j ∈ coordSupp v ↔ v j ≠ 0 := by
  classical
  simp [coordSupp]

private noncomputable def satSupp (α : ℝ) (v : Fin N → 𝕜) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun j : Fin N ↦ ‖v j‖ = α

private lemma mem_satSupp_iff {α : ℝ} {v : Fin N → 𝕜} {j : Fin N} :
    j ∈ satSupp α v ↔ ‖v j‖ = α := by
  classical
  simp [satSupp]

private lemma satSupp_card_le {s : ℕ} {α : ℝ} (hα : 0 < α) (v : Fin N → 𝕜)
    (hl1 : vecL1Norm v ≤ (s : ℝ) * α) :
    (satSupp α v).card ≤ s := by
  have hsum : ((satSupp α v).card : ℝ) * α ≤ (s : ℝ) * α := by
    calc ((satSupp α v).card : ℝ) * α
        = ∑ _j ∈ satSupp α v, α := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ j ∈ satSupp α v, ‖v j‖ :=
          Finset.sum_congr rfl fun j hj ↦ (mem_satSupp_iff.mp hj).symm
      _ ≤ ∑ j : Fin N, ‖v j‖ :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ norm_nonneg (v j)
      _ = vecL1Norm v := (vecL1Norm_def v).symm
      _ ≤ (s : ℝ) * α := hl1
  exact Nat.cast_le.mp (le_of_mul_le_mul_right hsum hα)

private lemma polytope_base_case {s : ℕ} {α : ℝ} (hα : 0 < α) (v : Fin N → 𝕜)
    (hinf : ∀ j : Fin N, ‖v j‖ ≤ α) (hl1 : vecL1Norm v ≤ (s : ℝ) * α)
    (hcard : (coordSupp v).card ≤ s) :
    ∃ (K : ℕ) (lam : Fin K → ℝ) (u : Fin K → (Fin N → 𝕜)),
      (∀ i : Fin K, 0 < lam i) ∧
      (∑ i : Fin K, lam i = 1) ∧
      (∀ i : Fin K, IsSparseVec s (u i)) ∧
      (∀ (i : Fin K) (j : Fin N), ‖u i j‖ ≤ α ∧ (v j = 0 → u i j = 0)) ∧
      (∑ i : Fin K, lam i • u i = v) ∧
      (∀ i : Fin K, vecL2Norm (u i) ^ 2 ≤ (s : ℝ) * α ^ 2) := by
  classical
  refine ⟨1, fun _ ↦ 1, fun _ ↦ v, fun _ ↦ zero_lt_one, by simp, fun _ ↦ ?_,
    fun _ j ↦ ⟨hinf j, id⟩, by simp, fun _ ↦ ?_⟩
  · rw [isSparseVec_iff, l0Norm_def]
    refine (Finset.card_le_card fun j hj ↦ ?_).trans hcard
    simp only [Finset.mem_filter, Finset.mem_univ, ne_eq, true_and] at hj
    exact mem_coordSupp_iff.mpr hj
  · rw [sq_vecL2Norm]
    calc ∑ j : Fin N, ‖v j‖ ^ 2
        = ∑ j : Fin N, ‖v j‖ * ‖v j‖ := by simp_rw [sq]
      _ ≤ ∑ j : Fin N, α * ‖v j‖ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hinf j) (norm_nonneg _)
      _ = α * vecL1Norm v := by rw [← Finset.mul_sum, vecL1Norm_def]
      _ ≤ α * ((s : ℝ) * α) := mul_le_mul_of_nonneg_left hl1 hα.le
      _ = (s : ℝ) * α ^ 2 := by ring

private lemma exists_max_card_subset_sat_subset {s : ℕ} (hs : 1 ≤ s) {α : ℝ} (hα : 0 < α)
    (v : Fin N → 𝕜) (hinf : ∀ j : Fin N, ‖v j‖ ≤ α) (hl1 : vecL1Norm v ≤ (s : ℝ) * α)
    (hlt : s < (coordSupp v).card) :
    ∃ T₁ : Finset (Fin N),
      T₁ ⊆ coordSupp v ∧ T₁.card = s ∧ satSupp α v ⊆ T₁ ∧
        ∀ T : Finset (Fin N), T ⊆ coordSupp v → T.card = s →
          ∑ j ∈ T, ‖v j‖ ≤ ∑ j ∈ T₁, ‖v j‖ := by
  classical
  have hsat_sub : satSupp α v ⊆ coordSupp v := by
    intro j hj
    rw [mem_coordSupp_iff, ← norm_ne_zero_iff, mem_satSupp_iff.mp hj]
    exact hα.ne'
  have hsat_lt : (satSupp α v).card < s := by
    by_contra hge
    push Not at hge
    obtain ⟨Tsat, hTsat_sub, hTsat_card⟩ := Finset.exists_subset_card_eq hge
    have hTsat_supp : Tsat ⊆ coordSupp v := hTsat_sub.trans hsat_sub
    have hsdiff_pos : 0 < (coordSupp v \ Tsat).card := by
      rw [Finset.card_sdiff_of_subset hTsat_supp, hTsat_card]
      omega
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hsdiff_pos
    rw [Finset.mem_sdiff] at hj₀
    have hvj₀ : 0 < ‖v j₀‖ := norm_pos_iff.mpr (mem_coordSupp_iff.mp hj₀.1)
    have hsum_ge : (s : ℝ) * α + ‖v j₀‖ ≤ vecL1Norm v := by
      calc (s : ℝ) * α + ‖v j₀‖
          = (∑ _j ∈ Tsat, α) + ‖v j₀‖ := by rw [Finset.sum_const, nsmul_eq_mul, hTsat_card]
        _ = (∑ j ∈ Tsat, ‖v j‖) + ‖v j₀‖ := by
            congr 1
            exact Finset.sum_congr rfl fun j hj ↦ (mem_satSupp_iff.mp (hTsat_sub hj)).symm
        _ = ∑ j ∈ insert j₀ Tsat, ‖v j‖ := by rw [Finset.sum_insert hj₀.2, add_comm]
        _ ≤ ∑ j : Fin N, ‖v j‖ := Finset.sum_le_univ_sum_of_nonneg fun j ↦ norm_nonneg _
        _ = vecL1Norm v := (vecL1Norm_def v).symm
    linarith
  obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hlt)
  let ℱ := (coordSupp v).powersetCard s
  have hℱ_ne : ℱ.Nonempty := ⟨T₀, Finset.mem_powersetCard.mpr ⟨hT₀_sub, hT₀_card⟩⟩
  obtain ⟨T₁, hT₁_mem, hT₁_max⟩ := ℱ.exists_max_image (fun T ↦ ∑ j ∈ T, ‖v j‖) hℱ_ne
  obtain ⟨hT₁_sub, hT₁_card⟩ := Finset.mem_powersetCard.mp hT₁_mem
  refine ⟨T₁, hT₁_sub, hT₁_card, ?_, fun T hT hTc ↦
    hT₁_max T (Finset.mem_powersetCard.mpr ⟨hT, hTc⟩)⟩
  intro jsat hjsat
  by_contra hjsat_not
  have hnot_sub : ¬ T₁ ⊆ satSupp α v := by
    intro hsub
    have hle := (Finset.card_le_card hsub).trans_lt hsat_lt
    omega
  obtain ⟨j₁, hj₁_T₁, hj₁_not⟩ := Finset.not_subset.mp hnot_sub
  have hj₁_lt : ‖v j₁‖ < ‖v jsat‖ := by
    rw [mem_satSupp_iff.mp hjsat]
    exact lt_of_le_of_ne (hinf j₁) (fun heq ↦ hj₁_not (mem_satSupp_iff.mpr heq))
  let T' : Finset (Fin N) := insert jsat (T₁.erase j₁)
  have hjsat_not_er : jsat ∉ T₁.erase j₁ := fun h ↦ hjsat_not (Finset.mem_of_mem_erase h)
  have hT'_sub : T' ⊆ coordSupp v :=
    Finset.insert_subset_iff.mpr ⟨hsat_sub hjsat, (Finset.erase_subset j₁ T₁).trans hT₁_sub⟩
  have hT'_card : T'.card = s := by
    rw [Finset.card_insert_of_notMem hjsat_not_er, Finset.card_erase_of_mem hj₁_T₁, hT₁_card]
    omega
  have hsum_lt : ∑ j ∈ T₁, ‖v j‖ < ∑ j ∈ T', ‖v j‖ := by
    have h1 : ∑ j ∈ T₁, ‖v j‖ = ‖v j₁‖ + ∑ j ∈ T₁.erase j₁, ‖v j‖ :=
      (Finset.add_sum_erase T₁ (fun j ↦ ‖v j‖) hj₁_T₁).symm
    have h2 : ∑ j ∈ T', ‖v j‖ = ‖v jsat‖ + ∑ j ∈ T₁.erase j₁, ‖v j‖ :=
      Finset.sum_insert hjsat_not_er
    linarith
  have hle := hT₁_max T' (Finset.mem_powersetCard.mpr ⟨hT'_sub, hT'_card⟩)
  linarith

private lemma exists_convex_comb_isSparseVec_aux {s : ℕ} (hs : 1 ≤ s) {α : ℝ} (hα : 0 < α) :
    ∀ (M : ℕ) (v : Fin N → 𝕜),
      (∀ j : Fin N, ‖v j‖ ≤ α) →
      vecL1Norm v ≤ (s : ℝ) * α →
      (s + 1) * (coordSupp v).card + (s - (satSupp α v).card) ≤ M →
      ∃ (K : ℕ) (lam : Fin K → ℝ) (u : Fin K → (Fin N → 𝕜)),
        (∀ i : Fin K, 0 < lam i) ∧
        (∑ i : Fin K, lam i = 1) ∧
        (∀ i : Fin K, IsSparseVec s (u i)) ∧
        (∀ (i : Fin K) (j : Fin N), ‖u i j‖ ≤ α ∧ (v j = 0 → u i j = 0)) ∧
        (∑ i : Fin K, lam i • u i = v) ∧
        (∀ i : Fin K, vecL2Norm (u i) ^ 2 ≤ (s : ℝ) * α ^ 2) := by
  classical
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
      intro v hinf hl1 hmeas
      by_cases hcard : (coordSupp v).card ≤ s
      · exact polytope_base_case hα v hinf hl1 hcard
      have hlt : s < (coordSupp v).card := Nat.lt_of_not_ge hcard
      obtain ⟨T₁, hT₁_sub, hT₁_card, hsat_sub, _⟩ :=
        exists_max_card_subset_sat_subset hs hα v hinf hl1 hlt
      have hT₁_ne : T₁.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨jmin, hjmin_T₁, hm₁_min⟩ := T₁.exists_min_image (fun j ↦ ‖v j‖) hT₁_ne
      let m₁ : ℝ := ‖v jmin‖
      have hm₁_pos : 0 < m₁ := norm_pos_iff.mpr (mem_coordSupp_iff.mp (hT₁_sub hjmin_T₁))
      have hrest_ne : (coordSupp v \ T₁).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset hT₁_sub, hT₁_card]
        omega)
      obtain ⟨jmax, hjmax_rest, hM₂_max⟩ :=
        (coordSupp v \ T₁).exists_max_image (fun j ↦ ‖v j‖) hrest_ne
      let M₂ : ℝ := ‖v jmax‖
      have hjmax_supp : jmax ∈ coordSupp v := (Finset.mem_sdiff.mp hjmax_rest).1
      have hjmax_not_T₁ : jmax ∉ T₁ := (Finset.mem_sdiff.mp hjmax_rest).2
      have hM₂_pos : 0 < M₂ := norm_pos_iff.mpr (mem_coordSupp_iff.mp hjmax_supp)
      have hM₂_lt : M₂ < α := lt_of_le_of_ne (hinf jmax)
        (fun heq ↦ hjmax_not_T₁ (hsat_sub (mem_satSupp_iff.mpr heq)))
      let lam : ℝ := min (m₁ / α) ((α - M₂) / α)
      have hlam_pos : 0 < lam := lt_min (div_pos hm₁_pos hα) (div_pos (sub_pos.mpr hM₂_lt) hα)
      have hlam_lt_one : lam < 1 := by
        refine lt_of_le_of_lt (min_le_right _ _) ?_
        rw [div_lt_one hα]
        linarith
      have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam_lt_one
      have h1lam_ne : 1 - lam ≠ 0 := h1lam_pos.ne'
      have hlam_m₁ : lam * α ≤ m₁ := (le_div_iff₀ hα).mp (min_le_left _ _)
      have hM₂_lam : M₂ ≤ (1 - lam) * α := by
        have hle : lam ≤ (α - M₂) / α := min_le_right _ _
        have hle' : lam * α ≤ α - M₂ := (le_div_iff₀ hα).mp hle
        linarith
      let u₀ : Fin N → 𝕜 := fun j ↦ if j ∈ T₁ then (α / ‖v j‖) • v j else 0
      let v' : Fin N → 𝕜 := (1 - lam)⁻¹ • (v - lam • u₀)
      have hu₀_sp : IsSparseVec s u₀ := by
        rw [isSparseVec_iff, l0Norm_def]
        refine (Finset.card_le_card fun j hj ↦ ?_).trans hT₁_card.le
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, u₀, ne_eq,
          ite_eq_right_iff, not_forall] at hj
        exact hj.1
      have hu₀_norm_supp : ∀ j : Fin N, ‖u₀ j‖ ≤ α ∧ (v j = 0 → u₀ j = 0) := by
        intro j
        by_cases hj : j ∈ T₁
        · have hvj : 0 < ‖v j‖ := norm_pos_iff.mpr (mem_coordSupp_iff.mp (hT₁_sub hj))
          have hnu : ‖u₀ j‖ = α := by
            simp only [u₀, hj, ↓reduceIte, norm_smul, Real.norm_eq_abs,
              abs_of_pos (div_pos hα hvj)]
            exact div_mul_cancel₀ α hvj.ne'
          exact ⟨hnu.le, fun hv0 ↦ False.elim ((mem_coordSupp_iff.mp (hT₁_sub hj)) hv0)⟩
        · simp [u₀, hj, hα.le]
      have hu₀_l2 : vecL2Norm u₀ ^ 2 ≤ (s : ℝ) * α ^ 2 := by
        rw [sq_vecL2Norm]
        have hterm : ∀ j : Fin N, ‖u₀ j‖ ^ 2 = if j ∈ T₁ then α ^ 2 else 0 := by
          intro j
          by_cases hj : j ∈ T₁
          · have hvj : 0 < ‖v j‖ := norm_pos_iff.mpr (mem_coordSupp_iff.mp (hT₁_sub hj))
            have hnu : ‖u₀ j‖ = α := by
              simp only [u₀, hj, ↓reduceIte, norm_smul, Real.norm_eq_abs,
                abs_of_pos (div_pos hα hvj)]
              exact div_mul_cancel₀ α hvj.ne'
            simp [hj, hnu]
          · simp [u₀, hj]
        simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          hT₁_card]
        exact le_rfl
      have hv'_T₁ : ∀ j ∈ T₁, ‖v' j‖ = (‖v j‖ - lam * α) / (1 - lam) := by
        intro j hj
        have hvj_pos : 0 < ‖v j‖ := norm_pos_iff.mpr (mem_coordSupp_iff.mp (hT₁_sub hj))
        have hvj_ne : ‖v j‖ ≠ 0 := hvj_pos.ne'
        have hm₁_le : m₁ ≤ ‖v j‖ := hm₁_min j hj
        have hnum_nn : 0 ≤ ‖v j‖ - lam * α := by linarith
        have hcoef_nn : 0 ≤ (‖v j‖ - lam * α) / ((1 - lam) * ‖v j‖) :=
          div_nonneg hnum_nn (mul_pos h1lam_pos hvj_pos).le
        have hv'_eq : v' j = ((‖v j‖ - lam * α) / ((1 - lam) * ‖v j‖)) • v j := by
          simp only [v', u₀, hj, ↓reduceIte, Pi.smul_apply, Pi.sub_apply]
          rw [smul_smul, smul_sub, smul_smul]
          have h1 : ((1 - lam)⁻¹ : ℝ) • v j - ((1 - lam)⁻¹ * (lam * (α / ‖v j‖))) • v j =
              ((1 - lam)⁻¹ - (1 - lam)⁻¹ * (lam * (α / ‖v j‖))) • v j :=
            (sub_smul _ _ (v j)).symm
          rw [h1]
          congr 1
          field_simp [h1lam_ne, hvj_ne]
        rw [hv'_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef_nn]
        field_simp [h1lam_ne, hvj_ne]
      have hv'_not_T₁ : ∀ j ∉ T₁, v' j = (1 - lam)⁻¹ • v j := by
        intro j hj
        simp [v', u₀, hj]
      have hv'_norm_not_T₁ : ∀ j ∉ T₁, ‖v' j‖ = ‖v j‖ / (1 - lam) := by
        intro j hj
        rw [hv'_not_T₁ j hj, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1lam_pos),
          inv_mul_eq_div]
      have hv'_inf : ∀ j : Fin N, ‖v' j‖ ≤ α := by
        intro j
        by_cases hjT₁ : j ∈ T₁
        · rw [hv'_T₁ j hjT₁, div_le_iff₀ h1lam_pos]
          linarith [hinf j]
        · rw [hv'_norm_not_T₁ j hjT₁, div_le_iff₀ h1lam_pos]
          by_cases hjsupp : j ∈ coordSupp v
          · have hjmax_le := hM₂_max j (Finset.mem_sdiff.mpr ⟨hjsupp, hjT₁⟩)
            linarith
          · have hv0 : v j = 0 := not_not.mp (fun h ↦ hjsupp (mem_coordSupp_iff.mpr h))
            simp only [hv0, norm_zero]
            exact mul_nonneg hα.le h1lam_pos.le
      have hv'_supp : coordSupp v' ⊆ coordSupp v := by
        intro j hj
        rw [mem_coordSupp_iff] at hj ⊢
        intro hv0
        have hjT₁ : j ∉ T₁ := fun h ↦ (mem_coordSupp_iff.mp (hT₁_sub h)) hv0
        rw [hv'_not_T₁ j hjT₁, hv0, smul_zero] at hj
        exact hj rfl
      have hv'_l1 : vecL1Norm v' ≤ (s : ℝ) * α := by
        have hsum_supp : vecL1Norm v' = ∑ j ∈ coordSupp v, ‖v' j‖ := by
          rw [vecL1Norm_def]
          exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
            norm_eq_zero.mpr (not_not.mp fun hne ↦
              hj (hv'_supp (mem_coordSupp_iff.mpr hne)))).symm
        have hsum_v : vecL1Norm v = ∑ j ∈ coordSupp v, ‖v j‖ := by
          rw [vecL1Norm_def]
          exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
            norm_eq_zero.mpr (not_not.mp fun hne ↦
              hj (mem_coordSupp_iff.mpr hne))).symm
        have hsplit_v' : ∑ j ∈ coordSupp v, ‖v' j‖ =
            (∑ j ∈ T₁, ‖v' j‖) + ∑ j ∈ coordSupp v \ T₁, ‖v' j‖ := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hT₁_sub]
        have hsplit_v : ∑ j ∈ coordSupp v, ‖v j‖ =
            (∑ j ∈ T₁, ‖v j‖) + ∑ j ∈ coordSupp v \ T₁, ‖v j‖ := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hT₁_sub]
        have hsum_T₁ : ∑ j ∈ T₁, ‖v' j‖ =
            ((∑ j ∈ T₁, ‖v j‖) - (s : ℝ) * (lam * α)) / (1 - lam) := by
          rw [Finset.sum_congr rfl hv'_T₁, ← Finset.sum_div, Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul, hT₁_card]
        have hsum_rest : ∑ j ∈ coordSupp v \ T₁, ‖v' j‖ =
            (∑ j ∈ coordSupp v \ T₁, ‖v j‖) / (1 - lam) := by
          rw [Finset.sum_congr rfl fun j hj ↦
            hv'_norm_not_T₁ j (Finset.mem_sdiff.mp hj).2, ← Finset.sum_div]
        have hnum_eq : ∑ j ∈ T₁, ‖v j‖ - (s : ℝ) * (lam * α) +
            ∑ j ∈ coordSupp v \ T₁, ‖v j‖ = vecL1Norm v - (s : ℝ) * (lam * α) := by
          linarith
        rw [hsum_supp, hsplit_v', hsum_T₁, hsum_rest, ← add_div, hnum_eq, div_le_iff₀ h1lam_pos]
        linarith
      have hsat_v' : satSupp α v ⊆ satSupp α v' := by
        intro j hj
        have hjT₁ : j ∈ T₁ := hsat_sub hj
        rw [mem_satSupp_iff] at hj ⊢
        rw [hv'_T₁ j hjT₁, hj]
        field_simp [h1lam_ne]
      have hsat'_card : (satSupp α v').card ≤ s := satSupp_card_le hα v' hv'_l1
      have hmeas_lt :
          (s + 1) * (coordSupp v').card + (s - (satSupp α v').card) <
            (s + 1) * (coordSupp v).card + (s - (satSupp α v).card) := by
        rcases le_total (m₁ / α) ((α - M₂) / α) with hmin | hmin
        · have hlam_eq : lam = m₁ / α := min_eq_left hmin
          have hjmin_not_supp : jmin ∉ coordSupp v' := by
            rw [mem_coordSupp_iff, not_not, ← norm_eq_zero, hv'_T₁ jmin hjmin_T₁, hlam_eq]
            simp [m₁, hα.ne']
          have hsupp_lt : (coordSupp v').card < (coordSupp v).card :=
            Finset.card_lt_card ⟨hv'_supp, fun hsub ↦ hjmin_not_supp (hsub (hT₁_sub hjmin_T₁))⟩
          have h1 : (coordSupp v').card + 1 ≤ (coordSupp v).card := hsupp_lt
          have h2 : s - (satSupp α v').card < s + 1 := by omega
          nlinarith
        · have hlam_eq : lam = (α - M₂) / α := min_eq_right hmin
          have hjmax_sat : jmax ∈ satSupp α v' := by
            rw [mem_satSupp_iff, hv'_norm_not_T₁ jmax hjmax_not_T₁, hlam_eq]
            change M₂ / (1 - (α - M₂) / α) = α
            field_simp [hα.ne', hM₂_pos.ne']
            ring
          have hjmax_not_sat : jmax ∉ satSupp α v :=
            fun h ↦ hjmax_not_T₁ (hsat_sub h)
          have hsat_lt : (satSupp α v).card < (satSupp α v').card :=
            Finset.card_lt_card ⟨hsat_v', fun hsub ↦ hjmax_not_sat (hsub hjmax_sat)⟩
          have hsupp_le : (coordSupp v').card ≤ (coordSupp v).card :=
            Finset.card_le_card hv'_supp
          have hmul_le : (s + 1) * (coordSupp v').card ≤ (s + 1) * (coordSupp v).card :=
            Nat.mul_le_mul_left (s + 1) hsupp_le
          omega
      obtain ⟨K', lam', u', hlam'_pos, hlam'_sum, hu'_sp, hu'_prop, hu'_comb, hu'_l2⟩ :=
        ih ((s + 1) * (coordSupp v').card + (s - (satSupp α v').card))
          (lt_of_lt_of_le hmeas_lt hmeas) v' hv'_inf hv'_l1 le_rfl
      refine ⟨K' + 1, Fin.cases lam (fun i' ↦ (1 - lam) * lam' i'), Fin.cases u₀ u',
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases hlam_pos (fun i' ↦ mul_pos h1lam_pos (hlam'_pos i')) i
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, ← Finset.mul_sum, hlam'_sum, mul_one,
          add_sub_cancel]
      · intro i
        exact Fin.cases hu₀_sp hu'_sp i
      · intro i j
        refine Fin.cases (hu₀_norm_supp j) (fun i' ↦ ⟨(hu'_prop i' j).1, fun hv0 ↦ ?_⟩) i
        have hv'0 : v' j = 0 := by
          by_contra hne
          exact (mem_coordSupp_iff.mp (hv'_supp (mem_coordSupp_iff.mpr hne))) hv0
        exact (hu'_prop i' j).2 hv'0
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ]
        have hsum_tail :
            ∑ i' : Fin K', ((1 - lam) * lam' i') • u' i' = (1 - lam) • v' := by
          have hterm : ∀ i' : Fin K',
              ((1 - lam) * lam' i') • u' i' = (1 - lam) • (lam' i' • u' i') :=
            fun i' ↦ mul_smul (1 - lam) (lam' i') (u' i')
          simp_rw [hterm, ← Finset.smul_sum, hu'_comb]
        rw [hsum_tail]
        change lam • u₀ + (1 - lam) • ((1 - lam)⁻¹ • (v - lam • u₀)) = v
        rw [smul_inv_smul₀ h1lam_ne, add_sub_cancel]
      · intro i
        exact Fin.cases hu₀_l2 hu'_l2 i

/-- Cai–Zhang polytope decomposition lemma: any vector `v : Fin N → 𝕜` with `‖v‖_∞ ≤ α` and
`‖v‖₁ ≤ s * α` (`1 ≤ s`, `0 < α`) is a strict convex combination of `s`-sparse vectors `u i`
supported inside `supp(v)` with `‖u i‖_∞ ≤ α` and `‖u i‖₂² ≤ s * α²`. -/
theorem exists_convex_comb_isSparseVec_of_norm_le {s : ℕ} (hs : 1 ≤ s) {α : ℝ} (hα : 0 < α)
    (v : Fin N → 𝕜) (hinf : ∀ j : Fin N, ‖v j‖ ≤ α) (hl1 : vecL1Norm v ≤ (s : ℝ) * α) :
    ∃ (K : ℕ) (lam : Fin K → ℝ) (u : Fin K → (Fin N → 𝕜)),
      (∀ i : Fin K, 0 < lam i) ∧
      (∑ i : Fin K, lam i = 1) ∧
      (∀ i : Fin K, IsSparseVec s (u i)) ∧
      (∀ (i : Fin K) (j : Fin N), ‖u i j‖ ≤ α ∧ (v j = 0 → u i j = 0)) ∧
      (∑ i : Fin K, lam i • u i = v) ∧
      (∀ i : Fin K, vecL2Norm (u i) ^ 2 ≤ (s : ℝ) * α ^ 2) :=
  exists_convex_comb_isSparseVec_aux hs hα
    ((s + 1) * (coordSupp v).card + (s - (satSupp α v).card)) v hinf hl1 le_rfl

end CaiZhangPolytope

section RecoveryBounds

/-- Explicit `ℓ₁`-error constant `C(δ) = 4 (δ + √((1 - 3δ/2) δ / 2)) / (1 - 3δ/2) + 2`
for noisy and compressible sparse recovery under the restricted isometry property. -/
noncomputable def ripRecoveryConstC (δ : ℝ) : ℝ :=
  4 * (δ + Real.sqrt ((1 - (3 / 2 : ℝ) * δ) * δ / 2)) / (1 - (3 / 2 : ℝ) * δ) + 2

/-- Definitional equation for `ripRecoveryConstC`. -/
lemma ripRecoveryConstC_def (δ : ℝ) :
    ripRecoveryConstC δ =
      4 * (δ + Real.sqrt ((1 - (3 / 2 : ℝ) * δ) * δ / 2)) / (1 - (3 / 2 : ℝ) * δ) + 2 := rfl

/-- Explicit `ℓ₂`-noise constant `D(δ) = 4 √(1 + δ) / (1 - 3δ/2)`
for noisy and compressible sparse recovery under the restricted isometry property. -/
noncomputable def ripRecoveryConstD (δ : ℝ) : ℝ :=
  4 * Real.sqrt (1 + δ) / (1 - (3 / 2 : ℝ) * δ)

/-- Definitional equation for `ripRecoveryConstD`. -/
lemma ripRecoveryConstD_def (δ : ℝ) :
    ripRecoveryConstD δ = 4 * Real.sqrt (1 + δ) / (1 - (3 / 2 : ℝ) * δ) := rfl

/-- Positivity of `ripRecoveryConstC δ` for `0 ≤ δ < 2 / 3`. -/
lemma ripRecoveryConstC_pos {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 2 / 3) :
    0 < ripRecoveryConstC δ := by
  rw [ripRecoveryConstC_def]
  have ha : 0 < 1 - (3 / 2 : ℝ) * δ := by linarith
  have hnum : 0 ≤ δ + Real.sqrt ((1 - (3 / 2 : ℝ) * δ) * δ / 2) :=
    add_nonneg hδ0 (Real.sqrt_nonneg _)
  have hdiv : 0 ≤ 4 * (δ + Real.sqrt ((1 - (3 / 2 : ℝ) * δ) * δ / 2)) /
      (1 - (3 / 2 : ℝ) * δ) :=
    div_nonneg (mul_nonneg (by norm_num) hnum) ha.le
  linarith

/-- Positivity of `ripRecoveryConstD δ` for `0 ≤ δ < 2 / 3`. -/
lemma ripRecoveryConstD_pos {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 2 / 3) :
    0 < ripRecoveryConstD δ := by
  rw [ripRecoveryConstD_def]
  have ha : 0 < 1 - (3 / 2 : ℝ) * δ := by linarith
  have hsq : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.mpr (by linarith)
  exact div_pos (mul_pos (by norm_num) hsq) ha

private noncomputable def vecRealInner {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (w₁ w₂ : Fin m → 𝕜) : ℝ :=
  RCLike.re (@inner 𝕜 (EuclideanSpace 𝕜 (Fin m)) _
    (WithLp.toLp 2 w₁) (WithLp.toLp 2 w₂))

private lemma vecRealInner_self {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (w : Fin m → 𝕜) :
    vecRealInner w w = vecL2Norm w ^ 2 := by
  rw [vecRealInner, vecL2Norm_eq_norm_euclideanSpace, inner_self_eq_norm_sq_to_K (𝕜 := 𝕜),
    ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma vecRealInner_add_right {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (w₁ w₂ w₃ : Fin m → 𝕜) :
    vecRealInner w₁ (w₂ + w₃) = vecRealInner w₁ w₂ + vecRealInner w₁ w₃ := by
  simp only [vecRealInner, WithLp.toLp_add, inner_add_right, map_add]

private lemma vecRealInner_real_smul_right {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (w₁ : Fin m → 𝕜) (r : ℝ) (w₂ : Fin m → 𝕜) :
    vecRealInner w₁ (r • w₂) = r * vecRealInner w₁ w₂ := by
  have hsmul : (r • w₂ : Fin m → 𝕜) = (r : 𝕜) • w₂ := by
    ext k
    simp [Algebra.smul_def]
  simp only [vecRealInner, hsmul, WithLp.toLp_smul, inner_smul_right, RCLike.mul_re,
    RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]

private lemma vecRealInner_sum_right {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {ι : Type*}
    (w₁ : Fin m → 𝕜) (s : Finset ι) (f : ι → (Fin m → 𝕜)) :
    vecRealInner w₁ (∑ i ∈ s, f i) = ∑ i ∈ s, vecRealInner w₁ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [vecRealInner]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, vecRealInner_add_right, ih]

private lemma vecRealInner_polarization {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (u w : Fin m → 𝕜) :
    4 * vecRealInner u w = vecL2Norm (u + w) ^ 2 - vecL2Norm (u - w) ^ 2 := by
  rw [← vecRealInner_self (u + w), ← vecRealInner_self (u - w)]
  have h1 : vecRealInner (u + w) (u + w) =
      vecRealInner u u + 2 * vecRealInner u w + vecRealInner w w := by
    simp only [vecRealInner, WithLp.toLp_add, inner_add_left, inner_add_right, map_add]
    have hsym : RCLike.re (@inner 𝕜 (EuclideanSpace 𝕜 (Fin m)) _
        (WithLp.toLp 2 w) (WithLp.toLp 2 u)) =
        RCLike.re (@inner 𝕜 (EuclideanSpace 𝕜 (Fin m)) _
          (WithLp.toLp 2 u) (WithLp.toLp 2 w)) := by
      rw [← inner_conj_symm (WithLp.toLp 2 u) (WithLp.toLp 2 w), RCLike.conj_re]
    linarith
  have h2 : vecRealInner (u - w) (u - w) =
      vecRealInner u u - 2 * vecRealInner u w + vecRealInner w w := by
    simp only [vecRealInner, WithLp.toLp_sub, inner_sub_left, inner_sub_right, map_sub]
    have hsym : RCLike.re (@inner 𝕜 (EuclideanSpace 𝕜 (Fin m)) _
        (WithLp.toLp 2 w) (WithLp.toLp 2 u)) =
        RCLike.re (@inner 𝕜 (EuclideanSpace 𝕜 (Fin m)) _
          (WithLp.toLp 2 u) (WithLp.toLp 2 w)) := by
      rw [← inner_conj_symm (WithLp.toLp 2 u) (WithLp.toLp 2 w), RCLike.conj_re]
    linarith
  linarith

private lemma abs_vecRealInner_le {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (w₁ w₂ : Fin m → 𝕜) :
    |vecRealInner w₁ w₂| ≤ vecL2Norm w₁ * vecL2Norm w₂ := by
  rw [vecRealInner, vecL2Norm_eq_norm_euclideanSpace, vecL2Norm_eq_norm_euclideanSpace]
  exact (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

private lemma quad_le_root_bound {a b c x : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : a * x ^ 2 ≤ b * x + c) :
    x ≤ (b + Real.sqrt (a * c)) / a := by
  by_contra hgt
  push Not at hgt
  have hax : b + Real.sqrt (a * c) < a * x := by
    linarith [(div_lt_iff₀ ha).mp hgt]
  have h1 : Real.sqrt (a * c) < a * x - b := by linarith
  have h2 : Real.sqrt (a * c) < a * x := by linarith
  have hmul : Real.sqrt (a * c) * Real.sqrt (a * c) < (a * x) * (a * x - b) := by
    calc Real.sqrt (a * c) * Real.sqrt (a * c)
        ≤ Real.sqrt (a * c) * (a * x - b) :=
          mul_le_mul_of_nonneg_left h1.le (Real.sqrt_nonneg _)
      _ < (a * x) * (a * x - b) :=
          mul_lt_mul_of_pos_right h2 (sub_pos.mpr (by linarith [Real.sqrt_nonneg (a * c)]))
  rw [Real.mul_self_sqrt (mul_nonneg ha.le hc)] at hmul
  have hfactor : (a * x) * (a * x - b) = a * (a * x ^ 2 - b * x) := by ring
  rw [hfactor] at hmul
  have hlt : c < a * x ^ 2 - b * x := lt_of_mul_lt_mul_left hmul ha.le
  linarith

private lemma rip_cone_bound {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} (S : Finset (Fin N))
    {x z : Fin N → 𝕜} (hl1 : vecL1Norm z ≤ vecL1Norm x) :
    vecL1Norm (restrictVec Sᶜ (z - x)) ≤
      vecL1Norm (restrictVec S (z - x)) + 2 * vecL1Norm (restrictVec Sᶜ x) := by
  have h1 : vecL1Norm (restrictVec S x) - vecL1Norm (restrictVec S (z - x)) ≤
      vecL1Norm (restrictVec S z) := by
    have heq : restrictVec S x = restrictVec S z + restrictVec S (-(z - x)) := by
      rw [restrictVec_neg, ← sub_eq_add_neg, ← restrictVec_sub, sub_sub_cancel]
    have htri := vecL1Norm_add_le (restrictVec S z) (restrictVec S (-(z - x)))
    rw [← heq, restrictVec_neg, vecL1Norm_neg] at htri
    linarith
  have h2 : vecL1Norm (restrictVec Sᶜ (z - x)) - vecL1Norm (restrictVec Sᶜ x) ≤
      vecL1Norm (restrictVec Sᶜ z) := by
    have heq : restrictVec Sᶜ (z - x) = restrictVec Sᶜ z + restrictVec Sᶜ (-x) := by
      rw [restrictVec_neg, ← sub_eq_add_neg, ← restrictVec_sub]
    have htri := vecL1Norm_add_le (restrictVec Sᶜ z) (restrictVec Sᶜ (-x))
    rw [← heq, restrictVec_neg, vecL1Norm_neg] at htri
    linarith
  linarith [vecL1Norm_restrictVec_add_compl S x, vecL1Norm_restrictVec_add_compl S z]

private lemma exists_top_support_eq_card {𝕜 : Type*} [RCLike 𝕜] {N s : ℕ}
    (hsN : s ≤ N) (h : Fin N → 𝕜) :
    ∃ S₀ : Finset (Fin N),
      S₀.card = s ∧
      (∀ T : Finset (Fin N), T.card ≤ s →
        vecL1Norm (restrictVec T h) ≤ vecL1Norm (restrictVec S₀ h)) ∧
      (∀ j ∉ S₀, (s : ℝ) * ‖h j‖ ≤ vecL1Norm (restrictVec S₀ h)) := by
  classical
  have huniv : s ≤ (Finset.univ : Finset (Fin N)).card := by simpa using hsN
  obtain ⟨Tinit, _, hTinit_card⟩ := Finset.exists_subset_card_eq huniv
  let ℱ := (Finset.univ : Finset (Fin N)).powersetCard s
  have hℱ_ne : ℱ.Nonempty :=
    ⟨Tinit, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTinit_card⟩⟩
  obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := ℱ.exists_max_image (fun T ↦ ∑ j ∈ T, ‖h j‖) hℱ_ne
  obtain ⟨_, hS₀_card⟩ := Finset.mem_powersetCard.mp hS₀_mem
  have hsum_eq : ∀ T : Finset (Fin N), vecL1Norm (restrictVec T h) = ∑ j ∈ T, ‖h j‖ := by
    intro T
    rw [vecL1Norm_def]
    have hite : ∀ j : Fin N, ‖restrictVec T h j‖ = if j ∈ T then ‖h j‖ else 0 := by
      intro j
      by_cases hj : j ∈ T <;> simp [hj]
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
  refine ⟨S₀, hS₀_card, fun T hT ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨T', hTT', hT'_card⟩ := Finset.exists_superset_card_eq hT huniv
    rw [hsum_eq T, hsum_eq S₀]
    calc ∑ k ∈ T, ‖h k‖
        ≤ ∑ k ∈ T', ‖h k‖ := Finset.sum_le_sum_of_subset_of_nonneg hTT' (fun _ _ _ ↦ norm_nonneg _)
      _ ≤ ∑ k ∈ S₀, ‖h k‖ :=
          hS₀_max T' (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT'_card⟩)
  · rw [hsum_eq S₀]
    have hle_each : ∀ i ∈ S₀, ‖h j‖ ≤ ‖h i‖ := by
      intro i hi
      let T' : Finset (Fin N) := insert j (S₀.erase i)
      have hj_not_er : j ∉ S₀.erase i := fun hm ↦ hj (Finset.mem_of_mem_erase hm)
      have hT'_card : T'.card = s := by
        rw [Finset.card_insert_of_notMem hj_not_er, Finset.card_erase_of_mem hi, hS₀_card]
        have hs1 : 1 ≤ s := by
          have hpos : 0 < S₀.card := Finset.card_pos.mpr ⟨i, hi⟩
          omega
        omega
      have hmax := hS₀_max T' (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT'_card⟩)
      have h1 : ∑ k ∈ T', ‖h k‖ = ‖h j‖ + ∑ k ∈ S₀.erase i, ‖h k‖ :=
        Finset.sum_insert hj_not_er
      have h2 : ∑ k ∈ S₀, ‖h k‖ = ‖h i‖ + ∑ k ∈ S₀.erase i, ‖h k‖ :=
        (Finset.add_sum_erase S₀ (fun k ↦ ‖h k‖) hi).symm
      linarith
    calc (s : ℝ) * ‖h j‖
        = ∑ _i ∈ S₀, ‖h j‖ := by rw [Finset.sum_const, nsmul_eq_mul, hS₀_card]
      _ ≤ ∑ i ∈ S₀, ‖h i‖ := Finset.sum_le_sum hle_each

private lemma rip_recovery_small_dim {𝕜 : Type*} [RCLike 𝕜] {m N s : ℕ}
    (hNs : N ≤ s) {A : Matrix (Fin m) (Fin N) 𝕜} {δ : ℝ}
    (hA : IsRestrictedIsometryConstant A (2 * s) δ) (hδ0 : 0 ≤ δ) (hδ : δ < 2 / 3)
    {x xHash : Fin N → 𝕜} {η : ℝ} (hAh : vecL2Norm (A *ᵥ (xHash - x)) ≤ 2 * η) :
    vecL1Norm (x - xHash) ≤
        ripRecoveryConstC δ * bestSparseApproxErr x s 1 +
          ripRecoveryConstD δ * Real.sqrt s * η ∧
      vecL2Norm (x - xHash) ≤
        (ripRecoveryConstC δ / Real.sqrt s) * bestSparseApproxErr x s 1 +
          ripRecoveryConstD δ * η := by
  classical
  let h : Fin N → 𝕜 := xHash - x
  have hh_sp : IsSparseVec (2 * s) h := by
    rw [isSparseVec_iff, l0Norm_def]
    exact (Finset.card_le_univ _).trans (by simp; omega)
  have h1δ : 0 < 1 - δ := by linarith
  have hη : 0 ≤ η := by linarith [vecL2Norm_nonneg (A *ᵥ h)]
  have hlow : (1 - δ) * vecL2Norm h ^ 2 ≤ (2 * η) ^ 2 := by
    calc (1 - δ) * vecL2Norm h ^ 2
        ≤ vecL2Norm (A *ᵥ h) ^ 2 := hA.lower_bound hh_sp
      _ ≤ (2 * η) ^ 2 := pow_le_pow_left₀ (vecL2Norm_nonneg _) hAh 2
  have hl2_h : vecL2Norm h ≤ ripRecoveryConstD δ * η := by
    rw [ripRecoveryConstD_def]
    have ha : 0 < 1 - (3 / 2 : ℝ) * δ := by linarith
    have hprod_pos : 0 < (1 - δ) * (1 + δ) := mul_pos h1δ (by linarith)
    have hcoef_sq : (2 * (1 - (3 / 2 : ℝ) * δ)) ^ 2 ≤
        (4 * Real.sqrt (1 - δ) * Real.sqrt (1 + δ)) ^ 2 := by
      have h1 : (4 * Real.sqrt (1 - δ) * Real.sqrt (1 + δ)) ^ 2 =
          16 * ((1 - δ) * (1 + δ)) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt h1δ.le, Real.sq_sqrt (by linarith)]
        ring
      rw [h1]
      nlinarith
    have hcoef : 2 * (1 - (3 / 2 : ℝ) * δ) ≤ 4 * Real.sqrt (1 - δ) * Real.sqrt (1 + δ) :=
      (sq_le_sq₀ (by positivity) (by positivity)).mp hcoef_sq
    have hl2_sq : vecL2Norm h ^ 2 ≤ (2 * η / Real.sqrt (1 - δ)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt h1δ.le, le_div_iff₀ h1δ, mul_comm]
      exact hlow
    have hl2_div : vecL2Norm h ≤ 2 * η / Real.sqrt (1 - δ) :=
      (sq_le_sq₀ (vecL2Norm_nonneg _) (by positivity)).mp hl2_sq
    have hdiv_le : 2 / Real.sqrt (1 - δ) ≤ 4 * Real.sqrt (1 + δ) / (1 - (3 / 2 : ℝ) * δ) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr h1δ) ha]
      linarith
    calc vecL2Norm h
        ≤ (2 / Real.sqrt (1 - δ)) * η := by simpa [div_mul_eq_mul_div] using hl2_div
      _ ≤ (4 * Real.sqrt (1 + δ) / (1 - (3 / 2 : ℝ) * δ)) * η :=
          mul_le_mul_of_nonneg_right hdiv_le hη
  have hl2_sub : vecL2Norm (x - xHash) ≤ ripRecoveryConstD δ * η := by
    have hneg : x - xHash = -h := (neg_sub xHash x).symm
    rwa [hneg, vecL2Norm_neg]
  have hl1_sub : vecL1Norm (x - xHash) ≤ ripRecoveryConstD δ * Real.sqrt s * η := by
    have hcs := vecL1Norm_restrictVec_le_sqrt_card_mul_vecL2Norm Finset.univ (x - xHash)
    have huniv : restrictVec (Finset.univ : Finset (Fin N)) (x - xHash) = x - xHash := by
      ext j
      simp
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hcs
    have hsqrt_le : Real.sqrt N ≤ Real.sqrt s := Real.sqrt_le_sqrt (Nat.cast_le.mpr hNs)
    calc vecL1Norm (x - xHash)
        ≤ Real.sqrt N * vecL2Norm (x - xHash) := hcs
      _ ≤ Real.sqrt s * (ripRecoveryConstD δ * η) :=
          mul_le_mul hsqrt_le hl2_sub (vecL2Norm_nonneg _) (Real.sqrt_nonneg _)
      _ = ripRecoveryConstD δ * Real.sqrt s * η := by ring
  have hC_pos := ripRecoveryConstC_pos hδ0 hδ
  have hσ_nn := bestSparseApproxErr_nonneg x s 1
  refine ⟨?_, ?_⟩
  · linarith [mul_nonneg hC_pos.le hσ_nn]
  · linarith [mul_nonneg (div_nonneg hC_pos.le (Real.sqrt_nonneg s)) hσ_nn]

private theorem rip_recovery_of_l1_le {𝕜 : Type*} [RCLike 𝕜] {m N s : ℕ} (hs : 1 ≤ s)
    (A : Matrix (Fin m) (Fin N) 𝕜) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 2 / 3)
    (hA : IsRestrictedIsometryConstant A (2 * s) δ)
    (x xHash : Fin N → 𝕜) (y : Fin m → 𝕜) (η : ℝ)
    (hx : vecL2Norm (A *ᵥ x - y) ≤ η) (hz : vecL2Norm (A *ᵥ xHash - y) ≤ η)
    (hl1 : vecL1Norm xHash ≤ vecL1Norm x) :
    vecL1Norm (x - xHash) ≤
        ripRecoveryConstC δ * bestSparseApproxErr x s 1 +
          ripRecoveryConstD δ * Real.sqrt s * η ∧
      vecL2Norm (x - xHash) ≤
        (ripRecoveryConstC δ / Real.sqrt s) * bestSparseApproxErr x s 1 +
          ripRecoveryConstD δ * η := by
  classical
  let h : Fin N → 𝕜 := xHash - x
  have hAh : vecL2Norm (A *ᵥ h) ≤ 2 * η := by
    have hdiff : A *ᵥ h = (A *ᵥ xHash - y) - (A *ᵥ x - y) := by
      simp only [h, Matrix.mulVec_sub]
      abel
    rw [hdiff]
    linarith [vecL2Norm_sub_le (A *ᵥ xHash - y) (A *ᵥ x - y)]
  by_cases hNs : N ≤ s
  · exact rip_recovery_small_dim hNs hA hδ0 hδ hAh
  have hsN : s ≤ N := Nat.le_of_lt (Nat.lt_of_not_ge hNs)
  obtain ⟨S₀, hS₀_card, hS₀_max, hS₀_pt⟩ := exists_top_support_eq_card hsN h
  obtain ⟨S, hS_card, hS_err⟩ := exists_finset_card_le_vecL1Norm_compl_eq x s
  let σ : ℝ := bestSparseApproxErr x s 1
  have hσ_nn : 0 ≤ σ := bestSparseApproxErr_nonneg x s 1
  have hη_nn : 0 ≤ η := le_trans (vecL2Norm_nonneg _) hx
  have hC_pos := ripRecoveryConstC_pos hδ0 hδ
  have hD_pos := ripRecoveryConstD_pos hδ0 hδ
  let h₀ : Fin N → 𝕜 := restrictVec S₀ h
  let hc : Fin N → 𝕜 := restrictVec S₀ᶜ h
  have hh_split : h = h₀ + hc := (restrictVec_add_compl S₀ h).symm
  have hcone_S : vecL1Norm (restrictVec Sᶜ h) ≤
      vecL1Norm (restrictVec S h) + 2 * σ := by
    simpa only [σ, ← hS_err] using rip_cone_bound S hl1
  have hcone : vecL1Norm hc ≤ vecL1Norm h₀ + 2 * σ := by
    have hle_S : vecL1Norm (restrictVec S h) ≤ vecL1Norm h₀ := hS₀_max S hS_card
    have hsum_h : vecL1Norm h₀ + vecL1Norm hc =
        vecL1Norm (restrictVec S h) + vecL1Norm (restrictVec Sᶜ h) := by
      rw [vecL1Norm_restrictVec_add_compl S₀ h, vecL1Norm_restrictVec_add_compl S h]
    linarith
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hsqrt_s_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  by_cases hzero : vecL1Norm h₀ + 2 * σ = 0
  · have hh₀_zero : vecL1Norm h₀ = 0 := by
      linarith [vecL1Norm_nonneg h₀, hσ_nn]
    have hhc_zero : vecL1Norm hc = 0 :=
      le_antisymm (by linarith) (vecL1Norm_nonneg hc)
    have hh_zero : h = 0 := by
      rw [hh_split, vecL1Norm_eq_zero_iff.mp hh₀_zero, vecL1Norm_eq_zero_iff.mp hhc_zero,
        add_zero]
    have hsub_zero : x - xHash = 0 := by
      rw [← neg_sub xHash x]
      change -h = 0
      rw [hh_zero, neg_zero]
    rw [hsub_zero, vecL1Norm_zero, vecL2Norm_zero]
    refine ⟨by positivity, by positivity⟩
  have hnum_pos : 0 < vecL1Norm h₀ + 2 * σ :=
    lt_of_le_of_ne (add_nonneg (vecL1Norm_nonneg h₀) (by positivity)) (Ne.symm hzero)
  let α : ℝ := (vecL1Norm h₀ + 2 * σ) / s
  have hα_pos : 0 < α := div_pos hnum_pos hs_pos
  have hhc_inf : ∀ j : Fin N, ‖hc j‖ ≤ α := by
    intro j
    by_cases hj : j ∈ S₀
    · simp [hc, hj, hα_pos.le]
    · have hjc : j ∈ S₀ᶜ := Finset.mem_compl.mpr hj
      simp only [hc, restrictVec_apply, hjc, ↓reduceIte]
      rw [le_div_iff₀ hs_pos, mul_comm]
      linarith [hS₀_pt j hj]
  have hhc_l1 : vecL1Norm hc ≤ (s : ℝ) * α := by
    have hmul : (s : ℝ) * α = vecL1Norm h₀ + 2 * σ := mul_div_cancel₀ _ hs_pos.ne'
    linarith
  obtain ⟨K, lam, u, hlam_pos, hlam_sum, hu_sp, hu_prop, hu_comb, hu_l2⟩ :=
    exists_convex_comb_isSparseVec_of_norm_le hs hα_pos hc hhc_inf hhc_l1
  have hh₀_supp : ∀ j ∉ S₀, h₀ j = 0 := fun j hj ↦ by simp [h₀, hj]
  have hh₀_sp : IsSparseVec s h₀ := (isSparseVec_restrictVec S₀ h).mono hS₀_card.le
  have hu_disj : ∀ (i : Fin K) (j : Fin N), j ∈ S₀ → u i j = 0 := by
    intro i j hj
    refine (hu_prop i j).2 ?_
    have hjc : j ∉ S₀ᶜ := Finset.notMem_compl.mpr hj
    simp [hc, hjc]
  let x₀ : ℝ := vecL2Norm h₀
  let τ : ℝ := 2 * σ / Real.sqrt s
  have hx₀_nn : 0 ≤ x₀ := vecL2Norm_nonneg h₀
  have hτ_nn : 0 ≤ τ := div_nonneg (by positivity) hsqrt_s_pos.le
  have hl1_h₀ : vecL1Norm h₀ ≤ Real.sqrt s * x₀ := by
    have hcs := vecL1Norm_restrictVec_le_sqrt_card_mul_vecL2Norm S₀ h
    simpa only [h₀, hS₀_card, x₀] using hcs
  have hu_l2_bound : ∀ i : Fin K, vecL2Norm (u i) ^ 2 ≤ (x₀ + τ) ^ 2 := by
    intro i
    have hle1 : vecL1Norm h₀ + 2 * σ ≤ Real.sqrt s * (x₀ + τ) := by
      have hmul : Real.sqrt s * (x₀ + τ) = Real.sqrt s * x₀ + 2 * σ := by
        dsimp only [τ]
        field_simp [hsqrt_s_pos.ne']
      linarith
    have hsq1 : (vecL1Norm h₀ + 2 * σ) ^ 2 ≤ (s : ℝ) * (x₀ + τ) ^ 2 := by
      calc (vecL1Norm h₀ + 2 * σ) ^ 2
          ≤ (Real.sqrt s * (x₀ + τ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hle1 2
        _ = (s : ℝ) * (x₀ + τ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hs_pos.le]
    have hsq2 : (s : ℝ) * α ^ 2 = (vecL1Norm h₀ + 2 * σ) ^ 2 / s := by
      dsimp only [α]
      field_simp [hs_pos.ne']
    have hu_sq : vecL2Norm (u i) ^ 2 ≤ (vecL1Norm h₀ + 2 * σ) ^ 2 / s :=
      (hu_l2 i).trans_eq hsq2
    exact hu_sq.trans ((div_le_iff₀ hs_pos).mpr (by linarith))
  have hpair_ip : ∀ i : Fin K,
      (1 - δ) * x₀ ^ 2 - (δ / 2) * (x₀ + τ) ^ 2 ≤
        vecRealInner (A *ᵥ h₀) (A *ᵥ (h₀ + u i)) := by
    intro i
    have hplus_sp : IsSparseVec (2 * s) ((2 : ℝ) • h₀ + u i) := by
      have h2h₀ : IsSparseVec s ((2 : ℝ) • h₀) := by
        rw [two_smul ℝ h₀, ← two_smul 𝕜 h₀]
        exact hh₀_sp.smul (2 : 𝕜)
      have hadd := h2h₀.add (hu_sp i)
      simpa [two_mul] using hadd
    have hminus_sp : IsSparseVec (2 * s) (-u i) :=
      (hu_sp i).neg neg_zero |>.mono (by omega)
    have hplus_eq : A *ᵥ h₀ + A *ᵥ (h₀ + u i) = A *ᵥ ((2 : ℝ) • h₀ + u i) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_add, mulVec_real_smul, two_smul]
      abel
    have hminus_eq : A *ᵥ h₀ - A *ᵥ (h₀ + u i) = A *ᵥ (-u i) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_neg]
      abel
    have hplus_l2 : vecL2Norm ((2 : ℝ) • h₀ + u i) ^ 2 =
        4 * x₀ ^ 2 + vecL2Norm (u i) ^ 2 := by
      have h1 : (2 : ℝ) • h₀ + u i = (2 : ℝ) • h₀ + (1 : ℝ) • u i := by simp
      rw [h1, vecL2Norm_sq_comb_of_disjoint_support S₀ hh₀_supp (hu_disj i) 2 1]
      ring
    have hminus_l2 : vecL2Norm (-u i) ^ 2 = vecL2Norm (u i) ^ 2 := by
      rw [vecL2Norm_neg]
    have hpol := vecRealInner_polarization (A *ᵥ h₀) (A *ᵥ (h₀ + u i))
    rw [hplus_eq, hminus_eq] at hpol
    have hlow := hA.lower_bound hplus_sp
    have hupp := hA.upper_bound hminus_sp
    rw [hplus_l2] at hlow
    rw [hminus_l2] at hupp
    have hul2 := hu_l2_bound i
    nlinarith
  have hsum_ip :
      (1 - δ) * x₀ ^ 2 - (δ / 2) * (x₀ + τ) ^ 2 ≤ vecRealInner (A *ᵥ h₀) (A *ᵥ h) := by
    have hcomb_h : ∑ i : Fin K, lam i • (h₀ + u i) = h := by
      simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hlam_sum, one_smul, hu_comb,
        ← hh_split]
    have hmul_h : A *ᵥ h = ∑ i : Fin K, lam i • (A *ᵥ (h₀ + u i)) := by
      have hsum_fn : ∀ S_i : Finset (Fin K),
          A *ᵥ (∑ i ∈ S_i, lam i • (h₀ + u i)) = ∑ i ∈ S_i, lam i • (A *ᵥ (h₀ + u i)) := by
        intro S_i
        induction S_i using Finset.induction_on with
        | empty => simp [Matrix.mulVec_zero]
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, mulVec_real_smul, ih]
      rw [← hcomb_h, hsum_fn Finset.univ]
    rw [hmul_h, vecRealInner_sum_right]
    have hterm : ∀ i : Fin K,
        lam i * ((1 - δ) * x₀ ^ 2 - (δ / 2) * (x₀ + τ) ^ 2) ≤
          vecRealInner (A *ᵥ h₀) (lam i • (A *ᵥ (h₀ + u i))) := by
      intro i
      rw [vecRealInner_real_smul_right]
      exact mul_le_mul_of_nonneg_left (hpair_ip i) (hlam_pos i).le
    calc (1 - δ) * x₀ ^ 2 - (δ / 2) * (x₀ + τ) ^ 2
        = (∑ i : Fin K, lam i) * ((1 - δ) * x₀ ^ 2 - (δ / 2) * (x₀ + τ) ^ 2) := by
          rw [hlam_sum, one_mul]
      _ = ∑ i : Fin K, lam i * ((1 - δ) * x₀ ^ 2 - (δ / 2) * (x₀ + τ) ^ 2) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin K, vecRealInner (A *ᵥ h₀) (lam i • (A *ᵥ (h₀ + u i))) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
  have hupp_ip : vecRealInner (A *ᵥ h₀) (A *ᵥ h) ≤ 2 * Real.sqrt (1 + δ) * η * x₀ := by
    calc vecRealInner (A *ᵥ h₀) (A *ᵥ h)
        ≤ |vecRealInner (A *ᵥ h₀) (A *ᵥ h)| := le_abs_self _
      _ ≤ vecL2Norm (A *ᵥ h₀) * vecL2Norm (A *ᵥ h) := abs_vecRealInner_le _ _
      _ ≤ (Real.sqrt (1 + δ) * x₀) * (2 * η) :=
          mul_le_mul (hA.vecL2Norm_mulVec_le (hh₀_sp.mono (by omega))) hAh
            (vecL2Norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hx₀_nn)
      _ = 2 * Real.sqrt (1 + δ) * η * x₀ := by ring
  let a : ℝ := 1 - (3 / 2 : ℝ) * δ
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  let b : ℝ := δ * τ + 2 * Real.sqrt (1 + δ) * η
  let c : ℝ := (δ / 2) * τ ^ 2
  have hb_nn : 0 ≤ b := add_nonneg (mul_nonneg hδ0 hτ_nn)
    (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hη_nn)
  have hc_nn : 0 ≤ c := mul_nonneg (div_nonneg hδ0 zero_le_two) (sq_nonneg τ)
  have hquad : a * x₀ ^ 2 ≤ b * x₀ + c := by
    dsimp only [a, b, c]
    linarith
  have hx₀_bound : x₀ ≤ (b + Real.sqrt (a * c)) / a :=
    quad_le_root_bound ha_pos hb_nn hc_nn hquad
  have hsqrt_ac : Real.sqrt (a * c) = Real.sqrt (a * δ / 2) * τ := by
    have hac : a * c = (a * δ / 2) * τ ^ 2 := by dsimp only [c]; ring
    rw [hac, Real.sqrt_mul (div_nonneg (mul_nonneg ha_pos.le hδ0) zero_le_two),
      Real.sqrt_sq hτ_nn]
  let K₀ : ℝ := 2 * (δ + Real.sqrt (a * δ / 2)) / a
  have hx₀_lin : x₀ ≤ K₀ * (σ / Real.sqrt s) + (ripRecoveryConstD δ / 2) * η := by
    rw [hsqrt_ac] at hx₀_bound
    have hD_half : ripRecoveryConstD δ / 2 = 2 * Real.sqrt (1 + δ) / a := by
      rw [ripRecoveryConstD_def]
      dsimp only [a]
      ring
    have hK₀_eq : (b + Real.sqrt (a * δ / 2) * τ) / a =
        K₀ * (σ / Real.sqrt s) + (2 * Real.sqrt (1 + δ) / a) * η := by
      dsimp only [b, τ, K₀]
      ring
    rwa [hK₀_eq, ← hD_half] at hx₀_bound
  have hhc_l2 : vecL2Norm hc ≤ x₀ + τ := by
    calc vecL2Norm hc
        = vecL2Norm (∑ i : Fin K, lam i • u i) := by rw [hu_comb]
      _ ≤ ∑ i : Fin K, vecL2Norm (lam i • u i) := vecL2Norm_sum_le _ _
      _ = ∑ i : Fin K, lam i * vecL2Norm (u i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [vecL2Norm_real_smul, abs_of_pos (hlam_pos i)]
      _ ≤ ∑ i : Fin K, lam i * (x₀ + τ) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hlam_pos i).le
          exact (sq_le_sq₀ (vecL2Norm_nonneg _) (by linarith)).mp (hu_l2_bound i)
      _ = (∑ i : Fin K, lam i) * (x₀ + τ) := (Finset.sum_mul _ _ _).symm
      _ = x₀ + τ := by rw [hlam_sum, one_mul]
  have hC_eq : ripRecoveryConstC δ = 2 * K₀ + 2 := by
    rw [ripRecoveryConstC_def]
    dsimp only [K₀, a]
    ring
  refine ⟨?_, ?_⟩
  · have hsub_l1 : vecL1Norm (x - xHash) = vecL1Norm h := by
      rw [← neg_sub xHash x, vecL1Norm_neg]
    have hsqrt_x₀ : Real.sqrt s * x₀ ≤ K₀ * σ + (ripRecoveryConstD δ / 2) * Real.sqrt s * η := by
      have hmul := mul_le_mul_of_nonneg_left hx₀_lin hsqrt_s_pos.le
      have hrhs : Real.sqrt s * (K₀ * (σ / Real.sqrt s) + (ripRecoveryConstD δ / 2) * η) =
          K₀ * σ + (ripRecoveryConstD δ / 2) * Real.sqrt s * η := by
        field_simp [hsqrt_s_pos.ne']
      linarith
    calc vecL1Norm (x - xHash)
        = vecL1Norm h₀ + vecL1Norm hc := by rw [hsub_l1, vecL1Norm_restrictVec_add_compl S₀ h]
      _ ≤ 2 * vecL1Norm h₀ + 2 * σ := by linarith
      _ ≤ 2 * (Real.sqrt s * x₀) + 2 * σ := by linarith
      _ ≤ 2 * (K₀ * σ + (ripRecoveryConstD δ / 2) * Real.sqrt s * η) + 2 * σ := by linarith
      _ = ripRecoveryConstC δ * σ + ripRecoveryConstD δ * Real.sqrt s * η := by
          rw [hC_eq]
          ring
  · have hsub_l2 : vecL2Norm (x - xHash) = vecL2Norm h := by
      rw [← neg_sub xHash x, vecL2Norm_neg]
    calc vecL2Norm (x - xHash)
        = vecL2Norm (h₀ + hc) := by rw [hsub_l2, hh_split]
      _ ≤ vecL2Norm h₀ + vecL2Norm hc := vecL2Norm_add_le h₀ hc
      _ ≤ x₀ + (x₀ + τ) := by linarith
      _ = 2 * x₀ + 2 * (σ / Real.sqrt s) := by dsimp only [τ]; ring
      _ ≤ 2 * (K₀ * (σ / Real.sqrt s) + (ripRecoveryConstD δ / 2) * η) +
            2 * (σ / Real.sqrt s) := by linarith
      _ = (ripRecoveryConstC δ / Real.sqrt s) * σ + ripRecoveryConstD δ * η := by
          rw [hC_eq]
          ring

/-- Deterministic noisy and compressible `ℓ₁`-recovery under the restricted isometry property:
for any `0 ≤ δ < 2 / 3`, there exist constants `C, D > 0` depending only on `δ` such that if
`A` satisfies the restricted isometry property of order `2 * s` (`1 ≤ s`) with constant `δ`,
`‖A x - y‖₂ ≤ η`, and `xHash` is a noisy `ℓ₁`-minimizer, then
`‖x - xHash‖₁ ≤ C * σ_s(x)₁ + D * √s * η` and `‖x - xHash‖₂ ≤ (C / √s) * σ_s(x)₁ + D * η`. -/
theorem noisy_l1_recovery_of_rip {𝕜 : Type*} [RCLike 𝕜]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 2 / 3) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ {s : ℕ}, 1 ≤ s →
      ∀ {m N : ℕ} (A : Matrix (Fin m) (Fin N) 𝕜),
        IsRestrictedIsometryConstant A (2 * s) δ →
        ∀ (x : Fin N → 𝕜) (y : Fin m → 𝕜) (η : ℝ),
          vecL2Norm (A *ᵥ x - y) ≤ η →
          ∀ (xHash : Fin N → 𝕜),
            IsNoisyL1Minimizer A y η xHash →
              vecL1Norm (x - xHash) ≤ C * bestSparseApproxErr x s 1 + D * Real.sqrt s * η ∧
              vecL2Norm (x - xHash) ≤ (C / Real.sqrt s) * bestSparseApproxErr x s 1 + D * η := by
  refine ⟨ripRecoveryConstC δ, ripRecoveryConstD δ,
    ripRecoveryConstC_pos hδ0 hδ, ripRecoveryConstD_pos hδ0 hδ, ?_⟩
  intro s hs m N A hA x y η hx xHash hmin
  rw [isNoisyL1Minimizer_def] at hmin
  exact rip_recovery_of_l1_le hs A hδ0 hδ hA x xHash y η hx hmin.1 (hmin.2 x hx)

/-- Noisy and compressible `ℓ₁`-recovery under the sharp threshold `δ < 4 / √41`: since
`(4 / √41)² = 16 / 41 < 4 / 9 = (2 / 3)²`, every `0 ≤ δ < 4 / √41` satisfies `δ < 2 / 3` and
inherits the `δ`-dependent recovery constants `C, D > 0`. -/
theorem noisy_l1_recovery_of_rip_four_div_sqrt41 {𝕜 : Type*} [RCLike 𝕜]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 4 / Real.sqrt 41) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ {s : ℕ}, 1 ≤ s →
      ∀ {m N : ℕ} (A : Matrix (Fin m) (Fin N) 𝕜),
        IsRestrictedIsometryConstant A (2 * s) δ →
        ∀ (x : Fin N → 𝕜) (y : Fin m → 𝕜) (η : ℝ),
          vecL2Norm (A *ᵥ x - y) ≤ η →
          ∀ (xHash : Fin N → 𝕜),
            IsNoisyL1Minimizer A y η xHash →
              vecL1Norm (x - xHash) ≤ C * bestSparseApproxErr x s 1 + D * Real.sqrt s * η ∧
              vecL2Norm (x - xHash) ≤ (C / Real.sqrt s) * bestSparseApproxErr x s 1 + D * η := by
  have h41_pos : 0 < Real.sqrt 41 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : 4 / Real.sqrt 41 < 2 / 3 := by
    rw [div_lt_div_iff₀ h41_pos (by norm_num : (0 : ℝ) < 3)]
    have hsq : (12 : ℝ) ^ 2 < (2 * Real.sqrt 41) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  exact noisy_l1_recovery_of_rip hδ0 (hδ.trans hlt)

end RecoveryBounds

section NoiselessRecovery

/-- Noiseless exact sparse recovery under the restricted isometry property: if `A` satisfies
the restricted isometry property of order `2 * s` with constant `δ < 1 / 3`, then every
`s`-sparse vector `x : Fin N → 𝕜` is the unique `ℓ₁`-minimizer subject to `A *ᵥ z = A *ᵥ x`. -/
theorem isUniqueL1Minimizer_of_rip {𝕜 : Type*} [RCLike 𝕜] {m N s : ℕ}
    (A : Matrix (Fin m) (Fin N) 𝕜) {δ : ℝ}
    (hA : IsRestrictedIsometryConstant A (2 * s) δ) (hδ : δ < 1 / 3)
    {x : Fin N → 𝕜} (hx : IsSparseVec s x) :
    IsUniqueL1Minimizer A x := by
  rw [isUniqueL1Minimizer_def]
  intro z hAz hzx
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [isSparseVec_iff, Nat.le_zero, l0Norm_eq_zero_iff] at hx
    subst hx
    rw [vecL1Norm_zero]
    exact lt_of_le_of_ne (vecL1Norm_nonneg z) (Ne.symm (mt vecL1Norm_eq_zero_iff.mp hzx))
  · by_contra hle
    push Not at hle
    have hδ0 : 0 ≤ δ := hA.delta_nonneg
    have hδ23 : δ < 2 / 3 := by linarith
    have hx_meas : vecL2Norm (A *ᵥ x - A *ᵥ x) ≤ 0 := by simp
    have hz_meas : vecL2Norm (A *ᵥ z - A *ᵥ x) ≤ 0 := by simp [hAz]
    have hrec := (rip_recovery_of_l1_le hs A hδ0 hδ23 hA x z (A *ᵥ x) 0 hx_meas hz_meas hle).1
    have herr0 : bestSparseApproxErr x s 1 = 0 :=
      bestSparseApproxErr_eq_zero_of_isSparseVec hx zero_lt_one
    rw [herr0, mul_zero, mul_zero, add_zero] at hrec
    have hsub0 : vecL1Norm (x - z) = 0 := le_antisymm hrec (vecL1Norm_nonneg _)
    exact hzx (sub_eq_zero.mp (vecL1Norm_eq_zero_iff.mp hsub0)).symm

end NoiselessRecovery

end Papers.arxiv_2405_06200
