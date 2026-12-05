module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Neuman, Sturmius Tuschmann, "The
   Mercer-Young Theorem for Matrix-Valued Kernels on Separable Metric Spaces", arXiv:2403.18368,
   https://arxiv.org/abs/2403.18368, DOI: https://doi.org/10.1007/s11117-025-01123-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Matrix

/-!
# Matrix-Valued Kernels: Symmetry, Boundedness, Positive Definiteness, and Integral Positivity

This module develops the core definitions, matrix-norm bounds, real/complex equivalence, and
measure-theoretic foundations for matrix-valued kernels `K : X × X → Matrix (Fin N) (Fin N) ℝ`
and integral positive definiteness with respect to continuous integrable functions and `L¹`
functions.

## Main declarations

* **Matrix-valued kernel predicates (`Papers.arxiv_2403_18368`)**:
  - `Papers.arxiv_2403_18368.IsSymmMatrixKernel`, `Papers.arxiv_2403_18368.isSymmMatrixKernel_def`,
    `Papers.arxiv_2403_18368.isSymmMatrixKernel_iff`,
    `Papers.arxiv_2403_18368.IsSymmMatrixKernel.apply`.
  - `Papers.arxiv_2403_18368.IsBoundedMatrixKernel`,
    `Papers.arxiv_2403_18368.isBoundedMatrixKernel_def`,
    `Papers.arxiv_2403_18368.isBoundedMatrixKernel_iff`,
    `Papers.arxiv_2403_18368.IsBoundedMatrixKernel.exists_nonneg_entry_bound`,
    `Papers.arxiv_2403_18368.isBoundedMatrixKernel_iff_isBounded_frobenius`,
    `Papers.arxiv_2403_18368.IsBoundedMatrixKernel.exists_frobenius_bound`.
  - `Papers.arxiv_2403_18368.IsPosDefRealMatrixKernel`,
    `Papers.arxiv_2403_18368.isPosDefRealMatrixKernel_def`,
    `Papers.arxiv_2403_18368.isPosDefRealMatrixKernel_iff`,
    `Papers.arxiv_2403_18368.IsPosDefRealMatrixKernel.diag_nonneg`,
    `Papers.arxiv_2403_18368.isPosDefRealMatrixKernel_iff_posSemidef`.
  - `Papers.arxiv_2403_18368.IsPosDefComplexMatrixKernel`,
    `Papers.arxiv_2403_18368.isPosDefComplexMatrixKernel_def`,
    `Papers.arxiv_2403_18368.isPosDefComplexMatrixKernel_iff`,
    `Papers.arxiv_2403_18368.isPosDefRealMatrixKernel_iff_complex`.
  - `Papers.arxiv_2403_18368.abs_dotProduct_mulVec_le_of_entry_bound`,
    `Papers.arxiv_2403_18368.abs_dotProduct_mulVec_le_frobenius`,
    `Papers.arxiv_2403_18368.abs_dotProduct_mulVec_le_norm`.
* **Integral positive definiteness and measure-theoretic foundations (`Papers.arxiv_2403_18368`)**:
  - `Papers.arxiv_2403_18368.isOpenPosMeasure_iff_support_eq_univ`,
    `Papers.arxiv_2403_18368.sigmaFinite_of_separable_isLocallyFinite`.
  - `Papers.arxiv_2403_18368.IsIntegrallyPosDefContinuous`,
    `Papers.arxiv_2403_18368.isIntegrallyPosDefContinuous_def`,
    `Papers.arxiv_2403_18368.isIntegrallyPosDefContinuous_iff`,
    `Papers.arxiv_2403_18368.isIntegrallyPosDefContinuous_iff_forall_continuous`.
  - `Papers.arxiv_2403_18368.IsIntegrallyPosDefL1`,
    `Papers.arxiv_2403_18368.isIntegrallyPosDefL1_def`,
    `Papers.arxiv_2403_18368.isIntegrallyPosDefL1_iff`,
    `Papers.arxiv_2403_18368.isIntegrallyPosDefL1_iff_lp`,
    `Papers.arxiv_2403_18368.isIntegrallyPosDefContinuous_of_isIntegrallyPosDefL1`.
  - `Papers.arxiv_2403_18368.aestronglyMeasurable_kernel_quadForm`,
    `Papers.arxiv_2403_18368.integrable_prod_kernel_quadForm`,
    `Papers.arxiv_2403_18368.integral_prod_kernel_quadForm`,
    `Papers.arxiv_2403_18368.integrable_kernel_quadForm_right`.
  - `Papers.arxiv_2403_18368.isIntegrallyPosDefContinuous_iff_euclidean`,
    `Papers.arxiv_2403_18368.isIntegrallyPosDefL1_iff_euclidean`.

## Source correspondence

Anchored to `mercer-young.tex` (E. Neuman and S. Tuschmann,
*The Mercer-Young Theorem for Matrix-Valued Kernels on Separable Metric Spaces*,
`arXiv:2403.18368`):

* `(1.1)` — `Papers.arxiv_2403_18368.IsPosDefRealMatrixKernel`.
* `(2.1)` — `Papers.arxiv_2403_18368.IsPosDefComplexMatrixKernel`.
* `(1.2)` — `Papers.arxiv_2403_18368.IsIntegrallyPosDefContinuous`.
* `(1.3)` — `Papers.arxiv_2403_18368.IsIntegrallyPosDefL1`.
* Lemma 2.1 — `Papers.arxiv_2403_18368.isPosDefRealMatrixKernel_iff_complex`.
-/

public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory
open scoped ComplexOrder Topology

namespace Papers.arxiv_2403_18368

/-! ### Matrix-valued kernel predicates and norm bounds -/

section KernelPredicates

variable {X : Type*} {N : ℕ}

/-- A matrix-valued kernel `K : X × X → Matrix (Fin N) (Fin N) ℝ` is **symmetric** if
`K (x, y) = (K (y, x))ᵀ` for all `x, y : X`. -/
def IsSymmMatrixKernel (K : X × X → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ x y : X, K (x, y) = (K (y, x))ᵀ

/-- Definitional identity for `Matrix.IsSymmMatrixKernel`. -/
theorem isSymmMatrixKernel_def (K : X × X → Matrix (Fin N) (Fin N) ℝ) :
    IsSymmMatrixKernel K = ∀ x y : X, K (x, y) = (K (y, x))ᵀ := by
  rfl

@[simp, grind =]
theorem isSymmMatrixKernel_iff {K : X × X → Matrix (Fin N) (Fin N) ℝ} :
    IsSymmMatrixKernel K ↔ ∀ x y : X, K (x, y) = (K (y, x))ᵀ :=
  Iff.rfl

/-- Entrywise symmetry for a symmetric matrix-valued kernel. -/
theorem IsSymmMatrixKernel.apply {K : X × X → Matrix (Fin N) (Fin N) ℝ}
    (hK : IsSymmMatrixKernel K) (x y : X) (i j : Fin N) :
    K (x, y) i j = K (y, x) j i := by
  rw [isSymmMatrixKernel_iff.mp hK x y, transpose_apply]

/-- A matrix-valued kernel `K : X × X → Matrix (Fin N) (Fin N) ℝ` is **bounded** if there exists
a uniform bound `C : ℝ` on all entry magnitudes `|K p i j|`. -/
def IsBoundedMatrixKernel (K : X × X → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∃ C : ℝ, ∀ p : X × X, ∀ i j : Fin N, |K p i j| ≤ C

/-- Definitional identity for `Matrix.IsBoundedMatrixKernel`. -/
theorem isBoundedMatrixKernel_def (K : X × X → Matrix (Fin N) (Fin N) ℝ) :
    IsBoundedMatrixKernel K = ∃ C : ℝ, ∀ p : X × X, ∀ i j : Fin N, |K p i j| ≤ C := by
  rfl

@[grind =]
theorem isBoundedMatrixKernel_iff {K : X × X → Matrix (Fin N) (Fin N) ℝ} :
    IsBoundedMatrixKernel K ↔ ∃ C : ℝ, ∀ p : X × X, ∀ i j : Fin N, |K p i j| ≤ C :=
  Iff.rfl

/-- Any bounded matrix-valued kernel admits a nonnegative uniform entry bound (even when `X` is
empty or `N = 0`). -/
theorem IsBoundedMatrixKernel.exists_nonneg_entry_bound
    {K : X × X → Matrix (Fin N) (Fin N) ℝ} (hK : IsBoundedMatrixKernel K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : X × X, ∀ i j : Fin N, |K p i j| ≤ C := by
  obtain ⟨C, hC⟩ := isBoundedMatrixKernel_iff.mp hK
  exact ⟨max C 0, le_max_right _ _, fun p i j ↦ (hC p i j).trans (le_max_left _ _)⟩

/-- Bounding `|u ⬝ᵥ (A *ᵥ v)|` by a uniform nonnegative entry bound on `A` and the sup norms
`‖u‖`, `‖v‖` on `Fin N → ℝ`. -/
theorem abs_dotProduct_mulVec_le_of_entry_bound {A : Matrix (Fin N) (Fin N) ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ i j : Fin N, |A i j| ≤ C) (u v : Fin N → ℝ) :
    |u ⬝ᵥ (A *ᵥ v)| ≤ ((N : ℝ) ^ 2 * C) * ‖u‖ * ‖v‖ := by
  have hsum : u ⬝ᵥ (A *ᵥ v) = ∑ i : Fin N, ∑ j : Fin N, u i * A i j * v j := by
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [hsum]
  calc
    |∑ i : Fin N, ∑ j : Fin N, u i * A i j * v j|
        ≤ ∑ i : Fin N, |∑ j : Fin N, u i * A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, |u i * A i j * v j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, ‖u‖ * C * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hu : |u i| ≤ ‖u‖ := norm_le_pi_norm u i
        have hv : |v j| ≤ ‖v‖ := norm_le_pi_norm v j
        exact mul_le_mul (mul_le_mul hu (hA i j) (abs_nonneg _) (norm_nonneg u)) hv
          (abs_nonneg _) (mul_nonneg (norm_nonneg u) hC)
    _ = ((N : ℝ) ^ 2 * C) * ‖u‖ * ‖v‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- A real matrix-valued kernel `K : X × X → Matrix (Fin N) (Fin N) ℝ` is **(real) positive
definite** if every finite quadratic sum `∑ i, ∑ j, c i ⬝ᵥ (K (x i, x j) *ᵥ c j)` is
nonnegative. -/
def IsPosDefRealMatrixKernel (K : X × X → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → Fin N → ℝ),
    0 ≤ ∑ i, ∑ j, c i ⬝ᵥ (K (x i, x j) *ᵥ c j)

/-- Definitional identity for `Matrix.IsPosDefRealMatrixKernel`. -/
theorem isPosDefRealMatrixKernel_def (K : X × X → Matrix (Fin N) (Fin N) ℝ) :
    IsPosDefRealMatrixKernel K =
      ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → Fin N → ℝ),
        0 ≤ ∑ i, ∑ j, c i ⬝ᵥ (K (x i, x j) *ᵥ c j) := by
  rfl

@[simp, grind =]
theorem isPosDefRealMatrixKernel_iff {K : X × X → Matrix (Fin N) (Fin N) ℝ} :
    IsPosDefRealMatrixKernel K ↔
      ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → Fin N → ℝ),
        0 ≤ ∑ i, ∑ j, c i ⬝ᵥ (K (x i, x j) *ᵥ c j) :=
  Iff.rfl

/-- Diagonal entries of a positive-definite real matrix-valued kernel are nonnegative. -/
theorem IsPosDefRealMatrixKernel.diag_nonneg {K : X × X → Matrix (Fin N) (Fin N) ℝ}
    (hK : IsPosDefRealMatrixKernel K) (x : X) (l : Fin N) :
    0 ≤ K (x, x) l l := by
  classical
  have h := isPosDefRealMatrixKernel_iff.mp hK 1 (fun _ ↦ x) (fun _ ↦ Pi.single l (1 : ℝ))
  simpa [dotProduct, mulVec, Pi.single_apply] using h

private theorem isPosDef_iff_posSemidef_aux {𝕜 : Type} [CommRing 𝕜] [PartialOrder 𝕜]
    [StarRing 𝕜] (K' : X × X → Matrix (Fin N) (Fin N) 𝕜)
    (hsymm : ∀ a b : X × Fin N, star (K' (a.1, b.1) a.2 b.2) = K' (b.1, a.1) b.2 a.2) :
    (∀ (n : ℕ) (x : Fin n → X) (z : Fin n → Fin N → 𝕜),
      0 ≤ ∑ i, ∑ j, star (z i) ⬝ᵥ (K' (x i, x j) *ᵥ z j)) ↔
      Matrix.PosSemidef (fun a b : X × Fin N ↦ K' (a.1, b.1) a.2 b.2) := by
  classical
  rw [TauCeti.posSemidef_iff_finite_sum.{0, _, 0}]
  refine ⟨fun h ↦ ⟨hsymm, fun {ι} _ v w ↦ ?_⟩, fun ⟨_, hpos⟩ n x z ↦ ?_⟩
  · let n : ℕ := Fintype.card ι
    let e : ι ≃ Fin n := Fintype.equivFin ι
    let x : Fin n → X := fun i ↦ (v (e.symm i)).1
    let c : Fin n → Fin N → 𝕜 := fun i ↦ Pi.single (v (e.symm i)).2 (w (e.symm i))
    have h0 := h n x c
    have hsum :
        (∑ i : Fin n, ∑ j : Fin n, star (c i) ⬝ᵥ (K' (x i, x j) *ᵥ c j)) =
          ∑ a : ι, ∑ b : ι, star (w a) * K' ((v a).1, (v b).1) (v a).2 (v b).2 * w b := by
      have hterm (i j : Fin n) :
          star (c i) ⬝ᵥ (K' (x i, x j) *ᵥ c j) =
            star (w (e.symm i)) * K' (x i, x j) (v (e.symm i)).2 (v (e.symm j)).2 *
              w (e.symm j) := by
        simp [c, dotProduct, mulVec, Pi.single_apply, apply_ite star, mul_assoc]
      simp_rw [hterm]
      exact Fintype.sum_equiv e.symm _ _ fun i ↦ Fintype.sum_equiv e.symm _ _ fun j ↦ rfl
    exact hsum ▸ h0
  · have h0 := hpos (fun p : Fin n × Fin N ↦ (x p.1, p.2)) (fun p ↦ z p.1 p.2)
    have hsum :
        (∑ p : Fin n × Fin N, ∑ q : Fin n × Fin N,
          star (z p.1 p.2) * K' (x p.1, x q.1) p.2 q.2 * z q.1 q.2) =
          ∑ i : Fin n, ∑ j : Fin n, star (z i) ⬝ᵥ (K' (x i, x j) *ᵥ z j) := by
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    exact hsum ▸ h0

/-- A symmetric real matrix-valued kernel is positive definite if and only if the induced
scalar kernel `(a, b) ↦ K (a.1, b.1) a.2 b.2` on `X × Fin N` is positive semidefinite. -/
theorem isPosDefRealMatrixKernel_iff_posSemidef {K : X × X → Matrix (Fin N) (Fin N) ℝ}
    (hK : IsSymmMatrixKernel K) :
    IsPosDefRealMatrixKernel K ↔
      Matrix.PosSemidef (fun (a b : X × Fin N) ↦ K (a.1, b.1) a.2 b.2) := by
  have hsymm : ∀ a b : X × Fin N, star (K (a.1, b.1) a.2 b.2) = K (b.1, a.1) b.2 a.2 :=
    fun a b ↦ by simpa using hK.apply a.1 b.1 a.2 b.2
  simpa [isPosDefRealMatrixKernel_iff] using isPosDef_iff_posSemidef_aux K hsymm

/-- A real matrix-valued kernel `K : X × X → Matrix (Fin N) (Fin N) ℝ` is **complex positive
definite** if every finite Hermitian quadratic sum over `ℂ` is nonnegative in `ComplexOrder`. -/
def IsPosDefComplexMatrixKernel (K : X × X → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X) (z : Fin n → Fin N → ℂ),
    0 ≤ ∑ i, ∑ j, star (z i) ⬝ᵥ ((K (x i, x j)).map Complex.ofReal *ᵥ z j)

/-- Definitional identity for `Matrix.IsPosDefComplexMatrixKernel`. -/
theorem isPosDefComplexMatrixKernel_def (K : X × X → Matrix (Fin N) (Fin N) ℝ) :
    IsPosDefComplexMatrixKernel K =
      ∀ (n : ℕ) (x : Fin n → X) (z : Fin n → Fin N → ℂ),
        0 ≤ ∑ i, ∑ j, star (z i) ⬝ᵥ ((K (x i, x j)).map Complex.ofReal *ᵥ z j) := by
  rfl

@[simp, grind =]
theorem isPosDefComplexMatrixKernel_iff {K : X × X → Matrix (Fin N) (Fin N) ℝ} :
    IsPosDefComplexMatrixKernel K ↔
      ∀ (n : ℕ) (x : Fin n → X) (z : Fin n → Fin N → ℂ),
        0 ≤ ∑ i, ∑ j, star (z i) ⬝ᵥ ((K (x i, x j)).map Complex.ofReal *ᵥ z j) :=
  Iff.rfl

private theorem isPosDefComplexMatrixKernel_iff_posSemidef
    {K : X × X → Matrix (Fin N) (Fin N) ℝ} (hK : IsSymmMatrixKernel K) :
    IsPosDefComplexMatrixKernel K ↔
      Matrix.PosSemidef (fun (a b : X × Fin N) ↦ (K (a.1, b.1) a.2 b.2 : ℂ)) := by
  let Kc : X × X → Matrix (Fin N) (Fin N) ℂ := fun p ↦ (K p).map Complex.ofReal
  have hsymm : ∀ a b : X × Fin N, star (Kc (a.1, b.1) a.2 b.2) = Kc (b.1, a.1) b.2 a.2 := by
    intro a b
    simp only [Kc, map_apply, Complex.star_def, Complex.conj_ofReal, hK.apply a.1 b.1 a.2 b.2]
  simpa [isPosDefComplexMatrixKernel_iff, Kc] using isPosDef_iff_posSemidef_aux Kc hsymm

/-- For a symmetric real matrix-valued kernel, real positive definiteness is equivalent to
complex positive definiteness. -/
theorem isPosDefRealMatrixKernel_iff_complex {K : X × X → Matrix (Fin N) (Fin N) ℝ}
    (hK : IsSymmMatrixKernel K) :
    IsPosDefRealMatrixKernel K ↔ IsPosDefComplexMatrixKernel K := by
  rw [isPosDefRealMatrixKernel_iff_posSemidef hK, isPosDefComplexMatrixKernel_iff_posSemidef hK]
  exact Matrix.posSemidef_ofReal_iff.symm

end KernelPredicates

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- A matrix-valued kernel is bounded if and only if its range is bounded with respect to the
Frobenius norm. -/
theorem isBoundedMatrixKernel_iff_isBounded_frobenius {X : Type*} {N : ℕ}
    {K : X × X → Matrix (Fin N) (Fin N) ℝ} :
    IsBoundedMatrixKernel K ↔ Bornology.IsBounded (Set.range K) := by
  constructor
  · rintro hK
    obtain ⟨C, hC0, hC⟩ := hK.exists_nonneg_entry_bound
    refine isBounded_iff_forall_norm_le.mpr ⟨(N : ℝ) * C, ?_⟩
    rintro _ ⟨p, rfl⟩
    have hnorm : ‖K p‖ = √(∑ i : Fin N, ∑ j : Fin N, |K p i j| ^ 2) := by
      rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
      simp [Real.norm_eq_abs]
    rw [hnorm]
    have hsum :
        ∑ i : Fin N, ∑ j : Fin N, |K p i j| ^ 2 ≤ ((N : ℝ) * C) ^ 2 := by
      calc
        ∑ i : Fin N, ∑ j : Fin N, |K p i j| ^ 2
            ≤ ∑ _i : Fin N, ∑ _j : Fin N, C ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                pow_le_pow_left₀ (abs_nonneg _) (hC p i j) 2
        _ = ((N : ℝ) * C) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg N) hC0))
  · intro hb
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
    exact ⟨C, fun p i j ↦
      (norm_apply_le_frobenius_norm (K p) i j).trans (hC (K p) ⟨p, rfl⟩)⟩

/-- Any bounded matrix-valued kernel admits a nonnegative uniform Frobenius norm bound. -/
theorem IsBoundedMatrixKernel.exists_frobenius_bound {X : Type*} {N : ℕ}
    {K : X × X → Matrix (Fin N) (Fin N) ℝ} (hK : IsBoundedMatrixKernel K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : X × X, ‖K p‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    isBounded_iff_forall_norm_le.mp (isBoundedMatrixKernel_iff_isBounded_frobenius.mp hK)
  exact ⟨max C 0, le_max_right _ _, fun p ↦ (hC (K p) ⟨p, rfl⟩).trans (le_max_left _ _)⟩

/-- Cauchy–Schwarz / Frobenius bound for the matrix quadratic pairing `|u ⬝ᵥ (A *ᵥ v)|`. -/
theorem abs_dotProduct_mulVec_le_frobenius {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℝ) (A : Matrix m n ℝ) (v : n → ℝ) :
    |u ⬝ᵥ (A *ᵥ v)| ≤ √(∑ i, u i ^ 2) * ‖A‖ * √(∑ j, v j ^ 2) := by
  let P : Matrix Unit Unit ℝ := replicateRow Unit u * A * replicateCol Unit v
  have hP : P () () = u ⬝ᵥ (A *ᵥ v) := by
    simp only [P, Matrix.mul_apply, replicateRow_apply, replicateCol_apply, dotProduct, mulVec,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have h1 : |P () ()| ≤ ‖P‖ := norm_apply_le_frobenius_norm P () ()
  have h2 : ‖P‖ ≤ ‖replicateRow Unit u * A‖ * ‖replicateCol Unit v‖ :=
    frobenius_norm_mul (replicateRow Unit u * A) (replicateCol Unit v)
  have h3 : ‖replicateRow Unit u * A‖ ≤ ‖replicateRow Unit u‖ * ‖A‖ :=
    frobenius_norm_mul (replicateRow Unit u) A
  have hu : ‖replicateRow Unit u‖ = √(∑ i, u i ^ 2) := by
    rw [frobenius_norm_replicateRow, PiLp.norm_eq_of_L2]
    simp [Real.norm_eq_abs]
  have hv : ‖replicateCol Unit v‖ = √(∑ j, v j ^ 2) := by
    rw [frobenius_norm_replicateCol, PiLp.norm_eq_of_L2]
    simp [Real.norm_eq_abs]
  rw [← hP]
  calc
    |P () ()| ≤ ‖P‖ := h1
    _ ≤ ‖replicateRow Unit u * A‖ * ‖replicateCol Unit v‖ := h2
    _ ≤ (‖replicateRow Unit u‖ * ‖A‖) * ‖replicateCol Unit v‖ :=
        mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    _ = √(∑ i, u i ^ 2) * ‖A‖ * √(∑ j, v j ^ 2) := by rw [hu, hv]

/-- Frobenius-norm bound for `|u ⬝ᵥ (A *ᵥ v)|` in terms of the sup norms `‖u‖` and `‖v‖` on
`Fin N → ℝ`. -/
theorem abs_dotProduct_mulVec_le_norm {N : ℕ} (u : Fin N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    |u ⬝ᵥ (A *ᵥ v)| ≤ (N : ℝ) * ‖u‖ * ‖A‖ * ‖v‖ := by
  have hvec (w : Fin N → ℝ) : √(∑ i : Fin N, w i ^ 2) ≤ √(N : ℝ) * ‖w‖ := by
    have hsum : ∑ i : Fin N, w i ^ 2 ≤ (N : ℝ) * ‖w‖ ^ 2 := by
      calc
        ∑ i : Fin N, w i ^ 2
            ≤ ∑ _i : Fin N, ‖w‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              have hwi : |w i| ≤ ‖w‖ := norm_le_pi_norm w i
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hwi 2
        _ = (N : ℝ) * ‖w‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      √(∑ i : Fin N, w i ^ 2) ≤ √((N : ℝ) * ‖w‖ ^ 2) := Real.sqrt_le_sqrt hsum
      _ = √(N : ℝ) * ‖w‖ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq (norm_nonneg w)]
  calc
    |u ⬝ᵥ (A *ᵥ v)| ≤ √(∑ i, u i ^ 2) * ‖A‖ * √(∑ j, v j ^ 2) :=
        abs_dotProduct_mulVec_le_frobenius u A v
    _ ≤ (√(N : ℝ) * ‖u‖) * ‖A‖ * (√(N : ℝ) * ‖v‖) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (hvec u) (norm_nonneg A)) (hvec v)
          (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
            (norm_nonneg A))
    _ = (N : ℝ) * ‖u‖ * ‖A‖ * ‖v‖ := by
        have hN : √(N : ℝ) * √(N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
        calc
          (√(N : ℝ) * ‖u‖) * ‖A‖ * (√(N : ℝ) * ‖v‖)
              = (√(N : ℝ) * √(N : ℝ)) * ‖u‖ * ‖A‖ * ‖v‖ := by ring
          _ = (N : ℝ) * ‖u‖ * ‖A‖ * ‖v‖ := by rw [hN]

end Frobenius

/-! ### Integral positive definiteness and measure-theoretic preliminaries -/

section MeasurePreliminaries

/-- A measure has positive measure on every nonempty open set if and only if its support is the
whole space. -/
theorem isOpenPosMeasure_iff_support_eq_univ {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} :
    μ.IsOpenPosMeasure ↔ μ.support = Set.univ := by
  constructor
  · intro h
    exact @Measure.support_eq_univ _ _ _ μ h
  · intro h
    refine ⟨fun U hU hne ↦ ?_⟩
    obtain ⟨x, hx⟩ := hne
    have hx_supp : x ∈ μ.support := by
      rw [h]
      exact Set.mem_univ x
    exact ((Measure.mem_support_iff_forall x).mp hx_supp U (hU.mem_nhds hx)).ne'

/-- Every locally finite measure on a second-countable topological space is `σ`-finite. -/
theorem sigmaFinite_of_separable_isLocallyFinite {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] (μ : Measure X)
    [IsLocallyFiniteMeasure μ] : SigmaFinite μ :=
  μ.finiteSpanningSetsInOpen'.sigmaFinite

end MeasurePreliminaries

section IntegralPosDef

/-- A matrix-valued kernel `K : X × X → Matrix (Fin N) (Fin N) ℝ` is **integrally positive
definite with respect to continuous `L¹` functions** if
`0 ≤ ∫ x, ∫ y, f x ⬝ᵥ (K (x, y) *ᵥ f y) ∂μ ∂μ` for every `f : C(X, Fin N → ℝ)` that is
`μ`-integrable. -/
def IsIntegrallyPosDefContinuous {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {N : ℕ}
    (μ : Measure X) (K : X × X → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ f : C(X, Fin N → ℝ), Integrable f μ →
    0 ≤ ∫ x, ∫ y, f x ⬝ᵥ (K (x, y) *ᵥ f y) ∂μ ∂μ

/-- Definitional identity for `MeasureTheory.IsIntegrallyPosDefContinuous`. -/
theorem isIntegrallyPosDefContinuous_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {N : ℕ} (μ : Measure X) (K : X × X → Matrix (Fin N) (Fin N) ℝ) :
    IsIntegrallyPosDefContinuous μ K =
      (∀ f : C(X, Fin N → ℝ), Integrable f μ →
        0 ≤ ∫ x, ∫ y, f x ⬝ᵥ (K (x, y) *ᵥ f y) ∂μ ∂μ) := by
  rfl

@[grind =]
theorem isIntegrallyPosDefContinuous_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {N : ℕ} {μ : Measure X} {K : X × X → Matrix (Fin N) (Fin N) ℝ} :
    IsIntegrallyPosDefContinuous μ K ↔
      ∀ f : C(X, Fin N → ℝ), Integrable f μ →
        0 ≤ ∫ x, ∫ y, f x ⬝ᵥ (K (x, y) *ᵥ f y) ∂μ ∂μ :=
  Iff.rfl

/-- Unbundled continuous-function characterization of `MeasureTheory.IsIntegrallyPosDefContinuous`.
-/
theorem isIntegrallyPosDefContinuous_iff_forall_continuous {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {N : ℕ} {μ : Measure X} {K : X × X → Matrix (Fin N) (Fin N) ℝ} :
    IsIntegrallyPosDefContinuous μ K ↔
      ∀ f : X → Fin N → ℝ, Continuous f → Integrable f μ →
        0 ≤ ∫ x, ∫ y, f x ⬝ᵥ (K (x, y) *ᵥ f y) ∂μ ∂μ := by
  rw [isIntegrallyPosDefContinuous_iff]
  exact ⟨fun h f hf_cont hf_int ↦ h ⟨f, hf_cont⟩ hf_int,
    fun h f hf_int ↦ h f f.continuous hf_int⟩

/-- A matrix-valued kernel `K : X × X → Matrix (Fin N) (Fin N) ℝ` is **integrally positive
definite with respect to `L¹`** if `0 ≤ ∫ x, ∫ y, f x ⬝ᵥ (K (x, y) *ᵥ f y) ∂μ ∂μ` for every
`μ`-integrable function `f : X → Fin N → ℝ`. -/
def IsIntegrallyPosDefL1 {X : Type*} [MeasurableSpace X] {N : ℕ}
    (μ : Measure X) (K : X × X → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ f : X → Fin N → ℝ, Integrable f μ →
    0 ≤ ∫ x, ∫ y, f x ⬝ᵥ (K (x, y) *ᵥ f y) ∂μ ∂μ

/-- Definitional identity for `MeasureTheory.IsIntegrallyPosDefL1`. -/
theorem isIntegrallyPosDefL1_def {X : Type*} [MeasurableSpace X] {N : ℕ}
    (μ : Measure X) (K : X × X → Matrix (Fin N) (Fin N) ℝ) :
    IsIntegrallyPosDefL1 μ K =
      (∀ f : X → Fin N → ℝ, Integrable f μ →
        0 ≤ ∫ x, ∫ y, f x ⬝ᵥ (K (x, y) *ᵥ f y) ∂μ ∂μ) := by
  rfl

@[grind =]
theorem isIntegrallyPosDefL1_iff {X : Type*} [MeasurableSpace X] {N : ℕ}
    {μ : Measure X} {K : X × X → Matrix (Fin N) (Fin N) ℝ} :
    IsIntegrallyPosDefL1 μ K ↔
      ∀ f : X → Fin N → ℝ, Integrable f μ →
        0 ≤ ∫ x, ∫ y, f x ⬝ᵥ (K (x, y) *ᵥ f y) ∂μ ∂μ :=
  Iff.rfl

/-- Characterization of `MeasureTheory.IsIntegrallyPosDefL1` using bundled `Lp` elements. -/
theorem isIntegrallyPosDefL1_iff_lp {X : Type*} [MeasurableSpace X] {N : ℕ}
    {μ : Measure X} {K : X × X → Matrix (Fin N) (Fin N) ℝ} :
    IsIntegrallyPosDefL1 μ K ↔
      ∀ f : Lp (Fin N → ℝ) 1 μ,
        0 ≤ ∫ x, ∫ y, f x ⬝ᵥ (K (x, y) *ᵥ f y) ∂μ ∂μ := by
  rw [isIntegrallyPosDefL1_iff]
  constructor
  · intro h f
    exact h f (memLp_one_iff_integrable.mp (Lp.memLp f))
  · intro h f hf
    let g : Lp (Fin N → ℝ) 1 μ := (memLp_one_iff_integrable.mpr hf).toLp f
    have hgf : g =ᵐ[μ] f := (memLp_one_iff_integrable.mpr hf).coeFn_toLp
    have heq :
        (∫ x, ∫ y, f x ⬝ᵥ (K (x, y) *ᵥ f y) ∂μ ∂μ) =
          ∫ x, ∫ y, g x ⬝ᵥ (K (x, y) *ᵥ g y) ∂μ ∂μ := by
      have houter :
          (fun x ↦ ∫ y, f x ⬝ᵥ (K (x, y) *ᵥ f y) ∂μ) =ᵐ[μ]
            fun x ↦ ∫ y, g x ⬝ᵥ (K (x, y) *ᵥ g y) ∂μ := by
        filter_upwards [hgf] with x hx
        refine integral_congr_ae ?_
        filter_upwards [hgf] with y hy
        rw [hx, hy]
      exact integral_congr_ae houter
    exact heq ▸ h g

/-- Integral positive definiteness with respect to `L¹` implies integral positive definiteness
with respect to continuous `L¹` functions. -/
theorem isIntegrallyPosDefContinuous_of_isIntegrallyPosDefL1 {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {N : ℕ} {μ : Measure X} {K : X × X → Matrix (Fin N) (Fin N) ℝ}
    (hK : IsIntegrallyPosDefL1 μ K) :
    IsIntegrallyPosDefContinuous μ K := by
  rw [isIntegrallyPosDefContinuous_iff]
  intro f hf
  exact isIntegrallyPosDefL1_iff.mp hK f hf

end IntegralPosDef

section QuadFormIntegrability

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] {N : ℕ} {μ : Measure X}

/-- When `X` is second-countable Borel and `K` is continuous, the kernel quadratic form
`p ↦ f p.1 ⬝ᵥ (K p *ᵥ f p.2)` is `AEStronglyMeasurable` with respect to `μ.prod μ` for every
integrable `f : X → Fin N → ℝ`. -/
theorem aestronglyMeasurable_kernel_quadForm {K : X × X → Matrix (Fin N) (Fin N) ℝ}
    (hK_cont : Continuous K) {f : X → Fin N → ℝ} (hf : Integrable f μ) :
    AEStronglyMeasurable (fun p : X × X ↦ f p.1 ⬝ᵥ (K p *ᵥ f p.2)) (μ.prod μ) := by
  have hsum :
      (fun p : X × X ↦ f p.1 ⬝ᵥ (K p *ᵥ f p.2)) =
        fun p : X × X ↦ ∑ i : Fin N, ∑ j : Fin N, f p.1 i * K p i j * f p.2 j := by
    ext p
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [hsum]
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
  have h1 : AEStronglyMeasurable (fun p : X × X ↦ f p.1 i) (μ.prod μ) :=
    (continuous_apply i).comp_aestronglyMeasurable hf.aestronglyMeasurable.comp_fst
  have hK_ij : AEStronglyMeasurable (fun p : X × X ↦ K p i j) (μ.prod μ) :=
    (hK_cont.matrix_elem i j).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun p : X × X ↦ f p.2 j) (μ.prod μ) :=
    (continuous_apply j).comp_aestronglyMeasurable hf.aestronglyMeasurable.comp_snd
  exact (h1.mul hK_ij).mul h2

/-- For a continuous bounded matrix-valued kernel `K` on a second-countable Borel space and an
integrable `f : X → Fin N → ℝ`, the quadratic form `p ↦ f p.1 ⬝ᵥ (K p *ᵥ f p.2)` is
integrable with respect to the product measure `μ.prod μ`. -/
theorem integrable_prod_kernel_quadForm {K : X × X → Matrix (Fin N) (Fin N) ℝ}
    (hK_cont : Continuous K) (hK_bdd : IsBoundedMatrixKernel K)
    {f : X → Fin N → ℝ} (hf : Integrable f μ) :
    Integrable (fun p : X × X ↦ f p.1 ⬝ᵥ (K p *ᵥ f p.2)) (μ.prod μ) := by
  obtain ⟨C, hC0, hC⟩ := hK_bdd.exists_nonneg_entry_bound
  have hbound :
      Integrable (fun p : X × X ↦ ((N : ℝ) ^ 2 * C * ‖f p.1‖) * ‖f p.2‖) (μ.prod μ) :=
    (hf.norm.const_mul ((N : ℝ) ^ 2 * C)).mul_prod hf.norm
  refine hbound.mono (aestronglyMeasurable_kernel_quadForm hK_cont hf)
    (Eventually.of_forall fun p ↦ ?_)
  have hle : |f p.1 ⬝ᵥ (K p *ᵥ f p.2)| ≤ ((N : ℝ) ^ 2 * C) * ‖f p.1‖ * ‖f p.2‖ :=
    abs_dotProduct_mulVec_le_of_entry_bound hC0 (hC p) (f p.1) (f p.2)
  have hrhs_nonneg : 0 ≤ ((N : ℝ) ^ 2 * C * ‖f p.1‖) * ‖f p.2‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hC0) (norm_nonneg _)) (norm_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrhs_nonneg]
  simpa [mul_assoc] using hle

/-- Fubini identity equating the product integral of `p ↦ f p.1 ⬝ᵥ (K p *ᵥ f p.2)` with the
iterated integral `∫ x, ∫ y, f x ⬝ᵥ (K (x, y) *ᵥ f y) ∂μ ∂μ` when `μ` is locally finite. -/
theorem integral_prod_kernel_quadForm [IsLocallyFiniteMeasure μ]
    {K : X × X → Matrix (Fin N) (Fin N) ℝ} (hK_cont : Continuous K)
    (hK_bdd : IsBoundedMatrixKernel K) {f : X → Fin N → ℝ} (hf : Integrable f μ) :
    ∫ p : X × X, f p.1 ⬝ᵥ (K p *ᵥ f p.2) ∂(μ.prod μ) =
      ∫ x, ∫ y, f x ⬝ᵥ (K (x, y) *ᵥ f y) ∂μ ∂μ := by
  have hsf : SigmaFinite μ := sigmaFinite_of_separable_isLocallyFinite μ
  exact MeasureTheory.integral_prod _ (integrable_prod_kernel_quadForm hK_cont hK_bdd hf)

end QuadFormIntegrability

section QuadFormSliceIntegrability

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {N : ℕ}
  {μ : Measure X}

/-- For every `x : X`, the slice `y ↦ f x ⬝ᵥ (K (x, y) *ᵥ f y)` is `μ`-integrable when `K` is
continuous and bounded and `f` is `μ`-integrable on a Borel space. -/
theorem integrable_kernel_quadForm_right {K : X × X → Matrix (Fin N) (Fin N) ℝ}
    (hK_cont : Continuous K) (hK_bdd : IsBoundedMatrixKernel K)
    {f : X → Fin N → ℝ} (hf : Integrable f μ) (x : X) :
    Integrable (fun y ↦ f x ⬝ᵥ (K (x, y) *ᵥ f y)) μ := by
  obtain ⟨C, hC0, hC⟩ := hK_bdd.exists_nonneg_entry_bound
  have hsum :
      (fun y ↦ f x ⬝ᵥ (K (x, y) *ᵥ f y)) =
        fun y ↦ ∑ i : Fin N, ∑ j : Fin N, f x i * K (x, y) i j * f y j := by
    ext y
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  have hmeas : AEStronglyMeasurable (fun y ↦ f x ⬝ᵥ (K (x, y) *ᵥ f y)) μ := by
    rw [hsum]
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
    have hK_ij : AEStronglyMeasurable (fun y ↦ K (x, y) i j) μ :=
      ((hK_cont.comp (continuous_const.prodMk continuous_id)).matrix_elem i j).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun y ↦ f y j) μ :=
      (continuous_apply j).comp_aestronglyMeasurable hf.aestronglyMeasurable
    exact (aestronglyMeasurable_const.mul hK_ij).mul h2
  have hbound : Integrable (fun y ↦ ((N : ℝ) ^ 2 * C * ‖f x‖) * ‖f y‖) μ :=
    hf.norm.const_mul ((N : ℝ) ^ 2 * C * ‖f x‖)
  refine hbound.mono hmeas (Eventually.of_forall fun y ↦ ?_)
  have hle : |f x ⬝ᵥ (K (x, y) *ᵥ f y)| ≤ ((N : ℝ) ^ 2 * C) * ‖f x‖ * ‖f y‖ :=
    abs_dotProduct_mulVec_le_of_entry_bound hC0 (hC (x, y)) (f x) (f y)
  have hrhs_nonneg : 0 ≤ ((N : ℝ) ^ 2 * C * ‖f x‖) * ‖f y‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hC0) (norm_nonneg _)) (norm_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrhs_nonneg]
  simpa [mul_assoc] using hle

end QuadFormSliceIntegrability

section EuclideanBridge

/-- Equivalence between `IsIntegrallyPosDefContinuous` formulated on `Fin N → ℝ` and on
`EuclideanSpace ℝ (Fin N)`. -/
theorem isIntegrallyPosDefContinuous_iff_euclidean {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {N : ℕ} {μ : Measure X} {K : X × X → Matrix (Fin N) (Fin N) ℝ} :
    IsIntegrallyPosDefContinuous μ K ↔
      ∀ f : C(X, EuclideanSpace ℝ (Fin N)), Integrable f μ →
        0 ≤ ∫ x, ∫ y, f x ⬝ᵥ (K (x, y) *ᵥ f y) ∂μ ∂μ := by
  let e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] (Fin N → ℝ) := EuclideanSpace.equiv (Fin N) ℝ
  rw [isIntegrallyPosDefContinuous_iff]
  constructor
  · intro h f hf
    let g : C(X, Fin N → ℝ) := ⟨fun x ↦ e (f x), e.continuous.comp f.continuous⟩
    have hg : Integrable g μ := e.integrable_comp_iff.mpr hf
    exact h g hg
  · intro h g hg
    let f : C(X, EuclideanSpace ℝ (Fin N)) :=
      ⟨fun x ↦ e.symm (g x), e.symm.continuous.comp g.continuous⟩
    have hf : Integrable f μ := e.symm.integrable_comp_iff.mpr hg
    simpa [f, e] using h f hf

/-- Equivalence between `IsIntegrallyPosDefL1` formulated on `Fin N → ℝ` and on
`EuclideanSpace ℝ (Fin N)`. -/
theorem isIntegrallyPosDefL1_iff_euclidean {X : Type*} [MeasurableSpace X] {N : ℕ}
    {μ : Measure X} {K : X × X → Matrix (Fin N) (Fin N) ℝ} :
    IsIntegrallyPosDefL1 μ K ↔
      ∀ f : X → EuclideanSpace ℝ (Fin N), Integrable f μ →
        0 ≤ ∫ x, ∫ y, f x ⬝ᵥ (K (x, y) *ᵥ f y) ∂μ ∂μ := by
  let e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] (Fin N → ℝ) := EuclideanSpace.equiv (Fin N) ℝ
  rw [isIntegrallyPosDefL1_iff]
  constructor
  · intro h f hf
    exact h (fun x ↦ e (f x)) (e.integrable_comp_iff.mpr hf)
  · intro h g hg
    simpa [e] using h (fun x ↦ e.symm (g x)) (e.symm.integrable_comp_iff.mpr hg)

end EuclideanBridge

end Papers.arxiv_2403_18368
