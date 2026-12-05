module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kexiang Cao, Fangyang Zheng, "Streets-Tian
   Conjecture on Lie algebras with codimension $2$ abelian ideals", arXiv:2410.04791 (v1),
   https://arxiv.org/abs/2410.04791. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.BiInvariant
public import PaperLib.Geometry.Lie.ComplexProduct
public import PaperLib.Geometry.Lie.ComplexSubalgebra
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.BilinearForm.Complexification

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Hermitian Lie Algebras, Frames, and Structure Constants

Algebraic foundations of left-invariant Hermitian, Kähler, and Hermitian-symplectic structures on
finite-dimensional real Lie algebras, formalizing Section 2 (integrability, complexification,
unitary frames, structure equations, and unimodularity) of Kexiang Cao and Fangyang Zheng,
*"Streets-Tian Conjecture on Lie algebras with codimension $2$ abelian ideals"*
(`arXiv:2410.04791v1`) in Lean with standard axioms.

## Main declarations

- **Complex structures and `(1,0)` / `(0,1)` splittings**:
  `Papers.arxiv_2410_04791.isComplexLieStructure_iff_integrability`,
  `Papers.arxiv_2410_04791.iotaOneZero`, `Papers.arxiv_2410_04791.iotaZeroOne`,
  `Papers.arxiv_2410_04791.oneZeroEquiv`, `Papers.arxiv_2410_04791.finrank_oneZero_mul_two`.
- **Hermitian metrics, fundamental forms, and complex extensions**:
  `Papers.arxiv_2410_04791.IsHermitianMetric`, `Papers.arxiv_2410_04791.fundamentalForm`,
  `Papers.arxiv_2410_04791.gComplex`, `Papers.arxiv_2410_04791.IsKahlerMetric`,
  `Papers.arxiv_2410_04791.IsHermitianSymplecticMetric`,
  `Papers.arxiv_2410_04791.IsComplexTwoZeroForm`.
- **Frames, coframes, structure constants, and unimodularity**:
  `Papers.arxiv_2410_04791.IsFrame`, `Papers.arxiv_2410_04791.IsUnitaryFrame`,
  `Papers.arxiv_2410_04791.coframe`, `Papers.arxiv_2410_04791.conjCoframe`,
  `Papers.arxiv_2410_04791.structC`, `Papers.arxiv_2410_04791.structD`,
  `Papers.arxiv_2410_04791.chevalleyDerivOne_coframe`,
  `Papers.arxiv_2410_04791.isUnimodular_iff_sum_structC_add_structD_eq_zero`.

## Source correspondence

In `main.tex` (Section 2, lines 177–206):
- `\label{integrability}` (lines 185–191): `isComplexLieStructure_iff_integrability`,
  `isComplexLieStructure_iff_eigenspace_lie_closed`, `iotaOneZero`, `range_iotaOneZero`.
- `\label{CD}` (lines 192–198): `structC`, `structD`, `lie_frame_frame`, `lie_frame_conjFrame`.
- `\label{structure}` (lines 200–202): `chevalleyDerivOne_coframe`.
- `\label{unimodular}` (lines 203–206): `isUnimodular_iff_sum_structC_add_structD_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2410_04791

noncomputable section

/-! ### 1. Integrable Complex Structures and `(1,0)` / `(0,1)` Splittings -/

section ComplexStructure

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- For an almost complex structure $J$ on a real Lie algebra $L$ ($J^2 = -\mathrm{id}$),
integrability (`LinearMap.IsComplexLieStructure`) is equivalent to
$[x, y] - [J x, J y] + J [J x, y] + J [x, J y] = 0$ for all $x, y \in L$. -/
theorem isComplexLieStructure_iff_integrability (J : Module.End ℝ L) :
    LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J ↔
      J ∘ₗ J = -LinearMap.id ∧
        ∀ x y : L, ⁅x, y⁆ - ⁅J x, J y⁆ + J ⁅J x, y⁆ + J ⁅x, J y⁆ = 0 := by
  rw [LinearMap.isComplexLieStructure_iff]
  refine and_congr_right fun hJ2 ↦ ?_
  rw [LinearMap.ext_iff₂]
  refine forall₂_congr fun x y ↦ ?_
  rw [LinearMap.nijenhuisTorsion_of_comp_self_eq_neg_id _ hJ2]
  simp only [LieAlgebra.lieBracket_apply, LinearMap.zero_apply]
  have hneg : ⁅J x, J y⁆ - J ⁅J x, y⁆ - J ⁅x, J y⁆ - ⁅x, y⁆ =
      -(⁅x, y⁆ - ⁅J x, J y⁆ + J ⁅J x, y⁆ + J ⁅x, J y⁆) := by abel
  rw [hneg, neg_eq_zero]

/-- Integrability of $J : \mathrm{End}_{\mathbb{R}}(L)$ is equivalent to $J^2 = -\mathrm{id}$ and
closure of the $+i$-eigenspace $\mathfrak{g}^{1,0} \subseteq \mathbb{C} \otimes_{\mathbb{R}} L$
under the complexified Lie bracket. -/
theorem isComplexLieStructure_iff_eigenspace_lie_closed (J : Module.End ℝ L) :
    LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J ↔
      J ∘ₗ J = -LinearMap.id ∧
        ∀ u ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I,
          ∀ v ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I,
            ⁅u, v⁆ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I := by
  rw [LinearMap.isComplexLieStructure_iff]
  exact and_congr_right fun hJ2 ↦ LieAlgebra.nijenhuisTorsion_eq_zero_iff_eigenspace_lie_closed hJ2

/-- The $\mathbb{R}$-linear embedding $x \mapsto 1 \otimes x - i \otimes J x$ sending $L$ onto the
$(1,0)$-subspace $\mathfrak{g}^{1,0} \subseteq \mathbb{C} \otimes_{\mathbb{R}} L$. -/
def iotaOneZero (J : Module.End ℝ L) : L →ₗ[ℝ] ℂ ⊗[ℝ] L :=
  TensorProduct.mk ℝ ℂ L 1 - Complex.I • (TensorProduct.mk ℝ ℂ L 1 ∘ₗ J)

/-- Definitional unfolding of `iotaOneZero`. -/
theorem iotaOneZero_def (J : Module.End ℝ L) :
    iotaOneZero J = TensorProduct.mk ℝ ℂ L 1 - Complex.I • (TensorProduct.mk ℝ ℂ L 1 ∘ₗ J) := rfl

@[simp, grind =]
theorem iotaOneZero_apply (J : Module.End ℝ L) (x : L) :
    iotaOneZero J x = (1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] J x := by
  simp [iotaOneZero, TensorProduct.smul_tmul']

/-- The $\mathbb{R}$-linear embedding $x \mapsto 1 \otimes x + i \otimes J x$ sending $L$ onto the
$(0,1)$-subspace $\mathfrak{g}^{0,1} \subseteq \mathbb{C} \otimes_{\mathbb{R}} L$. -/
def iotaZeroOne (J : Module.End ℝ L) : L →ₗ[ℝ] ℂ ⊗[ℝ] L :=
  TensorProduct.mk ℝ ℂ L 1 + Complex.I • (TensorProduct.mk ℝ ℂ L 1 ∘ₗ J)

/-- Definitional unfolding of `iotaZeroOne`. -/
theorem iotaZeroOne_def (J : Module.End ℝ L) :
    iotaZeroOne J = TensorProduct.mk ℝ ℂ L 1 + Complex.I • (TensorProduct.mk ℝ ℂ L 1 ∘ₗ J) := rfl

@[simp, grind =]
theorem iotaZeroOne_apply (J : Module.End ℝ L) (x : L) :
    iotaZeroOne J x = (1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] J x := by
  simp [iotaZeroOne, TensorProduct.smul_tmul']

/-- Complex conjugation maps `iotaOneZero J x` to `iotaZeroOne J x`. -/
theorem tmulConj_iotaOneZero (J : Module.End ℝ L) (x : L) :
    TauCeti.tmulConj L (iotaOneZero J x) = iotaZeroOne J x := by
  simp [iotaOneZero_apply, iotaZeroOne_apply, Complex.conj_I, sub_eq_add_neg,
    TensorProduct.neg_tmul]

/-- Complex conjugation maps `iotaZeroOne J x` to `iotaOneZero J x`. -/
theorem tmulConj_iotaZeroOne (J : Module.End ℝ L) (x : L) :
    TauCeti.tmulConj L (iotaZeroOne J x) = iotaOneZero J x := by
  rw [← tmulConj_iotaOneZero, TauCeti.tmulConj_tmulConj]

/-- Sum of `iotaOneZero J x` and `iotaZeroOne J x` equals $2 (1 \otimes x)$. -/
theorem iotaOneZero_add_iotaZeroOne (J : Module.End ℝ L) (x : L) :
    iotaOneZero J x + iotaZeroOne J x = (2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] x) := by
  rw [iotaOneZero_apply, iotaZeroOne_apply, two_smul]; abel

/-- Difference of `iotaOneZero J x` and `iotaZeroOne J x` equals $-2i (1 \otimes J x)$. -/
theorem iotaOneZero_sub_iotaZeroOne (J : Module.End ℝ L) (x : L) :
    iotaOneZero J x - iotaZeroOne J x = (-2 * Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ] J x) := by
  rw [iotaOneZero_apply, iotaZeroOne_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  calc
    (1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] J x - ((1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] J x) =
        -(Complex.I ⊗ₜ[ℝ] J x + Complex.I ⊗ₜ[ℝ] J x) := by abel
    _ = -((Complex.I + Complex.I) ⊗ₜ[ℝ] J x) := by rw [TensorProduct.add_tmul]
    _ = (-2 * Complex.I) ⊗ₜ[ℝ] J x := by
      rw [← TensorProduct.neg_tmul]; congr 1; ring

/-- Real part of `iotaOneZero J x` recovers $x$. -/
theorem realPart_iotaOneZero (J : Module.End ℝ L) (x : L) :
    TauCeti.realPart L (iotaOneZero J x) = x := by
  simp [iotaOneZero_apply]

/-- Imaginary part of `iotaOneZero J x` equals $-J x$. -/
theorem imaginaryPart_iotaOneZero (J : Module.End ℝ L) (x : L) :
    TauCeti.imaginaryPart L (iotaOneZero J x) = -J x := by
  simp [iotaOneZero_apply]

/-- `iotaOneZero J` is injective for every endomorphism $J$. -/
theorem iotaOneZero_injective (J : Module.End ℝ L) : Function.Injective (iotaOneZero J) :=
  fun _ _ h ↦ by simpa using congrArg (TauCeti.realPart L) h

/-- When $J^2 = -\mathrm{id}$, `iotaOneZero J x` is a $+i$-eigenvector of $J_{\mathbb{C}}$. -/
theorem baseChange_iotaOneZero {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id) (x : L) :
    J.baseChange ℂ (iotaOneZero J x) = Complex.I • iotaOneZero J x := by
  have hJJ : J (J x) = -x := by simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 x
  rw [iotaOneZero_apply, map_sub, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hJJ,
    TensorProduct.tmul_neg, smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
    smul_eq_mul, smul_eq_mul, mul_one, Complex.I_mul_I, TensorProduct.neg_tmul]
  abel

/-- When $J^2 = -\mathrm{id}$, `iotaOneZero J` intertwines $J$ with multiplication by $i$. -/
theorem iotaOneZero_apply_J {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id) (x : L) :
    iotaOneZero J (J x) = Complex.I • iotaOneZero J x := by
  have hJJ : J (J x) = -x := by simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 x
  rw [iotaOneZero_apply, iotaOneZero_apply, hJJ, TensorProduct.tmul_neg, smul_sub,
    TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one,
    Complex.I_mul_I, TensorProduct.neg_tmul]
  abel

/-- When $J^2 = -\mathrm{id}$, `iotaZeroOne J` intertwines $J$ with multiplication by $-i$. -/
theorem iotaZeroOne_apply_J {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id) (x : L) :
    iotaZeroOne J (J x) = -Complex.I • iotaZeroOne J x := by
  rw [← tmulConj_iotaOneZero, iotaOneZero_apply_J hJ2, map_smulₛₗ, Complex.conj_I,
    tmulConj_iotaOneZero, neg_smul]

/-- Every `iotaOneZero J x` lies in $\mathfrak{g}^{1,0}$. -/
theorem iotaOneZero_mem_eigenspace {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id) (x : L) :
    iotaOneZero J x ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I :=
  Module.End.mem_eigenspace_iff.mpr (baseChange_iotaOneZero hJ2 x)

/-- Every `iotaZeroOne J x` lies in $\mathfrak{g}^{0,1}$. -/
theorem iotaZeroOne_mem_eigenspace {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id) (x : L) :
    iotaZeroOne J x ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) := by
  let J' := TauCeti.AlmostComplexStructure.mk J hJ2
  rw [iotaZeroOne_apply]
  exact (J'.one_tmul_add_I_tmul_mem_eigenspace_baseChange_neg_I_iff x (J x)).mpr rfl

/-- Helper characterizing membership in $\mathfrak{g}^{1,0}$ via `TauCeti.imaginaryPart`. -/
private lemma imaginaryPart_eq_neg_J_of_mem_eigenspace {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {u : ℂ ⊗[ℝ] L}
    (hu : u ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I) :
    TauCeti.imaginaryPart L u = -J (TauCeti.realPart L u) := by
  let J' := TauCeti.AlmostComplexStructure.mk J hJ2
  have h1 : (1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart L u + Complex.I ⊗ₜ[ℝ] TauCeti.imaginaryPart L u ∈
      Module.End.eigenspace (J'.toLinearMap.baseChange ℂ) Complex.I := by
    rwa [TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart L u]
  exact (J'.one_tmul_add_I_tmul_mem_eigenspace_baseChange_I_iff _ _).mp h1

/-- The image of `iotaOneZero J` is precisely the $+i$-eigenspace $\mathfrak{g}^{1,0}$ of
$J_{\mathbb{C}}$. -/
theorem range_iotaOneZero {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id) :
    LinearMap.range (iotaOneZero J) =
      (Module.End.eigenspace (J.baseChange ℂ) Complex.I).restrictScalars ℝ := by
  ext u
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ iotaOneZero_mem_eigenspace hJ2 x, fun hu ↦ ?_⟩
  rw [Submodule.restrictScalars_mem] at hu
  have hu' := imaginaryPart_eq_neg_J_of_mem_eigenspace hJ2 hu
  refine ⟨TauCeti.realPart L u, ?_⟩
  conv_rhs => rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart L u, hu']
  simp [iotaOneZero_apply, TensorProduct.tmul_neg, sub_eq_add_neg]

/-- Real-linear isomorphism $L \simeq_{\mathbb{R}} \mathfrak{g}^{1,0}$ given by `iotaOneZero J`
with inverse `TauCeti.realPart L`. -/
def oneZeroEquiv {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id) :
    L ≃ₗ[ℝ] (Module.End.eigenspace (J.baseChange ℂ) Complex.I).restrictScalars ℝ where
  toFun x := ⟨iotaOneZero J x, iotaOneZero_mem_eigenspace hJ2 x⟩
  map_add' x y := Subtype.ext (map_add (iotaOneZero J) x y)
  map_smul' r x := Subtype.ext (map_smul (iotaOneZero J) r x)
  invFun u := TauCeti.realPart L u.1
  left_inv x := realPart_iotaOneZero J x
  right_inv u := Subtype.ext <| by
    have hu' := imaginaryPart_eq_neg_J_of_mem_eigenspace hJ2 u.2
    conv_rhs => rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart L u.1, hu']
    simp [iotaOneZero_apply, TensorProduct.tmul_neg, sub_eq_add_neg]

/-- Every $u \in \mathfrak{g}^{1,0}$ equals `iotaOneZero J (TauCeti.realPart L u)`. -/
theorem eq_iotaOneZero_realPart {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {u : ℂ ⊗[ℝ] L} (hu : u ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I) :
    iotaOneZero J (TauCeti.realPart L u) = u :=
  congrArg Subtype.val ((oneZeroEquiv hJ2).right_inv ⟨u, hu⟩)

/-- Complex conjugation maps $\mathfrak{g}^{1,0}$ into $\mathfrak{g}^{0,1}$ and conversely. -/
theorem mem_eigenspace_neg_I_iff_tmulConj_mem {J : Module.End ℝ L} {u : ℂ ⊗[ℝ] L} :
    u ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) ↔
      TauCeti.tmulConj L u ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I := by
  simp only [Module.End.mem_eigenspace_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [TauCeti.tmulConj_baseChange, map_smulₛₗ, map_neg, Complex.conj_I, neg_neg] using
      congrArg (TauCeti.tmulConj L) h
  · simpa only [TauCeti.tmulConj_baseChange, map_smulₛₗ, Complex.conj_I,
      TauCeti.tmulConj_tmulConj] using congrArg (TauCeti.tmulConj L) h

/-- Direct sum decomposition $\mathbb{C} \otimes_{\mathbb{R}} L = \mathfrak{g}^{1,0} \oplus
\mathfrak{g}^{0,1}$ for any almost complex structure $J$ with $J^2 = -\mathrm{id}$. -/
theorem isCompl_oneZero_zeroOne {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id) :
    IsCompl (Module.End.eigenspace (J.baseChange ℂ) Complex.I)
      (Module.End.eigenspace (J.baseChange ℂ) (-Complex.I)) :=
  (TauCeti.AlmostComplexStructure.mk J hJ2).isCompl_eigenspace_baseChange_I_neg_I

/-- Real-part decomposition `1 ⊗ x = (1/2) iotaOneZero J x + (1/2) iotaZeroOne J x`. -/
theorem one_tmul_eq_half_iotaOneZero_add_iotaZeroOne (J : Module.End ℝ L) (x : L) :
    (1 : ℂ) ⊗ₜ[ℝ] x = (2 : ℂ)⁻¹ • iotaOneZero J x + (2 : ℂ)⁻¹ • iotaZeroOne J x := by
  rw [← smul_add, iotaOneZero_add_iotaZeroOne, smul_smul]; norm_num

/-- Decomposition of `1 ⊗ J x` into `(1,0)` and `(0,1)` vectors when $J^2 = -\mathrm{id}$. -/
theorem one_tmul_J_eq_half_I_iotaOneZero_sub_iotaZeroOne {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) (x : L) :
    (1 : ℂ) ⊗ₜ[ℝ] J x =
      ((2 : ℂ)⁻¹ * Complex.I) • iotaOneZero J x - ((2 : ℂ)⁻¹ * Complex.I) • iotaZeroOne J x := by
  rw [one_tmul_eq_half_iotaOneZero_add_iotaZeroOne J (J x), iotaOneZero_apply_J hJ2,
    iotaZeroOne_apply_J hJ2]
  module

/-- The real dimension of $L$ is twice the complex dimension of $\mathfrak{g}^{1,0}$. -/
theorem finrank_oneZero_mul_two [FiniteDimensional ℝ L] {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) :
    2 * Module.finrank ℂ (Module.End.eigenspace (J.baseChange ℂ) Complex.I) =
      Module.finrank ℝ L := by
  let W := Module.End.eigenspace (J.baseChange ℂ) Complex.I
  have hR : Module.finrank ℝ L = Module.finrank ℝ (W.restrictScalars ℝ) :=
    (oneZeroEquiv hJ2).finrank_eq
  have hC : 2 * Module.finrank ℂ W = Module.finrank ℝ W := by
    rw [← Complex.finrank_real_complex, Module.finrank_mul_finrank ℝ ℂ W]
  exact hC.trans hR.symm

end ComplexStructure

/-! ### 2. Hermitian Metrics, Fundamental Forms, Kähler and Hermitian-Symplectic Metrics -/

section HermitianMetrics

/-- A real bilinear form $g$ on a real vector space $V$ equipped with
$J \in \mathrm{End}_{\mathbb{R}}(V)$ is a *Hermitian metric* (compatible inner product) if $g$ is
symmetric, positive definite on nonzero vectors, and $J$-orthogonal ($g(J x, J y) = g(x, y)$). -/
def IsHermitianMetric {V : Type*} [AddCommGroup V] [Module ℝ V] (J : Module.End ℝ V)
    (g : LinearMap.BilinForm ℝ V) : Prop :=
  g.IsSymm ∧ (∀ x : V, x ≠ 0 → 0 < g x x) ∧ ∀ x y : V, g (J x) (J y) = g x y

/-- Definitional unfolding of `IsHermitianMetric`. -/
theorem isHermitianMetric_def {V : Type*} [AddCommGroup V] [Module ℝ V] (J : Module.End ℝ V)
    (g : LinearMap.BilinForm ℝ V) :
    IsHermitianMetric J g =
      (g.IsSymm ∧ (∀ x : V, x ≠ 0 → 0 < g x x) ∧ ∀ x y : V, g (J x) (J y) = g x y) := rfl

@[simp, grind =]
theorem isHermitianMetric_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {J : Module.End ℝ V}
    {g : LinearMap.BilinForm ℝ V} :
    IsHermitianMetric J g ↔
      g.IsSymm ∧ (∀ x : V, x ≠ 0 → 0 < g x x) ∧ ∀ x y : V, g (J x) (J y) = g x y := Iff.rfl

/-- Bridge from an `InnerProductSpace ℝ E` with $J$-isometric inner product to
`IsHermitianMetric J (innerₗ E)`. -/
theorem isHermitianMetric_innerₗ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : Module.End ℝ E} (hJ : ∀ x y : E, inner ℝ (J x) (J y) = inner ℝ x y) :
    IsHermitianMetric J (innerₗ E : LinearMap.BilinForm ℝ E) :=
  ⟨⟨fun x y ↦ real_inner_comm y x⟩, fun _ hx ↦ real_inner_self_pos.mpr hx, hJ⟩

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

namespace IsHermitianMetric

variable {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}

theorem isSymm (hg : IsHermitianMetric J g) : g.IsSymm := hg.1

theorem self_pos (hg : IsHermitianMetric J g) {x : L} (hx : x ≠ 0) : 0 < g x x := hg.2.1 x hx

theorem apply_J_J (hg : IsHermitianMetric J g) (x y : L) : g (J x) (J y) = g x y := hg.2.2 x y

theorem self_nonneg (hg : IsHermitianMetric J g) (x : L) : 0 ≤ g x x := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact le_of_lt (hg.self_pos hx)

theorem posDef (hg : IsHermitianMetric J g) : g.toQuadraticMap.PosDef :=
  fun _ hx ↦ hg.self_pos hx

theorem nondegenerate (hg : IsHermitianMetric J g) : g.Nondegenerate :=
  g.nondegenerate_of_anisotropic hg.posDef.anisotropic

theorem apply_J_left (hJ2 : J ∘ₗ J = -LinearMap.id) (hg : IsHermitianMetric J g) (x y : L) :
    g (J x) y = -g x (J y) :=
  (TauCeti.AlmostComplexStructure.mk J hJ2).bilinForm_apply_left_eq_neg_apply_right hg.apply_J_J x y

theorem apply_J_self (hJ2 : J ∘ₗ J = -LinearMap.id) (hg : IsHermitianMetric J g) (x : L) :
    g x (J x) = 0 :=
  (TauCeti.AlmostComplexStructure.mk J hJ2).bilinForm_apply_apply_self_eq_zero
    hg.isSymm hg.apply_J_J x

end IsHermitianMetric

/-- The $\mathbb{C}$-bilinear extension $g_{\mathbb{C}} : (\mathbb{C} \otimes_{\mathbb{R}} L) \to
(\mathbb{C} \otimes_{\mathbb{R}} L) \to \mathbb{C}$ of a real bilinear form $g$ on $L$. -/
def gComplex (g : LinearMap.BilinForm ℝ L) : LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] L) :=
  g.baseChange ℂ

/-- Definitional unfolding of `gComplex`. -/
theorem gComplex_def (g : LinearMap.BilinForm ℝ L) : gComplex g = g.baseChange ℂ := rfl

@[simp, grind =]
theorem gComplex_tmul (g : LinearMap.BilinForm ℝ L) (a b : ℂ) (x y : L) :
    gComplex g (a ⊗ₜ[ℝ] x) (b ⊗ₜ[ℝ] y) = (a * b) * (g x y : ℂ) := by
  simp only [gComplex, LinearMap.BilinForm.baseChange_tmul, Complex.real_smul]
  ring

@[simp]
theorem gComplex_tmulConj_tmulConj (g : LinearMap.BilinForm ℝ L) (u v : ℂ ⊗[ℝ] L) :
    gComplex g (TauCeti.tmulConj L u) (TauCeti.tmulConj L v) = star (gComplex g u v) :=
  g.baseChange_tmulConj_tmulConj u v

theorem gComplex_symm {g : LinearMap.BilinForm ℝ L} (hg : g.IsSymm) (u v : ℂ ⊗[ℝ] L) :
    gComplex g u v = gComplex g v u := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, hu₁, hu₂]
  | tmul a x =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ hv₁ hv₂ => simp only [map_add, LinearMap.add_apply, hv₁, hv₂]
    | tmul b y => rw [gComplex_tmul, gComplex_tmul, hg.eq x y, mul_comm a b]

/-- Relation between `g.sesqComplexification` and `gComplex`:
`g.sesqComplexification u v = gComplex g (tmulConj L u) v`. -/
theorem sesqComplexification_eq_gComplex_tmulConj (g : LinearMap.BilinForm ℝ L)
    (u v : ℂ ⊗[ℝ] L) :
    g.sesqComplexification u v = gComplex g (TauCeti.tmulConj L u) v :=
  g.sesqComplexification_apply u v

/-- For a Hermitian metric $g$ on $(L, J)$, $\mathfrak{g}^{1,0}$ is isotropic with respect to the
$\mathbb{C}$-bilinear extension `gComplex g`: $g_{\mathbb{C}}(u, v) = 0$ for
$u, v \in \mathfrak{g}^{1,0}$. -/
theorem gComplex_eq_zero_of_mem_oneZero {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (hg : IsHermitianMetric J g) {u v : ℂ ⊗[ℝ] L}
    (hu : u ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I)
    (hv : v ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I) :
    gComplex g u v = 0 := by
  have hpres : gComplex g (J.baseChange ℂ u) (J.baseChange ℂ v) = gComplex g u v :=
    LinearMap.BilinForm.baseChange_baseChange_baseChange hg.apply_J_J u v
  rw [Module.End.mem_eigenspace_iff.mp hu, Module.End.mem_eigenspace_iff.mp hv] at hpres
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, Complex.I_mul_I] at hpres
  have h2 : (-2 : ℂ) * gComplex g u v = 0 := by linear_combination hpres
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- For a Hermitian metric $g$ on $(L, J)$, $\mathfrak{g}^{0,1}$ is isotropic with respect to
`gComplex g`. -/
theorem gComplex_eq_zero_of_mem_zeroOne {J : Module.End ℝ L}
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g) {u v : ℂ ⊗[ℝ] L}
    (hu : u ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I))
    (hv : v ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I)) :
    gComplex g u v = 0 := by
  have hc := gComplex_eq_zero_of_mem_oneZero hg
    (mem_eigenspace_neg_I_iff_tmulConj_mem.mp hu)
    (mem_eigenspace_neg_I_iff_tmulConj_mem.mp hv)
  rw [gComplex_tmulConj_tmulConj, star_eq_zero] at hc
  exact hc

/-- Explicit evaluation of `gComplex g` on `(1,0)` and `(0,1)` images of real vectors:
$g_{\mathbb{C}}(x - iJx, y + iJy) = 2(g(x, y) - i g(J x, y))$. -/
theorem gComplex_iotaOneZero_iotaZeroOne {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g) (x y : L) :
    gComplex g (iotaOneZero J x) (iotaZeroOne J y) =
      (2 : ℂ) * ((g x y : ℂ) - Complex.I * (g (J x) y : ℂ)) := by
  rw [iotaOneZero_apply, iotaZeroOne_apply]
  simp only [map_sub, map_add, LinearMap.sub_apply, gComplex_tmul,
    one_mul, mul_one, Complex.I_mul_I, hg.apply_J_J x y, hg.apply_J_left hJ2 x y,
    Complex.ofReal_neg]
  ring

/-- The *fundamental (Kähler) $2$-form* $\omega(x, y) = g(J x, y)$ of $(J, g)$. -/
def fundamentalForm (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L) :
    LinearMap.BilinForm ℝ L :=
  g.compl₁₂ J LinearMap.id

/-- Definitional unfolding of `fundamentalForm`. -/
theorem fundamentalForm_def (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L) :
    fundamentalForm J g = g.compl₁₂ J LinearMap.id := rfl

@[simp, grind =]
theorem fundamentalForm_apply (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L) (x y : L) :
    fundamentalForm J g x y = g (J x) y := rfl

/-- When $J^2 = -\mathrm{id}$ and $g$ is Hermitian, `fundamentalForm J g` is alternating. -/
theorem isAlt_fundamentalForm {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g) :
    (fundamentalForm J g).IsAlt := fun x ↦ by
  rw [fundamentalForm_apply, hg.isSymm.eq, hg.apply_J_self hJ2]

/-- Evaluating `fundamentalForm J g` at $(x, J y)$ recovers $g(x, y)$. -/
theorem fundamentalForm_apply_J_right {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (hg : IsHermitianMetric J g) (x y : L) :
    fundamentalForm J g x (J y) = g x y := by
  rw [fundamentalForm_apply, hg.apply_J_J]

/-- When $J^2 = -\mathrm{id}$ and $g$ is Hermitian, `fundamentalForm J g` is $J$-invariant. -/
theorem fundamentalForm_apply_J_J {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g) (x y : L) :
    fundamentalForm J g (J x) (J y) = fundamentalForm J g x y := by
  have hJJ : J (J x) = -x := by simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 x
  rw [fundamentalForm_apply, hJJ, map_neg, LinearMap.neg_apply, ← hg.apply_J_left hJ2,
    fundamentalForm_apply]

/-- On a $(1,0)$-vector $u$ and any $w$, $\omega_{\mathbb{C}}(u, w) = i g_{\mathbb{C}}(u, w)$. -/
theorem fundamentalForm_baseChange_oneZero_left {J : Module.End ℝ L}
    {g : LinearMap.BilinForm ℝ L}
    {u w : ℂ ⊗[ℝ] L} (hu : u ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I) :
    (fundamentalForm J g).baseChange ℂ u w = Complex.I * gComplex g u w := by
  have h1 : ∀ z : ℂ ⊗[ℝ] L,
      (fundamentalForm J g).baseChange ℂ z w = g.baseChange ℂ (J.baseChange ℂ z) w := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add u₁ u₂ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, hu₁, hu₂]
    | tmul a x =>
      induction w using TensorProduct.inductionOn with
      | add w₁ w₂ hw₁ hw₂ => simp only [map_add, hw₁, hw₂]
      | tmul b y => simp [LinearMap.BilinForm.baseChange_tmul]
  rw [h1 u, Module.End.mem_eigenspace_iff.mp hu, map_smul, LinearMap.smul_apply, smul_eq_mul,
    gComplex_def]

/-- On two $(1,0)$-vectors, $\omega_{\mathbb{C}}$ vanishes. -/
theorem fundamentalForm_baseChange_oneZero_oneZero {J : Module.End ℝ L}
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g)
    {u v : ℂ ⊗[ℝ] L} (hu : u ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I)
    (hv : v ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I) :
    (fundamentalForm J g).baseChange ℂ u v = 0 := by
  rw [fundamentalForm_baseChange_oneZero_left hu,
    gComplex_eq_zero_of_mem_oneZero hg hu hv, mul_zero]

/-- When $J^2 = -\mathrm{id}$ and $g$ is Hermitian, `fundamentalForm J g` tames $J$. -/
theorem fundamentalForm_tames {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (hg : IsHermitianMetric J g) {x : L} (hx : x ≠ 0) :
    0 < fundamentalForm J g x (J x) := by
  rw [fundamentalForm_apply_J_right hg]
  exact hg.self_pos hx

/-- When $J^2 = -\mathrm{id}$ and $g$ is Hermitian, `fundamentalForm J g` is nondegenerate. -/
theorem nondegenerate_fundamentalForm {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g) :
    (fundamentalForm J g).Nondegenerate := by
  have halt := isAlt_fundamentalForm hJ2 hg
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft halt.isRefl).mpr fun x hx ↦ ?_
  by_contra hx0
  linarith [fundamentalForm_tames hg hx0, hx (J x)]

/-- The $(1,1)$-part $\Omega^{(1,1)}(x, y) = \frac{1}{2}(\Omega(x, y) + \Omega(J x, J y))$ of a
real bilinear form $\Omega$ with respect to $J$. -/
def oneOnePart (J : Module.End ℝ L) (Ω : LinearMap.BilinForm ℝ L) : LinearMap.BilinForm ℝ L :=
  (2⁻¹ : ℝ) • (Ω + Ω.compl₁₂ J J)

/-- Definitional unfolding of `oneOnePart`. -/
theorem oneOnePart_def (J : Module.End ℝ L) (Ω : LinearMap.BilinForm ℝ L) :
    oneOnePart J Ω = (2⁻¹ : ℝ) • (Ω + Ω.compl₁₂ J J) := rfl

@[simp, grind =]
theorem oneOnePart_apply (J : Module.End ℝ L) (Ω : LinearMap.BilinForm ℝ L) (x y : L) :
    oneOnePart J Ω x y = 2⁻¹ * (Ω x y + Ω (J x) (J y)) := by
  simp only [oneOnePart, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.compl₁₂_apply,
    smul_eq_mul]

/-- A real bilinear form $g$ is a *Kähler metric* on $(L, J)$ if $J$ is an integrable complex
structure, $g$ is a Hermitian metric, and `fundamentalForm J g` is a Lie $2$-cocycle
($d\omega = 0$). -/
def IsKahlerMetric (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L) : Prop :=
  LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J ∧
    IsHermitianMetric J g ∧ (fundamentalForm J g).IsLieTwoCocycle

/-- Definitional unfolding of `IsKahlerMetric`. -/
theorem isKahlerMetric_def (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L) :
    IsKahlerMetric J g =
      (LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J ∧
        IsHermitianMetric J g ∧ (fundamentalForm J g).IsLieTwoCocycle) := rfl

@[simp, grind =]
theorem isKahlerMetric_iff {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L} :
    IsKahlerMetric J g ↔
      LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J ∧
        IsHermitianMetric J g ∧ (fundamentalForm J g).IsLieTwoCocycle := Iff.rfl

/-- A real bilinear form $g$ is a *Hermitian-symplectic metric* on $(L, J)$ if $J$ is an
integrable complex structure, $g$ is a Hermitian metric, and there exists an alternating Lie
$2$-cocycle $\Omega$ on $L$ whose $(1,1)$-part is `fundamentalForm J g`. -/
def IsHermitianSymplecticMetric (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L) : Prop :=
  LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J ∧
    IsHermitianMetric J g ∧
    ∃ Ω : LinearMap.BilinForm ℝ L,
      Ω.IsAlt ∧ Ω.IsLieTwoCocycle ∧ oneOnePart J Ω = fundamentalForm J g

/-- Definitional unfolding of `IsHermitianSymplecticMetric`. -/
theorem isHermitianSymplecticMetric_def (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L) :
    IsHermitianSymplecticMetric J g =
      (LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J ∧
        IsHermitianMetric J g ∧
        ∃ Ω : LinearMap.BilinForm ℝ L,
          Ω.IsAlt ∧ Ω.IsLieTwoCocycle ∧ oneOnePart J Ω = fundamentalForm J g) := rfl

@[simp, grind =]
theorem isHermitianSymplecticMetric_iff {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L} :
    IsHermitianSymplecticMetric J g ↔
      LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J ∧
        IsHermitianMetric J g ∧
        ∃ Ω : LinearMap.BilinForm ℝ L,
          Ω.IsAlt ∧ Ω.IsLieTwoCocycle ∧ oneOnePart J Ω = fundamentalForm J g := Iff.rfl

/-- Every Kähler metric on $(L, J)$ is Hermitian-symplectic (with $\Omega = \omega$). -/
theorem IsKahlerMetric.isHermitianSymplecticMetric {J : Module.End ℝ L}
    {g : LinearMap.BilinForm ℝ L} (hK : IsKahlerMetric J g) :
    IsHermitianSymplecticMetric J g := by
  refine ⟨hK.1, hK.2.1, fundamentalForm J g, isAlt_fundamentalForm hK.1.1 hK.2.1, hK.2.2, ?_⟩
  ext x y
  rw [oneOnePart_apply, fundamentalForm_apply_J_J hK.1.1 hK.2.1]
  ring

/-- The symmetric metric $g_{\Omega}(x, y) = \frac{1}{2}(\Omega(x, J y) + \Omega(y, J x))$
associated to a taming $2$-form $\Omega$ on $(L, J)$. -/
def metricOfTamingForm (J : Module.End ℝ L) (Ω : LinearMap.BilinForm ℝ L) :
    LinearMap.BilinForm ℝ L :=
  (2⁻¹ : ℝ) • (Ω.compl₁₂ LinearMap.id J + Ω.flip.compl₁₂ J LinearMap.id)

@[simp, grind =]
theorem metricOfTamingForm_apply (J : Module.End ℝ L) (Ω : LinearMap.BilinForm ℝ L) (x y : L) :
    metricOfTamingForm J Ω x y = 2⁻¹ * (Ω x (J y) + Ω y (J x)) := rfl

/-- If $\Omega$ is an alternating $2$-form taming $J$ ($\Omega(x, Jx) > 0$ for $x \neq 0$), then
`metricOfTamingForm J Ω` is a Hermitian metric whose fundamental form equals `oneOnePart J Ω`. -/
theorem isHermitianMetric_metricOfTamingForm {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {Ω : LinearMap.BilinForm ℝ L} (hΩalt : Ω.IsAlt) (htame : ∀ x : L, x ≠ 0 → 0 < Ω x (J x)) :
    IsHermitianMetric J (metricOfTamingForm J Ω) ∧
      oneOnePart J Ω = fundamentalForm J (metricOfTamingForm J Ω) := by
  have hJJ : ∀ z : L, J (J z) = -z := fun z ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 z
  refine ⟨⟨⟨fun x y ↦ by simp only [metricOfTamingForm_apply]; ring⟩,
    fun x hx ↦ by
      rw [metricOfTamingForm_apply]
      linarith [htame x hx],
    fun x y ↦ by
      simp only [metricOfTamingForm_apply, hJJ, map_neg]
      rw [← hΩalt.neg_eq x (J y), ← hΩalt.neg_eq y (J x)]
      ring⟩, ?_⟩
  ext x y
  simp only [oneOnePart_apply, fundamentalForm_apply, metricOfTamingForm_apply, hJJ, map_neg]
  rw [← hΩalt.neg_eq y x, ← hΩalt.neg_eq (J y) (J x)]
  ring

/-- **Taming symplectic cocycle equivalence**: for an integrable complex structure $J$ on $L$,
$(L, J)$ admits a Hermitian-symplectic metric if and only if $L$ admits a symplectic Lie $2$-cocycle
$\Omega$ taming $J$ ($\Omega(x, J x) > 0$ for all $x \neq 0$). -/
theorem exists_isHermitianSymplecticMetric_iff_exists_taming_cocycle {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    (∃ g : LinearMap.BilinForm ℝ L, IsHermitianSymplecticMetric J g) ↔
      ∃ Ω : LinearMap.BilinForm ℝ L,
        Ω.IsAlt ∧ Ω.IsLieTwoCocycle ∧ Ω.Nondegenerate ∧ ∀ x : L, x ≠ 0 → 0 < Ω x (J x) := by
  have hJJ : ∀ z : L, J (J z) = -z := hJ.apply_apply
  refine ⟨?_, ?_⟩
  · rintro ⟨g, _, hg, Ω, hΩalt, hΩcoc, hΩpart⟩
    have htame : ∀ x : L, x ≠ 0 → 0 < Ω x (J x) := fun x hx ↦ by
      have h1 : oneOnePart J Ω x (J x) = fundamentalForm J g x (J x) :=
        congrFun (congrArg DFunLike.coe hΩpart) x ▸ rfl
      rw [oneOnePart_apply, hJJ, map_neg, ← hΩalt.neg_eq x (J x),
        fundamentalForm_apply_J_right hg] at h1
      have hpos := hg.self_pos hx
      linarith
    have hnd : Ω.Nondegenerate := by
      refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hΩalt.isRefl).mpr fun x hx ↦ ?_
      by_contra hx0
      linarith [htame x hx0, hx (J x)]
    exact ⟨Ω, hΩalt, hΩcoc, hnd, htame⟩
  · rintro ⟨Ω, hΩalt, hΩcoc, _, htame⟩
    obtain ⟨hg, hpart⟩ := isHermitianMetric_metricOfTamingForm hJ.1 hΩalt htame
    exact ⟨metricOfTamingForm J Ω, hJ, hg, Ω, hΩalt, hΩcoc, hpart⟩

/-- Complex conjugate $\overline{\alpha}(u, v) = \overline{\alpha(\bar{u}, \bar{v})}$ of a
$\mathbb{C}$-bilinear form $\alpha$ on $\mathbb{C} \otimes_{\mathbb{R}} L$. -/
def conjBilinForm (α : LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] L)) :
    LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] L) where
  toFun u :=
    { toFun := fun v ↦ star (α (TauCeti.tmulConj L u) (TauCeti.tmulConj L v))
      map_add' := fun _ _ ↦ by simp [map_add]
      map_smul' := fun _ _ ↦ by simp [map_smulₛₗ] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [map_add]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [map_smulₛₗ]

@[simp, grind =]
theorem conjBilinForm_apply (α : LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] L)) (u v : ℂ ⊗[ℝ] L) :
    conjBilinForm α u v = star (α (TauCeti.tmulConj L u) (TauCeti.tmulConj L v)) := rfl

/-- Real restriction `realRestrictBilinForm B x y = (B (1 ⊗ x) (1 ⊗ y)).re` of a
$\mathbb{C}$-bilinear form on $\mathbb{C} \otimes_{\mathbb{R}} L$. -/
def realRestrictBilinForm
    (B : LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] L)) :
    LinearMap.BilinForm ℝ L :=
  let ι : L →ₗ[ℝ] ℂ ⊗[ℝ] L := TensorProduct.mk ℝ ℂ L 1
  { toFun := fun x ↦ Complex.reLm.comp ((B (ι x)).restrictScalars ℝ ∘ₗ ι)
    map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
      change (B (ι (x₁ + x₂)) (ι y)).re = (B (ι x₁) (ι y)).re + (B (ι x₂) (ι y)).re
      rw [map_add, map_add, LinearMap.add_apply, Complex.add_re]
    map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
      change (B (ι (r • x)) (ι y)).re = r * (B (ι x) (ι y)).re
      have hsmul : ι (r • x) = (r : ℂ) • ι x := by
        calc
          ι (r • x) = r • ι x := map_smul ι r x
          _ = (r : ℂ) • ι x := (Complex.coe_smul r (ι x)).symm
      rw [hsmul, map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] }

@[simp]
theorem realRestrictBilinForm_apply
    (B : LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] L)) (x y : L) :
    realRestrictBilinForm B x y = (B ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y)).re := rfl

/-- Two $\mathbb{C}$-bilinear forms on $\mathbb{C} \otimes_{\mathbb{R}} L$ are equal if they agree
on all real pure tensors `(1 ⊗ x, 1 ⊗ y)`. -/
theorem complexBilinForm_ext_of_real
    {B₁ B₂ : LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] L)}
    (h : ∀ x y : L, B₁ ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y) =
      B₂ ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y)) :
    B₁ = B₂ := by
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hu₁, hu₂]
  | tmul a x =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ hv₁ hv₂ => rw [map_add, map_add, hv₁, hv₂]
    | tmul b y =>
      have hx : a ⊗ₜ[ℝ] x = a • ((1 : ℂ) ⊗ₜ[ℝ] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hy : b ⊗ₜ[ℝ] y = b • ((1 : ℂ) ⊗ₜ[ℝ] y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hx, hy]
      simp only [map_smul, LinearMap.smul_apply, h x y]

/-- A $\mathbb{C}$-bilinear form $\alpha$ on $\mathbb{C} \otimes_{\mathbb{R}} L$ is an alternating
*$(2,0)$-form* for $J$ if $\alpha$ is alternating and vanishes whenever its second (hence either)
argument lies in $\mathfrak{g}^{0,1}$. -/
def IsComplexTwoZeroForm (J : Module.End ℝ L) (α : LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] L)) : Prop :=
  α.IsAlt ∧ ∀ u v : ℂ ⊗[ℝ] L,
    v ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) → α u v = 0

/-- Definitional unfolding of `IsComplexTwoZeroForm`. -/
theorem isComplexTwoZeroForm_def (J : Module.End ℝ L) (α : LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] L)) :
    IsComplexTwoZeroForm J α =
      (α.IsAlt ∧ ∀ u v : ℂ ⊗[ℝ] L,
        v ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) → α u v = 0) := rfl

theorem IsComplexTwoZeroForm.apply_zeroOne_left {J : Module.End ℝ L}
    {α : LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] L)} (hα : IsComplexTwoZeroForm J α)
    {u v : ℂ ⊗[ℝ] L} (hu : u ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I)) :
    α u v = 0 := by
  rw [← hα.1.neg_eq v u, hα.2 v u hu, neg_zero]

/-- Base change of a real Lie $2$-cocycle to $\mathbb{C} \otimes_{\mathbb{R}} L$ is a
$\mathbb{C}$-Lie $2$-cocycle. -/
theorem isLieTwoCocycle_baseChange {Ω : LinearMap.BilinForm ℝ L} (hΩ : Ω.IsLieTwoCocycle) :
    (Ω.baseChange ℂ).IsLieTwoCocycle := by
  rw [LinearMap.BilinForm.isLieTwoCocycle_iff] at hΩ ⊢
  intro u v w
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [add_lie, lie_add, map_add, LinearMap.add_apply]
    linear_combination hu₁ + hu₂
  | tmul a x =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ hv₁ hv₂ =>
      simp only [add_lie, lie_add, map_add, LinearMap.add_apply]
      linear_combination hv₁ + hv₂
    | tmul b y =>
      induction w using TensorProduct.inductionOn with
      | add w₁ w₂ hw₁ hw₂ =>
        simp only [add_lie, lie_add, map_add, LinearMap.add_apply]
        linear_combination hw₁ + hw₂
      | tmul c z =>
        simp only [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.BilinForm.baseChange_tmul,
          Complex.real_smul]
        have hcC : (Ω ⁅x, y⁆ z : ℂ) + (Ω ⁅y, z⁆ x : ℂ) + (Ω ⁅z, x⁆ y : ℂ) = 0 := by
          exact_mod_cast hΩ x y z
        linear_combination (a * b * c) * hcC

/-- **Complex $(2,0)$-form equivalence**: for an integrable complex structure $J$ and Hermitian
metric $g$ on $L$, $g$ is Hermitian-symplectic if and only if there exists an alternating complex
$(2,0)$-form $\alpha$ on $\mathbb{C} \otimes_{\mathbb{R}} L$ such that
$\Omega_{\mathbb{C}} = \alpha + \omega_{\mathbb{C}} + \overline{\alpha}$ is a $\mathbb{C}$-Lie
$2$-cocycle on $\mathbb{C} \otimes_{\mathbb{R}} L$. -/
theorem isHermitianSymplecticMetric_iff_exists_complexTwoZeroForm
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g) :
    IsHermitianSymplecticMetric J g ↔
      ∃ α : LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] L),
        IsComplexTwoZeroForm J α ∧
          (α + (fundamentalForm J g).baseChange ℂ + conjBilinForm α).IsLieTwoCocycle := by
  have hJJ : ∀ z : L, J (J z) = -z := hJ.apply_apply
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, Ω, hΩalt, hΩcoc, hΩpart⟩
    let β : LinearMap.BilinForm ℝ L := Ω - fundamentalForm J g
    have hβalt : β.IsAlt := hΩalt.add (isAlt_fundamentalForm hJ.1 hg).neg
    have hβanti : ∀ x y : L, β (J x) (J y) = -β x y := fun x y ↦ by
      have hp : oneOnePart J Ω x y = fundamentalForm J g x y :=
        congrFun (congrArg DFunLike.coe hΩpart) x ▸ rfl
      rw [oneOnePart_apply] at hp
      change Ω (J x) (J y) - fundamentalForm J g (J x) (J y) = -(Ω x y - fundamentalForm J g x y)
      rw [fundamentalForm_apply_J_J hJ.1 hg]
      linarith
    let W10 := Module.End.eigenspace (J.baseChange ℂ) Complex.I
    let W01 := Module.End.eigenspace (J.baseChange ℂ) (-Complex.I)
    have hcompl := isCompl_oneZero_zeroOne hJ.1
    let p10 : ℂ ⊗[ℝ] L →ₗ[ℂ] ℂ ⊗[ℝ] L := W10.projection W01 hcompl
    let α : LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] L) := (β.baseChange ℂ).compl₁₂ p10 p10
    have hαalt : α.IsAlt := fun u ↦ by
      change β.baseChange ℂ (p10 u) (p10 u) = 0
      obtain ⟨a, b, ha⟩ := TauCeti.exists_one_tmul_add_I_tmul (p10 u)
      rw [ha]
      simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.baseChange_tmul,
        hβalt.self_eq_zero, Complex.real_smul, Complex.ofReal_zero]
      rw [← hβalt.neg_eq a b, Complex.ofReal_neg]
      ring
    have hα01 : ∀ u v, v ∈ W01 → α u v = 0 := by
      intro u v hv
      change β.baseChange ℂ (p10 u) (p10 v) = 0
      rw [Submodule.projection_apply_of_mem_right hcompl hv, map_zero]
    have hsum_eq : α + (fundamentalForm J g).baseChange ℂ + conjBilinForm α = Ω.baseChange ℂ := by
      have hp10_tmul : ∀ x : L, p10 ((1 : ℂ) ⊗ₜ[ℝ] x) = (2 : ℂ)⁻¹ • iotaOneZero J x := fun x ↦ by
        rw [one_tmul_eq_half_iotaOneZero_add_iotaZeroOne J x, map_add,
          Submodule.projection_apply_of_mem_left hcompl
            (Submodule.smul_mem _ _ (iotaOneZero_mem_eigenspace hJ.1 x)),
          Submodule.projection_apply_of_mem_right hcompl
            (Submodule.smul_mem _ _ (iotaZeroOne_mem_eigenspace hJ.1 x)),
          add_zero]
      refine complexBilinForm_ext_of_real fun x y ↦ ?_
      have hβJ_left : ∀ a b : L, β (J a) b = β a (J b) := fun a b ↦ by
        have h := hβanti a (J b)
        rw [hJJ b, map_neg] at h
        linarith
      have hαxy : α ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y) =
          (2 : ℂ)⁻¹ * ((β x y : ℂ) - Complex.I * (β (J x) y : ℂ)) := by
        change β.baseChange ℂ (p10 ((1 : ℂ) ⊗ₜ[ℝ] x)) (p10 ((1 : ℂ) ⊗ₜ[ℝ] y)) = _
        rw [hp10_tmul x, hp10_tmul y, iotaOneZero_apply, iotaOneZero_apply]
        simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
          LinearMap.BilinForm.baseChange_tmul, Complex.real_smul, one_mul, mul_one,
          Complex.I_mul_I, hβanti x y, hβJ_left x y, Complex.ofReal_neg]
        ring
      have hconj_xy : conjBilinForm α ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y) =
          (2 : ℂ)⁻¹ * ((β x y : ℂ) + Complex.I * (β (J x) y : ℂ)) := by
        rw [conjBilinForm_apply, TauCeti.tmulConj_tmul, TauCeti.tmulConj_tmul, map_one, hαxy]
        simp only [Complex.star_def, map_mul, map_inv₀, map_ofNat, map_sub,
          Complex.conj_ofReal, Complex.conj_I]
        ring
      simp only [LinearMap.add_apply, hαxy, hconj_xy, LinearMap.BilinForm.baseChange_tmul,
        one_mul, Complex.real_smul]
      have hβdef : (β x y : ℂ) + (fundamentalForm J g x y : ℂ) = (Ω x y : ℂ) := by
        change ((Ω x y - fundamentalForm J g x y : ℝ) : ℂ) + (fundamentalForm J g x y : ℂ) = _
        push_cast; ring
      linear_combination hβdef
    refine ⟨α, ⟨hαalt, hα01⟩, ?_⟩
    rw [hsum_eq]
    exact isLieTwoCocycle_baseChange hΩcoc
  · rintro ⟨α, hα, hcoc⟩
    let ΩC := α + (fundamentalForm J g).baseChange ℂ + conjBilinForm α
    let Ω : LinearMap.BilinForm ℝ L := realRestrictBilinForm ΩC
    have hΩC_real : ∀ x y : L, ΩC ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y) = (Ω x y : ℂ) := fun x y ↦ by
      have hconj : (starRingEnd ℂ) (ΩC ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y)) =
          ΩC ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y) := by
        simp only [ΩC, LinearMap.add_apply, conjBilinForm_apply, TauCeti.tmulConj_tmul, map_one,
          map_add, LinearMap.BilinForm.baseChange_tmul, one_mul, Complex.real_smul,
          Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, map_mul,
          Complex.conj_ofReal, map_one]
        ring
      have him : (ΩC ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y)).im = 0 :=
        Complex.conj_eq_iff_im.mp hconj
      apply Complex.ext
      · rw [Complex.ofReal_re]; exact (realRestrictBilinForm_apply ΩC x y).symm
      · rw [Complex.ofReal_im]; exact him
    have hΩalt : Ω.IsAlt := fun x ↦ by
      rw [show Ω x x = (ΩC ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] x)).re from
        realRestrictBilinForm_apply ΩC x x]
      have hωalt := isAlt_fundamentalForm hJ.1 hg x
      simp [ΩC, hα.1.self_eq_zero, LinearMap.BilinForm.baseChange_tmul, hωalt]
    have hΩcoc : Ω.IsLieTwoCocycle := by
      rw [LinearMap.BilinForm.isLieTwoCocycle_iff] at hcoc ⊢
      intro x y z
      have hc := hcoc ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y) ((1 : ℂ) ⊗ₜ[ℝ] z)
      change ΩC ⁅(1 : ℂ) ⊗ₜ[ℝ] x, (1 : ℂ) ⊗ₜ[ℝ] y⁆ ((1 : ℂ) ⊗ₜ[ℝ] z) +
          ΩC ⁅(1 : ℂ) ⊗ₜ[ℝ] y, (1 : ℂ) ⊗ₜ[ℝ] z⁆ ((1 : ℂ) ⊗ₜ[ℝ] x) +
          ΩC ⁅(1 : ℂ) ⊗ₜ[ℝ] z, (1 : ℂ) ⊗ₜ[ℝ] x⁆ ((1 : ℂ) ⊗ₜ[ℝ] y) = 0 at hc
      rw [LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
        LieAlgebra.ExtendScalars.bracket_tmul, one_mul, hΩC_real, hΩC_real, hΩC_real] at hc
      exact_mod_cast hc
    have hα_anti : ∀ x y : L,
        α ((1 : ℂ) ⊗ₜ[ℝ] J x) ((1 : ℂ) ⊗ₜ[ℝ] J y) = -α ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y) := by
      intro x y
      have h01x := iotaZeroOne_mem_eigenspace hJ.1 x
      have h01y := iotaZeroOne_mem_eigenspace hJ.1 y
      rw [one_tmul_J_eq_half_I_iotaOneZero_sub_iotaZeroOne hJ.1 x,
        one_tmul_J_eq_half_I_iotaOneZero_sub_iotaZeroOne hJ.1 y,
        one_tmul_eq_half_iotaOneZero_add_iotaZeroOne J x,
        one_tmul_eq_half_iotaOneZero_add_iotaZeroOne J y]
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hα.2 _ _ h01y, hα.apply_zeroOne_left h01x,
        mul_zero, add_zero, sub_zero]
      linear_combination ((4 : ℂ)⁻¹ * α (iotaOneZero J x) (iotaOneZero J y)) * Complex.I_mul_I
    have hΩpart : oneOnePart J Ω = fundamentalForm J g := by
      ext x y
      rw [oneOnePart_apply]
      have h1 : (Ω x y : ℂ) + (Ω (J x) (J y) : ℂ) = (2 : ℂ) * (fundamentalForm J g x y : ℂ) := by
        rw [← hΩC_real x y, ← hΩC_real (J x) (J y)]
        simp only [ΩC, LinearMap.add_apply, conjBilinForm_apply, TauCeti.tmulConj_tmul, map_one,
          hα_anti x y, LinearMap.BilinForm.baseChange_tmul, one_mul, Complex.real_smul,
          fundamentalForm_apply_J_J hJ.1 hg, star_neg]
        ring
      have hre := congrArg Complex.re h1
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero] at hre
      linarith
    exact ⟨hJ, hg, Ω, hΩalt, hΩcoc, hΩpart⟩

end HermitianMetrics

/-! ### 3. Frames, Dual Coframes, Structure Constants, Unimodularity, Chern Torsion, and Jacobi -/

section FramesAndStructure

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- A tuple `e : Fin n → ℂ ⊗[ℝ] L` is a *frame* of $(L, J)$ if $\{e_1, \dots, e_n\}$ is a
$\mathbb{C}$-basis of the $(1,0)$-subspace $\mathfrak{g}^{1,0} = \ker(J_{\mathbb{C}} - i)$. -/
def IsFrame {n : ℕ} (J : Module.End ℝ L) (e : Fin n → ℂ ⊗[ℝ] L) : Prop :=
  (∀ i : Fin n, e i ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I) ∧
    LinearIndependent ℂ e ∧
    Module.End.eigenspace (J.baseChange ℂ) Complex.I ≤ Submodule.span ℂ (Set.range e)

/-- Definitional unfolding of `IsFrame`. -/
theorem isFrame_def {n : ℕ} (J : Module.End ℝ L) (e : Fin n → ℂ ⊗[ℝ] L) :
    IsFrame J e =
      ((∀ i : Fin n, e i ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I) ∧
        LinearIndependent ℂ e ∧
        Module.End.eigenspace (J.baseChange ℂ) Complex.I ≤ Submodule.span ℂ (Set.range e)) := rfl

/-- A tuple `e : Fin n → ℂ ⊗[ℝ] L` is a *unitary frame* of $(L, J, g)$ if it is a frame of
$(L, J)$ satisfying $g_{\mathbb{C}}(e_i, \bar{e}_j) = \delta_{ij}$. -/
def IsUnitaryFrame {n : ℕ} (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L)
    (e : Fin n → ℂ ⊗[ℝ] L) : Prop :=
  IsFrame J e ∧ ∀ i j : Fin n,
    gComplex g (e i) (TauCeti.tmulConj L (e j)) = if i = j then 1 else 0

/-- Definitional unfolding of `IsUnitaryFrame`. -/
theorem isUnitaryFrame_def {n : ℕ} (J : Module.End ℝ L) (g : LinearMap.BilinForm ℝ L)
    (e : Fin n → ℂ ⊗[ℝ] L) :
    IsUnitaryFrame J g e =
      (IsFrame J e ∧ ∀ i j : Fin n,
        gComplex g (e i) (TauCeti.tmulConj L (e j)) = if i = j then 1 else 0) := rfl

theorem IsUnitaryFrame.isFrame {n : ℕ} {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsUnitaryFrame J g e) : IsFrame J e := he.1

theorem IsUnitaryFrame.gComplex_eq {n : ℕ} {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsUnitaryFrame J g e) (i j : Fin n) :
    gComplex g (e i) (TauCeti.tmulConj L (e j)) = if i = j then 1 else 0 := he.2 i j

/-- In a finite-dimensional space with `2 * n = Module.finrank ℝ L`, any $n$-tuple of vectors in
$\mathfrak{g}^{1,0}$ that is orthonormal with respect to $g_{\mathbb{C}}(\cdot, \overline{\cdot})$
is automatically linearly independent and spans $\mathfrak{g}^{1,0}$, hence a unitary frame. -/
theorem isUnitaryFrame_of_orthonormal [FiniteDimensional ℝ L] {n : ℕ} {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {g : LinearMap.BilinForm ℝ L}
    (hdim : 2 * n = Module.finrank ℝ L) {e : Fin n → ℂ ⊗[ℝ] L}
    (hmem : ∀ i : Fin n, e i ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I)
    (horth : ∀ i j : Fin n, gComplex g (e i) (TauCeti.tmulConj L (e j)) = if i = j then 1 else 0) :
    IsUnitaryFrame J g e := by
  have hli : LinearIndependent ℂ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hval := congrArg (fun z ↦ gComplex g z (TauCeti.tmulConj L (e i))) hc
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      map_zero, LinearMap.zero_apply] at hval
    exact hval
  have hle : Submodule.span ℂ (Set.range e) ≤ Module.End.eigenspace (J.baseChange ℂ) Complex.I :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hmem i)
  have hfin1 : Module.finrank ℂ (Module.End.eigenspace (J.baseChange ℂ) Complex.I) = n := by
    have h2 := finrank_oneZero_mul_two hJ2
    omega
  have hfin2 : Module.finrank ℂ (Submodule.span ℂ (Set.range e)) = n := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have heq : Submodule.span ℂ (Set.range e) = Module.End.eigenspace (J.baseChange ℂ) Complex.I :=
    Submodule.eq_of_le_of_finrank_eq hle (hfin2.trans hfin1.symm)
  exact ⟨⟨hmem, hli, heq.ge⟩, horth⟩

namespace IsFrame

variable {n : ℕ} {J : Module.End ℝ L} {e : Fin n → ℂ ⊗[ℝ] L}

theorem mem_oneZero (he : IsFrame J e) (i : Fin n) :
    e i ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I := he.1 i

theorem linearIndependent (he : IsFrame J e) : LinearIndependent ℂ e := he.2.1

theorem span_eq_oneZero (he : IsFrame J e) :
    Submodule.span ℂ (Set.range e) = Module.End.eigenspace (J.baseChange ℂ) Complex.I :=
  le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact he.mem_oneZero i)) he.2.2

/-- The $\mathbb{C}$-basis of $\mathfrak{g}^{1,0}$ determined by a frame `e`. -/
def oneZeroBasis (he : IsFrame J e) :
    Module.Basis (Fin n) ℂ (Module.End.eigenspace (J.baseChange ℂ) Complex.I) :=
  Module.Basis.mk
    (v := fun i ↦ ⟨e i, he.mem_oneZero i⟩)
    (he.linearIndependent.of_comp (Module.End.eigenspace (J.baseChange ℂ) Complex.I).subtype)
    (fun u _ ↦ by
      have hu : (u : ℂ ⊗[ℝ] L) ∈ Submodule.span ℂ (Set.range e) := he.2.2 u.2
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
      have hcu : ∑ i, c i • (⟨e i, he.mem_oneZero i⟩ :
          Module.End.eigenspace (J.baseChange ℂ) Complex.I) = u := by
        apply Subtype.ext
        simpa only [Submodule.coe_sum, SetLike.val_smul] using hc
      rw [← hcu]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

@[simp]
theorem oneZeroBasis_apply (he : IsFrame J e) (i : Fin n) :
    (he.oneZeroBasis i : ℂ ⊗[ℝ] L) = e i := by
  simp [oneZeroBasis]

/-- The conjugate frame `i ↦ TauCeti.tmulConj L (e i)` is $\mathbb{C}$-linearly independent. -/
theorem linearIndependent_conj (he : IsFrame J e) :
    LinearIndependent ℂ (fun i ↦ TauCeti.tmulConj L (e i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h1 : (∑ j, star (c j) • e j) = 0 := by
    have hconj := congrArg (TauCeti.tmulConj L) hc
    simp only [map_sum, map_smulₛₗ, TauCeti.tmulConj_tmulConj, map_zero] at hconj
    exact hconj
  have h2 := Fintype.linearIndependent_iff.mp he.linearIndependent _ h1 i
  exact star_eq_zero.mp (by simpa [Complex.star_def] using h2)

/-- The $\mathbb{C}$-basis of $\mathfrak{g}^{0,1}$ given by conjugates of a frame `e`. -/
def zeroOneBasis (he : IsFrame J e) :
    Module.Basis (Fin n) ℂ (Module.End.eigenspace (J.baseChange ℂ) (-Complex.I)) :=
  Module.Basis.mk
    (v := fun i ↦ ⟨TauCeti.tmulConj L (e i),
      mem_eigenspace_neg_I_iff_tmulConj_mem.mpr (by
        rw [TauCeti.tmulConj_tmulConj]; exact he.mem_oneZero i)⟩)
    (he.linearIndependent_conj.of_comp
      (Module.End.eigenspace (J.baseChange ℂ) (-Complex.I)).subtype)
    (fun u _ ↦ by
      have hu10 : TauCeti.tmulConj L u.1 ∈ Submodule.span ℂ (Set.range e) :=
        he.2.2 (mem_eigenspace_neg_I_iff_tmulConj_mem.mp u.2)
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu10
      have hc' : ∑ i, star (c i) • (⟨TauCeti.tmulConj L (e i),
          mem_eigenspace_neg_I_iff_tmulConj_mem.mpr (by
            rw [TauCeti.tmulConj_tmulConj]; exact he.mem_oneZero i)⟩ :
          Module.End.eigenspace (J.baseChange ℂ) (-Complex.I)) = u := by
        apply Subtype.ext
        have hconj := congrArg (TauCeti.tmulConj L) hc
        simp only [map_sum, map_smulₛₗ, TauCeti.tmulConj_tmulConj,
          Submodule.coe_sum, SetLike.val_smul] at hconj ⊢
        exact hconj
      rw [← hc']
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

@[simp]
theorem zeroOneBasis_apply (he : IsFrame J e) (i : Fin n) :
    (he.zeroOneBasis i : ℂ ⊗[ℝ] L) = TauCeti.tmulConj L (e i) := by
  simp [zeroOneBasis]

/-- The full $\mathbb{C}$-basis $\{e_1, \dots, e_n, \bar{e}_1, \dots, \bar{e}_n\}$ of
$\mathbb{C} \otimes_{\mathbb{R}} L$ indexed by `Fin n ⊕ Fin n`. -/
def fullBasis (hJ2 : J ∘ₗ J = -LinearMap.id) (he : IsFrame J e) :
    Module.Basis (Fin n ⊕ Fin n) ℂ (ℂ ⊗[ℝ] L) :=
  ((he.oneZeroBasis.prod he.zeroOneBasis).map
    (Submodule.prodEquivOfIsCompl _ _ (isCompl_oneZero_zeroOne hJ2)))

@[simp]
theorem fullBasis_inl (hJ2 : J ∘ₗ J = -LinearMap.id) (he : IsFrame J e) (i : Fin n) :
    he.fullBasis hJ2 (Sum.inl i) = e i := by
  simp [fullBasis, Module.Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']

@[simp]
theorem fullBasis_inr (hJ2 : J ∘ₗ J = -LinearMap.id) (he : IsFrame J e) (i : Fin n) :
    he.fullBasis hJ2 (Sum.inr i) = TauCeti.tmulConj L (e i) := by
  simp [fullBasis, Module.Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']

/-- Decomposition of any vector $u \in \mathbb{C} \otimes_{\mathbb{R}} L$ along a frame `e` and its
conjugate. -/
theorem sum_fullBasis_repr (hJ2 : J ∘ₗ J = -LinearMap.id) (he : IsFrame J e) (u : ℂ ⊗[ℝ] L) :
    (∑ i, (he.fullBasis hJ2).repr u (Sum.inl i) • e i) +
      (∑ i, (he.fullBasis hJ2).repr u (Sum.inr i) • TauCeti.tmulConj L (e i)) = u := by
  have h := (he.fullBasis hJ2).sum_repr u
  rw [Fintype.sum_sum_type] at h
  simpa only [fullBasis_inl, fullBasis_inr] using h

end IsFrame

/-- The dual $(1,0)$-coframe $\{\varphi_1, \dots, \varphi_n\}$ on
$\mathbb{C} \otimes_{\mathbb{R}} L$ associated to a frame `e` of $(L, J)$, extended by zero on
$\mathfrak{g}^{0,1}$ when $J^2 = -\mathrm{id}$. -/
def coframe {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i : Fin n) : (ℂ ⊗[ℝ] L) →ₗ[ℂ] ℂ :=
  (he.fullBasis hJ2).coord (Sum.inl i)

/-- The conjugate $(0,1)$-coframe $\{\bar{\varphi}_1, \dots, \bar{\varphi}_n\}$ on
$\mathbb{C} \otimes_{\mathbb{R}} L$, with
$\bar{\varphi}_i(u) = \overline{\varphi_i(\bar{u})}$. -/
def conjCoframe {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i : Fin n) : (ℂ ⊗[ℝ] L) →ₗ[ℂ] ℂ :=
  (he.fullBasis hJ2).coord (Sum.inr i)

@[simp]
theorem coframe_apply_frame {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i j : Fin n) :
    coframe hJ2 he i (e j) = if i = j then 1 else 0 := by
  rw [coframe, ← he.fullBasis_inl hJ2 j, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Sum.inl.inj h1) (Ne.symm h2)
  · exact absurd (congrArg Sum.inl h2.symm) h1
  · rfl

@[simp]
theorem coframe_apply_conjFrame {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i j : Fin n) :
    coframe hJ2 he i (TauCeti.tmulConj L (e j)) = 0 := by
  rw [coframe, ← he.fullBasis_inr hJ2 j, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  simp

@[simp]
theorem conjCoframe_apply_conjFrame {n : ℕ} {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i j : Fin n) :
    conjCoframe hJ2 he i (TauCeti.tmulConj L (e j)) = if i = j then 1 else 0 := by
  rw [conjCoframe, ← he.fullBasis_inr hJ2 j, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Sum.inr.inj h1) (Ne.symm h2)
  · exact absurd (congrArg Sum.inr h2.symm) h1
  · rfl

@[simp]
theorem conjCoframe_apply_frame {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i j : Fin n) :
    conjCoframe hJ2 he i (e j) = 0 := by
  rw [conjCoframe, ← he.fullBasis_inl hJ2 j, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  simp

/-- Conjugate symmetry $\bar{\varphi}_i(u) = \overline{\varphi_i(\bar{u})}$. -/
theorem conjCoframe_apply {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i : Fin n) (u : ℂ ⊗[ℝ] L) :
    conjCoframe hJ2 he i u = star (coframe hJ2 he i (TauCeti.tmulConj L u)) := by
  conv_lhs => rw [← he.sum_fullBasis_repr hJ2 u]
  conv_rhs => rw [← he.sum_fullBasis_repr hJ2 u]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, conjCoframe_apply_frame,
    conjCoframe_apply_conjFrame, coframe_apply_frame, coframe_apply_conjFrame,
    mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, map_smulₛₗ, Complex.star_def,
    starRingEnd_self_apply, TauCeti.tmulConj_tmulConj]

/-- Reconstruction of any vector $u \in \mathbb{C} \otimes_{\mathbb{R}} L$ using `coframe` and
`conjCoframe`. -/
theorem sum_coframe_add_conjCoframe {n : ℕ} {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (u : ℂ ⊗[ℝ] L) :
    (∑ i, coframe hJ2 he i u • e i) +
      (∑ i, conjCoframe hJ2 he i u • TauCeti.tmulConj L (e i)) = u :=
  he.sum_fullBasis_repr hJ2 u

/-- Reconstruction of a $(1,0)$-vector $u \in \mathfrak{g}^{1,0}$ along a frame `e`. -/
theorem sum_coframe_of_mem_oneZero {n : ℕ} {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) {u : ℂ ⊗[ℝ] L}
    (hu : u ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I) :
    ∑ i, coframe hJ2 he i u • e i = u := by
  have hu_span : u ∈ Submodule.span ℂ (Set.range e) := he.2.2 hu
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu_span
  simp only [map_sum, map_smul, smul_eq_mul, coframe_apply_frame, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- For a unitary frame `e` of $(L, J, g)$, `coframe` is represented by $g_{\mathbb{C}}$:
$\varphi_i(u) = g_{\mathbb{C}}(u, \bar{e}_i)$. -/
theorem IsUnitaryFrame.coframe_eq_gComplex {n : ℕ} {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsUnitaryFrame J g e) (i : Fin n) (u : ℂ ⊗[ℝ] L) :
    coframe hJ2 he.isFrame i u = gComplex g u (TauCeti.tmulConj L (e i)) := by
  conv_lhs => rw [← he.isFrame.sum_fullBasis_repr hJ2 u]
  conv_rhs => rw [← he.isFrame.sum_fullBasis_repr hJ2 u]
  have h01 : ∀ j : Fin n, gComplex g (TauCeti.tmulConj L (e j)) (TauCeti.tmulConj L (e i)) = 0 :=
    fun j ↦ gComplex_eq_zero_of_mem_zeroOne hg
      (mem_eigenspace_neg_I_iff_tmulConj_mem.mpr
        (by rw [TauCeti.tmulConj_tmulConj]; exact he.isFrame.mem_oneZero j))
      (mem_eigenspace_neg_I_iff_tmulConj_mem.mpr
        (by rw [TauCeti.tmulConj_tmulConj]; exact he.isFrame.mem_oneZero i))
  simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, coframe_apply_frame, coframe_apply_conjFrame,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const_zero, add_zero, he.gComplex_eq, h01]
  change (he.isFrame.fullBasis hJ2).repr u (Sum.inl i) =
    ∑ x : Fin n, if x = i then (he.isFrame.fullBasis hJ2).repr u (Sum.inl x) else 0
  rw [Finset.sum_ite_eq']
  exact (ite_eq_left (Finset.mem_univ i)).symm

/-- For a unitary frame `e` of $(L, J, g)$, the fundamental $2$-form $\omega_{\mathbb{C}}$ expands
as $\omega_{\mathbb{C}} = i \sum_m \varphi_m \wedge \bar{\varphi}_m$. -/
theorem IsUnitaryFrame.fundamentalForm_baseChange_eq {n : ℕ} {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsUnitaryFrame J g e) (u v : ℂ ⊗[ℝ] L) :
    (fundamentalForm J g).baseChange ℂ u v =
      Complex.I * ∑ m : Fin n,
        (coframe hJ2 he.isFrame m u * conjCoframe hJ2 he.isFrame m v -
         coframe hJ2 he.isFrame m v * conjCoframe hJ2 he.isFrame m u) := by
  have he_ω11 : ∀ a b : Fin n,
      (fundamentalForm J g).baseChange ℂ (e a) (e b) = 0 := fun a b ↦
    fundamentalForm_baseChange_oneZero_oneZero hg
      (he.isFrame.mem_oneZero a) (he.isFrame.mem_oneZero b)
  have he_ω10 : ∀ a b : Fin n,
      (fundamentalForm J g).baseChange ℂ (e a) (TauCeti.tmulConj L (e b)) =
        if a = b then Complex.I else 0 := fun a b ↦ by
    rw [fundamentalForm_baseChange_oneZero_left (he.isFrame.mem_oneZero a),
      he.gComplex_eq a b, mul_ite, mul_one, mul_zero]
  have he_ω01 : ∀ a b : Fin n,
      (fundamentalForm J g).baseChange ℂ (TauCeti.tmulConj L (e a)) (e b) =
        if b = a then -Complex.I else 0 := fun a b ↦ by
    have halt : ((fundamentalForm J g).baseChange ℂ).IsAlt := fun z ↦ by
      obtain ⟨c, d, hc⟩ := TauCeti.exists_one_tmul_add_I_tmul z
      rw [hc]
      have hfg := isAlt_fundamentalForm hJ2 hg
      simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.baseChange_tmul,
        hfg.self_eq_zero, Complex.real_smul, Complex.ofReal_zero]
      rw [← hfg.neg_eq c d, Complex.ofReal_neg]; ring
    rw [← halt.neg_eq (e b) (TauCeti.tmulConj L (e a)), he_ω10 b a]
    by_cases h : b = a
    · subst h; simp
    · simp [h]
  have he_ω00 : ∀ a b : Fin n,
      (fundamentalForm J g).baseChange ℂ (TauCeti.tmulConj L (e a)) (TauCeti.tmulConj L (e b)) =
        0 := fun a b ↦ by
    rw [LinearMap.BilinForm.baseChange_tmulConj_tmulConj, he_ω11 a b, map_zero]
  conv_lhs =>
    rw [← he.isFrame.sum_fullBasis_repr hJ2 u, ← he.isFrame.sum_fullBasis_repr hJ2 v]
  simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, he_ω11, he_ω00, mul_zero, Finset.sum_const_zero, zero_add,
    add_zero, he_ω10, he_ω01]
  simp only [mul_ite, mul_neg, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_ite_eq]
  have h1 : ∀ x : Fin n, (he.isFrame.fullBasis hJ2).repr u (Sum.inl x) =
      coframe hJ2 he.isFrame x u := fun _ ↦ rfl
  have h2 : ∀ x : Fin n, (he.isFrame.fullBasis hJ2).repr u (Sum.inr x) =
      conjCoframe hJ2 he.isFrame x u := fun _ ↦ rfl
  have h3 : ∀ x : Fin n, (he.isFrame.fullBasis hJ2).repr v (Sum.inl x) =
      coframe hJ2 he.isFrame x v := fun _ ↦ rfl
  have h4 : ∀ x : Fin n, (he.isFrame.fullBasis hJ2).repr v (Sum.inr x) =
      conjCoframe hJ2 he.isFrame x v := fun _ ↦ rfl
  simp only [h1, h2, h3, h4, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Structure constants $C^j_{ik} = \varphi_j([e_i, e_k])$ of a frame `e` of $(L, J)$.
Index order is `(j, i, k)` matching upper index $j$ and lower indices $i, k$. -/
def structC {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (j i k : Fin n) : ℂ :=
  coframe hJ2 he j ⁅e i, e k⁆

theorem structC_def {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (j i k : Fin n) :
    structC hJ2 he j i k = coframe hJ2 he j ⁅e i, e k⁆ := rfl

/-- Structure constants $D^j_{ik} = \bar{\varphi}_i([\bar{e}_j, e_k])$ of a frame `e` of $(L, J)$.
Index order is `(j, i, k)` matching upper index $j$ and lower indices $i, k$. -/
def structD {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (j i k : Fin n) : ℂ :=
  conjCoframe hJ2 he i ⁅TauCeti.tmulConj L (e j), e k⁆

theorem structD_def {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (j i k : Fin n) :
    structD hJ2 he j i k = conjCoframe hJ2 he i ⁅TauCeti.tmulConj L (e j), e k⁆ := rfl

theorem structC_skew {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (j i k : Fin n) :
    structC hJ2 he j k i = -structC hJ2 he j i k := by
  rw [structC, structC, ← lie_skew (e k) (e i), map_neg]

@[simp]
theorem structC_self {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (j i : Fin n) :
    structC hJ2 he j i i = 0 := by
  rw [structC, lie_self, map_zero]

/-- Bracket of two `(1,0)` frame elements for an integrable complex structure $J$:
$[e_i, e_k] = \sum_j C^j_{ik} e_j$. -/
theorem lie_frame_frame {n : ℕ} {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i k : Fin n) :
    ⁅e i, e k⁆ = ∑ j : Fin n, structC hJ.1 he j i k • e j := by
  have hmem : ⁅e i, e k⁆ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I :=
    (LieAlgebra.nijenhuisTorsion_eq_zero_iff_eigenspace_lie_closed hJ.1).mp hJ.2
      (e i) (he.mem_oneZero i) (e k) (he.mem_oneZero k)
  exact (sum_coframe_of_mem_oneZero hJ.1 he hmem).symm

/-- Bracket of two `(0,1)` conjugate frame elements for an integrable complex structure $J$:
$[\bar{e}_i, \bar{e}_k] = \sum_j \overline{C^j_{ik}} \bar{e}_j$. -/
theorem lie_conjFrame_conjFrame {n : ℕ} {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i k : Fin n) :
    ⁅TauCeti.tmulConj L (e i), TauCeti.tmulConj L (e k)⁆ =
      ∑ j : Fin n, star (structC hJ.1 he j i k) • TauCeti.tmulConj L (e j) := by
  rw [← LieAlgebra.tmulConj_lie, lie_frame_frame hJ he i k, map_sum]
  simp only [map_smulₛₗ, Complex.star_def]

/-- Mixed bracket $[e_i, \bar{e}_j] = \sum_k (\overline{D^i_{kj}} e_k - D^j_{ki} \bar{e}_k)$. -/
theorem lie_frame_conjFrame {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i j : Fin n) :
    ⁅e i, TauCeti.tmulConj L (e j)⁆ =
      ∑ k : Fin n,
        (star (structD hJ2 he i k j) • e k - structD hJ2 he j k i • TauCeti.tmulConj L (e k)) := by
  have h10 : ∀ k : Fin n, coframe hJ2 he k ⁅e i, TauCeti.tmulConj L (e j)⁆ =
      star (structD hJ2 he i k j) := fun k ↦ by
    calc
      coframe hJ2 he k ⁅e i, TauCeti.tmulConj L (e j)⁆
          = star (star (coframe hJ2 he k ⁅e i, TauCeti.tmulConj L (e j)⁆)) := (star_star _).symm
      _ = star (conjCoframe hJ2 he k (TauCeti.tmulConj L ⁅e i, TauCeti.tmulConj L (e j)⁆)) := by
            rw [conjCoframe_apply hJ2 he k, TauCeti.tmulConj_tmulConj]
      _ = star (conjCoframe hJ2 he k ⁅TauCeti.tmulConj L (e i), e j⁆) := by
            rw [LieAlgebra.tmulConj_lie, TauCeti.tmulConj_tmulConj]
      _ = star (structD hJ2 he i k j) := rfl
  have h01 : ∀ k : Fin n, conjCoframe hJ2 he k ⁅e i, TauCeti.tmulConj L (e j)⁆ =
      -structD hJ2 he j k i := fun k ↦ by
    rw [← lie_skew, map_neg, structD]
  conv_lhs => rw [← sum_coframe_add_conjCoframe hJ2 he ⁅e i, TauCeti.tmulConj L (e j)⁆]
  simp only [h10, h01, neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg,
    ← Finset.sum_sub_distrib]

/-- Mixed bracket $[\bar{e}_j, e_i] = \sum_k (D^j_{ki} \bar{e}_k - \overline{D^i_{kj}} e_k)$. -/
theorem lie_conjFrame_frame {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (j i : Fin n) :
    ⁅TauCeti.tmulConj L (e j), e i⁆ =
      ∑ k : Fin n,
        (structD hJ2 he j k i • TauCeti.tmulConj L (e k) - star (structD hJ2 he i k j) • e k) := by
  rw [← lie_skew (TauCeti.tmulConj L (e j)) (e i), lie_frame_conjFrame hJ2 he i j,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by abel

/-- **Maurer–Cartan structure equation** (`d φ_i`) for the dual coframe $\varphi_i$:
$-(\varphi_i([u, v]))$ expands in terms of $C^i_{jk}$ and $D^j_{ik}$. -/
theorem chevalleyDerivOne_coframe {n : ℕ} {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i : Fin n) (u v : ℂ ⊗[ℝ] L) :
    -coframe hJ.1 he i ⁅u, v⁆ =
      - (∑ j : Fin n, ∑ k : Fin n, (2 : ℂ)⁻¹ * structC hJ.1 he i j k *
          (coframe hJ.1 he j u * coframe hJ.1 he k v -
           coframe hJ.1 he j v * coframe hJ.1 he k u)) -
        ∑ j : Fin n, ∑ k : Fin n, star (structD hJ.1 he j i k) *
          (coframe hJ.1 he j u * conjCoframe hJ.1 he k v -
           coframe hJ.1 he j v * conjCoframe hJ.1 he k u) := by
  have he11 : ∀ a b : Fin n, coframe hJ.1 he i ⁅e a, e b⁆ = structC hJ.1 he i a b :=
    fun _ _ ↦ rfl
  have he10 : ∀ a b : Fin n,
      coframe hJ.1 he i ⁅e a, TauCeti.tmulConj L (e b)⁆ = star (structD hJ.1 he a i b) := by
    intro a b
    rw [lie_frame_conjFrame hJ.1 he a b, map_sum]
    simp only [map_sub, map_smul, smul_eq_mul, coframe_apply_frame, coframe_apply_conjFrame,
      mul_zero, sub_zero, mul_ite, mul_one]
    rw [Finset.sum_ite_eq]
    exact ite_eq_left (Finset.mem_univ i)
  have he01 : ∀ a b : Fin n,
      coframe hJ.1 he i ⁅TauCeti.tmulConj L (e a), e b⁆ = -star (structD hJ.1 he b i a) := by
    intro a b
    rw [← lie_skew, map_neg, he10 b a]
  have he00 : ∀ a b : Fin n,
      coframe hJ.1 he i ⁅TauCeti.tmulConj L (e a), TauCeti.tmulConj L (e b)⁆ = 0 := by
    intro a b
    rw [lie_conjFrame_conjFrame hJ he a b, map_sum]
    simp only [map_smul, smul_eq_mul, coframe_apply_conjFrame, mul_zero, Finset.sum_const_zero]
  have hL : coframe hJ.1 he i ⁅u, v⁆ =
      (∑ x : Fin n, ∑ y : Fin n,
        coframe hJ.1 he x u * coframe hJ.1 he y v * structC hJ.1 he i x y) +
      (∑ x : Fin n, ∑ y : Fin n,
        coframe hJ.1 he x u * conjCoframe hJ.1 he y v * star (structD hJ.1 he x i y)) -
      (∑ x : Fin n, ∑ y : Fin n,
        conjCoframe hJ.1 he x u * coframe hJ.1 he y v * star (structD hJ.1 he y i x)) := by
    conv_lhs =>
      rw [← sum_coframe_add_conjCoframe hJ.1 he u, ← sum_coframe_add_conjCoframe hJ.1 he v]
    simp only [add_lie, lie_add, sum_lie, lie_sum, smul_lie, lie_smul, map_add,
      map_sum, map_smul, smul_eq_mul, he11, he10, he01, he00, mul_zero, Finset.sum_const_zero,
      add_zero]
    have h1 : (∑ x : Fin n, coframe hJ.1 he x v *
          (∑ y : Fin n, coframe hJ.1 he y u * structC hJ.1 he i y x +
           ∑ y : Fin n, conjCoframe hJ.1 he y u * -star (structD hJ.1 he x i y))) =
        (∑ x : Fin n, ∑ y : Fin n,
          coframe hJ.1 he x u * coframe hJ.1 he y v * structC hJ.1 he i x y) -
        (∑ x : Fin n, ∑ y : Fin n,
          conjCoframe hJ.1 he x u * coframe hJ.1 he y v * star (structD hJ.1 he y i x)) := by
      simp only [Finset.sum_neg_distrib, mul_neg, ← sub_eq_add_neg, mul_sub]
      rw [Finset.sum_sub_distrib]
      congr 1
      · simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : (∑ x : Fin n, conjCoframe hJ.1 he x v *
          ∑ y : Fin n, coframe hJ.1 he y u * star (structD hJ.1 he y i x)) =
        ∑ x : Fin n, ∑ y : Fin n,
          coframe hJ.1 he x u * conjCoframe hJ.1 he y v * star (structD hJ.1 he x i y) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, h2]
    ring
  have hCsplit : ∑ x : Fin n, ∑ y : Fin n,
      coframe hJ.1 he x u * coframe hJ.1 he y v * structC hJ.1 he i x y =
      ∑ x : Fin n, ∑ y : Fin n, (2 : ℂ)⁻¹ * structC hJ.1 he i x y *
        (coframe hJ.1 he x u * coframe hJ.1 he y v -
         coframe hJ.1 he x v * coframe hJ.1 he y u) := by
    have hswap : ∑ x : Fin n, ∑ y : Fin n,
        (2 : ℂ)⁻¹ * structC hJ.1 he i x y * (coframe hJ.1 he x v * coframe hJ.1 he y u) =
        -(∑ x : Fin n, ∑ y : Fin n, (2 : ℂ)⁻¹ * structC hJ.1 he i x y *
          (coframe hJ.1 he x u * coframe hJ.1 he y v)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [structC_skew hJ.1 he i x y]
      ring
    simp only [mul_sub, Finset.sum_sub_distrib, hswap, sub_neg_eq_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  have hDsplit :
      (∑ x : Fin n, ∑ y : Fin n,
          coframe hJ.1 he x u * conjCoframe hJ.1 he y v * star (structD hJ.1 he x i y)) -
        (∑ x : Fin n, ∑ y : Fin n,
          conjCoframe hJ.1 he x u * coframe hJ.1 he y v * star (structD hJ.1 he y i x)) =
      ∑ x : Fin n, ∑ y : Fin n, star (structD hJ.1 he x i y) *
        (coframe hJ.1 he x u * conjCoframe hJ.1 he y v -
         coframe hJ.1 he x v * conjCoframe hJ.1 he y u) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x y ↦ conjCoframe hJ.1 he x u *
        coframe hJ.1 he y v * star (structD hJ.1 he y i x))]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  have hCsplit' :
      ∑ x : Fin n, ∑ y : Fin n,
          coframe hJ.1 he x u * coframe hJ.1 he y v * structC hJ.1 he i x y +
        ∑ x : Fin n, ∑ y : Fin n,
          coframe hJ.1 he x u * conjCoframe hJ.1 he y v * star (structD hJ.1 he x i y) -
        ∑ x : Fin n, ∑ y : Fin n,
          conjCoframe hJ.1 he x u * coframe hJ.1 he y v * star (structD hJ.1 he y i x) =
      (∑ x : Fin n, ∑ y : Fin n, (2 : ℂ)⁻¹ * structC hJ.1 he i x y *
        (coframe hJ.1 he x u * coframe hJ.1 he y v -
         coframe hJ.1 he x v * coframe hJ.1 he y u)) +
      (∑ x : Fin n, ∑ y : Fin n, star (structD hJ.1 he x i y) *
        (coframe hJ.1 he x u * conjCoframe hJ.1 he y v -
         coframe hJ.1 he x v * conjCoframe hJ.1 he y u)) := by
    rw [hCsplit, add_sub_assoc, hDsplit]
  rw [hL, hCsplit']
  ring


end FramesAndStructure

end
end Papers.arxiv_2410_04791
