module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palle E. T. Jorgensen, James Tian,
   "Operator-Valued Kernels, Machine Learning, and Dynamical Systems", arXiv:2405.09315,
   https://arxiv.org/abs/2405.09315. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.InnerProductSpace.Positive.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
public import Papers.arxiv_2405_09315.UniversalFactorization

/-!
# Aronszajn Inclusion and Non-Commutative Radon–Nikodym Theorem

Formalizes Section 3 of Palle E. T. Jorgensen and James Tian,
*Operator-Valued Kernels, Machine Learning, and Dynamical Systems* (`arXiv:2405.09315`):

1. **Scalar kernel Loewner order (`IsScalarKernelLe`) and Aronszajn's inclusion theorem
   (`aronszajnInclusion`, Theorem 3.1)**: for scalar-valued positive
   semidefinite kernels `K, L : Matrix S S ℂ` with `K ≤ L` (`(L - K).PosSemidef`), the RKHS
   `H_K` embeds contractively into `H_L` via `j : H_K →L[ℂ] H_L` satisfying `‖j‖ ≤ 1`,
   `j f = f` as functions `S → ℂ`, and `j^* L_s = K_s`.
2. **Scalar Radon–Nikodym derivative (`scalarRadonNikodymOp`, `existsUnique_scalarRadonNikodymOp`,
   Proposition 3.2, Eq. (3.1))**: `T = j j^* : H_L →L[ℂ] H_L` is
   the unique operator satisfying `0 ≤ T ≤ 1` and
   `⟪T^{1/2} L_s, T^{1/2} L_t⟫_{H_L} = K(s, t)` for all `s, t : S`.
3. **Operator-valued kernel Loewner order (`IsOpKernelLe`, `isOpKernelLe_iff_scalarKernel`,
   Definition 3.3, Eqs. (3.2)–(3.3))**:
   `K ≤ L` for operator-valued positive definite kernels `K, L : S → S → (H →L[ℂ] H)` is
   equivalent to `K̃ ≤ L̃` for their associated scalar kernels on `S × H`.
4. **Non-commutative Radon–Nikodym theorem (`opRadonNikodymOp`, `aronszajn_comp_factorOp`,
   `opKernelLe_tfae`, Theorem 3.4, Eqs. (3.4)–(3.5))**:
   equivalence of `K ≤ L`, existence and uniqueness of `0 ≤ T ≤ 1` on `H_{L̃}` satisfying
   `K(s, t) = V_L(s)^* T V_L(t)` (Eq. (3.4)), and existence of a linear isometry
   `U : H_{K̃} →ₗᵢ[ℂ] H_{L̃}` intertwining `V_K(t)` with `T^{1/2} V_L(t)`.

## Main declarations

- `Papers.arxiv_2405_09315.IsScalarKernelLe`: Loewner order `K ≤ L` on scalar kernels.
- `Papers.arxiv_2405_09315.aronszajnInclusion`: contractive inclusion `j : H_K →L[ℂ] H_L`
  (Theorem 3.1).
- `Papers.arxiv_2405_09315.scalarRadonNikodymOp`: scalar Radon–Nikodym derivative `T = j j^*`.
- `Papers.arxiv_2405_09315.existsUnique_scalarRadonNikodymOp`: uniqueness and square-root
  factorization `K(s, t) = ⟪T^{1/2} L_s, T^{1/2} L_t⟫` (Proposition 3.2).
- `Papers.arxiv_2405_09315.IsOpKernelLe`: Loewner order `K ≤ L` on operator-valued kernels
  (Definition 3.3).
- `Papers.arxiv_2405_09315.isOpKernelLe_iff_scalarKernel`: equivalence `K ≤ L ↔ K̃ ≤ L̃`
  (Eq. (3.3)).
- `Papers.arxiv_2405_09315.opRadonNikodymOp`: operator-valued Radon–Nikodym derivative on
  `KernelFactorSpace L`.
- `Papers.arxiv_2405_09315.aronszajn_comp_factorOp`: identity `j ∘ V_K(t) = T ∘ V_L(t)`.
- `Papers.arxiv_2405_09315.opKernelLe_tfae`: three-way equivalence characterizing `K ≤ L`
  (Theorem 3.4).
- `Papers.arxiv_2405_09315.exists_factorOp_ne_sqrt_factorOp`: counterexample demonstrating that
  literal equality `j (V_K(t) a) = T^{1/2} V_L(t) a` fails in general.

## Source correspondence

- `cp.tex`:
  - Theorem 3.1: `IsScalarKernelLe`, `aronszajnInclusion`,
    `norm_aronszajnInclusion_le`, `norm_aronszajnInclusion_apply_le`, `coe_aronszajnInclusion`,
    `adjoint_aronszajnInclusion_kerFun`.
  - Proposition 3.2 (Eq. (3.1)): `scalarRadonNikodymOp`,
    `existsUnique_scalarRadonNikodymOp`.
  - Definition 3.3 (Eqs. (3.2)–(3.3)): `IsOpKernelLe`,
    `isOpKernelLe_def`, `isOpKernelLe_iff`, `isOpKernelLe_iff_scalarKernel`.
  - Theorem 3.4 (Eqs. (3.4)–(3.5)): `opRadonNikodymOp`,
    `aronszajn_comp_factorOp`, `opKernelLe_tfae`, `exists_factorOp_ne_sqrt_factorOp`.

## Formalization Notes

- **Theorem 3.4, Eq. (3.5) (`cp.tex`,
  `arXiv:2405.09315v2`)**: Eq. (3.5) writes `V_K(t) = T^{1/2} V_L(t)`, where
  `V_K(t) : H → H_{K̃}` and `T^{1/2} V_L(t) : H → H_{L̃}` take values in distinct Hilbert spaces
  (`H_{K̃} ⊂ H_{L̃}`). Even after composing `V_K(t)` on the left with the canonical Aronszajn
  inclusion `j : H_{K̃} →L[ℂ] H_{L̃}`, the identity `j ∘ V_K(t) = T^{1/2} ∘ V_L(t)` does not
  hold in general: by Proposition 3.2, `T = j j^*` satisfies `j ∘ V_K(t) = T ∘ V_L(t)`
  (`aronszajn_comp_factorOp`), which disagrees with `T^{1/2} ∘ V_L(t)` whenever `T` is not an
  orthogonal projection (for instance, for `S = Fin 1`, `H = ℂ`, `L(0, 0) = 1`, and
  `K(0, 0) = 1/4`, we have `T = (1/4) • 1` and `T^{1/2} = (1/2) • 1`, formalized in
  `exists_factorOp_ne_sqrt_factorOp`). Since
  `V_K(s)^* V_K(t) = K(s, t) = (T^{1/2} V_L(s))^* (T^{1/2} V_L(t))`, Theorem 2.1
  instead supplies a canonical linear isometry `U : H_{K̃} →ₗᵢ[ℂ] H_{L̃}` (unitary onto
  `\overline{\mathrm{ran}}(T^{1/2})`) satisfying `U ∘ V_K(t) = T^{1/2} ∘ V_L(t)`
  (`opKernelLe_tfae`).
-/

public section

noncomputable section

open ComplexConjugate ContinuousLinearMap InnerProductSpace Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2405_09315

section ScalarAronszajn

universe u

variable {S : Type u}

/-- Scalar kernel Loewner order `K ≤ L` on `S × S`: `L - K` is positive semidefinite. -/
@[nolint defsWithUnderscore]
def IsScalarKernelLe (K L : Matrix S S ℂ) : Prop :=
  (L - K).PosSemidef

/-- Definitional unfolding of `IsScalarKernelLe`. -/
theorem isScalarKernelLe_def (K L : Matrix S S ℂ) :
    IsScalarKernelLe K L ↔ (L - K).PosSemidef :=
  Iff.rfl

@[simp, grind =]
theorem isScalarKernelLe_iff (K L : Matrix S S ℂ) :
    IsScalarKernelLe K L ↔ (L - K).PosSemidef :=
  Iff.rfl

local instance instFactPosSemidefOperator (M : Matrix S S ℂ) [hM : Fact M.PosSemidef] :
    Fact (TauCeti.positiveDefiniteKernelOperator M).PosSemidef :=
  ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hM.out⟩

private abbrev ScalarRKHS (M : Matrix S S ℂ) [Fact M.PosSemidef] : Type u :=
  RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator M)

private lemma inner_kerFun_scalar (M : Matrix S S ℂ) [Fact M.PosSemidef] (s t : S) :
    ⟪RKHS.kerFun (ScalarRKHS M) s 1, RKHS.kerFun (ScalarRKHS M) t 1⟫_ℂ = M s t := by
  rw [← RKHS.kernel_inner, RKHS.OfKernel.kernel_ofKernel,
    TauCeti.positiveDefiniteKernelOperator_apply (K := fun a b ↦ M a b),
    RCLike.inner_apply']
  simp only [mul_one]
  simpa using (Fact.out : M.PosSemidef).isHermitian.apply s t

private def scalarKerComb (M : Matrix S S ℂ) [Fact M.PosSemidef] :
    (S →₀ ℂ) →ₗ[ℂ] ScalarRKHS M :=
  Finsupp.linearCombination ℂ fun s : S ↦ RKHS.kerFun (ScalarRKHS M) s 1

private lemma denseRange_scalarKerComb (M : Matrix S S ℂ) [Fact M.PosSemidef] :
    DenseRange (scalarKerComb M) := by
  have hdense : Dense ((scalarKerComb M).range : Set (ScalarRKHS M)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
    have hker := RKHS.kerFun_dense (H := ScalarRKHS M)
    rw [← hker]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨s, z, rfl⟩
    have hz : RKHS.kerFun (ScalarRKHS M) s z = scalarKerComb M (Finsupp.single s z) := by
      have h1 : RKHS.kerFun (ScalarRKHS M) s z = z • RKHS.kerFun (ScalarRKHS M) s 1 := by
        rw [← map_smul]
        simp
      rw [h1, scalarKerComb, Finsupp.linearCombination_single]
    rw [hz]
    exact LinearMap.mem_range_self _ _
  exact hdense

private lemma norm_scalarKerComb_sq (M : Matrix S S ℂ) [Fact M.PosSemidef] (φ : S →₀ ℂ) :
    ‖scalarKerComb M φ‖ ^ 2 =
      (φ.sum fun s a ↦ φ.sum fun t b ↦ star a * M s t * b).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (⟪scalarKerComb M φ, scalarKerComb M φ⟫_ℂ).re =
    (φ.sum fun s a ↦ φ.sum fun t b ↦ star a * M s t * b).re
  congr 1
  simp only [scalarKerComb, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, inner_kerFun_scalar, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [starRingEnd_apply]
  ring

private lemma norm_scalarKerComb_le {K L : Matrix S S ℂ}
    [Fact K.PosSemidef] [Fact L.PosSemidef] (hKL : IsScalarKernelLe K L) (φ : S →₀ ℂ) :
    ‖scalarKerComb K φ‖ ≤ ‖scalarKerComb L φ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_scalarKerComb_sq K φ, norm_scalarKerComb_sq L φ, ← sub_nonneg, ← Complex.sub_re,
    ← Finsupp.sum_sub]
  have hdiff :
      (φ.sum fun s a ↦
        (φ.sum fun t b ↦ star a * L s t * b) - (φ.sum fun t b ↦ star a * K s t * b)) =
        φ.sum fun s a ↦ φ.sum fun t b ↦ star a * (L - K) s t * b := by
    refine Finsupp.sum_congr fun s _ ↦ ?_
    rw [← Finsupp.sum_sub]
    refine Finsupp.sum_congr fun t _ ↦ ?_
    simp only [Matrix.sub_apply]
    ring
  rw [hdiff]
  exact (RCLike.nonneg_iff.mp (hKL.2 φ)).1

private def aronszajnPreFunctional {K : Matrix S S ℂ} [Fact K.PosSemidef]
    (f : ScalarRKHS K) : (S →₀ ℂ) →ₗ[ℂ] ℂ where
  toFun φ := ⟪f, scalarKerComb K φ⟫_ℂ
  map_add' φ₁ φ₂ := by rw [map_add, inner_add_right]
  map_smul' c φ := by
    rw [map_smul, inner_smul_right]
    rfl

private lemma norm_aronszajnPreFunctional_le {K L : Matrix S S ℂ}
    [Fact K.PosSemidef] [Fact L.PosSemidef] (hKL : IsScalarKernelLe K L)
    (f : ScalarRKHS K) (φ : S →₀ ℂ) :
    ‖aronszajnPreFunctional f φ‖ ≤ ‖f‖ * ‖scalarKerComb L φ‖ := by
  calc ‖aronszajnPreFunctional f φ‖
      = ‖⟪f, scalarKerComb K φ⟫_ℂ‖ := rfl
    _ ≤ ‖f‖ * ‖scalarKerComb K φ‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
    _ ≤ ‖f‖ * ‖scalarKerComb L φ‖ :=
        mul_le_mul_of_nonneg_left (norm_scalarKerComb_le hKL φ) (norm_nonneg f)

private def aronszajnInclusionFun (K L : Matrix S S ℂ)
    [Fact K.PosSemidef] [Fact L.PosSemidef]
    (f : ScalarRKHS K) : ScalarRKHS L :=
  (InnerProductSpace.toDual ℂ (ScalarRKHS L)).symm
    ((aronszajnPreFunctional f).extendOfNorm (scalarKerComb L))

private lemma coe_aronszajnInclusionFun (K L : Matrix S S ℂ)
    [Fact K.PosSemidef] [Fact L.PosSemidef] (hKL : IsScalarKernelLe K L)
    (f : ScalarRKHS K) :
    ⇑(aronszajnInclusionFun K L f) = ⇑f := by
  ext s
  have hdense : DenseRange (scalarKerComb L) := denseRange_scalarKerComb L
  have hbound : ∃ C, ∀ φ, ‖aronszajnPreFunctional f φ‖ ≤ C * ‖scalarKerComb L φ‖ :=
    ⟨‖f‖, norm_aronszajnPreFunctional_le hKL f⟩
  let φ₀ : S →₀ ℂ := Finsupp.single s 1
  have hinner :
      ⟪aronszajnInclusionFun K L f, scalarKerComb L φ₀⟫_ℂ = aronszajnPreFunctional f φ₀ := by
    have hdual := LinearIsometryEquiv.apply_symm_apply
      (InnerProductSpace.toDual ℂ (ScalarRKHS L))
      ((aronszajnPreFunctional f).extendOfNorm (scalarKerComb L))
    have happ := DFunLike.congr_fun hdual (scalarKerComb L φ₀)
    simpa [aronszajnInclusionFun] using happ.trans (LinearMap.extendOfNorm_eq hdense hbound φ₀)
  have hL₀ : scalarKerComb L φ₀ = RKHS.kerFun (ScalarRKHS L) s 1 := by
    simp [φ₀, scalarKerComb]
  have hK₀ : scalarKerComb K φ₀ = RKHS.kerFun (ScalarRKHS K) s 1 := by
    simp [φ₀, scalarKerComb]
  rw [hL₀] at hinner
  change ⟪aronszajnInclusionFun K L f, RKHS.kerFun (ScalarRKHS L) s 1⟫_ℂ =
    ⟪f, scalarKerComb K φ₀⟫_ℂ at hinner
  rw [hK₀, RKHS.inner_kerFun, RKHS.inner_kerFun] at hinner
  simp only [RCLike.inner_apply', mul_one] at hinner
  exact (starRingEnd ℂ).injective hinner

private lemma norm_aronszajnInclusionFun_le (K L : Matrix S S ℂ)
    [Fact K.PosSemidef] [Fact L.PosSemidef] (hKL : IsScalarKernelLe K L)
    (f : ScalarRKHS K) :
    ‖aronszajnInclusionFun K L f‖ ≤ ‖f‖ := by
  have hdense : DenseRange (scalarKerComb L) := denseRange_scalarKerComb L
  rw [aronszajnInclusionFun, LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x ↦ ?_
  exact LinearMap.norm_extendOfNorm_apply_le hdense ‖f‖ (norm_aronszajnPreFunctional_le hKL f) x

/-- **Aronszajn's inclusion theorem** (Theorem 3.1): if `K ≤ L` for scalar
positive semidefinite kernels `K, L : Matrix S S ℂ`, then `H_K` embeds contractively into `H_L`
as a reproducing kernel Hilbert space of functions on `S`. -/
@[nolint defsWithUnderscore]
def aronszajnInclusion (K L : Matrix S S ℂ)
    [Fact K.PosSemidef] [Fact L.PosSemidef] (hKL : IsScalarKernelLe K L) :
    RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator K) →L[ℂ]
      RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator L) :=
  LinearMap.mkContinuous
    { toFun := aronszajnInclusionFun K L
      map_add' := fun f₁ f₂ ↦ RKHS.ext fun s ↦ by
        have h1 := congrFun (coe_aronszajnInclusionFun K L hKL (f₁ + f₂)) s
        have h2 := congrFun (coe_aronszajnInclusionFun K L hKL f₁) s
        have h3 := congrFun (coe_aronszajnInclusionFun K L hKL f₂) s
        simp [h1, h2, h3]
      map_smul' := fun c f ↦ RKHS.ext fun s ↦ by
        have h1 := congrFun (coe_aronszajnInclusionFun K L hKL (c • f)) s
        have h2 := congrFun (coe_aronszajnInclusionFun K L hKL f) s
        simp [h1, h2] }
    1 fun f ↦ by
      simpa [one_mul] using norm_aronszajnInclusionFun_le K L hKL f

/-- The Aronszajn inclusion operator is a contraction (`‖j‖ ≤ 1`). -/
theorem norm_aronszajnInclusion_le (K L : Matrix S S ℂ)
    [Fact K.PosSemidef] [Fact L.PosSemidef] (hKL : IsScalarKernelLe K L) :
    ‖aronszajnInclusion K L hKL‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Contractive norm bound `‖j f‖_{H_L} ≤ ‖f‖_{H_K}` (Theorem 3.1). -/
theorem norm_aronszajnInclusion_apply_le (K L : Matrix S S ℂ)
    [Fact K.PosSemidef] [Fact L.PosSemidef] (hKL : IsScalarKernelLe K L)
    (f : RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator K)) :
    ‖aronszajnInclusion K L hKL f‖ ≤ ‖f‖ :=
  norm_aronszajnInclusionFun_le K L hKL f

/-- Set-theoretic function inclusion `H_K ⊂ H_L`: `j f` and `f` define the exact same function
`S → ℂ` (Theorem 3.1). -/
@[simp]
theorem coe_aronszajnInclusion (K L : Matrix S S ℂ)
    [Fact K.PosSemidef] [Fact L.PosSemidef] (hKL : IsScalarKernelLe K L)
    (f : RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator K)) :
    ⇑(aronszajnInclusion K L hKL f) = ⇑f :=
  coe_aronszajnInclusionFun K L hKL f

/-- The adjoint of the Aronszajn inclusion maps reproducing kernel functions `L_s` to `K_s`:
`j^* L_s = K_s`. -/
@[simp]
theorem adjoint_aronszajnInclusion_kerFun (K L : Matrix S S ℂ)
    [Fact K.PosSemidef] [Fact L.PosSemidef] (hKL : IsScalarKernelLe K L) (s : S) :
    (aronszajnInclusion K L hKL).adjoint
        (RKHS.kerFun (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator L)) s 1) =
      RKHS.kerFun (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator K)) s 1 := by
  refine ext_inner_left ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, RKHS.inner_kerFun, RKHS.inner_kerFun,
    coe_aronszajnInclusion]

/-- Scalar Radon–Nikodym derivative operator `T = j j^* : H_L →L[ℂ] H_L` associated with
`K ≤ L` (Proposition 3.2). -/
@[nolint defsWithUnderscore]
def scalarRadonNikodymOp (K L : Matrix S S ℂ)
    [Fact K.PosSemidef] [Fact L.PosSemidef] (hKL : IsScalarKernelLe K L) :
    RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator L) →L[ℂ]
      RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator L) :=
  (aronszajnInclusion K L hKL).comp (aronszajnInclusion K L hKL).adjoint

/-- Definitional unfolding of `scalarRadonNikodymOp`. -/
theorem scalarRadonNikodymOp_def (K L : Matrix S S ℂ)
    [Fact K.PosSemidef] [Fact L.PosSemidef] (hKL : IsScalarKernelLe K L) :
    scalarRadonNikodymOp K L hKL =
      (aronszajnInclusion K L hKL).comp (aronszajnInclusion K L hKL).adjoint := by
  rfl

/-- **Scalar Radon–Nikodym theorem** (Proposition 3.2, Eq. (3.1)):
if `K ≤ L` for scalar positive semidefinite kernels `K, L : Matrix S S ℂ`, there exists a unique
operator `T : H_L →L[ℂ] H_L` with `0 ≤ T ≤ 1` such that
`K(s, t) = ⟪T^{1/2} L_s, T^{1/2} L_t⟫_{H_L}` for all `s, t : S`. -/
theorem existsUnique_scalarRadonNikodymOp (K L : Matrix S S ℂ)
    [hK : Fact K.PosSemidef] [Fact L.PosSemidef] (hKL : IsScalarKernelLe K L) :
    ∃! T : RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator L) →L[ℂ]
        RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator L),
      0 ≤ T ∧ T ≤ 1 ∧
        ∀ s t : S,
          ⟪CFC.sqrt T
              (RKHS.kerFun (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator L)) s 1),
            CFC.sqrt T
              (RKHS.kerFun (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator L)) t 1)⟫_ℂ =
            K s t := by
  let j := aronszajnInclusion K L hKL
  let T₀ := scalarRadonNikodymOp K L hKL
  have hT₀_nonneg : 0 ≤ T₀ :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_self_comp_adjoint j)
  have hT₀_le_one : T₀ ≤ 1 :=
    (ContinuousLinearMap.self_comp_adjoint_le_one_iff j).mpr (norm_aronszajnInclusion_le K L hKL)
  have hsqrt_eq (T : ScalarRKHS L →L[ℂ] ScalarRKHS L) (hT : 0 ≤ T) (s t : S) :
      ⟪CFC.sqrt T (RKHS.kerFun (ScalarRKHS L) s 1),
        CFC.sqrt T (RKHS.kerFun (ScalarRKHS L) t 1)⟫_ℂ =
        ⟪RKHS.kerFun (ScalarRKHS L) s 1, T (RKHS.kerFun (ScalarRKHS L) t 1)⟫_ℂ := by
    have hsqrt_sa : IsSelfAdjoint (CFC.sqrt T) := (CFC.sqrt_nonneg T).isSelfAdjoint
    have hsqrt_sq : (CFC.sqrt T).comp (CFC.sqrt T) = T := CFC.sqrt_mul_sqrt_self T hT
    rw [← ContinuousLinearMap.adjoint_inner_right, hsqrt_sa.adjoint_eq,
      ← ContinuousLinearMap.comp_apply, hsqrt_sq]
  have hT₀_ker (s t : S) :
      ⟪CFC.sqrt T₀ (RKHS.kerFun (ScalarRKHS L) s 1),
        CFC.sqrt T₀ (RKHS.kerFun (ScalarRKHS L) t 1)⟫_ℂ = K s t := by
    rw [hsqrt_eq T₀ hT₀_nonneg s t]
    simp only [T₀, scalarRadonNikodymOp, ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_aronszajnInclusion_kerFun,
      adjoint_aronszajnInclusion_kerFun, inner_kerFun_scalar]
  refine ⟨T₀, ⟨hT₀_nonneg, hT₀_le_one, hT₀_ker⟩, fun T ⟨hT_nonneg, _, hT_ker⟩ ↦ ?_⟩
  have hdense :
      Dense (Submodule.span ℂ
        {RKHS.kerFun (ScalarRKHS L) x z | (x : S) (z : ℂ)} : Set (ScalarRKHS L)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (RKHS.kerFun_dense (H := ScalarRKHS L))
  have h_ker_inner (s t : S) :
      ⟪RKHS.kerFun (ScalarRKHS L) s 1, T (RKHS.kerFun (ScalarRKHS L) t 1)⟫_ℂ =
        ⟪RKHS.kerFun (ScalarRKHS L) s 1, T₀ (RKHS.kerFun (ScalarRKHS L) t 1)⟫_ℂ := by
    rw [← hsqrt_eq T hT_nonneg s t, ← hsqrt_eq T₀ hT₀_nonneg s t, hT_ker s t, hT₀_ker s t]
  have h_ker_right (s : S) (y : ScalarRKHS L) :
      ⟪RKHS.kerFun (ScalarRKHS L) s 1, T y⟫_ℂ = ⟪RKHS.kerFun (ScalarRKHS L) s 1, T₀ y⟫_ℂ := by
    have hclm :
        ((innerSL ℂ (RKHS.kerFun (ScalarRKHS L) s 1)).comp T) =
          ((innerSL ℂ (RKHS.kerFun (ScalarRKHS L) s 1)).comp T₀) := by
      refine ContinuousLinearMap.ext_on hdense ?_
      rintro _ ⟨t, z, rfl⟩
      have hz : RKHS.kerFun (ScalarRKHS L) t z = z • RKHS.kerFun (ScalarRKHS L) t 1 := by
        rw [← map_smul]
        simp
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hz, map_smul,
        h_ker_inner s t]
    exact DFunLike.congr_fun hclm y
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  have hclm : ((innerSL ℂ).flip (T y)) = ((innerSL ℂ).flip (T₀ y)) := by
    refine ContinuousLinearMap.ext_on hdense ?_
    rintro _ ⟨s, z, rfl⟩
    have hz : RKHS.kerFun (ScalarRKHS L) s z = z • RKHS.kerFun (ScalarRKHS L) s 1 := by
      rw [← map_smul]
      simp
    simp only [ContinuousLinearMap.flip_apply, innerSL_apply_apply, hz, inner_smul_left,
      h_ker_right s y]
  exact DFunLike.congr_fun hclm x

end ScalarAronszajn

section OpRadonNikodym

universe u v

variable {S : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Operator-valued kernel Loewner order `K ≤ L` (Definition 3.3,
Eq. (3.2)). -/
@[nolint defsWithUnderscore]
def IsOpKernelLe (K L : S → S → (H →L[ℂ] H)) : Prop :=
  ∀ (n : ℕ) (s : Fin n → S) (a : Fin n → H),
    (∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ).re ≤
      (∑ i : Fin n, ∑ j : Fin n, ⟪a i, L (s i) (s j) (a j)⟫_ℂ).re

omit [CompleteSpace H] in
/-- Definitional unfolding of `IsOpKernelLe`. -/
theorem isOpKernelLe_def (K L : S → S → (H →L[ℂ] H)) :
    IsOpKernelLe K L ↔
      ∀ (n : ℕ) (s : Fin n → S) (a : Fin n → H),
        (∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ).re ≤
          (∑ i : Fin n, ∑ j : Fin n, ⟪a i, L (s i) (s j) (a j)⟫_ℂ).re :=
  Iff.rfl

omit [CompleteSpace H] in
@[simp, grind =]
theorem isOpKernelLe_iff (K L : S → S → (H →L[ℂ] H)) :
    IsOpKernelLe K L ↔
      ∀ (n : ℕ) (s : Fin n → S) (a : Fin n → H),
        (∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ).re ≤
          (∑ i : Fin n, ∑ j : Fin n, ⟪a i, L (s i) (s j) (a j)⟫_ℂ).re :=
  Iff.rfl

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma sum_single_right (M : S × H → S × H → ℂ) (p : S × H) (m : ℕ)
    (s : Fin m → S) (a : Fin m → H) :
    ((∑ j : Fin m, Finsupp.single (s j, a j) (1 : ℂ)).sum fun y zy ↦ M p y * zy) =
      ∑ j : Fin m, M p (s j, a j) := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Finsupp.sum_add_index (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp [mul_add]),
      Finsupp.sum_single_index (by simp), mul_one,
      ih (fun i ↦ s i.castSucc) (fun i ↦ a i.castSucc)]

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma sum_single_left (M : S × H → S × H → ℂ) (n m : ℕ)
    (s : Fin n → S) (a : Fin n → H) (s' : Fin m → S) (a' : Fin m → H) :
    ((∑ i : Fin n, Finsupp.single (s i, a i) (1 : ℂ)).sum fun x zx ↦
      star zx * ∑ j : Fin m, M x (s' j, a' j)) =
      ∑ i : Fin n, ∑ j : Fin m, M (s i, a i) (s' j, a' j) := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Finsupp.sum_add_index (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp [add_mul]),
      Finsupp.sum_single_index (by simp), star_one, one_mul,
      ih (fun i ↦ s i.castSucc) (fun i ↦ a i.castSucc)]

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma sum_single_quad (M : S × H → S × H → ℂ) (n : ℕ)
    (s : Fin n → S) (a : Fin n → H) :
    ((∑ i : Fin n, Finsupp.single (s i, a i) (1 : ℂ)).sum fun x zx ↦
      (∑ j : Fin n, Finsupp.single (s j, a j) (1 : ℂ)).sum fun y zy ↦
        star zx * M x y * zy) =
      ∑ i : Fin n, ∑ j : Fin n, M (s i, a i) (s j, a j) := by
  have hinner (z : S × H →₀ ℂ) (x : S × H) (zx : ℂ) :
      (z.sum fun y zy ↦ star zx * M x y * zy) = star zx * z.sum fun y zy ↦ M x y * zy := by
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun y _ ↦ ?_
    ring
  simp_rw [hinner, sum_single_right]
  exact sum_single_left M n n s a s a

/-- Equivalence `K ≤ L ↔ K̃ ≤ L̃` between operator-valued kernel Loewner order and associated
scalar kernel Loewner order (Definition 3.3, Eq. (3.3)). -/
theorem isOpKernelLe_iff_scalarKernel {K L : S → S → (H →L[ℂ] H)}
    (hK : IsOpPosDefKernel K) (hL : IsOpPosDefKernel L) :
    IsOpKernelLe K L ↔ IsScalarKernelLe (scalarKernel K) (scalarKernel L) := by
  constructor
  · intro hKL
    have hdiff : IsOpPosDefKernel (fun s t ↦ L s t - K s t) := by
      refine (isOpPosDefKernel_iff _).mpr ⟨fun s t ↦ ?_, fun n s a ↦ ?_⟩
      · simp [map_sub, hL.adjoint_apply s t, hK.adjoint_apply s t]
      · have hsum :
            (∑ i : Fin n, ∑ j : Fin n, ⟪a i, (L (s i) (s j) - K (s i) (s j)) (a j)⟫_ℂ) =
              (∑ i : Fin n, ∑ j : Fin n, ⟪a i, L (s i) (s j) (a j)⟫_ℂ) -
                (∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ) := by
          simp only [sub_apply, inner_sub_right, Finset.sum_sub_distrib]
        rw [hsum, Complex.sub_re, sub_nonneg]
        exact hKL n s a
    have hmat : scalarKernel L - scalarKernel K = scalarKernel (fun s t ↦ L s t - K s t) := by
      ext ⟨s, a⟩ ⟨t, b⟩
      simp [scalarKernel_apply, inner_sub_right]
    rw [isScalarKernelLe_iff, hmat]
    exact hdiff.posSemidef_scalarKernel
  · intro hKL n s a
    let z : S × H →₀ ℂ := ∑ i : Fin n, Finsupp.single (s i, a i) 1
    have hnonneg : 0 ≤ (z.sum fun x zx ↦ z.sum fun y zy ↦
        star zx * (scalarKernel L - scalarKernel K) x y * zy).re :=
      (RCLike.nonneg_iff.mp (hKL.2 z)).1
    have hquad :
        (z.sum fun x zx ↦ z.sum fun y zy ↦ star zx * (scalarKernel L - scalarKernel K) x y * zy) =
          (∑ i : Fin n, ∑ j : Fin n, ⟪a i, L (s i) (s j) (a j)⟫_ℂ) -
            (∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ) := by
      rw [sum_single_quad (fun x y ↦ (scalarKernel L - scalarKernel K) x y) n s a]
      simp [scalarKernel_apply, Finset.sum_sub_distrib]
    rw [hquad, Complex.sub_re, sub_nonneg] at hnonneg
    exact hnonneg

local instance instFactPosSemidefScalarKernelLocal (K : S → S → (H →L[ℂ] H))
    [hK : Fact (IsOpPosDefKernel K)] :
    Fact (scalarKernel K).PosSemidef :=
  ⟨hK.out.posSemidef_scalarKernel⟩

/-- Non-commutative Radon–Nikodym derivative `T : KernelFactorSpace L →L[ℂ] KernelFactorSpace L`
for operator-valued positive definite kernels `K ≤ L` (Theorem 3.4). -/
@[nolint defsWithUnderscore]
def opRadonNikodymOp (K L : S → S → (H →L[ℂ] H))
    [hK : Fact (IsOpPosDefKernel K)] [hL : Fact (IsOpPosDefKernel L)]
    (hKL : IsOpKernelLe K L) :
    KernelFactorSpace L →L[ℂ] KernelFactorSpace L :=
  scalarRadonNikodymOp (scalarKernel K) (scalarKernel L)
    ((isOpKernelLe_iff_scalarKernel hK.out hL.out).mp hKL)

/-- Definitional unfolding of `opRadonNikodymOp`. -/
theorem opRadonNikodymOp_def (K L : S → S → (H →L[ℂ] H))
    [hK : Fact (IsOpPosDefKernel K)] [hL : Fact (IsOpPosDefKernel L)]
    (hKL : IsOpKernelLe K L) :
    opRadonNikodymOp K L hKL =
      scalarRadonNikodymOp (scalarKernel K) (scalarKernel L)
        ((isOpKernelLe_iff_scalarKernel hK.out hL.out).mp hKL) := by
  rfl

/-- Under the Aronszajn inclusion `j : KernelFactorSpace K →L[ℂ] KernelFactorSpace L`,
`j ∘ V_K(t) = T ∘ V_L(t)` (Proposition 3.2 and Theorem 3.4). -/
theorem aronszajn_comp_factorOp (K L : S → S → (H →L[ℂ] H))
    [hK : Fact (IsOpPosDefKernel K)] [hL : Fact (IsOpPosDefKernel L)]
    (hKL : IsOpKernelLe K L) (t : S) :
    (aronszajnInclusion (scalarKernel K) (scalarKernel L)
        ((isOpKernelLe_iff_scalarKernel hK.out hL.out).mp hKL)).comp (factorOp K t) =
      (opRadonNikodymOp K L hKL).comp (factorOp L t) := by
  refine ContinuousLinearMap.ext fun a ↦ ?_
  simp only [opRadonNikodymOp, scalarRadonNikodymOp, ContinuousLinearMap.comp_apply,
    factorOp_apply, kernelFeature_def, adjoint_aronszajnInclusion_kerFun]

/-- **Non-commutative Radon–Nikodym theorem** (Theorem 3.4,
Eqs. (3.4)–(3.5)): for operator-valued positive definite kernels
`K, L : S → S → (H →L[ℂ] H)`, the following are equivalent:
1. `K ≤ L` (`IsOpKernelLe K L`);
2. There exists a unique operator `T : KernelFactorSpace L →L[ℂ] KernelFactorSpace L` with
   `0 ≤ T ≤ 1` such that `K(s, t) = V_L(s)^* T V_L(t)` for all `s, t : S`;
3. There exists a unique operator `T : KernelFactorSpace L →L[ℂ] KernelFactorSpace L` with
   `0 ≤ T ≤ 1` admitting a linear isometry `U : KernelFactorSpace K →ₗᵢ[ℂ] KernelFactorSpace L`
   such that `U ∘ V_K(t) = T^{1/2} ∘ V_L(t)` for all `t : S`. -/
theorem opKernelLe_tfae (K L : S → S → (H →L[ℂ] H))
    [hK : Fact (IsOpPosDefKernel K)] [hL : Fact (IsOpPosDefKernel L)] :
    List.TFAE [
      IsOpKernelLe K L,
      ∃! T : KernelFactorSpace L →L[ℂ] KernelFactorSpace L,
        0 ≤ T ∧ T ≤ 1 ∧
          ∀ s t : S, (factorOp L s).adjoint.comp (T.comp (factorOp L t)) = K s t,
      ∃! T : KernelFactorSpace L →L[ℂ] KernelFactorSpace L,
        0 ≤ T ∧ T ≤ 1 ∧
          ∃ U : KernelFactorSpace K →ₗᵢ[ℂ] KernelFactorSpace L,
            ∀ t : S,
              U.toContinuousLinearMap.comp (factorOp K t) =
                (CFC.sqrt T).comp (factorOp L t)
    ] := by
  have h_fac_iff (T : KernelFactorSpace L →L[ℂ] KernelFactorSpace L) (hT : 0 ≤ T) :
      (∀ s t : S, (factorOp L s).adjoint.comp (T.comp (factorOp L t)) = K s t) ↔
        (∃ U : KernelFactorSpace K →ₗᵢ[ℂ] KernelFactorSpace L,
          ∀ t : S,
            U.toContinuousLinearMap.comp (factorOp K t) =
              (CFC.sqrt T).comp (factorOp L t)) := by
    have hsqrt_sa : IsSelfAdjoint (CFC.sqrt T) := (CFC.sqrt_nonneg T).isSelfAdjoint
    have hsqrt_sq : (CFC.sqrt T).comp (CFC.sqrt T) = T := CFC.sqrt_mul_sqrt_self T hT
    constructor
    · intro hfac
      let W : S → H →L[ℂ] KernelFactorSpace L := fun t ↦ (CFC.sqrt T).comp (factorOp L t)
      let M : Submodule ℂ (KernelFactorSpace L) :=
        (Submodule.span ℂ {W t a | (t : S) (a : H)}).topologicalClosure
      let W' : S → H →L[ℂ] M := fun t ↦
        (W t).codRestrict M fun a ↦
          Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨t, a, rfl⟩)
      have hW'_fac : ∀ s t : S, (W' s).adjoint.comp (W' t) = K s t := by
        intro s t
        refine ContinuousLinearMap.ext fun b ↦ ext_inner_left ℂ fun a ↦ ?_
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
        change ⟪W s a, W t b⟫_ℂ = ⟪a, K s t b⟫_ℂ
        simp only [W, ContinuousLinearMap.comp_apply]
        rw [← ContinuousLinearMap.adjoint_inner_right, hsqrt_sa.adjoint_eq,
          ← ContinuousLinearMap.comp_apply, hsqrt_sq, ← ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hfac s t]
      have hW'_dense :
          Dense (Submodule.span ℂ {W' t a | (t : S) (a : H)} : Set M) := by
        rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
        rintro ⟨x, hx⟩ _
        change (⟨x, hx⟩ : M) ∈ closure (Submodule.span ℂ {W' t a | (t : S) (a : H)} : Set M)
        rw [mem_closure_iff]
        intro U hU hmemU
        rw [isOpen_induced_iff] at hU
        obtain ⟨V, hV, rfl⟩ := hU
        have hx_clos : x ∈ closure (Submodule.span ℂ {W t a | (t : S) (a : H)} : Set _) := hx
        obtain ⟨z, hzV, hzSpan⟩ := mem_closure_iff.mp hx_clos V hV hmemU
        have hzMap : z ∈ (Submodule.span ℂ {W' t a | (t : S) (a : H)}).map M.subtype := by
          rw [Submodule.map_span]
          have hset :
              M.subtype '' {W' t a | (t : S) (a : H)} = {W t a | (t : S) (a : H)} := by
            ext y
            simp [W']
          rwa [hset]
        obtain ⟨w, hwSpan, rfl⟩ := hzMap
        exact ⟨w, hzV, hwSpan⟩
      let e : M ≃ₗᵢ[ℂ] KernelFactorSpace K := universalFactorEquiv K W' hW'_dense hW'_fac
      refine ⟨M.subtypeₗᵢ.comp e.symm.toLinearIsometry, fun t ↦ ?_⟩
      refine ContinuousLinearMap.ext fun a ↦ ?_
      have he_symm : e.symm (factorOp K t a) = W' t a := by
        rw [LinearIsometryEquiv.symm_apply_eq]
        exact (universalFactorEquiv_apply_op K W' hW'_dense hW'_fac t a).symm
      change (e.symm (factorOp K t a) : KernelFactorSpace L) = W t a
      rw [he_symm]
      rfl
    · rintro ⟨U, hU⟩ s t
      refine ContinuousLinearMap.ext fun b ↦ ext_inner_left ℂ fun a ↦ ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        ← hsqrt_sq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_left (CFC.sqrt T), hsqrt_sa.adjoint_eq]
      have hUs := DFunLike.congr_fun (hU s) a
      have hUt := DFunLike.congr_fun (hU t) b
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
        at hUs hUt
      rw [← hUs, ← hUt, U.inner_map_map, inner_factorOp]
  tfae_have 1 → 2 := by
    intro hKL
    obtain ⟨T, ⟨hT_nonneg, hT_le_one, hT_ker⟩, hT_uniq⟩ :=
      existsUnique_scalarRadonNikodymOp (scalarKernel K) (scalarKernel L)
        ((isOpKernelLe_iff_scalarKernel hK.out hL.out).mp hKL)
    have h_iff (T' : KernelFactorSpace L →L[ℂ] KernelFactorSpace L) (hT' : 0 ≤ T') :
        (∀ s t : S, (factorOp L s).adjoint.comp (T'.comp (factorOp L t)) = K s t) ↔
          (∀ p q : S × H,
            ⟪CFC.sqrt T' (RKHS.kerFun (KernelFactorSpace L) p 1),
              CFC.sqrt T' (RKHS.kerFun (KernelFactorSpace L) q 1)⟫_ℂ =
              scalarKernel K p q) := by
      have hsqrt_sa : IsSelfAdjoint (CFC.sqrt T') := (CFC.sqrt_nonneg T').isSelfAdjoint
      have hsqrt_sq : (CFC.sqrt T').comp (CFC.sqrt T') = T' := CFC.sqrt_mul_sqrt_self T' hT'
      constructor
      · intro hfac ⟨s, a⟩ ⟨t, b⟩
        rw [← ContinuousLinearMap.adjoint_inner_right, hsqrt_sa.adjoint_eq,
          ← ContinuousLinearMap.comp_apply, hsqrt_sq, ← kernelFeature_def, ← factorOp_apply,
          ← kernelFeature_def, ← factorOp_apply]
        have hcomp := DFunLike.congr_fun (hfac s t) b
        simp only [ContinuousLinearMap.comp_apply] at hcomp
        rw [← ContinuousLinearMap.adjoint_inner_right, hcomp, scalarKernel_apply]
      · intro hker s t
        refine ContinuousLinearMap.ext fun b ↦ ext_inner_left ℂ fun a ↦ ?_
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
          ← hsqrt_sq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.adjoint_inner_left (CFC.sqrt T'), hsqrt_sa.adjoint_eq,
          factorOp_apply, kernelFeature_def, factorOp_apply, kernelFeature_def]
        simpa [scalarKernel_apply] using hker (s, a) (t, b)
    refine ⟨T, ⟨hT_nonneg, hT_le_one, (h_iff T hT_nonneg).mpr hT_ker⟩, ?_⟩
    rintro T' ⟨hT'_nonneg, hT'_le_one, hT'_fac⟩
    exact hT_uniq T' ⟨hT'_nonneg, hT'_le_one, (h_iff T' hT'_nonneg).mp hT'_fac⟩
  tfae_have 2 → 3 := by
    rintro ⟨T, ⟨hT_nonneg, hT_le_one, hT_fac⟩, hT_uniq⟩
    refine ⟨T, ⟨hT_nonneg, hT_le_one, (h_fac_iff T hT_nonneg).mp hT_fac⟩, ?_⟩
    rintro T' ⟨hT'_nonneg, hT'_le_one, hT'_U⟩
    exact hT_uniq T' ⟨hT'_nonneg, hT'_le_one, (h_fac_iff T' hT'_nonneg).mpr hT'_U⟩
  tfae_have 3 → 1 := by
    rintro ⟨T, ⟨hT_nonneg, hT_le_one, hT_U⟩, -⟩ n s a
    have hfac := (h_fac_iff T hT_nonneg).mpr hT_U
    let v : KernelFactorSpace L := ∑ i : Fin n, factorOp L (s i) (a i)
    have hK_sum :
        (∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ) = ⟪v, T v⟫_ℂ := by
      have hv : ⟪v, T v⟫_ℂ = ∑ i : Fin n, ∑ j : Fin n,
          ⟪factorOp L (s i) (a i), T (factorOp L (s j) (a j))⟫_ℂ := by
        simp only [v, map_sum, sum_inner, inner_sum]
        exact Finset.sum_comm
      rw [hv]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hfac (s i) (s j), ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right]
    have hL_sum :
        (∑ i : Fin n, ∑ j : Fin n, ⟪a i, L (s i) (s j) (a j)⟫_ℂ) = ⟪v, v⟫_ℂ := by
      have hv : ⟪v, v⟫_ℂ = ∑ i : Fin n, ∑ j : Fin n,
          ⟪factorOp L (s i) (a i), factorOp L (s j) (a j)⟫_ℂ := by
        simp only [v, sum_inner, inner_sum]
        exact Finset.sum_comm
      rw [hv]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_factorOp]
    rw [hK_sum, hL_sum, ← sub_nonneg, ← Complex.sub_re, Complex.sub_re]
    have hpos : (1 - T).IsPositive := ContinuousLinearMap.le_def.mp hT_le_one
    have hre := hpos.re_inner_nonneg_left v
    simp only [sub_apply, one_apply_eq_self, inner_sub_left] at hre
    change 0 ≤ (⟪v, v⟫_ℂ - ⟪T v, v⟫_ℂ).re at hre
    rw [Complex.sub_re] at hre
    have hsa : (⟪T v, v⟫_ℂ).re = (⟪v, T v⟫_ℂ).re := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hT_nonneg.isSelfAdjoint.adjoint_eq,
        ← inner_conj_symm]
    linarith
  tfae_finish

end OpRadonNikodym

section Counterexample

private def counterexampleL : Fin 1 → Fin 1 → (ℂ →L[ℂ] ℂ) :=
  fun _ _ ↦ 1

private def counterexampleK : Fin 1 → Fin 1 → (ℂ →L[ℂ] ℂ) :=
  fun _ _ ↦ ((1 / 4 : ℂ) • (1 : ℂ →L[ℂ] ℂ))

private lemma isOpPosDefKernel_counterexampleL : IsOpPosDefKernel counterexampleL := by
  refine (isOpPosDefKernel_iff _).mpr ⟨fun _ _ ↦ ContinuousLinearMap.adjoint_id, fun n s a ↦ ?_⟩
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n, ⟪a i, counterexampleL (s i) (s j) (a j)⟫_ℂ) =
        ⟪∑ i : Fin n, a i, ∑ j : Fin n, a j⟫_ℂ := by
    simp only [counterexampleL, one_apply_eq_self, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
  rw [hsum]
  exact inner_self_nonneg (𝕜 := ℂ)

private lemma isOpPosDefKernel_counterexampleK : IsOpPosDefKernel counterexampleK := by
  refine (isOpPosDefKernel_iff _).mpr ⟨fun _ _ ↦ ?_, fun n s a ↦ ?_⟩
  · change ((1 / 4 : ℂ) • ContinuousLinearMap.id ℂ ℂ).adjoint =
      (1 / 4 : ℂ) • ContinuousLinearMap.id ℂ ℂ
    rw [map_smulₛₗ, ContinuousLinearMap.adjoint_id, starRingEnd_apply]
    congr 1
    norm_num
  · have hsum :
        (∑ i : Fin n, ∑ j : Fin n, ⟪a i, counterexampleK (s i) (s j) (a j)⟫_ℂ) =
          (1 / 4 : ℂ) * ⟪∑ i : Fin n, a i, ∑ j : Fin n, a j⟫_ℂ := by
      simp only [counterexampleK, smul_apply, one_apply_eq_self,
        inner_smul_right, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, ← Finset.mul_sum]
    rw [hsum]
    have h14 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
    rw [h14, Complex.re_ofReal_mul]
    exact mul_nonneg (by norm_num) (inner_self_nonneg (𝕜 := ℂ))

private instance instFactCounterexampleL : Fact (IsOpPosDefKernel counterexampleL) :=
  ⟨isOpPosDefKernel_counterexampleL⟩

private instance instFactCounterexampleK : Fact (IsOpPosDefKernel counterexampleK) :=
  ⟨isOpPosDefKernel_counterexampleK⟩

private instance instFactPosSemidefCounterexampleL :
    Fact (scalarKernel counterexampleL).PosSemidef :=
  ⟨isOpPosDefKernel_counterexampleL.posSemidef_scalarKernel⟩

private instance instFactPosSemidefCounterexampleK :
    Fact (scalarKernel counterexampleK).PosSemidef :=
  ⟨isOpPosDefKernel_counterexampleK.posSemidef_scalarKernel⟩

/-- **Counterexample to literal equality in Eq. (3.5)**: for `S = Fin 1`, `H = ℂ`,
`L(0, 0) = 1`, and `K(0, 0) = (1/4) • 1`, we have `K ≤ L` with Radon–Nikodym derivative
`T = (1/4) • 1` and `T^{1/2} = (1/2) • 1`. Under the Aronszajn inclusion
`j : KernelFactorSpace K →L[ℂ] KernelFactorSpace L`, `j (V_K(0) 1) = (1/4) • V_L(0) 1`, whereas
`T^{1/2} (V_L(0) 1) = (1/2) • V_L(0) 1`. -/
theorem exists_factorOp_ne_sqrt_factorOp :
    ∃ (K L : Fin 1 → Fin 1 → (ℂ →L[ℂ] ℂ))
      (hK : Fact (IsOpPosDefKernel K)) (hL : Fact (IsOpPosDefKernel L))
      (hKL : IsOpKernelLe K L),
      @aronszajnInclusion (Fin 1 × ℂ) (scalarKernel K) (scalarKernel L)
        ⟨hK.out.posSemidef_scalarKernel⟩ ⟨hL.out.posSemidef_scalarKernel⟩
        ((isOpKernelLe_iff_scalarKernel hK.out hL.out).mp hKL)
        (@factorOp (Fin 1) ℂ _ _ _ K hK 0 1) ≠
        CFC.sqrt (@opRadonNikodymOp (Fin 1) ℂ _ _ _ K L hK hL hKL)
          (@factorOp (Fin 1) ℂ _ _ _ L hL 0 1) := by
  have hKL : IsOpKernelLe counterexampleK counterexampleL := by
    intro n s a
    have hsumK :
        (∑ i : Fin n, ∑ j : Fin n, ⟪a i, counterexampleK (s i) (s j) (a j)⟫_ℂ).re =
          (1 / 4 : ℝ) * (⟪∑ i : Fin n, a i, ∑ j : Fin n, a j⟫_ℂ).re := by
      have hsum :
          (∑ i : Fin n, ∑ j : Fin n, ⟪a i, counterexampleK (s i) (s j) (a j)⟫_ℂ) =
            (1 / 4 : ℂ) * ⟪∑ i : Fin n, a i, ∑ j : Fin n, a j⟫_ℂ := by
        simp only [counterexampleK, smul_apply, one_apply_eq_self,
          inner_smul_right, sum_inner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum, ← Finset.mul_sum]
      have h14 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
      rw [hsum, h14, Complex.re_ofReal_mul]
    have hsumL :
        (∑ i : Fin n, ∑ j : Fin n, ⟪a i, counterexampleL (s i) (s j) (a j)⟫_ℂ).re =
          (⟪∑ i : Fin n, a i, ∑ j : Fin n, a j⟫_ℂ).re := by
      have hsum :
          (∑ i : Fin n, ∑ j : Fin n, ⟪a i, counterexampleL (s i) (s j) (a j)⟫_ℂ) =
            ⟪∑ i : Fin n, a i, ∑ j : Fin n, a j⟫_ℂ := by
        simp only [counterexampleL, one_apply_eq_self, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
      rw [hsum]
    have hnn : 0 ≤ (⟪∑ i : Fin n, a i, ∑ j : Fin n, a j⟫_ℂ).re := inner_self_nonneg (𝕜 := ℂ)
    rw [hsumK, hsumL]
    linarith
  let j := aronszajnInclusion (scalarKernel counterexampleK) (scalarKernel counterexampleL)
    ((isOpKernelLe_iff_scalarKernel isOpPosDefKernel_counterexampleK
      isOpPosDefKernel_counterexampleL).mp hKL)
  have hj_apply :
      j (factorOp counterexampleK 0 1) = (1 / 4 : ℂ) • factorOp counterexampleL 0 1 := by
    refine eq_of_inner_kernelFeature_eq fun s a ↦ ?_
    have hs : s = 0 := Subsingleton.elim s 0
    have ha : a = a • (1 : ℂ) := (smul_eq_mul a 1).trans (mul_one a) |>.symm
    subst hs
    rw [ha, ← factorOp_apply, map_smul, inner_smul_left, inner_smul_left]
    congr 1
    rw [factorOp_apply, kernelFeature_def, factorOp_apply, kernelFeature_def,
      ← ContinuousLinearMap.adjoint_inner_left, adjoint_aronszajnInclusion_kerFun]
    have h1 :
        ⟪RKHS.kerFun (KernelFactorSpace counterexampleK) (0, 1) 1,
          RKHS.kerFun (KernelFactorSpace counterexampleK) (0, 1) 1⟫_ℂ = 1 / 4 := by
      rw [← kernelFeature_def, ← factorOp_apply, inner_factorOp]
      simp [counterexampleK]
    have h2 :
        ⟪RKHS.kerFun (KernelFactorSpace counterexampleL) (0, 1) 1,
          RKHS.kerFun (KernelFactorSpace counterexampleL) (0, 1) 1⟫_ℂ = 1 := by
      rw [← kernelFeature_def, ← factorOp_apply, inner_factorOp]
      simp [counterexampleL]
    rw [inner_smul_right, h1, h2, mul_one]
  have hT_eq :
      opRadonNikodymOp counterexampleK counterexampleL hKL =
        (1 / 4 : ℂ) •
          (1 : KernelFactorSpace counterexampleL →L[ℂ] KernelFactorSpace counterexampleL) := by
    have happ0 := DFunLike.congr_fun
      (aronszajn_comp_factorOp counterexampleK counterexampleL hKL 0) 1
    simp only [ContinuousLinearMap.comp_apply] at happ0
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hclm :
        opRadonNikodymOp counterexampleK counterexampleL hKL =
          (1 / 4 : ℂ) •
            (1 : KernelFactorSpace counterexampleL →L[ℂ] KernelFactorSpace counterexampleL) := by
      refine ContinuousLinearMap.ext_on (dense_span_factorOp counterexampleL) ?_
      rintro _ ⟨s, a, rfl⟩
      have hs : s = 0 := Subsingleton.elim s 0
      have ha : a = a • (1 : ℂ) := (smul_eq_mul a 1).trans (mul_one a) |>.symm
      subst hs
      rw [ha, map_smul, map_smul, map_smul, ← happ0, hj_apply]
      simp [smul_smul]
    exact DFunLike.congr_fun hclm x
  have hsqrt_T :
      CFC.sqrt (opRadonNikodymOp counterexampleK counterexampleL hKL) =
        (1 / 2 : ℂ) •
          (1 : KernelFactorSpace counterexampleL →L[ℂ] KernelFactorSpace counterexampleL) := by
    let halfOp : KernelFactorSpace counterexampleL →L[ℂ] KernelFactorSpace counterexampleL :=
      (1 / 2 : ℂ) • 1
    have h12 : (0 : ℂ) ≤ (1 / 2 : ℂ) := by
      rw [RCLike.nonneg_iff]
      constructor <;> norm_num
    have hhalf_nonneg : 0 ≤ halfOp :=
      ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (ContinuousLinearMap.isPositive_one.smul_of_nonneg h12)
    have hsq : halfOp * halfOp = opRadonNikodymOp counterexampleK counterexampleL hKL := by
      rw [hT_eq]
      simp [halfOp, smul_smul]
      norm_num
    exact CFC.sqrt_unique hsq hhalf_nonneg
  refine ⟨counterexampleK, counterexampleL, instFactCounterexampleK,
    instFactCounterexampleL, hKL, fun heq ↦ ?_⟩
  change j (factorOp counterexampleK 0 1) =
    CFC.sqrt (opRadonNikodymOp counterexampleK counterexampleL hKL)
      (factorOp counterexampleL 0 1) at heq
  rw [hj_apply, hsqrt_T] at heq
  simp only [smul_apply, one_apply_eq_self] at heq
  have hne_zero : factorOp counterexampleL 0 1 ≠ 0 := by
    intro h0
    have hnorm := norm_kernelFeature_sq counterexampleL 0 1
    rw [← factorOp_apply, h0] at hnorm
    simp [counterexampleL] at hnorm
  have hdiff : ((1 / 4 : ℂ) - (1 / 2 : ℂ)) • factorOp counterexampleL 0 1 = 0 := by
    rw [sub_smul, heq, sub_self]
  rcases smul_eq_zero.mp hdiff with hc | hv
  · norm_num at hc
  · exact hne_zero hv

end Counterexample

end Papers.arxiv_2405_09315
