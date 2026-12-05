module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Bing-Zhao Li, "The Graph
   Fractional Fourier Transform in Hilbert Space", arXiv:2403.10527 (v1),
   https://arxiv.org/abs/2403.10527. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2403_10527.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Hilbert Space Graph Fractional Sampling and Optimal Sampling

Formalization of Section V (*Sampling*: Section V.1 *Graph Fractional Sampling in Hilbert Space*
and Section V.2 *Optimal Sampling in the Hilbert Space*) of Yu Zhang and Bing-Zhao Li,
*"The Graph Fractional Fourier Transform in Hilbert Space"* (`arXiv:2403.10527v1`).

## Main declarations

- `bandSynthesisOp`, `bandSynthesisOp_apply`, `norm_bandSynthesisOp_apply`,
  `bandSynthesisOp_injective`, `norm_bandSynthesisOp_le_one`, `norm_bandSynthesisOp_eq_one`,
  `range_bandSynthesisOp_eq_span`: isometric finite-bandwidth synthesis operator
  `EuclideanSpace ℂ (I_H × I_V) →L[ℂ] SignalSpace H V`.
- `toRectMatrix`, `toRectMatrix_apply`, `toRectMatrix_eq_toEuclideanCLM_symm`,
  `injective_iff_rank_toRectMatrix`, `injective_iff_rank_toEuclideanCLM_symm`: matrix
  representation and full-column-rank characterization of Euclidean operators.
- `leftPseudoinverse`, `leftPseudoinverse_comp_self`, `leftPseudoinverse_apply_self`,
  `leftPseudoinverse_apply_of_mem_orthogonal_range`, `leftPseudoinverse_eq_moorePenrose`:
  left Moore–Penrose pseudoinverse `(M* M)⁻¹ M*` of an injective Euclidean operator `M`.
- `recoveryOp`, `thm3_exact_recovery`, `thm3_exact_recovery_of_rank`,
  `thm3_exact_recovery_of_square_rank`, `thm3_projection`, `thm3_cardinality_necessary`:
  perfect reconstruction, projection idempotence, and sampling cardinality necessity
  (`bare_jrnl_new_sample4.tex`, Theorem 3 `\label{thm3}` and line 664).
- `samplingMatrix`, `coordSamplingOp`, `coordSamplingOp_apply_eq_mulVec`,
  `coordSamplingOp_spectral_injective`, `l2KernelSamplingOp`, `l2PointwiseBandEval`,
  `l2KernelSamplingOp_comp_bandSynthesisOp_eq_pointwise`, `exists_thm3_l2_witness`:
  coordinate-selection sampling matrix (Eq. 650), `L²(Ω, μ)` kernel and pointwise evaluation
  operators, and an unconditional non-degenerate witness on `Lp ℂ 2 (volume.restrict (Icc 0 1))`.
- `noisy_recovery_error_eq`, `noisy_recovery_error_le`, `noisy_recovery_error_le_pseudoinverse`,
  `sigmaMin`, `sigmaMin_mul_norm_le`, `exists_unit_norm_apply_eq_sigmaMin`, `sigmaMin_pos`,
  `norm_leftPseudoinverse_eq_inv_sigmaMin`, `noisy_recovery_error_le_inv_sigmaMin`:
  noisy recovery error bound and minimum singular value characterization
  (`bare_jrnl_new_sample4.tex`, Eqs. 680–688).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_10527

open Complex InnerProductSpace MeasureTheory
open scoped InnerProductSpace Matrix

section BandSynthesis

variable {H ιH V : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype V] [DecidableEq V]

private lemma norm_sum_bandBasis_sq (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (I_H : Finset ιH) (I_V : Finset V) (c : EuclideanSpace ℂ (I_H × I_V)) :
    ‖∑ p : I_H × I_V, c p • signalBasis e ψ φ α β (p.1, p.2)‖ ^ 2 = ‖c‖ ^ 2 := by
  classical
  have hinner :
      ⟪∑ p : I_H × I_V, c p • signalBasis e ψ φ α β (p.1, p.2),
        ∑ p : I_H × I_V, c p • signalBasis e ψ φ α β (p.1, p.2)⟫_ℂ =
        ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right]
    have horth : ∀ p q : I_H × I_V,
        ⟪signalBasis e ψ φ α β (p.1, p.2), signalBasis e ψ φ α β (q.1, q.2)⟫_ℂ =
          if p = q then (1 : ℂ) else 0 := by
      intro p q
      have h1 := orthonormal_iff_ite.mp (signalBasis e ψ φ α β).orthonormal
        ((p.1 : ιH), (p.2 : V)) ((q.1 : ιH), (q.2 : V))
      have hpq : ((p.1 : ιH), (p.2 : V)) = ((q.1 : ιH), (q.2 : V)) ↔ p = q := by
        rcases p with ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩
        rcases q with ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
        simp only [Prod.mk.injEq, Subtype.mk.injEq]
      simpa only [hpq] using h1
    rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsum :
        (∑ q : I_H × I_V, starRingEnd ℂ (c p) * (c q *
          ⟪signalBasis e ψ φ α β (p.1, p.2), signalBasis e ψ φ α β (q.1, q.2)⟫_ℂ)) =
        ∑ q : I_H × I_V, if p = q then starRingEnd ℂ (c p) * c q else 0 := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [horth p q]
      split_ifs <;> simp
    rw [hsum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, RCLike.conj_mul]
    push_cast
    rfl
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at hinner
  exact Complex.ofReal_injective hinner

/-- Finite-bandwidth synthesis operator `(Ψ̄^α ⊗ Φ̄^β) : ℂ^{I_H × I_V} →L[ℂ] S(H, G)` mapping
band coefficients `c` to `∑ p : I_H × I_V, c p • (ψ_{p.1}^α ⊗ φ_{p.2}^β)`
(`bare_jrnl_new_sample4.tex`, Section V.1, Theorem 3 `\label{thm3}`). -/
def bandSynthesisOp (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (I_H : Finset ιH) (I_V : Finset V) :
    EuclideanSpace ℂ (I_H × I_V) →L[ℂ] SignalSpace H V :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ∑ p : I_H × I_V, c p • signalBasis e ψ φ α β (p.1, p.2)
      map_add' := fun c d ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
    1
    fun c ↦ by
      rw [one_mul]
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (norm_sum_bandBasis_sq e ψ φ α β I_H I_V c)).le

private lemma bandSynthesisOp_apply_priv (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (I_H : Finset ιH) (I_V : Finset V) (c : EuclideanSpace ℂ (I_H × I_V)) :
    bandSynthesisOp e ψ φ α β I_H I_V c =
      ∑ p : I_H × I_V, c p • signalBasis e ψ φ α β (p.1, p.2) :=
  rfl

/-- Pointwise evaluation of `bandSynthesisOp`. -/
@[simp, grind =]
theorem bandSynthesisOp_apply (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (I_H : Finset ιH) (I_V : Finset V) (c : EuclideanSpace ℂ (I_H × I_V)) :
    bandSynthesisOp e ψ φ α β I_H I_V c =
      ∑ p : I_H × I_V, c p • signalBasis e ψ φ α β (p.1, p.2) :=
  bandSynthesisOp_apply_priv e ψ φ α β I_H I_V c

/-- `bandSynthesisOp` is a linear isometry: `‖(Ψ̄^α ⊗ Φ̄^β) c‖ = ‖c‖`. -/
theorem norm_bandSynthesisOp_apply (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (I_H : Finset ιH) (I_V : Finset V) (c : EuclideanSpace ℂ (I_H × I_V)) :
    ‖bandSynthesisOp e ψ φ α β I_H I_V c‖ = ‖c‖ := by
  rw [bandSynthesisOp_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (norm_sum_bandBasis_sq e ψ φ α β I_H I_V c)

/-- `bandSynthesisOp` is injective. -/
theorem bandSynthesisOp_injective (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (I_H : Finset ιH) (I_V : Finset V) :
    Function.Injective (bandSynthesisOp e ψ φ α β I_H I_V) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have hnorm := norm_bandSynthesisOp_apply e ψ φ α β I_H I_V c
  rw [hc, norm_zero] at hnorm
  exact norm_eq_zero.mp hnorm.symm

/-- Operator norm bound `‖Ψ̄^α ⊗ Φ̄^β‖ ≤ 1`. -/
theorem norm_bandSynthesisOp_le_one (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (I_H : Finset ιH) (I_V : Finset V) :
    ‖bandSynthesisOp e ψ φ α β I_H I_V‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
  rw [one_mul, norm_bandSynthesisOp_apply]

/-- On any nonempty frequency band `I_H × I_V`, `‖Ψ̄^α ⊗ Φ̄^β‖ = 1`. -/
theorem norm_bandSynthesisOp_eq_one (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (I_H : Finset ιH) (I_V : Finset V) [Nonempty (I_H × I_V)] :
    ‖bandSynthesisOp e ψ φ α β I_H I_V‖ = 1 :=
  ContinuousLinearMap.opNorm_eq_one_of_isometry
    (AddMonoidHomClass.isometry_of_norm (bandSynthesisOp e ψ φ α β I_H I_V)
      (norm_bandSynthesisOp_apply e ψ φ α β I_H I_V))

/-- The range of `bandSynthesisOp` equals the finite-dimensional `(α, β)`-bandlimited subspace
`span(Ψ̄^α ⊗ Φ̄^β)` (`bare_jrnl_new_sample4.tex`, Section V.1, Eq. `\label{thm3}`). -/
theorem range_bandSynthesisOp_eq_span (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (I_H : Finset ιH) (I_V : Finset V) :
    LinearMap.range
        (bandSynthesisOp e ψ φ α β I_H I_V :
          EuclideanSpace ℂ (I_H × I_V) →ₗ[ℂ] SignalSpace H V) =
      Submodule.span ℂ
        (Set.range fun p : I_H × I_V ↦ signalBasis e ψ φ α β (p.1, p.2)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    change ∑ p : I_H × I_V, c p • signalBasis e ψ φ α β (p.1, p.2) ∈ _
    exact Submodule.sum_mem _ fun p _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine ⟨EuclideanSpace.basisFun (I_H × I_V) ℂ p, ?_⟩
    change ∑ q : I_H × I_V,
      (EuclideanSpace.basisFun (I_H × I_V) ℂ p) q • signalBasis e ψ φ α β (q.1, q.2) = _
    have hterm : ∀ q : I_H × I_V,
        (EuclideanSpace.basisFun (I_H × I_V) ℂ p) q • signalBasis e ψ φ α β (q.1, q.2) =
          if q = p then signalBasis e ψ φ α β (p.1, p.2) else 0 := by
      intro q
      rw [EuclideanSpace.basisFun_apply]
      by_cases h : q = p
      · subst h; simp
      · simp [h]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end BandSynthesis

section Pseudoinverse

variable {κ W : Type*} [Fintype κ]

/-- Rectangular matrix representation of `M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W` in the
standard Euclidean bases. -/
def toRectMatrix (M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W) : Matrix W κ ℂ :=
  let _ := Classical.decEq κ
  fun i j ↦ M (EuclideanSpace.basisFun κ ℂ j) i

private lemma toRectMatrix_apply_priv
    (M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W) (i : W) (j : κ) :
    toRectMatrix M i j =
      (let _ := Classical.decEq κ; M (EuclideanSpace.basisFun κ ℂ j) i) :=
  rfl

/-- Entrywise formula for `toRectMatrix`. -/
@[simp]
theorem toRectMatrix_apply
    (M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W) (i : W) (j : κ) :
    toRectMatrix M i j =
      (let _ := Classical.decEq κ; M (EuclideanSpace.basisFun κ ℂ j) i) :=
  toRectMatrix_apply_priv M i j

/-- On square Euclidean operators, `toRectMatrix` agrees with `(Matrix.toEuclideanCLM).symm`. -/
theorem toRectMatrix_eq_toEuclideanCLM_symm [DecidableEq κ]
    (M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :
    toRectMatrix M = (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm M := by
  ext i j
  rw [toRectMatrix_apply]
  have h1 := congrArg (fun T : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ ↦
    T (EuclideanSpace.basisFun κ ℂ j) i)
    ((Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ)).apply_symm_apply M)
  rw [Matrix.toEuclideanCLM_apply_apply] at h1
  have hsum :
      (∑ k : κ, ((Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ)).symm M) i k *
        (EuclideanSpace.basisFun κ ℂ j) k) =
      ((Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ)).symm M) i j := by
    simp [EuclideanSpace.basisFun_apply]
  exact h1.symm.trans hsum

private lemma toEuclideanLin_toRectMatrix_eq [DecidableEq κ]
    (M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W) :
    Matrix.toEuclideanLin (toRectMatrix M) =
      (M : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ W) := by
  ext c i
  have hc : c = ∑ j : κ, c j • EuclideanSpace.basisFun κ ℂ j := by
    simpa only [EuclideanSpace.basisFun_inner] using
      ((EuclideanSpace.basisFun κ ℂ).sum_repr' c).symm
  conv_rhs => rw [hc]
  simp only [ContinuousLinearMap.coe_coe, map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  change ∑ j : κ, M (EuclideanSpace.basisFun κ ℂ j) i * c j =
    ∑ j : κ, c j * M (EuclideanSpace.basisFun κ ℂ j) i
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Injectivity of `M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W` is equivalent to full column
rank `Matrix.rank (toRectMatrix M) = Fintype.card κ`. -/
theorem injective_iff_rank_toRectMatrix (M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W) :
    Function.Injective M ↔ Matrix.rank (toRectMatrix M) = Fintype.card κ := by
  let _ : DecidableEq κ := Classical.decEq κ
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, toEuclideanLin_toRectMatrix_eq]
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ κ) = Fintype.card κ := finrank_euclideanSpace
  rw [← hfin]
  constructor
  · intro hinj
    exact (LinearEquiv.finrank_eq
      (LinearEquiv.ofInjective (M : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ W) hinj)).symm
  · intro hrank
    have hker :
        Module.finrank ℂ (LinearMap.ker (M : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ W)) = 0 := by
      have hrk := LinearMap.finrank_range_add_finrank_ker
        (M : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ W)
      omega
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker)

/-- For square Euclidean operators, injectivity is equivalent to full rank of
`(Matrix.toEuclideanCLM (𝕜 := ℂ)).symm M`. -/
theorem injective_iff_rank_toEuclideanCLM_symm [DecidableEq κ]
    (M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :
    Function.Injective M ↔
      Matrix.rank ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm M) = Fintype.card κ := by
  rw [← toRectMatrix_eq_toEuclideanCLM_symm M]
  exact injective_iff_rank_toRectMatrix M

private def gramMatrix [DecidableEq κ] [Fintype W]
    (M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W) : Matrix κ κ ℂ :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (M.adjoint ∘L M)

private lemma gramOp_injective [Fintype W] (M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W)
    (hM : Function.Injective M) :
    Function.Injective (M.adjoint ∘L M) := by
  rw [injective_iff_map_eq_zero] at hM ⊢
  intro c hc
  have hinner : ⟪c, (M.adjoint ∘L M) c⟫_ℂ = 0 := by rw [hc, inner_zero_right]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_zero] at hinner
  exact hM c hinner

private lemma gramDet_ne_zero [DecidableEq κ] [Fintype W]
    (M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W) (hM : Function.Injective M) :
    (gramMatrix M).det ≠ 0 := by
  have hinj : Function.Injective (Matrix.toEuclideanLin (gramMatrix M)) := by
    have heq : Matrix.toEuclideanLin (gramMatrix M) =
        ((M.adjoint ∘L M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :
          EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ κ) := by
      rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      congr 1
      exact (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ)).apply_symm_apply _
    rw [heq]
    exact gramOp_injective M hM
  let e : EuclideanSpace ℂ κ ≃ₗ[ℂ] EuclideanSpace ℂ κ :=
    LinearEquiv.ofBijective (Matrix.toEuclideanLin (gramMatrix M))
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hunit : IsUnit (LinearMap.det (e : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ κ)) := by
    have hb := (EuclideanSpace.basisFun κ ℂ).toBasis
    have hu := LinearEquiv.isUnit_det e hb hb
    rwa [LinearMap.det_toMatrix] at hu
  have hdet : LinearMap.det (e : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ κ) =
      (gramMatrix M).det :=
    LinearMap.det_toLpLin 2 (gramMatrix M)
  rw [← hdet]
  exact hunit.ne_zero

/-- Left Moore–Penrose pseudoinverse `M† = (M* M)⁻¹ M*` of an injective bounded linear operator
`M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W` (`bare_jrnl_new_sample4.tex`, Theorem 3). -/
def leftPseudoinverse [Fintype W] (M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W)
    (hM : Function.Injective M) :
    EuclideanSpace ℂ W →L[ℂ] EuclideanSpace ℂ κ :=
  let _ := Classical.decEq κ
  (((gramMatrix M).toEuclideanCLE (gramDet_ne_zero M hM) :
    EuclideanSpace ℂ κ ≃L[ℂ] EuclideanSpace ℂ κ).symm :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) ∘L M.adjoint

/-- `leftPseudoinverse M hM` is a left inverse of `M`: `M† M = I`. -/
theorem leftPseudoinverse_comp_self [Fintype W] (M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W)
    (hM : Function.Injective M) :
    leftPseudoinverse M hM ∘L M = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ κ) := by
  let _ := Classical.decEq κ
  apply ContinuousLinearMap.ext
  intro c
  change (((gramMatrix M).toEuclideanCLE (gramDet_ne_zero M hM) :
    EuclideanSpace ℂ κ ≃L[ℂ] EuclideanSpace ℂ κ).symm) ((M.adjoint ∘L M) c) = c
  have hgram : (M.adjoint ∘L M) c =
      (gramMatrix M).toEuclideanCLE (gramDet_ne_zero M hM) c := by
    rw [Matrix.toEuclideanCLE_apply, ← Matrix.toEuclideanCLM_apply]
    exact congrArg (fun T : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ ↦ T c)
      ((Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ)).apply_symm_apply (M.adjoint ∘L M)).symm
  rw [hgram]
  exact ((gramMatrix M).toEuclideanCLE (gramDet_ne_zero M hM)).symm_apply_apply c

/-- Pointwise left-inverse property `M† (M c) = c`. -/
@[simp]
theorem leftPseudoinverse_apply_self [Fintype W] (M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W)
    (hM : Function.Injective M) (c : EuclideanSpace ℂ κ) :
    leftPseudoinverse M hM (M c) = c :=
  DFunLike.congr_fun (leftPseudoinverse_comp_self M hM) c

/-- `leftPseudoinverse M hM` vanishes on `(range M)ᗮ`. -/
theorem leftPseudoinverse_apply_of_mem_orthogonal_range [Fintype W]
    (M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W) (hM : Function.Injective M)
    {y : EuclideanSpace ℂ W}
    (hy : y ∈ (LinearMap.range (M : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ W))ᗮ) :
    leftPseudoinverse M hM y = 0 := by
  let _ := Classical.decEq κ
  have hadj : M.adjoint y = 0 := by
    apply ext_inner_left ℂ
    intro c
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    exact (Submodule.mem_orthogonal _ y).mp hy (M c) ⟨c, rfl⟩
  change (((gramMatrix M).toEuclideanCLE (gramDet_ne_zero M hM) :
    EuclideanSpace ℂ κ ≃L[ℂ] EuclideanSpace ℂ κ).symm) (M.adjoint y) = 0
  rw [hadj, map_zero]

/-- `leftPseudoinverse M hM` coincides with the full bounded Moore–Penrose pseudoinverse
`ContinuousLinearMap.moorePenrose`. -/
theorem leftPseudoinverse_eq_moorePenrose [Fintype W]
    (M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W) (hM : Function.Injective M) :
    leftPseudoinverse M hM = M.moorePenrose (Submodule.isClosed_of_finiteDimensional _) := by
  refine (M.eq_moorePenrose_iff_isMoorePenroseInverse
    (Submodule.isClosed_of_finiteDimensional _) (leftPseudoinverse M hM)).mp ?_
  have hcomp :
      (leftPseudoinverse M hM : EuclideanSpace ℂ W →ₗ[ℂ] EuclideanSpace ℂ κ) ∘ₗ
        (M : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ W) = LinearMap.id :=
    congrArg ContinuousLinearMap.toLinearMap (leftPseudoinverse_comp_self M hM)
  refine
    { comp_comp_self := by rw [hcomp, LinearMap.comp_id]
      comp_comp_self' := by rw [← LinearMap.comp_assoc, hcomp, LinearMap.id_comp]
      isSymmetric_comp := fun x y ↦ ?_
      isSymmetric_comp' := fun x y ↦ by
        simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
          leftPseudoinverse_apply_self] }
  set R := LinearMap.range (M : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ W)
  have hdec : ∀ z : EuclideanSpace ℂ W, M (leftPseudoinverse M hM z) = R.starProjection z := by
    intro z
    conv_lhs => rw [← Submodule.starProjection_add_starProjection_orthogonal (K := R) z]
    obtain ⟨c, hc⟩ : ∃ c : EuclideanSpace ℂ κ, M c = R.starProjection z :=
      R.starProjection_apply_mem z
    rw [← hc, map_add, leftPseudoinverse_apply_self,
      leftPseudoinverse_apply_of_mem_orthogonal_range M hM
        (Rᗮ.starProjection_apply_mem z), add_zero]
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hdec]
  exact R.starProjection_isSymmetric x y

end Pseudoinverse

section Theorem3

variable {H ιH V W : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype V] [DecidableEq V] [Fintype W]

/-- Reconstruction operator `R = (Ψ̄^α ⊗ Φ̄^β) {D (Ψ̄^α ⊗ Φ̄^β)}†`
(`bare_jrnl_new_sample4.tex`, Section V.1, Theorem 3 `\label{thm3}`). -/
def recoveryOp (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (I_H : Finset ιH) (I_V : Finset V)
    (D : SignalSpace H V →L[ℂ] EuclideanSpace ℂ W)
    (hD : Function.Injective (D ∘L bandSynthesisOp e ψ φ α β I_H I_V)) :
    EuclideanSpace ℂ W →L[ℂ] SignalSpace H V :=
  bandSynthesisOp e ψ φ α β I_H I_V ∘L
    leftPseudoinverse (D ∘L bandSynthesisOp e ψ φ α β I_H I_V) hD

private lemma recoveryOp_def_priv (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (I_H : Finset ιH) (I_V : Finset V)
    (D : SignalSpace H V →L[ℂ] EuclideanSpace ℂ W)
    (hD : Function.Injective (D ∘L bandSynthesisOp e ψ φ α β I_H I_V)) :
    recoveryOp e ψ φ α β I_H I_V D hD =
      bandSynthesisOp e ψ φ α β I_H I_V ∘L
        leftPseudoinverse (D ∘L bandSynthesisOp e ψ φ α β I_H I_V) hD :=
  rfl

/-- Definitional formula for `recoveryOp`. -/
theorem recoveryOp_def (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (I_H : Finset ιH) (I_V : Finset V)
    (D : SignalSpace H V →L[ℂ] EuclideanSpace ℂ W)
    (hD : Function.Injective (D ∘L bandSynthesisOp e ψ φ α β I_H I_V)) :
    recoveryOp e ψ φ α β I_H I_V D hD =
      bandSynthesisOp e ψ φ α β I_H I_V ∘L
        leftPseudoinverse (D ∘L bandSynthesisOp e ψ φ α β I_H I_V) hD :=
  recoveryOp_def_priv e ψ φ α β I_H I_V D hD

/-- **Theorem 3 (`\label{thm3}`, `bare_jrnl_new_sample4.tex:657-659`) — Exact recovery**:
if `D ∘L bandSynthesisOp e ψ φ α β I_H I_V` is injective, then every `(α, β)`-bandlimited
signal `f ∈ span(Ψ̄^α ⊗ Φ̄^β)` is perfectly reconstructed by `recoveryOp ... D hD (D f) = f`. -/
theorem thm3_exact_recovery (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (I_H : Finset ιH) (I_V : Finset V)
    (D : SignalSpace H V →L[ℂ] EuclideanSpace ℂ W)
    (hD : Function.Injective (D ∘L bandSynthesisOp e ψ φ α β I_H I_V))
    {f : SignalSpace H V}
    (hf : f ∈ Submodule.span ℂ
      (Set.range fun p : I_H × I_V ↦ signalBasis e ψ φ α β (p.1, p.2))) :
    recoveryOp e ψ φ α β I_H I_V D hD (D f) = f := by
  rw [← range_bandSynthesisOp_eq_span] at hf
  rcases hf with ⟨c, rfl⟩
  rw [recoveryOp_def, ContinuousLinearMap.comp_apply]
  change bandSynthesisOp e ψ φ α β I_H I_V
    (leftPseudoinverse (D ∘L bandSynthesisOp e ψ φ α β I_H I_V) hD
      ((D ∘L bandSynthesisOp e ψ φ α β I_H I_V) c)) = _
  rw [leftPseudoinverse_apply_self]
  rfl

/-- **Theorem 3 (rectangular matrix-rank formulation)**:
if `Matrix.rank (toRectMatrix (D ∘L bandSynthesisOp e ψ φ α β I_H I_V)) = I_H.card * I_V.card`,
then `D ∘L bandSynthesisOp ...` is injective and `recoveryOp` perfectly recovers every
`f ∈ span(Ψ̄^α ⊗ Φ̄^β)`. -/
theorem thm3_exact_recovery_of_rank (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (I_H : Finset ιH) (I_V : Finset V)
    (D : SignalSpace H V →L[ℂ] EuclideanSpace ℂ W)
    (hrank : Matrix.rank (toRectMatrix (D ∘L bandSynthesisOp e ψ φ α β I_H I_V)) =
      I_H.card * I_V.card) :
    ∃ hD : Function.Injective (D ∘L bandSynthesisOp e ψ φ α β I_H I_V),
      ∀ f ∈ Submodule.span ℂ
        (Set.range fun p : I_H × I_V ↦ signalBasis e ψ φ α β (p.1, p.2)),
        recoveryOp e ψ φ α β I_H I_V D hD (D f) = f := by
  have hcard : Fintype.card (I_H × I_V) = I_H.card * I_V.card := by simp [Fintype.card_prod]
  have hD : Function.Injective (D ∘L bandSynthesisOp e ψ φ α β I_H I_V) :=
    (injective_iff_rank_toRectMatrix _).mpr (hrank.trans hcard.symm)
  exact ⟨hD, fun f hf ↦ thm3_exact_recovery e ψ φ α β I_H I_V D hD hf⟩

/-- **Theorem 3 (critical-sampling square matrix-rank formulation, `|W| = K`, line 664)**:
when `W = I_H × I_V` and
`Matrix.rank ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (D ∘L bandSynthesisOp ...)) =
I_H.card * I_V.card`, perfect recovery holds on `span(Ψ̄^α ⊗ Φ̄^β)`. -/
theorem thm3_exact_recovery_of_square_rank [DecidableEq ιH] (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (I_H : Finset ιH) (I_V : Finset V)
    (D : SignalSpace H V →L[ℂ] EuclideanSpace ℂ (I_H × I_V))
    (hrank : Matrix.rank ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (D ∘L bandSynthesisOp e ψ φ α β I_H I_V)) = I_H.card * I_V.card) :
    ∃ hD : Function.Injective (D ∘L bandSynthesisOp e ψ φ α β I_H I_V),
      ∀ f ∈ Submodule.span ℂ
        (Set.range fun p : I_H × I_V ↦ signalBasis e ψ φ α β (p.1, p.2)),
        recoveryOp e ψ φ α β I_H I_V D hD (D f) = f := by
  rw [← toRectMatrix_eq_toEuclideanCLM_symm (D ∘L bandSynthesisOp e ψ φ α β I_H I_V)] at hrank
  exact thm3_exact_recovery_of_rank e ψ φ α β I_H I_V D hrank

/-- **Theorem 3 (projection property, `bare_jrnl_new_sample4.tex:661`)**:
`R ∘L D` is an idempotent projection operator onto `span(Ψ̄^α ⊗ Φ̄^β)`. -/
theorem thm3_projection (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (I_H : Finset ιH) (I_V : Finset V)
    (D : SignalSpace H V →L[ℂ] EuclideanSpace ℂ W)
    (hD : Function.Injective (D ∘L bandSynthesisOp e ψ φ α β I_H I_V)) :
    ((recoveryOp e ψ φ α β I_H I_V D hD ∘L D) ∘L (recoveryOp e ψ φ α β I_H I_V D hD ∘L D) =
      recoveryOp e ψ φ α β I_H I_V D hD ∘L D) ∧
    (LinearMap.range
      ((recoveryOp e ψ φ α β I_H I_V D hD ∘L D :
        SignalSpace H V →ₗ[ℂ] SignalSpace H V)) =
      Submodule.span ℂ
        (Set.range fun p : I_H × I_V ↦ signalBasis e ψ φ α β (p.1, p.2))) := by
  constructor
  · apply ContinuousLinearMap.ext
    intro f
    rw [ContinuousLinearMap.comp_apply]
    refine thm3_exact_recovery e ψ φ α β I_H I_V D hD ?_
    rw [← range_bandSynthesisOp_eq_span]
    exact ⟨leftPseudoinverse (D ∘L bandSynthesisOp e ψ φ α β I_H I_V) hD (D f), rfl⟩
  · apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      rw [← range_bandSynthesisOp_eq_span]
      exact ⟨leftPseudoinverse (D ∘L bandSynthesisOp e ψ φ α β I_H I_V) hD (D f), rfl⟩
    · intro f hf
      refine ⟨f, ?_⟩
      change recoveryOp e ψ φ α β I_H I_V D hD (D f) = f
      exact thm3_exact_recovery e ψ φ α β I_H I_V D hD hf

/-- **Sampling cardinality necessity (`bare_jrnl_new_sample4.tex:664`)**:
when `Fintype.card W < I_H.card * I_V.card`, no linear map `R : ℂ^W →ₗ[ℂ] S(H, G)` can satisfy
`R (D f) = f` for all `f ∈ span(Ψ̄^α ⊗ Φ̄^β)`. -/
theorem thm3_cardinality_necessary (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (I_H : Finset ιH) (I_V : Finset V)
    (D : SignalSpace H V →L[ℂ] EuclideanSpace ℂ W)
    (hcard : Fintype.card W < I_H.card * I_V.card) :
    ¬ ∃ R : EuclideanSpace ℂ W →ₗ[ℂ] SignalSpace H V,
      ∀ f ∈ Submodule.span ℂ
        (Set.range fun p : I_H × I_V ↦ signalBasis e ψ φ α β (p.1, p.2)),
        R (D f) = f := by
  rintro ⟨R, hR⟩
  let B : EuclideanSpace ℂ (I_H × I_V) →ₗ[ℂ] SignalSpace H V :=
    (bandSynthesisOp e ψ φ α β I_H I_V : EuclideanSpace ℂ (I_H × I_V) →ₗ[ℂ] SignalSpace H V)
  have hcomp :
      (R.comp ((D : SignalSpace H V →ₗ[ℂ] EuclideanSpace ℂ W).comp B)) = B := by
    apply LinearMap.ext
    intro c
    exact hR (B c) (by rw [← range_bandSynthesisOp_eq_span]; exact ⟨c, rfl⟩)
  have hinjDB :
      Function.Injective ((D : SignalSpace H V →ₗ[ℂ] EuclideanSpace ℂ W).comp B) := by
    intro c₁ c₂ heq
    apply bandSynthesisOp_injective e ψ φ α β I_H I_V
    have h1 := congrArg R heq
    have hc₁ : R (D (B c₁)) = B c₁ := LinearMap.congr_fun hcomp c₁
    have hc₂ : R (D (B c₂)) = B c₂ := LinearMap.congr_fun hcomp c₂
    exact hc₁.symm.trans (h1.trans hc₂)
  have hfin := LinearMap.finrank_le_finrank_of_injective hinjDB
  rw [finrank_euclideanSpace, finrank_euclideanSpace, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_coe] at hfin
  omega

end Theorem3

section ConcreteSamplingAndWitness

/-- Coordinate-selection sampling matrix `D_{i, j} = 1` if `j = w i`, `0` otherwise
(`bare_jrnl_new_sample4.tex`, Eq. 650). -/
def samplingMatrix {W J : Type*} [DecidableEq J] (w : W → J) : Matrix W J ℂ :=
  fun i j ↦ if j = w i then 1 else 0

/-- Coordinate-selection sampling operator `x ↦ (x (w i))_{i ∈ W}` induced by `samplingMatrix w`. -/
def coordSamplingOp {W J : Type*} [Fintype W] [Fintype J] (w : W → J) :
    EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ W :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : W ↦ x (w i))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (Real.sqrt (Fintype.card W))
    fun x ↦ by
      have hsq :
          ‖WithLp.toLp 2 (fun i : W ↦ x (w i))‖ ^ 2 ≤
            (Real.sqrt (Fintype.card W) * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), PiLp.norm_sq_eq_of_L2]
        have hterm : ∀ i : W, ‖x (w i)‖ ^ 2 ≤ ‖x‖ ^ 2 := fun i ↦
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (PiLp.norm_apply_le x (w i))
        calc
          ∑ i : W, ‖x (w i)‖ ^ 2 ≤ ∑ _ : W, ‖x‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hterm i
          _ = (Fintype.card W : ℝ) * ‖x‖ ^ 2 := by simp
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- `coordSamplingOp w` acts by matrix-vector multiplication with `samplingMatrix w` (Eq. 650). -/
theorem coordSamplingOp_apply_eq_mulVec {W J : Type*} [Fintype W] [Fintype J] [DecidableEq J]
    (w : W → J) (x : EuclideanSpace ℂ J) (i : W) :
    coordSamplingOp w x i = ∑ j : J, samplingMatrix w i j * x j := by
  have hL : coordSamplingOp w x i = x (w i) := rfl
  have hR : (∑ j : J, samplingMatrix w i j * x j) = x (w i) := by
    simp [samplingMatrix]
  exact hL.trans hR.symm

/-- Selecting the spectral coordinates `I_H × I_V` via `coordSamplingOp` gives a left-invertible
(hence injective) composite with `bandSynthesisOp`. -/
theorem coordSamplingOp_spectral_injective {H ιH V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype V] [DecidableEq V] [Fintype ιH]
    (e ψ : HilbertBasis ιH ℂ H) (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V))
    (α β : ℝ) (I_H : Finset ιH) (I_V : Finset V) :
    let reprEucl : SignalSpace H V →L[ℂ] EuclideanSpace ℂ (ιH × V) :=
      LinearMap.mkContinuous
        { toFun := fun f ↦ WithLp.toLp 2 (fun ij : ιH × V ↦ (signalBasis e ψ φ α β).repr f ij)
          map_add' := fun f g ↦ by ext ij; simp
          map_smul' := fun a f ↦ by ext ij; simp }
        1
        fun f ↦ by
          rw [one_mul]
          have hsq :
              ‖WithLp.toLp 2 (fun ij : ιH × V ↦ (signalBasis e ψ φ α β).repr f ij)‖ ^ 2 =
                ‖f‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2, ← (signalBasis e ψ φ α β).repr.norm_map f]
            have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
              ((signalBasis e ψ φ α β).repr f)
            simp only [ENNReal.toReal_ofNat, Real.rpow_two, tsum_fintype] at hlp
            exact hlp.symm
          exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le
    let D : SignalSpace H V →L[ℂ] EuclideanSpace ℂ (I_H × I_V) :=
      coordSamplingOp (fun p : I_H × I_V ↦ (p.1.1, p.2.1)) ∘L reprEucl
    Function.Injective (D ∘L bandSynthesisOp e ψ φ α β I_H I_V) := by
  classical
  intro reprEucl D
  have hid : D ∘L bandSynthesisOp e ψ φ α β I_H I_V =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (I_H × I_V)) := by
    ext c p
    have hcoeff : ∀ q : I_H × I_V,
        (reprEucl (signalBasis e ψ φ α β ((q.1 : ιH), (q.2 : V)))) ((p.1 : ιH), (p.2 : V)) =
          if q = p then (1 : ℂ) else 0 := by
      intro q
      change (signalBasis e ψ φ α β).repr
        (signalBasis e ψ φ α β ((q.1 : ιH), (q.2 : V))) ((p.1 : ιH), (p.2 : V)) = _
      rw [(signalBasis e ψ φ α β).repr_self, lp.single_apply]
      have hqp : ((q.1 : ιH), (q.2 : V)) = ((p.1 : ιH), (p.2 : V)) ↔ q = p := by
        rcases p with ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩
        rcases q with ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
        simp only [Prod.mk.injEq, Subtype.mk.injEq]
      by_cases h : q = p
      · subst h; simp
      · have h' : ((q.1 : ιH), (q.2 : V)) ≠ ((p.1 : ιH), (p.2 : V)) := mt hqp.mp h
        simp [h, h']
    have hD : D (bandSynthesisOp e ψ φ α β I_H I_V c) p =
        (reprEucl (bandSynthesisOp e ψ φ α β I_H I_V c)) ((p.1 : ιH), (p.2 : V)) := rfl
    rw [ContinuousLinearMap.comp_apply, hD, bandSynthesisOp_apply, map_sum,
      WithLp.ofLp_sum, Finset.sum_apply, ContinuousLinearMap.id_apply]
    have hterm : ∀ q : I_H × I_V,
        (reprEucl (c q • signalBasis e ψ φ α β ((q.1 : ιH), (q.2 : V))))
          ((p.1 : ιH), (p.2 : V)) = if q = p then c q else 0 := by
      intro q
      rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hcoeff q]
      split_ifs <;> simp
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hid]
  exact Function.injective_id

/-- Concrete `L²(Ω, μ)` kernel/local-averaging sampling operator on `SignalSpace (Lp ℂ 2 μ) V`
(`bare_jrnl_new_sample4.tex`, Section V.1, line 640 & Eqs. 650–654): for sampling kernels
`K : W → Lp ℂ 2 μ` and sampled vertices `vSample : W → V`, evaluates
`w ↦ ⟪K w, f (vSample w)⟫_ℂ = ∫ ω, star (K w ω) * f (vSample w) ω ∂μ`. -/
def l2KernelSamplingOp {Ω V W : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [Fintype V] [Fintype W] (K : W → Lp ℂ 2 μ) (vSample : W → V) :
    SignalSpace (Lp ℂ 2 μ) V →L[ℂ] EuclideanSpace ℂ W :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ WithLp.toLp 2 (fun w : W ↦ ⟪K w, f (vSample w)⟫_ℂ)
      map_add' := fun f g ↦ by ext w; simp [inner_add_right]
      map_smul' := fun c f ↦ by ext w; simp [inner_smul_right] }
    (Real.sqrt (∑ w : W, ‖K w‖ ^ 2))
    fun f ↦ by
      have hsq :
          ‖WithLp.toLp 2 (fun w : W ↦ ⟪K w, f (vSample w)⟫_ℂ)‖ ^ 2 ≤
            (Real.sqrt (∑ w : W, ‖K w‖ ^ 2) * ‖f‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          PiLp.norm_sq_eq_of_L2]
        calc
          ∑ w : W, ‖⟪K w, f (vSample w)⟫_ℂ‖ ^ 2
              ≤ ∑ w : W, (‖K w‖ * ‖f (vSample w)‖) ^ 2 :=
                Finset.sum_le_sum fun w _ ↦ (sq_le_sq₀ (norm_nonneg _)
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
                  (norm_inner_le_norm _ _)
          _ ≤ ∑ w : W, ‖K w‖ ^ 2 * ‖f‖ ^ 2 := by
                refine Finset.sum_le_sum fun w _ ↦ ?_
                rw [mul_pow]
                exact mul_le_mul_of_nonneg_left
                  ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
                    (PiLp.norm_apply_le f (vSample w))) (sq_nonneg _)
          _ = (∑ w : W, ‖K w‖ ^ 2) * ‖f‖ ^ 2 := by rw [Finset.sum_mul]
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

private lemma l2KernelSamplingOp_apply_priv {Ω V W : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [Fintype V] [Fintype W] (K : W → Lp ℂ 2 μ) (vSample : W → V)
    (f : SignalSpace (Lp ℂ 2 μ) V) (w : W) :
    l2KernelSamplingOp μ K vSample f w = ⟪K w, f (vSample w)⟫_ℂ :=
  rfl

/-- Pointwise evaluation of `l2KernelSamplingOp`. -/
@[simp]
theorem l2KernelSamplingOp_apply {Ω V W : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [Fintype V] [Fintype W] (K : W → Lp ℂ 2 μ) (vSample : W → V)
    (f : SignalSpace (Lp ℂ 2 μ) V) (w : W) :
    l2KernelSamplingOp μ K vSample f w = ⟪K w, f (vSample w)⟫_ℂ :=
  l2KernelSamplingOp_apply_priv μ K vSample f w

/-- Concrete pointwise evaluation operator at `(ωSample w, vSample w) ∈ Ω × V` for finite-band
signals with continuous rotated eigenfunctions `ψRotCont : I_H → Ω → ℂ`
(`bare_jrnl_new_sample4.tex`, Section V.1, line 640 & Eqs. 650–654). -/
def l2PointwiseBandEval {Ω V W : Type*} [Fintype V] [Fintype W]
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (β : ℝ)
    {ιH : Type*} (I_H : Finset ιH) (I_V : Finset V)
    (ψRotCont : I_H → Ω → ℂ) (ωSample : W → Ω) (vSample : W → V) :
    EuclideanSpace ℂ (I_H × I_V) →L[ℂ] EuclideanSpace ℂ W :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ WithLp.toLp 2 (fun w : W ↦
        ∑ p : I_H × I_V, c p * (ψRotCont p.1 (ωSample w) * phiRot φ β p.2 (vSample w)))
      map_add' := fun c d ↦ by
        ext w; simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        ext w; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
          Finset.mul_sum] }
    (Real.sqrt (∑ w : W, ∑ p : I_H × I_V,
      ‖ψRotCont p.1 (ωSample w) * phiRot φ β p.2 (vSample w)‖ ^ 2))
    fun c ↦ by
      have hsq :
          ‖WithLp.toLp 2 (fun w : W ↦
            ∑ p : I_H × I_V, c p * (ψRotCont p.1 (ωSample w) * phiRot φ β p.2 (vSample w)))‖ ^ 2 ≤
          (Real.sqrt (∑ w : W, ∑ p : I_H × I_V,
            ‖ψRotCont p.1 (ωSample w) * phiRot φ β p.2 (vSample w)‖ ^ 2) * ‖c‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), PiLp.norm_sq_eq_of_L2]
        have hsum_w :
            (∑ w : W,
              ‖∑ p : I_H × I_V,
                c p * (ψRotCont p.1 (ωSample w) * phiRot φ β p.2 (vSample w))‖ ^ 2) ≤
            ∑ w : W,
              ‖c‖ ^ 2 *
                (∑ p : I_H × I_V,
                  ‖ψRotCont p.1 (ωSample w) * phiRot φ β p.2 (vSample w)‖ ^ 2) := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          have h1 := norm_sum_le (Finset.univ : Finset (I_H × I_V))
            (fun p ↦ c p * (ψRotCont p.1 (ωSample w) * phiRot φ β p.2 (vSample w)))
          have h2 :
              (∑ p : I_H × I_V,
                ‖c p * (ψRotCont p.1 (ωSample w) * phiRot φ β p.2 (vSample w))‖) ^ 2 ≤
              (∑ p : I_H × I_V, ‖c p‖ ^ 2) *
                (∑ p : I_H × I_V,
                  ‖ψRotCont p.1 (ωSample w) * phiRot φ β p.2 (vSample w)‖ ^ 2) := by
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (I_H × I_V))
              (fun p ↦ ‖c p‖)
              (fun p ↦ ‖ψRotCont p.1 (ωSample w) * phiRot φ β p.2 (vSample w)‖)
            simpa only [← norm_mul] using hcs
          have h3 := le_trans ((sq_le_sq₀ (norm_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr h1) h2
          rw [PiLp.norm_sq_eq_of_L2]
          exact h3
        calc
          (∑ w : W,
            ‖∑ p : I_H × I_V,
              c p * (ψRotCont p.1 (ωSample w) * phiRot φ β p.2 (vSample w))‖ ^ 2)
              ≤ ∑ w : W, ‖c‖ ^ 2 *
                  (∑ p : I_H × I_V,
                    ‖ψRotCont p.1 (ωSample w) * phiRot φ β p.2 (vSample w)‖ ^ 2) := hsum_w
          _ = (∑ w : W, ∑ p : I_H × I_V,
                ‖ψRotCont p.1 (ωSample w) * phiRot φ β p.2 (vSample w)‖ ^ 2) * ‖c‖ ^ 2 := by
              rw [← Finset.mul_sum, mul_comm]
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- When `K w` reproduces point evaluation on `ψRotCont` at `ωSample w`, `l2KernelSamplingOp`
composed with `bandSynthesisOp` equals exact pointwise evaluation `l2PointwiseBandEval` on
`Ω × V`. -/
theorem l2KernelSamplingOp_comp_bandSynthesisOp_eq_pointwise
    {Ω ιH V W : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [Fintype V] [DecidableEq V] [Fintype W]
    (e ψ : HilbertBasis ιH ℂ (Lp ℂ 2 μ))
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (I_H : Finset ιH) (I_V : Finset V)
    (ψRotCont : I_H → Ω → ℂ) (K : W → Lp ℂ 2 μ)
    (ωSample : W → Ω) (vSample : W → V)
    (hrep : ∀ (w : W) (i : I_H), ⟪K w, psiRot e ψ α i.1⟫_ℂ = ψRotCont i (ωSample w)) :
    l2KernelSamplingOp μ K vSample ∘L bandSynthesisOp e ψ φ α β I_H I_V =
      l2PointwiseBandEval φ β I_H I_V ψRotCont ωSample vSample := by
  ext c w
  rw [ContinuousLinearMap.comp_apply, l2KernelSamplingOp_apply, bandSynthesisOp_apply]
  have hcoord :
      (∑ p : I_H × I_V, c p • signalBasis e ψ φ α β (p.1, p.2)) (vSample w) =
        ∑ p : I_H × I_V, (c p * phiRot φ β p.2 (vSample w)) • psiRot e ψ α p.1 := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      signalBasis_apply, tenBasis_apply, signalToTensorEquiv_symm_tmulH, smul_smul]
  rw [hcoord, inner_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [inner_smul_right, hrep w p.1]
  change (c p * phiRot φ β p.2 (vSample w)) * ψRotCont p.1 (ωSample w) =
    c p * (ψRotCont p.1 (ωSample w) * phiRot φ β p.2 (vSample w))
  ring

/-- Unconditional non-degenerate witness showing the hypotheses of Theorem 3 are jointly
satisfied on the infinite-dimensional Hilbert space `H = L²([0, 1])` with `|I_H| = 2`,
`|I_V| = 2`, `|W| = 4`, and a concrete `L²(Ω)` kernel sampling operator `D`. -/
theorem exists_thm3_l2_witness :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    ∃ (ιH : Type) (e ψ : HilbertBasis ιH ℂ (Lp ℂ 2 μ))
      (φ : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)))
      (I_H : Finset ιH) (I_V : Finset (Fin 2))
      (D : SignalSpace (Lp ℂ 2 μ) (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 4)),
      0 < I_H.card * I_V.card ∧
      I_H.card * I_V.card = Fintype.card (Fin 4) ∧
      ∃ hD : Function.Injective (D ∘L bandSynthesisOp e ψ φ 0 0 I_H I_V),
        ∀ f ∈ Submodule.span ℂ
          (Set.range fun p : I_H × I_V ↦ signalBasis e ψ φ 0 0 (p.1, p.2)),
          recoveryOp e ψ φ 0 0 I_H I_V D hD (D f) = f := by
  classical
  intro μ
  have hμ_lt_top : μ Set.univ < ⊤ := by simp [μ, Real.volume_Icc]
  have : IsFiniteMeasure μ := ⟨hμ_lt_top⟩
  rcases exists_hilbertBasis ℂ (Lp ℂ 2 μ) with ⟨ιH, b, _⟩
  have hinf_ι : Infinite ιH := by
    by_contra hfin
    have : Finite ιH := not_infinite_iff_finite.mp hfin
    let _ : Fintype ιH := Fintype.ofFinite ιH
    have hspan : Submodule.span ℂ (Set.range b) = ⊤ := by
      rw [eq_top_iff]
      intro f _
      have hsum : f = ∑ i : ιH, b.repr f i • b i :=
        HasSum.unique (b.hasSum_repr f) (hasSum_fintype _)
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hfinDim : Module.Finite ℂ (Lp ℂ 2 μ) :=
      Module.Finite.of_surjective (Finsupp.linearCombination ℂ b) fun f ↦
        ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ b.repr f i), by
          simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype,
            ← HasSum.unique (b.hasSum_repr f) (hasSum_fintype _)]⟩
    have hrank_le : Module.finrank ℂ (Lp ℂ 2 μ) ≤ Fintype.card ιH := by
      have h1 : Module.finrank ℂ (⊤ : Submodule ℂ (Lp ℂ 2 μ)) ≤ Fintype.card ιH := by
        rw [← hspan]
        refine (finrank_span_le_card (Set.range b)).trans ?_
        rw [Set.toFinset_range]
        exact (Finset.card_image_le).trans_eq Finset.card_univ
      simpa only [finrank_top] using h1
    let N := Fintype.card ιH + 1
    let seg : Fin N → Set ℝ := fun k ↦ Set.Ioo ((1 / 2 : ℝ) ^ (k.1 + 1)) ((1 / 2 : ℝ) ^ k.1)
    have hseg_meas : ∀ k : Fin N, MeasurableSet (seg k) := fun _ ↦ measurableSet_Ioo
    have hseg_pos : ∀ k : Fin N, 0 < μ (seg k) := by
      intro k
      have hlt : (1 / 2 : ℝ) ^ (k.1 + 1) < (1 / 2 : ℝ) ^ k.1 :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self k.1)
      have hsub : seg k ⊆ Set.Icc (0 : ℝ) 1 := by
        intro x hx
        refine ⟨le_trans (pow_nonneg (by norm_num) _) hx.1.le, ?_⟩
        exact le_trans hx.2.le (pow_le_one₀ (by norm_num) (by norm_num))
      rw [Measure.restrict_apply (hseg_meas k), Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
    let raw : Fin N → Lp ℂ 2 μ := fun k ↦
      indicatorConstLp 2 (hseg_meas k) (measure_ne_top μ _) (1 : ℂ)
    have hraw_ne : ∀ k : Fin N, raw k ≠ 0 := by
      intro k h
      have hnorm := congrArg norm h
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_zero, norm_one, one_mul,
        Real.rpow_eq_zero measureReal_nonneg (by norm_num)] at hnorm
      have hmeas := ((ENNReal.toReal_eq_zero_iff _).mp hnorm).resolve_right (measure_ne_top μ _)
      exact (hseg_pos k).ne' hmeas
    let w : Fin N → Lp ℂ 2 μ := fun k ↦ (‖raw k‖⁻¹ : ℂ) • raw k
    have hw_orth : Orthonormal ℂ w := by
      rw [orthonormal_iff_ite]
      intro j k
      by_cases hjk : j = k
      · subst hjk
        have hw1 : ‖w j‖ = 1 := by
          simp [w, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hraw_ne j))]
        simp only [ite_true, inner_self_eq_norm_sq_to_K, hw1]
        norm_num
      · have hne : j ≠ k := hjk
        simp only [hne, ↓reduceIte]
        rw [inner_smul_left, inner_smul_right]
        have hdisj : Disjoint (seg j) (seg k) := by
          rw [Set.disjoint_left]
          intro x hxj hxk
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hle : (1 / 2 : ℝ) ^ k.1 ≤ (1 / 2 : ℝ) ^ (j.1 + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)
            linarith [hxj.1, hxk.2]
          · have hle : (1 / 2 : ℝ) ^ j.1 ≤ (1 / 2 : ℝ) ^ (k.1 + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hgt)
            linarith [hxk.1, hxj.2]
        have hinner0 : ⟪raw j, raw k⟫_ℂ = 0 := by
          rw [L2.inner_def]
          refine integral_eq_zero_of_ae ?_
          have hj_ae := indicatorConstLp_coeFn (p := 2) (hs := hseg_meas j)
            (hμs := measure_ne_top μ _) (c := (1 : ℂ))
          have hk_ae := indicatorConstLp_coeFn (p := 2) (hs := hseg_meas k)
            (hμs := measure_ne_top μ _) (c := (1 : ℂ))
          filter_upwards [hj_ae, hk_ae] with x hxj hxk
          rw [hxj, hxk]
          by_cases hx : x ∈ seg j
          · have hxk' : x ∉ seg k := Set.disjoint_left.mp hdisj hx
            simp [hx, hxk']
          · simp [hx]
        rw [hinner0, mul_zero, mul_zero]
    have hcard_le := hw_orth.linearIndependent.fintype_card_le_finrank
    simp only [Fintype.card_fin, N] at hcard_le
    omega
  obtain ⟨sH, hsH⟩ := Infinite.exists_subset_card_eq ιH 2
  let I_V : Finset (Fin 2) := Finset.univ
  let φ := EuclideanSpace.basisFun (Fin 2) ℂ
  let eqv : Fin 4 ≃ sH × I_V :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, hsH, I_V])).symm
  let K : Fin 4 → Lp ℂ 2 μ := fun w ↦ b (eqv w).1.1
  let vSample : Fin 4 → Fin 2 := fun w ↦ (eqv w).2.1
  let D := l2KernelSamplingOp μ K vSample
  have hD : Function.Injective (D ∘L bandSynthesisOp b b φ 0 0 sH I_V) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    ext p
    have hw := congrArg (fun x : EuclideanSpace ℂ (Fin 4) ↦ x (eqv.symm p)) hc
    rw [ContinuousLinearMap.comp_apply, l2KernelSamplingOp_apply,
      bandSynthesisOp_apply] at hw
    have hcoord :
        (∑ q : sH × I_V, c q • signalBasis b b φ 0 0 (q.1, q.2)) (vSample (eqv.symm p)) =
          ∑ q : sH × I_V,
            (c q * phiRot φ 0 q.2 (vSample (eqv.symm p))) • psiRot b b 0 q.1 := by
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        signalBasis_apply, tenBasis_apply, signalToTensorEquiv_symm_tmulH, smul_smul]
    rw [hcoord, inner_sum] at hw
    have hterm : ∀ q : sH × I_V,
        ⟪K (eqv.symm p),
          (c q * phiRot φ 0 q.2 (vSample (eqv.symm p))) • psiRot b b 0 q.1⟫_ℂ =
          if q = p then c q else 0 := by
      intro q
      rw [inner_smul_right, psiRot_zero_apply, phiRot_zero_apply]
      have hK : K (eqv.symm p) = b p.1.1 := by simp [K]
      have hv : vSample (eqv.symm p) = p.2.1 := by simp [vSample]
      rw [hK, hv, EuclideanSpace.basisFun_apply]
      rw [orthonormal_iff_ite.mp b.orthonormal p.1.1 q.1.1]
      by_cases hqp : q = p
      · subst hqp; simp
      · have hne : ¬ (p.1.1 = q.1.1 ∧ p.2.1 = q.2.1) := by
          rintro ⟨h1', h2'⟩
          apply hqp
          rcases p with ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩
          rcases q with ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
          simp only [Prod.mk.injEq, Subtype.mk.injEq]
          exact ⟨h1'.symm, h2'.symm⟩
        by_cases h1' : p.1.1 = q.1.1
        · have h2' : p.2.1 ≠ q.2.1 := fun h2' ↦ hne ⟨h1', h2'⟩
          simp [hqp, h1', h2']
        · simp [hqp, h1']
    simp_rw [hterm] at hw
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hw
    exact hw
  refine ⟨ιH, b, b, φ, sH, I_V, D, ?_, ?_, hD,
    fun f hf ↦ thm3_exact_recovery b b φ 0 0 sH I_V D hD hf⟩
  · simp [hsH, I_V]
  · simp [hsH, I_V]

end ConcreteSamplingAndWitness

section OptimalSamplingAndNoise

/-- Exact noise propagation identity (`bare_jrnl_new_sample4.tex`, Eq. 675):
for `f ∈ span(Ψ̄^α ⊗ Φ̄^β)` and `f_tilde = D f + n`, `R f_tilde - f = R n`. -/
theorem noisy_recovery_error_eq {H ιH V W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype V] [DecidableEq V] [Fintype W]
    (e ψ : HilbertBasis ιH ℂ H) (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V))
    (α β : ℝ) (I_H : Finset ιH) (I_V : Finset V)
    (D : SignalSpace H V →L[ℂ] EuclideanSpace ℂ W)
    (hD : Function.Injective (D ∘L bandSynthesisOp e ψ φ α β I_H I_V))
    {f : SignalSpace H V}
    (hf : f ∈ Submodule.span ℂ
      (Set.range fun p : I_H × I_V ↦ signalBasis e ψ φ α β (p.1, p.2)))
    (n : EuclideanSpace ℂ W) :
    recoveryOp e ψ φ α β I_H I_V D hD (D f + n) - f =
      recoveryOp e ψ φ α β I_H I_V D hD n := by
  rw [map_add, thm3_exact_recovery e ψ φ α β I_H I_V D hD hf, add_sub_cancel_left]

/-- **Noisy recovery error bound (`bare_jrnl_new_sample4.tex`, Eqs. 680–682)**:
`‖f_rec - f‖ ≤ ‖Ψ̄^α ⊗ Φ̄^β‖ * ‖{D (Ψ̄^α ⊗ Φ̄^β)}†‖ * ‖n‖`. -/
theorem noisy_recovery_error_le {H ιH V W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype V] [DecidableEq V] [Fintype W]
    (e ψ : HilbertBasis ιH ℂ H) (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V))
    (α β : ℝ) (I_H : Finset ιH) (I_V : Finset V)
    (D : SignalSpace H V →L[ℂ] EuclideanSpace ℂ W)
    (hD : Function.Injective (D ∘L bandSynthesisOp e ψ φ α β I_H I_V))
    {f : SignalSpace H V}
    (hf : f ∈ Submodule.span ℂ
      (Set.range fun p : I_H × I_V ↦ signalBasis e ψ φ α β (p.1, p.2)))
    (n : EuclideanSpace ℂ W) :
    ‖recoveryOp e ψ φ α β I_H I_V D hD (D f + n) - f‖ ≤
      ‖bandSynthesisOp e ψ φ α β I_H I_V‖ *
        ‖leftPseudoinverse (D ∘L bandSynthesisOp e ψ φ α β I_H I_V) hD‖ * ‖n‖ := by
  rw [noisy_recovery_error_eq e ψ φ α β I_H I_V D hD hf n, recoveryOp_def,
    ContinuousLinearMap.comp_apply]
  calc
    ‖bandSynthesisOp e ψ φ α β I_H I_V
        (leftPseudoinverse (D ∘L bandSynthesisOp e ψ φ α β I_H I_V) hD n)‖
        ≤ ‖bandSynthesisOp e ψ φ α β I_H I_V‖ *
            ‖leftPseudoinverse (D ∘L bandSynthesisOp e ψ φ α β I_H I_V) hD n‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖bandSynthesisOp e ψ φ α β I_H I_V‖ *
          (‖leftPseudoinverse (D ∘L bandSynthesisOp e ψ φ α β I_H I_V) hD‖ * ‖n‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖bandSynthesisOp e ψ φ α β I_H I_V‖ *
          ‖leftPseudoinverse (D ∘L bandSynthesisOp e ψ φ α β I_H I_V) hD‖ * ‖n‖ :=
        (mul_assoc _ _ _).symm

/-- Simplified noisy recovery error bound using `‖bandSynthesisOp ...‖ ≤ 1`:
`‖f_rec - f‖ ≤ ‖{D (Ψ̄^α ⊗ Φ̄^β)}†‖ * ‖n‖`. -/
theorem noisy_recovery_error_le_pseudoinverse {H ιH V W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype V] [DecidableEq V] [Fintype W]
    (e ψ : HilbertBasis ιH ℂ H) (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V))
    (α β : ℝ) (I_H : Finset ιH) (I_V : Finset V)
    (D : SignalSpace H V →L[ℂ] EuclideanSpace ℂ W)
    (hD : Function.Injective (D ∘L bandSynthesisOp e ψ φ α β I_H I_V))
    {f : SignalSpace H V}
    (hf : f ∈ Submodule.span ℂ
      (Set.range fun p : I_H × I_V ↦ signalBasis e ψ φ α β (p.1, p.2)))
    (n : EuclideanSpace ℂ W) :
    ‖recoveryOp e ψ φ α β I_H I_V D hD (D f + n) - f‖ ≤
      ‖leftPseudoinverse (D ∘L bandSynthesisOp e ψ φ α β I_H I_V) hD‖ * ‖n‖ := by
  calc
    ‖recoveryOp e ψ φ α β I_H I_V D hD (D f + n) - f‖
        ≤ ‖bandSynthesisOp e ψ φ α β I_H I_V‖ *
            ‖leftPseudoinverse (D ∘L bandSynthesisOp e ψ φ α β I_H I_V) hD‖ * ‖n‖ :=
          noisy_recovery_error_le e ψ φ α β I_H I_V D hD hf n
    _ ≤ 1 * ‖leftPseudoinverse (D ∘L bandSynthesisOp e ψ φ α β I_H I_V) hD‖ * ‖n‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right (norm_bandSynthesisOp_le_one e ψ φ α β I_H I_V)
            (norm_nonneg _)
    _ = ‖leftPseudoinverse (D ∘L bandSynthesisOp e ψ φ α β I_H I_V) hD‖ * ‖n‖ := by
          rw [one_mul]

section SigmaMin

variable {κ W : Type*} [Fintype κ] [Fintype W]

/-- Minimum singular value `σ_min(M) = inf { ‖M c‖ | ‖c‖ = 1 }` of a bounded linear operator
`M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W` (`bare_jrnl_new_sample4.tex`, Eq. 687). -/
def sigmaMin (M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W) : ℝ :=
  sInf {r : ℝ | ∃ c : EuclideanSpace ℂ κ, ‖c‖ = 1 ∧ r = ‖M c‖}

private lemma unitNormValues_nonempty (M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W)
    [Nonempty κ] :
    {r : ℝ | ∃ c : EuclideanSpace ℂ κ, ‖c‖ = 1 ∧ r = ‖M c‖}.Nonempty := by
  let i₀ : κ := Classical.arbitrary κ
  refine ⟨‖M (EuclideanSpace.basisFun κ ℂ i₀)‖,
    EuclideanSpace.basisFun κ ℂ i₀, ?_, rfl⟩
  exact (EuclideanSpace.basisFun κ ℂ).orthonormal.1 i₀

private lemma unitNormValues_bddBelow (M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W) :
    BddBelow {r : ℝ | ∃ c : EuclideanSpace ℂ κ, ‖c‖ = 1 ∧ r = ‖M c‖} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨c, _, rfl⟩
  exact norm_nonneg _

/-- Lower-bound inequality `sigmaMin M * ‖c‖ ≤ ‖M c‖` for all `c : EuclideanSpace ℂ κ`. -/
theorem sigmaMin_mul_norm_le (M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W)
    (c : EuclideanSpace ℂ κ) :
    sigmaMin M * ‖c‖ ≤ ‖M c‖ := by
  by_cases hc : c = 0
  · simp [hc]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let u : EuclideanSpace ℂ κ := (‖c‖⁻¹ : ℂ) • c
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hle : sigmaMin M ≤ ‖M u‖ :=
      csInf_le (unitNormValues_bddBelow M) ⟨u, hu, rfl⟩
    have hMu : ‖M u‖ = ‖c‖⁻¹ * ‖M c‖ := by simp [u, map_smul, norm_smul]
    rw [hMu] at hle
    calc
      sigmaMin M * ‖c‖ ≤ (‖c‖⁻¹ * ‖M c‖) * ‖c‖ :=
        mul_le_mul_of_nonneg_right hle hpos.le
      _ = ‖M c‖ := by
        rw [mul_comm (‖c‖⁻¹) ‖M c‖, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

/-- Compactness of the unit sphere guarantees a unit vector attaining `‖M c‖ = sigmaMin M`. -/
theorem exists_unit_norm_apply_eq_sigmaMin (M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W)
    [Nonempty κ] :
    ∃ c : EuclideanSpace ℂ κ, ‖c‖ = 1 ∧ ‖M c‖ = sigmaMin M := by
  let i₀ : κ := Classical.arbitrary κ
  have hne : (Metric.sphere (0 : EuclideanSpace ℂ κ) 1).Nonempty :=
    ⟨EuclideanSpace.basisFun κ ℂ i₀,
      mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun κ ℂ).orthonormal.1 i₀)⟩
  obtain ⟨c_min, hc_mem, hc_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℂ κ) 1).exists_isMinOn hne
      (M.continuous.norm.continuousOn)
  have hc_norm : ‖c_min‖ = 1 := mem_sphere_zero_iff_norm.mp hc_mem
  refine ⟨c_min, hc_norm, le_antisymm ?_ ?_⟩
  · refine le_csInf (unitNormValues_nonempty M) ?_
    rintro _ ⟨c, hc, rfl⟩
    exact hc_min (mem_sphere_zero_iff_norm.mpr hc)
  · exact csInf_le (unitNormValues_bddBelow M) ⟨c_min, hc_norm, rfl⟩

/-- When `M` is injective and `κ` is nonempty, `0 < sigmaMin M`. -/
theorem sigmaMin_pos (M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W)
    (hM : Function.Injective M) [Nonempty κ] :
    0 < sigmaMin M := by
  obtain ⟨c_min, hc_norm, hc_eq⟩ := exists_unit_norm_apply_eq_sigmaMin M
  rw [← hc_eq, norm_pos_iff]
  intro hzero
  have hc0 : c_min = 0 := hM (hzero.trans (map_zero M).symm)
  rw [hc0, norm_zero] at hc_norm
  exact zero_ne_one hc_norm

/-- **Minimum singular value characterization (`bare_jrnl_new_sample4.tex`, Eq. 687)**:
for any injective `M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W` with `[Nonempty κ]`,
`‖M†‖ = (sigmaMin M)⁻¹`. -/
theorem norm_leftPseudoinverse_eq_inv_sigmaMin
    (M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ W)
    (hM : Function.Injective M) [Nonempty κ] :
    ‖leftPseudoinverse M hM‖ = (sigmaMin M)⁻¹ := by
  have hpos : 0 < sigmaMin M := sigmaMin_pos M hM
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hpos.le) fun y ↦ ?_
    set R := LinearMap.range (M : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ W)
    have hdecomp : y = R.starProjection y + Rᗮ.starProjection y :=
      (Submodule.starProjection_add_starProjection_orthogonal y).symm
    obtain ⟨c, hc⟩ : ∃ c : EuclideanSpace ℂ κ, M c = R.starProjection y :=
      R.starProjection_apply_mem y
    have hPy : leftPseudoinverse M hM y = c := by
      conv_lhs => rw [hdecomp]
      rw [map_add, ← hc, leftPseudoinverse_apply_self,
        leftPseudoinverse_apply_of_mem_orthogonal_range M hM
          (Rᗮ.starProjection_apply_mem y), add_zero]
    have hstep : sigmaMin M * ‖leftPseudoinverse M hM y‖ ≤ ‖y‖ := by
      rw [hPy]
      calc
        sigmaMin M * ‖c‖ ≤ ‖M c‖ := sigmaMin_mul_norm_le M c
        _ = ‖R.starProjection y‖ := by rw [hc]
        _ ≤ ‖y‖ := R.norm_starProjection_apply_le y
    calc
      ‖leftPseudoinverse M hM y‖ =
          (sigmaMin M)⁻¹ * (sigmaMin M * ‖leftPseudoinverse M hM y‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ (sigmaMin M)⁻¹ * ‖y‖ :=
        mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hpos.le)
  · obtain ⟨c_min, hc_norm, hc_eq⟩ := exists_unit_norm_apply_eq_sigmaMin M
    have h1 : 1 ≤ ‖leftPseudoinverse M hM‖ * sigmaMin M := by
      calc
        (1 : ℝ) = ‖c_min‖ := hc_norm.symm
        _ = ‖leftPseudoinverse M hM (M c_min)‖ := by rw [leftPseudoinverse_apply_self]
        _ ≤ ‖leftPseudoinverse M hM‖ * ‖M c_min‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖leftPseudoinverse M hM‖ * sigmaMin M := by rw [hc_eq]
    calc
      (sigmaMin M)⁻¹ = 1 * (sigmaMin M)⁻¹ := (one_mul _).symm
      _ ≤ (‖leftPseudoinverse M hM‖ * sigmaMin M) * (sigmaMin M)⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hpos.le)
      _ = ‖leftPseudoinverse M hM‖ := by
        rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]

/-- Combined noisy recovery error bound in terms of the minimum singular value
(`bare_jrnl_new_sample4.tex`, Eqs. 680–688):
`‖f_rec - f‖ ≤ (σ_min(D (Ψ̄^α ⊗ Φ̄^β)))⁻¹ * ‖n‖`. -/
theorem noisy_recovery_error_le_inv_sigmaMin {H ιH V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype V] [DecidableEq V]
    (e ψ : HilbertBasis ιH ℂ H) (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V))
    (α β : ℝ) (I_H : Finset ιH) (I_V : Finset V) [Nonempty (I_H × I_V)]
    (D : SignalSpace H V →L[ℂ] EuclideanSpace ℂ W)
    (hD : Function.Injective (D ∘L bandSynthesisOp e ψ φ α β I_H I_V))
    {f : SignalSpace H V}
    (hf : f ∈ Submodule.span ℂ
      (Set.range fun p : I_H × I_V ↦ signalBasis e ψ φ α β (p.1, p.2)))
    (n : EuclideanSpace ℂ W) :
    ‖recoveryOp e ψ φ α β I_H I_V D hD (D f + n) - f‖ ≤
      (sigmaMin (D ∘L bandSynthesisOp e ψ φ α β I_H I_V))⁻¹ * ‖n‖ := by
  calc
    ‖recoveryOp e ψ φ α β I_H I_V D hD (D f + n) - f‖
        ≤ ‖leftPseudoinverse (D ∘L bandSynthesisOp e ψ φ α β I_H I_V) hD‖ * ‖n‖ :=
          noisy_recovery_error_le_pseudoinverse e ψ φ α β I_H I_V D hD hf n
    _ = (sigmaMin (D ∘L bandSynthesisOp e ψ φ α β I_H I_V))⁻¹ * ‖n‖ := by
          rw [norm_leftPseudoinverse_eq_inv_sigmaMin]

end SigmaMin

end OptimalSamplingAndNoise

end Papers.arxiv_2403_10527
