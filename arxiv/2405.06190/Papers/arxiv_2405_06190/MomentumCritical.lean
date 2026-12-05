module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Needham, Clayton Shonkwiler, "Geometric
   approaches to matrix normalization and graph balancing", arXiv:2405.06190,
   https://arxiv.org/abs/2405.06190, DOI: https://doi.org/10.1017/fms.2025.10105. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_06190/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2405_06190.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.LinearAlgebra.Trace.Nilpotent

/-!
# Critical Points and Invexity of Non-Normal Energy

This module formalizes §2.2 of Needham and Shonkwiler, *Geometric Approaches to Matrix
Normalization and Graph Balancing* (`arXiv:2405.06190`, `main.tex:249-319`), under standard Lean
axioms.

## Main declarations

* Jacobson's commutator nilpotency lemma:
  `jacobson_nilpotent_of_commute`.
* Smoothness, Fréchet derivative, and adjoint formula for the self-commutator map:
  `conjTransposeCLM`, `selfCommutatorFDeriv`, `contDiff_selfCommutatorMap`,
  `contDiff_nonNormalEnergy`, `hasFDerivAt_selfCommutator`,
  `hasFDerivAt_selfCommutator_adjoint`.
* Euclidean gradient, global minima, and critical points of non-normal energy:
  `hasGradientAt_nonNormalEnergy`, `gradient_nonNormalEnergy`,
  `isHermitian_eq_zero_of_isNilpotent`, `isMinOn_univ_nonNormalEnergy_iff`,
  `gradEnergy_eq_zero_iff`, `criticalPoint_nonNormalEnergy_iff`,
  `criticalPoint_nonNormalEnergy_iff_isMinOn`, `fderiv_nonNormalEnergy_eq_zero_iff`.
* Invexity and failure of quasiconvexity and convexity:
  `isInvex_iff_forall_gradient_eq_zero_imp_le`, `isInvex_nonNormalEnergy`,
  `counterexampleA₀`, `counterexampleA₁`, `nonNormalEnergy_counterexample_segment`,
  `nonNormalEnergy_counterexample_endpoints`, `not_quasiconvexOn_nonNormalEnergy`,
  `not_convexOn_nonNormalEnergy`.

## Source correspondence

* §2.2 (`lem:jacobson`): `jacobson_nilpotent_of_commute`.
* §2.2 (`eq:gradient`, `eqn:adjoint_formula`, `thm:critical points`):
  `contDiff_nonNormalEnergy`, `hasFDerivAt_selfCommutator_adjoint`,
  `hasGradientAt_nonNormalEnergy`, `gradient_nonNormalEnergy`,
  `isMinOn_univ_nonNormalEnergy_iff`, `gradEnergy_eq_zero_iff`,
  `criticalPoint_nonNormalEnergy_iff`, `criticalPoint_nonNormalEnergy_iff_isMinOn`,
  `fderiv_nonNormalEnergy_eq_zero_iff`.
* §2.2 (`rem:convexity`): `isInvex_iff_forall_gradient_eq_zero_imp_le`,
  `isInvex_nonNormalEnergy`, `nonNormalEnergy_counterexample_segment`,
  `nonNormalEnergy_counterexample_endpoints`, `not_quasiconvexOn_nonNormalEnergy`,
  `not_convexOn_nonNormalEnergy`.

## Formalization Notes

None in §2.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06190

open Matrix
open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace Topology

/-! ### Jacobson's Lemma -/

section JacobsonLemma

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Jacobson's commutator lemma**: over a field of characteristic zero, if $A$ commutes with
$[A, B] = A B - B A$, then $[A, B]$ is nilpotent. -/
theorem jacobson_nilpotent_of_commute {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) K} (h : Commute A (A * B - B * A)) :
    IsNilpotent (A * B - B * A) := by
  let e : Matrix (Fin d) (Fin d) K ≃ₐ[K] Module.End K (Fin d → K) := Matrix.toLinAlgEquiv'
  have hlie : ⁅e A, ⁅e A, e B⁆⁆ = 0 := by
    rw [← commute_iff_lie_eq]
    have hcomm := h.map e
    simpa only [Ring.lie_def, map_sub, map_mul] using hcomm
  have hnil := LinearMap.isNilpotent_lie_of_lie_lie_eq_zero hlie
  rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub] at hnil
  rcases hnil with ⟨k, hk⟩
  refine ⟨k, e.injective ?_⟩
  rw [map_pow, hk, map_zero]

end JacobsonLemma

/-! ### Fréchet Derivative and Adjoint Formula for the Self-Commutator -/

section SelfCommutatorDerivative

open scoped Matrix.Norms.Frobenius

local instance instCompleteSpaceComplexMatrix (d : ℕ) :
    CompleteSpace (Matrix (Fin d) (Fin d) ℂ) :=
  FiniteDimensional.completeSpace ℝ _

/-- Conjugate transposition as a continuous $\mathbb{R}$-linear map on $M_d(\mathbb{C})$. -/
def conjTransposeCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r A ↦ by
        ext i j
        simp [Matrix.conjTranspose_apply, Complex.real_smul] }

/-- Evaluation of `conjTransposeCLM`. -/
@[simp]
theorem conjTransposeCLM_apply (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    conjTransposeCLM d A = Aᴴ := by
  rfl

/-- The Fréchet derivative of $A \mapsto A A^{\mathrm{H}} - A^{\mathrm{H}} A$ at $A$,
sending $B \mapsto A B^{\mathrm{H}} + B A^{\mathrm{H}} -
  (A^{\mathrm{H}} B + B^{\mathrm{H}} A)$. -/
def selfCommutatorFDeriv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B ↦ A * Bᴴ + B * Aᴴ - (Aᴴ * B + Bᴴ * A)
      map_add' := fun B C ↦ by
        simp only [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
        abel
      map_smul' := fun r B ↦ by
        have hct : (r • B)ᴴ = r • Bᴴ := by
          ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul]
        simp only [hct, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply,
          ← smul_add, ← smul_sub] }

/-- Evaluation of `selfCommutatorFDeriv`. -/
@[simp]
theorem selfCommutatorFDeriv_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    selfCommutatorFDeriv A B = A * Bᴴ + B * Aᴴ - (Aᴴ * B + Bᴴ * A) := by
  rfl

/-- The map $A \mapsto A A^{\mathrm{H}} - A^{\mathrm{H}} A$ is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_selfCommutatorMap (d : ℕ) :
    ContDiff ℝ ⊤ (fun A : Matrix (Fin d) (Fin d) ℂ ↦ A * Aᴴ - Aᴴ * A) := by
  exact (contDiff_id.mul (conjTransposeCLM d).contDiff).sub
    ((conjTransposeCLM d).contDiff.mul contDiff_id)

/-- The non-normal energy $E(A) = \|A A^{\mathrm{H}} - A^{\mathrm{H}} A\|_{\mathrm{F}}^2$ is
smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_nonNormalEnergy (d : ℕ) :
    ContDiff ℝ ⊤ (nonNormalEnergy (d := d)) := by
  have heq : nonNormalEnergy (d := d) = fun A ↦ ‖A * Aᴴ - Aᴴ * A‖ ^ 2 :=
    funext nonNormalEnergy_def
  rw [heq]
  exact (contDiff_selfCommutatorMap d).norm_sq ℝ

/-- Fréchet derivative of $A \mapsto A A^{\mathrm{H}} - A^{\mathrm{H}} A$. -/
theorem hasFDerivAt_selfCommutator {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    HasFDerivAt (fun X : Matrix (Fin d) (Fin d) ℂ ↦ X * Xᴴ - Xᴴ * X)
      (selfCommutatorFDeriv A) A := by
  have h1 := (hasFDerivAt_id A).mul' (conjTransposeCLM d).hasFDerivAt
  have h2 := (conjTransposeCLM d).hasFDerivAt.mul' (hasFDerivAt_id A)
  refine (h1.sub h2).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun B ↦ ?_
  rfl

private lemma frobeniusInnerProductSpace_toNormedSpace_eq (d : ℕ) :
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℂ) (m := Fin d)
      (n := Fin d)).toNormedSpace = Matrix.frobeniusNormedSpace := by
  have hsm : ∀ (r : ℝ) (A : Matrix (Fin d) (Fin d) ℂ),
      @SMul.smul ℝ (Matrix (Fin d) (Fin d) ℂ)
        Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul r A = r • A := by
    intro r A
    refine eq_of_sub_eq_zero ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)
    have hperp : ∀ B : Matrix (Fin d) (Fin d) ℂ,
        ⟪@SMul.smul ℝ (Matrix (Fin d) (Fin d) ℂ)
            Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul r A - r • A,
          B⟫_ℝ = 0 := by
      intro B
      rw [inner_sub_left]
      have h1 : ⟪@SMul.smul ℝ (Matrix (Fin d) (Fin d) ℂ)
          Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul r A, B⟫_ℝ =
          r * ⟪A, B⟫_ℝ :=
        real_inner_smul_left A B r
      have h2 : ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
        rw [Matrix.frobenius_inner_def, Matrix.frobenius_inner_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.smul_apply, real_inner_smul_left]
      rw [h1, h2, sub_self]
    exact hperp _
  have hmod :
      @NormedSpace.toModule ℝ (Matrix (Fin d) (Fin d) ℂ) _ _
        Matrix.frobeniusInnerProductSpace.toNormedSpace =
      @NormedSpace.toModule ℝ (Matrix (Fin d) (Fin d) ℂ) _ _ Matrix.frobeniusNormedSpace :=
    Module.ext' _ _ hsm
  have hns_ext : ∀ (I₁ I₂ : NormedSpace ℝ (Matrix (Fin d) (Fin d) ℂ)),
      I₁.toModule = I₂.toModule → I₁ = I₂ := by
    intro I₁ I₂ hm
    cases I₁
    cases I₂
    congr 1
  exact hns_ext _ _ hmod

private lemma hasFDerivAt_selfCommutator_toInner {d : ℕ}
    (ns : NormedSpace ℝ (Matrix (Fin d) (Fin d) ℂ))
    (hns : ns = Matrix.frobeniusNormedSpace) (A : Matrix (Fin d) (Fin d) ℂ) :
    let _ := ns
    let _ : Module ℝ (Matrix (Fin d) (Fin d) ℂ) := ns.toModule
    ∃ f' : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ)
        (Matrix (Fin d) (Fin d) ℂ) _ _ (Matrix (Fin d) (Fin d) ℂ) _ _ ns.toModule ns.toModule,
      (∀ B, f' B = selfCommutatorFDeriv A B) ∧
      @HasFDerivAt ℝ _ (Matrix (Fin d) (Fin d) ℂ) _ ns.toModule _
        (Matrix (Fin d) (Fin d) ℂ) _ ns.toModule _
        (fun X : Matrix (Fin d) (Fin d) ℂ ↦ X * Xᴴ - Xᴴ * X) f' A := by
  subst hns
  exact ⟨selfCommutatorFDeriv A, fun _ ↦ rfl, hasFDerivAt_selfCommutator A⟩

private lemma clm_ext_frobenius {d : ℕ}
    (ns : NormedSpace ℝ (Matrix (Fin d) (Fin d) ℂ))
    {f g : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ)
      (Matrix (Fin d) (Fin d) ℂ) _ _ ℝ _ _ ns.toModule inferInstance}
    (h : ∀ B, f B = g B) : f = g :=
  let _ := ns
  let _ : Module ℝ (Matrix (Fin d) (Fin d) ℂ) := ns.toModule
  DFunLike.ext f g h

private lemma trace_conjTranspose_re {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    Mᴴ.trace.re = M.trace.re := by
  rw [Matrix.trace_conjTranspose, RCLike.star_def, Complex.conj_re]

/-- **Adjoint formula for the self-commutator derivative**: for all
$A, B, C \in M_d(\mathbb{C})$,
$\langle C, D\mu(A)(B) \rangle = \langle [C + C^{\mathrm{H}}, A], B \rangle$. -/
theorem hasFDerivAt_selfCommutator_adjoint {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℂ) :
    ⟪C, selfCommutatorFDeriv A B⟫_ℝ = ⟪(C + Cᴴ) * A - A * (C + Cᴴ), B⟫_ℝ := by
  rw [real_inner_comm (selfCommutatorFDeriv A B) C, selfCommutatorFDeriv_apply,
    frobInner_eq_re_trace_conjTranspose_mul, real_inner_comm B ((C + Cᴴ) * A - A * (C + Cᴴ)),
    frobInner_eq_re_trace_conjTranspose_mul]
  have ht1 : (Cᴴ * (A * Bᴴ)).trace.re = (Aᴴ * C * B).trace.re := by
    calc (Cᴴ * (A * Bᴴ)).trace.re
        = ((Cᴴ * (A * Bᴴ))ᴴ).trace.re := (trace_conjTranspose_re _).symm
      _ = (B * Aᴴ * C).trace.re := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = (Aᴴ * C * B).trace.re := by
          rw [Matrix.mul_assoc B Aᴴ C, Matrix.trace_mul_comm B (Aᴴ * C), Matrix.mul_assoc]
  have ht2 : (Cᴴ * (B * Aᴴ)).trace.re = (Aᴴ * Cᴴ * B).trace.re := by
    rw [← Matrix.mul_assoc Cᴴ B Aᴴ, Matrix.trace_mul_cycle Cᴴ B Aᴴ, Matrix.mul_assoc]
  have ht3 : (Cᴴ * (Aᴴ * B)).trace.re = (Cᴴ * Aᴴ * B).trace.re := by
    rw [Matrix.mul_assoc]
  have ht4 : (Cᴴ * (Bᴴ * A)).trace.re = (C * Aᴴ * B).trace.re := by
    calc (Cᴴ * (Bᴴ * A)).trace.re
        = ((Cᴴ * (Bᴴ * A))ᴴ).trace.re := (trace_conjTranspose_re _).symm
      _ = (Aᴴ * B * C).trace.re := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = (C * Aᴴ * B).trace.re := by
          rw [Matrix.mul_assoc Aᴴ B C, Matrix.trace_mul_comm Aᴴ (B * C),
            Matrix.mul_assoc B C Aᴴ, Matrix.trace_mul_comm B (C * Aᴴ)]
  have hlhs :
      (Cᴴ * (A * Bᴴ + B * Aᴴ - (Aᴴ * B + Bᴴ * A))).trace.re =
        ((Aᴴ * C + Aᴴ * Cᴴ - Cᴴ * Aᴴ - C * Aᴴ) * B).trace.re := by
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
      Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re, ht1, ht2, ht3, ht4]
    ring
  have hrhs :
      (((C + Cᴴ) * A - A * (C + Cᴴ))ᴴ * B).trace.re =
        ((Aᴴ * C + Aᴴ * Cᴴ - Cᴴ * Aᴴ - C * Aᴴ) * B).trace.re := by
    have hm : ((C + Cᴴ) * A - A * (C + Cᴴ))ᴴ = Aᴴ * C + Aᴴ * Cᴴ - Cᴴ * Aᴴ - C * Aᴴ := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul]
      abel
    rw [hm]
  exact hlhs.trans hrhs.symm

end SelfCommutatorDerivative

/-! ### Euclidean Gradient and Critical Points of Non-Normal Energy -/

section FrobeniusInnerDeriv

attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup
  Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusInnerProductSpace

local instance instCompleteSpaceFrob (d : ℕ) :
    @CompleteSpace (Matrix (Fin d) (Fin d) ℂ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace :=
  inferInstanceAs (CompleteSpace (Fin d → Fin d → ℂ))

/-- **Euclidean gradient of non-normal energy**:
$\nabla E(A) = -4 [A, [A, A^{\mathrm{H}}]]$. -/
theorem hasGradientAt_nonNormalEnergy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    HasGradientAt nonNormalEnergy (gradEnergy A) A := by
  have heq : nonNormalEnergy (d := d) = fun X ↦ ‖X * Xᴴ - Xᴴ * X‖ ^ 2 :=
    funext nonNormalEnergy_def
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  obtain ⟨f', hf', hsc⟩ := hasFDerivAt_selfCommutator_toInner
    Matrix.frobeniusInnerProductSpace.toNormedSpace
    (frobeniusInnerProductSpace_toNormedSpace_eq d) A
  have hf := hsc.norm_sq
  convert hf using 1
  refine clm_ext_frobenius Matrix.frobeniusInnerProductSpace.toNormedSpace fun B ↦ ?_
  change ⟪gradEnergy A, B⟫_ℝ = (2 : ℕ) • ⟪A * Aᴴ - Aᴴ * A, f' B⟫_ℝ
  have h2smul : (2 : ℝ) * ⟪A * Aᴴ - Aᴴ * A, f' B⟫_ℝ =
      ⟪(2 : ℝ) • (A * Aᴴ - Aᴴ * A), f' B⟫_ℝ := by
    rw [frobInner_eq_re_trace_conjTranspose_mul, frobInner_eq_re_trace_conjTranspose_mul,
      Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [nsmul_eq_mul, Nat.cast_ofNat, h2smul, hf' B, hasFDerivAt_selfCommutator_adjoint]
  have hherm : (A * Aᴴ - Aᴴ * A)ᴴ = A * Aᴴ - Aᴴ * A := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hct (M : Matrix (Fin d) (Fin d) ℂ) : ((2 : ℝ) • M)ᴴ = (2 : ℝ) • Mᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply, Complex.real_smul]
  have hsmul_ct : ((2 : ℝ) • (A * Aᴴ - Aᴴ * A))ᴴ = (2 : ℝ) • (A * Aᴴ - Aᴴ * A) := by
    rw [hct, hherm]
  have hgrad :
      ((2 : ℝ) • (A * Aᴴ - Aᴴ * A) + ((2 : ℝ) • (A * Aᴴ - Aᴴ * A))ᴴ) * A -
          A * ((2 : ℝ) • (A * Aᴴ - Aᴴ * A) + ((2 : ℝ) • (A * Aᴴ - Aᴴ * A))ᴴ) =
        gradEnergy A := by
    rw [hsmul_ct, ← two_smul ℝ ((2 : ℝ) • (A * Aᴴ - Aᴴ * A)), smul_smul,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
      ← neg_sub (A * (A * Aᴴ - Aᴴ * A)) ((A * Aᴴ - Aᴴ * A) * A), smul_neg, ← neg_smul,
      gradEnergy_def]
    norm_num
  rw [hgrad]

/-- Value of the Euclidean gradient of `nonNormalEnergy`:
`gradient nonNormalEnergy A = gradEnergy A`. -/
theorem gradient_nonNormalEnergy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    gradient nonNormalEnergy A = gradEnergy A := by
  exact (hasGradientAt_nonNormalEnergy A).gradient

/-- A Hermitian nilpotent matrix is zero. -/
theorem isHermitian_eq_zero_of_isNilpotent {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (hnil : IsNilpotent H) : H = 0 := by
  obtain ⟨k, hk⟩ := hnil
  induction k using Nat.strong_induction_on generalizing H with
  | ind k ih =>
    rcases k with _ | _ | k
    · rw [pow_zero] at hk
      ext i j
      have h0 : (1 : ℂ) = 0 := by
        simpa [Matrix.one_apply] using congrFun (congrFun hk i) i
      exact absurd h0 one_ne_zero
    · simpa only [zero_add, pow_one] using hk
    · have hsq_half : ∀ {M : Matrix (Fin d) (Fin d) ℂ}, M.IsHermitian → M * M = 0 → M = 0 := by
        intro M hM hMM
        have hnorm : ‖M‖ ^ 2 = 0 := by
          have htr : ((Mᴴ * M).trace).re = 0 := by
            rw [hM.eq, hMM, Matrix.trace_zero, Complex.zero_re]
          rw [← frobInner_eq_re_trace_conjTranspose_mul, real_inner_self_eq_norm_sq] at htr
          exact htr
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
      let m := (k + 2 + 1) / 2
      have hm_lt : m < k + 2 := by omega
      have h2m : k + 2 ≤ 2 * m := by omega
      have hm_herm : (H ^ m).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_pow, hH.eq]
      have hm_sq : H ^ m * H ^ m = 0 := by
        rw [← pow_add, ← two_mul]
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h2m
        rw [hr, pow_add, hk, Matrix.zero_mul]
      exact ih m hm_lt hH (hsq_half hm_herm hm_sq)

/-- The global minima of `nonNormalEnergy` on $\mathbb{C}^{d \times d}$ are precisely the normal
matrices $\mathcal{N}_d$. -/
theorem isMinOn_univ_nonNormalEnergy_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} :
    IsMinOn nonNormalEnergy Set.univ A ↔ A ∈ normalMatrices d := by
  rw [isMinOn_iff, mem_normalMatrices_iff, ← nonNormalEnergy_eq_zero_iff]
  constructor
  · intro hmin
    have h0 : nonNormalEnergy (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
      rw [nonNormalEnergy_def]
      simp
    have hle := hmin 0 (Set.mem_univ 0)
    rw [h0] at hle
    exact le_antisymm hle (nonNormalEnergy_nonneg A)
  · intro h0 x _
    rw [h0]
    exact nonNormalEnergy_nonneg x

/-- Vanishing of `gradEnergy` characterizes normal matrices:
$-4[A, [A, A^{\mathrm{H}}]] = 0 \iff A \in \mathcal{N}_d$. -/
theorem gradEnergy_eq_zero_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} :
    gradEnergy A = 0 ↔ A ∈ normalMatrices d := by
  rw [gradEnergy_def, mem_normalMatrices_iff, smul_eq_zero]
  have h4 : (-4 : ℝ) ≠ 0 := by norm_num
  simp only [h4, false_or]
  constructor
  · intro hcomm
    have hc : Commute A (A * Aᴴ - Aᴴ * A) := by
      rw [commute_iff_eq, ← sub_eq_zero]
      exact hcomm
    have hnil : IsNilpotent (A * Aᴴ - Aᴴ * A) := jacobson_nilpotent_of_commute hc
    have hherm : (A * Aᴴ - Aᴴ * A).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hzero : A * Aᴴ - Aᴴ * A = 0 := isHermitian_eq_zero_of_isNilpotent hherm hnil
    rw [isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose]
    exact (sub_eq_zero.mp hzero).symm
  · intro hnorm
    rw [isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose] at hnorm
    have hzero : A * Aᴴ - Aᴴ * A = 0 := sub_eq_zero.mpr hnorm.symm
    rw [hzero, Matrix.mul_zero, Matrix.zero_mul, sub_self]

/-- **Critical points of non-normal energy**: the critical points of $E$ are precisely the normal
matrices $\mathcal{N}_d$. -/
theorem criticalPoint_nonNormalEnergy_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} :
    gradient nonNormalEnergy A = 0 ↔ A ∈ normalMatrices d := by
  rw [gradient_nonNormalEnergy, gradEnergy_eq_zero_iff]

/-- The critical points of `nonNormalEnergy` are precisely its global minima on
$\mathbb{C}^{d \times d}$. -/
theorem criticalPoint_nonNormalEnergy_iff_isMinOn {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} :
    gradient nonNormalEnergy A = 0 ↔ IsMinOn nonNormalEnergy Set.univ A := by
  rw [criticalPoint_nonNormalEnergy_iff, isMinOn_univ_nonNormalEnergy_iff]

private lemma fderiv_eq_zero_iff_of_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g : E} {x : E}
    (h : HasGradientAt f g x) :
    fderiv ℝ f x = 0 ↔ g = 0 := by
  rw [(hasGradientAt_iff_hasFDerivAt.mp h).fderiv,
    map_eq_zero_iff _ (InnerProductSpace.toDual ℝ E).injective]

private lemma fderiv_nonNormalEnergy_eq_zero_iff_aux {d : ℕ}
    (ns : NormedSpace ℝ (Matrix (Fin d) (Fin d) ℂ))
    (hns : ns = Matrix.frobeniusInnerProductSpace.toNormedSpace)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    @fderiv ℝ _ (Matrix (Fin d) (Fin d) ℂ) _ ns.toModule _ ℝ _ _ _ nonNormalEnergy A =
      @Zero.zero _ (@ContinuousLinearMap.zero ℝ ℝ _ _ (RingHom.id ℝ)
        (Matrix (Fin d) (Fin d) ℂ) _ _ ℝ _ _ ns.toModule inferInstance) ↔
      A ∈ normalMatrices d := by
  subst hns
  exact (@fderiv_eq_zero_iff_of_hasGradientAt (Matrix (Fin d) (Fin d) ℂ) _
    Matrix.frobeniusInnerProductSpace _ _ _ _
    (hasGradientAt_nonNormalEnergy A)).trans gradEnergy_eq_zero_iff

/-- Fréchet-derivative formulation of critical points of `nonNormalEnergy`:
$DE(A) = 0 \iff A \in \mathcal{N}_d$. -/
theorem fderiv_nonNormalEnergy_eq_zero_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} :
    fderiv ℝ nonNormalEnergy A = 0 ↔ A ∈ normalMatrices d := by
  exact fderiv_nonNormalEnergy_eq_zero_iff_aux Matrix.frobeniusNormedSpace
    (frobeniusInnerProductSpace_toNormedSpace_eq d).symm A

end FrobeniusInnerDeriv

/-! ### Invexity and Failure of Quasiconvexity -/

section InvexityAndNonQuasiconvexity

attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup
  Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusInnerProductSpace

local instance instCompleteSpaceFrobInvex (d : ℕ) :
    @CompleteSpace (Matrix (Fin d) (Fin d) ℂ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace :=
  inferInstanceAs (CompleteSpace (Fin d → Fin d → ℂ))

/-- **Craven–Glover characterization of invexity**: a differentiable function on a real Hilbert
space is invex if and only if every critical point is a global minimum. -/
theorem isInvex_iff_forall_gradient_eq_zero_imp_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : Differentiable ℝ f) :
    IsInvex f ↔ ∀ u : E, gradient f u = 0 → ∀ x : E, f u ≤ f x := by
  classical
  rw [isInvex_iff]
  constructor
  · rintro ⟨_, η, hη⟩ u hu x
    have h := hη x u
    rw [hu, inner_zero_right] at h
    linarith
  · intro hmin
    refine ⟨hf, fun x u ↦
      if gradient f u = 0 then 0 else ((f x - f u) / ‖gradient f u‖ ^ 2) • gradient f u,
      fun x u ↦ ?_⟩
    dsimp only
    by_cases hu : gradient f u = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h), inner_zero_left]
      exact sub_nonneg.mpr (hmin u hu x)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu), real_inner_smul_left,
        real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))]

/-- **Invexity of non-normal energy**: $E$ is an invex function on $\mathbb{C}^{d \times d}$. -/
theorem isInvex_nonNormalEnergy (d : ℕ) : IsInvex (nonNormalEnergy (d := d)) := by
  refine (isInvex_iff_forall_gradient_eq_zero_imp_le
    fun u ↦ (hasGradientAt_nonNormalEnergy u).differentiableAt).mpr fun u hu x ↦ ?_
  rw [criticalPoint_nonNormalEnergy_iff, mem_normalMatrices_iff,
    ← nonNormalEnergy_eq_zero_iff] at hu
  rw [hu]
  exact nonNormalEnergy_nonneg x

/-- First counterexample normal matrix $A_0$, padding
$\begin{bsmallmatrix}0 & 1\\ -1 & 0\end{bsmallmatrix}$ by zeros in dimension $d$. -/
def counterexampleA₀ (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 1 else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then -1 else 0

/-- Second counterexample normal matrix $A_1$, padding
$\begin{bsmallmatrix}0 & 1\\ 1 & 0\end{bsmallmatrix}$ by zeros in dimension $d$. -/
def counterexampleA₁ (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 1 else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then 1 else 0

/-- Entry formula for `counterexampleA₀`. -/
@[simp]
theorem counterexampleA₀_apply (d : ℕ) (i j : Fin d) :
    counterexampleA₀ d i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 1 else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then -1 else 0 := by
  rfl

/-- Entry formula for `counterexampleA₁`. -/
@[simp]
theorem counterexampleA₁_apply (d : ℕ) (i j : Fin d) :
    counterexampleA₁ d i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 1 else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then 1 else 0 := by
  rfl

private theorem counterexample_segment_entry (d : ℕ) (t : ℝ) (i j : Fin d) :
    ((1 - t) • counterexampleA₀ d + t • counterexampleA₁ d) i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then (1 : ℂ)
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then ((2 * t - 1 : ℝ) : ℂ)
      else 0 := by
  simp only [Matrix.add_apply, Matrix.smul_apply, counterexampleA₀, counterexampleA₁,
    Complex.real_smul]
  split_ifs with h01 h10
  · push_cast; ring
  · push_cast; ring
  · simp

private theorem counterexample_segment_commutator (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (i j : Fin d) :
    let C := (1 - t) • counterexampleA₀ d + t • counterexampleA₁ d
    (C * Cᴴ - Cᴴ * C) i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then ((4 * t * (1 - t) : ℝ) : ℂ)
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then ((-4 * t * (1 - t) : ℝ) : ℂ)
      else 0 := by
  intro C
  have hC : ∀ a b : Fin d, C a b =
      if (a : ℕ) = 0 ∧ (b : ℕ) = 1 then (1 : ℂ)
      else if (a : ℕ) = 1 ∧ (b : ℕ) = 0 then ((2 * t - 1 : ℝ) : ℂ)
      else 0 := counterexample_segment_entry d t
  have hCt : ∀ a b : Fin d, Cᴴ a b =
      if (a : ℕ) = 1 ∧ (b : ℕ) = 0 then (1 : ℂ)
      else if (a : ℕ) = 0 ∧ (b : ℕ) = 1 then ((2 * t - 1 : ℝ) : ℂ)
      else 0 := fun a b ↦ by
    rw [Matrix.conjTranspose_apply, hC b a]
    by_cases h1 : (b : ℕ) = 0 ∧ (a : ℕ) = 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h1.2, h1.1⟩ h), star_one]
    · by_cases h2 : (b : ℕ) = 1 ∧ (a : ℕ) = 0
      · have h1' : ¬((a : ℕ) = 1 ∧ (b : ℕ) = 0) := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1'),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h2.2, h2.1⟩ h),
          Complex.star_def, Complex.conj_ofReal]
      · have h1' : ¬((a : ℕ) = 1 ∧ (b : ℕ) = 0) := by omega
        have h2' : ¬((a : ℕ) = 0 ∧ (b : ℕ) = 1) := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1'),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2'), star_zero]
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hCCt : (C * Cᴴ) i j = ∑ k : Fin d, C i k * Cᴴ k j := Matrix.mul_apply
  have hCtC : (Cᴴ * C) i j = ∑ k : Fin d, Cᴴ i k * C k j := Matrix.mul_apply
  have hsum1 : ∑ k : Fin d, C i k * Cᴴ k j =
      C i i0 * Cᴴ i0 j + C i i1 * Cᴴ i1 j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase i0).erase i1, C i x * Cᴴ x j = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hx0 : (x : ℕ) ≠ 0 := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
        have hx1 : (x : ℕ) ≠ 1 := fun h ↦
          (Finset.mem_erase.mp hx).1 (Fin.ext h)
        rw [hC i x]
        simp [hx0, hx1]
    rw [hrest, add_zero]
  have hsum2 : ∑ k : Fin d, Cᴴ i k * C k j =
      Cᴴ i i0 * C i0 j + Cᴴ i i1 * C i1 j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase i0).erase i1, Cᴴ i x * C x j = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hx0 : (x : ℕ) ≠ 0 := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
        have hx1 : (x : ℕ) ≠ 1 := fun h ↦
          (Finset.mem_erase.mp hx).1 (Fin.ext h)
        rw [hCt i x]
        simp [hx0, hx1]
    rw [hrest, add_zero]
  rw [Matrix.sub_apply, hCCt, hCtC, hsum1, hsum2, hC i i0, hC i i1, hC i0 j, hC i1 j,
    hCt i i0, hCt i i1, hCt i0 j, hCt i1 j]
  simp only [i0, i1]
  by_cases hi0 : (i : ℕ) = 0 <;> by_cases hi1 : (i : ℕ) = 1 <;>
    by_cases hj0 : (j : ℕ) = 0 <;> by_cases hj1 : (j : ℕ) = 1 <;>
    simp only [hi0, hi1, hj0, hj1, zero_ne_one, one_ne_zero, and_false, and_true, ↓reduceIte,
      zero_mul, mul_zero, mul_one, neg_mul, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_neg] <;> ring

/-- Exact segment formula for the counterexample matrices: for $d \ge 2$ and $t \in \mathbb{R}$,
$E((1 - t) A_0 + t A_1) = 32 t^2 (1 - t)^2$. -/
theorem nonNormalEnergy_counterexample_segment (d : ℕ) (hd : 2 ≤ d) (t : ℝ) :
    nonNormalEnergy ((1 - t) • counterexampleA₀ d + t • counterexampleA₁ d) =
      32 * t ^ 2 * (1 - t) ^ 2 := by
  rw [nonNormalEnergy_def, Matrix.frobenius_norm_sq_eq_sum_normSq]
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let S := (1 - t) • counterexampleA₀ d + t • counterexampleA₁ d
  have hterm : ∀ i j : Fin d,
      Complex.normSq ((S * Sᴴ - Sᴴ * S) i j) =
        if i = i0 ∧ j = i0 then (4 * t * (1 - t)) ^ 2
        else if i = i1 ∧ j = i1 then (-4 * t * (1 - t)) ^ 2
        else 0 := fun i j ↦ by
    rw [counterexample_segment_commutator d hd t i j]
    have h0 : (i : ℕ) = 0 ↔ i = i0 := by simp [i0, Fin.ext_iff]
    have h1 : (i : ℕ) = 1 ↔ i = i1 := by simp [i1, Fin.ext_iff]
    have hj0 : (j : ℕ) = 0 ↔ j = i0 := by simp [i0, Fin.ext_iff]
    have hj1 : (j : ℕ) = 1 ↔ j = i1 := by simp [i1, Fin.ext_iff]
    simp only [h0, h1, hj0, hj1]
    split_ifs <;> simp only [Complex.normSq_ofReal, Complex.normSq_zero] <;> ring
  change ∑ i : Fin d, ∑ j : Fin d, Complex.normSq ((S * Sᴴ - Sᴴ * S) i j) = _
  simp_rw [hterm]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
  have hrest_i : ∑ x ∈ (Finset.univ.erase i0).erase i1, ∑ j : Fin d,
      (if x = i0 ∧ j = i0 then (4 * t * (1 - t)) ^ 2
      else if x = i1 ∧ j = i1 then (-4 * t * (1 - t)) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun j _ ↦ by
      have hx0 : x ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hx1 : x ≠ i1 := (Finset.mem_erase.mp hx).1
      simp [hx0, hx1]
  have hrow0 : ∑ j : Fin d,
      (if i0 = i0 ∧ j = i0 then (4 * t * (1 - t)) ^ 2
      else if i0 = i1 ∧ j = i1 then (-4 * t * (1 - t)) ^ 2 else 0) = (4 * t * (1 - t)) ^ 2 := by
    rw [Finset.sum_eq_single i0]
    · simp
    · intro j _ hj0
      simp [hj0, hi01]
    · intro h; exact absurd (Finset.mem_univ i0) h
  have hrow1 : ∑ j : Fin d,
      (if i1 = i0 ∧ j = i0 then (4 * t * (1 - t)) ^ 2
      else if i1 = i1 ∧ j = i1 then (-4 * t * (1 - t)) ^ 2 else 0) = (-4 * t * (1 - t)) ^ 2 := by
    rw [Finset.sum_eq_single i1]
    · simp [hi01.symm]
    · intro j _ hj1
      simp [hi01.symm, hj1]
    · intro h; exact absurd (Finset.mem_univ i1) h
  rw [hrest_i, add_zero, hrow0, hrow1]
  ring

/-- The counterexample matrices $A_0$ and $A_1$ are normal ($E(A_0) = E(A_1) = 0$). -/
theorem nonNormalEnergy_counterexample_endpoints (d : ℕ) (hd : 2 ≤ d) :
    nonNormalEnergy (counterexampleA₀ d) = 0 ∧ nonNormalEnergy (counterexampleA₁ d) = 0 := by
  have h0 := nonNormalEnergy_counterexample_segment d hd 0
  have h1 := nonNormalEnergy_counterexample_segment d hd 1
  simp only [sub_zero, one_smul, zero_smul, add_zero, zero_add, zero_pow two_ne_zero,
    mul_zero, one_pow, sub_self, mul_one] at h0 h1
  exact ⟨h0, h1⟩

/-- **Non-quasiconvexity of non-normal energy**: for every $d \ge 2$, `nonNormalEnergy` is not
quasiconvex on $\mathbb{C}^{d \times d}$. -/
theorem not_quasiconvexOn_nonNormalEnergy {d : ℕ} (hd : 2 ≤ d) :
    ¬ QuasiconvexOn ℝ Set.univ (nonNormalEnergy (d := d)) := by
  intro hqc
  have hconv := hqc 0
  obtain ⟨hE0, hE1⟩ := nonNormalEnergy_counterexample_endpoints d hd
  have hmem0 : counterexampleA₀ d ∈ {A ∈ Set.univ | nonNormalEnergy A ≤ 0} :=
    ⟨Set.mem_univ _, le_of_eq hE0⟩
  have hmem1 : counterexampleA₁ d ∈ {A ∈ Set.univ | nonNormalEnergy A ≤ 0} :=
    ⟨Set.mem_univ _, le_of_eq hE1⟩
  have hmid := hconv hmem0 hmem1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hseg := nonNormalEnergy_counterexample_segment d hd (1 / 2)
  have hle : nonNormalEnergy ((1 / 2 : ℝ) • counterexampleA₀ d +
      (1 / 2 : ℝ) • counterexampleA₁ d) ≤ 0 := hmid.2
  rw [show (1 / 2 : ℝ) = 1 - (1 / 2 : ℝ) by norm_num] at hle
  nth_rw 2 [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num] at hle
  rw [hseg] at hle
  norm_num at hle

/-- **Non-convexity of non-normal energy**: for every $d \ge 2$, `nonNormalEnergy` is not convex on
$\mathbb{C}^{d \times d}$. -/
theorem not_convexOn_nonNormalEnergy {d : ℕ} (hd : 2 ≤ d) :
    ¬ ConvexOn ℝ Set.univ (nonNormalEnergy (d := d)) := by
  exact fun hc ↦ not_quasiconvexOn_nonNormalEnergy hd hc.quasiconvexOn

end InvexityAndNonQuasiconvexity

end Papers.arxiv_2405_06190
