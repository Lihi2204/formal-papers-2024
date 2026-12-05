module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Berti, Alberto Maspero, Paolo
   Ventura, "First isola of modulational instability of Stokes waves in deep water",
   arXiv:2401.14689, https://arxiv.org/abs/2401.14689. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Data.Finset.NatAntidiagonal
public import Papers.arxiv_2401_14689.AnalyticBigOExt
public import Papers.arxiv_2401_14689.Defs
public import Papers.arxiv_2401_14689.EntanglementFormulas
public import Papers.arxiv_2401_14689.KatoProjection
public import Papers.arxiv_2401_14689.KatoReduction
public import Papers.arxiv_2401_14689.OperatorExpansions
public import Papers.arxiv_2401_14689.ProjectorExpansions

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.Binomial
import Papers.arxiv_2401_14689.BivariateTaylor
import Papers.arxiv_2401_14689.EntanglementCoeffs
import Papers.arxiv_2401_14689.KatoSymmetries
import Papers.arxiv_2401_14689.OperatorJets
import Papers.arxiv_2401_14689.ProjectorJets
import Papers.arxiv_2401_14689.StokesOperators
import Papers.arxiv_2401_14689.UnperturbedResolvent
import Papers.arxiv_2401_14689.UnperturbedSpectrum
import TauCeti.Analysis.Analytic.Binomial

/-!
# Fourth-Order Taylor Expansion of the Reduced Hamiltonian Operator `𝔅(1/4 + δ, ε)`

Lemma 3.2 (`\label{expansionthm}`, `\label{upto4exp}`, `PD7.tex` L1454–1494) of
Berti–Maspero–Ventura (*"First isola of modulational instability of Stokes waves in deep water"*,
`arXiv:2401.14689`): bivariate real-analytic reduced Hamiltonian operator `kB2 S` around
`(μ̄₂, 0) = (1/4, 0)` at radius `r0Default = 1/8`, local agreement with `kB S 2 r0Default`, and
its degree-4 Taylor expansion `\mathfrak{B}_0 + \mathfrak{B}_1 + \mathfrak{B}_2 + \mathfrak{B}_3 +
\mathfrak{B}_4 + \mathcal{O}_5` (`kBDegOp 2 r0Default`), proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter Metric Set TauCeti Topology
open scoped Topology ComplexConjugate

/-! ### 1. Bivariate Kato transformation `katoUY2` and reduced operator `kB2` around `(1/4, 0)` -/

private def adjointR : (XSpace →L[ℂ] XSpace) →L[ℝ] (XSpace →L[ℂ] XSpace) :=
  LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.adjoint
      map_add' := map_add ContinuousLinearMap.adjoint
      map_smul' := fun r A ↦ by
        rw [RingHom.id_apply, ← Complex.coe_smul, ContinuousLinearMap.adjoint.map_smulₛₗ,
          Complex.conj_ofReal, Complex.coe_smul] }
    1 fun A ↦ by simp

@[simp] private theorem adjointR_apply (A : XSpace →L[ℂ] XSpace) :
    adjointR A = A.adjoint := rfl

private theorem clm_ext_sesqForm {A B : XSpace →L[ℂ] XSpace}
    (h : ∀ x y : XSpace, sesqForm (A x) y = sesqForm (B x) y) : A = B := by
  ext1 x
  refine ext_inner_left ℂ fun y ↦ ?_
  have hxy := h x y
  rwa [sesqForm_def, sesqForm_def] at hxy

private theorem sesqForm_adjoint_left (T : XSpace →L[ℂ] XSpace) (x y : XSpace) :
    sesqForm (T.adjoint x) y = sesqForm x (T y) := by
  rw [sesqForm_def, ContinuousLinearMap.adjoint_inner_right, ← sesqForm_def]

private theorem muBar_two' : muBar 2 = 1 / 4 := by simp [muBar_def]

private theorem calP_nil_eq_katoPXY_zero (S : StokesWaveFamily) :
    calP 2 r0Default [] = katoPXY S 2 r0Default (muBar 2) 0 := by
  have h0 := (katoPXY2_eventuallyEq_katoPXY S).self_of_nhds
  rw [katoPXY2_zero, Prod.fst_zero, Prod.snd_zero, add_zero, ← muBar_two'] at h0
  exact h0

private theorem P0_Y_eq_katoP_zero (S : StokesWaveFamily) :
    P0_Y 2 r0Default = katoP S 2 r0Default (muBar 2) 0 := by
  have h0 := (katoPY2_eventuallyEq_katoP S).self_of_nhds
  rw [katoPY2_zero, Prod.fst_zero, Prod.snd_zero, add_zero, ← muBar_two'] at h0
  exact h0

/-- Bivariate real-analytic Kato similarity transformation `U(1/4 + δ, ε) : Y →L[ℂ] Y` around
`(δ, ε) = (0, 0)` at radius `r0Default = 1/8`. -/
def katoUY2 (S : StokesWaveFamily) (q : ℝ × ℝ) : YSpace →L[ℂ] YSpace :=
  katoU_op (katoPY2 S q) (P0_Y 2 r0Default)

theorem katoUY2_def (S : StokesWaveFamily) (q : ℝ × ℝ) :
    katoUY2 S q = katoU_op (katoPY2 S q) (P0_Y 2 r0Default) := by rfl

/-- Bivariate real-analytic reduced Hamiltonian operator
`𝔅(1/4 + δ, ε) = P₀^* U(1/4 + δ, ε)^* B(1/4 + δ, ε) U(1/4 + δ, ε) P₀` around `(0, 0)`. -/
def kB2 (S : StokesWaveFamily) (q : ℝ × ℝ) : XSpace →L[ℂ] XSpace :=
  let V : XSpace →L[ℂ] YSpace := (katoUY2 S q).comp (calP 2 r0Default [])
  (inclYX.comp V).adjoint.comp ((BC2 S q).comp V)

theorem kB2_def (S : StokesWaveFamily) (q : ℝ × ℝ) :
    kB2 S q =
      (inclYX.comp ((katoUY2 S q).comp (calP 2 r0Default []))).adjoint.comp
        ((BC2 S q).comp ((katoUY2 S q).comp (calP 2 r0Default []))) := by rfl

private theorem mul_clm_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : ℝ × ℝ → E →L[ℂ] E} (hF : AnalyticAt ℝ F 0) (hG : AnalyticAt ℝ G 0) :
    AnalyticAt ℝ (fun q ↦ F q * G q) 0 :=
  (IsAnalyticBigO.clm_comp (IsAnalyticBigO.of_analyticAt hF)
    (IsAnalyticBigO.of_analyticAt hG)).analyticAt

/-- Real-analyticity of `katoUY2 S` at `(0, 0)`. -/
theorem analyticAt_katoUY2 (S : StokesWaveFamily) : AnalyticAt ℝ (katoUY2 S) 0 := by
  let Δ : ℝ × ℝ → YSpace →L[ℂ] YSpace := fun q ↦ katoPY2 S q - P0_Y 2 r0Default
  have haΔ : AnalyticAt ℝ Δ 0 := (analyticAt_katoPY2 S).sub analyticAt_const
  have haΔ2 : AnalyticAt ℝ (fun q ↦ Δ q ^ 2) 0 := by
    simpa only [sq] using mul_clm_analyticAt haΔ haΔ
  have hΔ20 : (fun q ↦ Δ q ^ 2) 0 = 0 := by simp [Δ, katoPY2_zero]
  have haS : AnalyticAt ℝ (fun q ↦ katoS_op (katoPY2 S q) (P0_Y 2 r0Default)) 0 :=
    ((analyticAt_invSqrtOneSub (R := YSpace →L[ℂ] YSpace)).restrictScalars.comp_of_eq
      haΔ2 hΔ20).congr (.of_forall fun _ ↦ (katoS_op_def _ _).symm)
  have haA : AnalyticAt ℝ
      (fun q ↦ katoPY2 S q * P0_Y 2 r0Default +
        (1 - katoPY2 S q) * (1 - P0_Y 2 r0Default)) 0 :=
    (mul_clm_analyticAt (analyticAt_katoPY2 S) analyticAt_const).add
      (mul_clm_analyticAt (analyticAt_const.sub (analyticAt_katoPY2 S)) analyticAt_const)
  exact (mul_clm_analyticAt haS haA).congr (.of_forall fun _ ↦
    (katoU_op_def _ _).symm.trans (katoUY2_def _ _).symm)

/-- Local agreement of `katoUY2 S` with `katoU S 2 r0Default` near `(0, 0)`. -/
theorem katoUY2_eventuallyEq_katoU (S : StokesWaveFamily) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, katoUY2 S q = katoU S 2 r0Default (1 / 4 + q.1) q.2 :=
  (katoPY2_eventuallyEq_katoP S).mono fun q hq ↦ by
    rw [katoUY2_def, hq, P0_Y_eq_katoP_zero S, ← katoU_def]

/-- Real-analyticity of `kB2 S` at `(0, 0)`. -/
theorem analyticAt_kB2 (S : StokesWaveFamily) : AnalyticAt ℝ (kB2 S) 0 := by
  let rCompPi0 : (YSpace →L[ℂ] YSpace) →L[ℂ] (XSpace →L[ℂ] YSpace) :=
    (ContinuousLinearMap.compL ℂ XSpace YSpace YSpace).flip (calP 2 r0Default [])
  let lCompIncl : (XSpace →L[ℂ] YSpace) →L[ℂ] (XSpace →L[ℂ] XSpace) :=
    ContinuousLinearMap.compL ℂ XSpace YSpace XSpace inclYX
  have haV : AnalyticAt ℝ (fun q ↦ (katoUY2 S q).comp (calP 2 r0Default [])) 0 :=
    ((rCompPi0.restrictScalars ℝ).analyticAt _).comp (analyticAt_katoUY2 S)
  have haL : AnalyticAt ℝ
      (fun q ↦ (inclYX.comp ((katoUY2 S q).comp (calP 2 r0Default []))).adjoint) 0 :=
    (adjointR.analyticAt _).comp (((lCompIncl.restrictScalars ℝ).analyticAt _).comp haV)
  have haR : AnalyticAt ℝ
      (fun q ↦ (BC2 S q).comp ((katoUY2 S q).comp (calP 2 r0Default []))) 0 :=
    (IsAnalyticBigO.clm_comp (IsAnalyticBigO.of_analyticAt (analyticAt_BC2 S))
      (IsAnalyticBigO.of_analyticAt haV)).analyticAt
  exact (mul_clm_analyticAt haL haR).congr (.of_forall fun _ ↦ (kB2_def _ _).symm)

/-- Local agreement of `kB2 S` with `kB S 2 r0Default` near `(0, 0)`. -/
theorem kB2_eventuallyEq_kB (S : StokesWaveFamily) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, kB2 S q = kB S 2 r0Default (1 / 4 + q.1) q.2 := by
  filter_upwards [BC2_eventuallyEq_BOp S, katoUY2_eventuallyEq_katoU S] with q hB hU
  rw [kB2_def, hB, hU, calP_nil_eq_katoPXY_zero S, ← kB_def]

/-! ### 2. Algebraic intertwining and exact cancellation of `B₀` -/

private theorem eventually_katoSpectralAt_two (S : StokesWaveFamily) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, KatoSpectralAt S 2 r0Default (1 / 4 + q.1) q.2 := by
  obtain ⟨δ, hδ, -, -, -, -, -, -, hspec⟩ :=
    katoReduction_analytic_even S (p := 2) (by decide) (by decide) isSpectralGapRadius_r0Default
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ] with q hq
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hq
  refine hspec (1 / 4 + q.1) q.2 ?_ hq.2
  rw [muBar_two', add_sub_cancel_left]
  exact hq.1

private theorem katoSpectralAt_two_zero (S : StokesWaveFamily) :
    KatoSpectralAt S 2 r0Default (1 / 4) 0 := by
  have h := (eventually_katoSpectralAt_two S).self_of_nhds
  simpa using h

private theorem idemp_pow_sub_sq_mul {R : Type*} [Ring R] {P P₀ : R}
    (hP : P * P = P) (hP₀ : P₀ * P₀ = P₀) :
    ((P - P₀) ^ 2 * P₀ = -(P₀ * (P - P₀) * P₀)) ∧
    ∀ n : ℕ, ((P - P₀) ^ 2) ^ n * (P * P₀) = (P * P₀) * (-(P₀ * (P - P₀) * P₀)) ^ n := by
  have hK : (P - P₀) ^ 2 * P₀ = -(P₀ * (P - P₀) * P₀) := by
    have hl : (P - P₀) ^ 2 * P₀ = -(P₀ * P * P₀ - P₀) := by
      rw [sq, sub_mul, mul_sub, mul_sub, sub_mul, sub_mul, sub_mul, hP,
        mul_assoc P P₀ P₀, hP₀, hP₀, sub_self, zero_sub]
    have hr : -(P₀ * (P - P₀) * P₀) = -(P₀ * P * P₀ - P₀) := by
      rw [mul_sub, sub_mul, hP₀, hP₀]
    exact hl.trans hr.symm
  let K : R := P₀ * (P - P₀) * P₀
  have hP0K : P₀ * K = K := by
    dsimp only [K]
    rw [← mul_assoc, ← mul_assoc, hP₀]
  have hstep : (P - P₀) ^ 2 * (P * P₀) = (P * P₀) * (-K) := by
    calc (P - P₀) ^ 2 * (P * P₀)
        = ((P - P₀) ^ 2 * P) * P₀ := (mul_assoc _ _ _).symm
      _ = P * ((P - P₀) ^ 2 * P₀) := by rw [← (idemp_comm_sub_sq hP hP₀).1, mul_assoc]
      _ = -(P * K) := by rw [hK, mul_neg]
      _ = -(P * (P₀ * K)) := by rw [hP0K]
      _ = -((P * P₀) * K) := by rw [← mul_assoc P P₀ K]
      _ = (P * P₀) * (-K) := (mul_neg _ _).symm
  refine ⟨hK, fun n ↦ ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    change ((P - P₀) ^ 2) ^ (n + 1) * (P * P₀) = P * P₀ * (-K) ^ (n + 1)
    calc ((P - P₀) ^ 2) ^ (n + 1) * (P * P₀)
        = ((P - P₀) ^ 2) ^ n * ((P - P₀) ^ 2 * (P * P₀)) := by rw [pow_succ, mul_assoc]
      _ = ((P - P₀) ^ 2) ^ n * (P * P₀ * (-K)) := by rw [hstep]
      _ = (((P - P₀) ^ 2) ^ n * (P * P₀)) * (-K) := (mul_assoc _ _ _).symm
      _ = (P * P₀ * (-K) ^ n) * (-K) := by rw [ih]
      _ = P * P₀ * ((-K) ^ n * (-K)) := mul_assoc _ _ _
      _ = P * P₀ * (-K) ^ (n + 1) := by rw [← pow_succ]

private def zeroStokesWaveFamily : StokesWaveFamily where
  p _ := 0
  a _ := 0
  analytic_p := analyticAt_const
  analytic_a := analyticAt_const
  p_zero := rfl
  a_zero := rfl
  realEven_p _ := (isRealEvenCoeff_def 0).2 fun _ ↦ by simp
  realEven_a _ := (isRealEvenCoeff_def 0).2 fun _ ↦ by simp

private theorem P0_Y_mul_self :
    P0_Y 2 r0Default * P0_Y 2 r0Default = P0_Y 2 r0Default := by
  rw [P0_Y_eq_katoP_zero zeroStokesWaveFamily, muBar_two']
  exact (katoSpectralAt_two_zero zeroStokesWaveFamily).katoP_mul_self

private theorem P0_Y_comp_calP_nil :
    (P0_Y 2 r0Default).comp (calP 2 r0Default []) = calP 2 r0Default [] := by
  have hQ0 := (katoSpectralAt_two_zero zeroStokesWaveFamily).katoPX_mul_self
  rw [← muBar_two', ← inclYX_comp_katoPXY, ← calP_nil_eq_katoPXY_zero zeroStokesWaveFamily] at hQ0
  ext1 x
  apply inclYX_injective
  have h1 := congrArg (fun T : XSpace →L[ℂ] XSpace ↦ T x) hQ0
  simpa [P0_Y_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using h1

private theorem B0_quarter_comp_calP_nil :
    (B0 (1 / 4)).comp (calP 2 r0Default []) =
      ((-I * (omegaStar 2 : ℂ)) • cJX).comp (inclYX.comp (calP 2 r0Default [])) := by
  have hspan := range_katoP_zero_eq_span zeroStokesWaveFamily (p := 2) (by decide)
    isSpectralGapRadius_r0Default
  have hB0_eq : B0 (1 / 4) = (-cJX).comp (L0 (1 / 4)) := by
    ext1 u; simp [L0_def, ContinuousLinearMap.comp_apply, cJX_apply_cJX]
  have heig : ∀ u ∈ Submodule.span ℂ ({fEig (kPrimeIdx 2) .pos (muBar 2),
      fEig (kIdx 2) .neg (muBar 2)} : Set YSpace),
      B0 (1 / 4) u = (-I * (omegaStar 2 : ℂ)) • cJX (inclYX u) := by
    intro u hu
    refine Submodule.span_induction (p := fun u _ ↦
      B0 (1 / 4) u = (-I * (omegaStar 2 : ℂ)) • cJX (inclYX u)) ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, map_add, map_add, smul_add])
      (fun c a _ ha ↦ by rw [map_smul, ha, map_smul, map_smul, smul_comm]) hu
    intro v hv
    rcases Set.mem_insert_iff.1 hv with rfl | hv'
    · rw [hB0_eq, ContinuousLinearMap.comp_apply, muBar_two',
        L0_fEig, ← muBar_two', omegaVal_kPrimeIdx_pos (by decide), muBar_two',
        map_smul, neg_apply, smul_neg, ← neg_smul, neg_mul]
    · rw [Set.mem_singleton_iff.1 hv', hB0_eq, ContinuousLinearMap.comp_apply, muBar_two',
        L0_fEig, ← muBar_two', omegaVal_kIdx_neg (by decide), muBar_two',
        map_smul, neg_apply, smul_neg, ← neg_smul, neg_mul]
  ext1 x
  have hmem : calP 2 r0Default [] x ∈
      LinearMap.range (katoP zeroStokesWaveFamily 2 r0Default (muBar 2) 0).toLinearMap := by
    rw [← P0_Y_eq_katoP_zero zeroStokesWaveFamily]
    exact ⟨calP 2 r0Default [] x,
      congrArg (fun T : XSpace →L[ℂ] YSpace ↦ T x) P0_Y_comp_calP_nil⟩
  rw [hspan] at hmem
  simpa [ContinuousLinearMap.comp_apply] using heig _ hmem

private def kKX (S : StokesWaveFamily) (q : ℝ × ℝ) : XSpace →L[ℂ] XSpace :=
  let Q₀ : XSpace →L[ℂ] XSpace := inclYX.comp (calP 2 r0Default [])
  Q₀ * (inclYX.comp (katoPXY2 S q) - Q₀) * Q₀

private def kSK (S : StokesWaveFamily) (q : ℝ × ℝ) : XSpace →L[ℂ] XSpace :=
  invSqrtOneSub (-kKX S q)

private theorem kKX_zero (S : StokesWaveFamily) : kKX S 0 = 0 := by
  simp [kKX, katoPXY2_zero]

private theorem analyticAt_kKX (S : StokesWaveFamily) : AnalyticAt ℝ (kKX S) 0 := by
  let Q₀ : XSpace →L[ℂ] XSpace := inclYX.comp (calP 2 r0Default [])
  let lCompIncl : (XSpace →L[ℂ] YSpace) →L[ℂ] (XSpace →L[ℂ] XSpace) :=
    ContinuousLinearMap.compL ℂ XSpace YSpace XSpace inclYX
  have haQ : AnalyticAt ℝ (fun q ↦ inclYX.comp (katoPXY2 S q) - Q₀) 0 :=
    (((lCompIncl.restrictScalars ℝ).analyticAt _).comp (analyticAt_katoPXY2 S)).sub
      analyticAt_const
  exact mul_clm_analyticAt (mul_clm_analyticAt analyticAt_const haQ) analyticAt_const

private theorem analyticAt_kSK (S : StokesWaveFamily) : AnalyticAt ℝ (kSK S) 0 := by
  have haNeg : AnalyticAt ℝ (fun q ↦ -kKX S q) 0 := (analyticAt_kKX S).neg
  have h0 : (fun q ↦ -kKX S q) 0 = 0 := by simp [kKX_zero]
  exact ((analyticAt_invSqrtOneSub (R := XSpace →L[ℂ] XSpace)).restrictScalars.comp_of_eq
    haNeg h0).congr (.of_forall fun _ ↦ rfl)

private theorem calP_nil_comp_neg_kKX_pow (S : StokesWaveFamily) (q : ℝ × ℝ) (n : ℕ) :
    (calP 2 r0Default []).comp ((-kKX S q) ^ n) =
      ((-(P0_Y 2 r0Default * (katoPY2 S q - P0_Y 2 r0Default) * P0_Y 2 r0Default)) ^ n).comp
        (calP 2 r0Default []) := by
  let pi0 := calP 2 r0Default []
  let P₀ := P0_Y 2 r0Default
  let KY := P₀ * (katoPY2 S q - P₀) * P₀
  have hpi0 (y : XSpace) : pi0 (inclYX (pi0 y)) = pi0 y := by
    have h1 := congrArg (fun T : XSpace →L[ℂ] YSpace ↦ T y) P0_Y_comp_calP_nil
    rwa [P0_Y_def, ContinuousLinearMap.comp_apply] at h1
  have hbase : pi0.comp (-kKX S q) = (-KY).comp pi0 := by
    ext1 x
    dsimp only [KY, P₀, kKX]
    rw [P0_Y_def, katoPY2_def]
    simp only [pi0, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, neg_apply,
      sub_apply, map_neg, map_sub, hpi0]
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [pi0, KY, P₀] at hbase ⊢
    rw [pow_succ, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc, ih,
      ContinuousLinearMap.comp_assoc, hbase, ← ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.mul_def, ← pow_succ]

private theorem katoUY2_comp_calP_nil_eventually (S : StokesWaveFamily) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0,
      (katoUY2 S q).comp (calP 2 r0Default []) =
        ((katoPY2 S q).comp (calP 2 r0Default [])).comp (kSK S q) := by
  have hnormK : ∀ᶠ q : ℝ × ℝ in 𝓝 0, ‖-kKX S q‖ < 1 :=
    (analyticAt_kKX S).neg.continuousAt.norm.eventually_lt continuousAt_const
      (by simp [kKX_zero])
  filter_upwards [eventually_katoSpectralAt_two S, katoPY2_eventuallyEq_katoP S, hnormK]
    with q hspec hP_eq hKn
  let pi0 := calP 2 r0Default []
  let P := katoPY2 S q
  let P₀ := P0_Y 2 r0Default
  have hP : P * P = P := by dsimp [P]; rw [hP_eq]; exact hspec.katoP_mul_self
  have hP₀ : P₀ * P₀ = P₀ := P0_Y_mul_self
  have hnormY : ‖(P - P₀) ^ 2‖ < 1 := by
    dsimp [P, P₀]; rw [hP_eq, P0_Y_eq_katoP_zero S]; exact hspec.hnormY
  have hu := (katoU_op_mul_right_eq_left_mul hP hP₀ hnormY).2
  have h1 : (katoUY2 S q).comp pi0 = (katoS_op P P₀ * (P * P₀)).comp pi0 := by
    calc (katoUY2 S q).comp pi0
        = (katoU_op P P₀).comp (P₀.comp pi0) := by
          rw [katoUY2_def]; dsimp only [P, P₀, pi0]; rw [P0_Y_comp_calP_nil]
      _ = (katoU_op P P₀ * P₀).comp pi0 := by
          rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def]
      _ = (katoS_op P P₀ * (P * P₀)).comp pi0 := by rw [hu, mul_assoc]
  rw [h1, katoS_op_def, kSK]
  let rMulPP0 : (YSpace →L[ℂ] YSpace) →L[ℂ] (XSpace →L[ℂ] YSpace) :=
    ((ContinuousLinearMap.compL ℂ XSpace YSpace YSpace).flip pi0).comp
      ((ContinuousLinearMap.mul ℂ (YSpace →L[ℂ] YSpace)).flip (P * P₀))
  let lCompPPi0 : (XSpace →L[ℂ] XSpace) →L[ℂ] (XSpace →L[ℂ] YSpace) :=
    ContinuousLinearMap.compL ℂ XSpace XSpace YSpace (P.comp pi0)
  have hs1 := (summable_norm_invSqrtOneSub hnormY).of_norm
  have hs2 := (summable_norm_invSqrtOneSub hKn).of_norm
  have hm1 := rMulPP0.map_tsum hs1
  have hm2 := lCompPPi0.map_tsum hs2
  change rMulPP0 (invSqrtOneSub ((P - P₀) ^ 2)) = lCompPPi0 (invSqrtOneSub (-kKX S q))
  rw [invSqrtOneSub_def, invSqrtOneSub_def, hm1, hm2]
  refine tsum_congr fun n ↦ ?_
  rw [rMulPP0.map_smul, lCompPPi0.map_smul]
  congr 1
  dsimp only [rMulPP0, lCompPPi0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.mul_apply', pi0]
  rw [(idemp_pow_sub_sq_mul hP hP₀).2 n, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_assoc, ← calP_nil_comp_neg_kKX_pow S q n,
    ← ContinuousLinearMap.comp_assoc, ContinuousLinearMap.mul_def]
  dsimp only [P, P₀]
  ext1 x
  have h0 := congrArg (fun T : XSpace →L[ℂ] YSpace ↦ T (((-kKX S q) ^ n) x)) P0_Y_comp_calP_nil
  simpa only [ContinuousLinearMap.comp_apply] using congrArg (katoPY2 S q) h0

private theorem sesqForm_BOp_katoP_symm (S : StokesWaveFamily) {μ ε : ℝ}
    (h : KatoSpectralAt S 2 r0Default μ ε) (u v : YSpace) :
    sesqForm (BOp S μ ε (katoP S 2 r0Default μ ε u)) (inclYX v) =
      sesqForm (BOp S μ ε u) (inclYX (katoP S 2 r0Default μ ε v)) := by
  have hsym := h.sympForm_katoPX (LOp S μ ε u) (inclYX v)
  rw [h.katoPX_comm_LOp, ← inclYX_katoP, LOp_def, sympForm_def, sympForm_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, cJX_apply_cJX,
    cJX_apply_cJX, sesqForm_neg_left, sesqForm_neg_left] at hsym
  exact neg_inj.1 hsym

private theorem kB2_reduction_eventually (S : StokesWaveFamily) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0,
      let Q₀ : XSpace →L[ℂ] XSpace := inclYX.comp (calP 2 r0Default [])
      let T_raw : XSpace →L[ℂ] XSpace :=
        Q₀.adjoint.comp (((BC2 S q - B0 (1 / 4)).comp (katoPY2 S q)).comp (calP 2 r0Default []))
      T_raw.adjoint = T_raw ∧
        kB2 S q = symP0 2 r0Default (B0 (1 / 4)) +
          (kSK S q).adjoint * T_raw * kSK S q := by
  have hnormK : ∀ᶠ q : ℝ × ℝ in 𝓝 0, ‖-kKX S q‖ < 1 :=
    (analyticAt_kKX S).neg.continuousAt.norm.eventually_lt continuousAt_const
      (by simp [kKX_zero])
  filter_upwards [eventually_katoSpectralAt_two S, BC2_eventuallyEq_BOp S,
    katoPY2_eventuallyEq_katoP S, katoPXY2_eventuallyEq_katoPXY S,
    katoUY2_comp_calP_nil_eventually S, hnormK]
    with q hspec hB_eq hP_eq hPXY_eq hU_eq hKn
  intro Q₀ T_raw
  let pi0 := calP 2 r0Default []
  let P := katoPY2 S q
  let Q := inclYX.comp (katoPXY2 S q)
  let G₀ : XSpace →L[ℂ] XSpace := Q₀.adjoint.comp ((B0 (1 / 4)).comp pi0)
  let M_P : XSpace →L[ℂ] XSpace :=
    (inclYX.comp (P.comp pi0)).adjoint.comp ((BC2 S q).comp (P.comp pi0))
  have h₀ := katoSpectralAt_two_zero S
  have hQ_eq : Q = katoPX S 2 r0Default (1 / 4 + q.1) q.2 := by
    dsimp [Q]; rw [hPXY_eq, inclYX_comp_katoPXY]
  have hQ0_eq : Q₀ = katoPX S 2 r0Default (1 / 4) 0 := by
    dsimp [Q₀]; rw [calP_nil_eq_katoPXY_zero S, inclYX_comp_katoPXY, muBar_two']
  have hQ0_idem : Q₀ * Q₀ = Q₀ := by rw [hQ0_eq]; exact h₀.katoPX_mul_self
  have hP_idem : P * P = P := by dsimp [P]; rw [hP_eq]; exact hspec.katoP_mul_self
  have hMP_eq : M_P = Q₀.adjoint.comp (((BC2 S q).comp P).comp pi0) := by
    refine clm_ext_sesqForm fun x y ↦ ?_
    change sesqForm ((inclYX.comp (P.comp pi0)).adjoint (BC2 S q (P (pi0 x)))) y =
      sesqForm (Q₀.adjoint (BC2 S q (P (pi0 x)))) y
    rw [sesqForm_adjoint_left, sesqForm_adjoint_left]
    change sesqForm (BC2 S q (P (pi0 x))) (inclYX (P (pi0 y))) =
      sesqForm (BC2 S q (P (pi0 x))) (inclYX (pi0 y))
    have hPP : P (P (pi0 x)) = P (pi0 x) :=
      congrArg (fun T : YSpace →L[ℂ] YSpace ↦ T (pi0 x)) hP_idem
    rw [← hPP]
    dsimp only [P] at hPP ⊢
    rw [hB_eq, hP_eq, sesqForm_BOp_katoP_symm S hspec
      (katoP S 2 r0Default (1 / 4 + q.1) q.2 (pi0 x)) (pi0 y)]
    rw [hP_eq] at hPP
    rw [hPP]
  have hMP_sa : M_P.adjoint = M_P := by
    refine clm_ext_sesqForm fun x y ↦ ?_
    rw [sesqForm_adjoint_left]
    change sesqForm x ((inclYX.comp (P.comp pi0)).adjoint (BC2 S q (P (pi0 y)))) =
      sesqForm ((inclYX.comp (P.comp pi0)).adjoint (BC2 S q (P (pi0 x)))) y
    rw [sesqForm_symm, sesqForm_adjoint_left, sesqForm_symm, star_star, sesqForm_adjoint_left]
    change sesqForm (inclYX (P (pi0 x))) (BC2 S q (P (pi0 y))) =
      sesqForm (BC2 S q (P (pi0 x))) (inclYX (P (pi0 y)))
    rw [hB_eq, sesqForm_BOp]
  have hB0_sym : ∀ u v : YSpace,
      sesqForm (B0 (1 / 4) u) (inclYX v) = sesqForm (inclYX u) (B0 (1 / 4) v) := by
    intro u v
    rw [← BOp_zero S (1 / 4), sesqForm_BOp]
  have hG0_symP0 : G₀ = symP0 2 r0Default (B0 (1 / 4)) :=
    (symP0_eq_of_sesqForm_symm 2 r0Default hB0_sym).symm
  have hG0_sa : G₀.adjoint = G₀ := by
    refine clm_ext_sesqForm fun x y ↦ ?_
    rw [sesqForm_adjoint_left, sesqForm_symm]
    change star (sesqForm (Q₀.adjoint (B0 (1 / 4) (pi0 y))) x) =
      sesqForm (Q₀.adjoint (B0 (1 / 4) (pi0 x))) y
    rw [sesqForm_adjoint_left, sesqForm_adjoint_left, ← sesqForm_symm]
    exact (hB0_sym (pi0 x) (pi0 y)).symm
  have hIQ : inclYX.comp (P.comp pi0) = Q * Q₀ := by
    ext1 x
    dsimp [P, Q, Q₀, pi0]
    rw [katoPY2_def]
    rfl
  have hstar : star (-I * (omegaStar 2 : ℂ)) = I * (omegaStar 2 : ℂ) := by
    simp
  have hB0P_eq : Q₀.adjoint.comp (((B0 (1 / 4)).comp P).comp pi0) = G₀ * (1 + kKX S q) := by
    have hQ0_one_add : Q₀ * (1 + kKX S q) = Q₀ * Q * Q₀ := by
      have h1 : Q₀ * (Q₀ * (Q - Q₀) * Q₀) = Q₀ * Q * Q₀ - Q₀ := by
        rw [← mul_assoc Q₀ (Q₀ * (Q - Q₀)) Q₀, ← mul_assoc Q₀ Q₀ (Q - Q₀), hQ0_idem,
          mul_sub, sub_mul, hQ0_idem, hQ0_idem]
      change Q₀ * (1 + Q₀ * (Q - Q₀) * Q₀) = Q₀ * Q * Q₀
      rw [mul_add, mul_one, h1]
      abel
    have hpi0Q0 : pi0.comp Q₀ = pi0 := by
      dsimp only [Q₀, pi0]
      rw [← ContinuousLinearMap.comp_assoc, ← P0_Y_def]
      exact P0_Y_comp_calP_nil
    refine clm_ext_sesqForm fun x y ↦ ?_
    have hG0_mul : G₀ * (1 + kKX S q) = G₀ * (Q₀ * Q * Q₀) := by
      have hG0Q0 : G₀ * Q₀ = G₀ := by
        dsimp [G₀]
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc,
          ContinuousLinearMap.comp_assoc, hpi0Q0]
      calc G₀ * (1 + kKX S q)
          = (G₀ * Q₀) * (1 + kKX S q) := by rw [hG0Q0]
        _ = G₀ * (Q₀ * (1 + kKX S q)) := mul_assoc _ _ _
        _ = G₀ * (Q₀ * Q * Q₀) := by rw [hQ0_one_add]
    change sesqForm (Q₀.adjoint (B0 (1 / 4) (P (pi0 x)))) y =
      sesqForm ((G₀ * (1 + kKX S q)) x) y
    rw [hG0_mul]
    change sesqForm (Q₀.adjoint (B0 (1 / 4) (P (pi0 x)))) y =
      sesqForm (Q₀.adjoint (B0 (1 / 4) (pi0 ((Q₀ * Q * Q₀) x)))) y
    rw [sesqForm_adjoint_left, sesqForm_adjoint_left]
    have hb0_y : B0 (1 / 4) (pi0 y) = (-I * (omegaStar 2 : ℂ)) • cJX (Q₀ y) :=
      congrArg (fun T : XSpace →L[ℂ] XSpace ↦ T y) B0_quarter_comp_calP_nil
    have hb0_x : B0 (1 / 4) (pi0 ((Q₀ * Q * Q₀) x)) =
        (-I * (omegaStar 2 : ℂ)) • cJX (Q₀ ((Q₀ * Q * Q₀) x)) :=
      congrArg (fun T : XSpace →L[ℂ] XSpace ↦ T ((Q₀ * Q * Q₀) x)) B0_quarter_comp_calP_nil
    have hQ0QQ0 : Q₀ ((Q₀ * Q * Q₀) x) = (Q₀ * Q * Q₀) x := by
      change ((Q₀ * Q₀) * Q * Q₀) x = _; rw [hQ0_idem]
    change sesqForm (B0 (1 / 4) (P (pi0 x))) (inclYX (pi0 y)) =
      sesqForm (B0 (1 / 4) (pi0 ((Q₀ * Q * Q₀) x))) (Q₀ y)
    rw [hB0_sym (P (pi0 x)) (pi0 y), show inclYX (P (pi0 x)) = (Q * Q₀) x from
      congrArg (fun T : XSpace →L[ℂ] XSpace ↦ T x) hIQ, hb0_y, hb0_x, hQ0QQ0]
    have hcJX_r : sesqForm ((Q * Q₀) x) (cJX (Q₀ y)) = -sympForm ((Q * Q₀) x) (Q₀ y) := by
      rw [sympForm_def, sesqForm_cJX_left, neg_neg]
    rw [sesqForm_smul_right, sesqForm_smul_left, hcJX_r, ← sympForm_def, hstar]
    have hsym_eq : sympForm ((Q * Q₀) x) (Q₀ y) = sympForm ((Q₀ * Q * Q₀) x) (Q₀ y) := by
      have hs0 : ∀ a b : XSpace, sympForm (Q₀ a) b = sympForm a (Q₀ b) := by
        rw [hQ0_eq]; exact h₀.sympForm_katoPX
      calc sympForm ((Q * Q₀) x) (Q₀ y)
          = sympForm (Q₀ ((Q * Q₀) x)) y := (hs0 _ _).symm
        _ = sympForm (Q₀ (Q₀ ((Q * Q₀) x))) y := by
            congr 1; exact (congrArg (fun T : XSpace →L[ℂ] XSpace ↦ T ((Q * Q₀) x)) hQ0_idem).symm
        _ = sympForm ((Q₀ * Q * Q₀) x) (Q₀ y) := hs0 _ _
    rw [hsym_eq]
    ring
  have hGK_sa : (G₀ * kKX S q).adjoint = G₀ * kKX S q := by
    refine clm_ext_sesqForm fun x y ↦ ?_
    rw [sesqForm_adjoint_left, sesqForm_symm]
    have hQ0K : Q₀ * kKX S q = kKX S q := by
      dsimp [kKX, Q₀]; rw [← mul_assoc, ← mul_assoc, hQ0_idem]
    have hl (a b : XSpace) :
        sesqForm ((G₀ * kKX S q) a) b =
          (-I * (omegaStar 2 : ℂ)) * sympForm (kKX S q a) (Q₀ b) := by
      change sesqForm (Q₀.adjoint (B0 (1 / 4) (calP 2 r0Default [] (kKX S q a)))) b = _
      have hb0_a : B0 (1 / 4) (calP 2 r0Default [] (kKX S q a)) =
          (-I * (omegaStar 2 : ℂ)) • cJX (Q₀ (kKX S q a)) :=
        congrArg (fun T : XSpace →L[ℂ] XSpace ↦ T (kKX S q a)) B0_quarter_comp_calP_nil
      rw [sesqForm_adjoint_left, hb0_a,
        show Q₀ (kKX S q a) = kKX S q a from
          congrArg (fun T : XSpace →L[ℂ] XSpace ↦ T a) hQ0K,
        sesqForm_smul_left, ← sympForm_def]
    rw [hl y x, hl x y]
    have hs0 : ∀ a b : XSpace, sympForm (Q₀ a) b = sympForm a (Q₀ b) := by
      rw [hQ0_eq]; exact h₀.sympForm_katoPX
    have hsQ : ∀ a b : XSpace, sympForm (Q a) b = sympForm a (Q b) := by
      rw [hQ_eq]; exact hspec.sympForm_katoPX
    have hsD (a b : XSpace) : sympForm ((Q - Q₀) a) b = sympForm a ((Q - Q₀) b) := by
      have hsub_l (u v w : XSpace) : sympForm (u - v) w = sympForm u w - sympForm v w := by
        rw [sub_eq_add_neg, sympForm_add_left, ← neg_one_smul ℂ v, sympForm_smul_left]
        ring
      have hsub_r (u v w : XSpace) : sympForm u (v - w) = sympForm u v - sympForm u w := by
        rw [sub_eq_add_neg, sympForm_add_right, ← neg_one_smul ℂ w, sympForm_smul_right]
        simp [sub_eq_add_neg]
      rw [sub_apply, sub_apply, hsub_l, hsub_r, hsQ, hs0]
    have hsymK : sympForm (kKX S q y) (Q₀ x) = sympForm (Q₀ y) (kKX S q x) := by
      have hQ0x : Q₀ (Q₀ x) = Q₀ x := congrArg (fun T : XSpace →L[ℂ] XSpace ↦ T x) hQ0_idem
      have hQ0y : Q₀ (Q₀ y) = Q₀ y := congrArg (fun T : XSpace →L[ℂ] XSpace ↦ T y) hQ0_idem
      calc sympForm (Q₀ ((Q - Q₀) (Q₀ y))) (Q₀ x)
          = sympForm ((Q - Q₀) (Q₀ y)) (Q₀ (Q₀ x)) := hs0 _ _
        _ = sympForm ((Q - Q₀) (Q₀ y)) (Q₀ x) := by rw [hQ0x]
        _ = sympForm (Q₀ y) ((Q - Q₀) (Q₀ x)) := hsD _ _
        _ = sympForm (Q₀ (Q₀ y)) ((Q - Q₀) (Q₀ x)) := by rw [hQ0y]
        _ = sympForm (Q₀ y) (Q₀ ((Q - Q₀) (Q₀ x))) := hs0 _ _
    rw [hsymK, sympForm_symm (Q₀ y) (kKX S q x), star_mul, hstar]
    ring
  have hK_comm_G0 : (kKX S q).adjoint * G₀ = G₀ * kKX S q := by
    have h1 : ((G₀ * kKX S q).adjoint : XSpace →L[ℂ] XSpace) = (kKX S q).adjoint * G₀.adjoint :=
      ContinuousLinearMap.adjoint_comp G₀ (kKX S q)
    rw [hGK_sa, hG0_sa] at h1
    exact h1.symm
  have hMP_split : M_P = G₀ * (1 + kKX S q) + T_raw := by
    rw [hMP_eq, ← hB0P_eq]
    dsimp [T_raw, P, pi0]
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  have hTraw_sa : T_raw.adjoint = T_raw := by
    have h1 : T_raw = M_P - (G₀ + G₀ * kKX S q) := by
      rw [hMP_split, mul_add, mul_one]; abel
    rw [h1, map_sub, map_add, hMP_sa, hG0_sa, hGK_sa]
  have hSK_adj : (kSK S q).adjoint = invSqrtOneSub (-(kKX S q).adjoint) := by
    have hpow (n : ℕ) : adjointR ((-kKX S q) ^ n) = (-(kKX S q).adjoint) ^ n := by
      induction n with
      | zero => exact ContinuousLinearMap.adjoint_id
      | succ n ih =>
        rw [pow_succ', adjointR_apply, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.adjoint_comp, map_neg, ← ContinuousLinearMap.mul_def,
          ← adjointR_apply, ih, ← pow_succ]
    exact map_invSqrtOneSub adjointR hKn hpow
  have hSK_G0 : (kSK S q).adjoint * G₀ = G₀ * kSK S q := by
    rw [hSK_adj, kSK]
    have hKn_adj : ‖-(kKX S q).adjoint‖ < 1 := by
      rwa [norm_neg, ContinuousLinearMap.adjoint.norm_map, ← norm_neg]
    have hs1 := (summable_norm_invSqrtOneSub hKn_adj).of_norm
    have hs2 := (summable_norm_invSqrtOneSub hKn).of_norm
    have hm1 := ((ContinuousLinearMap.mul ℂ (XSpace →L[ℂ] XSpace)).flip G₀).map_tsum hs1
    have hm2 := (ContinuousLinearMap.mul ℂ (XSpace →L[ℂ] XSpace) G₀).map_tsum hs2
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at hm1 hm2
    rw [invSqrtOneSub_def, invSqrtOneSub_def, hm1, hm2]
    refine tsum_congr fun n ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm]
    congr 1
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, neg_mul, hK_comm_G0, ← mul_neg, mul_assoc,
        ← pow_succ']
  have hG0_cancel : (kSK S q).adjoint * (G₀ * (1 + kKX S q)) * kSK S q = G₀ := by
    have hcomm1 : (1 - (-kKX S q)) * kSK S q = kSK S q * (1 - (-kKX S q)) :=
      invSqrtOneSub_comm hKn (by noncomm_ring)
    have hsq := invSqrtOneSub_sq_mul_one_sub hKn
    rw [← kSK] at hsq
    calc (kSK S q).adjoint * (G₀ * (1 + kKX S q)) * kSK S q
        = ((kSK S q).adjoint * G₀) * (1 - (-kKX S q)) * kSK S q := by
          rw [sub_neg_eq_add]; simp only [mul_assoc]
      _ = G₀ * (kSK S q * ((1 - (-kKX S q)) * kSK S q)) := by
          rw [hSK_G0]; simp only [mul_assoc]
      _ = G₀ * (kSK S q * kSK S q * (1 - (-kKX S q))) := by rw [hcomm1]; simp only [mul_assoc]
      _ = G₀ := by rw [hsq, mul_one]
  refine ⟨hTraw_sa, ?_⟩
  have hkB2_eq : kB2 S q = (kSK S q).adjoint * M_P * kSK S q := by
    rw [kB2_def, hU_eq]
    dsimp only [M_P, P, pi0]
    rw [← ContinuousLinearMap.comp_assoc inclYX, ContinuousLinearMap.adjoint_comp]
    rfl
  rw [hkB2_eq, hMP_split, mul_add, add_mul, hG0_cancel, hG0_symP0]

/-! ### 3. Order-4 expansion of `invSqrtOneSub (-kKX S q)` and `T_raw` -/

private theorem invSqrtOneSub_sub_linear_isAnalyticBigO
    {T : ℝ × ℝ → XSpace →L[ℂ] XSpace}
    (hT : IsAnalyticBigO T (Finset.antidiagonal 2).toList) :
    IsAnalyticBigO
      (fun q : ℝ × ℝ ↦ invSqrtOneSub (T q) - (1 + (1 / 2 : ℂ) • T q))
      (Finset.antidiagonal 4).toList := by
  have hT0 : T 0 = 0 := by
    rcases (IsAnalyticBigO_def _ _).1 hT with ⟨_, C, _, hbd⟩
    have h0 := hbd.self_of_nhds
    have hS : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
    have hM : ((Finset.antidiagonal 2).toList.map
        fun mn ↦ |(0 : ℝ)| ^ mn.1 * |(0 : ℝ)| ^ mn.2).sum = 0 := by
      simp [Finset.toList, hS]
    simp only [Prod.fst_zero, Prod.snd_zero] at h0
    rwa [hM, mul_zero, norm_le_zero_iff] at h0
  let Sf : ℝ × ℝ → XSpace →L[ℂ] XSpace := fun q ↦ invSqrtOneSub (T q)
  have haS : AnalyticAt ℝ Sf 0 :=
    ((analyticAt_invSqrtOneSub (R := XSpace →L[ℂ] XSpace)).restrictScalars.comp_of_eq
      hT.analyticAt hT0).congr (.of_forall fun _ ↦ rfl)
  have hS0 : Sf 0 = 1 := by
    dsimp [Sf]
    rw [hT0, invSqrtOneSub_def, tsum_eq_single 0]
    · simp [Ring.multichoose_eq]
    · intro n hn; rw [zero_pow hn, smul_zero]
  let Lop : ℝ × ℝ → XSpace →L[ℂ] XSpace :=
    fun q ↦ (1 / 2 : ℂ) • ((Sf q + (1 + (1 / 2 : ℂ) • T q)) * (1 - T q))
  let Uop : ℝ × ℝ → XSpace →L[ℂ] XSpace := fun q ↦ 1 - Lop q
  have haT : AnalyticAt ℝ T 0 := hT.analyticAt
  have haL : AnalyticAt ℝ Lop 0 := by
    have ha1 : AnalyticAt ℝ (fun q ↦ Sf q + (1 + (1 / 2 : ℂ) • T q)) 0 :=
      haS.add (analyticAt_const.add ((IsAnalyticBigO.of_analyticAt haT).complex_smul
        (1 / 2 : ℂ)).analyticAt)
    have ha2 : AnalyticAt ℝ (fun q ↦ 1 - T q) 0 := analyticAt_const.sub haT
    exact ((IsAnalyticBigO.of_analyticAt (mul_clm_analyticAt ha1 ha2)).complex_smul
      (1 / 2 : ℂ)).analyticAt
  have haU : AnalyticAt ℝ Uop 0 := analyticAt_const.sub haL
  have hU0 : Uop 0 = 0 := by
    dsimp [Uop, Lop]
    rw [hS0, hT0, smul_zero, add_zero, sub_zero, mul_one, ← two_smul ℂ (1 : XSpace →L[ℂ] XSpace),
      smul_smul]
    norm_num
  have haInv : AnalyticAt ℝ (fun q ↦ Ring.inverse (1 - Uop q)) 0 :=
    ((analyticAt_inverse_one_sub ℂ (XSpace →L[ℂ] XSpace)).restrictScalars.comp_of_eq
      haU hU0).congr (.of_forall fun _ ↦ rfl)
  have hT2 : IsAnalyticBigO (fun q ↦ T q * T q) (Finset.antidiagonal 4).toList := by
    refine (IsAnalyticBigO.clm_comp hT hT).mono_deg fun mn hmn ↦ ?_
    simp only [prodMonomials_def, List.mem_map, List.mem_product, Prod.exists] at hmn
    rcases hmn with ⟨i₁, n₁, i₂, n₂, ⟨h1, h2⟩, rfl⟩
    have hd1 := (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 h1)).ge
    have hd2 := (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 h2)).ge
    omega
  have hT3 : IsAnalyticBigO (fun q ↦ T q * T q * T q) (Finset.antidiagonal 4).toList := by
    refine (IsAnalyticBigO.clm_comp hT2 hT).mono_deg fun mn hmn ↦ ?_
    simp only [prodMonomials_def, List.mem_map, List.mem_product, Prod.exists] at hmn
    rcases hmn with ⟨i₁, n₁, i₂, n₂, ⟨h1, h2⟩, rfl⟩
    have hd1 := (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 h1)).ge
    have hd2 := (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 h2)).ge
    omega
  have hRHS := IsAnalyticBigO.clm_comp_left haInv
    ((hT2.complex_smul (3 / 8 : ℂ)).add (hT3.complex_smul (1 / 8 : ℂ)))
  have hnormT : ∀ᶠ q : ℝ × ℝ in 𝓝 0, ‖T q‖ < 1 :=
    haT.continuousAt.norm.eventually_lt continuousAt_const (by simp [hT0])
  have hnormU : ∀ᶠ q : ℝ × ℝ in 𝓝 0, ‖Uop q‖ < 1 :=
    haU.continuousAt.norm.eventually_lt continuousAt_const (by simp [hU0])
  refine hRHS.congr ?_
  filter_upwards [hnormT, hnormU] with q hTq hUq
  change Ring.inverse (1 - Uop q) *
      ((3 / 8 : ℂ) • (T q * T q) + (1 / 8 : ℂ) • (T q * T q * T q)) =
    Sf q - (1 + (1 / 2 : ℂ) • T q)
  have hu : IsUnit (1 - Uop q) := isUnit_one_sub_of_norm_lt_one hUq
  have h1U : 1 - Uop q = Lop q := sub_sub_cancel 1 (Lop q)
  have hcomm : T q * Sf q = Sf q * T q := invSqrtOneSub_comm hTq rfl
  have hsq : Sf q * Sf q * (1 - T q) = 1 := invSqrtOneSub_sq_mul_one_sub hTq
  have halg : Lop q * (Sf q - (1 + (1 / 2 : ℂ) • T q)) =
      (3 / 8 : ℂ) • (T q * T q) + (1 / 8 : ℂ) • (T q * T q * T q) := by
    dsimp only [Lop]
    let A := 1 + (1 / 2 : ℂ) • T q
    let B := 1 - T q
    have hB_comm : B * Sf q = Sf q * B := by
      dsimp only [B]; rw [sub_mul, one_mul, mul_sub, mul_one, hcomm]
    have hA_comm : A * Sf q = Sf q * A := by
      dsimp only [A]; rw [add_mul, one_mul, smul_mul_assoc, hcomm, mul_add, mul_one, mul_smul_comm]
    have hBA : B * A = A * B := by
      dsimp only [A, B]
      simp only [sub_mul, mul_sub, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc,
        mul_smul_comm]
      module
    have hprod : ((Sf q + A) * B) * (Sf q - A) = Sf q * Sf q * B - A * A * B := by
      calc ((Sf q + A) * B) * (Sf q - A)
          = (Sf q * B + A * B) * Sf q - (Sf q * B + A * B) * A := by rw [add_mul, mul_sub]
        _ = Sf q * (B * Sf q) + A * (B * Sf q) - (Sf q * (B * A) + A * (B * A)) := by
            simp only [add_mul, mul_assoc]
        _ = Sf q * Sf q * B + A * Sf q * B - (Sf q * (A * B) + A * A * B) := by
            rw [hB_comm, hBA]; simp only [mul_assoc]
        _ = Sf q * Sf q * B - A * A * B := by
            rw [hA_comm]; simp only [mul_assoc]; abel
    rw [smul_mul_assoc, hprod, hsq]
    dsimp only [A, B]
    simp only [add_mul, mul_add, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_sub, smul_smul, mul_assoc]
    module
  rw [← halg, ← h1U, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

private theorem kKX_isAnalyticBigO_two (S : StokesWaveFamily) :
    IsAnalyticBigO (kKX S) (Finset.antidiagonal 2).toList := by
  let Q₀ : XSpace →L[ℂ] XSpace := inclYX.comp (calP 2 r0Default [])
  let lCompIncl : (XSpace →L[ℂ] YSpace) →L[ℂ] (XSpace →L[ℂ] XSpace) :=
    ContinuousLinearMap.compL ℂ XSpace YSpace XSpace inclYX
  have hD : IsAnalyticBigO (fun q ↦ inclYX.comp (katoPXY2 S q) - Q₀)
      (Finset.antidiagonal 1).toList :=
    ((katoPXY2_sub_P0_isAnalyticBigO S).clm_applyC lCompIncl).congr (.of_forall fun q ↦ by
      simp [lCompIncl, Q₀, ContinuousLinearMap.comp_sub])
  have hD2 : IsAnalyticBigO (fun q ↦ (inclYX.comp (katoPXY2 S q) - Q₀) ^ 2)
      (Finset.antidiagonal 2).toList := by
    refine ((IsAnalyticBigO.clm_comp hD hD).congr
      (.of_forall fun _ ↦ (sq _).symm)).mono_deg fun mn hmn ↦ ?_
    simp only [prodMonomials_def, List.mem_map, List.mem_product, Prod.exists] at hmn
    rcases hmn with ⟨i₁, n₁, i₂, n₂, ⟨h1, h2⟩, rfl⟩
    have hd1 := (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 h1)).ge
    have hd2 := (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 h2)).ge
    omega
  have hQ0D2Q0 : IsAnalyticBigO
      (fun q ↦ -(Q₀ * (inclYX.comp (katoPXY2 S q) - Q₀) ^ 2 * Q₀))
      (Finset.antidiagonal 2).toList :=
    (IsAnalyticBigO.clm_comp_right
      (IsAnalyticBigO.clm_comp_left analyticAt_const hD2) analyticAt_const).neg
  refine hQ0D2Q0.congr ?_
  filter_upwards [eventually_katoSpectralAt_two S, katoPXY2_eventuallyEq_katoPXY S]
    with q hspec hPXY
  let Q := inclYX.comp (katoPXY2 S q)
  have hQ : Q * Q = Q := by
    dsimp [Q]; rw [hPXY, inclYX_comp_katoPXY]; exact hspec.katoPX_mul_self
  have hQ₀ : Q₀ * Q₀ = Q₀ := by
    dsimp [Q₀]; rw [calP_nil_eq_katoPXY_zero S, inclYX_comp_katoPXY, muBar_two']
    exact (katoSpectralAt_two_zero S).katoPX_mul_self
  have h1 := (idemp_pow_sub_sq_mul hQ hQ₀).1
  change -(Q₀ * (Q - Q₀) ^ 2 * Q₀) = Q₀ * (Q - Q₀) * Q₀
  rw [mul_assoc Q₀, h1, mul_neg, ← mul_assoc, ← mul_assoc, hQ₀, neg_neg]

private theorem PDegY_zero (p : ℕ) (r : ℝ) (δ ε : ℝ) :
    PDegY p r 0 δ ε = P0_Y p r := by
  have hS : Finset.antidiagonal 0 = {(0, 0)} := by decide
  rw [PDegY_eq_sum, hS, Finset.sum_singleton]
  simp [PJetY_zero_zero]

private def kKXJet (m : ℕ) (q : ℝ × ℝ) : XSpace →L[ℂ] XSpace :=
  inclYX.comp (((P0_Y 2 r0Default).comp (PDegY 2 r0Default m q.1 q.2)).comp (calP 2 r0Default []))

private theorem kKXJet_isAnalyticBigO (m : ℕ) :
    IsAnalyticBigO (kKXJet m) (Finset.antidiagonal m).toList := by
  let L₁ : (YSpace →L[ℂ] YSpace) →L[ℂ] (XSpace →L[ℂ] XSpace) :=
    (ContinuousLinearMap.compL ℂ XSpace YSpace XSpace inclYX).comp
      (((ContinuousLinearMap.compL ℂ XSpace YSpace YSpace).flip (calP 2 r0Default [])).comp
        (ContinuousLinearMap.compL ℂ YSpace YSpace YSpace (P0_Y 2 r0Default)))
  exact ((PDegY_isAnalyticBigO 2 r0Default m).clm_applyC L₁).congr (.of_forall fun _ ↦ rfl)

private theorem kKX_sub_jets_isAnalyticBigO (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    IsAnalyticBigO (fun q : ℝ × ℝ ↦ kKX S q - (kKXJet 2 q + kKXJet 3 q))
      (Finset.antidiagonal 4).toList := by
  let L₁ : (YSpace →L[ℂ] YSpace) →L[ℂ] (XSpace →L[ℂ] XSpace) :=
    (ContinuousLinearMap.compL ℂ XSpace YSpace XSpace inclYX).comp
      (((ContinuousLinearMap.compL ℂ XSpace YSpace YSpace).flip (calP 2 r0Default [])).comp
        (ContinuousLinearMap.compL ℂ YSpace YSpace YSpace (P0_Y 2 r0Default)))
  have hfull : IsAnalyticBigO (fun q ↦ kKX S q - (kKXJet 1 q + kKXJet 2 q + kKXJet 3 q))
      (Finset.antidiagonal 4).toList := by
    refine ((katoPY2_sub_sum_PDegY_isAnalyticBigO S hS).clm_applyC L₁).congr
      (.of_forall fun q ↦ ?_)
    dsimp only [L₁, kKX, kKXJet]
    have hR4 : Finset.range 4 = {0, 1, 2, 3} := by decide
    rw [hR4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), PDegY_zero, P0_Y_def, katoPY2_def]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, ← ContinuousLinearMap.comp_assoc]
    abel
  have hK1_bigO2 : IsAnalyticBigO (kKXJet 1) (Finset.antidiagonal 2).toList := by
    have hrem2 := (hfull.mono_deg fun mn hmn ↦
      (by decide : 2 ≤ 4).trans (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn)).ge)
    have h23 : IsAnalyticBigO (fun q ↦ kKXJet 2 q + kKXJet 3 q)
        (Finset.antidiagonal 2).toList :=
      (kKXJet_isAnalyticBigO 2).add ((kKXJet_isAnalyticBigO 3).mono_deg fun mn hmn ↦
        (by decide : 2 ≤ 3).trans (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn)).ge)
    exact (((kKX_isAnalyticBigO_two S).sub hrem2).sub h23).congr
      (.of_forall fun q ↦ by dsimp only; abel)
  have hK1_poly (q : ℝ × ℝ) :
      kKXJet 1 q = ∑ k ∈ Finset.range 2, ∑ ij ∈ Finset.antidiagonal k,
        (q.1 ^ ij.1 * q.2 ^ ij.2) •
          (if k = 1 then inclYX.comp (((P0_Y 2 r0Default).comp
            (PJetY 2 r0Default ij.1 ij.2)).comp (calP 2 r0Default [])) else 0) := by
    have hR2 : Finset.range 2 = {0, 1} := by decide
    rw [hR2, Finset.sum_pair (by decide)]
    have h0 : ∑ ij ∈ Finset.antidiagonal 0,
        (q.1 ^ ij.1 * q.2 ^ ij.2) •
          (if (0 : ℕ) = 1 then inclYX.comp (((P0_Y 2 r0Default).comp
            (PJetY 2 r0Default ij.1 ij.2)).comp (calP 2 r0Default [])) else 0) = 0 := by
      have hS0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
      rw [hS0, Finset.sum_singleton]; simp
    rw [h0, zero_add]
    dsimp only [kKXJet]
    rw [PDegY_eq_sum, clm_comp_sum, clm_sum_comp, clm_comp_sum]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    simp only [↓reduceIte, Complex.coe_smul, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.smul_comp]
  have hK1_zero_coeff := IsAnalyticBigO.poly_coeff_eq_zero 2
    (fun i n ↦ if i + n = 1 then inclYX.comp (((P0_Y 2 r0Default).comp
      (PJetY 2 r0Default i n)).comp (calP 2 r0Default [])) else 0)
    (fun mn hmn ↦ (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn)).ge)
    (hK1_bigO2.congr (.of_forall fun q ↦ by
      dsimp only
      rw [hK1_poly q]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal.1 hij]))
  have hK1_eq_zero (q : ℝ × ℝ) : kKXJet 1 q = 0 := by
    rw [hK1_poly q]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun ij hij ↦ ?_
    by_cases hk1 : k = 1
    · subst hk1
      have hij1 : ij.1 + ij.2 = 1 := Finset.mem_antidiagonal.1 hij
      have hz := hK1_zero_coeff ij.1 ij.2 (by omega)
      simp only [hij1, ↓reduceIte] at hz
      simp [hz]
    · simp [hk1]
  exact hfull.congr (.of_forall fun q ↦ by dsimp only; rw [hK1_eq_zero q, zero_add])

private theorem kSK_sub_jets_isAnalyticBigO (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    IsAnalyticBigO
      (fun q : ℝ × ℝ ↦ kSK S q - (1 - (1 / 2 : ℂ) • (kKXJet 2 q + kKXJet 3 q)))
      (Finset.antidiagonal 4).toList := by
  have hlin := invSqrtOneSub_sub_linear_isAnalyticBigO (kKX_isAnalyticBigO_two S).neg
  have hjet := (kKX_sub_jets_isAnalyticBigO S hS).complex_smul (-(1 / 2 : ℂ))
  refine (hlin.add hjet).congr (.of_forall fun q ↦ ?_)
  dsimp only [kSK]
  simp only [smul_neg, neg_smul, smul_sub]
  abel

/-! ### 4. Proof of Lemma 3.2 (`\label{expansionthm}`) -/

private def rawProj (M : YSpace →L[ℂ] XSpace) : XSpace →L[ℂ] XSpace :=
  (inclYX.comp (calP 2 r0Default [])).adjoint.comp (M.comp (calP 2 r0Default []))

private theorem rawProj_add (M₁ M₂ : YSpace →L[ℂ] XSpace) :
    rawProj (M₁ + M₂) = rawProj M₁ + rawProj M₂ := by
  simp [rawProj, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

private theorem rawProj_real_smul (c : ℝ) (M : YSpace →L[ℂ] XSpace) :
    rawProj ((c : ℂ) • M) = (c : ℂ) • rawProj M := by
  ext1 x
  simp [rawProj]

private theorem rawProj_real_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (F : ι → YSpace →L[ℂ] XSpace) :
    rawProj (∑ x ∈ s, (c x : ℂ) • F x) = ∑ x ∈ s, (c x : ℂ) • rawProj (F x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rawProj]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, rawProj_add, rawProj_real_smul, ih, Finset.sum_insert ha]

private def mJet (i n : ℕ) : YSpace →L[ℂ] XSpace :=
  match i + n with
  | 0 => 0
  | 1 => BJetOp 2 i n
  | 2 => BJetOp 2 i n + bivCompSum 1 (BJetOp 2) (PJetY 2 r0Default) i n
  | 3 => BJetOp 2 i n + bivCompSum 2 (BJetOp 2) (PJetY 2 r0Default) i n +
           bivCompSum 1 (BJetOp 2) (PJetY 2 r0Default) i n
  | 4 => BJetOp 2 i n + bivCompSum 3 (BJetOp 2) (PJetY 2 r0Default) i n +
           bivCompSum 2 (BJetOp 2) (PJetY 2 r0Default) i n +
           bivCompSum 1 (BJetOp 2) (PJetY 2 r0Default) i n
  | _ + 5 => 0

private theorem rawProj_eq_symP0_of_sa {M : YSpace →L[ℂ] XSpace}
    (hsa : (rawProj M).adjoint = rawProj M) :
    rawProj M = symP0 2 r0Default M := by
  rw [symP0_def]
  change rawProj M = (1 / 2 : ℂ) • (rawProj M + (rawProj M).adjoint)
  rw [hsa, ← two_smul ℂ (rawProj M), smul_smul]
  norm_num

private theorem rawProj_mul_kKXJet {M : YSpace →L[ℂ] XSpace}
    (hsa : (rawProj M).adjoint = rawProj M) (m : ℕ) (q : ℝ × ℝ) :
    -(1 / 2 : ℂ) • ((kKXJet m q).adjoint * rawProj M + rawProj M * kKXJet m q) =
      -symP0 2 r0Default (M.comp ((P0_Y 2 r0Default).comp (PDegY 2 r0Default m q.1 q.2))) := by
  have hmul : rawProj M * kKXJet m q =
      rawProj (M.comp ((P0_Y 2 r0Default).comp (PDegY 2 r0Default m q.1 q.2))) := by
    dsimp [rawProj, kKXJet]
    ext1 x
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    congr 2
    have hidem := congrArg
      (fun T : YSpace →L[ℂ] YSpace ↦ T (PDegY 2 r0Default m q.1 q.2 (calP 2 r0Default [] x)))
      P0_Y_mul_self
    simpa only [P0_Y_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using hidem
  have hadj : (kKXJet m q).adjoint * rawProj M = (rawProj M * kKXJet m q).adjoint := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.adjoint_comp, hsa]
  rw [hadj, hmul, symP0_def]
  change -(1 / 2 : ℂ) • ((rawProj _).adjoint + rawProj _) =
    -((1 / 2 : ℂ) • (rawProj _ + (rawProj _).adjoint))
  rw [add_comm ((rawProj _).adjoint), neg_smul]

private theorem kB2_algebraic_identity
    (G₀ T F₁ F₂ F₃ F₄ W Wa K₂ K₂a K₃ K₃a : XSpace →L[ℂ] XSpace) :
    (T - (F₁ + F₂ + F₃ + F₄)) +
      (Wa * T * W) +
      ((Wa - -((1 / 2 : ℂ) • (K₂a + K₃a))) * T) +
      (T * (W - -((1 / 2 : ℂ) • (K₂ + K₃)))) +
      (-((1 / 2 : ℂ) • (K₂a + K₃a)) * (T - (F₁ + F₂))) +
      ((T - (F₁ + F₂)) * -((1 / 2 : ℂ) • (K₂ + K₃))) +
      (-((1 / 2 : ℂ) • (K₃a * F₂ + F₂ * K₃))) =
    (G₀ + (1 + Wa) * T * (1 + W)) -
      (G₀ + F₁ + F₂ + F₃ + F₄ +
        (-((1 / 2 : ℂ) • (K₂a * F₁ + F₁ * K₂))) +
        (-((1 / 2 : ℂ) • (K₂a * F₂ + F₂ * K₂))) +
        (-((1 / 2 : ℂ) • (K₃a * F₁ + F₁ * K₃)))) := by
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, neg_mul, mul_neg,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_sub]
  abel

/-- **Lemma 3.2 (`\label{expansionthm}`, `\label{upto4exp}`, `PD7.tex` L1454–1479)**:
For any Stokes wave family `S` satisfying the fourth-order deep-water expansion `(apexp)`
(`HasStokesExpansion S`), the reduced Hamiltonian operator `𝔅(1/4 + δ, ε)` (`kB2 S`) admits the
fourth-order bivariate Taylor expansion `\mathfrak{B}_0 + \mathfrak{B}_1 + \mathfrak{B}_2 +
\mathfrak{B}_3 + \mathfrak{B}_4 + \mathcal{O}_5` (`kBDegOp 2 r0Default`). -/
theorem kB2_sub_sum_kBDegOp_isAnalyticBigO (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    IsAnalyticBigO
      (fun q : ℝ × ℝ ↦ kB2 S q - ∑ k ∈ Finset.range 5, kBDegOp 2 r0Default k q.1 q.2)
      (Finset.antidiagonal 5).toList := by
  let pi0 := calP 2 r0Default []
  let Q₀ : XSpace →L[ℂ] XSpace := inclYX.comp pi0
  let P₀ := P0_Y 2 r0Default
  let rawProjCLM : (YSpace →L[ℂ] XSpace) →L[ℂ] (XSpace →L[ℂ] XSpace) :=
    (ContinuousLinearMap.compL ℂ XSpace XSpace XSpace Q₀.adjoint).comp
      ((ContinuousLinearMap.compL ℂ XSpace YSpace XSpace).flip pi0)
  let Btilde : ℝ × ℝ → YSpace →L[ℂ] XSpace := fun q ↦ BC2 S q - B0 (1 / 4)
  let T_raw : ℝ × ℝ → XSpace →L[ℂ] XSpace := fun q ↦ rawProj ((Btilde q).comp (katoPY2 S q))
  let F_deg : ℕ → ℝ × ℝ → XSpace →L[ℂ] XSpace := fun k q ↦
    ∑ ij ∈ Finset.antidiagonal k, ((q.1 ^ ij.1 * q.2 ^ ij.2 : ℝ) : ℂ) • rawProj (mJet ij.1 ij.2)
  have hF1_eq (q : ℝ × ℝ) : F_deg 1 q = rawProj (BDegOp 2 1 q.1 q.2) := by
    dsimp only [F_deg]
    rw [← rawProj_real_sum, BDegOp_def]
    congr 1
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have h1 : ij.1 + ij.2 = 1 := Finset.mem_antidiagonal.1 hij
    rw [BJet_def]; congr 1
    dsimp only [mJet]; rw [h1]
  have hF2_eq (q : ℝ × ℝ) : F_deg 2 q =
      rawProj (BDegOp 2 2 q.1 q.2 + (BDegOp 2 1 q.1 q.2).comp (PDegY 2 r0Default 1 q.1 q.2)) := by
    dsimp only [F_deg]
    rw [← rawProj_real_sum]
    congr 1
    have hsum : ∀ ij ∈ Finset.antidiagonal 2, mJet ij.1 ij.2 =
        BJetOp 2 ij.1 ij.2 + bivCompSum 1 (BJetOp 2) (PJetY 2 r0Default) ij.1 ij.2 := by
      intro ij hij
      have h2 : ij.1 + ij.2 = 2 := Finset.mem_antidiagonal.1 hij
      dsimp only [mJet]; rw [h2]
    rw [Finset.sum_congr rfl fun ij hij ↦ by rw [hsum ij hij, smul_add], Finset.sum_add_distrib,
      sum_antidiagonal_bivCompSum 1 1 (BJetOp 2) (PJetY 2 r0Default) q.1 q.2,
      BDegOp_def, BDegOp_def, PDegY_eq_sum]
    simp only [BJet_def]
  have hF3_eq (q : ℝ × ℝ) : F_deg 3 q =
      rawProj (BDegOp 2 3 q.1 q.2 + (BDegOp 2 2 q.1 q.2).comp (PDegY 2 r0Default 1 q.1 q.2) +
        (BDegOp 2 1 q.1 q.2).comp (PDegY 2 r0Default 2 q.1 q.2)) := by
    dsimp only [F_deg]
    rw [← rawProj_real_sum]
    congr 1
    have hsum : ∀ ij ∈ Finset.antidiagonal 3, mJet ij.1 ij.2 =
        BJetOp 2 ij.1 ij.2 + bivCompSum 2 (BJetOp 2) (PJetY 2 r0Default) ij.1 ij.2 +
          bivCompSum 1 (BJetOp 2) (PJetY 2 r0Default) ij.1 ij.2 := by
      intro ij hij
      have h3 : ij.1 + ij.2 = 3 := Finset.mem_antidiagonal.1 hij
      dsimp only [mJet]; rw [h3]
    rw [Finset.sum_congr rfl fun ij hij ↦ by rw [hsum ij hij, smul_add, smul_add],
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_antidiagonal_bivCompSum 2 1 (BJetOp 2) (PJetY 2 r0Default) q.1 q.2,
      sum_antidiagonal_bivCompSum 1 2 (BJetOp 2) (PJetY 2 r0Default) q.1 q.2,
      BDegOp_def, BDegOp_def, BDegOp_def, PDegY_eq_sum, PDegY_eq_sum]
    simp only [BJet_def]
  have hF4_eq (q : ℝ × ℝ) : F_deg 4 q =
      rawProj (BDegOp 2 4 q.1 q.2 + (BDegOp 2 3 q.1 q.2).comp (PDegY 2 r0Default 1 q.1 q.2) +
        (BDegOp 2 2 q.1 q.2).comp (PDegY 2 r0Default 2 q.1 q.2) +
        (BDegOp 2 1 q.1 q.2).comp (PDegY 2 r0Default 3 q.1 q.2)) := by
    dsimp only [F_deg]
    rw [← rawProj_real_sum]
    congr 1
    have hsum : ∀ ij ∈ Finset.antidiagonal 4, mJet ij.1 ij.2 =
        BJetOp 2 ij.1 ij.2 + bivCompSum 3 (BJetOp 2) (PJetY 2 r0Default) ij.1 ij.2 +
          bivCompSum 2 (BJetOp 2) (PJetY 2 r0Default) ij.1 ij.2 +
          bivCompSum 1 (BJetOp 2) (PJetY 2 r0Default) ij.1 ij.2 := by
      intro ij hij
      have h4 : ij.1 + ij.2 = 4 := Finset.mem_antidiagonal.1 hij
      dsimp only [mJet]; rw [h4]
    rw [Finset.sum_congr rfl fun ij hij ↦ by rw [hsum ij hij, smul_add, smul_add, smul_add],
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_antidiagonal_bivCompSum 3 1 (BJetOp 2) (PJetY 2 r0Default) q.1 q.2,
      sum_antidiagonal_bivCompSum 2 2 (BJetOp 2) (PJetY 2 r0Default) q.1 q.2,
      sum_antidiagonal_bivCompSum 1 3 (BJetOp 2) (PJetY 2 r0Default) q.1 q.2,
      BDegOp_def, BDegOp_def, BDegOp_def, BDegOp_def, PDegY_eq_sum, PDegY_eq_sum, PDegY_eq_sum]
    simp only [BJet_def]
  have hcomp_deg (a b : ℕ) (hab : 5 ≤ a + b) :
      IsAnalyticBigO (fun q : ℝ × ℝ ↦ (BDegOp 2 a q.1 q.2).comp (PDegY 2 r0Default b q.1 q.2))
        (Finset.antidiagonal 5).toList := by
    refine (IsAnalyticBigO.clm_comp (BDegOp_isAnalyticBigO 2 a)
      (PDegY_isAnalyticBigO 2 r0Default b)).mono_deg fun mn hmn ↦ ?_
    simp only [prodMonomials_def, List.mem_map, List.mem_product, Prod.exists] at hmn
    rcases hmn with ⟨i₁, n₁, i₂, n₂, ⟨h1, h2⟩, rfl⟩
    have hd1 := (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 h1)).ge
    have hd2 := (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 h2)).ge
    omega
  have hTraw_exp : IsAnalyticBigO
      (fun q : ℝ × ℝ ↦ T_raw q - (F_deg 1 q + F_deg 2 q + F_deg 3 q + F_deg 4 q))
      (Finset.antidiagonal 5).toList := by
    let R_B : ℝ × ℝ → YSpace →L[ℂ] XSpace :=
      fun q ↦ Btilde q - (BDegOp 2 1 q.1 q.2 + BDegOp 2 2 q.1 q.2 + BDegOp 2 3 q.1 q.2 +
        BDegOp 2 4 q.1 q.2)
    let R_P : ℝ × ℝ → YSpace →L[ℂ] YSpace :=
      fun q ↦ katoPY2 S q - (P₀ + PDegY 2 r0Default 1 q.1 q.2 +
        PDegY 2 r0Default 2 q.1 q.2 + PDegY 2 r0Default 3 q.1 q.2)
    have hRB : IsAnalyticBigO R_B (Finset.antidiagonal 5).toList := by
      refine (BC2_sub_sum_BDegOp_isAnalyticBigO S hS).congr (.of_forall fun q ↦ ?_)
      dsimp only [R_B, Btilde]
      have hR5 : Finset.range 5 = {0, 1, 2, 3, 4} := by decide
      rw [hR5, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_pair (by decide), BDegOp_zero, muBar_two']
      abel
    have hRP : IsAnalyticBigO R_P (Finset.antidiagonal 4).toList := by
      refine (katoPY2_sub_sum_PDegY_isAnalyticBigO S hS).congr (.of_forall fun q ↦ ?_)
      dsimp only [R_P, P₀]
      have hR4 : Finset.range 4 = {0, 1, 2, 3} := by decide
      rw [hR4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_pair (by decide), PDegY_zero]
      abel
    have hB14 : IsAnalyticBigO
        (fun q : ℝ × ℝ ↦ BDegOp 2 1 q.1 q.2 + BDegOp 2 2 q.1 q.2 + BDegOp 2 3 q.1 q.2 +
          BDegOp 2 4 q.1 q.2) (Finset.antidiagonal 1).toList :=
      (((BDegOp_isAnalyticBigO 2 1).add
        ((BDegOp_isAnalyticBigO 2 2).mono_deg fun mn hmn ↦
          (by decide : 1 ≤ 2).trans (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn)).ge)).add
        ((BDegOp_isAnalyticBigO 2 3).mono_deg fun mn hmn ↦
          (by decide : 1 ≤ 3).trans (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn)).ge)).add
        ((BDegOp_isAnalyticBigO 2 4).mono_deg fun mn hmn ↦
          (by decide : 1 ≤ 4).trans (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn)).ge)
    have ht1 : IsAnalyticBigO (fun q ↦ (R_B q).comp (katoPY2 S q))
        (Finset.antidiagonal 5).toList :=
      IsAnalyticBigO.clm_comp_right hRB (analyticAt_katoPY2 S)
    have ht2 : IsAnalyticBigO
        (fun q ↦ (BDegOp 2 1 q.1 q.2 + BDegOp 2 2 q.1 q.2 + BDegOp 2 3 q.1 q.2 +
          BDegOp 2 4 q.1 q.2).comp (R_P q))
        (Finset.antidiagonal 5).toList := by
      refine (IsAnalyticBigO.clm_comp hB14 hRP).mono_deg fun mn hmn ↦ ?_
      simp only [prodMonomials_def, List.mem_map, List.mem_product, Prod.exists] at hmn
      rcases hmn with ⟨i₁, n₁, i₂, n₂, ⟨h1, h2⟩, rfl⟩
      have hd1 := (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 h1)).ge
      have hd2 := (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 h2)).ge
      omega
    have hhigh := (((((hcomp_deg 2 3 (by decide)).add (hcomp_deg 3 2 (by decide))).add
      (hcomp_deg 3 3 (by decide))).add (hcomp_deg 4 1 (by decide))).add
      (hcomp_deg 4 2 (by decide))).add (hcomp_deg 4 3 (by decide))
    refine (((ht1.add ht2).add hhigh).clm_applyC rawProjCLM).congr (.of_forall fun q ↦ ?_)
    have hB_id : Btilde q = (BDegOp 2 1 q.1 q.2 + BDegOp 2 2 q.1 q.2 + BDegOp 2 3 q.1 q.2 +
        BDegOp 2 4 q.1 q.2) + R_B q := by dsimp only [R_B]; abel
    have hP_id : katoPY2 S q = (P₀ + PDegY 2 r0Default 1 q.1 q.2 +
        PDegY 2 r0Default 2 q.1 q.2 + PDegY 2 r0Default 3 q.1 q.2) + R_P q := by
      dsimp only [R_P]; abel
    have hop_id : (Btilde q).comp (katoPY2 S q) =
        (R_B q).comp (katoPY2 S q) +
        (BDegOp 2 1 q.1 q.2 + BDegOp 2 2 q.1 q.2 + BDegOp 2 3 q.1 q.2 +
          BDegOp 2 4 q.1 q.2).comp (R_P q) +
        (BDegOp 2 1 q.1 q.2 + BDegOp 2 2 q.1 q.2 + BDegOp 2 3 q.1 q.2 +
          BDegOp 2 4 q.1 q.2).comp
          (P₀ + PDegY 2 r0Default 1 q.1 q.2 + PDegY 2 r0Default 2 q.1 q.2 +
            PDegY 2 r0Default 3 q.1 q.2) := by
      conv_lhs => rw [hB_id]
      rw [ContinuousLinearMap.add_comp]
      conv_lhs => enter [1, 2]; rw [hP_id]
      rw [ContinuousLinearMap.comp_add]
      abel
    have hraw_P0 (M : YSpace →L[ℂ] XSpace) : rawProj (M.comp P₀) = rawProj M := by
      dsimp only [rawProj, P₀]
      rw [ContinuousLinearMap.comp_assoc, P0_Y_comp_calP_nil]
    have hrawProjCLM_eq (M : YSpace →L[ℂ] XSpace) : rawProjCLM M = rawProj M := rfl
    dsimp only [T_raw]
    rw [hrawProjCLM_eq, hop_id, hF1_eq q, hF2_eq q, hF3_eq q, hF4_eq q]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, rawProj_add, hraw_P0]
    abel
  have hM_sa (i n : ℕ) (hin : i + n < 5) :
      (rawProj (mJet i n)).adjoint = rawProj (mJet i n) := by
    let symDiff : (XSpace →L[ℂ] XSpace) →L[ℝ] (XSpace →L[ℂ] XSpace) :=
      ContinuousLinearMap.id ℝ _ - adjointR
    have hdiff_bigO := hTraw_exp.clm_apply symDiff
    have hpoly : IsAnalyticBigO
        (fun q : ℝ × ℝ ↦ ∑ k ∈ Finset.range 5, ∑ ij ∈ Finset.antidiagonal k,
          (q.1 ^ ij.1 * q.2 ^ ij.2) •
            ((rawProj (mJet ij.1 ij.2)).adjoint - rawProj (mJet ij.1 ij.2)))
        (Finset.antidiagonal 5).toList := by
      refine hdiff_bigO.congr ?_
      filter_upwards [kB2_reduction_eventually S] with q hred
      have hsa : (T_raw q).adjoint = T_raw q := hred.1
      dsimp only [symDiff]
      simp only [sub_apply, ContinuousLinearMap.id_apply, adjointR_apply,
        map_sub, map_add]
      rw [hsa]
      have hR5 : Finset.range 5 = {0, 1, 2, 3, 4} := by decide
      rw [hR5, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      have h0 : ∑ ij ∈ Finset.antidiagonal 0,
          (q.1 ^ ij.1 * q.2 ^ ij.2) •
            ((rawProj (mJet ij.1 ij.2)).adjoint - rawProj (mJet ij.1 ij.2)) = 0 := by
        have hS0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
        rw [hS0, Finset.sum_singleton]; simp [mJet, rawProj]
      rw [h0, zero_add]
      have hFk (k : ℕ) : (F_deg k q).adjoint - F_deg k q =
          ∑ ij ∈ Finset.antidiagonal k, (q.1 ^ ij.1 * q.2 ^ ij.2) •
            ((rawProj (mJet ij.1 ij.2)).adjoint - rawProj (mJet ij.1 ij.2)) := by
        dsimp only [F_deg]
        rw [map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        rw [ContinuousLinearMap.adjoint.map_smulₛₗ, Complex.conj_ofReal, ← smul_sub,
          Complex.coe_smul]
      rw [← hFk 1, ← hFk 2, ← hFk 3, ← hFk 4]
      abel
    have hz := IsAnalyticBigO.poly_coeff_eq_zero 5
      (fun a b ↦ (rawProj (mJet a b)).adjoint - rawProj (mJet a b))
      (fun mn hmn ↦ (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn)).ge)
      hpoly i n hin
    exact sub_eq_zero.1 hz
  have hF_sa (k : ℕ) (hk : k ∈ ({1, 2, 3, 4} : Finset ℕ)) (q : ℝ × ℝ) :
      (F_deg k q).adjoint = F_deg k q := by
    have hk5 : k < 5 := by fin_cases hk <;> decide
    dsimp only [F_deg]
    rw [map_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij_k : ij.1 + ij.2 = k := Finset.mem_antidiagonal.1 hij
    rw [ContinuousLinearMap.adjoint.map_smulₛₗ, Complex.conj_ofReal, hM_sa ij.1 ij.2 (by omega)]
  have hF_bigO (k : ℕ) : IsAnalyticBigO (F_deg k) (Finset.antidiagonal k).toList := by
    dsimp only [F_deg]
    refine IsAnalyticBigO.sum (Finset.antidiagonal k) fun ij hij ↦ ?_
    refine ((IsAnalyticBigO.monomial_smul ij.1 ij.2 (rawProj (mJet ij.1 ij.2))).congr
      (.of_forall fun q ↦ by dsimp only; rw [Complex.coe_smul])).mono_deg fun mn hmn ↦ ?_
    rw [List.mem_singleton.1 hmn]
    exact (Finset.mem_antidiagonal.1 hij).ge
  have hTraw_bigO1 : IsAnalyticBigO T_raw (Finset.antidiagonal 1).toList :=
    (((BC2_sub_B0_isAnalyticBigO S).clm_comp_right
      (analyticAt_katoPY2 S)).clm_applyC rawProjCLM).congr (.of_forall fun _ ↦ rfl)
  have hTraw_sub12 : IsAnalyticBigO (fun q ↦ T_raw q - (F_deg 1 q + F_deg 2 q))
      (Finset.antidiagonal 3).toList := by
    have hm := hTraw_exp.mono_deg fun mn hmn ↦
      (by decide : 3 ≤ 5).trans (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn)).ge
    have h34 := (hF_bigO 3).add ((hF_bigO 4).mono_deg fun mn hmn ↦
      (by decide : 3 ≤ 4).trans (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn)).ge)
    exact (hm.add h34).congr (.of_forall fun q ↦ by dsimp only; abel)
  let W_K : ℝ × ℝ → XSpace →L[ℂ] XSpace := fun q ↦ kSK S q - 1
  let W_jet : ℝ × ℝ → XSpace →L[ℂ] XSpace :=
    fun q ↦ -(1 / 2 : ℂ) • (kKXJet 2 q + kKXJet 3 q)
  have hWK_bigO2 : IsAnalyticBigO W_K (Finset.antidiagonal 2).toList := by
    have h1 := (invSqrtOneSub_sub_linear_isAnalyticBigO (kKX_isAnalyticBigO_two S).neg).mono_deg
      fun mn hmn ↦
        (by decide : 2 ≤ 4).trans (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn)).ge
    have h2 := (kKX_isAnalyticBigO_two S).neg.complex_smul (1 / 2 : ℂ)
    exact (h1.add h2).congr (.of_forall fun q ↦ by dsimp [W_K, kSK]; abel)
  have hWK_sub : IsAnalyticBigO (fun q ↦ W_K q - W_jet q) (Finset.antidiagonal 4).toList :=
    (kSK_sub_jets_isAnalyticBigO S hS).congr (.of_forall fun q ↦ by
      dsimp [W_K, W_jet]; rw [neg_smul]; abel)
  have hWjet_bigO2 : IsAnalyticBigO W_jet (Finset.antidiagonal 2).toList :=
    ((kKXJet_isAnalyticBigO 2).add ((kKXJet_isAnalyticBigO 3).mono_deg fun mn hmn ↦
      (by decide : 2 ≤ 3).trans
        (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn)).ge)).complex_smul (-(1 / 2 : ℂ))
  have hmul5 {A B : ℝ × ℝ → XSpace →L[ℂ] XSpace} {d₁ d₂ : ℕ} (hd : 5 ≤ d₁ + d₂)
      (hA : IsAnalyticBigO A (Finset.antidiagonal d₁).toList)
      (hB : IsAnalyticBigO B (Finset.antidiagonal d₂).toList) :
      IsAnalyticBigO (fun q ↦ A q * B q) (Finset.antidiagonal 5).toList := by
    refine (IsAnalyticBigO.clm_comp hA hB).mono_deg fun mn hmn ↦ ?_
    simp only [prodMonomials_def, List.mem_map, List.mem_product, Prod.exists] at hmn
    rcases hmn with ⟨i₁, n₁, i₂, n₂, ⟨h1, h2⟩, rfl⟩
    have hd1 := (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 h1)).ge
    have hd2 := (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 h2)).ge
    omega
  have hr_quad : IsAnalyticBigO (fun q ↦ (W_K q).adjoint * T_raw q * W_K q)
      (Finset.antidiagonal 5).toList := by
    have h1 : IsAnalyticBigO (fun q ↦ (W_K q).adjoint * T_raw q)
        (Finset.antidiagonal 3).toList := by
      refine (IsAnalyticBigO.clm_comp (hWK_bigO2.clm_apply adjointR) hTraw_bigO1).mono_deg
        fun mn hmn ↦ ?_
      simp only [prodMonomials_def, List.mem_map, List.mem_product, Prod.exists] at hmn
      rcases hmn with ⟨i₁, n₁, i₂, n₂, ⟨h1, h2⟩, rfl⟩
      have hd1 := (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 h1)).ge
      have hd2 := (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 h2)).ge
      omega
    exact hmul5 (by decide) h1 hWK_bigO2
  have hr_WL := hmul5 (by decide) (hWK_sub.clm_apply adjointR) hTraw_bigO1
  have hr_WR := hmul5 (by decide) hTraw_bigO1 hWK_sub
  have hr_TL := hmul5 (by decide) (hWjet_bigO2.clm_apply adjointR) hTraw_sub12
  have hr_TR := hmul5 (by decide) hTraw_sub12 hWjet_bigO2
  have hr_K3F2 : IsAnalyticBigO
      (fun q ↦ -(1 / 2 : ℂ) • ((kKXJet 3 q).adjoint * F_deg 2 q + F_deg 2 q * kKXJet 3 q))
      (Finset.antidiagonal 5).toList :=
    ((hmul5 (by decide) ((kKXJet_isAnalyticBigO 3).clm_apply adjointR) (hF_bigO 2)).add
      (hmul5 (by decide) (hF_bigO 2) (kKXJet_isAnalyticBigO 3))).complex_smul (-(1 / 2 : ℂ))
  have htot := ((((((hTraw_exp.add hr_quad).add hr_WL).add hr_WR).add hr_TL).add hr_TR).add
    hr_K3F2)
  refine htot.congr ?_
  filter_upwards [kB2_reduction_eventually S] with q hred
  have hkB2 : kB2 S q = symP0 2 r0Default (B0 (1 / 4)) +
      (kSK S q).adjoint * T_raw q * kSK S q := hred.2
  have hSK_id : kSK S q = 1 + W_K q := by dsimp [W_K]; abel
  have hadj_one : (1 : XSpace →L[ℂ] XSpace).adjoint = 1 := ContinuousLinearMap.adjoint_id
  have h1F1 : (F_deg 1 q).adjoint = F_deg 1 q := hF_sa 1 (by decide) q
  have h2F2 : (F_deg 2 q).adjoint = F_deg 2 q := hF_sa 2 (by decide) q
  have h3F3 : (F_deg 3 q).adjoint = F_deg 3 q := hF_sa 3 (by decide) q
  have h4F4 : (F_deg 4 q).adjoint = F_deg 4 q := hF_sa 4 (by decide) q
  rw [hF1_eq q] at h1F1
  rw [hF2_eq q] at h2F2
  rw [hF3_eq q] at h3F3
  rw [hF4_eq q] at h4F4
  have hc_21 := rawProj_mul_kKXJet h1F1 2 q
  have hc_31 := rawProj_mul_kKXJet h1F1 3 q
  have hc_22 := rawProj_mul_kKXJet h2F2 2 q
  have hsum_deg : ∑ k ∈ Finset.range 5, kBDegOp 2 r0Default k q.1 q.2 =
      symP0 2 r0Default (B0 (1 / 4)) + F_deg 1 q + F_deg 2 q + F_deg 3 q + F_deg 4 q +
        (-(1 / 2 : ℂ) • ((kKXJet 2 q).adjoint * F_deg 1 q + F_deg 1 q * kKXJet 2 q)) +
        (-(1 / 2 : ℂ) • ((kKXJet 2 q).adjoint * F_deg 2 q + F_deg 2 q * kKXJet 2 q)) +
        (-(1 / 2 : ℂ) • ((kKXJet 3 q).adjoint * F_deg 1 q + F_deg 1 q * kKXJet 3 q)) := by
    have hR5 : Finset.range 5 = {0, 1, 2, 3, 4} := by decide
    rw [hR5, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rw [kBDegOp_zero, BDegOp_zero, muBar_two', kBDegOp_one, kBDegOp_two, kBDegOp_three,
      kBDegOp_four]
    rw [hF1_eq q, hF2_eq q, hF3_eq q, hF4_eq q, hc_21, hc_31, hc_22,
      rawProj_eq_symP0_of_sa h1F1, rawProj_eq_symP0_of_sa h2F2,
      rawProj_eq_symP0_of_sa h3F3, rawProj_eq_symP0_of_sa h4F4]
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_sub, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
      ← ContinuousLinearMap.comp_assoc, symP0_add, symP0_sub]
    abel
  have hstar_half : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  dsimp only [adjointR_apply]
  conv_rhs => rw [hkB2, hSK_id, hsum_deg]
  dsimp only [W_jet]
  simp only [map_add, map_sub, map_neg, hadj_one, ContinuousLinearMap.adjoint.map_smulₛₗ,
    hstar_half, neg_smul]
  exact kB2_algebraic_identity _ _ _ _ _ _ _ _ _ _ _ _

end Papers.arxiv_2401_14689

end
