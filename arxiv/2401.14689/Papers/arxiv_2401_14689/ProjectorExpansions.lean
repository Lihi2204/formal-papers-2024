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
public import Papers.arxiv_2401_14689.KatoProjection
public import Papers.arxiv_2401_14689.OperatorExpansions
public import Papers.arxiv_2401_14689.ProjectorJets

import Mathlib.Analysis.Analytic.Constructions
import Papers.arxiv_2401_14689.BivariateTaylor
import Papers.arxiv_2401_14689.EntanglementCoeffs
import Papers.arxiv_2401_14689.OperatorJets
import TauCeti.Analysis.Analytic.Binomial

/-!
# Bivariate Analyticity and Taylor Expansions of the Kato Projector `P(1/4 + δ, ε)`

Section 5 projector expansion (`Psani`, `PD7.tex` L1424–1441) for Berti–Maspero–Ventura
(`arXiv:2401.14689`): bivariate real-analytic Kato spectral projectors `katoPXY2` and `katoPY2`
around `(μ̄₂, 0) = (1/4, 0)` at radius `r0Default = 1/8`, local agreement with `katoPXY` and
`katoP`, analyticity and big-O bounds for `PJetXY` / `PDegXY` / `PJetY` / `PDegY`, and the
degree-3 Taylor jet expansions of `katoPXY2 S` and `katoPY2 S` with degree-4 `IsAnalyticBigO`
remainders, proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter Metric Set TauCeti Topology
open scoped Topology

/-! ### 1. Bivariate Kato projectors `katoPXY2` and `katoPY2` around `(1/4, 0)` -/

private theorem muBar_two' : muBar 2 = 1 / 4 := by simp [muBar_def]

private theorem hsph_r0Default :
    ∀ z ∈ sphere (I * (omegaStar 2 : ℂ)) |r0Default|, ∀ j : ℤ, ∀ σ : Sign,
      z ≠ I * (omegaVal j σ (1 / 4) : ℂ) := by
  intro z hz j σ
  rw [← muBar_two']
  have hpos : 0 < r0Default := by rw [r0Default_def]; norm_num
  rw [abs_of_pos hpos] at hz
  exact isSpectralGap_sphere (p := 2) (by decide) isSpectralGapRadius_r0Default hz j σ

/-- Bivariate real-analytic Kato projector `P(1/4 + δ, ε) : X →L[ℂ] Y` around `(δ, ε) = (0, 0)`
at radius `r0Default = 1/8`. -/
def katoPXY2 (S : StokesWaveFamily) (q : ℝ × ℝ) : XSpace →L[ℂ] YSpace :=
  katoP_XY_op (LC2 S q) (1 / 4) (I * (omegaStar 2 : ℂ)) r0Default

theorem katoPXY2_def (S : StokesWaveFamily) (q : ℝ × ℝ) :
    katoPXY2 S q = katoP_XY_op (LC2 S q) (1 / 4) (I * (omegaStar 2 : ℂ)) r0Default := by rfl

/-- Bivariate real-analytic Kato projector `P(1/4 + δ, ε)|_Y : Y →L[ℂ] Y` around `(0, 0)`
at radius `r0Default = 1/8`. -/
def katoPY2 (S : StokesWaveFamily) (q : ℝ × ℝ) : YSpace →L[ℂ] YSpace :=
  (katoPXY2 S q).comp inclYX

theorem katoPY2_def (S : StokesWaveFamily) (q : ℝ × ℝ) :
    katoPY2 S q = (katoPXY2 S q).comp inclYX := by rfl

theorem katoPXY2_zero (S : StokesWaveFamily) :
    katoPXY2 S 0 = calP 2 r0Default [] := by
  rw [katoPXY2_def, LC2_zero, katoP_XY_op_def, calP_def, calPAt_def, muBar_two']
  congr 1
  rw [TauCeti.Contour.Cycle.integral_circleCycle]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [resChain_nil, perturbedResXY_op_self]

theorem katoPY2_zero (S : StokesWaveFamily) :
    katoPY2 S 0 = P0_Y 2 r0Default := by
  rw [katoPY2_def, katoPXY2_zero, P0_Y_def]

theorem analyticAt_katoPXY2 (S : StokesWaveFamily) : AnalyticAt ℝ (katoPXY2 S) 0 := by
  have hcomp := (analyticAt_katoP_XY_op hsph_r0Default).restrictScalars.comp_of_eq
    (analyticAt_LC2 S) (LC2_zero S)
  exact hcomp.congr (.of_forall fun q ↦ rfl)

theorem analyticAt_katoPY2 (S : StokesWaveFamily) : AnalyticAt ℝ (katoPY2 S) 0 :=
  (((ContinuousLinearMap.compL ℂ YSpace XSpace YSpace).flip inclYX).restrictScalars
    ℝ).analyticAt _ |>.comp (analyticAt_katoPXY2 S)

theorem katoPXY2_eventuallyEq_katoPXY (S : StokesWaveFamily) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, katoPXY2 S q = katoPXY S 2 r0Default (1 / 4 + q.1) q.2 :=
  (LC2_eventuallyEq_LOp S).mono fun q hq ↦ by
    simp [katoPXY2_def, katoPXY_def, hq, muBar_two']

theorem katoPY2_eventuallyEq_katoP (S : StokesWaveFamily) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, katoPY2 S q = katoP S 2 r0Default (1 / 4 + q.1) q.2 :=
  (katoPXY2_eventuallyEq_katoPXY S).mono fun q hq ↦ by
    simp [katoPY2_def, hq, katoPXY_comp_inclYX]

/-! ### 2. Analyticity and big-O bounds for `PJetXY`, `PDegXY`, `PJetY`, and `PDegY` -/

theorem PJetXY_isAnalyticBigO (p : ℕ) (r : ℝ) (i n : ℕ) :
    IsAnalyticBigO (fun q : ℝ × ℝ ↦ ((q.1 ^ i * q.2 ^ n : ℝ) : ℂ) • PJetXY p r i n)
      [(i, n)] := by
  refine (IsAnalyticBigO.monomial_smul i n (PJetXY p r i n)).congr (.of_forall fun q ↦ ?_)
  dsimp only
  rw [Complex.coe_smul]

theorem analyticAt_PJetXY (p : ℕ) (r : ℝ) (i n : ℕ) :
    AnalyticAt ℝ (fun q : ℝ × ℝ ↦ ((q.1 ^ i * q.2 ^ n : ℝ) : ℂ) • PJetXY p r i n) 0 :=
  (PJetXY_isAnalyticBigO p r i n).analyticAt

theorem PDegXY_isAnalyticBigO (p : ℕ) (r : ℝ) (k : ℕ) :
    IsAnalyticBigO (fun q : ℝ × ℝ ↦ PDegXY p r k q.1 q.2) (Finset.antidiagonal k).toList := by
  have hsum : (fun q : ℝ × ℝ ↦ PDegXY p r k q.1 q.2) =
      fun q ↦ ∑ ij ∈ Finset.antidiagonal k,
        ((q.1 ^ ij.1 * q.2 ^ ij.2 : ℝ) : ℂ) • PJetXY p r ij.1 ij.2 := by
    funext q; exact PDegXY_def p r k q.1 q.2
  rw [hsum]
  refine IsAnalyticBigO.sum (Finset.antidiagonal k) fun ij hij ↦ ?_
  refine (PJetXY_isAnalyticBigO p r ij.1 ij.2).mono_deg fun mn hmn ↦ ?_
  rw [List.mem_singleton.1 hmn]
  exact (Finset.mem_antidiagonal.1 hij).ge

theorem analyticAt_PDegXY (p : ℕ) (r : ℝ) (k : ℕ) :
    AnalyticAt ℝ (fun q : ℝ × ℝ ↦ PDegXY p r k q.1 q.2) 0 :=
  (PDegXY_isAnalyticBigO p r k).analyticAt

theorem PJetY_isAnalyticBigO (p : ℕ) (r : ℝ) (i n : ℕ) :
    IsAnalyticBigO (fun q : ℝ × ℝ ↦ ((q.1 ^ i * q.2 ^ n : ℝ) : ℂ) • PJetY p r i n)
      [(i, n)] := by
  let hclm : (XSpace →L[ℂ] YSpace) →L[ℂ] YSpace →L[ℂ] YSpace :=
    (ContinuousLinearMap.compL ℂ YSpace XSpace YSpace).flip inclYX
  refine ((PJetXY_isAnalyticBigO p r i n).clm_applyC hclm).congr (.of_forall fun q ↦ ?_)
  dsimp only [hclm]
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.smul_comp, PJetY_def]

theorem analyticAt_PJetY (p : ℕ) (r : ℝ) (i n : ℕ) :
    AnalyticAt ℝ (fun q : ℝ × ℝ ↦ ((q.1 ^ i * q.2 ^ n : ℝ) : ℂ) • PJetY p r i n) 0 :=
  (PJetY_isAnalyticBigO p r i n).analyticAt

theorem PDegY_isAnalyticBigO (p : ℕ) (r : ℝ) (k : ℕ) :
    IsAnalyticBigO (fun q : ℝ × ℝ ↦ PDegY p r k q.1 q.2) (Finset.antidiagonal k).toList := by
  let hclm : (XSpace →L[ℂ] YSpace) →L[ℂ] YSpace →L[ℂ] YSpace :=
    (ContinuousLinearMap.compL ℂ YSpace XSpace YSpace).flip inclYX
  refine ((PDegXY_isAnalyticBigO p r k).clm_applyC hclm).congr (.of_forall fun q ↦ ?_)
  dsimp only [hclm]
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, PDegY_def]

theorem analyticAt_PDegY (p : ℕ) (r : ℝ) (k : ℕ) :
    AnalyticAt ℝ (fun q : ℝ × ℝ ↦ PDegY p r k q.1 q.2) 0 :=
  (PDegY_isAnalyticBigO p r k).analyticAt

/-! ### 3. Low-degree bounds and degree-3 Taylor expansion (`Psani`) -/

private theorem isAnalyticBigO_sub_at_zero' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : AnalyticAt ℝ f 0) :
    IsAnalyticBigO (fun q : ℝ × ℝ ↦ f q - f 0) (Finset.antidiagonal 1).toList := by
  obtain ⟨c, hc⟩ := IsAnalyticBigO.exists_taylor_poly hf 1
  have hsum (q : ℝ × ℝ) :
      (∑ k ∈ Finset.range 1, ∑ ij ∈ Finset.antidiagonal k,
        (q.1 ^ ij.1 * q.2 ^ ij.2) • c ij.1 ij.2) = c 0 0 := by
    have hS : Finset.antidiagonal 0 = {(0, 0)} := by decide
    simp [Finset.range_one, hS]
  have hc' : IsAnalyticBigO (fun q : ℝ × ℝ ↦ f q - c 0 0) (Finset.antidiagonal 1).toList :=
    hc.congr (.of_forall fun q ↦ by dsimp only; rw [hsum])
  have hc0 : f 0 - c 0 0 = 0 := by
    rcases (IsAnalyticBigO_def _ _).1 hc' with ⟨_, C, _, hbd⟩
    have h0 := hbd.self_of_nhds
    have hM : ((Finset.antidiagonal 1).toList.map
        fun mn ↦ |(0 : ℝ)| ^ mn.1 * |(0 : ℝ)| ^ mn.2).sum = 0 := by
      have hS : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
      simp [Finset.toList, hS]
    simp only [Prod.fst_zero, Prod.snd_zero] at h0
    rw [hM, mul_zero, norm_le_zero_iff] at h0
    exact h0
  have hce : c 0 0 = f 0 := (sub_eq_zero.1 hc0).symm
  simpa only [hce] using hc'

theorem katoPXY2_sub_P0_isAnalyticBigO (S : StokesWaveFamily) :
    IsAnalyticBigO (fun q : ℝ × ℝ ↦ katoPXY2 S q - calP 2 r0Default [])
      (Finset.antidiagonal 1).toList := by
  simpa only [katoPXY2_zero] using isAnalyticBigO_sub_at_zero' (analyticAt_katoPXY2 S)

theorem katoPY2_sub_P0_isAnalyticBigO (S : StokesWaveFamily) :
    IsAnalyticBigO (fun q : ℝ × ℝ ↦ katoPY2 S q - P0_Y 2 r0Default)
      (Finset.antidiagonal 1).toList := by
  simpa only [katoPY2_zero] using isAnalyticBigO_sub_at_zero' (analyticAt_katoPY2 S)

private theorem deg_ge_of_mem_antidiag {d : ℕ} {mn : ℕ × ℕ}
    (hmn : mn ∈ (Finset.antidiagonal d).toList) : d ≤ mn.1 + mn.2 :=
  (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn)).ge

private theorem ring_pow_four {R : Type*} [Ring R] (a : R) : a * a * a * a = a ^ 4 := by
  simp [pow_succ, mul_assoc]

private theorem ring_rem_sq {R : Type*} [Ring R] (a a₁ a₂ : R) :
    a₁ * (a - (a₁ + a₂)) + a₂ * (a - a₁) + (a - (a₁ + a₂)) * a =
      a * a - (a₁ * a₁ + a₁ * a₂ + a₂ * a₁) := by
  simp only [mul_sub, sub_mul, sub_add_eq_sub_sub]
  abel

private theorem ring_rem_cb {R : Type*} [Ring R] (a a₁ : R) :
    (a - a₁) * (a * a) + a₁ * (a - a₁) * a + a₁ * a₁ * (a - a₁) =
      a * a * a - a₁ * a₁ * a₁ := by
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

private theorem ring_geom_four {R : Type*} [Ring R] (a : R) :
    (1 - a) * (1 + a + a * a + a * a * a) = 1 - a ^ 4 := by
  simp only [sub_mul, mul_add, one_mul, mul_one, pow_succ, pow_zero, mul_assoc]
  abel

private theorem generic_mul_bigO {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    (mul : R → R → R) (hmul_add : ∀ x y z, mul x (y + z) = mul x y + mul x z)
    (hadd_mul : ∀ x y z, mul (x + y) z = mul x z + mul y z)
    (hsmul_mul : ∀ (r : ℝ) x y, mul (r • x) y = r • mul x y)
    (hmul_smul : ∀ (r : ℝ) x y, mul x (r • y) = r • mul x y)
    (hnorm : ∀ x y, ‖mul x y‖ ≤ ‖x‖ * ‖y‖)
    {F G : ℝ × ℝ → R} {M₁ M₂ : List (ℕ × ℕ)}
    (hF : IsAnalyticBigO F M₁) (hG : IsAnalyticBigO G M₂) :
    IsAnalyticBigO (fun q ↦ mul (F q) (G q)) (prodMonomials M₁ M₂) := by
  let B : R →L[ℝ] R →L[ℝ] R :=
    LinearMap.mkContinuous₂
      { toFun := fun x ↦
          { toFun := fun y ↦ mul x y
            map_add' := hmul_add x
            map_smul' := fun r y ↦ hmul_smul r x y }
        map_add' := fun x₁ x₂ ↦ by ext y; exact hadd_mul x₁ x₂ y
        map_smul' := fun r x ↦ by ext y; exact hsmul_mul r x y }
      1 fun x y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
        exact hnorm x y
  exact (IsAnalyticBigO.bilinear B hF hG).congr (.of_forall fun q ↦ rfl)

private theorem generic_mul_left_bigO {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    (mul : R → R → R) (hmul_add : ∀ x y z, mul x (y + z) = mul x y + mul x z)
    (hadd_mul : ∀ x y z, mul (x + y) z = mul x z + mul y z)
    (hsmul_mul : ∀ (r : ℝ) x y, mul (r • x) y = r • mul x y)
    (hmul_smul : ∀ (r : ℝ) x y, mul x (r • y) = r • mul x y)
    (hnorm : ∀ x y, ‖mul x y‖ ≤ ‖x‖ * ‖y‖)
    {F G : ℝ × ℝ → R} {M : List (ℕ × ℕ)}
    (hF : AnalyticAt ℝ F 0) (hG : IsAnalyticBigO G M) :
    IsAnalyticBigO (fun q ↦ mul (F q) (G q)) M := by
  let B : R →L[ℝ] R →L[ℝ] R :=
    LinearMap.mkContinuous₂
      { toFun := fun x ↦
          { toFun := fun y ↦ mul x y
            map_add' := hmul_add x
            map_smul' := fun r y ↦ hmul_smul r x y }
        map_add' := fun x₁ x₂ ↦ by ext y; exact hadd_mul x₁ x₂ y
        map_smul' := fun r x ↦ by ext y; exact hsmul_mul r x y }
      1 fun x y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
        exact hnorm x y
  exact (IsAnalyticBigO.bilinear_left B hF hG).congr (.of_forall fun q ↦ rfl)

private theorem sphere_mul_bigO (c : ℂ) (r₀ : ℝ)
    {F G : ℝ × ℝ → C(sphere c |r₀|, XSpace →L[ℂ] XSpace)} {M₁ M₂ : List (ℕ × ℕ)}
    (hF : IsAnalyticBigO F M₁) (hG : IsAnalyticBigO G M₂) :
    IsAnalyticBigO (fun q ↦ F q * G q) (prodMonomials M₁ M₂) :=
  generic_mul_bigO (fun (x y : C(sphere c |r₀|, XSpace →L[ℂ] XSpace)) ↦ x * y)
    (fun x y z ↦ by ext1 p; exact mul_add (x p) (y p) (z p))
    (fun x y z ↦ by ext1 p; exact add_mul (x p) (y p) (z p))
    (fun r x y ↦ by ext1 p; exact smul_mul_assoc r (x p) (y p))
    (fun r x y ↦ by ext1 p; exact mul_smul_comm r (x p) (y p))
    (fun x y ↦ (ContinuousMap.norm_le _ (by positivity)).2 fun p ↦
      (ContinuousLinearMap.opNorm_comp_le (x p) (y p)).trans
        (mul_le_mul (x.norm_coe_le_norm p) (y.norm_coe_le_norm p)
          (norm_nonneg _) (norm_nonneg _)))
    hF hG

private theorem sphere_mul_left_bigO (c : ℂ) (r₀ : ℝ)
    {F G : ℝ × ℝ → C(sphere c |r₀|, XSpace →L[ℂ] XSpace)} {M : List (ℕ × ℕ)}
    (hF : AnalyticAt ℝ F 0) (hG : IsAnalyticBigO G M) :
    IsAnalyticBigO (fun q ↦ F q * G q) M :=
  generic_mul_left_bigO (fun (x y : C(sphere c |r₀|, XSpace →L[ℂ] XSpace)) ↦ x * y)
    (fun x y z ↦ by ext1 p; exact mul_add (x p) (y p) (z p))
    (fun x y z ↦ by ext1 p; exact add_mul (x p) (y p) (z p))
    (fun r x y ↦ by ext1 p; exact smul_mul_assoc r (x p) (y p))
    (fun r x y ↦ by ext1 p; exact mul_smul_comm r (x p) (y p))
    (fun x y ↦ (ContinuousMap.norm_le _ (by positivity)).2 fun p ↦
      (ContinuousLinearMap.opNorm_comp_le (x p) (y p)).trans
        (mul_le_mul (x.norm_coe_le_norm p) (y.norm_coe_le_norm p)
          (norm_nonneg _) (norm_nonneg _)))
    hF hG

private theorem sphere_mul_one (c : ℂ) (r₀ : ℝ)
    (F : C(sphere c |r₀|, XSpace →L[ℂ] XSpace)) : F * 1 = F := by
  ext1 z
  exact mul_one (F z)

private theorem sphere_one_mul (c : ℂ) (r₀ : ℝ)
    (F : C(sphere c |r₀|, XSpace →L[ℂ] XSpace)) : 1 * F = F := by
  ext1 z
  exact one_mul (F z)

private theorem sphere_mul_assoc (c : ℂ) (r₀ : ℝ)
    (F G H : C(sphere c |r₀|, XSpace →L[ℂ] XSpace)) : F * G * H = F * (G * H) := by
  ext1 z
  exact mul_assoc (F z) (G z) (H z)

private theorem katoPXY2_poly_eq
    (liftJB : (YSpace →L[ℂ] XSpace) →L[ℂ]
      C(sphere (I * (omegaStar 2 : ℂ)) |r0Default|, XSpace →L[ℂ] XSpace))
    (I_CLM : C(sphere (I * (omegaStar 2 : ℂ)) |r0Default|, XSpace →L[ℂ] XSpace) →L[ℂ]
      (XSpace →L[ℂ] YSpace))
    (hICLM_prod : ∀ As : List (YSpace →L[ℂ] XSpace),
      I_CLM ((As.map liftJB).prod) = calP 2 r0Default As)
    (q : ℝ × ℝ) :
    let a₁ := liftJB (BDegOp 2 1 q.1 q.2)
    let a₂ := liftJB (BDegOp 2 2 q.1 q.2)
    let a₃ := liftJB (BDegOp 2 3 q.1 q.2)
    I_CLM (1 + (a₁ + a₂ + a₃) + (a₁ * a₁ + a₁ * a₂ + a₂ * a₁) + a₁ * a₁ * a₁) =
      ∑ k ∈ Finset.range 4, PDegXY 2 r0Default k q.1 q.2 := by
  let c : ℂ := I * (omegaStar 2 : ℂ)
  let r₀ : ℝ := r0Default
  let B₁ := BDegOp 2 1 q.1 q.2
  let B₂ := BDegOp 2 2 q.1 q.2
  let B₃ := BDegOp 2 3 q.1 q.2
  let a₁ := liftJB B₁
  let a₂ := liftJB B₂
  let a₃ := liftJB B₃
  have hR4 : Finset.range 4 = {0, 1, 2, 3} := by decide
  rw [hR4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), PDegXY_zero, PDegXY_one isSeparatingRadius_r0Default,
    PDegXY_two isSeparatingRadius_r0Default, PDegXY_three isSeparatingRadius_r0Default]
  have h0 : I_CLM 1 = calP 2 r0Default [] := by
    simpa only [List.map_nil, List.prod_nil] using hICLM_prod []
  have h1 (B : YSpace →L[ℂ] XSpace) : I_CLM (liftJB B) = calP 2 r0Default [B] := by
    have h := hICLM_prod [B]
    rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sphere_mul_one c r₀] at h
    exact h
  have h2 (B C : YSpace →L[ℂ] XSpace) :
      I_CLM (liftJB B * liftJB C) = calP 2 r0Default [B, C] := by
    have h := hICLM_prod [B, C]
    rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
      List.prod_nil, sphere_mul_one c r₀] at h
    exact h
  have h3 (B C D : YSpace →L[ℂ] XSpace) :
      I_CLM (liftJB B * liftJB C * liftJB D) = calP 2 r0Default [B, C, D] := by
    have h := hICLM_prod [B, C, D]
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_cons, List.prod_cons, List.prod_nil, sphere_mul_one c r₀,
      ← sphere_mul_assoc c r₀] at h
    exact h
  simp only [map_add]
  rw [h0, h1 B₁, h1 B₂, h1 B₃, h2 B₁ B₁, h2 B₁ B₂, h2 B₂ B₁, h3 B₁ B₁ B₁]
  dsimp only [B₁, B₂, B₃]
  abel

theorem katoPXY2_sub_sum_PDegXY_isAnalyticBigO (S : StokesWaveFamily)
    (hS : HasStokesExpansion S) :
    IsAnalyticBigO
      (fun q : ℝ × ℝ ↦ katoPXY2 S q - ∑ k ∈ Finset.range 4, PDegXY 2 r0Default k q.1 q.2)
      (Finset.antidiagonal 4).toList := by
  let c : ℂ := I * (omegaStar 2 : ℂ)
  let r₀ : ℝ := r0Default
  let R := C(sphere c |r₀|, XSpace →L[ℂ] XSpace)
  obtain ⟨δ, hδ, hunit, liftB, leftCompR0, hlift, hleft, heq⟩ :=
    katoP_XY_op_eq_circleIntegralCLM hsph_r0Default
  let liftJB : (YSpace →L[ℂ] XSpace) →L[ℂ] R :=
    liftB.comp (ContinuousLinearMap.compL ℂ YSpace XSpace XSpace cJX)
  let I_CLM : R →L[ℂ] (XSpace →L[ℂ] YSpace) :=
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (TauCeti.circleIntegralCLM c r₀).comp leftCompR0
  have hleft_prod (As : List (YSpace →L[ℂ] XSpace)) (z : sphere c |r₀|) :
      leftCompR0 ((As.map liftJB).prod) z = resChain (1 / 4) z.1 As := by
    induction As with
    | nil =>
      rw [List.map_nil, List.prod_nil, hleft, resChain_nil]
      ext x : 1
      rfl
    | cons B As ih =>
      rw [List.map_cons, List.prod_cons, hleft, ContinuousMap.mul_apply,
        show liftJB B z = (cJX.comp B).comp (R0_XY (1 / 4) z.1) by
          simpa [liftJB] using hlift (cJX.comp B) z,
        resChain_cons, ← ih, hleft]
      ext x : 1
      rfl
  have hICLM_prod (As : List (YSpace →L[ℂ] XSpace)) :
      I_CLM ((As.map liftJB).prod) = calP 2 r0Default As := by
    rw [calP_def, calPAt_def, muBar_two']
    change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        TauCeti.circleIntegralCLM c r₀ (leftCompR0 ((As.map liftJB).prod)) = _
    congr 1
    rw [TauCeti.Contour.Cycle.integral_circleCycle]
    refine TauCeti.circleIntegralCLM_eq_circleIntegral c r₀ _ _ fun z ↦ ?_
    exact hleft_prod As z
  let D : ℝ × ℝ → YSpace →L[ℂ] XSpace := fun q ↦ BC2 S q - B0 (1 / 4)
  let B₁ : ℝ × ℝ → YSpace →L[ℂ] XSpace := fun q ↦ BDegOp 2 1 q.1 q.2
  let B₂ : ℝ × ℝ → YSpace →L[ℂ] XSpace := fun q ↦ BDegOp 2 2 q.1 q.2
  let B₃ : ℝ × ℝ → YSpace →L[ℂ] XSpace := fun q ↦ BDegOp 2 3 q.1 q.2
  let A : ℝ × ℝ → R := fun q ↦ liftJB (D q)
  let a₁ : ℝ × ℝ → R := fun q ↦ liftJB (B₁ q)
  let a₂ : ℝ × ℝ → R := fun q ↦ liftJB (B₂ q)
  let a₃ : ℝ × ℝ → R := fun q ↦ liftJB (B₃ q)
  have hD_bigO : IsAnalyticBigO D (Finset.antidiagonal 1).toList := BC2_sub_B0_isAnalyticBigO S
  have hD2_bigO : IsAnalyticBigO (fun q ↦ D q - B₁ q) (Finset.antidiagonal 2).toList := by
    refine (BC2_sub_sum_BDegOp_isAnalyticBigO_of_le S hS (N := 2) (by decide)).congr
      (.of_forall fun q ↦ ?_)
    dsimp only [D, B₁]
    have hR2 : Finset.range 2 = {0, 1} := by decide
    rw [hR2, Finset.sum_pair (by decide), BDegOp_zero, muBar_two']
    abel
  have hD3_bigO :
      IsAnalyticBigO (fun q ↦ D q - (B₁ q + B₂ q)) (Finset.antidiagonal 3).toList := by
    refine (BC2_sub_sum_BDegOp_isAnalyticBigO_of_le S hS (N := 3) (by decide)).congr
      (.of_forall fun q ↦ ?_)
    dsimp only [D, B₁, B₂]
    have hR3 : Finset.range 3 = {0, 1, 2} := by decide
    rw [hR3, Finset.sum_insert (by decide), Finset.sum_pair (by decide), BDegOp_zero, muBar_two']
    abel
  have hD4_bigO :
      IsAnalyticBigO (fun q ↦ D q - (B₁ q + B₂ q + B₃ q)) (Finset.antidiagonal 4).toList := by
    refine (BC2_sub_sum_BDegOp_isAnalyticBigO_of_le S hS (N := 4) (by decide)).congr
      (.of_forall fun q ↦ ?_)
    dsimp only [D, B₁, B₂, B₃]
    have hR4 : Finset.range 4 = {0, 1, 2, 3} := by decide
    rw [hR4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), BDegOp_zero, muBar_two']
    abel
  have hA1 : IsAnalyticBigO A (Finset.antidiagonal 1).toList :=
    (hD_bigO.clm_applyC liftJB).congr (.of_forall fun _ ↦ rfl)
  have ha₁1 : IsAnalyticBigO a₁ (Finset.antidiagonal 1).toList :=
    ((BDegOp_isAnalyticBigO 2 1).clm_applyC liftJB).congr (.of_forall fun _ ↦ rfl)
  have ha₂2 : IsAnalyticBigO a₂ (Finset.antidiagonal 2).toList :=
    ((BDegOp_isAnalyticBigO 2 2).clm_applyC liftJB).congr (.of_forall fun _ ↦ rfl)
  let r₂ : ℝ × ℝ → R := fun q ↦ A q - a₁ q
  let r₃ : ℝ × ℝ → R := fun q ↦ A q - (a₁ q + a₂ q)
  let r₄ : ℝ × ℝ → R := fun q ↦ A q - (a₁ q + a₂ q + a₃ q)
  have hr₂ : IsAnalyticBigO r₂ (Finset.antidiagonal 2).toList :=
    (hD2_bigO.clm_applyC liftJB).congr (.of_forall fun q ↦ by simp [r₂, A, a₁])
  have hr₃ : IsAnalyticBigO r₃ (Finset.antidiagonal 3).toList :=
    (hD3_bigO.clm_applyC liftJB).congr (.of_forall fun q ↦ by simp [r₃, A, a₁, a₂])
  have hr₄ : IsAnalyticBigO r₄ (Finset.antidiagonal 4).toList :=
    (hD4_bigO.clm_applyC liftJB).congr (.of_forall fun q ↦ by simp [r₄, A, a₁, a₂, a₃])
  have hmul_deg (d : ℕ) {F G : ℝ × ℝ → R} {d₁ d₂ : ℕ}
      (hF : IsAnalyticBigO F (Finset.antidiagonal d₁).toList)
      (hG : IsAnalyticBigO G (Finset.antidiagonal d₂).toList) (hd : d ≤ d₁ + d₂) :
      IsAnalyticBigO (fun q ↦ F q * G q) (Finset.antidiagonal d).toList := by
    refine (sphere_mul_bigO c r₀ hF hG).mono_deg ?_
    intro mn hmn
    simp only [prodMonomials_def, List.mem_map, List.mem_product, Prod.exists] at hmn
    rcases hmn with ⟨i₁, n₁, i₂, n₂, ⟨h1, h2⟩, rfl⟩
    have hd1 := deg_ge_of_mem_antidiag h1
    have hd2 := deg_ge_of_mem_antidiag h2
    dsimp only
    omega
  have hA2 : IsAnalyticBigO (fun q ↦ A q * A q) (Finset.antidiagonal 2).toList :=
    hmul_deg 2 hA1 hA1 (by omega)
  have hA3 : IsAnalyticBigO (fun q ↦ A q * A q * A q) (Finset.antidiagonal 3).toList :=
    hmul_deg 3 hA2 hA1 (by omega)
  have hA4 : IsAnalyticBigO (fun q ↦ A q ^ 4) (Finset.antidiagonal 4).toList :=
    (hmul_deg 4 hA3 hA1 (by omega)).congr (.of_forall fun q ↦ ring_pow_four (A q))
  have hA0 : A 0 = 0 := by simp [A, D, BC2_zero]
  have hinv : AnalyticAt ℝ (fun q ↦ Ring.inverse (1 - A q)) 0 := by
    have hinvC : AnalyticAt ℂ (fun x : R ↦ Ring.inverse (1 - x)) 0 :=
      analyticAt_inverse_one_sub ℂ R
    exact (hinvC.restrictScalars.comp_of_eq hA1.analyticAt hA0).congr (.of_forall fun _ ↦ rfl)
  have hRem_inv : IsAnalyticBigO (fun q ↦ Ring.inverse (1 - A q) * A q ^ 4)
      (Finset.antidiagonal 4).toList :=
    sphere_mul_left_bigO c r₀ hinv hA4
  have hRem_sq : IsAnalyticBigO (fun q ↦ A q * A q - (a₁ q * a₁ q + a₁ q * a₂ q + a₂ q * a₁ q))
      (Finset.antidiagonal 4).toList := by
    have h1 := hmul_deg 4 ha₁1 hr₃ (by omega)
    have h2 := hmul_deg 4 ha₂2 hr₂ (by omega)
    have h3 := hmul_deg 4 hr₃ hA1 (by omega)
    exact ((h1.add h2).add h3).congr (.of_forall fun q ↦ ring_rem_sq (A q) (a₁ q) (a₂ q))
  have hRem_cb : IsAnalyticBigO (fun q ↦ A q * A q * A q - a₁ q * a₁ q * a₁ q)
      (Finset.antidiagonal 4).toList := by
    have h1 := hmul_deg 4 hr₂ hA2 (by omega)
    have h2 := hmul_deg 4 (hmul_deg 3 ha₁1 hr₂ (by omega)) hA1 (by omega)
    have h3 := hmul_deg 4 (hmul_deg 2 ha₁1 ha₁1 (by omega)) hr₂ (by omega)
    exact ((h1.add h2).add h3).congr (.of_forall fun q ↦ ring_rem_cb (A q) (a₁ q))
  have hTot_bigO : IsAnalyticBigO
      (fun q ↦ I_CLM (Ring.inverse (1 - A q) * A q ^ 4 + r₄ q +
        (A q * A q - (a₁ q * a₁ q + a₁ q * a₂ q + a₂ q * a₁ q)) +
        (A q * A q * A q - a₁ q * a₁ q * a₁ q)))
      (Finset.antidiagonal 4).toList :=
    (((hRem_inv.add hr₄).add hRem_sq).add hRem_cb).clm_applyC I_CLM
  have hA_eq_L (q : ℝ × ℝ) : A q = liftB (LC2 S q - L0 (1 / 4)) := by
    dsimp only [A, D, liftJB]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, ← LC2_sub_L0_eq]
  have hNorm_lt : ∀ᶠ q : ℝ × ℝ in 𝓝 0, ‖A q‖ < 1 := by
    refine (eventually_norm_LC2_sub_L0_lt S hδ).mono fun q hq ↦ ?_
    rw [ContinuousMap.norm_lt_iff (A q) zero_lt_one]
    intro z
    rw [hA_eq_L q, hlift (LC2 S q - L0 (1 / 4)) z]
    exact hunit (LC2 S q) hq z.1 z.2
  have hP_eq_I : ∀ᶠ q : ℝ × ℝ in 𝓝 0,
      katoPXY2 S q = I_CLM (Ring.inverse (1 - A q)) := by
    refine (eventually_norm_LC2_sub_L0_lt S hδ).mono fun q hq ↦ ?_
    rw [katoPXY2_def, heq (LC2 S q) hq, ← hA_eq_L q]
    rfl
  refine hTot_bigO.congr ?_
  filter_upwards [hP_eq_I, hNorm_lt] with q hPq hnq
  have hu : IsUnit (1 - A q) := isUnit_one_sub_of_norm_lt_one (R := R) hnq
  have hgeom : (1 - A q) * (1 + A q + A q * A q + A q * A q * A q) = 1 - A q ^ 4 :=
    ring_geom_four (A q)
  have hinv_eq : Ring.inverse (1 - A q) =
      (1 + A q + A q * A q + A q * A q * A q) + Ring.inverse (1 - A q) * A q ^ 4 := by
    have hmul := congrArg (Ring.inverse (1 - A q) * ·) hgeom
    have hms : Ring.inverse (1 - A q) * (1 - A q ^ 4) =
        Ring.inverse (1 - A q) * 1 - Ring.inverse (1 - A q) * A q ^ 4 := by
      ext1 z; exact mul_sub (Ring.inverse (1 - A q) z) 1 ((A q ^ 4) z)
    rw [← sphere_mul_assoc c r₀, Ring.inverse_mul_cancel _ hu, sphere_one_mul c r₀, hms,
      sphere_mul_one c r₀] at hmul
    exact eq_add_of_sub_eq hmul.symm
  dsimp only [r₄]
  have hsplit : Ring.inverse (1 - A q) * A q ^ 4 + (A q - (a₁ q + a₂ q + a₃ q)) +
        (A q * A q - (a₁ q * a₁ q + a₁ q * a₂ q + a₂ q * a₁ q)) +
        (A q * A q * A q - a₁ q * a₁ q * a₁ q) =
      ((1 + A q + A q * A q + A q * A q * A q) + Ring.inverse (1 - A q) * A q ^ 4) -
        (1 + (a₁ q + a₂ q + a₃ q) + (a₁ q * a₁ q + a₁ q * a₂ q + a₂ q * a₁ q) +
          a₁ q * a₁ q * a₁ q) := by
    abel
  conv_rhs => rw [hPq, ← katoPXY2_poly_eq liftJB I_CLM hICLM_prod q, hinv_eq]
  rw [← map_sub]
  exact congrArg I_CLM hsplit

theorem katoPXY2_sub_sum_PDegXY_isAnalyticBigO_of_le (S : StokesWaveFamily)
    (hS : HasStokesExpansion S) {N : ℕ} (hN : N ≤ 4) :
    IsAnalyticBigO
      (fun q : ℝ × ℝ ↦ katoPXY2 S q - ∑ k ∈ Finset.range N, PDegXY 2 r0Default k q.1 q.2)
      (Finset.antidiagonal N).toList := by
  have hmain := (katoPXY2_sub_sum_PDegXY_isAnalyticBigO S hS).mono_deg
    (fun mn hmn ↦ hN.trans (deg_ge_of_mem_antidiag hmn))
  have htail : IsAnalyticBigO (fun q : ℝ × ℝ ↦ ∑ k ∈ Finset.Ico N 4, PDegXY 2 r0Default k q.1 q.2)
      (Finset.antidiagonal N).toList := by
    refine IsAnalyticBigO.sum (Finset.Ico N 4) fun k hk ↦ ?_
    have hkN : N ≤ k := (Finset.mem_Ico.1 hk).1
    exact (PDegXY_isAnalyticBigO 2 r0Default k).mono_deg fun mn hmn ↦
      hkN.trans (deg_ge_of_mem_antidiag hmn)
  refine (hmain.add htail).congr (.of_forall fun q ↦ ?_)
  dsimp only
  have hsplit : Finset.range 4 = Finset.range N ∪ Finset.Ico N 4 := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le N) hN]
  rw [hsplit, Finset.sum_union
    (by simpa [Nat.Ico_zero_eq_range] using Finset.Ico_disjoint_Ico_consecutive 0 N 4)]
  abel

theorem katoPY2_sub_sum_PDegY_isAnalyticBigO (S : StokesWaveFamily)
    (hS : HasStokesExpansion S) :
    IsAnalyticBigO
      (fun q : ℝ × ℝ ↦ katoPY2 S q - ∑ k ∈ Finset.range 4, PDegY 2 r0Default k q.1 q.2)
      (Finset.antidiagonal 4).toList := by
  let compIncl : (XSpace →L[ℂ] YSpace) →L[ℂ] (YSpace →L[ℂ] YSpace) :=
    (ContinuousLinearMap.compL ℂ YSpace XSpace YSpace).flip inclYX
  refine ((katoPXY2_sub_sum_PDegXY_isAnalyticBigO S hS).clm_applyC compIncl).congr
    (.of_forall fun q ↦ ?_)
  dsimp only [compIncl]
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.sub_comp, clm_sum_comp, katoPY2_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PDegY_def]

theorem katoPY2_sub_sum_PDegY_isAnalyticBigO_of_le (S : StokesWaveFamily)
    (hS : HasStokesExpansion S) {N : ℕ} (hN : N ≤ 4) :
    IsAnalyticBigO
      (fun q : ℝ × ℝ ↦ katoPY2 S q - ∑ k ∈ Finset.range N, PDegY 2 r0Default k q.1 q.2)
      (Finset.antidiagonal N).toList := by
  let compIncl : (XSpace →L[ℂ] YSpace) →L[ℂ] (YSpace →L[ℂ] YSpace) :=
    (ContinuousLinearMap.compL ℂ YSpace XSpace YSpace).flip inclYX
  refine ((katoPXY2_sub_sum_PDegXY_isAnalyticBigO_of_le S hS hN).clm_applyC compIncl).congr
    (.of_forall fun q ↦ ?_)
  dsimp only [compIncl]
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.sub_comp, clm_sum_comp, katoPY2_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PDegY_def]

end Papers.arxiv_2401_14689

end
