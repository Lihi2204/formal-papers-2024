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

public import Papers.arxiv_2401_14689.InstabilityIsola

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Calculus.JointImplicitFunction

/-!
# Geometry of the Instability Isola and Hadamard Truncation Bridge

Formalization of the `(Isola)` geometry and the Hadamard truncation bridge `(truncation)` to
`InstabilityCriteria.approximating_ellipse` (`\label{lem:appell}`) for Berti–Maspero–Ventura
(*"First isola of modulational instability of Stokes waves in deep water"*, `arXiv:2401.14689`,
`PD7.tex`), proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter Set
open scoped Topology

/-! ### 1. Imaginary-Part Diffeomorphism `ν(y, ε)` and Inverse Derivative Bounds -/

/-- Half of the imaginary shift `I(ν, ε) = S(μ₀(ε) + ν, ε) / 2` along the instability isola. -/
def isolaImag (H : InstabilityAssumptionH) (ν ε : ℝ) : ℝ := sumS H (mu0Fun H ε + ν) ε / 2

theorem isolaImag_def (H : InstabilityAssumptionH) (ν ε : ℝ) :
    isolaImag H ν ε = sumS H (mu0Fun H ε + ν) ε / 2 := by rfl

/-- Joint real-analyticity of `(ε, ν) ↦ isolaImag H ν ε` at `(0, 0)`. -/
theorem analyticAt_isolaImag (H : InstabilityAssumptionH) :
    AnalyticAt ℝ (fun p : ℝ × ℝ ↦ isolaImag H p.2 p.1) 0 := by
  have hS : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ sumS H p.1 p.2) (H.muStar, 0) :=
    (H.analytic_γ.fun_sub H.analytic_α).congr (.of_forall fun p ↦ (sumS_def H p.1 p.2).symm)
  exact ((hS.comp_of_eq (x := (0 : ℝ × ℝ))
    ((((analyticAt_mu0Fun H).comp_of_eq analyticAt_fst rfl).add analyticAt_snd).prod analyticAt_fst)
    (Prod.ext (by simp [mu0Fun_zero H]) rfl)).div_const (c := 2)).congr
    (.of_forall fun p ↦ (isolaImag_def H p.2 p.1).symm)

/-- Base-point value `I(0, 0) = ω_*`. -/
theorem isolaImag_zero_zero (H : InstabilityAssumptionH) : isolaImag H 0 0 = H.omegaStar := by
  rcases (IsAnalyticBigO_def _ _).1 (degenerate_expS H) with ⟨_, _, _, hbd⟩
  have h0 := hbd.self_of_nhds; simp at h0; rw [isolaImag_def, add_zero]; linarith

/-- First `ν`-derivative `(∂_ν I)(0, 0) = (γ₁ - α₁) / 2`. -/
theorem deriv_isolaImag_fst_zero (H : InstabilityAssumptionH) :
    deriv (fun ν ↦ isolaImag H ν 0) 0 = (H.γ₁ - H.α₁) / 2 := by
  rcases (IsAnalyticBigO_def _ _).1 (degenerate_expS H) with ⟨haR, C, hC, hbd⟩
  let R1 : ℝ → ℝ := fun ν ↦ sumS H (mu0Fun H 0 + ν) 0 - (2 * H.omegaStar + (H.γ₁ - H.α₁) * ν)
  have hR1 : IsAnalyticBigO1 R1 2 := (IsAnalyticBigO1_def _ _).2
    ⟨(haR.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).congr
      (.of_forall fun ν ↦ by simp [R1]), C, hC,
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually hbd).mono
        fun ν hν ↦ by simpa [R1, abs_zero] using hν⟩
  have hd0 : deriv R1 0 = 0 := by
    simpa [iteratedDeriv_one] using hR1.iteratedDeriv_eq_zero (k := 1) (by decide)
  have hl : HasDerivAt (fun ν : ℝ ↦ (2 * H.omegaStar + (H.γ₁ - H.α₁) * ν) / 2)
      ((H.γ₁ - H.α₁) / 2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (H.γ₁ - H.α₁)).const_add
      (2 * H.omegaStar)).div_const 2
  have hadd := (hl.fun_add (hR1.analyticAt.differentiableAt.hasDerivAt.div_const 2)).deriv
  rw [show (fun ν ↦ (2 * H.omegaStar + (H.γ₁ - H.α₁) * ν) / 2 + R1 ν / 2) =
    fun ν ↦ isolaImag H ν 0 from funext fun ν ↦ by simp only [isolaImag_def, R1]; ring] at hadd
  simpa [hd0] using hadd

private def imagFlip (H : InstabilityAssumptionH) (p : ℝ × ℝ) : ℝ := isolaImag H p.2 p.1

private lemma imagFlip_hasStrictFDerivAt (H : InstabilityAssumptionH) :
    HasStrictFDerivAt (imagFlip H) (fderiv ℝ (imagFlip H) 0) 0 :=
  (analyticAt_isolaImag H).hasStrictFDerivAt

private lemma imagFlip_inr_isInvertible (H : InstabilityAssumptionH) (hγα : H.γ₁ - H.α₁ ≠ 0) :
    (fderiv ℝ (imagFlip H) 0 ∘L .inr ℝ ℝ ℝ).IsInvertible := by
  have hder : deriv (fun ν ↦ isolaImag H ν 0) 0 ≠ 0 := by
    rw [deriv_isolaImag_fst_zero]; exact div_ne_zero hγα two_ne_zero
  have hd := (imagFlip_hasStrictFDerivAt H).hasFDerivAt.comp 0
    (hasFDerivAt_prodMk_right 0 0)
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (.mk0 _ hder), ?_⟩
  ext; rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquivAut_apply,
    Units.val_mk0, one_mul, ← hd.hasDerivAt.deriv]; rfl

/-- Implicit inverse `ν(y, ε)` solving `isolaImag H ν ε = y` near `(0, ω_*)` when `γ₁ ≠ α₁`. -/
def nuOfY (H : InstabilityAssumptionH) (hγα : H.γ₁ - H.α₁ ≠ 0) (y ε : ℝ) : ℝ :=
  (imagFlip_hasStrictFDerivAt H).jointImplicitFunctionOfProdDomain
    (imagFlip_inr_isInvertible H hγα) (ε, y)

/-- Joint real-analyticity of `(ε, y) ↦ nuOfY H hγα y ε` at `(0, ω_*)`. -/
theorem analyticAt_nuOfY (H : InstabilityAssumptionH) (hγα : H.γ₁ - H.α₁ ≠ 0) :
    AnalyticAt ℝ (fun p : ℝ × ℝ ↦ nuOfY H hγα p.2 p.1) (0, H.omegaStar) := by
  have h := (imagFlip_hasStrictFDerivAt H).analyticAt_jointImplicitFunctionOfProdDomain
    (imagFlip_inr_isInvertible H hγα) (analyticAt_isolaImag H)
  rwa [Prod.fst_zero, show imagFlip H 0 = H.omegaStar from isolaImag_zero_zero H] at h

/-- Base-point value `ν(ω_*, 0) = 0`. -/
theorem nuOfY_omegaStar_zero (H : InstabilityAssumptionH) (hγα : H.γ₁ - H.α₁ ≠ 0) :
    nuOfY H hγα H.omegaStar 0 = 0 := by
  have h := (imagFlip_hasStrictFDerivAt H).jointImplicitFunctionOfProdDomain_apply_self
    (imagFlip_inr_isInvertible H hγα)
  rwa [Prod.fst_zero, Prod.snd_zero,
    show imagFlip H 0 = H.omegaStar from isolaImag_zero_zero H] at h

/-- Right-inverse property `I(ν(y, ε), ε) = y` near `(0, ω_*)`. -/
theorem eventually_isolaImag_nuOfY (H : InstabilityAssumptionH) (hγα : H.γ₁ - H.α₁ ≠ 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, H.omegaStar), isolaImag H (nuOfY H hγα p.2 p.1) p.1 = p.2 := by
  have h := (imagFlip_hasStrictFDerivAt H).eventually_apply_jointImplicitFunctionOfProdDomain
    (imagFlip_inr_isInvertible H hγα)
  rwa [Prod.fst_zero, show imagFlip H 0 = H.omegaStar from isolaImag_zero_zero H] at h

/-- Left-inverse property `ν(I(ν, ε), ε) = ν` near `(0, 0)`. -/
theorem eventually_nuOfY_isolaImag (H : InstabilityAssumptionH) (hγα : H.γ₁ - H.α₁ ≠ 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), nuOfY H hγα (isolaImag H p.2 p.1) p.1 = p.2 :=
  (imagFlip_hasStrictFDerivAt H).eventually_jointImplicitFunctionOfProdDomain_apply
    (imagFlip_inr_isInvertible H hγα)

/-- Local equivalence `I(ν, ε) = y ↔ ν(y, ε) = ν` near `((0, 0), ω_*)`. -/
theorem eventually_isolaImag_eq_iff_nuOfY (H : InstabilityAssumptionH) (hγα : H.γ₁ - H.α₁ ≠ 0) :
    ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((0, 0), H.omegaStar),
      isolaImag H q.1.2 q.1.1 = q.2 ↔ nuOfY H hγα q.2 q.1.1 = q.1.2 := by
  have h := (imagFlip_hasStrictFDerivAt H).eventually_apply_eq_iff_jointImplicitFunctionOfProdDomain
    (imagFlip_inr_isInvertible H hγα)
  rwa [show imagFlip H 0 = H.omegaStar from isolaImag_zero_zero H] at h

/-- Lower imaginary endpoint `y_∧(ε) = min(I(ν_∧(ε), ε), I(ν_∨(ε), ε))` of the isola. -/
def yWedge (H : InstabilityAssumptionH) (ε : ℝ) : ℝ :=
  min (isolaImag H (nuWedge H ε) ε) (isolaImag H (nuVee H ε) ε)

theorem yWedge_def (H : InstabilityAssumptionH) (ε : ℝ) :
    yWedge H ε = min (isolaImag H (nuWedge H ε) ε) (isolaImag H (nuVee H ε) ε) := by rfl

/-- Upper imaginary endpoint `y_∨(ε) = max(I(ν_∧(ε), ε), I(ν_∨(ε), ε))` of the isola. -/
def yVee (H : InstabilityAssumptionH) (ε : ℝ) : ℝ :=
  max (isolaImag H (nuWedge H ε) ε) (isolaImag H (nuVee H ε) ε)

theorem yVee_def (H : InstabilityAssumptionH) (ε : ℝ) :
    yVee H ε = max (isolaImag H (nuWedge H ε) ε) (isolaImag H (nuVee H ε) ε) := by rfl

private lemma abs_lt_of_mem_ball {ε r : ℝ} (h : ε ∈ Metric.ball (0 : ℝ) r) : |ε| < r := by
  simpa [Metric.mem_ball, dist_zero_right] using h

private lemma abs_lt_of_mem_Icc {x l u r : ℝ} (hl : |l| < r) (hu : |u| < r) (hx : x ∈ Icc l u) :
    |x| < r := abs_lt.2 ⟨by linarith [(abs_lt.1 hl).1, hx.1], by linarith [(abs_lt.1 hu).2, hx.2]⟩

private lemma mem_ball_zero_prod {a b r : ℝ} (ha : |a| < r) (hb : |b| < r) :
    (a, b) ∈ Metric.ball (0 : ℝ × ℝ) r := by
  simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using max_lt ha hb

private lemma nuOfY_at_yEndpoint {H : InstabilityAssumptionH} {hγα : H.γ₁ - H.α₁ ≠ 0} {ε y : ℝ}
    (hwv : nuWedge H ε ≤ nuVee H ε)
    (hleft : ∀ ν ∈ Icc (nuWedge H ε) (nuVee H ε), nuOfY H hγα (isolaImag H ν ε) ε = ν)
    (hy : y = yWedge H ε ∨ y = yVee H ε) :
    nuOfY H hγα y ε = nuWedge H ε ∨ nuOfY H hγα y ε = nuVee H ε := by
  have hl := hleft _ (left_mem_Icc.2 hwv); have hr := hleft _ (right_mem_Icc.2 hwv)
  rcases hy with rfl | rfl
  · exact (min_choice _ _).imp (fun h ↦ by rwa [yWedge_def, h]) (fun h ↦ by rwa [yWedge_def, h])
  · exact (max_choice _ _).imp (fun h ↦ by rwa [yVee_def, h]) (fun h ↦ by rwa [yVee_def, h])

private theorem eventually_isola_Icc (H : InstabilityAssumptionH) (hβ₁ : H.β₁ = 0)
    (hκ : H.β₃ - H.β₂ * (T₂ H / T₁ H) ≠ 0) (hγα : H.γ₁ - H.α₁ ≠ 0) :
    ∃ C₁ > 0, ∀ᶠ ε in 𝓝 0,
      (ε ≠ 0 → nuWedge H ε < nuVee H ε) ∧
      shiftedDiscr H (nuWedge H ε, ε) = 0 ∧ shiftedDiscr H (nuVee H ε, ε) = 0 ∧
      (∀ ν ∈ Icc (nuWedge H ε) (nuVee H ε),
        AnalyticAt ℝ (fun t ↦ isolaImag H t ε) ν ∧
        0 < (H.γ₁ - H.α₁) * deriv (fun t ↦ isolaImag H t ε) ν ∧
        nuOfY H hγα (isolaImag H ν ε) ε = ν ∧
        AnalyticAt ℝ (shiftedDiscr H) (ν, ε) ∧ AnalyticAt ℝ (shiftedDiscr1 H) (ν, ε)) ∧
      (∀ y ∈ Icc (yWedge H ε) (yVee H ε),
        AnalyticAt ℝ (fun t ↦ nuOfY H hγα t ε) y ∧ isolaImag H (nuOfY H hγα y ε) ε = y ∧
        1 / |H.γ₁ - H.α₁| ≤ |deriv (fun t ↦ nuOfY H hγα t ε) y| ∧
        |deriv (fun t ↦ nuOfY H hγα t ε) y| ≤ C₁ / |H.γ₁ - H.α₁| ∧
        |iteratedDeriv 2 (fun t ↦ nuOfY H hγα t ε) y| ≤ C₁ / |H.γ₁ - H.α₁|) := by
  let F₁ : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ isolaImag H p.2 p.1) q (0, 1)
  let G₁ : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ nuOfY H hγα p.2 p.1) q (0, 1)
  let G₂ : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ G₁ q (0, 1)
  have hFa := analyticAt_isolaImag H
  have hF₁a : AnalyticAt ℝ F₁ 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).analyticAt _).comp hFa.fderiv
  have hpos_prod : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), 0 < (H.γ₁ - H.α₁) * F₁ p :=
    (continuousAt_const.mul hF₁a.continuousAt).eventually <| Ioi_mem_nhds <| by
      have h0 : F₁ 0 = (H.γ₁ - H.α₁) / 2 := by
        dsimp only [F₁]; rw [← (hasDerivAt_snd_of_analyticAt hFa).deriv]
        exact deriv_isolaImag_fst_zero H
      change 0 < (H.γ₁ - H.α₁) * F₁ 0
      rw [h0, show (H.γ₁ - H.α₁) * ((H.γ₁ - H.α₁) / 2) = (H.γ₁ - H.α₁) ^ 2 / 2 by ring]
      positivity
  obtain ⟨ρ₀, hρ₀, hb₀⟩ := Metric.eventually_nhds_iff_ball.1 <|
    hFa.eventually_analyticAt.and (hpos_prod.and ((eventually_nuOfY_isolaImag H hγα).and
      ((analyticAt_shiftedDiscr H).eventually_analyticAt.and
        (analyticAt_shiftedDiscr1 H).eventually_analyticAt)))
  have hGa := analyticAt_nuOfY H hγα
  have hG₁a : AnalyticAt ℝ G₁ (0, H.omegaStar) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).analyticAt _).comp hGa.fderiv
  have hG₂a : AnalyticAt ℝ G₂ (0, H.omegaStar) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).analyticAt _).comp hG₁a.fderiv
  have hG₁0 : G₁ (0, H.omegaStar) = 2 / (H.γ₁ - H.α₁) := by
    have hf : HasDerivAt (fun ν ↦ isolaImag H ν 0) ((H.γ₁ - H.α₁) / 2) 0 := by
      rw [← deriv_isolaImag_fst_zero H]
      exact (hFa.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.hasDerivAt
    have hd := HasDerivAt.of_local_left_inverse
      (hGa.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).continuousAt
      (by simpa [nuOfY_omegaStar_zero H hγα] using hf) (div_ne_zero hγα two_ne_zero)
      ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually
        (eventually_isolaImag_nuOfY H hγα))
    dsimp only [G₁]; rw [← (hasDerivAt_snd_of_analyticAt hGa).deriv]
    simpa only [Function.comp_def, id_eq, inv_div] using hd.deriv
  let C₁ : ℝ := max 4 ((|G₂ (0, H.omegaStar)| + 1) * |H.γ₁ - H.α₁|)
  have hC₁ : (2 : ℝ) < C₁ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hγpos := abs_pos.2 hγα
  have hG_bnd : 1 / |H.γ₁ - H.α₁| < |G₁ (0, H.omegaStar)| ∧
      |G₁ (0, H.omegaStar)| < C₁ / |H.γ₁ - H.α₁| ∧ |G₂ (0, H.omegaStar)| < C₁ / |H.γ₁ - H.α₁| :=
    ⟨by rw [hG₁0, abs_div, abs_two]; exact div_lt_div_of_pos_right one_lt_two hγpos,
     by rw [hG₁0, abs_div, abs_two]; exact div_lt_div_of_pos_right hC₁ hγpos,
     by have hG2_le : |G₂ (0, H.omegaStar)| + 1 ≤ C₁ / |H.γ₁ - H.α₁| :=
          (le_div_iff₀ hγpos).2 (le_max_right _ _)
        linarith⟩
  obtain ⟨ρ₁, hρ₁, hb₁⟩ := Metric.eventually_nhds_iff_ball.1 <|
    hGa.eventually_analyticAt.and ((eventually_isolaImag_nuOfY H hγα).and
      (((continuous_abs.continuousAt.comp hG₁a.continuousAt).eventually
        (Ioo_mem_nhds hG_bnd.1 hG_bnd.2.1)).and
      ((continuous_abs.continuousAt.comp hG₂a.continuousAt).eventually (Iio_mem_nhds hG_bnd.2.2))))
  obtain ⟨_, _, ε₁, hε₁, heig⟩ := degenerate_eigenvalues H hβ₁ hκ
  have him_lim {μf νf : ℝ → ℝ} (hμa : AnalyticAt ℝ μf 0) (hμ0 : μf 0 = H.muStar)
      (hν : ∀ ε, νf ε = μf ε - mu0Fun H ε) :
      ∀ᶠ ε in 𝓝 (0 : ℝ), |isolaImag H (νf ε) ε - H.omegaStar| < ρ₁ := by
    have hν0 : νf 0 = 0 := by simp [hν, hμ0, mu0Fun_zero H]
    have hc : ContinuousAt (fun ε : ℝ ↦ isolaImag H (νf ε) ε) 0 :=
      (analyticAt_isolaImag H).continuousAt.comp_of_eq (continuousAt_id.prodMk
        ((hμa.continuousAt.sub (analyticAt_mu0Fun H).continuousAt).congr
          (.of_forall fun ε ↦ (hν ε).symm))) (Prod.ext rfl hν0)
    have h0 : isolaImag H (νf 0) 0 = H.omegaStar := by rw [hν0, isolaImag_zero_zero H]
    exact ((h0 ▸ hc.tendsto).eventually (Metric.ball_mem_nhds H.omegaStar hρ₁)).mono fun _ h ↦ by
      simpa [Real.dist_eq] using h
  refine ⟨C₁, zero_lt_two.trans hC₁, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min (lt_min hρ₀ hρ₁) hε₁),
    eventually_abs_nuWedge_nuVee_lt H hρ₀,
    him_lim (analyticAt_muPlusFun H) (muPlusFun_zero H) (nuPlusFun_def H),
    him_lim (analyticAt_muMinusFun H) (muMinusFun_zero H) (nuMinusFun_def H),
    eventually_dPlus_muPlusFun H, eventually_dMinus_muMinusFun H] with ε hb hnwv hip him hdP hdM
  have hball := abs_lt_of_mem_ball hb
  have hmm {P : ℝ → Prop} {a b : ℝ} (ha : P a) (hb' : P b) : P (min a b) ∧ P (max a b) :=
    ⟨if h : a ≤ b then by rw [min_eq_left h]; exact ha
      else by rw [min_eq_right (le_of_not_ge h)]; exact hb',
     if h : a ≤ b then by rw [max_eq_right h]; exact hb'
      else by rw [max_eq_left (le_of_not_ge h)]; exact ha⟩
  obtain ⟨hw_end, hv_end⟩ := @hmm (fun ν ↦ |isolaImag H ν ε - H.omegaStar| < ρ₁ ∧
      shiftedDiscr H (ν, ε) = 0) (nuPlusFun H ε) (nuMinusFun H ε)
    ⟨hip, by simp [shiftedDiscr_def, nuPlusFun_def, discrD_eq_neg_dPlus_mul_dMinus, hdP]⟩
    ⟨him, by simp [shiftedDiscr_def, nuMinusFun_def, discrD_eq_neg_dPlus_mul_dMinus, hdM]⟩
  rw [← nuWedge_def] at hw_end; rw [← nuVee_def] at hv_end
  obtain ⟨hwy, hvy⟩ := @hmm (fun y ↦ |y - H.omegaStar| < ρ₁) _ _ hw_end.1 hv_end.1
  rw [← yWedge_def] at hwy; rw [← yVee_def] at hvy
  refine ⟨fun hne ↦ by
      have ⟨hw, hv⟩ := (heig ε (hball.trans_le (min_le_right _ _))).1 hne; linarith,
    hw_end.2, hv_end.2, fun ν hν ↦ ?_, fun y hy ↦ ?_⟩
  · have hε0 := hball.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hνρ := abs_lt_of_mem_Icc hnwv.1 hnwv.2 hν
    have h1 := hb₀ _ (mem_ball_zero_prod hε0 hνρ); have h2 := hb₀ _ (mem_ball_zero_prod hνρ hε0)
    refine ⟨h1.1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl, ?_, h1.2.2.1,
      h2.2.2.2.1, h2.2.2.2.2⟩
    rw [(hasDerivAt_snd_of_analyticAt h1.1).deriv]; exact h1.2.1
  · have hpy : (ε, y) ∈ Metric.ball ((0, H.omegaStar) : ℝ × ℝ) ρ₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt (hball.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        (abs_lt_of_mem_Icc hwy hvy ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    have hb1 := hb₁ _ hpy
    have hder1 : deriv (fun t ↦ nuOfY H hγα t ε) =ᶠ[𝓝 y] fun t ↦ G₁ (ε, t) :=
      ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually
        (Metric.isOpen_ball.mem_nhds hpy)).mono fun t ht ↦
          (hasDerivAt_snd_of_analyticAt (hb₁ (ε, t) ht).1).deriv
    have hder2 : iteratedDeriv 2 (fun t ↦ nuOfY H hγα t ε) y = G₂ (ε, y) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hder1.deriv_eq]
      exact (hasDerivAt_snd_of_analyticAt
        (((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).analyticAt _).comp hb1.1.fderiv)).deriv
    have hgd := (hasDerivAt_snd_of_analyticAt hb1.1).deriv
    exact ⟨hb1.1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl, hb1.2.1,
      hgd ▸ (mem_Ioo.1 hb1.2.2.1).1.le, hgd ▸ (mem_Ioo.1 hb1.2.2.1).2.le,
      hder2 ▸ (mem_Iio.1 hb1.2.2.2).le⟩

/-- Monotonicity, bijection between `(ν_∧(ε), ν_∨(ε))` and `(y_∧(ε), y_∨(ε))`, and analyticity
of the inverse `y ↦ ν(y, ε)` (`\label{derivatanonvanishing}`). -/
theorem isolaImag_diffeo (H : InstabilityAssumptionH) (hβ₁ : H.β₁ = 0)
    (hκ : H.β₃ - H.β₂ * (T₂ H / T₁ H) ≠ 0) (hγα : H.γ₁ - H.α₁ ≠ 0) :
    ∀ᶠ ε in 𝓝 0, ε ≠ 0 →
      yWedge H ε < yVee H ε ∧
      ((H.α₁ < H.γ₁ →
          StrictMonoOn (fun ν ↦ isolaImag H ν ε) (Set.Icc (nuWedge H ε) (nuVee H ε))) ∧
        (H.γ₁ < H.α₁ →
          StrictAntiOn (fun ν ↦ isolaImag H ν ε) (Set.Icc (nuWedge H ε) (nuVee H ε)))) ∧
      Set.BijOn (fun ν ↦ isolaImag H ν ε)
        (Set.Icc (nuWedge H ε) (nuVee H ε)) (Set.Icc (yWedge H ε) (yVee H ε)) ∧
      Set.BijOn (fun ν ↦ isolaImag H ν ε)
        (Set.Ioo (nuWedge H ε) (nuVee H ε)) (Set.Ioo (yWedge H ε) (yVee H ε)) ∧
      AnalyticOnNhd ℝ (fun y ↦ nuOfY H hγα y ε) (Set.Ioo (yWedge H ε) (yVee H ε)) ∧
      (∀ y ∈ Set.Icc (yWedge H ε) (yVee H ε),
        nuOfY H hγα y ε ∈ Set.Icc (nuWedge H ε) (nuVee H ε) ∧
          isolaImag H (nuOfY H hγα y ε) ε = y) ∧
      (∀ y ∈ Set.Ioo (yWedge H ε) (yVee H ε),
        nuOfY H hγα y ε ∈ Set.Ioo (nuWedge H ε) (nuVee H ε) ∧
          isolaImag H (nuOfY H hγα y ε) ε = y) ∧
      (∀ ν ∈ Set.Icc (nuWedge H ε) (nuVee H ε), nuOfY H hγα (isolaImag H ν ε) ε = ν) := by
  obtain ⟨_, _, hbox⟩ := eventually_isola_Icc H hβ₁ hκ hγα
  filter_upwards [hbox] with ε ⟨hlt, _, _, hνbox, hybox⟩ hne
  have hwv := hlt hne
  have hcont : ContinuousOn (fun ν ↦ isolaImag H ν ε) (Icc (nuWedge H ε) (nuVee H ε)) :=
    fun ν hν ↦ (hνbox ν hν).1.continuousAt.continuousWithinAt
  have hmono_a (h : H.α₁ < H.γ₁) := strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun ν hν ↦ by
    rw [interior_Icc] at hν; nlinarith [(hνbox ν (Ioo_subset_Icc_self hν)).2.1, h]
  have hanti_a (h : H.γ₁ < H.α₁) := strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont fun ν hν ↦ by
    rw [interior_Icc] at hν; nlinarith [(hνbox ν (Ioo_subset_Icc_self hν)).2.1, h]
  have hL := left_mem_Icc.2 hwv.le; have hR := right_mem_Icc.2 hwv.le
  obtain ⟨hylt, him_Icc, hmaps_Icc, hmaps_Ioo⟩ : yWedge H ε < yVee H ε ∧
      Icc (yWedge H ε) (yVee H ε) ⊆ (fun ν ↦ isolaImag H ν ε) '' Icc (nuWedge H ε) (nuVee H ε) ∧
      MapsTo (fun ν ↦ isolaImag H ν ε)
        (Icc (nuWedge H ε) (nuVee H ε)) (Icc (yWedge H ε) (yVee H ε)) ∧
      MapsTo (fun ν ↦ isolaImag H ν ε)
        (Ioo (nuWedge H ε) (nuVee H ε)) (Ioo (yWedge H ε) (yVee H ε)) := by
    rcases lt_or_gt_of_ne (sub_ne_zero.1 hγα) with h | h
    · have ha := hanti_a h; have hae := ha hL hR hwv
      rw [yWedge_def, yVee_def, min_eq_right hae.le, max_eq_left hae.le]
      exact ⟨hae, intermediate_value_Icc' hwv.le hcont,
        fun ν hν ↦ ⟨(ha.le_iff_ge hR hν).2 hν.2, (ha.le_iff_ge hν hL).2 hν.1⟩,
        fun ν hν ↦ ⟨ha (Ioo_subset_Icc_self hν) hR hν.2, ha hL (Ioo_subset_Icc_self hν) hν.1⟩⟩
    · have hm := hmono_a h; have hme := hm hL hR hwv
      rw [yWedge_def, yVee_def, min_eq_left hme.le, max_eq_right hme.le]
      exact ⟨hme, intermediate_value_Icc hwv.le hcont,
        fun ν hν ↦ ⟨(hm.le_iff_le hL hν).2 hν.1, (hm.le_iff_le hν hR).2 hν.2⟩,
        fun ν hν ↦ ⟨hm hL (Ioo_subset_Icc_self hν) hν.1, hm (Ioo_subset_Icc_self hν) hR hν.2⟩⟩
  have hinj : InjOn (fun ν ↦ isolaImag H ν ε) (Icc (nuWedge H ε) (nuVee H ε)) :=
    (lt_or_gt_of_ne (sub_ne_zero.1 hγα)).elim
      (fun h ↦ (hanti_a h).injOn) (fun h ↦ (hmono_a h).injOn)
  have hnot : isolaImag H (nuWedge H ε) ε ∉ Ioo (yWedge H ε) (yVee H ε) ∧
      isolaImag H (nuVee H ε) ε ∉ Ioo (yWedge H ε) (yVee H ε) := by
    rw [yWedge_def, yVee_def]
    rcases le_total (isolaImag H (nuWedge H ε) ε) (isolaImag H (nuVee H ε) ε) with h | h <;>
      simp [h]
  have hsurj_Ioo : SurjOn (fun ν ↦ isolaImag H ν ε)
      (Ioo (nuWedge H ε) (nuVee H ε)) (Ioo (yWedge H ε) (yVee H ε)) := fun y hy ↦ by
    obtain ⟨ν, hν, hνeq⟩ := him_Icc (Ioo_subset_Icc_self hy); dsimp only at hνeq
    exact ⟨ν, ⟨lt_of_le_of_ne hν.1 (by rintro rfl; exact hnot.1 (hνeq ▸ hy)),
      lt_of_le_of_ne hν.2 (by rintro rfl; exact hnot.2 (hνeq ▸ hy))⟩, hνeq⟩
  exact ⟨hylt, ⟨hmono_a, hanti_a⟩, ⟨hmaps_Icc, hinj, him_Icc⟩,
    ⟨hmaps_Ioo, hinj.mono Ioo_subset_Icc_self, hsurj_Ioo⟩,
    fun y hy ↦ (hybox y (Ioo_subset_Icc_self hy)).1,
    fun y hy ↦ let ⟨ν, hν, hνeq⟩ := him_Icc hy
      ⟨by dsimp only at hνeq; rw [← hνeq, (hνbox ν hν).2.2.1]; exact hν, (hybox y hy).2.1⟩,
    fun y hy ↦ let ⟨ν, hν, hνeq⟩ := hsurj_Ioo hy
      ⟨by dsimp only at hνeq; rw [← hνeq, (hνbox ν (Ioo_subset_Icc_self hν)).2.2.1]; exact hν,
        (hybox y (Ioo_subset_Icc_self hy)).2.1⟩,
    fun ν hν ↦ (hνbox ν hν).2.2.1⟩

/-- Uniform first- and second-derivative bounds for `y ↦ ν(y, ε)` (`\label{inversionnuwrtyeps}`). -/
theorem inversionnuwrtyeps (H : InstabilityAssumptionH) (hβ₁ : H.β₁ = 0)
    (hκ : H.β₃ - H.β₂ * (T₂ H / T₁ H) ≠ 0) (hγα : H.γ₁ - H.α₁ ≠ 0) :
    ∃ C₁ > 0, ∀ᶠ ε in 𝓝 0, ∀ y ∈ Set.Icc (yWedge H ε) (yVee H ε),
      1 / |H.γ₁ - H.α₁| ≤ |deriv (fun t ↦ nuOfY H hγα t ε) y| ∧
      |deriv (fun t ↦ nuOfY H hγα t ε) y| ≤ C₁ / |H.γ₁ - H.α₁| ∧
      |iteratedDeriv 2 (fun t ↦ nuOfY H hγα t ε) y| ≤ C₁ / |H.γ₁ - H.α₁| := by
  obtain ⟨C₁, hC₁, hbox⟩ := eventually_isola_Icc H hβ₁ hκ hγα
  exact ⟨C₁, hC₁, hbox.mono fun ε ⟨_, _, _, _, hybox⟩ y hy ↦ (hybox y hy).2.2⟩

/-! ### 2. Isola Graphs, Vertical Tangent, Concavity, and Convex Region -/

/-- Real half-width `X(y, ε) = √(D(μ₀(ε) + ν(y, ε), ε)) / 2` of the instability isola
(`\label{Xdepy}`). -/
def isolaX (H : InstabilityAssumptionH) (hγα : H.γ₁ - H.α₁ ≠ 0) (y ε : ℝ) : ℝ :=
  Real.sqrt (shiftedDiscr H (nuOfY H hγα y ε, ε)) / 2

theorem isolaX_def (H : InstabilityAssumptionH) (hγα : H.γ₁ - H.α₁ ≠ 0) (y ε : ℝ) :
    isolaX H hγα y ε = Real.sqrt (shiftedDiscr H (nuOfY H hγα y ε, ε)) / 2 := by rfl

/-- Closed region encircled by the two symmetric graphs `(±X(y, ε), y)` (`\label{2graphs}`). -/
def isolaRegion (H : InstabilityAssumptionH) (hγα : H.γ₁ - H.α₁ ≠ 0) (ε : ℝ) : Set ℂ :=
  {z : ℂ | z.im ∈ Set.Icc (yWedge H ε) (yVee H ε) ∧ |z.re| ≤ isolaX H hγα z.im ε}

theorem isolaRegion_def (H : InstabilityAssumptionH) (hγα : H.γ₁ - H.α₁ ≠ 0) (ε : ℝ) :
    isolaRegion H hγα ε =
      {z : ℂ | z.im ∈ Set.Icc (yWedge H ε) (yVee H ε) ∧ |z.re| ≤ isolaX H hγα z.im ε} := by rfl

/-- Graph parametrization `(±X(y, ε), y)` of the unstable eigenvalues (`\label{2graphs}`,
`\label{Xdepy}`). -/
theorem isola_graphs (H : InstabilityAssumptionH) (hβ₁ : H.β₁ = 0)
    (hκ : H.β₃ - H.β₂ * (T₂ H / T₁ H) ≠ 0) (hγα : H.γ₁ - H.α₁ ≠ 0) :
    ∀ᶠ ε in 𝓝 0, ε ≠ 0 →
      yWedge H ε < yVee H ε ∧
      ContinuousOn (fun y ↦ isolaX H hγα y ε) (Set.Icc (yWedge H ε) (yVee H ε)) ∧
      AnalyticOnNhd ℝ (fun y ↦ isolaX H hγα y ε) (Set.Ioo (yWedge H ε) (yVee H ε)) ∧
      (∀ y ∈ Set.Ioo (yWedge H ε) (yVee H ε),
        0 < shiftedDiscr H (nuOfY H hγα y ε, ε) ∧
        0 < isolaX H hγα y ε ∧
        eigPlus H (mu0Fun H ε + nuOfY H hγα y ε) ε =
          (isolaX H hγα y ε : ℂ) + Complex.I * (y : ℂ) ∧
        eigMinus H (mu0Fun H ε + nuOfY H hγα y ε) ε =
          -(isolaX H hγα y ε : ℂ) + Complex.I * (y : ℂ)) ∧
      (∀ y : ℝ, y = yWedge H ε ∨ y = yVee H ε →
        shiftedDiscr H (nuOfY H hγα y ε, ε) = 0 ∧
        isolaX H hγα y ε = 0 ∧
        eigPlus H (mu0Fun H ε + nuOfY H hγα y ε) ε = Complex.I * (y : ℂ) ∧
        eigMinus H (mu0Fun H ε + nuOfY H hγα y ε) ε = Complex.I * (y : ℂ)) := by
  obtain ⟨_, _, hbox⟩ := eventually_isola_Icc H hβ₁ hκ hγα
  obtain ⟨_, _, ε_e, hε_e, heig⟩ := degenerate_eigenvalues H hβ₁ hκ
  filter_upwards [hbox, isolaImag_diffeo H hβ₁ hκ hγα, Metric.ball_mem_nhds (0 : ℝ) hε_e] with
    ε ⟨hlt, hDw, hDv, hνbox, hybox⟩ hdiffeo hball_e hne
  obtain ⟨hylt, _, _, _, _, hinv_Icc, hinv_Ioo, hleft_Icc⟩ := hdiffeo hne
  have ha_of_mem {y : ℝ} (hy : y ∈ Icc (yWedge H ε) (yVee H ε)) :
      AnalyticAt ℝ (fun t ↦ shiftedDiscr H (nuOfY H hγα t ε, ε)) y :=
    (hνbox _ (hinv_Icc y hy).1).2.2.2.1.comp_of_eq ((hybox y hy).1.prod analyticAt_const) rfl
  have hint : ∀ y ∈ Ioo (yWedge H ε) (yVee H ε),
      0 < shiftedDiscr H (nuOfY H hγα y ε, ε) ∧ 0 < isolaX H hγα y ε ∧
      eigPlus H (mu0Fun H ε + nuOfY H hγα y ε) ε =
        (isolaX H hγα y ε : ℂ) + Complex.I * (y : ℂ) ∧
      eigMinus H (mu0Fun H ε + nuOfY H hγα y ε) ε =
        -(isolaX H hγα y ε : ℂ) + Complex.I * (y : ℂ) := fun y hy ↦ by
    obtain ⟨hν_in, him_eq⟩ := hinv_Ioo y hy
    have he := (heig ε (abs_lt_of_mem_ball hball_e)).2.2.1 (nuOfY H hγα y ε) hν_in
    have hS : sumS H (mu0Fun H ε + nuOfY H hγα y ε) ε = 2 * y := by
      have h := congrArg (2 * ·) him_eq; rw [isolaImag_def] at h; linarith
    have hDpos : 0 < shiftedDiscr H (nuOfY H hγα y ε, ε) := by simpa [shiftedDiscr_def] using he.1
    refine ⟨hDpos, by rw [isolaX_def]; exact half_pos (Real.sqrt_pos.2 hDpos), ?_, ?_⟩
    · rw [he.2.2.2.1, hS, isolaX_def, shiftedDiscr_def]; push_cast; ring
    · rw [he.2.2.2.2, hS, isolaX_def, shiftedDiscr_def]; push_cast; ring
  refine ⟨hylt, fun y hy ↦ ((Real.continuous_sqrt.continuousAt.comp
      (ha_of_mem hy).continuousAt).div_const 2).congr
      (.of_forall fun t ↦ (isolaX_def H hγα t ε).symm) |>.continuousWithinAt,
    fun y hy ↦ (((analyticAt_sqrt_of_pos (hint y hy).1).comp_of_eq
      (ha_of_mem (Ioo_subset_Icc_self hy)) rfl).div_const (c := 2)).congr
      (.of_forall fun t ↦ (isolaX_def H hγα t ε).symm),
    hint, fun y hy_or ↦ ?_⟩
  have hy_mem : y ∈ Icc (yWedge H ε) (yVee H ε) := by rcases hy_or with rfl | rfl <;> simp [hylt.le]
  have hD0 : shiftedDiscr H (nuOfY H hγα y ε, ε) = 0 := by
    rcases nuOfY_at_yEndpoint (hlt hne).le hleft_Icc hy_or with h | h <;> rw [h] <;>
      [exact hDw; exact hDv]
  have hS : sumS H (mu0Fun H ε + nuOfY H hγα y ε) ε / 2 = y := by
    rw [← isolaImag_def, (hinv_Icc y hy_mem).2]
  have hD_raw : discrD H (mu0Fun H ε + nuOfY H hγα y ε) ε = 0 := by
    simpa [shiftedDiscr_def] using hD0
  exact ⟨hD0, by simp [isolaX_def, hD0], by simp [eigPlus_def, hD_raw, hS],
    by simp [eigMinus_def, hD_raw, hS]⟩

private lemma hasDerivAt_comp_nuOfY {H : InstabilityAssumptionH} {hγα : H.γ₁ - H.α₁ ≠ 0}
    {F : ℝ × ℝ → ℝ} {y ε : ℝ} (hF : AnalyticAt ℝ F (nuOfY H hγα y ε, ε))
    (hg : HasDerivAt (fun t ↦ nuOfY H hγα t ε) (deriv (fun t ↦ nuOfY H hγα t ε) y) y) :
    HasDerivAt (fun t ↦ F (nuOfY H hγα t ε, ε))
      (fderiv ℝ F (nuOfY H hγα y ε, ε) (1, 0) * deriv (fun t ↦ nuOfY H hγα t ε) y) y := by
  have hcomp := hF.differentiableAt.hasFDerivAt.comp_hasDerivAt y (hg.prodMk (hasDerivAt_const y ε))
  rwa [show (deriv (fun t ↦ nuOfY H hγα t ε) y, (0 : ℝ)) =
      deriv (fun t ↦ nuOfY H hγα t ε) y • ((1, 0) : ℝ × ℝ) by ext <;> simp,
    map_smul, smul_eq_mul, mul_comm] at hcomp

/-- Derivative formula `∂_y X(y, ε)` on `(y_∧(ε), y_∨(ε))` (`\label{upblowing}`). -/
theorem deriv_isolaX (H : InstabilityAssumptionH) (hβ₁ : H.β₁ = 0)
    (hκ : H.β₃ - H.β₂ * (T₂ H / T₁ H) ≠ 0) (hγα : H.γ₁ - H.α₁ ≠ 0) :
    ∀ᶠ ε in 𝓝 0, ε ≠ 0 → ∀ y ∈ Set.Ioo (yWedge H ε) (yVee H ε),
      HasDerivAt (fun t ↦ isolaX H hγα t ε)
        (shiftedDiscr1 H (nuOfY H hγα y ε, ε) * deriv (fun t ↦ nuOfY H hγα t ε) y /
          (4 * Real.sqrt (shiftedDiscr H (nuOfY H hγα y ε, ε)))) y := by
  obtain ⟨_, _, hbox⟩ := eventually_isola_Icc H hβ₁ hκ hγα
  filter_upwards [hbox, isolaImag_diffeo H hβ₁ hκ hγα, isola_graphs H hβ₁ hκ hγα] with
    ε ⟨_, _, _, hνbox, hybox⟩ hdiffeo hgraphs hne y hy
  have hD_y : HasDerivAt (fun t ↦ shiftedDiscr H (nuOfY H hγα t ε, ε))
      (shiftedDiscr1 H (nuOfY H hγα y ε, ε) * deriv (fun t ↦ nuOfY H hγα t ε) y) y := by
    rw [shiftedDiscr1_def]
    exact hasDerivAt_comp_nuOfY
      (hνbox _ ((hdiffeo hne).2.2.2.2.2.1 y (Ioo_subset_Icc_self hy)).1).2.2.2.1
      (hybox y (Ioo_subset_Icc_self hy)).1.differentiableAt.hasDerivAt
  convert ((Real.hasDerivAt_sqrt ((hgraphs hne).2.2.2.1 y hy).1.ne').comp y hD_y).div_const 2
    using 1; · ext t; simp [isolaX_def]
  · ring

/-- Vertical tangent (orthogonal intersection with the imaginary axis) at both endpoints
`y_∧(ε)` and `y_∨(ε)` (`\label{upblowing}`). -/
theorem isolaX_vertical_tangent (H : InstabilityAssumptionH) (hβ₁ : H.β₁ = 0)
    (hκ : H.β₃ - H.β₂ * (T₂ H / T₁ H) ≠ 0) (hγα : H.γ₁ - H.α₁ ≠ 0) :
    ∀ᶠ ε in 𝓝 0, ε ≠ 0 →
      Tendsto (fun y ↦ |deriv (fun t ↦ isolaX H hγα t ε) y|) (𝓝[>] (yWedge H ε)) atTop ∧
      Tendsto (fun y ↦ |deriv (fun t ↦ isolaX H hγα t ε) y|) (𝓝[<] (yVee H ε)) atTop := by
  obtain ⟨_, _, hbox⟩ := eventually_isola_Icc H hβ₁ hκ hγα
  obtain ⟨δ_c, hδ_c, ε_c, hε_c, hconc⟩ := concavity_box_shiftedDiscr H
  obtain ⟨_, _, hmax_re⟩ := degenerate_max_re H hβ₁ hκ
  filter_upwards [hbox, isolaImag_diffeo H hβ₁ hκ hγα, isola_graphs H hβ₁ hκ hγα,
    deriv_isolaX H hβ₁ hκ hγα, hmax_re, (nuReFun_spec H).2.2,
    eventually_abs_nuWedge_nuVee_lt H hδ_c, Metric.ball_mem_nhds (0 : ℝ) hε_c] with
    ε ⟨hlt, _, _, hνbox, hybox⟩ hdiffeo hgraphs hderX hmax hder0 hnwv hεc hne
  obtain ⟨hylt, _, _, _, _, hinv_Icc, _, hleft_Icc⟩ := hdiffeo hne
  obtain ⟨_, _, _, hint, hend⟩ := hgraphs hne
  have hνr_in := (hmax hne).1; have hnw_c := abs_lt.1 hnwv.1; have hnv_c := abs_lt.1 hnwv.2
  have hνr_c : nuReFun H ε ∈ Ioo (-δ_c) δ_c :=
    ⟨by linarith [hnw_c.1, hνr_in.1], by linarith [hnv_c.2, hνr_in.2]⟩
  have hconc_ε := hconc ε (abs_lt_of_mem_ball hεc)
  have hD1_w : 0 < shiftedDiscr1 H (nuWedge H ε, ε) := by
    have h := hconc_ε.2.2 hnw_c hνr_c hνr_in.1; dsimp only at h; rwa [hder0] at h
  have hD1_v : shiftedDiscr1 H (nuVee H ε, ε) < 0 := by
    have h := hconc_ε.2.2 hνr_c hnv_c hνr_in.2; dsimp only at h; rwa [hder0] at h
  have blow_at {y₀ : ℝ} (hy₀ : y₀ = yWedge H ε ∨ y₀ = yVee H ε) {l : Filter ℝ}
      (hl_Ioo : ∀ᶠ y in l, y ∈ Ioo (yWedge H ε) (yVee H ε)) (hl_tend : Tendsto id l (𝓝 y₀)) :
      Tendsto (fun y ↦ |deriv (fun t ↦ isolaX H hγα t ε) y|) l atTop := by
    have hy₀_mem : y₀ ∈ Icc (yWedge H ε) (yVee H ε) := by
      rcases hy₀ with rfl | rfl <;> simp [hylt.le]
    have hν₀ := (hinv_Icc y₀ hy₀_mem).1; have ha_nu := (hybox y₀ hy₀_mem).1
    have hc_D : ContinuousAt (fun y ↦ shiftedDiscr H (nuOfY H hγα y ε, ε)) y₀ :=
      (hνbox _ hν₀).2.2.2.1.continuousAt.comp_of_eq
        (ha_nu.continuousAt.prodMk continuousAt_const) rfl
    have hc_D1 : ContinuousAt (fun y ↦ shiftedDiscr1 H (nuOfY H hγα y ε, ε)) y₀ :=
      (hνbox _ hν₀).2.2.2.2.continuousAt.comp_of_eq
        (ha_nu.continuousAt.prodMk continuousAt_const) rfl
    have hD1_nz : shiftedDiscr1 H (nuOfY H hγα y₀ ε, ε) ≠ 0 := by
      rcases nuOfY_at_yEndpoint (hlt hne).le hleft_Icc hy₀ with h | h <;> rw [h] <;>
        [exact hD1_w.ne'; exact hD1_v.ne]
    have hν'_ne : deriv (fun t ↦ nuOfY H hγα t ε) y₀ ≠ 0 :=
      abs_pos.1 ((div_pos one_pos (abs_pos.2 hγα)).trans_le (hybox y₀ hy₀_mem).2.2.1)
    have ht_den : Tendsto (fun y ↦ 4 * Real.sqrt (shiftedDiscr H (nuOfY H hγα y ε, ε))) l
        (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨by
      have h0 : 4 * Real.sqrt (shiftedDiscr H (nuOfY H hγα y₀ ε, ε)) = 0 := by
        rw [(hend y₀ hy₀).1, Real.sqrt_zero, mul_zero]
      simpa [h0] using (tendsto_const_nhds (x := (4 : ℝ))).mul
        ((Real.continuous_sqrt.continuousAt.comp hc_D).tendsto.comp hl_tend),
      hl_Ioo.mono fun y hy ↦ mul_pos (by norm_num) (Real.sqrt_pos.2 (hint y hy).1)⟩
    refine (((continuous_abs.continuousAt.comp (hc_D1.mul ha_nu.deriv.continuousAt)).tendsto.comp
      hl_tend).pos_mul_atTop (abs_pos.2 (mul_ne_zero hD1_nz hν'_ne))
      (tendsto_inv_nhdsGT_zero.comp ht_den)).congr' (hl_Ioo.mono fun y hy ↦ ?_)
    simp only [Function.comp_apply, Pi.mul_apply, id_eq]
    rw [(hderX hne y hy).deriv, abs_div, abs_of_pos (mul_pos (by norm_num)
      (Real.sqrt_pos.2 (hint y hy).1)), div_eq_mul_inv]
  exact ⟨blow_at (Or.inl rfl)
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hylt)))
      continuousWithinAt_id.tendsto,
    blow_at (Or.inr rfl)
      (Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hylt)) self_mem_nhdsWithin)
      continuousWithinAt_id.tendsto⟩

/-- Discriminant derivative bounds along `[ν_∧(ε), ν_∨(ε)]` (`\label{estimatesdiscri}`). -/
theorem estimatesdiscri (H : InstabilityAssumptionH) (hβ₁ : H.β₁ = 0)
    (hκ : H.β₃ - H.β₂ * (T₂ H / T₁ H) ≠ 0) :
    ∀ᶠ ε in 𝓝 0, ∀ ν ∈ Set.Icc (nuWedge H ε) (nuVee H ε),
      shiftedDiscr2 H (ν, ε) ≤ -T₁ H ^ 2 ∧
      |shiftedDiscr1 H (ν, ε)| ≤ 8 * |T₁ H * (H.β₃ - H.β₂ * (T₂ H / T₁ H))| * ε ^ 4 := by
  let κ : ℝ := H.β₃ - H.β₂ * (T₂ H / T₁ H)
  obtain ⟨δ_c, hδ_c, ε_c, hε_c, hconc⟩ := concavity_box_shiftedDiscr H
  rcases (IsAnalyticBigO1_def _ _).1 (expnuends_sub H hβ₁).1 with ⟨_, Cp, _, hbd_p⟩
  rcases (IsAnalyticBigO1_def _ _).1 (expnuends_sub H hβ₁).2 with ⟨_, Cm, _, hbd_m⟩
  have hνr6 : IsAnalyticBigO1 (nuReFun H) 6 :=
    (((nuReFun_exp H hβ₁).mono (by decide)).add
      ((pow_bigO1 6).const_mul (4 * (H.β₂ / T₁ H ^ 2) * κ))).congr (.of_forall fun ε ↦ by ring)
  rcases (IsAnalyticBigO1_def _ _).1 hνr6 with ⟨_, Cr, _, hbd_r⟩
  have hD2_0 : |shiftedDiscr2 H 0| < 3 * T₁ H ^ 2 := by
    rw [(shiftedDiscr_jet_zero H).2.2, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0),
      abs_of_pos (sq_pos_of_pos (T₁_pos H))]; linarith [sq_pos_of_pos (T₁_pos H)]
  obtain ⟨ρ_2, hρ_2, hD2_ball⟩ := Metric.eventually_nhds_iff_ball.1
    ((continuous_abs.continuousAt.comp (analyticAt_shiftedDiscr2 H).continuousAt).eventually
      (Iio_mem_nhds hD2_0))
  set c_end : ℝ := |κ| / T₁ H; have hc_end : 0 < c_end := div_pos (abs_pos.2 hκ) (T₁_pos H)
  have hsm_lt (C : ℝ) (k : ℕ) (hk : 0 < k) (b : ℝ) (hb : 0 < b) :
      ∀ᶠ ε : ℝ in 𝓝 0, C * |ε| ^ k ≤ b :=
    ((by fun_prop : ContinuousAt (fun ε : ℝ ↦ C * |ε| ^ k) 0).tendsto.eventually
      (Iio_mem_nhds (by simp [hk.ne', hb]))).mono fun _ h ↦ h.le
  obtain ⟨_, _, hmax_re⟩ := degenerate_max_re H hβ₁ hκ
  have h_ord_r : ∀ᶠ ε in 𝓝 0, nuReFun H ε ∈ Set.Icc (nuWedge H ε) (nuVee H ε) :=
    hmax_re.mono fun ε h ↦ by
      by_cases h0 : ε = 0
      · subst h0; simp [nuReFun_zero H, nuWedge_def, nuVee_def, nuPlusFun_def, nuMinusFun_def,
          muPlusFun_zero H, muMinusFun_zero H, mu0Fun_zero H]
      · exact Ioo_subset_Icc_self (h h0).1
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hε_c hρ_2),
    eventually_abs_nuWedge_nuVee_lt H (lt_min hδ_c hρ_2), hbd_p, hbd_m, hbd_r,
    hsm_lt Cp 1 one_pos (c_end / 2) (half_pos hc_end),
    hsm_lt Cm 1 one_pos (c_end / 2) (half_pos hc_end),
    hsm_lt Cr 2 two_pos (c_end / 6) (div_pos hc_end (by norm_num)),
    (nuReFun_spec H).2.2, h_ord_r] with
    ε hball_ε hnwv hbp hbm hbr hsp hsm hsr hder0 hνr_in ν hν
  have hε_lt := abs_lt_of_mem_ball hball_ε
  have hconc_ε := (hconc ε (hε_lt.trans_le (min_le_left _ _))).2.1
  refine ⟨(hconc_ε ν ((abs_lt_of_mem_Icc hnwv.1 hnwv.2 hν).trans_le (min_le_left _ _))).2.2, ?_⟩
  rw [Real.norm_eq_abs] at hbp hbm hbr
  have habs4 : |ε| ^ 4 = ε ^ 4 := (abs_pow ε 4).symm.trans (abs_of_nonneg (by positivity))
  have hc_abs : |2 / T₁ H * κ * ε ^ 4| = 2 * c_end * ε ^ 4 := by
    rw [abs_mul, abs_mul, abs_div, abs_two, abs_of_pos (T₁_pos H),
      abs_of_nonneg (by positivity : 0 ≤ ε ^ 4)]; simp only [c_end]; ring
  have h_tri (f c M : ℝ) (hbd : |f - c| ≤ M * |ε| ^ 5) (hM : M * |ε| ^ 1 ≤ c_end / 2)
      (hc : |c| = 2 * c_end * ε ^ 4) : |f| ≤ 5 / 2 * c_end * ε ^ 4 := by
    have h5 : M * |ε| ^ 5 ≤ c_end / 2 * ε ^ 4 := by
      have := mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ ε ^ 4)
      rwa [show M * |ε| ^ 5 = M * |ε| ^ 1 * ε ^ 4 by rw [pow_one, pow_succ', habs4]; ring]
    have hsum := (abs_add_le (f - c) c).trans (add_le_add (hbd.trans h5) hc.le)
    rw [sub_add_cancel] at hsum; linarith
  have hp_le := h_tri (nuPlusFun H ε) (-(2 / T₁ H) * κ * ε ^ 4) Cp
    (by rw [nuPlusFun_def]; simpa [κ] using hbp) hsp
    (by rw [show -(2 / T₁ H) * κ * ε ^ 4 = -(2 / T₁ H * κ * ε ^ 4) by ring, abs_neg, hc_abs])
  have hm_le := h_tri (nuMinusFun H ε) (2 / T₁ H * κ * ε ^ 4) Cm
    (by rw [nuMinusFun_def]; simpa [κ] using hbm) hsm hc_abs
  have hν_le : |ν| ≤ 5 / 2 * c_end * ε ^ 4 := by
    rw [nuWedge_def, nuVee_def] at hν
    have hlu := abs_le.1 hp_le; have hru := abs_le.1 hm_le
    exact abs_le.2 ⟨(le_min hlu.1 hru.1).trans hν.1, hν.2.trans (max_le hlu.2 hru.2)⟩
  have hνr_le : |nuReFun H ε| ≤ c_end / 6 * ε ^ 4 := by
    have := mul_le_mul_of_nonneg_right hsr (by positivity : 0 ≤ ε ^ 4)
    rw [show (6 : ℕ) = 2 + 4 from rfl, pow_add, habs4] at hbr; linarith
  have hsub : |shiftedDiscr1 H (ν, ε)| ≤ 3 * T₁ H ^ 2 * |ν - nuReFun H ε| := by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun x ↦ shiftedDiscr1 H (x, ε))
      (fun x hx ↦ (hconc_ε x ((abs_lt_of_mem_Icc hnwv.1 hnwv.2 hx).trans_le
        (min_le_left _ _))).2.1.differentiableAt)
      (fun x hx ↦ by
        have hx_abs := abs_lt_of_mem_Icc hnwv.1 hnwv.2 hx
        rw [(hconc_ε x (hx_abs.trans_le (min_le_left _ _))).2.1.deriv]
        simpa [Real.norm_eq_abs] using (mem_Iio.1 (hD2_ball _ (mem_ball_zero_prod
          (hx_abs.trans_le (min_le_right _ _)) (hε_lt.trans_le (min_le_right _ _))))).le)
      (convex_Icc _ _) hνr_in hν
    simpa [Real.norm_eq_abs, hder0] using hmv
  calc |shiftedDiscr1 H (ν, ε)|
      ≤ 3 * T₁ H ^ 2 * (8 / 3 * c_end * ε ^ 4) := hsub.trans <| mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (by linarith [add_le_add hν_le hνr_le])) (by positivity)
    _ = 8 * |T₁ H * κ| * ε ^ 4 := by
        simp only [c_end, abs_mul, abs_of_pos (T₁_pos H)]; field_simp [(T₁_pos H).ne']

/-- Second derivative formula and strict negativity `∂_{yy} X(y, ε) < 0` on `(y_∧(ε), y_∨(ε))`
(`concavesso`, `convecavo`). -/
theorem iteratedDeriv2_isolaX (H : InstabilityAssumptionH) (hβ₁ : H.β₁ = 0)
    (hκ : H.β₃ - H.β₂ * (T₂ H / T₁ H) ≠ 0) (hγα : H.γ₁ - H.α₁ ≠ 0) :
    ∀ᶠ ε in 𝓝 0, ε ≠ 0 → ∀ y ∈ Set.Ioo (yWedge H ε) (yVee H ε),
      (let D := shiftedDiscr H (nuOfY H hγα y ε, ε)
       let D1 := shiftedDiscr1 H (nuOfY H hγα y ε, ε)
       let D2 := shiftedDiscr2 H (nuOfY H hγα y ε, ε)
       let ν' := deriv (fun t ↦ nuOfY H hγα t ε) y
       let ν'' := iteratedDeriv 2 (fun t ↦ nuOfY H hγα t ε) y
       iteratedDeriv 2 (fun t ↦ isolaX H hγα t ε) y =
         (2 * (D2 * ν' ^ 2 + D1 * ν'') * D - (D1 * ν') ^ 2) / (8 * D * Real.sqrt D)) ∧
      iteratedDeriv 2 (fun t ↦ isolaX H hγα t ε) y < 0 := by
  let κ : ℝ := H.β₃ - H.β₂ * (T₂ H / T₁ H)
  obtain ⟨C₁, _, hbox⟩ := eventually_isola_Icc H hβ₁ hκ hγα
  have hε_small : ∀ᶠ ε : ℝ in 𝓝 0,
      8 * |T₁ H * κ| * ε ^ 4 * (C₁ / |H.γ₁ - H.α₁|) < T₁ H ^ 2 / (H.γ₁ - H.α₁) ^ 2 :=
    ((by fun_prop : ContinuousAt (fun ε : ℝ ↦
        8 * |T₁ H * κ| * ε ^ 4 * (C₁ / |H.γ₁ - H.α₁|)) 0).tendsto.eventually <|
      Iio_mem_nhds (by simpa using div_pos (sq_pos_of_pos (T₁_pos H)) (sq_pos_of_ne_zero hγα)))
  filter_upwards [hbox, isolaImag_diffeo H hβ₁ hκ hγα, isola_graphs H hβ₁ hκ hγα,
    deriv_isolaX H hβ₁ hκ hγα, estimatesdiscri H hβ₁ hκ, hε_small] with
    ε ⟨_, _, _, hνbox, hybox⟩ hdiffeo hgraphs hderX hest hsm_ε hne y hy
  have hy_Icc := Ioo_subset_Icc_self hy; have hν_Icc := ((hdiffeo hne).2.2.2.2.2.1 y hy_Icc).1
  have hg_a := (hybox y hy_Icc).1; have hg1 := hg_a.differentiableAt.hasDerivAt
  have hg2 : HasDerivAt (deriv (fun t ↦ nuOfY H hγα t ε))
      (iteratedDeriv 2 (fun t ↦ nuOfY H hγα t ε) y) y := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hg_a.deriv.differentiableAt.hasDerivAt
  have hD1_y : HasDerivAt (fun t ↦ shiftedDiscr1 H (nuOfY H hγα t ε, ε))
      (shiftedDiscr2 H (nuOfY H hγα y ε, ε) * deriv (fun t ↦ nuOfY H hγα t ε) y) y := by
    rw [shiftedDiscr2_def]; exact hasDerivAt_comp_nuOfY (hνbox _ hν_Icc).2.2.2.2 hg1
  have hD_y : HasDerivAt (fun t ↦ shiftedDiscr H (nuOfY H hγα t ε, ε))
      (shiftedDiscr1 H (nuOfY H hγα y ε, ε) * deriv (fun t ↦ nuOfY H hγα t ε) y) y := by
    rw [shiftedDiscr1_def]; exact hasDerivAt_comp_nuOfY (hνbox _ hν_Icc).2.2.2.1 hg1
  have hDpos := ((hgraphs hne).2.2.2.1 y hy).1
  have hsq : HasDerivAt (fun t ↦ 4 * Real.sqrt (shiftedDiscr H (nuOfY H hγα t ε, ε)))
      (4 * (1 / (2 * Real.sqrt (shiftedDiscr H (nuOfY H hγα y ε, ε))) *
        (shiftedDiscr1 H (nuOfY H hγα y ε, ε) * deriv (fun t ↦ nuOfY H hγα t ε) y))) y := by
    simpa only [Function.comp_def] using ((Real.hasDerivAt_sqrt hDpos.ne').comp y hD_y).const_mul 4
  have hquot := (hD1_y.mul hg2).div hsq (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 hDpos).ne')
  have hev_der : deriv (fun t ↦ isolaX H hγα t ε) =ᶠ[𝓝 y] fun t ↦
      shiftedDiscr1 H (nuOfY H hγα t ε, ε) * deriv (fun t ↦ nuOfY H hγα t ε) t /
        (4 * Real.sqrt (shiftedDiscr H (nuOfY H hγα t ε, ε))) :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hy) fun t ht ↦ (hderX hne t ht).deriv
  set D := shiftedDiscr H (nuOfY H hγα y ε, ε); set D1 := shiftedDiscr1 H (nuOfY H hγα y ε, ε)
  set D2 := shiftedDiscr2 H (nuOfY H hγα y ε, ε); set ν' := deriv (fun t ↦ nuOfY H hγα t ε) y
  set ν'' := iteratedDeriv 2 (fun t ↦ nuOfY H hγα t ε) y
  have hform : iteratedDeriv 2 (fun t ↦ isolaX H hγα t ε) y =
      (2 * (D2 * ν' ^ 2 + D1 * ν'') * D - (D1 * ν') ^ 2) / (8 * D * Real.sqrt D) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev_der.deriv_eq]
    change deriv (((fun t ↦ shiftedDiscr1 H (nuOfY H hγα t ε, ε)) * deriv fun t ↦ nuOfY H hγα t ε) /
      fun t ↦ 4 * Real.sqrt (shiftedDiscr H (nuOfY H hγα t ε, ε))) y = _
    rw [hquot.deriv]; simp only [Pi.mul_apply]
    field_simp [hDpos.ne', (Real.sqrt_pos.2 hDpos).ne']; rw [Real.sq_sqrt hDpos.le]; ring
  have ⟨hD2_le, hD1_abs⟩ := hest _ hν_Icc; have ⟨hlo, _, h2hi⟩ := (hybox y hy_Icc).2.2
  have hν'sq : 1 / (H.γ₁ - H.α₁) ^ 2 ≤ ν' ^ 2 := by
    have hsq' := pow_le_pow_left₀ (by positivity) hlo 2
    rwa [div_pow, one_pow, sq_abs, sq_abs] at hsq'
  have hterm1 : D2 * ν' ^ 2 ≤ -(T₁ H ^ 2 / (H.γ₁ - H.α₁) ^ 2) := by
    linarith [mul_le_mul_of_nonneg_right hD2_le (sq_nonneg ν'),
      mul_le_mul_of_nonpos_left hν'sq (neg_nonpos.2 (sq_nonneg (T₁ H))),
      show -T₁ H ^ 2 * (1 / (H.γ₁ - H.α₁) ^ 2) = -(T₁ H ^ 2 / (H.γ₁ - H.α₁) ^ 2) by ring]
  have hterm2 : D1 * ν'' ≤ 8 * |T₁ H * κ| * ε ^ 4 * (C₁ / |H.γ₁ - H.α₁|) :=
    (le_abs_self (D1 * ν'')).trans <| (abs_mul D1 ν'').symm ▸
      mul_le_mul hD1_abs h2hi (abs_nonneg _) (by positivity)
  have hA_neg : D2 * ν' ^ 2 + D1 * ν'' < 0 := by dsimp only [κ] at hsm_ε hterm2; linarith
  exact ⟨hform, hform ▸ div_neg_of_neg_of_pos (by nlinarith [sq_nonneg (D1 * ν')])
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hDpos) (Real.sqrt_pos.2 hDpos))⟩

/-- Strict concavity of `y ↦ X(y, ε)` on `[y_∧(ε), y_∨(ε)]` (`\label{concavesso}`,
`\label{convecavo}`). -/
theorem strictConcaveOn_isolaX (H : InstabilityAssumptionH) (hβ₁ : H.β₁ = 0)
    (hκ : H.β₃ - H.β₂ * (T₂ H / T₁ H) ≠ 0) (hγα : H.γ₁ - H.α₁ ≠ 0) :
    ∀ᶠ ε in 𝓝 0, ε ≠ 0 →
      StrictConcaveOn ℝ (Set.Icc (yWedge H ε) (yVee H ε)) (fun y ↦ isolaX H hγα y ε) := by
  filter_upwards [isola_graphs H hβ₁ hκ hγα, iteratedDeriv2_isolaX H hβ₁ hκ hγα] with
    ε hg hder2 hne
  refine strictConcaveOn_of_deriv2_neg (convex_Icc _ _) (hg hne).2.1 fun y hy ↦ ?_
  rw [interior_Icc] at hy; rw [← iteratedDeriv_eq_iterate]; exact (hder2 hne y hy).2

/-- Concavity of `y ↦ X(y, ε)` on `[y_∧(ε), y_∨(ε)]`. -/
theorem concaveOn_isolaX (H : InstabilityAssumptionH) (hβ₁ : H.β₁ = 0)
    (hκ : H.β₃ - H.β₂ * (T₂ H / T₁ H) ≠ 0) (hγα : H.γ₁ - H.α₁ ≠ 0) :
    ∀ᶠ ε in 𝓝 0, ε ≠ 0 →
      ConcaveOn ℝ (Set.Icc (yWedge H ε) (yVee H ε)) (fun y ↦ isolaX H hγα y ε) :=
  (strictConcaveOn_isolaX H hβ₁ hκ hγα).mono fun _ h hne ↦ (h hne).concaveOn

/-- Convexity of the encircled isola region and membership of both eigenvalue branches
(`(Isola)`). -/
theorem convex_isolaRegion (H : InstabilityAssumptionH) (hβ₁ : H.β₁ = 0)
    (hκ : H.β₃ - H.β₂ * (T₂ H / T₁ H) ≠ 0) (hγα : H.γ₁ - H.α₁ ≠ 0) :
    ∀ᶠ ε in 𝓝 0, ε ≠ 0 → Convex ℝ (isolaRegion H hγα ε) ∧
      ∀ ν ∈ Set.Icc (nuWedge H ε) (nuVee H ε),
        eigPlus H (mu0Fun H ε + ν) ε ∈ isolaRegion H hγα ε ∧
        eigMinus H (mu0Fun H ε + ν) ε ∈ isolaRegion H hγα ε := by
  filter_upwards [concaveOn_isolaX H hβ₁ hκ hγα, isolaImag_diffeo H hβ₁ hκ hγα,
    isola_graphs H hβ₁ hκ hγα] with ε hconc hdiffeo hgraphs hne
  refine ⟨fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_, fun ν hν ↦ ?_⟩
  · rw [isolaRegion_def] at hz₁ hz₂ ⊢; simp only [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
    refine ⟨by simpa using (convex_Icc _ _) hz₁.1 hz₂.1 ha hb hab, ?_⟩
    calc |(a • z₁ + b • z₂).re| ≤ a * |z₁.re| + b * |z₂.re| := by
          simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
            abs_add_le (a * z₁.re) (b * z₂.re)
      _ ≤ a * isolaX H hγα z₁.im ε + b * isolaX H hγα z₂.im ε :=
          add_le_add (mul_le_mul_of_nonneg_left hz₁.2 ha) (mul_le_mul_of_nonneg_left hz₂.2 hb)
      _ ≤ isolaX H hγα (a • z₁ + b • z₂).im ε := by simpa using (hconc hne).2 hz₁.1 hz₂.1 ha hb hab
  · obtain ⟨_, _, hbij_Icc, _, _, _, _, hleft⟩ := hdiffeo hne
    obtain ⟨_, _, _, hint, hend⟩ := hgraphs hne
    set y := isolaImag H ν ε; have hy_Icc := hbij_Icc.mapsTo hν; have hν_eq := hleft ν hν
    have hpm : eigPlus H (mu0Fun H ε + ν) ε = (isolaX H hγα y ε : ℂ) + Complex.I * (y : ℂ) ∧
        eigMinus H (mu0Fun H ε + ν) ε = -(isolaX H hγα y ε : ℂ) + Complex.I * (y : ℂ) := by
      by_cases hy_end : y = yWedge H ε ∨ y = yVee H ε
      · have ⟨_, hX0, hep, hem⟩ := hend y hy_end; simp [hν_eq ▸ hep, hν_eq ▸ hem, hX0]
      · push Not at hy_end
        have ⟨_, _, hep, hem⟩ := hint y
          ⟨lt_of_le_of_ne hy_Icc.1 hy_end.1.symm, lt_of_le_of_ne hy_Icc.2 hy_end.2⟩
        exact ⟨hν_eq ▸ hep, hν_eq ▸ hem⟩
    have hXnn : 0 ≤ isolaX H hγα y ε := by rw [isolaX_def]; positivity
    rw [isolaRegion_def]
    exact ⟨⟨by simpa [hpm.1] using hy_Icc, by simp [hpm.1, abs_of_nonneg hXnn]⟩,
      ⟨by simpa [hpm.2] using hy_Icc, by simp [hpm.2, abs_of_nonneg hXnn]⟩⟩

/-! ### 3. Hadamard Truncation Bridge (`truncation`) and Approximating Ellipse -/

/-- Two-step Hadamard decomposition of `S(μ₀(ε) + ν, ε)` around `ν = 0`
(`\label{degenerateexpS}`). -/
theorem sumS_hadamard_two (H : InstabilityAssumptionH) :
    ∃ s₀ s₁ : ℝ → ℝ, ∃ qS₂ : ℝ × ℝ → ℝ,
      AnalyticAt ℝ s₀ 0 ∧ AnalyticAt ℝ s₁ 0 ∧ AnalyticAt ℝ qS₂ 0 ∧
      (∀ ε, s₀ ε = sumS H (mu0Fun H ε) ε) ∧
      IsAnalyticBigO1 (fun ε ↦ s₀ ε -
        (2 * H.omegaStar + (H.γ₂ - H.α₂ - T₂ H * (H.γ₁ - H.α₁) / T₁ H) * ε ^ 2)) 3 ∧
      IsAnalyticBigO1 (fun ε ↦ s₁ ε - (H.γ₁ - H.α₁)) 2 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 0,
        sumS H (mu0Fun H p.2 + p.1) p.2 = s₀ p.2 + s₁ p.2 * p.1 + qS₂ p * p.1 ^ 2 := by
  have haS : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ sumS H p.1 p.2) (H.muStar, 0) :=
    (H.analytic_γ.fun_sub H.analytic_α).congr (.of_forall fun p ↦ (sumS_def H p.1 p.2).symm)
  let fS : ℝ × ℝ → ℝ := fun p ↦ sumS H (mu0Fun H p.2 + p.1) p.2
  have hfSa : AnalyticAt ℝ fS 0 := haS.comp_of_eq (x := (0 : ℝ × ℝ))
    ((((analyticAt_mu0Fun H).comp_of_eq analyticAt_snd rfl).add analyticAt_fst).prod analyticAt_snd)
    (Prod.ext (by simp [mu0Fun_zero H]) rfl)
  obtain ⟨qS₂, hqS₂a, hqS₂eq⟩ := hadamard_fst_twice hfSa
  let cS : ℝ := H.γ₂ - H.α₂ - T₂ H * (H.γ₁ - H.α₁) / T₁ H
  let s₀ : ℝ → ℝ := fun ε ↦ sumS H (mu0Fun H ε) ε
  let s₁ : ℝ → ℝ := fun ε ↦ fderiv ℝ fS (0, ε) (1, 0)
  let R : ℝ × ℝ → ℝ := fun p ↦ fS p - (2 * H.omegaStar + (H.γ₁ - H.α₁) * p.1 + cS * p.2 ^ 2)
  have hR : IsAnalyticBigO R [(0, 3), (1, 2), (2, 0)] :=
    (degenerate_expS H).congr (.of_forall fun p ↦ by simp only [R, fS, cS]; ring)
  obtain ⟨qR₂, hqR₂a, hqR₂eq⟩ := hadamard_fst_twice hR.analyticAt
  let g : ℝ → ℝ := fun ε ↦ fderiv ℝ R (0, ε) (1, 0)
  have hga : AnalyticAt ℝ g 0 :=
    (((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).analyticAt _).comp
      hR.analyticAt.fderiv).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hM (mn : ℕ × ℕ) (hmn : mn ∈ [(0, 3), (1, 2), (2, 0)]) : 6 ≤ 3 * mn.1 + 2 * mn.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmn
    rcases hmn with rfl | rfl | rfl <;> decide
  have htg : IsAnalyticBigO1 (fun t : ℝ ↦ t ^ 3 * g (t ^ 2)) 6 := by
    have h1 := hR.comp_pair (by decide) (by decide) (pow_bigO1 3) (pow_bigO1 2) hM
    have h2 := hR.comp_pair (by decide) (by decide) (IsAnalyticBigO1.zero 3) (pow_bigO1 2) hM
    have h3 := IsAnalyticBigO1.of_pow_mul 6 (hqR₂a.comp_of_eq
      ((analyticAt_id.pow 3).prod (analyticAt_id.pow 2)) (Prod.ext (by simp) (by simp)))
    have ht : Tendsto (fun t : ℝ ↦ (t ^ 3, t ^ 2)) (𝓝 0) (𝓝 (0, 0)) := by
      simpa using (by fun_prop : Continuous fun t : ℝ ↦ (t ^ 3, t ^ 2)).tendsto 0
    refine ((h1.sub h2).sub h3).congr ?_
    filter_upwards [ht.eventually hqR₂eq] with t e
    rw [e]; simp only [Function.comp_apply, Pi.pow_apply, id_eq]; dsimp only [g]; ring
  have hpoly : IsAnalyticBigO1 (fun t ↦ g 0 * t ^ 3 + deriv g 0 * t ^ 5) 6 := by
    have hg2 := (IsAnalyticBigO1.of_analyticAt_sub_sum hga 2).comp_isAnalyticBigO1 (by decide)
      (pow_bigO1 2)
    refine (htg.sub (((pow_bigO1 3).mul hg2).mono (by decide))).congr (.of_forall fun t ↦ ?_)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, iteratedDeriv_zero, iteratedDeriv_one]
    ring
  have hg0 : g 0 = 0 := by
    have h0 := hpoly.iteratedDeriv_eq_zero (k := 3) (by decide)
    have ha := iteratedDeriv_fun_add (by fun_prop : ContDiffAt ℝ 3 (fun t : ℝ ↦ g 0 * t ^ 3) 0)
      (by fun_prop : ContDiffAt ℝ 3 (fun t : ℝ ↦ deriv g 0 * t ^ 5) 0) (n := 3)
    simp only [ha, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero] at h0
    norm_num at h0; linarith
  have hg1 : deriv g 0 = 0 := by
    have hpoly1 : IsAnalyticBigO1 (fun t : ℝ ↦ deriv g 0 * t ^ 5) 6 :=
      hpoly.congr (.of_forall fun t ↦ by simp [hg0])
    have h0 := hpoly1.iteratedDeriv_eq_zero (k := 5) (by decide)
    simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero] at h0
    norm_num at h0; linarith
  have hs₁_eq : (fun ε ↦ s₁ ε - (H.γ₁ - H.α₁)) =ᶠ[𝓝 0] g := by
    have ht0 : Tendsto (fun ε : ℝ ↦ ((0 : ℝ), ε)) (𝓝 0) (𝓝 (0, 0)) := by
      simpa using (by fun_prop : Continuous fun ε : ℝ ↦ ((0 : ℝ), ε)).tendsto 0
    filter_upwards [ht0.eventually hfSa.eventually_analyticAt,
      ht0.eventually hR.analyticAt.eventually_analyticAt] with ε hfa hRa
    have hp1 : HasDerivAt (fun ν : ℝ ↦ 2 * H.omegaStar + (H.γ₁ - H.α₁) * ν + cS * ε ^ 2)
        (H.γ₁ - H.α₁) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (H.γ₁ - H.α₁)).const_add
        (2 * H.omegaStar)).add_const (cS * ε ^ 2)
    have htot := hp1.fun_add (hasDerivAt_fst_of_analyticAt hRa)
    rw [show (fun ν ↦ 2 * H.omegaStar + (H.γ₁ - H.α₁) * ν + cS * ε ^ 2 + R (ν, ε)) =
      fun ν ↦ fS (ν, ε) from funext fun ν ↦ by simp only [R]; ring] at htot
    dsimp only [s₁, g]; rw [(hasDerivAt_fst_of_analyticAt hfa).unique htot]; ring
  have hg_2 : IsAnalyticBigO1 g 2 := by
    simpa [Finset.sum_range_succ, hg0, hg1] using IsAnalyticBigO1.of_analyticAt_sub_sum hga 2
  refine ⟨s₀, s₁, qS₂,
    haS.comp_of_eq ((analyticAt_mu0Fun H).prod analyticAt_id) (Prod.ext (mu0Fun_zero H) rfl),
    (((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).analyticAt _).comp hfSa.fderiv).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl,
    hqS₂a, fun _ ↦ rfl, ?_, hg_2.congr hs₁_eq.symm,
    hqS₂eq.mono fun p hp ↦ by simpa [fS, s₀, s₁, mul_comm] using hp⟩
  rcases (IsAnalyticBigO_def _ _).1 (degenerate_expS H) with ⟨_, C, hC, hbd⟩
  exact (IsAnalyticBigO1_def _ _).2
    ⟨(haS.comp_of_eq ((analyticAt_mu0Fun H).prod analyticAt_id)
        (Prod.ext (mu0Fun_zero H) rfl)).sub
      (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))), C, hC,
      ((continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hbd).mono
        fun ε hε ↦ by simpa [s₀, mul_div_assoc', mul_comm (T₂ H)] using hε⟩

/-- An even cubic remainder `f(-ε) = f(ε)` near `0` automatically upgrades to order `4`. -/
theorem isAnalyticBigO1_four_of_even {f : ℝ → ℝ} (hf3 : IsAnalyticBigO1 f 3)
    (heven : ∀ᶠ ε in 𝓝 0, f (-ε) = f ε) : IsAnalyticBigO1 f 4 := by
  have hneg3 : iteratedDeriv 3 (fun ε ↦ f (-ε)) 0 = iteratedDeriv 3 f 0 :=
    Filter.EventuallyEq.iteratedDeriv_eq 3 heven
  rw [iteratedDeriv_comp_neg] at hneg3; simp only [neg_zero, smul_eq_mul] at hneg3
  have hf3_3 : iteratedDeriv 3 f 0 = 0 := by norm_num at hneg3; linarith
  simpa [Finset.sum_range_succ, hf3.iteratedDeriv_eq_zero (k := 0) (by decide),
    hf3.iteratedDeriv_eq_zero (k := 1) (by decide),
    hf3.iteratedDeriv_eq_zero (k := 2) (by decide), hf3_3] using
    IsAnalyticBigO1.of_analyticAt_sub_sum hf3.analyticAt 4

/-- Hadamard truncation bridge realizing `approxD` and `approxS` (`\label{truncation}`). -/
theorem truncation_hadamard_bridge (H : InstabilityAssumptionH) (hβ₁ : H.β₁ = 0)
    (hκ : H.β₃ - H.β₂ * (T₂ H / T₁ H) ≠ 0) (hγα : H.γ₁ - H.α₁ ≠ 0) (hβ₂ : H.β₂ ≠ 0)
    (hcS : H.γ₂ - H.α₂ - T₂ H * (H.γ₁ - H.α₁) / T₁ H ≠ 0)
    (hS₀_4 : IsAnalyticBigO1 (fun ε ↦ sumS H (mu0Fun H ε) ε -
      (2 * H.omegaStar + (H.γ₂ - H.α₂ - T₂ H * (H.γ₁ - H.α₁) / T₁ H) * ε ^ 2)) 4) :
    ∃ rD₀ rD₁ rD₂ rS₀ rS₁ : ℝ → ℝ, ∃ qD₃ qS₂ : ℝ × ℝ → ℝ,
      IsAnalyticBigO1 rD₀ 1 ∧ IsAnalyticBigO1 rD₁ 1 ∧ IsAnalyticBigO1 rD₂ 2 ∧
      IsAnalyticBigO1 rS₀ 2 ∧ IsAnalyticBigO1 rS₁ 2 ∧
      AnalyticAt ℝ qD₃ 0 ∧ AnalyticAt ℝ qS₂ 0 ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 0,
        discrD H (mu0Fun H p.2 + p.1) p.2 = approxD H rD₀ rD₁ rD₂ p.1 p.2 + qD₃ p * p.1 ^ 3) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 0,
        sumS H (mu0Fun H p.2 + p.1) p.2 = approxS H rS₀ rS₁ p.1 p.2 + qS₂ p * p.1 ^ 2) := by
  let κ : ℝ := H.β₃ - H.β₂ * (T₂ H / T₁ H)
  let cS : ℝ := H.γ₂ - H.α₂ - T₂ H * (H.γ₁ - H.α₁) / T₁ H
  obtain ⟨d₀, d₁, d₂, qD₃, _, _, _, hqD₃a, _, hd₀_9, hd₁_7, hd₂_2, hDeq⟩ :=
    discrD_hadamard_three H hβ₁
  obtain ⟨s₀, s₁, qS₂, _, _, hqS₂a, hs₀_eq, _, hs₁_2, hSeq⟩ := sumS_hadamard_two H
  obtain ⟨g₀, hg₀a, hg₀eq⟩ := isAnalyticBigO1_iff_exists_pow_mul.1 hd₀_9
  obtain ⟨g₁, hg₁a, hg₁eq⟩ := isAnalyticBigO1_iff_exists_pow_mul.1 hd₁_7
  obtain ⟨gS₀, hgS₀a, hgS₀eq⟩ := isAnalyticBigO1_iff_exists_pow_mul.1 hS₀_4
  let rD₀ : ℝ → ℝ := fun ε ↦ (4 * κ ^ 2)⁻¹ * (ε * g₀ ε)
  let rD₁ : ℝ → ℝ := fun ε ↦ (8 * H.β₂ * κ)⁻¹ * (ε * g₁ ε)
  let rD₂ : ℝ → ℝ := fun ε ↦ -(T₁ H ^ 2)⁻¹ * (d₂ ε - (-T₁ H ^ 2))
  let rS₀ : ℝ → ℝ := fun ε ↦ cS⁻¹ * (ε ^ 2 * gS₀ ε)
  let rS₁ : ℝ → ℝ := fun ε ↦ (H.γ₁ - H.α₁)⁻¹ * (s₁ ε - (H.γ₁ - H.α₁))
  refine ⟨rD₀, rD₁, rD₂, rS₀, rS₁, qD₃, qS₂,
    ((IsAnalyticBigO1.of_pow_mul 1 hg₀a).const_mul (4 * κ ^ 2)⁻¹).congr
      (.of_forall fun ε ↦ by simp [rD₀, pow_one]),
    ((IsAnalyticBigO1.of_pow_mul 1 hg₁a).const_mul (8 * H.β₂ * κ)⁻¹).congr
      (.of_forall fun ε ↦ by simp [rD₁, pow_one]),
    hd₂_2.const_mul (-(T₁ H ^ 2)⁻¹) |>.congr (.of_forall fun ε ↦ by simp [rD₂]),
    ((IsAnalyticBigO1.of_pow_mul 2 hgS₀a).const_mul cS⁻¹).congr (.of_forall fun ε ↦ by simp [rS₀]),
    hs₁_2.const_mul (H.γ₁ - H.α₁)⁻¹, hqD₃a, hqS₂a, ?_, ?_⟩
  · filter_upwards [hDeq, hg₀eq.comp_tendsto continuous_snd.continuousAt.tendsto,
      hg₁eq.comp_tendsto continuous_snd.continuousAt.tendsto] with p hp e0 e1
    dsimp only [Function.comp_apply] at e0 e1
    have hκ' : κ ≠ 0 := hκ
    rw [hp, approxD_def]
    rw [show H.β₃ - H.β₂ * (T₂ H / T₁ H) = κ from rfl] at *
    rw [show d₀ p.2 = 4 * κ ^ 2 * p.2 ^ 8 + p.2 ^ 9 * g₀ p.2 from by linarith [e0],
      show d₁ p.2 = 8 * H.β₂ * κ * p.2 ^ 6 + p.2 ^ 7 * g₁ p.2 from by linarith [e1]]
    dsimp only [rD₀, rD₁, rD₂]; field_simp [hκ', hβ₂, (T₁_pos H).ne']; ring
  · filter_upwards [hSeq, hgS₀eq.comp_tendsto continuous_snd.continuousAt.tendsto] with p hp e0
    dsimp only [Function.comp_apply] at e0
    rw [hp, hs₀_eq, approxS_def]; dsimp only [rS₀, rS₁, cS] at *
    rw [show sumS H (mu0Fun H p.2) p.2 = 2 * H.omegaStar + cS * p.2 ^ 2 + p.2 ^ 4 * gS₀ p.2 from
      by linarith [e0]]
    field_simp [hcS, hγα]; ring

/-- Concrete approximating-ellipse theorem obtained by applying `approximating_ellipse`
(`\label{lem:appell}`) to the Hadamard truncation (`\label{truncation}`). -/
theorem truncation_approximating_ellipse (H : InstabilityAssumptionH) (hβ₁ : H.β₁ = 0)
    (hκ : H.β₃ - H.β₂ * (T₂ H / T₁ H) ≠ 0) (hγα : H.γ₁ - H.α₁ ≠ 0) (hβ₂ : H.β₂ ≠ 0)
    (hcS : H.γ₂ - H.α₂ - T₂ H * (H.γ₁ - H.α₁) / T₁ H ≠ 0)
    (hS₀_4 : IsAnalyticBigO1 (fun ε ↦ sumS H (mu0Fun H ε) ε -
      (2 * H.omegaStar + (H.γ₂ - H.α₂ - T₂ H * (H.γ₁ - H.α₁) / T₁ H) * ε ^ 2)) 4) :
    ∃ rD₀ rD₁ rD₂ rS₀ rS₁ : ℝ → ℝ, ∃ qD₃ qS₂ : ℝ × ℝ → ℝ, ∃ y₀ r_ell2 r_ell0 : ℝ → ℝ,
      IsAnalyticBigO1 rD₀ 1 ∧ IsAnalyticBigO1 rD₁ 1 ∧ IsAnalyticBigO1 rD₂ 2 ∧
      IsAnalyticBigO1 rS₀ 2 ∧ IsAnalyticBigO1 rS₁ 2 ∧
      AnalyticAt ℝ qD₃ 0 ∧ AnalyticAt ℝ qS₂ 0 ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 0,
        discrD H (mu0Fun H p.2 + p.1) p.2 = approxD H rD₀ rD₁ rD₂ p.1 p.2 + qD₃ p * p.1 ^ 3) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 0,
        sumS H (mu0Fun H p.2 + p.1) p.2 = approxS H rS₀ rS₁ p.1 p.2 + qS₂ p * p.1 ^ 2) ∧
      AnalyticAt ℝ y₀ 0 ∧ IsAnalyticBigO1 (fun ε ↦ y₀ ε -
        (H.omegaStar + ((H.γ₂ - H.α₂) / 2 - T₂ H * (H.γ₁ - H.α₁) / (2 * T₁ H)) * ε ^ 2)) 4 ∧
      IsAnalyticBigO1 r_ell2 2 ∧ IsAnalyticBigO1 r_ell0 1 ∧
      (∀ᶠ ε in 𝓝 0, ∀ ν : ℝ, (0 ≤ approxD H rD₀ rD₁ rD₂ ν ε ↔
        tildeNuWedge H rD₀ rD₁ rD₂ ε ≤ ν ∧ ν ≤ tildeNuVee H rD₀ rD₁ rD₂ ε)) ∧
      (∀ᶠ ε in 𝓝 0, ∀ ν : ℝ, tildeNuWedge H rD₀ rD₁ rD₂ ε ≤ ν →
        ν ≤ tildeNuVee H rD₀ rD₁ rD₂ ε →
        (let lp := approxTildeLamPlus H rD₀ rD₁ rD₂ rS₀ rS₁ ν ε
         let lm := approxTildeLamMinus H rD₀ rD₁ rD₂ rS₀ rS₁ ν ε
         lp.re ^ 2 + (T₁ H ^ 2 * (1 + r_ell2 ε) / (H.γ₁ - H.α₁) ^ 2) * (lp.im - y₀ ε) ^ 2 =
           (H.β₃ - H.β₂ * (T₂ H / T₁ H)) ^ 2 * ε ^ 8 * (1 + r_ell0 ε) ∧
         lm.re ^ 2 + (T₁ H ^ 2 * (1 + r_ell2 ε) / (H.γ₁ - H.α₁) ^ 2) * (lm.im - y₀ ε) ^ 2 =
           (H.β₃ - H.β₂ * (T₂ H / T₁ H)) ^ 2 * ε ^ 8 * (1 + r_ell0 ε))) := by
  obtain ⟨rD₀, rD₁, rD₂, rS₀, rS₁, qD₃, qS₂, hrD₀, hrD₁, hrD₂, hrS₀, hrS₁,
      hqD₃, hqS₂, hDeq, hSeq⟩ := truncation_hadamard_bridge H hβ₁ hκ hγα hβ₂ hcS hS₀_4
  obtain ⟨y₀, r_ell2, r_ell0, hy₀, hy₀4, hr2, hr0, hdom, hell⟩ :=
    approximating_ellipse H hγα hrD₀ hrD₁ hrD₂ hrS₀ hrS₁
  exact ⟨rD₀, rD₁, rD₂, rS₀, rS₁, qD₃, qS₂, y₀, r_ell2, r_ell0,
    hrD₀, hrD₁, hrD₂, hrS₀, hrS₁, hqD₃, hqS₂, hDeq, hSeq, hy₀, hy₀4, hr2, hr0, hdom, hell⟩

end Papers.arxiv_2401_14689

end
