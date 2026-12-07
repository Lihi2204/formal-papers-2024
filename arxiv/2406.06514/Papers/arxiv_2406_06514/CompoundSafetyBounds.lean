module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimia Kazemian, Yahya Sattar, Sarah Dean,
   "Random Features Approximation for Control-Affine Systems", arXiv:2406.06514 (v2),
   https://arxiv.org/abs/2406.06514v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import Papers.arxiv_2406_06514.KernelRKHSBridges
public import Papers.arxiv_2406_06514.SafetyBounds

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FinCases
import Papers.arxiv_2406_06514.CertificateControl
import Papers.arxiv_2406_06514.CompoundKernels
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Compound ADP and AD `RF-CCF-SOCP` Probabilistic Safety Guarantees

Formalization of the end-to-end componentwise-to-compound ADP and AD `RF-CCF-SOCP` probabilistic
safety theorems of `arXiv:2406.06514v2` (*Random Features Approximation for Control-Affine
Systems*, Kazemian–Sattar–Dean, L4DC 2024) in Lean with standard axioms, combining the
componentwise-to-compound RKHS bridges in `Papers/arxiv_2406_06514/KernelRKHSBridges.lean` with
the Proposition 2 polynomial error bounds in `Papers/arxiv_2406_06514/SafetyBounds.lean`:

1. **Deterministic-feature unconditional polynomial safety**:
   `rfCcfSocp_probabilistic_safety_adp_uncond_poly` and
   `rfCcfSocp_probabilistic_safety_ad_uncond_poly`.
2. **Two-event random-feature union bounds** (combining GP confidence failure `≤ δ₁` via
   `prop2Beta` without global `κ_diag` bounds with random-feature approximation failure `≤ δ₂`):
   `rfCcfSocp_probabilistic_safety_adp_union_bound` and
   `rfCcfSocp_probabilistic_safety_ad_union_bound`.
3. **Unconditional non-degenerate joint witnesses** (`N = 2`, `D = 2`, bounded state domain `𝒳`,
   and i.i.d. Rademacher noise and random features on `Measure.infinitePi`):
   `rfCcfSocp_probabilistic_safety_adp_witness` and
   `rfCcfSocp_probabilistic_safety_ad_witness`.

## Main declarations

* `rfCcfSocp_probabilistic_safety_adp_uncond_poly`,
  `rfCcfSocp_probabilistic_safety_ad_uncond_poly`.
* `rfCcfSocp_probabilistic_safety_adp_union_bound`,
  `rfCcfSocp_probabilistic_safety_ad_union_bound`.
* `rfCcfSocp_probabilistic_safety_adp_witness`,
  `rfCcfSocp_probabilistic_safety_ad_witness`.
-/

public section

open Finset InnerProductSpace Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2406_06514

/-! ### 1. Probability Helpers for Two-Event Compound Union Bounds -/

section UnionBoundHelpers

private lemma norm_data_le_of_bounded {S H : Type*} {N : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : S → H) (k : S → S → ℝ) (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    (s : Fin N → S) (w : H) {B σN : ℝ} (hB : 0 ≤ B) (hw : ‖w‖ ≤ B) (hσN : 0 ≤ σN)
    {ηv : Fin N → ℝ} (hη : ∀ i, ηv i ∈ Set.Icc (-σN) σN) :
    ‖WithLp.toLp 2 (fun i ↦ ⟪w, φ (s i)⟫_ℝ + ηv i)‖ ≤ prop2DataBound k s B σN := by
  rw [prop2DataBound_def]
  let v₁ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ ⟪w, φ (s i)⟫_ℝ)
  let v₂ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 ηv
  have hsum_nn : 0 ≤ ∑ i : Fin N, k (s i) (s i) :=
    Finset.sum_nonneg fun i _ ↦ by rw [← hk, real_inner_self_eq_norm_sq]; exact sq_nonneg _
  have hv₁ : ‖v₁‖ ≤ B * Real.sqrt (∑ i : Fin N, k (s i) (s i)) := by
    have hsq : ‖v₁‖ ^ 2 ≤ (B * Real.sqrt (∑ i : Fin N, k (s i) (s i))) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt hsum_nn, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [v₁, Real.norm_eq_abs, sq_abs]
      have hcs := pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm w (φ (s i))).trans
        (mul_le_mul_of_nonneg_right hw (norm_nonneg _))) 2
      rw [sq_abs, mul_pow, ← real_inner_self_eq_norm_sq, hk] at hcs; exact hcs
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (Real.sqrt_nonneg _))).mp hsq
  have hv₂ : ‖v₂‖ ≤ Real.sqrt N * σN := by
    have hsq : ‖v₂‖ ^ 2 ≤ (Real.sqrt N * σN) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      calc ∑ i : Fin N, ‖v₂.ofLp i‖ ^ 2 = ∑ i : Fin N, ηv i ^ 2 := by
            simp [v₂, Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ _ : Fin N, σN ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs (ηv i)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hη i)) 2
        _ = N * σN ^ 2 := by simp
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hσN)).mp hsq
  change ‖v₁ + v₂‖ ≤ _
  exact (norm_add_le v₁ v₂).trans (add_le_add hv₁ hv₂)

private lemma measureReal_inter_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (good goodAE : Set Ω) (hAE : ∀ᵐ ω ∂P, ω ∈ goodAE) :
    P.real (good ∩ goodAE) = P.real good := by
  have hzero : P (good ∩ goodAEᶜ) = 0 := measure_mono_null Set.inter_subset_right (ae_iff.mp hAE)
  have hunion : P good ≤ P (good ∩ goodAE) + P (good ∩ goodAEᶜ) := by
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    by_cases hb : ω ∈ goodAE <;> [exact Or.inl ⟨hω, hb⟩; exact Or.inr ⟨hω, hb⟩]
  rw [hzero, add_zero] at hunion
  simp only [measureReal_def, le_antisymm (measure_mono Set.inter_subset_left) hunion]

private lemma one_sub_le_measureReal_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {A : Set Ω} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : P Aᶜ ≤ ENNReal.ofReal δ) : 1 - δ ≤ P.real A := by
  have h1 : (1 : ℝ≥0∞) ≤ P A + P Aᶜ :=
    (measure_univ.symm.le.trans (measure_mono fun ω _ ↦ em (ω ∈ A))).trans (measure_union_le A Aᶜ)
  have h1r : (1 : ℝ) ≤ P.real A + P.real Aᶜ := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top P A, measure_ne_top P Aᶜ⟩) h1
    rw [ENNReal.toReal_add (measure_ne_top P A) (measure_ne_top P Aᶜ), ENNReal.toReal_one] at h
    simpa only [measureReal_def] using h
  have hbad : P.real Aᶜ ≤ δ := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal hδ] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hA
  linarith

private lemma prop2Beta_compl_measure_le {S H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : S → H) (k : S → S → ℝ) (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    {N : ℕ} (s : Fin N → S) (w : H) {B σN reg δ : ℝ}
    (hB : 0 ≤ B) (hw : ‖w‖ ≤ B) (hσN : 0 ≤ σN) (hreg : 0 < reg) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {η : Fin N → Ω → ℝ} (hindep : iIndepFun η P) (hmeas : ∀ i, AEMeasurable (η i) P)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, η i ω ∈ Set.Icc (-σN) σN) (hmean : ∀ i, ∫ ω, η i ω ∂P = 0) :
    let β := prop2Beta k s B σN reg δ
    P {ω : Ω | ∀ sTest : S,
      |gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + η i ω) reg sTest - ⟪w, φ sTest⟫_ℝ| ≤
        β * gpPosteriorStd k s reg sTest}ᶜ ≤ ENNReal.ofReal δ := by
  intro β
  let goodGP : Set Ω := {ω : Ω | ∀ sTest : S,
    |gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + η i ω) reg sTest - ⟪w, φ sTest⟫_ℝ| ≤
      β * gpPosteriorStd k s reg sTest}
  let G : Set (Fin N → ℝ) := ⋂ sTest : S, {v : Fin N → ℝ |
    |gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + v i) reg sTest - ⟪w, φ sTest⟫_ℝ| ≤
      β * gpPosteriorStd k s reg sTest}
  have hG_closed : IsClosed G := by
    refine isClosed_iInter fun sTest ↦ ?_
    let c : Fin N → ℝ := (kernelGramMatrix k s + reg • 1)⁻¹ *ᵥ kernelEvalVec k s sTest
    have hmean_cont : Continuous (fun v : Fin N → ℝ ↦
        gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + v i) reg sTest) := by
      simp_rw [gpPosteriorMean_def]
      change Continuous (fun v : Fin N → ℝ ↦ ∑ i : Fin N, (⟪w, φ (s i)⟫_ℝ + v i) * c i)
      exact continuous_finsetSum _ fun i _ ↦ (continuous_const.add (continuous_apply i)).mul
        continuous_const
    exact isClosed_Iic.preimage (hmean_cont.sub continuous_const).abs
  have hpre : goodGP = (fun ω i ↦ η i ω) ⁻¹' G := by
    ext ω; simp only [goodGP, G, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
  have hgood_null : NullMeasurableSet goodGP P :=
    hpre ▸ hG_closed.measurableSet.nullMeasurableSet.preimage
      (aemeasurable_pi_iff.mpr hmeas).quasiMeasurePreserving
  have hsum_real : P.real goodGP + P.real goodGPᶜ = 1 := by
    have hsum : P goodGP + P goodGPᶜ = 1 := by
      simpa [measure_univ] using measure_add_measure_compl₀ hgood_null
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add (measure_ne_top P _)
      (measure_ne_top P _), hsum, ENNReal.toReal_one]
  have hgp := abs_gpPosteriorMean_sub_inner_le_of_iIndep_bounded φ k hk s w hB hw hσN hreg hδ0 hδ1
    hindep hmeas hbdd hmean
  simp_rw [← prop2Beta_def] at hgp
  rw [← ENNReal.ofReal_toReal (measure_ne_top P goodGPᶜ), ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma union_bound_prop2Beta_of_goodRF {H Ω : Type*} {n m N D : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → H)
    (k : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (hk : ∀ a b, ⟪φ a, φ b⟫_ℝ = k a b)
    (φHat : Ω → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin D))
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (dyn : ControlAffineDynamics n m)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m))
    (xTest : EuclideanSpace ℝ (Fin n)) (w : H) {B σN reg δ₁ δ₂ ε_eff : ℝ}
    (hB : 0 ≤ B) (hw : ‖w‖ ≤ B) (hσN : 0 ≤ σN) (hreg : 0 < reg)
    (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1) (hδ₂ : 0 ≤ δ₂)
    (hlie : ∀ x' u', ⟪w, φ (x', u')⟫_ℝ = lieDeriv C dyn x' u')
    (goodRF : Set Ω) (hbad_rf : P goodRFᶜ ≤ ENNReal.ofReal δ₂)
    (hrf_good : ∀ ω ∈ goodRF, 0 ≤ ε_eff ∧
      (∀ i j, |k (x i, u i) (x j, u j) - ⟪φHat ω (x i, u i), φHat ω (x j, u j)⟫_ℝ| ≤
        ε_eff * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖u j‖ ^ 2 + 1)) ∧
      (∀ i uTest, |k (x i, u i) (xTest, uTest) -
        ⟪φHat ω (x i, u i), φHat ω (xTest, uTest)⟫_ℝ| ≤
        ε_eff * Real.sqrt (‖u i‖ ^ 2 + 1) * Real.sqrt (‖uTest‖ ^ 2 + 1)) ∧
      (∀ uTest, |k (xTest, uTest) (xTest, uTest) -
        ⟪φHat ω (xTest, uTest), φHat ω (xTest, uTest)⟫_ℝ| ≤
        ε_eff * (‖uTest‖ ^ 2 + 1)))
    {η : Fin N → Ω → ℝ} (hindep : iIndepFun η P) (hmeas : ∀ i, AEMeasurable (η i) P)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, η i ω ∈ Set.Icc (-σN) σN) (hmean : ∀ i, ∫ ω, η i ω ∂P = 0) :
    let β := prop2Beta k (fun i ↦ (x i, u i)) B σN reg δ₁
    let B_z := prop2DataBound k (fun i ↦ (x i, u i)) B σN
    1 - (δ₁ + δ₂) ≤ P.real {ω : Ω | ∀ (uTest : EuclideanSpace ℝ (Fin m)) (κ : ℝ),
      ‖WithLp.toLp 2 (kernelEvalVec k (fun i ↦ (x i, u i)) (xTest, uTest))‖ ≤ κ →
      uTest ∈ rfCcfSocpFeasible
        (fun u' ↦ rfPosteriorMean (φHat ω) (fun i ↦ (x i, u i))
          (fun i ↦ lieDeriv C dyn (x i) (u i) + η i ω) reg (xTest, u'))
        (fun u' ↦ rfPosteriorStd (φHat ω) (fun i ↦ (x i, u i)) reg (xTest, u'))
        β 1 (prop2UncondNu u reg β ε_eff B_z κ) 0
        (prop2UncondDelta u reg β ε_eff B_z κ) (α (C xTest)) →
      uTest ∈ ccfQpFeasible C α dyn xTest} := by
  intro β B_z
  let s := fun i ↦ (x i, u i)
  let goodGP : Set Ω := {ω : Ω | ∀ sTest : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
    |gpPosteriorMean k s (fun i ↦ ⟪w, φ (s i)⟫_ℝ + η i ω) reg sTest - ⟪w, φ sTest⟫_ℝ| ≤
      β * gpPosteriorStd k s reg sTest}
  let goodBdd : Set Ω := {ω : Ω | ∀ i : Fin N, η i ω ∈ Set.Icc (-σN) σN}
  have hbad_gp : P goodGPᶜ ≤ ENNReal.ofReal δ₁ :=
    prop2Beta_compl_measure_le φ k hk s w hB hw hσN hreg hδ₁_pos hδ₁_le hindep hmeas hbdd hmean
  have hbad_bdd : P goodBddᶜ = 0 := ae_iff.mp (ae_all_iff.mpr hbdd)
  have hbad_all : P (goodGP ∩ goodBdd ∩ goodRF)ᶜ ≤ ENNReal.ofReal (δ₁ + δ₂) := by
    calc P (goodGP ∩ goodBdd ∩ goodRF)ᶜ
        = P ((goodGPᶜ ∪ goodBddᶜ) ∪ goodRFᶜ) := by rw [Set.compl_inter, Set.compl_inter]
      _ ≤ P (goodGPᶜ ∪ goodBddᶜ) + P goodRFᶜ := measure_union_le _ _
      _ ≤ P goodGPᶜ + P goodBddᶜ + P goodRFᶜ := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ ENNReal.ofReal δ₁ + 0 + ENNReal.ofReal δ₂ := by
          rw [hbad_bdd]; exact add_le_add (add_le_add hbad_gp le_rfl) hbad_rf
      _ = ENNReal.ofReal (δ₁ + δ₂) := by
          rw [add_zero, ENNReal.ofReal_add hδ₁_pos.le hδ₂]
  have hgood_all : 1 - (δ₁ + δ₂) ≤ P.real (goodGP ∩ goodBdd ∩ goodRF) :=
    one_sub_le_measureReal_of_compl_le P (add_nonneg hδ₁_pos.le hδ₂) hbad_all
  have hβ0 : 0 ≤ β := by dsimp [β]; rw [prop2Beta_def]; positivity
  have hobs : ∀ ω : Ω, (fun i : Fin N ↦ ⟪w, φ (x i, u i)⟫_ℝ + η i ω) =
      fun i ↦ lieDeriv C dyn (x i) (u i) + η i ω :=
    fun ω ↦ funext fun i ↦ by rw [hlie (x i) (u i)]
  refine hgood_all.trans (measureReal_mono fun ω ⟨⟨hgp, hω_bdd⟩, hrf⟩ uTest κ hκ hmem ↦ ?_)
  obtain ⟨hε, htrain, hcross, hself⟩ := hrf_good ω hrf
  have hbz := norm_data_le_of_bounded φ k hk s w hB hw hσN hω_bdd
  have hprop2 := abs_target_sub_rfPosteriorMean_le_prop2_uncond_poly φ k hk (φHat ω) x u
    (fun i ↦ ⟪w, φ (s i)⟫_ℝ + η i ω) xTest uTest w hreg hβ0 hε hbz hκ htrain
    (fun i ↦ hcross i uTest) (hself uTest) (by rw [abs_sub_comm]; exact hgp (xTest, uTest))
  rw [hlie xTest uTest, hobs ω] at hprop2
  have hprop2' : |lieDeriv C dyn xTest uTest -
      rfPosteriorMean (φHat ω) s (fun i ↦ lieDeriv C dyn (x i) (u i) + η i ω) reg
        (xTest, uTest)| ≤
      β * rfPosteriorStd (φHat ω) s reg (xTest, uTest) +
        1 * (prop2UncondNu u reg β ε_eff B_z κ * ‖uTest‖ + 0 * ‖uTest‖ ^ 2 +
          prop2UncondDelta u reg β ε_eff B_z κ) := by
    simpa only [one_mul, zero_mul, add_zero] using hprop2
  exact mem_ccfQpFeasible_of_mem_rfCcfSocpFeasible C α dyn xTest _ _ β 1
    (prop2UncondNu u reg β ε_eff B_z κ) 0 (prop2UncondDelta u reg β ε_eff B_z κ)
    uTest hprop2' hmem

end UnionBoundHelpers

/-! ### 2. End-to-End Compound ADP and AD `RF-CCF-SOCP` Safety Theorems -/

section CompoundSafety

/-- End-to-end unconditional ADP `RF-CCF-SOCP` probabilistic safety theorem on state domain
`𝒳`. -/
theorem rfCcfSocp_probabilistic_safety_adp_uncond_poly {Ω : Type*} {n m N D : ℕ}
    (H : Fin (m + 1) → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ_comp : ∀ i, EuclideanSpace ℝ (Fin n) → H i)
    (k_comp : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hk_comp : ∀ i a b, ⟪φ_comp i a, φ_comp i b⟫_ℝ = k_comp i a b)
    (ψ : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin D))
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (dyn : ControlAffineDynamics n m)
    (w_comp : ∀ i, H i) (B_comp : Fin (m + 1) → ℝ) (hw_comp : ∀ i, ‖w_comp i‖ ≤ B_comp i)
    (hrep : ∀ i x', ⟪w_comp i, φ_comp i x'⟫_ℝ = lieDerivComponents C dyn i x')
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m))
    (xTest : EuclideanSpace ℝ (Fin n))
    (𝒳 : Set (EuclideanSpace ℝ (Fin n))) (hx : ∀ i, x i ∈ 𝒳) (hxTest : xTest ∈ 𝒳)
    {σN reg δ ε : ℝ} (hσN : 0 ≤ σN) (hreg : 0 < reg) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε_approx : ∀ i, ∀ a ∈ 𝒳, ∀ b ∈ 𝒳, |k_comp i a b - ⟪ψ i a, ψ i b⟫_ℝ| ≤ ε)
    {η : Fin N → Ω → ℝ} (hindep : iIndepFun η P) (hmeas : ∀ i, AEMeasurable (η i) P)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, η i ω ∈ Set.Icc (-σN) σN) (hmean : ∀ i, ∫ ω, η i ω ∂P = 0) :
    let B := Real.sqrt (∑ i : Fin (m + 1), B_comp i ^ 2)
    let β := prop2Beta (adpKernel k_comp) (fun i ↦ (x i, u i)) B σN reg δ
    let B_z := prop2DataBound (adpKernel k_comp) (fun i ↦ (x i, u i)) B σN
    1 - δ ≤ P.real {ω : Ω | ∀ (uTest : EuclideanSpace ℝ (Fin m)) (κ : ℝ),
      ‖WithLp.toLp 2 (kernelEvalVec (adpKernel k_comp) (fun i ↦ (x i, u i)) (xTest, uTest))‖ ≤ κ →
      uTest ∈ rfCcfSocpFeasible
        (fun u' ↦ rfPosteriorMean (fun s ↦ adpBasis ψ s.1 s.2) (fun i ↦ (x i, u i))
          (fun i ↦ lieDeriv C dyn (x i) (u i) + η i ω) reg (xTest, u'))
        (fun u' ↦ rfPosteriorStd (fun s ↦ adpBasis ψ s.1 s.2) (fun i ↦ (x i, u i)) reg (xTest, u'))
        β 1 (prop2UncondNu u reg β ε B_z κ) 0 (prop2UncondDelta u reg β ε B_z κ) (α (C xTest)) →
      uTest ∈ ccfQpFeasible C α dyn xTest} := by
  intro B β B_z
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hε_approx 0 xTest hxTest xTest hxTest)
  obtain ⟨hk_adp, hw_adp, hlie_all⟩ :=
    adpCompound_lieDeriv_realization H φ_comp k_comp hk_comp C dyn w_comp B_comp hw_comp hrep
  have hobs : ∀ ω : Ω, (fun i : Fin N ↦ ⟪(WithLp.toLp 2 w_comp : PiLp 2 H),
      adpCompoundFeature H φ_comp (x i, u i)⟫_ℝ + η i ω) =
      fun i ↦ lieDeriv C dyn (x i) (u i) + η i ω :=
    fun ω ↦ funext fun i ↦ by rw [hlie_all (x i) (u i)]
  have hres := rfCcfSocp_probabilistic_safety_uncond_poly
    (adpCompoundFeature H φ_comp) (adpKernel k_comp) hk_adp (fun s ↦ adpBasis ψ s.1 s.2) C α dyn
    x u xTest (WithLp.toLp 2 w_comp : PiLp 2 H) (Real.sqrt_nonneg _) hw_adp hσN hreg hδ0 hδ1 hε
    (fun uTest ↦ hlie_all xTest uTest)
    (fun i j ↦ adpKernel_sub_inner_adpBasis_le k_comp ψ (x i) (x j) (u i) (u j)
      (fun l ↦ hε_approx l (x i) (hx i) (x j) (hx j)))
    (fun i uTest ↦ adpKernel_sub_inner_adpBasis_le k_comp ψ (x i) xTest (u i) uTest
      (fun l ↦ hε_approx l (x i) (hx i) xTest hxTest))
    (fun uTest ↦ by
      have h := adpKernel_sub_inner_adpBasis_le k_comp ψ xTest xTest uTest uTest
        (fun l ↦ hε_approx l xTest hxTest xTest hxTest)
      rwa [mul_assoc, Real.mul_self_sqrt (by positivity)] at h)
    hindep hmeas hbdd hmean
  simpa only [hobs] using hres

/-- End-to-end unconditional AD `RF-CCF-SOCP` probabilistic safety theorem on state domain `𝒳`
from centered componentwise RKHS elements `f i : H i` (`f i 0 = c`). -/
theorem rfCcfSocp_probabilistic_safety_ad_uncond_poly {Ω : Type*} {n m N D : ℕ}
    (H : Fin (m + 1) → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, RKHS ℝ (H i) (EuclideanSpace ℝ (Fin n)) ℝ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (κ_comp : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hshift : ∀ i x x', RKHS.kernel (H i) x x' 1 = κ_comp i (x - x')) (h0 : ∀ i, κ_comp i 0 = 1)
    (ψ : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin D))
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (dyn : ControlAffineDynamics n m)
    (f : ∀ i, H i) (c : ℝ) (hc : ∀ i, f i 0 = c) (B_comp : Fin (m + 1) → ℝ)
    (hf_norm : ∀ i, ‖f i‖ ≤ B_comp i) (hrep : ∀ i x', f i x' = lieDerivComponents C dyn i x')
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m))
    (xTest : EuclideanSpace ℝ (Fin n))
    (𝒳 : Set (EuclideanSpace ℝ (Fin n))) (hx : ∀ i, x i ∈ 𝒳) (hxTest : xTest ∈ 𝒳)
    {σN reg δ ε : ℝ} (hσN : 0 ≤ σN) (hreg : 0 < reg) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hdiag_approx : ∀ i, ∀ a ∈ 𝒳, ∀ b ∈ 𝒳, |κ_comp i (a - b) - ⟪ψ i a, ψ i b⟫_ℝ| ≤ ε)
    (hoff_approx : ∀ i j, ∀ a ∈ 𝒳, ∀ b ∈ 𝒳,
      i ≠ j → |κ_comp i a * κ_comp j b - ⟪ψ i a, ψ j b⟫_ℝ| ≤ ε)
    {η : Fin N → Ω → ℝ} (hindep : iIndepFun η P) (hmeas : ∀ i, AEMeasurable (η i) P)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, η i ω ∈ Set.Icc (-σN) σN) (hmean : ∀ i, ∫ ω, η i ω ∂P = 0) :
    let B := Real.sqrt (∑ i : Fin (m + 1), B_comp i ^ 2)
    let β := prop2Beta (adKernel κ_comp) (fun i ↦ (x i, u i)) B σN reg δ
    let B_z := prop2DataBound (adKernel κ_comp) (fun i ↦ (x i, u i)) B σN
    1 - δ ≤ P.real {ω : Ω | ∀ (uTest : EuclideanSpace ℝ (Fin m)) (κ : ℝ),
      ‖WithLp.toLp 2 (kernelEvalVec (adKernel κ_comp) (fun i ↦ (x i, u i)) (xTest, uTest))‖ ≤ κ →
      uTest ∈ rfCcfSocpFeasible
        (fun u' ↦ rfPosteriorMean (fun s ↦ adBasis ψ s.1 s.2) (fun i ↦ (x i, u i))
          (fun i ↦ lieDeriv C dyn (x i) (u i) + η i ω) reg (xTest, u'))
        (fun u' ↦ rfPosteriorStd (fun s ↦ adBasis ψ s.1 s.2) (fun i ↦ (x i, u i)) reg (xTest, u'))
        β 1 (prop2UncondNu u reg β (ε * (m + 1 : ℝ)) B_z κ) 0
        (prop2UncondDelta u reg β (ε * (m + 1 : ℝ)) B_z κ) (α (C xTest)) →
      uTest ∈ ccfQpFeasible C α dyn xTest} := by
  intro B β B_z
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hdiag_approx 0 xTest hxTest xTest hxTest)
  have hκ_psd : ∀ i, Matrix.PosSemidef (fun a b ↦ κ_comp i (a - b)) :=
    fun i ↦ (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (hshift i)).1
  obtain ⟨Had, _, _, _, _, hHad⟩ := exists_rkhs_adKernel κ_comp hκ_psd h0
  obtain ⟨g, hg_eq, hg_norm⟩ := exists_rkhs_mem_adKernel_of_centered H κ_comp hshift h0 hHad f c hc
  have hΦ := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hHad).2
  have hg_norm_le : ‖g‖ ≤ B := by
    rw [Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc ‖g‖ ^ 2 ≤ (∑ i : Fin (m + 1), ‖f i‖ ^ 2) - (m : ℝ) * c ^ 2 := hg_norm
      _ ≤ ∑ i : Fin (m + 1), ‖f i‖ ^ 2 :=
        sub_le_self _ (mul_nonneg (Nat.cast_nonneg m) (sq_nonneg c))
      _ ≤ ∑ i : Fin (m + 1), B_comp i ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hf_norm i) 2
  have hlie_all : ∀ x' u', ⟪g, RKHS.kerFun Had (x', u') 1⟫_ℝ = lieDeriv C dyn x' u' := fun x' u' ↦
    by rw [show ⟪g, RKHS.kerFun Had (x', u') 1⟫_ℝ = g (x', u') by simp [RKHS.inner_kerFun],
      hg_eq x' u']; simp_rw [hrep]; exact sum_augControl_mul_lieDerivComponents_eq C dyn x' u'
  have hobs : ∀ ω : Ω, (fun i : Fin N ↦ ⟪g, RKHS.kerFun Had (x i, u i) 1⟫_ℝ + η i ω) =
      fun i ↦ lieDeriv C dyn (x i) (u i) + η i ω :=
    fun ω ↦ funext fun i ↦ congrArg (· + η i ω) (hlie_all (x i) (u i))
  have hres := rfCcfSocp_probabilistic_safety_uncond_poly
    (fun p ↦ RKHS.kerFun Had p 1) (adKernel κ_comp) hΦ (fun s ↦ adBasis ψ s.1 s.2) C α dyn
    x u xTest g (Real.sqrt_nonneg _) hg_norm_le hσN hreg hδ0 hδ1 (mul_nonneg hε (by positivity))
    (fun uTest ↦ hlie_all xTest uTest)
    (fun i j ↦ adKernel_sub_inner_adBasis_le κ_comp ψ (x i) (x j) (u i) (u j)
      (fun l ↦ hdiag_approx l (x i) (hx i) (x j) (hx j))
      (fun l l' hne ↦ hoff_approx l l' (x i) (hx i) (x j) (hx j) hne))
    (fun i uTest ↦ adKernel_sub_inner_adBasis_le κ_comp ψ (x i) xTest (u i) uTest
      (fun l ↦ hdiag_approx l (x i) (hx i) xTest hxTest)
      (fun l l' hne ↦ hoff_approx l l' (x i) (hx i) xTest hxTest hne))
    (fun uTest ↦ by
      have h := adKernel_sub_inner_adBasis_le κ_comp ψ xTest xTest uTest uTest
        (fun l ↦ hdiag_approx l xTest hxTest xTest hxTest)
        (fun l l' hne ↦ hoff_approx l l' xTest hxTest xTest hxTest hne)
      rwa [mul_assoc (ε * ((m : ℝ) + 1)), Real.mul_self_sqrt (by positivity)] at h)
    hindep hmeas hbdd hmean
  simpa only [hobs] using hres

/-- Two-event union-bound ADP `RF-CCF-SOCP` probabilistic safety theorem combining `prop2Beta`
GP confidence (failure probability at most `δ₁`, without global `κ_diag` assumptions on unbounded
`uTest`) with random state-feature approximation `ψ : Ω → ...` on state domain `𝒳` (failure
probability at most `δ₂`). -/
theorem rfCcfSocp_probabilistic_safety_adp_union_bound {Ω : Type*} {n m N D : ℕ}
    (H : Fin (m + 1) → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ_comp : ∀ i, EuclideanSpace ℝ (Fin n) → H i)
    (k_comp : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hk_comp : ∀ i a b, ⟪φ_comp i a, φ_comp i b⟫_ℝ = k_comp i a b)
    (ψ : Ω → Fin (m + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin D))
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (dyn : ControlAffineDynamics n m)
    (w_comp : ∀ i, H i) (B_comp : Fin (m + 1) → ℝ) (hw_comp : ∀ i, ‖w_comp i‖ ≤ B_comp i)
    (hrep : ∀ i x', ⟪w_comp i, φ_comp i x'⟫_ℝ = lieDerivComponents C dyn i x')
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m))
    (xTest : EuclideanSpace ℝ (Fin n))
    (𝒳 : Set (EuclideanSpace ℝ (Fin n))) (hx : ∀ i, x i ∈ 𝒳) (hxTest : xTest ∈ 𝒳)
    {σN reg δ₁ δ₂ ε : ℝ}
    (hσN : 0 ≤ σN) (hreg : 0 < reg) (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1) (hδ₂ : 0 ≤ δ₂)
    (hbad_rf : P {ω : Ω | ¬ ∀ i, ∀ a ∈ 𝒳, ∀ b ∈ 𝒳,
      |k_comp i a b - ⟪ψ ω i a, ψ ω i b⟫_ℝ| ≤ ε} ≤ ENNReal.ofReal δ₂)
    {η : Fin N → Ω → ℝ} (hindep : iIndepFun η P) (hmeas : ∀ i, AEMeasurable (η i) P)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, η i ω ∈ Set.Icc (-σN) σN) (hmean : ∀ i, ∫ ω, η i ω ∂P = 0) :
    let B := Real.sqrt (∑ i : Fin (m + 1), B_comp i ^ 2)
    let β := prop2Beta (adpKernel k_comp) (fun i ↦ (x i, u i)) B σN reg δ₁
    let B_z := prop2DataBound (adpKernel k_comp) (fun i ↦ (x i, u i)) B σN
    1 - (δ₁ + δ₂) ≤ P.real {ω : Ω | ∀ (uTest : EuclideanSpace ℝ (Fin m)) (κ : ℝ),
      ‖WithLp.toLp 2 (kernelEvalVec (adpKernel k_comp) (fun i ↦ (x i, u i)) (xTest, uTest))‖ ≤ κ →
      uTest ∈ rfCcfSocpFeasible
        (fun u' ↦ rfPosteriorMean (fun s ↦ adpBasis (ψ ω) s.1 s.2) (fun i ↦ (x i, u i))
          (fun i ↦ lieDeriv C dyn (x i) (u i) + η i ω) reg (xTest, u'))
        (fun u' ↦ rfPosteriorStd (fun s ↦ adpBasis (ψ ω) s.1 s.2)
          (fun i ↦ (x i, u i)) reg (xTest, u'))
        β 1 (prop2UncondNu u reg β ε B_z κ) 0 (prop2UncondDelta u reg β ε B_z κ) (α (C xTest)) →
      uTest ∈ ccfQpFeasible C α dyn xTest} := by
  intro B β B_z
  obtain ⟨hk_adp, hw_adp, hlie_all⟩ :=
    adpCompound_lieDeriv_realization H φ_comp k_comp hk_comp C dyn w_comp B_comp hw_comp hrep
  let goodRF : Set Ω :=
    {ω : Ω | ∀ i, ∀ a ∈ 𝒳, ∀ b ∈ 𝒳, |k_comp i a b - ⟪ψ ω i a, ψ ω i b⟫_ℝ| ≤ ε}
  refine union_bound_prop2Beta_of_goodRF (adpCompoundFeature H φ_comp) (adpKernel k_comp) hk_adp
    (fun ω s ↦ adpBasis (ψ ω) s.1 s.2) C α dyn x u xTest (WithLp.toLp 2 w_comp : PiLp 2 H)
    (Real.sqrt_nonneg _) hw_adp hσN hreg hδ₁_pos hδ₁_le hδ₂ hlie_all goodRF hbad_rf ?_
    hindep hmeas hbdd hmean
  intro ω hω
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hω 0 xTest hxTest xTest hxTest)
  refine ⟨hε,
    fun i j ↦ adpKernel_sub_inner_adpBasis_le k_comp (ψ ω) (x i) (x j) (u i) (u j)
      (fun l ↦ hω l (x i) (hx i) (x j) (hx j)),
    fun i uTest ↦ adpKernel_sub_inner_adpBasis_le k_comp (ψ ω) (x i) xTest (u i) uTest
      (fun l ↦ hω l (x i) (hx i) xTest hxTest),
    fun uTest ↦ ?_⟩
  have h := adpKernel_sub_inner_adpBasis_le k_comp (ψ ω) xTest xTest uTest uTest
    (fun l ↦ hω l xTest hxTest xTest hxTest)
  rwa [mul_assoc, Real.mul_self_sqrt (by positivity)] at h

/-- Two-event union-bound AD `RF-CCF-SOCP` probabilistic safety theorem on state domain `𝒳` from
centered componentwise RKHS elements `f i : H i` (`f i 0 = c`), combining `prop2Beta` GP confidence
(failure probability at most `δ₁`) with diagonal and off-diagonal random-feature kernel
approximation (failure probability at most `δ₂`). -/
theorem rfCcfSocp_probabilistic_safety_ad_union_bound {Ω : Type*} {n m N D : ℕ}
    (H : Fin (m + 1) → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, RKHS ℝ (H i) (EuclideanSpace ℝ (Fin n)) ℝ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (κ_comp : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hshift : ∀ i x x', RKHS.kernel (H i) x x' 1 = κ_comp i (x - x')) (h0 : ∀ i, κ_comp i 0 = 1)
    (ψ : Ω → Fin (m + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin D))
    (C : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (dyn : ControlAffineDynamics n m)
    (f : ∀ i, H i) (c : ℝ) (hc : ∀ i, f i 0 = c) (B_comp : Fin (m + 1) → ℝ)
    (hf_norm : ∀ i, ‖f i‖ ≤ B_comp i) (hrep : ∀ i x', f i x' = lieDerivComponents C dyn i x')
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → EuclideanSpace ℝ (Fin m))
    (xTest : EuclideanSpace ℝ (Fin n))
    (𝒳 : Set (EuclideanSpace ℝ (Fin n))) (hx : ∀ i, x i ∈ 𝒳) (hxTest : xTest ∈ 𝒳)
    {σN reg δ₁ δ₂ ε : ℝ}
    (hσN : 0 ≤ σN) (hreg : 0 < reg) (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1) (hδ₂ : 0 ≤ δ₂)
    (hbad_rf : P {ω : Ω | ¬ ((∀ i, ∀ a ∈ 𝒳, ∀ b ∈ 𝒳,
        |κ_comp i (a - b) - ⟪ψ ω i a, ψ ω i b⟫_ℝ| ≤ ε) ∧
      (∀ i j, ∀ a ∈ 𝒳, ∀ b ∈ 𝒳,
        i ≠ j → |κ_comp i a * κ_comp j b - ⟪ψ ω i a, ψ ω j b⟫_ℝ| ≤ ε))} ≤
      ENNReal.ofReal δ₂)
    {η : Fin N → Ω → ℝ} (hindep : iIndepFun η P) (hmeas : ∀ i, AEMeasurable (η i) P)
    (hbdd : ∀ i, ∀ᵐ ω ∂P, η i ω ∈ Set.Icc (-σN) σN) (hmean : ∀ i, ∫ ω, η i ω ∂P = 0) :
    let B := Real.sqrt (∑ i : Fin (m + 1), B_comp i ^ 2)
    let β := prop2Beta (adKernel κ_comp) (fun i ↦ (x i, u i)) B σN reg δ₁
    let B_z := prop2DataBound (adKernel κ_comp) (fun i ↦ (x i, u i)) B σN
    1 - (δ₁ + δ₂) ≤ P.real {ω : Ω | ∀ (uTest : EuclideanSpace ℝ (Fin m)) (κ : ℝ),
      ‖WithLp.toLp 2 (kernelEvalVec (adKernel κ_comp) (fun i ↦ (x i, u i)) (xTest, uTest))‖ ≤ κ →
      uTest ∈ rfCcfSocpFeasible
        (fun u' ↦ rfPosteriorMean (fun s ↦ adBasis (ψ ω) s.1 s.2) (fun i ↦ (x i, u i))
          (fun i ↦ lieDeriv C dyn (x i) (u i) + η i ω) reg (xTest, u'))
        (fun u' ↦ rfPosteriorStd (fun s ↦ adBasis (ψ ω) s.1 s.2)
          (fun i ↦ (x i, u i)) reg (xTest, u'))
        β 1 (prop2UncondNu u reg β (ε * (m + 1 : ℝ)) B_z κ) 0
        (prop2UncondDelta u reg β (ε * (m + 1 : ℝ)) B_z κ) (α (C xTest)) →
      uTest ∈ ccfQpFeasible C α dyn xTest} := by
  intro B β B_z
  have hκ_psd : ∀ i, Matrix.PosSemidef (fun a b ↦ κ_comp i (a - b)) :=
    fun i ↦ (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (hshift i)).1
  obtain ⟨Had, _, _, _, _, hHad⟩ := exists_rkhs_adKernel κ_comp hκ_psd h0
  obtain ⟨g, hg_eq, hg_norm⟩ := exists_rkhs_mem_adKernel_of_centered H κ_comp hshift h0 hHad f c hc
  have hΦ := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hHad).2
  have hg_norm_le : ‖g‖ ≤ B := by
    rw [Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc ‖g‖ ^ 2 ≤ (∑ i : Fin (m + 1), ‖f i‖ ^ 2) - (m : ℝ) * c ^ 2 := hg_norm
      _ ≤ ∑ i : Fin (m + 1), ‖f i‖ ^ 2 :=
        sub_le_self _ (mul_nonneg (Nat.cast_nonneg m) (sq_nonneg c))
      _ ≤ ∑ i : Fin (m + 1), B_comp i ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hf_norm i) 2
  have hlie_all : ∀ x' u', ⟪g, RKHS.kerFun Had (x', u') 1⟫_ℝ = lieDeriv C dyn x' u' := fun x' u' ↦
    by rw [show ⟪g, RKHS.kerFun Had (x', u') 1⟫_ℝ = g (x', u') by simp [RKHS.inner_kerFun],
      hg_eq x' u']; simp_rw [hrep]; exact sum_augControl_mul_lieDerivComponents_eq C dyn x' u'
  let goodRF : Set Ω := {ω : Ω |
    (∀ i, ∀ a ∈ 𝒳, ∀ b ∈ 𝒳, |κ_comp i (a - b) - ⟪ψ ω i a, ψ ω i b⟫_ℝ| ≤ ε) ∧
    (∀ i j, ∀ a ∈ 𝒳, ∀ b ∈ 𝒳, i ≠ j → |κ_comp i a * κ_comp j b - ⟪ψ ω i a, ψ ω j b⟫_ℝ| ≤ ε)}
  refine union_bound_prop2Beta_of_goodRF (fun p ↦ RKHS.kerFun Had p 1) (adKernel κ_comp) hΦ
    (fun ω s ↦ adBasis (ψ ω) s.1 s.2) C α dyn x u xTest g (Real.sqrt_nonneg _) hg_norm_le
    hσN hreg hδ₁_pos hδ₁_le hδ₂ hlie_all goodRF hbad_rf ?_ hindep hmeas hbdd hmean
  intro ω hω
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hω.1 0 xTest hxTest xTest hxTest)
  refine ⟨mul_nonneg hε (by positivity),
    fun i j ↦ adKernel_sub_inner_adBasis_le κ_comp (ψ ω) (x i) (x j) (u i) (u j)
      (fun l ↦ hω.1 l (x i) (hx i) (x j) (hx j))
      (fun l l' hne ↦ hω.2 l l' (x i) (hx i) (x j) (hx j) hne),
    fun i uTest ↦ adKernel_sub_inner_adBasis_le κ_comp (ψ ω) (x i) xTest (u i) uTest
      (fun l ↦ hω.1 l (x i) (hx i) xTest hxTest)
      (fun l l' hne ↦ hω.2 l l' (x i) (hx i) xTest hxTest hne),
    fun uTest ↦ ?_⟩
  have h := adKernel_sub_inner_adBasis_le κ_comp (ψ ω) xTest xTest uTest uTest
    (fun l ↦ hω.1 l xTest hxTest xTest hxTest)
    (fun l l' hne ↦ hω.2 l l' xTest hxTest xTest hxTest hne)
  rwa [mul_assoc (ε * ((m : ℝ) + 1)), Real.mul_self_sqrt (by positivity)] at h

end CompoundSafety

/-! ### 3. Unconditional Non-Degenerate Joint Witnesses -/

section CompoundJointWitnesses

private noncomputable def cwC : EuclideanSpace ℝ (Fin 1) → ℝ := fun x' ↦ Real.sin (x'.ofLp 0)

private def cwDyn : ControlAffineDynamics 1 1 :=
  { drift := fun _ ↦ WithLp.toLp 2 ![1], actuation := fun _ ↦ Matrix.of ![![1]] }

private noncomputable def cwPhiComp :
    Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
  fun _ v ↦ WithLp.toLp 2 ![Real.cos (v.ofLp 0), Real.sin (v.ofLp 0)]

private noncomputable def cwKappa : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ v ↦ Real.cos (v.ofLp 0)

private noncomputable def cwKComp :
    Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun i a b ↦ cwKappa i (a - b)

private noncomputable def cwPsi (ω : ℝ) :
    Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
  fun i a ↦ (ω * (9 / 10)) • cwPhiComp i a

private lemma cwDyn_act_ne (x' : EuclideanSpace ℝ (Fin 1)) : cwDyn.actuation x' ≠ 0 :=
  fun h ↦ by have := congrFun (congrFun h 0) 0; simp [cwDyn] at this

private lemma cwC_grad (x' : EuclideanSpace ℝ (Fin 1)) :
    gradient cwC x' = WithLp.toLp 2 ![Real.cos (x'.ofLp 0)] := by
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  let g : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![Real.cos (x'.ofLp 0)]
  have hsin : HasFDerivAt cwC
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.cos (x'.ofLp 0))).comp p) x' :=
    (Real.hasDerivAt_sin (x'.ofLp 0)).hasFDerivAt.comp x' p.hasFDerivAt
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) g =
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.cos (x'.ofLp 0))).comp p := by
    ext v; simp [g, p, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  rw [← hdual] at hsin
  exact (hasGradientAt_iff_hasFDerivAt.mpr hsin).gradient

private lemma cw_lieDerivComponents (i : Fin 2) (x' : EuclideanSpace ℝ (Fin 1)) :
    lieDerivComponents cwC cwDyn i x' = Real.cos (x'.ofLp 0) := by
  induction i using Fin.lastCases with
  | last =>
    rw [lieDerivComponents_last, cwC_grad]
    simp [cwDyn, PiLp.inner_apply, RCLike.inner_apply]
  | cast j =>
    fin_cases j
    rw [lieDerivComponents_castSucc, cwC_grad]
    simp [cwDyn, Matrix.mulVec, dotProduct]

private lemma cwPhiComp_inner (i : Fin 2) (a b : EuclideanSpace ℝ (Fin 1)) :
    ⟪cwPhiComp i a, cwPhiComp i b⟫_ℝ = cwKComp i a b := by
  dsimp only [cwPhiComp, cwKComp, cwKappa]
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial,
    PiLp.sub_apply, Real.cos_sub]
  ring

private lemma cwPsi_inner {ω : ℝ} (hω : ω ^ 2 = 1) (i j : Fin 2)
    (a b : EuclideanSpace ℝ (Fin 1)) :
    ⟪cwPsi ω i a, cwPsi ω j b⟫_ℝ = (81 / 100 : ℝ) * Real.cos ((a - b).ofLp 0) := by
  dsimp only [cwPsi]
  rw [real_inner_smul_left, real_inner_smul_right,
    show (ω * (9 / 10)) * ((ω * (9 / 10)) * ⟪cwPhiComp i a, cwPhiComp j b⟫_ℝ) =
      ω ^ 2 * ((81 / 100 : ℝ) * ⟪cwPhiComp i a, cwPhiComp j b⟫_ℝ) by ring, hω, one_mul]
  change (81 / 100 : ℝ) * ⟪cwPhiComp j a, cwPhiComp j b⟫_ℝ = _
  rw [cwPhiComp_inner j a b, cwKComp, cwKappa]

private lemma cwPsi_diag_approx {ω : ℝ} (hω : ω ^ 2 = 1) (i : Fin 2)
    (a b : EuclideanSpace ℝ (Fin 1)) :
    |cwKComp i a b - ⟪cwPsi ω i a, cwPsi ω i b⟫_ℝ| ≤ 1 / 2 := by
  rw [cwPsi_inner hω i i a b, cwKComp, cwKappa]
  have hcos := Real.abs_cos_le_one ((a - b).ofLp 0)
  rw [show Real.cos ((a - b).ofLp 0) - (81 / 100 : ℝ) * Real.cos ((a - b).ofLp 0) =
      (19 / 100 : ℝ) * Real.cos ((a - b).ofLp 0) by ring, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 100)]
  nlinarith

private lemma cwPsi_off_approx {ω : ℝ} (hω : ω ^ 2 = 1) (i j : Fin 2)
    (a b : EuclideanSpace ℝ (Fin 1)) :
    |cwKappa i a * cwKappa j b - ⟪cwPsi ω i a, cwPsi ω j b⟫_ℝ| ≤ 1 := by
  rw [cwPsi_inner hω i j a b, cwKappa, cwKappa, PiLp.sub_apply, Real.cos_sub]
  have h1 : |(19 / 100 : ℝ) * (Real.cos (a.ofLp 0) * Real.cos (b.ofLp 0))| ≤ 19 / 100 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 100), abs_mul]
    nlinarith [Real.abs_cos_le_one (a.ofLp 0), Real.abs_cos_le_one (b.ofLp 0),
      abs_nonneg (Real.cos (a.ofLp 0)), abs_nonneg (Real.cos (b.ofLp 0))]
  have h2 : |(81 / 100 : ℝ) * (Real.sin (a.ofLp 0) * Real.sin (b.ofLp 0))| ≤ 81 / 100 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 81 / 100), abs_mul]
    nlinarith [Real.abs_sin_le_one (a.ofLp 0), Real.abs_sin_le_one (b.ofLp 0),
      abs_nonneg (Real.sin (a.ofLp 0)), abs_nonneg (Real.sin (b.ofLp 0))]
  rw [show Real.cos (a.ofLp 0) * Real.cos (b.ofLp 0) -
      (81 / 100 : ℝ) * (Real.cos (a.ofLp 0) * Real.cos (b.ofLp 0) +
        Real.sin (a.ofLp 0) * Real.sin (b.ofLp 0)) =
      (19 / 100 : ℝ) * (Real.cos (a.ofLp 0) * Real.cos (b.ofLp 0)) -
        (81 / 100 : ℝ) * (Real.sin (a.ofLp 0) * Real.sin (b.ofLp 0)) by ring]
  exact (abs_sub _ _).trans (by linarith)

private lemma cw_infinitePi_rademacher :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ TauCeti.Probability.rademacherMeasure
    let η : Fin 2 → (ℕ → ℝ) → ℝ := fun i ω ↦ ω (i.1 + 1)
    iIndepFun η P ∧ (∀ i, AEMeasurable (η i) P) ∧
      (∀ i, ∀ᵐ ω ∂P, η i ω ∈ Set.Icc (-1 : ℝ) 1) ∧ (∀ i, ∫ ω, η i ω ∂P = 0) ∧
      (∀ᵐ ω ∂P, ω 0 = 1 ∨ ω 0 = -1) := by
  intro P η; let μ : ℕ → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  have hae (k : ℕ) : ∀ᵐ ω ∂P, ω k = 1 ∨ ω k = -1 :=
    (measurePreserving_eval_infinitePi μ k).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (Measure.map_id (μ := TauCeti.Probability.rademacherMeasure)))
  refine ⟨(ProbabilityTheory.iIndepFun_infinitePi (P := μ) (X := fun _ x ↦ x)
      fun _ ↦ measurable_id).precomp fun i j h ↦ Fin.ext (by omega),
    fun i ↦ (measurable_pi_apply (i.1 + 1)).aemeasurable, fun i ↦ ?_, fun i ↦ ?_, hae 0⟩
  · filter_upwards [hae (i.1 + 1)] with ω hω
    rcases hω with h | h <;> rw [show η i ω = _ from h] <;> constructor <;> norm_num
  · have hint := integral_map (measurable_pi_apply (i.1 + 1)).aemeasurable
      (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable (μ := P)
    rw [(measurePreserving_eval_infinitePi μ (i.1 + 1)).map_eq] at hint
    exact hint.symm.trans TauCeti.Probability.integral_id_rademacherMeasure

private lemma log_two_pow_lt {k : ℕ} (hk : k ≠ 0) : Real.log ((2 : ℝ) ^ k) < k := by
  have hexp2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hp := pow_lt_pow_left₀ hexp2 (by norm_num) hk
  rw [← Real.exp_nat_mul, mul_one] at hp
  exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hp

private lemma cw_norm_inv_gram_add_smul_one_mulVec_le {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) {reg : ℝ} (hreg : 0 < reg) (y : Fin N → ℝ) :
    ‖WithLp.toLp 2 ((K + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ y)‖ ≤
      reg⁻¹ * ‖WithLp.toLp 2 y‖ := by
  let M : Matrix (Fin N) (Fin N) ℝ := K + reg • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hInv : Invertible M := (posDef_gram_add_smul_one hK hreg).isUnit.invertible
  let v : Fin N → ℝ := M⁻¹ *ᵥ y
  have hMv : M *ᵥ v = y := by simp [v, Matrix.mulVec_mulVec, ← Matrix.invOf_eq_nonsing_inv]
  have hK_nn : 0 ≤ dotProduct v (K *ᵥ v) := by
    simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg v
  have hEq : dotProduct v y = dotProduct v (K *ᵥ v) + reg * dotProduct v v := by
    rw [← hMv]; simp [M, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
  have hsq : dotProduct v v = ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  have hcs : dotProduct v y ≤ ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 y‖ := by
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using
      (abs_le.mp (abs_real_inner_le_norm (WithLp.toLp 2 v) (WithLp.toLp 2 y))).2
  rw [inv_mul_eq_div, le_div_iff₀' hreg]
  rcases (norm_nonneg (WithLp.toLp 2 v)).eq_or_lt with hv0 | _ <;>
    [(rw [← hv0, mul_zero]; exact norm_nonneg _); nlinarith]

private lemma cw_abs_rfPosteriorMean_le {S : Type*} {N D : ℕ}
    (φHat : S → EuclideanSpace ℝ (Fin D)) (s : Fin N → S) (z : Fin N → ℝ)
    {reg : ℝ} (hreg : 0 < reg) (p : S) :
    |rfPosteriorMean φHat s z reg p| ≤
      ‖WithLp.toLp 2 z‖ * reg⁻¹ *
        ‖WithLp.toLp 2 (kernelEvalVec (fun a b ↦ ⟪φHat a, φHat b⟫_ℝ) s p)‖ := by
  let kHat : S → S → ℝ := fun a b ↦ ⟪φHat a, φHat b⟫_ℝ
  rw [rfPosteriorMean_eq_gpPosteriorMean φHat kHat (fun _ _ ↦ rfl) s z hreg p, gpPosteriorMean_def]
  let y : Fin N → ℝ := kernelEvalVec kHat s p
  let v : Fin N → ℝ := (kernelGramMatrix kHat s + reg • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ y
  have hi : dotProduct z v = ⟪WithLp.toLp 2 z, WithLp.toLp 2 v⟫_ℝ := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  simpa [← hi, mul_assoc] using (abs_real_inner_le_norm (WithLp.toLp 2 z) (WithLp.toLp 2 v)).trans
    (mul_le_mul_of_nonneg_left (cw_norm_inv_gram_add_smul_one_mulVec_le
      ((TauCeti.posSemidef_of_inner_eq fun _ _ ↦ rfl).submatrix s) hreg y) (norm_nonneg _))

private lemma cw_rfPosteriorStd_le {S : Type*} {N D : ℕ}
    (φHat : S → EuclideanSpace ℝ (Fin D)) (s : Fin N → S) {reg : ℝ} (hreg : 0 < reg) (p : S) :
    rfPosteriorStd φHat s reg p ≤ Real.sqrt ⟪φHat p, φHat p⟫_ℝ := by
  rw [rfPosteriorStd_def, rfPosteriorVar_eq_gpPosteriorVar φHat
    (fun a b ↦ ⟪φHat a, φHat b⟫_ℝ) (fun _ _ ↦ rfl) s hreg p]
  exact Real.sqrt_le_sqrt (gpPosteriorVar_le_kernel_diag
    (TauCeti.posSemidef_of_inner_eq (Φ₀ := φHat) (fun _ _ ↦ rfl)) s hreg p)

private noncomputable def cwDomain : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2

private def cwX : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ WithLp.toLp 2 ![(i.1 : ℝ)]

private def cwU : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  fun i ↦ WithLp.toLp 2 ![if i = 0 then (1 : ℝ) else (-1 : ℝ)]

private abbrev cwS : Fin 2 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  fun i ↦ (cwX i, cwU i)

private def cwUTest : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]

private lemma cwX_mem (i : Fin 2) : cwX i ∈ cwDomain := by
  rw [cwDomain, Metric.mem_closedBall, dist_zero_right,
    ← sq_le_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2]
  fin_cases i <;> simp [cwX]

private lemma cw_zero_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ cwDomain := by
  simp [cwDomain, Metric.mem_closedBall]

private lemma cwX_ne : cwX 0 ≠ cwX 1 := fun h ↦ by
  simpa [cwX] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h

private lemma cwU_ne (i : Fin 2) : cwU i ≠ 0 := fun h ↦ by
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
  fin_cases i <;> simp [cwU] at this

private lemma cwU_zero_ne_one : cwU 0 ≠ cwU 1 := fun h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
  simp [cwU] at h0
  linarith

private lemma cwU_norm_sq (i : Fin 2) : ‖cwU i‖ ^ 2 = 1 := by
  rw [PiLp.norm_sq_eq_of_L2]; fin_cases i <;> simp [cwU]

private lemma cwUTest_norm_sq : ‖cwUTest‖ ^ 2 = 1 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [cwUTest]

private lemma cwUTest_ne : cwUTest ≠ 0 := fun h ↦ by
  simpa [cwUTest] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h

private lemma sum_norm_sq_cwU_add_two :
    (∑ i : Fin 2, ‖cwU i‖ ^ 2) + ((2 : ℕ) : ℝ) = 4 := by
  rw [Fin.sum_univ_two, cwU_norm_sq 0, cwU_norm_sq 1]; norm_num

private lemma cw_lieDeriv_0 (u' : EuclideanSpace ℝ (Fin 1)) :
    lieDeriv cwC cwDyn 0 u' = u'.ofLp 0 + 1 := by
  rw [← sum_augControl_mul_lieDerivComponents_eq cwC cwDyn 0 u', Fin.sum_univ_castSucc,
    Fin.sum_univ_one, augControl_castSucc, augControl_last, one_mul, cw_lieDerivComponents,
    cw_lieDerivComponents]
  simp

private lemma cw_lieDeriv_nontrivial :
    ∃ x' u₁ u₂, lieDeriv cwC cwDyn x' u₁ ≠ lieDeriv cwC cwDyn x' u₂ :=
  ⟨0, 0, cwUTest, by rw [cw_lieDeriv_0, cw_lieDeriv_0]; simp [cwUTest]⟩

private lemma cw_abs_lieDeriv_le (i : Fin 2) :
    |lieDeriv cwC cwDyn (cwX i) (cwU i)| ≤ 2 := by
  rw [← sum_augControl_mul_lieDerivComponents_eq cwC cwDyn (cwX i) (cwU i),
    Fin.sum_univ_castSucc, Fin.sum_univ_one, augControl_castSucc, augControl_last, one_mul,
    cw_lieDerivComponents, cw_lieDerivComponents]
  fin_cases i
  · have hcos := abs_le.mp (Real.abs_cos_le_one ((cwX 0).ofLp 0))
    have hu0 : (cwU 0).ofLp 0 = 1 := by simp [cwU]
    change |(cwU 0).ofLp 0 * Real.cos ((cwX 0).ofLp 0) + Real.cos ((cwX 0).ofLp 0)| ≤ 2
    rw [hu0]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hu1 : (cwU 1).ofLp 0 = -1 := by simp [cwU]
    change |(cwU 1).ofLp 0 * Real.cos ((cwX 1).ofLp 0) + Real.cos ((cwX 1).ofLp 0)| ≤ 2
    rw [hu1]
    norm_num

private lemma cwPsi_nonconst {sgn : ℝ} (hsgn : sgn ≠ 0) :
    cwPsi sgn 0 0 ≠ cwPsi sgn 0 (cwX 1) := fun h ↦ by
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
  simp only [cwPsi, cwPhiComp, cwX, PiLp.smul_apply, smul_eq_mul, Fin.val_one, Nat.cast_one,
    PiLp.zero_apply, Real.sin_zero, mul_zero, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  have hsin := (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne'
  rcases mul_eq_zero.mp h1.symm with h0 | h0
  · exact hsgn (by linarith)
  · exact hsin h0

private lemma cw_norm_adpBasis_le {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    (x' u' : EuclideanSpace ℝ (Fin 1)) (hu' : ‖u'‖ ^ 2 = 1) :
    ‖adpBasis (cwPsi sgn) x' u'‖ ≤ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), ← real_inner_self_eq_norm_sq,
    inner_adpBasis_eq]
  simp_rw [cwPsi_inner hsgn]
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add, augControl_castSucc,
    augControl_last, sub_self, PiLp.zero_apply, Real.cos_zero, mul_one, one_mul]
  rw [show (Fin.last 0 : Fin 1) = 0 from rfl]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one] at hu'
  simp only [Real.norm_eq_abs, sq_abs] at hu'
  nlinarith

private lemma cw_norm_adBasis_le {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    (x' u' : EuclideanSpace ℝ (Fin 1)) (hu' : ‖u'‖ ^ 2 = 1) :
    ‖adBasis (cwPsi sgn) x' u'‖ ≤ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), ← real_inner_self_eq_norm_sq,
    inner_adBasis_eq]
  simp_rw [cwPsi_inner hsgn]
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add, augControl_castSucc,
    augControl_last, sub_self, PiLp.zero_apply, Real.cos_zero, mul_one, one_mul]
  rw [show (Fin.last 0 : Fin 1) = 0 from rfl]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one] at hu'
  simp only [Real.norm_eq_abs, sq_abs] at hu'
  have hlin : u'.ofLp 0 ≤ 1 := by nlinarith
  nlinarith

private lemma cw_abs_adpKernel_le_two (x' x'' u' u'' : EuclideanSpace ℝ (Fin 1))
    (hu' : ‖u'‖ ^ 2 = 1) (hu'' : ‖u''‖ ^ 2 = 1) :
    |adpKernel cwKComp (x', u') (x'', u'')| ≤ 2 := by
  rw [adpKernel_apply, Fin.sum_univ_one]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one] at hu' hu''
  simp only [Real.norm_eq_abs, sq_abs] at hu' hu''
  have h1 : |u'.ofLp 0| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have h2 : |u''.ofLp 0| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hc : |cwKComp (Fin.castSucc 0) x' x''| ≤ 1 := by
    simpa [cwKComp, cwKappa] using Real.abs_cos_le_one _
  have hc' : |cwKComp (Fin.last 1) x' x''| ≤ 1 := by
    simpa [cwKComp, cwKappa] using Real.abs_cos_le_one _
  have hm : |u'.ofLp 0 * cwKComp (Fin.castSucc 0) x' x'' * u''.ofLp 0| ≤ 1 := by
    rw [abs_mul, abs_mul]
    calc |u'.ofLp 0| * |cwKComp (Fin.castSucc 0) x' x''| * |u''.ofLp 0|
        ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul h1 hc (abs_nonneg _) zero_le_one) h2
          (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  exact (abs_add_le _ _).trans ((add_le_add hm hc').trans_eq (by norm_num))

private lemma cw_abs_adKernel_le_four (x' x'' u' u'' : EuclideanSpace ℝ (Fin 1))
    (hu' : ‖u'‖ ^ 2 = 1) (hu'' : ‖u''‖ ^ 2 = 1) :
    |adKernel cwKappa (x', u') (x'', u'')| ≤ 4 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one] at hu' hu''
  simp only [Real.norm_eq_abs, sq_abs] at hu' hu''
  have haug : ∀ (v : EuclideanSpace ℝ (Fin 1)), v.ofLp 0 ^ 2 = 1 →
      ∀ l : Fin 2, |(augControl v).ofLp l| ≤ 1 := fun v hv l ↦ by
    induction l using Fin.lastCases with
    | last => rw [augControl_last]; norm_num
    | cast j =>
      obtain rfl : j = 0 := Subsingleton.elim j 0
      rw [augControl_castSucc]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hm : ∀ i j : Fin 2, |adKernelMatrix cwKappa x' x'' i j| ≤ 1 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rw [adKernelMatrix_apply_diag]
      simpa [cwKappa] using Real.abs_cos_le_one _
    · rw [adKernelMatrix_apply_offDiag cwKappa x' x'' hij]
      rw [cwKappa, cwKappa, abs_mul]
      nlinarith [Real.abs_cos_le_one (x'.ofLp 0), Real.abs_cos_le_one (x''.ofLp 0),
        abs_nonneg (Real.cos (x'.ofLp 0)), abs_nonneg (Real.cos (x''.ofLp 0))]
  rw [adKernel_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin 2, |∑ j : Fin 2,
          (augControl u').ofLp i * adKernelMatrix cwKappa x' x'' i j * (augControl u'').ofLp j|
      ≤ ∑ i : Fin 2, ∑ j : Fin 2,
          |(augControl u').ofLp i * adKernelMatrix cwKappa x' x'' i j * (augControl u'').ofLp j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 2, ∑ _ : Fin 2, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        calc |(augControl u').ofLp i| * |adKernelMatrix cwKappa x' x'' i j| *
              |(augControl u'').ofLp j|
            ≤ 1 * 1 * 1 := mul_le_mul
              (mul_le_mul (haug u' hu' i) (hm i j) (abs_nonneg _) zero_le_one)
              (haug u'' hu'' j) (abs_nonneg _) (by norm_num)
          _ = 1 := by norm_num
    _ = 4 := by norm_num

private lemma cw_mem_rfCcfSocpFeasible {D : ℕ}
    (k : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ)
    (hk_psd : Matrix.PosSemidef k) (hk_sum : ∑ i : Fin 2, k (cwS i) (cwS i) ≤ 8)
    (φHat : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin D))
    (hφ_s : ∀ i : Fin 2, ‖φHat (cwS i)‖ ≤ 2) (hφ_t : ‖φHat (0, cwUTest)‖ ≤ 2)
    (B ε_eff : ℝ) (hB0 : 0 ≤ B) (hB2 : B ≤ 2) (hε0 : 0 ≤ ε_eff) (hε2 : ε_eff ≤ 2)
    (ηv : Fin 2 → ℝ) (hη : ∀ i : Fin 2, ηv i ∈ Set.Icc (-1 : ℝ) 1) :
    let β := prop2Beta k cwS B 1 100 (1 / 16)
    let B_z := prop2DataBound k cwS B 1
    cwUTest ∈ rfCcfSocpFeasible
      (fun u' ↦ rfPosteriorMean φHat cwS
        (fun i ↦ lieDeriv cwC cwDyn (cwX i) (cwU i) + ηv i) 100 (0, u'))
      (fun u' ↦ rfPosteriorStd φHat cwS 100 (0, u'))
      β 1 (prop2UncondNu cwU 100 β ε_eff B_z 8) 0
      (prop2UncondDelta cwU 100 β ε_eff B_z 8) ((fun r ↦ r - 1000) (cwC 0)) := by
  intro β B_z
  have hβ_nn : 0 ≤ β := by dsimp [β]; rw [prop2Beta_def]; positivity
  have hβ_le : β ≤ 3 := by
    have hinfo_nn := infoGain_nonneg hk_psd 100 (by norm_num) cwS
    have hinfo_le : infoGain k 100 cwS ≤ 1 := by
      have h1 := infoGain_le_half_sum_diag hk_psd 100 (by norm_num) cwS
      linarith
    have hlog_nn : 0 ≤ Real.log (1 / (1 / 16 : ℝ)) := Real.log_nonneg (by norm_num)
    have hlog_le : Real.log (1 / (1 / 16 : ℝ)) ≤ 4 := by
      rw [show (1 / (1 / 16 : ℝ)) = (2 : ℝ) ^ 4 by norm_num]
      exact (log_two_pow_lt (by norm_num : 4 ≠ 0)).le
    have hsqrt1 : Real.sqrt (2 * infoGain k 100 cwS * Real.log (1 / (1 / 16 : ℝ))) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    dsimp only [β]; rw [prop2Beta_def]
    linarith [Real.sqrt_le_iff.mpr (show (0 : ℝ) ≤ 1 ∧ (100 : ℝ)⁻¹ * (2 * infoGain k 100 cwS +
      2 * Real.sqrt (2 * infoGain k 100 cwS * Real.log (1 / (1 / 16 : ℝ))) +
      2 * Real.log (1 / (1 / 16 : ℝ))) ≤ 1 ^ 2 from ⟨by norm_num, by linarith⟩)]
  have hB_z_nn : 0 ≤ B_z := by dsimp [B_z]; rw [prop2DataBound_def]; positivity
  have hk_sum_nn : 0 ≤ ∑ i : Fin 2, k (cwS i) (cwS i) :=
    Finset.sum_nonneg fun i _ ↦ hk_psd.diag_nonneg
  have hB_z_le : B_z ≤ 8 := by
    dsimp only [B_z]; rw [prop2DataBound_def]
    have hrt1 : Real.sqrt (∑ i : Fin 2, k (cwS i) (cwS i)) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hrt2 : Real.sqrt ((2 : ℕ) : ℝ) ≤ 2 := by
      push_cast; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    nlinarith [Real.sqrt_nonneg (∑ i : Fin 2, k (cwS i) (cwS i)), Real.sqrt_nonneg ((2 : ℕ) : ℝ)]
  have hrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcvar_nn : 0 ≤ prop2UncondCVar cwU 100 ε_eff 8 := by
    rw [prop2UncondCVar_def]; exact Real.sqrt_nonneg _
  have hcvar_le : prop2UncondCVar cwU 100 ε_eff 8 ≤ 2 := by
    rw [prop2UncondCVar_def, sum_norm_sq_cwU_add_two]; dsimp only; rw [hrt4]
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; nlinarith
  have hcoeff : prop2UncondNu cwU 100 β ε_eff B_z 8 ≤ 7 ∧
      prop2UncondDelta cwU 100 β ε_eff B_z 8 ≤ 7 := by
    rw [prop2UncondNu_def, prop2UncondDelta_def, sum_norm_sq_cwU_add_two]; dsimp only; rw [hrt4]
    refine ⟨?_, ?_⟩ <;> nlinarith
  have hstd_nn : 0 ≤ rfPosteriorStd φHat cwS 100 (0, cwUTest) := by
    rw [rfPosteriorStd_def]; exact Real.sqrt_nonneg _
  have hstd_le : rfPosteriorStd φHat cwS 100 (0, cwUTest) ≤ 2 := by
    refine (cw_rfPosteriorStd_le φHat cwS (by norm_num) (0, cwUTest)).trans ?_
    rw [real_inner_self_eq_norm_sq]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [norm_nonneg (φHat (0, cwUTest))]⟩
  have hmean_le :
      rfPosteriorMean φHat cwS (fun i ↦ lieDeriv cwC cwDyn (cwX i) (cwU i) + ηv i) 100
        (0, cwUTest) ≤ 1 := by
    let kHat := fun a b ↦ ⟪φHat a, φHat b⟫_ℝ
    let z : Fin 2 → ℝ := fun i ↦ lieDeriv cwC cwDyn (cwX i) (cwU i) + ηv i
    have hz : ∀ i : Fin 2, |z i| ≤ 3 := fun i ↦
      (abs_add_le _ _).trans (by
        linarith [cw_abs_lieDeriv_le i, abs_le.mpr (hη i)])
    have hz_norm : ‖WithLp.toLp 2 z‖ ≤ 5 := by
      have hsq : ‖WithLp.toLp 2 z‖ ^ 2 ≤ 5 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        have h0 := (sq_abs (z 0)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg (z 0)) (hz 0) 2)
        have h1 := (sq_abs (z 1)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg (z 1)) (hz 1) 2)
        nlinarith
      nlinarith [norm_nonneg (WithLp.toLp 2 z)]
    have hkHat_norm : ‖WithLp.toLp 2 (kernelEvalVec kHat cwS (0, cwUTest))‖ ≤ 6 := by
      have hsq : ‖WithLp.toLp 2 (kernelEvalVec kHat cwS (0, cwUTest))‖ ^ 2 ≤ 6 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, kernelEvalVec_apply, kHat]
        have hle (i : Fin 2) : |⟪φHat (cwS i), φHat (0, cwUTest)⟫_ℝ| ≤ 4 :=
          (abs_real_inner_le_norm _ _).trans
            (by nlinarith [hφ_s i, hφ_t, norm_nonneg (φHat (cwS i)), norm_nonneg (φHat (0,
              cwUTest))])
        have h0 := (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hle 0) 2)
        have h1 := (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hle 1) 2)
        nlinarith
      nlinarith [norm_nonneg (WithLp.toLp 2 (kernelEvalVec kHat cwS (0, cwUTest)))]
    have hm := cw_abs_rfPosteriorMean_le φHat cwS z (by norm_num : (0 : ℝ) < 100) (0, cwUTest)
    exact (le_abs_self _).trans (hm.trans (by
      nlinarith [norm_nonneg (WithLp.toLp 2 z),
        norm_nonneg (WithLp.toLp 2 (kernelEvalVec kHat cwS (0, cwUTest)))]))
  have huT_norm : ‖cwUTest‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [cwUTest]
  have hC0 : cwC 0 - 1000 = -1000 := by simp [cwC]
  dsimp only
  rw [mem_rfCcfSocpFeasible_iff, huT_norm, hC0]
  nlinarith [mul_le_mul hβ_le hstd_le hstd_nn (by norm_num), hcoeff.1, hcoeff.2]

/-- Unconditional non-degenerate joint witness for `rfCcfSocp_probabilistic_safety_adp_union_bound`
with `n = 1, m = 1, N = 2, D = 2`, bounded state domain `𝒳 = Metric.closedBall 0 2`, distinct
training states `x 0 ≠ x 1`, nonzero controls `∀ i, u i ≠ 0` and `u 0 ≠ u 1`, non-constant cosine
kernels `cwKComp`, nonzero weights `w_comp`, control-dependent `cwC` and `cwDyn`, i.i.d.
Rademacher noise and random features on `Measure.infinitePi`, `0 < δ₁`, `0 < δ₂`, `δ₁ + δ₂ < 1`,
and `uTest ≠ 0`. -/
theorem rfCcfSocp_probabilistic_safety_adp_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N D : ℕ) (_ : NeZero N)
      (H : Fin 2 → Type) (_ : ∀ i, NormedAddCommGroup (H i)) (_ : ∀ i, InnerProductSpace ℝ (H i))
      (φ_comp : ∀ i, EuclideanSpace ℝ (Fin 1) → H i)
      (k_comp : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (ψ : Ω → Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin D))
      (C : EuclideanSpace ℝ (Fin 1) → ℝ) (α : ℝ → ℝ) (dyn : ControlAffineDynamics 1 1)
      (w_comp : ∀ i, H i) (B_comp : Fin 2 → ℝ)
      (x : Fin N → EuclideanSpace ℝ (Fin 1)) (u : Fin N → EuclideanSpace ℝ (Fin 1))
      (xTest : EuclideanSpace ℝ (Fin 1)) (𝒳 : Set (EuclideanSpace ℝ (Fin 1)))
      (σN reg δ₁ δ₂ ε κ : ℝ) (η : Fin N → Ω → ℝ)
      (a₀ a₁ : EuclideanSpace ℝ (Fin 1)),
      2 ≤ N ∧ 2 ≤ D ∧ (∃ R : ℝ, 0 < R ∧ 𝒳 = Metric.closedBall 0 R) ∧
      (∀ i, x i ∈ 𝒳) ∧ xTest ∈ 𝒳 ∧ x 0 ≠ x 1 ∧ (∀ i, u i ≠ 0) ∧ u 0 ≠ u 1 ∧
      a₀ ∈ 𝒳 ∧ a₁ ∈ 𝒳 ∧ k_comp 0 a₀ a₀ ≠ k_comp 0 a₀ a₁ ∧
      (∀ᵐ ω ∂P, ψ ω 0 a₀ ≠ ψ ω 0 a₁) ∧
      (∃ x' u₁ u₂, lieDeriv C dyn x' u₁ ≠ lieDeriv C dyn x' u₂) ∧
      (∀ i a b, ⟪φ_comp i a, φ_comp i b⟫_ℝ = k_comp i a b) ∧
      (∀ i, w_comp i ≠ 0) ∧ (∀ i, 0 < B_comp i) ∧ (∀ i, ‖w_comp i‖ ≤ B_comp i) ∧
      (∀ i x', ⟪w_comp i, φ_comp i x'⟫_ℝ = lieDerivComponents C dyn i x') ∧
      0 < σN ∧ 0 < reg ∧ σN ^ 2 ≤ reg ∧ 0 < δ₁ ∧ δ₁ ≤ 1 ∧ 0 < δ₂ ∧ δ₁ + δ₂ < 1 ∧ 0 < ε ∧
      (∀ x', dyn.actuation x' ≠ 0) ∧
      P {ω : Ω | ¬ ∀ i, ∀ a ∈ 𝒳, ∀ b ∈ 𝒳, |k_comp i a b - ⟪ψ ω i a, ψ ω i b⟫_ℝ| ≤ ε} ≤
        ENNReal.ofReal δ₂ ∧
      iIndepFun η P ∧ (∀ i, AEMeasurable (η i) P) ∧
      (∀ i, ∀ᵐ ω ∂P, η i ω ∈ Set.Icc (-σN) σN) ∧ (∀ i, ∫ ω, η i ω ∂P = 0) ∧
      let s := fun i ↦ (x i, u i)
      let B := Real.sqrt (∑ i : Fin 2, B_comp i ^ 2)
      let β := prop2Beta (adpKernel k_comp) s B σN reg δ₁
      let B_z := prop2DataBound (adpKernel k_comp) s B σN
      let uTest : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
      uTest ≠ 0 ∧
      ‖WithLp.toLp 2 (kernelEvalVec (adpKernel k_comp) s (xTest, uTest))‖ ≤ κ ∧
      1 - (δ₁ + δ₂) ≤ P.real {ω : Ω |
        uTest ∈ rfCcfSocpFeasible
          (fun u' ↦ rfPosteriorMean (fun p ↦ adpBasis (ψ ω) p.1 p.2) s
            (fun i ↦ lieDeriv C dyn (x i) (u i) + η i ω) reg (xTest, u'))
          (fun u' ↦ rfPosteriorStd (fun p ↦ adpBasis (ψ ω) p.1 p.2) s reg (xTest, u'))
          β 1 (prop2UncondNu u reg β ε B_z κ) 0 (prop2UncondDelta u reg β ε B_z κ) (α (C xTest)) ∧
        uTest ∈ ccfQpFeasible C α dyn xTest} := by
  obtain ⟨hindep, hmeas, hbdd, hmean, hae0⟩ := cw_infinitePi_rademacher
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ TauCeti.Probability.rademacherMeasure
  let η : Fin 2 → (ℕ → ℝ) → ℝ := fun i ω ↦ ω (i.1 + 1)
  let ψ : (ℕ → ℝ) → Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ cwPsi (ω 0)
  let H : Fin 2 → Type := fun _ ↦ EuclideanSpace ℝ (Fin 2)
  let w_comp : ∀ i : Fin 2, H i := fun _ ↦ WithLp.toLp 2 ![1, 0]
  let B_comp : Fin 2 → ℝ := fun _ ↦ 1
  have hw_ne : ∀ i : Fin 2, w_comp i ≠ 0 := fun i h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp [w_comp] at this
  have hw_norm : ∀ i : Fin 2, ‖w_comp i‖ ≤ B_comp i := fun i ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), PiLp.norm_sq_eq_of_L2]
    simp [w_comp, Fin.sum_univ_two]
  have hrep : ∀ i x', ⟪w_comp i, cwPhiComp i x'⟫_ℝ = lieDerivComponents cwC cwDyn i x' := by
    intro i x'
    rw [cw_lieDerivComponents i x', PiLp.inner_apply, Fin.sum_univ_two]
    simp [w_comp, cwPhiComp]
  have hk_ne : cwKComp 0 0 0 ≠ cwKComp 0 0 (cwX 1) := by
    simpa only [cwKComp, cwKappa, sub_self, PiLp.zero_apply, Real.cos_zero, zero_sub,
      PiLp.neg_apply, cwX, Matrix.cons_val_zero, Fin.val_one, Nat.cast_one, Real.cos_neg] using
      (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_nonneg⟩
        ⟨zero_le_one, by linarith [Real.two_le_pi]⟩ zero_lt_one).ne'
  have hae_nonconst : ∀ᵐ ω ∂P, ψ ω 0 0 ≠ ψ ω 0 (cwX 1) :=
    hae0.mono fun ω h ↦ cwPsi_nonconst (by rcases h with h | h <;> rw [h] <;> norm_num)
  have hbad_rf : P {ω : ℕ → ℝ | ¬ ∀ i, ∀ a ∈ cwDomain, ∀ b ∈ cwDomain,
      |cwKComp i a b - ⟪ψ ω i a, ψ ω i b⟫_ℝ| ≤ 1 / 2} ≤ ENNReal.ofReal (1 / 4) := by
    have hzero : P {ω : ℕ → ℝ | ¬ ∀ i, ∀ a ∈ cwDomain, ∀ b ∈ cwDomain,
        |cwKComp i a b - ⟪ψ ω i a, ψ ω i b⟫_ℝ| ≤ 1 / 2} = 0 := by
      rw [← ae_iff]
      filter_upwards [hae0] with ω hω
      have hsq : (ω 0) ^ 2 = 1 := by rcases hω with h | h <;> rw [h] <;> norm_num
      exact fun i a _ b _ ↦ cwPsi_diag_approx hsq i a b
    rw [hzero]; exact bot_le
  have hκ_adp :
      ‖WithLp.toLp 2 (kernelEvalVec (adpKernel cwKComp) cwS (0, cwUTest))‖ ≤ 8 := by
    have hsq :
        ‖WithLp.toLp 2 (kernelEvalVec (adpKernel cwKComp) cwS (0, cwUTest))‖ ^ 2 ≤ 8 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, kernelEvalVec_apply, cwS]
      have h0 := (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _)
        (cw_abs_adpKernel_le_two (cwX 0) 0 (cwU 0) cwUTest (cwU_norm_sq 0) cwUTest_norm_sq) 2)
      have h1 := (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _)
        (cw_abs_adpKernel_le_two (cwX 1) 0 (cwU 1) cwUTest (cwU_norm_sq 1) cwUTest_norm_sq) 2)
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 (kernelEvalVec (adpKernel cwKComp) cwS (0, cwUTest)))]
  refine ⟨ℕ → ℝ, inferInstance, P, inferInstance, 2, 2, inferInstance, H,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, cwPhiComp, cwKComp, ψ, cwC,
    (fun r ↦ r - 1000), cwDyn, w_comp, B_comp, cwX, cwU, 0, cwDomain, 1, 100, 1 / 16, 1 / 4,
    1 / 2, 8, η, 0, cwX 1, le_rfl, le_rfl, ⟨2, by norm_num, rfl⟩, cwX_mem, cw_zero_mem,
    cwX_ne, cwU_ne, cwU_zero_ne_one, cw_zero_mem, cwX_mem 1, hk_ne, hae_nonconst,
    cw_lieDeriv_nontrivial, cwPhiComp_inner, hw_ne, fun _ ↦ by norm_num, hw_norm, hrep,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, cwDyn_act_ne, hbad_rf, hindep, hmeas, hbdd, hmean, cwUTest_ne, hκ_adp, ?_⟩
  have hsafety := rfCcfSocp_probabilistic_safety_adp_union_bound H cwPhiComp cwKComp
    cwPhiComp_inner ψ cwC (fun r ↦ r - 1000) cwDyn w_comp B_comp hw_norm hrep
    cwX cwU 0 cwDomain cwX_mem cw_zero_mem (σN := 1) (reg := 100) (δ₁ := 1 / 16) (δ₂ := 1 / 4)
    (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hbad_rf hindep hmeas hbdd hmean
  dsimp only at hsafety ⊢
  rw [← measureReal_inter_ae _ {ω : ℕ → ℝ | (ω 0 = 1 ∨ ω 0 = -1) ∧
    (∀ i : Fin 2, η i ω ∈ Set.Icc (-1 : ℝ) 1)} (hae0.and (ae_all_iff.mpr hbdd))] at hsafety
  refine hsafety.trans (measureReal_mono fun ω ⟨hω_safe, hω_pm, hω_bdd⟩ ↦ ?_)
  have hsq : (ω 0) ^ 2 = 1 := by rcases hω_pm with h | h <;> rw [h] <;> norm_num
  have hadp_psd : Matrix.PosSemidef (adpKernel cwKComp) :=
    posSemidef_adpKernel cwKComp fun i ↦ TauCeti.posSemidef_of_inner_eq (cwPhiComp_inner i)
  have hadp_sum : ∑ i : Fin 2, adpKernel cwKComp (cwS i) (cwS i) ≤ 8 := by
    rw [Fin.sum_univ_two]
    have h0 := (le_abs_self _).trans
      (cw_abs_adpKernel_le_two (cwX 0) (cwX 0) (cwU 0) (cwU 0) (cwU_norm_sq 0) (cwU_norm_sq 0))
    have h1 := (le_abs_self _).trans
      (cw_abs_adpKernel_le_two (cwX 1) (cwX 1) (cwU 1) (cwU 1) (cwU_norm_sq 1) (cwU_norm_sq 1))
    linarith
  have hB2 : Real.sqrt (∑ i : Fin 2, B_comp i ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; simp [B_comp]; norm_num
  have hmem := cw_mem_rfCcfSocpFeasible (adpKernel cwKComp) hadp_psd hadp_sum
    (fun p ↦ adpBasis (ψ ω) p.1 p.2)
    (fun i ↦ cw_norm_adpBasis_le hsq (cwX i) (cwU i) (cwU_norm_sq i))
    (cw_norm_adpBasis_le hsq 0 cwUTest cwUTest_norm_sq)
    (Real.sqrt (∑ i : Fin 2, B_comp i ^ 2)) (1 / 2)
    (Real.sqrt_nonneg _) hB2 (by norm_num) (by norm_num) (fun i ↦ η i ω) hω_bdd
  exact ⟨hmem, hω_safe cwUTest 8 hκ_adp hmem⟩

/-- Unconditional non-degenerate joint witness for `rfCcfSocp_probabilistic_safety_ad_union_bound`
with `n = 1, m = 1, N = 2, D = 2`, bounded state domain `𝒳 = Metric.closedBall 0 2`, distinct
training states `x 0 ≠ x 1`, nonzero controls `∀ i, u i ≠ 0` and `u 0 ≠ u 1`, non-constant cosine
shift-invariant kernels `cwKappa`, centered non-constant RKHS components `f i 0 = 1 ≠ 0`,
control-dependent `cwC` and `cwDyn`, i.i.d. Rademacher noise and random features on
`Measure.infinitePi`, `0 < δ₁`, `0 < δ₂`, `δ₁ + δ₂ < 1`, and `uTest ≠ 0`. -/
theorem rfCcfSocp_probabilistic_safety_ad_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N D : ℕ) (_ : NeZero N)
      (H : Fin 2 → Type) (_ : ∀ i, NormedAddCommGroup (H i)) (_ : ∀ i, InnerProductSpace ℝ (H i))
      (_ : ∀ i, CompleteSpace (H i)) (_ : ∀ i, RKHS ℝ (H i) (EuclideanSpace ℝ (Fin 1)) ℝ)
      (κ_comp : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (ψ : Ω → Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin D))
      (C : EuclideanSpace ℝ (Fin 1) → ℝ) (α : ℝ → ℝ) (dyn : ControlAffineDynamics 1 1)
      (f : ∀ i, H i) (c : ℝ) (B_comp : Fin 2 → ℝ)
      (x : Fin N → EuclideanSpace ℝ (Fin 1)) (u : Fin N → EuclideanSpace ℝ (Fin 1))
      (xTest : EuclideanSpace ℝ (Fin 1)) (𝒳 : Set (EuclideanSpace ℝ (Fin 1)))
      (σN reg δ₁ δ₂ ε κ : ℝ) (η : Fin N → Ω → ℝ)
      (a₀ a₁ : EuclideanSpace ℝ (Fin 1)),
      2 ≤ N ∧ 2 ≤ D ∧ (∃ R : ℝ, 0 < R ∧ 𝒳 = Metric.closedBall 0 R) ∧
      (∀ i, x i ∈ 𝒳) ∧ xTest ∈ 𝒳 ∧ x 0 ≠ x 1 ∧ (∀ i, u i ≠ 0) ∧ u 0 ≠ u 1 ∧
      a₀ ∈ 𝒳 ∧ a₁ ∈ 𝒳 ∧ κ_comp 0 0 ≠ κ_comp 0 a₁ ∧
      (∀ᵐ ω ∂P, ψ ω 0 a₀ ≠ ψ ω 0 a₁) ∧
      (∃ x' u₁ u₂, lieDeriv C dyn x' u₁ ≠ lieDeriv C dyn x' u₂) ∧
      (∀ i x x', RKHS.kernel (H i) x x' 1 = κ_comp i (x - x')) ∧
      (∀ i, κ_comp i 0 = 1) ∧
      c ≠ 0 ∧ (∀ i, f i 0 = c) ∧ (∀ i, f i ≠ 0) ∧
      (∀ i, 0 < B_comp i) ∧ (∀ i, ‖f i‖ ≤ B_comp i) ∧
      (∀ i x', f i x' = lieDerivComponents C dyn i x') ∧
      0 < σN ∧ 0 < reg ∧ σN ^ 2 ≤ reg ∧ 0 < δ₁ ∧ δ₁ ≤ 1 ∧ 0 < δ₂ ∧ δ₁ + δ₂ < 1 ∧ 0 < ε ∧
      (∀ x', dyn.actuation x' ≠ 0) ∧
      P {ω : Ω | ¬ ((∀ i, ∀ a ∈ 𝒳, ∀ b ∈ 𝒳,
          |κ_comp i (a - b) - ⟪ψ ω i a, ψ ω i b⟫_ℝ| ≤ ε) ∧
        (∀ i j, ∀ a ∈ 𝒳, ∀ b ∈ 𝒳,
          i ≠ j → |κ_comp i a * κ_comp j b - ⟪ψ ω i a, ψ ω j b⟫_ℝ| ≤ ε))} ≤
        ENNReal.ofReal δ₂ ∧
      iIndepFun η P ∧ (∀ i, AEMeasurable (η i) P) ∧
      (∀ i, ∀ᵐ ω ∂P, η i ω ∈ Set.Icc (-σN) σN) ∧ (∀ i, ∫ ω, η i ω ∂P = 0) ∧
      let s := fun i ↦ (x i, u i)
      let B := Real.sqrt (∑ i : Fin 2, B_comp i ^ 2)
      let β := prop2Beta (adKernel κ_comp) s B σN reg δ₁
      let B_z := prop2DataBound (adKernel κ_comp) s B σN
      let uTest : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
      uTest ≠ 0 ∧
      ‖WithLp.toLp 2 (kernelEvalVec (adKernel κ_comp) s (xTest, uTest))‖ ≤ κ ∧
      1 - (δ₁ + δ₂) ≤ P.real {ω : Ω |
        uTest ∈ rfCcfSocpFeasible
          (fun u' ↦ rfPosteriorMean (fun p ↦ adBasis (ψ ω) p.1 p.2) s
            (fun i ↦ lieDeriv C dyn (x i) (u i) + η i ω) reg (xTest, u'))
          (fun u' ↦ rfPosteriorStd (fun p ↦ adBasis (ψ ω) p.1 p.2) s reg (xTest, u'))
          β 1 (prop2UncondNu u reg β (ε * (1 + 1 : ℝ)) B_z κ) 0
          (prop2UncondDelta u reg β (ε * (1 + 1 : ℝ)) B_z κ) (α (C xTest)) ∧
        uTest ∈ ccfQpFeasible C α dyn xTest} := by
  obtain ⟨hindep, hmeas, hbdd, hmean, hae0⟩ := cw_infinitePi_rademacher
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ TauCeti.Probability.rademacherMeasure
  let η : Fin 2 → (ℕ → ℝ) → ℝ := fun i ω ↦ ω (i.1 + 1)
  let ψ : (ℕ → ℝ) → Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ cwPsi (ω 0)
  have hκ_psd : ∀ i : Fin 2,
      Matrix.PosSemidef (fun a b : EuclideanSpace ℝ (Fin 1) ↦ cwKappa i (a - b)) :=
    fun i ↦ TauCeti.posSemidef_of_inner_eq (cwPhiComp_inner i)
  obtain ⟨H₀, instN, instI, instC, instR, hH₀⟩ :=
    ((TauCeti.posSemidef_feature_rkhs_tfae (fun a b ↦ cwKappa 0 (a - b))).out 1 4).mp (hκ_psd 0)
  let H : Fin 2 → Type := fun _ ↦ H₀
  let f₀ : H₀ := RKHS.kerFun H₀ 0 1
  let f : ∀ i : Fin 2, H i := fun _ ↦ f₀
  let B_comp : Fin 2 → ℝ := fun _ ↦ 1
  have hinner0 : ∀ a b : EuclideanSpace ℝ (Fin 1),
      ⟪RKHS.kerFun H₀ a 1, RKHS.kerFun H₀ b 1⟫_ℝ = cwKappa 0 (a - b) :=
    (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hH₀).2
  have hf_eval : ∀ x' : EuclideanSpace ℝ (Fin 1), f₀ x' = Real.cos (x'.ofLp 0) := fun x' ↦ by
    have h1 := RKHS.inner_kerFun x' (1 : ℝ) f₀
    simp only [RCLike.inner_apply, conj_trivial, one_mul] at h1
    rw [← h1]
    simpa [f₀, cwKappa, Real.cos_neg] using hinner0 0 x'
  have hf_sq : ‖f₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hinner0 0 0]; simp [cwKappa]
  have hf_ne : ∀ i : Fin 2, f i ≠ 0 := fun i h0 ↦ by
    have : (‖f₀‖ ^ 2 : ℝ) = 0 := by change (‖f i‖ ^ 2 : ℝ) = 0; rw [h0, norm_zero, sq, mul_zero]
    linarith
  have hf_norm : ∀ i : Fin 2, ‖f i‖ ≤ B_comp i := fun i ↦ by
    change ‖f₀‖ ≤ 1; nlinarith [norm_nonneg f₀]
  have hrep : ∀ i x', f i x' = lieDerivComponents cwC cwDyn i x' := fun i x' ↦ by
    change f₀ x' = _; rw [hf_eval x', cw_lieDerivComponents i x']
  have hshift : ∀ (i : Fin 2) (x x' : EuclideanSpace ℝ (Fin 1)),
      RKHS.kernel (H i) x x' 1 = cwKappa i (x - x') := fun i x x' ↦ hH₀ x x'
  have h0 : ∀ i : Fin 2, cwKappa i 0 = 1 := fun _ ↦ by simp [cwKappa]
  have hκ_ne : cwKappa 0 0 ≠ cwKappa 0 (cwX 1) := by
    simpa only [cwKappa, PiLp.zero_apply, Real.cos_zero, cwX, Matrix.cons_val_zero, Fin.val_one,
      Nat.cast_one] using (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_nonneg⟩
      ⟨zero_le_one, by linarith [Real.two_le_pi]⟩ zero_lt_one).ne'
  have hae_nonconst : ∀ᵐ ω ∂P, ψ ω 0 0 ≠ ψ ω 0 (cwX 1) :=
    hae0.mono fun ω h ↦ cwPsi_nonconst (by rcases h with h | h <;> rw [h] <;> norm_num)
  have hbad_rf : P {ω : ℕ → ℝ | ¬ ((∀ i, ∀ a ∈ cwDomain, ∀ b ∈ cwDomain,
        |cwKappa i (a - b) - ⟪ψ ω i a, ψ ω i b⟫_ℝ| ≤ 1) ∧
      (∀ i j, ∀ a ∈ cwDomain, ∀ b ∈ cwDomain,
        i ≠ j → |cwKappa i a * cwKappa j b - ⟪ψ ω i a, ψ ω j b⟫_ℝ| ≤ 1))} ≤
      ENNReal.ofReal (1 / 4) := by
    have hzero : P {ω : ℕ → ℝ | ¬ ((∀ i, ∀ a ∈ cwDomain, ∀ b ∈ cwDomain,
          |cwKappa i (a - b) - ⟪ψ ω i a, ψ ω i b⟫_ℝ| ≤ 1) ∧
        (∀ i j, ∀ a ∈ cwDomain, ∀ b ∈ cwDomain,
          i ≠ j → |cwKappa i a * cwKappa j b - ⟪ψ ω i a, ψ ω j b⟫_ℝ| ≤ 1))} = 0 := by
      rw [← ae_iff]
      filter_upwards [hae0] with ω hω
      have hsq : (ω 0) ^ 2 = 1 := by rcases hω with h | h <;> rw [h] <;> norm_num
      exact ⟨fun i a _ b _ ↦ (cwPsi_diag_approx hsq i a b).trans (by norm_num),
        fun i j a _ b _ _ ↦ cwPsi_off_approx hsq i j a b⟩
    rw [hzero]; exact bot_le
  have hκ_ad :
      ‖WithLp.toLp 2 (kernelEvalVec (adKernel cwKappa) cwS (0, cwUTest))‖ ≤ 8 := by
    have hsq :
        ‖WithLp.toLp 2 (kernelEvalVec (adKernel cwKappa) cwS (0, cwUTest))‖ ^ 2 ≤ 8 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, kernelEvalVec_apply, cwS]
      have h0 := (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _)
        (cw_abs_adKernel_le_four (cwX 0) 0 (cwU 0) cwUTest (cwU_norm_sq 0) cwUTest_norm_sq) 2)
      have h1 := (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _)
        (cw_abs_adKernel_le_four (cwX 1) 0 (cwU 1) cwUTest (cwU_norm_sq 1) cwUTest_norm_sq) 2)
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 (kernelEvalVec (adKernel cwKappa) cwS (0, cwUTest)))]
  refine ⟨ℕ → ℝ, inferInstance, P, inferInstance, 2, 2, inferInstance, H,
    fun _ ↦ instN, fun _ ↦ instI, fun _ ↦ instC, fun _ ↦ instR, cwKappa, ψ, cwC,
    (fun r ↦ r - 1000), cwDyn, f, 1, B_comp, cwX, cwU, 0, cwDomain, 1, 100, 1 / 16, 1 / 4,
    1, 8, η, 0, cwX 1, le_rfl, le_rfl, ⟨2, by norm_num, rfl⟩, cwX_mem, cw_zero_mem, cwX_ne,
    cwU_ne, cwU_zero_ne_one, cw_zero_mem, cwX_mem 1, hκ_ne, hae_nonconst, cw_lieDeriv_nontrivial,
    hshift, h0, by norm_num, fun _ ↦ by simpa [f] using hf_eval 0, hf_ne, fun _ ↦ by norm_num,
    hf_norm, hrep, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, cwDyn_act_ne, hbad_rf, hindep, hmeas, hbdd, hmean, cwUTest_ne,
    hκ_ad, ?_⟩
  have hsafety := rfCcfSocp_probabilistic_safety_ad_union_bound H cwKappa hshift h0 ψ
    cwC (fun r ↦ r - 1000) cwDyn f 1 (fun _ ↦ by simpa [f] using hf_eval 0) B_comp hf_norm
    hrep cwX cwU 0 cwDomain cwX_mem cw_zero_mem (σN := 1) (reg := 100) (δ₁ := 1 / 16)
    (δ₂ := 1 / 4) (ε := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hbad_rf hindep hmeas hbdd hmean
  dsimp only at hsafety ⊢; simp only [Nat.cast_one] at hsafety
  rw [← measureReal_inter_ae _ {ω : ℕ → ℝ | (ω 0 = 1 ∨ ω 0 = -1) ∧
    (∀ i : Fin 2, η i ω ∈ Set.Icc (-1 : ℝ) 1)} (hae0.and (ae_all_iff.mpr hbdd))] at hsafety
  refine hsafety.trans (measureReal_mono fun ω ⟨hω_safe, hω_pm, hω_bdd⟩ ↦ ?_)
  have hsq : (ω 0) ^ 2 = 1 := by rcases hω_pm with h | h <;> rw [h] <;> norm_num
  have had_psd : Matrix.PosSemidef (adKernel cwKappa) :=
    posSemidef_adKernel cwKappa hκ_psd h0
  have had_sum : ∑ i : Fin 2, adKernel cwKappa (cwS i) (cwS i) ≤ 8 := by
    rw [Fin.sum_univ_two]
    have h0' := (le_abs_self _).trans
      (cw_abs_adKernel_le_four (cwX 0) (cwX 0) (cwU 0) (cwU 0) (cwU_norm_sq 0) (cwU_norm_sq 0))
    have h1' := (le_abs_self _).trans
      (cw_abs_adKernel_le_four (cwX 1) (cwX 1) (cwU 1) (cwU 1) (cwU_norm_sq 1) (cwU_norm_sq 1))
    linarith
  have hB2 : Real.sqrt (∑ i : Fin 2, B_comp i ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; simp [B_comp]; norm_num
  have hmem := cw_mem_rfCcfSocpFeasible (adKernel cwKappa) had_psd had_sum
    (fun p ↦ adBasis (ψ ω) p.1 p.2)
    (fun i ↦ cw_norm_adBasis_le hsq (cwX i) (cwU i) (cwU_norm_sq i))
    (cw_norm_adBasis_le hsq 0 cwUTest cwUTest_norm_sq)
    (Real.sqrt (∑ i : Fin 2, B_comp i ^ 2)) (1 * (1 + 1 : ℝ))
    (Real.sqrt_nonneg _) hB2 (by norm_num) (by norm_num) (fun i ↦ η i ω) hω_bdd
  exact ⟨hmem, hω_safe cwUTest 8 hκ_ad hmem⟩

end CompoundJointWitnesses

end Papers.arxiv_2406_06514
