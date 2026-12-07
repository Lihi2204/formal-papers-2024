module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Gugat, "New Lyapunov functions for
   systems with source terms", arXiv:2410.00671v1, https://arxiv.org/abs/2410.00671. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2410_00671.BastinCoronStability

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Papers.arxiv_2410_00671.BastinCoronResolventBounds
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.Semigroups.Resolvent.Complex
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Full Exponential Stability of the Bastin--Coron System via Gearhart--Prüss

This module proves exponential stability of the closed-loop Bastin--Coron $C_0$-semigroup for all
$L > 0$, $M \ge 0$, $M L < \pi / 2$, and $|k| < 1$, and deduces Proposition 3
(`main.tex:897-918`, $M L < 1/2$, $|k| < 1$) of Martin Gugat, *New Lyapunov functions for
systems with source terms* (`arXiv:2410.00671v1`).

## Main results

- `HyperbolicBalance.bastinCoron_exp_stable_of_lt_pi_div_two`: exponential stability of the
  closed-loop Bastin--Coron $C_0$-semigroup whenever $L > 0$, $0 \le M$, $M L < \pi / 2$, and
  $|k| < 1$, combining the strip resolvent bound from `BastinCoronResolventBounds` with the
  Hille--Yosida Laplace resolvent bound on $\mathrm{Re}\, z > \omega_1$ and a self-contained
  Plancherel / Datko--Pazy Gearhart--Prüss argument on `BastinCoronStateℂ L`.
- `HyperbolicBalance.bastinCoron_proposition3_full`: Proposition 3:
  exponential stability for $0 \le M$, $M L < 1/2$, and $|k| < 1$.

All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal Topology FourierTransform

namespace Papers.arxiv_2410_00671.HyperbolicBalance

/-! ### 4. Self-contained Gearhart--Prüss stability via Plancherel and Datko--Pazy -/

private lemma integral_norm_sq_fourier_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : ℝ → H}
    (hf : Integrable f) (hf₂ : MemLp f 2) :
    ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 := by
  have hF₂ : MemLp (𝓕 f) 2 := hf.memLp_fourier_two hf₂
  have hEq := hf.eLpNorm_fourier_two_eq hf₂
  rw [hF₂.eLpNorm_two_eq_ofReal_sqrt_integral, hf₂.eLpNorm_two_eq_ofReal_sqrt_integral] at hEq
  have hsqrt := (ENNReal.ofReal_eq_ofReal_iff (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp hEq
  exact (Real.sqrt_inj (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)).mp hsqrt

private lemma hasGrowthBound_of_norm_realOperator_le_half {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {S : TauCeti.Semigroups.StronglyContinuousSemigroup H} {M T₀ : ℝ}
    (hb : S.HasGrowthBound 0 M) (hT₀ : 0 < T₀) (hhalf : ‖S.realOperator T₀‖ ≤ 1 / 2) :
    S.HasGrowthBound (-(Real.log 2 / T₀)) (2 * M) := by
  have hM : 1 ≤ M := hb.one_le
  refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound (by linarith)
    fun t ht ↦ ?_
  set n : ℕ := ⌊t / T₀⌋₊
  set r : ℝ := t - (n : ℝ) * T₀
  have hr_nn : 0 ≤ r := sub_nonneg.mpr ((le_div_iff₀ hT₀).mp (Nat.floor_le (div_nonneg ht hT₀.le)))
  have ht_eq : t = r + (n : ℝ) * T₀ := by dsimp only [r]; ring
  have hr_bound : ‖S.realOperator r‖ ≤ M := by simpa [zero_mul] using hb.bound r hr_nn
  have hT₀_nn : ‖S T₀.toNNReal‖ ≤ 1 / 2 := by rwa [← S.realOperator_def]
  have hn_bound : ‖S.realOperator ((n : ℝ) * T₀)‖ ≤ (1 / 2 : ℝ) ^ n := by
    have hnsmul := S.norm_map_nsmul_le_pow T₀.toNNReal hT₀_nn n
    have hcoe : ((n • T₀.toNNReal : ℝ≥0) : ℝ) = (n : ℝ) * T₀ := by
      rw [NNReal.coe_nsmul, Real.coe_toNNReal T₀ hT₀.le, nsmul_eq_mul]
    rwa [← hcoe, S.realOperator_coe]
  have hpow_le : (1 / 2 : ℝ) ^ n ≤ 2 * Real.exp (-(Real.log 2 / T₀) * t) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : (1 / 2 : ℝ) ^ n = Real.exp (-((n : ℝ) * Real.log 2)) := by
      rw [one_div, inv_pow, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have h2 : 2 * Real.exp (-(Real.log 2 / T₀) * t) =
        Real.exp (Real.log 2 - (Real.log 2 / T₀) * t) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num), neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    rw [h1, h2]
    refine Real.exp_le_exp.mpr ?_
    have hdiv : t / T₀ - 1 < (n : ℝ) := by
      have hlt : t / T₀ < (n : ℝ) + 1 := Nat.lt_floor_add_one (t / T₀); linarith
    have hmul : (t / T₀ - 1) * Real.log 2 ≤ (n : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hdiv.le hlog2.le
    have hrew : (t / T₀ - 1) * Real.log 2 = (Real.log 2 / T₀) * t - Real.log 2 := by ring
    linarith
  calc ‖S.realOperator t‖ = ‖S.realOperator (r + (n : ℝ) * T₀)‖ := by rw [← ht_eq]
    _ ≤ ‖S.realOperator r‖ * ‖S.realOperator ((n : ℝ) * T₀)‖ :=
        S.norm_realOperator_add_le r ((n : ℝ) * T₀) hr_nn (by positivity)
    _ ≤ M * (1 / 2 : ℝ) ^ n := mul_le_mul hr_bound hn_bound (norm_nonneg _) (by linarith)
    _ ≤ M * (2 * Real.exp (-(Real.log 2 / T₀) * t)) :=
        mul_le_mul_of_nonneg_left hpow_le (by linarith)
    _ = 2 * M * Real.exp (-(Real.log 2 / T₀) * t) := by ring

private lemma dampedOrbit_plancherel_props {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (hS : S.IsComplexLinear)
    {ω M a : ℝ} (hb : S.HasGrowthBound ω M) (ha : ω < a) (x : H) :
    let f : ℝ → H := Set.indicator (Set.Ioi (0 : ℝ))
      (fun t ↦ Real.exp (-(a * t)) • S.realOperator t x)
    Integrable f ∧ MemLp f 2 ∧
      (∀ ξ : ℝ, 𝓕 f ξ = LinearPMap.resolvent (S.complexGenerator hS)
        ((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) x) ∧
      (∫ t : ℝ, ‖f t‖ ^ 2 =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp ((-2 * a) * t) * ‖S.realOperator t x‖ ^ 2) ∧
      (∫ t : ℝ, ‖f t‖ ^ 2 ≤ (M ^ 2 / (2 * (a - ω))) * ‖x‖ ^ 2) := by
  intro f
  have hmeas : AEStronglyMeasurable f volume :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).smul
      (S.continuous_realOperator_apply x)).aestronglyMeasurable.indicator measurableSet_Ioi
  have hnorm_pt : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖Real.exp (-(a * t)) • S.realOperator t x‖ ≤ M * ‖x‖ * Real.exp (-((a - ω) * t)) := by
    intro t ht
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have h1 : ‖S.realOperator t x‖ ≤ M * Real.exp (ω * t) * ‖x‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hb.bound t ht.out.le) (norm_nonneg x))
    calc Real.exp (-(a * t)) * ‖S.realOperator t x‖
        ≤ Real.exp (-(a * t)) * (M * Real.exp (ω * t) * ‖x‖) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      _ = M * ‖x‖ * (Real.exp (-(a * t)) * Real.exp (ω * t)) := by ring
      _ = M * ‖x‖ * Real.exp (-((a - ω) * t)) := by rw [← Real.exp_add]; congr 2; ring
  have hf_int : Integrable f := by
    refine ((integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (a := -(a - ω)) (by linarith) 0).const_mul
        (M * ‖x‖))).mono' hmeas (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · simpa only [f, Set.indicator_of_mem ht, neg_mul] using hnorm_pt t ht
    · simp [f, ht]
  have hdom2 : IntegrableOn (fun t : ℝ ↦ (M * ‖x‖) ^ 2 * Real.exp (-2 * (a - ω) * t))
      (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (a := -2 * (a - ω)) (by linarith) 0).const_mul ((M * ‖x‖) ^ 2)
  have hpt2 : ∀ t ∈ Set.Ioi (0 : ℝ), ‖Real.exp (-(a * t)) • S.realOperator t x‖ ^ 2 ≤
      (M * ‖x‖) ^ 2 * Real.exp (-2 * (a - ω) * t) := fun t ht ↦ by
    have hexp : Real.exp (-((a - ω) * t)) ^ 2 = Real.exp (-2 * (a - ω) * t) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc ‖Real.exp (-(a * t)) • S.realOperator t x‖ ^ 2
        ≤ (M * ‖x‖ * Real.exp (-((a - ω) * t))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hnorm_pt t ht) 2
      _ = (M * ‖x‖) ^ 2 * Real.exp (-2 * (a - ω) * t) := by rw [mul_pow, hexp]
  have hsq_int : Integrable (fun t : ℝ ↦ ‖f t‖ ^ 2) := by
    refine ((integrable_indicator_iff measurableSet_Ioi).mpr hdom2).mono' (hmeas.norm.pow 2)
      (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · simpa [f, ht, Real.norm_of_nonneg (sq_nonneg _)] using hpt2 t ht
    · simp [f, ht]
  have hf₂ : MemLp f 2 := (memLp_two_iff_integrable_sq_norm hmeas).mpr hsq_int
  have hFour : ∀ ξ : ℝ, 𝓕 f ξ = LinearPMap.resolvent (S.complexGenerator hS)
      ((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) x := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul,
      S.resolvent_complexGenerator_apply hS hb (by simp [ha]) x,
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · simp only [f, Set.indicator_of_mem ht]
      rw [show (Real.exp (-(a * t)) • S.realOperator t x : H) =
          (Complex.ofReal (Real.exp (-(a * t)))) • S.realOperator t x from
            (Complex.coe_smul _ _).symm,
        smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2; push_cast; ring
    · simp [f, ht]
  have hsq_eq : ∫ t : ℝ, ‖f t‖ ^ 2 =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp ((-2 * a) * t) * ‖S.realOperator t x‖ ^ 2 := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · simp only [f, Set.indicator_of_mem ht, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
        mul_pow]
      congr 1; rw [← Real.exp_nat_mul]; congr 1; ring
    · simp [f, ht]
  have hsq_le : ∫ t : ℝ, ‖f t‖ ^ 2 ≤ (M ^ 2 / (2 * (a - ω))) * ‖x‖ ^ 2 := by
    have hrew : (fun t : ℝ ↦ ‖f t‖ ^ 2) = Set.indicator (Set.Ioi (0 : ℝ))
        (fun t ↦ ‖Real.exp (-(a * t)) • S.realOperator t x‖ ^ 2) := by
      ext t; by_cases ht : t ∈ Set.Ioi (0 : ℝ) <;> simp [f, ht]
    rw [hrew, integral_indicator measurableSet_Ioi]
    rw [hrew, integrable_indicator_iff measurableSet_Ioi] at hsq_int
    refine (setIntegral_mono_on hsq_int hdom2 measurableSet_Ioi hpt2).trans_eq ?_
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero]
    have haw : a - ω ≠ 0 := by linarith
    field_simp [haw]
  exact ⟨hf_int, hf₂, hFour, hsq_eq, hsq_le⟩

private lemma exists_neg_growthBound_of_resolvent_bounded_halfPlane
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) (hS : S.IsComplexLinear)
    {δ K : ℝ} (hδ : 0 < δ)
    (hmem : {z : ℂ | -δ < z.re} ⊆ (S.complexGenerator hS).resolventSet)
    (hbound : ∀ z : ℂ, -δ < z.re → ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ K) :
    ∃ (γ C : ℝ), 0 < γ ∧ S.HasGrowthBound (-γ) C := by
  set K' : ℝ := max K 0
  have hK'_nn : 0 ≤ K' := le_max_right K 0
  have hbound' : ∀ z : ℂ, -δ < z.re → ‖LinearPMap.resolvent (S.complexGenerator hS) z‖ ≤ K' :=
    fun z hz ↦ (hbound z hz).trans (le_max_left K 0)
  let G : Set ℝ := {ω : ℝ | ∃ M : ℝ, S.HasGrowthBound ω M}
  have hG_ne : G.Nonempty := by obtain ⟨ω, M, hb⟩ := S.existsGrowthBound; exact ⟨ω, M, hb⟩
  by_cases hbdd : BddBelow G
  · set ωs : ℝ := sInf G
    have hgt_mem : ∀ ω : ℝ, ωs < ω → ∃ M : ℝ, S.HasGrowthBound ω M := fun ω hω ↦ by
      obtain ⟨ω', ⟨M', hb'⟩, hω'_lt⟩ := (csInf_lt_iff hbdd hG_ne).mp hω
      exact ⟨M', hb'.mono_omega hω'_lt.le⟩
    by_cases hneg : ωs < 0
    · obtain ⟨ω, ⟨M, hb⟩, hω_neg⟩ := (csInf_lt_iff hbdd hG_ne).mp hneg
      exact ⟨-ω, M, neg_pos.mpr hω_neg, by simpa only [neg_neg] using hb⟩
    · exfalso
      have hωs_nn : 0 ≤ ωs := le_of_not_gt hneg
      obtain ⟨M₁, hb₁⟩ := hgt_mem (ωs + 1) (by linarith)
      set b : ℝ := ωs + 2
      set C₁ : ℝ := (1 + 2 * K') ^ 2 * (M₁ ^ 2 / 2)
      have hC₁_nn : 0 ≤ C₁ := by positivity
      have hIoi_bound : ∀ (a : ℝ), ωs < a → a ≤ b → ∀ x : H,
          IntegrableOn (fun t : ℝ ↦ Real.exp ((-2 * a) * t) * ‖S.realOperator t x‖ ^ 2)
            (Set.Ioi (0 : ℝ)) ∧
          ∫ t in Set.Ioi (0 : ℝ), Real.exp ((-2 * a) * t) * ‖S.realOperator t x‖ ^ 2 ≤
            C₁ * ‖x‖ ^ 2 := by
        intro a ha_gt ha_le x
        obtain ⟨Ma, hba⟩ := hgt_mem ((ωs + a) / 2) (by linarith)
        obtain ⟨hfa_int, hfa₂, hfa_F, hfa_eq, -⟩ :=
          dampedOrbit_plancherel_props S hS hba (by linarith : (ωs + a) / 2 < a) x
        obtain ⟨hfb_int, hfb₂, hfb_F, -, hfb_le⟩ :=
          dampedOrbit_plancherel_props S hS hb₁ (by dsimp [b]; linarith : ωs + 1 < b) x
        have hfa_Ioi : IntegrableOn
            (fun t : ℝ ↦ Real.exp ((-2 * a) * t) * ‖S.realOperator t x‖ ^ 2) (Set.Ioi (0 : ℝ)) := by
          have h1 := hfa₂.norm.integrable_sq
          rw [show (fun t : ℝ ↦ ‖Set.indicator (Set.Ioi (0 : ℝ))
              (fun s ↦ Real.exp (-(a * s)) • S.realOperator s x) t‖ ^ 2) =
              Set.indicator (Set.Ioi (0 : ℝ))
                (fun t ↦ Real.exp ((-2 * a) * t) * ‖S.realOperator t x‖ ^ 2) from by
            ext t; by_cases ht : t ∈ Set.Ioi (0 : ℝ)
            · simp only [Set.indicator_of_mem ht, norm_smul,
                Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow]
              congr 1; rw [← Real.exp_nat_mul]; congr 1; ring
            · simp [ht]] at h1
          rwa [integrable_indicator_iff measurableSet_Ioi] at h1
        refine ⟨hfa_Ioi, ?_⟩
        have hpt_F : ∀ ξ : ℝ, ‖𝓕 (Set.indicator (Set.Ioi (0 : ℝ))
              (fun t ↦ Real.exp (-(a * t)) • S.realOperator t x)) ξ‖ ^ 2 ≤
            (1 + 2 * K') ^ 2 * ‖𝓕 (Set.indicator (Set.Ioi (0 : ℝ))
              (fun t ↦ Real.exp (-(b * t)) • S.realOperator t x)) ξ‖ ^ 2 := by
          intro ξ; rw [hfa_F ξ, hfb_F ξ]
          set za : ℂ := (a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
          set zb : ℂ := (b : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
          have hza_re : -δ < za.re := by simp [za]; linarith
          have hzb_re : -δ < zb.re := by simp [zb]; linarith
          have hres_id := LinearPMap.resolvent_sub_resolvent_apply (hmem hza_re) (hmem hzb_re) x
          have hdiff_eq : zb - za = ((b - a : ℝ) : ℂ) := by dsimp only [za, zb]; push_cast; ring
          have hza_eq : LinearPMap.resolvent (S.complexGenerator hS) za x =
              LinearPMap.resolvent (S.complexGenerator hS) zb x +
                ((b - a : ℝ) : ℂ) • LinearPMap.resolvent (S.complexGenerator hS) za
                  (LinearPMap.resolvent (S.complexGenerator hS) zb x) := by
            rw [← hdiff_eq, ← hres_id]; abel
          have hle_norm : ‖LinearPMap.resolvent (S.complexGenerator hS) za x‖ ≤
              (1 + 2 * K') * ‖LinearPMap.resolvent (S.complexGenerator hS) zb x‖ := by
            have hKrb : 0 ≤ K' * ‖LinearPMap.resolvent (S.complexGenerator hS) zb x‖ :=
              mul_nonneg hK'_nn (norm_nonneg _)
            have hba_le2 : b - a ≤ 2 := by dsimp [b]; linarith
            calc ‖LinearPMap.resolvent (S.complexGenerator hS) za x‖
                ≤ ‖LinearPMap.resolvent (S.complexGenerator hS) zb x‖ +
                    ‖((b - a : ℝ) : ℂ) • LinearPMap.resolvent (S.complexGenerator hS) za
                      (LinearPMap.resolvent (S.complexGenerator hS) zb x)‖ := by
                  rw [hza_eq]; exact norm_add_le _ _
              _ ≤ ‖LinearPMap.resolvent (S.complexGenerator hS) zb x‖ +
                    (b - a) * (K' * ‖LinearPMap.resolvent (S.complexGenerator hS) zb x‖) := by
                  gcongr
                  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
                  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
                  exact (ContinuousLinearMap.le_opNorm _ _).trans
                    (mul_le_mul_of_nonneg_right (hbound' za hza_re) (norm_nonneg _))
              _ ≤ (1 + 2 * K') * ‖LinearPMap.resolvent (S.complexGenerator hS) zb x‖ := by
                  nlinarith
          calc ‖LinearPMap.resolvent (S.complexGenerator hS) za x‖ ^ 2
              ≤ ((1 + 2 * K') * ‖LinearPMap.resolvent (S.complexGenerator hS) zb x‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hle_norm 2
            _ = (1 + 2 * K') ^ 2 * ‖LinearPMap.resolvent (S.complexGenerator hS) zb x‖ ^ 2 :=
                mul_pow _ _ 2
        rw [← hfa_eq, ← integral_norm_sq_fourier_eq hfa_int hfa₂]
        calc ∫ ξ : ℝ, ‖𝓕 (Set.indicator (Set.Ioi (0 : ℝ))
                (fun t ↦ Real.exp (-(a * t)) • S.realOperator t x)) ξ‖ ^ 2
            ≤ ∫ ξ : ℝ, (1 + 2 * K') ^ 2 * ‖𝓕 (Set.indicator (Set.Ioi (0 : ℝ))
                (fun t ↦ Real.exp (-(b * t)) • S.realOperator t x)) ξ‖ ^ 2 :=
              integral_mono ((hfa_int.memLp_fourier_two hfa₂).norm.integrable_sq)
                (((hfb_int.memLp_fourier_two hfb₂).norm.integrable_sq).const_mul _) hpt_F
          _ = (1 + 2 * K') ^ 2 * ∫ t : ℝ, ‖Set.indicator (Set.Ioi (0 : ℝ))
                (fun s ↦ Real.exp (-(b * s)) • S.realOperator s x) t‖ ^ 2 := by
              rw [integral_const_mul, integral_norm_sq_fourier_eq hfb_int hfb₂]
          _ ≤ (1 + 2 * K') ^ 2 * ((M₁ ^ 2 / (2 * (b - (ωs + 1)))) * ‖x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hfb_le (sq_nonneg _)
          _ = C₁ * ‖x‖ ^ 2 := by dsimp only [C₁, b]; ring
      let T := S.expShift ωs
      have hT_int_le : ∀ (s₀ : ℝ), 0 < s₀ → ∀ x : H,
          ∫ t in Set.Ioc (0 : ℝ) s₀, ‖T.realOperator t x‖ ^ 2 ≤ C₁ * ‖x‖ ^ 2 := by
        intro s₀ hs₀ x
        have hT_norm_sq : ∀ t : ℝ, 0 ≤ t →
            ‖T.realOperator t x‖ ^ 2 = Real.exp ((-2 * ωs) * t) * ‖S.realOperator t x‖ ^ 2 := by
          intro t ht; dsimp only [T]
          rw [S.expShift_realOperator_apply_of_nonneg ωs t ht x, norm_smul,
            Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, ← Real.exp_nat_mul]
          congr 2; ring
        set I : ℝ := ∫ t in Set.Ioc (0 : ℝ) s₀, ‖T.realOperator t x‖ ^ 2
        have hIoc_int : IntegrableOn (fun t : ℝ ↦ ‖T.realOperator t x‖ ^ 2) (Set.Ioc 0 s₀) :=
          (((T.continuous_realOperator_apply x).norm.pow 2).continuousOn.integrableOn_Icc).mono_set
            Set.Ioc_subset_Icc_self
        have hbound_σ : ∀ σ : ℝ, 0 < σ → σ ≤ 2 → Real.exp ((-2 * σ) * s₀) * I ≤ C₁ * ‖x‖ ^ 2 := by
          intro σ hσ_pos hσ_le
          obtain ⟨hIoi_int, hIoi_le⟩ :=
            hIoi_bound (ωs + σ) (by linarith) (by dsimp [b]; linarith) x
          have h1 : Real.exp ((-2 * σ) * s₀) * I =
              ∫ t in Set.Ioc (0 : ℝ) s₀, Real.exp ((-2 * σ) * s₀) * ‖T.realOperator t x‖ ^ 2 :=
            (integral_const_mul _ _).symm
          have h2 : ∫ t in Set.Ioc (0 : ℝ) s₀, Real.exp ((-2 * σ) * s₀) * ‖T.realOperator t x‖ ^ 2 ≤
              ∫ t in Set.Ioc (0 : ℝ) s₀,
                Real.exp ((-2 * (ωs + σ)) * t) * ‖S.realOperator t x‖ ^ 2 := by
            refine setIntegral_mono_on (hIoc_int.const_mul _)
              (hIoi_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht ↦ ?_
            rw [hT_norm_sq t ht.1.le, ← mul_assoc, ← Real.exp_add]
            exact mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (by nlinarith [ht.2])) (sq_nonneg _)
          have h3 : ∫ t in Set.Ioc (0 : ℝ) s₀,
                Real.exp ((-2 * (ωs + σ)) * t) * ‖S.realOperator t x‖ ^ 2 ≤
              ∫ t in Set.Ioi (0 : ℝ),
                Real.exp ((-2 * (ωs + σ)) * t) * ‖S.realOperator t x‖ ^ 2 :=
            setIntegral_mono_set hIoi_int (.of_forall fun _ ↦ by positivity)
              (Eventually.of_forall Set.Ioc_subset_Ioi_self)
          exact (h1.trans_le (h2.trans h3)).trans hIoi_le
        have htend : Tendsto (fun σ : ℝ ↦ Real.exp ((-2 * σ) * s₀) * I) (𝓝[>] (0 : ℝ)) (𝓝 I) := by
          have hcont : Continuous fun σ : ℝ ↦ Real.exp ((-2 * σ) * s₀) * I :=
            (Real.continuous_exp.comp
              ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const
          simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        refine le_of_tendsto htend ?_
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2)] with σ hσ
        exact hbound_σ σ hσ.1 hσ.2.le
      have hT_gb : T.HasGrowthBound 1 M₁ := by
        have h := hb₁.expShift (lambda := ωs)
        rwa [show ωs + 1 - ωs = 1 by ring] at h
      have hM₁_ge1 : 1 ≤ M₁ := hT_gb.one_le
      set M₂ : ℝ := M₁ * Real.exp 1 * max 1 (Real.sqrt C₁)
      have hM₂_ge1 : 1 ≤ M₂ :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hM₁_ge1 (Real.one_le_exp zero_le_one)) (le_max_left _ _)
      have hT_unif : ∀ (t : ℝ), 0 ≤ t → ∀ x : H, ‖T.realOperator t x‖ ≤ M₂ * ‖x‖ := by
        intro t ht x
        by_cases ht1 : t ≤ 1
        · have h1 : ‖T.realOperator t x‖ ≤ M₁ * Real.exp (1 * t) * ‖x‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hT_gb.bound t ht) (norm_nonneg x))
          have he : Real.exp (1 * t) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
          have hmax : (1 : ℝ) ≤ max 1 (Real.sqrt C₁) := le_max_left _ _
          calc ‖T.realOperator t x‖ ≤ M₁ * Real.exp (1 * t) * ‖x‖ := h1
            _ ≤ M₁ * Real.exp 1 * ‖x‖ := by gcongr
            _ ≤ M₂ * ‖x‖ := by
                dsimp only [M₂]
                exact mul_le_mul_of_nonneg_right
                  (by nlinarith [Real.exp_pos 1]) (norm_nonneg x)
        · push Not at ht1
          have hIoc_t : IntegrableOn (fun s : ℝ ↦ ‖T.realOperator s x‖ ^ 2) (Set.Ioc 0 t) :=
            (((T.continuous_realOperator_apply x).norm.pow 2).continuousOn.integrableOn_Icc)
              |>.mono_set Set.Ioc_subset_Icc_self
          have hsub : Set.Ioc (t - 1) t ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc_left (by linarith)
          have hpt : ∀ s ∈ Set.Ioc (t - 1) t,
              ‖T.realOperator t x‖ ^ 2 ≤ (M₁ * Real.exp 1) ^ 2 * ‖T.realOperator s x‖ ^ 2 := by
            intro s hs
            have hcomp : T.realOperator t x = T.realOperator (t - s) (T.realOperator s x) := by
              rw [← T.realOperator_add_apply (t - s) s (by linarith [hs.2]) (by linarith [hs.1]),
                sub_add_cancel]
            have hle : ‖T.realOperator t x‖ ≤ M₁ * Real.exp 1 * ‖T.realOperator s x‖ := by
              rw [hcomp]
              calc ‖T.realOperator (t - s) (T.realOperator s x)‖
                  ≤ ‖T.realOperator (t - s)‖ * ‖T.realOperator s x‖ :=
                    ContinuousLinearMap.le_opNorm _ _
                _ ≤ M₁ * Real.exp (1 * (t - s)) * ‖T.realOperator s x‖ :=
                    mul_le_mul_of_nonneg_right (hT_gb.bound (t - s) (by linarith [hs.2]))
                      (norm_nonneg _)
                _ ≤ M₁ * Real.exp 1 * ‖T.realOperator s x‖ := by gcongr; linarith [hs.1]
            calc ‖T.realOperator t x‖ ^ 2
                ≤ (M₁ * Real.exp 1 * ‖T.realOperator s x‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hle 2
              _ = (M₁ * Real.exp 1) ^ 2 * ‖T.realOperator s x‖ ^ 2 := mul_pow _ _ 2
          have hint_c : ∫ _s in Set.Ioc (t - 1) t, ‖T.realOperator t x‖ ^ 2 =
              ‖T.realOperator t x‖ ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]; ring
          have hsq : ‖T.realOperator t x‖ ^ 2 ≤ (M₂ * ‖x‖) ^ 2 := by
            calc ‖T.realOperator t x‖ ^ 2
                = ∫ _s in Set.Ioc (t - 1) t, ‖T.realOperator t x‖ ^ 2 := hint_c.symm
              _ ≤ ∫ s in Set.Ioc (t - 1) t, (M₁ * Real.exp 1) ^ 2 * ‖T.realOperator s x‖ ^ 2 :=
                  setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                    ((hIoc_t.mono_set hsub).const_mul _) measurableSet_Ioc hpt
              _ = (M₁ * Real.exp 1) ^ 2 * ∫ s in Set.Ioc (t - 1) t, ‖T.realOperator s x‖ ^ 2 :=
                  integral_const_mul _ _
              _ ≤ (M₁ * Real.exp 1) ^ 2 * ∫ s in Set.Ioc (0 : ℝ) t, ‖T.realOperator s x‖ ^ 2 :=
                  mul_le_mul_of_nonneg_left
                    (setIntegral_mono_set hIoc_t (.of_forall fun _ ↦ sq_nonneg _)
                      (Eventually.of_forall hsub)) (sq_nonneg _)
              _ ≤ (M₁ * Real.exp 1) ^ 2 * (C₁ * ‖x‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left (hT_int_le t (by linarith) x) (sq_nonneg _)
              _ ≤ (M₁ * Real.exp 1) ^ 2 * ((max 1 (Real.sqrt C₁)) ^ 2 * ‖x‖ ^ 2) := by
                  have hsqrt_le : C₁ ≤ (max 1 (Real.sqrt C₁)) ^ 2 := by
                    calc C₁ = (Real.sqrt C₁) ^ 2 := (Real.sq_sqrt hC₁_nn).symm
                      _ ≤ (max 1 (Real.sqrt C₁)) ^ 2 :=
                          pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
                  gcongr
              _ = (M₂ * ‖x‖) ^ 2 := by dsimp only [M₂]; ring
          exact le_of_sq_le_sq hsq (mul_nonneg (by linarith) (norm_nonneg x))
      have hT_gb0 : T.HasGrowthBound 0 M₂ :=
        TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound hM₂_ge1 fun t ht ↦ by
          rw [zero_mul, Real.exp_zero, mul_one]
          exact ContinuousLinearMap.opNorm_le_bound _ (by linarith) (hT_unif t ht)
      set t₀ : ℝ := 4 * M₂ ^ 2 * C₁ + 1
      have ht₀_pos : 0 < t₀ := by positivity
      have ht₀_half : ‖T.realOperator t₀‖ ≤ 1 / 2 := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
        have hIoc_t0 : IntegrableOn (fun s : ℝ ↦ ‖T.realOperator s x‖ ^ 2) (Set.Ioc 0 t₀) :=
          (((T.continuous_realOperator_apply x).norm.pow 2).continuousOn.integrableOn_Icc).mono_set
            Set.Ioc_subset_Icc_self
        have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) t₀,
            ‖T.realOperator t₀ x‖ ^ 2 ≤ M₂ ^ 2 * ‖T.realOperator s x‖ ^ 2 := by
          intro s hs
          have hcomp : T.realOperator t₀ x = T.realOperator (t₀ - s) (T.realOperator s x) := by
            rw [← T.realOperator_add_apply (t₀ - s) s (by linarith [hs.2]) hs.1.le, sub_add_cancel]
          have hle : ‖T.realOperator t₀ x‖ ≤ M₂ * ‖T.realOperator s x‖ := by
            rw [hcomp]; exact hT_unif (t₀ - s) (by linarith [hs.2]) _
          calc ‖T.realOperator t₀ x‖ ^ 2
              ≤ (M₂ * ‖T.realOperator s x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
            _ = M₂ ^ 2 * ‖T.realOperator s x‖ ^ 2 := mul_pow _ _ 2
        have hint_c : ∫ _s in Set.Ioc (0 : ℝ) t₀, ‖T.realOperator t₀ x‖ ^ 2 =
            t₀ * ‖T.realOperator t₀ x‖ ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht₀_pos.le, sub_zero]
        have hsq : t₀ * ‖T.realOperator t₀ x‖ ^ 2 ≤ (t₀ / 4) * ‖x‖ ^ 2 := by
          calc t₀ * ‖T.realOperator t₀ x‖ ^ 2
              = ∫ _s in Set.Ioc (0 : ℝ) t₀, ‖T.realOperator t₀ x‖ ^ 2 := hint_c.symm
            _ ≤ ∫ s in Set.Ioc (0 : ℝ) t₀, M₂ ^ 2 * ‖T.realOperator s x‖ ^ 2 :=
                setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                  (hIoc_t0.const_mul _) measurableSet_Ioc hpt
            _ = M₂ ^ 2 * ∫ s in Set.Ioc (0 : ℝ) t₀, ‖T.realOperator s x‖ ^ 2 :=
                integral_const_mul _ _
            _ ≤ M₂ ^ 2 * (C₁ * ‖x‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (hT_int_le t₀ ht₀_pos x) (sq_nonneg _)
            _ ≤ (t₀ / 4) * ‖x‖ ^ 2 := by
                have hcoeff : M₂ ^ 2 * C₁ ≤ t₀ / 4 := by dsimp [t₀]; linarith
                nlinarith [sq_nonneg ‖x‖]
        have hnorm_sq : ‖T.realOperator t₀ x‖ ^ 2 ≤ (1 / 2 * ‖x‖) ^ 2 := by
          have hdiv : ‖T.realOperator t₀ x‖ ^ 2 ≤ (1 / 4) * ‖x‖ ^ 2 := by nlinarith
          linarith [show (1 / 2 * ‖x‖) ^ 2 = (1 / 4) * ‖x‖ ^ 2 by ring]
        exact le_of_sq_le_sq hnorm_sq (by positivity)
      have hT_neg : T.HasGrowthBound (-(Real.log 2 / t₀)) (2 * M₂) :=
        hasGrowthBound_of_norm_realOperator_le_half hT_gb0 ht₀_pos ht₀_half
      have hS_neg : S.HasGrowthBound (ωs - Real.log 2 / t₀) (2 * M₂) := by
        have h := hT_neg.expShift (lambda := -ωs)
        have hback : T.expShift (-ωs) = S := by
          dsimp only [T]
          rw [TauCeti.Semigroups.StronglyContinuousSemigroup.expShift_expShift,
            add_neg_cancel, TauCeti.Semigroups.StronglyContinuousSemigroup.expShift_zero]
        rw [hback, show -(Real.log 2 / t₀) - -ωs = ωs - Real.log 2 / t₀ by ring] at h
        exact h
      have hle_sInf : ωs ≤ ωs - Real.log 2 / t₀ := csInf_le hbdd ⟨2 * M₂, hS_neg⟩
      have hlog_pos : 0 < Real.log 2 / t₀ := div_pos (Real.log_pos (by norm_num)) ht₀_pos
      linarith
  · rw [bddBelow_def] at hbdd
    push Not at hbdd
    obtain ⟨ω, ⟨M, hb⟩, hω_neg⟩ := hbdd 0
    exact ⟨-ω, M, neg_pos.mpr hω_neg, by simpa only [neg_neg] using hb⟩

/-! ### 5. Main exponential stability theorems -/

/-- **Full spectral-abscissa exponential stability of the Bastin--Coron system**:
for every `L > 0`, `0 ≤ M`, `M * L < π / 2`, and `|k| < 1`, the closed-loop Bastin--Coron
$C_0$-semigroup is exponentially stable. -/
theorem bastinCoron_exp_stable_of_lt_pi_div_two {L M k : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hML : M * L < Real.pi / 2) (hk : |k| < 1) :
    IsExponentiallyStableBastinCoron hL M k := by
  let Sℂ := bastinCoronSemigroupℂ hL M k
  let hSℂ := isComplexLinear_bastinCoronSemigroupℂ hL M k
  let Aℂ := Sℂ.complexGenerator hSℂ
  obtain ⟨ω₀, M₀, hb₀⟩ := Sℂ.existsGrowthBound
  set ω₁ : ℝ := max ω₀ 0 + 1
  have hω₁_nn : 0 ≤ ω₁ := by dsimp [ω₁]; linarith [le_max_right ω₀ 0]
  have hω₀_lt : ω₀ + 1 ≤ ω₁ := by dsimp [ω₁]; linarith [le_max_left ω₀ 0]
  obtain ⟨δ, cΔ, CΦ, hδ_pos, hcΔ_pos, hCΦ_pos, hdet_strip, hPhi_strip⟩ :=
    exists_strip_bounds hL hM hML hk hω₁_nn
  set K_strip : ℝ := stripResolventBound L M k cΔ CΦ
  set K_all : ℝ := max K_strip M₀
  have hmem : {z : ℂ | -δ < z.re} ⊆ Aℂ.resolventSet := by
    intro z hz
    change -δ < z.re at hz
    by_cases hle : z.re ≤ ω₁
    · exact (mem_resolventSet_and_norm_le_of_bounds hL hM hcΔ_pos hCΦ_pos
        (hdet_strip z hz.le hle) (hPhi_strip z hz.le hle)).1
    · push Not at hle
      exact Sℂ.mem_resolventSet_complexGenerator hSℂ hb₀ (by linarith)
  have hbound : ∀ z : ℂ, -δ < z.re → ‖LinearPMap.resolvent Aℂ z‖ ≤ K_all := by
    intro z hz
    by_cases hle : z.re ≤ ω₁
    · exact (mem_resolventSet_and_norm_le_of_bounds hL hM hcΔ_pos hCΦ_pos
        (hdet_strip z hz.le hle) (hPhi_strip z hz.le hle)).2.trans (le_max_left _ _)
    · push Not at hle
      have hgt : ω₀ < z.re := by linarith
      have hres := Sℂ.norm_resolvent_complexGenerator_le hSℂ hb₀ hgt
      have hdiv : M₀ / (z.re - ω₀) ≤ M₀ := by
        rw [div_le_iff₀ (by linarith)]
        have hM₀_pos : 0 ≤ M₀ := by linarith [hb₀.one_le]
        nlinarith
      exact (hres.trans hdiv).trans (le_max_right _ _)
  obtain ⟨γ, C, hγ, hb'⟩ :=
    exists_neg_growthBound_of_resolvent_bounded_halfPlane Sℂ hSℂ hδ_pos hmem hbound
  exact isExponentiallyStableBastinCoron_of_complex_hasGrowthBound hL hγ hb'

/-- **Proposition 3** of Gugat (`arXiv:2410.00671v1`, `main.tex:897-918`):
if `0 < L`, `0 ≤ M`, `M * L < 1 / 2`, and `|k| < 1`, then the closed-loop Bastin--Coron
$C_0$-semigroup is exponentially stable. -/
theorem bastinCoron_proposition3_full {L M k : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hML : M * L < 1 / 2) (hk : |k| < 1) :
    IsExponentiallyStableBastinCoron hL M k :=
  bastinCoron_exp_stable_of_lt_pi_div_two hL hM (by linarith [Real.pi_gt_three]) hk

end HyperbolicBalance
end arxiv_2410_00671
end Papers
