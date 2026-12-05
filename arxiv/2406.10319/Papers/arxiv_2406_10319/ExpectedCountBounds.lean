module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "On Constrained Matchings,
   Stable Under Random Preferences", arXiv:2406.10319, https://arxiv.org/abs/2406.10319, DOI:
   https://doi.org/10.1002/rsa.70036. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10319.Model
public import Papers.arxiv_2406_10319.UniformSpacings
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Papers.arxiv_2406_10319.AsymptoticHelpers
import Papers.arxiv_2406_10319.EdgeSplit
import Papers.arxiv_2406_10319.IntegralFormulas
import Papers.arxiv_2406_10319.MatchingBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Expected Complete Stable Matching Bounds

Elementary analytic bounds, product integration over `[0, 1]^ℓ`, the `O(ℓ log ℓ)` upper bound at
`p = 1` used in Theorem 2, and the shared Feller-simplex split bound on
`expectedCompleteStableCount ℓ p` used in both Theorem 1(i) and Theorem 3.5 (`arXiv:2406.10319`):

1. `integral_cube_prod_eq_prod`, `exp_neg_two_mul_le_one_sub`, `log_sq_div_le_one`,
   `integral_Ioo_inv_eq_log`, `tendsto_log_pow_div_nat`.
2. `expectedCompleteStableCount_one_le`: elementary `exp 2 * ℓ * (1 + log ℓ)` bound at `p = 1`.
3. `expectedCompleteStableCount_le_split`: shared subcritical upper bound on `E[S_ℓ]`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_10319

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped BigOperators ENNReal

/-! ### 1. Cube Product Integration and Elementary Analytic Bounds -/

/-- Factoring the integral of a coordinatewise product over `[0, 1]^ℓ`. -/
theorem integral_cube_prod_eq_prod {ℓ : ℕ} (g : Fin ℓ → ℝ → ℝ) :
    ∫ y in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1), (∏ j : Fin ℓ, g j (y j)) =
      ∏ j : Fin ℓ, ∫ t in Set.Icc (0 : ℝ) 1, g j t := by
  have hunif : uniformMeasure (0 : ℝ) 1 = volume.restrict (Set.Icc (0 : ℝ) 1) := by
    rw [uniformMeasure_eq_smul]; simp [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [← pi_uniformMeasure_zero_one_eq_restrict ℓ,
    MeasureTheory.integral_fin_nat_prod_eq_prod (μ := fun _ : Fin ℓ ↦ uniformMeasure 0 1) g]
  simp_rw [hunif]

/-- On `[0, 1 / 2]`, `exp (-2 * x) ≤ 1 - x`. -/
theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : -2 * x ≤ -x - x ^ 2 / 2 - x ^ 3 := by
    have hq : x ^ 2 / 2 + x ^ 3 ≤ x := by
      have : x ^ 2 / 2 + x ^ 3 = x * (x / 2 + x ^ 2) := by ring
      rw [this]
      have hsub : x / 2 + x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      exact mul_le_of_le_one_right hx.1 hsub
    linarith
  exact (Real.exp_le_exp.mpr h1).trans (exp_sub_sq_sub_cube_le_one_sub hx)

/-- For every `n ≥ 1`, `(log n)^2 / n ≤ 1` (in fact `≤ 4 / e^2 < 1`). -/
theorem log_sq_div_le_one {n : ℕ} (hn : 1 ≤ n) :
    (Real.log n) ^ 2 / (n : ℝ) ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hlog_le : Real.log (Real.sqrt n) ≤ Real.sqrt n / Real.exp 1 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hsqrt_pos (Real.exp_pos 1))
    rw [Real.log_div hsqrt_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
    linarith
  have hlog_n : Real.log n = 2 * Real.log (Real.sqrt n) := by
    nth_rw 1 [← Real.sq_sqrt hn_pos.le]
    rw [Real.log_pow]
    ring
  have hsq : (Real.log n) ^ 2 ≤ (4 / (Real.exp 1) ^ 2) * (n : ℝ) := by
    have hnn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hle : Real.log n ≤ 2 * (Real.sqrt n / Real.exp 1) := by
      rw [hlog_n]
      linarith
    calc (Real.log n) ^ 2
        ≤ (2 * (Real.sqrt n / Real.exp 1)) ^ 2 := by gcongr
      _ = 4 / (Real.exp 1) ^ 2 * (Real.sqrt n) ^ 2 := by ring
      _ = (4 / (Real.exp 1) ^ 2) * (n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]
  have he2 : (4 : ℝ) ≤ (Real.exp 1) ^ 2 := by
    have h := Real.exp_one_gt_d9
    nlinarith
  have h4 : 4 / (Real.exp 1) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr he2
  calc (Real.log n) ^ 2 / (n : ℝ)
      ≤ ((4 / (Real.exp 1) ^ 2) * (n : ℝ)) / (n : ℝ) := by gcongr
    _ = 4 / (Real.exp 1) ^ 2 := by field_simp [hn_pos.ne']
    _ ≤ 1 := h4

/-- Evaluation of `∫ s in Ioo a b, s⁻¹` for `0 < a ≤ b`. -/
theorem integral_Ioo_inv_eq_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ s in Set.Ioo a b, s⁻¹ = Real.log (b / a) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (ha.trans_le hab)]

/-- Asymptotic decay `(log n)^k / n → 0` for every `k : ℕ`. -/
theorem tendsto_log_pow_div_nat (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (Real.log n) ^ k / (n : ℝ)) atTop (𝓝 0) := by
  let a : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
  have ha : 0 < a := by positivity
  have hbound : ∀ᶠ n : ℕ in atTop,
      0 ≤ (Real.log n) ^ k / (n : ℝ) ∧
        (Real.log n) ^ k / (n : ℝ) ≤ (k + 1 : ℝ) ^ k * (n : ℝ) ^ (-a) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    refine ⟨div_nonneg (pow_nonneg hlog_nn k) hn_pos.le, ?_⟩
    have hlog_le : Real.log n ≤ (k + 1 : ℝ) * (n : ℝ) ^ a := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos a)
      rw [Real.log_rpow hn_pos] at h1
      have hmul : a * Real.log n ≤ (n : ℝ) ^ a := by linarith
      have hk1 : (0 : ℝ) < k + 1 := by positivity
      have := mul_le_mul_of_nonneg_left hmul hk1.le
      dsimp only [a] at this ⊢
      push_cast at this ⊢
      rwa [← mul_assoc, mul_one_div_cancel hk1.ne', one_mul] at this
    have hpow : (Real.log n) ^ k ≤ (k + 1 : ℝ) ^ k * ((n : ℝ) ^ a) ^ k := by
      calc (Real.log n) ^ k ≤ ((k + 1 : ℝ) * (n : ℝ) ^ a) ^ k :=
            pow_le_pow_left₀ hlog_nn hlog_le k
        _ = (k + 1 : ℝ) ^ k * ((n : ℝ) ^ a) ^ k := mul_pow _ _ k
    have hrpow : ((n : ℝ) ^ a) ^ k / (n : ℝ) = (n : ℝ) ^ (-a) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ a) k, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_sub_one hn_pos.ne']
      congr 1
      dsimp only [a]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hk1]
      push_cast
      ring
    calc (Real.log n) ^ k / (n : ℝ)
        ≤ ((k + 1 : ℝ) ^ k * ((n : ℝ) ^ a) ^ k) / (n : ℝ) :=
          div_le_div_of_nonneg_right hpow hn_pos.le
      _ = (k + 1 : ℝ) ^ k * (((n : ℝ) ^ a) ^ k / (n : ℝ)) := by ring
      _ = (k + 1 : ℝ) ^ k * (n : ℝ) ^ (-a) := by rw [hrpow]
  have htop : Tendsto (fun n : ℕ ↦ (k + 1 : ℝ) ^ k * (n : ℝ) ^ (-a)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop).const_mul
      ((k + 1 : ℝ) ^ k)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

private lemma integral_Icc_zero_one_exp_neg_mul (a : ℝ) :
    ∫ t in Set.Icc (0 : ℝ) 1, Real.exp (-(t * a)) = kernelF a := by
  rw [integral_Icc_eq_integral_Ioc, integral_exp_neg_mul_Ioc_zero_one]

private lemma continuous_prod_univ {ι α : Type*} [Fintype ι] [TopologicalSpace α]
    {f : ι → α → ℝ} (hf : ∀ i : ι, Continuous (f i)) :
    Continuous fun x : α ↦ ∏ i : ι, f i x := by
  classical
  have h : ∀ s : Finset ι, Continuous fun x : α ↦ ∏ i ∈ s, f i x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact (hf i).mul ih
  exact h Finset.univ

private lemma integrableOn_cube_kernelF_prod {ℓ : ℕ} (p : unitInterval) :
    IntegrableOn
      (fun x : Fin ℓ → ℝ ↦ ∏ j : Fin ℓ, kernelF ((p : ℝ) * ((∑ i, x i) - x j)))
      (Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1)) := by
  have hcont_sum : Continuous fun x : Fin ℓ → ℝ ↦ ∑ i : Fin ℓ, x i := by fun_prop
  have hcont : Continuous fun x : Fin ℓ → ℝ ↦
      ∏ j : Fin ℓ, kernelF ((p : ℝ) * ((∑ i, x i) - x j)) :=
    continuous_prod_univ fun j ↦ continuous_kernelF.comp
      (continuous_const.mul (hcont_sum.sub (continuous_apply j)))
  exact hcont.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private lemma diagStabilityProb_le_prod_kernelF (ℓ : ℕ) (p : unitInterval) :
    diagStabilityProb ℓ (p : ℝ) ≤
      (p : ℝ) ^ ℓ * ∫ x in Set.univ.pi (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1),
        ∏ j : Fin ℓ, kernelF ((p : ℝ) * ((∑ i : Fin ℓ, x i) - x j)) := by
  let Cube := Set.univ.pi fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1
  have hcompactCube : IsCompact Cube := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmeasCube : MeasurableSet Cube := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hcontK : Continuous fun xy : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) ↦
      completeDiagKernel ℓ (p : ℝ) xy.1 xy.2 := by
    simp_rw [completeDiagKernel_def]; fun_prop
  have hinner_le : ∀ x ∈ Cube,
      (∫ y in Cube, completeDiagKernel ℓ (p : ℝ) x y) ≤
        (p : ℝ) ^ ℓ * ∏ j : Fin ℓ, kernelF ((p : ℝ) * ((∑ i, x i) - x j)) := by
    intro x hx
    let g : Fin ℓ → ℝ → ℝ := fun j t ↦ Real.exp (-(t * ((p : ℝ) * ((∑ i, x i) - x j))))
    have hcontG : Continuous fun y : Fin ℓ → ℝ ↦ (p : ℝ) ^ ℓ * ∏ j : Fin ℓ, g j (y j) := by
      fun_prop
    have hpt : ∀ y ∈ Cube,
        completeDiagKernel ℓ (p : ℝ) x y ≤ (p : ℝ) ^ ℓ * ∏ j : Fin ℓ, g j (y j) := by
      intro y hy
      rw [completeDiagKernel_def]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg p.2.1 _)
      have hswap : (∏ i : Fin ℓ, ∏ j ∈ Finset.univ.erase i, (1 - (p : ℝ) * x i * y j)) =
          ∏ j : Fin ℓ, ∏ i ∈ Finset.univ.erase j, (1 - (p : ℝ) * x i * y j) := by
        have h1 : ∀ i : Fin ℓ,
            ∏ j ∈ Finset.univ.erase i, (1 - (p : ℝ) * x i * y j) =
              ∏ j : Fin ℓ, if j ≠ i then 1 - (p : ℝ) * x i * y j else 1 := fun i ↦ by
          rw [← Finset.prod_filter]
          exact Finset.prod_congr (by ext j; simp) fun _ _ ↦ rfl
        have h2 : ∀ j : Fin ℓ,
            ∏ i ∈ Finset.univ.erase j, (1 - (p : ℝ) * x i * y j) =
              ∏ i : Fin ℓ, if j ≠ i then 1 - (p : ℝ) * x i * y j else 1 := fun j ↦ by
          rw [← Finset.prod_filter]
          exact Finset.prod_congr (by ext i; simp [ne_comm]) fun _ _ ↦ rfl
        simp_rw [h1, h2]
        exact Finset.prod_comm
      rw [hswap]
      refine Finset.prod_le_prod₀
        (fun j _ ↦ Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr ?_)
        (fun j _ ↦ ?_)
      · have hxi := hx i trivial; have hyj := hy j trivial
        have hpx : (p : ℝ) * x i ≤ 1 := by nlinarith [p.2.1, p.2.2, hxi.1, hxi.2]
        nlinarith [p.2.1, hxi.1, hyj.1, hyj.2, hpx]
      · have hprod_exp : ∏ i ∈ Finset.univ.erase j, (1 - (p : ℝ) * x i * y j) ≤
            ∏ i ∈ Finset.univ.erase j, Real.exp (-((p : ℝ) * x i * y j)) := by
          refine Finset.prod_le_prod₀
            (fun i _ ↦ sub_nonneg.mpr ?_)
            (fun i _ ↦ by linarith [Real.add_one_le_exp (-((p : ℝ) * x i * y j))])
          have hxi := hx i trivial; have hyj := hy j trivial
          have hpx : (p : ℝ) * x i ≤ 1 := by nlinarith [p.2.1, p.2.2, hxi.1, hxi.2]
          nlinarith [p.2.1, hxi.1, hyj.1, hyj.2, hpx]
        refine hprod_exp.trans_eq ?_
        rw [← Real.exp_sum]
        dsimp only [g]
        congr 1
        rw [Finset.sum_neg_distrib, ← Finset.sum_erase_add Finset.univ x (Finset.mem_univ j)]
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
    calc ∫ y in Cube, completeDiagKernel ℓ (p : ℝ) x y
        ≤ ∫ y in Cube, (p : ℝ) ^ ℓ * ∏ j : Fin ℓ, g j (y j) :=
          setIntegral_mono_on
            ((hcontK.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
              hcompactCube)
            (hcontG.continuousOn.integrableOn_compact hcompactCube) hmeasCube hpt
      _ = (p : ℝ) ^ ℓ * ∫ y in Cube, ∏ j : Fin ℓ, g j (y j) := integral_const_mul _ _
      _ = (p : ℝ) ^ ℓ * ∏ j : Fin ℓ, kernelF ((p : ℝ) * ((∑ i, x i) - x j)) := by
          rw [integral_cube_prod_eq_prod g]
          congr 1
          exact Finset.prod_congr rfl fun j _ ↦
            integral_Icc_zero_one_exp_neg_mul ((p : ℝ) * ((∑ i, x i) - x j))
  have hint_l : IntegrableOn (fun x ↦ ∫ y in Cube, completeDiagKernel ℓ (p : ℝ) x y) Cube :=
    integrableOn_integral_cube hcontK
  have hint_r : IntegrableOn
      (fun x : Fin ℓ → ℝ ↦ (p : ℝ) ^ ℓ * ∏ j : Fin ℓ, kernelF ((p : ℝ) * ((∑ i, x i) - x j)))
      Cube := (integrableOn_cube_kernelF_prod p).const_mul _
  rw [diagStabilityProb_def]
  exact (setIntegral_mono_on hint_l hint_r hmeasCube hinner_le).trans_eq (integral_const_mul _ _)

/-! ### 2. Elementary `O(ℓ log ℓ)` Bound for `p = 1` (Theorem 2 Prerequisite) -/

/-- Elementary `O(ℓ log ℓ)` upper bound on `expectedCompleteStableCount ℓ 1` for `ℓ ≥ 1`. -/
theorem expectedCompleteStableCount_one_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    expectedCompleteStableCount ℓ 1 ≤ Real.exp 2 * (ℓ : ℝ) * (1 + Real.log ℓ) := by
  let Cube := Set.univ.pi fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1
  have hmeasCube : MeasurableSet Cube := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have h1 : diagStabilityProb ℓ 1 ≤
      Real.exp 2 * ∫ x in Cube, (kernelF (∑ i : Fin ℓ, x i)) ^ ℓ := by
    have hdiag := diagStabilityProb_le_prod_kernelF ℓ 1
    have hcoe1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    simp only [hcoe1, one_pow, one_mul] at hdiag
    have hcont_sum : Continuous fun x : Fin ℓ → ℝ ↦ ∑ i : Fin ℓ, x i := by fun_prop
    have hint_r : IntegrableOn (fun x : Fin ℓ → ℝ ↦
        Real.exp 2 * (kernelF (∑ i : Fin ℓ, x i)) ^ ℓ) Cube :=
      ((continuous_kernelF.comp hcont_sum).pow ℓ).const_mul _
        |>.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hmono := setIntegral_mono_on (integrableOn_cube_kernelF_prod 1) hint_r hmeasCube
      fun x hx ↦ by
        have hpk := prod_kernelF_le_exp_mul_pow (fun j ↦ (hx j trivial).1) zero_lt_one le_rfl
          fun j ↦ by simpa using (hx j trivial).2
        simpa [hcoe1] using hpk
    simp only [hcoe1, one_mul] at hmono
    exact hdiag.trans (hmono.trans_eq (integral_const_mul _ _))
  have hf_meas : Measurable fun s : ℝ ↦ (kernelF s) ^ ℓ :=
    measurable_kernelF.pow_const ℓ
  have hf_nn : ∀ s : ℝ, 0 ≤ (kernelF s) ^ ℓ := fun s ↦ pow_nonneg (kernelF_pos s).le _
  have hf_int : IntegrableOn (fun s : ℝ ↦ s ^ (ℓ - 1) * (kernelF s) ^ ℓ) (Set.Ioo 0 (ℓ : ℝ)) :=
    ((continuousOn_pow (ℓ - 1)).mul
      (continuous_kernelF.continuousOn.pow ℓ)).integrableOn_Icc.mono
      Ioo_subset_Icc_self le_rfl
  have hfeller := integral_cube_comp_sum_le hℓ hf_meas hf_nn hf_int
  have hsub_int : ∫ s in Set.Ioo (0 : ℝ) (ℓ : ℝ), s ^ (ℓ - 1) * (kernelF s) ^ ℓ ≤
      1 + Real.log ℓ := by
    have hint_01 : IntegrableOn (fun s : ℝ ↦ s ^ (ℓ - 1) * (kernelF s) ^ ℓ) (Set.Ioo 0 1) :=
      hf_int.mono_set (Set.Ioo_subset_Ioo_right (by exact_mod_cast hℓ))
    have h01_le : ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (ℓ - 1) * (kernelF s) ^ ℓ ≤ 1 := by
      calc ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (ℓ - 1) * (kernelF s) ^ ℓ
          ≤ ∫ _s in Set.Ioo (0 : ℝ) 1, (1 : ℝ) := by
            refine setIntegral_mono_on hint_01
              (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo fun s hs ↦ ?_
            have hs0 : 0 < s := hs.1
            have hpow_le : s ^ (ℓ - 1) * (kernelF s) ^ ℓ =
                (1 - Real.exp (-s)) ^ (ℓ - 1) * kernelF s := by
              rw [kernelF_of_ne_zero hs0.ne', div_pow]
              have heq_pow : ℓ = (ℓ - 1) + 1 := (Nat.sub_add_cancel hℓ).symm
              nth_rw 2 [heq_pow]; nth_rw 3 [heq_pow]
              rw [pow_succ, pow_succ]
              field_simp [hs0.ne']
            rw [hpow_le]
            have h1e_nn : 0 ≤ 1 - Real.exp (-s) := by
              linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs0.le)]
            have h1e_le : (1 - Real.exp (-s)) ^ (ℓ - 1) ≤ 1 :=
              pow_le_one₀ h1e_nn (by linarith [Real.exp_pos (-s)])
            calc (1 - Real.exp (-s)) ^ (ℓ - 1) * kernelF s
                ≤ 1 * kernelF s := mul_le_mul_of_nonneg_right h1e_le (kernelF_pos s).le
              _ = kernelF s := one_mul _
              _ ≤ 1 := kernelF_le_one hs0.le
        _ = 1 := by simp
    rcases eq_or_lt_of_le hℓ with rfl | hℓ_gt
    · simp only [Nat.cast_one, Real.log_one, add_zero]; exact h01_le
    · have h1ℓ : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_gt
      have hsplit : Set.Ioo (0 : ℝ) (ℓ : ℝ) = Set.Ioo 0 1 ∪ Set.Ico 1 (ℓ : ℝ) := by
        ext s
        exact ⟨fun ⟨a, b⟩ ↦ (lt_or_ge s 1).imp (fun h ↦ ⟨a, h⟩) (fun h ↦ ⟨h, b⟩),
          fun h ↦ h.elim (fun ⟨a, b⟩ ↦ ⟨a, b.trans h1ℓ⟩)
            (fun ⟨a, b⟩ ↦ ⟨zero_lt_one.trans_le a, b⟩)⟩
      have hint_1ℓ : IntegrableOn (fun s : ℝ ↦ s ^ (ℓ - 1) * (kernelF s) ^ ℓ)
          (Set.Ico 1 (ℓ : ℝ)) :=
        hf_int.mono_set (Set.Ico_subset_Ioo_left zero_lt_one)
      have h1ℓ_le : ∫ s in Set.Ico (1 : ℝ) (ℓ : ℝ), s ^ (ℓ - 1) * (kernelF s) ^ ℓ ≤
          Real.log ℓ := by
        have hint_inv : IntegrableOn (fun s : ℝ ↦ s⁻¹) (Set.Ico 1 (ℓ : ℝ)) :=
          ((continuousOn_inv₀.mono fun s (hs : s ∈ Set.Icc (1 : ℝ) (ℓ : ℝ)) ↦
            (zero_lt_one.trans_le hs.1).ne').integrableOn_Icc).mono Ico_subset_Icc_self le_rfl
        have hmono_inv : ∫ s in Set.Ico (1 : ℝ) (ℓ : ℝ), s ^ (ℓ - 1) * (kernelF s) ^ ℓ ≤
            ∫ s in Set.Ico (1 : ℝ) (ℓ : ℝ), s⁻¹ := by
          refine setIntegral_mono_on hint_1ℓ hint_inv measurableSet_Ico fun s hs ↦ ?_
          have hs0 : 0 < s := zero_lt_one.trans_le hs.1
          have hpow_le : s ^ (ℓ - 1) * (kernelF s) ^ ℓ = (1 - Real.exp (-s)) ^ ℓ * s⁻¹ := by
            rw [kernelF_of_ne_zero hs0.ne', div_pow]
            have heq_pow : ℓ = (ℓ - 1) + 1 := (Nat.sub_add_cancel hℓ).symm
            nth_rw 3 [heq_pow]
            rw [pow_succ]
            field_simp [hs0.ne']
          rw [hpow_le]
          have h1e_nn : 0 ≤ 1 - Real.exp (-s) := by
            linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs0.le)]
          have h1e_le : (1 - Real.exp (-s)) ^ ℓ ≤ 1 :=
            pow_le_one₀ h1e_nn (by linarith [Real.exp_pos (-s)])
          exact mul_le_of_le_one_left (inv_nonneg.mpr hs0.le) h1e_le
        have heval_inv : ∫ s in Set.Ico (1 : ℝ) (ℓ : ℝ), s⁻¹ = Real.log ℓ := by
          rw [integral_Ico_eq_integral_Ioo, integral_Ioo_inv_eq_log zero_lt_one h1ℓ.le, div_one]
        exact hmono_inv.trans_eq heval_inv
      have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ico (1 : ℝ) (ℓ : ℝ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2.1
      rw [hsplit, setIntegral_union hdisj measurableSet_Ico hint_01 hint_1ℓ]
      linarith
  have hfac_eq : (ℓ.factorial : ℝ) * (((ℓ - 1).factorial : ℝ)⁻¹) = (ℓ : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), mul_one, Nat.cast_add,
      Nat.cast_one]
  rw [expectedCompleteStableCount_eq]
  calc (ℓ.factorial : ℝ) * diagStabilityProb ℓ 1
      ≤ (ℓ.factorial : ℝ) * (Real.exp 2 * (((ℓ - 1).factorial : ℝ)⁻¹ *
          ∫ s in Set.Ioo (0 : ℝ) (ℓ : ℝ), s ^ (ℓ - 1) * (kernelF s) ^ ℓ)) := by
        gcongr; exact h1.trans (mul_le_mul_of_nonneg_left hfeller (Real.exp_pos 2).le)
    _ = Real.exp 2 * ((ℓ.factorial : ℝ) * ((ℓ - 1).factorial : ℝ)⁻¹) *
          ∫ s in Set.Ioo (0 : ℝ) (ℓ : ℝ), s ^ (ℓ - 1) * (kernelF s) ^ ℓ := by ring
    _ ≤ Real.exp 2 * (ℓ : ℝ) * (1 + Real.log ℓ) := by rw [hfac_eq]; gcongr

/-! ### 3. Shared Subcritical Feller-Simplex Split Bound -/

/-- Shared upper bound for `expectedCompleteStableCount ℓ p` splitting `s = ∑ x_i` at `s₀`.
Used in both Theorem 1(i) and Theorem 3.5. -/
theorem expectedCompleteStableCount_le_split {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) {s₀ : ℝ} (hs0_ge : 2 ≤ s₀) (hs0_le : s₀ ≤ ℓ)
    (hexp : Real.exp ((p : ℝ) * s₀) ≤ (ℓ : ℝ) / 2) :
    expectedCompleteStableCount ℓ p ≤
      Real.exp 2 * (ℓ : ℝ) *
        (((1 - Real.exp (-((p : ℝ) * s₀))) ^ ℓ / ((p : ℝ) * s₀)) /
          ((ℓ : ℝ) / (Real.exp ((p : ℝ) * s₀) - 1) - 1 / ((p : ℝ) * s₀))) +
      Real.exp 2 * (ℓ : ℝ) * Real.log ((ℓ : ℝ) / s₀) *
        (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ s₀⁻¹} := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have _ := isProbabilityMeasure_uniformSpacingsLaw hℓ1
  let Cube := Set.univ.pi fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1
  have hmeasCube : MeasurableSet Cube := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let g₁ : ℝ → ℝ := fun s ↦ if s ≤ s₀ then (p : ℝ) ^ ℓ * (kernelF ((p : ℝ) * s)) ^ ℓ else 0
  let g₂ : ℝ → ℝ := fun s ↦ if s₀ < s then (s ^ ℓ)⁻¹ else 0
  have hpt : ∀ x ∈ Cube,
      (p : ℝ) ^ ℓ * ∏ j : Fin ℓ, kernelF ((p : ℝ) * ((∑ i : Fin ℓ, x i) - x j)) ≤
        Real.exp 2 * g₁ (∑ i, x i) + Real.exp 2 * g₂ (∑ i, x i) := by
    intro x hx
    set s : ℝ := ∑ i : Fin ℓ, x i
    by_cases hs : s ≤ s₀
    · have hpk := prod_kernelF_le_exp_mul_pow (fun j ↦ (hx j trivial).1) hp0 le_rfl
        fun j ↦ by nlinarith [p.2.1, p.2.2, (hx j trivial).1, (hx j trivial).2]
      simp only [add_zero] at hpk
      have hg1 : g₁ s = (p : ℝ) ^ ℓ * (kernelF ((p : ℝ) * s)) ^ ℓ := by
        dsimp only [g₁]; simp only [hs, ↓reduceIte]
      have hg2 : g₂ s = 0 := by
        dsimp only [g₂]; simp only [not_lt.mpr hs, ↓reduceIte]
      rw [hg1, hg2, mul_zero, add_zero]
      calc (p : ℝ) ^ ℓ * ∏ j : Fin ℓ, kernelF ((p : ℝ) * (s - x j))
          ≤ (p : ℝ) ^ ℓ * (Real.exp 2 * (kernelF ((p : ℝ) * s)) ^ ℓ) :=
            mul_le_mul_of_nonneg_left hpk (pow_nonneg p.2.1 _)
        _ = Real.exp 2 * ((p : ℝ) ^ ℓ * (kernelF ((p : ℝ) * s)) ^ ℓ) := by ring
    · have hs_gt : s₀ < s := not_le.mp hs
      have hs_pos : 0 < s := by linarith
      have hg1 : g₁ s = 0 := by
        dsimp only [g₁]; simp only [hs, ↓reduceIte]
      have hg2 : g₂ s = (s ^ ℓ)⁻¹ := by
        dsimp only [g₂]; simp only [hs_gt, ↓reduceIte]
      rw [hg1, hg2, mul_zero, zero_add]
      have hterm : ∀ j : Fin ℓ,
          kernelF ((p : ℝ) * (s - x j)) ≤ ((p : ℝ) * s)⁻¹ * Real.exp (2 * x j / s) := by
        intro j
        have hxj := hx j trivial
        have h1j : 0 < s - x j := by linarith [hxj.2]
        have hpj : 0 < (p : ℝ) * (s - x j) := mul_pos hp0 h1j
        have hk_inv : kernelF ((p : ℝ) * (s - x j)) ≤ ((p : ℝ) * (s - x j))⁻¹ := by
          rw [kernelF_of_ne_zero hpj.ne', inv_eq_one_div]
          exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-((p : ℝ) * (s - x j)))])
            hpj.le
        have hfrac_mem : x j / s ∈ Set.Icc (0 : ℝ) (1 / 2) := by
          refine ⟨div_nonneg hxj.1 hs_pos.le, ?_⟩
          rw [div_le_iff₀ hs_pos]
          linarith [hxj.2]
        have h1_sub : Real.exp (-2 * (x j / s)) ≤ 1 - x j / s :=
          exp_neg_two_mul_le_one_sub hfrac_mem
        have h1_pos : 0 < 1 - x j / s := lt_of_lt_of_le (Real.exp_pos _) h1_sub
        have hinv_le : (1 - x j / s)⁻¹ ≤ Real.exp (2 * x j / s) := by
          rw [inv_le_iff_one_le_mul₀ h1_pos, mul_comm]
          calc (1 : ℝ) = Real.exp (-2 * (x j / s)) * Real.exp (2 * x j / s) := by
                rw [← Real.exp_add]; ring_nf; simp
            _ ≤ (1 - x j / s) * Real.exp (2 * x j / s) :=
                mul_le_mul_of_nonneg_right h1_sub (Real.exp_pos _).le
        have heq_sub : ((p : ℝ) * (s - x j))⁻¹ = ((p : ℝ) * s)⁻¹ * (1 - x j / s)⁻¹ := by
          have hs_ne : s ≠ 0 := hs_pos.ne'
          field_simp [hp0.ne', hs_ne]
        calc kernelF ((p : ℝ) * (s - x j))
            ≤ ((p : ℝ) * (s - x j))⁻¹ := hk_inv
          _ = ((p : ℝ) * s)⁻¹ * (1 - x j / s)⁻¹ := heq_sub
          _ ≤ ((p : ℝ) * s)⁻¹ * Real.exp (2 * x j / s) :=
              mul_le_mul_of_nonneg_left hinv_le (inv_nonneg.mpr (mul_pos hp0 hs_pos).le)
      have hprod_le : (p : ℝ) ^ ℓ * ∏ j : Fin ℓ, kernelF ((p : ℝ) * (s - x j)) ≤
          Real.exp 2 * (s ^ ℓ)⁻¹ := by
        calc (p : ℝ) ^ ℓ * ∏ j : Fin ℓ, kernelF ((p : ℝ) * (s - x j))
            ≤ (p : ℝ) ^ ℓ * ∏ j : Fin ℓ, (((p : ℝ) * s)⁻¹ * Real.exp (2 * x j / s)) := by
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg p.2.1 _)
              exact Finset.prod_le_prod₀ (fun j _ ↦ (kernelF_pos _).le) fun j _ ↦ hterm j
          _ = (p : ℝ) ^ ℓ * (((p : ℝ) * s)⁻¹ ^ ℓ * Real.exp (∑ j : Fin ℓ, 2 * x j / s)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Real.exp_sum]
          _ = Real.exp (2 * s / s) * (s ^ ℓ)⁻¹ := by
              rw [← Finset.sum_div, ← Finset.mul_sum]
              change (p : ℝ) ^ ℓ * (((p : ℝ) * s)⁻¹ ^ ℓ * Real.exp (2 * s / s)) = _
              rw [inv_pow, mul_pow]
              field_simp [hp0.ne', hs_pos.ne']
          _ = Real.exp 2 * (s ^ ℓ)⁻¹ := by
              congr 2; field_simp [hs_pos.ne']
      exact hprod_le
  have hg₁_meas : Measurable g₁ :=
    Measurable.ite measurableSet_Iic
      (measurable_const.mul
        ((measurable_kernelF.comp (measurable_const.mul measurable_id)).pow_const ℓ))
      measurable_const
  have hg₂_meas : Measurable g₂ :=
    Measurable.ite measurableSet_Ioi (measurable_id.pow_const ℓ).inv measurable_const
  have hg₁_nn : ∀ s : ℝ, 0 ≤ g₁ s := fun s ↦ by
    dsimp only [g₁]; split_ifs
    · exact mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (kernelF_pos _).le _)
    · exact le_rfl
  have hg₂_nn : ∀ s : ℝ, 0 ≤ g₂ s := fun s ↦ by
    dsimp only [g₂]; split_ifs with hs
    · exact inv_nonneg.mpr (pow_nonneg (by linarith) _)
    · exact le_rfl
  have hint_g1 : IntegrableOn (fun s : ℝ ↦ s ^ (ℓ - 1) * g₁ s) (Set.Ioo 0 (ℓ : ℝ)) := by
    have hdom : IntegrableOn (fun s : ℝ ↦ s ^ (ℓ - 1) * ((p : ℝ) ^ ℓ *
        (kernelF ((p : ℝ) * s)) ^ ℓ)) (Set.Ioo 0 (ℓ : ℝ)) :=
      ((continuousOn_pow (ℓ - 1)).mul
        (((continuous_kernelF.comp (continuous_const.mul continuous_id)).pow ℓ).const_mul
          _).continuousOn).integrableOn_Icc.mono Ioo_subset_Icc_self le_rfl
    refine hdom.mono' (((measurable_id.pow_const _).mul hg₁_meas).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs.1.le _) (hg₁_nn s))]
    dsimp only [g₁]; split_ifs
    · exact le_rfl
    · rw [mul_zero]
      exact mul_nonneg (pow_nonneg hs.1.le _) (mul_nonneg (pow_nonneg p.2.1 _)
        (pow_nonneg (kernelF_pos _).le _))
  have hint_g2 : IntegrableOn (fun s : ℝ ↦ s ^ (ℓ - 1) * g₂ s) (Set.Ioo 0 (ℓ : ℝ)) := by
    have hdom : IntegrableOn (fun _s : ℝ ↦ (1 : ℝ)) (Set.Ioo 0 (ℓ : ℝ)) :=
      integrableOn_const measure_Ioo_lt_top.ne
    refine hdom.mono' (((measurable_id.pow_const _).mul hg₂_meas).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs.1.le _) (hg₂_nn s))]
    dsimp only [g₂]; split_ifs with hs0
    · have hs1 : 1 ≤ s := by linarith
      have hpow : s ^ (ℓ - 1) * (s ^ ℓ)⁻¹ = s⁻¹ := by
        have heq_pow : ℓ = (ℓ - 1) + 1 := (Nat.sub_add_cancel hℓ1).symm
        nth_rw 2 [heq_pow]
        rw [pow_succ]
        field_simp [hs.1.ne']
      rw [hpow]
      exact inv_le_one_of_one_le₀ hs1
    · simp only [mul_zero, zero_le_one]
  have hmeas_sum : Measurable fun x : Fin ℓ → ℝ ↦ ∑ i, x i :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hint_x1 : IntegrableOn (fun x : Fin ℓ → ℝ ↦ Real.exp 2 * g₁ (∑ i, x i)) Cube := by
    have hfin : volume Cube ≠ ⊤ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top.ne
    refine (integrableOn_const (C := Real.exp 2 * (p : ℝ) ^ ℓ) hfin).mono'
      ((measurable_const.mul (hg₁_meas.comp hmeas_sum)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hmeasCube] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos 2).le (hg₁_nn _))]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 2).le
    dsimp only [g₁]; split_ifs
    · have hsn : 0 ≤ ∑ i : Fin ℓ, x i := Finset.sum_nonneg fun i _ ↦ (hx i trivial).1
      have hk1 : (kernelF ((p : ℝ) * ∑ i : Fin ℓ, x i)) ^ ℓ ≤ 1 :=
        pow_le_one₀ (kernelF_pos _).le (kernelF_le_one (mul_nonneg p.2.1 hsn))
      exact mul_le_of_le_one_right (pow_nonneg p.2.1 _) hk1
    · positivity
  have hint_x2 : IntegrableOn (fun x : Fin ℓ → ℝ ↦ Real.exp 2 * g₂ (∑ i, x i)) Cube := by
    have hfin : volume Cube ≠ ⊤ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top.ne
    refine (integrableOn_const (C := Real.exp 2 * (s₀ ^ ℓ)⁻¹) hfin).mono'
      ((measurable_const.mul (hg₂_meas.comp hmeas_sum)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hmeasCube] with x _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos 2).le (hg₂_nn _))]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 2).le
    dsimp only [g₂]; split_ifs with hs
    · exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) hs.le _)
    · positivity
  have hI1 : ∫ x in Cube, g₁ (∑ i, x i) ≤ ((ℓ - 1).factorial : ℝ)⁻¹ *
      (((1 - Real.exp (-((p : ℝ) * s₀))) ^ ℓ / ((p : ℝ) * s₀)) /
        ((ℓ : ℝ) / (Real.exp ((p : ℝ) * s₀) - 1) - 1 / ((p : ℝ) * s₀))) := by
    refine (integral_cube_comp_sum_le hℓ1 hg₁_meas hg₁_nn hint_g1).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsplit : Set.Ioo (0 : ℝ) (ℓ : ℝ) = Set.Ioo 0 s₀ ∪ Set.Ico s₀ (ℓ : ℝ) := by
      ext s
      exact ⟨fun ⟨a, b⟩ ↦ (lt_or_ge s s₀).imp (fun h ↦ ⟨a, h⟩) (fun h ↦ ⟨h, b⟩),
        fun h ↦ h.elim (fun ⟨a, b⟩ ↦ ⟨a, lt_of_lt_of_le b hs0_le⟩)
          (fun ⟨a, b⟩ ↦ ⟨lt_of_lt_of_le (by linarith : (0 : ℝ) < s₀) a, b⟩)⟩
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) s₀) (Set.Ico s₀ (ℓ : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2.1
    have hi_a : IntegrableOn (fun s ↦ s ^ (ℓ - 1) * g₁ s) (Set.Ioo 0 s₀) :=
      hint_g1.mono_set (Set.Ioo_subset_Ioo_right hs0_le)
    have hi_b : IntegrableOn (fun s ↦ s ^ (ℓ - 1) * g₁ s) (Set.Ico s₀ (ℓ : ℝ)) :=
      hint_g1.mono_set (Set.Ico_subset_Ioo_left (by linarith))
    have hzero_b : ∫ s in Set.Ico s₀ (ℓ : ℝ), s ^ (ℓ - 1) * g₁ s = 0 := by
      rw [integral_Ico_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      dsimp only [g₁]
      simp only [not_le.mpr hs.1, ↓reduceIte, mul_zero]
    have heq_a : ∫ s in Set.Ioo (0 : ℝ) s₀, s ^ (ℓ - 1) * g₁ s =
        ∫ η in Set.Ioo (0 : ℝ) ((p : ℝ) * s₀), (1 - Real.exp (-η)) ^ ℓ / η := by
      have hcon : ∫ s in Set.Ioo (0 : ℝ) s₀, s ^ (ℓ - 1) * g₁ s =
          (p : ℝ) * ∫ s in Set.Ioo (0 : ℝ) s₀,
            (1 - Real.exp (-((p : ℝ) * s))) ^ ℓ / ((p : ℝ) * s) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        dsimp only [g₁]
        simp only [hs.2.le, ↓reduceIte]
        rw [kernelF_of_ne_zero (mul_pos hp0 hs.1).ne', div_pow, mul_pow]
        have hs_pow : s ^ ℓ = s ^ (ℓ - 1) * s := by
          conv_lhs => rw [← Nat.sub_add_cancel hℓ1, pow_succ]
        rw [hs_pow]
        field_simp [hp0.ne', hs.1.ne']
      rw [hcon, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_of_le (mul_pos hp0 (by linarith)).le]
      have hsub := intervalIntegral.smul_integral_comp_mul_left
        (fun η : ℝ ↦ (1 - Real.exp (-η)) ^ ℓ / η) (p : ℝ) (a := 0) (b := s₀)
      rw [mul_zero, smul_eq_mul] at hsub
      rw [← hsub]
    rw [hsplit, setIntegral_union hdisj measurableSet_Ico hi_a hi_b, hzero_b, add_zero, heq_a]
    exact phiIntegral_le hℓ (mul_pos hp0 (by linarith)) hexp
  have hI2 : ∫ x in Cube, g₂ (∑ i, x i) ≤ ((ℓ - 1).factorial : ℝ)⁻¹ *
      (Real.log ((ℓ : ℝ) / s₀) * (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ s₀⁻¹}) := by
    have hmul_int : IntegrableOn
        (fun s ↦ s ^ (ℓ - 1) * g₂ s * (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ s⁻¹})
        (Set.Ioo (0 : ℝ) (ℓ : ℝ)) := by
      have hm_set : Measurable fun s : ℝ ↦ uniformSpacingsLaw ℓ {v | maxSpacing v ≤ s⁻¹} := by
        have hm_le : MeasurableSet {q : ℝ × (Fin ℓ → ℝ) | maxSpacing q.2 ≤ q.1⁻¹} :=
          measurableSet_le (measurable_maxSpacing.comp measurable_snd) measurable_fst.inv
        have h1 : Measurable fun s : ℝ ↦
            ∫⁻ v, (if maxSpacing v ≤ s⁻¹ then (1 : ℝ≥0∞) else 0) ∂(uniformSpacingsLaw ℓ) :=
          Measurable.lintegral_prod_right' (f := fun q : ℝ × (Fin ℓ → ℝ) ↦
            if maxSpacing q.2 ≤ q.1⁻¹ then (1 : ℝ≥0∞) else 0)
            (Measurable.ite hm_le measurable_const measurable_const)
        convert h1 using 1
        ext s
        have hs : MeasurableSet {v : Fin ℓ → ℝ | maxSpacing v ≤ s⁻¹} :=
          measurableSet_le measurable_maxSpacing measurable_const
        have hind : (fun v : Fin ℓ → ℝ ↦ if maxSpacing v ≤ s⁻¹ then (1 : ℝ≥0∞) else 0) =
            {v : Fin ℓ → ℝ | maxSpacing v ≤ s⁻¹}.indicator (fun _ ↦ 1) := by
          ext v; by_cases hv : maxSpacing v ≤ s⁻¹ <;> simp [hv]
        rw [hind, lintegral_indicator hs, setLIntegral_const, one_mul]
      refine (hint_g2.bdd_mul (ENNReal.measurable_toReal.comp hm_set).aestronglyMeasurable
        (c := 1) (.of_forall fun _ ↦ ?_)).congr (.of_forall fun _ ↦ mul_comm _ _)
      dsimp only [Function.comp_def]
      rw [← measureReal_def, Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    rw [integral_cube_comp_sum_eq hℓ1 hg₂_meas hg₂_nn hmul_int]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases eq_or_lt_of_le hs0_le with rfl | hs0_lt
    · have hzero : ∫ s in Set.Ioo (0 : ℝ) (ℓ : ℝ),
          s ^ (ℓ - 1) * g₂ s * (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ s⁻¹} = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        dsimp only [g₂]
        simp only [not_lt.mpr hs.2.le, ↓reduceIte, mul_zero, zero_mul]
      rw [hzero, div_self (by positivity), Real.log_one, zero_mul]
    · have hsplit : Set.Ioo (0 : ℝ) (ℓ : ℝ) = Set.Ioc 0 s₀ ∪ Set.Ioo s₀ (ℓ : ℝ) := by
        ext s
        exact ⟨fun ⟨a, b⟩ ↦ (le_or_gt s s₀).imp (fun h ↦ ⟨a, h⟩) (fun h ↦ ⟨h, b⟩),
          fun h ↦ h.elim (fun ⟨a, b⟩ ↦ ⟨a, lt_of_le_of_lt b hs0_lt⟩)
            (fun ⟨a, b⟩ ↦ ⟨lt_trans (by linarith : (0 : ℝ) < s₀) a, b⟩)⟩
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) s₀) (Set.Ioo s₀ (ℓ : ℝ)) :=
        Set.disjoint_left.mpr fun (_ : ℝ) h1 h2 ↦ not_lt_of_ge h1.2 h2.1
      have hi_a : IntegrableOn
          (fun s ↦ s ^ (ℓ - 1) * g₂ s * (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ s⁻¹})
          (Set.Ioc 0 s₀) := hmul_int.mono_set (Set.Ioc_subset_Ioo_right hs0_lt)
      have hi_b : IntegrableOn
          (fun s ↦ s ^ (ℓ - 1) * g₂ s * (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ s⁻¹})
          (Set.Ioo s₀ (ℓ : ℝ)) := hmul_int.mono_set (Set.Ioo_subset_Ioo_left (by linarith))
      have hzero_a : ∫ s in Set.Ioc (0 : ℝ) s₀,
          s ^ (ℓ - 1) * g₂ s * (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ s⁻¹} = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        dsimp only [g₂]
        simp only [not_lt.mpr hs.2, ↓reduceIte, mul_zero, zero_mul]
      have hrhs_int : IntegrableOn
          (fun s ↦ s⁻¹ * (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ s₀⁻¹})
          (Set.Ioo s₀ (ℓ : ℝ)) :=
        (((continuousOn_inv₀.mono fun s (hs : s ∈ Set.Icc s₀ (ℓ : ℝ)) ↦
          (by linarith [hs.1] : s ≠ 0)).mul_const _).integrableOn_Icc).mono
          Ioo_subset_Icc_self le_rfl
      have hmono_b : ∫ s in Set.Ioo s₀ (ℓ : ℝ),
          s ^ (ℓ - 1) * g₂ s * (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ s⁻¹} ≤
          ∫ s in Set.Ioo s₀ (ℓ : ℝ),
            s⁻¹ * (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ s₀⁻¹} := by
        refine setIntegral_mono_on hi_b hrhs_int measurableSet_Ioo fun s hs ↦ ?_
        have hs_pos : 0 < s := by linarith [hs.1]
        have hpow : s ^ (ℓ - 1) * g₂ s = s⁻¹ := by
          dsimp only [g₂]
          simp only [hs.1, ↓reduceIte]
          have hs_pow : s ^ ℓ = s ^ (ℓ - 1) * s := by
            conv_lhs => rw [← Nat.sub_add_cancel hℓ1, pow_succ]
          rw [hs_pow]
          field_simp [hs_pos.ne']
        rw [hpow]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hs_pos.le)
        exact measureReal_mono (fun v hv ↦ le_trans hv (inv_anti₀ (by linarith) hs.1.le))
          (measure_ne_top _ _)
      have hrhs_eval : ∫ s in Set.Ioo s₀ (ℓ : ℝ),
          s⁻¹ * (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ s₀⁻¹} =
          Real.log ((ℓ : ℝ) / s₀) * (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ s₀⁻¹} := by
        rw [integral_mul_const, integral_Ioo_inv_eq_log (by linarith) hs0_lt.le]
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioo hi_a hi_b, hzero_a, zero_add]
      exact hmono_b.trans_eq hrhs_eval
  have hfac_eq : (ℓ.factorial : ℝ) * (((ℓ - 1).factorial : ℝ)⁻¹) = (ℓ : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ1
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), mul_one, Nat.cast_add,
      Nat.cast_one]
  have hdiag_le : diagStabilityProb ℓ (p : ℝ) ≤
      (Real.exp 2 * ∫ x in Cube, g₁ (∑ i, x i)) + Real.exp 2 * ∫ x in Cube, g₂ (∑ i, x i) := by
    have hsum := setIntegral_mono_on ((integrableOn_cube_kernelF_prod p).const_mul _)
      (hint_x1.add hint_x2) hmeasCube hpt
    dsimp only [Pi.add_apply] at hsum
    change _ ≤ ∫ x in Cube, (fun x ↦ Real.exp 2 * g₁ (∑ i, x i)) x +
        (fun x ↦ Real.exp 2 * g₂ (∑ i, x i)) x at hsum
    rw [integral_add hint_x1 hint_x2] at hsum
    simp_rw [integral_const_mul] at hsum
    exact (diagStabilityProb_le_prod_kernelF ℓ p).trans hsum
  rw [expectedCompleteStableCount_eq]
  calc (ℓ.factorial : ℝ) * diagStabilityProb ℓ (p : ℝ)
      ≤ (ℓ.factorial : ℝ) *
          ((Real.exp 2 * ∫ x in Cube, g₁ (∑ i, x i)) +
            Real.exp 2 * ∫ x in Cube, g₂ (∑ i, x i)) :=
        mul_le_mul_of_nonneg_left hdiag_le (Nat.cast_nonneg _)
    _ = Real.exp 2 * ((ℓ.factorial : ℝ) * ∫ x in Cube, g₁ (∑ i, x i)) +
          Real.exp 2 * ((ℓ.factorial : ℝ) * ∫ x in Cube, g₂ (∑ i, x i)) := by ring
    _ ≤ Real.exp 2 * ((ℓ.factorial : ℝ) * (((ℓ - 1).factorial : ℝ)⁻¹ *
            (((1 - Real.exp (-((p : ℝ) * s₀))) ^ ℓ / ((p : ℝ) * s₀)) /
              ((ℓ : ℝ) / (Real.exp ((p : ℝ) * s₀) - 1) - 1 / ((p : ℝ) * s₀))))) +
          Real.exp 2 * ((ℓ.factorial : ℝ) * (((ℓ - 1).factorial : ℝ)⁻¹ *
            (Real.log ((ℓ : ℝ) / s₀) *
              (uniformSpacingsLaw ℓ).real {v | maxSpacing v ≤ s₀⁻¹}))) := by
        gcongr
    _ = _ := by
        rw [← mul_assoc (ℓ.factorial : ℝ), hfac_eq, ← mul_assoc (ℓ.factorial : ℝ), hfac_eq]
        ring

end Papers.arxiv_2406_10319
