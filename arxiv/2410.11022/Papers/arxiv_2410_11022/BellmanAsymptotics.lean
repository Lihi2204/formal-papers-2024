module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harley Wiltzer, Marc G. Bellemare, David
   Meger, Patrick Shafto, Yash Jhaveri, "Action Gaps and Advantages in Continuous-Time
   Distributional Reinforcement Learning", arXiv:2410.11022 (v1),
   https://arxiv.org/abs/2410.11022. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2410_11022.DistributionalSuperiority
public import Papers.arxiv_2410_11022.ErrataExamples
public import Papers.arxiv_2410_11022.ItoSDEMomentBounds
public import Papers.arxiv_2410_11022.ItoSDESolution
public import Papers.arxiv_2410_11022.ReturnCollapse
public import Papers.arxiv_2410_11022.ReturnMoments
public import Papers.arxiv_2410_11022.Setting
public import Papers.arxiv_2410_11022.SuperiorityAsymptotics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Bellman Split, `o(h)` Local Remainder, Lipschitz Proposition 3.4, and Joint `n = 2` Witness

This module completes the Section 4.2 Bellman asymptotics, state-Lipschitz Proposition 3.4, and
joint `n = 2` non-vacuity instantiation for Wiltzer, Bellemare, Meger, Shafto, and Jhaveri,
*Action Gaps and Advantages in Continuous-Time Distributional Reinforcement Learning*
(`arXiv:2410.11022v1`), under standard Lean axioms:

1. **Section 4.2 Bellman split & `o(h)` remainder (`distributional-superiority.tex:163-172`)**:
   pathwise `trajectoryReturn_split` and `L^p` little-`o(h)` remainder bounds for continuous,
   polynomially growing running rewards (plus action-SDE and Lipschitz `ℕ`-exponent corollaries).
2. **Lipschitz Proposition 3.4 & joint `n = 2` non-vacuity**:
   `scalarActionGap_le_wpActionGap_of_lipschitz` for Lipschitz finite-horizon MDPs and joint
   instantiation `dim2_theorems_nonvacuous` on `dim2EllipticMDP`.

## Main declarations

* `Papers.«arxiv-2410.11022».trajectoryReturn_split`,
  `Papers.«arxiv-2410.11022».bellmanRemainder`,
  `Papers.«arxiv-2410.11022».tendsto_integral_rpow_bellmanRemainder_div_zero`,
  `Papers.«arxiv-2410.11022».isLittleO_integral_rpow_bellmanRemainder`,
  `Papers.«arxiv-2410.11022».tendsto_integral_rpow_bellmanRemainder_action_div_zero`,
  `Papers.«arxiv-2410.11022».tendsto_integral_pow_bellmanRemainder_lipschitz_div_zero`.
* `Papers.«arxiv-2410.11022».scalarActionGap_le_wpActionGap_of_lipschitz`,
  `Papers.«arxiv-2410.11022».dim2_theorems_nonvacuous`.

## Source correspondence

* `sections/distributional-action-gap.tex`: Proposition 3.4
  (`\label{distgapactiongap}`).
* `sections/distributional-superiority.tex`: Section 4.2
  (lines 163–172).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology TauCeti
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_11022

private lemma continuous_of_lipschitz_reward {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ y₁ y₂, |f y₁ - f y₂| ≤ C * ‖y₁ - y₂‖) : Continuous f := by
  rw [Metric.continuous_iff]
  intro y ε hε
  refine ⟨ε / (C + 1), div_pos hε (by positivity), fun z hz ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hz
  calc |f z - f y| ≤ C * ‖z - y‖ := hf z y
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hz.le hC
    _ < ε := by
        have : C < C + 1 := lt_add_one C
        nlinarith [div_mul_cancel₀ ε (by positivity : C + 1 ≠ 0)]

private lemma integrable_norm_rpow_memLp {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → EuclideanSpace ℝ (Fin n)} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ p) P := by
  refine ⟨((Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable
    hf.aestronglyMeasurable.norm), ?_⟩
  have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf.aestronglyMeasurable).mp
    hf.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hp.le] at hlt
  rw [HasFiniteIntegral]
  refine (lintegral_mono fun ω ↦ ?_).trans_lt hlt
  rw [Real.eNorm_eq_ofReal (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ← Real.eNorm_eq_ofReal (norm_nonneg _),
    eNorm_norm]

private lemma rpow_le_one_add_rpow {z a b : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ a) (hab : a ≤ b) :
    z ^ a ≤ 1 + z ^ b := by
  rcases le_or_gt z 1 with hz1 | hz1
  · exact (Real.rpow_le_one hz hz1 ha).trans (le_add_of_nonneg_right (Real.rpow_nonneg hz b))
  · exact (Real.rpow_le_rpow_of_exponent_le hz1.le hab).trans (le_add_of_nonneg_left zero_le_one)

private lemma add_pow_nat_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (a + b) ^ m ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := by
  have hmax : a + b ≤ 2 * max a b := by
    linarith [le_max_left a b, le_max_right a b]
  have h1 : (a + b) ^ m ≤ (2 * max a b) ^ m := pow_le_pow_left₀ (by positivity) hmax m
  have h2 : (max a b) ^ m ≤ a ^ m + b ^ m := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; exact le_add_of_nonneg_left (pow_nonneg ha m)
    · rw [max_eq_left hba]; exact le_add_of_nonneg_right (pow_nonneg hb m)
  rw [mul_pow] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-! ### 1. Section 4.2: Bellman Split and `o(h)` Reward Remainder -/

section BellmanRemainder

/-- **Section 4.2 pathwise Bellman split**: for `0 < M.discount`,
`G_t = ∫_0^h γ^s r(t + s, X_{t+s}) ds + γ^h G_{t+h}` along any trajectory `X`. -/
theorem trajectoryReturn_split {n : ℕ} {A Ω : Type*} [MeasurableSpace A]
    (M : ContinuousTimeMDP n A) (hγ : 0 < M.discount)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin n)) (t h : ℝ) (ω : Ω)
    (hint₁ : IntervalIntegrable (fun s ↦ M.discount ^ (s - t) * M.reward s (X s ω))
      volume t (t + h))
    (hint₂ : IntervalIntegrable (fun s ↦ M.discount ^ (s - t) * M.reward s (X s ω))
      volume (t + h) M.horizon) :
    trajectoryReturn M X t ω =
      (∫ s in (0 : ℝ)..h, M.discount ^ s * M.reward (t + s) (X (t + s) ω)) +
        M.discount ^ h * trajectoryReturn M X (t + h) ω := by
  have heq₁ : ∫ s in t..(t + h), M.discount ^ (s - t) * M.reward s (X s ω) =
      ∫ s in (0 : ℝ)..h, M.discount ^ s * M.reward (t + s) (X (t + s) ω) := by
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun s ↦ M.discount ^ (s - t) * M.reward s (X s ω)) t (a := (0 : ℝ)) (b := h)
    rw [add_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [add_sub_cancel_left]
  have heq₂ : ∫ s in (t + h)..M.horizon, M.discount ^ (s - t) * M.reward s (X s ω) =
      M.discount ^ h *
        ∫ s in (t + h)..M.horizon, M.discount ^ (s - (t + h)) * M.reward s (X s ω) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hexp : M.discount ^ h * M.discount ^ (s - (t + h)) = M.discount ^ (s - t) := by
      rw [← Real.rpow_add hγ]; ring_nf
    rw [← mul_assoc, hexp]
  have hterm : M.discount ^ (M.horizon - t) =
      M.discount ^ h * M.discount ^ (M.horizon - (t + h)) := by
    rw [← Real.rpow_add hγ]; ring_nf
  rw [trajectoryReturn_def, trajectoryReturn_def,
    ← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂,
    heq₁, heq₂, hterm]
  ring

/-- Local running-reward Bellman remainder `R_h(ω) := ∫_0^h γ^u r(t + u, X_{t+u}(ω)) du - h r(t, x)`
for Section 4.2 (`distributional-superiority.tex:163-172`). -/
def bellmanRemainder {n : ℕ} {Ω : Type*} (r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (h : ℝ) (ω : Ω) : ℝ :=
  (∫ u in (0 : ℝ)..h, γ ^ u * r (t + u) (X (t + u) ω)) - h * r t x

theorem bellmanRemainder_def {n : ℕ} {Ω : Type*} (r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (h : ℝ) (ω : Ω) :
    bellmanRemainder r γ X t x h ω =
      (∫ u in (0 : ℝ)..h, γ ^ u * r (t + u) (X (t + u) ω)) - h * r t x := by
  unfold bellmanRemainder
  rfl

private lemma bellmanRemainder_eq_integral {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    {r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hr_cont : Continuous (Function.uncurry r))
    {γ t : ℝ} (hγ : 0 < γ) {x : EuclideanSpace ℝ (Fin n)}
    {b₀ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₀ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin n)} (hX : IsStrongItoSDESolution hB t x b₀ σ₀ X)
    {h : ℝ} (hh : 0 ≤ h) (ω : Ω) :
    bellmanRemainder r γ X t x h ω =
      ∫ u in Set.Ioc (0 : ℝ) h, (γ ^ u * r (t + u) (X (t + u) ω) - r t x) := by
  have hint₁ : IntervalIntegrable (fun u : ℝ ↦ γ ^ u * r (t + u) (X (t + u) ω)) volume 0 h := by
    have hcont : ContinuousOn (fun u : ℝ ↦ γ ^ u * r (t + u) (X (t + u) ω)) (Set.Icc 0 h) := by
      have hγc : Continuous (fun u : ℝ ↦ γ ^ u) :=
        continuous_const.rpow continuous_id fun _ ↦ Or.inl hγ.ne'
      have hXc : ContinuousOn (fun u : ℝ ↦ X (t + u) ω) (Set.Icc 0 h) :=
        (hX.continuousOn ω).comp (continuous_const.add continuous_id).continuousOn fun u hu ↦ by
          change t ≤ t + u
          linarith [hu.1]
      exact hγc.continuousOn.mul (hr_cont.comp_continuousOn
        ((continuous_const.add continuous_id).continuousOn.prodMk hXc))
    exact hcont.intervalIntegrable_of_Icc hh
  have hint₂ : IntervalIntegrable (fun _ : ℝ ↦ r t x) volume 0 h := intervalIntegrable_const
  rw [bellmanRemainder_def, show h * r t x = ∫ _u in (0 : ℝ)..h, r t x by simp [smul_eq_mul],
    ← intervalIntegral.integral_sub hint₁ hint₂, intervalIntegral.integral_of_le hh]

private lemma bellman_poly_bound {n : ℕ} {r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {γ t K_r : ℝ} (hγ : 0 < γ) (hKr : 0 ≤ K_r) {m : ℕ}
    (hr_poly : ∀ s ∈ Set.Icc t (t + 1), ∀ y, |r s y| ≤ K_r * (1 + ‖y‖ ^ m))
    (x : EuclideanSpace ℝ (Fin n)) {e : ℝ} (he : 1 ≤ e) {q : ℝ} (hq : (m : ℝ) * e ≤ 2 * q) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ y : EuclideanSpace ℝ (Fin n),
      |γ ^ u * r (t + u) y - r t x| ^ e ≤ M₀ * (1 + ‖y - x‖ ^ (2 * q)) := by
  let B_γ : ℝ := max γ 1
  have hBγ : ∀ u ∈ Set.Ioc (0 : ℝ) 1, γ ^ u ≤ B_γ := fun u hu ↦ by
    rcases le_or_gt γ 1 with hγ1 | hγ1
    · exact (Real.rpow_le_one hγ.le hγ1 hu.1.le).trans (le_max_right γ 1)
    · exact (Real.rpow_le_rpow_of_exponent_le hγ1.le hu.2).trans (by
        rw [Real.rpow_one]
        exact le_max_left γ 1)
  let A₀ : ℝ := B_γ * K_r * (1 + (2 : ℝ) ^ m * ‖x‖ ^ m) + K_r * (1 + ‖x‖ ^ m)
  let B₀ : ℝ := B_γ * K_r * (2 : ℝ) ^ m
  have hA₀ : 0 ≤ A₀ := by positivity
  have hB₀ : 0 ≤ B₀ := by positivity
  let M₀ : ℝ := (2 : ℝ) ^ (e - 1) * (A₀ ^ e + B₀ ^ e)
  refine ⟨M₀, by positivity, fun u hu y ↦ ?_⟩
  have he0 : 0 < e := zero_lt_one.trans_le he
  have htu : t + u ∈ Set.Icc t (t + 1) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have htri : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
    calc ‖y‖ = ‖x + (y - x)‖ := by rw [add_sub_cancel]
      _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
  have hr_tu : |r (t + u) y| ≤ K_r * (1 + (2 : ℝ) ^ m * (‖x‖ ^ m + ‖y - x‖ ^ m)) := by
    have h1 := hr_poly (t + u) htu y
    have h2 : ‖y‖ ^ m ≤ (‖x‖ + ‖y - x‖) ^ m := pow_le_pow_left₀ (norm_nonneg y) htri m
    have h3 := add_pow_nat_le (norm_nonneg x) (norm_nonneg (y - x)) m
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (h2.trans h3)) hKr)
  have hr_tx : |r t x| ≤ K_r * (1 + ‖x‖ ^ m) :=
    hr_poly t ⟨le_rfl, by linarith⟩ x
  have hdiff : |γ ^ u * r (t + u) y - r t x| ≤ A₀ + B₀ * ‖y - x‖ ^ m := by
    calc |γ ^ u * r (t + u) y - r t x|
        ≤ |γ ^ u * r (t + u) y| + |r t x| := abs_sub _ _
      _ = γ ^ u * |r (t + u) y| + |r t x| := by
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hγ.le u)]
      _ ≤ B_γ * (K_r * (1 + (2 : ℝ) ^ m * (‖x‖ ^ m + ‖y - x‖ ^ m))) + K_r * (1 + ‖x‖ ^ m) :=
          add_le_add (mul_le_mul (hBγ u hu) hr_tu (abs_nonneg _) (by positivity)) hr_tx
      _ = A₀ + B₀ * ‖y - x‖ ^ m := by dsimp only [A₀, B₀]; ring
  have hpow1 := (Real.rpow_le_rpow (abs_nonneg _) hdiff he0.le).trans
    (real_add_rpow_le hA₀ (mul_nonneg hB₀ (pow_nonneg (norm_nonneg _) m)) he)
  have hpow2 : (B₀ * ‖y - x‖ ^ m) ^ e ≤ B₀ ^ e * (1 + ‖y - x‖ ^ (2 * q)) := by
    rw [Real.mul_rpow hB₀ (pow_nonneg (norm_nonneg _) m), ← Real.rpow_natCast ‖y - x‖ m,
      ← Real.rpow_mul (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_one_add_rpow (norm_nonneg _) (by positivity) hq) (by positivity)
  have hsum : A₀ ^ e + B₀ ^ e * (1 + ‖y - x‖ ^ (2 * q)) ≤
      (A₀ ^ e + B₀ ^ e) * (1 + ‖y - x‖ ^ (2 * q)) := by
    have h1 : 1 ≤ 1 + ‖y - x‖ ^ (2 * q) :=
      le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
    nlinarith [Real.rpow_nonneg hA₀ e]
  calc |γ ^ u * r (t + u) y - r t x| ^ e
      ≤ (2 : ℝ) ^ (e - 1) * (A₀ ^ e + B₀ ^ e * (1 + ‖y - x‖ ^ (2 * q))) :=
        hpow1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hpow2) (by positivity))
    _ ≤ M₀ * (1 + ‖y - x‖ ^ (2 * q)) := by
        dsimp only [M₀]; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- **Section 4.2 `o(h)` local Bellman remainder**: under uniform linear-growth strong Itô SDE
solutions `X_h` and continuous running reward `r` with polynomial growth `|r s y| ≤ K_r (1+‖y‖^m)`
on `[t, t + 1]`, `(E[|∫_0^h γ^u r(t+u, X_h(t+u)) du - h r(t, x)|^p]) / h → 0` as `h ↓ 0`. -/
theorem tendsto_integral_rpow_bellmanRemainder_div_zero
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hr_cont : Continuous (Function.uncurry r))
    {γ t K K_r : ℝ} (hγ : 0 < γ) (hK : 0 < K) (hKr : 0 ≤ K_r) {m : ℕ}
    (hr_poly : ∀ s ∈ Set.Icc t (t + 1), ∀ y, |r s y| ≤ K_r * (1 + ‖y‖ ^ m))
    {x : EuclideanSpace ℝ (Fin n)}
    {b₀ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₀ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (X : ℝ → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    (hX : ∀ h ∈ Set.Ioc (0 : ℝ) 1, IsStrongItoSDESolution hB t x (b₀ h) (σ₀ h) (X h))
    (hb₀ : ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ s y, ‖b₀ h s y‖ ≤ K * (1 + ‖y‖))
    (hσ₀ : ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ s y, ‖σ₀ h s y‖ ≤ K * (1 + ‖y‖))
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun h ↦ (∫ ω, |bellmanRemainder r γ (X h) t x h ω| ^ p ∂P) / h) (𝓝[>] 0) (𝓝 0) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let q : ℝ := max 1 (p * (m : ℝ))
  have hq : 1 ≤ q := le_max_left 1 _
  have hmq : (m : ℝ) * (2 * p) ≤ 2 * q := by
    have : p * (m : ℝ) ≤ q := le_max_right 1 _
    linarith
  have hmq_p : (m : ℝ) * p ≤ 2 * q := by
    have : 0 ≤ (m : ℝ) * p := by positivity
    linarith
  obtain ⟨M₀, hM₀, hpoly_2p⟩ := bellman_poly_bound hγ hKr hr_poly x
    (by linarith : 1 ≤ 2 * p) hmq
  obtain ⟨M₁, hM₁, hpoly_p⟩ := bellman_poly_bound hγ hKr hr_poly x hp hmq_p
  have hag1_nn : 0 ≤ actionGronwallConst n 1 := (actionGronwallConst_pos (n := n) le_rfl).le
  let C_g1 : ℝ := actionGronwallConst n 1 * K ^ 2 * (1 + ‖x‖) ^ 2 * 2 *
    Real.exp (actionGronwallConst n 1 * K ^ 2 * 2 * 1)
  have hC_g1 : 0 ≤ C_g1 := by positivity
  let C_gq : ℝ := actionGronwallConst n q * K ^ (2 * q) * (1 + ‖x‖) ^ (2 * q) * 2 *
    Real.exp (actionGronwallConst n q * K ^ (2 * q) * 2 * 1)
  have hC_gq : 0 ≤ C_gq := by
    have := (actionGronwallConst_pos (n := n) hq).le
    positivity
  let M₂ : ℝ := M₀ * (1 + C_gq)
  have hM₂ : 0 ≤ M₂ := mul_nonneg hM₀ (add_nonneg zero_le_one hC_gq)
  have hunif_2q : ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      ∫ ω, ‖X h (t + u) ω - x‖ ^ (2 * q) ∂P ≤ C_gq := fun h hh u hu ↦ by
    have hts : t ≤ t + u := by linarith [hu.1]
    have hgr := integral_norm_sub_init_rpow_le_of_linear_growth hB hc (hX h hh) hK
      (hb₀ h hh) (hσ₀ h hh) hq hts
    rw [add_sub_cancel_left] at hgr
    have huq : u ^ q ≤ 1 := Real.rpow_le_one hu.1.le hu.2 (by positivity)
    have hAK : 0 ≤ actionGronwallConst n q * K ^ (2 * q) :=
      mul_nonneg (actionGronwallConst_pos hq).le (by positivity)
    refine hgr.trans ?_
    dsimp only [C_gq]
    have hpre : actionGronwallConst n q * K ^ (2 * q) * (1 + ‖x‖) ^ (2 * q) *
        (u ^ q + 1) * u ^ q ≤
        actionGronwallConst n q * K ^ (2 * q) * (1 + ‖x‖) ^ (2 * q) * 2 := by
      rw [mul_assoc _ (u ^ q + 1) (u ^ q)]
      exact mul_le_mul_of_nonneg_left (by nlinarith [Real.rpow_nonneg hu.1.le q]) (by positivity)
    have hexp : Real.exp (actionGronwallConst n q * K ^ (2 * q) * (u ^ q + 1) * u ^ q) ≤
        Real.exp (actionGronwallConst n q * K ^ (2 * q) * 2 * 1) := by
      refine Real.exp_le_exp.mpr ?_
      rw [mul_assoc _ (u ^ q + 1) (u ^ q), mul_assoc _ (2 : ℝ) 1]
      exact mul_le_mul_of_nonneg_left (by nlinarith [Real.rpow_nonneg hu.1.le q]) hAK
    exact mul_le_mul hpre hexp (Real.exp_pos _).le (by positivity)
  have hunif_2 : ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      ∫ ω, ‖X h (t + u) ω - x‖ ^ 2 ∂P ≤ C_g1 * u := fun h hh u hu ↦ by
    have hts : t ≤ t + u := by linarith [hu.1]
    have hgr := integral_norm_sub_init_rpow_le_of_linear_growth hB hc (hX h hh) hK
      (hb₀ h hh) (hσ₀ h hh) le_rfl hts
    simp only [add_sub_cancel_left, mul_one, Real.rpow_one, Real.rpow_two] at hgr
    refine hgr.trans ?_
    have hAK : 0 ≤ actionGronwallConst n 1 * K ^ 2 := mul_nonneg hag1_nn (by positivity)
    have hpre : actionGronwallConst n 1 * K ^ 2 * (1 + ‖x‖) ^ 2 * (u + 1) * u ≤
        actionGronwallConst n 1 * K ^ 2 * (1 + ‖x‖) ^ 2 * 2 * u := by
      rw [mul_assoc _ (u + 1) u, mul_assoc _ (2 : ℝ) u]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith [hu.2]) hu.1.le) (by positivity)
    have hexp : Real.exp (actionGronwallConst n 1 * K ^ 2 * (u + 1) * u) ≤
        Real.exp (actionGronwallConst n 1 * K ^ 2 * 2 * 1) := by
      refine Real.exp_le_exp.mpr ?_
      rw [mul_assoc _ (u + 1) u, mul_assoc _ (2 : ℝ) 1]
      exact mul_le_mul_of_nonneg_left (by nlinarith [hu.1, hu.2]) hAK
    calc actionGronwallConst n 1 * K ^ 2 * (1 + ‖x‖) ^ 2 * (u + 1) * u *
          Real.exp (actionGronwallConst n 1 * K ^ 2 * (u + 1) * u)
        ≤ (actionGronwallConst n 1 * K ^ 2 * (1 + ‖x‖) ^ 2 * 2 * u) *
            Real.exp (actionGronwallConst n 1 * K ^ 2 * 2 * 1) :=
          mul_le_mul hpre hexp (Real.exp_pos _).le (mul_nonneg (by positivity) hu.1.le)
      _ = C_g1 * u := by dsimp only [C_g1]; ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  let Φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦ γ ^ q.1 * r (t + q.1) q.2
  have hΦ_cont : Continuous Φ :=
    (continuous_const.rpow continuous_fst fun _ ↦ Or.inl hγ.ne').mul
      (hr_cont.comp ((continuous_const.add continuous_fst).prodMk continuous_snd))
  have hη_pos : 0 < (ε / 2) ^ (1 / p) := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hΦ_cont.continuousAt (x := (0, x)))
    ((ε / 2) ^ (1 / p)) hη_pos
  let δ : ℝ := min (δ₁ / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) zero_lt_one
  let C_tail : ℝ := √(C_g1 / δ ^ 2) * √M₂
  have hC_tail : 0 ≤ C_tail := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let h₀ : ℝ := min δ ((ε / (2 * (C_tail + 1))) ^ 2)
  have hh₀_pos : 0 < h₀ := lt_min hδ_pos (sq_pos_of_pos (by positivity))
  have hh₀_le1 : h₀ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  filter_upwards [Ioc_mem_nhdsGT hh₀_pos] with h hh
  have hh1 : h ∈ Set.Ioc (0 : ℝ) 1 := ⟨hh.1, hh.2.trans hh₀_le1⟩
  have hh_lt_δ : h ≤ δ := hh.2.trans (min_le_left _ _)
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) h)
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let g : ℝ → Ω → ℝ := fun u ω ↦ γ ^ u * r (t + u) (X h (t + u) ω) - r t x
  let G : ℝ × Ω → ℝ := fun q ↦ |γ ^ (max 0 q.1) * r (t + max 0 q.1)
    (X h (max t (t + q.1)) q.2) - r t x| ^ p
  have hG_m : Measurable G := by
    have hX_m : Measurable (fun q : ℝ × Ω ↦ X h (max t (t + q.1)) q.2) :=
      (hX h hh1).measurable_uncurry_max.comp ((measurable_const.add measurable_fst).prodMk
        measurable_snd)
    have hγ_m : Measurable (fun q : ℝ × Ω ↦ γ ^ (max 0 q.1)) :=
      (continuous_const.rpow (continuous_const.max continuous_id)
        fun _ ↦ Or.inl hγ.ne').measurable.comp measurable_fst
    have hmax_m : Measurable (fun q : ℝ × Ω ↦ t + max 0 q.1) :=
      measurable_const.add ((continuous_const.max continuous_id).measurable.comp measurable_fst)
    have hr_m : Measurable (fun q : ℝ × Ω ↦ r (t + max 0 q.1) (X h (max t (t + q.1)) q.2)) :=
      hr_cont.measurable.comp (hmax_m.prodMk hX_m)
    exact ((continuous_abs.measurable.comp ((hγ_m.mul hr_m).sub measurable_const)).pow_const p)
  have hslice_int : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      Integrable (fun ω ↦ |g u ω| ^ p) P ∧ Integrable (fun ω ↦ |g u ω| ^ (2 * p)) P ∧
      ∫ ω, |g u ω| ^ (2 * p) ∂P ≤ M₂ ∧
      ∫ ω, |g u ω| ^ p ∂P ≤ M₁ * (1 + C_gq) := fun u hu ↦ by
    have hts : t ≤ t + u := by linarith [hu.1]
    have hm_2q := memLp_sub_init_of_linear_growth hB hc (hX h hh1) hK
      (hb₀ h hh1) (hσ₀ h hh1) hq hts
    have hnorm_2q : Integrable (fun ω ↦ ‖X h (t + u) ω - x‖ ^ (2 * q)) P :=
      integrable_norm_rpow_memLp (by positivity) hm_2q
    have hm_g : Measurable (g u) :=
      (measurable_const.mul (hr_cont.measurable.comp
        (measurable_const.prodMk ((hX h hh1).measurable_of_ge hts)))).sub measurable_const
    have hint_2p : Integrable (fun ω ↦ |g u ω| ^ (2 * p)) P := by
      refine ((integrable_const (1 : ℝ)).add hnorm_2q |>.const_mul M₀).mono'
        ((continuous_abs.measurable.comp hm_g).pow_const (2 * p)).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpoly_2p u hu (X h (t + u) ω)
    have hint_p : Integrable (fun ω ↦ |g u ω| ^ p) P := by
      refine ((integrable_const (1 : ℝ)).add hnorm_2q |>.const_mul M₁).mono'
        ((continuous_abs.measurable.comp hm_g).pow_const p).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpoly_p u hu (X h (t + u) ω)
    have hbd_2p : ∫ ω, |g u ω| ^ (2 * p) ∂P ≤ M₂ := by
      have hdom := (integrable_const (1 : ℝ)).add hnorm_2q |>.const_mul M₀
      calc ∫ ω, |g u ω| ^ (2 * p) ∂P
          ≤ ∫ ω, M₀ * (1 + ‖X h (t + u) ω - x‖ ^ (2 * q)) ∂P :=
            integral_mono hint_2p hdom fun ω ↦ hpoly_2p u hu (X h (t + u) ω)
        _ = M₀ * (1 + ∫ ω, ‖X h (t + u) ω - x‖ ^ (2 * q) ∂P) := by
            rw [integral_const_mul, integral_add (integrable_const 1) hnorm_2q]
            simp
        _ ≤ M₂ := mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (hunif_2q h hh1 u hu)) hM₀
    have hbd_p : ∫ ω, |g u ω| ^ p ∂P ≤ M₁ * (1 + C_gq) := by
      have hdom := (integrable_const (1 : ℝ)).add hnorm_2q |>.const_mul M₁
      calc ∫ ω, |g u ω| ^ p ∂P
          ≤ ∫ ω, M₁ * (1 + ‖X h (t + u) ω - x‖ ^ (2 * q)) ∂P :=
            integral_mono hint_p hdom fun ω ↦ hpoly_p u hu (X h (t + u) ω)
        _ = M₁ * (1 + ∫ ω, ‖X h (t + u) ω - x‖ ^ (2 * q) ∂P) := by
            rw [integral_const_mul, integral_add (integrable_const 1) hnorm_2q]
            simp
        _ ≤ M₁ * (1 + C_gq) := mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (hunif_2q h hh1 u hu)) hM₁
    exact ⟨hint_p, hint_2p, hbd_2p, hbd_p⟩
  have hG_int : Integrable G (ν.prod P) := by
    refine (integrable_prod_iff hG_m.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu1 : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hh1.2⟩
      have heq_u : (fun ω ↦ G (u, ω)) = fun ω ↦ |g u ω| ^ p := by
        ext ω
        dsimp only [G, g]
        rw [max_eq_right hu.1.le, max_eq_right (by linarith [hu.1] : t ≤ t + u)]
      rw [heq_u]
      exact (hslice_int u hu1).1
    · have hG_norm_sm : StronglyMeasurable (Function.uncurry fun u ω ↦ ‖G (u, ω)‖) :=
        continuous_norm.comp_stronglyMeasurable hG_m.stronglyMeasurable
      refine Integrable.of_bound hG_norm_sm.integral_prod_right.aestronglyMeasurable
        (M₁ * (1 + C_gq)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu1 : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hh1.2⟩
      have heq_u : (fun ω ↦ ‖G (u, ω)‖) = fun ω ↦ |g u ω| ^ p := by
        ext ω
        dsimp only [G, g]
        rw [max_eq_right hu.1.le, max_eq_right (by linarith [hu.1] : t ≤ t + u),
          Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), heq_u]
      exact (hslice_int u hu1).2.2.2
  have hrem_m : Measurable (bellmanRemainder r γ (X h) t x h) := by
    have hsm : StronglyMeasurable (fun q : ℝ × Ω ↦ γ ^ (max 0 q.1) *
        r (t + max 0 q.1) (X h (max t (t + q.1)) q.2) - r t x) := by
      have hX_m : Measurable (fun q : ℝ × Ω ↦ X h (max t (t + q.1)) q.2) :=
        (hX h hh1).measurable_uncurry_max.comp ((measurable_const.add measurable_fst).prodMk
          measurable_snd)
      have hγ_m : Measurable (fun q : ℝ × Ω ↦ γ ^ (max 0 q.1)) :=
        (continuous_const.rpow (continuous_const.max continuous_id)
          fun _ ↦ Or.inl hγ.ne').measurable.comp measurable_fst
      have hmax_m : Measurable (fun q : ℝ × Ω ↦ t + max 0 q.1) :=
        measurable_const.add ((continuous_const.max continuous_id).measurable.comp measurable_fst)
      have hr_m : Measurable (fun q : ℝ × Ω ↦ r (t + max 0 q.1) (X h (max t (t + q.1)) q.2)) :=
        hr_cont.measurable.comp (hmax_m.prodMk hX_m)
      exact ((hγ_m.mul hr_m).sub measurable_const).stronglyMeasurable
    have heq : bellmanRemainder r γ (X h) t x h = fun ω ↦
        ∫ u, (γ ^ (max 0 u) * r (t + max 0 u) (X h (max t (t + u)) ω) - r t x) ∂ν := by
      ext ω
      rw [bellmanRemainder_eq_integral hr_cont hγ (hX h hh1) hh.1.le ω]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      rw [max_eq_right hu.1.le, max_eq_right (by linarith [hu.1] : t ≤ t + u)]
    rw [heq]
    exact (StronglyMeasurable.integral_prod_left
      (f := fun u ω ↦ γ ^ (max 0 u) * r (t + max 0 u) (X h (max t (t + u)) ω) - r t x)
      hsm).measurable
  have hpt_ω : ∀ᵐ ω ∂P, |bellmanRemainder r γ (X h) t x h ω| ^ p ≤ ∫ u, G (u, ω) ∂ν := by
    filter_upwards [hG_int.prod_left_ae] with ω hω
    have hc_u : ContinuousOn (fun u ↦ g u ω) (Set.Icc 0 h) := by
      have hγc : Continuous (fun u : ℝ ↦ γ ^ u) :=
        continuous_const.rpow continuous_id fun _ ↦ Or.inl hγ.ne'
      have hXc : ContinuousOn (fun u : ℝ ↦ X h (t + u) ω) (Set.Icc 0 h) :=
        ((hX h hh1).continuousOn ω).comp (continuous_const.add continuous_id).continuousOn
          fun u hu ↦ by change t ≤ t + u; linarith [hu.1]
      exact (hγc.continuousOn.mul (hr_cont.comp_continuousOn
        ((continuous_const.add continuous_id).continuousOn.prodMk hXc))).sub continuousOn_const
    have hω_g : Integrable (fun u ↦ 1 * |g u ω| ^ p) ν := by
      refine hω.congr ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      exact .of_forall fun u hu ↦ by
        dsimp only [G, g]
        rw [max_eq_right hu.1.le, max_eq_right (by linarith [hu.1] : t ≤ t + u), one_mul]
    have hhol := integral_mul_abs_rpow_le hp (fun _ ↦ zero_le_one) (integrable_const 1)
      ((hc_u.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self) hω_g
    have hν_real : (∫ _, (1 : ℝ) ∂ν) = h := by
      simp [ν, hh.1.le]
    rw [hν_real] at hhol
    have hh_pow1 : h ^ (p - 1) ≤ 1 := Real.rpow_le_one hh.1.le hh1.2 (sub_nonneg.mpr hp)
    have hbell_eq := bellmanRemainder_eq_integral hr_cont hγ (hX h hh1) hh.1.le ω
    have habs_le : |bellmanRemainder r γ (X h) t x h ω| ≤ ∫ u, 1 * |g u ω| ∂ν := by
      rw [hbell_eq]
      refine abs_integral_le_integral_abs.trans_eq ?_
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      simp [g]
    have hpow_le := (Real.rpow_le_rpow (abs_nonneg _) habs_le hp0.le).trans hhol
    have hrhs_nn : 0 ≤ ∫ u, 1 * |g u ω| ^ p ∂ν :=
      integral_nonneg fun _ ↦ mul_nonneg zero_le_one (by positivity)
    have h1 := hpow_le.trans (mul_le_of_le_one_left hrhs_nn hh_pow1)
    refine h1.trans_eq ?_
    refine integral_congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    exact .of_forall fun u hu ↦ by
      dsimp only [G, g]
      rw [max_eq_right hu.1.le, max_eq_right (by linarith [hu.1] : t ≤ t + u), one_mul]
  have hrem_int : Integrable (fun ω ↦ |bellmanRemainder r γ (X h) t x h ω| ^ p) P := by
    refine hG_int.integral_prod_right.mono'
      ((continuous_abs.measurable.comp hrem_m).pow_const p).aestronglyMeasurable ?_
    filter_upwards [hpt_ω] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hω
  have hslice_eps : ∀ u ∈ Set.Ioc (0 : ℝ) h,
      ∫ ω, |g u ω| ^ p ∂P ≤ ε / 2 + C_tail * √h := fun u hu ↦ by
    have hu1 : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hh1.2⟩
    have hts : t ≤ t + u := by linarith [hu.1]
    let E : Set Ω := {ω | δ ≤ ‖X h (t + u) ω - x‖}
    have hE_m : MeasurableSet E := measurableSet_le measurable_const
      (((hX h hh1).measurable_of_ge hts).sub measurable_const).norm
    have hX2_int : Integrable (fun ω ↦ ‖X h (t + u) ω - x‖ ^ 2) P := by
      have hm2 := memLp_sub_init_of_linear_growth hB hc (hX h hh1) hK (hb₀ h hh1) (hσ₀ h hh1)
        le_rfl hts
      simpa only [mul_one, Real.rpow_two] using
        integrable_norm_rpow_memLp (by norm_num : (0 : ℝ) < 2) (by simpa only [mul_one] using hm2)
    have hmark : P.real E ≤ (C_g1 / δ ^ 2) * h := by
      have hsub : E ⊆ {ω | δ ^ 2 ≤ ‖X h (t + u) ω - x‖ ^ 2} := fun ω hω ↦
        pow_le_pow_left₀ hδ_pos.le hω 2
      have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hX2_int (δ ^ 2)
      have hle : δ ^ 2 * P.real E ≤ C_g1 * h := calc
        δ ^ 2 * P.real E ≤ δ ^ 2 * P.real {ω | δ ^ 2 ≤ ‖X h (t + u) ω - x‖ ^ 2} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg δ)
        _ ≤ ∫ ω, ‖X h (t + u) ω - x‖ ^ 2 ∂P := hmk
        _ ≤ C_g1 * u := hunif_2 h hh1 u hu1
        _ ≤ C_g1 * h := mul_le_mul_of_nonneg_left hu.2 hC_g1
      calc P.real E = (δ ^ 2 * P.real E) / δ ^ 2 := by field_simp [hδ_pos.ne']
        _ ≤ (C_g1 * h) / δ ^ 2 := div_le_div_of_nonneg_right hle (sq_nonneg δ)
        _ = (C_g1 / δ ^ 2) * h := by ring
    have hint_gp := (hslice_int u hu1).1
    have hint_g2p := (hslice_int u hu1).2.1
    have hbd_2p := (hslice_int u hu1).2.2.1
    have hE_tail : ∫ ω in E, |g u ω| ^ p ∂P ≤ C_tail * √h := by
      have hind_eq : (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω * |g u ω| ^ p) =
          E.indicator (fun ω ↦ |g u ω| ^ p) := by
        ext ω; by_cases hω : ω ∈ E <;> simp [hω]
      have hsub_int : Integrable (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω * |g u ω| ^ p) P := by
        rw [hind_eq]
        exact hint_gp.indicator hE_m
      have hlin_cs : ∫⁻ ω, ENNReal.ofReal (E.indicator (fun _ ↦ (1 : ℝ)) ω) *
          ENNReal.ofReal (|g u ω| ^ p) ∂P ≤
          ENNReal.ofReal (C_tail * √h) := by
        have hm1 : AEMeasurable (fun ω ↦ ENNReal.ofReal (E.indicator (fun _ ↦ (1 : ℝ)) ω)) P :=
          (Measurable.ennreal_ofReal (measurable_const.indicator hE_m)).aemeasurable
        have hm2_g : Measurable (fun ω ↦ |g u ω| ^ p) :=
          (continuous_abs.measurable.comp ((measurable_const.mul (hr_cont.measurable.comp
            (measurable_const.prodMk ((hX h hh1).measurable_of_ge hts)))).sub
            measurable_const)).pow_const p
        have hm2 : AEMeasurable (fun ω ↦ ENNReal.ofReal (|g u ω| ^ p)) P :=
          hm2_g.ennreal_ofReal.aemeasurable
        have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hm1 hm2
        have h1 : (∫⁻ ω, (ENNReal.ofReal (E.indicator (fun _ ↦ (1 : ℝ)) ω)) ^ (2 : ℝ) ∂P) =
            ENNReal.ofReal (P.real E) := by
          have heq1 : (fun ω ↦ (ENNReal.ofReal (E.indicator (fun _ ↦ (1 : ℝ)) ω)) ^ (2 : ℝ)) =
              E.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
            ext ω; by_cases hω : ω ∈ E <;> simp [hω]
          rw [heq1, lintegral_indicator hE_m, setLIntegral_const, one_mul, measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top P E)]
        have h2 : (∫⁻ ω, (ENNReal.ofReal (|g u ω| ^ p)) ^ (2 : ℝ) ∂P) ≤
            ENNReal.ofReal M₂ := by
          have heq2 : (fun ω ↦ (ENNReal.ofReal (|g u ω| ^ p)) ^ (2 : ℝ)) =
              fun ω ↦ ENNReal.ofReal (|g u ω| ^ (2 * p)) := by
            ext ω
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_mul (abs_nonneg _), mul_comm p 2]
          rw [heq2,
            ← ofReal_integral_eq_lintegral_ofReal hint_g2p (.of_forall fun _ ↦ by positivity)]
          exact ENNReal.ofReal_le_ofReal hbd_2p
        have h1' : (∫⁻ ω, (ENNReal.ofReal (E.indicator (fun _ ↦ (1 : ℝ)) ω)) ^ (2 : ℝ) ∂P) ≤
            ENNReal.ofReal (C_g1 / δ ^ 2 * h) :=
          h1 ▸ ENNReal.ofReal_le_ofReal hmark
        refine hhol.trans ?_
        calc (∫⁻ ω, (ENNReal.ofReal (E.indicator (fun _ ↦ (1 : ℝ)) ω)) ^ (2 : ℝ) ∂P) ^
                (1 / (2 : ℝ)) *
              (∫⁻ ω, (ENNReal.ofReal (|g u ω| ^ p)) ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ))
            ≤ ENNReal.ofReal (C_g1 / δ ^ 2 * h) ^ (1 / (2 : ℝ)) *
                ENNReal.ofReal M₂ ^ (1 / (2 : ℝ)) :=
              mul_le_mul' (ENNReal.rpow_le_rpow h1' (by norm_num))
                (ENNReal.rpow_le_rpow h2 (by norm_num))
          _ = ENNReal.ofReal (C_tail * √h) := by
              have hcg_nn : 0 ≤ C_g1 / δ ^ 2 * h :=
                mul_nonneg (div_nonneg hC_g1 (sq_nonneg δ)) hh.1.le
              rw [ENNReal.ofReal_rpow_of_nonneg hcg_nn (by norm_num),
                ENNReal.ofReal_rpow_of_nonneg hM₂ (by norm_num),
                ← ENNReal.ofReal_mul (Real.rpow_nonneg hcg_nn _)]
              congr 1
              rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity)]
              dsimp only [C_tail]; ring
      have hof : ENNReal.ofReal (∫ ω in E, |g u ω| ^ p ∂P) ≤ ENNReal.ofReal (C_tail * √h) := by
        rw [← integral_indicator hE_m, ← hind_eq, ofReal_integral_eq_lintegral_ofReal hsub_int
          (.of_forall fun ω ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
            (by positivity))]
        refine (lintegral_mono fun ω ↦ ?_).trans hlin_cs
        rw [ENNReal.ofReal_mul (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)]
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_tail (Real.sqrt_nonneg h))).mp hof
    have hE_comp : ∫ ω in Eᶜ, |g u ω| ^ p ∂P ≤ ε / 2 := by
      have hint_c : IntegrableOn (fun ω ↦ |g u ω| ^ p) Eᶜ P := hint_gp.integrableOn
      have hdom_c : IntegrableOn (fun _ : Ω ↦ ε / 2) Eᶜ P := integrableOn_const
      calc ∫ ω in Eᶜ, |g u ω| ^ p ∂P
          ≤ ∫ _ in Eᶜ, ε / 2 ∂P := by
            refine setIntegral_mono_on hint_c hdom_c hE_m.compl fun ω hω ↦ ?_
            have hlt_δ : ‖X h (t + u) ω - x‖ < δ := by simpa [E] using hω
            have hdist : dist (u, X h (t + u) ω) (0, x) < δ₁ := by
              rw [Prod.dist_eq, sup_lt_iff]
              refine ⟨?_, ?_⟩
              · rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
                calc u ≤ δ := hu.2.trans hh_lt_δ
                  _ ≤ δ₁ / 2 := min_le_left _ _
                  _ < δ₁ := half_lt_self hδ₁_pos
              · rw [dist_eq_norm]
                calc ‖X h (t + u) ω - x‖ < δ := hlt_δ
                  _ ≤ δ₁ / 2 := min_le_left _ _
                  _ < δ₁ := half_lt_self hδ₁_pos
            have hg_lt := hδ₁ hdist
            dsimp only [Φ] at hg_lt
            simp only [add_zero, Real.rpow_zero, one_mul] at hg_lt
            have hrp : |g u ω| ^ p ≤ ((ε / 2) ^ (1 / p)) ^ p :=
              Real.rpow_le_rpow (abs_nonneg _) (by simpa [Real.dist_eq, g] using hg_lt.le) hp0.le
            rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one] at hrp
        _ = (ε / 2) * P.real Eᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left measureReal_le_one (by positivity)
        _ = ε / 2 := mul_one _
    have hsplit_E : ∫ ω, |g u ω| ^ p ∂P =
        (∫ ω in E, |g u ω| ^ p ∂P) + ∫ ω in Eᶜ, |g u ω| ^ p ∂P :=
      (integral_add_compl hE_m hint_gp).symm
    rw [hsplit_E]
    linarith [hE_tail, hE_comp]
  have houter_le : ∫ u, (∫ ω, G (u, ω) ∂P) ∂ν ≤ h * (ε / 2 + C_tail * √h) := by
    have hcongr_const : (∫ _u : ℝ, (ε / 2 + C_tail * √h) ∂ν) = h * (ε / 2 + C_tail * √h) := by
      simp [ν, hh.1.le]
    rw [← hcongr_const]
    refine integral_mono_ae hG_int.integral_prod_left (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have heq_u : (fun ω ↦ G (u, ω)) = fun ω ↦ |g u ω| ^ p := by
      ext ω; dsimp only [G, g]
      rw [max_eq_right hu.1.le, max_eq_right (by linarith [hu.1] : t ≤ t + u)]
    simp_rw [heq_u]
    exact hslice_eps u hu
  have htot : ∫ ω, |bellmanRemainder r γ (X h) t x h ω| ^ p ∂P ≤
      h * (ε / 2 + C_tail * √h) := by
    calc ∫ ω, |bellmanRemainder r γ (X h) t x h ω| ^ p ∂P
        ≤ ∫ ω, (∫ u, G (u, ω) ∂ν) ∂P :=
          integral_mono_ae hrem_int hG_int.integral_prod_right hpt_ω
      _ = ∫ u, (∫ ω, G (u, ω) ∂P) ∂ν := (integral_integral_swap hG_int).symm
      _ ≤ h * (ε / 2 + C_tail * √h) := houter_le
  have hdiv_lt : (∫ ω, |bellmanRemainder r γ (X h) t x h ω| ^ p ∂P) / h < ε := by
    have hdiv1 : (∫ ω, |bellmanRemainder r γ (X h) t x h ω| ^ p ∂P) / h ≤
        ε / 2 + C_tail * √h := by
      rw [div_le_iff₀ hh.1]
      linarith
    have hsqrt_le : √h ≤ ε / (2 * (C_tail + 1)) := by
      have hh_sq : h ≤ (ε / (2 * (C_tail + 1))) ^ 2 := hh.2.trans (min_le_right _ _)
      exact (Real.sqrt_le_sqrt hh_sq).trans_eq (Real.sqrt_sq (by positivity))
    have htail_lt : C_tail * √h < ε / 2 := by
      have h1 : C_tail * √h ≤ C_tail * (ε / (2 * (C_tail + 1))) :=
        mul_le_mul_of_nonneg_left hsqrt_le hC_tail
      have h2 : C_tail * (ε / (2 * (C_tail + 1))) < ε / 2 := by
        have hlt : C_tail < C_tail + 1 := lt_add_one C_tail
        have hpos : 0 < ε / (2 * (C_tail + 1)) := by positivity
        have hmul := mul_lt_mul_of_pos_right hlt hpos
        rwa [show (C_tail + 1) * (ε / (2 * (C_tail + 1))) = ε / 2 by field_simp] at hmul
      exact h1.trans_lt h2
    linarith
  have hnn : 0 ≤ (∫ ω, |bellmanRemainder r γ (X h) t x h ω| ^ p ∂P) / h :=
    div_nonneg (integral_nonneg fun _ ↦ by positivity) hh.1.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hdiv_lt

/-- **Section 4.2 `=o(h)` equivalence**: `(E[|R_h|^p]) =o[𝓝[>] 0] id`. -/
theorem isLittleO_integral_rpow_bellmanRemainder
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hr_cont : Continuous (Function.uncurry r))
    {γ t K K_r : ℝ} (hγ : 0 < γ) (hK : 0 < K) (hKr : 0 ≤ K_r) {m : ℕ}
    (hr_poly : ∀ s ∈ Set.Icc t (t + 1), ∀ y, |r s y| ≤ K_r * (1 + ‖y‖ ^ m))
    {x : EuclideanSpace ℝ (Fin n)}
    {b₀ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₀ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (X : ℝ → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    (hX : ∀ h ∈ Set.Ioc (0 : ℝ) 1, IsStrongItoSDESolution hB t x (b₀ h) (σ₀ h) (X h))
    (hb₀ : ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ s y, ‖b₀ h s y‖ ≤ K * (1 + ‖y‖))
    (hσ₀ : ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ s y, ‖σ₀ h s y‖ ≤ K * (1 + ‖y‖))
    {p : ℝ} (hp : 1 ≤ p) :
    (fun h ↦ ∫ ω, |bellmanRemainder r γ (X h) t x h ω| ^ p ∂P) =o[𝓝[>] (0 : ℝ)] id := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr
    (tendsto_integral_rpow_bellmanRemainder_div_zero hB hc hr_cont hγ hK hKr hr_poly X hX hb₀ hσ₀
      hp)
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) hh0
  exact (hh.ne' hh0).elim

/-- **Section 4.2 action-SDE specialization (no `IsAveragedItoRegular` needed)**:
`(E[|R_h|^p]) / h → 0` for any `(h, a)`-persistent SDE solutions `X_mod h`. -/
theorem tendsto_integral_rpow_bellmanRemainder_action_div_zero
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    {r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hr_cont : Continuous (Function.uncurry r))
    {γ t K_r : ℝ} (hγ : 0 < γ) (hKr : 0 ≤ K_r) {m : ℕ}
    (hr_poly : ∀ s ∈ Set.Icc t (t + 1), ∀ y, |r s y| ≤ K_r * (1 + ‖y‖ ^ m))
    {x : EuclideanSpace ℝ (Fin n)} (a : A)
    (X_mod : ℝ → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    (hX_mod : ∀ h ∈ Set.Ioc (0 : ℝ) 1, IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) (X_mod h))
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun h ↦ (∫ ω, |bellmanRemainder r γ (X_mod h) t x h ω| ^ p ∂P) / h)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_integral_rpow_bellmanRemainder_div_zero hB hc hr_cont hγ
    (isActionItoRegular_iff.mp hreg).1 hKr hr_poly X_mod hX_mod
    (fun h _ ↦ hreg.norm_avgDrift_le (hπ.persistentMod h a t))
    (fun h _ ↦ hreg.norm_avgDiffusion_le (hπ.persistentMod h a t)) hp

/-- **Section 4.2 state-Lipschitz specialization** (`m = 1` via compactness of `[t, t + 1]`):
`(E[|R_h|^p]) / h → 0` for any continuous, state-Lipschitz running reward `r` and `p : ℕ` (`1 ≤ p`).
-/
theorem tendsto_integral_pow_bellmanRemainder_lipschitz_div_zero
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    {r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hr_cont : Continuous (Function.uncurry r))
    {γ t C_r : ℝ} (hγ : 0 < γ) (hCr : 0 ≤ C_r)
    (hr_lip : ∀ s y₁ y₂, |r s y₁ - r s y₂| ≤ C_r * ‖y₁ - y₂‖)
    {x : EuclideanSpace ℝ (Fin n)} (a : A)
    (X_mod : ℝ → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    (hX_mod : ∀ h ∈ Set.Ioc (0 : ℝ) 1, IsStrongItoSDESolution hB t x
      (avgDrift b (persistentMod π h a t)) (avgDiffusion σ (persistentMod π h a t)) (X_mod h))
    {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun h ↦ (∫ ω, |bellmanRemainder r γ (X_mod h) t x h ω| ^ p ∂P) / h)
      (𝓝[>] 0) (𝓝 0) := by
  have h0_cont : Continuous (fun s : ℝ ↦ |r s 0|) :=
    continuous_abs.comp (hr_cont.comp (continuous_id.prodMk continuous_const))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image h0_cont).bddAbove
  let K_r : ℝ := max M₀ 0 + C_r
  have hKr : 0 ≤ K_r := add_nonneg (le_max_right M₀ 0) hCr
  have hr_poly : ∀ s ∈ Set.Icc t (t + 1), ∀ y, |r s y| ≤ K_r * (1 + ‖y‖ ^ (1 : ℕ)) := by
    intro s hs y
    have h0 : |r s 0| ≤ max M₀ 0 := (hM₀ ⟨s, hs, rfl⟩).trans (le_max_left M₀ 0)
    have htri : |r s y| ≤ |r s 0| + |r s y - r s 0| := by
      simpa [sub_eq_add_neg, add_comm] using abs_add_le (r s 0) (r s y - r s 0)
    have h1 : |r s y - r s 0| ≤ C_r * ‖y‖ := by simpa using hr_lip s y 0
    have h2 : |r s y| ≤ max M₀ 0 + C_r * ‖y‖ := by linarith
    have h3 : max M₀ 0 + C_r * ‖y‖ ≤ K_r * (1 + ‖y‖) := by
      dsimp only [K_r]
      nlinarith [le_max_right M₀ 0, norm_nonneg y]
    simpa [pow_one] using h2.trans h3
  have hp_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  simpa only [Real.rpow_natCast] using
    tendsto_integral_rpow_bellmanRemainder_action_div_zero hB hc hreg hπ hr_cont hγ hKr hr_poly
      a X_mod hX_mod hp_real

end BellmanRemainder

/-! ### 2. Lipschitz Proposition 3.4 & Joint `n = 2` Non-Vacuity -/

section LipschitzGapAndDim2

/-- **Proposition 3.4 (`distgapactiongap`, finite-horizon Lipschitz MDP)**:
`scalarActionGap Q_h^π t x ≤ wpActionGap p ζ_h^π t x` for every `p ≥ 1` on state-Lipschitz
finite-horizon continuous-time MDPs. -/
theorem scalarActionGap_le_wpActionGap_of_lipschitz
    {n : ℕ} {A Ω : Type*} [Fintype A] [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    (M : ContinuousTimeMDP n A) (hM : IsFiniteHorizonMDP M)
    {t C_r C_f K : ℝ} (htT : t ≤ M.horizon) (hCr : 0 ≤ C_r) (hCf : 0 ≤ C_f) (hK : 0 < K)
    {x : EuclideanSpace ℝ (Fin n)}
    {b₀ : A → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₀ : A → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (X : A → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    (hX : ∀ a, IsStrongItoSDESolution hB t x (b₀ a) (σ₀ a) (X a))
    (hb₀ : ∀ a r y, ‖b₀ a r y‖ ≤ K * (1 + ‖y‖))
    (hσ₀ : ∀ a r y, ‖σ₀ a r y‖ ≤ K * (1 + ‖y‖))
    (hr_meas : Measurable (Function.uncurry M.reward))
    (hr_lip : ∀ s y₁ y₂, |M.reward s y₁ - M.reward s y₂| ≤ C_r * ‖y₁ - y₂‖)
    (hf_lip : ∀ y₁ y₂, |M.terminalReward y₁ - M.terminalReward y₂| ≤ C_f * ‖y₁ - y₂‖)
    (hr_int : IntervalIntegrable (fun s ↦ M.reward s 0) volume t M.horizon)
    {p : ℝ} (hp : 1 ≤ p) :
    scalarActionGap (actionValueFn P fun s _x' a ω ↦ trajectoryReturn M (X a) s ω) t x ≤
      wpActionGap p (actionReturnDist P fun s _x' a ω ↦ trajectoryReturn M (X a) s ω) t x := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hf_cont : Continuous M.terminalReward := continuous_of_lipschitz_reward _ hCf hf_lip
  let Z : ℝ → EuclideanSpace ℝ (Fin n) → A → Ω → ℝ :=
    fun s _x' a ω ↦ trajectoryReturn M (X a) s ω
  have hmeas : ∀ a, AEMeasurable (Z t x a) P := fun a ↦
    (measurable_trajectoryReturn M htT (hX a) hr_meas hf_cont.measurable).aemeasurable
  have : ∀ a, IsProbabilityMeasure (actionReturnDist P Z t x a) := fun a ↦
    isProbabilityMeasure_actionReturnDist P (hmeas a)
  have hmom : ∀ a, TauCeti.HasFiniteMoment (ENNReal.ofReal p) (actionReturnDist P Z t x a) :=
    fun a ↦ by
      simpa only [actionReturnDist_def] using hasFiniteMoment_map_trajectoryReturn_of_lipschitz
        hB hc M hM htT hCr hCf hK (hX a) (hb₀ a) (hσ₀ a) hr_meas hr_lip hf_lip hr_int hp
  let Q_dist : ℝ → EuclideanSpace ℝ (Fin n) → A → ℝ :=
    fun t' x' a ↦ ∫ z, z ∂(actionReturnDist P Z t' x' a)
  have hgap_eq : scalarActionGap Q_dist t x = scalarActionGap (actionValueFn P Z) t x := by
    rw [scalarActionGap_def, scalarActionGap_def]
    split_ifs
    · congr 1
      ext q
      dsimp only [Q_dist]
      rw [integral_id_actionReturnDist P (hmeas q.1),
        integral_id_actionReturnDist P (hmeas q.2)]
    · rfl
  rw [← hgap_eq]
  exact scalarActionGap_le_wpActionGap hp (actionReturnDist P Z) t x hmom

/-- **Joint `n = 2` non-vacuity witness**: on the genuine `2`-dimensional uniformly elliptic
two-action MDP `dim2EllipticMDP` under `dim2HalfPolicy`, Proposition 3.4, Theorem 3.5, Theorem 3.7,
Theorem 4.6, Remark B.6, and the Section 4.2 `o(h)` Bellman remainder hold simultaneously (alongside
averaged regularity for the smooth state-dependent `dim2SoftmaxPolicy`). -/
theorem dim2_theorems_nonvacuous :
    (∃ C : ℝ, IsAveragedItoRegular dim2EllipticMDP.drift dim2EllipticMDP.diffusion
      dim2SoftmaxPolicy C) ∧
    (∀ h ∈ Set.Ioc (0 : ℝ) 1,
      scalarActionGap (actionValueFn (multiWienerMeasure (Fin 2))
          (fun s (_x' : EuclideanSpace ℝ (Fin 2)) a ω ↦
            trajectoryReturn dim2EllipticMDP (dim2ActionProcess 0 h 0 a) s ω)) 0 0 ≤
        wpActionGap 2 (actionReturnDist (multiWienerMeasure (Fin 2))
          (fun s (_x' : EuclideanSpace ℝ (Fin 2)) a ω ↦
            trajectoryReturn dim2EllipticMDP (dim2ActionProcess 0 h 0 a) s ω)) 0 0) ∧
    Tendsto (fun h ↦ wpActionGap 2 (fun t' (x' : EuclideanSpace ℝ (Fin 2)) a ↦
        actionReturnDist (multiWienerMeasure (Fin 2))
          (fun s (_x'' : EuclideanSpace ℝ (Fin 2)) a' ω ↦
            trajectoryReturn dim2EllipticMDP (dim2ActionProcess 0 h 0 a') s ω)
          t' x' a) 0 0) (𝓝[>] 0) (𝓝 0) ∧
    (∀ h ∈ Set.Ioc (0 : ℝ) 1,
      wpActionGap 2 (fun t' (x' : EuclideanSpace ℝ (Fin 2)) a ↦
          actionReturnDist (multiWienerMeasure (Fin 2))
            (fun s (_x'' : EuclideanSpace ℝ (Fin 2)) a' ω ↦
              trajectoryReturn dim2EllipticMDP (dim2ActionProcess 0 h 0 a') s ω)
            t' x' a) 0 0 ≤
        2 * returnDecayConst 2 2 3 1 ‖(0 : EuclideanSpace ℝ (Fin 2))‖ 2 0 2 1 (1 / 2) *
          h ^ (1 / 2 : ℝ)) ∧
    (∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ q : ℝ,
      wpActionGap 2 (fun t' (x' : EuclideanSpace ℝ (Fin 2)) a ↦ rescaledSuperiorityDist h q
          (actionReturnDist (multiWienerMeasure (Fin 2))
            (fun s (_x'' : EuclideanSpace ℝ (Fin 2)) a' ω ↦
              trajectoryReturn dim2EllipticMDP (dim2ActionProcess 0 h 0 a') s ω)
            t' x' a)
          (returnDist (multiWienerMeasure (Fin 2))
            (fun s (_x' : EuclideanSpace ℝ (Fin 2)) ω ↦
              trajectoryReturn dim2EllipticMDP (dim2PolicyProcess 0 0) s ω)
            t' x')) 0 0 ≤
        2 * returnDecayConst 2 2 3 1 ‖(0 : EuclideanSpace ℝ (Fin 2))‖ 2 0 2 1 (1 / 2) *
          h ^ (1 / 2 - q)) ∧
    (∀ (h_seq : ℕ → ℝ), (∀ k, h_seq k ∈ Set.Ioc (0 : ℝ) 1) → Tendsto h_seq atTop (𝓝 0) →
      ∃ (μ_lim : ProbabilityMeasure ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun k ↦ (rescaledSuperiorityDist (h_seq (φ k)) (1 / 2)
          (actionReturnDist (multiWienerMeasure (Fin 2))
            (fun t' (_x' : EuclideanSpace ℝ (Fin 2)) (_a' : Fin 2) ω ↦
              trajectoryReturn dim2EllipticMDP (dim2ActionProcess 0 (h_seq (φ k)) 0 1) t' ω)
            0 0 1)
          (returnDist (multiWienerMeasure (Fin 2))
            (fun t' (_x' : EuclideanSpace ℝ (Fin 2)) ω ↦
              trajectoryReturn dim2EllipticMDP (dim2PolicyProcess 0 0) t' ω)
            0 0)).toProbabilityMeasure) atTop (𝓝 μ_lim)) ∧
    Tendsto (fun h ↦ (∫ ω, |bellmanRemainder dim2EllipticMDP.reward (1 / 2)
        (dim2ActionProcess 0 h 0 1) 0 0 h ω| ^ 2 ∂(multiWienerMeasure (Fin 2))) / h)
      (𝓝[>] 0) (𝓝 0) := by
  let hB := isFilteredIndepPreBrownian_multiWienerCoord (Fin 2)
  have hc : ∀ j : Fin 2, ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)),
      Continuous (fun u ↦ multiWienerCoord j u ω) :=
    fun j ↦ .of_forall (continuous_multiWienerCoord j)
  have hM := isFiniteHorizonMDP_dim2EllipticMDP
  have hreg := isActionItoRegular_dim2EllipticMDP
  have hπ := isPolicy_dim2HalfPolicy
  have havg := isAveragedItoRegular_dim2EllipticMDP_dim2HalfPolicy
  have hr_cont : Continuous (Function.uncurry dim2EllipticMDP.reward) := by
    have heq : Function.uncurry dim2EllipticMDP.reward =
        fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.sin (q.2 0) + Real.cos (q.2 1) := by
      ext q; dsimp only [Function.uncurry]; rw [dim2EllipticMDP_reward]
    rw [heq]
    exact (Real.continuous_sin.comp ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)).add
      (Real.continuous_cos.comp ((PiLp.continuous_apply 2 _ 1).comp continuous_snd))
  have hr_meas : Measurable (Function.uncurry dim2EllipticMDP.reward) := hr_cont.measurable
  have hfc_cont : Continuous dim2EllipticMDP.terminalReward := by
    have heq : dim2EllipticMDP.terminalReward = fun y : EuclideanSpace ℝ (Fin 2) ↦
        Real.sin (y 0) := by
      ext y; rw [dim2EllipticMDP_terminalReward]
    rw [heq]
    exact Real.continuous_sin.comp (PiLp.continuous_apply 2 _ 0)
  have hr_bdd : ∀ s (y : EuclideanSpace ℝ (Fin 2)), |dim2EllipticMDP.reward s y| ≤ 2 := fun _ y ↦ by
    rw [dim2EllipticMDP_reward]
    have h1 := Real.abs_sin_le_one (y 0)
    have h2 := Real.abs_cos_le_one (y 1)
    linarith [abs_add_le (Real.sin (y 0)) (Real.cos (y 1))]
  have hf_bdd : ∀ y : EuclideanSpace ℝ (Fin 2), |dim2EllipticMDP.terminalReward y| ≤ 1 := fun y ↦ by
    rw [dim2EllipticMDP_terminalReward]
    exact Real.abs_sin_le_one _
  have htT : (0 : ℝ) ≤ dim2EllipticMDP.horizon := by rw [dim2EllipticMDP_horizon]; norm_num
  have hr_int : IntervalIntegrable (fun s ↦ dim2EllipticMDP.reward s 0) volume 0
      dim2EllipticMDP.horizon := by
    rw [dim2EllipticMDP_horizon]
    simp only [dim2EllipticMDP_reward]
    exact intervalIntegrable_const
  have hlip := lipschitz_rewards_dim2EllipticMDP
  have hX_pi :=
    isStrongItoSDESolution_dim2PolicyProcess (t := 0) le_rfl (0 : EuclideanSpace ℝ (Fin 2))
  have hX_mod : ∀ a (h : ℝ), h ∈ Set.Ioc 0 1 →
      IsStrongItoSDESolution hB 0 0
        (avgDrift dim2EllipticMDP.drift (persistentMod dim2HalfPolicy h a 0))
        (avgDiffusion dim2EllipticMDP.diffusion (persistentMod dim2HalfPolicy h a 0))
        (dim2ActionProcess 0 h 0 a) := fun a h hh ↦
    isStrongItoSDESolution_dim2ActionProcess le_rfl hh.1.le 0 a
  refine ⟨exists_isAveragedItoRegular_dim2EllipticMDP_dim2SoftmaxPolicy,
    fun h hh ↦ ?_, ?_, fun h hh ↦ ?_, fun h hh q ↦ ?_, fun h_seq hh_mem hh_lim ↦ ?_, ?_⟩
  · simpa only [actionValueFn_def, actionReturnDist_def] using
      scalarActionGap_le_wpActionGap_of_lipschitz hB hc dim2EllipticMDP hM (t := 0) htT
        (by norm_num) zero_le_one (by norm_num) (fun a ↦ dim2ActionProcess 0 h 0 a)
        (fun a ↦ hX_mod a h hh) (fun a _ _ ↦ hreg.norm_avgDrift_le (hπ.persistentMod h a 0) _ _)
        (fun a _ _ ↦ hreg.norm_avgDiffusion_le (hπ.persistentMod h a 0) _ _) hr_meas hlip.1 hlip.2
        hr_int (p := 2) (by norm_num)
  · exact tendsto_wpActionGap_zero hB hc dim2EllipticMDP hM hreg hπ havg (t := 0) htT
      (fun a h ↦ dim2ActionProcess 0 h 0 a) hX_mod hX_pi hr_meas (fun _ ↦ hr_cont.comp
        (continuous_const.prodMk continuous_id)) hfc_cont hr_bdd hf_bdd (by norm_num)
  · simpa only [dim2EllipticMDP_horizon, dim2EllipticMDP_discount] using
      wpActionGap_actionReturnDist_le_mul_sqrt hB hc dim2EllipticMDP hM hreg hπ havg (t := 0) htT
        hh (fun a ↦ dim2ActionProcess 0 h 0 a) (fun a ↦ hX_mod a h hh) hX_pi hr_meas
        (by norm_num) zero_le_one hlip.1 hlip.2 hr_int (p := 2) (by norm_num)
  · simpa only [dim2EllipticMDP_horizon, dim2EllipticMDP_discount] using
      wpActionGap_rescaledSuperiorityDist_actionReturnDist_le_mul_rpow hB hc dim2EllipticMDP hM
        hreg hπ havg (t := 0) htT hh q (fun a ↦ dim2ActionProcess 0 h 0 a)
        (fun a ↦ hX_mod a h hh) hX_pi hr_meas (by norm_num) zero_le_one hlip.1 hlip.2 hr_int
        (p := 2) (by norm_num)
  · obtain ⟨μ_lim, φ, hφ, _, ht⟩ := exists_subseq_tendsto_rescaledSuperiorityDist_half hB hc
      dim2EllipticMDP hM hreg hπ havg (t := 0) htT 1 (fun h ↦ dim2ActionProcess 0 h 0 1)
      (hX_mod 1) hX_pi hr_meas (by norm_num) zero_le_one hlip.1 hlip.2 hr_int h_seq hh_mem hh_lim
    exact ⟨μ_lim, φ, hφ, ht⟩
  · exact tendsto_integral_pow_bellmanRemainder_lipschitz_div_zero hB hc hreg hπ hr_cont
      (by norm_num) (by norm_num) hlip.1 1 (fun h ↦ dim2ActionProcess 0 h 0 1) (hX_mod 1)
      (p := 2) (by norm_num)

end LipschitzGapAndDim2

end Papers.arxiv_2410_11022

end
