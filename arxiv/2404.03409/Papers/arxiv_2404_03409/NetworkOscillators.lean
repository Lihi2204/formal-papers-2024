module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhen Qin, Ahmed El-Gazzar,
   Danielle S. Bassett, Fabio Pasqualetti, and Marcel van Gerven, "Analytical Characterization
   of Epileptic Dynamics in a Bistable System", arXiv:2404.03409 (v1),
   https://arxiv.org/abs/2404.03409v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2404_03409.NetworkCoupling

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coupled Bistable Networks: Region of Attraction Estimates (Section IV, Theorem 3(i))

This module formalizes Theorem 3(i) (`\label{RA_network}` part (i)), its unit-consistent repair,
coupling-strength monotonicity, and counterexamples to the literal statement from Section IV of
Yuzhen Qin, Ahmed El-Gazzar, Danielle S. Bassett, Fabio Pasqualetti, and Marcel van Gerven,
*"Analytical Characterization of Epileptic Dynamics in a Bistable System"* (`arXiv:2404.03409v1`):

1. **Candidate regions of attraction** (`networkRegionPaper`, `networkRegionRepaired`,
   `networkRegionOpen`): the paper's candidate ball $\mathcal{Z}$, the unit-consistent repaired
   closed ball $\mathcal{Z}_{\mathrm{rep}} = \{z : \|z\|^2 \le a - \sqrt{a^2 + (\sigma + |C|)/b}\}$,
   and the open ball $\mathcal{Z}_{\mathrm{open}}$.
2. **Repaired region-of-attraction convergence and $b \ge 1$ sufficiency**
   (`tendsto_zero_of_mem_networkRegionOpen`, `tendsto_zero_of_mem_networkRegionRepaired`,
   `tendsto_zero_of_mem_networkRegionPaper_of_one_le_b`): forward invariance and exponential
   convergence to $0$.
3. **Counterexamples to the literal Theorem 3(i)**
   (`exists_not_tendsto_zero_networkRegionPaper_of_b_lt_one`,
   `exists_not_tendsto_zero_networkRegionPaper_of_C_eq_zero`): explicit trajectories under all
   standing hypotheses ($\omega, a, b > 0$, $-a^2 b < \sigma < 0$, $-a^2/b < \sigma$, $n \ge 2$)
   for $0 < b < 1$ and for the uncoupled closed boundary $C = 0$.
4. **Monotonicity in $|C|$ and benchmark witness** (`networkRegionRepaired_radius_strictAnti`,
   `networkRegionRepaired_mono_abs_C`, `network_region_benchmark_witness`).

## Main declarations (in `Papers.arxiv_2404_03409`)

* `networkRegionPaper`, `networkRegionRepaired`, `networkRegionOpen`
* `zero_mem_networkRegionOpen`, `zero_mem_networkRegionRepaired`,
  `networkRegionPaper_eq_networkRegionRepaired_of_b_eq_one`,
  `networkRegionPaper_subset_networkRegionRepaired_of_one_le_b`
* `tendsto_zero_of_mem_networkRegionOpen`, `tendsto_zero_of_mem_networkRegionRepaired`,
  `tendsto_zero_of_mem_networkRegionPaper_of_one_le_b`
* `exists_not_tendsto_zero_networkRegionPaper_of_b_lt_one`,
  `exists_not_tendsto_zero_networkRegionPaper_of_C_eq_zero`
* `networkRegionRepaired_radius_strictAnti`, `networkRegionRepaired_mono_abs_C`,
  `network_region_benchmark_witness`

## Source correspondence (`main.tex`, `arXiv:2404.03409v1`)

* Section IV, Theorem 3(i) (`\label{RA_network}`, lines 348–387):
  `networkRegionPaper`, `networkRegionRepaired`, `networkRegionOpen`,
  `tendsto_zero_of_mem_networkRegionOpen`, `tendsto_zero_of_mem_networkRegionRepaired`,
  `tendsto_zero_of_mem_networkRegionPaper_of_one_le_b`,
  `exists_not_tendsto_zero_networkRegionPaper_of_b_lt_one`,
  `exists_not_tendsto_zero_networkRegionPaper_of_C_eq_zero`.
* Section IV, Coupling strength monotonicity (line 394) and Fig. 1 / Fig. 3 parameter scale
  ($a = b = 1$, lines 108, 290):
  `networkRegionRepaired_radius_strictAnti`, `networkRegionRepaired_mono_abs_C`,
  `network_region_benchmark_witness`.

## Formalization Notes

* **Theorem 3(i) unit/scaling discrepancy (`main.tex` lines 350–355 & 380–385)**: solving
  $\sigma + 2ab\nu - b\nu^2 + |C| = 0$ yields
  $\nu_{\mathrm{rep}} = a - \sqrt{a^2 + (\sigma + |C|)/b}$ under $|C| < |\sigma|$ rather than
  $a - \sqrt{a^2 + \sigma/b + |C|}$ under $|C| < |\sigma|/b$
  (and line 342 writes $-a^2/b < \sigma < 0$ whereas $\gamma_0$ requires $-a^2 b < \sigma < 0$).
  When $b = 1$ (as in Fig. 1 and Fig. 3) the radii coincide; when $b \ge 1$ and $C \ne 0$,
  `networkRegionPaper` is contained in the equilibrium basin; when $0 < b < 1$
  (`exists_not_tendsto_zero_networkRegionPaper_of_b_lt_one`) or on the closed boundary $C = 0$
  (`exists_not_tendsto_zero_networkRegionPaper_of_C_eq_zero`), trajectories in
  `networkRegionPaper` need not converge to $0$.
-/

@[expose] public section

namespace Papers.arxiv_2404_03409

open Filter Function Metric Real Set
open scoped NNReal Topology InnerProductSpace RealInnerProductSpace

/-! ## 1. Region of Attraction Estimates and Repaired Convergence Theorems -/

/-- Candidate region of attraction
$\mathcal{Z} = \{z \in \mathbb{R}^{2n} : \|z\|^2 \le a - \sqrt{a^2 + \sigma / b + |C|}\}$. -/
def networkRegionPaper (n : ℕ) (a b σ C : ℝ) : Set (NetworkState n) :=
  {z | ‖z‖ ^ 2 ≤ a - √(a ^ 2 + σ / b + |C|)}

/-- Unit-consistent repaired closed region of attraction
$\mathcal{Z}_{\mathrm{rep}} =
\{z \in \mathbb{R}^{2n} : \|z\|^2 \le a - \sqrt{a^2 + (\sigma + |C|) / b}\}$. -/
def networkRegionRepaired (n : ℕ) (a b σ C : ℝ) : Set (NetworkState n) :=
  {z | ‖z‖ ^ 2 ≤ a - √(a ^ 2 + (σ + |C|) / b)}

/-- Open repaired region of attraction
$\mathcal{Z}_{\mathrm{open}} =
\{z \in \mathbb{R}^{2n} : \|z\|^2 < a - \sqrt{a^2 + (\sigma + |C|) / b}\}$. -/
def networkRegionOpen (n : ℕ) (a b σ C : ℝ) : Set (NetworkState n) :=
  {z | ‖z‖ ^ 2 < a - √(a ^ 2 + (σ + |C|) / b)}

/-- Defining equality for `networkRegionPaper`. -/
theorem networkRegionPaper_def (n : ℕ) (a b σ C : ℝ) :
    networkRegionPaper n a b σ C = {z | ‖z‖ ^ 2 ≤ a - √(a ^ 2 + σ / b + |C|)} := rfl

/-- Defining equality for `networkRegionRepaired`. -/
theorem networkRegionRepaired_def (n : ℕ) (a b σ C : ℝ) :
    networkRegionRepaired n a b σ C = {z | ‖z‖ ^ 2 ≤ a - √(a ^ 2 + (σ + |C|) / b)} := rfl

/-- Defining equality for `networkRegionOpen`. -/
theorem networkRegionOpen_def (n : ℕ) (a b σ C : ℝ) :
    networkRegionOpen n a b σ C = {z | ‖z‖ ^ 2 < a - √(a ^ 2 + (σ + |C|) / b)} := rfl

@[simp, grind =]
theorem mem_networkRegionPaper_iff {n : ℕ} {a b σ C : ℝ} {z : NetworkState n} :
    z ∈ networkRegionPaper n a b σ C ↔ ‖z‖ ^ 2 ≤ a - √(a ^ 2 + σ / b + |C|) := Iff.rfl

@[simp, grind =]
theorem mem_networkRegionRepaired_iff {n : ℕ} {a b σ C : ℝ} {z : NetworkState n} :
    z ∈ networkRegionRepaired n a b σ C ↔ ‖z‖ ^ 2 ≤ a - √(a ^ 2 + (σ + |C|) / b) := Iff.rfl

@[simp, grind =]
theorem mem_networkRegionOpen_iff {n : ℕ} {a b σ C : ℝ} {z : NetworkState n} :
    z ∈ networkRegionOpen n a b σ C ↔ ‖z‖ ^ 2 < a - √(a ^ 2 + (σ + |C|) / b) := Iff.rfl

/-- `networkRegionOpen` is contained in `networkRegionRepaired`. -/
theorem networkRegionOpen_subset_networkRegionRepaired (n : ℕ) (a b σ C : ℝ) :
    networkRegionOpen n a b σ C ⊆ networkRegionRepaired n a b σ C := by
  intro z hz
  rw [mem_networkRegionOpen_iff] at hz
  rw [mem_networkRegionRepaired_iff]
  exact le_of_lt hz

/-- At `b = 1`, `networkRegionPaper` and `networkRegionRepaired` coincide. -/
theorem networkRegionPaper_eq_networkRegionRepaired_of_b_eq_one (n : ℕ) (a σ C : ℝ) :
    networkRegionPaper n a 1 σ C = networkRegionRepaired n a 1 σ C := by
  ext z
  simp [add_assoc]

/-- Whenever `1 ≤ b`, `networkRegionPaper` is contained in `networkRegionRepaired`. -/
theorem networkRegionPaper_subset_networkRegionRepaired_of_one_le_b {n : ℕ} {a b σ C : ℝ}
    (hb : 1 ≤ b) :
    networkRegionPaper n a b σ C ⊆ networkRegionRepaired n a b σ C := by
  intro z hz
  rw [mem_networkRegionPaper_iff] at hz
  rw [mem_networkRegionRepaired_iff]
  have hdiv : |C| / b ≤ |C| := div_le_self (abs_nonneg C) hb
  have hsqrt : √(a ^ 2 + (σ + |C|) / b) ≤ √(a ^ 2 + σ / b + |C|) :=
    Real.sqrt_le_sqrt (by rw [add_div]; linarith)
  linarith

/-- At the boundary squared radius $\nu_{\mathrm{rep}} = a - \sqrt{a^2 + (\sigma + |C|) / b}$
(`b > 0`, `-a ^ 2 * b ≤ σ + |C|`), `radialGain a b σ ν_rep + |C| = 0`. -/
theorem radialGain_networkRegionRepaired_bound {a b σ C : ℝ} (hb : 0 < b)
    (hσ : -a ^ 2 * b ≤ σ + |C|) :
    radialGain a b σ (a - √(a ^ 2 + (σ + |C|) / b)) + |C| = 0 := by
  rw [← radialGain_add_sigma, ← bistableGammaZero_def]
  exact radialGain_sub_bistableGammaZero hb hσ

/-- When `a > 0`, `b > 0`, `σ < 0`, and `|C| < |σ|`, the repaired region-of-attraction squared
radius $a - \sqrt{a^2 + (\sigma + |C|) / b}$ is strictly positive. -/
theorem networkRegionRepaired_radius_pos {a b σ C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hσ : σ < 0) (hC : |C| < |σ|) :
    0 < a - √(a ^ 2 + (σ + |C|) / b) := by
  rw [← bistableGammaZero_def]
  have hσ_abs : |σ| = -σ := abs_of_neg hσ
  exact sub_bistableGammaZero_pos ha hb (by linarith)

/-- When `0 < a`, `0 < b`, `σ < 0`, and `|C| < |σ|`, the equilibrium `0` lies in
`networkRegionOpen n a b σ C`. -/
theorem zero_mem_networkRegionOpen {n : ℕ} {a b σ C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hσ : σ < 0) (hC : |C| < |σ|) : (0 : NetworkState n) ∈ networkRegionOpen n a b σ C := by
  rw [mem_networkRegionOpen_iff, norm_zero, sq, mul_zero]
  exact networkRegionRepaired_radius_pos ha hb hσ hC

/-- When `0 < a`, `0 < b`, `σ < 0`, and `|C| < |σ|`, the equilibrium `0` lies in
`networkRegionRepaired n a b σ C`. -/
theorem zero_mem_networkRegionRepaired {n : ℕ} {a b σ C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hσ : σ < 0) (hC : |C| < |σ|) : (0 : NetworkState n) ∈ networkRegionRepaired n a b σ C :=
  networkRegionOpen_subset_networkRegionRepaired n a b σ C
    (zero_mem_networkRegionOpen ha hb hσ hC)

private lemma tendsto_zero_of_norm_sq_le_mul_exp {n : ℕ} {z : ℝ → NetworkState n} {M μ : ℝ}
    (hμ : 0 < μ) (hle : ∀ t ≥ 0, ‖z t‖ ^ 2 ≤ M * Real.exp (-μ * t)) :
    Tendsto z atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hmul : Tendsto (fun t : ℝ ↦ μ * t) atTop atTop :=
    Tendsto.const_mul_atTop hμ tendsto_id
  have hexp : Tendsto (fun t : ℝ ↦ M * Real.exp (-μ * t)) atTop (𝓝 0) := by
    simpa [neg_mul] using
      tendsto_const_nhds.mul
        ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul).congr
          (fun t ↦ by simp [Function.comp_apply]))
  have hsq : Tendsto (fun t : ℝ ↦ ‖z t‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (eventually_ge_atTop 0 |>.mono fun t _ ↦ sq_nonneg ‖z t‖)
      (eventually_ge_atTop 0 |>.mono hle) hexp
  simpa [Real.sqrt_zero] using
    ((Real.continuous_sqrt.tendsto 0).comp hsq).congr'
      (Eventually.of_forall fun t ↦ Real.sqrt_sq (norm_nonneg (z t)))

/-- Exponential norm-squared decay and asymptotic convergence to `0` for any global forward
network ODE solution satisfying a sub-barrier dissipation inequality
`2 * ⟪z s, F(z s)⟫ ≤ -μ * ‖z s‖ ^ 2` whenever `‖z s‖ ^ 2 ≤ B`. -/
theorem norm_sq_decay_of_isGlobalForwardODESol {n : ℕ} {ω a b σ C B μ : ℝ}
    {z₀ : NetworkState n} {z : ℝ → NetworkState n} (hμ : 0 < μ) (hB : 0 < B)
    (hz : ODE.IsGlobalForwardODESol (networkVectorField ω a b σ C) univ z₀ z)
    (hz0 : ‖z₀‖ ^ 2 ≤ B)
    (hdissip : ∀ s ∈ Ici 0, ‖z s‖ ^ 2 ≤ B →
      2 * ⟪z s, networkVectorField ω a b σ C (z s)⟫_ℝ ≤ -μ * ‖z s‖ ^ 2) :
    (∀ t ≥ 0, ‖z t‖ ^ 2 ≤ B) ∧
      (∀ t ≥ 0, ‖z t‖ ^ 2 ≤ ‖z₀‖ ^ 2 * Real.exp (-μ * t)) ∧
      Tendsto z atTop (𝓝 0) := by
  have hV_cont : ContinuousOn (fun s ↦ ‖z s‖ ^ 2) (Ici 0) :=
    (continuous_norm.pow 2).comp_continuousOn hz.continuousOn
  have hVd : ∀ s ∈ Ici 0,
      HasDerivWithinAt (fun u ↦ ‖z u‖ ^ 2)
        (2 * ⟪z s, networkVectorField ω a b σ C (z s)⟫_ℝ) (Ici s) s :=
    fun s hs ↦ hasDerivWithinAt_norm_sq_of_network_ode (hz.hasDerivWithinAt_Ici hs)
  have hdecay : ∀ t ≥ 0,
      ‖z t‖ ^ 2 ≤ B ∧ ‖z t‖ ^ 2 ≤ ‖z₀‖ ^ 2 * Real.exp (-μ * t) := fun t ht ↦ by
    simpa [hz.apply_zero] using ODE.le_of_hasDerivWithinAt_le_neg_below_barrier
      hμ hB hV_cont hVd (by simpa [hz.apply_zero] using hz0) hdissip ht
  exact ⟨fun t ht ↦ (hdecay t ht).1, fun t ht ↦ (hdecay t ht).2,
    tendsto_zero_of_norm_sq_le_mul_exp hμ (fun t ht ↦ (hdecay t ht).2)⟩

/-- Forward invariance and asymptotic convergence on the open ball `networkRegionOpen`: if
`0 < b`, `-a ^ 2 * b < σ`, and `z` is a global forward network ODE solution starting at
`z₀ ∈ networkRegionOpen n a b σ C` (which implicitly forces `0 < a`, `σ < 0`, and `|C| < |σ|`),
then `z t ∈ networkRegionOpen n a b σ C` for all `t ≥ 0` and `z t → 0` as `t → ∞`. -/
theorem tendsto_zero_of_mem_networkRegionOpen {n : ℕ} {ω a b σ C : ℝ}
    {z₀ : NetworkState n} {z : ℝ → NetworkState n} (hb : 0 < b) (hσ_low : -a ^ 2 * b < σ)
    (hz : ODE.IsGlobalForwardODESol (networkVectorField ω a b σ C) univ z₀ z)
    (hz0 : z₀ ∈ networkRegionOpen n a b σ C) :
    (∀ t ≥ 0, z t ∈ networkRegionOpen n a b σ C) ∧ Tendsto z atTop (𝓝 0) := by
  let ν : ℝ := a - √(a ^ 2 + (σ + |C|) / b)
  let B : ℝ := (‖z₀‖ ^ 2 + ν) / 2
  have hz0_lt : ‖z₀‖ ^ 2 < ν := mem_networkRegionOpen_iff.mp hz0
  have hB_pos : 0 < B := by dsimp [B]; linarith [sq_nonneg ‖z₀‖]
  have hz0_le_B : ‖z₀‖ ^ 2 ≤ B := by dsimp [B]; linarith
  have hB_lt_ν : B < ν := by dsimp [B]; linarith
  have hν_le_a : ν ≤ a := sub_le_self a (Real.sqrt_nonneg _)
  have hσC_low : -a ^ 2 * b ≤ σ + |C| := by linarith [abs_nonneg C]
  have hfν : radialGain a b σ ν + |C| = 0 :=
    radialGain_networkRegionRepaired_bound hb hσC_low
  have hfB_lt : radialGain a b σ B + |C| < 0 := by
    have hlt := strictMonoOn_radialGain_Iic hb σ (hB_lt_ν.le.trans hν_le_a) hν_le_a hB_lt_ν
    linarith
  let lam : ℝ := -(radialGain a b σ B + |C|)
  have hlam_pos : 0 < lam := neg_pos.mpr hfB_lt
  have hres := norm_sq_decay_of_isGlobalForwardODESol (by positivity : 0 < 2 * lam) hB_pos
    hz hz0_le_B (fun s _ hBs ↦ by
      have hterm : ∀ k : Fin n,
          ‖z s k‖ ^ 2 * (radialGain a b σ (‖z s k‖ ^ 2) + |C|) ≤ ‖z s k‖ ^ 2 * (-lam) := fun k ↦ by
        have hwk_le : ‖z s k‖ ^ 2 ≤ B := (norm_component_sq_le_norm_sq (z s) k).trans hBs
        have hfg : radialGain a b σ (‖z s k‖ ^ 2) ≤ radialGain a b σ B :=
          monotoneOn_radialGain_Iic hb.le σ (hwk_le.trans (hB_lt_ν.le.trans hν_le_a))
            (hB_lt_ν.le.trans hν_le_a) hwk_le
        exact mul_le_mul_of_nonneg_left (by dsimp [lam]; linarith) (sq_nonneg _)
      have hinner : ⟪z s, networkVectorField ω a b σ C (z s)⟫_ℝ ≤ -lam * ‖z s‖ ^ 2 := by
        calc ⟪z s, networkVectorField ω a b σ C (z s)⟫_ℝ
            ≤ ∑ k : Fin n, ‖z s k‖ ^ 2 * (radialGain a b σ (‖z s k‖ ^ 2) + |C|) :=
              inner_self_networkVectorField_le ω a b σ C (z s)
          _ ≤ ∑ k : Fin n, ‖z s k‖ ^ 2 * (-lam) := Finset.sum_le_sum fun k _ ↦ hterm k
          _ = -lam * ‖z s‖ ^ 2 := by rw [← Finset.sum_mul, ← networkState_norm_sq, mul_comm]
      linarith)
  exact ⟨fun t ht ↦ mem_networkRegionOpen_iff.mpr ((hres.1 t ht).trans_lt hB_lt_ν), hres.2.2⟩

/-- Forward invariance and exponential decay on the closed ball `networkRegionRepaired` for
`1 ≤ n` and `C ≠ 0`: if `0 < a`, `0 < b`, `-a ^ 2 * b < σ`, `σ < 0`, `|C| < |σ|`, and `z` is a
global forward network ODE solution starting at `z₀ ∈ networkRegionRepaired n a b σ C`, then for
all `t ≥ 0`:
1. `z t ∈ networkRegionRepaired n a b σ C`,
2. `‖z t‖ ^ 2 ≤ ‖z₀‖ ^ 2 * Real.exp (-(2 * (|C| / (n : ℝ))) * t)`, and
3. `z t → 0` as `t → ∞`. -/
theorem tendsto_zero_of_mem_networkRegionRepaired {n : ℕ} (hn : 1 ≤ n) {ω a b σ C : ℝ}
    {z₀ : NetworkState n} {z : ℝ → NetworkState n} (ha : 0 < a) (hb : 0 < b)
    (hσ_low : -a ^ 2 * b < σ) (hσ_high : σ < 0) (hC : |C| < |σ|) (hC_ne : C ≠ 0)
    (hz : ODE.IsGlobalForwardODESol (networkVectorField ω a b σ C) univ z₀ z)
    (hz0 : z₀ ∈ networkRegionRepaired n a b σ C) :
    (∀ t ≥ 0, z t ∈ networkRegionRepaired n a b σ C) ∧
      (∀ t ≥ 0, ‖z t‖ ^ 2 ≤ ‖z₀‖ ^ 2 * Real.exp (-(2 * (|C| / (n : ℝ))) * t)) ∧
      Tendsto z atTop (𝓝 0) := by
  let ν : ℝ := a - √(a ^ 2 + (σ + |C|) / b)
  have hν_pos : 0 < ν := networkRegionRepaired_radius_pos ha hb hσ_high hC
  have hν_le_a : ν ≤ a := sub_le_self a (Real.sqrt_nonneg _)
  have hσC_low : -a ^ 2 * b ≤ σ + |C| := by linarith [abs_nonneg C]
  have hfν : radialGain a b σ ν + |C| = 0 :=
    radialGain_networkRegionRepaired_bound hb hσC_low
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hC_pos : 0 < |C| := abs_pos.mpr hC_ne
  let μ : ℝ := 2 * (|C| / (n : ℝ))
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have hz0' : ‖z₀‖ ^ 2 ≤ ν := mem_networkRegionRepaired_iff.mp hz0
  have hres := norm_sq_decay_of_isGlobalForwardODESol hμ_pos hν_pos hz hz0' fun s _ hνs ↦ by
    have hterm : ∀ k : Fin n,
        ‖z s k‖ ^ 2 * (radialGain a b σ (‖z s k‖ ^ 2) + |C|) ≤ 0 := fun k ↦ by
      have hwk_le : ‖z s k‖ ^ 2 ≤ ν := (norm_component_sq_le_norm_sq (z s) k).trans hνs
      have hfg : radialGain a b σ (‖z s k‖ ^ 2) ≤ radialGain a b σ ν :=
        monotoneOn_radialGain_Iic hb.le σ (hwk_le.trans hν_le_a) hν_le_a hwk_le
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    have hsum_nonpos :
        (∑ k : Fin n, ‖z s k‖ ^ 2 * (radialGain a b σ (‖z s k‖ ^ 2) + |C|)) ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ hterm k
    have hinner := inner_self_networkVectorField_le_sub_div hn ω a b σ C (z s)
    linarith
  exact ⟨fun t ht ↦ mem_networkRegionRepaired_iff.mpr (hres.1 t ht), hres.2⟩

/-- Forward invariance and asymptotic convergence on `networkRegionPaper` when `1 ≤ b` and
`C ≠ 0`: if `1 ≤ n`, `0 < a`, `1 ≤ b`, `-a ^ 2 * b < σ < 0`, `|C| < |σ| / b`, and `C ≠ 0`, every
global forward network ODE solution starting at `z₀ ∈ networkRegionPaper n a b σ C` stays in
`networkRegionPaper` for all `t ≥ 0` and converges to `0` as `t → ∞`. -/
theorem tendsto_zero_of_mem_networkRegionPaper_of_one_le_b {n : ℕ} (hn : 1 ≤ n) {ω a b σ C : ℝ}
    {z₀ : NetworkState n} {z : ℝ → NetworkState n} (ha : 0 < a) (hb : 1 ≤ b)
    (hσ_low : -a ^ 2 * b < σ) (hσ_high : σ < 0) (hC : |C| < |σ| / b) (hC_ne : C ≠ 0)
    (hz : ODE.IsGlobalForwardODESol (networkVectorField ω a b σ C) univ z₀ z)
    (hz0 : z₀ ∈ networkRegionPaper n a b σ C) :
    (∀ t ≥ 0, z t ∈ networkRegionPaper n a b σ C) ∧ Tendsto z atTop (𝓝 0) := by
  have hb_pos : 0 < b := zero_lt_one.trans_le hb
  let νp : ℝ := a - √(a ^ 2 + σ / b + |C|)
  let νr : ℝ := a - √(a ^ 2 + (σ + |C|) / b)
  have hνp_le_νr : νp ≤ νr := by
    have hCd : |C| / b ≤ |C| := div_le_self (abs_nonneg C) hb
    have hsqrt : √(a ^ 2 + (σ + |C|) / b) ≤ √(a ^ 2 + σ / b + |C|) :=
      Real.sqrt_le_sqrt (by rw [add_div]; linarith)
    dsimp [νp, νr]
    linarith
  have hνr_le_a : νr ≤ a := sub_le_self a (Real.sqrt_nonneg _)
  have hσ_abs : |σ| = -σ := abs_of_neg hσ_high
  have hσb_add_C_neg : σ / b + |C| < 0 := by rw [hσ_abs, neg_div] at hC; linarith
  have hνp_pos : 0 < νp := by
    dsimp [νp]
    rcases le_or_gt 0 (a ^ 2 + σ / b + |C|) with hnn | hneg
    · have hlt : √(a ^ 2 + σ / b + |C|) < a := by
        calc √(a ^ 2 + σ / b + |C|) < √(a ^ 2) := Real.sqrt_lt_sqrt hnn (by linarith)
          _ = a := Real.sqrt_sq ha.le
      linarith
    · rw [Real.sqrt_eq_zero_of_nonpos hneg.le]
      linarith
  have hσC_low : -a ^ 2 * b ≤ σ + |C| := by linarith [abs_nonneg C]
  have hfνr : radialGain a b σ νr + |C| = 0 :=
    radialGain_networkRegionRepaired_bound hb_pos hσC_low
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hC_pos : 0 < |C| := abs_pos.mpr hC_ne
  let μ : ℝ := 2 * (|C| / (n : ℝ))
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have hz0' : ‖z₀‖ ^ 2 ≤ νp := mem_networkRegionPaper_iff.mp hz0
  have hres := norm_sq_decay_of_isGlobalForwardODESol hμ_pos hνp_pos hz hz0' fun s _ hνs ↦ by
    have hterm : ∀ k : Fin n,
        ‖z s k‖ ^ 2 * (radialGain a b σ (‖z s k‖ ^ 2) + |C|) ≤ 0 := fun k ↦ by
      have hwk_le : ‖z s k‖ ^ 2 ≤ νr :=
        ((norm_component_sq_le_norm_sq (z s) k).trans hνs).trans hνp_le_νr
      have hfg : radialGain a b σ (‖z s k‖ ^ 2) ≤ radialGain a b σ νr :=
        monotoneOn_radialGain_Iic hb_pos.le σ (hwk_le.trans hνr_le_a) hνr_le_a hwk_le
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    have hsum_nonpos :
        (∑ k : Fin n, ‖z s k‖ ^ 2 * (radialGain a b σ (‖z s k‖ ^ 2) + |C|)) ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ hterm k
    have hinner := inner_self_networkVectorField_le_sub_div hn ω a b σ C (z s)
    dsimp [μ]
    linarith
  exact ⟨fun t ht ↦ mem_networkRegionPaper_iff.mpr (hres.1 t ht), hres.2.2⟩

/-! ## 2. Counterexamples to the Unrepaired Region Estimate -/

/-- Counterexample for `0 < b < 1`: at `(n, ω, a, b, σ, C) = (4, 1, 2, 1 / 4, -1 / 2, 1)`, all
standing hypotheses hold (`2 ≤ n`, `0 < ω`, `0 < a`, `0 < b < 1`, `-a ^ 2 * b < σ < 0`,
`-a ^ 2 / b < σ`, and `|C| < |σ| / b`), yet there exists a global forward network ODE solution
`z` starting at `z₀ ∈ networkRegionPaper 4 2 (1 / 4) (-1 / 2) 1` such that
`‖z t‖ ^ 2 ≥ 2 - √3 > 0` for all `t ≥ 0`, so `z` does not converge to `0`. -/
theorem exists_not_tendsto_zero_networkRegionPaper_of_b_lt_one :
    let n : ℕ := 4; let ω : ℝ := 1; let a : ℝ := 2; let b : ℝ := 1 / 4
    let σ : ℝ := -1 / 2; let C : ℝ := 1
    2 ≤ n ∧ 0 < ω ∧ 0 < a ∧ 0 < b ∧ b < 1 ∧
      -a ^ 2 * b < σ ∧ -a ^ 2 / b < σ ∧ σ < 0 ∧ |C| < |σ| / b ∧
      ∃ z₀ : NetworkState n, ∃ z : ℝ → NetworkState n,
        ODE.IsGlobalForwardODESol (networkVectorField ω a b σ C) univ z₀ z ∧
        z₀ ∈ networkRegionPaper n a b σ C ∧
        (∀ t ≥ 0, 2 - √3 ≤ ‖z t‖ ^ 2) ∧
        ¬ Tendsto z atTop (𝓝 0) := by
  dsimp only
  have hsqrt3_lt_2 : √3 < 2 := by
    calc √3 < √(2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hν_pos : 0 < 2 - √3 := sub_pos.mpr hsqrt3_lt_2
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  let r₀ : ℝ := √((2 - √3) / 4)
  let w₀ : EuclideanSpace ℝ (Fin 2) := planarCol r₀ 0
  let σ_sync : ℝ := (-1 / 2 : ℝ) + (((4 : ℝ) - 1) / (4 : ℝ)) * 1
  have hσ_sync_eq : σ_sync = 1 / 4 := by dsimp [σ_sync]; norm_num
  let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ bistableFlow 1 2 (1 / 4) σ_sync t w₀
  let z : ℝ → NetworkState 4 := fun t ↦ syncState 4 (w t)
  have hz_traj :
      ODE.IsGlobalForwardODESol (networkVectorField 1 2 (1 / 4) (-1 / 2) 1) univ (syncState 4 w₀)
        z :=
    isGlobalForwardODESol_syncState_bistableFlow (by decide) 1 (-1 / 2) 1
      (by norm_num) (by norm_num) w₀
  have hw0_sq : ‖w 0‖ ^ 2 = (2 - √3) / 4 := by
    dsimp [w, w₀, r₀]
    rw [bistableFlow_zero, norm_planarCol_sq, zero_pow two_ne_zero, add_zero,
      Real.sq_sqrt (by positivity)]
  have hz0_sq : ‖syncState 4 w₀‖ ^ 2 = 2 - √3 := by
    rw [norm_syncState_sq]
    have hw0' : ‖w₀‖ ^ 2 = (2 - √3) / 4 := by simpa [w] using hw0_sq
    rw [hw0']
    push_cast
    ring
  have hz0_mem : syncState 4 w₀ ∈ networkRegionPaper 4 2 (1 / 4) (-1 / 2) 1 := by
    rw [mem_networkRegionPaper_iff, hz0_sq]
    have hrad : (2 : ℝ) ^ 2 + (-1 / 2 : ℝ) / (1 / 4 : ℝ) + |(1 : ℝ)| = 3 := by norm_num
    rw [hrad]
  have hw_ge : ∀ t ≥ 0, (2 - √3) / 4 ≤ ‖w t‖ ^ 2 := fun t ht ↦ by
    have hV_cont : ContinuousOn (fun s ↦ ‖w s‖ ^ 2) (Icc 0 t) :=
      ((continuous_norm.pow 2).comp_continuousOn
        (continuousOn_bistableFlow 1 σ_sync (by norm_num) (by norm_num) w₀)).mono
        Icc_subset_Ici_self
    have hVd : ∀ s ∈ Ico 0 t,
        HasDerivWithinAt (fun u ↦ ‖w u‖ ^ 2)
          (2 * ‖w s‖ ^ 2 * radialGain 2 (1 / 4) σ_sync (‖w s‖ ^ 2)) (Ici s) s :=
      fun s hs ↦ hasDerivWithinAt_norm_sq_of_bistable_ode
        (hasDerivWithinAt_Ici_bistableFlow 1 σ_sync (by norm_num) (by norm_num) w₀ hs.1)
    refine ge_of_hasDerivWithinAt_nonneg_below_barrier hV_cont hVd hw0_sq.ge
      (fun s _ _ ↦ ?_) ⟨ht, le_rfl⟩
    have hfg : 0 ≤ radialGain 2 (1 / 4) σ_sync (‖w s‖ ^ 2) := by
      rw [radialGain_def, hσ_sync_eq]
      nlinarith [sq_nonneg ‖w s‖, Real.sqrt_nonneg 3]
    positivity
  have hz_ge : ∀ t ≥ 0, 2 - √3 ≤ ‖z t‖ ^ 2 := fun t ht ↦ by
    dsimp [z]
    rw [norm_syncState_sq]
    push_cast
    linarith [hw_ge t ht]
  have hnot_tendsto : ¬ Tendsto z atTop (𝓝 0) := by
    intro h
    have hnorm : Tendsto (fun t ↦ ‖z t‖ ^ 2) atTop (𝓝 0) := by simpa using h.norm.pow 2
    have hle : (2 - √3) ≤ 0 :=
      ge_of_tendsto hnorm (eventually_ge_atTop 0 |>.mono fun t ht ↦ hz_ge t ht)
    linarith
  exact ⟨syncState 4 w₀, z, hz_traj, hz0_mem, hz_ge, hnot_tendsto⟩

/-- Boundary counterexample when `C = 0`: for `n = 2`, `ω = 1`, `a = 1`, `b = 1`, `σ = -1 / 2`,
`C = 0`, all standing hypotheses hold (`2 ≤ n`, `0 < ω`, `0 < a`, `0 < b`, `-a ^ 2 * b < σ < 0`,
`-a ^ 2 / b < σ`, and `|C| < |σ| / b`), yet placing node `0` on the inner limit cycle
$\mathcal{C}_2$ and node `1` at `0` yields a global forward network ODE solution starting on the
closed boundary of `networkRegionPaper 2 1 1 (-1 / 2) 0` (and
`networkRegionRepaired 2 1 1 (-1 / 2) 0`) with constant positive squared norm `1 - √(1 / 2)` for
all `t ≥ 0`, which does not converge to `0`. -/
theorem exists_not_tendsto_zero_networkRegionPaper_of_C_eq_zero :
    let n : ℕ := 2; let ω : ℝ := 1; let a : ℝ := 1; let b : ℝ := 1
    let σ : ℝ := -1 / 2; let C : ℝ := 0
    2 ≤ n ∧ 0 < ω ∧ 0 < a ∧ 0 < b ∧
      -a ^ 2 * b < σ ∧ -a ^ 2 / b < σ ∧ σ < 0 ∧ |C| < |σ| / b ∧
      ∃ z₀ : NetworkState n, ∃ z : ℝ → NetworkState n,
        ODE.IsGlobalForwardODESol (networkVectorField ω a b σ C) univ z₀ z ∧
        z₀ ∈ networkRegionPaper n a b σ C ∧
        z₀ ∈ networkRegionRepaired n a b σ C ∧
        (∀ t ≥ 0, ‖z t‖ ^ 2 = 1 - √(1 / 2)) ∧
        ¬ Tendsto z atTop (𝓝 0) := by
  dsimp only
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  let inj0Fun : EuclideanSpace ℝ (Fin 2) → NetworkState 2 :=
    fun v ↦ (WithLp.equiv 2 _).symm fun k : Fin 2 ↦ if k = 0 then v else 0
  have hinj0_norm_sq : ∀ v : EuclideanSpace ℝ (Fin 2), ‖inj0Fun v‖ ^ 2 = ‖v‖ ^ 2 := fun v ↦ by
    rw [networkState_norm_sq, Fin.sum_univ_two]
    have h0 : inj0Fun v 0 = v := rfl
    have h1 : inj0Fun v 1 = 0 := by simp [inj0Fun]
    rw [h0, h1, norm_zero, zero_pow two_ne_zero, add_zero]
  have hinj0_norm : ∀ v : EuclideanSpace ℝ (Fin 2), ‖inj0Fun v‖ = ‖v‖ := fun v ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (inj0Fun v)), hinj0_norm_sq v, Real.sqrt_sq (norm_nonneg v)]
  let inj0CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] NetworkState 2 :=
    LinearMap.mkContinuous
      { toFun := inj0Fun
        map_add' := fun v₁ v₂ ↦ by
          ext k i
          fin_cases k <;> simp [inj0Fun]
        map_smul' := fun c v ↦ by
          ext k i
          fin_cases k <;> simp [inj0Fun] }
      1 (fun v ↦ by change ‖inj0Fun v‖ ≤ 1 * ‖v‖; rw [one_mul, hinj0_norm v])
  let r : ℝ := √(1 - bistableGammaZero 1 1 (-1 / 2))
  let w : ℝ → EuclideanSpace ℝ (Fin 2) := limitCycleOrbit 1 r 0
  let z : ℝ → NetworkState 2 := fun t ↦ inj0CLM (w t)
  have hγ : bistableGammaZero 1 1 (-1 / 2) = √(1 / 2) := by
    rw [bistableGammaZero_def]
    congr 1
    norm_num
  have hr_sq : r ^ 2 = 1 - √(1 / 2) := by
    dsimp [r]
    rw [Real.sq_sqrt (sub_bistableGammaZero_nonneg (by norm_num) (by norm_num) (by norm_num)), hγ]
  have hz_traj :
      ODE.IsGlobalForwardODESol (networkVectorField 1 1 1 (-1 / 2) 0) univ (z 0) z := by
    refine ⟨rfl, fun _ _ ↦ trivial, fun t _ ↦ ?_⟩
    have hw_deriv := hasDerivAt_limitCycleOrbit_inner (a := 1) (b := 1) (σ := -1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 0 t
    have hvf : inj0CLM (bistableVectorField 1 1 1 (-1 / 2) (w t)) =
        networkVectorField 1 1 1 (-1 / 2) 0 (z t) := by
      refine PiLp.ext fun k ↦ ?_
      rw [networkVectorField_apply, zero_div, zero_smul, add_zero]
      fin_cases k
      · rfl
      · simp [inj0Fun, z, inj0CLM]
    rw [← hvf]
    exact (inj0CLM.hasFDerivAt.comp_hasDerivAt t hw_deriv).hasDerivWithinAt
  have hz_norm : ∀ t : ℝ, ‖z t‖ ^ 2 = 1 - √(1 / 2) := fun t ↦ by
    change ‖inj0Fun (w t)‖ ^ 2 = 1 - √(1 / 2)
    rw [hinj0_norm_sq, norm_limitCycleOrbit_sq, hr_sq]
  have hz0_rep : z 0 ∈ networkRegionRepaired 2 1 1 (-1 / 2) 0 := by
    rw [mem_networkRegionRepaired_iff, hz_norm 0]
    have hrad : (1 : ℝ) ^ 2 + ((-1 / 2 : ℝ) + |(0 : ℝ)|) / 1 = 1 / 2 := by norm_num
    rw [hrad]
  have hz0_pap : z 0 ∈ networkRegionPaper 2 1 1 (-1 / 2) 0 := by
    rw [networkRegionPaper_eq_networkRegionRepaired_of_b_eq_one]
    exact hz0_rep
  have hpos : 0 < 1 - √(1 / 2) := by
    rw [← hγ]
    exact sub_bistableGammaZero_pos (by norm_num) (by norm_num) (by norm_num)
  have hnot_tendsto : ¬ Tendsto z atTop (𝓝 0) := fun h ↦ by
    have hnorm : Tendsto (fun t ↦ ‖z t‖ ^ 2) atTop (𝓝 0) := by simpa using h.norm.pow 2
    have hle : 1 - √(1 / 2) ≤ 0 :=
      ge_of_tendsto hnorm (eventually_ge_atTop 0 |>.mono fun t _ ↦ (hz_norm t).ge)
    linarith
  exact ⟨z 0, z, hz_traj, hz0_pap, hz0_rep, fun t _ ↦ hz_norm t, hnot_tendsto⟩

/-! ## 3. Coupling Strength Monotonicity and Concrete Benchmark Witness -/

/-- Stronger coupling `|C|` strictly shrinks the region-of-attraction squared radius
$a - \sqrt{a^2 + (\sigma + |C|) / b}$: if `|C₁| < |C₂|`, `0 < b`, and `-a ^ 2 * b ≤ σ + |C₁|`,
then $a - \sqrt{a^2 + (\sigma + |C_2|) / b} < a - \sqrt{a^2 + (\sigma + |C_1|) / b}$. -/
theorem networkRegionRepaired_radius_strictAnti {a b σ C₁ C₂ : ℝ} (hb : 0 < b)
    (hσ : -a ^ 2 * b ≤ σ + |C₁|) (hC : |C₁| < |C₂|) :
    a - √(a ^ 2 + (σ + |C₂|) / b) < a - √(a ^ 2 + (σ + |C₁|) / b) := by
  have hrad_nn : 0 ≤ a ^ 2 + (σ + |C₁|) / b := by
    have hdiv : -a ^ 2 ≤ (σ + |C₁|) / b := (le_div_iff₀ hb).mpr (by linarith)
    linarith
  have hdiv : (σ + |C₁|) / b < (σ + |C₂|) / b :=
    (div_lt_div_iff_of_pos_right hb).mpr (by linarith)
  have hsqrt : √(a ^ 2 + (σ + |C₁|) / b) < √(a ^ 2 + (σ + |C₂|) / b) :=
    Real.sqrt_lt_sqrt hrad_nn (by linarith)
  linarith

/-- Whenever `|C₁| ≤ |C₂|` and `0 < b`, `networkRegionRepaired n a b σ C₂` is contained in
`networkRegionRepaired n a b σ C₁`. -/
theorem networkRegionRepaired_mono_abs_C {n : ℕ} {a b σ C₁ C₂ : ℝ} (hb : 0 < b)
    (hC : |C₁| ≤ |C₂|) :
    networkRegionRepaired n a b σ C₂ ⊆ networkRegionRepaired n a b σ C₁ := by
  intro z hz
  rw [mem_networkRegionRepaired_iff] at hz ⊢
  have hdiv : (σ + |C₁|) / b ≤ (σ + |C₂|) / b :=
    div_le_div_of_nonneg_right (by linarith) hb.le
  have hsqrt : √(a ^ 2 + (σ + |C₁|) / b) ≤ √(a ^ 2 + (σ + |C₂|) / b) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

/-- Concrete monotonicity and non-vacuity witness at `n = 2`, `a = 1`, `b = 1`, `σ = -4 / 5`,
`C₁ = 1 / 5`, `C₂ = -3 / 5`, verifying joint satisfiability of the region-of-attraction hypotheses
with positive radii and strict inclusion
`networkRegionRepaired 2 1 1 (-4 / 5) (-3 / 5) ⊆ networkRegionRepaired 2 1 1 (-4 / 5) (1 / 5)`. -/
theorem network_region_benchmark_witness :
    let n : ℕ := 2; let a : ℝ := 1; let b : ℝ := 1
    let σ : ℝ := -4 / 5; let C₁ : ℝ := 1 / 5; let C₂ : ℝ := -3 / 5
    1 ≤ n ∧ 0 < a ∧ 0 < b ∧ -a ^ 2 * b < σ ∧ σ < 0 ∧ |C₁| < |C₂| ∧ |C₂| < |σ| ∧
      0 < a - √(a ^ 2 + (σ + |C₂|) / b) ∧
      a - √(a ^ 2 + (σ + |C₂|) / b) < a - √(a ^ 2 + (σ + |C₁|) / b) ∧
      networkRegionRepaired n a b σ C₂ ⊆ networkRegionRepaired n a b σ C₁ := by
  dsimp only
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num,
    networkRegionRepaired_radius_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    networkRegionRepaired_radius_strictAnti (by norm_num) (by norm_num) (by norm_num),
    networkRegionRepaired_mono_abs_C (by norm_num) (by norm_num)⟩

end Papers.arxiv_2404_03409
