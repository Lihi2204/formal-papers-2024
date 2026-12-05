module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanzeela Kanwal, Azhar Hussain, İbrahim
   Avcı, Sina Etemad, Shahram Rezapour, Delfim F. M. Torres, "Dynamics of a Model of Polluted
   Lakes via Fractal-Fractional Operators with Two Different Numerical Algorithms",
   arXiv:2406.12856, https://arxiv.org/abs/2406.12856, DOI:
   https://doi.org/10.1016/j.chaos.2024.114653. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12856.Stability

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Global Ulam–Hyers–Rassias Stability via Fractional Gronwall Inequalities

Establishes global Ulam–Hyers, generalized Ulam–Hyers, Ulam–Hyers–Rassias, and generalized
Ulam–Hyers–Rassias stability (`\label{thm47}` and `\label{thm48}`) on arbitrary finite time
horizons $S \ge 0$ in Section 5 (`\label{sec:5}`) of Kanwal, Hussain, Avcı, Etemad, Rezapour, and
Torres (*Dynamics of a Model of Polluted Lakes via Fractal-Fractional Operators with Two Different
Numerical Algorithms*, `arXiv:2406.12856`), without smallness assumptions on $S$:
- **Regime A** ($\theta = 1$, $\sigma > 0$, all $S \ge 0$ and continuous $c$);
- **Regime B** ($\sigma = 1$, $\theta \in (0, 1]$, all $S \ge 0$ and continuous $c$ under the
  horizon-free boundary condition
  $\frac{1 - \theta}{\mathcal{AB}(\theta)} \cdot 2\max(\alpha_1, \alpha_2, \alpha_3) < 1$,
  which holds unconditionally for every $\theta \in (0, 1]$ on `biazarLakeNetwork`).

## Main declarations

- **Global monotone-forcing fractional Gronwall estimates**:
  - `Papers.arxiv_2406_12856.dist_apply_le_gronwall_monotone_one_left`,
    `Papers.arxiv_2406_12856.dist_apply_le_gronwall_monotone_one_right`.
- **Regime A ($\theta = 1$, $\sigma > 0$, arbitrary $S \ge 0$)**:
  - `isCoupledUHStable_one_left`, `isCoupledGUHStable_one_left`,
    `isCoupledUHRStable_one_left`, `isCoupledGUHRStable_one_left`,
    `Papers.arxiv_2406_12856.uh_stable_one_left_of_hasFractalDerivAt`,
    `Papers.arxiv_2406_12856.uhr_stable_one_left_of_hasFractalDerivAt`.
- **Regime B ($\sigma = 1$, $\theta \in (0, 1]$, arbitrary $S \ge 0$) and `biazarLakeNetwork`**:
  - `isCoupledUHStable_one_right`, `isCoupledGUHStable_one_right`,
    `isCoupledUHRStable_one_right`, `isCoupledGUHRStable_one_right`,
    `Papers.arxiv_2406_12856.isCoupledUHStable_biazar_one_right`,
    `Papers.arxiv_2406_12856.isCoupledGUHStable_biazar_one_right`,
    `Papers.arxiv_2406_12856.isCoupledUHRStable_biazar_one_right`,
    `Papers.arxiv_2406_12856.isCoupledGUHRStable_biazar_one_right`.

## Source correspondence

* `Kanwal_Hussain_Avci_Etemad_Rezapour_Torres-rv.tex`,
  Section 5 (`\label{sec:5}`, Theorems `\label{thm47}` and `\label{thm48}`, lines 1223–1467):
  global coupled extensions of `\label{thm47}` and `\label{thm48}` via
  `MeasureTheory.fractional_gronwall_Icc_of_intervalIntegrable` for arbitrary $S \ge 0$ in
  Regime A ($\theta = 1$, $\sigma > 0$) and Regime B ($\sigma = 1$, $\theta \in (0, 1]$).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2406_12856

/-! ### Global Monotone-Forcing Gronwall Lemmas -/

section MonotoneGronwall

private lemma integral_rpow_mul_change_of_vars {S σ : ℝ} (hS : 0 ≤ S) (hσ0 : 0 < σ)
    (φ : Set.Icc (0 : ℝ) S → ℝ) {s : ℝ} (hs : s ∈ Set.Icc 0 S) :
    σ * ∫ w in (0 : ℝ)..s, w ^ (σ - 1) * φ (Set.projIcc 0 S hS w) =
      ∫ τ in (0 : ℝ)..(s ^ σ), φ (Set.projIcc 0 S hS (τ ^ σ⁻¹)) := by
  let u : ℝ → ℝ := fun τ ↦ φ (Set.projIcc 0 S hS (τ ^ σ⁻¹))
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := s) (f := fun w ↦ w ^ σ) (f' := fun w ↦ σ * w ^ (σ - 1)) (g := u)
    (by rw [Set.uIcc_of_le hs.1]; exact continuousOn_id.rpow_const fun _ _ ↦ Or.inr hσ0.le)
    (fun w hw ↦ by
      rw [min_eq_left hs.1, max_eq_right hs.1] at hw
      exact Real.hasDerivAt_rpow_const (Or.inl hw.1.ne'))
    (fun w hw ↦ by
      rw [min_eq_left hs.1, max_eq_right hs.1] at hw
      exact mul_nonneg hσ0.le (Real.rpow_nonneg hw.1.le _))
  rw [Real.zero_rpow hσ0.ne'] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun w hw ↦ ?_
  rw [Set.uIcc_of_le hs.1] at hw
  simp only [Function.comp_apply, u, Real.rpow_rpow_inv hw.1 hσ0.ne']
  ring

/-- Global Gronwall comparison in Regime A ($\theta = 1$, $\sigma > 0$) with monotone forcing
`a : ℝ → ℝ`: for every $s \in [0, S]$, $\|K_1(s) - K_2(s)\|_1 \le a(s) \exp(L S^\sigma)$. -/
theorem dist_apply_le_gronwall_monotone_one_left {S σ L : ℝ} (hS : 0 ≤ S) (hσ0 : 0 < σ)
    (hL : 0 ≤ L) {a : ℝ → ℝ} (ha_cont : ContinuousOn a (Set.Icc 0 S))
    (ha_mono : MonotoneOn a (Set.Icc 0 S)) (ha0 : 0 ≤ a 0) (K₁ K₂ : LakePath S)
    (hstep : ∀ s : Set.Icc (0 : ℝ) S,
      ‖K₁ s - K₂ s‖ ≤ a s.1 + L * (σ * ∫ w in (0 : ℝ)..s.1, w ^ (σ - 1) *
        ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖))
    (s : Set.Icc (0 : ℝ) S) :
    ‖K₁ s - K₂ s‖ ≤ a s.1 * Real.exp (L * S ^ σ) := by
  let B : ℝ := S ^ σ
  have hB : 0 ≤ B := Real.rpow_nonneg hS σ
  have hσ_inv : 0 < σ⁻¹ := inv_pos.mpr hσ0
  let φ : ℝ → ℝ := fun w ↦ ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖
  let u : ℝ → ℝ := fun τ ↦ φ (τ ^ σ⁻¹)
  let au : ℝ → ℝ := fun τ ↦ a (τ ^ σ⁻¹)
  have hmap_Icc : ∀ τ ∈ Set.Icc 0 B, τ ^ σ⁻¹ ∈ Set.Icc 0 S := fun τ hτ ↦
    ⟨Real.rpow_nonneg hτ.1 _,
      (Real.rpow_le_rpow hτ.1 hτ.2 hσ_inv.le).trans_eq (Real.rpow_rpow_inv hS hσ0.ne')⟩
  have hrpow_cont : ContinuousOn (fun τ : ℝ ↦ τ ^ σ⁻¹) (Set.Icc 0 B) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hσ_inv.le
  have hu_cont : ContinuousOn u (Set.Icc 0 B) :=
    ((K₁.continuous.comp continuous_projIcc).sub
      (K₂.continuous.comp continuous_projIcc)).norm.comp_continuousOn hrpow_cont
  have hau_cont : ContinuousOn au (Set.Icc 0 B) := ha_cont.comp hrpow_cont hmap_Icc
  have hau_mono : MonotoneOn au (Set.Icc 0 B) := fun x hx y hy hxy ↦
    ha_mono (hmap_Icc x hx) (hmap_Icc y hy) (Real.rpow_le_rpow hx.1 hxy hσ_inv.le)
  have hau_nn : ∀ τ ∈ Set.Icc 0 B, 0 ≤ au τ := fun τ hτ ↦
    ha0.trans (ha_mono ⟨le_rfl, hS⟩ (hmap_Icc τ hτ) (Real.rpow_nonneg hτ.1 _))
  have hstep_u : ∀ r ∈ Set.Icc 0 B,
      u r ≤ au r + L * ∫ τ in (0 : ℝ)..r, (r - τ) ^ ((1 : ℝ) - 1) * u τ := by
    intro r hr
    let sr : ℝ := r ^ σ⁻¹
    have hsr_mem : sr ∈ Set.Icc 0 S := hmap_Icc r hr
    have h1 := hstep ⟨sr, hsr_mem⟩
    have hchg := integral_rpow_mul_change_of_vars hS hσ0
      (fun x : Set.Icc (0 : ℝ) S ↦ ‖K₁ x - K₂ x‖) hsr_mem
    have h2 : σ * ∫ w in (0 : ℝ)..sr, w ^ (σ - 1) * φ w = ∫ τ in (0 : ℝ)..r, u τ := by
      calc σ * ∫ w in (0 : ℝ)..sr, w ^ (σ - 1) * φ w
          = ∫ τ in (0 : ℝ)..(sr ^ σ), u τ := hchg
        _ = ∫ τ in (0 : ℝ)..r, u τ := by rw [Real.rpow_inv_rpow hr.1 hσ0.ne']
    have hu_eq : u r = ‖K₁ ⟨sr, hsr_mem⟩ - K₂ ⟨sr, hsr_mem⟩‖ := by
      dsimp only [u, φ]; rw [Set.projIcc_of_mem hS hsr_mem]
    change _ ≤ a sr + L * (σ * ∫ w in (0 : ℝ)..sr, w ^ (σ - 1) * φ w) at h1
    rw [h2] at h1
    simpa only [hu_eq, au, sr, sub_self, Real.rpow_zero, one_mul] using h1
  have hu0 : u 0 ≤ au 0 := by
    have h0 := hstep_u 0 ⟨le_rfl, hB⟩
    simpa only [intervalIntegral.integral_same, mul_zero, add_zero] using h0
  have hu_gron : ∀ τ ∈ Set.Icc 0 B, u τ ≤ au τ * Real.exp (L * B) := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
    · exact hu0.trans (le_mul_of_one_le_right (hau_nn 0 ⟨le_rfl, hB⟩)
        (Real.one_le_exp (mul_nonneg hL hB)))
    · have hsing : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * (1 : ℝ) < 1 →
          IntervalIntegrable (fun ξ ↦ (τ - ξ) ^ (((k + 1 : ℕ) : ℝ) * 1 - 1) * au ξ)
            volume 0 τ := by
        intro k hk
        exfalso
        have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
        linarith
      have hgr := MeasureTheory.fractional_gronwall_Icc_of_intervalIntegrable
        zero_lt_one (fun ξ hξ ↦ hau_nn ξ (Set.Ioc_subset_Icc_self hξ))
        (fun _ _ ↦ norm_nonneg _) (hau_cont.intervalIntegrable_of_Icc hB)
        (hu_cont.intervalIntegrable_of_Icc hB) (fun _ _ ↦ hL) monotoneOn_const hu0
        (fun r hr ↦ hstep_u r (Set.Ioc_subset_Icc_self hr)) hτ hsing
      have hau_τ_int : IntervalIntegrable au volume 0 τ :=
        (hau_cont.mono (Set.Icc_subset_Icc_right hτ.2)).intervalIntegrable_of_Icc hτ_pos.le
      have hser_int : IntervalIntegrable
          (fun ξ ↦ fractionalGronwallSeries 1 L τ ξ * au ξ) volume 0 τ :=
        MeasureTheory.intervalIntegrable_fractionalGronwallSeries_mul L zero_lt_one hτ_pos.le
          hau_τ_int hsing
      have hser_one_int : IntervalIntegrable
          (fun ξ ↦ fractionalGronwallSeries 1 L τ ξ * au τ) volume 0 τ :=
        (MeasureTheory.intervalIntegrable_fractionalGronwallSeries_mul L zero_lt_one hτ_pos.le
          intervalIntegrable_const (fun k hk ↦ by
            exfalso
            have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
            linarith)).congr (fun ξ _ ↦ rfl)
      have hmono_int : ∫ ξ in (0 : ℝ)..τ, fractionalGronwallSeries 1 L τ ξ * au ξ ≤
          (∫ ξ in (0 : ℝ)..τ, fractionalGronwallSeries 1 L τ ξ) * au τ := by
        calc ∫ ξ in (0 : ℝ)..τ, fractionalGronwallSeries 1 L τ ξ * au ξ
            ≤ ∫ ξ in (0 : ℝ)..τ, fractionalGronwallSeries 1 L τ ξ * au τ :=
              intervalIntegral.integral_mono_on hτ_pos.le hser_int hser_one_int fun ξ hξ ↦
                mul_le_mul_of_nonneg_left
                  (hau_mono ⟨hξ.1, hξ.2.trans hτ.2⟩ hτ hξ.2)
                  (MeasureTheory.fractionalGronwallSeries_nonneg zero_lt_one hL hξ.2)
          _ = (∫ ξ in (0 : ℝ)..τ, fractionalGronwallSeries 1 L τ ξ) * au τ :=
              intervalIntegral.integral_mul_const _ _
      have heval := MeasureTheory.integral_fractionalGronwallSeries_mul_rpow zero_lt_one zero_lt_one
        hL hτ_pos
      simp only [sub_self, Real.rpow_zero, mul_one, Real.Gamma_one, Real.rpow_one, one_mul,
        Real.mittagLeffler_one_one] at heval
      calc u τ ≤ au τ + ∫ ξ in (0 : ℝ)..τ, fractionalGronwallSeries 1 L τ ξ * au ξ := hgr
        _ ≤ au τ + (∫ ξ in (0 : ℝ)..τ, fractionalGronwallSeries 1 L τ ξ) * au τ :=
            add_le_add le_rfl hmono_int
        _ = au τ * (1 + ∫ ξ in (0 : ℝ)..τ, fractionalGronwallSeries 1 L τ ξ) := by ring
        _ = au τ * Real.exp (L * τ) := by rw [heval]
        _ ≤ au τ * Real.exp (L * B) :=
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 hL)) (hau_nn τ hτ)
  have hs_pow : s.1 ^ σ ∈ Set.Icc 0 B :=
    ⟨Real.rpow_nonneg s.2.1 σ, Real.rpow_le_rpow s.2.1 s.2.2 hσ0.le⟩
  simpa [u, φ, au, Real.rpow_rpow_inv s.2.1 hσ0.ne', Set.projIcc_of_mem hS s.2] using
    hu_gron (s.1 ^ σ) hs_pow

private lemma intervalIntegrable_sub_rpow_pos {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r) :
    IntervalIntegrable (fun w : ℝ ↦ (r - w) ^ (α - 1)) volume 0 r := by
  simpa only [sub_self, Real.rpow_zero, one_mul] using
    intervalIntegrable_rpow_mul_sub_rpow hα zero_lt_one hr

/-- Global Gronwall comparison in Regime B ($\sigma = 1$, $\theta > 0$) with monotone forcing
`a : ℝ → ℝ`: for $\kappa L < 1$, $g \ge 0$, and every $s \in [0, S]$,
$$\|K_1(s) - K_2(s)\|_1 \le \frac{a(s)}{1 - \kappa L}
E_{\theta, 1}\!\left(\frac{g}{1 - \kappa L} \Gamma(\theta) S^\theta\right).$$ -/
theorem dist_apply_le_gronwall_monotone_one_right {S θ κL g : ℝ} (hS : 0 ≤ S) (hθ0 : 0 < θ)
    (hκL : κL < 1) (hg : 0 ≤ g) {a : ℝ → ℝ} (ha_cont : ContinuousOn a (Set.Icc 0 S))
    (ha_mono : MonotoneOn a (Set.Icc 0 S)) (ha0 : 0 ≤ a 0) (K₁ K₂ : LakePath S)
    (hstep : ∀ s : Set.Icc (0 : ℝ) S,
      ‖K₁ s - K₂ s‖ ≤ a s.1 + κL * ‖K₁ s - K₂ s‖ + g * ∫ w in (0 : ℝ)..s.1,
        (s.1 - w) ^ (θ - 1) * ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖)
    (s : Set.Icc (0 : ℝ) S) :
    ‖K₁ s - K₂ s‖ ≤
      (a s.1 / (1 - κL)) * Real.mittagLeffler θ 1 (g / (1 - κL) * Real.Gamma θ * S ^ θ) := by
  have hden : 0 < 1 - κL := sub_pos.mpr hκL
  have hg0 : 0 ≤ g / (1 - κL) := div_nonneg hg hden.le
  have hGθ : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hθ0
  have hml_ge1 : 1 ≤ Real.mittagLeffler θ 1 (g / (1 - κL) * Real.Gamma θ * S ^ θ) := by
    simpa using MeasureTheory.mittagLeffler_mono_of_nonneg hθ0 zero_lt_one le_rfl (by positivity)
  let u : ℝ → ℝ := fun r ↦ ‖K₁ (Set.projIcc 0 S hS r) - K₂ (Set.projIcc 0 S hS r)‖
  let au : ℝ → ℝ := fun r ↦ a r / (1 - κL)
  have hu_cont : ContinuousOn u (Set.Icc 0 S) :=
    ((K₁.continuous.comp continuous_projIcc).sub (K₂.continuous.comp continuous_projIcc)).norm
      |>.continuousOn
  have hau_cont : ContinuousOn au (Set.Icc 0 S) := ha_cont.div_const (1 - κL)
  have hau_mono : MonotoneOn au (Set.Icc 0 S) := fun x hx y hy hxy ↦
    div_le_div_of_nonneg_right (ha_mono hx hy hxy) hden.le
  have hau_nn : ∀ r ∈ Set.Icc 0 S, 0 ≤ au r := fun r hr ↦
    div_nonneg (ha0.trans (ha_mono ⟨le_rfl, hS⟩ hr hr.1)) hden.le
  have hstep_div : ∀ r ∈ Set.Icc 0 S,
      u r ≤ au r + (g / (1 - κL)) * ∫ w in (0 : ℝ)..r, (r - w) ^ (θ - 1) * u w := by
    intro r hr
    have hr1 := hstep ⟨r, hr⟩
    have hu_eq : u r = ‖K₁ ⟨r, hr⟩ - K₂ ⟨r, hr⟩‖ := by
      dsimp only [u]; rw [Set.projIcc_of_mem hS hr]
    have hmul : (1 - κL) * u r ≤ a r + g * ∫ w in (0 : ℝ)..r, (r - w) ^ (θ - 1) * u w := by
      rw [hu_eq]; linarith [hr1]
    calc u r = ((1 - κL) * u r) / (1 - κL) := by field_simp [hden.ne']
      _ ≤ (a r + g * ∫ w in (0 : ℝ)..r, (r - w) ^ (θ - 1) * u w) / (1 - κL) :=
          div_le_div_of_nonneg_right hmul hden.le
      _ = au r + (g / (1 - κL)) * ∫ w in (0 : ℝ)..r, (r - w) ^ (θ - 1) * u w := by
          dsimp only [au]; ring
  have hu0 : u 0 ≤ au 0 := by
    have h0 := hstep_div 0 ⟨le_rfl, hS⟩
    simpa only [intervalIntegral.integral_same, mul_zero, add_zero] using h0
  rcases eq_or_lt_of_le s.2.1 with hs0 | hs_pos
  · have hsz : s = ⟨0, ⟨le_rfl, hS⟩⟩ := Subtype.ext hs0.symm
    rw [hsz]
    calc ‖K₁ ⟨0, ⟨le_rfl, hS⟩⟩ - K₂ ⟨0, ⟨le_rfl, hS⟩⟩‖ = u 0 := by
          dsimp only [u]; rw [Set.projIcc_of_mem hS ⟨le_rfl, hS⟩]
      _ ≤ au 0 := hu0
      _ ≤ au 0 * Real.mittagLeffler θ 1 (g / (1 - κL) * Real.Gamma θ * S ^ θ) :=
          le_mul_of_one_le_right (hau_nn 0 ⟨le_rfl, hS⟩) hml_ge1
  · have hsing : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * θ < 1 →
        IntervalIntegrable (fun w ↦ (s.1 - w) ^ (((k + 1 : ℕ) : ℝ) * θ - 1) * au w)
          volume 0 s.1 := fun k _ ↦
      (intervalIntegrable_sub_rpow_pos (by positivity) hs_pos.le).mul_continuousOn (by
        rw [Set.uIcc_of_le hs_pos.le]; exact hau_cont.mono (Set.Icc_subset_Icc_right s.2.2))
    have hgr := MeasureTheory.fractional_gronwall_Icc_of_intervalIntegrable hθ0
      (fun w hw ↦ hau_nn w (Set.Ioc_subset_Icc_self hw)) (fun _ _ ↦ norm_nonneg _)
      (hau_cont.intervalIntegrable_of_Icc hS) (hu_cont.intervalIntegrable_of_Icc hS)
      (fun _ _ ↦ hg0) monotoneOn_const hu0 (fun r hr ↦ hstep_div r (Set.Ioc_subset_Icc_self hr))
      s.2 hsing
    have hau_s_int : IntervalIntegrable au volume 0 s.1 :=
      (hau_cont.mono (Set.Icc_subset_Icc_right s.2.2)).intervalIntegrable_of_Icc hs_pos.le
    have hser_int : IntervalIntegrable
        (fun w ↦ fractionalGronwallSeries θ (g / (1 - κL)) s.1 w * au w) volume 0 s.1 :=
      MeasureTheory.intervalIntegrable_fractionalGronwallSeries_mul (g / (1 - κL)) hθ0 hs_pos.le
        hau_s_int hsing
    have hser_one_int : IntervalIntegrable
        (fun w ↦ fractionalGronwallSeries θ (g / (1 - κL)) s.1 w * au s.1) volume 0 s.1 :=
      MeasureTheory.intervalIntegrable_fractionalGronwallSeries_mul (g / (1 - κL)) hθ0 hs_pos.le
        intervalIntegrable_const (fun k _ ↦
          (intervalIntegrable_sub_rpow_pos (by positivity) hs_pos.le).mul_const _)
    have hmono_int : ∫ w in (0 : ℝ)..s.1,
        fractionalGronwallSeries θ (g / (1 - κL)) s.1 w * au w ≤
        (∫ w in (0 : ℝ)..s.1, fractionalGronwallSeries θ (g / (1 - κL)) s.1 w) * au s.1 := by
      calc ∫ w in (0 : ℝ)..s.1, fractionalGronwallSeries θ (g / (1 - κL)) s.1 w * au w
          ≤ ∫ w in (0 : ℝ)..s.1, fractionalGronwallSeries θ (g / (1 - κL)) s.1 w * au s.1 :=
            intervalIntegral.integral_mono_on hs_pos.le hser_int hser_one_int fun w hw ↦
              mul_le_mul_of_nonneg_left
                (hau_mono ⟨hw.1, hw.2.trans s.2.2⟩ s.2 hw.2)
                (MeasureTheory.fractionalGronwallSeries_nonneg hθ0 hg0 hw.2)
        _ = (∫ w in (0 : ℝ)..s.1, fractionalGronwallSeries θ (g / (1 - κL)) s.1 w) * au s.1 :=
            intervalIntegral.integral_mul_const _ _
    have heval := MeasureTheory.integral_fractionalGronwallSeries_mul_rpow hθ0 zero_lt_one hg0
      hs_pos
    simp only [sub_self, Real.rpow_zero, mul_one, Real.Gamma_one, one_mul] at heval
    have hmono_ml : Real.mittagLeffler θ 1 (g / (1 - κL) * Real.Gamma θ * s.1 ^ θ) ≤
        Real.mittagLeffler θ 1 (g / (1 - κL) * Real.Gamma θ * S ^ θ) :=
      MeasureTheory.mittagLeffler_mono_of_nonneg hθ0 zero_lt_one (by positivity)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs_pos.le s.2.2 hθ0.le) (by positivity))
    have hu_eq : u s.1 = ‖K₁ s - K₂ s‖ := by
      dsimp only [u]; rw [Set.projIcc_of_mem hS s.2]
    rw [← hu_eq]
    calc u s.1 ≤ au s.1 + ∫ w in (0 : ℝ)..s.1,
            fractionalGronwallSeries θ (g / (1 - κL)) s.1 w * au w := hgr
      _ ≤ au s.1 + (∫ w in (0 : ℝ)..s.1,
            fractionalGronwallSeries θ (g / (1 - κL)) s.1 w) * au s.1 :=
          add_le_add le_rfl hmono_int
      _ = au s.1 * (1 + ∫ w in (0 : ℝ)..s.1,
            fractionalGronwallSeries θ (g / (1 - κL)) s.1 w) := by ring
      _ = au s.1 * Real.mittagLeffler θ 1 (g / (1 - κL) * Real.Gamma θ * s.1 ^ θ) := by
          rw [heval]
      _ ≤ au s.1 * Real.mittagLeffler θ 1 (g / (1 - κL) * Real.Gamma θ * S ^ θ) :=
          mul_le_mul_of_nonneg_left hmono_ml (hau_nn s.1 s.2)

end MonotoneGronwall

/-! ### Global Stability in Regime A ($\theta = 1$, $\sigma > 0$, All $S \ge 0$) -/

section RegimeA

private lemma coupled_uh_one_left_bound (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ} (hS : 0 ≤ S)
    (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) {r : Fin 3 → ℝ}
    (hr : ∀ j, 0 < r j) {Lstar L : LakePath S} (hUH : IsUHIntegral N c 1 σ S hS K₀ Lstar r)
    (hL : ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ L = L)
    (s : Set.Icc (0 : ℝ) S) :
    ‖Lstar s - L s‖ ≤
      (ffmlCoeff 1 σ S * Real.exp (2 * max (max N.lip₁ N.lip₂) N.lip₃ * S ^ σ)) *
        (r 0 + r 1 + r 2) := by
  let Lc : ℝ := 2 * max (max N.lip₁ N.lip₂) N.lip₃
  have hLc : 0 ≤ Lc := mul_nonneg (by norm_num)
    (le_trans N.lip₁_nonneg (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hres := norm_sub_ffmlMap_le_of_isUHIntegral N c hS zero_lt_one le_rfl hσ0 (Or.inl rfl) hc K₀
    Lstar hr hUH
  have hr_nn : 0 ≤ ffmlCoeff 1 σ S * (r 0 + r 1 + r 2) :=
    mul_nonneg (ffmlCoeff_nonneg zero_le_one le_rfl hσ0.le hS) (by linarith [hr 0, hr 1, hr 2])
  have hbd := dist_apply_le_gronwall_monotone_one_left hS hσ0 hLc continuousOn_const
    monotoneOn_const hr_nn Lstar L (fun s' ↦ by
      have hFs := (norm_lakePath_apply_le
        (Lstar - ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ Lstar) s').trans hres
      have hLip := norm_ffmlMap_sub_apply_one_left N c hS hσ0 hc K₀ Lstar L s'
      have hLw := congrArg (fun P : LakePath S ↦ P s') hL
      calc ‖Lstar s' - L s'‖
          ≤ ‖Lstar s' - ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ Lstar s'‖ +
              ‖ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ Lstar s' -
                ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ L s'‖ := by
            rw [← hLw]
            simpa only [ContinuousMap.sub_apply] using norm_sub_le_norm_sub_add_norm_sub
              (Lstar s') _ (ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ L s')
        _ ≤ ffmlCoeff 1 σ S * (r 0 + r 1 + r 2) +
              Lc * (σ * ∫ w in (0 : ℝ)..s'.1, w ^ (σ - 1) *
                ‖Lstar (Set.projIcc 0 S hS w) - L (Set.projIcc 0 S hS w)‖) :=
            add_le_add hFs hLip) s
  exact hbd.trans_eq (by dsimp only [Lc]; ring)

private lemma coupled_uhr_one_left_bound (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ} (hS : 0 ≤ S)
    (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    {ħ : Fin 3 → ScalarPath S} {Δ : Fin 3 → ℝ}
    (hC2 : ∀ j, HasUHRWeightCond 1 σ S hS (ħ j) (Δ j))
    {r : Fin 3 → ℝ} (hr : ∀ j, 0 < r j) {Lstar L : LakePath S}
    (hUHR : IsUHRIntegral N c 1 σ S hS K₀ Lstar ħ r)
    (hL : ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ L = L)
    (s : Set.Icc (0 : ℝ) S) :
    ‖Lstar s - L s‖ ≤
      (max (max (Δ 0) (Δ 1)) (Δ 2) *
        Real.exp (2 * max (max N.lip₁ N.lip₂) N.lip₃ * S ^ σ)) *
        (r 0 * ħ 0 s + r 1 * ħ 1 s + r 2 * ħ 2 s) := by
  let Lc : ℝ := 2 * max (max N.lip₁ N.lip₂) N.lip₃
  let Δmax : ℝ := max (max (Δ 0) (Δ 1)) (Δ 2)
  have hLc : 0 ≤ Lc := mul_nonneg (by norm_num)
    (le_trans N.lip₁_nonneg (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hΔ : 0 < Δmax :=
    lt_of_lt_of_le (hC2 0).delta_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  let a : ℝ → ℝ := fun w ↦ Δmax * (r 0 * ħ 0 (Set.projIcc 0 S hS w) +
    r 1 * ħ 1 (Set.projIcc 0 S hS w) + r 2 * ħ 2 (Set.projIcc 0 S hS w))
  have ha_cont : ContinuousOn a (Set.Icc 0 S) :=
    (continuous_const.mul
      (((continuous_const.mul ((ħ 0).continuous.comp continuous_projIcc)).add
        (continuous_const.mul ((ħ 1).continuous.comp continuous_projIcc))).add
        (continuous_const.mul ((ħ 2).continuous.comp continuous_projIcc)))).continuousOn
  have ha_mono : MonotoneOn a (Set.Icc 0 S) := by
    intro x hx y hy hxy
    have hproj : Set.projIcc 0 S hS x ≤ Set.projIcc 0 S hS y := by
      simpa [Set.projIcc_of_mem hS hx, Set.projIcc_of_mem hS hy] using hxy
    have h0 := mul_le_mul_of_nonneg_left ((hC2 0).monotone hproj) (hr 0).le
    have h1 := mul_le_mul_of_nonneg_left ((hC2 1).monotone hproj) (hr 1).le
    have h2 := mul_le_mul_of_nonneg_left ((hC2 2).monotone hproj) (hr 2).le
    dsimp only [a]; exact mul_le_mul_of_nonneg_left (by linarith) hΔ.le
  have ha0 : 0 ≤ a 0 := by
    have p0 := mul_nonneg (hr 0).le ((hC2 0).pos (Set.projIcc 0 S hS 0)).le
    have p1 := mul_nonneg (hr 1).le ((hC2 1).pos (Set.projIcc 0 S hS 0)).le
    have p2 := mul_nonneg (hr 2).le ((hC2 2).pos (Set.projIcc 0 S hS 0)).le
    dsimp only [a]; positivity
  have hbd := dist_apply_le_gronwall_monotone_one_left hS hσ0 hLc ha_cont ha_mono ha0 Lstar L
    (fun s' ↦ by
      have hres := norm_sub_ffmlMap_le_of_isUHRIntegral N c hS zero_lt_one le_rfl hσ0 (Or.inl rfl)
        hc K₀ Lstar hC2 hr hUHR s'
      have h0 : Δ 0 ≤ Δmax := le_trans (le_max_left _ _) (le_max_left _ _)
      have h1 : Δ 1 ≤ Δmax := le_trans (le_max_right _ _) (le_max_left _ _)
      have h2 : Δ 2 ≤ Δmax := le_max_right _ _
      have p0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h0
        ((hC2 0).pos s').le) (hr 0).le
      have p1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1
        ((hC2 1).pos s').le) (hr 1).le
      have p2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2
        ((hC2 2).pos s').le) (hr 2).le
      have ha_ge : r 0 * Δ 0 * ħ 0 s' + r 1 * Δ 1 * ħ 1 s' + r 2 * Δ 2 * ħ 2 s' ≤ a s'.1 := by
        simp only [a, Set.projIcc_of_mem hS s'.2]; linarith
      have hLip := norm_ffmlMap_sub_apply_one_left N c hS hσ0 hc K₀ Lstar L s'
      have hLw := congrArg (fun P : LakePath S ↦ P s') hL
      calc ‖Lstar s' - L s'‖
          ≤ ‖Lstar s' - ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ Lstar s'‖ +
              ‖ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ Lstar s' -
                ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ L s'‖ := by
            rw [← hLw]
            simpa only [ContinuousMap.sub_apply] using norm_sub_le_norm_sub_add_norm_sub
              (Lstar s') _ (ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ L s')
        _ ≤ a s'.1 + Lc * (σ * ∫ w in (0 : ℝ)..s'.1, w ^ (σ - 1) *
              ‖Lstar (Set.projIcc 0 S hS w) - L (Set.projIcc 0 S hS w)‖) :=
            add_le_add (hres.trans ha_ge) hLip) s
  calc ‖Lstar s - L s‖ ≤ a s.1 * Real.exp (Lc * S ^ σ) := hbd
    _ = (max (max (Δ 0) (Δ 1)) (Δ 2) *
          Real.exp (2 * max (max N.lip₁ N.lip₂) N.lip₃ * S ^ σ)) *
          (r 0 * ħ 0 s + r 1 * ħ 1 s + r 2 * ħ 2 s) := by
        simp only [a, Set.projIcc_of_mem hS s.2, Lc, Δmax]; ring

/-- Global coupled UH stability (`\label{thm47}`, Regime A) at $\theta = 1$, $\sigma > 0$, for
every $S > 0$, continuous $c$, and $K_0$, via fractional Gronwall. -/
theorem isCoupledUHStable_one_left (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ} (hS : 0 < S)
    (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) :
    IsCoupledUHStable N c 1 σ S hS.le zero_lt_one hσ0 (Or.inl rfl) hc K₀ := by
  have ha : 0 < ffmlCoeff 1 σ S * Real.exp (2 * max (max N.lip₁ N.lip₂) N.lip₃ * S ^ σ) :=
    mul_pos (ffmlCoeff_pos zero_lt_one le_rfl hσ0 hS) (Real.exp_pos _)
  obtain ⟨L, hL, _⟩ := existsUnique_fixedPoint_ffmlMap_one_left N c hS.le hσ0 hc K₀
  rw [isCoupledUHStable_def]
  exact ⟨_, ha, fun _ hr _ hUH ↦
    ⟨L, hL, coupled_uh_one_left_bound N c hS.le hσ0 hc K₀ hr hUH hL⟩⟩

/-- Global coupled generalized UH stability (`\label{thm47}`, Regime A) at $\theta = 1$,
$\sigma > 0$, for every $S \ge 0$, continuous $c$, and $K_0$. -/
theorem isCoupledGUHStable_one_left (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ} (hS : 0 ≤ S)
    (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) :
    IsCoupledGUHStable N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ := by
  let a : ℝ := ffmlCoeff 1 σ S * Real.exp (2 * max (max N.lip₁ N.lip₂) N.lip₃ * S ^ σ)
  have ha_nn : 0 ≤ a := mul_nonneg (ffmlCoeff_nonneg zero_le_one le_rfl hσ0.le hS)
    (Real.exp_pos _).le
  obtain ⟨L, hL, _⟩ := existsUnique_fixedPoint_ffmlMap_one_left N c hS hσ0 hc K₀
  rw [isCoupledGUHStable_def]
  exact ⟨fun t ↦ a * t, (continuous_const.mul continuous_id).continuousOn, mul_zero a,
    fun t ht ↦ mul_nonneg ha_nn ht, fun _ hr _ hUH ↦
      ⟨L, hL, coupled_uh_one_left_bound N c hS hσ0 hc K₀ hr hUH hL⟩⟩

/-- Global coupled UHR stability (`\label{thm48}`, Regime A) at $\theta = 1$, $\sigma > 0$, for
every $S \ge 0$, continuous $c$, $K_0$, and `(C2)`-weights $\hbar_1, \hbar_2, \hbar_3$. -/
theorem isCoupledUHRStable_one_left (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ} (hS : 0 ≤ S)
    (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    {ħ : Fin 3 → ScalarPath S} {Δ : Fin 3 → ℝ}
    (hC2 : ∀ j, HasUHRWeightCond 1 σ S hS (ħ j) (Δ j)) :
    IsCoupledUHRStable N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ ħ := by
  let a : ℝ := max (max (Δ 0) (Δ 1)) (Δ 2) *
    Real.exp (2 * max (max N.lip₁ N.lip₂) N.lip₃ * S ^ σ)
  have ha_pos : 0 < a := mul_pos
    (lt_of_lt_of_le (hC2 0).delta_pos (le_trans (le_max_left _ _) (le_max_left _ _)))
    (Real.exp_pos _)
  obtain ⟨L, hL, _⟩ := existsUnique_fixedPoint_ffmlMap_one_left N c hS hσ0 hc K₀
  rw [isCoupledUHRStable_def]
  exact ⟨a, ha_pos, fun _ hr _ hUHR ↦
    ⟨L, hL, coupled_uhr_one_left_bound N c hS hσ0 hc K₀ hC2 hr hUHR hL⟩⟩

/-- Global coupled generalized UHR stability (`\label{thm48}`, Regime A) at $\theta = 1$,
$\sigma > 0$, for every $S \ge 0$, continuous $c$, $K_0$, and `(C2)`-weights $\hbar$. -/
theorem isCoupledGUHRStable_one_left (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ} (hS : 0 ≤ S)
    (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    {ħ : Fin 3 → ScalarPath S} {Δ : Fin 3 → ℝ}
    (hC2 : ∀ j, HasUHRWeightCond 1 σ S hS (ħ j) (Δ j)) :
    IsCoupledGUHRStable N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ ħ := by
  let a : ℝ := max (max (Δ 0) (Δ 1)) (Δ 2) *
    Real.exp (2 * max (max N.lip₁ N.lip₂) N.lip₃ * S ^ σ)
  have ha_pos : 0 < a := mul_pos
    (lt_of_lt_of_le (hC2 0).delta_pos (le_trans (le_max_left _ _) (le_max_left _ _)))
    (Real.exp_pos _)
  obtain ⟨L, hL, _⟩ := existsUnique_fixedPoint_ffmlMap_one_left N c hS hσ0 hc K₀
  rw [isCoupledGUHRStable_def]
  refine ⟨⟨a, ha_pos, fun Lstar hUHR ↦ ⟨L, hL, fun s ↦ ?_⟩⟩,
    ⟨fun t ↦ a * t, (continuous_const.mul continuous_id).continuousOn, mul_zero a,
      fun t ht ↦ mul_nonneg ha_pos.le ht, fun _ hr _ hUHR ↦ ⟨L, hL, fun s ↦ ?_⟩⟩⟩
  · simpa using coupled_uhr_one_left_bound N c hS hσ0 hc K₀ hC2 (fun _ ↦ zero_lt_one) hUHR hL s
  · exact coupled_uhr_one_left_bound N c hS hσ0 hc K₀ hC2 hr hUHR hL s

/-- End-to-end differential UH stability in Regime A ($\theta = 1$, $\sigma > 0$): any trajectory
`Lfn` solving `\eqref{eq61}` (`IsUHDiff`) with `Lfn 0 = K₀` and continuous interior fractal
derivative obeys $\|L^*(s) - L(s)\|_1 \le \Lambda(1, \sigma, S) e^{2\max\alpha_j \cdot S^\sigma}
(r_1 + r_2 + r_3)$. -/
theorem uh_stable_one_left_of_hasFractalDerivAt (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ}
    (hS : 0 ≤ S) (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (Lfn : ℝ → LakeState) (hLfn : ContinuousOn Lfn (Set.Icc 0 S)) (hL0 : Lfn 0 = K₀)
    (hcontD : ∀ j : Fin 3, ContinuousOn (fun w ↦ ffmlDeriv 1 σ 0 (fun t ↦ Lfn t j) w)
      (Set.Icc 0 S))
    (hderiv : ∀ j : Fin 3, ∀ w ∈ Set.Ioo 0 S,
      HasFractalDerivAt σ (fun t ↦ Lfn t j) (ffmlDeriv 1 σ 0 (fun t ↦ Lfn t j) w) w)
    {r : Fin 3 → ℝ} (hr : ∀ j, 0 < r j) (hdiff : IsUHDiff N c 1 σ S Lfn r) :
    ∃ L : LakePath S, ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ L = L ∧
      ∀ s : Set.Icc (0 : ℝ) S, ‖Lfn s.1 - L s‖ ≤
        (ffmlCoeff 1 σ S * Real.exp (2 * max (max N.lip₁ N.lip₂) N.lip₃ * S ^ σ)) *
          (r 0 + r 1 + r 2) := by
  obtain ⟨L, hL, _⟩ := existsUnique_fixedPoint_ffmlMap_one_left N c hS hσ0 hc K₀
  have hUH := isUHIntegral_of_hasFractalDerivAt N c hS hσ0 hc K₀ Lfn hLfn hL0 hcontD hderiv hdiff
  exact ⟨L, hL, fun s ↦ coupled_uh_one_left_bound N c hS hσ0 hc K₀ hr hUH hL s⟩

/-- End-to-end differential UHR stability in Regime A ($\theta = 1$, $\sigma > 0$): under `(C2)`,
any trajectory `Lfn` solving `\eqref{eq62}` (`IsUHRDiff`) with `Lfn 0 = K₀` and continuous
interior fractal derivative obeys $\|L^*(s) - L(s)\|_1 \le \Delta_{\max}
e^{2\max\alpha_j \cdot S^\sigma} (r_1\hbar_1(s) + r_2\hbar_2(s) + r_3\hbar_3(s))$. -/
theorem uhr_stable_one_left_of_hasFractalDerivAt (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ}
    (hS : 0 ≤ S) (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (Lfn : ℝ → LakeState) (hLfn : ContinuousOn Lfn (Set.Icc 0 S)) (hL0 : Lfn 0 = K₀)
    (hcontD : ∀ j : Fin 3, ContinuousOn (fun w ↦ ffmlDeriv 1 σ 0 (fun t ↦ Lfn t j) w)
      (Set.Icc 0 S))
    (hderiv : ∀ j : Fin 3, ∀ w ∈ Set.Ioo 0 S,
      HasFractalDerivAt σ (fun t ↦ Lfn t j) (ffmlDeriv 1 σ 0 (fun t ↦ Lfn t j) w) w)
    {ħ : Fin 3 → ScalarPath S} {Δ : Fin 3 → ℝ}
    (hC2 : ∀ j, HasUHRWeightCond 1 σ S hS (ħ j) (Δ j))
    {r : Fin 3 → ℝ} (hr : ∀ j, 0 < r j) (hdiff : IsUHRDiff N c 1 σ S Lfn ħ r) :
    ∃ L : LakePath S, ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ L = L ∧
      ∀ s : Set.Icc (0 : ℝ) S, ‖Lfn s.1 - L s‖ ≤
        (max (max (Δ 0) (Δ 1)) (Δ 2) *
          Real.exp (2 * max (max N.lip₁ N.lip₂) N.lip₃ * S ^ σ)) *
          (r 0 * ħ 0 s + r 1 * ħ 1 s + r 2 * ħ 2 s) := by
  obtain ⟨L, hL, _⟩ := existsUnique_fixedPoint_ffmlMap_one_left N c hS hσ0 hc K₀
  have hUHR := isUHRIntegral_of_hasFractalDerivAt N c hS hσ0 hc K₀ Lfn hLfn hL0 hcontD hderiv ħ
    hdiff
  exact ⟨L, hL, fun s ↦ coupled_uhr_one_left_bound N c hS hσ0 hc K₀ hC2 hr hUHR hL s⟩

end RegimeA

/-! ### Global Stability in Regime B ($\sigma = 1$, $\theta \in (0, 1]$, All $S \ge 0$) -/

section RegimeB

private lemma coupled_uh_one_right_bound (N : LakeNetwork) (c : ℝ → ℝ) {θ S : ℝ} (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (hsmall : ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃) < 1)
    {r : Fin 3 → ℝ} (hr : ∀ j, 0 < r j) {Lstar L : LakePath S}
    (hUH : IsUHIntegral N c θ 1 S hS K₀ Lstar r)
    (hL : ffmlMap N c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ L = L)
    (s : Set.Icc (0 : ℝ) S) :
    ‖Lstar s - L s‖ ≤
      ((ffmlCoeff θ 1 S / (1 - ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃))) *
        Real.mittagLeffler θ 1
          (((θ * (2 * max (max N.lip₁ N.lip₂) N.lip₃) / (abConst θ * Real.Gamma θ)) /
            (1 - ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃))) *
            Real.Gamma θ * S ^ θ)) * (r 0 + r 1 + r 2) := by
  let Lc : ℝ := 2 * max (max N.lip₁ N.lip₂) N.lip₃
  have hLc : 0 ≤ Lc := mul_nonneg (by norm_num)
    (le_trans N.lip₁_nonneg (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hab : 0 < abConst θ := abConst_pos hθ0.le hθ1
  have hGθ : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hθ0
  have hg_nn : 0 ≤ θ * Lc / (abConst θ * Real.Gamma θ) := by positivity
  have hres := norm_sub_ffmlMap_le_of_isUHIntegral N c hS hθ0 hθ1 zero_lt_one (Or.inr rfl) hc K₀
    Lstar hr hUH
  have hr_nn : 0 ≤ ffmlCoeff θ 1 S * (r 0 + r 1 + r 2) :=
    mul_nonneg (ffmlCoeff_nonneg hθ0.le hθ1 zero_le_one hS) (by linarith [hr 0, hr 1, hr 2])
  have hbd := dist_apply_le_gronwall_monotone_one_right hS hθ0 hsmall hg_nn
    continuousOn_const monotoneOn_const hr_nn Lstar L (fun s' ↦ by
      have hFs := (norm_lakePath_apply_le
        (Lstar - ffmlMap N c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ Lstar) s').trans hres
      have hLip := norm_ffmlMap_sub_apply_one_right N c hS hθ0 hθ1 hc K₀ Lstar L s'
      have hLw := congrArg (fun P : LakePath S ↦ P s') hL
      calc ‖Lstar s' - L s'‖
          ≤ ‖Lstar s' - ffmlMap N c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ Lstar s'‖ +
              ‖ffmlMap N c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ Lstar s' -
                ffmlMap N c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ L s'‖ := by
            rw [← hLw]
            simpa only [ContinuousMap.sub_apply] using norm_sub_le_norm_sub_add_norm_sub
              (Lstar s') _ (ffmlMap N c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ L s')
        _ ≤ ffmlCoeff θ 1 S * (r 0 + r 1 + r 2) +
              ((1 - θ) / abConst θ * Lc) * ‖Lstar s' - L s'‖ +
              (θ * Lc / (abConst θ * Real.Gamma θ)) *
                ∫ w in (0 : ℝ)..s'.1, (s'.1 - w) ^ (θ - 1) *
                  ‖Lstar (Set.projIcc 0 S hS w) - L (Set.projIcc 0 S hS w)‖ := by
            simp only [ContinuousMap.sub_apply] at hFs
            dsimp only [Lc] at hLip ⊢
            linarith [hFs, hLip]) s
  calc ‖Lstar s - L s‖
      ≤ (ffmlCoeff θ 1 S * (r 0 + r 1 + r 2) / (1 - (1 - θ) / abConst θ * Lc)) *
          Real.mittagLeffler θ 1 ((θ * Lc / (abConst θ * Real.Gamma θ)) /
            (1 - (1 - θ) / abConst θ * Lc) * Real.Gamma θ * S ^ θ) := hbd
    _ = _ := by dsimp only [Lc]; ring

private lemma coupled_uhr_one_right_bound (N : LakeNetwork) (c : ℝ → ℝ) {θ S : ℝ} (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (hsmall : ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃) < 1)
    {ħ : Fin 3 → ScalarPath S} {Δ : Fin 3 → ℝ}
    (hC2 : ∀ j, HasUHRWeightCond θ 1 S hS (ħ j) (Δ j))
    {r : Fin 3 → ℝ} (hr : ∀ j, 0 < r j) {Lstar L : LakePath S}
    (hUHR : IsUHRIntegral N c θ 1 S hS K₀ Lstar ħ r)
    (hL : ffmlMap N c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ L = L)
    (s : Set.Icc (0 : ℝ) S) :
    ‖Lstar s - L s‖ ≤
      ((max (max (Δ 0) (Δ 1)) (Δ 2) /
          (1 - ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃))) *
        Real.mittagLeffler θ 1
          (((θ * (2 * max (max N.lip₁ N.lip₂) N.lip₃) / (abConst θ * Real.Gamma θ)) /
            (1 - ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃))) *
            Real.Gamma θ * S ^ θ)) * (r 0 * ħ 0 s + r 1 * ħ 1 s + r 2 * ħ 2 s) := by
  let Lc : ℝ := 2 * max (max N.lip₁ N.lip₂) N.lip₃
  let Δmax : ℝ := max (max (Δ 0) (Δ 1)) (Δ 2)
  have hLc : 0 ≤ Lc := mul_nonneg (by norm_num)
    (le_trans N.lip₁_nonneg (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hΔ : 0 < Δmax :=
    lt_of_lt_of_le (hC2 0).delta_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  have hab : 0 < abConst θ := abConst_pos hθ0.le hθ1
  have hGθ : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hθ0
  have hg_nn : 0 ≤ θ * Lc / (abConst θ * Real.Gamma θ) := by positivity
  let a : ℝ → ℝ := fun w ↦ Δmax * (r 0 * ħ 0 (Set.projIcc 0 S hS w) +
    r 1 * ħ 1 (Set.projIcc 0 S hS w) + r 2 * ħ 2 (Set.projIcc 0 S hS w))
  have ha_cont : ContinuousOn a (Set.Icc 0 S) :=
    (continuous_const.mul
      (((continuous_const.mul ((ħ 0).continuous.comp continuous_projIcc)).add
        (continuous_const.mul ((ħ 1).continuous.comp continuous_projIcc))).add
        (continuous_const.mul ((ħ 2).continuous.comp continuous_projIcc)))).continuousOn
  have ha_mono : MonotoneOn a (Set.Icc 0 S) := by
    intro x hx y hy hxy
    have hproj : Set.projIcc 0 S hS x ≤ Set.projIcc 0 S hS y := by
      simpa [Set.projIcc_of_mem hS hx, Set.projIcc_of_mem hS hy] using hxy
    have h0 := mul_le_mul_of_nonneg_left ((hC2 0).monotone hproj) (hr 0).le
    have h1 := mul_le_mul_of_nonneg_left ((hC2 1).monotone hproj) (hr 1).le
    have h2 := mul_le_mul_of_nonneg_left ((hC2 2).monotone hproj) (hr 2).le
    dsimp only [a]; exact mul_le_mul_of_nonneg_left (by linarith) hΔ.le
  have ha0 : 0 ≤ a 0 := by
    have p0 := mul_nonneg (hr 0).le ((hC2 0).pos (Set.projIcc 0 S hS 0)).le
    have p1 := mul_nonneg (hr 1).le ((hC2 1).pos (Set.projIcc 0 S hS 0)).le
    have p2 := mul_nonneg (hr 2).le ((hC2 2).pos (Set.projIcc 0 S hS 0)).le
    dsimp only [a]; positivity
  have hbd := dist_apply_le_gronwall_monotone_one_right hS hθ0 hsmall hg_nn
    ha_cont ha_mono ha0 Lstar L (fun s' ↦ by
      have hres := norm_sub_ffmlMap_le_of_isUHRIntegral N c hS hθ0 hθ1 zero_lt_one (Or.inr rfl)
        hc K₀ Lstar hC2 hr hUHR s'
      have h0 : Δ 0 ≤ Δmax := le_trans (le_max_left _ _) (le_max_left _ _)
      have h1 : Δ 1 ≤ Δmax := le_trans (le_max_right _ _) (le_max_left _ _)
      have h2 : Δ 2 ≤ Δmax := le_max_right _ _
      have p0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h0
        ((hC2 0).pos s').le) (hr 0).le
      have p1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1
        ((hC2 1).pos s').le) (hr 1).le
      have p2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2
        ((hC2 2).pos s').le) (hr 2).le
      have ha_ge : r 0 * Δ 0 * ħ 0 s' + r 1 * Δ 1 * ħ 1 s' + r 2 * Δ 2 * ħ 2 s' ≤ a s'.1 := by
        simp only [a, Set.projIcc_of_mem hS s'.2]; linarith
      have hLip := norm_ffmlMap_sub_apply_one_right N c hS hθ0 hθ1 hc K₀ Lstar L s'
      have hLw := congrArg (fun P : LakePath S ↦ P s') hL
      calc ‖Lstar s' - L s'‖
          ≤ ‖Lstar s' - ffmlMap N c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ Lstar s'‖ +
              ‖ffmlMap N c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ Lstar s' -
                ffmlMap N c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ L s'‖ := by
            rw [← hLw]
            simpa only [ContinuousMap.sub_apply] using norm_sub_le_norm_sub_add_norm_sub
              (Lstar s') _ (ffmlMap N c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ L s')
        _ ≤ a s'.1 + ((1 - θ) / abConst θ * Lc) * ‖Lstar s' - L s'‖ +
              (θ * Lc / (abConst θ * Real.Gamma θ)) *
                ∫ w in (0 : ℝ)..s'.1, (s'.1 - w) ^ (θ - 1) *
                  ‖Lstar (Set.projIcc 0 S hS w) - L (Set.projIcc 0 S hS w)‖ := by
            dsimp only [Lc] at hLip ⊢
            linarith [hres, ha_ge, hLip]) s
  calc ‖Lstar s - L s‖
      ≤ (a s.1 / (1 - (1 - θ) / abConst θ * Lc)) *
          Real.mittagLeffler θ 1 ((θ * Lc / (abConst θ * Real.Gamma θ)) /
            (1 - (1 - θ) / abConst θ * Lc) * Real.Gamma θ * S ^ θ) := hbd
    _ = _ := by simp only [a, Set.projIcc_of_mem hS s.2, Lc, Δmax]; ring

private lemma one_right_ml_ge_one (N : LakeNetwork) {θ S : ℝ} (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hsmall : ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃) < 1) :
    1 ≤ Real.mittagLeffler θ 1
      (((θ * (2 * max (max N.lip₁ N.lip₂) N.lip₃) / (abConst θ * Real.Gamma θ)) /
        (1 - ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃))) *
        Real.Gamma θ * S ^ θ) := by
  have hab : 0 < abConst θ := abConst_pos hθ0.le hθ1
  have hGθ : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hθ0
  have hLc : 0 ≤ 2 * max (max N.lip₁ N.lip₂) N.lip₃ := mul_nonneg (by norm_num)
    (le_trans N.lip₁_nonneg (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hden : 0 < 1 - ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃) :=
    sub_pos.mpr hsmall
  simpa using MeasureTheory.mittagLeffler_mono_of_nonneg hθ0 zero_lt_one le_rfl (by positivity)

/-- Global coupled UH stability (`\label{thm47}`, Regime B) at $\sigma = 1$, $\theta \in (0, 1]$,
for every $S > 0$, continuous $c$, and $K_0$, whenever
$\frac{1 - \theta}{\mathcal{AB}(\theta)} \cdot 2\max(\alpha_1, \alpha_2, \alpha_3) < 1$. -/
theorem isCoupledUHStable_one_right (N : LakeNetwork) (c : ℝ → ℝ) {θ S : ℝ} (hS : 0 < S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (hsmall : ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃) < 1) :
    IsCoupledUHStable N c θ 1 S hS.le hθ0 zero_lt_one (Or.inr rfl) hc K₀ := by
  have hml := one_right_ml_ge_one N hS.le hθ0 hθ1 hsmall
  have ha_pos : 0 < (ffmlCoeff θ 1 S /
      (1 - ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃))) *
      Real.mittagLeffler θ 1
        (((θ * (2 * max (max N.lip₁ N.lip₂) N.lip₃) / (abConst θ * Real.Gamma θ)) /
          (1 - ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃))) *
          Real.Gamma θ * S ^ θ) :=
    mul_pos (div_pos (ffmlCoeff_pos hθ0 hθ1 zero_lt_one hS) (sub_pos.mpr hsmall)) (by linarith)
  obtain ⟨L, hL, _⟩ := existsUnique_fixedPoint_ffmlMap_one_right N c hS.le hθ0 hθ1 hc K₀ hsmall
  rw [isCoupledUHStable_def]
  exact ⟨_, ha_pos, fun _ hr _ hUH ↦
    ⟨L, hL, coupled_uh_one_right_bound N c hS.le hθ0 hθ1 hc K₀ hsmall hr hUH hL⟩⟩

/-- Global coupled generalized UH stability (`\label{thm47}`, Regime B) at $\sigma = 1$,
$\theta \in (0, 1]$, for every $S \ge 0$, continuous $c$, and $K_0$, whenever
$\frac{1 - \theta}{\mathcal{AB}(\theta)} \cdot 2\max(\alpha_1, \alpha_2, \alpha_3) < 1$. -/
theorem isCoupledGUHStable_one_right (N : LakeNetwork) (c : ℝ → ℝ) {θ S : ℝ} (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (hsmall : ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃) < 1) :
    IsCoupledGUHStable N c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ := by
  have hml := one_right_ml_ge_one N hS hθ0 hθ1 hsmall
  let a : ℝ := (ffmlCoeff θ 1 S /
      (1 - ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃))) *
      Real.mittagLeffler θ 1
        (((θ * (2 * max (max N.lip₁ N.lip₂) N.lip₃) / (abConst θ * Real.Gamma θ)) /
          (1 - ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃))) *
          Real.Gamma θ * S ^ θ)
  have ha_nn : 0 ≤ a := mul_nonneg (div_nonneg (ffmlCoeff_nonneg hθ0.le hθ1 zero_le_one hS)
    (sub_nonneg.mpr hsmall.le)) (by linarith)
  obtain ⟨L, hL, _⟩ := existsUnique_fixedPoint_ffmlMap_one_right N c hS hθ0 hθ1 hc K₀ hsmall
  rw [isCoupledGUHStable_def]
  exact ⟨fun t ↦ a * t, (continuous_const.mul continuous_id).continuousOn, mul_zero a,
    fun t ht ↦ mul_nonneg ha_nn ht, fun _ hr _ hUH ↦
      ⟨L, hL, coupled_uh_one_right_bound N c hS hθ0 hθ1 hc K₀ hsmall hr hUH hL⟩⟩

/-- Global coupled UHR stability (`\label{thm48}`, Regime B) at $\sigma = 1$, $\theta \in (0, 1]$,
for every $S \ge 0$, continuous $c$, $K_0$, and `(C2)`-weights $\hbar_1, \hbar_2, \hbar_3$. -/
theorem isCoupledUHRStable_one_right (N : LakeNetwork) (c : ℝ → ℝ) {θ S : ℝ} (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (hsmall : ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃) < 1)
    {ħ : Fin 3 → ScalarPath S} {Δ : Fin 3 → ℝ}
    (hC2 : ∀ j, HasUHRWeightCond θ 1 S hS (ħ j) (Δ j)) :
    IsCoupledUHRStable N c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ ħ := by
  have hml := one_right_ml_ge_one N hS hθ0 hθ1 hsmall
  have hΔ : 0 < max (max (Δ 0) (Δ 1)) (Δ 2) :=
    lt_of_lt_of_le (hC2 0).delta_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  have ha_pos : 0 < (max (max (Δ 0) (Δ 1)) (Δ 2) /
      (1 - ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃))) *
      Real.mittagLeffler θ 1
        (((θ * (2 * max (max N.lip₁ N.lip₂) N.lip₃) / (abConst θ * Real.Gamma θ)) /
          (1 - ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃))) *
          Real.Gamma θ * S ^ θ) :=
    mul_pos (div_pos hΔ (sub_pos.mpr hsmall)) (by linarith)
  obtain ⟨L, hL, _⟩ := existsUnique_fixedPoint_ffmlMap_one_right N c hS hθ0 hθ1 hc K₀ hsmall
  rw [isCoupledUHRStable_def]
  exact ⟨_, ha_pos, fun _ hr _ hUHR ↦
    ⟨L, hL, coupled_uhr_one_right_bound N c hS hθ0 hθ1 hc K₀ hsmall hC2 hr hUHR hL⟩⟩

/-- Global coupled generalized UHR stability (`\label{thm48}`, Regime B) at $\sigma = 1$,
$\theta \in (0, 1]$, for every $S \ge 0$, continuous $c$, $K_0$, and `(C2)`-weights $\hbar$. -/
theorem isCoupledGUHRStable_one_right (N : LakeNetwork) (c : ℝ → ℝ) {θ S : ℝ} (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (hsmall : ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃) < 1)
    {ħ : Fin 3 → ScalarPath S} {Δ : Fin 3 → ℝ}
    (hC2 : ∀ j, HasUHRWeightCond θ 1 S hS (ħ j) (Δ j)) :
    IsCoupledGUHRStable N c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ ħ := by
  have hml := one_right_ml_ge_one N hS hθ0 hθ1 hsmall
  let a : ℝ := (max (max (Δ 0) (Δ 1)) (Δ 2) /
      (1 - ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃))) *
      Real.mittagLeffler θ 1
        (((θ * (2 * max (max N.lip₁ N.lip₂) N.lip₃) / (abConst θ * Real.Gamma θ)) /
          (1 - ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃))) *
          Real.Gamma θ * S ^ θ)
  have hΔ : 0 < max (max (Δ 0) (Δ 1)) (Δ 2) :=
    lt_of_lt_of_le (hC2 0).delta_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  have ha_pos : 0 < a := mul_pos (div_pos hΔ (sub_pos.mpr hsmall)) (by linarith)
  obtain ⟨L, hL, _⟩ := existsUnique_fixedPoint_ffmlMap_one_right N c hS hθ0 hθ1 hc K₀ hsmall
  rw [isCoupledGUHRStable_def]
  refine ⟨⟨a, ha_pos, fun Lstar hUHR ↦ ⟨L, hL, fun s ↦ ?_⟩⟩,
    ⟨fun t ↦ a * t, (continuous_const.mul continuous_id).continuousOn, mul_zero a,
      fun t ht ↦ mul_nonneg ha_pos.le ht, fun _ hr _ hUHR ↦ ⟨L, hL, fun s ↦ ?_⟩⟩⟩
  · simpa using coupled_uhr_one_right_bound N c hS hθ0 hθ1 hc K₀ hsmall hC2 (fun _ ↦ zero_lt_one)
      hUHR hL s
  · exact coupled_uhr_one_right_bound N c hS hθ0 hθ1 hc K₀ hsmall hC2 hr hUHR hL s

private lemma biazar_small_coeff {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ((1 - θ) / abConst θ) *
      (2 * max (max biazarLakeNetwork.lip₁ biazarLakeNetwork.lip₂) biazarLakeNetwork.lip₃) < 1 := by
  have hab : 0 < abConst θ := abConst_pos hθ0.le hθ1
  have hGθ : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hθ0
  have hκ_lt : (1 - θ) / abConst θ < 1 := by
    rw [div_lt_one hab, abConst_def]; linarith [div_pos hθ0 hGθ]
  rw [biazarLakeNetwork_max_lip]
  calc ((1 - θ) / abConst θ) * (2 * (38 / 1180 : ℝ))
      ≤ 1 * (2 * (38 / 1180 : ℝ)) := mul_le_mul_of_nonneg_right hκ_lt.le (by norm_num)
    _ < 1 := by norm_num

/-- Unconditional global coupled UH stability on `biazarLakeNetwork` at $\sigma = 1$ for every
$\theta \in (0, 1]$, $S > 0$, continuous $c$, and $K_0$. -/
theorem isCoupledUHStable_biazar_one_right (c : ℝ → ℝ) {θ S : ℝ} (hS : 0 < S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) :
    IsCoupledUHStable biazarLakeNetwork c θ 1 S hS.le hθ0 zero_lt_one (Or.inr rfl) hc K₀ :=
  isCoupledUHStable_one_right biazarLakeNetwork c hS hθ0 hθ1 hc K₀ (biazar_small_coeff hθ0 hθ1)

/-- Unconditional global coupled generalized UH stability on `biazarLakeNetwork` at $\sigma = 1$ for
every $\theta \in (0, 1]$, $S \ge 0$, continuous $c$, and $K_0$. -/
theorem isCoupledGUHStable_biazar_one_right (c : ℝ → ℝ) {θ S : ℝ} (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) :
    IsCoupledGUHStable biazarLakeNetwork c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ :=
  isCoupledGUHStable_one_right biazarLakeNetwork c hS hθ0 hθ1 hc K₀ (biazar_small_coeff hθ0 hθ1)

/-- Unconditional global coupled UHR stability on `biazarLakeNetwork` at $\sigma = 1$ for every
$\theta \in (0, 1]$, $S \ge 0$, continuous $c$, $K_0$, and `(C2)`-weights $\hbar$. -/
theorem isCoupledUHRStable_biazar_one_right (c : ℝ → ℝ) {θ S : ℝ} (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    {ħ : Fin 3 → ScalarPath S} {Δ : Fin 3 → ℝ}
    (hC2 : ∀ j, HasUHRWeightCond θ 1 S hS (ħ j) (Δ j)) :
    IsCoupledUHRStable biazarLakeNetwork c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ ħ :=
  isCoupledUHRStable_one_right biazarLakeNetwork c hS hθ0 hθ1 hc K₀ (biazar_small_coeff hθ0 hθ1) hC2

/-- Unconditional global coupled generalized UHR stability on `biazarLakeNetwork` at $\sigma = 1$
for every $\theta \in (0, 1]$, $S \ge 0$, continuous $c$, $K_0$, and `(C2)`-weights $\hbar$. -/
theorem isCoupledGUHRStable_biazar_one_right (c : ℝ → ℝ) {θ S : ℝ} (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    {ħ : Fin 3 → ScalarPath S} {Δ : Fin 3 → ℝ}
    (hC2 : ∀ j, HasUHRWeightCond θ 1 S hS (ħ j) (Δ j)) :
    IsCoupledGUHRStable biazarLakeNetwork c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ ħ :=
  isCoupledGUHRStable_one_right biazarLakeNetwork c hS hθ0 hθ1 hc K₀ (biazar_small_coeff hθ0 hθ1)
    hC2

end RegimeB

end Papers.arxiv_2406_12856
