module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marica Minucci, Rodrigo Panosso Macedo,
   "The Confluent Heun functions in Black Hole Perturbation Theory: a spacetime interpretation",
   arXiv:2411.19740 (v1), https://arxiv.org/abs/2411.19740v1, DOI:
   https://doi.org/10.1007/s10714-025-03364-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SpinTeukolsky.RadialSeparation
public import Papers.arxiv_2411_19740.KerrGeometry
public import Papers.arxiv_2411_19740.TeukolskyTables
public import Papers.arxiv_2411_19740.HeunSlices
public import Papers.arxiv_2411_19740.Hyperboloidal
public import Papers.arxiv_2411_19740.CauchyFixing

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

/-!
# Beyond the Minimal Gauge: Radial Height Perturbations and No-Go Theorem (Sec. 5.2)

Formalization of Section 5.2 (`HypHeunC.tex` `L1524–L1534`) of Minucci and Panosso Macedo
(2024, `arXiv:2411.19740v1`):
- `beyondMinGauge_radialFactor_eq`: gauge transformation `Z̄ ↦ Z̄ e^{-i λ ω A(σ)}` induced by a
  radial height modification `H(σ) = H_mg(σ) + A(σ)` (`L1527–L1531`).
- `no_regular_hyperboloidal_heun_slice`: proof that for every sub-extremal rotating Kerr hole,
  every minimal-gauge foliation `ρ₁` (`0 < 1 - λ ρ₁ / r_h`), and every radial perturbation `A`
  bounded on `(0, 1)` (in particular any regular `A ∈ C([0, 1])`), `λ (H_mg(σ(r)) + A(σ(r)))`
  cannot agree up to an additive constant with any of the eight Table 3 Heun-slice height
  functions `heunSliceHeight cfg M a r` on `(r_h, ∞)`.
- `cf_no_regular_heun_slice`: specialization to Cauchy fixing (`ρ₁ = r_c / λ`), and
  `beyondMinGauge_nonvacuity_witness`.
-/

public section
open Filter Set
open scoped Topology
namespace Papers.arxiv_2411_19740

open PaperLib.SpinTeukolsky

private lemma bmg_real_rates {M a : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0) :
    let rh := outerHorizonRadius M a; let κ := kerrSpinRatio M a
    0 < rh ∧ κ ≠ 0 ∧ 0 < 1 - κ ^ 2 ∧ 0 < 1 + κ ^ 2 ∧
      innerHorizonRadius M a = rh * κ ^ 2 ∧
      innerSurfaceGravity M a = -(1 - κ ^ 2) / (2 * rh * κ ^ 2 * (1 + κ ^ 2)) ∧
      outerSurfaceGravity M a = (1 - κ ^ 2) / (2 * rh * (1 + κ ^ 2)) := by
  intro rh κ; have hrh := outerHorizonRadius_pos hM a
  have hlt := ha.trans (mass_lt_outerHorizonRadius hM ha); rw [← abs_of_pos hrh] at hlt
  have hκ2 : κ ^ 2 < 1 := by
    rw [show κ = a / rh from rfl, div_pow]
    exact (div_lt_one (sq_pos_of_ne_zero hrh.ne')).mpr (sq_lt_sq.mpr hlt)
  exact ⟨hrh, div_ne_zero ha0 hrh.ne', sub_pos.mpr hκ2, by positivity,
    innerHorizonRadius_eq_kappa_sq hM ha, (innerSurfaceGravity_eq_kappa hM ha ha0).2,
    (outerSurfaceGravity_eq_kappa hM ha).2⟩

/-- Replacing `H_mg(σ)` by `H(σ) = H_mg(σ) + A(σ)` multiplies the radial factor `Z̄(σ)` by
`exp(-i ω λ A(σ))` (`L1527–L1531`). -/
theorem beyondMinGauge_radialFactor_eq (ρ₁ M a lam s m : ℝ) (ω : ℂ) (A : ℝ → ℝ) (σ : ℝ) :
    ((hypOmegaConf σ lam : ℝ) : ℂ) *
      ((kerrHorizonPoly M a (hypR ρ₁ M a lam σ) : ℝ) : ℂ) ^ (-s : ℂ) *
      Complex.exp (-Complex.I * ω * lam * (hypHeightMinGauge ρ₁ M a lam σ + A σ)) *
      Complex.exp (Complex.I * m * hypChiBar ρ₁ M a lam σ) =
    hypZBar ρ₁ M a lam s m ω σ * Complex.exp (-Complex.I * ω * lam * A σ) := by
  rw [hypZBar_apply, mul_add, Complex.exp_add]; ring

private lemma bmg_tendsto_div_atTop (c : ℝ) : Tendsto (fun r : ℝ ↦ c / r) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

private lemma bmg_tendsto_lin_log_atTop {rh cLin cLog c0 : ℝ} {rem f : ℝ → ℝ} (hrh : 0 < rh)
    (hrem : Tendsto rem atTop (𝓝 0))
    (hf : ∀ᶠ r in atTop, f r = cLin * r + cLog * Real.log (r / rh) + c0 + rem r)
    (hc : 0 < cLin ∨ (cLin = 0 ∧ 0 < cLog)) : Tendsto f atTop atTop := by
  have htail : Tendsto (fun r ↦ c0 + rem r) atTop (𝓝 c0) := by
    simpa using tendsto_const_nhds.add hrem
  refine Tendsto.congr' (hf.mono fun _ h ↦ h.symm) ?_
  rcases hc with hpos | ⟨rfl, hlogPos⟩
  · have hq : Tendsto (fun r : ℝ ↦ cLin + cLog * (Real.log r / r) - cLog * Real.log rh / r)
        atTop (𝓝 cLin) := by
      simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero)).sub (bmg_tendsto_div_atTop _)
    have hev : ∀ᶠ r : ℝ in atTop, (cLin / 2) * r ≤ cLin * r + cLog * Real.log (r / rh) := by
      filter_upwards [hq (Ioi_mem_nhds (half_lt_self hpos)), eventually_gt_atTop (max 0 rh)]
        with r hqr hr_pos
      have hr0 : 0 < r := (le_max_left 0 rh).trans_lt hr_pos
      rw [Real.log_div hr0.ne' hrh.ne']; have := mul_le_mul_of_nonneg_left hqr.le hr0.le
      calc (cLin / 2) * r ≤ r * (cLin + cLog * (Real.log r / r) - cLog * Real.log rh / r) :=
              by linarith
        _ = cLin * r + cLog * (Real.log r - Real.log rh) := by field_simp [hr0.ne']; ring
    simpa only [add_assoc] using (tendsto_atTop_mono' atTop hev
      (tendsto_id.const_mul_atTop (half_pos hpos))).atTop_add htail
  · simpa only [Function.comp_def, id, zero_mul, zero_add, add_assoc] using
      ((Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hrh)).const_mul_atTop
        hlogPos).atTop_add htail

private lemma bmg_config_bools :
    (HeunConfig.mmp.isMuCPlus = false ∧ HeunConfig.mmp.isMuHPlus = false ∧
      HeunConfig.mmp.isNuPlus = true) ∧
    (HeunConfig.ppm.isMuCPlus = true ∧ HeunConfig.ppm.isMuHPlus = true ∧
      HeunConfig.ppm.isNuPlus = false) ∧
    (HeunConfig.mmm.isMuCPlus = false ∧ HeunConfig.mmm.isMuHPlus = false ∧
      HeunConfig.mmm.isNuPlus = false) ∧
    (HeunConfig.ppp.isMuCPlus = true ∧ HeunConfig.ppp.isMuHPlus = true ∧
      HeunConfig.ppp.isNuPlus = true) ∧
    (HeunConfig.mpp.isMuCPlus = false ∧ HeunConfig.mpp.isMuHPlus = true ∧
      HeunConfig.mpp.isNuPlus = true) ∧
    (HeunConfig.pmm.isMuCPlus = true ∧ HeunConfig.pmm.isMuHPlus = false ∧
      HeunConfig.pmm.isNuPlus = false) ∧
    (HeunConfig.mpm.isMuCPlus = false ∧ HeunConfig.mpm.isMuHPlus = true ∧
      HeunConfig.mpm.isNuPlus = false) ∧
    (HeunConfig.pmp.isMuCPlus = true ∧ HeunConfig.pmp.isMuHPlus = false ∧
      HeunConfig.pmp.isNuPlus = true) := by
  decide

/-- No-go theorem (`Sec. 5.2`, `L1524–L1533`): for any sub-extremal rotating Kerr hole, any
minimal-gauge foliation `ρ₁` (`0 < 1 - λ ρ₁ / r_h`), and any radial perturbation `A` bounded on
`σ ∈ (0, 1)` (in particular any `A` continuous on `[0, 1]`), `λ (H_mg(σ(r)) + A(σ(r)))` cannot
equal any of the eight Table 3 Heun-slice height functions `heunSliceHeight cfg M a r + c`
everywhere on `(r_h, ∞)`: asymptotic growth (`r → ∞`) eliminates all configs except `.mmp`, and
event-horizon logarithmic divergence (`r → r_h^+`) eliminates `.mmp`. -/
theorem no_regular_hyperboloidal_heun_slice {ρ₁ M a lam : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (hlam : 0 < lam)
    (hV : 0 < 1 - lam * ρ₁ / outerHorizonRadius M a)
    (cfg : HeunConfig) (A : ℝ → ℝ) (hA : ∃ B : ℝ, ∀ σ ∈ Set.Ioo 0 1, |A σ| ≤ B) (c : ℝ) :
    ¬ (∀ r : ℝ, outerHorizonRadius M a < r →
      lam * (hypHeightMinGauge ρ₁ M a lam (hypSigmaOfR ρ₁ M a lam r) +
        A (hypSigmaOfR ρ₁ M a lam r)) = heunSliceHeight cfg M a r + c) := by
  intro hEq
  obtain ⟨B, hB⟩ := hA
  obtain ⟨hrh, hκ, h1κ, hκ2, hrc_eq, hkc, hkh⟩ := bmg_real_rates hM ha ha0
  let rh := outerHorizonRadius M a; let rc := innerHorizonRadius M a
  let kh := outerSurfaceGravity M a; let kc := innerSurfaceGravity M a
  have hlt := innerHorizonRadius_lt_outerHorizonRadius hM ha
  have hkh_pos : 0 < kh := by dsimp [kh]; rw [hkh]; positivity
  have hV_sub : 0 < rh - lam * ρ₁ := by
    dsimp only [rh] at hV ⊢
    rw [show 1 - lam * ρ₁ / outerHorizonRadius M a =
      (outerHorizonRadius M a - lam * ρ₁) / outerHorizonRadius M a by
      field_simp [hrh.ne']] at hV
    exact (div_pos_iff_of_pos_right hrh).mp hV
  let σ : ℝ → ℝ := hypSigmaOfR ρ₁ M a lam
  have hσ_mem : ∀ r, rh < r → σ r ∈ Set.Ioo 0 1 ∧ 0 < r - lam * ρ₁ := fun r hr ↦ by
    have hden : 0 < r - lam * ρ₁ := by linarith
    refine ⟨⟨?_, ?_⟩, hden⟩
    · dsimp only [σ]; rw [hypSigmaOfR_apply]; exact div_pos hV_sub hden
    · dsimp only [σ]; rw [hypSigmaOfR_apply, div_lt_one hden]; linarith
  let f : ℝ → ℝ := fun r ↦ lam * hypHeightMinGauge ρ₁ M a lam (σ r) - heunSliceHeight cfg M a r - c
  have hf_bdd : ∀ r, rh < r → |f r| ≤ lam * B := fun r hr ↦ by
    have heq_f : f r = -(lam * A (σ r)) := by
      have h := hEq r hr; dsimp only [f, σ]; linarith
    rw [heq_f, abs_neg, abs_mul, abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left (hB (σ r) (hσ_mem r hr).1) hlam.le
  have hσ_atTop : Tendsto σ atTop (𝓝 0) := by
    have hev : ∀ᶠ r in atTop, σ r = (rh - lam * ρ₁) / r / (1 - lam * ρ₁ / r) := by
      filter_upwards [eventually_gt_atTop (max 0 (lam * ρ₁))] with r hr
      have hr0 : 0 < r := (le_max_left 0 (lam * ρ₁)).trans_lt hr
      have hden : r - lam * ρ₁ ≠ 0 := sub_ne_zero.mpr ((le_max_right 0 (lam * ρ₁)).trans_lt hr).ne'
      dsimp only [σ]; rw [hypSigmaOfR_apply]; dsimp only [rh]; field_simp [hr0.ne', hden]
    have hlim : Tendsto (fun r ↦ (rh - lam * ρ₁) / r / (1 - lam * ρ₁ / r)) atTop (𝓝 0) := by
      have h := (bmg_tendsto_div_atTop (rh - lam * ρ₁)).div
        (by simpa using tendsto_const_nhds.sub (bmg_tendsto_div_atTop (lam * ρ₁))) one_ne_zero
      rwa [zero_div] at h
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  have hnot_atTop : ∀ {g : ℝ → ℝ}, (∀ᶠ r in atTop, |g r| ≤ lam * B) → ¬ Tendsto g atTop atTop :=
    fun {g} hb htop ↦ by
      obtain ⟨r₁, hr₁⟩ := eventually_atTop.mp
        (hb.and (htop.eventually (eventually_gt_atTop (lam * B))))
      have h1 := (hr₁ r₁ le_rfl).1; have h2 := (hr₁ r₁ le_rfl).2
      exact absurd h2 (not_lt.mpr (le_trans (le_abs_self _) h1))
  let p := table3SliceParams cfg M a
  have hrem_log (c₁ : ℝ) : Tendsto (fun r ↦ Real.log (1 - c₁ / r)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp
      (by simpa using tendsto_const_nhds.sub (bmg_tendsto_div_atTop c₁))
  have hxc_atTop : Tendsto (fun r ↦ lam * hypXC ρ₁ M a lam (σ r)) atTop (𝓝 0) := by
    by_cases hsc : hypSigmaC ρ₁ M a lam = 0
    · simp only [hypXC_apply, hsc, div_zero, sub_zero, Real.log_one, mul_zero]
      exact tendsto_const_nhds
    · have h1 : Tendsto (fun r ↦ Real.log (1 - σ r / hypSigmaC ρ₁ M a lam)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp
          (by simpa using tendsto_const_nhds.sub (hσ_atTop.div_const _))
      have h2 := (tendsto_const_nhds (x := lam * (1 / (2 * lam * innerSurfaceGravity M a)))).mul h1
      simpa [hypXC_apply, mul_zero, ← mul_assoc] using h2
  let c0 := lam * ρ₁ + 2 * M * Real.log ((rh - lam * ρ₁) / rh) - c
  let rem : ℝ → ℝ := fun r ↦ -2 * M * Real.log (1 - lam * ρ₁ / r) +
    lam * hypXH M a lam (σ r) + lam * hypXC ρ₁ M a lam (σ r) -
    p.bh / (2 * kh) * Real.log (1 - rh / r) - p.bc / (2 * kc) * Real.log (1 - rc / r)
  have hrem : Tendsto rem atTop (𝓝 0) := by
    have hxh : Tendsto (fun r ↦ lam * hypXH M a lam (σ r)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun r ↦ Real.log (1 - σ r)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp
          (by simpa using tendsto_const_nhds.sub hσ_atTop)
      have h2 :=
        (tendsto_const_nhds (x := lam * (1 / (2 * lam * outerSurfaceGravity M a)))).mul h1
      simpa [hypXH_apply, mul_zero, ← mul_assoc] using h2
    have h1 := ((tendsto_const_nhds (x := -2 * M)).mul (hrem_log (lam * ρ₁))).add hxh |>.add
      hxc_atTop
    have h2 := h1.sub ((tendsto_const_nhds (x := p.bh / (2 * kh))).mul (hrem_log rh)) |>.sub
      ((tendsto_const_nhds (x := p.bc / (2 * kc))).mul (hrem_log rc))
    simpa [rem] using h2
  have hf_exp : ∀ᶠ r in atTop,
      f r = (-1 - p.aInf) * r + (2 * M * (-1 - p.bInf)) * Real.log (r / rh) + c0 + rem r := by
    filter_upwards [eventually_gt_atTop (max rh (2 * |lam * ρ₁|))] with r hr
    have hr_rh : rh < r := (le_max_left rh _).trans_lt hr
    have hr_pos : 0 < r := hrh.trans hr_rh
    have h1r : 0 < 1 - lam * ρ₁ / r := by
      have h2 := (le_max_right rh _).trans_lt hr
      rw [sub_pos, div_lt_one hr_pos]
      exact lt_of_le_of_lt (le_abs_self _) (by linarith [abs_nonneg (lam * ρ₁)])
    have hσ_r : σ r = ((rh - lam * ρ₁) / rh) / ((r / rh) * (1 - lam * ρ₁ / r)) := by
      dsimp only [σ]; rw [hypSigmaOfR_apply]; dsimp only [rh]; field_simp [hrh.ne', hr_pos.ne']
    have hlog_σ : Real.log (σ r) =
        Real.log ((rh - lam * ρ₁) / rh) - Real.log (r / rh) - Real.log (1 - lam * ρ₁ / r) := by
      rw [hσ_r, Real.log_div (div_pos hV_sub hrh).ne' (mul_pos (div_pos hr_pos hrh) h1r).ne',
        Real.log_mul (div_pos hr_pos hrh).ne' h1r.ne']; ring
    have hinv_σ : lam * (hypRhoZero ρ₁ M a lam / σ r) = r - lam * ρ₁ := by
      dsimp only [σ]; rw [hypRhoZero_apply, hypSigmaOfR_apply]
      have hV' : outerHorizonRadius M a - lam * ρ₁ ≠ 0 := hV_sub.ne'
      have hden := (hσ_mem r hr_rh).2.ne'
      field_simp [hlam.ne', hV', hden]
    dsimp only [f, rem, c0]
    rw [hypHeightMinGauge_apply, hypXInfty_apply, heunSliceHeight_apply]
    have hmul : lam * (-(hypRhoZero ρ₁ M a lam / σ r - 2 * M / lam * Real.log (σ r)) +
          hypXH M a lam (σ r) + hypXC ρ₁ M a lam (σ r)) =
        -(lam * (hypRhoZero ρ₁ M a lam / σ r)) + 2 * M * Real.log (σ r) +
          lam * hypXH M a lam (σ r) + lam * hypXC ρ₁ M a lam (σ r) := by
      field_simp [hlam.ne']; ring
    rw [hmul, hinv_σ, hlog_σ]; dsimp only [p, rh, rc, kh, kc]; ring
  have haInf : p.aInf = -1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt_a | hgt_a
    · exact hnot_atTop (eventually_atTop.mpr ⟨rh + 1, fun r hr ↦ hf_bdd r (by linarith)⟩)
        (bmg_tendsto_lin_log_atTop hrh hrem hf_exp (Or.inl (by linarith)))
    · have hf_neg : ∀ᶠ r in atTop, -f r = (p.aInf + 1) * r +
          (2 * M * (p.bInf + 1)) * Real.log (r / rh) + (-c0) + (-rem r) :=
        hf_exp.mono fun r hr ↦ by rw [hr]; ring
      exact hnot_atTop (eventually_atTop.mpr ⟨rh + 1, fun r hr ↦ by
        simpa [abs_neg] using hf_bdd r (by linarith)⟩)
        (bmg_tendsto_lin_log_atTop hrh (by simpa using hrem.neg) hf_neg (Or.inl (by linarith)))
  have hbInf : p.bInf = -1 := by
    by_contra hne
    have h0 : -1 - p.aInf = 0 := by linarith
    rcases lt_or_gt_of_ne hne with hlt_b | hgt_b
    · exact hnot_atTop (eventually_atTop.mpr ⟨rh + 1, fun r hr ↦ hf_bdd r (by linarith)⟩)
        (bmg_tendsto_lin_log_atTop hrh hrem hf_exp
          (Or.inr ⟨h0, mul_pos (by linarith) (by linarith)⟩))
    · have hf_neg : ∀ᶠ r in atTop, -f r = (p.aInf + 1) * r +
          (2 * M * (p.bInf + 1)) * Real.log (r / rh) + (-c0) + (-rem r) :=
        hf_exp.mono fun r hr ↦ by rw [hr]; ring
      exact hnot_atTop (eventually_atTop.mpr ⟨rh + 1, fun r hr ↦ by
        simpa [abs_neg] using hf_bdd r (by linarith)⟩)
        (bmg_tendsto_lin_log_atTop hrh (by simpa using hrem.neg) hf_neg
          (Or.inr ⟨by linarith, mul_pos (by linarith) (by linarith)⟩))
  have hcfg : cfg = .mmp := by
    have hk_lt1 : 2 * rh * kh < 1 := by
      dsimp only [rh, kh]; rw [hkh, show 2 * outerHorizonRadius M a *
        ((1 - kerrSpinRatio M a ^ 2) / (2 * outerHorizonRadius M a *
          (1 + kerrSpinRatio M a ^ 2))) = (1 - kerrSpinRatio M a ^ 2) /
        (1 + kerrSpinRatio M a ^ 2) by field_simp [hrh.ne', hκ2.ne']]
      rw [div_lt_one hκ2]; linarith [sq_pos_of_ne_zero hκ]
    have hk_pos : 0 < 2 * rh * kh := by positivity
    have hinv_gt1 : 1 < (2 * rh * kh)⁻¹ := (one_lt_inv₀ hk_pos).mpr hk_lt1
    cases cfg
    · rfl
    all_goals
      simp only [p, table3SliceParams_aInf, table3SliceParams_bInf, bmg_config_bools,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_one, neg_mul, one_mul]
        at haInf hbInf
      linarith
  subst hcfg
  have hpbh : (table3SliceParams .mmp M a).bh = -1 := by
    simp only [table3SliceParams_bh, bmg_config_bools, Bool.false_eq_true, ↓reduceIte]
  have hev_gt : ∀ᶠ r in 𝓝[>] rh, rh < r ∧ 0 < r ∧ 0 < r - rc ∧ 0 < 1 - rc / r ∧
      0 < 1 - σ r ∧ 0 < 1 - rh / r ∧ 0 < r - lam * ρ₁ := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : rh < r)
    have hr0 : 0 < r := hrh.trans hr
    have hrc_sub : 0 < r - rc := sub_pos.mpr (hlt.trans hr)
    refine ⟨hr, hr0, hrc_sub, ?_, (hσ_mem r hr).1.2 |> sub_pos.mpr, ?_, (hσ_mem r hr).2⟩
    · rw [sub_pos, div_lt_one hr0]; exact hlt.trans hr
    · rw [sub_pos, div_lt_one hr0]; exact hr
  have hσ_to_1 : Tendsto σ (𝓝[>] rh) (𝓝 1) := by
    have hc : ContinuousAt (fun r : ℝ ↦ (rh - lam * ρ₁) / (r - lam * ρ₁)) rh :=
      continuousAt_const.div (continuousAt_id.sub continuousAt_const) hV_sub.ne'
    have heq : (rh - lam * ρ₁) / (rh - lam * ρ₁) = 1 := div_self hV_sub.ne'
    have hσ_eq : σ = fun r : ℝ ↦ (rh - lam * ρ₁) / (r - lam * ρ₁) := by
      ext r; dsimp only [σ]; rw [hypSigmaOfR_apply]
    rw [hσ_eq]
    simpa [heq] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi rh))
  have hxc_nhds : ∃ Lxc : ℝ, Tendsto (fun r ↦ lam * hypXC ρ₁ M a lam (σ r)) (𝓝[>] rh) (𝓝 Lxc) := by
    by_cases hsc : hypSigmaC ρ₁ M a lam = 0
    · refine ⟨0, ?_⟩
      simp only [hypXC_apply, hsc, div_zero, sub_zero, Real.log_one, mul_zero]
      exact tendsto_const_nhds
    · have hV' : 1 - lam * ρ₁ / outerHorizonRadius M a ≠ 0 := hV.ne'
      have hVsub' : outerHorizonRadius M a - lam * ρ₁ ≠ 0 := hV_sub.ne'
      have h1sc : 1 - 1 / hypSigmaC ρ₁ M a lam ≠ 0 := by
        rw [hypSigmaC_apply] at hsc ⊢
        have hk_den : kerrSpinRatio M a ^ 2 - lam * ρ₁ / outerHorizonRadius M a ≠ 0 :=
          fun h ↦ hsc (by rw [h, div_zero])
        rw [show 1 - 1 / ((1 - lam * ρ₁ / outerHorizonRadius M a) /
              (kerrSpinRatio M a ^ 2 - lam * ρ₁ / outerHorizonRadius M a)) =
            (1 - kerrSpinRatio M a ^ 2) / (1 - lam * ρ₁ / outerHorizonRadius M a) by
            field_simp [hV', hk_den, hrh.ne', hVsub']; ring]
        exact div_ne_zero h1κ.ne' hV'
      have hsub : Tendsto (fun r ↦ 1 - σ r / hypSigmaC ρ₁ M a lam)
          (𝓝[>] rh) (𝓝 (1 - 1 / hypSigmaC ρ₁ M a lam)) := by
        simpa [one_div] using
          (tendsto_const_nhds (x := (1 : ℝ))).sub (hσ_to_1.div_const (hypSigmaC ρ₁ M a lam))
      have hsc_lim : Tendsto (fun r ↦ Real.log (1 - σ r / hypSigmaC ρ₁ M a lam))
          (𝓝[>] rh) (𝓝 (Real.log (1 - 1 / hypSigmaC ρ₁ M a lam))) :=
        (Real.continuousAt_log h1sc).tendsto.comp hsub
      have hxc_eq : (fun r ↦ lam * hypXC ρ₁ M a lam (σ r)) = fun r ↦
          lam * (1 / (2 * lam * innerSurfaceGravity M a)) *
            Real.log (1 - σ r / hypSigmaC ρ₁ M a lam) := by
        ext r; rw [hypXC_apply]; ring
      rw [hxc_eq]
      exact ⟨_, (tendsto_const_nhds (x := lam * (1 / (2 * lam * innerSurfaceGravity M a)))).mul
        hsc_lim⟩
  obtain ⟨Lxc, hxc_lim⟩ := hxc_nhds
  let tail : ℝ → ℝ := fun r ↦ -lam * (hypRhoZero ρ₁ M a lam / σ r) + 2 * M * Real.log (σ r) +
    lam * hypXC ρ₁ M a lam (σ r) + 1 / (2 * kh) * Real.log (r / (r - lam * ρ₁)) -
    (p.aInf * r + 2 * M * p.bInf * Real.log (r / rh) +
      p.bc / (2 * kc) * Real.log (1 - rc / r)) - c
  have hrh' : rh ≠ 0 := hrh.ne'
  have htail_lim : ∃ Lt : ℝ, Tendsto tail (𝓝[>] rh) (𝓝 Lt) := by
    have hinv : Tendsto (fun r ↦ -lam * (hypRhoZero ρ₁ M a lam / σ r)) (𝓝[>] rh)
        (𝓝 (-(rh - lam * ρ₁))) := by
      have h1 : Tendsto (fun r : ℝ ↦ -(r - lam * ρ₁)) (𝓝[>] rh) (𝓝 (-(rh - lam * ρ₁))) :=
        ((continuousAt_id.sub continuousAt_const).neg).tendsto.mono_left nhdsWithin_le_nhds
      refine h1.congr' (hev_gt.mono fun r ⟨hr, _, _, _, _, _, hden⟩ ↦ ?_)
      dsimp only [σ]; rw [hypRhoZero_apply, hypSigmaOfR_apply]
      have hVsub' : outerHorizonRadius M a - lam * ρ₁ ≠ 0 := hV_sub.ne'
      field_simp [hlam.ne', hVsub', hden.ne']
    have hlog_s : Tendsto (fun r ↦ 2 * M * Real.log (σ r)) (𝓝[>] rh) (𝓝 0) := by
      simpa [Real.log_one] using
        tendsto_const_nhds.mul ((Real.continuousAt_log one_ne_zero).tendsto.comp hσ_to_1)
    have hlog_rr : Tendsto (fun r ↦ 1 / (2 * kh) * Real.log (r / (r - lam * ρ₁))) (𝓝[>] rh)
        (𝓝 (1 / (2 * kh) * Real.log (rh / (rh - lam * ρ₁)))) := by
      have hc : ContinuousAt (fun r : ℝ ↦ r / (r - lam * ρ₁)) rh :=
        continuousAt_id.div (continuousAt_id.sub continuousAt_const) hV_sub.ne'
      exact tendsto_const_nhds.mul ((Real.continuousAt_log
        (div_pos hrh hV_sub).ne').tendsto.comp (hc.tendsto.mono_left nhdsWithin_le_nhds))
    have hlog_rrh : Tendsto (fun r ↦ p.aInf * r + 2 * M * p.bInf * Real.log (r / rh)) (𝓝[>] rh)
        (𝓝 (p.aInf * rh)) := by
      have hdiv : Tendsto (fun r : ℝ ↦ r / rh) (𝓝[>] rh) (𝓝 1) := by
        simpa [div_self hrh'] using
          ((continuousAt_id (x := rh)).div_const rh).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi rh))
      have h1 := ((continuousAt_id.const_mul p.aInf).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi rh))).add
        ((tendsto_const_nhds (x := 2 * M * p.bInf)).mul
          ((Real.continuousAt_log one_ne_zero).tendsto.comp hdiv))
      simpa [Real.log_one] using h1
    have hlog_rc : Tendsto (fun r ↦ p.bc / (2 * kc) * Real.log (1 - rc / r)) (𝓝[>] rh)
        (𝓝 (p.bc / (2 * kc) * Real.log (1 - rc / rh))) := by
      have h1rc : 1 - rc / rh ≠ 0 := (sub_pos.mpr ((div_lt_one hrh).mpr hlt)).ne'
      have hc : ContinuousAt (fun r : ℝ ↦ 1 - rc / r) rh :=
        continuousAt_const.sub (continuousAt_const.div continuousAt_id hrh.ne')
      exact tendsto_const_nhds.mul ((Real.continuousAt_log h1rc).tendsto.comp
        (hc.tendsto.mono_left nhdsWithin_le_nhds))
    exact ⟨_, (((((hinv.add hlog_s).add hxc_lim).add hlog_rr).sub
      (hlog_rrh.add hlog_rc)).sub tendsto_const_nhds)⟩
  obtain ⟨Lt, htail⟩ := htail_lim
  have h1rh_to_0 : Tendsto (fun r ↦ 1 - rh / r) (𝓝[>] rh) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hev_gt.mono fun _ h ↦ h.2.2.2.2.2.1⟩
    have hc : ContinuousAt (fun r : ℝ ↦ 1 - rh / r) rh :=
      continuousAt_const.sub (continuousAt_const.div continuousAt_id hrh')
    simpa [div_self hrh', sub_self] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi rh))
  have hlog_bot : Tendsto (fun r ↦ (1 / kh) * Real.log (1 - rh / r)) (𝓝[>] rh) atBot :=
    (Real.tendsto_log_nhdsGT_zero.comp h1rh_to_0).const_mul_atBot (div_pos one_pos hkh_pos)
  have hf_bot : Tendsto f (𝓝[>] rh) atBot := by
    have hf_eq : f =ᶠ[𝓝[>] rh] fun r ↦ (1 / kh) * Real.log (1 - rh / r) + tail r := by
      refine hev_gt.mono fun r ⟨_, hr0, _, _, h1σ, h1rh, hden⟩ ↦ ?_
      have h1 : 1 - σ r = (1 - rh / r) * (r / (r - lam * ρ₁)) := by
        dsimp only [σ]; rw [hypSigmaOfR_apply]; dsimp only [rh]
        field_simp [hr0.ne', hden.ne']; ring
      have hlog : Real.log (1 - σ r) =
          Real.log (1 - rh / r) + Real.log (r / (r - lam * ρ₁)) := by
        rw [h1, Real.log_mul h1rh.ne' (div_pos hr0 hden).ne']
      dsimp only [f, tail]
      rw [hypHeightMinGauge_apply, hypXInfty_apply, hypXH_apply, heunSliceHeight_apply]
      dsimp only [p, rh, rc, kh, kc] at hpbh ⊢
      rw [hpbh]
      have hmul : lam * (-(hypRhoZero ρ₁ M a lam / σ r - 2 * M / lam * Real.log (σ r)) +
            1 / (2 * lam * kh) * Real.log (1 - σ r) + hypXC ρ₁ M a lam (σ r)) =
          -(lam * (hypRhoZero ρ₁ M a lam / σ r)) + 2 * M * Real.log (σ r) +
            1 / (2 * kh) * Real.log (1 - σ r) + lam * hypXC ρ₁ M a lam (σ r) := by
        dsimp only [kh]; field_simp [hlam.ne']; ring
      rw [hmul, hlog]; ring
    exact (hlog_bot.atBot_add htail).congr' (hf_eq.mono fun _ h ↦ h.symm)
  obtain ⟨r, hfr_le, hr_gt⟩ :=
    ((Filter.tendsto_atBot.mp hf_bot (-(lam * B) - 1)).and self_mem_nhdsWithin).exists
  have h2 : |f r| ≤ lam * B := hf_bdd r hr_gt
  linarith [(abs_le.mp h2).1]

/-- Corollary of `no_regular_hyperboloidal_heun_slice` specialized to the Cauchy-fixing gauge
`cfHeight` (`ρ₁ = r_c / λ`, `Sec. 5.2`). -/
theorem cf_no_regular_heun_slice {M a lam : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0)
    (hlam : 0 < lam) (cfg : HeunConfig) (A : ℝ → ℝ)
    (hA : ∃ B : ℝ, ∀ σ ∈ Set.Ioo 0 1, |A σ| ≤ B) (c : ℝ) :
    ¬ (∀ r : ℝ, outerHorizonRadius M a < r →
      lam * (cfHeight M a lam (cfSigmaOfR M a r) + A (cfSigmaOfR M a r)) =
        heunSliceHeight cfg M a r + c) := by
  have h1κ := (bmg_real_rates hM ha ha0).2.2.1
  have hrc_eq := (bmg_real_rates hM ha ha0).2.2.2.2.1
  have hrh := (bmg_real_rates hM ha ha0).1
  have hV : 0 < 1 - lam * (innerHorizonRadius M a / lam) /
      outerHorizonRadius M a := by
    rw [mul_div_cancel₀ _ hlam.ne', hrc_eq, mul_div_cancel_left₀ _ hrh.ne']; exact h1κ
  have hid := (cf_gauge_identities hM ha ha0 hlam.ne').1
  simpa only [hid.2.2.1, hid.2.2.2.1] using
    no_regular_hyperboloidal_heun_slice hM ha ha0 hlam hV cfg A hA c

/-- Non-vacuity witness for Section 5.2 (`L1524–L1533`) on `(M=5, a=3, s=-2, m=2, ω=1/3, λ=1,
σ=1/2)` verifying the gauge transformation law of `Z̄` and the impossibility of matching any of
the eight Table 3 Heun slices with bounded radial height perturbations. -/
theorem beyondMinGauge_nonvacuity_witness :
    let M : ℝ := 5; let a : ℝ := 3; let s : ℝ := -2; let m : ℝ := 2
    let ω : ℂ := 1 / 3; let lam : ℝ := 1; let σ : ℝ := 1 / 2
    0 < M ∧ |a| < M ∧ a ≠ 0 ∧ 0 < lam ∧
      (∀ (ρ₁ : ℝ) (A : ℝ → ℝ),
        ((hypOmegaConf σ lam : ℝ) : ℂ) *
          ((kerrHorizonPoly M a (hypR ρ₁ M a lam σ) : ℝ) : ℂ) ^ (-s : ℂ) *
          Complex.exp (-Complex.I * ω * lam * (hypHeightMinGauge ρ₁ M a lam σ + A σ)) *
          Complex.exp (Complex.I * m * hypChiBar ρ₁ M a lam σ) =
        hypZBar ρ₁ M a lam s m ω σ * Complex.exp (-Complex.I * ω * lam * A σ)) ∧
      (∀ cfg : HeunConfig, ∀ c : ℝ, ¬ (∀ r : ℝ, outerHorizonRadius M a < r →
        lam * (hypHeightMinGauge 0 M a lam (hypSigmaOfR 0 M a lam r) + 0) =
          heunSliceHeight cfg M a r + c)) ∧
      (∀ cfg : HeunConfig, ∀ c : ℝ, ¬ (∀ r : ℝ, outerHorizonRadius M a < r →
        lam * (cfHeight M a lam (cfSigmaOfR M a r) + 0) = heunSliceHeight cfg M a r + c)) := by
  intro M a s m ω lam σ
  obtain ⟨hM, ha, ha0, _, _, _, _, _, _, _⟩ := kerrGeometry_nonvacuity_witness
  have hlam : 0 < lam := by norm_num
  refine ⟨hM, ha, ha0, hlam, fun ρ₁ A ↦ beyondMinGauge_radialFactor_eq ρ₁ M a lam s m ω A σ,
    fun cfg c ↦ no_regular_hyperboloidal_heun_slice (ρ₁ := 0) hM ha ha0 hlam
      (by norm_num) cfg (fun _ ↦ 0) ⟨0, fun _ _ ↦ by norm_num⟩ c,
    fun cfg c ↦
      cf_no_regular_heun_slice hM ha ha0 hlam cfg (fun _ ↦ 0) ⟨0, fun _ _ ↦ by norm_num⟩ c⟩

end Papers.arxiv_2411_19740
