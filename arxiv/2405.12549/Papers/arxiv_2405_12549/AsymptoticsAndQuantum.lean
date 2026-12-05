module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nektarios Vlahakis, "The Schwarzian
   Approach in Sturm-Liouville Problems", arXiv:2405.12549 (v1),
   https://arxiv.org/abs/2405.12549v1, DOI: https://doi.org/10.3390/sym16060648. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12549.Minimalist
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Non-Diverging Asymptotics, Quantization Conditions, and Quantum Mechanical Examples

This module formalizes **Section 3.3** (`\label{secNon-Diverging}`, Eq. 18 and Endnotes 2–3),
**Section 3.4** (Eqs. 19–22), and **Section 4** (`\label{secexqm}`: Sections 4.1–4.3) of
Nektarios Vlahakis, *"The Schwarzian Approach in Sturm-Liouville Problems"* (`arXiv:2405.12549v1`):
asymptotic branch reversal in the Schwarzian $g$ and $\Phi$ approaches, the constant-frequency
complex oscillator, boundary quantization conditions, initial-point stationarity, the quantum Morse
potential, the quantum harmonic oscillator (`Polynomial.hermite`), and the Paine spectral problem
(`ODE.IsPruferSolOn` and `ODE.IsSturmLiouvilleSolOn`).

All declarations are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_12549

open Filter Topology Set

private lemma hasDerivAt_real_comp {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' (g x)) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f (g y)) (f' * g') x := by
  have hc := HasDerivAt.scomp x hf hg; change HasDerivAt (fun y ↦ f (g y)) _ x at hc
  exact hc.congr_deriv (by rw [smul_eq_mul, mul_comm])

private lemma hasDerivAt_real_exp {u : ℝ → ℝ} {u' x : ℝ} (hu : HasDerivAt u u' x) :
    HasDerivAt (fun y ↦ Real.exp (u y)) (Real.exp (u x) * u') x := by
  have hc := HasDerivAt.scomp x (Real.hasDerivAt_exp (u x)) hu
  change HasDerivAt (fun y ↦ Real.exp (u y)) _ x at hc
  exact hc.congr_deriv (by rw [smul_eq_mul, mul_comm])

private lemma hasDerivAt_complex_exp {u : ℝ → ℂ} {u' : ℂ} {x : ℝ} (hu : HasDerivAt u u' x) :
    HasDerivAt (fun y ↦ Complex.exp (u y)) (Complex.exp (u x) * u') x := by
  have hc := HasDerivAt.scomp x (Complex.hasDerivAt_exp (u x)) hu
  change HasDerivAt (fun y ↦ Complex.exp (u y)) _ x at hc
  exact hc.congr_deriv (by rw [smul_eq_mul, mul_comm])

private lemma hasDerivAt_ofReal_comp {u : ℝ → ℝ} {u' x : ℝ} (hu : HasDerivAt u u' x) :
    HasDerivAt (fun t ↦ (u t : ℂ)) (u' : ℂ) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hu ⊢
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hu).congr fun t ↦ by
    simp [Complex.real_smul]

private lemma hasDerivAt_re_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (f t).re) f'.re x := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  exact (Complex.continuous_re.continuousAt.tendsto.comp hf).congr fun t ↦ by simp

private lemma tendsto_exp_linear_atTop {c : ℝ} (hc : c < 0) (d : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.exp (c * x + d)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (((tendsto_const_mul_atBot_of_neg hc).mpr tendsto_id).atBot_add tendsto_const_nhds)

/-! ### 1. Non-Diverging Asymptotic Solutions & Exact Complex Oscillator -/

section NonDivergingAsymptotics

/-- Exponential decay of $e^{-2\Lambda(x)}$ along `IsSchwarzianGSystemComplexOn` on $(a, \infty)$
whenever $\mathrm{Re}(F_p(x)/p(x)) \ge \delta > 0$ on $[x_0, \infty)$. -/
theorem norm_exp_neg_two_mul_le_and_tendsto_zero {p q F_p Λ g : ℝ → ℂ} {a x₀ δ : ℝ}
    (hsys : IsSchwarzianGSystemComplexOn p q F_p Λ g (Ioi a))
    (hx₀ : a < x₀) (hδ : 0 < δ) (hre : ∀ x ≥ x₀, δ ≤ (F_p x / p x).re) :
    (∀ x ≥ x₀, ‖Complex.exp (-2 * Λ x)‖ ≤
      ‖Complex.exp (-2 * Λ x₀)‖ * Real.exp (-2 * δ * (x - x₀))) ∧
      Tendsto (fun x ↦ Complex.exp (-2 * Λ x)) atTop (𝓝 0) := by
  let ψ : ℝ → ℝ := fun t ↦ (Λ t).re - δ * t
  have hψ_d : ∀ t ≥ x₀, HasDerivAt ψ ((F_p t / p t).re - δ) t := fun t ht ↦ by
    obtain ⟨_, _, hΛ, _⟩ := (isSchwarzianGSystemComplexOn_iff.mp hsys) t (hx₀.trans_le ht)
    exact (hasDerivAt_re_comp hΛ).fun_sub (((hasDerivAt_id t).const_mul δ).congr_deriv (mul_one δ))
  have hmono : MonotoneOn ψ (Ici x₀) := monotoneOn_of_deriv_nonneg (convex_Ici x₀)
    (fun t ht ↦ (hψ_d t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hψ_d t (by rw [interior_Ici] at ht; exact ht.le)).differentiableAt
      |>.differentiableWithinAt)
    fun t ht ↦ by rw [interior_Ici] at ht; rw [(hψ_d t ht.le).deriv]; linarith [hre t ht.le]
  have hbound : ∀ x ≥ x₀, ‖Complex.exp (-2 * Λ x)‖ ≤
      ‖Complex.exp (-2 * Λ x₀)‖ * Real.exp (-2 * δ * (x - x₀)) := fun x hx ↦ by
    have hle : ψ x₀ ≤ ψ x := hmono (le_rfl : x₀ ∈ Ici x₀) hx hx
    simp only [Complex.norm_exp, ← Real.exp_add]
    rw [show (-2 * Λ x).re = -2 * (Λ x).re by simp, show (-2 * Λ x₀).re = -2 * (Λ x₀).re by simp]
    exact Real.exp_le_exp.mpr (by dsimp [ψ] at hle; linarith)
  refine ⟨hbound, tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ((eventually_ge_atTop x₀).mono hbound) ?_)⟩
  have hexp0 := (tendsto_exp_linear_atTop (by linarith : -2 * δ < 0) (2 * δ * x₀)).const_mul
    ‖Complex.exp (-2 * Λ x₀)‖
  rw [mul_zero] at hexp0; exact hexp0.congr fun x ↦ by congr 2; ring

/-- Complex asymptotic branch reversal: when $p(x) \to p_{\mathrm{lim}} \ne 0$ and
$F_p(x) \to F_{p,\mathrm{lim}}$ with $\mathrm{Re}(F_{p,\mathrm{lim}} / p_{\mathrm{lim}}) > 0$,
$e^{-2\Lambda(x)} \to 0$, $g(x) \to g_{\mathrm{lim}}$ with $g(x) \ne g_{\mathrm{lim}}$ eventually,
and $C_2 / C_1 = -g_{\mathrm{lim}}$ gives $F_p + e^{-2\Lambda}/(g - g_{\mathrm{lim}}) \to
-F_{p,\mathrm{lim}}$. -/
theorem schwarzianG_asymptotic_branch_reversal_complex {p q F_p Λ g : ℝ → ℂ}
    {pLim FpLim : ℂ} {a : ℝ} (hsys : IsSchwarzianGSystemComplexOn p q F_p Λ g (Ioi a))
    (hp : Tendsto p atTop (𝓝 pLim)) (hp_ne : pLim ≠ 0)
    (hFp : Tendsto F_p atTop (𝓝 FpLim)) (hre : 0 < (FpLim / pLim).re) :
    Tendsto (fun x ↦ Complex.exp (-2 * Λ x)) atTop (𝓝 0) ∧
      ∃ gLim : ℂ, Tendsto g atTop (𝓝 gLim) ∧ (∀ᶠ x in atTop, g x ≠ gLim) ∧
        Tendsto (schwarzianGSplitComplex F_p Λ g (-gLim)) atTop (𝓝 (-FpLim)) := by
  have hFp_ne : FpLim ≠ 0 := fun h0 ↦ by simp [h0] at hre
  set δ : ℝ := (FpLim / pLim).re / 2
  have hδ : 0 < δ := half_pos hre
  obtain ⟨x₀, hx₀_all⟩ := ((eventually_gt_atTop a).and
    (((Complex.continuous_re.continuousAt.tendsto.comp (hFp.div hp hp_ne)).eventually
      (eventually_gt_nhds (half_lt_self hre))).mono fun _ h ↦ h.le)).exists_forall_of_atTop
  have hx₀_gt : a < x₀ := (hx₀_all x₀ le_rfl).1
  have hx₀_re : ∀ x ≥ x₀, δ ≤ (F_p x / p x).re := fun x hx ↦ (hx₀_all x hx).2
  obtain ⟨_, hexp_zero⟩ := norm_exp_neg_two_mul_le_and_tendsto_zero hsys hx₀_gt hδ hx₀_re
  let E : ℝ → ℂ := fun t ↦ g t + (2 * FpLim)⁻¹ * Complex.exp (-2 * Λ t)
  have hw_eq : ∀ t, ‖Complex.exp (-2 * Λ t)‖ = Real.exp (-2 * (Λ t).re) := fun t ↦ by
    simp [Complex.norm_exp]
  have hE_d : ∀ t > a, HasDerivAt E
      (((FpLim - F_p t) / (FpLim * p t)) * Complex.exp (-2 * Λ t)) t := fun t ht ↦ by
    obtain ⟨_, _, hΛt, hgt⟩ := (isSchwarzianGSystemComplexOn_iff.mp hsys) t ht
    exact (hgt.fun_add ((hasDerivAt_complex_exp (hΛt.const_mul (-2))).const_mul
      (2 * FpLim)⁻¹)).congr_deriv (by field_simp; ring)
  have hw_d : ∀ t > a, HasDerivAt (fun s ↦ Real.exp (-2 * (Λ s).re))
      (-2 * (F_p t / p t).re * Real.exp (-2 * (Λ t).re)) t := fun t ht ↦ by
    obtain ⟨_, _, hΛt, _⟩ := (isSchwarzianGSystemComplexOn_iff.mp hsys) t ht
    exact (hasDerivAt_real_exp ((hasDerivAt_re_comp hΛt).const_mul (-2))).congr_deriv (by ring)
  have hfenc : ∀ {X η : ℝ}, x₀ ≤ X → 0 ≤ η →
      (∀ t ≥ X, ‖(FpLim - F_p t) / (FpLim * p t)‖ ≤ η) → ∀ {x y : ℝ}, X ≤ x → x ≤ y →
        ‖E y - E x‖ ≤ η / (2 * δ) * Real.exp (-2 * (Λ x).re) := by
    intro X η hX hη hbd_η x y hx hxy
    have hmem : ∀ {t : ℝ}, x ≤ t → a < t := fun ht ↦ hx₀_gt.trans_le (hX.trans (hx.trans ht))
    have hB_d : ∀ t, x ≤ t → HasDerivAt
        (fun s ↦ η / (2 * δ) * (Real.exp (-2 * (Λ x).re) - Real.exp (-2 * (Λ s).re)))
        (η / (2 * δ) * (2 * (F_p t / p t).re * Real.exp (-2 * (Λ t).re))) t := fun t ht ↦
      (((hasDerivAt_const t _).fun_sub (hw_d t (hmem ht))).const_mul (η / (2 * δ))).congr_deriv
        (by ring)
    refine (image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun t ↦ E t - E x)
      (fun t ht ↦ ((hE_d t (hmem ht.1)).sub_const _).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((hE_d t (hmem ht.1)).sub_const _).hasDerivWithinAt) (by simp)
      (fun t ht ↦ (hB_d t ht.1).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hB_d t ht.1).hasDerivWithinAt) (fun t ht ↦ ?_) (right_mem_Icc.mpr hxy)).trans
        (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (by positivity))
    rw [norm_mul, hw_eq]; have hw_pos := Real.exp_pos (-2 * (Λ t).re)
    calc ‖(FpLim - F_p t) / (FpLim * p t)‖ * Real.exp (-2 * (Λ t).re)
        ≤ η * Real.exp (-2 * (Λ t).re) :=
          mul_le_mul_of_nonneg_right (hbd_η t (hx.trans ht.1)) hw_pos.le
      _ = η / (2 * δ) * (2 * δ * Real.exp (-2 * (Λ t).re)) := by field_simp
      _ ≤ η / (2 * δ) * (2 * (F_p t / p t).re * Real.exp (-2 * (Λ t).re)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (by linarith [hx₀_re t (hX.trans (hx.trans ht.1))]) hw_pos.le) (by positivity)
  have hquot_zero : Tendsto (fun t ↦ ‖(FpLim - F_p t) / (FpLim * p t)‖) atTop (𝓝 0) := by
    have hq := (((tendsto_const_nhds (x := FpLim)).sub hFp).div
      ((tendsto_const_nhds (x := FpLim)).mul hp) (mul_ne_zero hFp_ne hp_ne)).norm
    rw [sub_self, zero_div, norm_zero] at hq; exact hq.congr fun _ ↦ rfl
  obtain ⟨X₀, hX₀⟩ := ((eventually_ge_atTop x₀).and
    (hquot_zero.eventually (eventually_lt_nhds zero_lt_one))).exists_forall_of_atTop
  have hcauchy : CauchySeq E := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have hn := hexp_zero.norm.const_mul (1 / (2 * δ)); rw [norm_zero, mul_zero] at hn
    obtain ⟨N, hN⟩ := ((eventually_ge_atTop X₀).and
      ((hn.congr fun t ↦ by rw [hw_eq]).eventually
        (eventually_lt_nhds (half_pos hε)))).exists_forall_of_atTop
    refine ⟨N, fun m hm n hn' ↦ ?_⟩
    have hmN := hfenc (hX₀ X₀ le_rfl).1 zero_le_one (fun t ht ↦ (hX₀ t ht).2.le) (hN N le_rfl).1 hm
    have hnN := hfenc (hX₀ X₀ le_rfl).1 zero_le_one (fun t ht ↦ (hX₀ t ht).2.le) (hN N le_rfl).1 hn'
    rw [dist_eq_norm, show E m - E n = (E m - E N) - (E n - E N) by abel]
    exact (norm_sub_le _ _).trans_lt (by linarith [(hN N le_rfl).2])
  obtain ⟨gLim, hgLim_E⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hg_lim : Tendsto g atTop (𝓝 gLim) := by
    simpa [E] using hgLim_E.sub (hexp_zero.const_mul (2 * FpLim)⁻¹)
  have hinv_diff : Tendsto (fun x ↦ (g x - gLim) / Complex.exp (-2 * Λ x) + (2 * FpLim)⁻¹)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨X, hX⟩ := ((eventually_ge_atTop x₀).and
      (hquot_zero.eventually (eventually_lt_nhds (mul_pos hε hδ)))).exists_forall_of_atTop
    refine (eventually_ge_atTop X).mono fun x hx ↦ ?_
    have hle := le_of_tendsto (hgLim_E.sub (tendsto_const_nhds (x := E x))).norm
      ((eventually_ge_atTop x).mono fun y hy ↦ hfenc (hX X le_rfl).1 (mul_pos hε hδ).le
        (fun t ht ↦ (hX t ht).2.le) hx hy)
    have hnum : ‖(g x - gLim) + (2 * FpLim)⁻¹ * Complex.exp (-2 * Λ x)‖ = ‖gLim - E x‖ := by
      rw [← norm_neg]; dsimp [E]; abel_nf
    have hw_pos := Real.exp_pos (-2 * (Λ x).re)
    rw [dist_zero_right, show (g x - gLim) / Complex.exp (-2 * Λ x) + (2 * FpLim)⁻¹ =
      ((g x - gLim) + (2 * FpLim)⁻¹ * Complex.exp (-2 * Λ x)) / Complex.exp (-2 * Λ x) by
      have := Complex.exp_ne_zero (-2 * Λ x); field_simp, norm_div, hnum, hw_eq]
    exact (div_le_div_of_nonneg_right hle hw_pos.le).trans_lt
      (by rw [show ε * δ / (2 * δ) * Real.exp (-2 * (Λ x).re) / Real.exp (-2 * (Λ x).re) = ε / 2 by
        have := hw_pos.ne'; have := hδ.ne'; field_simp]; exact half_lt_self hε)
  have hinv_lim : Tendsto (fun x ↦ (g x - gLim) / Complex.exp (-2 * Λ x))
      atTop (𝓝 (-(2 * FpLim)⁻¹)) := by
    simpa using hinv_diff.sub (tendsto_const_nhds (x := (2 * FpLim)⁻¹))
  have hinv_ne : -(2 * FpLim)⁻¹ ≠ 0 :=
    neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero hFp_ne))
  have hrec := hinv_lim.inv₀ hinv_ne; rw [inv_neg, inv_inv, ← neg_mul] at hrec
  refine ⟨hexp_zero, gLim, hg_lim,
    (hinv_lim.eventually_ne hinv_ne).mono fun x hx hc ↦ hx (by simp [hc]), ?_⟩
  have hsum := hFp.add (hrec.congr fun x ↦ inv_div _ _)
  rw [show FpLim + -2 * FpLim = -FpLim by ring] at hsum
  exact hsum.congr fun x ↦ by simp [schwarzianGSplitComplex_apply, sub_eq_add_neg]

/-- Unbundled complex asymptotic branch reversal when $g(x) \to g_{\mathrm{lim}}$ is given. -/
theorem tendsto_schwarzianGSplitComplex_neg_atTop {p q F_p Λ g : ℝ → ℂ} {pLim FpLim gLim : ℂ}
    {a : ℝ} (hsys : IsSchwarzianGSystemComplexOn p q F_p Λ g (Ioi a))
    (hp : Tendsto p atTop (𝓝 pLim)) (hp_ne : pLim ≠ 0) (hFp : Tendsto F_p atTop (𝓝 FpLim))
    (hre : 0 < (FpLim / pLim).re) (hg : Tendsto g atTop (𝓝 gLim)) :
    (∀ᶠ x in atTop, g x ≠ gLim) ∧
      Tendsto (schwarzianGSplitComplex F_p Λ g (-gLim)) atTop (𝓝 (-FpLim)) := by
  obtain ⟨_, gLim', hg', hne, hsplit⟩ :=
    schwarzianG_asymptotic_branch_reversal_complex hsys hp hp_ne hFp hre
  rw [← tendsto_nhds_unique hg hg'] at hne hsplit
  exact ⟨hne, hsplit⟩

/-- Real-valued asymptotic branch reversal when $F_{p,\mathrm{lim}} / p_{\mathrm{lim}} > 0$. -/
theorem schwarzianG_asymptotic_branch_reversal_real {p q F_p Λ g : ℝ → ℝ} {pLim FpLim : ℝ} {a : ℝ}
    (hsys : IsSchwarzianGSystemRealOn p q F_p Λ g (Ioi a))
    (hp : Tendsto p atTop (𝓝 pLim)) (hp_ne : pLim ≠ 0)
    (hFp : Tendsto F_p atTop (𝓝 FpLim)) (hpos : 0 < FpLim / pLim) :
    Tendsto (fun x ↦ Real.exp (-2 * Λ x)) atTop (𝓝 0) ∧
      ∃ gLim : ℝ, Tendsto g atTop (𝓝 gLim) ∧ (∀ᶠ x in atTop, g x ≠ gLim) ∧
        Tendsto (schwarzianGSplitReal F_p Λ g (-gLim)) atTop (𝓝 (-FpLim)) := by
  have hsys_c : IsSchwarzianGSystemComplexOn (fun x ↦ (p x : ℂ)) (fun x ↦ (q x : ℂ))
      (fun x ↦ (F_p x : ℂ)) (fun x ↦ (Λ x : ℂ)) (fun x ↦ (g x : ℂ)) (Ioi a) := by
    rw [isSchwarzianGSystemComplexOn_iff]; intro x hx
    obtain ⟨hpx, hdFp, hdΛ, hdg⟩ := (isSchwarzianGSystemRealOn_iff.mp hsys) x hx
    exact ⟨Complex.ofReal_ne_zero.mpr hpx, by simpa using hasDerivAt_ofReal_comp hdFp,
      by simpa using hasDerivAt_ofReal_comp hdΛ,
      by simpa [Complex.ofReal_exp] using hasDerivAt_ofReal_comp hdg⟩
  obtain ⟨hexp_c, gLim_c, hg_c, hne_c, hsplit_c⟩ := schwarzianG_asymptotic_branch_reversal_complex
    hsys_c (Complex.continuous_ofReal.continuousAt.tendsto.comp hp)
    (Complex.ofReal_ne_zero.mpr hp_ne) (Complex.continuous_ofReal.continuousAt.tendsto.comp hFp)
    (by simpa [← Complex.ofReal_div] using hpos)
  have hg_im : gLim_c.im = 0 := tendsto_nhds_unique
    ((Complex.continuous_im.continuousAt.tendsto.comp hg_c).congr fun x ↦ Complex.ofReal_im (g x))
    tendsto_const_nhds
  have hg_eq : (gLim_c.re : ℂ) = gLim_c := Complex.ext rfl hg_im.symm
  refine ⟨(Complex.continuous_re.continuousAt.tendsto.comp hexp_c).congr
      (fun x ↦ by rw [Function.comp_apply, show (-2 * (Λ x : ℂ)) = ((-2 * Λ x : ℝ) : ℂ) by
        push_cast; ring, Complex.exp_ofReal_re]),
    gLim_c.re, (Complex.continuous_re.continuousAt.tendsto.comp hg_c).congr (fun _ ↦ rfl),
    hne_c.mono fun x hx hc ↦ hx (by rw [← hg_eq, hc]), ?_⟩
  have hre_split := Complex.continuous_re.continuousAt.tendsto.comp hsplit_c
  rw [Complex.neg_re, Complex.ofReal_re] at hre_split
  refine hre_split.congr fun x ↦ ?_
  dsimp only [Function.comp_apply]; rw [show (-gLim_c : ℂ) = -(gLim_c.re : ℂ) by rw [hg_eq]]
  have hcast : schwarzianGSplitComplex (fun y ↦ (F_p y : ℂ)) (fun y ↦ (Λ y : ℂ))
      (fun y ↦ (g y : ℂ)) (-(gLim_c.re : ℂ)) x =
      (schwarzianGSplitReal F_p Λ g (-gLim_c.re) x : ℂ) := by
    simp [schwarzianGSplitComplex_apply, schwarzianGSplitReal_apply]
  rw [hcast, Complex.ofReal_re]

/-- Branch-cut-free logarithmic amplitude $\Lambda(x)$ for the complex oscillator. -/
def complexOscillatorLambda (κ D₁ D₂ : ℂ) (x : ℝ) : ℂ :=
  -Complex.log D₂ / 2 - Complex.I * (κ * (x : ℂ) + D₁) +
    Complex.log ((1 + Complex.exp (2 * Complex.I * (κ * (x : ℂ) + D₁))) / 2)

/-- Definitional formula for `complexOscillatorLambda`. -/
theorem complexOscillatorLambda_def (κ D₁ D₂ : ℂ) : complexOscillatorLambda κ D₁ D₂ = fun x : ℝ ↦
    -Complex.log D₂ / 2 - Complex.I * (κ * (x : ℂ) + D₁) +
      Complex.log ((1 + Complex.exp (2 * Complex.I * (κ * (x : ℂ) + D₁))) / 2) := by rfl

/-- Pointwise evaluation of `complexOscillatorLambda`. -/
@[simp] theorem complexOscillatorLambda_apply (κ D₁ D₂ : ℂ) (x : ℝ) :
    complexOscillatorLambda κ D₁ D₂ x = -Complex.log D₂ / 2 - Complex.I * (κ * (x : ℂ) + D₁) +
      Complex.log ((1 + Complex.exp (2 * Complex.I * (κ * (x : ℂ) + D₁))) / 2) := by rfl

private lemma cos_sin_exp_identities (z : ℂ) :
    Complex.cos z = Complex.exp (-Complex.I * z) * ((1 + Complex.exp (2 * Complex.I * z)) / 2) ∧
      Complex.sin z =
        Complex.exp (-Complex.I * z) * ((1 - Complex.exp (2 * Complex.I * z)) * Complex.I / 2) := by
  have h1 := Complex.exp_mul_I z; have h2 := Complex.exp_mul_I (-z)
  rw [neg_mul, Complex.cos_neg, Complex.sin_neg,
    show Complex.exp (-(z * Complex.I)) = Complex.exp (-Complex.I * z) by congr 1; ring] at h2
  rw [show Complex.exp (z * Complex.I) =
      Complex.exp (-Complex.I * z) * Complex.exp (2 * Complex.I * z) by
    rw [← Complex.exp_add]; congr 1; ring] at h1
  exact ⟨by linear_combination -(h1 + h2) / 2,
    by linear_combination -((h1 - h2) * (-Complex.I / 2) - Complex.sin z * Complex.I_sq)⟩

private lemma upper_half_plane_cos_and_tan {z : ℂ} (hz : 0 < z.im) :
    (1 + Complex.exp (2 * Complex.I * z)) / 2 ∈ Complex.slitPlane ∧ Complex.cos z ≠ 0 ∧
      Complex.tan z = (1 - Complex.exp (2 * Complex.I * z)) * Complex.I /
        (1 + Complex.exp (2 * Complex.I * z)) := by
  have hnorm : ‖Complex.exp (2 * Complex.I * z)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]; simp; linarith
  have hre_gt := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hnorm)).1
  have hslit : (1 + Complex.exp (2 * Complex.I * z)) / 2 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have h1_ne : 1 + Complex.exp (2 * Complex.I * z) ≠ 0 := fun h0 ↦ by simp [h0] at hslit
  obtain ⟨hcos_eq, hsin_eq⟩ := cos_sin_exp_identities z
  refine ⟨hslit, ?_, ?_⟩
  · rw [hcos_eq]; exact mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero h1_ne two_ne_zero)
  · rw [Complex.tan_eq_sin_div_cos, hsin_eq, hcos_eq]
    have := Complex.exp_ne_zero (-Complex.I * z); field_simp

/-- Three-parameter general solution of the constant-frequency complex oscillator ($p = 1$,
$q = \kappa^2$, $\mathrm{Im}\,\kappa > 0$, $D_2 \ne 0$) on $(-D_1.\mathrm{im}/\kappa.\mathrm{im},
\infty)$ giving $g(x) \to D_2 i / \kappa + D_3$ and $F = i\kappa$ identically. -/
theorem complexOscillator_general_solution {κ D₁ D₂ D₃ : ℂ} (hκ : 0 < κ.im) (hD₂ : D₂ ≠ 0) :
    (∀ x ∈ Ioi (-D₁.im / κ.im), Complex.cos (κ * (x : ℂ) + D₁) ≠ 0 ∧
      Complex.exp (-2 * complexOscillatorLambda κ D₁ D₂ x) =
        D₂ / Complex.cos (κ * (x : ℂ) + D₁) ^ 2) ∧
      IsSchwarzianGSystemComplexOn (fun _ ↦ 1) (fun _ ↦ κ ^ 2)
        (fun x : ℝ ↦ -κ * Complex.tan (κ * (x : ℂ) + D₁)) (complexOscillatorLambda κ D₁ D₂)
        (fun x : ℝ ↦ D₂ * Complex.tan (κ * (x : ℂ) + D₁) / κ + D₃) (Ioi (-D₁.im / κ.im)) ∧
      Tendsto (fun x : ℝ ↦ D₂ * Complex.tan (κ * (x : ℂ) + D₁) / κ + D₃)
        atTop (𝓝 (D₂ * Complex.I / κ + D₃)) ∧
      ∀ x ∈ Ioi (-D₁.im / κ.im),
        D₂ * Complex.tan (κ * (x : ℂ) + D₁) / κ + D₃ ≠ D₂ * Complex.I / κ + D₃ ∧
          schwarzianGSplitComplex (fun y : ℝ ↦ -κ * Complex.tan (κ * (y : ℂ) + D₁))
            (complexOscillatorLambda κ D₁ D₂)
            (fun y : ℝ ↦ D₂ * Complex.tan (κ * (y : ℂ) + D₁) / κ + D₃)
            (-(D₂ * Complex.I / κ + D₃)) x = Complex.I * κ := by
  have hκ_ne : κ ≠ 0 := fun h0 ↦ by simp [h0] at hκ
  have him_pos : ∀ x ∈ Ioi (-D₁.im / κ.im), 0 < (κ * (x : ℂ) + D₁).im := fun x hx ↦ by
    have hlt := (div_lt_iff₀ hκ).mp hx; simp; linarith
  have hexp_lam : ∀ x ∈ Ioi (-D₁.im / κ.im), Complex.cos (κ * (x : ℂ) + D₁) ≠ 0 ∧
      Complex.exp (-2 * complexOscillatorLambda κ D₁ D₂ x) =
        D₂ / Complex.cos (κ * (x : ℂ) + D₁) ^ 2 := fun x hx ↦ by
    let z : ℂ := κ * (x : ℂ) + D₁
    obtain ⟨hslit, hcos_ne, _⟩ := upper_half_plane_cos_and_tan (him_pos x hx)
    let w : ℂ := (1 + Complex.exp (2 * Complex.I * z)) / 2
    have hcos_w : Complex.exp (-Complex.I * z + Complex.log w) = Complex.cos z := by
      rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hslit),
        (cos_sin_exp_identities z).1]
    refine ⟨hcos_ne, ?_⟩
    rw [show -2 * complexOscillatorLambda κ D₁ D₂ x =
        Complex.log D₂ - ((-Complex.I * z + Complex.log w) + (-Complex.I * z + Complex.log w)) by
      simp only [complexOscillatorLambda_apply, z, w]; ring,
      Complex.exp_sub, Complex.exp_log hD₂, Complex.exp_add, hcos_w, sq]
  have hlin_d : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ κ * (t : ℂ) + D₁) κ x := fun x ↦ by
    simpa [mul_one] using ((hasDerivAt_ofReal_comp (hasDerivAt_id x)).const_mul κ).add_const D₁
  have hsys : IsSchwarzianGSystemComplexOn (fun _ ↦ 1) (fun _ ↦ κ ^ 2)
      (fun x : ℝ ↦ -κ * Complex.tan (κ * (x : ℂ) + D₁)) (complexOscillatorLambda κ D₁ D₂)
      (fun x : ℝ ↦ D₂ * Complex.tan (κ * (x : ℂ) + D₁) / κ + D₃) (Ioi (-D₁.im / κ.im)) := by
    rw [isSchwarzianGSystemComplexOn_iff]; intro x hx
    obtain ⟨hslit, hcos_ne, htan_eq⟩ := upper_half_plane_cos_and_tan (him_pos x hx)
    have htan_d : HasDerivAt (fun t : ℝ ↦ Complex.tan (κ * (t : ℂ) + D₁))
        (κ / Complex.cos (κ * (x : ℂ) + D₁) ^ 2) x := by
      have hc := HasDerivAt.scomp x (Complex.hasDerivAt_tan hcos_ne) (hlin_d x)
      change HasDerivAt (fun t : ℝ ↦ Complex.tan (κ * (t : ℂ) + D₁)) _ x at hc
      exact hc.congr_deriv (by rw [smul_eq_mul]; ring)
    refine ⟨one_ne_zero, (htan_d.const_mul (-κ)).congr_deriv ?_, ?_,
      (((htan_d.const_mul D₂).div_const κ).add_const D₃).congr_deriv
        (by rw [(hexp_lam x hx).2, div_one]; field_simp)⟩
    · rw [div_one, Complex.tan_eq_sin_div_cos]; field_simp
      linear_combination Complex.cos_sq_add_sin_sq (κ * (x : ℂ) + D₁)
    · have hexp2_d := hasDerivAt_complex_exp ((hlin_d x).const_mul (2 * Complex.I))
      have hsum := ((hasDerivAt_const x (-Complex.log D₂ / 2)).fun_sub
        ((hlin_d x).const_mul Complex.I)).fun_add (HasDerivAt.scomp x (Complex.hasDerivAt_log hslit)
          ((hexp2_d.const_add 1).div_const 2))
      change HasDerivAt (complexOscillatorLambda κ D₁ D₂) _ x at hsum
      refine hsum.congr_deriv ?_
      simp only [smul_eq_mul, inv_div, div_one, zero_sub]; rw [htan_eq]
      set E : ℂ := Complex.exp (2 * Complex.I * (κ * (x : ℂ) + D₁))
      have h1_ne : 1 + E ≠ 0 := fun h0 ↦ by simp [E, h0] at hslit
      field_simp; ring
  have hexp2_zero : Tendsto (fun x : ℝ ↦ Complex.exp (2 * Complex.I * (κ * (x : ℂ) + D₁)))
      atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <|
    (tendsto_exp_linear_atTop (by linarith : -2 * κ.im < 0) (-2 * D₁.im)).congr fun x ↦ by
      rw [Complex.norm_exp]; congr 1; simp; ring
  have htan_lim : Tendsto (fun x : ℝ ↦ Complex.tan (κ * (x : ℂ) + D₁)) atTop (𝓝 Complex.I) := by
    have hrat := (((tendsto_const_nhds (x := (1 : ℂ))).sub hexp2_zero).mul
      (tendsto_const_nhds (x := Complex.I))).div
        ((tendsto_const_nhds (x := (1 : ℂ))).add hexp2_zero) (by norm_num)
    simp only [sub_zero, one_mul, add_zero, div_one] at hrat
    exact hrat.congr' ((eventually_gt_atTop (-D₁.im / κ.im)).mono fun x hx ↦
      (upper_half_plane_cos_and_tan (him_pos x hx)).2.2.symm)
  refine ⟨hexp_lam, hsys, ((htan_lim.const_mul D₂).div_const κ).add tendsto_const_nhds,
    fun x hx ↦ ?_⟩
  obtain ⟨hcos_ne, hexp_eq⟩ := hexp_lam x hx
  rw [schwarzianGSplitComplex_apply, hexp_eq]
  set z : ℂ := κ * (x : ℂ) + D₁
  have hden_ne : D₂ * Complex.tan z / κ + D₃ + -(D₂ * Complex.I / κ + D₃) ≠ 0 := by
    rw [show D₂ * Complex.tan z / κ + D₃ + -(D₂ * Complex.I / κ + D₃) =
        D₂ * (-Complex.I * Complex.exp (z * Complex.I)) / (κ * Complex.cos z) by
      rw [Complex.tan_eq_sin_div_cos, Complex.exp_mul_I]; field_simp
      linear_combination D₂ * Complex.sin z * Complex.I_sq]
    exact div_ne_zero (mul_ne_zero hD₂ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.exp_ne_zero _))) (mul_ne_zero hκ_ne hcos_ne)
  refine ⟨fun heq ↦ hden_ne (by rw [show z = κ * (x : ℂ) + D₁ from rfl, heq, add_neg_cancel]), ?_⟩
  rw [add_comm (-κ * Complex.tan z), ← eq_sub_iff_add_eq, div_eq_iff hden_ne,
    Complex.tan_eq_sin_div_cos]; field_simp
  linear_combination -D₂ * Complex.cos_sq_add_sin_sq z + D₂ * Complex.cos z ^ 2 * Complex.I_sq

/-- Particular solution of the constant-frequency complex oscillator ($D_1 = 0, D_2 = 1, D_3 = 0$,
$\mathrm{Im}\,\kappa > 0$) on $(0, \infty)$. -/
theorem complexOscillator_particular_solution {κ : ℂ} (hκ : 0 < κ.im) :
    (∀ x : ℝ, 0 < x → Complex.cos (κ * (x : ℂ)) ≠ 0) ∧
      IsSchwarzianGSystemComplexOn (fun _ ↦ 1) (fun _ ↦ κ ^ 2)
        (fun x : ℝ ↦ -κ * Complex.tan (κ * (x : ℂ))) (complexOscillatorLambda κ 0 1)
        (fun x : ℝ ↦ Complex.tan (κ * (x : ℂ)) / κ) (Ioi 0) ∧
      Tendsto (fun x : ℝ ↦ Complex.tan (κ * (x : ℂ)) / κ) atTop (𝓝 (Complex.I / κ)) ∧
      ∀ x : ℝ, 0 < x → Complex.tan (κ * (x : ℂ)) / κ ≠ Complex.I / κ ∧
        -κ * Complex.tan (κ * (x : ℂ)) +
          (1 / Complex.cos (κ * (x : ℂ)) ^ 2) / (Complex.tan (κ * (x : ℂ)) / κ - Complex.I / κ) =
            Complex.I * κ := by
  have hgen := complexOscillator_general_solution (D₁ := 0) (D₂ := 1) (D₃ := 0) hκ one_ne_zero
  simp only [Complex.zero_im, neg_zero, zero_div, add_zero, one_mul] at hgen
  obtain ⟨hcos, hsys, hlim, hsplit⟩ := hgen
  refine ⟨fun x hx ↦ (hcos x hx).1, hsys, hlim, fun x hx ↦ ⟨(hsplit x hx).1, ?_⟩⟩
  have hs := (hsplit x hx).2; rw [schwarzianGSplitComplex_apply, (hcos x hx).2] at hs
  simpa [sub_eq_add_neg] using hs

/-- Eigenfunction dichotomy for the constant-frequency complex oscillator ($\mathrm{Im}\,\kappa >
0$): $f(x) = e^{i\kappa x}$ solves $f'' + \kappa^2 f = 0$ on $\mathbb{R}$, has minimalist ratio
$i\kappa$, and decays to $0$ at $+\infty$, whereas $\|\cos(\kappa x)\| \to +\infty$. -/
theorem complexOscillator_eigenfunction_dichotomy {κ : ℂ} (hκ : 0 < κ.im) :
    IsGenSturmLiouvilleOn (fun _ : ℝ ↦ (1 : ℂ)) (fun _ ↦ κ ^ 2)
        (fun x : ℝ ↦ Complex.exp (Complex.I * κ * (x : ℂ))) univ ∧
      (∀ x : ℝ, minimalistRatio (fun _ : ℝ ↦ (1 : ℂ))
        (fun y : ℝ ↦ Complex.exp (Complex.I * κ * (y : ℂ))) x = Complex.I * κ) ∧
      Tendsto (fun x : ℝ ↦ Complex.exp (Complex.I * κ * (x : ℂ))) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ ‖Complex.cos (κ * (x : ℂ))‖) atTop atTop := by
  let f : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * κ * (x : ℂ))
  have hdf : ∀ x : ℝ, HasDerivAt f (Complex.I * κ * f x) x := fun x ↦
    (hasDerivAt_complex_exp ((hasDerivAt_ofReal_comp (hasDerivAt_id x)).const_mul
      (Complex.I * κ))).congr_deriv (by dsimp [f]; ring)
  refine ⟨isGenSturmLiouvilleOn_iff.mpr fun x _ ↦ ⟨one_ne_zero, (hdf x).differentiableAt, ?_⟩,
    fun x ↦ by rw [minimalistRatio_apply, one_mul, (hdf x).deriv,
      mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)],
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      (tendsto_exp_linear_atTop (by linarith : -κ.im < 0) 0).congr (fun _ ↦ by
        simp [Complex.norm_exp]), ?_⟩
  · rw [show (fun y : ℝ ↦ (1 : ℂ) * deriv f y) = fun y ↦ Complex.I * κ * f y by
      ext y; rw [one_mul, (hdf y).deriv]]
    exact ((hdf x).const_mul (Complex.I * κ)).congr_deriv
      (by linear_combination κ ^ 2 * f x * Complex.I_sq)
  · refine tendsto_atTop_mono (fun x : ℝ ↦ show
        (Real.exp (κ.im * x) - Real.exp (-κ.im * x + 0)) / 2 ≤
          ‖Complex.cos (κ * (x : ℂ))‖ from ?_)
      (((Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hκ).mpr tendsto_id)).atTop_add
        (tendsto_exp_linear_atTop (by linarith : -κ.im < 0) 0).neg).atTop_div_const two_pos)
    rw [add_zero, show Complex.cos (κ * (x : ℂ)) = (Complex.exp (-Complex.I * (κ * (x : ℂ))) +
        Complex.exp (Complex.I * (κ * (x : ℂ)))) / 2 by
      rw [(cos_sin_exp_identities (κ * (x : ℂ))).1, ← mul_div_assoc, mul_add, mul_one,
        ← Complex.exp_add, show -Complex.I * (κ * (x : ℂ)) + 2 * Complex.I * (κ * (x : ℂ)) =
          Complex.I * (κ * (x : ℂ)) by ring], norm_div, Complex.norm_ofNat]
    have htri := norm_sub_norm_le (Complex.exp (-Complex.I * (κ * (x : ℂ))))
      (-Complex.exp (Complex.I * (κ * (x : ℂ))))
    simp only [sub_neg_eq_add, norm_neg, Complex.norm_exp] at htri
    rw [show (-Complex.I * (κ * (x : ℂ))).re = κ.im * x by simp,
      show (Complex.I * (κ * (x : ℂ))).re = -κ.im * x by simp] at htri
    linarith

/-- Complex-exponential two-part decomposition of `schwarzianPhiSplitComplex`. -/
theorem schwarzianPhiSplitComplex_eq_exp_split {ι : Type*} (F₁ F₂ Φ : ι → ℂ) (C : ℂ) (x : ι)
    (hsin : Complex.sin ((Φ x + C) / 2) ≠ 0) :
    Complex.exp (Complex.I * (Φ x + C)) ≠ 1 ∧ schwarzianPhiSplitComplex F₁ F₂ Φ C x =
      (F₁ x + Complex.I * F₂ x) +
        2 * Complex.I * F₂ x / (Complex.exp (Complex.I * (Φ x + C)) - 1) := by
  set w : ℂ := (Φ x + C) / 2
  have hw2 : Complex.I * (Φ x + C) = 2 * Complex.I * w := by simp [w]; ring
  obtain ⟨hc_eq, hs_eq⟩ := cos_sin_exp_identities w
  have hexp_ne : Complex.exp (2 * Complex.I * w) - 1 ≠ 0 := fun h0 ↦
    hsin (by rw [hs_eq, sub_eq_zero.mp h0]; ring)
  refine ⟨fun h1 ↦ hexp_ne (by rw [← hw2, h1, sub_self]), ?_⟩
  suffices hpart : 2 * Complex.I * F₂ x / (Complex.exp (2 * Complex.I * w) - 1) =
      F₂ x * Complex.cot w - Complex.I * F₂ x by
    rw [schwarzianPhiSplitComplex_apply, hw2, show (Φ x + C) / 2 = w from rfl, hpart]; ring
  rw [div_eq_iff hexp_ne, Complex.cot_eq_cos_div_sin, hc_eq, hs_eq]
  have hew_ne := Complex.exp_ne_zero (-Complex.I * w)
  have h1mw_ne : 1 - Complex.exp (2 * Complex.I * w) ≠ 0 :=
    fun h0 ↦ hexp_ne (by linear_combination -h0)
  have hI_ne := Complex.I_ne_zero; field_simp
  linear_combination F₂ x * (1 - Complex.exp (2 * Complex.I * w)) *
    (1 + Complex.exp (2 * Complex.I * w)) * Complex.I_sq

/-- Both complex combinations $F_1 + i F_2$ and $F_1 - i F_2$ satisfy `IsMinimalistRiccatiOn`
whenever $(F_1, F_2, \Phi)$ solves `IsSchwarzianPhiSystemOn`. -/
theorem isMinimalistRiccatiOn_add_I_mul_and_sub_I_mul
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {p q F₁ F₂ Φ : 𝕜 → ℂ} {S : Set 𝕜} (hsys : IsSchwarzianPhiSystemOn p q F₁ F₂ Φ S) :
    IsMinimalistRiccatiOn p q (fun x ↦ F₁ x + Complex.I * F₂ x) S ∧
      IsMinimalistRiccatiOn p q (fun x ↦ F₁ x - Complex.I * F₂ x) S := by
  rw [isMinimalistRiccatiOn_iff, isMinimalistRiccatiOn_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
    obtain ⟨hp, hd1, hd2, _⟩ := (isSchwarzianPhiSystemOn_iff.mp hsys) x hx
  · exact ⟨hp, (hd1.fun_add (hd2.const_mul Complex.I)).congr_deriv
      (by field_simp; linear_combination F₂ x ^ 2 * Complex.I_sq)⟩
  · exact ⟨hp, (hd1.fun_sub (hd2.const_mul Complex.I)).congr_deriv
      (by field_simp; linear_combination F₂ x ^ 2 * Complex.I_sq)⟩

/-- Asymptotic $\Phi$-ansatz branch reversal for the complex oscillator ($\mathrm{Im}\,\kappa > 0$,
$D \ne 0$) when $D_0 + C = 0$. -/
theorem tendsto_schwarzianPhiSplitComplex_asymptotic_oscillator {κ D D₀ C : ℂ}
    (hκ : 0 < κ.im) (hD : D ≠ 0) (hC : D₀ + C = 0) :
    (∀ᶠ x : ℝ in atTop,
      Complex.sin ((D * Complex.exp (2 * Complex.I * κ * (x : ℂ)) + D₀ + C) / 2) ≠ 0) ∧
      Tendsto (schwarzianPhiSplitComplex (fun _ : ℝ ↦ -Complex.I * κ)
        (fun x : ℝ ↦ Complex.I * κ * D * Complex.exp (2 * Complex.I * κ * (x : ℂ)))
        (fun x : ℝ ↦ D * Complex.exp (2 * Complex.I * κ * (x : ℂ)) + D₀) C)
        atTop (𝓝 (Complex.I * κ)) := by
  let w : ℝ → ℂ := fun x ↦ D * Complex.exp (2 * Complex.I * κ * (x : ℂ)) / 2
  have hw_zero : Tendsto w atTop (𝓝 0) := by
    have hb := (tendsto_exp_linear_atTop (by linarith : -2 * κ.im < 0) 0).const_mul (‖D‖ / 2)
    rw [mul_zero] at hb; refine tendsto_zero_iff_norm_tendsto_zero.mpr (hb.congr fun x ↦ ?_)
    simp only [w, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_exp, add_zero]
    rw [show (2 * Complex.I * κ * (x : ℂ)).re = -2 * κ.im * x by simp]; ring
  have hw_nhdsNE : Tendsto w atTop (𝓝[≠] (0 : ℂ)) := tendsto_nhdsWithin_iff.mpr
    ⟨hw_zero, Eventually.of_forall fun _ ↦
      div_ne_zero (mul_ne_zero hD (Complex.exp_ne_zero _)) two_ne_zero⟩
  have hzcot : Tendsto (fun z : ℂ ↦ z * Complex.cot z) (𝓝[≠] 0) (𝓝 1) := by
    have hsin : Tendsto (fun z : ℂ ↦ Complex.sin z / z) (𝓝[≠] 0) (𝓝 1) :=
      ((hasDerivAt_iff_tendsto_slope.mp (Complex.hasDerivAt_sin 0)).congr fun z ↦ by
        simp [slope_def_field, div_eq_inv_mul]).trans_eq (by rw [Complex.cos_zero])
    have hprod := (hsin.inv₀ one_ne_zero).mul
      (Complex.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [Complex.cos_zero, inv_one, one_mul] at hprod
    exact hprod.congr fun z ↦ by rw [Complex.cot_eq_cos_div_sin, inv_div]; ring
  have hwcot : Tendsto (fun x : ℝ ↦ w x * Complex.cot (w x)) atTop (𝓝 1) := hzcot.comp hw_nhdsNE
  have hsin_ne : ∀ᶠ x : ℝ in atTop,
      Complex.sin ((D * Complex.exp (2 * Complex.I * κ * (x : ℂ)) + D₀ + C) / 2) ≠ 0 :=
    (hwcot.eventually_ne one_ne_zero).mono fun x hx hs0 ↦ hx <| by
      rw [add_assoc _ D₀ C, hC, add_zero] at hs0
      simp [Complex.cot_eq_cos_div_sin, w, hs0]
  have hlim := (tendsto_const_nhds (x := -Complex.I * κ)).add (hwcot.const_mul (2 * Complex.I * κ))
  rw [mul_one, show -Complex.I * κ + 2 * Complex.I * κ = Complex.I * κ by ring] at hlim
  exact ⟨hsin_ne, hlim.congr fun x ↦ by
    simp only [schwarzianPhiSplitComplex_apply, add_assoc _ D₀ C, hC, add_zero, w]; ring⟩

/-- Exact cotangent general solution of $\{\tan((\Phi + D_3)/2), x\} = 2\kappa^2$ when
$\cot((\Phi + D_3)/2) = D_2 \cot(\kappa y + D_1)$ near $x$ away from poles of $\cot$ and $\tan$. -/
theorem curveSchwarzian_tan_half_of_cot_relation {Φ : ℝ → ℂ} {κ D₁ D₂ D₃ : ℂ} {x : ℝ}
    (hκ : κ ≠ 0) (hD₂ : D₂ ≠ 0) (hsin : Complex.sin (κ * (x : ℂ) + D₁) ≠ 0)
    (hcos : Complex.cos (κ * (x : ℂ) + D₁) ≠ 0)
    (hcot : (fun y : ℝ ↦ Complex.cot ((Φ y + D₃) / 2)) =ᶠ[𝓝 x]
      fun y : ℝ ↦ D₂ * Complex.cot (κ * (y : ℂ) + D₁)) :
    (∀ᶠ y in 𝓝 x, Complex.sin ((Φ y + D₃) / 2) ≠ 0 ∧ Complex.cos ((Φ y + D₃) / 2) ≠ 0) ∧
      ODE.curveSchwarzian (fun y : ℝ ↦ Complex.tan ((Φ y + D₃) / 2)) x = 2 * κ ^ 2 := by
  let G₁ : ℝ → ℂ := fun t ↦ D₂⁻¹ * Complex.sin (κ * (t : ℂ) + D₁)
  let G₂ : ℝ → ℂ := fun t ↦ Complex.cos (κ * (t : ℂ) + D₁)
  have hlin : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ κ * (u : ℂ) + D₁) κ t := fun t ↦ by
    simpa [mul_one] using ((hasDerivAt_ofReal_comp (hasDerivAt_id t)).const_mul κ).add_const D₁
  have hsin_d : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ Complex.sin (κ * (u : ℂ) + D₁)) (κ * G₂ t) t :=
    fun t ↦ by
      have hs := HasDerivAt.scomp t (Complex.hasDerivAt_sin (κ * (t : ℂ) + D₁)) (hlin t)
      change HasDerivAt (fun u : ℝ ↦ Complex.sin (κ * (u : ℂ) + D₁)) _ t at hs
      exact hs.congr_deriv (smul_eq_mul _ _)
  have hdG₁ : ∀ t : ℝ, HasDerivAt G₁ (D₂⁻¹ * κ * G₂ t) t := fun t ↦
    ((hsin_d t).const_mul D₂⁻¹).congr_deriv (by ring)
  have hdG₂ : ∀ t : ℝ, HasDerivAt G₂ (-κ * Complex.sin (κ * (t : ℂ) + D₁)) t := fun t ↦ by
    have hc := HasDerivAt.scomp t (Complex.hasDerivAt_cos (κ * (t : ℂ) + D₁)) (hlin t)
    change HasDerivAt G₂ _ t at hc; exact hc.congr_deriv (by rw [smul_eq_mul]; ring)
  have hcot_ne : ∀ᶠ y in 𝓝 x, Complex.cot ((Φ y + D₃) / 2) ≠ 0 := by
    have hev := (continuousAt_const.mul
      ((hdG₂ x).continuousAt.div (hsin_d x).continuousAt hsin)).eventually_ne
      (mul_ne_zero hD₂ (div_ne_zero hcos hsin))
    exact (hcot.and hev).mono fun y ⟨heq, hne⟩ ↦ by
      dsimp [G₂] at heq hne; rwa [heq, Complex.cot_eq_cos_div_sin]
  refine ⟨hcot_ne.mono fun y hy ↦ ⟨fun hs0 ↦ hy (by simp [Complex.cot_eq_cos_div_sin, hs0]),
      fun hc0 ↦ hy (by simp [Complex.cot_eq_cos_div_sin, hc0])⟩, ?_⟩
  rw [ODE.curveSchwarzian_congr_nhds (hcot.mono fun y hy ↦
    show Complex.tan ((Φ y + D₃) / 2) = G₁ y / G₂ y by
      have hi := congrArg Inv.inv hy
      simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, inv_div, mul_inv,
        G₁, G₂] at hi ⊢; linear_combination hi)]
  have hderivG₁ : deriv G₁ = fun t : ℝ ↦ D₂⁻¹ * κ * G₂ t := funext fun t ↦ (hdG₁ t).deriv
  have hderivG₂ : deriv G₂ = fun t : ℝ ↦ -κ * Complex.sin (κ * (t : ℂ) + D₁) :=
    funext fun t ↦ (hdG₂ t).deriv
  have hW : TauCeti.scalarWronskian G₁ (deriv G₁) G₂ (deriv G₂) x ≠ 0 := by
    rw [TauCeti.scalarWronskian_apply, hderivG₁, hderivG₂,
      show G₁ x * (-κ * Complex.sin (κ * (x : ℂ) + D₁)) - D₂⁻¹ * κ * G₂ x * G₂ x = -D₂⁻¹ * κ by
        dsimp [G₁, G₂]; linear_combination -D₂⁻¹ * κ * Complex.cos_sq_add_sin_sq (κ * (x : ℂ) + D₁)]
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hD₂)) hκ
  exact (ODE.curveSchwarzian_div_of_hill (K := fun _ ↦ κ ^ 2)
    (Eventually.of_forall fun t ↦ (hdG₁ t).differentiableAt)
    (Eventually.of_forall fun t ↦ (hdG₂ t).differentiableAt)
    (Eventually.of_forall fun t ↦ by
      rw [hderivG₁]; exact ((hdG₂ t).const_mul (D₂⁻¹ * κ)).congr_deriv (by dsimp [G₁]; ring))
    (Eventually.of_forall fun t ↦ by
      rw [hderivG₂]; exact ((hsin_d t).const_mul (-κ)).congr_deriv (by ring)) hcos hW).2

end NonDivergingAsymptotics

/-! ### 2. Quantization Conditions & Amplitude Invariant -/

section QuantizationConditions

/-- Along any solution $(F_1, F_2, \Phi)$ of `IsSchwarzianPhiSystemOn` on $S$, if $f_1' =
(F_1 / p) f_1$ on $S$, then $F_2 f_1^2$ has zero derivative on $S$. -/
theorem hasDerivAt_mul_sq_eq_zero_of_schwarzianPhi {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {A : Type*} [NontriviallyNormedField A] [NormedAlgebra 𝕜 A] {p q F₁ F₂ Φ f₁ : 𝕜 → A}
    {S : Set 𝕜} (hsys : IsSchwarzianPhiSystemOn p q F₁ F₂ Φ S)
    (hf₁ : ∀ x ∈ S, HasDerivAt f₁ (F₁ x / p x * f₁ x) x) :
    ∀ x ∈ S, HasDerivAt (fun y ↦ F₂ y * f₁ y ^ 2) 0 x := fun x hx ↦ by
  obtain ⟨hp, _, hdF₂, _⟩ := (isSchwarzianPhiSystemOn_iff.mp hsys) x hx
  have hdf₁_sq : HasDerivAt (fun y ↦ f₁ y ^ 2)
      (f₁ x * (F₁ x / p x * f₁ x) + (F₁ x / p x * f₁ x) * f₁ x) x := by
    simpa only [sq, mul_comm] using (hf₁ x hx).fun_mul (hf₁ x hx)
  exact (hdF₂.fun_mul hdf₁_sq).congr_deriv (by field_simp; ring)

/-- Constancy of $F_2 f_1^2$ on convex real domains along `IsSchwarzianPhiSystemOn`. -/
theorem mul_sq_eq_const_of_schwarzianPhi {A : Type*} [NontriviallyNormedField A] [NormedAlgebra ℝ A]
    {p q F₁ F₂ Φ f₁ : ℝ → A} {S : Set ℝ} (hS : Convex ℝ S)
    (hsys : IsSchwarzianPhiSystemOn p q F₁ F₂ Φ S)
    (hf₁ : ∀ x ∈ S, HasDerivAt f₁ (F₁ x / p x * f₁ x) x) {x x₀ : ℝ} (hx : x ∈ S) (hx₀ : x₀ ∈ S) :
    F₂ x * f₁ x ^ 2 = F₂ x₀ * f₁ x₀ ^ 2 :=
  sub_eq_zero.mp <| norm_le_zero_iff.mp <| by
    simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hasDerivAt_mul_sq_eq_zero_of_schwarzianPhi hsys hf₁ t ht).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl) hS hx₀ hx

/-- Single-boundary $\Phi$ quantization equivalences over $\mathbb{R}$. -/
theorem phi_single_boundary_quantization_iff (Φ_BC C : ℝ) :
    (Real.sin ((Φ_BC + C) / 2) = 0 ↔ ∃ n : ℤ, Φ_BC + C = 2 * Real.pi * n) ∧
      (Complex.exp (Complex.I * ((Φ_BC + C : ℝ) : ℂ)) = 1 ↔
        ∃ n : ℤ, Φ_BC + C = 2 * Real.pi * n) := by
  have hsin_iff : Real.sin ((Φ_BC + C) / 2) = 0 ↔ ∃ n : ℤ, Φ_BC + C = 2 * Real.pi * n := by
    rw [Real.sin_eq_zero_iff]; exact ⟨fun ⟨n, h⟩ ↦ ⟨n, by linarith⟩, fun ⟨n, h⟩ ↦ ⟨n, by linarith⟩⟩
  refine ⟨hsin_iff, ?_⟩; rw [← hsin_iff]; set θ : ℝ := Φ_BC + C
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
      conv_lhs => rw [show θ = 2 * (θ / 2) by ring]; exact Real.cos_two_mul' (θ / 2)
    linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]; exact Real.sin_two_mul (θ / 2)
  refine ⟨fun h1 ↦ ?_, fun hs0 ↦ by rw [hexp, hcos2, hsin2, hs0]; simp⟩
  have hre := congrArg Complex.re (hexp.symm.trans h1)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.one_re] at hre
  nlinarith [hcos2]

/-- Two-boundary $\Phi$ quantization condition eliminating the additive phase constant $C$. -/
theorem phi_two_boundary_quantization_iff (Φ₁ Φ₂ : ℝ) :
    (∃ C : ℝ, (∃ n₁ : ℤ, Φ₁ + C = 2 * Real.pi * n₁) ∧ (∃ n₂ : ℤ, Φ₂ + C = 2 * Real.pi * n₂)) ↔
      ∃ n : ℤ, Φ₂ - Φ₁ = 2 * Real.pi * n :=
  ⟨fun ⟨_, ⟨n₁, h1⟩, ⟨n₂, h2⟩⟩ ↦ ⟨n₂ - n₁, by push_cast; linarith⟩,
   fun ⟨n, hn⟩ ↦ ⟨-Φ₁, ⟨0, by simp⟩, ⟨n, by linarith⟩⟩⟩

/-- Necessity of $\Phi$ quantization for bounded eigenfunctions as $F_2(x) \to 0^+$. -/
theorem phi_quantization_of_bounded_eigenfunction {l : Filter ℝ} [l.NeBot] {f F₂ Φ : ℝ → ℝ}
    {D C ΦLim : ℝ} (hD : D ≠ 0)
    (hf_eq : ∀ᶠ x in l, f x = D * Real.sin ((Φ x + C) / 2) / Real.sqrt (F₂ x))
    (hF₂_pos : ∀ᶠ x in l, 0 < F₂ x) (hF₂_lim : Tendsto F₂ l (𝓝 0))
    (hΦ_lim : Tendsto Φ l (𝓝 ΦLim)) (hf_bdd : ∃ M : ℝ, ∀ᶠ x in l, |f x| ≤ M) :
    Real.sin ((ΦLim + C) / 2) = 0 ∧ ∃ n : ℤ, ΦLim + C = 2 * Real.pi * n := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hnum_zero : Tendsto (fun x ↦ D * Real.sin ((Φ x + C) / 2)) l (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((hf_eq.and (hF₂_pos.and hM)).mono fun x ⟨hfx, hpos, hMx⟩ ↦ ?_)
      (by simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hF₂_lim).const_mul (max M 0)))
    have hsq := Real.sqrt_pos.mpr hpos
    rw [Real.norm_eq_abs, show D * Real.sin ((Φ x + C) / 2) = f x * Real.sqrt (F₂ x) by
      rw [hfx, div_mul_cancel₀ _ hsq.ne'], abs_mul, abs_of_pos hsq]
    exact mul_le_mul_of_nonneg_right (hMx.trans (le_max_left M 0)) hsq.le
  have hsin0 := (mul_eq_zero.mp (tendsto_nhds_unique ((Real.continuous_sin.continuousAt.tendsto.comp
    ((hΦ_lim.add tendsto_const_nhds).div_const 2)).const_mul D) hnum_zero)).resolve_left hD
  exact ⟨hsin0, (phi_single_boundary_quantization_iff ΦLim C).1.mp hsin0⟩

/-- Single-boundary Schwarzian-$g$ quantization condition ($g_{\mathrm{BC}} + r = 0$) and its
correspondence with $\Phi$ quantization under $g_{\mathrm{BC}} = \tan((\Phi_{\mathrm{BC}}+C)/2)$. -/
theorem g_single_boundary_quantization_iff {G : Type*} [AddGroup G] (g_BC r : G) {Φ_BC C : ℝ}
    (hcos : Real.cos ((Φ_BC + C) / 2) ≠ 0) :
    (g_BC + r = 0 ↔ r = -g_BC) ∧
      (Real.tan ((Φ_BC + C) / 2) = 0 ↔ ∃ n : ℤ, Φ_BC + C = 2 * Real.pi * n) :=
  ⟨⟨fun h ↦ eq_neg_of_add_eq_zero_right h, fun h ↦ by rw [h, add_neg_cancel]⟩,
   by rw [Real.tan_eq_sin_div_cos, div_eq_zero_iff, or_iff_left hcos,
        (phi_single_boundary_quantization_iff Φ_BC C).1]⟩

/-- Two-boundary Schwarzian-$g$ quantization condition eliminating $r = C_2 / C_1$. -/
theorem g_two_boundary_quantization_iff {G : Type*} [AddGroup G] (g₁ g₂ : G) :
    (∃ r : G, g₁ + r = 0 ∧ g₂ + r = 0) ↔ g₂ - g₁ = 0 :=
  ⟨fun ⟨_, h1, h2⟩ ↦ by rw [eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2, sub_self],
   fun h ↦ ⟨-g₁, add_neg_cancel g₁, by rw [sub_eq_zero.mp h, add_neg_cancel]⟩⟩

/-- Correspondence between two-boundary $g$ and $\Phi$ quantization under $g = \tan((\Phi+C_0)/2)$.
-/
theorem tan_half_quantization_iff_phi_quantization {Φ₁ Φ₂ C₀ : ℝ}
    (hcos₁ : Real.cos ((Φ₁ + C₀) / 2) ≠ 0) (hcos₂ : Real.cos ((Φ₂ + C₀) / 2) ≠ 0) :
    Real.tan ((Φ₂ + C₀) / 2) - Real.tan ((Φ₁ + C₀) / 2) = 0 ↔
      ∃ n : ℤ, Φ₂ - Φ₁ = 2 * Real.pi * n := by
  rw [show Real.tan ((Φ₂ + C₀) / 2) - Real.tan ((Φ₁ + C₀) / 2) =
      Real.sin ((Φ₂ - Φ₁) / 2) / (Real.cos ((Φ₂ + C₀) / 2) * Real.cos ((Φ₁ + C₀) / 2)) by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
      show (Φ₂ - Φ₁) / 2 = (Φ₂ + C₀) / 2 - (Φ₁ + C₀) / 2 by ring, Real.sin_sub]; field_simp,
    div_eq_zero_iff, or_iff_left (mul_ne_zero hcos₂ hcos₁),
    show (Φ₂ - Φ₁) / 2 = ((Φ₂ - Φ₁) + 0) / 2 by ring,
    (phi_single_boundary_quantization_iff (Φ₂ - Φ₁) 0).1]; simp

end QuantizationConditions

/-! ### 3. Examples in Quantum Mechanics -/

section QuantumExamples

/-- Initial-point stationarity $\Phi''(x_0) = \Phi'''(x_0) = 0$ for `IsSchwarzianPhiSystemOn` when
$F_1(x_0) = -p'(x_0)/2$ and $F_2(x_0)^2 = p(x_0)^2 \kappa^2(x_0)$ (`ODE.liouvilleInvariant`). -/
theorem iteratedDeriv_two_three_phi_eq_zero_of_initial {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {A : Type*} [NontriviallyNormedField A] [CharZero A] [NormedAlgebra 𝕜 A]
    {p q F₁ F₂ Φ : 𝕜 → A} {S : Set 𝕜} {x₀ : 𝕜} (hS : IsOpen S) (hx₀ : x₀ ∈ S)
    (hsys : IsSchwarzianPhiSystemOn p q F₁ F₂ Φ S) (hp_d : ∀ x ∈ S, DifferentiableAt 𝕜 p x)
    (hdp_d : DifferentiableAt 𝕜 (deriv p) x₀) (hF₁ : F₁ x₀ = -deriv p x₀ / 2) :
    iteratedDeriv 2 Φ x₀ = 0 ∧ iteratedDeriv 3 Φ x₀ =
      -4 * F₂ x₀ / p x₀ ^ 3 * (F₂ x₀ ^ 2 - p x₀ ^ 2 * ODE.liouvilleInvariant p q x₀) ∧
      (F₂ x₀ ^ 2 = p x₀ ^ 2 * ODE.liouvilleInvariant p q x₀ → iteratedDeriv 3 Φ x₀ = 0) := by
  have hd1_ev : deriv Φ =ᶠ[𝓝 x₀] fun x ↦ 2 * F₂ x / p x := eventually_of_mem (hS.mem_nhds hx₀)
    fun x hx ↦ ((isSchwarzianPhiSystemOn_iff.mp hsys) x hx).2.2.2.deriv
  let U : 𝕜 → A := fun x ↦ -2 * F₂ x / p x ^ 2
  have hd2_ev : deriv (deriv Φ) =ᶠ[𝓝 x₀] fun x ↦ U x * (2 * F₁ x + deriv p x) :=
    hd1_ev.deriv.trans <| eventually_of_mem (hS.mem_nhds hx₀) fun x hx ↦ by
      obtain ⟨hpx, _, hdF₂, _⟩ := (isSchwarzianPhiSystemOn_iff.mp hsys) x hx
      rw [((hdF₂.const_mul 2).fun_div (hp_d x hx).hasDerivAt hpx).deriv]
      dsimp [U]; field_simp; ring
  have hVx₀ : 2 * F₁ x₀ + deriv p x₀ = 0 := by rw [hF₁]; ring
  have hphi2 : iteratedDeriv 2 Φ x₀ = 0 := by
    rw [show iteratedDeriv 2 Φ x₀ = deriv (deriv Φ) x₀ by simp [iteratedDeriv_succ],
      hd2_ev.eq_of_nhds, hVx₀, mul_zero]
  obtain ⟨hpx₀, hdF₁_0, hdF₂_0, _⟩ := (isSchwarzianPhiSystemOn_iff.mp hsys) x₀ hx₀
  have hU_diff : DifferentiableAt 𝕜 U x₀ := (hdF₂_0.differentiableAt.const_mul (-2)).fun_div
    (((hp_d x₀ hx₀).fun_mul (hp_d x₀ hx₀)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ sq (p y))) (pow_ne_zero 2 hpx₀)
  have hprod_d := hU_diff.hasDerivAt.fun_mul ((hdF₁_0.const_mul 2).fun_add hdp_d.hasDerivAt)
  have hliouv := (hdp_d.hasDerivAt.fun_div ((hp_d x₀ hx₀).hasDerivAt.const_mul 2)
    (mul_ne_zero two_ne_zero hpx₀)).deriv
  have hphi3 : iteratedDeriv 3 Φ x₀ =
      -4 * F₂ x₀ / p x₀ ^ 3 * (F₂ x₀ ^ 2 - p x₀ ^ 2 * ODE.liouvilleInvariant p q x₀) := by
    rw [show iteratedDeriv 3 Φ x₀ = deriv (deriv (deriv Φ)) x₀ by simp [iteratedDeriv_succ],
      hd2_ev.deriv_eq, hprod_d.deriv, hVx₀, mul_zero, zero_add, ODE.liouvilleInvariant_apply,
      hliouv, hF₁]; dsimp [U]; field_simp; ring
  exact ⟨hphi2, hphi3, fun hsq ↦ by rw [hphi3, hsq, sub_self, mul_zero]⟩

/-- Unit-weight specialization ($p \equiv 1$ at $x_0 = 0$, $q(0) \ge 0$). -/
theorem iteratedDeriv_phi_unit_weight_zero {q F₁ F₂ Φ : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (h0 : (0 : ℝ) ∈ S) (hsys : IsSchwarzianPhiSystemOn (fun _ ↦ 1) q F₁ F₂ Φ S)
    (hq0 : 0 ≤ q 0) (hF₁ : F₁ 0 = 0) (hF₂ : F₂ 0 = Real.sqrt (q 0)) :
    deriv F₁ 0 = 0 ∧ iteratedDeriv 2 Φ 0 = 0 ∧ iteratedDeriv 3 Φ 0 = 0 := by
  obtain ⟨_, hdF₁, _, _⟩ := (isSchwarzianPhiSystemOn_iff.mp hsys) 0 h0
  have hstat := iteratedDeriv_two_three_phi_eq_zero_of_initial hS h0 hsys
    (fun _ _ ↦ differentiableAt_const 1) (by simp) (by simp [hF₁])
  exact ⟨by rw [hdF₁.deriv, hF₁, hF₂, Real.sq_sqrt hq0]; ring, hstat.1,
    hstat.2.2 (by rw [hF₂, Real.sq_sqrt hq0, ODE.liouvilleInvariant_apply]; simp)⟩

/-- Potential function $q(x) = \varepsilon - \lambda^2 (1 - e^{-x})^2$ for the Morse potential. -/
def morsePotentialQ (lam ε x : ℝ) : ℝ := ε - lam ^ 2 * (1 - Real.exp (-x)) ^ 2

/-- Definitional formula for `morsePotentialQ`. -/
theorem morsePotentialQ_def (lam ε : ℝ) :
    morsePotentialQ lam ε = fun x ↦ ε - lam ^ 2 * (1 - Real.exp (-x)) ^ 2 := by rfl

/-- Pointwise evaluation of `morsePotentialQ`. -/
@[simp] theorem morsePotentialQ_apply (lam ε x : ℝ) :
    morsePotentialQ lam ε x = ε - lam ^ 2 * (1 - Real.exp (-x)) ^ 2 := by rfl

/-- Bound-state eigenvalues $\varepsilon_n = \lambda^2 - (\lambda - n - 1/2)^2$ of the Morse
potential. -/
def morseEigenvalue (lam : ℝ) (n : ℕ) : ℝ := lam ^ 2 - (lam - (n : ℝ) - 1 / 2) ^ 2

/-- Definitional formula for `morseEigenvalue`. -/
theorem morseEigenvalue_def (lam : ℝ) :
    morseEigenvalue lam = fun n : ℕ ↦ lam ^ 2 - (lam - (n : ℝ) - 1 / 2) ^ 2 := by rfl

/-- Pointwise evaluation of `morseEigenvalue`. -/
@[simp] theorem morseEigenvalue_apply (lam : ℝ) (n : ℕ) :
    morseEigenvalue lam n = lam ^ 2 - (lam - (n : ℝ) - 1 / 2) ^ 2 := by rfl

/-- Ground-state eigenfunction $f_0(x) = \exp(-(\lambda - 1/2) x - \lambda e^{-x})$. -/
def morseGroundEigenfunction (lam x : ℝ) : ℝ := Real.exp (-(lam - 1 / 2) * x - lam * Real.exp (-x))

/-- Definitional formula for `morseGroundEigenfunction`. -/
theorem morseGroundEigenfunction_def (lam : ℝ) : morseGroundEigenfunction lam =
    fun x ↦ Real.exp (-(lam - 1 / 2) * x - lam * Real.exp (-x)) := by rfl

/-- Pointwise evaluation of `morseGroundEigenfunction`. -/
@[simp] theorem morseGroundEigenfunction_apply (lam x : ℝ) :
    morseGroundEigenfunction lam x = Real.exp (-(lam - 1 / 2) * x - lam * Real.exp (-x)) := by rfl

private lemma hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
  (hasDerivAt_real_exp (hasDerivAt_id' x).fun_neg).congr_deriv (by ring)

private lemma hasDerivAt_morse_exp_factor (lam c x : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (-c * y - lam * Real.exp (-y)))
      ((-c + lam * Real.exp (-x)) * Real.exp (-c * x - lam * Real.exp (-x))) x :=
  (hasDerivAt_real_exp (((hasDerivAt_id' x).const_mul (-c)).fun_sub
    ((hasDerivAt_exp_neg x).const_mul lam))).congr_deriv (by ring)

private lemma tendsto_morse_exp_atBot {c lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun x : ℝ ↦ Real.exp (-c * x - lam * Real.exp (-x))) atBot (𝓝 0) := by
  suffices htop : Tendsto (fun y : ℝ ↦ Real.exp (c * y - lam * Real.exp y)) atTop (𝓝 0) by
    exact (htop.comp tendsto_neg_atBot_atTop).congr fun x ↦ by dsimp; congr 1; ring
  refine Real.tendsto_exp_atBot.comp ((Real.tendsto_exp_atTop.atTop_mul_neg
    (by linarith : c * 0 - lam < 0)
    (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one).const_mul c).sub
      tendsto_const_nhds)).congr' ((eventually_gt_atTop 0).mono fun y _ ↦ ?_))
  rw [Real.rpow_one, neg_one_mul, mul_sub,
    show Real.exp y * (c * (y * Real.exp (-y))) = c * y * (Real.exp y * Real.exp (-y)) by ring,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, mul_comm (Real.exp y) lam]

private lemma tendsto_cont_zero {g u : ℝ → ℝ} {l : Filter ℝ} (hg : Continuous g)
    (hu : Tendsto u l (𝓝 0)) : Tendsto (fun x ↦ g (u x)) l (𝓝 (g 0)) :=
  hg.continuousAt.tendsto.comp hu

/-- Ground-state Sturm–Liouville theorem and asymptotic branch limits for the Morse potential for
every $\lambda > 1/2$. -/
theorem morseGroundState_sturmLiouville_and_asymptotics {lam : ℝ} (hlam : 1 / 2 < lam) :
    morseEigenvalue lam 0 = lam - 1 / 4 ∧
      IsGenSturmLiouvilleOn (fun _ ↦ 1) (morsePotentialQ lam (morseEigenvalue lam 0))
        (morseGroundEigenfunction lam) univ ∧
      Tendsto (morseGroundEigenfunction lam) atTop (𝓝 0) ∧
      Tendsto (morseGroundEigenfunction lam) atBot (𝓝 0) ∧
      (∀ x : ℝ, minimalistRatio (fun _ ↦ 1) (morseGroundEigenfunction lam) x =
        -(lam - 1 / 2) + lam * Real.exp (-x)) ∧
      (∀ᶠ x in atTop, 0 < -morsePotentialQ lam (morseEigenvalue lam 0) x) ∧
      Tendsto (fun x ↦ minimalistRatio (fun _ ↦ 1) (morseGroundEigenfunction lam) x /
        Real.sqrt (-morsePotentialQ lam (morseEigenvalue lam 0) x)) atTop (𝓝 (-1)) ∧
      (∀ᶠ x in atBot, 0 < -morsePotentialQ lam (morseEigenvalue lam 0) x) ∧
      Tendsto (fun x ↦ minimalistRatio (fun _ ↦ 1) (morseGroundEigenfunction lam) x /
        Real.sqrt (-morsePotentialQ lam (morseEigenvalue lam 0) x)) atBot (𝓝 1) := by
  have hev0 : morseEigenvalue lam 0 = lam - 1 / 4 := by simp [morseEigenvalue_apply]; ring
  have hdf0 : ∀ x : ℝ, HasDerivAt (morseGroundEigenfunction lam)
      ((-(lam - 1 / 2) + lam * Real.exp (-x)) * morseGroundEigenfunction lam x) x :=
    fun x ↦ hasDerivAt_morse_exp_factor lam (lam - 1 / 2) x
  have hratio : ∀ x : ℝ, minimalistRatio (fun _ ↦ 1) (morseGroundEigenfunction lam) x =
      -(lam - 1 / 2) + lam * Real.exp (-x) := fun x ↦ by
    rw [minimalistRatio_apply, one_mul, (hdf0 x).deriv, morseGroundEigenfunction_apply,
      mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]
  have hexp_neg_top : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hq_top : Tendsto (fun x ↦ -morsePotentialQ lam (morseEigenvalue lam 0) x)
      atTop (𝓝 ((lam - 1 / 2) ^ 2)) := by
    have hq0 := tendsto_cont_zero (g := fun u ↦ lam ^ 2 * (1 - u) ^ 2 - (lam - 1 / 4))
      (by fun_prop) hexp_neg_top
    rw [show lam ^ 2 * (1 - 0) ^ 2 - (lam - 1 / 4) = (lam - 1 / 2) ^ 2 by ring] at hq0
    exact hq0.congr fun x ↦ by rw [hev0, morsePotentialQ_apply]; ring
  have hq_bot :
      Tendsto (fun x ↦ Real.exp (2 * x) * (-morsePotentialQ lam (morseEigenvalue lam 0) x))
        atBot (𝓝 (lam ^ 2)) := by
    have hq0 := tendsto_cont_zero (g := fun u ↦ lam ^ 2 * (u - 1) ^ 2 - (lam - 1 / 4) * u ^ 2)
      (by fun_prop) Real.tendsto_exp_atBot
    rw [show lam ^ 2 * (0 - 1) ^ 2 - (lam - 1 / 4) * 0 ^ 2 = lam ^ 2 by ring] at hq0
    exact hq0.congr fun x ↦ by
      rw [hev0, morsePotentialQ_apply, show 2 * x = x + x by ring, Real.exp_add, Real.exp_neg]
      have := Real.exp_ne_zero x; field_simp; ring
  have hc_pos : 0 < lam - 1 / 2 := by linarith
  have hlam_pos : 0 < lam := by linarith
  refine ⟨hev0, isGenSturmLiouvilleOn_iff.mpr fun x _ ↦
      ⟨one_ne_zero, (hdf0 x).differentiableAt, ?_⟩,
    ?_, tendsto_morse_exp_atBot hlam_pos, hratio,
    hq_top.eventually (eventually_gt_nhds (sq_pos_of_pos hc_pos)), ?_,
    (hq_bot.eventually (eventually_gt_nhds (sq_pos_of_pos hlam_pos))).mono fun x hx ↦
      pos_of_mul_pos_right hx (Real.exp_pos _).le, ?_⟩
  · rw [show (fun y ↦ (1 : ℝ) * deriv (morseGroundEigenfunction lam) y) =
      fun y ↦ (-(lam - 1 / 2) + lam * Real.exp (-y)) * morseGroundEigenfunction lam y by
        ext y; rw [one_mul, (hdf0 y).deriv]]
    exact ((((hasDerivAt_exp_neg x).const_mul lam).const_add (-(lam - 1 / 2))).fun_mul
      (hdf0 x)).congr_deriv (by rw [hev0, morsePotentialQ_apply]; ring)
  · exact (Real.tendsto_exp_atBot.comp (((tendsto_const_mul_atBot_of_neg
      (by linarith : -(lam - 1 / 2) < 0)).mpr tendsto_id).atBot_add
        (hexp_neg_top.const_mul (-lam)))).congr fun x ↦ by
      dsimp; rw [morseGroundEigenfunction_apply]; congr 1; ring
  · have hnum : Tendsto (fun x ↦ minimalistRatio (fun _ ↦ 1) (morseGroundEigenfunction lam) x)
        atTop (𝓝 (-(lam - 1 / 2))) := by
      simp_rw [hratio]; simpa using tendsto_cont_zero (g := fun u ↦ -(lam - 1 / 2) + lam * u)
        (by fun_prop) hexp_neg_top
    have hden : Tendsto (fun x ↦ Real.sqrt (-morsePotentialQ lam (morseEigenvalue lam 0) x))
        atTop (𝓝 (lam - 1 / 2)) := by
      have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hq_top).congr fun _ ↦ rfl
      rwa [Real.sqrt_sq hc_pos.le] at h
    have hdiv := hnum.div hden hc_pos.ne'; rwa [neg_div, div_self hc_pos.ne'] at hdiv
  · have hnum : Tendsto (fun x ↦ Real.exp x * (-(lam - 1 / 2) + lam * Real.exp (-x)))
        atBot (𝓝 lam) := by
      have h : Tendsto (fun x ↦ -(lam - 1 / 2) * Real.exp x + lam) atBot (𝓝 lam) := by
        simpa using (tendsto_cont_zero (g := fun u ↦ -(lam - 1 / 2) * u + lam) (by fun_prop)
          Real.tendsto_exp_atBot)
      exact h.congr fun x ↦ by simp [Real.exp_neg]; field_simp
    have hden : Tendsto (fun x ↦
        Real.sqrt (Real.exp (2 * x) * (-morsePotentialQ lam (morseEigenvalue lam 0) x)))
        atBot (𝓝 lam) := by
      have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hq_bot).congr fun _ ↦ rfl
      rwa [Real.sqrt_sq hlam_pos.le] at h
    have hdiv := hnum.div hden hlam_pos.ne'; rw [div_self hlam_pos.ne'] at hdiv
    refine hdiv.congr fun x ↦ ?_
    change Real.exp x * (-(lam - 1 / 2) + lam * Real.exp (-x)) /
      Real.sqrt (Real.exp (2 * x) * (-morsePotentialQ lam (morseEigenvalue lam 0) x)) = _
    rw [hratio, show Real.exp (2 * x) = Real.exp x ^ 2 by
      rw [show 2 * x = x + x by ring, Real.exp_add, sq],
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos x).le]
    exact mul_div_mul_left _ _ (Real.exp_ne_zero x)

/-- Second excited bound-state eigenfunction ($n = 2$) of the Morse potential for $\lambda = 5$. -/
def morseSecondEigenfunction (x : ℝ) : ℝ :=
  Real.exp (-(5 / 2) * x - 5 * Real.exp (-x)) * (50 * Real.exp (-2 * x) - 70 * Real.exp (-x) + 21)

/-- Definitional formula for `morseSecondEigenfunction`. -/
theorem morseSecondEigenfunction_def : morseSecondEigenfunction = fun x ↦
    Real.exp (-(5 / 2) * x - 5 * Real.exp (-x)) *
      (50 * Real.exp (-2 * x) - 70 * Real.exp (-x) + 21) := by rfl

/-- Pointwise evaluation of `morseSecondEigenfunction`. -/
@[simp] theorem morseSecondEigenfunction_apply (x : ℝ) : morseSecondEigenfunction x =
    Real.exp (-(5 / 2) * x - 5 * Real.exp (-x)) *
      (50 * Real.exp (-2 * x) - 70 * Real.exp (-x) + 21) := by rfl

private lemma hasDerivAt_cubic_exp_neg (a₃ a₂ a₁ a₀ x : ℝ) :
    HasDerivAt (fun y ↦ a₃ * Real.exp (-y) ^ 3 + a₂ * Real.exp (-y) ^ 2 + a₁ * Real.exp (-y) + a₀)
      ((-3 * a₃ * Real.exp (-x) ^ 3 - 2 * a₂ * Real.exp (-x) ^ 2 - a₁ * Real.exp (-x))) x := by
  have hu := hasDerivAt_exp_neg x
  have hu2 : HasDerivAt (fun y ↦ Real.exp (-y) ^ 2) (-2 * Real.exp (-x) ^ 2) x := by
    simpa only [sq] using (hu.fun_mul hu).congr_deriv (by ring)
  have hu3 : HasDerivAt (fun y ↦ Real.exp (-y) ^ 3) (-3 * Real.exp (-x) ^ 3) x :=
    ((hu2.fun_mul hu).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)).congr_deriv
      (by ring)
  exact ((((hu3.const_mul a₃).fun_add (hu2.const_mul a₂)).fun_add (hu.const_mul a₁)).add_const
    a₀).congr_deriv (by ring)

/-- Featured Morse benchmark ($\lambda = 5, n = 2, \varepsilon = 75/4 = 18.75$): eigenvalue,
Sturm–Liouville ODE, decay at $\pm\infty$, exact two real nodes $x_1 < x_2$, and acceptable
asymptotic branch $F(x) + \sqrt{-q(x)} \to 0$. -/
theorem morseFeaturedBenchmark_lam5_n2 :
    morseEigenvalue 5 2 = 75 / 4 ∧
      IsGenSturmLiouvilleOn (fun _ ↦ 1) (morsePotentialQ 5 (75 / 4))
        morseSecondEigenfunction univ ∧
      Tendsto morseSecondEigenfunction atTop (𝓝 0) ∧
      Tendsto morseSecondEigenfunction atBot (𝓝 0) ∧
      {x : ℝ | morseSecondEigenfunction x = 0} =
        {-Real.log ((7 + Real.sqrt 7) / 10), -Real.log ((7 - Real.sqrt 7) / 10)} ∧
      -Real.log ((7 + Real.sqrt 7) / 10) < -Real.log ((7 - Real.sqrt 7) / 10) ∧
      (∀ᶠ x in atTop, morseSecondEigenfunction x ≠ 0 ∧ 0 < -morsePotentialQ 5 (75 / 4) x) ∧
      Tendsto (fun x ↦ minimalistRatio (fun _ ↦ 1) morseSecondEigenfunction x +
        Real.sqrt (-morsePotentialQ 5 (75 / 4) x)) atTop (𝓝 0) := by
  have he2 : ∀ x : ℝ, Real.exp (-2 * x) = Real.exp (-x) ^ 2 := fun x ↦ by
    rw [show -2 * x = (-x) + (-x) by ring, Real.exp_add, sq]
  let E : ℝ → ℝ := fun x ↦ Real.exp (-(5 / 2) * x - 5 * Real.exp (-x))
  let P : ℝ → ℝ := fun x ↦ 50 * Real.exp (-2 * x) - 70 * Real.exp (-x) + 21
  let Q : ℝ → ℝ := fun x ↦
    250 * Real.exp (-x) ^ 3 - 575 * Real.exp (-x) ^ 2 + 350 * Real.exp (-x) - 105 / 2
  have hdE : ∀ x : ℝ, HasDerivAt E ((-(5 / 2) + 5 * Real.exp (-x)) * E x) x :=
    fun x ↦ hasDerivAt_morse_exp_factor 5 (5 / 2) x
  have hdf2 : ∀ x : ℝ, HasDerivAt morseSecondEigenfunction (E x * Q x) x := fun x ↦
    ((hdE x).fun_mul (((hasDerivAt_cubic_exp_neg 0 50 (-70) 21 x).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp [P]; rw [he2]; ring)))).congr_deriv
      (by dsimp [E, P, Q]; rw [he2]; ring)
  have hsl : IsGenSturmLiouvilleOn (fun _ ↦ 1) (morsePotentialQ 5 (75 / 4))
      morseSecondEigenfunction univ := isGenSturmLiouvilleOn_iff.mpr fun x _ ↦
    ⟨one_ne_zero, (hdf2 x).differentiableAt, by
      rw [show (fun y ↦ (1 : ℝ) * deriv morseSecondEigenfunction y) = fun y ↦ E y * Q y by
        ext y; rw [one_mul, (hdf2 y).deriv]]
      exact ((hdE x).fun_mul ((hasDerivAt_cubic_exp_neg 250 (-575) 350 (-105 / 2) x)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp [Q]; ring))).congr_deriv
        (by dsimp [E, Q]; rw [morseSecondEigenfunction_apply, morsePotentialQ_apply, he2]; ring)⟩
  have hexp_neg_top : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hE_top : Tendsto E atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (((tendsto_const_mul_atBot_of_neg
      (by norm_num : -(5 / 2 : ℝ) < 0)).mpr tendsto_id).atBot_add
        (hexp_neg_top.const_mul (-5)))).congr fun x ↦ by dsimp [E]; congr 1; ring
  have hP_top : Tendsto P atTop (𝓝 21) := by
    have h := tendsto_cont_zero (g := fun u ↦ 50 * u ^ 2 - 70 * u + 21) (by fun_prop) hexp_neg_top
    norm_num at h; exact h.congr fun x ↦ by dsimp [P]; rw [he2]
  have hf2_top : Tendsto morseSecondEigenfunction atTop (𝓝 0) := by
    have hm := hE_top.mul hP_top; rw [zero_mul] at hm; exact hm
  have hf2_bot : Tendsto morseSecondEigenfunction atBot (𝓝 0) := by
    have h1 := tendsto_morse_exp_atBot (c := 9 / 2) (lam := 5) (by norm_num)
    have h2 : Tendsto (fun x : ℝ ↦ 50 - 70 * Real.exp x + 21 * Real.exp x ^ 2) atBot (𝓝 50) := by
      have h := tendsto_cont_zero (g := fun u ↦ 50 - 70 * u + 21 * u ^ 2) (by fun_prop)
        Real.tendsto_exp_atBot
      norm_num at h; exact h
    have hm := h1.mul h2; rw [zero_mul] at hm
    refine hm.congr fun x ↦ ?_
    rw [morseSecondEigenfunction_apply, he2, show -(9 / 2 : ℝ) * x - 5 * Real.exp (-x) =
      (-(5 / 2) * x - 5 * Real.exp (-x)) + (-2 * x) by ring, Real.exp_add, he2]
    simp only [Real.exp_neg]; have := Real.exp_ne_zero x; field_simp
  have hs7_2 : 2 < Real.sqrt 7 := by
    rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs7_3 : Real.sqrt 7 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set r₁ : ℝ := (7 + Real.sqrt 7) / 10; set r₂ : ℝ := (7 - Real.sqrt 7) / 10
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₂_pos : 0 < r₂ := by dsimp [r₂]; linarith
  have hzeros : {x : ℝ | morseSecondEigenfunction x = 0} = {-Real.log r₁, -Real.log r₂} := by
    ext x; simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
      morseSecondEigenfunction_apply, he2, mul_eq_zero, Real.exp_ne_zero, false_or]
    rw [show 50 * Real.exp (-x) ^ 2 - 70 * Real.exp (-x) + 21 =
        50 * (Real.exp (-x) - r₁) * (Real.exp (-x) - r₂) by
      rw [show 50 * (Real.exp (-x) - r₁) * (Real.exp (-x) - r₂) =
        50 * Real.exp (-x) ^ 2 - 70 * Real.exp (-x) + (49 - Real.sqrt 7 ^ 2) / 2 by
        dsimp [r₁, r₂]; ring, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]; ring,
      mul_assoc, mul_eq_zero, or_iff_right (by norm_num : (50 : ℝ) ≠ 0),
      mul_eq_zero, sub_eq_zero, sub_eq_zero]
    have hexp_iff : ∀ {r : ℝ}, 0 < r → (Real.exp (-x) = r ↔ x = -Real.log r) := fun hr ↦
      ⟨fun h ↦ by have := congrArg Real.log h; rw [Real.log_exp] at this; linarith,
       fun h ↦ by rw [h, neg_neg, Real.exp_log hr]⟩
    rw [hexp_iff hr₁_pos, hexp_iff hr₂_pos]
  have hq_top : Tendsto (fun x ↦ -morsePotentialQ 5 (75 / 4) x) atTop (𝓝 ((5 / 2 : ℝ) ^ 2)) := by
    have hq0 := tendsto_cont_zero (g := fun u ↦ 25 * (1 - u) ^ 2 - 75 / 4) (by fun_prop)
      hexp_neg_top
    rw [show (25 : ℝ) * (1 - 0) ^ 2 - 75 / 4 = (5 / 2) ^ 2 by norm_num] at hq0
    exact hq0.congr fun x ↦ by rw [morsePotentialQ_apply]; ring
  have hev_nondeg : ∀ᶠ x in atTop,
      morseSecondEigenfunction x ≠ 0 ∧ 0 < -morsePotentialQ 5 (75 / 4) x :=
    ((hP_top.eventually_ne (by norm_num : (21 : ℝ) ≠ 0)).and
      (hq_top.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < (5 / 2) ^ 2)))).mono
      fun x ⟨hPx, hqx⟩ ↦ ⟨mul_ne_zero (Real.exp_ne_zero _) hPx, hqx⟩
  have hbranch : Tendsto (fun x ↦ minimalistRatio (fun _ ↦ 1) morseSecondEigenfunction x +
      Real.sqrt (-morsePotentialQ 5 (75 / 4) x)) atTop (𝓝 0) := by
    have hQ_top : Tendsto Q atTop (𝓝 (-(105 / 2))) := by
      have h := tendsto_cont_zero (g := fun u ↦ 250 * u ^ 3 - 575 * u ^ 2 + 350 * u - 105 / 2)
        (by fun_prop) hexp_neg_top
      norm_num at h; exact h
    have hQP := hQ_top.div hP_top (by norm_num : (21 : ℝ) ≠ 0)
    rw [show -(105 / 2 : ℝ) / 21 = -5 / 2 by norm_num] at hQP
    have hF_top := hQP.congr' ((hP_top.eventually_ne (by norm_num : (21 : ℝ) ≠ 0)).mono fun x _ ↦
      show (Q / P) x = minimalistRatio (fun _ ↦ 1) morseSecondEigenfunction x by
        dsimp only [Pi.div_apply]
        rw [minimalistRatio_apply, one_mul, (hdf2 x).deriv, morseSecondEigenfunction_apply]
        exact (mul_div_mul_left (Q x) (P x) (Real.exp_ne_zero _)).symm)
    have hsq_top : Tendsto (fun x ↦ Real.sqrt (-morsePotentialQ 5 (75 / 4) x))
        atTop (𝓝 (5 / 2)) := by
      have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hq_top).congr fun _ ↦ rfl
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)] at h
    have hadd := hF_top.add hsq_top; rwa [show (-5 / 2 : ℝ) + 5 / 2 = 0 by norm_num] at hadd
  exact ⟨by simp [morseEigenvalue_apply]; norm_num, hsl, hf2_top, hf2_bot, hzeros,
    neg_lt_neg (Real.log_lt_log hr₂_pos (by dsimp [r₁, r₂]; linarith)), hev_nondeg, hbranch⟩

/-- Potential function $q(x) = 2\varepsilon - x^2$ for the quantum harmonic oscillator. -/
def harmonicOscillatorQ (ε x : ℝ) : ℝ := 2 * ε - x ^ 2

/-- Definitional formula for `harmonicOscillatorQ`. -/
theorem harmonicOscillatorQ_def (ε : ℝ) : harmonicOscillatorQ ε = fun x ↦ 2 * ε - x ^ 2 := by rfl

/-- Pointwise evaluation of `harmonicOscillatorQ`. -/
@[simp] theorem harmonicOscillatorQ_apply (ε x : ℝ) : harmonicOscillatorQ ε x = 2 * ε - x ^ 2 := by
  rfl

/-- Unnormalized $n$th harmonic oscillator eigenfunction $e^{-x^2/2} \mathrm{He}_n(\sqrt{2}\, x)$.
-/
def harmonicEigenfunction (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2 / 2)) * Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.hermite n)

/-- Definitional formula for `harmonicEigenfunction`. -/
theorem harmonicEigenfunction_def (n : ℕ) : harmonicEigenfunction n = fun x ↦
    Real.exp (-(x ^ 2 / 2)) * Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.hermite n) := by rfl

/-- Pointwise evaluation of `harmonicEigenfunction`. -/
@[simp] theorem harmonicEigenfunction_apply (n : ℕ) (x : ℝ) : harmonicEigenfunction n x =
    Real.exp (-(x ^ 2 / 2)) * Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.hermite n) := by rfl

private lemma derivative_hermite_succ (n : ℕ) :
    Polynomial.derivative (Polynomial.hermite (n + 1)) =
      Polynomial.C (n + 1 : ℤ) * Polynomial.hermite n := by
  induction n with
  | zero => rw [Polynomial.hermite_one, Polynomial.hermite_zero, Polynomial.derivative_X]; simp
  | succ n ih =>
    rw [Polynomial.hermite_succ (n + 1), ih, map_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul, Polynomial.derivative_mul, ih, Polynomial.derivative_C,
      zero_mul, zero_add, map_add, map_natCast, map_one, map_add, map_natCast, map_one]
    have hs := Polynomial.hermite_succ n; push_cast
    linear_combination -((n : Polynomial ℤ) + 1) * hs

/-- Probabilists' Hermite differential equation $H_n''(u) - u H_n'(u) + n H_n(u) = 0$. -/
theorem hermite_second_order_ode (n : ℕ) (u : ℝ) :
    Polynomial.derivative (Polynomial.derivative (Polynomial.hermite n)) -
        Polynomial.X * Polynomial.derivative (Polynomial.hermite n) +
        (n : Polynomial ℤ) * Polynomial.hermite n = 0 ∧
      deriv (deriv (fun y : ℝ ↦ Polynomial.aeval y (Polynomial.hermite n))) u -
        u * deriv (fun y : ℝ ↦ Polynomial.aeval y (Polynomial.hermite n)) u +
        (n : ℝ) * Polynomial.aeval u (Polynomial.hermite n) = 0 := by
  have hpoly : Polynomial.derivative (Polynomial.derivative (Polynomial.hermite n)) -
      Polynomial.X * Polynomial.derivative (Polynomial.hermite n) +
      (n : Polynomial ℤ) * Polynomial.hermite n = 0 := by
    cases n with
    | zero => simp
    | succ m =>
      rw [derivative_hermite_succ m, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, map_add, map_natCast, map_one]
      have hs := Polynomial.hermite_succ m; push_cast
      linear_combination ((m : Polynomial ℤ) + 1) * hs
  refine ⟨hpoly, ?_⟩
  rw [show deriv (fun y : ℝ ↦ Polynomial.aeval y (Polynomial.hermite n)) =
    fun y : ℝ ↦ Polynomial.aeval y (Polynomial.derivative (Polynomial.hermite n)) from
      funext fun _ ↦ Polynomial.deriv_aeval (Polynomial.hermite n),
    Polynomial.deriv_aeval (Polynomial.derivative (Polynomial.hermite n))]
  simpa [map_add, map_sub, map_mul] using congrArg (Polynomial.aeval u) hpoly

private lemma tendsto_aeval_hermite_div_pow (n : ℕ) {l : Filter ℝ} {u : ℝ → ℝ}
    (hu_ne : ∀ᶠ x in l, u x ≠ 0) (hu_inv : Tendsto (fun x ↦ (u x)⁻¹) l (𝓝 0)) :
    Tendsto (fun x ↦ Polynomial.aeval (u x) (Polynomial.hermite n) / (u x) ^ n) l (𝓝 1) := by
  have hs0 : ∀ s : Finset ℕ, (∀ k ∈ s, k < n) → Tendsto (fun x ↦ ∑ k ∈ s,
      (((Polynomial.hermite n).coeff k : ℤ) : ℝ) * (u x)⁻¹ ^ (n - k)) l (𝓝 0) := fun s ↦
    Finset.induction_on s (by simpa using tendsto_const_nhds) fun k s hk ih hlt ↦ by
      simp_rw [Finset.sum_insert hk]
      have hpos := Nat.sub_pos_of_lt (hlt k (Finset.mem_insert_self k s))
      have hterm : Tendsto (fun x ↦ (((Polynomial.hermite n).coeff k : ℤ) : ℝ) *
          (u x)⁻¹ ^ (n - k)) l (𝓝 0) := by
        simpa [zero_pow hpos.ne'] using
          (hu_inv.pow (n - k)).const_mul (((Polynomial.hermite n).coeff k : ℤ) : ℝ)
      simpa using hterm.add (ih fun j hj ↦ hlt j (Finset.mem_insert_of_mem hj))
  have hsum : Tendsto (fun x ↦ 1 + ∑ k ∈ Finset.range n,
      (((Polynomial.hermite n).coeff k : ℤ) : ℝ) * (u x)⁻¹ ^ (n - k)) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (hs0 (Finset.range n) fun _ hk ↦ Finset.mem_range.mp hk)
  refine hsum.congr' (hu_ne.mono fun x hux ↦ ?_)
  dsimp only
  rw [Polynomial.aeval_eq_sum_range, Polynomial.natDegree_hermite, Finset.sum_range_succ,
    Polynomial.coeff_hermite_self, one_smul, add_comm _ ((u x) ^ n), add_div,
    div_self (pow_ne_zero n hux), Finset.sum_div]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hpow : (u x) ^ k / (u x) ^ n = (u x)⁻¹ ^ (n - k) := by
    conv_lhs => rw [← Nat.add_sub_of_le (Finset.mem_range.mp hk).le, pow_add]
    rw [div_mul_eq_div_div, div_self (pow_ne_zero k hux), one_div, inv_pow]
  rw [zsmul_eq_mul, ← hpow, mul_div_assoc]

/-- Complete bound-state theorem for the quantum harmonic oscillator for **every** $n \in
\mathbb{N}$: `harmonicEigenfunction n` is nonzero, solves $f_n'' + (2(n + 1/2) - x^2) f_n = 0$,
decays to $0$ at $\pm\infty$, is eventually nonzero at $\pm\infty$, and satisfies
$f_n'(x)/f_n(x) + x \to 0$ at $\pm\infty$. -/
theorem harmonicOscillator_bound_states (n : ℕ) :
    harmonicEigenfunction n ≠ 0 ∧
      IsGenSturmLiouvilleOn (fun _ ↦ 1) (harmonicOscillatorQ ((n : ℝ) + 1 / 2))
        (harmonicEigenfunction n) univ ∧
      Tendsto (harmonicEigenfunction n) atTop (𝓝 0) ∧
      Tendsto (harmonicEigenfunction n) atBot (𝓝 0) ∧
      (∀ᶠ x in atTop, harmonicEigenfunction n x ≠ 0) ∧
      Tendsto (fun x ↦ minimalistRatio (fun _ ↦ 1) (harmonicEigenfunction n) x + x) atTop (𝓝 0) ∧
      (∀ᶠ x in atBot, harmonicEigenfunction n x ≠ 0) ∧
      Tendsto (fun x ↦ minimalistRatio (fun _ ↦ 1) (harmonicEigenfunction n) x + x)
        atBot (𝓝 0) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ 2 / 2))
  let u : ℝ → ℝ := fun x ↦ Real.sqrt 2 * x
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hdg : ∀ x : ℝ, HasDerivAt g (-x * g x) x := fun x ↦ by
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      simpa only [sq] using ((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)).congr_deriv (by ring)
    exact (hasDerivAt_real_exp (h2.div_const 2).fun_neg).congr_deriv (by dsimp [g]; ring)
  have hd_poly : ∀ (P : Polynomial ℤ) (x : ℝ), HasDerivAt (fun y ↦ Polynomial.aeval (u y) P)
      (Real.sqrt 2 * Polynomial.aeval (u x) (Polynomial.derivative P)) x := fun P x ↦ by
    have hp : HasDerivAt (fun w : ℝ ↦ Polynomial.aeval w P)
        (Polynomial.aeval (u x) (Polynomial.derivative P)) (u x) := by
      rw [← Polynomial.deriv_aeval]; exact (Polynomial.differentiable_aeval P (u x)).hasDerivAt
    exact (hasDerivAt_real_comp hp (((hasDerivAt_id' x).const_mul (Real.sqrt 2)).congr_deriv
      (mul_one _))).congr_deriv (mul_comm _ _)
  have hdf : ∀ x : ℝ, HasDerivAt (harmonicEigenfunction n)
      (g x * (-x * Polynomial.aeval (u x) (Polynomial.hermite n) +
        Real.sqrt 2 * Polynomial.aeval (u x) (Polynomial.derivative (Polynomial.hermite n)))) x :=
    fun x ↦ ((hdg x).fun_mul (hd_poly (Polynomial.hermite n) x)).congr_deriv (by ring)
  have hderiv_f : ∀ x : ℝ, deriv (harmonicEigenfunction n) x =
      g x * (-x * Polynomial.aeval (u x) (Polynomial.hermite n) +
        Real.sqrt 2 * Polynomial.aeval (u x) (Polynomial.derivative (Polynomial.hermite n))) :=
    fun x ↦ (hdf x).deriv
  have hsl : IsGenSturmLiouvilleOn (fun _ ↦ 1) (harmonicOscillatorQ ((n : ℝ) + 1 / 2))
      (harmonicEigenfunction n) univ := isGenSturmLiouvilleOn_iff.mpr fun x _ ↦
    ⟨one_ne_zero, (hdf x).differentiableAt, by
      rw [show (fun y ↦ (1 : ℝ) * deriv (harmonicEigenfunction n) y) =
        fun y ↦ g y * (-y * Polynomial.aeval (u y) (Polynomial.hermite n) +
          Real.sqrt 2 * Polynomial.aeval (u y) (Polynomial.derivative (Polynomial.hermite n))) by
        ext y; rw [one_mul, hderiv_f]]
      refine ((hdg x).fun_mul (((hasDerivAt_id' x).fun_neg.fun_mul
        (hd_poly (Polynomial.hermite n) x)).fun_add
          ((hd_poly (Polynomial.derivative (Polynomial.hermite n)) x).const_mul
            (Real.sqrt 2)))).congr_deriv ?_
      have hode := (hermite_second_order_ode n (u x)).2
      rw [show deriv (fun y : ℝ ↦ Polynomial.aeval y (Polynomial.hermite n)) =
        fun y : ℝ ↦ Polynomial.aeval y (Polynomial.derivative (Polynomial.hermite n)) from
          funext fun _ ↦ Polynomial.deriv_aeval (Polynomial.hermite n),
        Polynomial.deriv_aeval (Polynomial.derivative (Polynomial.hermite n))] at hode
      rw [harmonicOscillatorQ_apply, harmonicEigenfunction_apply]; dsimp [g, u] at hode ⊢
      linear_combination 2 * Real.exp (-(x ^ 2 / 2)) * hode +
        Real.exp (-(x ^ 2 / 2)) * Polynomial.aeval (Real.sqrt 2 * x)
          (Polynomial.derivative (Polynomial.derivative (Polynomial.hermite n))) *
            Real.mul_self_sqrt zero_le_two⟩
  have hu_inv_top : Tendsto (fun x ↦ (u x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_const_mul_atTop_of_pos hsqrt2_pos).mpr tendsto_id)
  have hu_inv_bot : Tendsto (fun x ↦ (u x)⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atBot_zero.comp ((tendsto_const_mul_atBot_of_pos hsqrt2_pos).mpr tendsto_id)
  have hu_ne_top : ∀ᶠ x in atTop, u x ≠ 0 :=
    (eventually_gt_atTop 0).mono fun x hx ↦ mul_ne_zero hsqrt2_pos.ne' hx.ne'
  have hu_ne_bot : ∀ᶠ x in atBot, u x ≠ 0 :=
    (eventually_lt_atBot 0).mono fun x hx ↦ mul_ne_zero hsqrt2_pos.ne' hx.ne
  have hlead_top := tendsto_aeval_hermite_div_pow n hu_ne_top hu_inv_top
  have hlead_bot := tendsto_aeval_hermite_div_pow n hu_ne_bot hu_inv_bot
  have hf_ev_top : ∀ᶠ x in atTop, harmonicEigenfunction n x ≠ 0 :=
    (hlead_top.eventually_ne one_ne_zero).mono fun x hne h0 ↦ hne <| by
      rw [harmonicEigenfunction_apply, mul_eq_zero, or_iff_right (Real.exp_ne_zero _)] at h0
      rw [h0, zero_div]
  have hf_ev_bot : ∀ᶠ x in atBot, harmonicEigenfunction n x ≠ 0 :=
    (hlead_bot.eventually_ne one_ne_zero).mono fun x hne h0 ↦ hne <| by
      rw [harmonicEigenfunction_apply, mul_eq_zero, or_iff_right (Real.exp_ne_zero _)] at h0
      rw [h0, zero_div]
  have hf_ne_zero : harmonicEigenfunction n ≠ 0 := by
    obtain ⟨x, hx⟩ := hf_ev_top.exists; exact fun h ↦ hx (congrFun h x)
  have hdecay_sign : ∀ s : ℝ, |s| = 1 →
      Tendsto (fun y : ℝ ↦ harmonicEigenfunction n (s * y)) atTop (𝓝 0) := fun s hs ↦ by
    have hus_ne : ∀ᶠ y in atTop, u (s * y) ≠ 0 := (eventually_gt_atTop 0).mono fun y hy ↦
      mul_ne_zero hsqrt2_pos.ne' (mul_ne_zero (fun h0 ↦ by simp [h0] at hs) hy.ne')
    have hus_inv : Tendsto (fun y ↦ (u (s * y))⁻¹) atTop (𝓝 0) := by
      rw [show (fun y ↦ (u (s * y))⁻¹) = fun y ↦ (Real.sqrt 2 * s)⁻¹ * y⁻¹ by
        ext y; dsimp [u]; rw [← mul_assoc, mul_inv]]
      simpa using tendsto_inv_atTop_zero.const_mul (Real.sqrt 2 * s)⁻¹
    have hbd_ev := (tendsto_aeval_hermite_div_pow n hus_ne hus_inv).eventually
      (Metric.ball_mem_nhds 1 zero_lt_one)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (((eventually_ge_atTop 1).and hbd_ev).mono fun y ⟨hy1, hball⟩ ↦ show
        ‖harmonicEigenfunction n (s * y)‖ ≤
          2 * Real.sqrt 2 ^ n * (y ^ (n : ℝ) * Real.exp (-(1 / 2) * y)) from ?_)
      (by simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) (1 / 2)
        (by norm_num)).const_mul (2 * Real.sqrt 2 ^ n)))
    have hy_pos : 0 < y := zero_lt_one.trans_le hy1
    have h1 := (abs_sub_abs_le_abs_sub _ _).trans_lt (by simpa [Real.dist_eq] using hball)
    rw [abs_div, abs_pow, show |u (s * y)| = Real.sqrt 2 * y by
      simp [u, abs_mul, hs, abs_of_pos hsqrt2_pos, abs_of_pos hy_pos], abs_one] at h1
    have habs_poly : |Polynomial.aeval (u (s * y)) (Polynomial.hermite n)| ≤
        2 * Real.sqrt 2 ^ n * y ^ (n : ℝ) := by
      simpa [mul_pow, Real.rpow_natCast, mul_assoc] using
        (div_le_iff₀ (pow_pos (mul_pos hsqrt2_pos hy_pos) n)).mp (by linarith : _ ≤ (2 : ℝ))
    have hexp_le : g (s * y) ≤ Real.exp (-(1 / 2) * y) := by
      dsimp [g]; rw [mul_pow, show s ^ 2 = 1 by rw [← sq_abs, hs, one_pow], one_mul]
      exact Real.exp_le_exp.mpr (by nlinarith)
    rw [Real.norm_eq_abs, harmonicEigenfunction_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul hexp_le habs_poly (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
  have hslope : ∀ {l : Filter ℝ}, (∀ᶠ x in l, u x ≠ 0) → Tendsto (fun x ↦ (u x)⁻¹) l (𝓝 0) →
      Tendsto (fun x ↦ minimalistRatio (fun _ ↦ 1) (harmonicEigenfunction n) x + x) l (𝓝 0) := by
    intro l hu_ne hu_inv; have hlead_n := tendsto_aeval_hermite_div_pow n hu_ne hu_inv
    cases n with
    | zero =>
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' (Eventually.of_forall fun x ↦ ?_)
      simp [minimalistRatio_apply, hderiv_f, harmonicEigenfunction_apply, g]
      field_simp [Real.exp_ne_zero]; ring
    | succ m =>
      have hlead_m := tendsto_aeval_hermite_div_pow m hu_ne hu_inv
      have hcomb : Tendsto (fun x ↦ Real.sqrt 2 * (m + 1 : ℝ) * (u x)⁻¹ *
          ((Polynomial.aeval (u x) (Polynomial.hermite m) / (u x) ^ m) /
            (Polynomial.aeval (u x) (Polynomial.hermite (m + 1)) / (u x) ^ (m + 1)))) l (𝓝 0) := by
        simpa using ((hu_inv.const_mul (Real.sqrt 2 * (m + 1 : ℝ))).mul
          (hlead_m.div hlead_n one_ne_zero))
      refine hcomb.congr' ((hu_ne.and (hlead_n.eventually_ne one_ne_zero)).mono
        fun x ⟨hux, hhn⟩ ↦ ?_)
      have hpoly_ne : Polynomial.aeval (u x) (Polynomial.hermite (m + 1)) ≠ 0 :=
        fun h0 ↦ hhn (by rw [h0, zero_div])
      have hg_ne : g x ≠ 0 := Real.exp_ne_zero _
      have haeval_d : Polynomial.aeval (u x) (Polynomial.derivative (Polynomial.hermite (m + 1))) =
          (m + 1 : ℝ) * Polynomial.aeval (u x) (Polynomial.hermite m) := by
        rw [derivative_hermite_succ, map_mul, Polynomial.aeval_C]; simp
      dsimp only
      rw [minimalistRatio_apply, one_mul, hderiv_f, harmonicEigenfunction_apply, haeval_d]
      change _ = g x * (-x * Polynomial.aeval (u x) (Polynomial.hermite (m + 1)) +
        Real.sqrt 2 * ((m + 1 : ℝ) * Polynomial.aeval (u x) (Polynomial.hermite m))) /
        (g x * Polynomial.aeval (u x) (Polynomial.hermite (m + 1))) + x
      rw [pow_succ]; field_simp; ring
  exact ⟨hf_ne_zero, hsl, (hdecay_sign 1 (by norm_num)).congr fun x ↦ by rw [one_mul],
    ((hdecay_sign (-1) (by norm_num)).comp tendsto_neg_atBot_atTop).congr fun x ↦ by
      dsimp; rw [neg_one_mul, neg_neg],
    hf_ev_top, hslope hu_ne_top hu_inv_top, hf_ev_bot, hslope hu_ne_bot hu_inv_bot⟩

/-- Featured quantum harmonic oscillator benchmark ($n = 2, \varepsilon = 5/2 = 2.5$). -/
theorem harmonicOscillator_benchmark_n2 :
    (∀ x : ℝ, harmonicEigenfunction 2 x = Real.exp (-(x ^ 2 / 2)) * (2 * x ^ 2 - 1)) ∧
      IsGenSturmLiouvilleOn (fun _ ↦ 1) (harmonicOscillatorQ (5 / 2))
        (harmonicEigenfunction 2) univ ∧
      Tendsto (harmonicEigenfunction 2) atTop (𝓝 0) ∧
      Tendsto (harmonicEigenfunction 2) atBot (𝓝 0) ∧
      (∀ᶠ x in atTop, harmonicEigenfunction 2 x ≠ 0) ∧
      Tendsto (fun x ↦ minimalistRatio (fun _ ↦ 1) (harmonicEigenfunction 2) x + x) atTop (𝓝 0) ∧
      (∀ᶠ x in atBot, harmonicEigenfunction 2 x ≠ 0) ∧
      Tendsto (fun x ↦ minimalistRatio (fun _ ↦ 1) (harmonicEigenfunction 2) x + x)
        atBot (𝓝 0) := by
  obtain ⟨_, hsl, htop, hbot, hne_top, hs_top, hne_bot, hs_bot⟩ := harmonicOscillator_bound_states 2
  rw [show ((2 : ℕ) : ℝ) + 1 / 2 = 5 / 2 by norm_num] at hsl
  refine ⟨fun x ↦ ?_, hsl, htop, hbot, hne_top, hs_top, hne_bot, hs_bot⟩
  rw [harmonicEigenfunction_apply, show Polynomial.hermite 2 = Polynomial.X ^ 2 - 1 by
    rw [Polynomial.hermite_succ 1, Polynomial.hermite_one, Polynomial.derivative_X, sq],
    map_sub, map_pow, Polynomial.aeval_X, map_one, mul_pow, Real.sq_sqrt zero_le_two]

/-- Potential function $q(x) = \lambda - 1 / (x + 1/10)^2$ for the Paine spectral problem. -/
def paineQ (lam x : ℝ) : ℝ := lam - 1 / (x + 1 / 10) ^ 2

/-- Definitional formula for `paineQ`. -/
theorem paineQ_def (lam : ℝ) : paineQ lam = fun x ↦ lam - 1 / (x + 1 / 10) ^ 2 := by rfl

/-- Pointwise evaluation of `paineQ`. -/
@[simp] theorem paineQ_apply (lam x : ℝ) : paineQ lam x = lam - 1 / (x + 1 / 10) ^ 2 := by rfl

/-- Regularity of `paineQ lam` on $[0, \pi]$. -/
theorem continuousOn_paineQ (lam : ℝ) : ContinuousOn (paineQ lam) (Icc 0 Real.pi) :=
  continuousOn_const.sub (continuousOn_const.div
    ((continuousOn_id.add continuousOn_const).pow 2) fun _ hx ↦ pow_ne_zero 2 (by linarith [hx.1]))

/-- Prüfer phase and Dirichlet quantization theorem for the Paine spectral problem on $[0, \pi]$. -/
theorem paine_prufer_phase_and_quantization {lam : ℝ} {r θ Φ : ℝ → ℝ}
    (hpruf : ODE.IsPruferSolOn (fun _ ↦ 1) (paineQ lam) r θ (Icc 0 Real.pi))
    (hΦ : Φ = fun x ↦ 2 * θ x) (hΦ0 : Φ 0 = 0) :
    (∀ x ∈ Icc 0 Real.pi, HasDerivWithinAt Φ
      (cotangentPhaseRHSReal (fun _ ↦ 1) (paineQ lam) (fun _ ↦ 0) (fun _ ↦ 1)
        (fun _ ↦ 0) (fun _ ↦ 0) Φ x) (Icc 0 Real.pi) x) ∧
      ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (paineQ lam)
        (fun x ↦ r x * Real.sin (Φ x / 2)) (fun x ↦ r x * Real.cos (Φ x / 2)) (Icc 0 Real.pi) ∧
      r 0 * Real.sin (Φ 0 / 2) = 0 ∧ r 0 * Real.cos (Φ 0 / 2) ≠ 0 ∧
      (r Real.pi * Real.sin (Φ Real.pi / 2) = 0 ↔ ∃ n : ℤ, Φ Real.pi = 2 * n * Real.pi) := by
  have hhalf : ∀ x, Φ x / 2 = θ x := fun x ↦ by rw [hΦ]; ring
  refine ⟨fun x hx ↦ by rw [hΦ]; exact hasDerivWithinAt_two_mul_phase_of_isPruferSolOn hpruf hx,
    by simpa only [hhalf] using hpruf.isSturmLiouvilleSolOn, by simp [hΦ0],
    by rw [hΦ0, zero_div, Real.cos_zero, mul_one]
       exact hpruf.ne_zero_radius ⟨le_rfl, Real.pi_pos.le⟩, ?_⟩
  rw [hhalf Real.pi, hpruf.mul_sin_eq_zero_iff_exists_int_mul_pi ⟨Real.pi_pos.le, le_rfl⟩, hΦ]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, by linarith⟩, fun ⟨n, hn⟩ ↦ ⟨n, by linarith⟩⟩

end QuantumExamples

end Papers.arxiv_2405_12549
