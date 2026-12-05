module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. Carvalho Neto, Renato Fehlberg
   Júnior, "The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces IV",
   arXiv:2410.00830, https://arxiv.org/abs/2410.00830v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2410_00830.Defs
public import Papers.arxiv_2410_00830.FractionalCalculus
public import Papers.arxiv_2410_00830.SupercriticalContinuity

/-!
# Hölder Regularity of the Riemann-Liouville Fractional Integral: Supercritical Case

Formalizes the Hölder regularity $H^{n, q}([t_0, t_1]; X)$ and sharpness results for the
Riemann-Liouville fractional integral $J_{t_0, t}^\alpha f$ in the supercritical regime
$p \in (1, \infty)$, $\alpha \in (n + 1/p, n + 1 + 1/p)$ from Section 2 Part 2 (lines 319–403)
and Section 1 item (ii)(d) (line 176) of Paulo M. Carvalho Neto and Renato Fehlberg Júnior,
*The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces IV* (`arXiv:2410.00830v1`):

- **Kernel increment estimates `\eqref{novaeq01211}`, `\eqref{novaeq01}`, `\eqref{novaeq03}`**
  (lines 345–390):
  Endpoint estimate `\eqref{novaeq01211}` (`norm_rlFractionalIntegral_sub_self_le_novaeq01211`),
  local increment estimate `\eqref{novaeq01}` (`rlRightTermI_le_novaeq01`), $L^{p'}$ power-kernel
  increment estimate on $(t_0, w)$ for $\alpha \in (1/p, 1 + 1/p)$
  (`rpow_setIntegral_abs_sub_rpow_holderConjugate_le`), and uniform Hölder increment bound
  `\eqref{novaeq03}` (`norm_rlFractionalIntegral_sub_le_novaeq03`).
- **Theorem 3** (`\label{lebsguecontinuity2}`, lines 340–343):
  For $p \in (1, \infty)$ and $\alpha \in (1/p, 1 + 1/p)$, $J_{t_0, t}^\alpha$ maps
  $L^p(t_0, t_1; X)$ boundedly into $H^{0, \alpha - 1/p}([t_0, t_1]; X)$ (and into
  $H^{0, q}([t_0, t_1]; X)$ for every $q \in (0, \alpha - 1/p]$)
  (`memHolderSpace_zero_rlFractionalIntegral`, `lebsguecontinuity2`,
  `lebsguecontinuity2_subexponent`).
- **Classical iterated derivatives and Corollary 4** (`\label{lebsguecontinuity3}`, lines 396–399):
  Classical differentiability of $J_{t_0, t}^1 g$ on $[t_0, t_1]$ for $g \in C([t_0, t_1]; X)$,
  inductive $C^n([t_0, t_1]; X)$ regularity and exact identification of
  $\mathrm{iteratedDerivWithin}\ j\ (J_{t_0, \cdot}^\alpha f)\ [t_0, t_1]
  = J_{t_0, \cdot}^{\alpha - j} f$ for $\alpha > n + 1/p$ (`contDiffOn_rlFractionalIntegral`,
  `iteratedDerivWithin_rlFractionalIntegral_eq`), and boundedness of
  $J_{t_0, t}^\alpha : L^p(t_0, t_1; X) \to H^{n, \alpha - (n + 1/p)}([t_0, t_1]; X)$
  (`lebsguecontinuity3`, `lebsguecontinuity3_subexponent`).
- **Remark 2** (`\label{lebsguecontinuity4}`, lines 401–403 & Section 1 (ii)(d) line 176):
  Sharpness of the Hölder exponent $\alpha - n - 1/p$: for every $r \in (\alpha - n - 1/p, 1)$,
  $J_{t_0, t}^\alpha(L^p(t_0, t_1; X)) \not\subset H^{n, r}([t_0, t_1]; X)$
  (`lebsguecontinuity4_zero`, `lebsguecontinuity4`).
-/

@[expose] public section

namespace Papers.arxiv_2410_00830

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {X : Type*} [NormedAddCommGroup X]

/-! ## Section 1: Kernel Increment Bounds `\eqref{novaeq01211}`, `\eqref{novaeq01}`,
`\eqref{novaeq03}` -/

/-- **Inequality `\eqref{novaeq01211}`** (lines 347–348):
For $p > 1$, $\alpha > 1/p$, $f \in L^p(t_0, t_1; X)$, and $t \in [t_0, t_1]$,
$$\|J_{t_0, t}^\alpha f(t) - J_{t_0, t_0}^\alpha f(t_0)\|_X
  \le \left(\frac{(t - t_0)^{\alpha - 1/p}}{\big(p'(\alpha - 1/p)\big)^{1/p'} \Gamma(\alpha)}\right)
      \|f\|_{L^p(t_0, t_1; X)}.$$ -/
theorem norm_rlFractionalIntegral_sub_self_le_novaeq01211 [NormedSpace ℝ X]
    {p α t₀ t₁ t : ℝ} (hp : 1 < p) (hα : 1 / p < α) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) (ht : t ∈ Icc t₀ t₁) :
    ‖rlFractionalIntegral α t₀ f t - rlFractionalIntegral α t₀ f t₀‖ ≤
      (t - t₀) ^ (α - 1 / p) /
        ((holderConjugate p * (α - 1 / p)) ^ (1 / holderConjugate p) * Real.Gamma α) *
        bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
  rw [rlFractionalIntegral_self, sub_zero]
  exact norm_rlFractionalIntegral_le_new01 hp hα hf ht

/-- **Inequality `\eqref{novaeq01}`** (line 360):
For $p > 1$, $\alpha > 1/p$, $f \in L^p(t_0, t_1; X)$, and $t_0 \le w \le t \le t_1$,
$$\frac{1}{\Gamma(\alpha)} \int_w^t (t - s)^{\alpha - 1} \|f(s)\|_X \, ds
  \le \left(\frac{(t - w)^{\alpha - 1/p}}{\big(p'(\alpha - 1/p)\big)^{1/p'} \Gamma(\alpha)}\right)
      \|f\|_{L^p(t_0, t_1; X)}.$$ -/
theorem rlRightTermI_le_novaeq01 {p α t₀ t₁ w t : ℝ}
    (hp : 1 < p) (hα : 1 / p < α) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f)
    (hw : t₀ ≤ w) (hwt : w ≤ t) (ht : t ≤ t₁) :
    rlRightTermI α w f t ≤
      (t - w) ^ (α - 1 / p) /
        ((holderConjugate p * (α - 1 / p)) ^ (1 / holderConjugate p) * Real.Gamma α) *
        bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f :=
  rlRightTermI_le hp hα hf hw hwt ht

/-- Elementary superadditivity inequality $(a - b)^q \le a^q - b^q$ for $0 \le b \le a$
and $1 \le q$. -/
theorem sub_rpow_le_rpow_sub {a b q : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hq : 1 ≤ q) :
    (a - b) ^ q ≤ a ^ q - b ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rcases eq_or_lt_of_le (sub_nonneg.mpr hba) with h0 | hpos
  · have hab : a = b := by linarith
    subst hab
    simp [Real.zero_rpow hq0.ne']
  · have ha : 0 < a := lt_of_le_of_lt hb (by linarith)
    have hq1 : 0 ≤ q - 1 := sub_nonneg.mpr hq
    have h1 : (a - b) ^ q = (a - b) * (a - b) ^ (q - 1) := by
      conv_lhs => rw [← add_sub_cancel 1 q, Real.rpow_add hpos, Real.rpow_one]
    have h2 : a ^ q = a * a ^ (q - 1) := by
      conv_lhs => rw [← add_sub_cancel 1 q, Real.rpow_add ha, Real.rpow_one]
    have h3 : (a - b) ^ (q - 1) ≤ a ^ (q - 1) :=
      Real.rpow_le_rpow hpos.le (sub_le_self a hb) hq1
    have h4 : b ^ q ≤ b * a ^ (q - 1) := by
      rcases hb.eq_or_lt with rfl | hb_pos
      · simp [Real.zero_rpow hq0.ne']
      · have hb_eq : b ^ q = b * b ^ (q - 1) := by
          conv_lhs => rw [← add_sub_cancel 1 q, Real.rpow_add hb_pos, Real.rpow_one]
        rw [hb_eq]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb_pos.le hba hq1) hb_pos.le
    calc (a - b) ^ q = (a - b) * (a - b) ^ (q - 1) := h1
      _ ≤ (a - b) * a ^ (q - 1) := mul_le_mul_of_nonneg_left h3 hpos.le
      _ = a * a ^ (q - 1) - b * a ^ (q - 1) := sub_mul a b _
      _ ≤ a ^ q - b ^ q := by linarith

/-- Elementary power-increment bound $b^\beta - a^\beta \le (b - a) a^{\beta - 1}$ for $0 < a \le b$
and $\beta \le 1$. -/
theorem rpow_sub_rpow_le_sub_mul_rpow_sub_one {a b β : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hβ : β ≤ 1) :
    b ^ β - a ^ β ≤ (b - a) * a ^ (β - 1) := by
  have hb : 0 < b := ha.trans_le hab
  have h1 : b ^ β = b * b ^ (β - 1) := by
    conv_lhs => rw [← add_sub_cancel 1 β, Real.rpow_add hb, Real.rpow_one]
  have h2 : a ^ β = a * a ^ (β - 1) := by
    conv_lhs => rw [← add_sub_cancel 1 β, Real.rpow_add ha, Real.rpow_one]
  have h3 : b ^ (β - 1) ≤ a ^ (β - 1) :=
    Real.rpow_le_rpow_of_nonpos ha hab (sub_nonpos.mpr hβ)
  calc b ^ β - a ^ β = b * b ^ (β - 1) - a * a ^ (β - 1) := by rw [h1, h2]
    _ ≤ b * a ^ (β - 1) - a * a ^ (β - 1) :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left h3 hb.le) _
    _ = (b - a) * a ^ (β - 1) := (sub_mul b a _).symm

/-- For $p > 1$ and $\alpha \in (1/p, 1 + 1/p)$, the difference $s \mapsto (w - s)^{\alpha - 1} -
(t - s)^{\alpha - 1}$ belongs to $L^{p'}(t_0, w)$ for $t_0 \le w \le t$. -/
theorem memLp_sub_rpow_sub_sub_rpow_Ioo {p α t₀ w t : ℝ}
    (hp : 1 < p) (hα : 1 / p < α) (hw : t₀ ≤ w) (hwt : w ≤ t) :
    MemLp (fun s ↦ (w - s) ^ (α - 1) - (t - s) ^ (α - 1))
      (ENNReal.ofReal (holderConjugate p)) (volume.restrict (Ioo t₀ w)) := by
  have h1 : MemLp (fun s ↦ (w - s) ^ (α - 1))
      (ENNReal.ofReal (holderConjugate p)) (volume.restrict (Ioo t₀ w)) :=
    memLp_sub_rpow_Ioo hp hα hw
  have h2 : MemLp (fun s ↦ (t - s) ^ (α - 1))
      (ENNReal.ofReal (holderConjugate p)) (volume.restrict (Ioo t₀ w)) :=
    (memLp_sub_rpow_Ioo hp hα (hw.trans hwt)).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo_right hwt) le_rfl)
  exact h1.sub h2

/-- For $p > 1$ and $\alpha \in (1/p, 1 + 1/p)$, the kernel increment integrand
$s \mapsto |(w - s)^{\alpha - 1} - (t - s)^{\alpha - 1}|^{p'}$ is integrable on $(t_0, w)$
for $t_0 \le w \le t$. -/
theorem integrableOn_abs_sub_rpow_holderConjugate_Ioo {p α t₀ w t : ℝ}
    (hp : 1 < p) (hα : 1 / p < α) (hw : t₀ ≤ w) (hwt : w ≤ t) :
    IntegrableOn (fun s ↦ |(w - s) ^ (α - 1) - (t - s) ^ (α - 1)| ^ holderConjugate p)
      (Ioo t₀ w) volume := by
  have hq : 0 < holderConjugate p := holderConjugate_pos hp
  have hq0 : ENNReal.ofReal (holderConjugate p) ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hq_top : ENNReal.ofReal (holderConjugate p) ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hmem := memLp_sub_rpow_sub_sub_rpow_Ioo hp hα hw hwt
  have hint := (integrable_norm_rpow_iff hmem.aestronglyMeasurable hq0 hq_top).mpr hmem
  simpa only [IntegrableOn, ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs] using hint

/-- Case 1 ($\alpha \in (1/p, 1]$) of the $L^{p'}$ kernel increment integral bound:
$$\int_{t_0}^w \big|(w - s)^{\alpha - 1} - (t - s)^{\alpha - 1}\big|^{p'} \, ds
  \le \frac{(t - w)^{p'(\alpha - 1/p)}}{p'(\alpha - 1/p)}.$$ -/
theorem setIntegral_abs_sub_rpow_holderConjugate_le_of_le_one {p α t₀ w t : ℝ}
    (hp : 1 < p) (hα : 1 / p < α) (hα1 : α ≤ 1) (hw : t₀ ≤ w) (hwt : w ≤ t) :
    ∫ s in Ioo t₀ w, |(w - s) ^ (α - 1) - (t - s) ^ (α - 1)| ^ holderConjugate p ≤
      (t - w) ^ (holderConjugate p * (α - 1 / p)) /
        (holderConjugate p * (α - 1 / p)) := by
  have hq1 : 1 ≤ holderConjugate p := (one_lt_holderConjugate hp).le
  have hγ : 0 < holderConjugate p * (α - 1 / p) :=
    mul_pos (holderConjugate_pos hp) (sub_pos.mpr hα)
  have hr : -1 < holderConjugate p * (α - 1) :=
    neg_one_lt_holderConjugate_mul_sub_one hp hα
  have hint_lhs := integrableOn_abs_sub_rpow_holderConjugate_Ioo hp hα hw hwt
  have hint_w : IntegrableOn (fun s ↦ (w - s) ^ (holderConjugate p * (α - 1))) (Ioo t₀ w) volume :=
    integrableOn_sub_rpow_Ioo hr hw
  have hint_t_full : IntegrableOn (fun s ↦ (t - s) ^ (holderConjugate p * (α - 1)))
      (Ioo t₀ t) volume :=
    integrableOn_sub_rpow_Ioo hr (hw.trans hwt)
  have hint_t : IntegrableOn (fun s ↦ (t - s) ^ (holderConjugate p * (α - 1))) (Ioo t₀ w) volume :=
    hint_t_full.mono_set (Ioo_subset_Ioo_right hwt)
  have hle : ∫ s in Ioo t₀ w, |(w - s) ^ (α - 1) - (t - s) ^ (α - 1)| ^ holderConjugate p ≤
      ∫ s in Ioo t₀ w,
        ((w - s) ^ (holderConjugate p * (α - 1)) -
          (t - s) ^ (holderConjugate p * (α - 1))) := by
    refine setIntegral_mono_on hint_lhs (hint_w.sub hint_t) measurableSet_Ioo fun s hs ↦ ?_
    have hws : 0 < w - s := sub_pos.mpr hs.2
    have hts : 0 < t - s := hws.trans_le (sub_le_sub_right hwt s)
    have h_ord : (t - s) ^ (α - 1) ≤ (w - s) ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hws (sub_le_sub_right hwt s) (sub_nonpos.mpr hα1)
    rw [abs_of_nonneg (sub_nonneg.mpr h_ord)]
    refine (sub_rpow_le_rpow_sub (Real.rpow_nonneg hts.le _) h_ord hq1).trans_eq ?_
    rw [← Real.rpow_mul hws.le, ← Real.rpow_mul hts.le, mul_comm (α - 1)]
  have hsplit := setIntegral_Ioo_split hw hwt hint_t_full
  have h_int_sub :
      ∫ s in Ioo t₀ w,
        ((w - s) ^ (holderConjugate p * (α - 1)) -
          (t - s) ^ (holderConjugate p * (α - 1))) =
      (∫ s in Ioo t₀ w, (w - s) ^ (holderConjugate p * (α - 1))) -
        ((∫ s in Ioo t₀ t, (t - s) ^ (holderConjugate p * (α - 1))) -
          ∫ s in Ioo w t, (t - s) ^ (holderConjugate p * (α - 1))) := by
    rw [integral_sub hint_w hint_t, hsplit, add_sub_cancel_right]
  rw [h_int_sub,
    setIntegral_sub_rpow_holderConjugate_Ioo hp hα hw,
    setIntegral_sub_rpow_holderConjugate_Ioo hp hα (hw.trans hwt),
    setIntegral_sub_rpow_holderConjugate_Ioo hp hα hwt] at hle
  have h_mono : (w - t₀) ^ (holderConjugate p * (α - 1 / p)) ≤
      (t - t₀) ^ (holderConjugate p * (α - 1 / p)) :=
    Real.rpow_le_rpow (sub_nonneg.mpr hw) (sub_le_sub_right hwt t₀) hγ.le
  have h_div_le : (w - t₀) ^ (holderConjugate p * (α - 1 / p)) /
        (holderConjugate p * (α - 1 / p)) ≤
      (t - t₀) ^ (holderConjugate p * (α - 1 / p)) /
        (holderConjugate p * (α - 1 / p)) :=
    div_le_div_of_nonneg_right h_mono hγ.le
  linarith

/-- Helper power integral on $(a, b)$ when $b < w$ and $r + 1 < 0$:
$$\int_a^b (w - s)^r \, ds \le \frac{(w - b)^{r + 1}}{-(r + 1)}.$$ -/
theorem setIntegral_sub_rpow_le_of_lt {a b w r : ℝ}
    (hab : a ≤ b) (hbw : b < w) (hr : r + 1 < 0) :
    IntegrableOn (fun s ↦ (w - s) ^ r) (Ioo a b) volume ∧
      ∫ s in Ioo a b, (w - s) ^ r ≤ (w - b) ^ (r + 1) / -(r + 1) := by
  have hwb : 0 < w - b := sub_pos.mpr hbw
  have hwa : 0 < w - a := hwb.trans_le (sub_le_sub_left hab w)
  have hcont : ContinuousOn (fun s : ℝ ↦ (w - s) ^ r) (Icc a b) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
      Or.inl (sub_pos.mpr (lt_of_le_of_lt hs.2 hbw)).ne'
  have hint : IntegrableOn (fun s ↦ (w - s) ^ r) (Ioo a b) volume :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine ⟨hint, ?_⟩
  have h0_notMem : (0 : ℝ) ∉ uIcc (w - b) (w - a) := by
    rw [uIcc_of_le (sub_le_sub_left hab w)]
    intro h0
    linarith [h0.1]
  have hr_ne : r ≠ -1 := by linarith
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ r) w,
    integral_rpow (Or.inr ⟨hr_ne, h0_notMem⟩)]
  have h_neg : 0 < -(r + 1) := neg_pos.mpr hr
  have h_eq : ((w - a) ^ (r + 1) - (w - b) ^ (r + 1)) / (r + 1) =
      ((w - b) ^ (r + 1) - (w - a) ^ (r + 1)) / -(r + 1) := by
    rw [← neg_div_neg_eq, neg_sub]
  rw [h_eq]
  refine div_le_div_of_nonneg_right ?_ h_neg.le
  linarith [Real.rpow_nonneg hwa.le (r + 1)]

/-- Case 2 ($\alpha \in (1, 1 + 1/p)$) of the $L^{p'}$ kernel increment integral bound:
$$\int_{t_0}^w \big|(w - s)^{\alpha - 1} - (t - s)^{\alpha - 1}\big|^{p'} \, ds
  \le \left(\frac{1}{p'(1 + 1/p - \alpha)} + \frac{2^{p'(\alpha - 1/p)}}{p'(\alpha - 1/p)}\right)
      (t - w)^{p'(\alpha - 1/p)}.$$ -/
theorem setIntegral_abs_sub_rpow_holderConjugate_le_of_one_lt {p α t₀ w t : ℝ}
    (hp : 1 < p) (hα1 : 1 < α) (hα2 : α < 1 + 1 / p) (hw : t₀ ≤ w) (hwt : w ≤ t) :
    ∫ s in Ioo t₀ w, |(w - s) ^ (α - 1) - (t - s) ^ (α - 1)| ^ holderConjugate p ≤
      (1 / (holderConjugate p * (1 + 1 / p - α)) +
        (2 : ℝ) ^ (holderConjugate p * (α - 1 / p)) /
          (holderConjugate p * (α - 1 / p))) *
        (t - w) ^ (holderConjugate p * (α - 1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1p : 1 / p < 1 := (div_lt_one hp0).mpr hp
  have hα : 1 / p < α := h1p.trans hα1
  have hq : 0 < holderConjugate p := holderConjugate_pos hp
  have hγ : 0 < holderConjugate p * (α - 1 / p) := mul_pos hq (sub_pos.mpr hα)
  have hδ : 0 < holderConjugate p * (1 + 1 / p - α) :=
    mul_pos hq (by linarith)
  rcases hwt.eq_or_lt with rfl | hwt_lt
  · simp only [sub_self, abs_zero, Real.zero_rpow hq.ne', integral_zero,
      Real.zero_rpow hγ.ne', mul_zero, le_rfl]
  · let m := max t₀ (2 * w - t)
    have ht₀m : t₀ ≤ m := le_max_left _ _
    have hmw : m ≤ w := max_le hw (by linarith)
    have hint_all := integrableOn_abs_sub_rpow_holderConjugate_Ioo hp hα hw hwt_lt.le
    rw [setIntegral_Ioo_split ht₀m hmw hint_all, add_mul]
    refine add_le_add ?_ ?_
    · -- First subinterval `(t₀, m)`
      rcases le_or_gt (2 * w - t) t₀ with h_le | h_gt
      · have hm_eq : m = t₀ := max_eq_left h_le
        rw [hm_eq, Ioo_self, Measure.restrict_empty, integral_zero_measure]
        positivity
      · have hm_eq : m = 2 * w - t := max_eq_right h_gt.le
        have hmw_lt : m < w := by linarith
        have hwm : w - m = t - w := by linarith
        have hr_eq : holderConjugate p * (α - 2) + 1 =
            -(holderConjugate p * (1 + 1 / p - α)) := by
          rw [holderConjugate_mul_sub_two hp]
          ring
        have hr_neg : holderConjugate p * (α - 2) + 1 < 0 := by
          rw [hr_eq]
          exact neg_lt_zero.mpr hδ
        have h_pow_int := setIntegral_sub_rpow_le_of_lt ht₀m hmw_lt hr_neg
        have h_pt : ∫ s in Ioo t₀ m,
            |(w - s) ^ (α - 1) - (t - s) ^ (α - 1)| ^ holderConjugate p ≤
            ∫ s in Ioo t₀ m,
              (t - w) ^ holderConjugate p * (w - s) ^ (holderConjugate p * (α - 2)) := by
          refine setIntegral_mono_on (hint_all.mono_set (Ioo_subset_Ioo_right hmw))
            (h_pow_int.1.const_mul _) measurableSet_Ioo fun s hs ↦ ?_
          have hws : 0 < w - s := sub_pos.mpr (hs.2.trans_le hmw)
          have hts : 0 < t - s := hws.trans (sub_lt_sub_right hwt_lt s)
          have h_ord : (w - s) ^ (α - 1) ≤ (t - s) ^ (α - 1) :=
            Real.rpow_le_rpow hws.le (sub_le_sub_right hwt_lt.le s) (sub_pos.mpr hα1).le
          have h_mvt : (t - s) ^ (α - 1) - (w - s) ^ (α - 1) ≤
              (t - w) * (w - s) ^ (α - 2) := by
            have h1 := rpow_sub_rpow_le_sub_mul_rpow_sub_one hws
              (sub_le_sub_right hwt_lt.le s) (by linarith : α - 1 ≤ 1)
            have hsub1 : (t - s) - (w - s) = t - w := by ring
            have hsub2 : α - 1 - 1 = α - 2 := by ring
            rwa [hsub1, hsub2] at h1
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h_ord)]
          refine (Real.rpow_le_rpow (sub_nonneg.mpr h_ord) h_mvt hq.le).trans_eq ?_
          rw [Real.mul_rpow (sub_pos.mpr hwt_lt).le (Real.rpow_nonneg hws.le _),
            ← Real.rpow_mul hws.le, mul_comm (α - 2)]
        refine h_pt.trans ?_
        rw [integral_const_mul]
        have h_mul := mul_le_mul_of_nonneg_left h_pow_int.2
          (Real.rpow_nonneg (sub_pos.mpr hwt_lt).le (holderConjugate p))
        refine h_mul.trans_eq ?_
        rw [hwm, hr_eq, neg_neg, ← mul_div_assoc,
          ← Real.rpow_add (sub_pos.mpr hwt_lt)]
        have hexp : holderConjugate p + -(holderConjugate p * (1 + 1 / p - α)) =
            holderConjugate p * (α - 1 / p) := by ring
        rw [hexp, one_div_mul_eq_div]
    · -- Second subinterval `(m, w)`
      have hr : -1 < holderConjugate p * (α - 1) :=
        neg_one_lt_holderConjugate_mul_sub_one hp hα
      have hint_t_mt : IntegrableOn (fun s ↦ (t - s) ^ (holderConjugate p * (α - 1)))
          (Ioo m t) volume :=
        integrableOn_sub_rpow_Ioo hr (hmw.trans hwt_lt.le)
      have hint_t_mw : IntegrableOn (fun s ↦ (t - s) ^ (holderConjugate p * (α - 1)))
          (Ioo m w) volume :=
        hint_t_mt.mono_set (Ioo_subset_Ioo_right hwt_lt.le)
      have h_pt : ∫ s in Ioo m w,
          |(w - s) ^ (α - 1) - (t - s) ^ (α - 1)| ^ holderConjugate p ≤
          ∫ s in Ioo m w, (t - s) ^ (holderConjugate p * (α - 1)) := by
        refine setIntegral_mono_on (hint_all.mono_set (Ioo_subset_Ioo_left ht₀m))
          hint_t_mw measurableSet_Ioo fun s hs ↦ ?_
        have hws : 0 < w - s := sub_pos.mpr hs.2
        have hts : 0 < t - s := hws.trans (sub_lt_sub_right hwt_lt s)
        have h_ord : (w - s) ^ (α - 1) ≤ (t - s) ^ (α - 1) :=
          Real.rpow_le_rpow hws.le (sub_le_sub_right hwt_lt.le s) (sub_pos.mpr hα1).le
        have h_le : (t - s) ^ (α - 1) - (w - s) ^ (α - 1) ≤ (t - s) ^ (α - 1) :=
          sub_le_self _ (Real.rpow_nonneg hws.le _)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h_ord)]
        refine (Real.rpow_le_rpow (sub_nonneg.mpr h_ord) h_le hq.le).trans_eq ?_
        rw [← Real.rpow_mul hts.le, mul_comm (α - 1)]
      have h_sub_mt : ∫ s in Ioo m w, (t - s) ^ (holderConjugate p * (α - 1)) ≤
          ∫ s in Ioo m t, (t - s) ^ (holderConjugate p * (α - 1)) := by
        refine setIntegral_mono_set hint_t_mt ?_
          (Eventually.of_forall (Ioo_subset_Ioo_right hwt_lt.le))
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact Real.rpow_nonneg (sub_pos.mpr hs.2).le _
      have h_tm : t - m ≤ 2 * (t - w) := by
        have h2w : 2 * w - t ≤ m := le_max_right _ _
        linarith
      calc ∫ s in Ioo m w, |(w - s) ^ (α - 1) - (t - s) ^ (α - 1)| ^ holderConjugate p
          ≤ ∫ s in Ioo m t, (t - s) ^ (holderConjugate p * (α - 1)) := h_pt.trans h_sub_mt
        _ = (t - m) ^ (holderConjugate p * (α - 1 / p)) /
              (holderConjugate p * (α - 1 / p)) :=
            setIntegral_sub_rpow_holderConjugate_Ioo hp hα (hmw.trans hwt_lt.le)
        _ ≤ (2 * (t - w)) ^ (holderConjugate p * (α - 1 / p)) /
              (holderConjugate p * (α - 1 / p)) :=
            div_le_div_of_nonneg_right
              (Real.rpow_le_rpow (sub_nonneg.mpr (hmw.trans hwt_lt.le)) h_tm hγ.le) hγ.le
        _ = (2 : ℝ) ^ (holderConjugate p * (α - 1 / p)) /
              (holderConjugate p * (α - 1 / p)) *
              (t - w) ^ (holderConjugate p * (α - 1 / p)) := by
            rw [Real.mul_rpow zero_le_two (sub_pos.mpr hwt_lt).le, div_mul_eq_mul_div]

/-- The explicit $L^{p'}$ kernel increment constant $C_I(\alpha, p)$ for $p \in (1, \infty)$ and
$\alpha \in (1/p, 1 + 1/p)$:
$$C_I(\alpha, p) :=
  \left(\frac{1}{p'(1 + 1/p - \alpha)}
    + \frac{2^{p'(\alpha - 1/p)}}{p'(\alpha - 1/p)}\right)^{1/p'}.$$ -/
noncomputable def supercriticalKernelIncConst (α p : ℝ) : ℝ :=
  (1 / (holderConjugate p * (1 + 1 / p - α)) +
    (2 : ℝ) ^ (holderConjugate p * (α - 1 / p)) /
      (holderConjugate p * (α - 1 / p))) ^ (1 / holderConjugate p)

theorem supercriticalKernelIncConst_def (α p : ℝ) :
    supercriticalKernelIncConst α p =
      (1 / (holderConjugate p * (1 + 1 / p - α)) +
        (2 : ℝ) ^ (holderConjugate p * (α - 1 / p)) /
          (holderConjugate p * (α - 1 / p))) ^ (1 / holderConjugate p) :=
  rfl

theorem supercriticalKernelIncConst_pos {p α : ℝ}
    (hp : 1 < p) (hα1 : 1 / p < α) (hα2 : α < 1 + 1 / p) :
    0 < supercriticalKernelIncConst α p := by
  have hq : 0 < holderConjugate p := holderConjugate_pos hp
  have hγ : 0 < holderConjugate p * (α - 1 / p) := mul_pos hq (sub_pos.mpr hα1)
  have hδ : 0 < holderConjugate p * (1 + 1 / p - α) := mul_pos hq (by linarith)
  unfold supercriticalKernelIncConst
  positivity

/-- Uniform $L^{p'}$ kernel increment estimate for $p \in (1, \infty)$,
$\alpha \in (1/p, 1 + 1/p)$, and $t_0 \le w \le t$:
$$\left(\int_{t_0}^w \big|(w - s)^{\alpha - 1} - (t - s)^{\alpha - 1}\big|^{p'} \, ds\right)^{1/p'}
  \le C_I(\alpha, p) (t - w)^{\alpha - 1/p}.$$ -/
theorem rpow_setIntegral_abs_sub_rpow_holderConjugate_le {p α t₀ w t : ℝ}
    (hp : 1 < p) (hα1 : 1 / p < α) (hα2 : α < 1 + 1 / p)
    (hw : t₀ ≤ w) (hwt : w ≤ t) :
    (∫ s in Ioo t₀ w,
        |(w - s) ^ (α - 1) - (t - s) ^ (α - 1)| ^ holderConjugate p) ^
      (1 / holderConjugate p) ≤
      supercriticalKernelIncConst α p * (t - w) ^ (α - 1 / p) := by
  have hq : 0 < holderConjugate p := holderConjugate_pos hp
  have hγ : 0 < holderConjugate p * (α - 1 / p) := mul_pos hq (sub_pos.mpr hα1)
  have hδ : 0 < holderConjugate p * (1 + 1 / p - α) := mul_pos hq (by linarith)
  let A := 1 / (holderConjugate p * (1 + 1 / p - α)) +
    (2 : ℝ) ^ (holderConjugate p * (α - 1 / p)) / (holderConjugate p * (α - 1 / p))
  have hA_pos : 0 < A := by positivity
  have h_int_le :
      ∫ s in Ioo t₀ w, |(w - s) ^ (α - 1) - (t - s) ^ (α - 1)| ^ holderConjugate p ≤
        A * (t - w) ^ (holderConjugate p * (α - 1 / p)) := by
    rcases le_or_gt α 1 with hle1 | hgt1
    · refine (setIntegral_abs_sub_rpow_holderConjugate_le_of_le_one hp hα1 hle1 hw hwt).trans ?_
      have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (holderConjugate p * (α - 1 / p)) :=
        Real.one_le_rpow one_le_two hγ.le
      have hA_ge : 1 / (holderConjugate p * (α - 1 / p)) ≤ A := by
        dsimp [A]
        have h_div : 1 / (holderConjugate p * (α - 1 / p)) ≤
            (2 : ℝ) ^ (holderConjugate p * (α - 1 / p)) / (holderConjugate p * (α - 1 / p)) :=
          div_le_div_of_nonneg_right h2_ge hγ.le
        linarith [one_div_pos.mpr hδ]
      rw [← one_div_mul_eq_div]
      exact mul_le_mul_of_nonneg_right hA_ge (Real.rpow_nonneg (sub_nonneg.mpr hwt) _)
    · exact setIntegral_abs_sub_rpow_holderConjugate_le_of_one_lt hp hgt1 hα2 hw hwt
  have h_nn : 0 ≤ ∫ s in Ioo t₀ w,
      |(w - s) ^ (α - 1) - (t - s) ^ (α - 1)| ^ holderConjugate p :=
    integral_nonneg fun s ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hexp : holderConjugate p * (α - 1 / p) * (1 / holderConjugate p) = α - 1 / p := by
    field_simp [hq.ne']
  calc (∫ s in Ioo t₀ w,
        |(w - s) ^ (α - 1) - (t - s) ^ (α - 1)| ^ holderConjugate p) ^
        (1 / holderConjugate p)
      ≤ (A * (t - w) ^ (holderConjugate p * (α - 1 / p))) ^ (1 / holderConjugate p) :=
        Real.rpow_le_rpow h_nn h_int_le (one_div_nonneg.mpr hq.le)
    _ = supercriticalKernelIncConst α p * (t - w) ^ (α - 1 / p) := by
        rw [Real.mul_rpow hA_pos.le (Real.rpow_nonneg (sub_nonneg.mpr hwt) _),
          ← Real.rpow_mul (sub_nonneg.mpr hwt), hexp]
        rfl

/-- Upper bound on the nonlocal increment term $\mathcal{H}_w(t)$ (`rlRightTermH`, lines 362–382):
for $p \in (1, \infty)$, $\alpha \in (1/p, 1 + 1/p)$, $f \in L^p(t_0, t_1; X)$, and
$t_0 \le w \le t \le t_1$,
$$\mathrm{rlRightTermH}\ \alpha\ t_0\ w\ f\ t
  \le \frac{C_I(\alpha, p)}{\Gamma(\alpha)} (t - w)^{\alpha - 1/p} \|f\|_{L^p(t_0, t_1; X)}.$$ -/
theorem rlRightTermH_le {p α t₀ t₁ w t : ℝ}
    (hp : 1 < p) (hα1 : 1 / p < α) (hα2 : α < 1 + 1 / p) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f)
    (hw : t₀ ≤ w) (hwt : w ≤ t) (ht : t ≤ t₁) :
    rlRightTermH α t₀ w f t ≤
      supercriticalKernelIncConst α p / Real.Gamma α *
        (t - w) ^ (α - 1 / p) * bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα0 : 0 < α := (one_div_pos.mpr hp0).trans hα1
  have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hφ := memLp_sub_rpow_sub_sub_rpow_Ioo hp hα1 hw hwt
  have hholder := (integrableOn_mul_norm_and_le_of_memLp_Ioo hp hφ hf le_rfl (hwt.trans ht)).2
  have hker := rpow_setIntegral_abs_sub_rpow_holderConjugate_le hp hα1 hα2 hw hwt
  rw [rlRightTermH_def]
  calc (Real.Gamma α)⁻¹ *
        ∫ s in Ioo t₀ w, |(w - s) ^ (α - 1) - (t - s) ^ (α - 1)| * ‖f s‖
      ≤ (Real.Gamma α)⁻¹ *
          ((∫ s in Ioo t₀ w,
              |(w - s) ^ (α - 1) - (t - s) ^ (α - 1)| ^ holderConjugate p) ^
            (1 / holderConjugate p) * bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f) :=
        mul_le_mul_of_nonneg_left hholder (inv_nonneg.mpr hΓ.le)
    _ ≤ (Real.Gamma α)⁻¹ *
          (supercriticalKernelIncConst α p * (t - w) ^ (α - 1 / p) *
            bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hker (bochnerLpNorm_nonneg _ _ _ _))
          (inv_nonneg.mpr hΓ.le)
    _ = supercriticalKernelIncConst α p / Real.Gamma α *
          (t - w) ^ (α - 1 / p) * bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
        ring

/-- The explicit Hölder seminorm constant $M(\alpha, p)$ from `\eqref{novaeq03}` (line 385):
$$M(\alpha, p) :=
  \frac{\big(p'(\alpha - 1/p)\big)^{-1/p'} + C_I(\alpha, p)}{\Gamma(\alpha)}.$$ -/
noncomputable def supercriticalHolderSeminormConst (α p : ℝ) : ℝ :=
  (1 / (holderConjugate p * (α - 1 / p)) ^ (1 / holderConjugate p) +
    supercriticalKernelIncConst α p) / Real.Gamma α

theorem supercriticalHolderSeminormConst_def (α p : ℝ) :
    supercriticalHolderSeminormConst α p =
      (1 / (holderConjugate p * (α - 1 / p)) ^ (1 / holderConjugate p) +
        supercriticalKernelIncConst α p) / Real.Gamma α :=
  rfl

theorem supercriticalHolderSeminormConst_pos {p α : ℝ}
    (hp : 1 < p) (hα1 : 1 / p < α) (hα2 : α < 1 + 1 / p) :
    0 < supercriticalHolderSeminormConst α p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα0 : 0 < α := (one_div_pos.mpr hp0).trans hα1
  have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hq : 0 < holderConjugate p := holderConjugate_pos hp
  have hγ : 0 < holderConjugate p * (α - 1 / p) := mul_pos hq (sub_pos.mpr hα1)
  have hCI : 0 < supercriticalKernelIncConst α p :=
    supercriticalKernelIncConst_pos hp hα1 hα2
  unfold supercriticalHolderSeminormConst
  positivity

/-- **Inequality `\eqref{novaeq03}`** (line 385):
For $p \in (1, \infty)$, $\alpha \in (1/p, 1 + 1/p)$, $f \in L^p(t_0, t_1; X)$, and all
$t, w \in [t_0, t_1]$,
$$\|J_{t_0, t}^\alpha f(t) - J_{t_0, w}^\alpha f(w)\|_X
  \le M(\alpha, p) |t - w|^{\alpha - 1/p} \|f\|_{L^p(t_0, t_1; X)}.$$ -/
theorem norm_rlFractionalIntegral_sub_le_novaeq03 [NormedSpace ℝ X]
    {p α t₀ t₁ t w : ℝ} (hp : 1 < p) (hα1 : 1 / p < α) (hα2 : α < 1 + 1 / p)
    {f : ℝ → X} (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f)
    (ht : t ∈ Icc t₀ t₁) (hw : w ∈ Icc t₀ t₁) :
    ‖rlFractionalIntegral α t₀ f t - rlFractionalIntegral α t₀ f w‖ ≤
      supercriticalHolderSeminormConst α p * |t - w| ^ (α - 1 / p) *
        bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
  have h_le : ∀ u ∈ Icc t₀ t₁, ∀ v ∈ Icc t₀ t₁, u ≤ v →
      ‖rlFractionalIntegral α t₀ f v - rlFractionalIntegral α t₀ f u‖ ≤
        supercriticalHolderSeminormConst α p * (v - u) ^ (α - 1 / p) *
          bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
    intro u hu v hv huv
    have h0 := norm_rlFractionalIntegral_sub_le_cont00 hp hα1 hf hu.1 huv hv.2
    have hH := rlRightTermH_le hp hα1 hα2 hf hu.1 huv hv.2
    have hI := rlRightTermI_le hp hα1 hf hu.1 huv hv.2
    refine h0.trans ((add_le_add hH hI).trans_eq ?_)
    unfold supercriticalHolderSeminormConst
    ring
  rcases le_total w t with hwt | htw
  · rw [abs_of_nonneg (sub_nonneg.mpr hwt)]
    exact h_le w hw t ht hwt
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htw)]
    exact h_le t ht w hw htw

/-- Sub-exponent Hölder increment bound on $[t_0, t_1]$ for any $q \in (0, \alpha - 1/p]$:
$$\|J_{t_0, t}^\alpha f(t) - J_{t_0, w}^\alpha f(w)\|_X
  \le M(\alpha, p) (t_1 - t_0)^{\alpha - 1/p - q} |t - w|^q \|f\|_{L^p(t_0, t_1; X)}.$$ -/
theorem norm_rlFractionalIntegral_sub_le_subexponent [NormedSpace ℝ X]
    {p α q t₀ t₁ t w : ℝ} (hp : 1 < p) (hα1 : 1 / p < α) (hα2 : α < 1 + 1 / p)
    (hq : q ≤ α - 1 / p) {f : ℝ → X} (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f)
    (ht : t ∈ Icc t₀ t₁) (hw : w ∈ Icc t₀ t₁) :
    ‖rlFractionalIntegral α t₀ f t - rlFractionalIntegral α t₀ f w‖ ≤
      supercriticalHolderSeminormConst α p * (t₁ - t₀) ^ (α - 1 / p - q) *
        |t - w| ^ q * bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
  have h0 := norm_rlFractionalIntegral_sub_le_novaeq03 hp hα1 hα2 hf ht hw
  have hM : 0 ≤ supercriticalHolderSeminormConst α p :=
    (supercriticalHolderSeminormConst_pos hp hα1 hα2).le
  have htw_le : |t - w| ≤ t₁ - t₀ := by
    rw [abs_sub_le_iff]
    exact ⟨by linarith [ht.2, hw.1], by linarith [hw.2, ht.1]⟩
  have h_rpow : |t - w| ^ (α - 1 / p) ≤ (t₁ - t₀) ^ (α - 1 / p - q) * |t - w| ^ q := by
    rcases eq_or_lt_of_le (abs_nonneg (t - w)) with h_zero | h_pos
    · have hαp : 0 < α - 1 / p := sub_pos.mpr hα1
      rw [← h_zero, Real.zero_rpow hαp.ne']
      exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (ht.1.trans ht.2)) _)
        (Real.rpow_nonneg le_rfl q)
    · have hexp : α - 1 / p = (α - 1 / p - q) + q := by ring
      conv_lhs => rw [hexp, Real.rpow_add h_pos]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow h_pos.le htw_le (sub_nonneg.mpr hq))
        (Real.rpow_nonneg h_pos.le q)
  refine h0.trans ?_
  calc supercriticalHolderSeminormConst α p * |t - w| ^ (α - 1 / p) *
        bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f
      ≤ supercriticalHolderSeminormConst α p *
          ((t₁ - t₀) ^ (α - 1 / p - q) * |t - w| ^ q) *
          bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_rpow hM)
          (bochnerLpNorm_nonneg _ _ _ _)
    _ = supercriticalHolderSeminormConst α p * (t₁ - t₀) ^ (α - 1 / p - q) *
          |t - w| ^ q * bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
        ring

/-! ## Section 2: Theorem 3 (`\label{lebsguecontinuity2}`, lines 340–343) -/

/-- Hölder space membership $J_{t_0, \cdot}^\alpha f \in H^{0, q}([t_0, t_1]; X)$ for
$p \in (1, \infty)$, $\alpha \in (1/p, 1 + 1/p)$, $q \le \alpha - 1/p$, and
$f \in L^p(t_0, t_1; X)$. -/
theorem memHolderSpace_zero_rlFractionalIntegral_of_le [NormedSpace ℝ X]
    {p α q t₀ t₁ : ℝ} (hp : 1 < p) (hα1 : 1 / p < α) (hα2 : α < 1 + 1 / p)
    (hq : q ≤ α - 1 / p) (ht : t₀ ≤ t₁) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    MemHolderSpace 0 q t₀ t₁ (rlFractionalIntegral α t₀ f) := by
  rw [memHolderSpace_zero_iff]
  refine ⟨continuousOn_rlFractionalIntegral hp hα1 hf, ?_⟩
  let C := supercriticalHolderSeminormConst α p * (t₁ - t₀) ^ (α - 1 / p - q) *
    bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f
  have hC_nn : 0 ≤ C := by
    have hM := (supercriticalHolderSeminormConst_pos hp hα1 hα2).le
    have hpow : 0 ≤ (t₁ - t₀) ^ (α - 1 / p - q) :=
      Real.rpow_nonneg (sub_nonneg.mpr ht) _
    have hlp := bochnerLpNorm_nonneg (ENNReal.ofReal p) t₀ t₁ f
    positivity
  refine ⟨C + 1, by linarith, fun t ht_mem s hs_mem ↦ ?_⟩
  have h1 := norm_rlFractionalIntegral_sub_le_subexponent hp hα1 hα2 hq hf ht_mem hs_mem
  have h2 : C * |t - s| ^ q ≤ (C + 1) * |t - s| ^ q :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)
  exact (h1.trans_eq (by ring : C * |t - s| ^ q = _).symm).trans h2

/-- Hölder space membership $J_{t_0, \cdot}^\alpha f \in H^{0, \alpha - 1/p}([t_0, t_1]; X)$
for $p \in (1, \infty)$, $\alpha \in (1/p, 1 + 1/p)$, and $f \in L^p(t_0, t_1; X)$
(Theorem 3, lines 340–343). -/
theorem memHolderSpace_zero_rlFractionalIntegral [NormedSpace ℝ X]
    {p α t₀ t₁ : ℝ} (hp : 1 < p) (hα1 : 1 / p < α) (hα2 : α < 1 + 1 / p)
    (ht : t₀ ≤ t₁) {f : ℝ → X} (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    MemHolderSpace 0 (α - 1 / p) t₀ t₁ (rlFractionalIntegral α t₀ f) :=
  memHolderSpace_zero_rlFractionalIntegral_of_le hp hα1 hα2 le_rfl ht hf

/-- Bound on the Hölder seminorm $[J_{t_0, \cdot}^\alpha f]_{H^{0, q}([t_0, t_1]; X)}$ for
$q \le \alpha - 1/p$. -/
theorem holderSeminorm_rlFractionalIntegral_le_subexponent [NormedSpace ℝ X]
    {p α q t₀ t₁ : ℝ} (hp : 1 < p) (hα1 : 1 / p < α) (hα2 : α < 1 + 1 / p)
    (hq : q ≤ α - 1 / p) (ht : t₀ < t₁) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    holderSeminorm q t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
      supercriticalHolderSeminormConst α p * (t₁ - t₀) ^ (α - 1 / p - q) *
        bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
  refine holderSeminorm_le_of_forall_le ht fun t ht_mem s hs_mem ↦ ?_
  exact (norm_rlFractionalIntegral_sub_le_subexponent hp hα1 hα2 hq hf ht_mem hs_mem).trans_eq
    (by ring)

/-- Bound on the Hölder seminorm
$[J_{t_0, \cdot}^\alpha f]_{H^{0, \alpha - 1/p}([t_0, t_1]; X)}$. -/
theorem holderSeminorm_rlFractionalIntegral_le [NormedSpace ℝ X]
    {p α t₀ t₁ : ℝ} (hp : 1 < p) (hα1 : 1 / p < α) (hα2 : α < 1 + 1 / p)
    (ht : t₀ < t₁) {f : ℝ → X} (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    holderSeminorm (α - 1 / p) t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
      supercriticalHolderSeminormConst α p * bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
  simpa using holderSeminorm_rlFractionalIntegral_le_subexponent hp hα1 hα2 le_rfl ht hf

/-- **Theorem 3** (`\label{lebsguecontinuity2}`, lines 340–343):
Assume that $p \in (1, \infty)$, $\alpha \in (1/p, 1 + 1/p)$, and $t_0 < t_1$. There exists
$K = K(\alpha, p, t_0, t_1) > 0$ such that for every $f \in L^p(t_0, t_1; X)$,
$J_{t_0, t}^\alpha f \in H^{0, \alpha - 1/p}([t_0, t_1]; X)$ and
$$\|J_{t_0, \cdot}^\alpha f\|_{H^{0, \alpha - 1/p}([t_0, t_1]; X)}
  \le K \left[\int_{t_0}^{t_1} \|f(s)\|_X^p \, ds\right]^{1/p}.$$ -/
theorem lebsguecontinuity2 [NormedSpace ℝ X]
    {p α t₀ t₁ : ℝ} (hp : 1 < p) (hα1 : 1 / p < α) (hα2 : α < 1 + 1 / p) (ht : t₀ < t₁) :
    ∃ K > 0, ∀ f : ℝ → X, MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f →
      MemHolderSpace 0 (α - 1 / p) t₀ t₁ (rlFractionalIntegral α t₀ f) ∧
        holderNorm 0 (α - 1 / p) t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
          K * (∫ s in Icc t₀ t₁, ‖f s‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨supercriticalSupConst α p t₀ t₁ + supercriticalHolderSeminormConst α p,
    add_pos (supercriticalSupConst_pos hp hα1 ht)
      (supercriticalHolderSeminormConst_pos hp hα1 hα2),
    fun f hf ↦ ⟨memHolderSpace_zero_rlFractionalIntegral hp hα1 hα2 ht.le hf, ?_⟩⟩
  rw [holderNorm_zero, ← bochnerLpNorm_ofReal_eq_integral_rpow hp0 hf, add_mul]
  exact add_le_add (cZeroNorm_rlFractionalIntegral_le hp hα1 ht.le hf)
    (holderSeminorm_rlFractionalIntegral_le hp hα1 hα2 ht hf)

/-- Sub-exponent form of **Theorem 3** (Section 1 item (ii)(d), line 176):
For $p \in (1, \infty)$, $\alpha \in (1/p, 1 + 1/p)$, $q \in (0, \alpha - 1/p]$, and $t_0 < t_1$,
there exists $K > 0$ such that for every $f \in L^p(t_0, t_1; X)$,
$J_{t_0, t}^\alpha f \in H^{0, q}([t_0, t_1]; X)$ and
$\|J_{t_0, \cdot}^\alpha f\|_{H^{0, q}([t_0, t_1]; X)} \le K \|f\|_{L^p(t_0, t_1; X)}$. -/
theorem lebsguecontinuity2_subexponent [NormedSpace ℝ X]
    {p α q t₀ t₁ : ℝ} (hp : 1 < p) (hα1 : 1 / p < α) (hα2 : α < 1 + 1 / p)
    (hq : q ≤ α - 1 / p) (ht : t₀ < t₁) :
    ∃ K > 0, ∀ f : ℝ → X, MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f →
      MemHolderSpace 0 q t₀ t₁ (rlFractionalIntegral α t₀ f) ∧
        holderNorm 0 q t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
          K * (∫ s in Icc t₀ t₁, ‖f s‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hK_pos : 0 < supercriticalSupConst α p t₀ t₁ +
      supercriticalHolderSeminormConst α p * (t₁ - t₀) ^ (α - 1 / p - q) :=
    add_pos (supercriticalSupConst_pos hp hα1 ht)
      (mul_pos (supercriticalHolderSeminormConst_pos hp hα1 hα2)
        (Real.rpow_pos_of_pos (sub_pos.mpr ht) _))
  refine ⟨supercriticalSupConst α p t₀ t₁ +
      supercriticalHolderSeminormConst α p * (t₁ - t₀) ^ (α - 1 / p - q),
    hK_pos, fun f hf ↦ ⟨memHolderSpace_zero_rlFractionalIntegral_of_le hp hα1 hα2 hq ht.le hf, ?_⟩⟩
  rw [holderNorm_zero, ← bochnerLpNorm_ofReal_eq_integral_rpow hp0 hf, add_mul]
  exact add_le_add (cZeroNorm_rlFractionalIntegral_le hp hα1 ht.le hf)
    (holderSeminorm_rlFractionalIntegral_le_subexponent hp hα1 hα2 hq ht hf)

/-! ## Section 3: Classical Iterated Derivatives and Corollary 4 -/

section ClassicalIteratedDeriv

variable [NormedSpace ℝ X] [CompleteSpace X]

/-- Classical Fundamental Theorem of Calculus for $J_{t_0, t}^1 g$ on $[t_0, t_1]$:
if $g \in C([t_0, t_1]; X)$, then $J_{t_0, \cdot}^1 g$ has classical derivative $g(t)$ within
$[t_0, t_1]$ at every $t \in [t_0, t_1]$. -/
theorem hasDerivWithinAt_rlFractionalIntegral_one {t₀ t₁ t : ℝ} {g : ℝ → X}
    (hg : ContinuousOn g (Icc t₀ t₁)) (ht : t ∈ Icc t₀ t₁) :
    HasDerivWithinAt (rlFractionalIntegral 1 t₀ g) (g t) (Icc t₀ t₁) t := by
  have : Fact (t ∈ Icc t₀ t₁) := ⟨ht⟩
  have hg_int : IntervalIntegrable g volume t₀ t :=
    (hg.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hmeas : StronglyMeasurableAtFilter g (𝓝[Icc t₀ t₁] t) :=
    hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
  have hderiv : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) (Icc t₀ t₁) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hg_int hmeas (hg t ht)
  exact hderiv.congr (fun u hu ↦ rlFractionalIntegral_one_eq_intervalIntegral g hu.1)
    (rlFractionalIntegral_one_eq_intervalIntegral g ht.1)

/-- For $t_0 < t_1$ and $g \in C([t_0, t_1]; X)$,
$\mathrm{derivWithin}\ (J_{t_0, \cdot}^1 g)\ [t_0, t_1] = g$ on $[t_0, t_1]$. -/
theorem derivWithin_rlFractionalIntegral_one_eq {t₀ t₁ : ℝ} (ht : t₀ < t₁) {g : ℝ → X}
    (hg : ContinuousOn g (Icc t₀ t₁)) :
    EqOn (derivWithin (rlFractionalIntegral 1 t₀ g) (Icc t₀ t₁)) g (Icc t₀ t₁) :=
  fun t ht_mem ↦
    (hasDerivWithinAt_rlFractionalIntegral_one hg ht_mem).derivWithin
      (uniqueDiffOn_Icc ht t ht_mem)

/-- For $t_0 < t_1$ and $g \in C([t_0, t_1]; X)$, $J_{t_0, \cdot}^1 g \in C^1([t_0, t_1]; X)$. -/
theorem contDiffOn_one_rlFractionalIntegral_one {t₀ t₁ : ℝ} (ht : t₀ < t₁) {g : ℝ → X}
    (hg : ContinuousOn g (Icc t₀ t₁)) :
    ContDiffOn ℝ 1 (rlFractionalIntegral 1 t₀ g) (Icc t₀ t₁) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc ht)]
  refine ⟨fun t ht_mem ↦
      (hasDerivWithinAt_rlFractionalIntegral_one hg ht_mem).differentiableWithinAt,
    hg.congr fun t ht_mem ↦ derivWithin_rlFractionalIntegral_one_eq ht hg ht_mem⟩

/-- For $p > 1$, $\alpha > 1 + 1/p$, and $f \in L^p(t_0, t_1; X)$, the fractional integral
$J_{t_0, \cdot}^\alpha f$ has classical derivative $J_{t_0, \cdot}^{\alpha - 1} f(t)$ within
$[t_0, t_1]$ at every $t \in [t_0, t_1]$. -/
theorem hasDerivWithinAt_rlFractionalIntegral {p α t₀ t₁ t : ℝ}
    (hp : 1 < p) (hα : 1 + 1 / p < α) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) (ht : t ∈ Icc t₀ t₁) :
    HasDerivWithinAt (rlFractionalIntegral α t₀ f)
      (rlFractionalIntegral (α - 1) t₀ f t) (Icc t₀ t₁) t := by
  have hα1 : 1 / p < α - 1 := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα1_pos : 0 < α - 1 := (one_div_pos.mpr hp0).trans hα1
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hf1 : MemBochnerLp 1 t₀ t₁ f :=
    memLp_one_iff_integrable.mpr (hf.integrableOn hp1)
  have hg_cont : ContinuousOn (rlFractionalIntegral (α - 1) t₀ f) (Icc t₀ t₁) :=
    continuousOn_rlFractionalIntegral hp hα1 hf
  have hderiv := hasDerivWithinAt_rlFractionalIntegral_one hg_cont ht
  have hcomp : ∀ u ∈ Icc t₀ t₁,
      rlFractionalIntegral α t₀ f u =
        rlFractionalIntegral 1 t₀ (rlFractionalIntegral (α - 1) t₀ f) u := by
    intro u hu
    have h := rlFractionalIntegral_comp_apply_of_one_le zero_lt_one hα1_pos
      (by linarith) hu.2 hf1
    simpa [add_sub_cancel] using h.symm
  exact hderiv.congr (fun u hu ↦ hcomp u hu) (hcomp t ht)

/-- For $p > 1$, $\alpha > 1 + 1/p$, $t_0 < t_1$, and $f \in L^p(t_0, t_1; X)$,
$\mathrm{derivWithin}\ (J_{t_0, \cdot}^\alpha f)\ [t_0, t_1] = J_{t_0, \cdot}^{\alpha - 1} f$
on $[t_0, t_1]$. -/
theorem derivWithin_rlFractionalIntegral_eq {p α t₀ t₁ : ℝ}
    (hp : 1 < p) (hα : 1 + 1 / p < α) (ht : t₀ < t₁) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    EqOn (derivWithin (rlFractionalIntegral α t₀ f) (Icc t₀ t₁))
      (rlFractionalIntegral (α - 1) t₀ f) (Icc t₀ t₁) :=
  fun t ht_mem ↦
    (hasDerivWithinAt_rlFractionalIntegral hp hα hf ht_mem).derivWithin
      (uniqueDiffOn_Icc ht t ht_mem)

/-- For $p \in (1, \infty)$, $n \in \mathbb{N}$, $\alpha > n + 1/p$, $t_0 < t_1$, and
$f \in L^p(t_0, t_1; X)$, $J_{t_0, \cdot}^\alpha f$ belongs to $C^n([t_0, t_1]; X)$. -/
theorem contDiffOn_rlFractionalIntegral {p α t₀ t₁ : ℝ} {n : ℕ}
    (hp : 1 < p) (hα : (n : ℝ) + 1 / p < α) (ht : t₀ < t₁) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    ContDiffOn ℝ n (rlFractionalIntegral α t₀ f) (Icc t₀ t₁) := by
  induction n generalizing α with
  | zero =>
    rw [Nat.cast_zero, zero_add] at hα
    exact contDiffOn_zero.mpr (continuousOn_rlFractionalIntegral hp hα hf)
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one] at hα
    have hα1 : 1 + 1 / p < α := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hα_sub : (n : ℝ) + 1 / p < α - 1 := by linarith
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc ht)]
    refine ⟨fun t ht_mem ↦
        (hasDerivWithinAt_rlFractionalIntegral hp hα1 hf ht_mem).differentiableWithinAt,
      by simp, ?_⟩
    exact (ih hα_sub).congr fun t ht_mem ↦
      derivWithin_rlFractionalIntegral_eq hp hα1 ht hf ht_mem

/-- For $p \in (1, \infty)$, $j \in \mathbb{N}$, $\alpha > j + 1/p$, $t_0 < t_1$,
$f \in L^p(t_0, t_1; X)$, and $t \in [t_0, t_1]$,
$$\mathrm{iteratedDerivWithin}\ j\ (J_{t_0, \cdot}^\alpha f)\ [t_0, t_1]\ t
  = J_{t_0, t}^{\alpha - j} f(t).$$ -/
theorem iteratedDerivWithin_rlFractionalIntegral_eq {p α t₀ t₁ t : ℝ} (j : ℕ)
    (hp : 1 < p) (hα : (j : ℝ) + 1 / p < α) (ht : t₀ < t₁) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) (ht_mem : t ∈ Icc t₀ t₁) :
    iteratedDerivWithin j (rlFractionalIntegral α t₀ f) (Icc t₀ t₁) t =
      rlFractionalIntegral (α - j) t₀ f t := by
  induction j generalizing α t with
  | zero =>
    simp
  | succ j ih =>
    rw [Nat.cast_add, Nat.cast_one] at hα
    have hα1 : 1 + 1 / p < α := by
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    have hα_sub : (j : ℝ) + 1 / p < α - 1 := by linarith
    have hcongr := iteratedDerivWithin_congr (n := j)
      (derivWithin_rlFractionalIntegral_eq hp hα1 ht hf) ht_mem
    rw [iteratedDerivWithin_succ', hcongr, ih hα_sub ht_mem]
    congr 1
    push_cast
    ring

omit [NormedSpace ℝ X] [CompleteSpace X] in
/-- If two functions agree on $[t_0, t_1]$, then their `cZeroNorm`s on $[t_0, t_1]$ coincide. -/
theorem cZeroNorm_congr {t₀ t₁ : ℝ} {g₁ g₂ : ℝ → X} (h : EqOn g₁ g₂ (Icc t₀ t₁)) :
    cZeroNorm t₀ t₁ g₁ = cZeroNorm t₀ t₁ g₂ := by
  rw [cZeroNorm_def, cZeroNorm_def]
  congr 1
  exact image_congr fun t ht ↦ by rw [h ht]

omit [NormedSpace ℝ X] [CompleteSpace X] in
/-- If two functions agree on $[t_0, t_1]$, then their Hölder seminorms on $[t_0, t_1]$
coincide. -/
theorem holderSeminorm_congr {γ t₀ t₁ : ℝ} {g₁ g₂ : ℝ → X} (h : EqOn g₁ g₂ (Icc t₀ t₁)) :
    holderSeminorm γ t₀ t₁ g₁ = holderSeminorm γ t₀ t₁ g₂ := by
  rw [holderSeminorm_def, holderSeminorm_def]
  congr 1
  ext r
  constructor <;> rintro ⟨t, ht, s, hs, hts, rfl⟩
  · exact ⟨t, ht, s, hs, hts, by rw [h ht, h hs]⟩
  · exact ⟨t, ht, s, hs, hts, by rw [h ht, h hs]⟩

/-- Bound on the $C^n([t_0, t_1]; X)$ norm of $J_{t_0, \cdot}^\alpha f$ for
$p \in (1, \infty)$, $n \in \mathbb{N}$, and $\alpha > n + 1/p$. -/
theorem cnNorm_rlFractionalIntegral_le {p α t₀ t₁ : ℝ} {n : ℕ}
    (hp : 1 < p) (hα : (n : ℝ) + 1 / p < α) (ht : t₀ < t₁) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    cnNorm n t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
      (∑ j ∈ Finset.range (n + 1), supercriticalSupConst (α - j) p t₀ t₁) *
        bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
  rw [cnNorm_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hj
  have hj_le : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj
  have hαj : 1 / p < α - j := by linarith
  have heq : EqOn (iteratedDerivWithin j (rlFractionalIntegral α t₀ f) (Icc t₀ t₁))
      (rlFractionalIntegral (α - j) t₀ f) (Icc t₀ t₁) :=
    fun t ht_mem ↦ iteratedDerivWithin_rlFractionalIntegral_eq j hp (by linarith) ht hf ht_mem
  rw [cZeroNorm_congr heq]
  exact cZeroNorm_rlFractionalIntegral_le hp hαj ht.le hf

/-- Hölder space membership $J_{t_0, \cdot}^\alpha f \in H^{n, q}([t_0, t_1]; X)$ for
$p \in (1, \infty)$, $n \in \mathbb{N}$, $\alpha \in (n + 1/p, n + 1 + 1/p)$,
$q \le \alpha - (n + 1/p)$, and $f \in L^p(t_0, t_1; X)$. -/
theorem memHolderSpace_rlFractionalIntegral_of_le {p α q t₀ t₁ : ℝ} {n : ℕ}
    (hp : 1 < p) (hα1 : (n : ℝ) + 1 / p < α) (hα2 : α < (n : ℝ) + 1 + 1 / p)
    (hq : q ≤ α - ((n : ℝ) + 1 / p)) (ht : t₀ < t₁) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    MemHolderSpace n q t₀ t₁ (rlFractionalIntegral α t₀ f) := by
  have hαn1 : 1 / p < α - n := by linarith
  have hαn2 : α - n < 1 + 1 / p := by linarith
  have hqn : q ≤ (α - n) - 1 / p := by linarith
  have h0 := memHolderSpace_zero_rlFractionalIntegral_of_le hp hαn1 hαn2 hqn ht.le hf
  rw [memHolderSpace_zero_iff] at h0
  rcases h0.2 with ⟨M, hM, hbound⟩
  refine ⟨contDiffOn_rlFractionalIntegral hp hα1 ht hf, M, hM, fun t ht_mem s hs_mem ↦ ?_⟩
  rw [iteratedDerivWithin_rlFractionalIntegral_eq n hp hα1 ht hf ht_mem,
    iteratedDerivWithin_rlFractionalIntegral_eq n hp hα1 ht hf hs_mem]
  exact hbound t ht_mem s hs_mem

/-- **Corollary 4** (`\label{lebsguecontinuity3}`, lines 396–399):
Assume that $p \in (1, \infty)$, $n \in \mathbb{N}$, $\alpha \in (n + 1/p, n + 1 + 1/p)$, and
$t_0 < t_1$. If $q = \alpha - (n + 1/p)$, then there exists $K = K(\alpha, p, t_0, t_1) > 0$ such
that for every $f \in L^p(t_0, t_1; X)$,
$J_{t_0, t}^\alpha f \in H^{n, q}([t_0, t_1]; X)$ and
$$\|J_{t_0, \cdot}^\alpha f\|_{H^{n, q}([t_0, t_1]; X)}
  \le K \left[\int_{t_0}^{t_1} \|f(s)\|_X^p \, ds\right]^{1/p}.$$ -/
theorem lebsguecontinuity3 {p α t₀ t₁ : ℝ} {n : ℕ}
    (hp : 1 < p) (hα1 : (n : ℝ) + 1 / p < α) (hα2 : α < (n : ℝ) + 1 + 1 / p) (ht : t₀ < t₁) :
    ∃ K > 0, ∀ f : ℝ → X, MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f →
      MemHolderSpace n (α - ((n : ℝ) + 1 / p)) t₀ t₁ (rlFractionalIntegral α t₀ f) ∧
        holderNorm n (α - ((n : ℝ) + 1 / p)) t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
          K * (∫ s in Icc t₀ t₁, ‖f s‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hαn1 : 1 / p < α - n := by linarith
  have hαn2 : α - n < 1 + 1 / p := by linarith
  let K := (∑ j ∈ Finset.range (n + 1), supercriticalSupConst (α - j) p t₀ t₁) +
    supercriticalHolderSeminormConst (α - n) p
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (n + 1), supercriticalSupConst (α - j) p t₀ t₁ := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hj
    have hj_le : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj
    exact supercriticalSupConst_nonneg hp (by linarith) ht.le
  have hK_pos : 0 < K :=
    add_pos_of_nonneg_of_pos hsum_nn (supercriticalHolderSeminormConst_pos hp hαn1 hαn2)
  refine ⟨K, hK_pos, fun f hf ↦
    ⟨memHolderSpace_rlFractionalIntegral_of_le hp hα1 hα2 le_rfl ht hf, ?_⟩⟩
  rw [holderNorm_def, ← bochnerLpNorm_ofReal_eq_integral_rpow hp0 hf]
  have heq : EqOn (iteratedDerivWithin n (rlFractionalIntegral α t₀ f) (Icc t₀ t₁))
      (rlFractionalIntegral (α - n) t₀ f) (Icc t₀ t₁) :=
    fun t ht_mem ↦ iteratedDerivWithin_rlFractionalIntegral_eq n hp hα1 ht hf ht_mem
  have hq_eq : α - ((n : ℝ) + 1 / p) = (α - n) - 1 / p := by ring
  rw [holderSeminorm_congr heq, hq_eq]
  dsimp [K]
  rw [add_mul]
  exact add_le_add (cnNorm_rlFractionalIntegral_le hp hα1 ht hf)
    (holderSeminorm_rlFractionalIntegral_le hp hαn1 hαn2 ht hf)

/-- Sub-exponent form of **Corollary 4** (Section 1 item (ii)(d), line 176):
For $p \in (1, \infty)$, $n \in \mathbb{N}$, $\alpha \in (n + 1/p, n + 1 + 1/p)$,
$q \in (0, \alpha - (n + 1/p)]$, and $t_0 < t_1$, there exists $K > 0$ such that for every
$f \in L^p(t_0, t_1; X)$, $J_{t_0, t}^\alpha f \in H^{n, q}([t_0, t_1]; X)$ and
$\|J_{t_0, \cdot}^\alpha f\|_{H^{n, q}([t_0, t_1]; X)} \le K \|f\|_{L^p(t_0, t_1; X)}$. -/
theorem lebsguecontinuity3_subexponent {p α q t₀ t₁ : ℝ} {n : ℕ}
    (hp : 1 < p) (hα1 : (n : ℝ) + 1 / p < α) (hα2 : α < (n : ℝ) + 1 + 1 / p)
    (hq : q ≤ α - ((n : ℝ) + 1 / p)) (ht : t₀ < t₁) :
    ∃ K > 0, ∀ f : ℝ → X, MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f →
      MemHolderSpace n q t₀ t₁ (rlFractionalIntegral α t₀ f) ∧
        holderNorm n q t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
          K * (∫ s in Icc t₀ t₁, ‖f s‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hαn1 : 1 / p < α - n := by linarith
  have hαn2 : α - n < 1 + 1 / p := by linarith
  have hqn : q ≤ (α - n) - 1 / p := by linarith
  let K := (∑ j ∈ Finset.range (n + 1), supercriticalSupConst (α - j) p t₀ t₁) +
    supercriticalHolderSeminormConst (α - n) p * (t₁ - t₀) ^ ((α - n) - 1 / p - q)
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (n + 1), supercriticalSupConst (α - j) p t₀ t₁ := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hj
    have hj_le : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj
    exact supercriticalSupConst_nonneg hp (by linarith) ht.le
  have hK_pos : 0 < K :=
    add_pos_of_nonneg_of_pos hsum_nn
      (mul_pos (supercriticalHolderSeminormConst_pos hp hαn1 hαn2)
        (Real.rpow_pos_of_pos (sub_pos.mpr ht) _))
  refine ⟨K, hK_pos, fun f hf ↦
    ⟨memHolderSpace_rlFractionalIntegral_of_le hp hα1 hα2 hq ht hf, ?_⟩⟩
  rw [holderNorm_def, ← bochnerLpNorm_ofReal_eq_integral_rpow hp0 hf]
  have heq : EqOn (iteratedDerivWithin n (rlFractionalIntegral α t₀ f) (Icc t₀ t₁))
      (rlFractionalIntegral (α - n) t₀ f) (Icc t₀ t₁) :=
    fun t ht_mem ↦ iteratedDerivWithin_rlFractionalIntegral_eq n hp hα1 ht hf ht_mem
  rw [holderSeminorm_congr heq]
  dsimp [K]
  rw [add_mul]
  exact add_le_add (cnNorm_rlFractionalIntegral_le hp hα1 ht hf)
    (holderSeminorm_rlFractionalIntegral_le_subexponent hp hαn1 hαn2 hqn ht hf)

end ClassicalIteratedDeriv

/-! ## Section 4: Remark 2 (`\label{lebsguecontinuity4}`, lines 401–403 & Section 1 (ii)(d)) -/

section SharpnessRemark2

variable [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- A non-zero power profile $t \mapsto (c \cdot (t - t_0)^\beta) \cdot v$ with $0 < \beta < r$,
$c \ne 0$, and $v \ne 0$ does not satisfy a Hölder bound of exponent $r$ on $[t_0, t_1]$
($t_0 < t_1$). -/
theorem not_holder_bound_of_rpow_lt {t₀ t₁ β r c : ℝ} {v : X}
    (ht : t₀ < t₁) (hβ0 : 0 < β) (hβr : β < r) (hc : c ≠ 0) (hv : v ≠ 0) :
    ¬ ∃ M > 0, ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁,
      ‖(c * (t - t₀) ^ β) • v - (c * (s - t₀) ^ β) • v‖ ≤ M * |t - s| ^ r := by
  rintro ⟨M, hM, hbound⟩
  have hA : 0 < |c| * ‖v‖ := mul_pos (abs_pos.mpr hc) (norm_pos_iff.mpr hv)
  have hd : 0 < r - β := sub_pos.mpr hβr
  let δ := min (t₁ - t₀) ((|c| * ‖v‖ / (2 * M)) ^ (1 / (r - β)))
  have hδ_pos : 0 < δ :=
    lt_min (sub_pos.mpr ht) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ_le1 : δ ≤ t₁ - t₀ := min_le_left _ _
  have hδ_le2 : δ ≤ (|c| * ‖v‖ / (2 * M)) ^ (1 / (r - β)) := min_le_right _ _
  have ht_mem : t₀ + δ ∈ Icc t₀ t₁ := ⟨by linarith, by linarith⟩
  have ht₀_mem : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.mpr ht.le
  have h_eval := hbound (t₀ + δ) ht_mem t₀ ht₀_mem
  simp only [add_sub_cancel_left, sub_self, Real.zero_rpow hβ0.ne', mul_zero, zero_smul, sub_zero,
    abs_of_pos hδ_pos, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hδ_pos β)] at h_eval
  have hr_split : δ ^ r = δ ^ β * δ ^ (r - β) := by
    rw [← Real.rpow_add hδ_pos, add_sub_cancel]
  rw [hr_split] at h_eval
  have h_div : |c| * ‖v‖ ≤ M * δ ^ (r - β) := by
    have hβ_pos : 0 < δ ^ β := Real.rpow_pos_of_pos hδ_pos β
    nlinarith
  have h_δd : δ ^ (r - β) ≤ |c| * ‖v‖ / (2 * M) := by
    calc δ ^ (r - β)
        ≤ ((|c| * ‖v‖ / (2 * M)) ^ (1 / (r - β))) ^ (r - β) :=
          Real.rpow_le_rpow hδ_pos.le hδ_le2 hd.le
      _ = |c| * ‖v‖ / (2 * M) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd.ne', Real.rpow_one]
  have h_lt : M * δ ^ (r - β) ≤ |c| * ‖v‖ / 2 := by
    calc M * δ ^ (r - β) ≤ M * (|c| * ‖v‖ / (2 * M)) :=
          mul_le_mul_of_nonneg_left h_δd hM.le
      _ = |c| * ‖v‖ / 2 := by
          field_simp [hM.ne']
  linarith

/-- **Sharpness of Corollary 4 / Remark 2** (`\label{lebsguecontinuity4}`, lines 401–403):
For $p \in (1, \infty)$, $n \in \mathbb{N}$, $\alpha \in (n + 1/p, n + 1 + 1/p)$,
$r \in (\alpha - n - 1/p, 1)$, $t_0 < t_1$, and nontrivial $X$, there exists
$f \in L^p(t_0, t_1; X)$ such that
$J_{t_0, t}^\alpha f \in H^{n, \alpha - (n + 1/p)}([t_0, t_1]; X)$
with critical exponent $\alpha - (n + 1/p) \in (0, r) \subset (0, 1)$, while
$J_{t_0, t}^\alpha f \notin H^{n, r}([t_0, t_1]; X)$. -/
theorem lebsguecontinuity4_sharp [Nontrivial X]
    {p α r t₀ t₁ : ℝ} {n : ℕ}
    (hp : 1 < p) (hα1 : (n : ℝ) + 1 / p < α) (hα2 : α < (n : ℝ) + 1 + 1 / p)
    (hr1 : α - (n : ℝ) - 1 / p < r) (hr2 : r < 1) (ht : t₀ < t₁) :
    ∃ f : ℝ → X,
      MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f ∧
        MemHolderSpace n (α - ((n : ℝ) + 1 / p)) t₀ t₁ (rlFractionalIntegral α t₀ f) ∧
        ¬ MemHolderSpace n r t₀ t₁ (rlFractionalIntegral α t₀ f) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  let γ := (-(1 / p) + (r - (α - (n : ℝ)))) / 2
  have hγ_gt : -(1 / p) < γ := by
    dsimp [γ]
    linarith
  have hγ_lt : γ < r - (α - (n : ℝ)) := by
    dsimp [γ]
    linarith
  have h1p_lt : -1 < -(1 / p) := by
    rw [neg_lt_neg_iff]
    exact (div_lt_one hp0).mpr hp
  have hγ_gt_neg1 : -1 < γ := h1p_lt.trans hγ_gt
  have hpγ : -1 < p * γ := by
    have h1 : -1 = p * -(1 / p) := by field_simp [hp0.ne']
    rw [h1]
    exact mul_lt_mul_of_pos_left hγ_gt hp0
  have hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ (powerProfile t₀ γ v) :=
    memBochnerLp_powerProfile hp0 hpγ v
  refine ⟨powerProfile t₀ γ v, hf,
    memHolderSpace_rlFractionalIntegral_of_le hp hα1 hα2 le_rfl ht hf, ?_⟩
  rintro ⟨_, M, hM, hbound⟩
  have hαn_pos : 0 < α - (n : ℝ) := by
    have h1p_pos : 0 < 1 / p := one_div_pos.mpr hp0
    linarith
  have hβ0 : 0 < γ + (α - (n : ℝ)) := by linarith
  have hβ1 : γ + (α - (n : ℝ)) < 1 := by linarith [hr2]
  have hβr : γ + (α - (n : ℝ)) < r := by linarith [hβ1]
  have h_not := not_holder_bound_of_rpow_lt (v := v) ht hβ0 hβr
    (c := Real.Gamma (γ + 1) / Real.Gamma (γ + (α - (n : ℝ)) + 1))
    (div_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
      (Real.Gamma_pos_of_pos (by linarith)).ne') hv
  refine h_not ⟨M, hM, fun t ht_mem s hs_mem ↦ ?_⟩
  have ht_eq :
      iteratedDerivWithin n (rlFractionalIntegral α t₀ (powerProfile t₀ γ v)) (Icc t₀ t₁) t =
        (Real.Gamma (γ + 1) / Real.Gamma (γ + (α - (n : ℝ)) + 1) *
          (t - t₀) ^ (γ + (α - (n : ℝ)))) • v := by
    rw [iteratedDerivWithin_rlFractionalIntegral_eq n hp hα1 ht hf ht_mem,
      rlFractionalIntegral_powerProfile hαn_pos hγ_gt_neg1 hβ0.ne' ht_mem.1 v]
  have hs_eq :
      iteratedDerivWithin n (rlFractionalIntegral α t₀ (powerProfile t₀ γ v)) (Icc t₀ t₁) s =
        (Real.Gamma (γ + 1) / Real.Gamma (γ + (α - (n : ℝ)) + 1) *
          (s - t₀) ^ (γ + (α - (n : ℝ)))) • v := by
    rw [iteratedDerivWithin_rlFractionalIntegral_eq n hp hα1 ht hf hs_mem,
      rlFractionalIntegral_powerProfile hαn_pos hγ_gt_neg1 hβ0.ne' hs_mem.1 v]
  rw [← ht_eq, ← hs_eq]
  exact hbound t ht_mem s hs_mem

/-- **Remark 2** (`\label{lebsguecontinuity4}`, lines 401–403 & Section 1 (ii)(d) line 176):
For $p \in (1, \infty)$, $n \in \mathbb{N}$, $\alpha \in (n + 1/p, n + 1 + 1/p)$,
$r \in (\alpha - n - 1/p, 1)$, $t_0 < t_1$, and nontrivial $X$, there exists
$f \in L^p(t_0, t_1; X)$ such that $J_{t_0, t}^\alpha f \notin H^{n, r}([t_0, t_1]; X)$. -/
theorem lebsguecontinuity4 [Nontrivial X]
    {p α r t₀ t₁ : ℝ} {n : ℕ}
    (hp : 1 < p) (hα1 : (n : ℝ) + 1 / p < α) (hα2 : α < (n : ℝ) + 1 + 1 / p)
    (hr1 : α - (n : ℝ) - 1 / p < r) (hr2 : r < 1) (ht : t₀ < t₁) :
    ∃ f : ℝ → X,
      MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f ∧
        ¬ MemHolderSpace n r t₀ t₁ (rlFractionalIntegral α t₀ f) := by
  rcases lebsguecontinuity4_sharp (X := X) hp hα1 hα2 hr1 hr2 ht with ⟨f, hf, _, hnot⟩
  exact ⟨f, hf, hnot⟩

/-- **Remark 2 for $n = 0$** (`\label{lebsguecontinuity4}`, lines 401–403):
For $p \in (1, \infty)$, $\alpha \in (1/p, 1 + 1/p)$, $r \in (\alpha - 1/p, 1)$, $t_0 < t_1$,
and nontrivial $X$, there exists $f \in L^p(t_0, t_1; X)$ such that
$J_{t_0, t}^\alpha f \notin H^{0, r}([t_0, t_1]; X)$. -/
theorem lebsguecontinuity4_zero [Nontrivial X]
    {p α r t₀ t₁ : ℝ}
    (hp : 1 < p) (hα1 : 1 / p < α) (hα2 : α < 1 + 1 / p)
    (hr1 : α - 1 / p < r) (hr2 : r < 1) (ht : t₀ < t₁) :
    ∃ f : ℝ → X,
      MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f ∧
        ¬ MemHolderSpace 0 r t₀ t₁ (rlFractionalIntegral α t₀ f) :=
  lebsguecontinuity4 (n := 0) hp (by simpa using hα1) (by simpa using hα2)
    (by simpa using hr1) hr2 ht

end SharpnessRemark2

end Papers.arxiv_2410_00830

end
