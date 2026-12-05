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

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PaperLib.MeasureTheory.Function.BrezisLieb
public import Papers.arxiv_2410_00830.Defs

/-!
# Boundedness and Continuity of the Riemann-Liouville Fractional Integral: Supercritical Case

Formalizes the Brezis-Lieb missing-term lemma and the continuity and $C([t_0, t_1]; X)$
boundedness of the Riemann-Liouville fractional integral $J_{t_0, t}^\alpha f$ in the supercritical
regime $p \in (1, \infty)$, $\alpha \in (1/p, \infty)$ from Section 2 (`\label{sec3}`,
lines 197–318) of Paulo M. Carvalho Neto and Renato Fehlberg Júnior,
*The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces IV* (`arXiv:2410.00830v1`):

- **Lemma 1** (`\label{theoBL}`, lines 205–208): The Brezis-Lieb lemma on $(t_0, t_1)$ for both
  Bochner-Lebesgue spaces $L^p(t_0, t_1; X)$ (`theoBL_bochner`, `theoBL_filter`) and scalar
  $L^p(t_0, t_1)$ (`theoBL`).
- **Auxiliary kernel $\phi_t$ and pointwise estimate `\eqref{new01}`** (lines 217–240):
  Truncated kernel $\phi_t(s) = \frac{(t - s)^{\alpha - 1}}{\Gamma(\alpha)} \chi_{[t_0, t)}(s)$
  (`rlKernelPhi`), exact $L^{p'}$ power-kernel integrals, Hölder integrability of
  $s \mapsto (t - s)^{\alpha - 1} f(s)$, and the pointwise bound `\eqref{new01}`
  (`norm_rlFractionalIntegral_le_new01`).
- **Right-continuity and left-continuity on $[t_0, t_1]$** (lines 242–317):
  Right-hand decomposition `\eqref{cont00}` into $\mathcal{H}_w(\tau)$ (`rlRightTermH`) and
  $\mathcal{I}_w(\tau)$ (`rlRightTermI`), dominated convergence `\eqref{cont01}` and Hölder decay
  `\eqref{cont02}` yielding `\eqref{cont03}`, left-hand Hölder bound `\eqref{cont05}` via
  $\mathcal{J}_w(\tau)$ (`rlLeftTermJ`), Brezis-Lieb identity `\eqref{auxBL}` yielding
  `\eqref{cont04}`, and continuity on $[t_0, t_1]$ (`continuousOn_rlFractionalIntegral`).
- **Theorem 2** (`\label{continitial01}`, lines 212–215): For $p \in (1, \infty)$,
  $\alpha \in (1/p, \infty)$, and $f \in L^p(t_0, t_1; X)$, $J_{t_0, t}^\alpha f$ belongs to
  $C([t_0, t_1]; X)$ and satisfies
  $\sup_{t \in [t_0, t_1]} \|J_{t_0, t}^\alpha f(t)\|_X \le K \|f\|_{L^p(t_0, t_1; X)}$
  (`continitial01_explicit`, `continitial01`).
-/

@[expose] public section

namespace Papers.arxiv_2410_00830

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {X : Type*} [NormedAddCommGroup X]

/-! ## Section 1: Lemma 1 — The Brezis-Lieb Lemma on $(t_0, t_1)$ -/

/-- General filter form of **Lemma 1** (`\label{theoBL}`, lines 205–208) on $L^p(t_0, t_1; X)$:
along any countably generated filter $l$, if $f \in L^p(t_0, t_1; X)$, $f_i \in L^p(t_0, t_1; X)$,
$f_i \to f$ almost everywhere on $[t_0, t_1]$, and $\|f_i\|_{L^p(t_0, t_1; X)}$ is eventually
bounded, then $\|f_i\|_{L^p}^p - \|f - f_i\|_{L^p}^p \to \|f\|_{L^p}^p$. -/
theorem theoBL_filter {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {p t₀ t₁ : ℝ} (hp : 1 < p) {f : ℝ → X} {f_fam : ι → ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f)
    (hfk : ∀ i, MemBochnerLp (ENNReal.ofReal p) t₀ t₁ (f_fam i))
    (hae : ∀ᵐ s ∂volume.restrict (Icc t₀ t₁), Tendsto (fun i ↦ f_fam i s) l (𝓝 (f s)))
    (hbdd : ∃ M > 0, ∀ᶠ i in l, bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ (f_fam i) ≤ M) :
    MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f ∧
      Tendsto (fun i ↦
        bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ (f_fam i) ^ p -
          bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ (f - f_fam i) ^ p)
        l (𝓝 (bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f ^ p)) := by
  refine ⟨hf, ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rcases hbdd with ⟨M, _, hle⟩
  have hbdd_enn : ∃ M' < ∞, ∀ᶠ i in l,
      eLpNorm (f_fam i) (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁)) ≤ M' := by
    refine ⟨ENNReal.ofReal M, ENNReal.ofReal_lt_top, hle.mono fun i hi ↦ ?_⟩
    rw [← ENNReal.ofReal_toReal (hfk i).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hi
  have hbl := MeasureTheory.tendsto_eLpNorm_toReal_rpow_sub hp_ne0 hp_top
    (fun i ↦ (hfk i).aestronglyMeasurable) hf hae hbdd_enn
  simp only [ENNReal.toReal_ofReal hp0.le] at hbl
  refine hbl.congr fun i ↦ ?_
  have hsub : f - f_fam i = -(f_fam i - f) := by ext s; simp [neg_sub]
  change bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ (f_fam i) ^ p -
      bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ (f_fam i - f) ^ p =
    bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ (f_fam i) ^ p -
      bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ (f - f_fam i) ^ p
  rw [hsub, bochnerLpNorm_neg]

/-- **Lemma 1** (`\label{theoBL}`, lines 205–208, Bochner-Lebesgue version):
Let $p > 1$, $f \in L^p(t_0, t_1; X)$, and $\{f_k\}_{k \in \mathbb{N}} \subset L^p(t_0, t_1; X)$.
If $f_k \to f$ almost everywhere on $[t_0, t_1]$ and there exists $M > 0$ such that
$\|f_k\|_{L^p(t_0, t_1; X)} \le M$ for all $k$, then $f \in L^p(t_0, t_1; X)$ and
$$\lim_{k \to \infty}
  \left(\|f_k\|_{L^p(t_0, t_1; X)}^p - \|f - f_k\|_{L^p(t_0, t_1; X)}^p\right)
  = \|f\|_{L^p(t_0, t_1; X)}^p.$$ -/
theorem theoBL_bochner {p t₀ t₁ : ℝ} (hp : 1 < p) {f : ℝ → X} {f_seq : ℕ → ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f)
    (hfk : ∀ k : ℕ, MemBochnerLp (ENNReal.ofReal p) t₀ t₁ (f_seq k))
    (hae : ∀ᵐ s ∂volume.restrict (Icc t₀ t₁), Tendsto (fun k ↦ f_seq k s) atTop (𝓝 (f s)))
    (hbdd : ∃ M > 0, ∀ k : ℕ, bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ (f_seq k) ≤ M) :
    MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f ∧
      Tendsto (fun k ↦
        bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ (f_seq k) ^ p -
          bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ (f - f_seq k) ^ p)
        atTop (𝓝 (bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f ^ p)) := by
  rcases hbdd with ⟨M, hM, hle⟩
  exact theoBL_filter hp hf hfk hae ⟨M, hM, Eventually.of_forall hle⟩

/-- **Lemma 1** (`\label{theoBL}`, lines 205–208, scalar $L^p(t_0, t_1)$ statement):
Let $p > 1$, $f \in L^p(t_0, t_1)$, and $\{f_k\}_{k \in \mathbb{N}} \subset L^p(t_0, t_1)$.
If $f_k \to f$ almost everywhere and there exists $M > 0$ such that
$\|f_k\|_{L^p(t_0, t_1)} \le M$ for all $k$, then $f \in L^p(t_0, t_1)$ and
$$\lim_{k \to \infty}
  \left(\|f_k\|_{L^p(t_0, t_1)}^p - \|f - f_k\|_{L^p(t_0, t_1)}^p\right)
  = \|f\|_{L^p(t_0, t_1)}^p.$$ -/
theorem theoBL {p t₀ t₁ : ℝ} (hp : 1 < p) {f : ℝ → ℝ} {f_seq : ℕ → ℝ → ℝ}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f)
    (hfk : ∀ k : ℕ, MemBochnerLp (ENNReal.ofReal p) t₀ t₁ (f_seq k))
    (hae : ∀ᵐ s ∂volume.restrict (Icc t₀ t₁), Tendsto (fun k ↦ f_seq k s) atTop (𝓝 (f s)))
    (hbdd : ∃ M > 0, ∀ k : ℕ, bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ (f_seq k) ≤ M) :
    MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f ∧
      Tendsto (fun k ↦
        bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ (f_seq k) ^ p -
          bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ (f - f_seq k) ^ p)
        atTop (𝓝 (bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f ^ p)) :=
  theoBL_bochner hp hf hfk hae hbdd

/-! ## Section 2: Auxiliary Kernels and Pointwise Estimate `\eqref{new01}` (lines 217–240) -/

/-- The truncated Riemann-Liouville kernel $\phi_t : \mathbb{R} \to \mathbb{R}$ from the proof of
Theorem 2 (lines 219–223):
$$\phi_t(s) := \frac{(t - s)^{\alpha - 1}}{\Gamma(\alpha)} \chi_{[t_0, t)}(s).$$ -/
noncomputable def rlKernelPhi (α t₀ t : ℝ) (s : ℝ) : ℝ :=
  (Ico t₀ t).indicator (fun s ↦ (t - s) ^ (α - 1) / Real.Gamma α) s

theorem rlKernelPhi_def (α t₀ t s : ℝ) :
    rlKernelPhi α t₀ t s =
      (Ico t₀ t).indicator (fun s ↦ (t - s) ^ (α - 1) / Real.Gamma α) s :=
  rfl

theorem rlKernelPhi_of_mem {α t₀ t s : ℝ} (hs : s ∈ Ico t₀ t) :
    rlKernelPhi α t₀ t s = (t - s) ^ (α - 1) / Real.Gamma α :=
  indicator_of_mem hs _

theorem rlKernelPhi_of_notMem {α t₀ t s : ℝ} (hs : s ∉ Ico t₀ t) :
    rlKernelPhi α t₀ t s = 0 :=
  indicator_of_notMem hs _

/-- If $r > -1$ and $a \le b$, then $s \mapsto (b - s)^r$ is integrable on $(a, b)$. -/
theorem integrableOn_sub_rpow_Ioo {a b r : ℝ} (hr : -1 < r) (hab : a ≤ b) :
    IntegrableOn (fun s ↦ (b - s) ^ r) (Ioo a b) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  have h := (intervalIntegral.intervalIntegrable_rpow' hr (a := b - a) (b := b - b)).comp_sub_left b
  simpa only [sub_sub_cancel] using h

/-- If $r > -1$ and $a \le b$, then
$$\int_a^b (b - s)^r \, ds = \frac{(b - a)^{r + 1}}{r + 1}.$$ -/
theorem setIntegral_sub_rpow_Ioo {a b r : ℝ} (hr : -1 < r) (hab : a ≤ b) :
    ∫ s in Ioo a b, (b - s) ^ r = (b - a) ^ (r + 1) / (r + 1) := by
  have hr1 : 0 < r + 1 := by linarith
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]
  have hcomp := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ r) b (a := a) (b := b)
  rw [hcomp, sub_self, integral_rpow (Or.inl hr), Real.zero_rpow hr1.ne', sub_zero]

/-- For $p > 1$ and $\alpha > 1/p$, the conjugate exponent satisfies
$p'(\alpha - 1) + 1 = p'(\alpha - 1/p) > 0$. -/
theorem holderConjugate_mul_sub_one_add_one_pos {p α : ℝ} (hp : 1 < p) (hα : 1 / p < α) :
    0 < holderConjugate p * (α - 1) + 1 := by
  rw [holderConjugate_mul_sub_one hp]
  exact mul_pos (holderConjugate_pos hp) (sub_pos.mpr hα)

/-- For $p > 1$ and $\alpha > 1/p$, we have $-1 < p'(\alpha - 1)$. -/
theorem neg_one_lt_holderConjugate_mul_sub_one {p α : ℝ} (hp : 1 < p) (hα : 1 / p < α) :
    -1 < holderConjugate p * (α - 1) := by
  linarith [holderConjugate_mul_sub_one_add_one_pos hp hα]

/-- For $p > 1$, $\alpha > 1/p$, and $a \le b$,
$$\int_a^b (b - s)^{p'(\alpha - 1)} \, ds
  = \frac{(b - a)^{p'(\alpha - 1/p)}}{p'(\alpha - 1/p)}.$$ -/
theorem setIntegral_sub_rpow_holderConjugate_Ioo {p α a b : ℝ}
    (hp : 1 < p) (hα : 1 / p < α) (hab : a ≤ b) :
    ∫ s in Ioo a b, (b - s) ^ (holderConjugate p * (α - 1)) =
      (b - a) ^ (holderConjugate p * (α - 1 / p)) / (holderConjugate p * (α - 1 / p)) := by
  rw [setIntegral_sub_rpow_Ioo (neg_one_lt_holderConjugate_mul_sub_one hp hα) hab,
    holderConjugate_mul_sub_one hp]

/-- For $p > 1$, $\alpha > 1/p$, and $a \le b$,
$$\left(\int_a^b (b - s)^{p'(\alpha - 1)} \, ds\right)^{1/p'}
  = \frac{(b - a)^{\alpha - 1/p}}{\big(p'(\alpha - 1/p)\big)^{1/p'}}.$$ -/
theorem rpow_setIntegral_sub_rpow_holderConjugate_Ioo {p α a b : ℝ}
    (hp : 1 < p) (hα : 1 / p < α) (hab : a ≤ b) :
    (∫ s in Ioo a b, (b - s) ^ (holderConjugate p * (α - 1))) ^ (1 / holderConjugate p) =
      (b - a) ^ (α - 1 / p) /
        (holderConjugate p * (α - 1 / p)) ^ (1 / holderConjugate p) := by
  have hq : 0 < holderConjugate p := holderConjugate_pos hp
  have hdenom : 0 < holderConjugate p * (α - 1 / p) := mul_pos hq (sub_pos.mpr hα)
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hexp : holderConjugate p * (α - 1 / p) * (1 / holderConjugate p) = α - 1 / p := by
    field_simp [hq.ne']
  rw [setIntegral_sub_rpow_holderConjugate_Ioo hp hα hab,
    Real.div_rpow (Real.rpow_nonneg hba _) hdenom.le,
    ← Real.rpow_mul hba, hexp]

/-- For $p > 1$, $\alpha > 1/p$, and $a \le b$, the kernel $s \mapsto (b - s)^{\alpha - 1}$
belongs to $L^{p'}(a, b)$. -/
theorem memLp_sub_rpow_Ioo {p α a b : ℝ} (hp : 1 < p) (hα : 1 / p < α) (hab : a ≤ b) :
    MemLp (fun s ↦ (b - s) ^ (α - 1)) (ENNReal.ofReal (holderConjugate p))
      (volume.restrict (Ioo a b)) := by
  have hq : 0 < holderConjugate p := holderConjugate_pos hp
  have hq0 : ENNReal.ofReal (holderConjugate p) ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hq_top : ENNReal.ofReal (holderConjugate p) ≠ ∞ := ENNReal.ofReal_ne_top
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ (b - s) ^ (α - 1))
      (volume.restrict (Ioo a b)) :=
    ((measurable_const.sub measurable_id).pow_const (α - 1)).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas hq0 hq_top, ENNReal.toReal_ofReal hq.le]
  have hint : IntegrableOn (fun s ↦ (b - s) ^ (holderConjugate p * (α - 1))) (Ioo a b) volume :=
    integrableOn_sub_rpow_Ioo (neg_one_lt_holderConjugate_mul_sub_one hp hα) hab
  refine hint.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
  have hbs : 0 < b - s := sub_pos.mpr hs.2
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hbs.le _), ← Real.rpow_mul hbs.le, mul_comm]

/-- For $p > 1$, $\alpha > 1/p$, and $t \in [t_0, t_1]$, the truncated kernel $\phi_t$ from
line 219 belongs to $L^{p'}(t_0, t_1)$. -/
theorem memBochnerLp_rlKernelPhi {p α t₀ t₁ t : ℝ}
    (hp : 1 < p) (hα : 1 / p < α) (ht : t ∈ Icc t₀ t₁) :
    MemBochnerLp (ENNReal.ofReal (holderConjugate p)) t₀ t₁ (rlKernelPhi α t₀ t) := by
  have hq : 0 < holderConjugate p := holderConjugate_pos hp
  have hq0 : ENNReal.ofReal (holderConjugate p) ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hq_top : ENNReal.ofReal (holderConjugate p) ≠ ∞ := ENNReal.ofReal_ne_top
  have hmeas : Measurable (rlKernelPhi α t₀ t) :=
    (((measurable_const.sub measurable_id).pow_const (α - 1)).div_const _).indicator
      measurableSet_Ico
  rw [memBochnerLp_iff, ← integrable_norm_rpow_iff hmeas.aestronglyMeasurable hq0 hq_top,
    ENNReal.toReal_ofReal hq.le]
  have hint_sub : IntegrableOn (fun s ↦ (t - s) ^ (holderConjugate p * (α - 1)) /
      |Real.Gamma α| ^ holderConjugate p) (Ioo t₀ t) volume :=
    (integrableOn_sub_rpow_Ioo (neg_one_lt_holderConjugate_mul_sub_one hp hα) ht.1).div_const _
  have hint_ind : Integrable ((Ico t₀ t).indicator
      (fun s ↦ (t - s) ^ (holderConjugate p * (α - 1)) / |Real.Gamma α| ^ holderConjugate p))
      volume := by
    rw [integrable_indicator_iff measurableSet_Ico]
    rwa [IntegrableOn, Measure.restrict_congr_set (Ico_ae_eq_Icc.trans Ioo_ae_eq_Icc.symm)]
  refine IntegrableOn.congr_fun hint_ind.integrableOn (fun s _ ↦ ?_) measurableSet_Icc
  by_cases hs : s ∈ Ico t₀ t
  · rw [indicator_of_mem hs, rlKernelPhi_of_mem hs]
    have hts : 0 < t - s := sub_pos.mpr hs.2
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg hts.le _),
      Real.div_rpow (Real.rpow_nonneg hts.le _) (abs_nonneg _),
      ← Real.rpow_mul hts.le, mul_comm (α - 1)]
  · rw [indicator_of_notMem hs, rlKernelPhi_of_notMem hs, norm_zero, Real.zero_rpow hq.ne']

/-- Restriction monotonicity of `MemBochnerLp` to subintervals $[a, b] \subseteq [t_0, t_1]$. -/
theorem MemBochnerLp.mono_Icc {p : ℝ≥0∞} {t₀ t₁ a b : ℝ} {f : ℝ → X}
    (hf : MemBochnerLp p t₀ t₁ f) (ha : t₀ ≤ a) (hb : b ≤ t₁) :
    MemBochnerLp p a b f :=
  hf.mono_measure (Measure.restrict_mono (Icc_subset_Icc ha hb) le_rfl)

/-- Monotonicity of `bochnerLpNorm` on subintervals $[a, b] \subseteq [t_0, t_1]$. -/
theorem bochnerLpNorm_mono_Icc {p : ℝ≥0∞} {t₀ t₁ a b : ℝ} {f : ℝ → X}
    (hf : MemBochnerLp p t₀ t₁ f) (ha : t₀ ≤ a) (hb : b ≤ t₁) :
    bochnerLpNorm p a b f ≤ bochnerLpNorm p t₀ t₁ f :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_measure f (Measure.restrict_mono (Icc_subset_Icc ha hb) le_rfl))

/-- General Hölder integrability and norm-product estimate on $(a, b) \subseteq [t_0, t_1]$:
if $\varphi \in L^{p'}(a, b)$ and $f \in L^p(t_0, t_1; X)$ with $p > 1$, then
$s \mapsto |\varphi(s)| \|f(s)\|_X$ is integrable on $(a, b)$ and
$$\int_a^b |\varphi(s)| \|f(s)\|_X \, ds
  \le \left(\int_a^b |\varphi(s)|^{p'} \, ds\right)^{1/p'} \|f\|_{L^p(t_0, t_1; X)}.$$ -/
theorem integrableOn_mul_norm_and_le_of_memLp_Ioo {p t₀ t₁ a b : ℝ} (hp : 1 < p)
    {φ : ℝ → ℝ} {f : ℝ → X}
    (hφ : MemLp φ (ENNReal.ofReal (holderConjugate p)) (volume.restrict (Ioo a b)))
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) (ha : t₀ ≤ a) (hb : b ≤ t₁) :
    IntegrableOn (fun s ↦ |φ s| * ‖f s‖) (Ioo a b) volume ∧
      ∫ s in Ioo a b, |φ s| * ‖f s‖ ≤
        (∫ s in Ioo a b, |φ s| ^ holderConjugate p) ^ (1 / holderConjugate p) *
          bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpq : (holderConjugate p).HolderConjugate p := (holderConjugate_holderConjugate hp).symm
  have : ENNReal.HolderConjugate
      (ENNReal.ofReal (holderConjugate p)) (ENNReal.ofReal p) := hpq.ennrealOfReal
  have hfab : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioo a b)) :=
    (memBochnerLp_iff_Ioo.mp (hf.mono_Icc ha hb))
  have hint : IntegrableOn (fun s ↦ |φ s| * ‖f s‖) (Ioo a b) volume := by
    have hmul : MemLp (fun s ↦ ‖φ s‖ * ‖f s‖) 1 (volume.restrict (Ioo a b)) :=
      hφ.norm.mul hfab.norm
    simpa only [IntegrableOn, Real.norm_eq_abs] using memLp_one_iff_integrable.mp hmul
  refine ⟨hint, ?_⟩
  have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hpq hφ hfab.norm
  simp only [Real.norm_eq_abs, abs_norm] at hholder
  have hf_eq : (∫ s in Ioo a b, ‖f s‖ ^ p) ^ (1 / p) =
      bochnerLpNorm (ENNReal.ofReal p) a b f := by
    rw [bochnerLpNorm_ofReal_eq_integral_rpow hp0 (hf.mono_Icc ha hb),
      restrict_Ioo_eq_restrict_Icc]
  rw [hf_eq] at hholder
  exact hholder.trans (mul_le_mul_of_nonneg_left (bochnerLpNorm_mono_Icc hf ha hb) (by positivity))

/-- General Hölder Bochner integrability of $s \mapsto \varphi(s) \cdot f(s)$ on
$(a, b) \subseteq [t_0, t_1]$ for $\varphi \in L^{p'}(a, b)$ and $f \in L^p(t_0, t_1; X)$. -/
theorem integrableOn_smul_of_memLp_Ioo [NormedSpace ℝ X] {p t₀ t₁ a b : ℝ} (hp : 1 < p)
    {φ : ℝ → ℝ} {f : ℝ → X}
    (hφ : MemLp φ (ENNReal.ofReal (holderConjugate p)) (volume.restrict (Ioo a b)))
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) (ha : t₀ ≤ a) (hb : b ≤ t₁) :
    IntegrableOn (fun s ↦ φ s • f s) (Ioo a b) volume := by
  have hpq : (holderConjugate p).HolderConjugate p := (holderConjugate_holderConjugate hp).symm
  have : ENNReal.HolderConjugate
      (ENNReal.ofReal (holderConjugate p)) (ENNReal.ofReal p) := hpq.ennrealOfReal
  have hfab : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioo a b)) :=
    (memBochnerLp_iff_Ioo.mp (hf.mono_Icc ha hb))
  exact memLp_one_iff_integrable.mp (hφ.smul hfab)

/-- For $p > 1$, $\alpha > 1/p$, $f \in L^p(t_0, t_1; X)$, and $t_0 \le a \le t \le t_1$,
the scalar product $s \mapsto (t - s)^{\alpha - 1} \|f(s)\|_X$ is integrable on $(a, t)$. -/
theorem integrableOn_sub_rpow_mul_norm_Ioo {p α t₀ t₁ a t : ℝ}
    (hp : 1 < p) (hα : 1 / p < α) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f)
    (ha : t₀ ≤ a) (hat : a ≤ t) (ht : t ≤ t₁) :
    IntegrableOn (fun s ↦ (t - s) ^ (α - 1) * ‖f s‖) (Ioo a t) volume := by
  have h := (integrableOn_mul_norm_and_le_of_memLp_Ioo hp
    (memLp_sub_rpow_Ioo hp hα hat) hf ha ht).1
  refine h.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
  dsimp
  rw [abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)]

/-- For $p > 1$, $\alpha > 1/p$, $f \in L^p(t_0, t_1; X)$, and $t_0 \le a \le t \le t_1$,
the Bochner integrand $s \mapsto (t - s)^{\alpha - 1} f(s)$ is integrable on $(a, t)$. -/
theorem integrableOn_sub_rpow_smul_Ioo [NormedSpace ℝ X] {p α t₀ t₁ a t : ℝ}
    (hp : 1 < p) (hα : 1 / p < α) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f)
    (ha : t₀ ≤ a) (hat : a ≤ t) (ht : t ≤ t₁) :
    IntegrableOn (fun s ↦ (t - s) ^ (α - 1) • f s) (Ioo a t) volume :=
  integrableOn_smul_of_memLp_Ioo hp (memLp_sub_rpow_Ioo hp hα hat) hf ha ht

/-- Display equation on line 227: for $t \in [t_0, t_1]$,
$$\int_{t_0}^{t_1} \phi_t(s) f(s) \, ds
  = \frac{1}{\Gamma(\alpha)} \int_{t_0}^t (t - s)^{\alpha - 1} f(s) \, ds
  = J_{t_0, t}^\alpha f(t).$$ -/
theorem integral_rlKernelPhi_smul_eq_rlFractionalIntegral [NormedSpace ℝ X]
    {α t₀ t₁ t : ℝ} (f : ℝ → X) (ht : t ∈ Icc t₀ t₁) :
    ∫ s in Icc t₀ t₁, rlKernelPhi α t₀ t s • f s = rlFractionalIntegral α t₀ f t := by
  have hsub : Ico t₀ t ⊆ Icc t₀ t₁ := Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have heq : (fun s ↦ rlKernelPhi α t₀ t s • f s) =
      (Ico t₀ t).indicator (fun s ↦ (Real.Gamma α)⁻¹ • ((t - s) ^ (α - 1) • f s)) := by
    ext s
    by_cases hs : s ∈ Ico t₀ t
    · rw [rlKernelPhi_of_mem hs, indicator_of_mem hs, div_eq_inv_mul, mul_smul]
    · rw [rlKernelPhi_of_notMem hs, indicator_of_notMem hs, zero_smul]
  rw [heq, setIntegral_indicator measurableSet_Ico, inter_eq_self_of_subset_right hsub,
    Measure.restrict_congr_set (Ico_ae_eq_Icc.trans Ioo_ae_eq_Icc.symm),
    integral_smul, rlFractionalIntegral_apply]

/-- For $p > 1$, $\alpha > 1/p$, $f \in L^p(t_0, t_1; X)$, and $t_0 \le a \le t \le t_1$,
$$\int_a^t (t - s)^{\alpha - 1} \|f(s)\|_X \, ds
  \le \frac{(t - a)^{\alpha - 1/p}}{\big(p'(\alpha - 1/p)\big)^{1/p'}}
      \|f\|_{L^p(t_0, t_1; X)}.$$ -/
theorem setIntegral_sub_rpow_mul_norm_le {p α t₀ t₁ a t : ℝ}
    (hp : 1 < p) (hα : 1 / p < α) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f)
    (ha : t₀ ≤ a) (hat : a ≤ t) (ht : t ≤ t₁) :
    ∫ s in Ioo a t, (t - s) ^ (α - 1) * ‖f s‖ ≤
      (t - a) ^ (α - 1 / p) / (holderConjugate p * (α - 1 / p)) ^ (1 / holderConjugate p) *
        bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
  have hle := (integrableOn_mul_norm_and_le_of_memLp_Ioo hp
    (memLp_sub_rpow_Ioo hp hα hat) hf ha ht).2
  have h1 : ∫ s in Ioo a t, |(t - s) ^ (α - 1)| * ‖f s‖ =
      ∫ s in Ioo a t, (t - s) ^ (α - 1) * ‖f s‖ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)]
  have h2 : ∫ s in Ioo a t, |(t - s) ^ (α - 1)| ^ holderConjugate p =
      ∫ s in Ioo a t, (t - s) ^ (holderConjugate p * (α - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hts : 0 < t - s := sub_pos.mpr hs.2
    rw [abs_of_nonneg (Real.rpow_nonneg hts.le _), ← Real.rpow_mul hts.le, mul_comm]
  rw [h1, h2, rpow_setIntegral_sub_rpow_holderConjugate_Ioo hp hα hat] at hle
  exact hle

/-- **Inequality `\eqref{new01}`** (line 238):
For $p > 1$, $\alpha > 1/p$, $f \in L^p(t_0, t_1; X)$, and $t \in [t_0, t_1]$,
$$\|J_{t_0, t}^\alpha f(t)\|_X \le
  \left(\frac{(t - t_0)^{\alpha - 1/p}}{\big(p'(\alpha - 1/p)\big)^{1/p'} \Gamma(\alpha)}\right)
  \|f\|_{L^p(t_0, t_1; X)}.$$ -/
theorem norm_rlFractionalIntegral_le_new01 [NormedSpace ℝ X] {p α t₀ t₁ t : ℝ}
    (hp : 1 < p) (hα : 1 / p < α) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) (ht : t ∈ Icc t₀ t₁) :
    ‖rlFractionalIntegral α t₀ f t‖ ≤
      (t - t₀) ^ (α - 1 / p) /
        ((holderConjugate p * (α - 1 / p)) ^ (1 / holderConjugate p) * Real.Gamma α) *
        bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα0 : 0 < α := (one_div_pos.mpr hp0).trans hα
  have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  rw [rlFractionalIntegral_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΓ.le)]
  have hnorm_int : ‖∫ s in Ioo t₀ t, (t - s) ^ (α - 1) • f s‖ ≤
      ∫ s in Ioo t₀ t, (t - s) ^ (α - 1) * ‖f s‖ := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)]
  have hholder := setIntegral_sub_rpow_mul_norm_le hp hα hf le_rfl ht.1 ht.2
  calc (Real.Gamma α)⁻¹ * ‖∫ s in Ioo t₀ t, (t - s) ^ (α - 1) • f s‖
      ≤ (Real.Gamma α)⁻¹ * ((t - t₀) ^ (α - 1 / p) /
          (holderConjugate p * (α - 1 / p)) ^ (1 / holderConjugate p) *
          bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f) :=
        mul_le_mul_of_nonneg_left (hnorm_int.trans hholder) (inv_nonneg.mpr hΓ.le)
    _ = (t - t₀) ^ (α - 1 / p) /
          ((holderConjugate p * (α - 1 / p)) ^ (1 / holderConjugate p) * Real.Gamma α) *
          bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
        ring

/-! ## Section 3: Continuity of $J_{t_0, t}^\alpha f$ on $[t_0, t_1]$ (lines 242–317) -/

/-- Helper splitting a set integral over $(a, c)$ into $(a, b)$ and $(b, c)$ for $a \le b \le c$. -/
theorem setIntegral_Ioo_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {g : ℝ → E}
    (hg : IntegrableOn g (Ioo a c) volume) :
    ∫ s in Ioo a c, g s = (∫ s in Ioo a b, g s) + ∫ s in Ioo b c, g s := by
  have hg_ioc : IntegrableOn g (Ioc a c) volume := by
    rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hdisj : Disjoint (Ioc a b) (Ioc b c) :=
    (Iic_disjoint_Ioc le_rfl).mono_left Ioc_subset_Iic_self
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    Measure.restrict_congr_set (s := Ioo a b) Ioo_ae_eq_Ioc,
    Measure.restrict_congr_set (s := Ioo b c) Ioo_ae_eq_Ioc,
    ← Ioc_union_Ioc_eq_Ioc hab hbc,
    setIntegral_union hdisj measurableSet_Ioc
      (hg_ioc.mono_set (Ioc_subset_Ioc_right hbc))
      (hg_ioc.mono_set (Ioc_subset_Ioc_left hab))]

/-- The first right-continuity term $\mathcal{H}_w(\tau)$ from equation `\eqref{cont00}`
(lines 245–246):
$$\mathcal{H}_w(\tau) :=
  \frac{1}{\Gamma(\alpha)} \int_{t_0}^w
    \left|(w - s)^{\alpha - 1} - (\tau - s)^{\alpha - 1}\right| \|f(s)\|_X \, ds.$$ -/
noncomputable def rlRightTermH (α t₀ w : ℝ) (f : ℝ → X) (τ : ℝ) : ℝ :=
  (Real.Gamma α)⁻¹ * ∫ s in Ioo t₀ w, |(w - s) ^ (α - 1) - (τ - s) ^ (α - 1)| * ‖f s‖

theorem rlRightTermH_def (α t₀ w : ℝ) (f : ℝ → X) (τ : ℝ) :
    rlRightTermH α t₀ w f τ =
      (Real.Gamma α)⁻¹ * ∫ s in Ioo t₀ w, |(w - s) ^ (α - 1) - (τ - s) ^ (α - 1)| * ‖f s‖ :=
  rfl

/-- The second right-continuity term $\mathcal{I}_w(\tau)$ from equation `\eqref{cont00}`
(lines 245–246):
$$\mathcal{I}_w(\tau) :=
  \frac{1}{\Gamma(\alpha)} \int_w^\tau (\tau - s)^{\alpha - 1} \|f(s)\|_X \, ds.$$ -/
noncomputable def rlRightTermI (α w : ℝ) (f : ℝ → X) (τ : ℝ) : ℝ :=
  (Real.Gamma α)⁻¹ * ∫ s in Ioo w τ, (τ - s) ^ (α - 1) * ‖f s‖

theorem rlRightTermI_def (α w : ℝ) (f : ℝ → X) (τ : ℝ) :
    rlRightTermI α w f τ =
      (Real.Gamma α)⁻¹ * ∫ s in Ioo w τ, (τ - s) ^ (α - 1) * ‖f s‖ :=
  rfl

/-- **Inequality `\eqref{cont00}`** (lines 244–247):
For $p > 1$, $\alpha > 1/p$, $f \in L^p(t_0, t_1; X)$, and $t_0 \le w \le \tau \le t_1$,
$$\|J_{t_0, \tau}^\alpha f(\tau) - J_{t_0, w}^\alpha f(w)\|_X
  \le \mathcal{H}_w(\tau) + \mathcal{I}_w(\tau).$$ -/
theorem norm_rlFractionalIntegral_sub_le_cont00 [NormedSpace ℝ X]
    {p α t₀ t₁ w τ : ℝ} (hp : 1 < p) (hα : 1 / p < α) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f)
    (hw : t₀ ≤ w) (hwτ : w ≤ τ) (hτ : τ ≤ t₁) :
    ‖rlFractionalIntegral α t₀ f τ - rlFractionalIntegral α t₀ f w‖ ≤
      rlRightTermH α t₀ w f τ + rlRightTermI α w f τ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα0 : 0 < α := (one_div_pos.mpr hp0).trans hα
  have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hint_τ : IntegrableOn (fun s ↦ (τ - s) ^ (α - 1) • f s) (Ioo t₀ τ) volume :=
    integrableOn_sub_rpow_smul_Ioo hp hα hf le_rfl (hw.trans hwτ) hτ
  have hint_w : IntegrableOn (fun s ↦ (w - s) ^ (α - 1) • f s) (Ioo t₀ w) volume :=
    integrableOn_sub_rpow_smul_Ioo hp hα hf le_rfl hw (hwτ.trans hτ)
  have hint_τw : IntegrableOn (fun s ↦ (τ - s) ^ (α - 1) • f s) (Ioo t₀ w) volume :=
    hint_τ.mono_set (Ioo_subset_Ioo_right hwτ)
  rw [rlFractionalIntegral_apply, rlFractionalIntegral_apply, ← smul_sub,
    setIntegral_Ioo_split hw hwτ hint_τ, add_sub_right_comm, ← integral_sub hint_τw hint_w,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΓ.le)]
  have h1 : ‖∫ s in Ioo t₀ w, ((τ - s) ^ (α - 1) • f s - (w - s) ^ (α - 1) • f s)‖ ≤
      ∫ s in Ioo t₀ w, |(w - s) ^ (α - 1) - (τ - s) ^ (α - 1)| * ‖f s‖ := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm]
  have h2 : ‖∫ s in Ioo w τ, (τ - s) ^ (α - 1) • f s‖ ≤
      ∫ s in Ioo w τ, (τ - s) ^ (α - 1) * ‖f s‖ := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)]
  calc (Real.Gamma α)⁻¹ * ‖(∫ s in Ioo t₀ w, ((τ - s) ^ (α - 1) • f s - (w - s) ^ (α - 1) • f s)) +
        ∫ s in Ioo w τ, (τ - s) ^ (α - 1) • f s‖
      ≤ (Real.Gamma α)⁻¹ * (‖∫ s in Ioo t₀ w, ((τ - s) ^ (α - 1) • f s - (w - s) ^ (α - 1) • f s)‖ +
          ‖∫ s in Ioo w τ, (τ - s) ^ (α - 1) • f s‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hΓ.le)
    _ ≤ (Real.Gamma α)⁻¹ *
          ((∫ s in Ioo t₀ w, |(w - s) ^ (α - 1) - (τ - s) ^ (α - 1)| * ‖f s‖) +
            ∫ s in Ioo w τ, (τ - s) ^ (α - 1) * ‖f s‖) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (inv_nonneg.mpr hΓ.le)
    _ = rlRightTermH α t₀ w f τ + rlRightTermI α w f τ := by
        rw [rlRightTermH, rlRightTermI, mul_add]

/-- Pointwise bound on $\mathcal{H}_w(\tau)$ integrand when $\alpha \le 1$ (line 252):
for $s < w \le \tau$ and $\alpha \le 1$,
$\left|(w - s)^{\alpha - 1} - (\tau - s)^{\alpha - 1}\right| \|f(s)\|_X
  \le (w - s)^{\alpha - 1} \|f(s)\|_X$. -/
theorem abs_sub_rpow_mul_norm_le_of_le_one {α w τ s : ℝ} (hα1 : α ≤ 1)
    (hsw : s < w) (hwτ : w ≤ τ) (f : ℝ → X) :
    |(w - s) ^ (α - 1) - (τ - s) ^ (α - 1)| * ‖f s‖ ≤ (w - s) ^ (α - 1) * ‖f s‖ := by
  have hws : 0 < w - s := sub_pos.mpr hsw
  have hτs : 0 < τ - s := hws.trans_le (sub_le_sub_right hwτ s)
  have hle : (τ - s) ^ (α - 1) ≤ (w - s) ^ (α - 1) :=
    Real.rpow_le_rpow_of_nonpos hws (sub_le_sub_right hwτ s) (sub_nonpos.mpr hα1)
  have h0 : 0 ≤ (τ - s) ^ (α - 1) := Real.rpow_nonneg hτs.le _
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ h0) (norm_nonneg _)

/-- **Limit `\eqref{cont01}`** (line 260):
For $p > 1$, $\alpha > 1/p$, $f \in L^p(t_0, t_1; X)$, and $w \in [t_0, t_1]$,
$$\lim_{\tau \to w^+} \mathcal{H}_w(\tau) = 0.$$ -/
theorem tendsto_rlRightTermH_nhdsGE {p α t₀ t₁ w : ℝ}
    (hp : 1 < p) (hα : 1 / p < α) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) (hw : w ∈ Icc t₀ t₁) :
    Tendsto (rlRightTermH α t₀ w f) (𝓝[≥] w) (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le
  let μ : Measure ℝ := volume.restrict (Ioo t₀ w)
  let F : ℝ → ℝ → ℝ := fun τ s ↦ |(w - s) ^ (α - 1) - (τ - s) ^ (α - 1)| * ‖f s‖
  let bound : ℝ → ℝ := fun s ↦ (w - s) ^ (α - 1) * ‖f s‖ + (w + 1 - t₀) ^ (α - 1) * ‖f s‖
  have hF_meas : ∀ τ : ℝ, AEStronglyMeasurable (F τ) μ := fun τ ↦ by
    have hm1 : Measurable fun s : ℝ ↦ |(w - s) ^ (α - 1) - (τ - s) ^ (α - 1)| :=
      (((measurable_const.sub measurable_id).pow_const (α - 1)).sub
        ((measurable_const.sub measurable_id).pow_const (α - 1))).norm
    have hfm : AEStronglyMeasurable f μ :=
      hf.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hw.2)) le_rfl)
    exact hm1.aestronglyMeasurable.mul hfm.norm
  have hbound_int : Integrable bound μ := by
    have hint1 : Integrable (fun s ↦ (w - s) ^ (α - 1) * ‖f s‖) μ :=
      integrableOn_sub_rpow_mul_norm_Ioo hp hα hf le_rfl hw.1 hw.2
    have hint_f : Integrable (fun s ↦ ‖f s‖) μ :=
      ((hf.integrableOn_Ioo hp1).mono_set (Ioo_subset_Ioo_right hw.2)).norm
    exact hint1.add (hint_f.const_mul ((w + 1 - t₀) ^ (α - 1)))
  have hev_mem : Icc w (w + 1) ∈ 𝓝[≥] w :=
    inter_mem_nhdsWithin _ (Iic_mem_nhds (lt_add_one w))
  have h_bound : ∀ᶠ τ in 𝓝[≥] w, ∀ᵐ s ∂μ, ‖F τ s‖ ≤ bound s := by
    filter_upwards [hev_mem] with τ hτ
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hF_nn : 0 ≤ F τ s := mul_nonneg (abs_nonneg _) (norm_nonneg _)
    rw [Real.norm_of_nonneg hF_nn]
    dsimp [F, bound]
    have hws : 0 < w - s := sub_pos.mpr hs.2
    have hτs : 0 < τ - s := hws.trans_le (sub_le_sub_right hτ.1 s)
    have h1s : 0 < w + 1 - t₀ := by linarith [hs.1, hs.2]
    have hws_nn : 0 ≤ (w - s) ^ (α - 1) := Real.rpow_nonneg hws.le _
    have h1s_nn : 0 ≤ (w + 1 - t₀) ^ (α - 1) := Real.rpow_nonneg h1s.le _
    have habs : |(w - s) ^ (α - 1) - (τ - s) ^ (α - 1)| ≤
        (w - s) ^ (α - 1) + (w + 1 - t₀) ^ (α - 1) := by
      rcases le_or_gt α 1 with hα1 | hα1
      · have hle : (τ - s) ^ (α - 1) ≤ (w - s) ^ (α - 1) :=
          Real.rpow_le_rpow_of_nonpos hws (sub_le_sub_right hτ.1 s) (sub_nonpos.mpr hα1)
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [Real.rpow_nonneg hτs.le (α - 1)]
      · have hle1 : (w - s) ^ (α - 1) ≤ (τ - s) ^ (α - 1) :=
          Real.rpow_le_rpow hws.le (sub_le_sub_right hτ.1 s) (sub_pos.mpr hα1).le
        have hle2 : (τ - s) ^ (α - 1) ≤ (w + 1 - t₀) ^ (α - 1) :=
          Real.rpow_le_rpow hτs.le (by linarith [hτ.2, hs.1]) (sub_pos.mpr hα1).le
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle1)]
        linarith
    calc |(w - s) ^ (α - 1) - (τ - s) ^ (α - 1)| * ‖f s‖
        ≤ ((w - s) ^ (α - 1) + (w + 1 - t₀) ^ (α - 1)) * ‖f s‖ :=
          mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      _ = (w - s) ^ (α - 1) * ‖f s‖ + (w + 1 - t₀) ^ (α - 1) * ‖f s‖ := add_mul _ _ _
  have h_lim : ∀ᵐ s ∂μ, Tendsto (fun τ ↦ F τ s) (𝓝[≥] w) (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    dsimp [F]
    have hws : w - s ≠ 0 := (sub_pos.mpr hs.2).ne'
    have hcont : ContinuousAt (fun τ : ℝ ↦ (τ - s) ^ (α - 1)) w :=
      ((continuousAt_id (x := w)).sub (continuousAt_const (y := s))).rpow_const (Or.inl hws)
    have hsub0 : Tendsto (fun τ : ℝ ↦ (w - s) ^ (α - 1) - (τ - s) ^ (α - 1))
        (𝓝[≥] w) (𝓝 0) := by
      have h1 : Tendsto (fun τ : ℝ ↦ (w - s) ^ (α - 1) - (τ - s) ^ (α - 1)) (𝓝 w) (𝓝 0) := by
        simpa only [sub_self] using
          (tendsto_const_nhds (x := (w - s) ^ (α - 1))).sub hcont.tendsto
      exact h1.mono_left nhdsWithin_le_nhds
    simpa using (hsub0.abs.mul_const ‖f s‖)
  have hint_lim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    bound (.of_forall hF_meas) h_bound hbound_int h_lim
  simp only [MeasureTheory.integral_zero] at hint_lim
  have hmul := hint_lim.const_mul (Real.Gamma α)⁻¹
  rw [mul_zero] at hmul
  exact hmul

/-- Upper bound on $\mathcal{I}_w(\tau)$ from line 264:
for $p > 1$, $\alpha > 1/p$, $f \in L^p(t_0, t_1; X)$, and $t_0 \le w \le \tau \le t_1$,
$$\mathcal{I}_w(\tau) \le
  \left(\frac{(\tau - w)^{\alpha - 1/p}}{\big(p'(\alpha - 1/p)\big)^{1/p'} \Gamma(\alpha)}\right)
  \|f\|_{L^p(t_0, t_1; X)}.$$ -/
theorem rlRightTermI_le {p α t₀ t₁ w τ : ℝ}
    (hp : 1 < p) (hα : 1 / p < α) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f)
    (hw : t₀ ≤ w) (hwτ : w ≤ τ) (hτ : τ ≤ t₁) :
    rlRightTermI α w f τ ≤
      (τ - w) ^ (α - 1 / p) /
        ((holderConjugate p * (α - 1 / p)) ^ (1 / holderConjugate p) * Real.Gamma α) *
        bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα0 : 0 < α := (one_div_pos.mpr hp0).trans hα
  have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  rw [rlRightTermI]
  have hle := setIntegral_sub_rpow_mul_norm_le hp hα hf hw hwτ hτ
  calc (Real.Gamma α)⁻¹ * ∫ s in Ioo w τ, (τ - s) ^ (α - 1) * ‖f s‖
      ≤ (Real.Gamma α)⁻¹ * ((τ - w) ^ (α - 1 / p) /
          (holderConjugate p * (α - 1 / p)) ^ (1 / holderConjugate p) *
          bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hΓ.le)
    _ = (τ - w) ^ (α - 1 / p) /
          ((holderConjugate p * (α - 1 / p)) ^ (1 / holderConjugate p) * Real.Gamma α) *
          bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
        ring

/-- Convergence of $\mathcal{I}_w(\tau) \to 0$ along $\tau \in [w, t_1]$ as $\tau \to w$. -/
theorem tendsto_rlRightTermI_nhdsWithin_Icc {p α t₀ t₁ w : ℝ}
    (hp : 1 < p) (hα : 1 / p < α) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) (hw : t₀ ≤ w) :
    Tendsto (rlRightTermI α w f) (𝓝[Icc w t₁] w) (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα0 : 0 < α := (one_div_pos.mpr hp0).trans hα
  have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hαp : 0 < α - 1 / p := sub_pos.mpr hα
  have hlim : Tendsto (fun τ : ℝ ↦
      (τ - w) ^ (α - 1 / p) /
        ((holderConjugate p * (α - 1 / p)) ^ (1 / holderConjugate p) * Real.Gamma α) *
        bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f) (𝓝[Icc w t₁] w) (𝓝 0) := by
    have hcont : ContinuousAt (fun τ : ℝ ↦ (τ - w) ^ (α - 1 / p)) w :=
      ((continuousAt_id (x := w)).sub (continuousAt_const (y := w))).rpow_const (Or.inr hαp.le)
    have h1 : Tendsto (fun τ : ℝ ↦ (τ - w) ^ (α - 1 / p)) (𝓝 w) (𝓝 0) := by
      simpa only [sub_self, Real.zero_rpow hαp.ne'] using hcont.tendsto
    simpa using ((h1.mono_left nhdsWithin_le_nhds).div_const _).mul_const _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with τ _
    rw [rlRightTermI]
    refine mul_nonneg (inv_nonneg.mpr hΓ.le) (setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_)
    exact mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact rlRightTermI_le hp hα hf hw hτ.1 hτ.2

/-- **Limit `\eqref{cont02}`** (line 268):
For $p > 1$, $\alpha > 1/p$, $f \in L^p(t_0, t_1; X)$, and $w \in [t_0, t_1)$,
$$\lim_{\tau \to w^+} \mathcal{I}_w(\tau) = 0.$$ -/
theorem tendsto_rlRightTermI_nhdsGE {p α t₀ t₁ w : ℝ}
    (hp : 1 < p) (hα : 1 / p < α) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) (hw : t₀ ≤ w) (hwt₁ : w < t₁) :
    Tendsto (rlRightTermI α w f) (𝓝[≥] w) (𝓝 0) := by
  have h_eq : 𝓝[Icc w t₁] w = 𝓝[≥] w := by
    rw [← Ici_inter_Iic, inter_comm,
      nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iic_mem_nhds hwt₁))]
  rw [← h_eq]
  exact tendsto_rlRightTermI_nhdsWithin_Icc hp hα hf hw

/-- Right-continuity of $J_{t_0, t}^\alpha f$ within $[w, t_1]$ at any $w \in [t_0, t_1]$. -/
theorem tendsto_rlFractionalIntegral_nhdsWithin_Icc_right [NormedSpace ℝ X]
    {p α t₀ t₁ w : ℝ} (hp : 1 < p) (hα : 1 / p < α) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) (hw : w ∈ Icc t₀ t₁) :
    Tendsto (rlFractionalIntegral α t₀ f) (𝓝[Icc w t₁] w)
      (𝓝 (rlFractionalIntegral α t₀ f w)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hH : Tendsto (rlRightTermH α t₀ w f) (𝓝[Icc w t₁] w) (𝓝 0) :=
    (tendsto_rlRightTermH_nhdsGE hp hα hf hw).mono_left
      (nhdsWithin_mono w Icc_subset_Ici_self)
  have hI : Tendsto (rlRightTermI α w f) (𝓝[Icc w t₁] w) (𝓝 0) :=
    tendsto_rlRightTermI_nhdsWithin_Icc hp hα hf hw.1
  have hsum : Tendsto (fun τ ↦ rlRightTermH α t₀ w f τ + rlRightTermI α w f τ)
      (𝓝[Icc w t₁] w) (𝓝 0) := by
    simpa using hH.add hI
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hsum
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact norm_rlFractionalIntegral_sub_le_cont00 hp hα hf hw.1 hτ.1 hτ.2

/-- **Right-hand limit `\eqref{cont03}`** (line 273):
For $p > 1$, $\alpha > 1/p$, $f \in L^p(t_0, t_1; X)$, and $w \in [t_0, t_1)$,
$$\lim_{\tau \to w^+} J_{t_0, \tau}^\alpha f(\tau) = J_{t_0, w}^\alpha f(w).$$ -/
theorem tendsto_rlFractionalIntegral_nhdsGE [NormedSpace ℝ X]
    {p α t₀ t₁ w : ℝ} (hp : 1 < p) (hα : 1 / p < α) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) (hw : t₀ ≤ w) (hwt₁ : w < t₁) :
    Tendsto (rlFractionalIntegral α t₀ f) (𝓝[≥] w)
      (𝓝 (rlFractionalIntegral α t₀ f w)) := by
  have h_eq : 𝓝[Icc w t₁] w = 𝓝[≥] w := by
    rw [← Ici_inter_Iic, inter_comm,
      nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iic_mem_nhds hwt₁))]
  rw [← h_eq]
  exact tendsto_rlFractionalIntegral_nhdsWithin_Icc_right hp hα hf ⟨hw, hwt₁.le⟩

/-- The left-continuity kernel integral $\mathcal{J}_w(\tau)$ from line 285:
$$\mathcal{J}_w(\tau) :=
  \left(\int_{t_0}^w
    \left|(\tau - s)^{\alpha - 1} \chi_{(t_0, \tau)}(s) - (w - s)^{\alpha - 1}\right|^{p'}
    \, ds\right)^{1/p'}.$$ -/
noncomputable def rlLeftTermJ (α t₀ w p : ℝ) (τ : ℝ) : ℝ :=
  (∫ s in Ioo t₀ w,
    |(Ioo t₀ τ).indicator (fun s ↦ (τ - s) ^ (α - 1)) s - (w - s) ^ (α - 1)| ^
      holderConjugate p) ^ (1 / holderConjugate p)

theorem rlLeftTermJ_def (α t₀ w p τ : ℝ) :
    rlLeftTermJ α t₀ w p τ =
      (∫ s in Ioo t₀ w,
        |(Ioo t₀ τ).indicator (fun s ↦ (τ - s) ^ (α - 1)) s - (w - s) ^ (α - 1)| ^
          holderConjugate p) ^ (1 / holderConjugate p) :=
  rfl

/-- For $p > 1$, $\alpha > 1/p$, and $t_0 \le \tau \le w$, the indicator kernel
$s \mapsto (\tau - s)^{\alpha - 1} \chi_{(t_0, \tau)}(s)$ belongs to $L^{p'}(t_0, w)$. -/
theorem memLp_indicator_sub_rpow_Ioo {p α t₀ w τ : ℝ}
    (hp : 1 < p) (hα : 1 / p < α) (hτ : t₀ ≤ τ) (hτw : τ ≤ w) :
    MemLp ((Ioo t₀ τ).indicator (fun s ↦ (τ - s) ^ (α - 1)))
      (ENNReal.ofReal (holderConjugate p)) (volume.restrict (Ioo t₀ w)) := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet,
    Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_self_of_subset_left (Ioo_subset_Ioo_right hτw)]
  exact memLp_sub_rpow_Ioo hp hα hτ

/-- **Inequality `\eqref{cont05}`** (line 279):
For $t_0 \le \tau \le w$,
$$\|J_{t_0, \tau}^\alpha f(\tau) - J_{t_0, w}^\alpha f(w)\|_X
  \le \frac{1}{\Gamma(\alpha)} \int_{t_0}^w
    \left|(\tau - s)^{\alpha - 1} \chi_{(t_0, \tau)}(s) - (w - s)^{\alpha - 1}\right|
    \|f(s)\|_X \, ds.$$ -/
theorem norm_rlFractionalIntegral_sub_le_cont05 [NormedSpace ℝ X]
    {p α t₀ t₁ w τ : ℝ} (hp : 1 < p) (hα : 1 / p < α) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f)
    (hτ : t₀ ≤ τ) (hτw : τ ≤ w) (hw : w ≤ t₁) :
    ‖rlFractionalIntegral α t₀ f τ - rlFractionalIntegral α t₀ f w‖ ≤
      (Real.Gamma α)⁻¹ * ∫ s in Ioo t₀ w,
        |(Ioo t₀ τ).indicator (fun s ↦ (τ - s) ^ (α - 1)) s - (w - s) ^ (α - 1)| * ‖f s‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα0 : 0 < α := (one_div_pos.mpr hp0).trans hα
  have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hint_ind : IntegrableOn
      (fun s ↦ (Ioo t₀ τ).indicator (fun s ↦ (τ - s) ^ (α - 1)) s • f s)
      (Ioo t₀ w) volume :=
    integrableOn_smul_of_memLp_Ioo hp (memLp_indicator_sub_rpow_Ioo hp hα hτ hτw) hf le_rfl hw
  have hint_w : IntegrableOn (fun s ↦ (w - s) ^ (α - 1) • f s) (Ioo t₀ w) volume :=
    integrableOn_sub_rpow_smul_Ioo hp hα hf le_rfl (hτ.trans hτw) hw
  have hind_eq : ∫ s in Ioo t₀ τ, (τ - s) ^ (α - 1) • f s =
      ∫ s in Ioo t₀ w, (Ioo t₀ τ).indicator (fun s ↦ (τ - s) ^ (α - 1)) s • f s := by
    have hfun : (fun s ↦ (Ioo t₀ τ).indicator (fun s ↦ (τ - s) ^ (α - 1)) s • f s) =
        (Ioo t₀ τ).indicator (fun s ↦ (τ - s) ^ (α - 1) • f s) := by
      ext s
      by_cases hs : s ∈ Ioo t₀ τ <;> simp [hs]
    rw [hfun, setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right (Ioo_subset_Ioo_right hτw)]
  rw [rlFractionalIntegral_apply, rlFractionalIntegral_apply, ← smul_sub, hind_eq,
    ← integral_sub hint_ind hint_w, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΓ.le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hΓ.le)
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]

/-- Left-hand Hölder bound from line 285:
for $p > 1$, $\alpha > 1/p$, $f \in L^p(t_0, t_1; X)$, and $t_0 \le \tau \le w \le t_1$,
$$\|J_{t_0, \tau}^\alpha f(\tau) - J_{t_0, w}^\alpha f(w)\|_X
  \le \frac{1}{\Gamma(\alpha)} \mathcal{J}_w(\tau) \|f\|_{L^p(t_0, t_1; X)}.$$ -/
theorem norm_rlFractionalIntegral_sub_le_rlLeftTermJ [NormedSpace ℝ X]
    {p α t₀ t₁ w τ : ℝ} (hp : 1 < p) (hα : 1 / p < α) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f)
    (hτ : t₀ ≤ τ) (hτw : τ ≤ w) (hw : w ≤ t₁) :
    ‖rlFractionalIntegral α t₀ f τ - rlFractionalIntegral α t₀ f w‖ ≤
      (Real.Gamma α)⁻¹ * rlLeftTermJ α t₀ w p τ *
        bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα0 : 0 < α := (one_div_pos.mpr hp0).trans hα
  have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hφ : MemLp (fun s ↦ (Ioo t₀ τ).indicator (fun s ↦ (τ - s) ^ (α - 1)) s -
      (w - s) ^ (α - 1)) (ENNReal.ofReal (holderConjugate p)) (volume.restrict (Ioo t₀ w)) :=
    (memLp_indicator_sub_rpow_Ioo hp hα hτ hτw).sub (memLp_sub_rpow_Ioo hp hα (hτ.trans hτw))
  have hholder := (integrableOn_mul_norm_and_le_of_memLp_Ioo hp hφ hf le_rfl hw).2
  refine (norm_rlFractionalIntegral_sub_le_cont05 hp hα hf hτ hτw hw).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hholder (inv_nonneg.mpr hΓ.le)

/-- For $p > 1$, $\alpha > 1/p$, and $t_0 \le \tau \le w$,
$$\int_{t_0}^w \left|(\tau - s)^{\alpha - 1} \chi_{(t_0, \tau)}(s)\right|^{p'} \, ds
  = \frac{(\tau - t_0)^{p'(\alpha - 1/p)}}{p'(\alpha - 1/p)}$$
(line 295). -/
theorem setIntegral_indicator_sub_rpow_holderConjugate_Ioo {p α t₀ w τ : ℝ}
    (hp : 1 < p) (hα : 1 / p < α) (hτ : t₀ ≤ τ) (hτw : τ ≤ w) :
    ∫ s in Ioo t₀ w,
        |(Ioo t₀ τ).indicator (fun s ↦ (τ - s) ^ (α - 1)) s| ^ holderConjugate p =
      (τ - t₀) ^ (holderConjugate p * (α - 1 / p)) /
        (holderConjugate p * (α - 1 / p)) := by
  have hq : 0 < holderConjugate p := holderConjugate_pos hp
  have hfun : (fun s ↦ |(Ioo t₀ τ).indicator (fun s ↦ (τ - s) ^ (α - 1)) s| ^
      holderConjugate p) =
      (Ioo t₀ τ).indicator (fun s ↦ (τ - s) ^ (holderConjugate p * (α - 1))) := by
    ext s
    by_cases hs : s ∈ Ioo t₀ τ
    · rw [indicator_of_mem hs, indicator_of_mem hs]
      have hτs : 0 < τ - s := sub_pos.mpr hs.2
      rw [abs_of_nonneg (Real.rpow_nonneg hτs.le _), ← Real.rpow_mul hτs.le, mul_comm]
    · rw [indicator_of_notMem hs, indicator_of_notMem hs, abs_zero, Real.zero_rpow hq.ne']
  rw [hfun, setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right (Ioo_subset_Ioo_right hτw),
    setIntegral_sub_rpow_holderConjugate_Ioo hp hα hτ]

/-- **Identity `\eqref{auxBL}`** (lines 290–291):
For $p > 1$, $\alpha > 1/p$, and $t_0 \le \tau \le w$,
$$\big[\mathcal{J}_w(\tau)\big]^{p'} =
  \left[\int_{t_0}^w
      \left|(\tau - s)^{\alpha - 1} \chi_{(t_0, \tau)}(s) - (w - s)^{\alpha - 1}\right|^{p'} \, ds
    - \int_{t_0}^w \left|(\tau - s)^{\alpha - 1} \chi_{(t_0, \tau)}(s)\right|^{p'} \, ds\right]
  + \int_{t_0}^w \left|(\tau - s)^{\alpha - 1} \chi_{(t_0, \tau)}(s)\right|^{p'} \, ds.$$ -/
theorem rlLeftTermJ_rpow_eq_auxBL {p α t₀ w τ : ℝ} (hp : 1 < p) :
    rlLeftTermJ α t₀ w p τ ^ holderConjugate p =
      ((∫ s in Ioo t₀ w,
          |(Ioo t₀ τ).indicator (fun s ↦ (τ - s) ^ (α - 1)) s - (w - s) ^ (α - 1)| ^
            holderConjugate p) -
        ∫ s in Ioo t₀ w,
          |(Ioo t₀ τ).indicator (fun s ↦ (τ - s) ^ (α - 1)) s| ^ holderConjugate p) +
      ∫ s in Ioo t₀ w,
        |(Ioo t₀ τ).indicator (fun s ↦ (τ - s) ^ (α - 1)) s| ^ holderConjugate p := by
  have hq : 0 < holderConjugate p := holderConjugate_pos hp
  rw [rlLeftTermJ,
    ← Real.rpow_mul (integral_nonneg fun s ↦ Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel hq.ne', Real.rpow_one, sub_add_cancel]

/-- By applying Lemma 1 to equation `\eqref{auxBL}` as $\tau \to w^-$
(lines 289–305), $\mathcal{J}_w(\tau) \to 0$ along $\tau \to w$ in $\mathcal{N}[\le] w$. -/
theorem tendsto_rlLeftTermJ_nhdsLE (p α t₀ w : ℝ) (hp : 1 < p) (hα : 1 / p < α) :
    Tendsto (rlLeftTermJ α t₀ w p) (𝓝[≤] w) (𝓝 0) := by
  have hq : 0 < holderConjugate p := holderConjugate_pos hp
  rcases le_or_gt w t₀ with hwt₀ | ht₀w
  · have hzero : rlLeftTermJ α t₀ w p = fun _ ↦ 0 := by
      ext τ
      rw [rlLeftTermJ, Ioo_eq_empty (not_lt.mpr hwt₀), Measure.restrict_empty,
        integral_zero_measure, Real.zero_rpow (one_div_ne_zero hq.ne')]
    rw [hzero]
    exact tendsto_const_nhds
  · let μ : Measure ℝ := volume.restrict (Ioo t₀ w)
    let g : ℝ → ℝ := fun s ↦ (w - s) ^ (α - 1)
    let f_fam : ℝ → ℝ → ℝ := fun τ s ↦ (Ioo t₀ τ).indicator (fun s ↦ (τ - s) ^ (α - 1)) s
    have hq0 : ENNReal.ofReal (holderConjugate p) ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
    have hq_top : ENNReal.ofReal (holderConjugate p) ≠ ∞ := ENNReal.ofReal_ne_top
    have hf_meas : ∀ τ : ℝ, AEStronglyMeasurable (f_fam τ) μ := fun τ ↦
      (((measurable_const.sub measurable_id).pow_const (α - 1)).indicator
        measurableSet_Ioo).aestronglyMeasurable
    have hg : MemLp g (ENNReal.ofReal (holderConjugate p)) μ :=
      memLp_sub_rpow_Ioo hp hα ht₀w.le
    have hae : ∀ᵐ s ∂μ, Tendsto (fun τ ↦ f_fam τ s) (𝓝[≤] w) (𝓝 (g s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hws : w - s ≠ 0 := (sub_pos.mpr hs.2).ne'
      have hcont : Tendsto (fun τ : ℝ ↦ (τ - s) ^ (α - 1)) (𝓝[≤] w) (𝓝 (g s)) :=
        (((continuousAt_id (x := w)).sub (continuousAt_const (y := s))).rpow_const
          (Or.inl hws)).tendsto.mono_left nhdsWithin_le_nhds
      refine hcont.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs.2)] with τ hτ
      have hsτ : s ∈ Ioo t₀ τ := ⟨hs.1, hτ⟩
      exact (indicator_of_mem (f := fun s ↦ (τ - s) ^ (α - 1)) hsτ).symm
    have hev_mem : Icc t₀ w ∈ 𝓝[≤] w := by
      rw [← Ici_inter_Iic, inter_comm]
      exact inter_mem_nhdsWithin _ (Ici_mem_nhds ht₀w)
    have hbdd : ∃ M < ∞, ∀ᶠ τ in 𝓝[≤] w,
        eLpNorm (f_fam τ) (ENNReal.ofReal (holderConjugate p)) μ ≤ M := by
      set C : ℝ := (w - t₀) ^ (holderConjugate p * (α - 1 / p)) /
        (holderConjugate p * (α - 1 / p))
      refine ⟨ENNReal.ofReal (C ^ (holderConjugate p)⁻¹), ENNReal.ofReal_lt_top, ?_⟩
      filter_upwards [hev_mem] with τ hτ
      have hflp : MemLp (f_fam τ) (ENNReal.ofReal (holderConjugate p)) μ :=
        memLp_indicator_sub_rpow_Ioo hp hα hτ.1 hτ.2
      rw [hflp.eLpNorm_eq_integral_rpow_norm hq0 hq_top, ENNReal.toReal_ofReal hq.le]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun s ↦ by positivity) ?_
        (inv_nonneg.mpr hq.le))
      simp only [Real.norm_eq_abs]
      rw [setIntegral_indicator_sub_rpow_holderConjugate_Ioo hp hα hτ.1 hτ.2]
      have hexp : 0 < holderConjugate p * (α - 1 / p) :=
        mul_pos hq (sub_pos.mpr hα)
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (sub_nonneg.mpr hτ.1) (sub_le_sub_right hτ.2 t₀) hexp.le) hexp.le
    have hbl := MeasureTheory.tendsto_integral_norm_rpow_sub_ofReal hq hf_meas hg hae hbdd
    simp only [Real.norm_eq_abs] at hbl
    have hg_int : ∫ s, |g s| ^ holderConjugate p ∂μ =
        (w - t₀) ^ (holderConjugate p * (α - 1 / p)) /
          (holderConjugate p * (α - 1 / p)) := by
      rw [← setIntegral_sub_rpow_holderConjugate_Ioo hp hα ht₀w.le]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      dsimp [g]
      have hws : 0 < w - s := sub_pos.mpr hs.2
      rw [abs_of_nonneg (Real.rpow_nonneg hws.le _), ← Real.rpow_mul hws.le, mul_comm]
    have h_ind_lim : Tendsto (fun τ ↦ ∫ s, |f_fam τ s| ^ holderConjugate p ∂μ)
        (𝓝[≤] w) (𝓝 (∫ s, |g s| ^ holderConjugate p ∂μ)) := by
      rw [hg_int]
      have hexp : 0 < holderConjugate p * (α - 1 / p) := mul_pos hq (sub_pos.mpr hα)
      have hc : Tendsto (fun τ : ℝ ↦
          (τ - t₀) ^ (holderConjugate p * (α - 1 / p)) /
            (holderConjugate p * (α - 1 / p)))
          (𝓝[≤] w)
          (𝓝 ((w - t₀) ^ (holderConjugate p * (α - 1 / p)) /
            (holderConjugate p * (α - 1 / p)))) :=
        ((((continuousAt_id (x := w)).sub (continuousAt_const (y := t₀))).rpow_const
          (Or.inr hexp.le)).div_const _).tendsto.mono_left nhdsWithin_le_nhds
      refine hc.congr' ?_
      filter_upwards [hev_mem] with τ hτ
      exact (setIntegral_indicator_sub_rpow_holderConjugate_Ioo hp hα hτ.1 hτ.2).symm
    have hdiff0 : Tendsto (fun τ ↦ ∫ s, |f_fam τ s - g s| ^ holderConjugate p ∂μ)
        (𝓝[≤] w) (𝓝 0) := by
      have hsub := h_ind_lim.sub hbl
      simpa only [sub_sub_cancel, sub_self] using hsub
    have hrpow := ((Real.continuousAt_rpow_const 0 (1 / holderConjugate p)
      (Or.inr (one_div_nonneg.mpr hq.le))).tendsto).comp hdiff0
    rw [Real.zero_rpow (one_div_ne_zero hq.ne')] at hrpow
    exact hrpow

/-- Left-hand limit $\lim_{\tau \to w^-} \mathcal{J}_w(\tau) = 0$ along $\mathcal{N}[<] w$. -/
theorem tendsto_rlLeftTermJ_nhdsLT (p α t₀ w : ℝ) (hp : 1 < p) (hα : 1 / p < α) :
    Tendsto (rlLeftTermJ α t₀ w p) (𝓝[<] w) (𝓝 0) :=
  (tendsto_rlLeftTermJ_nhdsLE p α t₀ w hp hα).mono_left
    (nhdsWithin_mono w Iio_subset_Iic_self)

/-- Left-continuity of $J_{t_0, t}^\alpha f$ within $[t_0, w]$ at any $w \in [t_0, t_1]$. -/
theorem tendsto_rlFractionalIntegral_nhdsWithin_Icc_left [NormedSpace ℝ X]
    {p α t₀ t₁ w : ℝ} (hp : 1 < p) (hα : 1 / p < α) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) (hw : w ∈ Icc t₀ t₁) :
    Tendsto (rlFractionalIntegral α t₀ f) (𝓝[Icc t₀ w] w)
      (𝓝 (rlFractionalIntegral α t₀ f w)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα0 : 0 < α := (one_div_pos.mpr hp0).trans hα
  have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hJ : Tendsto (fun τ ↦ (Real.Gamma α)⁻¹ * rlLeftTermJ α t₀ w p τ *
      bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f) (𝓝[Icc t₀ w] w) (𝓝 0) := by
    have h1 := (tendsto_rlLeftTermJ_nhdsLE p α t₀ w hp hα).mono_left
      (nhdsWithin_mono w (Icc_subset_Iic_self (a := t₀) (b := w)))
    simpa using (h1.const_mul (Real.Gamma α)⁻¹).mul_const _
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hJ
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact norm_rlFractionalIntegral_sub_le_rlLeftTermJ hp hα hf hτ.1 hτ.2 hw.2

/-- **Left-hand limit `\eqref{cont04}`** (line 307):
For $p > 1$, $\alpha > 1/p$, $f \in L^p(t_0, t_1; X)$, and $w \in (t_0, t_1]$,
$$\lim_{\tau \to w^-} J_{t_0, \tau}^\alpha f(\tau) = J_{t_0, w}^\alpha f(w).$$ -/
theorem tendsto_rlFractionalIntegral_nhdsLT [NormedSpace ℝ X]
    {p α t₀ t₁ w : ℝ} (hp : 1 < p) (hα : 1 / p < α) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) (ht₀w : t₀ < w) (hw : w ≤ t₁) :
    Tendsto (rlFractionalIntegral α t₀ f) (𝓝[<] w)
      (𝓝 (rlFractionalIntegral α t₀ f w)) := by
  have h_sub : Ici t₀ ∩ Iio w ⊆ Icc t₀ w := fun τ hτ ↦ ⟨hτ.1, hτ.2.le⟩
  have h_eq : 𝓝[Ici t₀ ∩ Iio w] w = 𝓝[<] w :=
    nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ici_mem_nhds ht₀w))
  rw [← h_eq]
  exact (tendsto_rlFractionalIntegral_nhdsWithin_Icc_left hp hα hf ⟨ht₀w.le, hw⟩).mono_left
    (nhdsWithin_mono w h_sub)

/-- **Continuity of $J_{t_0, t}^\alpha f$ on $[t_0, t_1]$** (lines 310, 316):
For $p > 1$, $\alpha > 1/p$, and $f \in L^p(t_0, t_1; X)$, the Riemann-Liouville fractional
integral $J_{t_0, t}^\alpha f$ is continuous on $[t_0, t_1]$. -/
theorem continuousOn_rlFractionalIntegral [NormedSpace ℝ X]
    {p α t₀ t₁ : ℝ} (hp : 1 < p) (hα : 1 / p < α) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    ContinuousOn (rlFractionalIntegral α t₀ f) (Icc t₀ t₁) := by
  intro w hw
  rw [← Icc_union_Icc_eq_Icc hw.1 hw.2, continuousWithinAt_union]
  exact ⟨tendsto_rlFractionalIntegral_nhdsWithin_Icc_left hp hα hf hw,
    tendsto_rlFractionalIntegral_nhdsWithin_Icc_right hp hα hf hw⟩

/-! ## Section 4: Theorem 2 (`\label{continitial01}`, lines 212–215) -/

/-- The explicit supercritical supremum constant $K(\alpha, p, t_0, t_1)$ from `\eqref{new01}`
(line 238):
$$K(\alpha, p, t_0, t_1) :=
  \frac{(t_1 - t_0)^{\alpha - 1/p}}{\big(p'(\alpha - 1/p)\big)^{1/p'} \Gamma(\alpha)}.$$ -/
noncomputable def supercriticalSupConst (α p t₀ t₁ : ℝ) : ℝ :=
  (t₁ - t₀) ^ (α - 1 / p) /
    ((holderConjugate p * (α - 1 / p)) ^ (1 / holderConjugate p) * Real.Gamma α)

theorem supercriticalSupConst_def (α p t₀ t₁ : ℝ) :
    supercriticalSupConst α p t₀ t₁ =
      (t₁ - t₀) ^ (α - 1 / p) /
        ((holderConjugate p * (α - 1 / p)) ^ (1 / holderConjugate p) * Real.Gamma α) :=
  rfl

private lemma supercriticalSupConst_denom_pos {p α : ℝ} (hp : 1 < p) (hα : 1 / p < α) :
    0 < (holderConjugate p * (α - 1 / p)) ^ (1 / holderConjugate p) * Real.Gamma α := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα0 : 0 < α := (one_div_pos.mpr hp0).trans hα
  have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hq : 0 < holderConjugate p := holderConjugate_pos hp
  have hαp : 0 < α - 1 / p := sub_pos.mpr hα
  exact mul_pos (Real.rpow_pos_of_pos (mul_pos hq hαp) _) hΓ

theorem supercriticalSupConst_pos {α p t₀ t₁ : ℝ}
    (hp : 1 < p) (hα : 1 / p < α) (ht : t₀ < t₁) :
    0 < supercriticalSupConst α p t₀ t₁ :=
  div_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht) _) (supercriticalSupConst_denom_pos hp hα)

theorem supercriticalSupConst_nonneg {α p t₀ t₁ : ℝ}
    (hp : 1 < p) (hα : 1 / p < α) (ht : t₀ ≤ t₁) :
    0 ≤ supercriticalSupConst α p t₀ t₁ :=
  div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht) _) (supercriticalSupConst_denom_pos hp hα).le

/-- Uniform $C([t_0, t_1]; X)$ norm bound on $J_{t_0, t}^\alpha f$ with the explicit constant
`supercriticalSupConst α p t₀ t₁`:
$$\|J_{t_0, \cdot}^\alpha f\|_{C([t_0, t_1]; X)}
  \le K(\alpha, p, t_0, t_1) \|f\|_{L^p(t_0, t_1; X)}.$$ -/
theorem cZeroNorm_rlFractionalIntegral_le [NormedSpace ℝ X]
    {p α t₀ t₁ : ℝ} (hp : 1 < p) (hα : 1 / p < α) (ht : t₀ ≤ t₁) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    cZeroNorm t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
      supercriticalSupConst α p t₀ t₁ * bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
  have hαp : 0 < α - 1 / p := sub_pos.mpr hα
  have hdenom := supercriticalSupConst_denom_pos hp hα
  refine cZeroNorm_le_of_forall_le ht fun t ht_mem ↦ ?_
  refine (norm_rlFractionalIntegral_le_new01 hp hα hf ht_mem).trans ?_
  rw [supercriticalSupConst]
  refine mul_le_mul_of_nonneg_right ?_ (bochnerLpNorm_nonneg (ENNReal.ofReal p) t₀ t₁ f)
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (sub_nonneg.mpr ht_mem.1) (sub_le_sub_right ht_mem.2 t₀) hαp.le)
    hdenom.le

/-- **Theorem 2 (explicit-constant form)** (`\label{continitial01}`, lines 212–215):
For $p \in (1, \infty)$, $\alpha \in (1/p, \infty)$, $t_0 \le t_1$, and
$f \in L^p(t_0, t_1; X)$, we have $J_{t_0, t}^\alpha f \in C([t_0, t_1]; X)$ and
$$\sup_{t \in [t_0, t_1]} \|J_{t_0, t}^\alpha f(t)\|_X
  \le K(\alpha, p, t_0, t_1)
    \left[\int_{t_0}^{t_1} \|f(s)\|_X^p \, ds\right]^{1/p}.$$ -/
theorem continitial01_explicit [NormedSpace ℝ X]
    {p α t₀ t₁ : ℝ} (hp : 1 < p) (hα : 1 / p < α) (ht : t₀ ≤ t₁) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    ContinuousOn (rlFractionalIntegral α t₀ f) (Icc t₀ t₁) ∧
      cZeroNorm t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
        supercriticalSupConst α p t₀ t₁ * (∫ s in Icc t₀ t₁, ‖f s‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨continuousOn_rlFractionalIntegral hp hα hf, ?_⟩
  rw [← bochnerLpNorm_ofReal_eq_integral_rpow hp0 hf]
  exact cZeroNorm_rlFractionalIntegral_le hp hα ht hf

/-- **Theorem 2** (`\label{continitial01}`, lines 212–215):
Consider $p \in (1, \infty)$ and $\alpha \in (1/p, \infty)$ on $[t_0, t_1]$ with $t_0 < t_1$.
There exists $K = K(\alpha, p, t_0, t_1) > 0$ such that for every $f \in L^p(t_0, t_1; X)$,
$J_{t_0, t}^\alpha f \in C([t_0, t_1]; X)$ and
$$\sup_{t \in [t_0, t_1]} \|J_{t_0, t}^\alpha f(t)\|_X
  \le K \left[\int_{t_0}^{t_1} \|f(s)\|_X^p \, ds\right]^{1/p}.$$ -/
theorem continitial01 [NormedSpace ℝ X]
    {p α t₀ t₁ : ℝ} (hp : 1 < p) (hα : 1 / p < α) (ht : t₀ < t₁) :
    ∃ K > 0, ∀ f : ℝ → X, MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f →
      ContinuousOn (rlFractionalIntegral α t₀ f) (Icc t₀ t₁) ∧
        cZeroNorm t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
          K * (∫ s in Icc t₀ t₁, ‖f s‖ ^ p) ^ (1 / p) :=
  ⟨supercriticalSupConst α p t₀ t₁, supercriticalSupConst_pos hp hα ht,
    fun _ hf ↦ continitial01_explicit hp hα ht.le hf⟩

end Papers.arxiv_2410_00830
