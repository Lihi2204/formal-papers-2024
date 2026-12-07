module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, Matheau Santana-Gijzen,
   "Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft
   Decomposition", arXiv:2405.19553, https://arxiv.org/abs/2405.19553. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19553.MixtureMixing

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Mixture Hypercontractivity

Formalizes Section 8 (`Lemma \ref{hyper}`, `main.tex:1419–1524`, `1562–1563`) of Lee &
Santana-Gijzen (`arXiv:2405.19553v2`): Gross hypercontractivity for reversible Markov semigroups
on finite probability mixtures under generator soft decomposition and component log-Sobolev
inequalities on `S.InCore`, lifted to general nonnegative bounded measurable observables via
`S.core_dense`.

## Main declarations

- `Papers.arxiv_2405_19553.hyperExponent`,
  `Papers.arxiv_2405_19553.hyperTheta`: Gross exponent curve `q(t) = 1 + (p - 1) e^{2t/C*}`
  and mixture penalty `(1 / w*)^{1/p - 1/q}`.
- `Papers.arxiv_2405_19553.mixture_hypercontractivity`: `Lemma \ref{hyper}` (`main.tex:1419`).
- `Papers.arxiv_2405_19553.mixture_hypercontractivity_two_four`: `L² → L⁴` specialization
  (`main.tex:1523–1524`).
- `Papers.arxiv_2405_19553.mixture_hypercontractivity_half_step`: dyadic `L^{p/2} → L^p` step
  (`main.tex:1562–1563`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_19553

open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped ENNReal BigOperators Topology

section Hypercontractivity

/-- Gross exponent curve `q(t) = 1 + (p - 1) e^{2 t / C*}` (`main.tex:1420`). -/
def hyperExponent (p Cstar t : ℝ) : ℝ :=
  1 + (p - 1) * Real.exp (2 * t / Cstar)

/-- Mixture hypercontractive penalty factor `θ(q, p) = (1 / w*)^{1/p - 1/q}`
(`main.tex:1442`). -/
def hyperTheta (wStar q p : ℝ) : ℝ :=
  (1 / wStar) ^ (1 / p - 1 / q)

@[simp]
lemma hyperExponent_zero (p Cstar : ℝ) : hyperExponent p Cstar 0 = p := by
  simp [hyperExponent]

lemma hyperExponent_gt_one {p Cstar t : ℝ} (hp : 1 < p) : 1 < hyperExponent p Cstar t := by
  rw [hyperExponent]
  have : 0 < (p - 1) * Real.exp (2 * t / Cstar) := mul_pos (sub_pos.mpr hp) (Real.exp_pos _)
  linarith

lemma hasDerivAt_hyperExponent (p : ℝ) {Cstar : ℝ} (hC : Cstar ≠ 0) (t : ℝ) :
    HasDerivAt (hyperExponent p Cstar) ((2 / Cstar) * (hyperExponent p Cstar t - 1)) t := by
  have hd_lin : HasDerivAt (fun s : ℝ ↦ 2 * s / Cstar) (2 / Cstar) t := by
    have h := ((hasDerivAt_id t).const_mul 2).div_const Cstar
    simpa [mul_one] using h
  have hd_exp := (Real.hasDerivAt_exp (2 * t / Cstar)).comp t hd_lin
  have hd_mul := hd_exp.const_mul (p - 1)
  have hd_add := (hasDerivAt_const t (1 : ℝ)).add hd_mul
  refine (hd_add.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp only [hyperExponent]
  field_simp [hC]
  ring

/-- `L^2(μ)` convergence of uniformly bounded measurable observables implies `L^r(μ)` convergence
for every `1 ≤ r`. -/
private lemma tendsto_lpNorm_of_tendsto_integral_sq {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {r B : ℝ} (hr : 1 ≤ r)
    {u : ℕ → E → ℝ} {f : E → ℝ} (hu_bm : ∀ n, IsBoundedMeasurable (u n))
    (hf_bm : IsBoundedMeasurable f) (hu_le : ∀ n x, |u n x| ≤ B) (hf_le : ∀ x, |f x| ≤ B)
    (htend : Tendsto (fun n ↦ ∫ x, (u n x - f x) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ lpNorm r μ (u n)) atTop (𝓝 (lpNorm r μ f)) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  let g : ℕ → E → ℝ := fun n x ↦ u n x - f x
  have hg_bm : ∀ n, IsBoundedMeasurable (g n) := fun n ↦ (hu_bm n).sub hf_bm
  have hg_le : ∀ n x, |g n x| ≤ 2 * B := fun n x ↦ by
    dsimp only [g]
    exact (abs_sub _ _).trans (by linarith [hu_le n x, hf_le x])
  have hg_tend : Tendsto (fun n ↦ lpNorm r μ (g n)) atTop (𝓝 0) := by
    by_cases hr2 : r ≤ 2
    · have hsqrt : Tendsto (fun n ↦ Real.sqrt (∫ x, (u n x - f x) ^ 2 ∂μ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp htend
      refine squeeze_zero (fun n ↦ lpNorm_nonneg r μ (g n)) (fun n ↦ ?_) hsqrt
      have hmono := lpNorm_mono_exponent hr2 μ (hg_bm n)
      have hl2 : lpNorm 2 μ (g n) = Real.sqrt (∫ x, (u n x - f x) ^ 2 ∂μ) := by
        rw [← Real.sqrt_sq (lpNorm_nonneg 2 μ (g n)), lpNorm_two_sq_eq_integral_sq μ (hg_bm n)]
      exact hmono.trans_eq hl2
    · have hr2_gt : 2 < r := lt_of_not_ge hr2
      have hr2_nn : 0 ≤ r - 2 := sub_nonneg.mpr hr2_gt.le
      have hpow_tend : Tendsto
          (fun n ↦ ((2 * B) ^ (r - 2) * ∫ x, (u n x - f x) ^ 2 ∂μ) ^ (1 / r))
          atTop (𝓝 0) := by
        have hcont : Continuous (fun y : ℝ ↦ y ^ (1 / r)) :=
          continuous_id.rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hr_pos.le)
        have hmul_tend : Tendsto
            (fun n ↦ (2 * B) ^ (r - 2) * ∫ x, (u n x - f x) ^ 2 ∂μ) atTop (𝓝 0) := by
          simpa using htend.const_mul ((2 * B) ^ (r - 2))
        have h0 : (0 : ℝ) ^ (1 / r) = 0 := Real.zero_rpow (one_div_ne_zero hr_pos.ne')
        simpa only [Function.comp_def, h0] using (hcont.tendsto 0).comp hmul_tend
      refine squeeze_zero (fun n ↦ lpNorm_nonneg r μ (g n)) (fun n ↦ ?_) hpow_tend
      rw [lpNorm_eq_integral_rpow hr_pos μ (hg_bm n)]
      have hpt_le : ∀ x, |g n x| ^ r ≤ (2 * B) ^ (r - 2) * (u n x - f x) ^ 2 := fun x ↦ by
        by_cases h0 : g n x = 0
        · have hzero : u n x - f x = 0 := h0
          simp [h0, hzero, Real.zero_rpow hr_pos.ne']
        · have hpos : 0 < |g n x| := abs_pos.mpr h0
          have hsplit : |g n x| ^ r = |g n x| ^ (r - 2) * |g n x| ^ (2 : ℝ) := by
            rw [← Real.rpow_add hpos, sub_add_cancel]
          have h2eq : |g n x| ^ (2 : ℝ) = (u n x - f x) ^ 2 := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
          have hbd : |g n x| ^ (r - 2) ≤ (2 * B) ^ (r - 2) :=
            Real.rpow_le_rpow (abs_nonneg _) (hg_le n x) hr2_nn
          rw [hsplit, h2eq]
          exact mul_le_mul_of_nonneg_right hbd (sq_nonneg _)
      have hint_le : ∫ x, |g n x| ^ r ∂μ ≤ (2 * B) ^ (r - 2) * ∫ x, (u n x - f x) ^ 2 ∂μ := by
        have h1 := integral_mono
          ((isBoundedMeasurable_rpow_abs (hg_bm n) hr_pos.le).integrable_finite (μ := μ))
          ((((hg_bm n).pow 2).const_mul ((2 * B) ^ (r - 2))).integrable_finite (μ := μ)) hpt_le
        simpa [g, integral_const_mul] using h1
      exact Real.rpow_le_rpow
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hint_le (one_div_nonneg.mpr hr_pos.le)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hg_tend
  rw [Real.norm_eq_abs, abs_le]
  have h1 : lpNorm r μ (u n) ≤ lpNorm r μ (g n) + lpNorm r μ f := by
    have heq : u n = fun x ↦ g n x + f x := by ext x; dsimp only [g]; ring
    rw [heq]
    exact lpNorm_add_le hr μ (hg_bm n) hf_bm
  have h2 : lpNorm r μ f ≤ lpNorm r μ (g n) + lpNorm r μ (u n) := by
    have htri := lpNorm_add_le hr μ ((hg_bm n).const_mul (-1)) (hu_bm n)
    have hf_eq : (fun x ↦ (-1 : ℝ) * g n x + u n x) = f := by
      ext x; dsimp only [g]; ring
    rw [hf_eq, lpNorm_const_mul, abs_neg, abs_one, one_mul] at htri
    exact htri
  exact ⟨by linarith, by linarith⟩

/-- Core-observable version of `Lemma \ref{hyper}` (`main.tex:1419–1522`). -/
private theorem mixture_hypercontractivity_core {E : Type*} [MeasurableSpace E]
    {M : ℕ} {w : Fin M → ℝ} {wStar : ℝ} (hwStar : 0 < wStar) (hw_ge : ∀ k, wStar ≤ w k)
    (hw1 : ∑ k : Fin M, w k = 1) (ν : Fin M → Measure E) [∀ k, IsProbabilityMeasure (ν k)]
    (S : ReversibleMarkovSemigroup (mixtureMeasure w ν))
    (Lk : Fin M → (E → ℝ) → E → ℝ) {Cstar p : ℝ} (hCstar : 0 < Cstar) (hp : 1 < p)
    (hdecomp : ∀ {g : E → ℝ}, S.InCore g →
      ∫ x, g x * S.L g x ∂(mixtureMeasure w ν) ≤
        ∑ k : Fin M, w k * ∫ x, g x * Lk k g x ∂(ν k))
    (hlsi : ∀ (k : Fin M) {g : E → ℝ}, S.InCore g → (∀ x, 0 ≤ g x) →
      (ν k).entropy (fun x ↦ g x ^ 2) ≤ 2 * Cstar * (-∫ x, g x * Lk k g x ∂(ν k)))
    {t : ℝ} (ht : 0 ≤ t) {f : E → ℝ} (hf : S.InCore f) (hf_nn : ∀ x, 0 ≤ f x) :
    lpNorm (hyperExponent p Cstar t) (mixtureMeasure w ν) (markovStepOp (S.P t) f) /
        wStar ^ (1 / hyperExponent p Cstar t) ≤
      lpNorm p (mixtureMeasure w ν) f / wStar ^ (1 / p) ∧
    lpNorm (hyperExponent p Cstar t) (mixtureMeasure w ν) (markovStepOp (S.P t) f) ≤
      hyperTheta wStar (hyperExponent p Cstar t) p * lpNorm p (mixtureMeasure w ν) f := by
  have hw0 : ∀ k, 0 ≤ w k := fun k ↦ hwStar.le.trans (hw_ge k)
  let π : Measure E := mixtureMeasure w ν
  have : IsProbabilityMeasure π := isProbabilityMeasure_mixtureMeasure hw0 hw1 ν
  have : IsMarkovKernel (S.P t) := S.isMarkovKernel ht
  have hf_bm : IsBoundedMeasurable f := S.core_bm hf
  let qt : ℝ := hyperExponent p Cstar t
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hqt_gt1 : 1 < qt := hyperExponent_gt_one hp
  have hqt_pos : 0 < qt := zero_lt_one.trans hqt_gt1
  -- Step 1: Prove the core log-derivative monotonicity for uniformly positive `h ≥ c > 0`.
  have hstrict_pos : ∀ {h : E → ℝ} {c B : ℝ}, S.InCore h → 0 < c →
      (∀ x, c ≤ h x) → (∀ x, h x ≤ B) →
      lpNorm qt π (markovStepOp (S.P t) h) / wStar ^ (1 / qt) ≤
        lpNorm p π h / wStar ^ (1 / p) := by
    intro h c B hh_core hc hhc hhB
    have hh : IsBoundedMeasurable h := S.core_bm hh_core
    rcases ht.eq_or_lt with rfl | ht_pos
    · have hp0 : markovStepOp (S.P 0) h = h := funext fun x ↦ S.semigroup_zero hh.measurable x
      simp [qt, hp0]
    let qfn : ℝ → ℝ := hyperExponent p Cstar
    let q'fn : ℝ → ℝ := fun s ↦ (2 / Cstar) * (qfn s - 1)
    let Φ : ℝ → ℝ := fun s ↦
      Real.log (∫ x, markovStepOp (S.P s) h x ^ qfn s ∂π) / qfn s -
        Real.log wStar / qfn s
    have hq_pos : ∀ s ∈ Icc 0 t, 0 < qfn s := fun s _ ↦ zero_lt_one.trans (hyperExponent_gt_one hp)
    have hq_deriv : ∀ s ∈ Icc 0 t, HasDerivWithinAt qfn (q'fn s) (Icc 0 t) s :=
      fun s _ ↦ (hasDerivAt_hyperExponent p hCstar.ne' s).hasDerivWithinAt
    have hq_cont : ContinuousOn qfn (Icc 0 t) :=
      fun s hs ↦ (hq_deriv s hs).continuousWithinAt
    have hq'_cont : ContinuousOn q'fn (Icc 0 t) :=
      continuousOn_const.mul (hq_cont.sub continuousOn_const)
    -- Compute derivative of `Φ` on `Icc 0 t` and show it is `≤ 0` (`main.tex:1475–1521`).
    have hΦ_deriv_nonpos : ∀ s ∈ Icc 0 t,
        ∃ d : ℝ, HasDerivWithinAt Φ d (Icc 0 t) s ∧ d ≤ 0 := by
      intro s hs
      have : IsMarkovKernel (S.P s) := S.isMarkovKernel hs.1
      have hd_logE := S.hasDerivWithinAt_log_integral_rpow hh_core hc hhc hhB
        hq_cont hq'_cont hq_deriv hq_pos hs
      have hqs_ne : qfn s ≠ 0 := (hq_pos s hs).ne'
      have hd_inv : HasDerivWithinAt (fun r ↦ (qfn r)⁻¹) (-q'fn s / (qfn s) ^ 2) (Icc 0 t) s := by
        have h := (hq_deriv s hs).inv hqs_ne
        exact h.congr_deriv (by ring)
      have hd_term1 : HasDerivWithinAt
          (fun r ↦ Real.log (∫ x, markovStepOp (S.P r) h x ^ qfn r ∂π) * (qfn r)⁻¹)
          (_ * (qfn s)⁻¹ +
            Real.log (∫ x, markovStepOp (S.P s) h x ^ qfn s ∂π) * (-q'fn s / (qfn s) ^ 2))
          (Icc 0 t) s := hd_logE.mul hd_inv
      have hd_term2 : HasDerivWithinAt (fun r ↦ Real.log wStar * (qfn r)⁻¹)
          (Real.log wStar * (-q'fn s / (qfn s) ^ 2)) (Icc 0 t) s :=
        hd_inv.const_mul (Real.log wStar)
      have hd_Φ : HasDerivWithinAt Φ
          ((_ * (qfn s)⁻¹ +
              Real.log (∫ x, markovStepOp (S.P s) h x ^ qfn s ∂π) * (-q'fn s / (qfn s) ^ 2)) -
            Real.log wStar * (-q'fn s / (qfn s) ^ 2))
          (Icc 0 t) s :=
        (hd_term1.sub hd_term2).congr
          (fun r _ ↦ by dsimp only [Φ]; simp [div_eq_mul_inv])
          (by dsimp only [Φ]; simp [div_eq_mul_inv])
      refine ⟨_, hd_Φ, ?_⟩
      -- Identify with `(q'/(q² E)) Ent_π(u^q) + (1/E) ⟨u^{q-1}, L u⟩ + log(w*) q'/q²`
      let u : E → ℝ := markovStepOp (S.P s) h
      have hu_core : S.InCore u := S.core_semigroup hs.1 hh_core
      have hu_bm : IsBoundedMeasurable u := S.core_bm hu_core
      have hu_nn : ∀ x, 0 ≤ u x := markovStepOp_nonneg (S.P s) fun y ↦ hc.le.trans (hhc y)
      have hclb : ∀ x, c ≤ u x := fun x ↦ by
        calc c = markovStepOp (S.P s) (fun _ ↦ c) x := (markovStepOp_const _ c x).symm
          _ ≤ u x := markovStepOp_mono _ (integrable_const c) hh.integrable_finite hhc
      have hqs_gt1 : 1 < qfn s := hyperExponent_gt_one hp
      have hqs_pos : 0 < qfn s := zero_lt_one.trans hqs_gt1
      have hE_pos : 0 < ∫ x, u x ^ qfn s ∂π := by
        have hclb_q : ∀ x, c ^ qfn s ≤ u x ^ qfn s :=
          fun x ↦ Real.rpow_le_rpow hc.le (hclb x) hqs_pos.le
        have huc_bm : IsBoundedMeasurable (fun x ↦ u x ^ qfn s) := by
          have heq : (fun x ↦ u x ^ qfn s) = fun x ↦ |u x| ^ qfn s :=
            funext fun x ↦ (abs_of_nonneg (hu_nn x)).symm ▸ rfl
          rw [heq]; exact isBoundedMeasurable_rpow_abs hu_bm hqs_pos.le
        have hle := integral_mono (integrable_const (c ^ qfn s))
          (huc_bm.integrable_finite (μ := π)) hclb_q
        rw [integral_const, probReal_univ, one_smul] at hle
        exact (Real.rpow_pos_of_pos hc _).trans_le hle
      let E_val : ℝ := ∫ x, u x ^ qfn s ∂π
      have hent_def : π.entropy (fun x ↦ u x ^ qfn s) =
          (∫ x, Real.log (u x ^ qfn s) * u x ^ qfn s ∂π) - E_val * Real.log E_val := by
        rw [Measure.entropy_def]
        dsimp only [E_val]
        congr 1
        exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
      -- Soft generator decomposition and Stroock–Varopoulos (`\eqref{8.11}`):
      let g_half : E → ℝ := fun x ↦ u x ^ (qfn s / 2)
      have hghalf_core : S.InCore g_half := S.core_pos_rpow hu_core hc hclb (by positivity)
      have hghalf_nn : ∀ x, 0 ≤ g_half x := fun x ↦ Real.rpow_nonneg (hu_nn x) _
      have hghalf_bm : IsBoundedMeasurable g_half := S.core_bm hghalf_core
      have hsv := S.inner_rpow_sub_one_generator_le hqs_gt1 hu_core hghalf_core hu_nn
      have hghalf_sq : (fun x ↦ g_half x ^ 2) = fun x ↦ u x ^ qfn s := by
        ext x; dsimp only [g_half]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hu_nn x), Nat.cast_ofNat]
        congr 1; ring
      have hdec := hdecomp hghalf_core
      -- Component LSI: `⟨g_half, L_k g_half⟩_{ν_k} ≤ -(1/(2 C*)) Ent_{ν_k}(u^q)`.
      have hlsi_sum : ∑ k : Fin M, w k * ∫ x, g_half x * Lk k g_half x ∂(ν k) ≤
          -(1 / (2 * Cstar)) * ∑ k : Fin M, w k * (ν k).entropy (fun x ↦ u x ^ qfn s) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk := hlsi k hghalf_core hghalf_nn
        rw [hghalf_sq] at hk
        have hk' : ∫ x, g_half x * Lk k g_half x ∂(ν k) ≤
            -(1 / (2 * Cstar)) * (ν k).entropy (fun x ↦ u x ^ qfn s) := by
          have hmul := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 1 / (2 * Cstar))
          have h1 : (1 / (2 * Cstar)) * (2 * Cstar * (-∫ x, g_half x * Lk k g_half x ∂(ν k))) =
              -∫ x, g_half x * Lk k g_half x ∂(ν k) := by
            field_simp [hCstar.ne']
          linarith
        have hwk := mul_le_mul_of_nonneg_left hk' (hw0 k)
        linarith
      -- Entropy decomposition on `π = mixtureMeasure w ν`:
      have huq_bm : IsBoundedMeasurable (fun x ↦ u x ^ qfn s) := by
        rw [← hghalf_sq]; exact hghalf_bm.pow 2
      have hent_mix := (entropy_mixtureMeasure_le hwStar hw_ge hw1 ν huq_bm
        fun x ↦ Real.rpow_nonneg (hu_nn x) _).2
      -- Note `q'fn s = (2 / Cstar) * (qfn s - 1) > 0`, and `4*(q-1)*(1/(2*C*)) = q'fn s`!
      have hode : 4 * (qfn s - 1) * (1 / (2 * Cstar)) = q'fn s := by
        dsimp only [q'fn]
        field_simp [hCstar.ne']
        ring
      have hq'_pos : 0 < q'fn s := by
        dsimp only [q'fn]; exact mul_pos (div_pos zero_lt_two hCstar) (sub_pos.mpr hqs_gt1)
      -- Combine inequalities!
      have hgen_bound : ∫ x, u x ^ (qfn s - 1) * S.L u x ∂π ≤
          -(q'fn s / (qfn s) ^ 2) * ∑ k : Fin M, w k * (ν k).entropy (fun x ↦ u x ^ qfn s) := by
        have hstep1 : ∫ x, u x ^ (qfn s - 1) * S.L u x ∂π ≤
            (4 * (qfn s - 1) / (qfn s) ^ 2) *
              ∑ k : Fin M, w k * ∫ x, g_half x * Lk k g_half x ∂(ν k) :=
          hsv.trans (mul_le_mul_of_nonneg_left hdec (by positivity))
        have hstep2 := hstep1.trans
          (mul_le_mul_of_nonneg_left hlsi_sum (by positivity : 0 ≤ 4 * (qfn s - 1) / (qfn s) ^ 2))
        refine hstep2.trans_eq ?_
        have hcoef : (4 * (qfn s - 1) / (qfn s) ^ 2) * (-(1 / (2 * Cstar))) =
            -(q'fn s / (qfn s) ^ 2) := by
          rw [← hode]; ring
        rw [← mul_assoc, hcoef]
      -- Rewrite the derivative expression cleanly:
      have hd_eq : ((q'fn s / (qfn s * E_val)) * (∫ x, Real.log (u x ^ qfn s) * u x ^ qfn s ∂π) +
            (qfn s / E_val) * (∫ x, u x ^ (qfn s - 1) * S.L u x ∂π)) * (qfn s)⁻¹ +
            Real.log E_val * (-q'fn s / (qfn s) ^ 2) -
            Real.log wStar * (-q'fn s / (qfn s) ^ 2) =
          (q'fn s / ((qfn s) ^ 2 * E_val)) * π.entropy (fun x ↦ u x ^ qfn s) +
            (1 / E_val) * (∫ x, u x ^ (qfn s - 1) * S.L u x ∂π) +
            Real.log wStar * (q'fn s / (qfn s) ^ 2) := by
        rw [hent_def]
        have hE_ne : E_val ≠ 0 := hE_pos.ne'
        field_simp [hqs_ne, hE_ne]
        ring
      change ((q'fn s / (qfn s * E_val)) * (∫ x, Real.log (u x ^ qfn s) * u x ^ qfn s ∂π) +
          (qfn s / E_val) * (∫ x, u x ^ (qfn s - 1) * S.L u x ∂π)) * (qfn s)⁻¹ +
          Real.log E_val * (-q'fn s / (qfn s) ^ 2) -
          Real.log wStar * (-q'fn s / (qfn s) ^ 2) ≤ 0
      rw [hd_eq]
      have hterm_ent := mul_le_mul_of_nonneg_left hent_mix
        (by positivity : 0 ≤ q'fn s / ((qfn s) ^ 2 * E_val))
      have hterm_gen := mul_le_mul_of_nonneg_left hgen_bound
        (by positivity : 0 ≤ 1 / E_val)
      have hcancel : (q'fn s / ((qfn s) ^ 2 * E_val)) *
            ((∑ k : Fin M, w k * (ν k).entropy (fun x ↦ u x ^ qfn s)) - Real.log wStar * E_val) +
          (1 / E_val) * (-(q'fn s / (qfn s) ^ 2) *
            ∑ k : Fin M, w k * (ν k).entropy (fun x ↦ u x ^ qfn s)) +
          Real.log wStar * (q'fn s / (qfn s) ^ 2) = 0 := by
        have hE_ne : E_val ≠ 0 := hE_pos.ne'
        field_simp [hqs_ne, hE_ne]
        ring
      linarith
    -- Apply `antitoneOn_of_hasDerivWithinAt_nonpos` on `Icc 0 t`:
    have hΦ_anti : AntitoneOn Φ (Icc 0 t) := by
      choose dfn hdfn hd_le using hΦ_deriv_nonpos
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
        (f' := fun s ↦ if hs : s ∈ Icc 0 t then dfn s hs else 0) ?_ ?_ ?_
      · intro s hs
        exact (hdfn s hs).continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs_mem : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.le⟩
        simp only [hs_mem, ↓reduceDIte]
        exact (hdfn s hs_mem).mono interior_subset
      · intro s hs
        rw [interior_Icc] at hs
        have hs_mem : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.le⟩
        simp only [hs_mem, ↓reduceDIte]
        exact hd_le s hs_mem
    have hΦ_le : Φ t ≤ Φ 0 := hΦ_anti ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
    -- Exponentiate `Φ t ≤ Φ 0` to obtain the norm ratio inequality!
    have hexp_le := Real.exp_le_exp.mpr hΦ_le
    have hident : ∀ (s : ℝ) (hs : s ∈ Icc 0 t),
        Real.exp (Φ s) =
          lpNorm (qfn s) π (markovStepOp (S.P s) h) / wStar ^ (1 / qfn s) := by
      intro s hs
      have : IsMarkovKernel (S.P s) := S.isMarkovKernel hs.1
      have hqs_pos : 0 < qfn s := hq_pos s hs
      have hus_bm := isBoundedMeasurable_markovStepOp (S.P s) hh
      have hus_nn : ∀ x, 0 ≤ markovStepOp (S.P s) h x :=
        markovStepOp_nonneg (S.P s) fun y ↦ hc.le.trans (hhc y)
      have hclb : ∀ x, c ≤ markovStepOp (S.P s) h x := fun x ↦ by
        calc c = markovStepOp (S.P s) (fun _ ↦ c) x := (markovStepOp_const _ c x).symm
          _ ≤ markovStepOp (S.P s) h x :=
            markovStepOp_mono _ (integrable_const c) hh.integrable_finite hhc
      have hlp_eq : lpNorm (qfn s) π (markovStepOp (S.P s) h) =
          (∫ x, markovStepOp (S.P s) h x ^ qfn s ∂π) ^ (1 / qfn s) := by
        rw [lpNorm_eq_integral_rpow hqs_pos π hus_bm]
        congr 1
        exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [abs_of_nonneg (hus_nn x)])
      have hE_pos : 0 < ∫ x, markovStepOp (S.P s) h x ^ qfn s ∂π := by
        have h1 : ∀ x, c ^ qfn s ≤ markovStepOp (S.P s) h x ^ qfn s :=
          fun x ↦ Real.rpow_le_rpow hc.le (hclb x) hqs_pos.le
        have hbm_pow : IsBoundedMeasurable (fun x ↦ markovStepOp (S.P s) h x ^ qfn s) := by
          have heq : (fun x ↦ markovStepOp (S.P s) h x ^ qfn s) =
              fun x ↦ |markovStepOp (S.P s) h x| ^ qfn s :=
            funext fun x ↦ by rw [abs_of_nonneg (hus_nn x)]
          rw [heq]; exact isBoundedMeasurable_rpow_abs hus_bm hqs_pos.le
        have hle := integral_mono (integrable_const _) (hbm_pow.integrable_finite (μ := π)) h1
        rw [integral_const, probReal_univ, one_smul] at hle
        exact (Real.rpow_pos_of_pos hc _).trans_le hle
      dsimp only [Φ]
      rw [hlp_eq, Real.exp_sub, Real.rpow_def_of_pos hE_pos, Real.rpow_def_of_pos hwStar]
      have h1 : Real.log (∫ x, markovStepOp (S.P s) h x ^ qfn s ∂π) / qfn s =
          Real.log (∫ x, markovStepOp (S.P s) h x ^ qfn s ∂π) * (1 / qfn s) := by ring
      have h2 : Real.log wStar / qfn s = Real.log wStar * (1 / qfn s) := by ring
      rw [h1, h2]
    rw [hident t ⟨ht_pos.le, le_rfl⟩, hident 0 ⟨le_rfl, ht_pos.le⟩] at hexp_le
    have hp0_eq : markovStepOp (S.P 0) h = h := funext fun x ↦ S.semigroup_zero hh.measurable x
    have hq0_eq : qfn 0 = p := hyperExponent_zero p Cstar
    rwa [hp0_eq, hq0_eq] at hexp_le
  -- Step 2: Extend from strictly positive `f + ε` (`ε > 0`, still in `S.InCore`) to `f ≥ 0`.
  obtain ⟨Mf, hMf⟩ := hf_bm.exists_abs_le
  let Bf : ℝ := max Mf 0
  have hf_le : ∀ x, f x ≤ Bf := fun x ↦ (le_abs_self _).trans ((hMf x).trans (le_max_left _ _))
  have hmain_div : lpNorm qt π (markovStepOp (S.P t) f) / wStar ^ (1 / qt) ≤
      lpNorm p π f / wStar ^ (1 / p) := by
    have hfor_eps : ∀ ε : ℝ, 0 < ε →
        lpNorm qt π (markovStepOp (S.P t) f) / wStar ^ (1 / qt) ≤
          (lpNorm p π f + ε) / wStar ^ (1 / p) := by
      intro ε hε
      let fε : E → ℝ := f + fun _ ↦ ε
      have hfε_core : S.InCore fε := S.core_add hf (S.core_const ε)
      have hfε_bm : IsBoundedMeasurable fε := S.core_bm hfε_core
      have hstep_eps := hstrict_pos (B := Bf + ε) hfε_core hε
        (fun x ↦ by dsimp only [fε, Pi.add_apply]; linarith [hf_nn x])
        (fun x ↦ by dsimp only [fε, Pi.add_apply]; linarith [hf_le x])
      have hPt_mono : lpNorm qt π (markovStepOp (S.P t) f) ≤
          lpNorm qt π (markovStepOp (S.P t) fε) := by
        refine lpNorm_mono π (isBoundedMeasurable_markovStepOp (S.P t) hf_bm)
          (isBoundedMeasurable_markovStepOp (S.P t) hfε_bm) fun x ↦ ?_
        rw [abs_of_nonneg (markovStepOp_nonneg (S.P t) hf_nn x)]
        exact (markovStepOp_mono (S.P t) hf_bm.integrable_finite hfε_bm.integrable_finite
          fun y ↦ by dsimp only [fε, Pi.add_apply]; linarith).trans (le_abs_self _)
      have hmink : lpNorm p π fε ≤ lpNorm p π f + ε := by
        have htri := lpNorm_add_le hp.le π hf_bm (isBoundedMeasurable_const ε)
        have hc_eq : lpNorm p π (fun _ : E ↦ ε) = ε := by
          have h1 : (fun _ : E ↦ ε) = fun x ↦ ε * (1 : E → ℝ) x := by ext; simp
          rw [h1, lpNorm_const_mul p π ε (1 : E → ℝ),
            lpNorm_one hp_pos π, abs_of_pos hε, mul_one]
        exact htri.trans_eq (by rw [hc_eq])
      calc lpNorm qt π (markovStepOp (S.P t) f) / wStar ^ (1 / qt)
          ≤ lpNorm qt π (markovStepOp (S.P t) fε) / wStar ^ (1 / qt) :=
            div_le_div_of_nonneg_right hPt_mono (Real.rpow_pos_of_pos hwStar _).le
        _ ≤ lpNorm p π fε / wStar ^ (1 / p) := hstep_eps
        _ ≤ (lpNorm p π f + ε) / wStar ^ (1 / p) :=
            div_le_div_of_nonneg_right hmink (Real.rpow_pos_of_pos hwStar _).le
    by_contra hlt
    have hgt : lpNorm p π f / wStar ^ (1 / p) <
        lpNorm qt π (markovStepOp (S.P t) f) / wStar ^ (1 / qt) := lt_of_not_ge hlt
    let δ : ℝ := lpNorm qt π (markovStepOp (S.P t) f) / wStar ^ (1 / qt) -
      lpNorm p π f / wStar ^ (1 / p)
    have hδ_pos : 0 < δ := sub_pos.mpr hgt
    let ε₀ : ℝ := (δ / 2) * wStar ^ (1 / p)
    have hε₀_pos : 0 < ε₀ := mul_pos (half_pos hδ_pos) (Real.rpow_pos_of_pos hwStar _)
    have h_app := hfor_eps ε₀ hε₀_pos
    have hwp_ne : (wStar ^ (1 / p)) ≠ 0 := (Real.rpow_pos_of_pos hwStar _).ne'
    have h_eq : (lpNorm p π f + ε₀) / wStar ^ (1 / p) =
        lpNorm p π f / wStar ^ (1 / p) + δ / 2 := by
      dsimp only [ε₀]
      rw [add_div, mul_div_cancel_right₀ _ hwp_ne]
    rw [h_eq] at h_app
    dsimp only [δ] at h_app hδ_pos
    linarith
  refine ⟨hmain_div, ?_⟩
  -- Step 3: Multiply by `(w*)^{1/q(t)}` to get `θ(q(t), p) * ‖f‖_p`.
  have hwq_pos : 0 < wStar ^ (1 / qt) := Real.rpow_pos_of_pos hwStar _
  have hmul := (div_le_iff₀ hwq_pos).mp hmain_div
  refine hmul.trans_eq ?_
  dsimp only [hyperTheta, qt, π]
  have htheta_eq : (1 / wStar) ^ (1 / p - 1 / hyperExponent p Cstar t) =
      wStar ^ (1 / hyperExponent p Cstar t) / wStar ^ (1 / p) := by
    rw [one_div wStar, Real.inv_rpow hwStar.le, ← Real.rpow_neg hwStar.le, neg_sub,
      Real.rpow_sub hwStar]
  rw [htheta_eq]
  ring

/-- **Mixture Hypercontractivity (`Lemma \ref{hyper}`, `main.tex:1419–1522`)**:
Let `S` be a reversible Markov semigroup on `π = mixtureMeasure w ν` (`w_i ≥ w* > 0`, `∑ w_i = 1`)
satisfying:
1. Generator soft decomposition: `⟨g, L g⟩_π ≤ ∑_k w_k ⟨g, L_k g⟩_{ν_k}` on `S.InCore`;
2. Component log-Sobolev inequalities (`main.tex:1427`):
   `Ent_{ν_k}(g²) ≤ 2 C* · (-⟨g, L_k g⟩_{ν_k})` (`C* > 0`) for `g ∈ S.InCore`, `g ≥ 0`.
Then for every `p > 1`, `t ≥ 0`, and nonnegative bounded measurable `f : E → ℝ`, letting
`q(t) = 1 + (p - 1) e^{2 t / C*}`:
- `‖P_t f‖_{L^{q(t)}(π)} / (w*)^{1/q(t)} ≤ ‖f‖_{L^p(π)} / (w*)^{1/p}`, and
- `‖P_t f‖_{L^{q(t)}(π)} ≤ (1 / w*)^{1/p - 1/q(t)} ‖f‖_{L^p(π)}`. -/
theorem mixture_hypercontractivity {E : Type*} [MeasurableSpace E]
    {M : ℕ} {w : Fin M → ℝ} {wStar : ℝ} (hwStar : 0 < wStar) (hw_ge : ∀ k, wStar ≤ w k)
    (hw1 : ∑ k : Fin M, w k = 1) (ν : Fin M → Measure E) [∀ k, IsProbabilityMeasure (ν k)]
    (S : ReversibleMarkovSemigroup (mixtureMeasure w ν))
    (Lk : Fin M → (E → ℝ) → E → ℝ) {Cstar p : ℝ} (hCstar : 0 < Cstar) (hp : 1 < p)
    (hdecomp : ∀ {g : E → ℝ}, S.InCore g →
      ∫ x, g x * S.L g x ∂(mixtureMeasure w ν) ≤
        ∑ k : Fin M, w k * ∫ x, g x * Lk k g x ∂(ν k))
    (hlsi : ∀ (k : Fin M) {g : E → ℝ}, S.InCore g → (∀ x, 0 ≤ g x) →
      (ν k).entropy (fun x ↦ g x ^ 2) ≤ 2 * Cstar * (-∫ x, g x * Lk k g x ∂(ν k)))
    {t : ℝ} (ht : 0 ≤ t) {f : E → ℝ} (hf : IsBoundedMeasurable f) (hf_nn : ∀ x, 0 ≤ f x) :
    lpNorm (hyperExponent p Cstar t) (mixtureMeasure w ν) (markovStepOp (S.P t) f) /
        wStar ^ (1 / hyperExponent p Cstar t) ≤
      lpNorm p (mixtureMeasure w ν) f / wStar ^ (1 / p) ∧
    lpNorm (hyperExponent p Cstar t) (mixtureMeasure w ν) (markovStepOp (S.P t) f) ≤
      hyperTheta wStar (hyperExponent p Cstar t) p * lpNorm p (mixtureMeasure w ν) f := by
  have hw0 : ∀ k, 0 ≤ w k := fun k ↦ hwStar.le.trans (hw_ge k)
  let π : Measure E := mixtureMeasure w ν
  have : IsProbabilityMeasure π := isProbabilityMeasure_mixtureMeasure hw0 hw1 ν
  have : IsMarkovKernel (S.P t) := S.isMarkovKernel ht
  let qt : ℝ := hyperExponent p Cstar t
  have hqt_gt1 : 1 < qt := hyperExponent_gt_one hp
  obtain ⟨Mf, hMf⟩ := hf.exists_abs_le
  let B : ℝ := max Mf 0
  have hB : 0 ≤ B := le_max_right Mf 0
  have hf_le : ∀ x, |f x| ≤ B := fun x ↦ (hMf x).trans (le_max_left Mf 0)
  obtain ⟨s, hs_core, hs_le, hs_nn_imp, hs_tend⟩ := S.core_dense hf hB hf_le
  have hs_nn : ∀ n x, 0 ≤ s n x := hs_nn_imp hf_nn
  have hs_bm : ∀ n, IsBoundedMeasurable (s n) := fun n ↦ S.core_bm (hs_core n)
  have hcore_le : ∀ n,
      lpNorm qt π (markovStepOp (S.P t) (s n)) / wStar ^ (1 / qt) ≤
        lpNorm p π (s n) / wStar ^ (1 / p) := fun n ↦
    (mixture_hypercontractivity_core hwStar hw_ge hw1 ν S Lk hCstar hp hdecomp hlsi ht
      (hs_core n) (hs_nn n)).1
  have hrhs_tend : Tendsto (fun n ↦ lpNorm p π (s n) / wStar ^ (1 / p)) atTop
      (𝓝 (lpNorm p π f / wStar ^ (1 / p))) :=
    (tendsto_lpNorm_of_tendsto_integral_sq hp.le hs_bm hf hs_le hf_le hs_tend).div_const _
  have hPt_sq_tend : Tendsto
      (fun n ↦ ∫ x, (markovStepOp (S.P t) (s n) x - markovStepOp (S.P t) f x) ^ 2 ∂π)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hs_tend
    let dn : E → ℝ := fun x ↦ s n x - f x
    have hdn_bm : IsBoundedMeasurable dn := (hs_bm n).sub hf
    have hPt_dn_bm : IsBoundedMeasurable (markovStepOp (S.P t) dn) :=
      isBoundedMeasurable_markovStepOp (S.P t) hdn_bm
    have hsub_eq : ∀ x, markovStepOp (S.P t) (s n) x - markovStepOp (S.P t) f x =
        markovStepOp (S.P t) dn x := fun x ↦
      (markovStepOp_sub (S.P t) (hs_bm n).integrable_finite hf.integrable_finite).symm
    simp_rw [hsub_eq]
    rw [← lpNorm_two_sq_eq_integral_sq π hPt_dn_bm, ← lpNorm_two_sq_eq_integral_sq π hdn_bm]
    have hcontr := lpNorm_markovStepOp_le (S.P t) (fun h hh ↦ S.integral_semigroup ht hh)
      (by norm_num : (1 : ℝ) ≤ 2) hdn_bm
    exact pow_le_pow_left₀ (lpNorm_nonneg 2 π _) hcontr 2
  have hlhs_tend : Tendsto
      (fun n ↦ lpNorm qt π (markovStepOp (S.P t) (s n)) / wStar ^ (1 / qt))
      atTop (𝓝 (lpNorm qt π (markovStepOp (S.P t) f) / wStar ^ (1 / qt))) :=
    (tendsto_lpNorm_of_tendsto_integral_sq hqt_gt1.le
      (fun n ↦ isBoundedMeasurable_markovStepOp (S.P t) (hs_bm n))
      (isBoundedMeasurable_markovStepOp (S.P t) hf)
      (fun n x ↦ abs_markovStepOp_le (S.P t) (hs_le n) x)
      (fun x ↦ abs_markovStepOp_le (S.P t) hf_le x) hPt_sq_tend).div_const _
  have hmain_div : lpNorm qt π (markovStepOp (S.P t) f) / wStar ^ (1 / qt) ≤
      lpNorm p π f / wStar ^ (1 / p) :=
    le_of_tendsto_of_tendsto' hlhs_tend hrhs_tend hcore_le
  refine ⟨hmain_div, ?_⟩
  have hwq_pos : 0 < wStar ^ (1 / qt) := Real.rpow_pos_of_pos hwStar _
  have hmul := (div_le_iff₀ hwq_pos).mp hmain_div
  refine hmul.trans_eq ?_
  dsimp only [hyperTheta, qt, π]
  have htheta_eq : (1 / wStar) ^ (1 / p - 1 / hyperExponent p Cstar t) =
      wStar ^ (1 / hyperExponent p Cstar t) / wStar ^ (1 / p) := by
    rw [one_div wStar, Real.inv_rpow hwStar.le, ← Real.rpow_neg hwStar.le, neg_sub,
      Real.rpow_sub hwStar]
  rw [htheta_eq]
  ring

/-- **`L² → L⁴` Mixture Hypercontractivity Specialization (`main.tex:1523–1524`)**:
at `t ≥ C* · log(3) / 2`, `q(t) ≥ 4`, so for any bounded measurable `f : E → ℝ` (signed or
nonnegative), `‖P_t f‖_{L⁴(π)} ≤ (1 / w*)^{1/4} ‖f‖_{L²(π)}`. -/
theorem mixture_hypercontractivity_two_four {E : Type*} [MeasurableSpace E]
    {M : ℕ} {w : Fin M → ℝ} {wStar : ℝ} (hwStar : 0 < wStar) (hw_ge : ∀ k, wStar ≤ w k)
    (hw1 : ∑ k : Fin M, w k = 1) (ν : Fin M → Measure E) [∀ k, IsProbabilityMeasure (ν k)]
    (S : ReversibleMarkovSemigroup (mixtureMeasure w ν))
    (Lk : Fin M → (E → ℝ) → E → ℝ) {Cstar t : ℝ} (hCstar : 0 < Cstar)
    (ht_ge : Cstar * Real.log 3 / 2 ≤ t)
    (hdecomp : ∀ {g : E → ℝ}, S.InCore g →
      ∫ x, g x * S.L g x ∂(mixtureMeasure w ν) ≤
        ∑ k : Fin M, w k * ∫ x, g x * Lk k g x ∂(ν k))
    (hlsi : ∀ (k : Fin M) {g : E → ℝ}, S.InCore g → (∀ x, 0 ≤ g x) →
      (ν k).entropy (fun x ↦ g x ^ 2) ≤ 2 * Cstar * (-∫ x, g x * Lk k g x ∂(ν k)))
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    lpNorm 4 (mixtureMeasure w ν) (markovStepOp (S.P t) f) ≤
      (1 / wStar) ^ (1 / 4 : ℝ) * lpNorm 2 (mixtureMeasure w ν) f := by
  have hw0 : ∀ k, 0 ≤ w k := fun k ↦ hwStar.le.trans (hw_ge k)
  let π : Measure E := mixtureMeasure w ν
  have : IsProbabilityMeasure π := isProbabilityMeasure_mixtureMeasure hw0 hw1 ν
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
  have ht : 0 ≤ t := ht_pos.le
  have : IsMarkovKernel (S.P t) := S.isMarkovKernel ht
  let t₀ : ℝ := Cstar * Real.log 3 / 2
  have ht₀_nn : 0 ≤ t₀ := by positivity
  have hqt₀ : hyperExponent 2 Cstar t₀ = 4 := by
    dsimp only [hyperExponent, t₀]
    have hexp_arg : 2 * (Cstar * Real.log 3 / 2) / Cstar = Real.log 3 := by
      field_simp [hCstar.ne']
    rw [hexp_arg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have htheta₀ : hyperTheta wStar 4 2 = (1 / wStar) ^ (1 / 4 : ℝ) := by
    dsimp only [hyperTheta]
    congr 1; norm_num
  -- Decompose `t = (t - t₀) + t₀`: `P_t |f| = P_{t - t₀} (P_{t₀} |f|)`.
  have hf_abs : IsBoundedMeasurable (fun x ↦ |f x|) := isBoundedMeasurable_abs hf
  have hhc_t₀ := (mixture_hypercontractivity hwStar hw_ge hw1 ν S Lk hCstar one_lt_two
    hdecomp hlsi ht₀_nn hf_abs (fun _ ↦ abs_nonneg _)).2
  rw [hqt₀, htheta₀, lpNorm_abs 2 π hf] at hhc_t₀
  have habs_Pt : ∀ x, |markovStepOp (S.P t) f x| ≤ markovStepOp (S.P t) (fun y ↦ |f y|) x :=
    fun x ↦ by
      rw [markovStepOp_apply, markovStepOp_apply, ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm f).trans_eq (by simp [Real.norm_eq_abs])
  have hdom : lpNorm 4 π (markovStepOp (S.P t) f) ≤
      lpNorm 4 π (markovStepOp (S.P t) (fun y ↦ |f y|)) :=
    lpNorm_mono π (isBoundedMeasurable_markovStepOp (S.P t) hf)
      (isBoundedMeasurable_markovStepOp (S.P t) hf_abs)
      fun x ↦ (habs_Pt x).trans (le_abs_self _)
  have htsub_nn : 0 ≤ t - t₀ := sub_nonneg.mpr ht_ge
  have : IsMarkovKernel (S.P (t - t₀)) := S.isMarkovKernel htsub_nn
  have : IsMarkovKernel (S.P t₀) := S.isMarkovKernel ht₀_nn
  have hcomp : markovStepOp (S.P t) (fun y ↦ |f y|) =
      markovStepOp (S.P (t - t₀)) (markovStepOp (S.P t₀) (fun y ↦ |f y|)) := by
    ext x
    have htsum : t = (t - t₀) + t₀ := by ring
    conv_lhs => rw [htsum]
    exact S.semigroup_add htsub_nn ht₀_nn hf_abs x
  have hcontr :
      lpNorm 4 π (markovStepOp (S.P (t - t₀)) (markovStepOp (S.P t₀) (fun y ↦ |f y|))) ≤
        lpNorm 4 π (markovStepOp (S.P t₀) (fun y ↦ |f y|)) :=
    lpNorm_markovStepOp_le (S.P (t - t₀)) (fun h hh ↦ S.integral_semigroup htsub_nn hh)
      (by norm_num) (isBoundedMeasurable_markovStepOp (S.P t₀) hf_abs)
  rw [← hcomp] at hcontr
  exact (hdom.trans hcontr).trans hhc_t₀

/-- General dyadic hypercontractive step (`Lemma \ref{hyper}` at exponent `p / 2 → p`,
`p > 2`, `main.tex:1562–1563`): if `t ≥ (C* / 2) * log ((p - 1) / (p / 2 - 1))`, then for every
nonnegative bounded measurable `h : E → ℝ`,
`‖P_t h‖_{L^p(π)} ≤ (1 / w*)^{1 / p} ‖h‖_{L^{p/2}(π)}`.
(Note: `(1 / w*)^{2/p - 1/p} = (1 / w*)^{1/p}`; `main.tex:1562` writes `(w*)^{-1/(2p)}` due to a
factor-of-2 typo in `1/(p/2) - 1/p = 1/p`; see `README.md`.) -/
theorem mixture_hypercontractivity_half_step {E : Type*} [MeasurableSpace E]
    {M : ℕ} {w : Fin M → ℝ} {wStar : ℝ} (hwStar : 0 < wStar) (hw_ge : ∀ k, wStar ≤ w k)
    (hw1 : ∑ k : Fin M, w k = 1) (ν : Fin M → Measure E) [∀ k, IsProbabilityMeasure (ν k)]
    (S : ReversibleMarkovSemigroup (mixtureMeasure w ν))
    (Lk : Fin M → (E → ℝ) → E → ℝ) {Cstar p t : ℝ} (hCstar : 0 < Cstar) (hp : 2 < p)
    (ht_ge : (Cstar / 2) * Real.log ((p - 1) / (p / 2 - 1)) ≤ t)
    (hdecomp : ∀ {g : E → ℝ}, S.InCore g →
      ∫ x, g x * S.L g x ∂(mixtureMeasure w ν) ≤
        ∑ k : Fin M, w k * ∫ x, g x * Lk k g x ∂(ν k))
    (hlsi : ∀ (k : Fin M) {g : E → ℝ}, S.InCore g → (∀ x, 0 ≤ g x) →
      (ν k).entropy (fun x ↦ g x ^ 2) ≤ 2 * Cstar * (-∫ x, g x * Lk k g x ∂(ν k)))
    {h : E → ℝ} (hh : IsBoundedMeasurable h) (hh_nn : ∀ x, 0 ≤ h x) :
    lpNorm p (mixtureMeasure w ν) (markovStepOp (S.P t) h) ≤
      (1 / wStar) ^ (1 / p) * lpNorm (p / 2) (mixtureMeasure w ν) h := by
  have hw0 : ∀ k, 0 ≤ w k := fun k ↦ hwStar.le.trans (hw_ge k)
  let π : Measure E := mixtureMeasure w ν
  have : IsProbabilityMeasure π := isProbabilityMeasure_mixtureMeasure hw0 hw1 ν
  have hp2_gt1 : 1 < p / 2 := by linarith
  have hrat_gt1 : 1 < (p - 1) / (p / 2 - 1) := by
    rw [one_lt_div (by linarith)]; linarith
  have hlog_pos : 0 < Real.log ((p - 1) / (p / 2 - 1)) := Real.log_pos hrat_gt1
  let t₀ : ℝ := (Cstar / 2) * Real.log ((p - 1) / (p / 2 - 1))
  have ht₀_pos : 0 < t₀ := mul_pos (half_pos hCstar) hlog_pos
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht_ge
  have hqt₀ : hyperExponent (p / 2) Cstar t₀ = p := by
    dsimp only [hyperExponent, t₀]
    have hexp_arg : 2 * ((Cstar / 2) * Real.log ((p - 1) / (p / 2 - 1))) / Cstar =
        Real.log ((p - 1) / (p / 2 - 1)) := by
      field_simp [hCstar.ne']
    rw [hexp_arg, Real.exp_log (zero_lt_one.trans hrat_gt1)]
    have hden : p / 2 - 1 ≠ 0 := by linarith
    field_simp [hden]
    ring
  have htheta₀ : hyperTheta wStar p (p / 2) = (1 / wStar) ^ (1 / p) := by
    dsimp only [hyperTheta]
    congr 1
    have hp_ne : p ≠ 0 := by linarith
    field_simp [hp_ne]
    ring
  have hhc_t₀ := (mixture_hypercontractivity hwStar hw_ge hw1 ν S Lk hCstar hp2_gt1
    hdecomp hlsi ht₀_pos.le hh hh_nn).2
  rw [hqt₀, htheta₀] at hhc_t₀
  have htsub_nn : 0 ≤ t - t₀ := sub_nonneg.mpr ht_ge
  have : IsMarkovKernel (S.P (t - t₀)) := S.isMarkovKernel htsub_nn
  have : IsMarkovKernel (S.P t₀) := S.isMarkovKernel ht₀_pos.le
  have hcomp : markovStepOp (S.P t) h =
      markovStepOp (S.P (t - t₀)) (markovStepOp (S.P t₀) h) := by
    ext x
    have htsum : t = (t - t₀) + t₀ := by ring
    conv_lhs => rw [htsum]
    exact S.semigroup_add htsub_nn ht₀_pos.le hh x
  rw [hcomp]
  exact (lpNorm_markovStepOp_le (S.P (t - t₀)) (fun u hu ↦ S.integral_semigroup htsub_nn hu)
    (by linarith) (isBoundedMeasurable_markovStepOp (S.P t₀) hh)).trans hhc_t₀

end Hypercontractivity

end Papers.arxiv_2405_19553
