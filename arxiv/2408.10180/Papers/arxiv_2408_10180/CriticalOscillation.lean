module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. Carvalho-Neto, Renato Fehlberg
   Júnior, "The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces III",
   arXiv:2408.10180, https://arxiv.org/abs/2408.10180, DOI:
   https://doi.org/10.1016/j.jmaa.2024.129023. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Average
public import Papers.arxiv_2408_10180.FractionalSemigroup

import TauCeti.MeasureTheory.Integral.Average

/-!
# Critical-Order Subinterval Mean-Oscillation Estimate

Establishes the exact subinterval mean-oscillation bound for the left-sided Riemann–Liouville
fractional integral $J_{t_0, t}^{1/p}$ at the critical order $\alpha = 1 / p$ on Bochner–Lebesgue
spaces $L^p(t_0, t_1; X)$ ($1 < p < \infty$): for every $f \in L^p(t_0, t_1; X)$ and every compact
subinterval $[a, b] \subset (t_0, t_1)$ with $a < b$,
$$\frac{1}{b - a} \int_a^b \left\|J_{t_0, t}^{1/p} f(t) -
  \mathrm{avg}_{[a, b]}(J_{t_0, \cdot}^{1/p} f)\right\|_X\,\mathrm{d}t
  \le \frac{4}{\Gamma(1/p + 1)} \|f\|_{L^p(t_0, t_1; X)}.$$

## Main declarations

- `Papers.«arxiv-2408.10180».integrableOn_riemannLiouvilleIntegral_inv`: global Bochner
  integrability of $J_{t_0, t}^{1/p} f$ on $(t_0, t_1)$ for $p > 1$ and
  $f \in L^p(t_0, t_1; X)$.
- `Papers.«arxiv-2408.10180».setLAverage_Icc_riemannLiouvilleIntegral_inv_le`: extended-nonnegative
  subinterval mean-oscillation bound with constant $4 / \Gamma(1/p + 1)$ on $[a, b] \subset
  (t_0, t_1)$.
- `Papers.«arxiv-2408.10180».setAverage_Icc_norm_riemannLiouvilleIntegral_inv_sub_le`: real-valued
  subinterval mean-oscillation bound with constant $4 / \Gamma(1/p + 1)$ on $[a, b] \subset
  (t_0, t_1)$.

## Source correspondence

* `main.tex` (Section 5, `\label{final011}`, lines 567–604):
  - `Papers.«arxiv-2408.10180».integrableOn_riemannLiouvilleIntegral_inv`,
    `Papers.«arxiv-2408.10180».setLAverage_Icc_riemannLiouvilleIntegral_inv_le`,
    `Papers.«arxiv-2408.10180».setAverage_Icc_norm_riemannLiouvilleIntegral_inv_sub_le`.

## Formalization notes

* **Proof of `\label{final011}` (lines 578 and 590–591)**: bounding the mean oscillation on
  $[a, b]$ via $\frac{2}{b - a} \int_a^b \|J_{t_0, t}^{1/p} f(t)\|_X\,\mathrm{d}t$ (comparing with
  $0$) and replacing $\int_{t_0}^a \|f(s)\|_X\,\mathrm{d}s$ by $\|f\|_{L^1(a, b; X)}$ is invalid
  as $b - a \to 0^+$. Subtracting the far-part constant
  $c = \int_{(t_0, a)} \frac{(b - s)^{1/p - 1}}{\Gamma(1/p)} f(s)\,\mathrm{d}s$ repairs the proof
  and recovers the exact constant $4 / \Gamma(1/p + 1)$ of `\label{final011}`.
-/

public section

namespace Papers.arxiv_2408_10180

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Exact Subinterval Mean-Oscillation Estimate -/

section SubintervalBMO

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every $f \in L^p(t_0, t_1; X)$ ($p > 1$) has Bochner-integrable critical fractional integral
$J_{t_0, t}^{1/p} f$ on $(t_0, t_1)$. -/
theorem integrableOn_riemannLiouvilleIntegral_inv {p t₀ t₁ : ℝ} {f : ℝ → X}
    (hp : 1 < p) (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    IntegrableOn (riemannLiouvilleIntegral (1 / p) t₀ f) (Ioo t₀ t₁) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have : Fact (volume (Ioo t₀ t₁) < ∞) := ⟨measure_Ioo_lt_top⟩
  have hf1 : MemLp f 1 (volume.restrict (Ioo t₀ t₁)) :=
    hf.mono_exponent (ENNReal.one_le_ofReal.mpr hp.le)
  exact memLp_one_iff_integrable.mp
    (memLp_riemannLiouvilleIntegral (one_div_pos.mpr hp0) le_rfl hf1)

private lemma integrableOn_farKernel_smul {p t₀ t₁ a x : ℝ} {f : ℝ → X}
    (hp : 1 < p) (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)))
    (hax : a < x) (hx : x ≤ t₁) :
    IntegrableOn (fun s ↦ ((x - s) ^ (1 / p - 1) / Real.Gamma (1 / p)) • f s) (Ioo t₀ a) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hG : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos (one_div_pos.mpr hp0)
  have hx_top : MemLp (fun s ↦ (x - s) ^ (1 / p - 1) / Real.Gamma (1 / p)) ⊤
      (volume.restrict (Ioo t₀ a)) := by
    refine memLp_top_of_bound ?_ ((x - a) ^ (1 / p - 1) / Real.Gamma (1 / p)) ?_
    · exact (((measurable_const.sub measurable_id).pow_const _).div_const _).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hxs : x - a ≤ x - s := by linarith [hs.2]
      have hxa : 0 < x - a := sub_pos.mpr hax
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x - s) _) hG.le)]
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hxa hxs (by linarith [(div_lt_one hp0).mpr hp])) hG.le
  have : Fact (volume (Ioo t₀ a) < ∞) := ⟨measure_Ioo_lt_top⟩
  have hf_sub : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioo t₀ a)) :=
    hf.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right (hax.le.trans hx)) le_rfl)
  have hf1 : IntegrableOn f (Ioo t₀ a) :=
    memLp_one_iff_integrable.mp (hf_sub.mono_exponent (ENNReal.one_le_ofReal.mpr hp.le))
  exact hf1.essSup_smul hx_top.aestronglyMeasurable (by
    rw [← eLpNormEssSup_eq_essSup_eNorm, ← eLpNorm_exponent_top hx_top.aestronglyMeasurable]
    exact hx_top.eLpNorm_ne_top)

private lemma riemannLiouvilleIntegral_inv_split_Ioo {p t₀ t₁ a b t : ℝ} {f : ℝ → X}
    (hp : 1 < p) (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)))
    (ha : t₀ < a) (hb : b < t₁) (ht : t ∈ Ioo a b)
    (ht_rl : RiemannLiouvilleIntegrable (1 / p) t₀ f t) :
    riemannLiouvilleIntegral (1 / p) t₀ f t -
        ∫ s in Ioo t₀ a, ((b - s) ^ (1 / p - 1) / Real.Gamma (1 / p)) • f s =
      (∫ s in Ioo t₀ a, (((t - s) ^ (1 / p - 1) - (b - s) ^ (1 / p - 1)) /
          Real.Gamma (1 / p)) • f s) +
        riemannLiouvilleIntegral (1 / p) a f t := by
  have int_b := integrableOn_farKernel_smul hp hf (ht.1.trans ht.2) hb.le
  have int_t := integrableOn_farKernel_smul hp hf ht.1 (ht.2.le.trans hb.le)
  have hsub_at : IntegrableOn (fun s ↦ ((t - s) ^ (1 / p - 1) / Real.Gamma (1 / p)) • f s)
      (Ioo a t) :=
    (riemannLiouvilleIntegrable_iff.mp ht_rl).mono_set (Ioo_subset_Ioo_left ha.le)
  have hsub_Ico : IntegrableOn (fun s ↦ ((t - s) ^ (1 / p - 1) / Real.Gamma (1 / p)) • f s)
      (Ico a t) := by
    rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
  have hsplit_union : Ioo t₀ t = Ioo t₀ a ∪ Ico a t := by
    ext s; simp only [mem_Ioo, mem_union, mem_Ico]; constructor <;> intro hs
    · rcases lt_or_ge s a with hsa | hsa
      · exact Or.inl ⟨hs.1, hsa⟩
      · exact Or.inr ⟨hsa, hs.2⟩
    · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2.trans ht.1⟩
      · exact ⟨ha.trans_le h1, h2⟩
  have hdisj : Disjoint (Ioo t₀ a) (Ico a t) :=
    Set.disjoint_left.mpr fun s hs1 hs2 ↦ hs1.2.not_ge hs2.1
  have hrl_split : riemannLiouvilleIntegral (1 / p) t₀ f t =
      (∫ s in Ioo t₀ a, ((t - s) ^ (1 / p - 1) / Real.Gamma (1 / p)) • f s) +
        riemannLiouvilleIntegral (1 / p) a f t := by
    rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, hsplit_union,
      setIntegral_union hdisj measurableSet_Ico int_t hsub_Ico,
      Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
  have hsub_eq : (∫ s in Ioo t₀ a, ((t - s) ^ (1 / p - 1) / Real.Gamma (1 / p)) • f s) -
        (∫ s in Ioo t₀ a, ((b - s) ^ (1 / p - 1) / Real.Gamma (1 / p)) • f s) =
      ∫ s in Ioo t₀ a, (((t - s) ^ (1 / p - 1) - (b - s) ^ (1 / p - 1)) /
          Real.Gamma (1 / p)) • f s := by
    rw [← integral_sub int_t int_b]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [sub_div, sub_smul]
  rw [hrl_split, add_sub_right_comm, hsub_eq]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
private lemma bmo_phi_bound_and_integral {α R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 ≤ R) :
    let Φ : ℝ → ℝ := fun w ↦ ((w + 1) ^ α - w ^ α) / α - (w + 1) ^ (α - 1)
    (∀ w, 0 ≤ w → 0 ≤ Φ w ∧ Φ w ≤ 1 / α) ∧
      ∫ w in Ioo 0 R, Φ w ≤ 1 / (α + 1) := by
  intro Φ
  have hpt : ∀ w, 0 ≤ w → 0 ≤ Φ w ∧ Φ w ≤ 1 / α := by
    intro w hw
    have hw1 : 0 < w + 1 := by linarith
    have hlow : (w + 1) ^ (α - 1) ≤ ((w + 1) ^ α - w ^ α) / α := by
      have hderiv : ∀ x ∈ Ioo w (w + 1),
          HasDerivAt (fun x : ℝ ↦ x ^ α) (α * x ^ (α - 1)) x := fun x hx ↦
        (Real.hasDerivAt_rpow_const (Or.inl (hw.trans_lt hx.1).ne')).congr_deriv (by ring)
      have hcont : ContinuousOn (fun x : ℝ ↦ x ^ α) (Icc w (w + 1)) :=
        ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ α)
        (fun x ↦ α * x ^ (α - 1)) (by linarith) hcont hderiv
      rw [add_sub_cancel_left, div_one] at hmv
      have hc1 : (w + 1) ^ (α - 1) ≤ c ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos (hw.trans_lt hc.1) hc.2.le (by linarith)
      have hdiv : ((w + 1) ^ α - w ^ α) / α = c ^ (α - 1) := by
        rw [← hmv, mul_div_cancel_left₀ _ hα0.ne']
      exact hc1.trans_eq hdiv.symm
    have hhigh : ((w + 1) ^ α - w ^ α) / α ≤ 1 / α := by
      refine div_le_div_of_nonneg_right ?_ hα0.le
      have hsub1 : (w + 1) ^ α - w ^ α ≤ 1 ^ α := by
        have hg_deriv : ∀ x ∈ Ioi (0 : ℝ),
            HasDerivAt (fun x : ℝ ↦ (x + 1) ^ α - x ^ α)
              (α * ((x + 1) ^ (α - 1) - x ^ (α - 1))) x := fun x (hx : 0 < x) ↦ by
          have h1 : HasDerivAt (fun x : ℝ ↦ (x + 1) ^ α) (α * (x + 1) ^ (α - 1)) x := by
            have := ((hasDerivAt_id x).add_const 1).rpow_const (p := α)
              (Or.inl (add_pos hx zero_lt_one).ne')
            simpa [mul_comm] using this
          have h2 : HasDerivAt (fun x : ℝ ↦ x ^ α) (α * x ^ (α - 1)) x := by
            have := Real.hasDerivAt_rpow_const (x := x) (p := α) (Or.inl hx.ne')
            simpa [mul_comm] using this
          exact (h1.sub h2).congr_deriv (by ring)
        have hanti : AntitoneOn (fun x : ℝ ↦ (x + 1) ^ α - x ^ α) (Ici 0) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ fun x hx ↦ ?_
          · exact (ContinuousOn.rpow_const (ContinuousOn.add continuousOn_id continuousOn_const)
              fun x hx ↦ Or.inl (by
                have hx0 : 0 ≤ x := mem_Ici.mp hx
                exact ne_of_gt (add_pos_of_nonneg_of_pos hx0 zero_lt_one))).sub
              (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le)
          · intro x hx
            rw [interior_Ici] at hx
            exact (hg_deriv x hx).differentiableAt.differentiableWithinAt
          · rw [interior_Ici] at hx
            rw [(hg_deriv x hx).deriv]
            have hle : (x + 1) ^ (α - 1) ≤ x ^ (α - 1) :=
              Real.rpow_le_rpow_of_nonpos hx (by linarith) (by linarith)
            exact mul_nonpos_of_nonneg_of_nonpos hα0.le (sub_nonpos.mpr hle)
        have h0 := hanti (le_rfl : (0 : ℝ) ∈ Ici 0) hw hw
        simpa [Real.zero_rpow hα0.ne'] using h0
      simpa using hsub1
    refine ⟨sub_nonneg.mpr hlow, ?_⟩
    dsimp only [Φ]
    have hpos_rpow : 0 ≤ (w + 1) ^ (α - 1) := Real.rpow_nonneg hw1.le _
    linarith
  refine ⟨hpt, ?_⟩
  have hcont_Φ : ContinuousOn Φ (Icc 0 R) := by
    refine ((ContinuousOn.sub
      (ContinuousOn.rpow_const (ContinuousOn.add continuousOn_id continuousOn_const)
        fun w hw ↦ Or.inl (by
          have hw0 : 0 ≤ w := (mem_Icc.mp hw).1
          exact ne_of_gt (add_pos_of_nonneg_of_pos hw0 zero_lt_one)))
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le)).div_const _).sub
      (ContinuousOn.rpow_const (ContinuousOn.add continuousOn_id continuousOn_const)
        fun w hw ↦ Or.inl (by
          have hw0 : 0 ≤ w := (mem_Icc.mp hw).1
          exact ne_of_gt (add_pos_of_nonneg_of_pos hw0 zero_lt_one)))
  let G : ℝ → ℝ := fun w ↦ ((w + 1) ^ (α + 1) - w ^ (α + 1)) / (α * (α + 1)) - (w + 1) ^ α / α
  have hderiv_G : ∀ w ∈ Ioo 0 R, HasDerivAt G (Φ w) w := fun w hw ↦ by
    have hw0 : 0 < w := hw.1
    have hw1 : 0 < w + 1 := by linarith
    have h1 : HasDerivAt (fun w : ℝ ↦ (w + 1) ^ (α + 1)) ((α + 1) * (w + 1) ^ α) w := by
      have := ((hasDerivAt_id w).add_const 1).rpow_const (p := α + 1) (Or.inl hw1.ne')
      simpa [add_sub_cancel_right, mul_comm] using this
    have h2 : HasDerivAt (fun w : ℝ ↦ w ^ (α + 1)) ((α + 1) * w ^ α) w := by
      have := Real.hasDerivAt_rpow_const (x := w) (p := α + 1) (Or.inl hw0.ne')
      simpa [add_sub_cancel_right, mul_comm] using this
    have h3 : HasDerivAt (fun w : ℝ ↦ (w + 1) ^ α) (α * (w + 1) ^ (α - 1)) w := by
      have := ((hasDerivAt_id w).add_const 1).rpow_const (p := α) (Or.inl hw1.ne')
      simpa [mul_comm] using this
    refine (((h1.sub h2).div_const (α * (α + 1))).sub (h3.div_const α)).congr_deriv ?_
    dsimp [Φ]
    have hα1_pos : 0 < α + 1 := by linarith
    field_simp [hα0.ne', hα1_pos.ne']
  have hcont_G : ContinuousOn G (Icc 0 R) := by
    refine ((ContinuousOn.sub
      (ContinuousOn.rpow_const (ContinuousOn.add continuousOn_id continuousOn_const)
        fun w hw ↦ Or.inl (by
          have hw0 : 0 ≤ w := (mem_Icc.mp hw).1
          exact ne_of_gt (add_pos_of_nonneg_of_pos hw0 zero_lt_one)))
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by linarith))).div_const _).sub
      ((ContinuousOn.rpow_const (ContinuousOn.add continuousOn_id continuousOn_const)
        fun w hw ↦ Or.inl (by
          have hw0 : 0 ≤ w := (mem_Icc.mp hw).1
          exact ne_of_gt (add_pos_of_nonneg_of_pos hw0 zero_lt_one))).div_const _)
  have hint_eq : ∫ w in Ioo 0 R, Φ w = G R - G 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hcont_G hderiv_G
      (hcont_Φ.intervalIntegrable_of_Icc hR)
  rw [hint_eq]
  have hG0 : G 0 = 1 / (α * (α + 1)) - 1 / α := by
    dsimp [G]; simp [Real.zero_rpow (by linarith : α + 1 ≠ 0)]
  have hGR_le : G R ≤ 0 := by
    dsimp [G]
    have hmv : (R + 1) ^ (α + 1) - R ^ (α + 1) ≤ (α + 1) * (R + 1) ^ α := by
      have hd : ∀ x ∈ Ioo R (R + 1),
          HasDerivAt (fun x : ℝ ↦ x ^ (α + 1)) ((α + 1) * x ^ α) x := fun x hx ↦
        (Real.hasDerivAt_rpow_const (Or.inl (hR.trans_lt hx.1).ne')).congr_deriv
          (by rw [add_sub_cancel_right, mul_comm])
      have hc : ContinuousOn (fun x : ℝ ↦ x ^ (α + 1)) (Icc R (R + 1)) :=
        ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by linarith)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (α + 1))
        (fun x ↦ (α + 1) * x ^ α) (by linarith) hc hd
      rw [add_sub_cancel_left, div_one] at hc_eq
      rw [← hc_eq]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hR.trans hc_mem.1.le) hc_mem.2.le hα0.le) (by linarith)
    have hdiv_le : ((R + 1) ^ (α + 1) - R ^ (α + 1)) / (α * (α + 1)) ≤ (R + 1) ^ α / α := by
      have hα1_pos : 0 < α + 1 := by linarith
      calc ((R + 1) ^ (α + 1) - R ^ (α + 1)) / (α * (α + 1))
          ≤ ((α + 1) * (R + 1) ^ α) / (α * (α + 1)) :=
            div_le_div_of_nonneg_right hmv (by positivity)
        _ = (R + 1) ^ α / α := by field_simp [hα0.ne', hα1_pos.ne']
    linarith
  have hneg_G0 : -G 0 = 1 / (α + 1) := by
    rw [hG0]
    have hα1_pos : 0 < α + 1 := by linarith
    field_simp [hα0.ne', hα1_pos.ne']
    ring
  linarith

/-- Exact subinterval mean-oscillation bound in `ℝ≥0∞`: for $p > 1$, $f \in L^p(t_0, t_1; X)$,
and every compact subinterval $[a, b] \subset (t_0, t_1)$ with $a < b$,
$$\fint_{[a, b]} \left\|J_{t_0, t}^{1/p} f(t) -
  \fint_{[a, b]} J_{t_0, u}^{1/p} f(u)\,\mathrm{d}u\right\|_\mathrm{e}\,\mathrm{d}t \le
  \frac{4}{\Gamma(1/p + 1)} \|f\|_{L^p(t_0, t_1; X)}.$$ -/
theorem setLAverage_Icc_riemannLiouvilleIntegral_inv_le {p t₀ t₁ a b : ℝ}
    (hp : 1 < p) (ha : t₀ < a) (hab : a < b) (hb : b < t₁)
    (f : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    ⨍⁻ t in Icc a b, ‖riemannLiouvilleIntegral (1 / p) t₀ (⇑f) t -
        ⨍ u in Icc a b, riemannLiouvilleIntegral (1 / p) t₀ (⇑f) u‖ₑ ≤
      ENNReal.ofReal ((4 / Real.Gamma (1 / p + 1)) * ‖f‖) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hα0 : 0 < 1 / p := one_div_pos.mpr hp0
  have hα1 : 1 / p < 1 := (div_lt_one hp0).mpr hp
  have hG : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos hα0
  have hG1 : 0 < Real.Gamma (1 / p + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hd : 0 < b - a := sub_pos.mpr hab
  have hsub_ab : Ioo a b ⊆ Ioo t₀ t₁ := Ioo_subset_Ioo ha.le hb.le
  have hsub_ta : Ioo t₀ a ⊆ Ioo t₀ t₁ := Ioo_subset_Ioo_right (hab.le.trans hb.le)
  have hJ_int : IntegrableOn (riemannLiouvilleIntegral (1 / p) t₀ (⇑f)) (Ioo t₀ t₁) :=
    integrableOn_riemannLiouvilleIntegral_inv hp (Lp.memLp f)
  have hJ_int_Icc : IntegrableOn (riemannLiouvilleIntegral (1 / p) t₀ (⇑f)) (Icc a b) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact hJ_int.mono_set hsub_ab
  let c : X := ∫ s in Ioo t₀ a, ((b - s) ^ (1 / p - 1) / Real.Gamma (1 / p)) • (⇑f) s
  have hosc_2 : ⨍⁻ x in Icc a b, ‖riemannLiouvilleIntegral (1 / p) t₀ (⇑f) x -
        ⨍ y in Icc a b, riemannLiouvilleIntegral (1 / p) t₀ (⇑f) y‖ₑ ≤
      2 * ⨍⁻ x in Icc a b, ‖riemannLiouvilleIntegral (1 / p) t₀ (⇑f) x - c‖ₑ := by
    by_cases hX : CompleteSpace X
    · exact TauCeti.setLAverage_enorm_sub_setAverage_le hJ_int_Icc c
    · have hzero : ∀ t, riemannLiouvilleIntegral (1 / p) t₀ (⇑f) t = 0 := fun t ↦ by
        rw [riemannLiouvilleIntegral_def, integral_of_not_completeSpace hX]
      have havg0 : (⨍ y in Icc a b, riemannLiouvilleIntegral (1 / p) t₀ (⇑f) y) = 0 := by
        rw [setAverage_eq, integral_of_not_completeSpace hX, smul_zero]
      have hlhs : (⨍⁻ x in Icc a b, ‖riemannLiouvilleIntegral (1 / p) t₀ (⇑f) x -
          ⨍ y in Icc a b, riemannLiouvilleIntegral (1 / p) t₀ (⇑f) y‖ₑ) = 0 := by
        rw [havg0]
        simp_rw [hzero, sub_zero, eNorm_zero]
        rw [setLAverage_eq, lintegral_zero, ENNReal.zero_div]
      rw [hlhs]
      exact bot_le
  have hμ_Icc : volume (Icc a b) = ENNReal.ofReal (b - a) := by simp [Real.volume_Icc]
  let g₁ : ℝ → X := fun t ↦
    ∫ s in Ioo t₀ a, (((t - s) ^ (1 / p - 1) - (b - s) ^ (1 / p - 1)) /
      Real.Gamma (1 / p)) • (⇑f) s
  let g₂ : ℝ → X := riemannLiouvilleIntegral (1 / p) a (⇑f)
  have hf_sub_ab : MemLp (⇑f) (ENNReal.ofReal p) (volume.restrict (Ioo a b)) :=
    (Lp.memLp f).mono_measure (Measure.restrict_mono hsub_ab le_rfl)
  have hg₂_mem1 : MemLp g₂ 1 (volume.restrict (Ioo a b)) := by
    have : Fact (volume (Ioo a b) < ∞) := ⟨measure_Ioo_lt_top⟩
    exact memLp_riemannLiouvilleIntegral hα0 le_rfl
      (hf_sub_ab.mono_exponent (ENNReal.one_le_ofReal.mpr hp.le))
  have hg₂_int : IntegrableOn g₂ (Ioo a b) := memLp_one_iff_integrable.mp hg₂_mem1
  have hg₂_bound : ∫ t in Ioo a b, ‖g₂ t‖ ≤ ((b - a) / Real.Gamma (1 / p + 1)) * ‖f‖ := by
    have : Fact (volume (Ioo a b) < ∞) := ⟨measure_Ioo_lt_top⟩
    have hf1_ab : MemLp (⇑f) 1 (volume.restrict (Ioo a b)) :=
      hf_sub_ab.mono_exponent (ENNReal.one_le_ofReal.mpr hp.le)
    have hrl := eLpNorm_riemannLiouvilleIntegral_le hα0 le_rfl hab.le hf1_ab
    have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
      (μ := volume.restrict (Ioo a b)) (f := ⇑f) (p := 1) (q := ENNReal.ofReal p)
      (ENNReal.one_le_ofReal.mpr hp.le) zero_lt_one
    have hμ_ab : (volume.restrict (Ioo a b)) univ = ENNReal.ofReal (b - a) := by
      simp [Real.volume_Ioo]
    rw [hμ_ab, ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hp0.le,
      ENNReal.ofReal_rpow_of_pos hd] at hcomp
    have hg₂_norm : eLpNorm g₂ 1 (volume.restrict (Ioo a b)) =
        ENNReal.ofReal (∫ t in Ioo a b, ‖g₂ t‖) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hg₂_int.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hg₂_int]
    have hchain : ENNReal.ofReal (∫ t in Ioo a b, ‖g₂ t‖) ≤
        ENNReal.ofReal ((b - a) / Real.Gamma (1 / p + 1)) *
          eLpNorm (⇑f) (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) := by
      have h_le1 : eLpNorm (⇑f) 1 (volume.restrict (Ioo a b)) ≤
          eLpNorm (⇑f) (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) *
            ENNReal.ofReal ((b - a) ^ (1 - 1 / p)) := by
        refine hcomp.trans (mul_le_mul' ?_ le_rfl)
        exact eLpNorm_mono_measure (⇑f) (Measure.restrict_mono hsub_ab le_rfl)
      calc ENNReal.ofReal (∫ t in Ioo a b, ‖g₂ t‖)
          = eLpNorm g₂ 1 (volume.restrict (Ioo a b)) := hg₂_norm.symm
        _ ≤ ENNReal.ofReal ((b - a) ^ (1 / p) / Real.Gamma (1 / p + 1)) *
              eLpNorm (⇑f) 1 (volume.restrict (Ioo a b)) := hrl
        _ ≤ ENNReal.ofReal ((b - a) ^ (1 / p) / Real.Gamma (1 / p + 1)) *
              (eLpNorm (⇑f) (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) *
                ENNReal.ofReal ((b - a) ^ (1 - 1 / p))) := mul_le_mul' le_rfl h_le1
        _ = ENNReal.ofReal ((b - a) / Real.Gamma (1 / p + 1)) *
              eLpNorm (⇑f) (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) := by
            rw [mul_comm (eLpNorm (⇑f) _ _), ← mul_assoc,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            rw [div_mul_eq_mul_div, ← Real.rpow_add hd, add_sub_cancel, Real.rpow_one]
    have hfin : ENNReal.ofReal ((b - a) / Real.Gamma (1 / p + 1)) *
        eLpNorm (⇑f) (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)
    have htr := ENNReal.toReal_mono hfin hchain
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Lp.norm_def] at htr
    exact htr
  have hg₁_bound : ∫⁻ t in Ioo a b, ‖g₁ t‖ₑ ≤
      ENNReal.ofReal (((b - a) / Real.Gamma (1 / p + 1)) * ‖f‖) := by
    let K : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ t in Ioo a b,
      ENNReal.ofReal (((t - s) ^ (1 / p - 1) - (b - s) ^ (1 / p - 1)) / Real.Gamma (1 / p))
    have hg₁_pt : ∀ t ∈ Ioo a b, ‖g₁ t‖ₑ ≤
        ∫⁻ s in Ioo t₀ a,
          ENNReal.ofReal (((t - s) ^ (1 / p - 1) - (b - s) ^ (1 / p - 1)) / Real.Gamma (1 / p)) *
            ‖f s‖ₑ := fun t ht ↦ by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (setLIntegral_mono' measurableSet_Ioo
        fun s hs ↦ ?_)
      have hts_pos : 0 < t - s := sub_pos.mpr (hs.2.trans ht.1)
      have hbs_le : t - s ≤ b - s := by linarith [ht.2]
      have hdiff_nn : 0 ≤ ((t - s) ^ (1 / p - 1) - (b - s) ^ (1 / p - 1)) / Real.Gamma (1 / p) := by
        have hpow : (b - s) ^ (1 / p - 1) ≤ (t - s) ^ (1 / p - 1) :=
          Real.rpow_le_rpow_of_nonpos hts_pos hbs_le (by linarith)
        exact div_nonneg (sub_nonneg.mpr hpow) hG.le
      rw [eNorm_smul, ← ofReal_norm, Real.norm_of_nonneg hdiff_nn]
    let H : ℝ → ℝ → ℝ≥0∞ := fun t s ↦
      ENNReal.ofReal (((t - s) ^ (1 / p - 1) - (b - s) ^ (1 / p - 1)) / Real.Gamma (1 / p)) * ‖f s‖ₑ
    have hH_meas : AEMeasurable (Function.uncurry H)
        ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo t₀ a))) := by
      have hm1 : Measurable fun z : ℝ × ℝ ↦ ENNReal.ofReal
          (((z.1 - z.2) ^ (1 / p - 1) - (b - z.2) ^ (1 / p - 1)) / Real.Gamma (1 / p)) :=
        ENNReal.measurable_ofReal.comp
          ((((measurable_fst.sub measurable_snd).pow_const _).sub
            ((measurable_const.sub measurable_snd).pow_const _)).div_const _)
      have hfa : AEStronglyMeasurable (⇑f) (volume.restrict (Ioo t₀ a)) :=
        (Lp.aestronglyMeasurable f).mono_measure (Measure.restrict_mono hsub_ta le_rfl)
      exact hm1.aemeasurable.mul hfa.eNorm.comp_snd
    have hton := lintegral_lintegral_swap hH_meas
    have hK_eval : ∀ s ∈ Ioo t₀ a,
        K s = ENNReal.ofReal ((b - a) ^ (1 / p) / Real.Gamma (1 / p) *
          ((((a - s) / (b - a) + 1) ^ (1 / p) - ((a - s) / (b - a)) ^ (1 / p)) / (1 / p) -
            ((a - s) / (b - a) + 1) ^ (1 / p - 1))) := by
      intro s hs
      have has : 0 < a - s := sub_pos.mpr hs.2
      have hbs : 0 < b - s := by linarith
      have hcont : ContinuousOn (fun t : ℝ ↦
          ((t - s) ^ (1 / p - 1) - (b - s) ^ (1 / p - 1)) / Real.Gamma (1 / p)) (Icc a b) :=
        ((ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const)
          fun t ht ↦ Or.inl (by change t - s ≠ 0; linarith [(mem_Icc.mp ht).1])).sub
          continuousOn_const).div_const _
      have h_int : ∫ t in Ioo a b,
            ((t - s) ^ (1 / p - 1) - (b - s) ^ (1 / p - 1)) / Real.Gamma (1 / p) =
          (b - a) ^ (1 / p) / Real.Gamma (1 / p) *
            ((((a - s) / (b - a) + 1) ^ (1 / p) - ((a - s) / (b - a)) ^ (1 / p)) / (1 / p) -
              ((a - s) / (b - a) + 1) ^ (1 / p - 1)) := by
        let F : ℝ → ℝ := fun t ↦
          ((t - s) ^ (1 / p) / (1 / p) - t * (b - s) ^ (1 / p - 1)) / Real.Gamma (1 / p)
        have hderiv : ∀ t ∈ Ioo a b, HasDerivAt F
            (((t - s) ^ (1 / p - 1) - (b - s) ^ (1 / p - 1)) / Real.Gamma (1 / p)) t :=
          fun t ht ↦ by
            have hts : 0 < t - s := by linarith [ht.1]
            have hd1 : HasDerivAt (fun t : ℝ ↦ (t - s) ^ (1 / p))
                (1 / p * (t - s) ^ (1 / p - 1)) t := by
              have := ((hasDerivAt_id t).sub_const s).rpow_const (p := 1 / p) (Or.inl hts.ne')
              simpa [mul_comm] using this
            have hd2 : HasDerivAt (fun t : ℝ ↦ t * (b - s) ^ (1 / p - 1))
                ((b - s) ^ (1 / p - 1)) t := by
              simpa using (hasDerivAt_id t).mul_const ((b - s) ^ (1 / p - 1))
            refine (((hd1.div_const (1 / p)).sub hd2).div_const
              (Real.Gamma (1 / p))).congr_deriv ?_
            rw [mul_div_cancel_left₀ _ hα0.ne']
        have hcont_F : ContinuousOn F (Icc a b) :=
          (((ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const)
            fun t ht ↦ Or.inl (by change t - s ≠ 0; linarith [(mem_Icc.mp ht).1])).div_const _).sub
            (continuousOn_id.mul continuousOn_const)).div_const _
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
          intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont_F hderiv
            (hcont.intervalIntegrable_of_Icc hab.le)]
        dsimp only [F]
        have hw0 : (a - s) / (b - a) + 1 = (b - s) / (b - a) := by
          field_simp [hd.ne']; ring
        rw [hw0, Real.div_rpow hbs.le hd.le, Real.div_rpow has.le hd.le,
          Real.div_rpow hbs.le hd.le]
        have hpow_1 : (b - a) ^ (1 / p) * (b - a) ^ (-(1 / p - 1)) = b - a := by
          rw [← Real.rpow_add hd, show 1 / p + -(1 / p - 1) = 1 by ring, Real.rpow_one]
        have hdiv_pow : (b - s) ^ (1 / p - 1) / (b - a) ^ (1 / p - 1) =
            (b - a) ^ (-(1 / p - 1)) * (b - s) ^ (1 / p - 1) := by
          rw [Real.rpow_neg hd.le, inv_mul_eq_div]
        have hsub_t : ((b - s) ^ (1 / p) / (1 / p) - b * (b - s) ^ (1 / p - 1)) /
              Real.Gamma (1 / p) -
            ((a - s) ^ (1 / p) / (1 / p) - a * (b - s) ^ (1 / p - 1)) / Real.Gamma (1 / p) =
            (((b - s) ^ (1 / p) - (a - s) ^ (1 / p)) / (1 / p) -
              (b - a) * (b - s) ^ (1 / p - 1)) / Real.Gamma (1 / p) := by ring
        rw [hsub_t]
        have hterm1 : (b - a) ^ (1 / p) *
            (((b - s) ^ (1 / p) / (b - a) ^ (1 / p) - (a - s) ^ (1 / p) / (b - a) ^ (1 / p)) /
              (1 / p)) = ((b - s) ^ (1 / p) - (a - s) ^ (1 / p)) / (1 / p) := by
          have hne : (b - a) ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hd _).ne'
          field_simp [hne, hα0.ne']
        have hterm2 : (b - a) ^ (1 / p) * ((b - s) ^ (1 / p - 1) / (b - a) ^ (1 / p - 1)) =
            (b - a) * (b - s) ^ (1 / p - 1) := by
          rw [hdiv_pow, ← mul_assoc, hpow_1]
        rw [div_mul_eq_mul_div, mul_sub, hterm1, hterm2]
      have hnn : 0 ≤ᵐ[volume.restrict (Ioo a b)] fun t ↦
          ((t - s) ^ (1 / p - 1) - (b - s) ^ (1 / p - 1)) / Real.Gamma (1 / p) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hts_pos : 0 < t - s := sub_pos.mpr (hs.2.trans ht.1)
        exact div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hts_pos
          (by linarith [ht.2]) (by linarith))) hG.le
      rw [← h_int]
      dsimp only [K]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self) hnn]
    let Φ : ℝ → ℝ := fun w ↦ ((w + 1) ^ (1 / p) - w ^ (1 / p)) / (1 / p) - (w + 1) ^ (1 / p - 1)
    let R := (a - t₀) / (b - a)
    have hR : 0 ≤ R := by dsimp [R]; positivity
    obtain ⟨hΦ_pt, hΦ_int⟩ := bmo_phi_bound_and_integral hα0 hα1 hR
    have hp'_pos : 0 < p / (p - 1) := div_pos hp0 hp1
    have hconj : Real.HolderConjugate (p / (p - 1)) p := by
      rw [Real.holderConjugate_iff]
      exact ⟨by rw [one_lt_div hp1]; linarith,
        by field_simp [hp0.ne', hp1.ne']; ring⟩
    have hK_meas : Measurable K := by
      have hm_u : Measurable (Function.uncurry fun t s ↦ ENNReal.ofReal
          (((t - s) ^ (1 / p - 1) - (b - s) ^ (1 / p - 1)) / Real.Gamma (1 / p))) :=
        ENNReal.measurable_ofReal.comp
          ((((measurable_fst.sub measurable_snd).pow_const _).sub
            ((measurable_const.sub measurable_snd).pow_const _)).div_const _)
      exact hm_u.lintegral_prod_left'
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo t₀ a)) hconj
      hK_meas.aemeasurable ((Lp.aestronglyMeasurable f).mono_measure
        (Measure.restrict_mono hsub_ta le_rfl)).eNorm
    have hK_lp : (∫⁻ s in Ioo t₀ a, K s ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) ≤
        ENNReal.ofReal ((b - a) / Real.Gamma (1 / p + 1)) := by
      have hK_pow_eq : ∫⁻ s in Ioo t₀ a, K s ^ (p / (p - 1)) ≤
          ENNReal.ofReal (((b - a) ^ (1 / p) / Real.Gamma (1 / p)) ^ (p / (p - 1)) *
            (b - a) * p ^ (1 / (p - 1))) := by
        let ψ : ℝ → ℝ := fun w ↦ a - (b - a) * w
        have himg : ψ '' Ioo 0 R = Ioo t₀ a := by
          ext s; simp only [ψ, mem_image, mem_Ioo]
          refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨(a - s) / (b - a), ?_, ?_⟩⟩
          · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
            have hw2' : (b - a) * w < a - t₀ := by
              rw [mul_comm]; exact (lt_div_iff₀ hd).mp hw2
            exact ⟨by linarith, by nlinarith⟩
          · exact ⟨div_pos (sub_pos.mpr h2) hd, div_lt_div_of_pos_right (by linarith) hd⟩
          · rw [mul_div_cancel₀ _ hd.ne']; ring
        have hinj : InjOn ψ (Ioo 0 R) := fun w₁ _ w₂ _ h ↦ by
          have h1 : (b - a) * w₁ = (b - a) * w₂ := by
            dsimp [ψ] at h; linarith
          exact mul_left_cancel₀ hd.ne' h1
        have hderiv : ∀ w ∈ Ioo 0 R, HasDerivWithinAt ψ (-(b - a)) (Ioo 0 R) w := fun w _ ↦
          ((hasDerivAt_const w a).sub ((hasDerivAt_id w).const_mul (b - a))).congr_deriv
            (by ring) |>.hasDerivWithinAt
        have hΦ_le : ∀ w ∈ Ioo 0 R,
            (Φ w) ^ (p / (p - 1)) ≤ p ^ (1 / (p - 1)) * Φ w := fun w hw ↦ by
          obtain ⟨h0, h1⟩ := hΦ_pt w hw.1.le
          have hexp_eq : p / (p - 1) = 1 + 1 / (p - 1) := by field_simp [hp1.ne']; ring
          rw [hexp_eq, Real.rpow_add' h0 (by positivity), Real.rpow_one]
          have h1' : Φ w ≤ p := by
            dsimp only [Φ]
            simpa only [one_div, inv_inv] using h1
          have hpow : (Φ w) ^ (1 / (p - 1)) ≤ p ^ (1 / (p - 1)) :=
            Real.rpow_le_rpow h0 h1' (by positivity)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hpow h0
        have hcongr_K : ∫⁻ s in Ioo t₀ a, K s ^ (p / (p - 1)) =
            ∫⁻ w in Ioo 0 R, ENNReal.ofReal ((b - a) *
              (((b - a) ^ (1 / p) / Real.Gamma (1 / p) * Φ w) ^ (p / (p - 1)))) := by
          rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
          refine setLIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
          have hψ_mem : ψ w ∈ Ioo t₀ a := himg ▸ mem_image_of_mem ψ hw
          rw [hK_eval (ψ w) hψ_mem, abs_neg, abs_of_pos hd]
          have harg_eq : (a - ψ w) / (b - a) = w := by
            dsimp [ψ]; rw [sub_sub_cancel, mul_div_cancel_left₀ _ hd.ne']
          simp only [harg_eq]
          have hnn_val : 0 ≤ (b - a) ^ (1 / p) / Real.Gamma (1 / p) * Φ w :=
            mul_nonneg (by positivity) (hΦ_pt w hw.1.le).1
          rw [ENNReal.ofReal_rpow_of_nonneg hnn_val hp'_pos.le,
            ← ENNReal.ofReal_mul hd.le]
        rw [hcongr_K]
        have hbound_w : ∫⁻ w in Ioo 0 R, ENNReal.ofReal ((b - a) *
              (((b - a) ^ (1 / p) / Real.Gamma (1 / p) * Φ w) ^ (p / (p - 1)))) ≤
            ENNReal.ofReal ((b - a) * ((b - a) ^ (1 / p) / Real.Gamma (1 / p)) ^ (p / (p - 1)) *
                p ^ (1 / (p - 1))) *
              ∫⁻ w in Ioo 0 R, ENNReal.ofReal (Φ w) := by
          rw [← lintegral_const_mul'' _ (by fun_prop)]
          refine setLIntegral_mono' measurableSet_Ioo fun w hw ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hΦ_nn : 0 ≤ Φ w := (hΦ_pt w hw.1.le).1
          rw [Real.mul_rpow (by positivity) hΦ_nn]
          calc (b - a) * (((b - a) ^ (1 / p) / Real.Gamma (1 / p)) ^ (p / (p - 1)) *
                Φ w ^ (p / (p - 1)))
              ≤ (b - a) * (((b - a) ^ (1 / p) / Real.Gamma (1 / p)) ^ (p / (p - 1)) *
                  (p ^ (1 / (p - 1)) * Φ w)) := by gcongr; exact hΦ_le w hw
            _ = (b - a) * ((b - a) ^ (1 / p) / Real.Gamma (1 / p)) ^ (p / (p - 1)) *
                  p ^ (1 / (p - 1)) * Φ w := by ring
        refine hbound_w.trans ?_
        have hΦ_lint : ∫⁻ w in Ioo 0 R, ENNReal.ofReal (Φ w) ≤
            ENNReal.ofReal (1 / (1 / p + 1)) := by
          have hcont_Φ : ContinuousOn Φ (Icc 0 R) := by
            refine ((ContinuousOn.sub
              (ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const)
                fun w hw ↦ Or.inl (by
                  have hw0 : 0 ≤ w := (mem_Icc.mp hw).1
                  exact (add_pos_of_nonneg_of_pos hw0 zero_lt_one).ne'))
              (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le)).div_const _).sub
              (ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const)
                fun w hw ↦ Or.inl (by
                  have hw0 : 0 ≤ w := (mem_Icc.mp hw).1
                  exact (add_pos_of_nonneg_of_pos hw0 zero_lt_one).ne'))
          rw [← ofReal_integral_eq_lintegral_ofReal
            (hcont_Φ.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
            (ae_restrict_of_forall_mem measurableSet_Ioo fun w hw ↦ (hΦ_pt w hw.1.le).1)]
          exact ENNReal.ofReal_le_ofReal hΦ_int
        have hΦ_le_1 : ENNReal.ofReal (1 / (1 / p + 1)) ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (div_le_one_of_le₀ (by linarith) (by positivity))
        refine (mul_le_mul' le_rfl (hΦ_lint.trans hΦ_le_1)).trans_eq ?_
        rw [mul_one]; ring_nf
      refine (ENNReal.rpow_le_rpow hK_pow_eq (by positivity)).trans ?_
      rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpinv : 1 / (p / (p - 1)) = (p - 1) / p := by field_simp [hp0.ne', hp1.ne']
      rw [hpinv, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) hd.le, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul hp0.le, show p / (p - 1) * ((p - 1) / p) = 1 by
          field_simp [hp0.ne', hp1.ne'], Real.rpow_one,
        show 1 / (p - 1) * ((p - 1) / p) = 1 / p by field_simp [hp0.ne', hp1.ne']]
      have hpow_d : (b - a) ^ (1 / p) * (b - a) ^ ((p - 1) / p) = b - a := by
        rw [← Real.rpow_add hd, show 1 / p + (p - 1) / p = 1 by field_simp [hp0.ne']; ring,
          Real.rpow_one]
      have hG_eq : (b - a) / Real.Gamma (1 / p + 1) = (b - a) / (Real.Gamma (1 / p) / p) := by
        rw [Real.Gamma_add_one hα0.ne', show 1 / p * Real.Gamma (1 / p) = Real.Gamma (1 / p) / p by
          ring]
      have hp_pow : p ^ (1 / p) ≤ p := by
        simpa using Real.rpow_le_rpow_of_exponent_le hp.le ((div_le_one hp0).mpr hp.le)
      calc (b - a) ^ (1 / p) / Real.Gamma (1 / p) * (b - a) ^ ((p - 1) / p) * p ^ (1 / p)
          = ((b - a) ^ (1 / p) * (b - a) ^ ((p - 1) / p)) * p ^ (1 / p) / Real.Gamma (1 / p) := by
            ring
        _ = (b - a) * p ^ (1 / p) / Real.Gamma (1 / p) := by rw [hpow_d]
        _ ≤ (b - a) * p / Real.Gamma (1 / p) := by gcongr
        _ = (b - a) / Real.Gamma (1 / p + 1) := by
            rw [hG_eq]; field_simp [hp0.ne', hG.ne']
    have hf_lp : (∫⁻ s in Ioo t₀ a, ‖f s‖ₑ ^ p) ^ (1 / p) ≤
        eLpNorm (⇑f) (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) := by
      have hm_sub : eLpNorm (⇑f) (ENNReal.ofReal p) (volume.restrict (Ioo t₀ a)) =
          (∫⁻ s in Ioo t₀ a, ‖f s‖ₑ ^ p) ^ (1 / p) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
          ENNReal.ofReal_ne_top ((Lp.aestronglyMeasurable f).mono_measure
            (Measure.restrict_mono hsub_ta le_rfl)), ENNReal.toReal_ofReal hp0.le]
      rw [← hm_sub]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono hsub_ta le_rfl)
    calc ∫⁻ t in Ioo a b, ‖g₁ t‖ₑ
        ≤ ∫⁻ t in Ioo a b, ∫⁻ s in Ioo t₀ a, H t s :=
          setLIntegral_mono' measurableSet_Ioo hg₁_pt
      _ = ∫⁻ s in Ioo t₀ a, ∫⁻ t in Ioo a b, H t s := hton
      _ = ∫⁻ s in Ioo t₀ a, K s * ‖f s‖ₑ := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          exact lintegral_mul_const _ (by fun_prop)
      _ ≤ (∫⁻ s in Ioo t₀ a, K s ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) *
            (∫⁻ s in Ioo t₀ a, ‖f s‖ₑ ^ p) ^ (1 / p) := hholder
      _ ≤ ENNReal.ofReal ((b - a) / Real.Gamma (1 / p + 1)) *
            eLpNorm (⇑f) (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) :=
          mul_le_mul' hK_lp hf_lp
      _ = ENNReal.ofReal (((b - a) / Real.Gamma (1 / p + 1)) * ‖f‖) := by
          rw [Lp.norm_def, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; exact (ENNReal.toReal_ofReal ENNReal.toReal_nonneg).symm
  have hg₂_enorm : ∫⁻ t in Ioo a b, ‖g₂ t‖ₑ ≤
      ENNReal.ofReal (((b - a) / Real.Gamma (1 / p + 1)) * ‖f‖) := by
    rw [← eLpNorm_one_eq_lintegral_eNorm hg₂_int.aestronglyMeasurable]
    have heq : eLpNorm g₂ 1 (volume.restrict (Ioo a b)) =
        ENNReal.ofReal (∫ t in Ioo a b, ‖g₂ t‖) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hg₂_int.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hg₂_int]
    rw [heq]
    exact ENNReal.ofReal_le_ofReal hg₂_bound
  have hdiff_enorm : ⨍⁻ t in Icc a b, ‖riemannLiouvilleIntegral (1 / p) t₀ (⇑f) t - c‖ₑ ≤
      ENNReal.ofReal ((2 / Real.Gamma (1 / p + 1)) * ‖f‖) := by
    have : Fact (volume (Ioo t₀ t₁) < ∞) := ⟨measure_Ioo_lt_top⟩
    have hae_sub : ∀ᵐ t ∂volume.restrict (Ioo a b),
        RiemannLiouvilleIntegrable (1 / p) t₀ (⇑f) t :=
      ae_mono (Measure.restrict_mono hsub_ab le_rfl)
        (ae_riemannLiouvilleIntegrable hα0
          (memLp_one_iff_integrable.mp
            ((Lp.memLp f).mono_exponent (ENNReal.one_le_ofReal.mpr hp.le))))
    have hpt_split : ∀ᵐ t ∂volume.restrict (Ioo a b),
        ‖riemannLiouvilleIntegral (1 / p) t₀ (⇑f) t - c‖ₑ ≤ ‖g₁ t‖ₑ + ‖g₂ t‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_sub] with t ht ht_rl
      rw [riemannLiouvilleIntegral_inv_split_Ioo hp (Lp.memLp f) ha hb ht ht_rl]
      exact eNorm_add_le _ _
    have hg₁_meas : AEStronglyMeasurable g₁ (volume.restrict (Ioo a b)) := by
      have hint_ab : IntegrableOn (fun t ↦ riemannLiouvilleIntegral (1 / p) t₀ (⇑f) t - c)
          (Ioo a b) := (hJ_int.mono_set hsub_ab).sub (integrableOn_const (by simp))
      have hae_eq : g₁ =ᵐ[volume.restrict (Ioo a b)]
          fun t ↦ (riemannLiouvilleIntegral (1 / p) t₀ (⇑f) t - c) - g₂ t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_sub] with t ht ht_rl
        rw [riemannLiouvilleIntegral_inv_split_Ioo hp (Lp.memLp f) ha hb ht ht_rl]
        exact (add_sub_cancel_right (g₁ t) (g₂ t)).symm
      exact (hint_ab.aestronglyMeasurable.sub hg₂_int.aestronglyMeasurable).congr hae_eq.symm
    have hsum_lint : ∫⁻ t in Ioo a b, ‖riemannLiouvilleIntegral (1 / p) t₀ (⇑f) t - c‖ₑ ≤
        ENNReal.ofReal ((2 * (b - a) / Real.Gamma (1 / p + 1)) * ‖f‖) := by
      have hnn_term : 0 ≤ ((b - a) / Real.Gamma (1 / p + 1)) * ‖f‖ :=
        mul_nonneg (div_nonneg hd.le hG1.le)
          (by simp only [Lp.norm_def]; exact ENNReal.toReal_nonneg)
      calc ∫⁻ t in Ioo a b, ‖riemannLiouvilleIntegral (1 / p) t₀ (⇑f) t - c‖ₑ
          ≤ ∫⁻ t in Ioo a b, (‖g₁ t‖ₑ + ‖g₂ t‖ₑ) := lintegral_mono_ae hpt_split
        _ = (∫⁻ t in Ioo a b, ‖g₁ t‖ₑ) + ∫⁻ t in Ioo a b, ‖g₂ t‖ₑ :=
            lintegral_add_left' hg₁_meas.eNorm _
        _ ≤ ENNReal.ofReal (((b - a) / Real.Gamma (1 / p + 1)) * ‖f‖) +
              ENNReal.ofReal (((b - a) / Real.Gamma (1 / p + 1)) * ‖f‖) :=
            add_le_add hg₁_bound hg₂_enorm
        _ = ENNReal.ofReal ((2 * (b - a) / Real.Gamma (1 / p + 1)) * ‖f‖) := by
            rw [← ENNReal.ofReal_add hnn_term hnn_term]
            congr 1; ring
    rw [setLAverage_eq, hμ_Icc]
    have hIcc_eq : ∫⁻ t in Icc a b, ‖riemannLiouvilleIntegral (1 / p) t₀ (⇑f) t - c‖ₑ =
        ∫⁻ t in Ioo a b, ‖riemannLiouvilleIntegral (1 / p) t₀ (⇑f) t - c‖ₑ := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    rw [hIcc_eq]
    refine (ENNReal.div_le_div_right hsum_lint _).trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos hd]
    congr 1; field_simp [hd.ne', hG1.ne']
  refine hosc_2.trans ((mul_le_mul' le_rfl hdiff_enorm).trans_eq ?_)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- Real-valued subinterval mean-oscillation bound on $[a, b] \subset (t_0, t_1)$:
$$\frac{1}{b - a} \int_a^b \left\|J_{t_0, t}^{1/p} f(t) -
  \mathrm{avg}_{[a, b]}(J_{t_0, \cdot}^{1/p} f)\right\|_X\,\mathrm{d}t \le
  \frac{4}{\Gamma(1/p + 1)} \|f\|_{L^p(t_0, t_1; X)}.$$ -/
theorem setAverage_Icc_norm_riemannLiouvilleIntegral_inv_sub_le {p t₀ t₁ a b : ℝ}
    (hp : 1 < p) (ha : t₀ < a) (hab : a < b) (hb : b < t₁)
    (f : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    ⨍ t in Icc a b, ‖riemannLiouvilleIntegral (1 / p) t₀ (⇑f) t -
        ⨍ u in Icc a b, riemannLiouvilleIntegral (1 / p) t₀ (⇑f) u‖ ≤
      (4 / Real.Gamma (1 / p + 1)) * ‖f‖ := by
  by_cases hX : CompleteSpace X
  · have hp0 : 0 < p := zero_lt_one.trans hp
    have hG1 : 0 < Real.Gamma (1 / p + 1) :=
      Real.Gamma_pos_of_pos (add_pos (one_div_pos.mpr hp0) one_pos)
    have hJ_int : IntegrableOn (riemannLiouvilleIntegral (1 / p) t₀ (⇑f)) (Icc a b) := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact (integrableOn_riemannLiouvilleIntegral_inv hp (Lp.memLp f)).mono_set
        (Ioo_subset_Ioo ha.le hb.le)
    have hint_osc : IntegrableOn (fun t ↦ riemannLiouvilleIntegral (1 / p) t₀ (⇑f) t -
        ⨍ u in Icc a b, riemannLiouvilleIntegral (1 / p) t₀ (⇑f) u) (Icc a b) :=
      hJ_int.sub (integrableOn_const (by simp))
    have heq := TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm hint_osc
    have hle := setLAverage_Icc_riemannLiouvilleIntegral_inv_le hp ha hab hb f
    rw [heq] at hle
    have hnn : 0 ≤ (4 / Real.Gamma (1 / p + 1)) * ‖f‖ :=
      mul_nonneg (div_nonneg (by norm_num) hG1.le)
        (by simp only [Lp.norm_def]; exact ENNReal.toReal_nonneg)
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hle
  · have hp0 : 0 < p := zero_lt_one.trans hp
    have hG1 : 0 < Real.Gamma (1 / p + 1) :=
      Real.Gamma_pos_of_pos (add_pos (one_div_pos.mpr hp0) one_pos)
    have hzero : ∀ t, riemannLiouvilleIntegral (1 / p) t₀ (⇑f) t = 0 := fun t ↦ by
      rw [riemannLiouvilleIntegral_def, integral_of_not_completeSpace hX]
    simp_rw [hzero]
    have hzero_avg : (⨍ u in Icc a b, (0 : X)) = 0 := by
      rw [setAverage_eq, integral_of_not_completeSpace hX, smul_zero]
    rw [hzero_avg, sub_zero, norm_zero, setAverage_eq, integral_zero, smul_zero]
    exact mul_nonneg (div_nonneg (by norm_num) hG1.le)
      (by simp only [Lp.norm_def]; exact ENNReal.toReal_nonneg)

end SubintervalBMO

end Papers.arxiv_2408_10180
