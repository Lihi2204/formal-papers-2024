module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael B. Giles, "Strong convergence of
   path sensitivities", arXiv:2411.15930, https://arxiv.org/abs/2411.15930. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoIntegral.BurkholderDavisGundy
public import PaperLib.Probability.StochasticCalculus.ItoProcess
public import Mathlib.Analysis.ODE.Gronwall

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Process.StochasticInterval

/-!
# Integral Grönwall, $L^p$ Jensen Bounds, and Linear SDE Running-Supremum Estimates

Provides the analytic and stochastic Grönwall engines used throughout Sections 2–3
(`SDE_analysis.tex:210-474`) of Michael B. Giles, *Strong convergence of path sensitivities*
(`arXiv:2411.15930v1`):
1. **Finite-sum $L^p$ convexity inequalities** (`rpow_sum_le`, `rpow_add2_le`, `rpow_add3_le`,
   `rpow_add5_le`) for $p \ge 1$.
2. **Bochner time-integral Jensen/Hölder $L^p$ inequality** (`rpow_integral_Ioc_le`): for
   $p \ge 1$ and $t_0 \le t$,
   $$\left|\int_{(t_0, t]} f(s)\,\mathrm{d}s\right|^p
     \le (t - t_0)^{p - 1} \int_{(t_0, t]} |f(s)|^p\,\mathrm{d}s.$$
3. **Integral Grönwall inequality** (`integral_le_mul_exp_of_monotoneOn`,
   `integral_Ioc_le_mul_exp_of_monotoneOn`) for monotone functions $\varphi$ without
   right-continuity assumptions.
4. **Unlocalized linear-SDE $L^p$ running-supremum Grönwall estimate**
   (`linearItoProcess_rpow_sSup_sub_le`), establishing explicit exponential Grönwall bounds for
   $\mathbb{E}[\sup_{t_0 \le s \le t} |X_s - X_{t_0}|^p]$ from $L^2$ Brownian Itô process
   representations.

## Main declarations

* `Papers.«arxiv-2411.15930».rpow_sum_le`, `rpow_add2_le`, `rpow_add3_le`, `rpow_add5_le`.
* `Papers.«arxiv-2411.15930».rpow_integral_Ioc_le`.
* `Papers.«arxiv-2411.15930».integral_le_mul_exp_of_monotoneOn`,
  `Papers.«arxiv-2411.15930».integral_Ioc_le_mul_exp_of_monotoneOn`.
* `Papers.«arxiv-2411.15930».linearItoProcess_rpow_sSup_sub_le`.

## Source correspondence

* `SDE_analysis.tex` (`arXiv:2411.15930v1`):
  * Section 2 (`SDE_analysis.tex:257-329`): Jensen sum/integral estimates (`259-277`), BDG
    bounds (`284-297`), and Grönwall closure (`298-303`, `324-329`).
  * Section 3 (`SDE_analysis.tex:390-473`): uniform running-supremum Grönwall argument
    (`463-473`).

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped BigOperators NNReal ENNReal Topology

namespace Papers.arxiv_2411_15930

/-! ### Finite-sum and Bochner time-integral $L^p$ Jensen inequalities -/

section LpJensen

/-- Finite-sum $L^p$ convexity inequality (`SDE_analysis.tex:259`): for $p \ge 1$, a nonempty finset
`s`, and nonnegative reals $x_i \ge 0$,
$$\left(\sum_{i \in s} x_i\right)^p \le |s|^{p - 1} \sum_{i \in s} x_i^p.$$ -/
theorem rpow_sum_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, f i) ^ p ≤ (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, f i ^ p := by
  have hcard : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ p) := convexOn_rpow hp
  have hjensen := hconv.map_sum_le (t := s) (w := fun _ ↦ (1 : ℝ) / (s.card : ℝ)) (p := f)
    (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_one_div_cancel hcard.ne')
    (fun i hi ↦ hf i hi)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hdiv : ((1 / (s.card : ℝ)) * ∑ i ∈ s, f i) ^ p =
      ((s.card : ℝ) ^ p)⁻¹ * (∑ i ∈ s, f i) ^ p := by
    rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg hf), one_div, Real.inv_rpow hcard.le]
  rw [hdiv, one_div] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg hcard.le p)
  rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hcard p).ne', one_mul] at hmul
  refine hmul.trans_eq ?_
  rw [← mul_assoc, Real.rpow_sub hcard, Real.rpow_one, div_eq_mul_inv]

/-- Two-term $L^p$ sum inequality $(a + b)^p \le 2^{p - 1}(a^p + b^p)$ for $a, b \ge 0$,
$p \ge 1$. -/
theorem rpow_add2_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  let f : Fin 2 → ℝ := ![a, b]
  have h := rpow_sum_le (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty (f := f)
    (fun i _ ↦ by fin_cases i <;> simp [f, ha, hb]) hp
  simpa [f, Fin.sum_univ_two] using h

/-- Three-term $L^p$ sum inequality $(a + b + c)^p \le 3^{p - 1}(a^p + b^p + c^p)$ for
$a, b, c \ge 0$, $p \ge 1$. -/
theorem rpow_add3_le {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 1 ≤ p) :
    (a + b + c) ^ p ≤ (3 : ℝ) ^ (p - 1) * (a ^ p + b ^ p + c ^ p) := by
  let f : Fin 3 → ℝ := ![a, b, c]
  have h := rpow_sum_le (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty (f := f)
    (fun i _ ↦ by fin_cases i <;> simp [f, ha, hb, hc]) hp
  simpa [f, Fin.sum_univ_three, add_assoc] using h

/-- Five-term $L^p$ sum inequality (`SDE_analysis.tex:259`): for $a_1, \dots, a_5 \ge 0$ and
$p \ge 1$,
$$(a_1 + a_2 + a_3 + a_4 + a_5)^p \le 5^{p - 1}(a_1^p + a_2^p + a_3^p + a_4^p + a_5^p).$$ -/
theorem rpow_add5_le {a₁ a₂ a₃ a₄ a₅ p : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄) (ha₅ : 0 ≤ a₅) (hp : 1 ≤ p) :
    (a₁ + a₂ + a₃ + a₄ + a₅) ^ p ≤
      (5 : ℝ) ^ (p - 1) * (a₁ ^ p + a₂ ^ p + a₃ ^ p + a₄ ^ p + a₅ ^ p) := by
  let f : Fin 5 → ℝ := ![a₁, a₂, a₃, a₄, a₅]
  have h := rpow_sum_le (Finset.univ : Finset (Fin 5)) Finset.univ_nonempty (f := f)
    (fun i _ ↦ by fin_cases i <;> simp [f, ha₁, ha₂, ha₃, ha₄, ha₅]) hp
  simpa [f, Fin.sum_univ_five, add_assoc] using h

private lemma nnvolume_Ioc_real {t₀ t : ℝ≥0} (ht : t₀ ≤ t) :
    (nnvolume.restrict (Set.Ioc t₀ t)).real Set.univ = (t : ℝ) - (t₀ : ℝ) := by
  rw [Measure.real, Measure.restrict_apply_univ, nnvolume_def,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
  have himg : NNReal.toReal '' Set.Ioc t₀ t = Set.Ioc (t₀ : ℝ) (t : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioc]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      exact ⟨NNReal.coe_lt_coe.mpr hu1, NNReal.coe_le_coe.mpr hu2⟩
    · rintro ⟨hx1, hx2⟩
      have hx0 : 0 ≤ x := (NNReal.coe_nonneg t₀).trans hx1.le
      exact ⟨⟨x, hx0⟩, ⟨NNReal.coe_lt_coe.mp hx1, NNReal.coe_le_coe.mp hx2⟩, rfl⟩
  rw [himg, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))]

private lemma isFiniteMeasure_nnvolume_Ioc (t₀ t : ℝ≥0) :
    IsFiniteMeasure (nnvolume.restrict (Set.Ioc t₀ t)) := ⟨by
  rw [Measure.restrict_apply_univ, nnvolume_def,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
  have hsub : NNReal.toReal '' Set.Ioc t₀ t ⊆ Set.Ioc (t₀ : ℝ) (t : ℝ) := by
    rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
    exact ⟨NNReal.coe_lt_coe.mpr hu1, NNReal.coe_le_coe.mpr hu2⟩
  exact (measure_mono hsub).trans_lt measure_Ioc_lt_top⟩

/-- Bochner time-integral Jensen/Hölder $L^p$ inequality (`SDE_analysis.tex:268-270`): for
$p \ge 1$, $t_0 \le t$, and $f \in L^p((t_0, t]; \mathrm{nnvolume})$,
$$\left|\int_{(t_0, t]} f(s)\,\mathrm{d}s\right|^p
  \le (t - t_0)^{p - 1} \int_{(t_0, t]} |f(s)|^p\,\mathrm{d}s.$$ -/
theorem rpow_integral_Ioc_le {t₀ t : ℝ≥0} (ht : t₀ ≤ t) {f : ℝ≥0 → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf_meas : AEStronglyMeasurable f (nnvolume.restrict (Set.Ioc t₀ t)))
    (hf_pow : Integrable (fun s ↦ |f s| ^ p) (nnvolume.restrict (Set.Ioc t₀ t))) :
    |∫ s in Set.Ioc t₀ t, f s ∂nnvolume| ^ p ≤
      ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * ∫ s in Set.Ioc t₀ t, |f s| ^ p ∂nnvolume := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hdt_nn : 0 ≤ (t : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht)
  let μ := nnvolume.restrict (Set.Ioc t₀ t)
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_nnvolume_Ioc t₀ t
  have hμ_univ : μ.real Set.univ = (t : ℝ) - (t₀ : ℝ) := nnvolume_Ioc_real ht
  have habs_int_bound : |∫ s, f s ∂μ| ≤ ∫ s, |f s| ∂μ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  have hpow_mono : |∫ s, f s ∂μ| ^ p ≤ (∫ s, |f s| ∂μ) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) habs_int_bound hp0.le
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · simp only [Real.rpow_one, sub_self, Real.rpow_zero, one_mul] at hpow_mono ⊢
    exact hpow_mono
  · have hconj : Real.HolderConjugate p (p / (p - 1)) := by
      refine ⟨?_, hp0, div_pos hp0 (sub_pos.mpr hp_gt)⟩
      field_simp [hp0.ne', (sub_pos.mpr hp_gt).ne']
      ring
    have hmem_abs : MemLp (fun s ↦ |f s|) (ENNReal.ofReal p) μ := by
      rw [← integrable_norm_rpow_iff
        (hf_meas.norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _))
        (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top]
      refine hf_pow.congr (.of_forall fun s ↦ ?_)
      simp [ENNReal.toReal_ofReal hp0.le]
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (.of_forall fun s ↦ abs_nonneg (f s)) (.of_forall fun _ ↦ zero_le_one)
      hmem_abs (memLp_const (1 : ℝ))
    simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul, hμ_univ] at hholder
    have hrpow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ abs_nonneg _) hholder hp0.le
    rw [Real.mul_rpow
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
        (Real.rpow_nonneg hdt_nn _),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul hdt_nn] at hrpow
    have hexp : 1 / (p / (p - 1)) * p = p - 1 := by
      field_simp [hp0.ne', (sub_pos.mpr hp_gt).ne']
    rw [hexp, mul_comm] at hrpow
    exact hpow_mono.trans hrpow

end LpJensen

/-! ### Integral Grönwall inequality for monotone functions -/

section IntegralGronwall

/-- **Integral Grönwall inequality**: if $\varphi : \mathbb{R} \to \mathbb{R}$ is monotone on
$[a, b]$ and satisfies $\varphi(t) \le \delta + K \int_a^t \varphi(s)\,\mathrm{d}s$ for all
$t \in [a, b]$ with $\delta, K \ge 0$, then
$$\varphi(t) \le \delta \exp\bigl(K (t - a)\bigr) \quad \text{for all } t \in [a, b].$$ -/
theorem integral_le_mul_exp_of_monotoneOn {φ : ℝ → ℝ} {a b δ K : ℝ}
    (hab : a ≤ b) (_hδ : 0 ≤ δ) (hK : 0 ≤ K) (hφ_mono : MonotoneOn φ (Set.Icc a b))
    (hφ_le : ∀ t ∈ Set.Icc a b, φ t ≤ δ + K * ∫ s in a..t, φ s) :
    ∀ t ∈ Set.Icc a b, φ t ≤ δ * Real.exp (K * (t - a)) := by
  let F : ℝ → ℝ := fun t ↦ δ + K * ∫ s in a..t, φ s
  have hφ_int_ab : IntervalIntegrable φ volume a b :=
    (Set.uIcc_of_le hab ▸ hφ_mono).intervalIntegrable
  have hφ_int_sub : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, IntervalIntegrable φ volume x y :=
    fun x hx y hy ↦ hφ_int_ab.mono_set
      (Set.uIcc_subset_uIcc (Set.uIcc_of_le hab ▸ hx) (Set.uIcc_of_le hab ▸ hy))
  have hF_cont : ContinuousOn F (Set.Icc a b) := by
    refine continuousOn_const.add (continuousOn_const.mul ?_)
    have hc := intervalIntegral.continuousOn_primitive_interval' hφ_int_ab
      (Set.left_mem_uIcc (a := a) (b := b))
    rwa [Set.uIcc_of_le hab] at hc
  have hFa : F a ≤ δ := by simp [F]
  have hslope : ∀ x ∈ Set.Ico a b, ∀ r : ℝ, K * F x < r →
      ∃ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (F z - F x) < r := by
    intro x hx r hr
    have hFx_cont : ContinuousWithinAt (fun z ↦ K * F z) (Set.Ioi x) x :=
      (((hF_cont x (Set.Ico_subset_Icc_self hx)).mono
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hx.1))).const_mul
        K).mono_of_mem_nhdsWithin (Ioc_mem_nhdsGT hx.2)
    have hev_lt : ∀ᶠ z in 𝓝[>] x, K * F z < r :=
      hFx_cont.eventually (gt_mem_nhds hr)
    have hev_mem : ∀ᶠ z in 𝓝[>] x, z ∈ Set.Ioc x b :=
      Ioc_mem_nhdsGT hx.2
    refine (hev_lt.and hev_mem).frequently.mono fun z ⟨hz_lt, hz_mem⟩ ↦ ?_
    have hxz : 0 < z - x := sub_pos.mpr hz_mem.1
    have hx_icc : x ∈ Set.Icc a b := Set.Ico_subset_Icc_self hx
    have hz_icc : z ∈ Set.Icc a b := ⟨hx.1.trans hz_mem.1.le, hz_mem.2⟩
    have hdiff : F z - F x = K * ∫ s in x..z, φ s := by
      dsimp [F]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hφ_int_sub a ⟨le_rfl, hab⟩ x hx_icc) (hφ_int_sub x hx_icc z hz_icc)]
      ring
    have hint_le : ∫ s in x..z, φ s ≤ φ z * (z - x) := by
      have hconst : ∫ _ in x..z, φ z = φ z * (z - x) := by
        simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hz_mem.1.le
        (hφ_int_sub x hx_icc z hz_icc) intervalIntegrable_const fun s hs ↦ ?_
      exact hφ_mono ⟨hx.1.trans hs.1, hs.2.trans hz_mem.2⟩ hz_icc hs.2
    have hquot : (z - x)⁻¹ * (F z - F x) ≤ K * F z := by
      rw [hdiff, inv_mul_le_iff₀ hxz]
      calc K * ∫ s in x..z, φ s
          ≤ K * (φ z * (z - x)) := mul_le_mul_of_nonneg_left hint_le hK
        _ ≤ K * (F z * (z - x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hφ_le z hz_icc) hxz.le) hK
        _ = (z - x) * (K * F z) := by ring
    exact hquot.trans_lt hz_lt
  have hgron := le_gronwallBound_of_liminf_deriv_right_le hF_cont hslope hFa
    (fun _ _ ↦ (add_zero _).ge)
  intro t ht
  exact (hφ_le t ht).trans ((hgron t ht).trans_eq (gronwallBound_ε0 δ K (t - a)))

/-- $\mathbb{R}_{\ge 0}$-indexed integral Grönwall inequality over
`nnvolume.restrict (Set.Ioc t₀ t)`. -/
theorem integral_Ioc_le_mul_exp_of_monotoneOn {φ : ℝ≥0 → ℝ} {t₀ T δ K : ℝ≥0}
    (ht₀T : t₀ ≤ T) (hδ : 0 ≤ (δ : ℝ)) (hK : 0 ≤ (K : ℝ))
    (hφ_mono : MonotoneOn φ (Set.Icc t₀ T))
    (hφ_le : ∀ t ∈ Set.Icc t₀ T, φ t ≤ (δ : ℝ) + (K : ℝ) * ∫ s in Set.Ioc t₀ t, φ s ∂nnvolume) :
    ∀ t ∈ Set.Icc t₀ T, φ t ≤ (δ : ℝ) * Real.exp ((K : ℝ) * ((t : ℝ) - (t₀ : ℝ))) := by
  let ψ : ℝ → ℝ := fun x ↦ φ x.toNNReal
  have hψ_mono : MonotoneOn ψ (Set.Icc (t₀ : ℝ) (T : ℝ)) := by
    intro x hx y hy hxy
    exact hφ_mono ⟨by simpa using Real.toNNReal_mono hx.1, by simpa using Real.toNNReal_mono hx.2⟩
      ⟨by simpa using Real.toNNReal_mono hy.1, by simpa using Real.toNNReal_mono hy.2⟩
      (Real.toNNReal_mono hxy)
  have hint_eq : ∀ t ∈ Set.Icc t₀ T,
      (∫ s in Set.Ioc t₀ t, φ s ∂nnvolume) = ∫ x in (t₀ : ℝ)..(t : ℝ), ψ x := by
    intro t ht
    have hle : (t₀ : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr ht.1
    have hind : (fun s : ℝ≥0 ↦ Set.indicator (Set.Ioc t₀ t) φ s) =
        fun s : ℝ≥0 ↦ Set.indicator (Set.Ioc (t₀ : ℝ) (t : ℝ)) ψ (s : ℝ) := by
      ext s
      by_cases hs : s ∈ Set.Ioc t₀ t
      · have hs' : (s : ℝ) ∈ Set.Ioc (t₀ : ℝ) (t : ℝ) :=
          ⟨NNReal.coe_lt_coe.mpr hs.1, NNReal.coe_le_coe.mpr hs.2⟩
        simp [hs, hs', ψ, Real.toNNReal_coe]
      · have hs' : (s : ℝ) ∉ Set.Ioc (t₀ : ℝ) (t : ℝ) := fun h ↦
          hs ⟨NNReal.coe_lt_coe.mp h.1, NNReal.coe_le_coe.mp h.2⟩
        simp [hs, hs']
    have hsub : Set.Ioc (t₀ : ℝ) (t : ℝ) ⊆ Set.range NNReal.toReal := by
      rintro x ⟨hx1, _⟩
      exact ⟨⟨x, (NNReal.coe_nonneg t₀).trans hx1.le⟩, rfl⟩
    rw [intervalIntegral.integral_of_le hle, ← integral_indicator measurableSet_Ioc, hind,
      ← NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map,
      nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
      integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
  have hψ_le : ∀ x ∈ Set.Icc (t₀ : ℝ) (T : ℝ),
      ψ x ≤ (δ : ℝ) + (K : ℝ) * ∫ u in (t₀ : ℝ)..x, ψ u := by
    intro x hx
    have hx0 : 0 ≤ x := (NNReal.coe_nonneg t₀).trans hx.1
    let t : ℝ≥0 := x.toNNReal
    have ht_eq : (t : ℝ) = x := Real.coe_toNNReal x hx0
    have ht_mem : t ∈ Set.Icc t₀ T :=
      ⟨by simpa using Real.toNNReal_mono hx.1, by simpa using Real.toNNReal_mono hx.2⟩
    simpa [ψ, t, ht_eq, hint_eq t ht_mem] using hφ_le t ht_mem
  have hgron := integral_le_mul_exp_of_monotoneOn (NNReal.coe_le_coe.mpr ht₀T) hδ hK hψ_mono hψ_le
  intro t ht
  have ht_real : (t : ℝ) ∈ Set.Icc (t₀ : ℝ) (T : ℝ) :=
    ⟨NNReal.coe_le_coe.mpr ht.1, NNReal.coe_le_coe.mpr ht.2⟩
  simpa [ψ, Real.toNNReal_coe] using hgron (t : ℝ) ht_real

end IntegralGronwall

/-! ### Unlocalized linear-SDE $L^p$ running-supremum Grönwall engines -/

section LinearItoGronwall

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private def clampedRatTime (t₀ t : ℝ≥0) (q : ℚ) : ℝ≥0 :=
  max t₀ (min t (Real.toNNReal q))

private lemma clampedRatTime_mem_Icc {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (q : ℚ) :
    clampedRatTime t₀ t q ∈ Set.Icc t₀ t :=
  ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩

private lemma exists_clampedRatTime_dist_lt {t₀ t s : ℝ≥0} (hs : s ∈ Set.Icc t₀ t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ, dist (clampedRatTime t₀ t q) s < δ := by
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show (s : ℝ) - δ < (s : ℝ) + δ by linarith)
  refine ⟨q, ?_⟩
  rw [NNReal.dist_eq]
  have hr_eq : (clampedRatTime t₀ t q : ℝ) = max (t₀ : ℝ) (min (t : ℝ) (q : ℝ)) := by
    dsimp [clampedRatTime]
    rw [NNReal.coe_max, NNReal.coe_min, Real.coe_toNNReal']
    rcases le_total (q : ℝ) 0 with hq0 | hq0
    · have ht0 : (0 : ℝ) ≤ (t₀ : ℝ) := NNReal.coe_nonneg t₀
      have ht : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
      rw [max_eq_right hq0, min_eq_right ht, min_eq_right (hq0.trans ht),
        max_eq_left ht0, max_eq_left (hq0.trans ht0)]
    · rw [max_eq_left hq0]
  have hs_ge : (t₀ : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hs.1
  have hs_le : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hs.2
  rw [hr_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · have h1 : (s : ℝ) - δ < min (t : ℝ) (q : ℝ) := lt_min (by linarith) hq_gt
    linarith [le_max_right (t₀ : ℝ) (min (t : ℝ) (q : ℝ))]
  · have h2 : max (t₀ : ℝ) (min (t : ℝ) (q : ℝ)) < (s : ℝ) + δ :=
      max_lt (by linarith) ((min_le_right _ _).trans_lt hq_lt)
    linarith

private lemma abs_sub_clamp_le {x b c : ℝ} (hc : 0 ≤ c) (hx : |x| ≤ b + c) :
    |x - max (-|b|) (min (|b|) x)| ≤ c := by
  have hb_le : b ≤ |b| := le_abs_self b
  have hneg_le : -b ≤ |b| := neg_le_abs b
  by_cases h1 : |b| ≤ x
  · have hmin : min (|b|) x = |b| := min_eq_left h1
    have hmax : max (-|b|) (|b|) = |b| := max_eq_right (by linarith [abs_nonneg b])
    rw [hmin, hmax, abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith [le_abs_self x]
  · push Not at h1
    by_cases h2 : x ≤ -|b|
    · have hmin : min (|b|) x = x := min_eq_right (h2.trans (by linarith [abs_nonneg b]))
      have hmax : max (-|b|) x = -|b| := max_eq_left h2
      rw [hmin, hmax, abs_of_nonpos (by linarith)]
      linarith [neg_le_abs x]
    · push Not at h2
      have hmin : min (|b|) x = x := min_eq_right h1.le
      have hmax : max (-|b|) x = x := max_eq_right h2.le
      rw [hmin, hmax, sub_self, abs_zero]
      exact hc

private lemma brownianIntegrable_ite_Ioc {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Z : ℝ≥0 → Ω → ℝ} (hZ : BrownianIntegrable ℱ P Z) (t₀ t : ℝ≥0) :
    BrownianIntegrable ℱ P (fun s ω ↦ if t₀ < s ∧ s ≤ t then Z s ω else 0) := by
  have hp : IsStronglyPredictable ℱ (fun s ω ↦ if t₀ < s ∧ s ≤ t then Z s ω else 0) := by
    simpa only [Function.const_apply, WithTop.coe_lt_coe, WithTop.coe_le_coe] using
      hZ.isStronglyPredictable.ite_Ioc (isStoppingTime_const ℱ t₀) (isStoppingTime_const ℱ t)
  refine ⟨hp, fun S ↦ ((hZ.memLp S).mono
    (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_))⟩
  dsimp [Function.uncurry]
  split_ifs <;> simp

private lemma setIntegral_Ioc_timeMeasure_eq_nnvolume {t₀ s t : ℝ≥0} (hst : s ≤ t)
    (f : ℝ≥0 → ℝ) :
    (∫ u in Set.Ioc t₀ s, f u ∂(timeMeasure t)) = ∫ u in Set.Ioc t₀ s, f u ∂nnvolume := by
  rw [timeMeasure_def, Measure.restrict_restrict measurableSet_Ioc,
    show Set.Ioc t₀ s ∩ Set.Ioc 0 t = Set.Ioc t₀ s by
      ext u; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, zero_le.trans_lt h.1, h.2.trans hst⟩⟩,
    nnvolume_def]

private lemma prod_nnvolume_Ioc_integral_swap [IsFiniteMeasure P] {t₀ t T : ℝ≥0}
    (_ht : t₀ ≤ t) (hT : t ≤ T)
    {f : ℝ≥0 → Ω → ℝ} {g : ℝ≥0 → ℝ} (hf_nn : ∀ u ω, 0 ≤ f u ω)
    (hf_meas : AEStronglyMeasurable (Function.uncurry f) ((timeMeasure T).prod P))
    (hf_int_ω : ∀ u ∈ Set.Ioc t₀ t, Integrable (fun ω ↦ f u ω) P)
    (hf_bound : ∀ u ∈ Set.Ioc t₀ t, ∫ ω, f u ω ∂P ≤ g u)
    (hg_int : IntegrableOn g (Set.Ioc t₀ t) nnvolume) :
    Integrable (Function.uncurry f) ((nnvolume.restrict (Set.Ioc t₀ t)).prod P) ∧
      ∫ ω, (∫ u in Set.Ioc t₀ t, f u ω ∂nnvolume) ∂P ≤
        ∫ u in Set.Ioc t₀ t, g u ∂nnvolume := by
  have hfin_μ : IsFiniteMeasure (nnvolume.restrict (Set.Ioc t₀ t)) :=
    isFiniteMeasure_nnvolume_Ioc t₀ t
  have hsub_meas : (nnvolume.restrict (Set.Ioc t₀ t)).prod P ≤ (timeMeasure T).prod P := by
    refine Measure.prod_mono ?_ le_rfl
    rw [timeMeasure_def]
    exact Measure.restrict_mono (Set.Ioc_subset_Ioc zero_le hT) (by rw [nnvolume_def])
  have hf_meas' : AEStronglyMeasurable (Function.uncurry f)
      ((nnvolume.restrict (Set.Ioc t₀ t)).prod P) :=
    hf_meas.mono_measure hsub_meas
  have hint_prod : Integrable (Function.uncurry f) ((nnvolume.restrict (Set.Ioc t₀ t)).prod P) := by
    rw [integrable_prod_iff hf_meas']
    refine ⟨(ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hf_int_ω u hu, ?_⟩
    refine hg_int.norm.mono'
      (hf_meas'.norm.integral_prod_right')
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
    have hnn_int : 0 ≤ ∫ ω, f u ω ∂P := integral_nonneg fun ω ↦ hf_nn u ω
    have hnorm_eq : (fun ω ↦ ‖Function.uncurry f (u, ω)‖) = fun ω ↦ f u ω := by
      ext ω; simp [Function.uncurry, Real.norm_of_nonneg (hf_nn u ω)]
    rw [hnorm_eq, Real.norm_of_nonneg hnn_int]
    exact (hf_bound u hu).trans (Real.le_norm_self (g u))
  refine ⟨hint_prod, ?_⟩
  rw [← integral_integral_swap hint_prod]
  exact setIntegral_mono_ae_restrict
    (hint_prod.integral_prod_left.congr (.of_forall fun _ ↦ rfl))
    hg_int ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hf_bound u hu)

/-- **Unlocalized linear-SDE $L^p$ running-supremum Grönwall inequality**
(`SDE_analysis.tex:257-303`, `324-329`, `463-473`): if $X_t$ is a Brownian Itô process with drift
$\mu$ and diffusion $\sigma$ whose running maximum on $[t_0, T]$ already lies in $L^p(P)$
($p \ge 2$), and on $(t_0, T]$
$$|\mu_s| \le A_s + K_\mu \sup_{t_0 \le u \le s} |X_u - X_{t_0}|, \qquad
  |\sigma_s| \le B_s + K_\sigma \sup_{t_0 \le u \le s} |X_u - X_{t_0}|,$$
then for every $t \in [t_0, T]$,
$$\mathbb{E}\Bigl[\sup_{t_0 \le s \le t} |X_s - X_{t_0}|^p\Bigr]
  \le 5^{p - 1}\bigl((t - t_0)^{p - 1} C_\mu(t)
      + \mathrm{brownianBdgConst}(p)(t - t_0)^{p/2 - 1} C_\sigma(t)\bigr)
    \exp\Bigl(5^{p - 1}\bigl((T - t_0)^{p - 1} K_\mu^p
      + \mathrm{brownianBdgConst}(p)(T - t_0)^{p/2 - 1} K_\sigma^p\bigr)(t - t_0)\Bigr).$$ -/
theorem linearItoProcess_rpow_sSup_sub_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} {μ σ X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ μ σ X)
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) {p : ℝ} (hp : 2 ≤ p)
    (hX_sup_lp : MemLp (fun ω ↦ sSup ((fun s ↦ |X s ω - X t₀ ω|) '' Set.Icc t₀ T))
      (ENNReal.ofReal p) P)
    {A B : ℝ≥0 → Ω → ℝ} {K_μ K_σ : ℝ} (hK_μ : 0 ≤ K_μ) (hK_σ : 0 ≤ K_σ)
    (hB_pred : IsStronglyPredictable ℱ B)
    (hA_int : Integrable (fun z : ℝ≥0 × Ω ↦ |A z.1 z.2| ^ p) ((timeMeasure T).prod P))
    (hB_int : Integrable (fun z : ℝ≥0 × Ω ↦ |B z.1 z.2| ^ p) ((timeMeasure T).prod P))
    (hμ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |μ s ω| ≤ A s ω + K_μ * sSup ((fun u ↦ |X u ω - X t₀ ω|) '' Set.Icc t₀ s))
    (hσ_bound : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc t₀ T,
      |σ s ω| ≤ B s ω + K_σ * sSup ((fun u ↦ |X u ω - X t₀ ω|) '' Set.Icc t₀ s))
    {C_μ C_σ : ℝ≥0 → ℝ} (hC_μ_mono : MonotoneOn C_μ (Set.Icc t₀ T))
    (hC_σ_mono : MonotoneOn C_σ (Set.Icc t₀ T))
    (hC_μ_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ C_μ t) (hC_σ_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ C_σ t)
    (hC_μ_bound : ∀ t ∈ Set.Icc t₀ T,
      ∫ ω, (∫ s in Set.Ioc t₀ t, |A s ω| ^ p ∂nnvolume) ∂P ≤ C_μ t)
    (hC_σ_bound : ∀ t ∈ Set.Icc t₀ T,
      ∫ ω, (∫ s in Set.Ioc t₀ t, |B s ω| ^ p ∂nnvolume) ∂P ≤ C_σ t) :
    ∀ t ∈ Set.Icc t₀ T,
      ∫ ω, (sSup ((fun s ↦ |X s ω - X t₀ ω|) '' Set.Icc t₀ t)) ^ p ∂P ≤
        (5 : ℝ) ^ (p - 1) *
          (((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * C_μ t +
            brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * C_σ t) *
          Real.exp ((5 : ℝ) ^ (p - 1) *
            (((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * K_μ ^ p +
              brownianBdgConst p * ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p) *
            ((t : ℝ) - (t₀ : ℝ))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 < p := (zero_lt_two : (0 : ℝ) < 2).trans_le hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hp2_ge : 1 ≤ p / 2 := by linarith
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hbdg_pos : 0 < brownianBdgConst p :=
    brownianBdgConst_pos ((one_lt_two : (1 : ℝ) < 2).trans_le hp)
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ sSup ((fun s ↦ |X s ω - X t₀ ω|) '' Set.Icc t₀ t)
  let φ : ℝ≥0 → ℝ := fun t ↦ ∫ ω, M t ω ^ p ∂P
  have hM_nonneg : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc t₀ T, 0 ≤ M t ω :=
    hX.ae_continuous.mono fun ω hω t ht ↦
      (abs_nonneg _).trans
        (le_csSup (isCompact_Icc.image (hω.sub continuous_const).abs).bddAbove
          ⟨t₀, ⟨le_rfl, ht.1⟩, rfl⟩)
  have hM_mono_ae : ∀ᵐ ω ∂P, MonotoneOn (fun t ↦ M t ω) (Set.Icc t₀ T) :=
    hX.ae_continuous.mono fun ω hω t₁ ht₁ t₂ ht₂ h12 ↦
      csSup_le_csSup (isCompact_Icc.image (hω.sub continuous_const).abs).bddAbove
        ⟨|X t₀ ω - X t₀ ω|, ⟨t₀, ⟨le_rfl, ht₁.1⟩, rfl⟩⟩
        (Set.image_mono (Set.Icc_subset_Icc_right h12))
  have hM_meas : ∀ t ∈ Set.Icc t₀ T, AEStronglyMeasurable (M t) P := by
    intro t ht
    have heq : M t =ᵐ[P] fun ω ↦ ⨆ q : ℚ, |X (clampedRatTime t₀ t q) ω - X t₀ ω| := by
      filter_upwards [hX.ae_continuous] with ω hω
      have hbdd_q :
          BddAbove (Set.range fun q' : ℚ ↦ |X (clampedRatTime t₀ t q') ω - X t₀ ω|) := by
        obtain ⟨C, hC⟩ := (isCompact_Icc.image (hω.sub continuous_const).abs).bddAbove
        refine ⟨C, ?_⟩
        rintro _ ⟨q', rfl⟩
        exact hC ⟨clampedRatTime t₀ t q', clampedRatTime_mem_Icc ht.1 q', rfl⟩
      dsimp [M]
      apply le_antisymm
      · refine csSup_le ⟨|X t₀ ω - X t₀ ω|, ⟨t₀, ⟨le_rfl, ht.1⟩, rfl⟩⟩ ?_
        rintro _ ⟨s, hs, rfl⟩
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
          ((hω.sub (continuous_const (y := X t₀ ω))).norm.continuousAt (x := s)) ε hε
        obtain ⟨q, hdist⟩ := exists_clampedRatTime_dist_lt hs hδ_pos
        have hnear := hδ hdist
        rw [Real.dist_eq, abs_lt] at hnear
        simp only [Pi.sub_apply, Real.norm_eq_abs] at hnear
        have hle_sup : |X (clampedRatTime t₀ t q) ω - X t₀ ω| ≤
            ⨆ q' : ℚ, |X (clampedRatTime t₀ t q') ω - X t₀ ω| :=
          le_ciSup hbdd_q q
        linarith
      · refine ciSup_le fun q ↦ ?_
        exact le_csSup (isCompact_Icc.image (hω.sub continuous_const).abs).bddAbove
          ⟨clampedRatTime t₀ t q, clampedRatTime_mem_Icc ht.1 q, rfl⟩
    refine (AEMeasurable.iSup fun q ↦ ?_).aestronglyMeasurable.congr heq.symm
    exact (((hX.stronglyAdapted (clampedRatTime t₀ t q)).mono (ℱ.le _)).sub
      ((hX.stronglyAdapted t₀).mono (ℱ.le _))).norm.aemeasurable
  obtain ⟨Xpred, hXpred, hind_X⟩ :=
    hX.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      (hX.ae_continuous.mono fun _ hω ↦ hω.isLeftContinuous)
  have hXpred_meas : Measurable (Function.uncurry Xpred) :=
    (hXpred.mono ℱ.predictable_le_prod).measurable
  have hM_pred_meas : AEStronglyMeasurable
      (Function.uncurry (fun u ω ↦ M (max t₀ u) ω ^ p)) ((timeMeasure T).prod P) := by
    have heq_prod : Function.uncurry (fun u ω ↦ M (max t₀ u) ω ^ p) =ᵐ[(timeMeasure T).prod P]
        fun z : ℝ≥0 × Ω ↦
          (⨆ q : ℚ, |Xpred (clampedRatTime t₀ (max t₀ z.1) q) z.2 - Xpred t₀ z.2|) ^ p := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (by
          rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc :
          ∀ᵐ u ∂(timeMeasure T), u ∈ Set.Ioc 0 T),
        Measure.quasiMeasurePreserving_snd.ae (hX.ae_continuous.and hind_X)]
        with ⟨u, ω⟩ hu ⟨hω, hindω⟩
      dsimp only at hω hindω
      have hbdd_q : BddAbove
          (Set.range fun q' : ℚ ↦ |X (clampedRatTime t₀ (max t₀ u) q') ω - X t₀ ω|) := by
        obtain ⟨C, hC⟩ := (isCompact_Icc.image (hω.sub continuous_const).abs).bddAbove
        refine ⟨C, ?_⟩
        rintro _ ⟨q', rfl⟩
        exact hC ⟨clampedRatTime t₀ (max t₀ u) q',
          clampedRatTime_mem_Icc (le_max_left t₀ u) q', rfl⟩
      dsimp [Function.uncurry, M]
      congr 1
      apply le_antisymm
      · refine csSup_le ⟨|X t₀ ω - X t₀ ω|, ⟨t₀, ⟨le_rfl, le_max_left _ _⟩, rfl⟩⟩ ?_
        rintro _ ⟨s, hs, rfl⟩
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
          ((hω.sub (continuous_const (y := X t₀ ω))).norm.continuousAt (x := s)) ε hε
        obtain ⟨q, hdist⟩ := exists_clampedRatTime_dist_lt hs hδ_pos
        have hnear := hδ hdist
        rw [Real.dist_eq, abs_lt] at hnear
        simp only [Pi.sub_apply, Real.norm_eq_abs] at hnear
        have hle_sup : |Xpred (clampedRatTime t₀ (max t₀ u) q) ω - Xpred t₀ ω| ≤
            ⨆ q' : ℚ, |Xpred (clampedRatTime t₀ (max t₀ u) q') ω - Xpred t₀ ω| := by
          simp_rw [hindω]
          exact le_ciSup hbdd_q q
        simp_rw [hindω] at hle_sup ⊢
        linarith
      · refine ciSup_le fun q ↦ ?_
        simp_rw [hindω]
        exact le_csSup (isCompact_Icc.image (hω.sub continuous_const).abs).bddAbove
          ⟨clampedRatTime t₀ (max t₀ u) q, clampedRatTime_mem_Icc (le_max_left t₀ u) q, rfl⟩
    refine ((Measurable.iSup fun q : ℚ ↦ ?_).pow_const p).aestronglyMeasurable.congr heq_prod.symm
    have hmap1 : Measurable (fun z : ℝ≥0 × Ω ↦ (clampedRatTime t₀ (max t₀ z.1) q, z.2)) :=
      Measurable.prodMk
        (measurable_const.max ((measurable_const.max measurable_fst).min measurable_const))
        measurable_snd
    have hmap2 : Measurable (fun z : ℝ≥0 × Ω ↦ (t₀, z.2)) :=
      Measurable.prodMk measurable_const measurable_snd
    exact ((hXpred_meas.comp hmap1).sub (hXpred_meas.comp hmap2)).norm
  have hMT_pow_int : Integrable (fun ω ↦ M T ω ^ p) P := by
    refine (hX_sup_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr ?_
    filter_upwards [hM_nonneg] with ω hω
    rw [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (hω T ⟨ht₀T, le_rfl⟩)]
  have hMt_pow_int : ∀ t ∈ Set.Icc t₀ T, Integrable (fun ω ↦ M t ω ^ p) P := by
    intro t ht
    refine hMT_pow_int.mono' ((hM_meas t ht).aemeasurable.pow_const p).aestronglyMeasurable ?_
    filter_upwards [hM_nonneg, hM_mono_ae] with ω hnn hmono
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hnn t ht) p)]
    exact Real.rpow_le_rpow (hnn t ht) (hmono ht ⟨ht₀T, le_rfl⟩ ht.2) hp0.le
  have hφ_mono : MonotoneOn φ (Set.Icc t₀ T) := by
    intro t₁ ht₁ t₂ ht₂ h12
    refine integral_mono_ae (hMt_pow_int t₁ ht₁) (hMt_pow_int t₂ ht₂) ?_
    filter_upwards [hM_nonneg, hM_mono_ae] with ω hnn hmono
    exact Real.rpow_le_rpow (hnn t₁ ht₁) (hmono ht₁ ht₂ h12) hp0.le
  intro t_target ht_target
  let δ_target : ℝ := (5 : ℝ) ^ (p - 1) *
    (((t_target : ℝ) - (t₀ : ℝ)) ^ (p - 1) * C_μ t_target +
      brownianBdgConst p * ((t_target : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * C_σ t_target)
  let K_gron : ℝ := (5 : ℝ) ^ (p - 1) *
    (((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * K_μ ^ p +
      brownianBdgConst p * ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p)
  have hδ_target_nn : 0 ≤ δ_target := by
    dsimp [δ_target]
    have hdt : 0 ≤ (t_target : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht_target.1)
    have hC1 := hC_μ_nn t_target ht_target
    have hC2 := hC_σ_nn t_target ht_target
    positivity
  have hK_gron_nn : 0 ≤ K_gron := by
    dsimp [K_gron]
    have hdT : 0 ≤ (T : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀T)
    positivity
  have hgron_step : ∀ t ∈ Set.Icc t₀ t_target,
      φ t ≤ δ_target + K_gron * ∫ s in Set.Ioc t₀ t, φ s ∂nnvolume := by
    intro t ht
    have htT : t ∈ Set.Icc t₀ T := ⟨ht.1, ht.2.trans ht_target.2⟩
    have hdt_nn : 0 ≤ (t : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht.1)
    have hdT_nn : 0 ≤ (T : ℝ) - (t₀ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀T)
    have hdt_le_dT : (t : ℝ) - (t₀ : ℝ) ≤ (T : ℝ) - (t₀ : ℝ) :=
      sub_le_sub_right (NNReal.coe_le_coe.mpr htT.2) _
    have hdt_le_ttarg : (t : ℝ) - (t₀ : ℝ) ≤ (t_target : ℝ) - (t₀ : ℝ) :=
      sub_le_sub_right (NNReal.coe_le_coe.mpr ht.2) _
    let σ_loc : ℝ≥0 → Ω → ℝ := fun s ω ↦ if t₀ < s ∧ s ≤ t then σ s ω else 0
    let σ_loc1 : ℝ≥0 → Ω → ℝ := fun s ω ↦
      if t₀ < s ∧ s ≤ t then max (-|B s ω|) (min (|B s ω|) (σ s ω)) else 0
    let σ_loc2 : ℝ≥0 → Ω → ℝ := σ_loc - σ_loc1
    have hσ_loc_bi : BrownianIntegrable ℱ P σ_loc :=
      brownianIntegrable_ite_Ioc hX.brownianIntegrable_diffusion t₀ t
    have hσ_loc1_bi : BrownianIntegrable ℱ P σ_loc1 := by
      let Z1 : ℝ≥0 → Ω → ℝ := fun s ω ↦ max (-|B s ω|) (min (|B s ω|) (σ s ω))
      have hZ1_pred : IsStronglyPredictable ℱ Z1 := by
        have hg : Continuous (fun q : ℝ × ℝ ↦ max (-|q.1|) (min (|q.1|) q.2)) :=
          (continuous_fst.abs.neg).max (continuous_fst.abs.min continuous_snd)
        exact (hg.measurable.comp
          (hB_pred.measurable.prodMk
            hX.brownianIntegrable_diffusion.isStronglyPredictable.measurable)).stronglyMeasurable
      have hZ1_bi : BrownianIntegrable ℱ P Z1 := by
        refine ⟨hZ1_pred, fun S ↦ ((hX.brownianIntegrable_diffusion.memLp S).mono
          (hZ1_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_))⟩
        simp only [Function.uncurry, Z1, Real.norm_eq_abs, abs_le]
        constructor
        · exact le_max_of_le_right
            (le_min (by linarith [abs_nonneg (B p.1 p.2), abs_nonneg (σ p.1 p.2)])
              (neg_abs_le _))
        · exact max_le (by linarith [abs_nonneg (B p.1 p.2), abs_nonneg (σ p.1 p.2)])
            ((min_le_right _ _).trans (le_abs_self _))
      exact brownianIntegrable_ite_Ioc hZ1_bi t₀ t
    have hσ_loc2_bi : BrownianIntegrable ℱ P σ_loc2 := hσ_loc_bi.sub hσ_loc1_bi
    let T₁ : Ω → ℝ := fun ω ↦ ∫ u in Set.Ioc t₀ t, |A u ω| ∂nnvolume
    let T₂ : Ω → ℝ := fun ω ↦ ∫ u in Set.Ioc t₀ t, K_μ * M u ω ∂nnvolume
    let T₃ : Ω → ℝ := fun ω ↦ sSup ((fun r ↦ |hW.itoIntegral σ_loc1 r ω|) '' Set.Icc 0 t)
    let T₄ : Ω → ℝ := fun ω ↦ sSup ((fun r ↦ |hW.itoIntegral σ_loc2 r ω|) '' Set.Icc 0 t)
    have hQ_dense : ∀ s ∈ Set.Icc t₀ t,
        X s - X t₀ =ᵐ[P] fun ω ↦
          (∫ u in Set.Ioc t₀ s, μ u ω ∂(timeMeasure s)) +
            hW.itoIntegral σ_loc1 s ω + hW.itoIntegral σ_loc2 s ω := by
      intro s hs
      have hσ_t : BrownianIntegrable ℱ P (fun r ω ↦ if r ≤ t then σ r ω else 0) := by
        simpa only [Function.const_apply, WithTop.coe_le_coe] using
          hX.brownianIntegrable_diffusion.ite_le (isStoppingTime_const ℱ t)
      have hσ_t₀ : BrownianIntegrable ℱ P (fun r ω ↦ if r ≤ t₀ then σ r ω else 0) := by
        simpa only [Function.const_apply, WithTop.coe_le_coe] using
          hX.brownianIntegrable_diffusion.ite_le (isStoppingTime_const ℱ t₀)
      have hσ_loc_eq : σ_loc = (fun r ω ↦ if r ≤ t then σ r ω else 0) -
          (fun r ω ↦ if r ≤ t₀ then σ r ω else 0) := by
        ext r ω; dsimp [σ_loc, Pi.sub_apply]
        by_cases h0 : r ≤ t₀
        · have h1 : r ≤ t := h0.trans ht.1
          simp [h0, h1]
        · by_cases h1 : r ≤ t
          · have h2 : t₀ < r ∧ r ≤ t := ⟨lt_of_not_ge h0, h1⟩
            simp [h0, h1, h2]
          · simp [h0, h1]
      have hσ_loc_split : σ_loc = σ_loc1 + σ_loc2 := by
        ext r ω; dsimp [σ_loc2, Pi.add_apply, Pi.sub_apply]; ring
      filter_upwards [hX.sub_ae_eq hs.1,
        (hW.itoIntegral_sub_indist hc hσ_t hσ_t₀).ae_eq_eval s,
        (hW.itoIntegral_indicator_Iic_indist hc hX.brownianIntegrable_diffusion t).ae_eq_eval s,
        (hW.itoIntegral_indicator_Iic_indist hc hX.brownianIntegrable_diffusion t₀).ae_eq_eval s,
        (hW.itoIntegral_add_indist hc hσ_loc1_bi hσ_loc2_bi).ae_eq_eval s]
        with ω hsub hsub_ito hit hit0 hadd_ito
      have h1 : hW.itoIntegral σ_loc s ω =
          hW.itoIntegral (fun r ω ↦ if r ≤ t then σ r ω else 0) s ω -
            hW.itoIntegral (fun r ω ↦ if r ≤ t₀ then σ r ω else 0) s ω := by
        rw [hσ_loc_eq]; exact hsub_ito
      have h2 : hW.itoIntegral (fun r ω ↦ if r ≤ t then σ r ω else 0) s ω =
          hW.itoIntegral σ s ω := by
        have h2' : hW.itoIntegral (fun r ω ↦ if r ≤ t then σ r ω else 0) s ω =
            hW.itoIntegral σ (min s t) ω := hit
        rwa [min_eq_left hs.2] at h2'
      have h3 : hW.itoIntegral (fun r ω ↦ if r ≤ t₀ then σ r ω else 0) s ω =
          hW.itoIntegral σ t₀ ω := by
        have h3' : hW.itoIntegral (fun r ω ↦ if r ≤ t₀ then σ r ω else 0) s ω =
            hW.itoIntegral σ (min s t₀) ω := hit0
        rwa [min_eq_right hs.1] at h3'
      have h4 : hW.itoIntegral σ_loc s ω =
          hW.itoIntegral σ_loc1 s ω + hW.itoIntegral σ_loc2 s ω := by
        rw [hσ_loc_split]; exact hadd_ito
      change X s ω - X t₀ ω = _
      have hsub' : X s ω - X t₀ ω = (∫ u in Set.Ioc t₀ s, μ u ω ∂(timeMeasure s)) +
          (hW.itoIntegral σ s ω - hW.itoIntegral σ t₀ ω) := hsub
      linarith
    have hfin_time_t : IsFiniteMeasure (timeMeasure t) := by
      rw [timeMeasure_def, ← nnvolume_def]; exact isFiniteMeasure_nnvolume_Ioc 0 t
    have hae_M_le : ∀ᵐ ω ∂P, 0 ≤ M t ω ∧ M t ω ≤ T₁ ω + T₂ ω + T₃ ω + T₄ ω + 0 := by
      filter_upwards [ae_all_iff.mpr fun q : ℚ ↦
          hQ_dense (clampedRatTime t₀ t q) (clampedRatTime_mem_Icc ht.1 q),
        hX.ae_continuous, hW.ae_continuous_itoIntegral hc hσ_loc1_bi,
        hW.ae_continuous_itoIntegral hc hσ_loc2_bi,
        ((hX.brownianIntegrable_drift.memLp_timeMeasure t).integrable one_le_two).prod_left_ae,
        hμ_bound, hM_nonneg, hM_mono_ae,
        hA_int.prod_left_ae] with ω hQω hcX hcI1 hcI2 hμ_intω hμ_bω hnnω hmonoω hA_intω
      refine ⟨hnnω t htT, csSup_le ⟨|X t₀ ω - X t₀ ω|, ⟨t₀, ⟨le_rfl, ht.1⟩, rfl⟩⟩ ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
        ((hcX.sub (continuous_const (y := X t₀ ω))).norm.continuousAt (x := s)) ε hε
      obtain ⟨q, hdist⟩ := exists_clampedRatTime_dist_lt hs hδ_pos
      let r := clampedRatTime t₀ t q
      have hr_mem : r ∈ Set.Icc t₀ t := clampedRatTime_mem_Icc ht.1 q
      have hnear := hδ hdist
      rw [Real.dist_eq, abs_lt] at hnear
      simp only [Pi.sub_apply, Real.norm_eq_abs] at hnear
      have hQr : X r ω - X t₀ ω = (∫ u in Set.Ioc t₀ r, μ u ω ∂(timeMeasure r)) +
          hW.itoIntegral σ_loc1 r ω + hW.itoIntegral σ_loc2 r ω := hQω q
      have hA_int_t : IntegrableOn (fun u ↦ |A u ω|) (Set.Ioc t₀ t) nnvolume := by
        have hA_p : IntegrableOn (fun u ↦ |A u ω| ^ p) (Set.Ioc t₀ t) nnvolume := by
          have h1 : IntegrableOn (fun u ↦ |A u ω| ^ p) (Set.Ioc 0 T) nnvolume := by
            rwa [IntegrableOn, nnvolume_def, ← timeMeasure_def]
          exact h1.mono_set (Set.Ioc_subset_Ioc zero_le htT.2)
        have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc t₀ t)) :=
          isFiniteMeasure_nnvolume_Ioc t₀ t
        have hA_abs_meas : AEStronglyMeasurable (fun u ↦ |A u ω|)
            (nnvolume.restrict (Set.Ioc t₀ t)) :=
          (hA_p.aestronglyMeasurable.aemeasurable.pow_const (1 / p)).aestronglyMeasurable.congr
            (.of_forall fun u ↦ by
              dsimp only
              rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one])
        have hmem_p : MemLp (fun u ↦ |A u ω|) (ENNReal.ofReal p)
            (nnvolume.restrict (Set.Ioc t₀ t)) := by
          rw [← integrable_norm_rpow_iff hA_abs_meas hp_ne ENNReal.ofReal_ne_top]
          refine hA_p.congr (.of_forall fun _ ↦ ?_)
          simp [ENNReal.toReal_ofReal hp0.le]
        exact hmem_p.integrable (ENNReal.one_le_ofReal.mpr hp1)
      have hM_int_t : IntegrableOn (fun u ↦ K_μ * M u ω) (Set.Ioc t₀ t) nnvolume := by
        have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc t₀ t)) :=
          isFiniteMeasure_nnvolume_Ioc t₀ t
        refine Integrable.of_bound
          (AEStronglyMeasurable.const_mul ?_ K_μ) (K_μ * M t ω)
          ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
        · exact (aemeasurable_restrict_of_monotoneOn measurableSet_Ioc (fun u₁ hu₁ u₂ hu₂ h12 ↦
            hmonoω ⟨hu₁.1.le, hu₁.2.trans htT.2⟩ ⟨hu₂.1.le, hu₂.2.trans htT.2⟩
              h12)).aestronglyMeasurable
        · rw [Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hK_μ (hnnω u ⟨hu.1.le, hu.2.trans htT.2⟩))]
          exact mul_le_mul_of_nonneg_left
            (hmonoω ⟨hu.1.le, hu.2.trans htT.2⟩ htT hu.2) hK_μ
      have hμ_abs_Ioc : IntegrableOn (fun u ↦ |μ u ω|) (Set.Ioc t₀ t) nnvolume := by
        have h1 : IntegrableOn (fun u ↦ μ u ω) (Set.Ioc 0 t) nnvolume := by
          rwa [IntegrableOn, nnvolume_def, ← timeMeasure_def]
        exact (h1.mono_set (Set.Ioc_subset_Ioc_left zero_le)).norm.congr
          (.of_forall fun _ ↦ Real.norm_eq_abs _)
      have hdrift_le : |∫ u in Set.Ioc t₀ r, μ u ω ∂(timeMeasure r)| ≤ T₁ ω + T₂ ω := by
        rw [setIntegral_Ioc_timeMeasure_eq_nnvolume le_rfl]
        calc |∫ u in Set.Ioc t₀ r, μ u ω ∂nnvolume|
            ≤ ∫ u in Set.Ioc t₀ r, |μ u ω| ∂nnvolume := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u ↦ μ u ω)
          _ ≤ ∫ u in Set.Ioc t₀ t, |μ u ω| ∂nnvolume :=
              setIntegral_mono_set hμ_abs_Ioc
                (.of_forall fun _ ↦ abs_nonneg _)
                (.of_forall fun _ hu ↦ Set.Ioc_subset_Ioc_right hr_mem.2 hu)
          _ ≤ ∫ u in Set.Ioc t₀ t, (|A u ω| + K_μ * M u ω) ∂nnvolume :=
              setIntegral_mono_ae_restrict hμ_abs_Ioc
                (hA_int_t.add hM_int_t)
                ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
                  (hμ_bω u ⟨hu.1, hu.2.trans htT.2⟩).trans
                    (add_le_add_left (le_abs_self (A u ω)) _))
          _ = T₁ ω + T₂ ω := integral_add hA_int_t hM_int_t
      have hI1_le : |hW.itoIntegral σ_loc1 r ω| ≤ T₃ ω :=
        le_csSup (isCompact_Icc.image hcI1.abs).bddAbove
          ⟨r, ⟨zero_le, hr_mem.2⟩, rfl⟩
      have hI2_le : |hW.itoIntegral σ_loc2 r ω| ≤ T₄ ω :=
        le_csSup (isCompact_Icc.image hcI2.abs).bddAbove
          ⟨r, ⟨zero_le, hr_mem.2⟩, rfl⟩
      have hXr_le : |X r ω - X t₀ ω| ≤ T₁ ω + T₂ ω + T₃ ω + T₄ ω + 0 := by
        rw [hQr]
        linarith [abs_add_le ((∫ u in Set.Ioc t₀ r, μ u ω ∂(timeMeasure r)) +
          hW.itoIntegral σ_loc1 r ω) (hW.itoIntegral σ_loc2 r ω),
          abs_add_le (∫ u in Set.Ioc t₀ r, μ u ω ∂(timeMeasure r))
            (hW.itoIntegral σ_loc1 r ω)]
      linarith
    -- Integrability and bounds for the 4 nonzero terms raised to power `p`
    have hT₁_pow_bound : Integrable (fun ω ↦ T₁ ω ^ p) P ∧
        ∫ ω, T₁ ω ^ p ∂P ≤ ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * C_μ t := by
      have hT₁_meas : AEStronglyMeasurable T₁ P := by
        have hsub_m : (nnvolume.restrict (Set.Ioc t₀ t)).prod P ≤ (timeMeasure T).prod P := by
          refine Measure.prod_mono ?_ le_rfl
          rw [timeMeasure_def]
          exact Measure.restrict_mono (Set.Ioc_subset_Ioc zero_le htT.2) (by rw [nnvolume_def])
        have hA_meas_prod : AEStronglyMeasurable (fun z : ℝ≥0 × Ω ↦ |A z.1 z.2|)
            ((nnvolume.restrict (Set.Ioc t₀ t)).prod P) := by
          have hp_meas : AEStronglyMeasurable (fun z : ℝ≥0 × Ω ↦ |A z.1 z.2| ^ p)
              ((nnvolume.restrict (Set.Ioc t₀ t)).prod P) :=
            hA_int.aestronglyMeasurable.mono_measure hsub_m
          exact (hp_meas.aemeasurable.pow_const (1 / p)).aestronglyMeasurable.congr
            (.of_forall fun z ↦ by
              dsimp only
              rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one])
        exact hA_meas_prod.prod_swap.integral_prod_right'
      have hpt_T₁ : ∀ᵐ ω ∂P, T₁ ω ^ p ≤
          ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * ∫ u in Set.Ioc t₀ t, |A u ω| ^ p ∂nnvolume := by
        filter_upwards [hA_int.prod_left_ae] with ω hAω
        have hAω' : IntegrableOn (fun u ↦ |A u ω| ^ p) (Set.Ioc t₀ t) nnvolume := by
          have h1 : IntegrableOn (fun u ↦ |A u ω| ^ p) (Set.Ioc 0 T) nnvolume := by
            rwa [IntegrableOn, nnvolume_def, ← timeMeasure_def]
          exact h1.mono_set (Set.Ioc_subset_Ioc zero_le htT.2)
        have hAω_abs_meas : AEStronglyMeasurable (fun u ↦ |A u ω|)
            (nnvolume.restrict (Set.Ioc t₀ t)) :=
          (hAω'.aestronglyMeasurable.aemeasurable.pow_const (1 / p)).aestronglyMeasurable.congr
            (.of_forall fun u ↦ by
              dsimp only
              rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one])
        have hnn : 0 ≤ T₁ ω := integral_nonneg fun _ ↦ abs_nonneg _
        calc T₁ ω ^ p = |∫ u in Set.Ioc t₀ t, |A u ω| ∂nnvolume| ^ p := by
              rw [abs_of_nonneg hnn]
          _ ≤ ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * ∫ u in Set.Ioc t₀ t, ‖|A u ω|‖ ^ p ∂nnvolume :=
              rpow_integral_Ioc_le ht.1 hp1 hAω_abs_meas
                (hAω'.congr (.of_forall fun _ ↦ by simp))
          _ = ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * ∫ u in Set.Ioc t₀ t, |A u ω| ^ p ∂nnvolume := by
              simp [Real.norm_eq_abs]
      have hrhs_int : Integrable (fun ω ↦
          ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) * ∫ u in Set.Ioc t₀ t, |A u ω| ^ p ∂nnvolume) P := by
        refine Integrable.const_mul ?_ _
        have hsub_m : (nnvolume.restrict (Set.Ioc t₀ t)).prod P ≤ (timeMeasure T).prod P := by
          refine Measure.prod_mono ?_ le_rfl
          rw [timeMeasure_def]
          exact Measure.restrict_mono (Set.Ioc_subset_Ioc zero_le htT.2) (by rw [nnvolume_def])
        exact (hA_int.mono_measure hsub_m).integral_prod_right
      have hT₁_int : Integrable (fun ω ↦ T₁ ω ^ p) P := by
        refine hrhs_int.mono' ((hT₁_meas.aemeasurable.pow_const p).aestronglyMeasurable) ?_
        filter_upwards [hpt_T₁] with ω hω
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) _)]
        exact hω
      refine ⟨hT₁_int, (integral_mono_ae hT₁_int hrhs_int hpt_T₁).trans ?_⟩
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hC_μ_bound t htT) (Real.rpow_nonneg hdt_nn _)
    have hT₂_pow_bound : Integrable (fun ω ↦ T₂ ω ^ p) P ∧
        ∫ ω, T₂ ω ^ p ∂P ≤
          ((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * K_μ ^ p * ∫ u in Set.Ioc t₀ t, φ u ∂nnvolume := by
      let M₀ : ℝ≥0 → Ω → ℝ := fun u ω ↦ max 0 (M u ω)
      have hM₀_nn : ∀ u ω, 0 ≤ M₀ u ω := fun _ _ ↦ le_max_left 0 _
      have hM₀_eq : ∀ᵐ ω ∂P, ∀ u ∈ Set.Icc t₀ T, M₀ u ω = M u ω :=
        hM_nonneg.mono fun ω hnn u hu ↦ max_eq_right (hnn u hu)
      have hM₀_prod_meas : AEStronglyMeasurable
          (Function.uncurry (fun u ω ↦ K_μ ^ p * M₀ u ω ^ p)) ((timeMeasure T).prod P) := by
        refine (hM_pred_meas.const_mul (K_μ ^ p)).congr ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (by
            rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc :
            ∀ᵐ u ∂(timeMeasure T), u ∈ Set.Ioc 0 T),
          Measure.quasiMeasurePreserving_snd.ae hM₀_eq] with ⟨u, ω⟩ hu heqω
        dsimp [Function.uncurry]
        have hu_le : u ≤ T := hu.2
        by_cases hu0 : t₀ ≤ u
        · rw [max_eq_right hu0, heqω u ⟨hu0, hu_le⟩]
        · push Not at hu0
          have hmax : max t₀ u = t₀ := max_eq_left hu0.le
          have hM_empty : M u ω = 0 := by
            dsimp [M]
            rw [Set.Icc_eq_empty_of_lt hu0, Set.image_empty, Real.sSup_empty]
          have hMt₀_ae : M t₀ ω = 0 := by
            dsimp [M]
            have hset : (fun s ↦ |X s ω - X t₀ ω|) '' Set.Icc t₀ t₀ = {0} := by
              ext y; simp [Set.Icc_self]
            rw [hset, csSup_singleton]
          dsimp [M₀]
          simp [hmax, hM_empty, hMt₀_ae]
      have hφ_int_Ioc : IntegrableOn (fun u ↦ K_μ ^ p * φ u) (Set.Ioc t₀ t) nnvolume := by
        have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc t₀ t)) :=
          isFiniteMeasure_nnvolume_Ioc t₀ t
        have hφ_meas_Ioc : AEStronglyMeasurable (fun u ↦ K_μ ^ p * φ u)
            (nnvolume.restrict (Set.Ioc t₀ t)) :=
          ((aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
            (hφ_mono.mono
              (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right htT.2)))).const_mul
            _).aestronglyMeasurable
        refine Integrable.of_bound hφ_meas_Ioc (K_μ ^ p * φ t)
          ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
        have huT : u ∈ Set.Icc t₀ T := ⟨hu.1.le, hu.2.trans htT.2⟩
        have hφu_nn : 0 ≤ φ u :=
          integral_nonneg_of_ae (hM_nonneg.mono fun ω hnn ↦ Real.rpow_nonneg (hnn u huT) _)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hK_μ _) hφu_nn)]
        exact mul_le_mul_of_nonneg_left (hφ_mono huT htT hu.2) (Real.rpow_nonneg hK_μ _)
      have hprod_M := prod_nnvolume_Ioc_integral_swap ht.1 htT.2
        (f := fun u ω ↦ K_μ ^ p * M₀ u ω ^ p)
        (g := fun u ↦ K_μ ^ p * φ u)
        (fun u ω ↦ mul_nonneg (Real.rpow_nonneg hK_μ _) (Real.rpow_nonneg (hM₀_nn u ω) _))
        hM₀_prod_meas
        (fun u hu ↦ ((hMt_pow_int u ⟨hu.1.le, hu.2.trans htT.2⟩).const_mul (K_μ ^ p)).congr
          (hM₀_eq.mono fun ω heq ↦ by simp [heq u ⟨hu.1.le, hu.2.trans htT.2⟩]))
        (fun u hu ↦ by
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left (le_of_eq (integral_congr_ae ?_))
            (Real.rpow_nonneg hK_μ _)
          exact hM₀_eq.mono fun ω heq ↦ by simp [heq u ⟨hu.1.le, hu.2.trans htT.2⟩])
        hφ_int_Ioc
      have hT₂_meas : AEStronglyMeasurable T₂ P := by
        have hsub_m : (nnvolume.restrict (Set.Ioc t₀ t)).prod P ≤ (timeMeasure T).prod P := by
          refine Measure.prod_mono ?_ le_rfl
          rw [timeMeasure_def]
          exact Measure.restrict_mono (Set.Ioc_subset_Ioc zero_le htT.2) (by rw [nnvolume_def])
        have hK_M₀_meas : AEStronglyMeasurable (fun z : ℝ≥0 × Ω ↦ K_μ * M₀ z.1 z.2)
            ((nnvolume.restrict (Set.Ioc t₀ t)).prod P) := by
          have hp_m : AEStronglyMeasurable (fun z : ℝ≥0 × Ω ↦ (K_μ * M₀ z.1 z.2) ^ p)
              ((nnvolume.restrict (Set.Ioc t₀ t)).prod P) := by
            refine (hM₀_prod_meas.mono_measure hsub_m).congr (.of_forall fun z ↦ ?_)
            dsimp [Function.uncurry]
            rw [Real.mul_rpow hK_μ (hM₀_nn z.1 z.2)]
          exact (hp_m.aemeasurable.pow_const (1 / p)).aestronglyMeasurable.congr
            (.of_forall fun z ↦ by
              dsimp only
              rw [← Real.rpow_mul (mul_nonneg hK_μ (hM₀_nn z.1 z.2)),
                mul_one_div_cancel hp0.ne', Real.rpow_one])
        refine hK_M₀_meas.prod_swap.integral_prod_right'.congr
          (hM₀_eq.mono fun ω heq ↦ ?_)
        dsimp [T₂]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        rw [heq u ⟨hu.1.le, hu.2.trans htT.2⟩]
      have hpt_T₂ : ∀ᵐ ω ∂P, T₂ ω ^ p ≤
          ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) *
            ∫ u in Set.Ioc t₀ t, (K_μ ^ p * M₀ u ω ^ p) ∂nnvolume := by
        filter_upwards [hM_nonneg, hM_mono_ae, hM₀_eq] with ω hnnω hmonoω heqω
        have hT₂_eq : T₂ ω = ∫ u in Set.Ioc t₀ t, K_μ * M₀ u ω ∂nnvolume :=
          setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
            rw [heqω u ⟨hu.1.le, hu.2.trans htT.2⟩]
        have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc t₀ t)) :=
          isFiniteMeasure_nnvolume_Ioc t₀ t
        have hM_meas_u : AEStronglyMeasurable (fun u ↦ K_μ * M₀ u ω)
            (nnvolume.restrict (Set.Ioc t₀ t)) :=
          (((aemeasurable_restrict_of_monotoneOn measurableSet_Ioc (fun u₁ hu₁ u₂ hu₂ h12 ↦
            hmonoω ⟨hu₁.1.le, hu₁.2.trans htT.2⟩ ⟨hu₂.1.le, hu₂.2.trans htT.2⟩
              h12)).aestronglyMeasurable).congr
            ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
              (heqω u ⟨hu.1.le, hu.2.trans htT.2⟩).symm)).const_mul K_μ
        have hint_bdd : IntegrableOn (fun u ↦ (K_μ * M₀ u ω) ^ p) (Set.Ioc t₀ t) nnvolume := by
          refine Integrable.of_bound
            (hM_meas_u.aemeasurable.pow_const p).aestronglyMeasurable
            ((K_μ * M t ω) ^ p)
            ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
          have huT : u ∈ Set.Icc t₀ T := ⟨hu.1.le, hu.2.trans htT.2⟩
          rw [heqω u huT, Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg hK_μ (hnnω u huT)) _)]
          exact Real.rpow_le_rpow (mul_nonneg hK_μ (hnnω u huT))
            (mul_le_mul_of_nonneg_left (hmonoω huT htT hu.2) hK_μ) hp0.le
        have hnn_T₂ : 0 ≤ T₂ ω := by
          rw [hT₂_eq]; exact integral_nonneg fun u ↦ mul_nonneg hK_μ (hM₀_nn u ω)
        calc T₂ ω ^ p = |∫ u in Set.Ioc t₀ t, K_μ * M₀ u ω ∂nnvolume| ^ p := by
              rw [abs_of_nonneg (integral_nonneg fun u ↦ mul_nonneg hK_μ (hM₀_nn u ω)), hT₂_eq]
          _ ≤ ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) *
                ∫ u in Set.Ioc t₀ t, |K_μ * M₀ u ω| ^ p ∂nnvolume :=
              rpow_integral_Ioc_le ht.1 hp1 hM_meas_u
                (hint_bdd.congr (.of_forall fun u ↦ by
                  simp only [abs_of_nonneg (mul_nonneg hK_μ (hM₀_nn u ω))]))
          _ = ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) *
                ∫ u in Set.Ioc t₀ t, (K_μ ^ p * M₀ u ω ^ p) ∂nnvolume := by
              congr 1
              refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
              rw [abs_of_nonneg (mul_nonneg hK_μ (hM₀_nn u ω)), Real.mul_rpow hK_μ (hM₀_nn u ω)]
      have hrhs₂_int : Integrable (fun ω ↦
          ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) *
            ∫ u in Set.Ioc t₀ t, (K_μ ^ p * M₀ u ω ^ p) ∂nnvolume) P :=
        hprod_M.1.integral_prod_right.const_mul _
      have hT₂_int : Integrable (fun ω ↦ T₂ ω ^ p) P := by
        refine hrhs₂_int.mono' ((hT₂_meas.aemeasurable.pow_const p).aestronglyMeasurable) ?_
        filter_upwards [hpt_T₂, hM_nonneg] with ω hω hnnω
        have hT₂_nn : 0 ≤ T₂ ω :=
          setIntegral_nonneg measurableSet_Ioc fun u hu ↦
            mul_nonneg hK_μ (hnnω u ⟨hu.1.le, hu.2.trans htT.2⟩)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hT₂_nn _)]
        exact hω
      refine ⟨hT₂_int, (integral_mono_ae hT₂_int hrhs₂_int hpt_T₂).trans ?_⟩
      rw [integral_const_mul]
      calc ((t : ℝ) - (t₀ : ℝ)) ^ (p - 1) *
              ∫ ω, (∫ u in Set.Ioc t₀ t, (K_μ ^ p * M₀ u ω ^ p) ∂nnvolume) ∂P
          ≤ ((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) *
              ∫ u in Set.Ioc t₀ t, (K_μ ^ p * φ u) ∂nnvolume :=
            mul_le_mul (Real.rpow_le_rpow hdt_nn hdt_le_dT (sub_nonneg.mpr hp1))
              hprod_M.2 (integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
                mul_nonneg (Real.rpow_nonneg hK_μ _) (Real.rpow_nonneg (hM₀_nn _ _) _))
              (Real.rpow_nonneg hdT_nn _)
        _ = ((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * K_μ ^ p * ∫ u in Set.Ioc t₀ t, φ u ∂nnvolume := by
            rw [integral_const_mul, ← mul_assoc]
    have hT₃_pow_bound : Integrable (fun ω ↦ T₃ ω ^ p) P ∧
        ∫ ω, T₃ ω ^ p ∂P ≤
          brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * C_σ t := by
      let Q₁ : Ω → ℝ := fun ω ↦ (∫ s in Set.Ioc 0 t, (σ_loc1 s ω) ^ 2 ∂nnvolume) ^ (p / 2)
      have hQ₁_meas : AEStronglyMeasurable Q₁ P := by
        have hsq_m :=
          ((hσ_loc1_bi.memLp_timeMeasure t).integrable_sq.integral_prod_right).aestronglyMeasurable
        have hsq_eq : ∀ ω, (∫ s in Set.Ioc 0 t, (σ_loc1 s ω) ^ 2 ∂nnvolume) =
            ∫ s, (σ_loc1 s ω) ^ 2 ∂(timeMeasure t) := by
          intro ω; rw [timeMeasure_def, nnvolume_def]
        dsimp [Q₁]
        simp_rw [hsq_eq]
        exact (hsq_m.aemeasurable.pow_const (p / 2)).aestronglyMeasurable
      have hpt_Q₁ : ∀ᵐ ω ∂P, Q₁ ω ≤
          ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * ∫ s in Set.Ioc t₀ t, |B s ω| ^ p ∂nnvolume := by
        filter_upwards [(hσ_loc1_bi.memLp_timeMeasure t).integrable_sq.prod_left_ae,
          hB_int.prod_left_ae] with ω hσ1_sqω hBω
        have hBω' : IntegrableOn (fun s ↦ |B s ω| ^ p) (Set.Ioc t₀ t) nnvolume := by
          have h1 : IntegrableOn (fun s ↦ |B s ω| ^ p) (Set.Ioc 0 T) nnvolume := by
            rwa [IntegrableOn, nnvolume_def, ← timeMeasure_def]
          exact h1.mono_set (Set.Ioc_subset_Ioc zero_le htT.2)
        have hσ1_sq_Ioc : IntegrableOn (fun s ↦ (σ_loc1 s ω) ^ 2) (Set.Ioc t₀ t) nnvolume := by
          have h1 : IntegrableOn (fun s ↦ (σ_loc1 s ω) ^ 2) (Set.Ioc 0 t) nnvolume := by
            rwa [IntegrableOn, nnvolume_def, ← timeMeasure_def]
          exact h1.mono_set (Set.Ioc_subset_Ioc_left zero_le)
        have hIoc_eq : (∫ s in Set.Ioc 0 t, (σ_loc1 s ω) ^ 2 ∂nnvolume) =
            ∫ s in Set.Ioc t₀ t, (σ_loc1 s ω) ^ 2 ∂nnvolume := by
          rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
          congr 1 with s
          dsimp [σ_loc1]
          by_cases hs : s ∈ Set.Ioc t₀ t
          · rw [Set.indicator_of_mem (show s ∈ Set.Ioc 0 t from ⟨zero_le.trans_lt hs.1, hs.2⟩),
              Set.indicator_of_mem hs]
          · rw [Set.indicator_of_notMem hs]
            by_cases hs0 : s ∈ Set.Ioc 0 t
            · rw [Set.indicator_of_mem hs0]
              have hnot : ¬ (t₀ < s ∧ s ≤ t) := fun h ↦ hs h
              simp [hnot]
            · rw [Set.indicator_of_notMem hs0]
        have hpow_int_Ioc : IntegrableOn (fun s ↦ |(σ_loc1 s ω) ^ 2| ^ (p / 2))
            (Set.Ioc t₀ t) nnvolume := by
          have hnorm_meas : AEStronglyMeasurable (fun s ↦ |(σ_loc1 s ω) ^ 2|)
              (nnvolume.restrict (Set.Ioc t₀ t)) :=
            hσ1_sq_Ioc.aestronglyMeasurable.norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _)
          refine hBω'.mono'
            (hnorm_meas.aemeasurable.pow_const (p / 2)).aestronglyMeasurable
            (.of_forall fun s ↦ ?_)
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg (sq_nonneg _),
            ← sq_abs, ← Real.rpow_natCast |σ_loc1 s ω| 2, Nat.cast_ofNat,
            ← Real.rpow_mul (abs_nonneg _), show (2 : ℝ) * (p / 2) = p by ring]
          refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
          dsimp [σ_loc1]
          split_ifs
          · rw [abs_le]
            exact ⟨le_max_left _ _, max_le (neg_le_self (abs_nonneg (B s ω))) (min_le_left _ _)⟩
          · simp
        calc Q₁ ω = |∫ s in Set.Ioc t₀ t, (σ_loc1 s ω) ^ 2 ∂nnvolume| ^ (p / 2) := by
              dsimp [Q₁]; rw [hIoc_eq, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
          _ ≤ ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) *
                ∫ s in Set.Ioc t₀ t, |(σ_loc1 s ω) ^ 2| ^ (p / 2) ∂nnvolume :=
              rpow_integral_Ioc_le ht.1 hp2_ge hσ1_sq_Ioc.aestronglyMeasurable hpow_int_Ioc
          _ ≤ ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) *
                ∫ s in Set.Ioc t₀ t, |B s ω| ^ p ∂nnvolume := by
              refine mul_le_mul_of_nonneg_left
                (setIntegral_mono_ae_restrict hpow_int_Ioc hBω' (.of_forall fun s ↦ ?_))
                (Real.rpow_nonneg hdt_nn _)
              dsimp only
              rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.rpow_natCast |σ_loc1 s ω| 2,
                Nat.cast_ofNat, ← Real.rpow_mul (abs_nonneg _), show (2 : ℝ) * (p / 2) = p by ring]
              refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
              dsimp [σ_loc1]
              split_ifs
              · rw [abs_le]
                exact ⟨le_max_left _ _, max_le (neg_le_self (abs_nonneg (B s ω))) (min_le_left _ _)⟩
              · simp
      have hrhs₃_int : Integrable (fun ω ↦
          ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * ∫ s in Set.Ioc t₀ t, |B s ω| ^ p ∂nnvolume) P := by
        refine Integrable.const_mul ?_ _
        have hsub_m : (nnvolume.restrict (Set.Ioc t₀ t)).prod P ≤ (timeMeasure T).prod P := by
          refine Measure.prod_mono ?_ le_rfl
          rw [timeMeasure_def]
          exact Measure.restrict_mono (Set.Ioc_subset_Ioc zero_le htT.2) (by rw [nnvolume_def])
        exact (hB_int.mono_measure hsub_m).integral_prod_right
      have hQ₁_int : Integrable Q₁ P := by
        refine hrhs₃_int.mono' hQ₁_meas ?_
        filter_upwards [hpt_Q₁] with ω hω
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)]
        exact hω
      have hT₃_lp := hW.memLp_sSup_abs_itoIntegral_ofReal hc hσ_loc1_bi t hp hQ₁_int
      have hT₃_int : Integrable (fun ω ↦ T₃ ω ^ p) P := by
        refine (hT₃_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr ?_
        filter_upwards [hW.ae_continuous_itoIntegral hc hσ_loc1_bi] with ω hcI
        have hnn : 0 ≤ T₃ ω :=
          (abs_nonneg _).trans (le_csSup (isCompact_Icc.image hcI.abs).bddAbove
            ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
        rw [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg hnn]
      refine ⟨hT₃_int, ?_⟩
      calc ∫ ω, T₃ ω ^ p ∂P
          ≤ brownianBdgConst p * ∫ ω, Q₁ ω ∂P :=
            hW.integral_rpow_sSup_abs_itoIntegral_le hc hσ_loc1_bi t hp hQ₁_int
        _ ≤ brownianBdgConst p *
              ∫ ω, ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) *
                ∫ s in Set.Ioc t₀ t, |B s ω| ^ p ∂nnvolume ∂P :=
            mul_le_mul_of_nonneg_left (integral_mono_ae hQ₁_int hrhs₃_int hpt_Q₁) hbdg_pos.le
        _ ≤ brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * C_σ t := by
            rw [integral_const_mul, ← mul_assoc]
            exact mul_le_mul_of_nonneg_left (hC_σ_bound t htT)
              (mul_nonneg hbdg_pos.le (Real.rpow_nonneg hdt_nn _))
    have hT₄_pow_bound : Integrable (fun ω ↦ T₄ ω ^ p) P ∧
        ∫ ω, T₄ ω ^ p ∂P ≤
          brownianBdgConst p * ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p *
            ∫ u in Set.Ioc t₀ t, φ u ∂nnvolume := by
      let M₀ : ℝ≥0 → Ω → ℝ := fun u ω ↦ max 0 (M u ω)
      have hM₀_nn : ∀ u ω, 0 ≤ M₀ u ω := fun _ _ ↦ le_max_left 0 _
      have hM₀_eq : ∀ᵐ ω ∂P, ∀ u ∈ Set.Icc t₀ T, M₀ u ω = M u ω :=
        hM_nonneg.mono fun ω hnn u hu ↦ max_eq_right (hnn u hu)
      have hM₀_prod_meas : AEStronglyMeasurable
          (Function.uncurry (fun u ω ↦ K_σ ^ p * M₀ u ω ^ p)) ((timeMeasure T).prod P) := by
        refine (hM_pred_meas.const_mul (K_σ ^ p)).congr ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (by
            rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc :
            ∀ᵐ u ∂(timeMeasure T), u ∈ Set.Ioc 0 T),
          Measure.quasiMeasurePreserving_snd.ae hM₀_eq] with ⟨u, ω⟩ hu heqω
        dsimp [Function.uncurry]
        by_cases hu0 : t₀ ≤ u
        · rw [max_eq_right hu0, heqω u ⟨hu0, hu.2⟩]
        · push Not at hu0
          have hM_empty : M u ω = 0 := by
            dsimp [M]; rw [Set.Icc_eq_empty_of_lt hu0, Set.image_empty, Real.sSup_empty]
          have hMt₀_ae : M t₀ ω = 0 := by
            dsimp [M]
            have hset : (fun s ↦ |X s ω - X t₀ ω|) '' Set.Icc t₀ t₀ = {0} := by
              ext y; simp [Set.Icc_self]
            rw [hset, csSup_singleton]
          dsimp [M₀]
          simp [max_eq_left hu0.le, hM_empty, hMt₀_ae]
      have hφ_int_Ioc : IntegrableOn (fun u ↦ K_σ ^ p * φ u) (Set.Ioc t₀ t) nnvolume := by
        have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc t₀ t)) :=
          isFiniteMeasure_nnvolume_Ioc t₀ t
        have hφ_meas_Ioc : AEStronglyMeasurable (fun u ↦ K_σ ^ p * φ u)
            (nnvolume.restrict (Set.Ioc t₀ t)) :=
          ((aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
            (hφ_mono.mono
              (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right htT.2)))).const_mul
            _).aestronglyMeasurable
        refine Integrable.of_bound hφ_meas_Ioc (K_σ ^ p * φ t)
          ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
        have huT : u ∈ Set.Icc t₀ T := ⟨hu.1.le, hu.2.trans htT.2⟩
        have hφu_nn : 0 ≤ φ u :=
          integral_nonneg_of_ae (hM_nonneg.mono fun ω hnn ↦ Real.rpow_nonneg (hnn u huT) _)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hK_σ _) hφu_nn)]
        exact mul_le_mul_of_nonneg_left (hφ_mono huT htT hu.2) (Real.rpow_nonneg hK_σ _)
      have hprod_M := prod_nnvolume_Ioc_integral_swap ht.1 htT.2
        (f := fun u ω ↦ K_σ ^ p * M₀ u ω ^ p)
        (g := fun u ↦ K_σ ^ p * φ u)
        (fun u ω ↦ mul_nonneg (Real.rpow_nonneg hK_σ _) (Real.rpow_nonneg (hM₀_nn u ω) _))
        hM₀_prod_meas
        (fun u hu ↦ ((hMt_pow_int u ⟨hu.1.le, hu.2.trans htT.2⟩).const_mul (K_σ ^ p)).congr
          (hM₀_eq.mono fun ω heq ↦ by simp [heq u ⟨hu.1.le, hu.2.trans htT.2⟩]))
        (fun u hu ↦ by
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left (le_of_eq (integral_congr_ae ?_))
            (Real.rpow_nonneg hK_σ _)
          exact hM₀_eq.mono fun ω heq ↦ by simp [heq u ⟨hu.1.le, hu.2.trans htT.2⟩])
        hφ_int_Ioc
      let Q₂ : Ω → ℝ := fun ω ↦ (∫ s in Set.Ioc 0 t, (σ_loc2 s ω) ^ 2 ∂nnvolume) ^ (p / 2)
      have hQ₂_meas : AEStronglyMeasurable Q₂ P := by
        have hsq_m :=
          ((hσ_loc2_bi.memLp_timeMeasure t).integrable_sq.integral_prod_right).aestronglyMeasurable
        have hsq_eq : ∀ ω, (∫ s in Set.Ioc 0 t, (σ_loc2 s ω) ^ 2 ∂nnvolume) =
            ∫ s, (σ_loc2 s ω) ^ 2 ∂(timeMeasure t) := by
          intro ω; rw [timeMeasure_def, nnvolume_def]
        dsimp [Q₂]
        simp_rw [hsq_eq]
        exact (hsq_m.aemeasurable.pow_const (p / 2)).aestronglyMeasurable
      have hpt_Q₂ : ∀ᵐ ω ∂P, Q₂ ω ≤
          ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) *
            ∫ s in Set.Ioc t₀ t, (K_σ ^ p * M₀ s ω ^ p) ∂nnvolume := by
        filter_upwards [(hσ_loc2_bi.memLp_timeMeasure t).integrable_sq.prod_left_ae,
          hσ_bound, hM_nonneg, hM_mono_ae, hM₀_eq] with ω hσ2_sqω hσ_bω hnnω hmonoω heqω
        have hσ2_sq_Ioc : IntegrableOn (fun s ↦ (σ_loc2 s ω) ^ 2) (Set.Ioc t₀ t) nnvolume := by
          have h1 : IntegrableOn (fun s ↦ (σ_loc2 s ω) ^ 2) (Set.Ioc 0 t) nnvolume := by
            rwa [IntegrableOn, nnvolume_def, ← timeMeasure_def]
          exact h1.mono_set (Set.Ioc_subset_Ioc_left zero_le)
        have hIoc_eq : (∫ s in Set.Ioc 0 t, (σ_loc2 s ω) ^ 2 ∂nnvolume) =
            ∫ s in Set.Ioc t₀ t, (σ_loc2 s ω) ^ 2 ∂nnvolume := by
          rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
          congr 1 with s
          dsimp [σ_loc2, σ_loc, σ_loc1, Pi.sub_apply]
          by_cases hs : s ∈ Set.Ioc t₀ t
          · rw [Set.indicator_of_mem (show s ∈ Set.Ioc 0 t from ⟨zero_le.trans_lt hs.1, hs.2⟩),
              Set.indicator_of_mem hs]
          · rw [Set.indicator_of_notMem hs]
            by_cases hs0 : s ∈ Set.Ioc 0 t
            · rw [Set.indicator_of_mem hs0]
              have hnot : ¬ (t₀ < s ∧ s ≤ t) := fun h ↦ hs h
              simp [hnot]
            · rw [Set.indicator_of_notMem hs0]
        have hKM₀_int_Ioc :
            IntegrableOn (fun s ↦ K_σ ^ p * M₀ s ω ^ p) (Set.Ioc t₀ t) nnvolume := by
          have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc t₀ t)) :=
            isFiniteMeasure_nnvolume_Ioc t₀ t
          have hM₀_pow_meas : AEStronglyMeasurable (fun s ↦ M₀ s ω ^ p)
              (nnvolume.restrict (Set.Ioc t₀ t)) :=
            ((((aemeasurable_restrict_of_monotoneOn measurableSet_Ioc (fun u₁ hu₁ u₂ hu₂ h12 ↦
              hmonoω ⟨hu₁.1.le, hu₁.2.trans htT.2⟩ ⟨hu₂.1.le, hu₂.2.trans htT.2⟩
                h12)).aestronglyMeasurable).congr
              ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
                (heqω u ⟨hu.1.le, hu.2.trans htT.2⟩).symm)).aemeasurable.pow_const
              p).aestronglyMeasurable
          refine Integrable.of_bound
            (hM₀_pow_meas.const_mul (K_σ ^ p))
            (K_σ ^ p * M t ω ^ p)
            ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
          have huT : u ∈ Set.Icc t₀ T := ⟨hu.1.le, hu.2.trans htT.2⟩
          rw [heqω u huT, Real.norm_of_nonneg
            (mul_nonneg (Real.rpow_nonneg hK_σ _) (Real.rpow_nonneg (hnnω u huT) _))]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (hnnω u huT) (hmonoω huT htT hu.2) hp0.le)
            (Real.rpow_nonneg hK_σ _)
        have hpow_int_Ioc : IntegrableOn (fun s ↦ |(σ_loc2 s ω) ^ 2| ^ (p / 2))
            (Set.Ioc t₀ t) nnvolume := by
          refine hKM₀_int_Ioc.mono'
            ((hσ2_sq_Ioc.aestronglyMeasurable.norm.congr
              (.of_forall fun _ ↦ Real.norm_eq_abs _)).aemeasurable.pow_const
              (p / 2)).aestronglyMeasurable
            (.of_forall fun s ↦ ?_)
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg (sq_nonneg _),
            ← sq_abs, ← Real.rpow_natCast |σ_loc2 s ω| 2, Nat.cast_ofNat,
            ← Real.rpow_mul (abs_nonneg _), show (2 : ℝ) * (p / 2) = p by ring]
          by_cases hs : s ∈ Set.Ioc t₀ t
          · have hsT : s ∈ Set.Ioc t₀ T := ⟨hs.1, hs.2.trans htT.2⟩
            have hs_icc : s ∈ Set.Icc t₀ T := ⟨hs.1.le, hs.2.trans htT.2⟩
            have hσ2_eq : σ_loc2 s ω = σ s ω - max (-|B s ω|) (min (|B s ω|) (σ s ω)) := by
              dsimp [σ_loc2, σ_loc, σ_loc1, Pi.sub_apply]; simp [hs.1, hs.2]
            rw [hσ2_eq, ← Real.mul_rpow hK_σ (hM₀_nn s ω)]
            refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
            rw [heqω s hs_icc]
            exact abs_sub_clamp_le (mul_nonneg hK_σ (hnnω s hs_icc)) (hσ_bω s hsT)
          · have hσ2_eq : σ_loc2 s ω = 0 := by
              dsimp [σ_loc2, σ_loc, σ_loc1, Pi.sub_apply]
              have hnot : ¬ (t₀ < s ∧ s ≤ t) := fun h ↦ hs h
              simp [hnot]
            rw [hσ2_eq, abs_zero, Real.zero_rpow hp0.ne']
            exact mul_nonneg (Real.rpow_nonneg hK_σ _) (Real.rpow_nonneg (hM₀_nn s ω) _)
        calc Q₂ ω = |∫ s in Set.Ioc t₀ t, (σ_loc2 s ω) ^ 2 ∂nnvolume| ^ (p / 2) := by
              dsimp [Q₂]; rw [hIoc_eq, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
          _ ≤ ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) *
                ∫ s in Set.Ioc t₀ t, |(σ_loc2 s ω) ^ 2| ^ (p / 2) ∂nnvolume :=
              rpow_integral_Ioc_le ht.1 hp2_ge hσ2_sq_Ioc.aestronglyMeasurable hpow_int_Ioc
          _ ≤ ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) *
                ∫ s in Set.Ioc t₀ t, (K_σ ^ p * M₀ s ω ^ p) ∂nnvolume := by
              refine mul_le_mul_of_nonneg_left
                (setIntegral_mono_ae_restrict hpow_int_Ioc hKM₀_int_Ioc (.of_forall fun s ↦ ?_))
                (Real.rpow_nonneg hdt_nn _)
              dsimp only
              rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.rpow_natCast |σ_loc2 s ω| 2,
                Nat.cast_ofNat, ← Real.rpow_mul (abs_nonneg _), show (2 : ℝ) * (p / 2) = p by ring]
              by_cases hs : s ∈ Set.Ioc t₀ t
              · have hsT : s ∈ Set.Ioc t₀ T := ⟨hs.1, hs.2.trans htT.2⟩
                have hs_icc : s ∈ Set.Icc t₀ T := ⟨hs.1.le, hs.2.trans htT.2⟩
                have hσ2_eq : σ_loc2 s ω = σ s ω - max (-|B s ω|) (min (|B s ω|) (σ s ω)) := by
                  dsimp [σ_loc2, σ_loc, σ_loc1, Pi.sub_apply]; simp [hs.1, hs.2]
                rw [hσ2_eq, ← Real.mul_rpow hK_σ (hM₀_nn s ω)]
                refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
                rw [heqω s hs_icc]
                exact abs_sub_clamp_le (mul_nonneg hK_σ (hnnω s hs_icc)) (hσ_bω s hsT)
              · have hσ2_eq : σ_loc2 s ω = 0 := by
                  dsimp [σ_loc2, σ_loc, σ_loc1, Pi.sub_apply]
                  have hnot : ¬ (t₀ < s ∧ s ≤ t) := fun h ↦ hs h
                  simp [hnot]
                rw [hσ2_eq, abs_zero, Real.zero_rpow hp0.ne']
                exact mul_nonneg (Real.rpow_nonneg hK_σ _) (Real.rpow_nonneg (hM₀_nn s ω) _)
      have hrhs₄_int : Integrable (fun ω ↦
          ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) *
            ∫ s in Set.Ioc t₀ t, (K_σ ^ p * M₀ s ω ^ p) ∂nnvolume) P :=
        hprod_M.1.integral_prod_right.const_mul _
      have hQ₂_int : Integrable Q₂ P := by
        refine hrhs₄_int.mono' hQ₂_meas ?_
        filter_upwards [hpt_Q₂] with ω hω
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)]
        exact hω
      have hT₄_lp := hW.memLp_sSup_abs_itoIntegral_ofReal hc hσ_loc2_bi t hp hQ₂_int
      have hT₄_int : Integrable (fun ω ↦ T₄ ω ^ p) P := by
        refine (hT₄_lp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).congr ?_
        filter_upwards [hW.ae_continuous_itoIntegral hc hσ_loc2_bi] with ω hcI
        have hnn : 0 ≤ T₄ ω :=
          (abs_nonneg _).trans (le_csSup (isCompact_Icc.image hcI.abs).bddAbove
            ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
        rw [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg hnn]
      refine ⟨hT₄_int, ?_⟩
      calc ∫ ω, T₄ ω ^ p ∂P
          ≤ brownianBdgConst p * ∫ ω, Q₂ ω ∂P :=
            hW.integral_rpow_sSup_abs_itoIntegral_le hc hσ_loc2_bi t hp hQ₂_int
        _ ≤ brownianBdgConst p *
              ∫ ω, ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) *
                ∫ s in Set.Ioc t₀ t, (K_σ ^ p * M₀ s ω ^ p) ∂nnvolume ∂P :=
            mul_le_mul_of_nonneg_left (integral_mono_ae hQ₂_int hrhs₄_int hpt_Q₂) hbdg_pos.le
        _ ≤ brownianBdgConst p * ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p *
              ∫ u in Set.Ioc t₀ t, φ u ∂nnvolume := by
            rw [integral_const_mul, ← mul_assoc]
            calc brownianBdgConst p * ((t : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) *
                    ∫ ω, (∫ s in Set.Ioc t₀ t, (K_σ ^ p * M₀ s ω ^ p) ∂nnvolume) ∂P
                ≤ brownianBdgConst p * ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) *
                    ∫ u in Set.Ioc t₀ t, (K_σ ^ p * φ u) ∂nnvolume :=
                  mul_le_mul
                    (mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow hdt_nn hdt_le_dT (sub_nonneg.mpr hp2_ge)) hbdg_pos.le)
                    hprod_M.2
                    (integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
                      mul_nonneg (Real.rpow_nonneg hK_σ _) (Real.rpow_nonneg (hM₀_nn _ _) _))
                    (mul_nonneg hbdg_pos.le (Real.rpow_nonneg hdT_nn _))
              _ = brownianBdgConst p * ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p *
                    ∫ u in Set.Ioc t₀ t, φ u ∂nnvolume := by
                  rw [integral_const_mul, ← mul_assoc]
    -- Combine the 5 nonnegative terms via `rpow_add5_le`
    have hpt_sum5 : ∀ᵐ ω ∂P, M t ω ^ p ≤
        (5 : ℝ) ^ (p - 1) * (T₁ ω ^ p + T₂ ω ^ p + T₃ ω ^ p + T₄ ω ^ p) := by
      filter_upwards [hae_M_le, hM_nonneg, hM_mono_ae,
        hW.ae_continuous_itoIntegral hc hσ_loc1_bi,
        hW.ae_continuous_itoIntegral hc hσ_loc2_bi] with ω ⟨hMnn, hMle⟩ hnnω _ hcI1 hcI2
      have hT₁_nn : 0 ≤ T₁ ω := integral_nonneg fun _ ↦ abs_nonneg _
      have hT₂_nn : 0 ≤ T₂ ω :=
        setIntegral_nonneg measurableSet_Ioc fun u hu ↦
          mul_nonneg hK_μ (hnnω u ⟨hu.1.le, hu.2.trans htT.2⟩)
      have hT₃_nn : 0 ≤ T₃ ω :=
        (abs_nonneg _).trans (le_csSup (isCompact_Icc.image hcI1.abs).bddAbove
          ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
      have hT₄_nn : 0 ≤ T₄ ω :=
        (abs_nonneg _).trans (le_csSup (isCompact_Icc.image hcI2.abs).bddAbove
          ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
      have h5 := rpow_add5_le hT₁_nn hT₂_nn hT₃_nn hT₄_nn le_rfl hp1
      rw [Real.zero_rpow hp0.ne', add_zero, add_zero] at h5
      rw [add_zero] at hMle
      exact (Real.rpow_le_rpow hMnn hMle hp0.le).trans h5
    have hsum4_int : Integrable (fun ω ↦
        (5 : ℝ) ^ (p - 1) * (T₁ ω ^ p + T₂ ω ^ p + T₃ ω ^ p + T₄ ω ^ p)) P :=
      (((hT₁_pow_bound.1.add hT₂_pow_bound.1).add hT₃_pow_bound.1).add hT₄_pow_bound.1).const_mul _
    calc φ t
        ≤ ∫ ω, (5 : ℝ) ^ (p - 1) * (T₁ ω ^ p + T₂ ω ^ p + T₃ ω ^ p + T₄ ω ^ p) ∂P :=
          integral_mono_ae (hMt_pow_int t htT) hsum4_int hpt_sum5
      _ = (5 : ℝ) ^ (p - 1) *
            ((∫ ω, T₁ ω ^ p ∂P) + (∫ ω, T₂ ω ^ p ∂P) +
             (∫ ω, T₃ ω ^ p ∂P) + (∫ ω, T₄ ω ^ p ∂P)) := by
          rw [integral_const_mul]
          congr 1
          have hi12 : (∫ ω, T₁ ω ^ p + T₂ ω ^ p ∂P) =
              (∫ ω, T₁ ω ^ p ∂P) + ∫ ω, T₂ ω ^ p ∂P :=
            integral_add hT₁_pow_bound.1 hT₂_pow_bound.1
          have hi123 : (∫ ω, (T₁ ω ^ p + T₂ ω ^ p) + T₃ ω ^ p ∂P) =
              (∫ ω, T₁ ω ^ p + T₂ ω ^ p ∂P) + ∫ ω, T₃ ω ^ p ∂P :=
            integral_add (hT₁_pow_bound.1.add hT₂_pow_bound.1) hT₃_pow_bound.1
          have hi1234 : (∫ ω, ((T₁ ω ^ p + T₂ ω ^ p) + T₃ ω ^ p) + T₄ ω ^ p ∂P) =
              (∫ ω, (T₁ ω ^ p + T₂ ω ^ p) + T₃ ω ^ p ∂P) + ∫ ω, T₄ ω ^ p ∂P :=
            integral_add ((hT₁_pow_bound.1.add hT₂_pow_bound.1).add hT₃_pow_bound.1)
              hT₄_pow_bound.1
          linarith
      _ ≤ (5 : ℝ) ^ (p - 1) *
            (((t_target : ℝ) - (t₀ : ℝ)) ^ (p - 1) * C_μ t_target +
             ((T : ℝ) - (t₀ : ℝ)) ^ (p - 1) * K_μ ^ p * ∫ u in Set.Ioc t₀ t, φ u ∂nnvolume +
             brownianBdgConst p * ((t_target : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * C_σ t_target +
             brownianBdgConst p * ((T : ℝ) - (t₀ : ℝ)) ^ (p / 2 - 1) * K_σ ^ p *
               ∫ u in Set.Ioc t₀ t, φ u ∂nnvolume) := by
          refine mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add (add_le_add ?_ hT₂_pow_bound.2) ?_) hT₄_pow_bound.2)
            (by positivity)
          · exact hT₁_pow_bound.2.trans (mul_le_mul
              (Real.rpow_le_rpow hdt_nn hdt_le_ttarg (sub_nonneg.mpr hp1))
              (hC_μ_mono htT ht_target ht.2) (hC_μ_nn t htT)
              (Real.rpow_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht_target.1)) _))
          · exact hT₃_pow_bound.2.trans (mul_le_mul
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hdt_nn hdt_le_ttarg (sub_nonneg.mpr hp2_ge)) hbdg_pos.le)
              (hC_σ_mono htT ht_target ht.2) (hC_σ_nn t htT)
              (mul_nonneg hbdg_pos.le
                (Real.rpow_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht_target.1)) _)))
      _ = δ_target + K_gron * ∫ u in Set.Ioc t₀ t, φ u ∂nnvolume := by
          dsimp [δ_target, K_gron]; ring
  exact integral_Ioc_le_mul_exp_of_monotoneOn (δ := ⟨δ_target, hδ_target_nn⟩)
    (K := ⟨K_gron, hK_gron_nn⟩) ht_target.1 hδ_target_nn hK_gron_nn
    (hφ_mono.mono (Set.Icc_subset_Icc_right ht_target.2))
    hgron_step t_target ⟨ht_target.1, le_rfl⟩

end LinearItoGronwall

end Papers.arxiv_2411_15930

end
end
