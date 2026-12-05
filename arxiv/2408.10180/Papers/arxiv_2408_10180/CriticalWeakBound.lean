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

public import Papers.arxiv_2408_10180.FractionalSemigroup

import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Critical-Order Constant and Weak-$L^{pq/(p - 1)}$ Tail Bound for the RL Integral

Defines the exact constant $C(p, q)$ and weak-type interpolation factor $W(p, q)$ governing the
critical-order left-sided Riemann–Liouville fractional integral $J_{t_0, t}^{1/p}$ on
Bochner–Lebesgue spaces ($1 < p < \infty$), and proves the off-diagonal weak-$L^{pq/(p - 1)}$ tail
estimate on $(t_0, t_1)$ via a real-interpolation cutoff splitting into a Hölder far-part estimate
and a Young-convolution near-part estimate.

## Main declarations

- `Papers.«arxiv-2408.10180».criticalRLConst`,
  `Papers.«arxiv-2408.10180».criticalRLConst_one_right`,
  `Papers.«arxiv-2408.10180».criticalRLConst_pos`: the exact constant
  $$C(p, q) = \frac{2 p^{(p + p/q - 1/q)/(p + q - 1)}
    (q - 1)^{(q - 1)(1 - 1/p)/(p + q - 1)}}{\Gamma(1/p)},$$
  its evaluation at $q = 1$, and its strict positivity for $p > 1$, $q \ge 1$.
- `Papers.«arxiv-2408.10180».criticalRLWeakFactor`,
  `Papers.«arxiv-2408.10180».criticalRLWeakFactor_pos`,
  `Papers.«arxiv-2408.10180».p_rpow_inv_mul_criticalRLWeakFactor`: the weak-type interpolation
  factor $W(p, q)$, its strict positivity for $p > 1$, $q > 1$, and the algebraic identity
  $p^{1/q} W(p, q) = C(p, q)$.
- `Papers.«arxiv-2408.10180».measure_lt_enorm_riemannLiouvilleIntegral_inv_le`: off-diagonal
  weak-$L^{pq/(p - 1)}$ tail bound for $J_{t_0, t}^{1/p}$ on $L^{pq/(p + q - 1)}(t_0, t_1; X)$.

## Source correspondence

* `main.tex` (Section 5, `\label{HL01}`, `\label{neweq0-1}`,
  `\label{neweq00}`, `\label{neweq1}`, `\label{neweq2}`, lines 538–562):
  - `Papers.«arxiv-2408.10180».criticalRLConst`,
    `Papers.«arxiv-2408.10180».criticalRLConst_one_right`,
    `Papers.«arxiv-2408.10180».criticalRLConst_pos`,
    `Papers.«arxiv-2408.10180».criticalRLWeakFactor`,
    `Papers.«arxiv-2408.10180».criticalRLWeakFactor_pos`,
    `Papers.«arxiv-2408.10180».p_rpow_inv_mul_criticalRLWeakFactor`,
    `Papers.«arxiv-2408.10180».measure_lt_enorm_riemannLiouvilleIntegral_inv_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_10180

open Filter MeasureTheory Set
open scoped Convolution ENNReal NNReal Topology

/-! ### Exact Constant $C(p, q)$ and Exponent Relations -/

section CriticalConstant

/-- Exact constant
$$C(p, q) = \frac{2 p^{(p + p/q - 1/q)/(p + q - 1)}
  (q - 1)^{(q - 1)(1 - 1/p)/(p + q - 1)}}{\Gamma(1/p)}$$
governing the critical Riemann–Liouville inequality
$\|J_{t_0, t}^{1/p} f\|_{L^q(t_0, t_1; X)} \le C(p, q)(t_1 - t_0)^{1/q} \|f\|_{L^p(t_0, t_1; X)}$
for $p > 1$ and $q \ge 1$. -/
noncomputable def criticalRLConst (p q : ℝ) : ℝ :=
  2 * p ^ ((p + p / q - 1 / q) / (p + q - 1)) *
    (q - 1) ^ ((q - 1) * (1 - 1 / p) / (p + q - 1)) / Real.Gamma (1 / p)

/-- Definitional unfolding of `criticalRLConst`. -/
lemma criticalRLConst_def (p q : ℝ) :
    criticalRLConst p q =
      2 * p ^ ((p + p / q - 1 / q) / (p + q - 1)) *
        (q - 1) ^ ((q - 1) * (1 - 1 / p) / (p + q - 1)) / Real.Gamma (1 / p) := by
  rw [criticalRLConst]

/-- At $q = 1$ and for $p \ne 0$, $(q - 1)^{(q - 1)(1 - 1/p)/(p + q - 1)} = 0^0 = 1$, so
$C(p, 1) = 2 p^{2 - 1/p} / \Gamma(1/p)$. -/
theorem criticalRLConst_one_right {p : ℝ} (hp : p ≠ 0) :
    criticalRLConst p 1 = 2 * p ^ (2 - 1 / p) / Real.Gamma (1 / p) := by
  rw [criticalRLConst_def, sub_self, zero_mul, zero_div, Real.rpow_zero, mul_one]
  congr 3
  field_simp [hp]
  ring

/-- For $p > 1$ and $q \ge 1$, the critical constant $C(p, q)$ is strictly positive. -/
theorem criticalRLConst_pos {p q : ℝ} (hp : 1 < p) (hq : 1 ≤ q) :
    0 < criticalRLConst p q := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hG : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos (one_div_pos.mpr hp0)
  rcases eq_or_lt_of_le hq with rfl | hq1
  · rw [criticalRLConst_one_right hp0.ne']
    positivity
  · rw [criticalRLConst_def]
    have hq0 : 0 < q - 1 := sub_pos.mpr hq1
    positivity

/-- Weak-type interpolation factor
$$W(p, q) = \frac{2 p^{(p - 1)/(p + q - 1)}
  (q - 1)^{(q - 1)(1 - 1/p)/(p + q - 1)}}{\Gamma(1/p)}$$
appearing in the critical weak-$L^{pq/(p - 1)}$ tail estimate and satisfying
$p^{1/q} W(p, q) = C(p, q)$. -/
noncomputable def criticalRLWeakFactor (p q : ℝ) : ℝ :=
  2 * p ^ ((p - 1) / (p + q - 1)) *
    (q - 1) ^ ((q - 1) * (1 - 1 / p) / (p + q - 1)) / Real.Gamma (1 / p)

/-- Definitional unfolding of `criticalRLWeakFactor`. -/
lemma criticalRLWeakFactor_def (p q : ℝ) :
    criticalRLWeakFactor p q =
      2 * p ^ ((p - 1) / (p + q - 1)) *
        (q - 1) ^ ((q - 1) * (1 - 1 / p) / (p + q - 1)) / Real.Gamma (1 / p) := by
  rw [criticalRLWeakFactor]

/-- For $p > 1$ and $q > 1$, the weak-type interpolation factor $W(p, q)$ is strictly positive. -/
theorem criticalRLWeakFactor_pos {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    0 < criticalRLWeakFactor p q := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q - 1 := sub_pos.mpr hq
  have hG : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos (one_div_pos.mpr hp0)
  rw [criticalRLWeakFactor]
  positivity

/-- For $p > 1$ and $q > 1$, multiplying `criticalRLWeakFactor p q` by $p^{1/q}$ recovers the exact
critical constant `criticalRLConst p q`. -/
theorem p_rpow_inv_mul_criticalRLWeakFactor {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    p ^ (1 / q) * criticalRLWeakFactor p q = criticalRLConst p q := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpq : 0 < p + q - 1 := by linarith
  rw [criticalRLWeakFactor, criticalRLConst_def]
  have hexp : 1 / q + (p - 1) / (p + q - 1) = (p + p / q - 1 / q) / (p + q - 1) := by
    field_simp [hq0.ne', hpq.ne']
    ring
  calc p ^ (1 / q) * (2 * p ^ ((p - 1) / (p + q - 1)) *
        (q - 1) ^ ((q - 1) * (1 - 1 / p) / (p + q - 1)) / Real.Gamma (1 / p))
      = 2 * (p ^ (1 / q) * p ^ ((p - 1) / (p + q - 1))) *
          (q - 1) ^ ((q - 1) * (1 - 1 / p) / (p + q - 1)) / Real.Gamma (1 / p) := by ring
    _ = 2 * p ^ ((p + p / q - 1 / q) / (p + q - 1)) *
          (q - 1) ^ ((q - 1) * (1 - 1 / p) / (p + q - 1)) / Real.Gamma (1 / p) := by
        rw [← Real.rpow_add hp0, hexp]

private lemma weak_cutoff_algebra {p q N lam : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hN : 0 < N) (hlam : 0 < lam) :
    let r := p * q / (p + q - 1)
    let s := p * q / (p - 1)
    let δ := (2 * (q - 1) ^ ((r - 1) / r) * N / (Real.Gamma (1 / p) * lam)) ^ s
    (2 * p * δ ^ (1 / p) * N / (Real.Gamma (1 / p) * lam)) ^ r =
      (criticalRLWeakFactor p q * N / lam) ^ s := by
  intro r s δ
  have ⟨hp0, hp1, hq0, hq1, hpq⟩ :
      0 < p ∧ 0 < p - 1 ∧ 0 < q ∧ 0 < q - 1 ∧ 0 < p + q - 1 :=
    ⟨zero_lt_one.trans hp, sub_pos.mpr hp, zero_lt_one.trans hq, sub_pos.mpr hq, by linarith⟩
  have hG : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos (one_div_pos.mpr hp0)
  let A := 2 * N / (Real.Gamma (1 / p) * lam)
  have hA : 0 < A := by positivity
  have hbase_δ : 0 < (q - 1) ^ ((r - 1) / r) * A := by positivity
  have hδ_pow : δ ^ (1 / p) =
      (q - 1) ^ ((r - 1) / r * (s / p)) * A ^ (s / p) := by
    have h1 : 2 * (q - 1) ^ ((r - 1) / r) * N / (Real.Gamma (1 / p) * lam) =
        (q - 1) ^ ((r - 1) / r) * A := by dsimp [A]; ring
    dsimp only [δ]
    rw [h1, ← Real.rpow_mul hbase_δ.le, show s * (1 / p) = s / p by ring,
      Real.mul_rpow (by positivity) hA.le, ← Real.rpow_mul hq1.le]
  have h_lhs_eq : 2 * p * δ ^ (1 / p) * N / (Real.Gamma (1 / p) * lam) =
      p * (q - 1) ^ ((r - 1) / r * (s / p)) * A ^ (1 + s / p) := by
    rw [hδ_pow, Real.rpow_add hA, Real.rpow_one]
    dsimp [A]
    ring
  have hexp_A : (1 + s / p) * r = s := by
    dsimp [r, s]
    field_simp [hp0.ne', hp1.ne', hpq.ne']
    ring
  have hexp_p : r = (p - 1) / (p + q - 1) * s := by
    dsimp [r, s]
    field_simp [hp0.ne', hp1.ne', hpq.ne']
  have hexp_q : (r - 1) / r * (s / p) * r = (q - 1) * (1 - 1 / p) / (p + q - 1) * s := by
    dsimp [r, s]
    field_simp [hp0.ne', hq0.ne', hp1.ne', hpq.ne']
    ring
  rw [h_lhs_eq, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hp0.le (by positivity), ← Real.rpow_mul hq1.le, ← Real.rpow_mul hA.le,
    hexp_A, hexp_q, hexp_p, Real.rpow_mul hp0.le, Real.rpow_mul hq1.le,
    ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) hA.le]
  congr 1
  rw [criticalRLWeakFactor]
  dsimp [A]
  ring

end CriticalConstant

/-! ### Off-Diagonal Weak-$L^{pq/(p - 1)}$ Tail Bound -/

section CriticalWeakBound

private lemma lintegral_far_riemannLiouville_inv_le
    {X : Type*} [NormedAddCommGroup X] {p q t₀ t₁ x δ : ℝ} {f : ℝ → X}
    (hp : 1 < p) (hq : 1 < q) (hδ : 0 < δ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo t₀ t₁))) :
    ∫⁻ u in Ioo t₀ t₁ ∩ Iic (x - δ),
        ENNReal.ofReal ((x - u) ^ (1 / p - 1) / Real.Gamma (1 / p)) * ‖f u‖ₑ ≤
      ENNReal.ofReal ((q - 1) ^ ((p * q / (p + q - 1) - 1) / (p * q / (p + q - 1))) *
          δ ^ (-1 / (p * q / (p - 1))) / Real.Gamma (1 / p)) *
        eLpNorm f (ENNReal.ofReal (p * q / (p + q - 1))) (volume.restrict (Ioo t₀ t₁)) := by
  set r := p * q / (p + q - 1)
  set s := p * q / (p - 1)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpq : 0 < p + q - 1 := by linarith
  have hr_pos : 0 < r := div_pos (mul_pos hp0 hq0) hpq
  set r' := p * q / ((p - 1) * (q - 1))
  have hr'_pos : 0 < r' := div_pos (mul_pos hp0 hq0) (mul_pos hp1 hq1)
  have hconj : Real.HolderConjugate r' r := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · dsimp only [r']; rw [one_lt_div (mul_pos hp1 hq1)]; nlinarith
    · dsimp only [r, r']; field_simp [hp0.ne', hq0.ne', hp1.ne', hq1.ne', hpq.ne']; ring
  have hG : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos (one_div_pos.mpr hp0)
  let k : ℝ → ℝ≥0∞ := (Iic (x - δ)).indicator fun u ↦ ENNReal.ofReal ((x - u) ^ (1 / p - 1))
  have hk_meas : Measurable k :=
    (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).pow_const _)).indicator
      measurableSet_Iic
  have hlhs : ∫⁻ u in Ioo t₀ t₁ ∩ Iic (x - δ),
        ENNReal.ofReal ((x - u) ^ (1 / p - 1) / Real.Gamma (1 / p)) * ‖f u‖ₑ =
      ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ *
        ∫⁻ u in Ioo t₀ t₁, k u * ‖f u‖ₑ := by
    have h1 : ∫⁻ u in Ioo t₀ t₁, k u * ‖f u‖ₑ =
        ∫⁻ u in Ioo t₀ t₁ ∩ Iic (x - δ), ENNReal.ofReal ((x - u) ^ (1 / p - 1)) * ‖f u‖ₑ := by
      have hind : (fun u ↦ k u * ‖f u‖ₑ) =
          (Iic (x - δ)).indicator fun u ↦ ENNReal.ofReal ((x - u) ^ (1 / p - 1)) * ‖f u‖ₑ := by
        ext u; by_cases hu : u ∈ Iic (x - δ) <;> simp [k, hu]
      rw [hind, lintegral_indicator measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic, inter_comm]
    have hmeas_prod : AEMeasurable
        (fun u ↦ ENNReal.ofReal ((x - u) ^ (1 / p - 1)) * ‖f u‖ₑ)
        (volume.restrict (Ioo t₀ t₁ ∩ Iic (x - δ))) :=
      ((ENNReal.measurable_ofReal.comp
        ((measurable_const.sub measurable_id).pow_const _)).aemeasurable).mul
        (hf.mono_set inter_subset_left).eNorm
    rw [h1, ← lintegral_const_mul'' _ hmeas_prod]
    refine setLIntegral_congr_fun (measurableSet_Ioo.inter measurableSet_Iic) fun u _ ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hG.le), inv_mul_eq_div]
  have hholder : ∫⁻ u in Ioo t₀ t₁, k u * ‖f u‖ₑ ≤
      (∫⁻ u in Ioo t₀ t₁, k u ^ r') ^ (1 / r') * (∫⁻ u in Ioo t₀ t₁, ‖f u‖ₑ ^ r) ^ (1 / r) := by
    simpa only [Pi.mul_apply] using ENNReal.lintegral_mul_le_Lp_mul_Lq
      (volume.restrict (Ioo t₀ t₁)) hconj hk_meas.aemeasurable hf.eNorm
  have hf_lp : (∫⁻ u in Ioo t₀ t₁, ‖f u‖ₑ ^ r) ^ (1 / r) =
      eLpNorm f (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr_pos).ne'
      ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hr_pos.le]
  have hk_int : ∫⁻ u in Ioo t₀ t₁, k u ^ r' ≤
      ENNReal.ofReal ((q - 1) * δ ^ (-1 / (q - 1))) := by
    have hle_vol : ∫⁻ u in Ioo t₀ t₁, k u ^ r' ≤ ∫⁻ u, k u ^ r' ∂volume :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    let κ := (1 / p - 1) * r'
    have hκ : κ = -q / (q - 1) := by
      dsimp only [κ, r']; field_simp [hp0.ne', hp1.ne', hq1.ne']; ring
    have hκ_lt : κ < -1 := by rw [hκ, div_lt_iff₀ hq1]; linarith
    let g : ℝ → ℝ≥0∞ := (Ioi δ).indicator fun w ↦ ENNReal.ofReal (w ^ κ)
    have hvol_eq : ∫⁻ u, k u ^ r' ∂volume = ∫⁻ w in Ioi δ, ENNReal.ofReal (w ^ κ) := by
      have hk_pow : (fun u ↦ k u ^ r') =
          (Iic (x - δ)).indicator fun u ↦ ENNReal.ofReal ((x - u) ^ κ) := by
        ext u
        by_cases hu : u ∈ Iic (x - δ)
        · have hxu : 0 < x - u := by linarith [mem_Iic.mp hu]
          simp [k, κ, indicator_of_mem hu,
            ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hxu _), ← Real.rpow_mul hxu.le]
        · simp [k, indicator_of_notMem hu, ENNReal.zero_rpow_of_pos hr'_pos]
      rw [hk_pow, lintegral_indicator measurableSet_Iic, ← setLIntegral_congr Iio_ae_eq_Iic,
        ← lintegral_indicator measurableSet_Iio]
      have hsub : (Iio (x - δ)).indicator (fun u ↦ ENNReal.ofReal ((x - u) ^ κ)) =
          fun u ↦ g (x - u) := by
        ext u
        have hmem : u ∈ Iio (x - δ) ↔ x - u ∈ Ioi δ := by
          simp only [mem_Iio, mem_Ioi]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        by_cases hu : u ∈ Iio (x - δ)
        · simp [g, indicator_of_mem hu, indicator_of_mem (hmem.mp hu)]
        · simp [g, indicator_of_notMem hu, indicator_of_notMem (mt hmem.mpr hu)]
      rw [hsub, lintegral_sub_left_eq_self g x, lintegral_indicator measurableSet_Ioi]
    refine hle_vol.trans ?_
    rw [hvol_eq, TauCeti.lintegral_ofReal_rpow_Ioi_of_lt hκ_lt hδ]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    have hκ1 : κ + 1 = -1 / (q - 1) := by rw [hκ]; field_simp [hq1.ne']; ring
    rw [hκ1]
    field_simp [hq1.ne']
  have hk_rpow : (∫⁻ u in Ioo t₀ t₁, k u ^ r') ^ (1 / r') ≤
      ENNReal.ofReal ((q - 1) ^ ((r - 1) / r) * δ ^ (-1 / s)) := by
    refine (ENNReal.rpow_le_rpow hk_int (by positivity)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow hq1.le (by positivity),
      ← Real.rpow_mul hδ.le]
    have h1 : 1 / r' = (r - 1) / r := by
      dsimp only [r, r']; field_simp [hp0.ne', hq0.ne', hp1.ne', hq1.ne', hpq.ne']; ring
    have h2 : -1 / (q - 1) * ((r - 1) / r) = -1 / s := by
      dsimp only [r, s]; field_simp [hp0.ne', hq0.ne', hp1.ne', hq1.ne', hpq.ne']; ring
    rw [h1, h2]
  rw [hlhs]
  calc ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ * ∫⁻ u in Ioo t₀ t₁, k u * ‖f u‖ₑ
      ≤ ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ *
          ((∫⁻ u in Ioo t₀ t₁, k u ^ r') ^ (1 / r') *
            (∫⁻ u in Ioo t₀ t₁, ‖f u‖ₑ ^ r) ^ (1 / r)) := by
        gcongr
    _ ≤ ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ *
          (ENNReal.ofReal ((q - 1) ^ ((r - 1) / r) * δ ^ (-1 / s)) *
            eLpNorm f (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁))) := by
        rw [hf_lp]; gcongr
    _ = ENNReal.ofReal ((q - 1) ^ ((r - 1) / r) * δ ^ (-1 / s) / Real.Gamma (1 / p)) *
          eLpNorm f (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hG.le), inv_mul_eq_div]

private lemma eLpNorm_nearKernel_one {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ) :
    eLpNorm
        ((Ioo (0 : ℝ) δ).indicator fun w ↦
          ENNReal.ofReal (w ^ (1 / p - 1) / Real.Gamma (1 / p)))
        1 volume =
      ENNReal.ofReal (p * δ ^ (1 / p) / Real.Gamma (1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hG : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos (one_div_pos.mpr hp0)
  let K : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) δ).indicator fun w ↦
    ENNReal.ofReal (w ^ (1 / p - 1) / Real.Gamma (1 / p))
  have hK_meas : Measurable K :=
    (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).div_const _)).indicator
      measurableSet_Ioo
  change eLpNorm K 1 volume = _
  rw [eLpNorm_one_eq_lintegral_eNorm hK_meas.aestronglyMeasurable]
  simp_rw [eNorm_eq_self]
  rw [lintegral_indicator measurableSet_Ioo]
  have hcongr : ∫⁻ w in Ioo (0 : ℝ) δ, ENNReal.ofReal (w ^ (1 / p - 1) / Real.Gamma (1 / p)) =
      ENNReal.ofReal (Real.Gamma (1 / p))⁻¹ *
        ∫⁻ w in Ioo (0 : ℝ) δ, ENNReal.ofReal (w ^ (1 / p - 1)) := by
    rw [← lintegral_const_mul'' _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun w _ ↦ ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hG.le), inv_mul_eq_div]
  have hexp : (-1 : ℝ) < 1 / p - 1 := by linarith [one_div_pos.mpr hp0]
  rw [hcongr, TauCeti.lintegral_ofReal_rpow_Ioo hexp hδ.le,
    sub_add_cancel, ← ENNReal.ofReal_mul (inv_nonneg.mpr hG.le)]
  congr 1
  field_simp [hp0.ne', hG.ne']

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Weak-$L^{pq/(p - 1)}$ tail estimate for the critical Riemann–Liouville fractional integral: for
$p > 1$, $q > 1$, $\lambda > 0$, and $f \in L^{pq/(p + q - 1)}(t_0, t_1; X)$,
$$\mathrm{volume}\{x \in (t_0, t_1) \mid \lambda < \|J_{t_0, t}^{1/p} f(x)\|_\mathrm{e}\} \le
\left(\frac{2 p^{(p - 1)/(p + q - 1)} (q - 1)^{(q - 1)(1 - 1/p)/(p + q - 1)}}{\Gamma(1/p) \lambda}
  \|f\|_{L^{pq/(p + q - 1)}(t_0, t_1; X)}\right)^{pq/(p - 1)}.$$ -/
theorem measure_lt_enorm_riemannLiouvilleIntegral_inv_le {p q t₀ t₁ lam : ℝ} {f : ℝ → X}
    (hp : 1 < p) (hq : 1 < q) (hlam : 0 < lam)
    (hf : MemLp f (ENNReal.ofReal (p * q / (p + q - 1))) (volume.restrict (Ioo t₀ t₁))) :
    (volume.restrict (Ioo t₀ t₁))
        {x | ENNReal.ofReal lam < ‖riemannLiouvilleIntegral (1 / p) t₀ f x‖ₑ} ≤
      ENNReal.ofReal (((2 * p ^ ((p - 1) / (p + q - 1)) *
        (q - 1) ^ ((q - 1) * (1 - 1 / p) / (p + q - 1)) / Real.Gamma (1 / p)) *
          (eLpNorm f (ENNReal.ofReal (p * q / (p + q - 1)))
            (volume.restrict (Ioo t₀ t₁))).toReal / lam) ^ (p * q / (p - 1))) := by
  set r := p * q / (p + q - 1)
  set s := p * q / (p - 1)
  set μ := volume.restrict (Ioo t₀ t₁)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpq : 0 < p + q - 1 := by linarith
  have hr1 : 1 < r := by dsimp [r]; rw [one_lt_div hpq]; nlinarith
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hs_pos : 0 < s := div_pos (mul_pos hp0 hq0) hp1
  have hG : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos (one_div_pos.mpr hp0)
  set N := (eLpNorm f (ENNReal.ofReal r) μ).toReal
  have hN_nn : 0 ≤ N := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le hN_nn with hN0 | hN_pos
  · have he0 : eLpNorm f (ENNReal.ofReal r) μ = 0 := by
      have h := (ENNReal.toReal_eq_zero_iff _).mp hN0.symm
      exact h.resolve_right hf.eLpNorm_ne_top
    have hf0 : f =ᵐ[μ] 0 :=
      (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hr_pos).ne').mp he0
    have hJ0 : riemannLiouvilleIntegral (1 / p) t₀ f =ᵐ[μ] 0 :=
      (riemannLiouvilleIntegral_ae_eq_of_ae_eq hf0).trans
        (EventuallyEq.of_eq (funext (riemannLiouvilleIntegral_zero (1 / p) t₀)))
    have hmeas0 : μ {x | ENNReal.ofReal lam < ‖riemannLiouvilleIntegral (1 / p) t₀ f x‖ₑ} = 0 := by
      have hcongr : ({x | ENNReal.ofReal lam <
          ‖riemannLiouvilleIntegral (1 / p) t₀ f x‖ₑ} : Set ℝ) =ᵐ[μ] (∅ : Set ℝ) :=
        hJ0.mono fun x hx ↦ by
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          rw [hx, Pi.zero_apply, eNorm_zero]
          exact bot_le
      rw [measure_congr hcongr, measure_empty]
    rw [hmeas0]; exact bot_le
  set δ := (2 * (q - 1) ^ ((r - 1) / r) * N / (Real.Gamma (1 / p) * lam)) ^ s
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) s
  have hδ_inv : δ ^ (-1 / s) =
      (Real.Gamma (1 / p) * lam) / (2 * (q - 1) ^ ((r - 1) / r) * N) := by
    dsimp only [δ]
    rw [← Real.rpow_mul (by positivity), show s * (-1 / s) = -1 by field_simp [hs_pos.ne'],
      Real.rpow_neg_one, inv_div]
  have hfar_const : (q - 1) ^ ((r - 1) / r) * δ ^ (-1 / s) / Real.Gamma (1 / p) * N = lam / 2 := by
    rw [hδ_inv]
    have hqr_ne : (q - 1) ^ ((r - 1) / r) ≠ 0 := (Real.rpow_pos_of_pos hq1 _).ne'
    field_simp [hG.ne', hN_pos.ne', hqr_ne]
  let g : ℝ → ℝ≥0∞ := (Ioo t₀ t₁).indicator fun u ↦ ‖f u‖ₑ
  let K : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) δ).indicator fun w ↦
    ENNReal.ofReal (w ^ (1 / p - 1) / Real.Gamma (1 / p))
  have hg_meas : AEMeasurable g volume := by
    have h1 : AEStronglyMeasurable ((Ioo t₀ t₁).indicator f) volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hf.aestronglyMeasurable
    have h2 : g = fun u ↦ ‖(Ioo t₀ t₁).indicator f u‖ₑ := by
      ext u; by_cases hu : u ∈ Ioo t₀ t₁ <;> simp [g, hu]
    rw [h2]; exact h1.eNorm
  have hK_meas : AEMeasurable K volume :=
    ((ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).div_const _)).indicator
      measurableSet_Ioo).aemeasurable
  have hpt : ∀ x ∈ Ioo t₀ t₁, ENNReal.ofReal lam < ‖riemannLiouvilleIntegral (1 / p) t₀ f x‖ₑ →
      ENNReal.ofReal (lam / 2) ≤ (g ⋆ₗ[volume] K) x := by
    intro x hx hlt
    have hsplit : ‖riemannLiouvilleIntegral (1 / p) t₀ f x‖ₑ ≤
        ENNReal.ofReal (lam / 2) + (g ⋆ₗ[volume] K) x := by
      have hen : ‖riemannLiouvilleIntegral (1 / p) t₀ f x‖ₑ ≤
          ∫⁻ u in Ioo t₀ x,
            ENNReal.ofReal ((x - u) ^ (1 / p - 1) / Real.Gamma (1 / p)) * ‖f u‖ₑ := by
        rw [riemannLiouvilleIntegral_def]
        refine (eNorm_integral_le_lintegral_eNorm _).trans (setLIntegral_mono' measurableSet_Ioo
          fun u hu ↦ ?_)
        have hxu : 0 < x - u := sub_pos.mpr hu.2
        rw [eNorm_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
      have hpart := (lintegral_inter_add_sdiff (μ := volume)
        (fun u ↦ ENNReal.ofReal ((x - u) ^ (1 / p - 1) / Real.Gamma (1 / p)) * ‖f u‖ₑ)
        (Ioo t₀ x) measurableSet_Iic (B := Iic (x - δ))).symm
      have hfar_le : ∫⁻ u in Ioo t₀ x ∩ Iic (x - δ),
            ENNReal.ofReal ((x - u) ^ (1 / p - 1) / Real.Gamma (1 / p)) * ‖f u‖ₑ ≤
          ENNReal.ofReal (lam / 2) := by
        have hsub_set : Ioo t₀ x ∩ Iic (x - δ) ⊆ Ioo t₀ t₁ ∩ Iic (x - δ) :=
          inter_subset_inter_left _ (Ioo_subset_Ioo_right hx.2.le)
        refine (lintegral_mono_set hsub_set).trans ?_
        refine (lintegral_far_riemannLiouville_inv_le hp hq hδ_pos hf.aestronglyMeasurable).trans_eq
          ?_
        have heq_N : eLpNorm f (ENNReal.ofReal r) μ = ENNReal.ofReal N :=
          (ENNReal.ofReal_toReal hf.eLpNorm_ne_top).symm
        rw [heq_N, ← ENNReal.ofReal_mul (by positivity), hfar_const]
      have hnear_le : ∫⁻ u in Ioo t₀ x \ Iic (x - δ),
            ENNReal.ofReal ((x - u) ^ (1 / p - 1) / Real.Gamma (1 / p)) * ‖f u‖ₑ ≤
          (g ⋆ₗ[volume] K) x := by
        rw [← lintegral_indicator (measurableSet_Ioo.diff measurableSet_Iic),
          lconvolution_def]
        refine lintegral_mono fun u ↦ ?_
        by_cases hu : u ∈ Ioo t₀ x \ Iic (x - δ)
        · have hu_t : u ∈ Ioo t₀ t₁ := ⟨hu.1.1, hu.1.2.trans hx.2⟩
          have hxu : -u + x ∈ Ioo (0 : ℝ) δ := by
            rw [neg_add_eq_sub, mem_Ioo]
            have hnot : ¬ u ≤ x - δ := hu.2
            exact ⟨sub_pos.mpr hu.1.2, by linarith⟩
          rw [indicator_of_mem hu]
          dsimp only [g, K]
          rw [indicator_of_mem hu_t, indicator_of_mem hxu, neg_add_eq_sub, mul_comm]
        · simp [indicator_of_notMem hu]
      exact hen.trans (hpart.trans_le (add_le_add hfar_le hnear_le))
    by_contra! hlt_near
    have hsum : ENNReal.ofReal (lam / 2) + (g ⋆ₗ[volume] K) x < ENNReal.ofReal lam := by
      have h2 : ENNReal.ofReal lam = ENNReal.ofReal (lam / 2) + ENNReal.ofReal (lam / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      rw [h2]
      exact ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hlt_near
    exact (hlt.trans_le hsplit).not_gt hsum
  have hsub_meas : μ {x | ENNReal.ofReal lam < ‖riemannLiouvilleIntegral (1 / p) t₀ f x‖ₑ} ≤
      volume {x | ENNReal.ofReal (lam / 2) ≤ (g ⋆ₗ[volume] K) x} := by
    rw [Measure.restrict_apply' measurableSet_Ioo]
    exact measure_mono fun x ⟨hx1, hx2⟩ ↦ hpt x hx2 hx1
  have hr_enn_1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr1.le
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hyoung : eLpNorm (g ⋆ₗ[volume] K) (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal (p * δ ^ (1 / p) * N / Real.Gamma (1 / p)) := by
    have hconv := eLpNorm_lconvolution_le (μ := volume) (q := ENNReal.ofReal r) hr_enn_1 le_rfl
      (by rw [inv_one, add_comm]) hg_meas hK_meas
    have hg_norm : eLpNorm g (ENNReal.ofReal r) volume = ENNReal.ofReal N := by
      have hge : g = fun u ↦ ‖(Ioo t₀ t₁).indicator f u‖ₑ := by
        ext u; by_cases hu : u ∈ Ioo t₀ t₁ <;> simp [g, hu]
      have hf_ind : AEStronglyMeasurable ((Ioo t₀ t₁).indicator f) volume :=
        (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hf.aestronglyMeasurable
      rw [hge, eLpNorm_eNorm _ hf_ind,
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet]
      exact (ENNReal.ofReal_toReal hf.eLpNorm_ne_top).symm
    refine hconv.trans_eq ?_
    rw [hg_norm, eLpNorm_nearKernel_one hp hδ_pos, ← ENNReal.ofReal_mul hN_nn]
    congr 1; ring
  have hcheb := meas_ge_le_mul_pow_eLpNorm_eNorm volume hr_ne0 ENNReal.ofReal_ne_top
    (f := g ⋆ₗ[volume] K) (ε := ENNReal.ofReal (lam / 2))
    (ENNReal.ofReal_pos.mpr (half_pos hlam)).ne' (fun h ↦ absurd h ENNReal.ofReal_ne_top)
  simp only [eNorm_eq_self, ENNReal.toReal_ofReal hr_pos.le] at hcheb
  refine hsub_meas.trans (hcheb.trans ?_)
  calc (ENNReal.ofReal (lam / 2))⁻¹ ^ r *
        eLpNorm (g ⋆ₗ[volume] K) (ENNReal.ofReal r) volume ^ r
      ≤ (ENNReal.ofReal (lam / 2))⁻¹ ^ r *
          ENNReal.ofReal (p * δ ^ (1 / p) * N / Real.Gamma (1 / p)) ^ r := by gcongr
    _ = ENNReal.ofReal ((2 * p * δ ^ (1 / p) * N / (Real.Gamma (1 / p) * lam)) ^ r) := by
        rw [← ENNReal.ofReal_inv_of_pos (half_pos hlam),
          ← ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (half_pos hlam).le),
          ENNReal.ofReal_rpow_of_pos (by positivity)]
        congr 2; field_simp [hlam.ne', hG.ne']
    _ = ENNReal.ofReal ((criticalRLWeakFactor p q * N / lam) ^ s) := by
        rw [weak_cutoff_algebra hp hq hN_pos hlam]
    _ = _ := by rw [criticalRLWeakFactor]

end CriticalWeakBound

end Papers.arxiv_2408_10180
