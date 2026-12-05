module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gayoung An, Jin Woo Jang, Donghyun Lee,
   "Quantitative pointwise estimates of the cooling process for inelastic Boltzmann equation",
   arXiv:2406.15077v2, https://arxiv.org/abs/2406.15077, DOI:
   https://doi.org/10.1007/s10955-025-03494-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.15077/README.md.
-/

public import Papers.arxiv_2406_15077.BoltzmannSolutions
public import Papers.arxiv_2406_15077.HingeMoments

import PaperLib.Analysis.MvPolynomial.FunkHecke
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Polynomial and Uniform-in-Time Gaussian Moment Propagation

Complete proof of `\eqref{C_2_thm}` (Mischler–Mouhot–Ricard, Proposition 3.2-(ii), and the
`η = 2` Gaussian moment case of Remark `\ref{thm_remark}` of `arXiv:2406.15077v2`; the
sub-Gaussian range `η ∈ (0, 2)` is omitted) under standard Lean axioms for normalized solutions
of the spatially homogeneous hard-sphere inelastic Boltzmann equation (`0 < α ≤ 1`).

## Main declarations

- `integrable_mul_norm_even_pow_of_gaussian`, `integrable_mul_norm_pow_of_gaussian_init`,
  `weak_even_pow_eq_of_gaussian_init`, `exists_uniform_gaussian_moment_bound_of_le`,
  `exists_uniform_gaussian_moment_bound`, `uniform_poly_moment_bound`.

## Source correspondence & errata

- `main.tex` (`arXiv:2406.15077v2`): Section 1.5
  (Remark `\ref{thm_remark}`, `η = 2` case only, lines 579–584) and Section 3 (`\label{thm_upper}`,
  `\eqref{C_2_thm}`, lines 1248–1256).
- Source discrepancies: None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_15077

open KineticTransport MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => UnitSphere 3
local notation "μS" => sphereMeasure 3
local notation "postV" => inelasticPostVel
local notation "postVStar" => inelasticPostVelStar
local notation "T3" => (R3 × R3) × S2
local notation "Q4" => ℝ × ((R3 × R3) × S2)
local notation "μ3" => Measure.prod (Measure.prod (volume : Measure R3) (volume : Measure R3)) μS
local notation "μQ(" t₁ ", " t₂ ")" => Measure.prod (Measure.restrict volume (Icc t₁ t₂)) μ3
local notation "qV1(" q ")" => Prod.fst (Prod.fst (Prod.snd q))
local notation "qV2(" q ")" => Prod.snd (Prod.fst (Prod.snd q))
local notation "qN(" q ")" => Subtype.val (Prod.snd (Prod.snd q))
local notation "wQ(" f ", " q ")" =>
  |⟪qV1(q) - qV2(q), qN(q)⟫_ℝ| * f (Prod.fst q) qV1(q) * f (Prod.fst q) qV2(q)
local notation "dQ(" α ", " φ ", " q ")" =>
  φ (postV α qV1(q) qV2(q) qN(q)) + φ (postVStar α qV1(q) qV2(q) qN(q)) - φ qV1(q) - φ qV2(q)
local notation "wT(" g ", " r ")" =>
  |⟪Prod.fst (Prod.fst r) - Prod.snd (Prod.fst r), Subtype.val (Prod.snd r)⟫_ℝ| *
    g (Prod.fst (Prod.fst r)) * g (Prod.snd (Prod.fst r))
local notation "dQ3(" α ", " φ ", " r ")" =>
  φ (postV α r.1.1 r.1.2 r.2.1) + φ (postVStar α r.1.1 r.1.2 r.2.1) - φ r.1.1 - φ r.1.2

/-! ### 1. Measurability, Elementary Bounds, and MCT Helpers -/
private lemma sfinite_μ3 : SFinite μ3 :=
  have : SFinite μS := inferInstance
  have : SFinite (Measure.prod (volume : Measure R3) (volume : Measure R3)) := inferInstance
  inferInstance
private lemma ae_fst_mem_Icc_prod {t₁ t₂ : ℝ} : ∀ᵐ q : Q4 ∂μQ(t₁, t₂), q.1 ∈ Icc t₁ t₂ :=
  have := sfinite_μ3; (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)).mpr
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hs ↦ ae_of_all _ fun _ ↦ hs)
private lemma measurable_wQ {f : ℝ → R3 → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun q : Q4 ↦ wQ(f, q) :=
  (((by fun_prop : Continuous fun q : Q4 ↦ |⟪qV1(q) - qV2(q), qN(q)⟫_ℝ|).measurable.mul
    (hf.comp (by fun_prop : Continuous fun q : Q4 ↦ (q.1, qV1(q))).measurable)).mul
    (hf.comp (by fun_prop : Continuous fun q : Q4 ↦ (q.1, qV2(q))).measurable))
private lemma measurable_dQ (α : ℝ) {φ : R3 → ℝ} (hφ : Measurable φ) :
    Measurable fun q : Q4 ↦ dQ(α, φ, q) :=
  (((hφ.comp (by simp only [inelasticPostVel_def]; fun_prop :
      Continuous fun q : Q4 ↦ postV α qV1(q) qV2(q) qN(q)).measurable).add
    (hφ.comp (by simp only [inelasticPostVelStar_def]; fun_prop :
      Continuous fun q : Q4 ↦ postVStar α qV1(q) qV2(q) qN(q)).measurable)).sub
    (hφ.comp (by fun_prop : Continuous fun q : Q4 ↦ qV1(q)).measurable)).sub
    (hφ.comp (by fun_prop : Continuous fun q : Q4 ↦ qV2(q)).measurable)
private lemma trunc_sq_meas {p K : ℝ} (hp : 1 < p) (hK : 0 < K) :
    Measurable fun v : R3 ↦ powerLinearTrunc p K (‖v‖ ^ 2) :=
  ((continuous_powerLinearTrunc hp hK).comp (continuous_norm.pow 2)).measurable
private lemma trunc_sq_nonneg {p K : ℝ} (hp : 1 < p) (hK : 0 < K) (v : R3) :
    0 ≤ powerLinearTrunc p K (‖v‖ ^ 2) :=
  (powerLinearTrunc_zero p K).symm ▸ powerLinearTrunc_mono hp hK (sq_nonneg ‖v‖)
private lemma trunc_sq_quad_bound {p K : ℝ} (hp : 1 < p) (hK : 0 < K) :
    ∃ C ≥ 0, ∀ v : R3, |powerLinearTrunc p K (‖v‖ ^ 2)| ≤ C * (1 + ‖v‖ ^ 2) :=
  ⟨p * K ^ (p - 1), by positivity, fun v ↦ by
    rw [abs_of_nonneg (trunc_sq_nonneg hp hK v)]
    linarith [powerLinearTrunc_eq_sub_defect p K (sq_nonneg ‖v‖),
      powerLinearDefect_nonneg hp hK (‖v‖ ^ 2), show (0 : ℝ) ≤ p * K ^ (p - 1) by positivity]⟩
private lemma rpow_sq_eq_pow (v : R3) (p : ℝ) {n : ℕ} (h : 2 * p = (n : ℝ)) :
    (‖v‖ ^ 2) ^ p = ‖v‖ ^ n := by
  rw [← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_mul (norm_nonneg v),
    show ((2 : ℕ) : ℝ) * p = n by norm_num; linarith, Real.rpow_natCast]
private lemma trunc_sq_le_pow {p K : ℝ} (hp : 1 < p) (hK : 0 < K) {n : ℕ} (h : 2 * p = n)
    (v : R3) : powerLinearTrunc p K (‖v‖ ^ 2) ≤ ‖v‖ ^ n := by
  rcases eq_or_lt_of_le (sq_nonneg ‖v‖) with h0 | hpos
  · simp [← h0]
  · exact ((powerLinearTrunc_mono_K hp hK (le_max_left K (max (‖v‖ ^ 2) 1)) (sq_nonneg _)).trans_eq
      (powerLinearTrunc_of_mem_Ioc p ⟨hpos, (le_max_left _ 1).trans (le_max_right K _)⟩)).trans_eq
      (rpow_sq_eq_pow v p h)
private lemma trunc_tendsto (v : R3) {p : ℝ} (hp : 1 < p) {n : ℕ} (h : 2 * p = (n : ℝ)) :
    Tendsto (fun M : ℕ ↦ powerLinearTrunc p ((M : ℝ) + 1) (‖v‖ ^ 2)) atTop (𝓝 (‖v‖ ^ n)) :=
  (rpow_sq_eq_pow v p h) ▸ (tendsto_powerLinearTrunc_atTop hp (sq_nonneg ‖v‖)).comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
private lemma add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ (k + 1) ≤ 2 ^ k * (a ^ (k + 1) + b ^ (k + 1)) := by
  have hm := (convexOn_pow (𝕜 := ℝ) (k + 1)).2 (mem_Ici.mpr ha) (mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hm
  have hm2 := mul_le_mul_of_nonneg_left hm (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (k + 1))
  rw [← mul_pow, show (2 : ℝ) * (1 / 2 * a + 1 / 2 * b) = a + b by ring] at hm2
  exact hm2.trans_eq (by rw [pow_succ 2 k]; ring)
private lemma poly_moment_kernel_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (a + b) * min (a ^ 2) (b ^ 2) * (a ^ 2 + b ^ 2) ^ (((m : ℝ) + 1) / 2) ≤
      2 ^ (m + 1) * (a ^ (m + 2) * b ^ 2 + a ^ 2 * b ^ (m + 2)) := by
  have hrpow : (a ^ 2 + b ^ 2) ^ (((m : ℝ) + 1) / 2) ≤ (a + b) ^ (m + 1) := by
    have h1 := Real.rpow_le_rpow (by positivity)
      (show a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 by nlinarith [mul_nonneg ha hb])
      (by positivity : 0 ≤ ((m : ℝ) + 1) / 2)
    rwa [← Real.rpow_natCast (a + b) 2, ← Real.rpow_mul (add_nonneg ha hb), show ((2 : ℕ) : ℝ) *
      (((m : ℝ) + 1) / 2) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h1
  have hpow : (a + b) * (a ^ 2 + b ^ 2) ^ (((m : ℝ) + 1) / 2) ≤
      2 ^ (m + 1) * (a ^ (m + 2) + b ^ (m + 2)) := (mul_le_mul_of_nonneg_left hrpow
    (add_nonneg ha hb)).trans ((by ring_nf : (a + b) * (a + b) ^ (m + 1) = (a + b) ^ (m + 2)).symm
      ▸ add_pow_le_two_pow_mul ha hb (m + 1))
  have hmin : min (a ^ 2) (b ^ 2) * (a ^ (m + 2) + b ^ (m + 2)) ≤
      a ^ (m + 2) * b ^ 2 + a ^ 2 * b ^ (m + 2) := by
    rw [mul_add]; exact add_le_add ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left
      (min_le_right _ _) (pow_nonneg ha _))) (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (pow_nonneg hb _))
  exact ((mul_le_mul_of_nonneg_left hpow (le_min (sq_nonneg a) (sq_nonneg b))).trans'
    (by ring_nf; exact le_rfl) |>.trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left hmin (by positivity))
private lemma poly_pair_prod_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + b) * (a ^ n + b ^ n) ≤ 4 * (1 + a ^ (n + 1)) * (1 + b ^ (n + 1)) := by
  have hle (x : ℝ) (hx : 0 ≤ x) (m : ℕ) (hm : m ≤ n + 1) : x ^ m ≤ 1 + x ^ (n + 1) := by
    rcases le_or_gt x 1 with h1 | h1
    · linarith [pow_le_one₀ hx h1 (n := m), pow_nonneg hx (n + 1)]
    · linarith [pow_le_pow_right₀ h1.le hm]
  have h1 := mul_le_mul (by simpa using hle a ha 1 (by omega)) (hle b hb n (Nat.le_succ n))
    (pow_nonneg hb n) (by positivity)
  have h2 := mul_le_mul (hle a ha n (Nat.le_succ n)) (by simpa using hle b hb 1 (by omega))
    hb (by positivity)
  have h3 : a * a ^ n ≤ (1 + a ^ (n + 1)) * (1 + b ^ (n + 1)) := by
    rw [← pow_succ']
    nlinarith [pow_nonneg ha (n + 1), pow_nonneg hb (n + 1)]
  have h4 : b * b ^ n ≤ (1 + a ^ (n + 1)) * (1 + b ^ (n + 1)) := by
    rw [← pow_succ']
    nlinarith [pow_nonneg ha (n + 1), pow_nonneg hb (n + 1)]
  linarith [show (a + b) * (a ^ n + b ^ n) = a * b ^ n + a ^ n * b + a * a ^ n + b * b ^ n by ring]
private lemma dQ_even_pow_abs_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    {φ : R3 → ℝ} (hφ_nn : ∀ v, 0 ≤ φ v) (hφ_le : ∀ v, φ v ≤ ‖v‖ ^ (2 * k))
    (v₁ v₂ : R3) {n : R3} (hn : ‖n‖ = 1) :
    |φ (postV α v₁ v₂ n) + φ (postVStar α v₁ v₂ n) - φ v₁ - φ v₂| ≤
      (2 * 2 ^ k + 1) * (‖v₁‖ ^ (2 * k) + ‖v₂‖ ^ (2 * k)) := by
  have hsum := norm_sq_inelasticPostVel_add_star_le hα0 hα1 v₁ v₂ hn
  have hpost (w : R3) (hw : ‖w‖ ^ 2 ≤ ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) :
      ‖w‖ ^ (2 * k) ≤ 2 ^ k * (‖v₁‖ ^ (2 * k) + ‖v₂‖ ^ (2 * k)) := by
    have h1 : ‖w‖ ^ (2 * k) ≤ (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) ^ k :=
      pow_mul ‖w‖ 2 k ▸ pow_le_pow_left₀ (sq_nonneg _) hw k
    have h2 := add_pow_le_two_pow_mul (sq_nonneg ‖v₁‖) (sq_nonneg ‖v₂‖) (k - 1)
    rw [Nat.sub_add_cancel hk, ← pow_mul, ← pow_mul] at h2
    have hpow : (2 : ℝ) ^ (k - 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
    nlinarith [pow_nonneg (norm_nonneg v₁) (2 * k), pow_nonneg (norm_nonneg v₂) (2 * k)]
  have hp1 := (hφ_le _).trans
    (hpost (postV α v₁ v₂ n) (by linarith [sq_nonneg ‖postVStar α v₁ v₂ n‖]))
  have hp2 := (hφ_le _).trans
    (hpost (postVStar α v₁ v₂ n) (by linarith [sq_nonneg ‖postV α v₁ v₂ n‖]))
  have hnn : 0 ≤ ‖v₁‖ ^ (2 * k) + ‖v₂‖ ^ (2 * k) := by positivity
  have hpow : 0 ≤ (2 : ℝ) ^ k := by positivity
  refine abs_le.mpr ⟨?_, ?_⟩
  · nlinarith [hφ_nn (postV α v₁ v₂ n), hφ_nn (postVStar α v₁ v₂ n), hφ_le v₁, hφ_le v₂]
  · nlinarith [hφ_nn v₁, hφ_nn v₂]
private lemma integrable_of_monotone_tendsto_bound {g : R3 → ℝ} {h : ℕ → R3 → ℝ} {B : ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ v, 0 ≤ g v) (hh_meas : ∀ M, Measurable (h M))
    (hh_nn : ∀ M v, 0 ≤ h M v) (hh_mono : ∀ v, Monotone fun M ↦ h M v)
    (hh_lim : ∀ v, Tendsto (fun M ↦ h M v) atTop (𝓝 (g v)))
    (hh_int : ∀ M, Integrable (h M) volume ∧ (∫ v, h M v) ≤ B) (hB : 0 ≤ B) :
    Integrable g volume ∧ (∫ v, g v) ≤ B := by
  have hfin : (∫⁻ v, ENNReal.ofReal (g v) ∂volume) ≤ ENNReal.ofReal B := le_of_tendsto
    (lintegral_tendsto_of_tendsto_of_monotone (fun M ↦ (hh_meas M).ennreal_ofReal.aemeasurable)
      (ae_of_all _ fun v _ _ hM ↦ ENNReal.ofReal_le_ofReal (hh_mono v hM)) (ae_of_all _ fun v ↦
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hh_lim v)))
    (Eventually.of_forall fun M ↦ by
      change ∫⁻ v, ENNReal.ofReal (h M v) ∂volume ≤ ENNReal.ofReal B
      rw [← ofReal_integral_eq_lintegral_ofReal (hh_int M).1 (ae_of_all _ (hh_nn M))]
      exact ENNReal.ofReal_le_ofReal (hh_int M).2)
  have hint : Integrable g volume := ⟨hg_meas.aestronglyMeasurable, by
    change (∫⁻ v, ‖g v‖ₑ ∂volume) < ⊤; simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn _)]
    exact lt_of_le_of_lt hfin ENNReal.ofReal_lt_top⟩
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff hB).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hg_nn)]

/-- Every even polynomial moment `‖v‖ ^ (2 * k)` is integrable and explicitly bounded against any
nonnegative function having a finite Gaussian moment `∫ g(v) exp(r ‖v‖²) dv`. -/
theorem integrable_mul_norm_even_pow_of_gaussian {g : R3 → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ v, 0 ≤ g v) {r : ℝ} (hr : 0 < r)
    (hg_int : Integrable (fun v ↦ g v * Real.exp (r * ‖v‖ ^ 2)) volume) (k : ℕ) :
    Integrable (fun v ↦ g v * ‖v‖ ^ (2 * k)) volume ∧ (∫ v, g v * ‖v‖ ^ (2 * k)) ≤
      ((k.factorial : ℝ) / r ^ k) * ∫ v, g v * Real.exp (r * ‖v‖ ^ 2) := by
  let C : ℝ := (k.factorial : ℝ) / r ^ k
  have hpt (v : R3) : g v * ‖v‖ ^ (2 * k) ≤ C * (g v * Real.exp (r * ‖v‖ ^ 2)) := by
    have hexp := Real.pow_div_factorial_le_exp (r * ‖v‖ ^ 2) (mul_nonneg hr.le (sq_nonneg ‖v‖)) k
    rw [mul_pow, ← pow_mul] at hexp
    have hl : C * (r ^ k * ‖v‖ ^ (2 * k) / (k.factorial : ℝ)) = ‖v‖ ^ (2 * k) := by
      dsimp only [C]; field_simp [hr.ne', (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne']
    nlinarith [mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ C), hg_nn v]
  have hint : Integrable (fun v ↦ g v * ‖v‖ ^ (2 * k)) volume := (hg_int.const_mul C).mono'
    (hg_meas.mul (continuous_norm.pow _).measurable).aestronglyMeasurable (ae_of_all _ fun v ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_nn v) (pow_nonneg (norm_nonneg _) _))]
      exact hpt v)
  exact ⟨hint, (integral_mono hint (hg_int.const_mul C) hpt).trans_eq (integral_const_mul _ _)⟩
private lemma integrable_mul_norm_pow_of_gaussian {g : R3 → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ v, 0 ≤ g v) {r : ℝ} (hr : 0 < r)
    (hg_int : Integrable (fun v ↦ g v * Real.exp (r * ‖v‖ ^ 2)) volume) (n : ℕ) :
    Integrable (fun v ↦ g v * ‖v‖ ^ n) volume := by
  refine ((integrable_mul_norm_even_pow_of_gaussian hg_meas hg_nn hr hg_int 0).1.add
    (integrable_mul_norm_even_pow_of_gaussian hg_meas hg_nn hr hg_int n).1).mono'
    (hg_meas.mul (continuous_norm.pow n).measurable).aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_nn v) (pow_nonneg (norm_nonneg _) _))]
  have hle : ‖v‖ ^ n ≤ 1 + ‖v‖ ^ (2 * n) := by
    rcases le_or_gt ‖v‖ 1 with hv | hv
    · linarith [pow_le_one₀ (norm_nonneg v) hv (n := n), pow_nonneg (norm_nonneg v) (2 * n)]
    · linarith [pow_le_pow_right₀ hv.le (by omega : n ≤ 2 * n)]
  dsimp only [Pi.add_apply]; rw [mul_zero, pow_zero, mul_one]; nlinarith [hg_nn v]

/-! ### 2. Polynomial Moment Propagation (`integrable_mul_norm_pow_of_gaussian_init`) -/
private lemma integrable_triple_prod_pair {g₁ g₂ : R3 → ℝ} (hg₁ : Integrable g₁ volume)
    (hg₂ : Integrable g₂ volume) : Integrable (fun r : T3 ↦ g₁ r.1.1 * g₂ r.1.2) μ3 :=
  ((hg₁.mul_prod hg₂).mul_prod (integrable_const (1 : ℝ))).congr
    (ae_of_all _ fun _ ↦ by simp [mul_one])
private lemma integral_triple_prod_pair (g₁ g₂ : R3 → ℝ) :
    (∫ r : T3, g₁ r.1.1 * g₂ r.1.2 ∂μ3) = 4 * Real.pi * (∫ v, g₁ v) * (∫ v, g₂ v) := by
  rw [show (∫ r : T3, g₁ r.1.1 * g₂ r.1.2 ∂μ3) = (∫ p : R3 × R3, g₁ p.1 * g₂ p.2
      ∂(volume.prod volume)) * (∫ _ : S2, (1 : ℝ) ∂μS) by
    simpa [mul_one] using integral_prod_mul (μ := volume.prod volume) (ν := μS)
      (fun p : R3 × R3 ↦ g₁ p.1 * g₂ p.2) (fun _ : S2 ↦ (1 : ℝ)),
    integral_prod_mul (μ := volume) (ν := volume) g₁ g₂, integral_const, smul_eq_mul,
    mul_one, ← sphereArea_def, sphereArea_three]; ring
private lemma integrable_quad_of_slice_pair {g₁ g₂ : ℝ → R3 → ℝ}
    (hg₁_nn : ∀ s ≥ 0, ∀ v, 0 ≤ g₁ s v) (hg₂_nn : ∀ s ≥ 0, ∀ v, 0 ≤ g₂ s v)
    (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) {F : Q4 → ℝ} (hF_meas : Measurable F) (C B₁ B₂ : ℝ)
    (hC : 0 ≤ C) (hB₁ : 0 ≤ B₁)
    (hmom₁ : ∀ s ∈ Icc t₁ t₂, Integrable (g₁ s) volume ∧ (∫ v, g₁ s v) ≤ B₁)
    (hmom₂ : ∀ s ∈ Icc t₁ t₂, Integrable (g₂ s) volume ∧ (∫ v, g₂ s v) ≤ B₂)
    (hdom : ∀ s ∈ Icc t₁ t₂, ∀ r : T3,
      |F (s, r)| ≤ C * (g₁ s r.1.1 * g₂ s r.1.2 + g₂ s r.1.1 * g₁ s r.1.2)) :
    Integrable F μQ(t₁, t₂) ∧
      (∫ q, |F q| ∂μQ(t₁, t₂)) ≤ max 0 (t₂ - t₁) * (8 * Real.pi * C * B₁ * B₂) := by
  have := sfinite_μ3
  have hslice_le (s : ℝ) (hs : s ∈ Icc t₁ t₂) :
      Integrable (fun r : T3 ↦ C * (g₁ s r.1.1 * g₂ s r.1.2 + g₂ s r.1.1 * g₁ s r.1.2)) μ3 ∧
      (∫ r : T3, C * (g₁ s r.1.1 * g₂ s r.1.2 + g₂ s r.1.1 * g₁ s r.1.2) ∂μ3) ≤
        8 * Real.pi * C * B₁ * B₂ := by
    obtain ⟨h1_i, h1_l⟩ := hmom₁ s hs; obtain ⟨h2_i, h2_l⟩ := hmom₂ s hs
    refine ⟨((integrable_triple_prod_pair h1_i h2_i).add
      (integrable_triple_prod_pair h2_i h1_i)).const_mul C, ?_⟩
    rw [integral_const_mul, integral_add (integrable_triple_prod_pair h1_i h2_i)
      (integrable_triple_prod_pair h2_i h1_i)]
    change C * ((∫ r : T3, g₁ s r.1.1 * g₂ s r.1.2 ∂μ3) +
      ∫ r : T3, g₂ s r.1.1 * g₁ s r.1.2 ∂μ3) ≤ _
    rw [integral_triple_prod_pair, integral_triple_prod_pair]
    nlinarith [mul_le_mul h1_l h2_l (integral_nonneg (hg₂_nn s (ht₁.trans hs.1))) hB₁,
      mul_nonneg hC Real.pi_pos.le]
  have hF_int : Integrable F μQ(t₁, t₂) := ⟨hF_meas.aestronglyMeasurable, by
    change (∫⁻ q, ‖F q‖ₑ ∂μQ(t₁, t₂)) < ⊤; rw [lintegral_prod _ hF_meas.eNorm.aemeasurable]
    have hslice (s : ℝ) (hs : s ∈ Icc t₁ t₂) :
        (∫⁻ r : T3, ‖F (s, r)‖ₑ ∂μ3) ≤ ENNReal.ofReal (8 * Real.pi * C * B₁ * B₂) := by
      have hs0 := ht₁.trans hs.1; obtain ⟨hmaj_i, hmaj_l⟩ := hslice_le s hs
      have hmaj_nn (r : T3) : 0 ≤ C * (g₁ s r.1.1 * g₂ s r.1.2 + g₂ s r.1.1 * g₁ s r.1.2) :=
        mul_nonneg hC (add_nonneg (mul_nonneg (hg₁_nn s hs0 _) (hg₂_nn s hs0 _))
          (mul_nonneg (hg₂_nn s hs0 _) (hg₁_nn s hs0 _)))
      refine (lintegral_mono fun r ↦ Real.eNorm_eq_ofReal_abs (F (s, r)) ▸
        ENNReal.ofReal_le_ofReal (hdom s hs r)).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hmaj_i (ae_of_all _ hmaj_nn)]
      exact ENNReal.ofReal_le_ofReal hmaj_l
    refine lt_of_le_of_lt (setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ hslice)) ?_
    rw [setLIntegral_const, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  refine ⟨hF_int, ?_⟩; rw [integral_prod _ hF_int.abs]
  have hle_const : (∫ s in Icc t₁ t₂, ∫ r : T3, |F (s, r)| ∂μ3) ≤
      ∫ _ in Icc t₁ t₂, (8 * Real.pi * C * B₁ * B₂) := by
    refine setIntegral_mono_on hF_int.abs.integral_prod_left
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      measurableSet_Icc fun s hs ↦ ?_
    obtain ⟨hmaj_i, hmaj_l⟩ := hslice_le s hs
    exact (integral_mono (hmaj_i.mono' ((continuous_abs.measurable.comp hF_meas).comp
      (continuous_const.prodMk continuous_id).measurable).aestronglyMeasurable
      (ae_of_all _ fun r ↦ by change |(|F (s, r)|)| ≤ _; rw [abs_abs]; exact hdom s hs r))
      hmaj_i (hdom s hs)).trans hmaj_l
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal']
    at hle_const; simpa [max_comm] using hle_const
private lemma integrable_mul_one_add_pow {g : R3 → ℝ} (hg0 : Integrable g volume)
    {n : ℕ} (hgn : Integrable (fun v ↦ g v * ‖v‖ ^ n) volume) :
    Integrable (fun v ↦ g v * (1 + ‖v‖ ^ n)) volume ∧
      (∫ v, g v * (1 + ‖v‖ ^ n)) = (∫ v, g v) + ∫ v, g v * ‖v‖ ^ n :=
  have heq : (fun v ↦ g v * (1 + ‖v‖ ^ n)) = fun v ↦ g v + g v * ‖v‖ ^ n := funext fun _ ↦ by ring
  ⟨heq ▸ hg0.add hgn, by rw [heq, integral_add hg0 hgn]⟩
private lemma poly_moment_prop_of_init {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h : IsInelasticBoltzmannSolution α f₀ f)
    (h₀ : IsNormalizedInitialDatum f₀)
    (hinit_poly : ∀ n : ℕ, Integrable (fun v ↦ f₀ v * ‖v‖ ^ n) volume) {T : ℝ} (hT : 0 ≤ T) :
    ∀ m : ℕ, ∃ B ≥ 0, ∀ t ∈ Icc 0 T,
      Integrable (fun v ↦ f t v * ‖v‖ ^ (m + 2)) volume ∧ (∫ v, f t v * ‖v‖ ^ (m + 2)) ≤ B
  | 0 => ⟨1, zero_le_one, fun _ ht ↦ ⟨h.integrable_mul_norm_sq ht.1,
      h.integral_mul_norm_sq_le_one h₀ hα0.le hα1 ht.1⟩⟩
  | m + 1 => by
    obtain ⟨Bm, hBm, hm_ih⟩ := poly_moment_prop_of_init hα0 hα1 h h₀ hinit_poly hT m
    let p : ℝ := 1 + ((m : ℝ) + 1) / 2
    have hp : 1 < p := by have := Nat.cast_nonneg (α := ℝ) m; dsimp only [p]; linarith
    have hp2 : 2 * p = ((m + 3 : ℕ) : ℝ) := by dsimp only [p]; push_cast; ring
    let Ck : ℝ := p * 2 ^ (m + 1)
    let B : ℝ :=
      (∫ v, f₀ v * ‖v‖ ^ (m + 3)) + (1 / 4 : ℝ) * (T * (8 * Real.pi * Ck * (1 + Bm) * 2))
    have hB_nn : 0 ≤ B := add_nonneg
      (integral_nonneg fun v ↦ mul_nonneg (h₀.nonneg v) (pow_nonneg (norm_nonneg _) _))
      (by positivity)
    refine ⟨B, hB_nn, fun t ht ↦ ?_⟩
    have htrunc (K : ℝ) (hK : 0 < K) :
        Integrable (fun v ↦ f t v * powerLinearTrunc p K (‖v‖ ^ 2)) volume ∧
        (∫ v, f t v * powerLinearTrunc p K (‖v‖ ^ 2)) ≤ B := by
      let φ : R3 → ℝ := fun v ↦ powerLinearTrunc p K (‖v‖ ^ 2)
      have hφ_m : Measurable φ := trunc_sq_meas hp hK
      have hmom1 (s : ℝ) (hs : s ∈ Icc 0 t) :
          Integrable (fun v ↦ f s v * (1 + ‖v‖ ^ (m + 2))) volume ∧
          (∫ v, f s v * (1 + ‖v‖ ^ (m + 2))) ≤ 1 + Bm := by
        obtain ⟨hi, hl⟩ := hm_ih s ⟨hs.1, hs.2.trans ht.2⟩
        obtain ⟨hi', heq⟩ := integrable_mul_one_add_pow (h.integrable hs.1) hi
        exact ⟨hi', by rw [heq, h.integral_eq_one h₀ hs.1]; linarith⟩
      have hmom2 (s : ℝ) (hs : s ∈ Icc 0 t) :
          Integrable (fun v ↦ f s v * (1 + ‖v‖ ^ 2)) volume ∧
          (∫ v, f s v * (1 + ‖v‖ ^ 2)) ≤ 2 := by
        obtain ⟨hi', heq⟩ := integrable_mul_one_add_pow (h.integrable hs.1)
          (h.integrable_mul_norm_sq hs.1)
        exact ⟨hi', by
          rw [heq, h.integral_eq_one h₀ hs.1]
          linarith [h.integral_mul_norm_sq_le_one h₀ hα0.le hα1 hs.1]⟩
      have hdom (s : ℝ) (hs : s ∈ Icc 0 t) (r : T3) :
          |wQ(f, (s, r)) * max dQ(α, φ, (s, r)) 0| ≤
            Ck * ((f s r.1.1 * (1 + ‖r.1.1‖ ^ (m + 2))) * (f s r.1.2 * (1 + ‖r.1.2‖ ^ 2)) +
              (f s r.1.1 * (1 + ‖r.1.1‖ ^ 2)) * (f s r.1.2 * (1 + ‖r.1.2‖ ^ (m + 2)))) := by
        have hn1 := mem_sphere_zero_iff_norm.mp r.2.2
        have hker : |⟪r.1.1 - r.1.2, r.2.1⟫_ℝ| ≤ ‖r.1.1‖ + ‖r.1.2‖ :=
          ((abs_real_inner_le_norm _ _).trans_eq (by rw [hn1, mul_one])).trans (norm_sub_le _ _)
        have hmax_le : max dQ(α, φ, (s, r)) 0 ≤ p * min (‖r.1.1‖ ^ 2) (‖r.1.2‖ ^ 2) *
            (‖r.1.1‖ ^ 2 + ‖r.1.2‖ ^ 2) ^ (((m : ℝ) + 1) / 2) := by
          rw [show (((m : ℝ) + 1) / 2) = p - 1 by dsimp only [p]; ring]
          exact max_le (powerLinearTrunc_collision_diff_le hp hK (sq_nonneg _) (sq_nonneg _)
            (sq_nonneg _) (sq_nonneg _) (norm_sq_inelasticPostVel_add_star_le hα0.le hα1 _ _ hn1))
            (by positivity)
        have hf1 := h.nonneg s hs.1 r.1.1; have hf2 := h.nonneg s hs.1 r.1.2
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hf1) hf2)
          (le_max_right _ _))]
        have hk_p := mul_le_mul_of_nonneg_left
          (mul_le_mul hker hmax_le (le_max_right _ _) (by positivity)) (mul_nonneg hf1 hf2)
        have hpk := mul_le_mul_of_nonneg_left
          (poly_moment_kernel_le (norm_nonneg r.1.1) (norm_nonneg r.1.2) m)
          (mul_nonneg (mul_nonneg hf1 hf2) (by positivity : 0 ≤ p))
        have h1 : f s r.1.1 * ‖r.1.1‖ ^ (m + 2) * (f s r.1.2 * ‖r.1.2‖ ^ 2) ≤
            (f s r.1.1 * (1 + ‖r.1.1‖ ^ (m + 2))) * (f s r.1.2 * (1 + ‖r.1.2‖ ^ 2)) := by
          gcongr <;> linarith [sq_nonneg ‖r.1.2‖, pow_nonneg (norm_nonneg r.1.1) (m + 2)]
        have h2 : f s r.1.1 * ‖r.1.1‖ ^ 2 * (f s r.1.2 * ‖r.1.2‖ ^ (m + 2)) ≤
            (f s r.1.1 * (1 + ‖r.1.1‖ ^ 2)) * (f s r.1.2 * (1 + ‖r.1.2‖ ^ (m + 2))) := by
          gcongr <;> linarith [sq_nonneg ‖r.1.1‖, pow_nonneg (norm_nonneg r.1.2) (m + 2)]
        have hprod := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ Ck)
        exact (le_of_eq (by ring)).trans ((hk_p.trans_eq (by ring)).trans
          ((hpk.trans_eq (by dsimp only [Ck]; ring)).trans hprod))
      have hmax_meas : Measurable fun q : Q4 ↦ wQ(f, q) * max dQ(α, φ, q) 0 :=
        (measurable_wQ h.measurable).mul ((measurable_dQ α hφ_m).max measurable_const)
      obtain ⟨hmax_int, hmax_le⟩ := integrable_quad_of_slice_pair
        (fun s hs _ ↦ mul_nonneg (h.nonneg s hs _) (by positivity))
        (fun s hs _ ↦ mul_nonneg (h.nonneg s hs _) (by positivity))
        0 t le_rfl hmax_meas Ck (1 + Bm) 2 (by positivity) (by positivity) hmom1 hmom2 hdom
      obtain ⟨hdQ_int, hweak⟩ :=
        h.weak_quad_eq le_rfl ht.1 hφ_m (trunc_sq_quad_bound hp hK) hmax_int
      have ht_int : Integrable (fun v ↦ f t v * φ v) volume :=
        ((h.integrable_L1_2 ht.1).const_mul (p * K ^ (p - 1))).mono'
          ((h.measurable_time_slice t).mul hφ_m).aestronglyMeasurable (ae_of_all _ fun v ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg t ht.1 v),
              abs_of_nonneg (trunc_sq_nonneg hp hK v)]
            nlinarith [powerLinearTrunc_eq_sub_defect p K (sq_nonneg ‖v‖),
              powerLinearDefect_nonneg hp hK (‖v‖ ^ 2), h.nonneg t ht.1 v,
              show (0 : ℝ) ≤ p * K ^ (p - 1) by positivity])
      have h0_int : Integrable (fun v ↦ f 0 v * φ v) volume :=
        (hinit_poly (m + 3)).mono' ((h.measurable_time_slice 0).mul hφ_m).aestronglyMeasurable
          (ae_of_all _ fun v ↦ by
            rw [Real.norm_eq_abs, abs_mul, h.init v, abs_of_nonneg (h₀.nonneg v),
              abs_of_nonneg (trunc_sq_nonneg hp hK v)]
            exact mul_le_mul_of_nonneg_left (trunc_sq_le_pow hp hK hp2 v) (h₀.nonneg v))
      have hinit_le := integral_mono h0_int (hinit_poly (m + 3)) fun v ↦ by
        rw [h.init v]; exact mul_le_mul_of_nonneg_left (trunc_sq_le_pow hp hK hp2 v) (h₀.nonneg v)
      have hdQ_le : (∫ q, wQ(f, q) * dQ(α, φ, q) ∂μQ(0, t)) ≤
          ∫ q, |wQ(f, q) * max dQ(α, φ, q) 0| ∂μQ(0, t) :=
        integral_mono_ae hdQ_int hmax_int.abs (ae_fst_mem_Icc_prod.mono fun q hq ↦
          (mul_le_mul_of_nonneg_left (le_max_left _ 0) (mul_nonneg (mul_nonneg (abs_nonneg _)
            (h.nonneg q.1 hq.1 _)) (h.nonneg q.1 hq.1 _))).trans (le_abs_self _))
      rw [sub_zero, max_eq_right ht.1] at hmax_le
      have hmax_bd := hmax_le.trans (mul_le_mul_of_nonneg_right ht.2 (by positivity))
      exact ⟨ht_int, by dsimp only [B]; linarith⟩
    have hm3 : Integrable (fun v ↦ f t v * ‖v‖ ^ (m + 3)) volume ∧
        (∫ v, f t v * ‖v‖ ^ (m + 3)) ≤ B := integrable_of_monotone_tendsto_bound
      ((h.measurable_time_slice t).mul (continuous_norm.pow (m + 3)).measurable)
      (fun v ↦ mul_nonneg (h.nonneg t ht.1 v) (pow_nonneg (norm_nonneg _) _))
      (fun M ↦ (h.measurable_time_slice t).mul (trunc_sq_meas hp (by positivity : (0 : ℝ) < M + 1)))
      (fun M v ↦ mul_nonneg (h.nonneg t ht.1 v) (trunc_sq_nonneg hp (by positivity) v))
      (fun v _ _ hM ↦ mul_le_mul_of_nonneg_left (powerLinearTrunc_mono_K hp (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hM 1) (sq_nonneg ‖v‖)) (h.nonneg t ht.1 v))
      (fun v ↦ (trunc_tendsto v hp hp2).const_mul (f t v))
      (fun M ↦ htrunc ((M : ℝ) + 1) (by positivity)) hB_nn
    simpa only [show m + 1 + 2 = m + 3 by omega] using hm3

/-- Uniform local-in-time integrability and bounds for all polynomial moments `‖v‖ ^ n` from
initial Gaussian integrability (`0 < α ≤ 1`). -/
theorem integrable_mul_norm_pow_of_gaussian_init {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h : IsInelasticBoltzmannSolution α f₀ f)
    (h₀ : IsNormalizedInitialDatum f₀) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hinit : Integrable (fun v ↦ f₀ v * Real.exp (r₀ * ‖v‖ ^ 2)) volume)
    (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ B ≥ 0, ∀ t ∈ Icc 0 T,
      Integrable (fun v ↦ f t v * ‖v‖ ^ n) volume ∧ (∫ v, f t v * ‖v‖ ^ n) ≤ B := by
  rcases n with _ | _ | m
  · exact ⟨1, zero_le_one, fun _ ht ↦ by
      simpa [pow_zero, mul_one] using And.intro (h.integrable ht.1) (h.integral_eq_one h₀ ht.1).le⟩
  · exact ⟨1, zero_le_one, fun _ ht ↦ by
      simpa [pow_one] using And.intro (h.integrable_mul_norm ht.1)
        (h.integral_mul_norm_le_one h₀ hα0.le hα1 ht.1)⟩
  · exact poly_moment_prop_of_init hα0 hα1 h h₀
      (fun k ↦ integrable_mul_norm_pow_of_gaussian h₀.measurable h₀.nonneg hr₀ hinit k) hT m

/-! ### 3. Exact Even-Power Moment Identity (`k ≥ 2`) -/
private lemma wT_even_pow_dom_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    {g : R3 → ℝ} (hg_nn : ∀ v, 0 ≤ g v) {φ : R3 → ℝ} (hφ_nn : ∀ v, 0 ≤ φ v)
    (hφ_le : ∀ v, φ v ≤ ‖v‖ ^ (2 * k)) (r : T3) :
    |wT(g, r) * dQ3(α, φ, r)| ≤ 4 * (2 * 2 ^ k + 1) *
      ((g r.1.1 * (1 + ‖r.1.1‖ ^ (2 * k + 1))) * (g r.1.2 * (1 + ‖r.1.2‖ ^ (2 * k + 1)))) := by
  have hn1 := mem_sphere_zero_iff_norm.mp r.2.2
  have hker : |⟪r.1.1 - r.1.2, r.2.1⟫_ℝ| ≤ ‖r.1.1‖ + ‖r.1.2‖ :=
    ((abs_real_inner_le_norm _ _).trans_eq (by rw [hn1, mul_one])).trans (norm_sub_le _ _)
  have hg1 := hg_nn r.1.1; have hg2 := hg_nn r.1.2
  rw [abs_mul, abs_mul, abs_mul, abs_abs, abs_of_nonneg hg1, abs_of_nonneg hg2]
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul hker
    (dQ_even_pow_abs_le hα0 hα1 hk hφ_nn hφ_le r.1.1 r.1.2 hn1) (abs_nonneg _) (by positivity))
    (mul_nonneg hg1 hg2)
  have h2 := mul_le_mul_of_nonneg_left (poly_pair_prod_le (norm_nonneg r.1.1) (norm_nonneg r.1.2)
    (2 * k)) (mul_nonneg (mul_nonneg hg1 hg2) (by positivity : (0 : ℝ) ≤ 2 * 2 ^ k + 1))
  linarith

/-- Exact weak moment identity for `‖v‖ ^ (2 * k)` (`k ≥ 2`) on `[t₁, t₂]`, derived from
`weak_quad_eq` using `powerLinearTrunc` and dominated convergence as `K → ∞`. -/
theorem weak_even_pow_eq_of_gaussian_init {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h : IsInelasticBoltzmannSolution α f₀ f)
    (h₀ : IsNormalizedInitialDatum f₀) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hinit : Integrable (fun v ↦ f₀ v * Real.exp (r₀ * ‖v‖ ^ 2)) volume)
    {k : ℕ} (hk : 2 ≤ k) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    Integrable (fun q : Q4 ↦ wQ(f, q) * dQ(α, fun v ↦ ‖v‖ ^ (2 * k), q)) μQ(t₁, t₂) ∧
    (∫ v, f t₂ v * ‖v‖ ^ (2 * k)) - (∫ v, f t₁ v * ‖v‖ ^ (2 * k)) =
      (1 / 4 : ℝ) * ∫ q : Q4, wQ(f, q) * dQ(α, fun v ↦ ‖v‖ ^ (2 * k), q) ∂μQ(t₁, t₂) := by
  have := sfinite_μ3; have hT : 0 ≤ t₂ := ht₁.trans ht₁₂
  obtain ⟨B0, hB0, hmom0⟩ := integrable_mul_norm_pow_of_gaussian_init hα0 hα1 h h₀ hr₀ hinit 0 hT
  obtain ⟨_, _, hmom2k⟩ :=
    integrable_mul_norm_pow_of_gaussian_init hα0 hα1 h h₀ hr₀ hinit (2 * k) hT
  obtain ⟨Bp, hBp, hmomp⟩ :=
    integrable_mul_norm_pow_of_gaussian_init hα0 hα1 h h₀ hr₀ hinit (2 * k + 1) hT
  have hmom_1p (s : ℝ) (hs : s ∈ Icc t₁ t₂) :
      Integrable (fun v ↦ f s v * (1 + ‖v‖ ^ (2 * k + 1))) volume ∧
      (∫ v, f s v * (1 + ‖v‖ ^ (2 * k + 1))) ≤ B0 + Bp := by
    obtain ⟨hi0, hl0⟩ := hmom0 s ⟨ht₁.trans hs.1, hs.2⟩
    obtain ⟨hip, hlp⟩ := hmomp s ⟨ht₁.trans hs.1, hs.2⟩
    simp only [pow_zero, mul_one] at hi0 hl0
    obtain ⟨hi', heq⟩ := integrable_mul_one_add_pow hi0 hip; exact ⟨hi', by rw [heq]; linarith⟩
  let Ck : ℝ := 4 * (2 * 2 ^ k + 1)
  let bound : Q4 → ℝ := fun q ↦ Ck *
    ((f q.1 qV1(q) * (1 + ‖qV1(q)‖ ^ (2 * k + 1))) * (f q.1 qV2(q) * (1 + ‖qV2(q)‖ ^ (2 * k + 1))) +
     (f q.1 qV1(q) * (1 + ‖qV1(q)‖ ^ (2 * k + 1))) * (f q.1 qV2(q) * (1 + ‖qV2(q)‖ ^ (2 * k + 1))))
  have hbound_meas : Measurable bound := by
    have hf1 : Measurable fun q : Q4 ↦ f q.1 qV1(q) :=
      h.measurable.comp (by fun_prop : Continuous fun q : Q4 ↦ (q.1, qV1(q))).measurable
    have hf2 : Measurable fun q : Q4 ↦ f q.1 qV2(q) :=
      h.measurable.comp (by fun_prop : Continuous fun q : Q4 ↦ (q.1, qV2(q))).measurable
    exact measurable_const.mul (((hf1.mul (by fun_prop)).mul (hf2.mul (by fun_prop))).add
      ((hf1.mul (by fun_prop)).mul (hf2.mul (by fun_prop))))
  have hbound_int : Integrable bound μQ(t₁, t₂) := (integrable_quad_of_slice_pair
    (fun s hs _ ↦ mul_nonneg (h.nonneg s hs _) (by positivity))
    (fun s hs _ ↦ mul_nonneg (h.nonneg s hs _) (by positivity))
    t₁ t₂ ht₁ hbound_meas Ck (B0 + Bp) (B0 + Bp) (by positivity) (add_nonneg hB0 hBp)
    hmom_1p hmom_1p fun s hs r ↦ by
      have hf1 := h.nonneg s (ht₁.trans hs.1) r.1.1; have hf2 := h.nonneg s (ht₁.trans hs.1) r.1.2
      rw [abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ Ck) (by positivity))]).1
  have hdom_any {φ : R3 → ℝ} (hφ_nn : ∀ v, 0 ≤ φ v) (hφ_le : ∀ v, φ v ≤ ‖v‖ ^ (2 * k))
      (s : ℝ) (hs : s ∈ Icc t₁ t₂) (r : T3) : |wQ(f, (s, r)) * dQ(α, φ, (s, r))| ≤ bound (s, r) :=
    (wT_even_pow_dom_le hα0.le hα1 (by omega) (h.nonneg s (ht₁.trans hs.1)) hφ_nn hφ_le r).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg
        (mul_nonneg (h.nonneg s (ht₁.trans hs.1) _) (by positivity))
        (mul_nonneg (h.nonneg s (ht₁.trans hs.1) _) (by positivity)))) (by positivity))
  have hk_real : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hlim_int : Integrable (fun q : Q4 ↦ wQ(f, q) * dQ(α, fun v ↦ ‖v‖ ^ (2 * k), q)) μQ(t₁, t₂) :=
    hbound_int.mono' ((measurable_wQ h.measurable).mul
      (measurable_dQ α (continuous_norm.pow _).measurable)).aestronglyMeasurable
      (ae_fst_mem_Icc_prod.mono fun ⟨s, r⟩ hs ↦ (Real.norm_eq_abs _).symm ▸
        hdom_any (fun v ↦ pow_nonneg (norm_nonneg v) _) (fun _ ↦ le_rfl) s hs r)
  refine ⟨hlim_int, ?_⟩
  let φM : ℕ → R3 → ℝ := fun M v ↦ powerLinearTrunc (k : ℝ) ((M : ℝ) + 1) (‖v‖ ^ 2)
  have hk2 : 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; ring
  have hM_weak (M : ℕ) : (∫ v, f t₂ v * φM M v) - (∫ v, f t₁ v * φM M v) =
      (1 / 4 : ℝ) * ∫ q : Q4, wQ(f, q) * dQ(α, φM M, q) ∂μQ(t₁, t₂) := by
    have hK : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hφ_m : Measurable (φM M) := trunc_sq_meas hk_real hK
    have hmax_int : Integrable (fun q : Q4 ↦ wQ(f, q) * max dQ(α, φM M, q) 0) μQ(t₁, t₂) :=
      hbound_int.mono' ((measurable_wQ h.measurable).mul
        ((measurable_dQ α hφ_m).max measurable_const)).aestronglyMeasurable
        (ae_fst_mem_Icc_prod.mono fun ⟨s, r⟩ hs ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _)
            (h.nonneg s (ht₁.trans hs.1) _)) (h.nonneg s (ht₁.trans hs.1) _)) (le_max_right _ 0))]
          have hle := hdom_any (trunc_sq_nonneg hk_real hK) (trunc_sq_le_pow hk_real hK hk2) s hs r
          rcases le_total dQ(α, φM M, (s, r)) 0 with hd0 | hd0
          · rw [max_eq_right hd0, mul_zero]; exact (abs_nonneg _).trans hle
          · rw [max_eq_left hd0]; exact (le_abs_self _).trans hle)
    exact (h.weak_quad_eq ht₁ ht₁₂ hφ_m (trunc_sq_quad_bound hk_real hK) hmax_int).2
  have htend_v (t : ℝ) (ht : t ∈ Icc 0 t₂) :
      Tendsto (fun M ↦ ∫ v, f t v * φM M v) atTop (𝓝 (∫ v, f t v * ‖v‖ ^ (2 * k))) :=
    tendsto_integral_of_dominated_convergence (fun v ↦ f t v * ‖v‖ ^ (2 * k))
      (fun M ↦ ((h.measurable_time_slice t).mul (trunc_sq_meas hk_real
        (by positivity : (0 : ℝ) < M + 1))).aestronglyMeasurable)
      (hmom2k t ht).1 (fun M ↦ ae_of_all _ fun v ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg t ht.1 v),
          abs_of_nonneg (trunc_sq_nonneg hk_real (by positivity) v)]
        exact mul_le_mul_of_nonneg_left (trunc_sq_le_pow hk_real (by positivity) hk2 v)
          (h.nonneg t ht.1 v))
      (ae_of_all _ fun v ↦ (trunc_tendsto v hk_real hk2).const_mul (f t v))
  have htend_q : Tendsto (fun M ↦ (1 / 4 : ℝ) * ∫ q : Q4, wQ(f, q) * dQ(α, φM M, q) ∂μQ(t₁, t₂))
      atTop (𝓝 ((1 / 4 : ℝ) *
        ∫ q : Q4, wQ(f, q) * dQ(α, fun v ↦ ‖v‖ ^ (2 * k), q) ∂μQ(t₁, t₂))) :=
    (tendsto_integral_of_dominated_convergence bound (fun M ↦ ((measurable_wQ h.measurable).mul
      (measurable_dQ α (trunc_sq_meas hk_real
        (by positivity : (0 : ℝ) < M + 1)))).aestronglyMeasurable)
      hbound_int (fun M ↦ ae_fst_mem_Icc_prod.mono fun ⟨s, r⟩ hs ↦
        (Real.norm_eq_abs _).symm ▸ hdom_any (trunc_sq_nonneg hk_real (by positivity))
          (trunc_sq_le_pow hk_real (by positivity) hk2) s hs r)
      (ae_of_all _ fun q ↦ by
        have ht (v : R3) : Tendsto (fun M ↦ φM M v) atTop (𝓝 (‖v‖ ^ (2 * k))) :=
          trunc_tendsto v hk_real hk2
        exact (((((ht _).add (ht _)).sub (ht _)).sub (ht _))).const_mul (wQ(f, q)))).const_mul _
  exact tendsto_nhds_unique (((htend_v t₂ ⟨hT, le_rfl⟩).sub
    (htend_v t₁ ⟨ht₁, ht₁₂⟩)).congr hM_weak) htend_q

/-! ### 4. Povzner Spherical Inequality (`k ≥ 2`) -/
private lemma elastic_sigma_norm_sq_add_sub (v vStar : R3) :
    ∃ c : S2, ∃ h : ℝ, 0 ≤ h ∧ h ≤ (‖v‖ ^ 2 + ‖vStar‖ ^ 2) / 2 ∧ ∀ σ : S2,
      ‖inelasticPostVelSigma 1 v vStar σ.1‖ ^ 2 = (‖v‖ ^ 2 + ‖vStar‖ ^ 2) / 2 + h * ⟪c.1, σ.1⟫_ℝ ∧
      ‖inelasticPostVelStarSigma 1 v vStar σ.1‖ ^ 2 =
        (‖v‖ ^ 2 + ‖vStar‖ ^ 2) / 2 - h * ⟪c.1, σ.1⟫_ℝ := by
  let vc : R3 := (1 / 2 : ℝ) • (v + vStar); let r : ℝ := (1 / 2 : ℝ) * ‖v - vStar‖
  have hpar : ‖vc‖ ^ 2 + r ^ 2 = (‖v‖ ^ 2 + ‖vStar‖ ^ 2) / 2 := by
    have h1 : ‖vc‖ ^ 2 = (1 / 4 : ℝ) * ‖v + vStar‖ ^ 2 := by
      rw [show vc = (1 / 2 : ℝ) • (v + vStar) from rfl, norm_smul,
        Real.norm_of_nonneg (by norm_num)]; ring
    have h2 : r ^ 2 = (1 / 4 : ℝ) * ‖v - vStar‖ ^ 2 := by dsimp only [r]; ring
    rw [h1, h2, norm_add_sq_real, norm_sub_sq_real]; ring
  have hsq (σ : S2) (s : ℝ) (hs : s = 1 ∨ s = -1) :
      ‖vc + (s * r) • σ.1‖ ^ 2 = (‖v‖ ^ 2 + ‖vStar‖ ^ 2) / 2 + s * (2 * r * ⟪vc, σ.1⟫_ℝ) := by
    have hσ1 : ‖(s * r) • σ.1‖ ^ 2 = r ^ 2 := by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp σ.2, mul_one, Real.norm_eq_abs, sq_abs, mul_pow]
      rcases hs with rfl | rfl <;> ring
    rw [norm_add_sq_real, hσ1, inner_smul_right, ← hpar]; ring
  have hpos (σ : S2) : ‖inelasticPostVelSigma 1 v vStar σ.1‖ ^ 2 =
      (‖v‖ ^ 2 + ‖vStar‖ ^ 2) / 2 + 2 * r * ⟪vc, σ.1⟫_ℝ := by
    simpa [inelasticPostVelSigma_def, restitutionBeta_one, vc, r, mul_assoc] using
      hsq σ 1 (Or.inl rfl)
  have hneg (σ : S2) : ‖inelasticPostVelStarSigma 1 v vStar σ.1‖ ^ 2 =
      (‖v‖ ^ 2 + ‖vStar‖ ^ 2) / 2 - 2 * r * ⟪vc, σ.1⟫_ℝ := by
    have heq : inelasticPostVelStarSigma 1 v vStar σ.1 = vc + (-1 * r) • σ.1 := by
      simp only [inelasticPostVelStarSigma_def, restitutionBeta_one, sub_self, zero_div, zero_smul,
        sub_zero, vc, r]; module
    have h := hsq σ (-1) (Or.inr rfl); rw [← heq] at h; linarith
  by_cases hvc : vc = 0
  · exact ⟨⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩, 0, le_rfl,
      by positivity, fun σ ↦ by rw [hpos σ, hneg σ, hvc]; simp⟩
  · refine ⟨⟨‖vc‖⁻¹ • vc, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hvc)⟩,
      2 * r * ‖vc‖, by dsimp only [r]; positivity, by linarith [hpar, sq_nonneg (‖vc‖ - r)],
      fun σ ↦ ?_⟩
    have hin : 2 * r * ‖vc‖ * ⟪‖vc‖⁻¹ • vc, σ.1⟫_ℝ = 2 * r * ⟪vc, σ.1⟫_ℝ := by
      rw [inner_smul_left, conj_trivial]; field_simp [norm_ne_zero_iff.mpr hvc]
    exact ⟨by rw [hpos σ, hin], by rw [hneg σ, hin]⟩
private lemma binomial_even_sum_le {A B : ℝ} (hB0 : 0 ≤ B) (hBA : B ≤ A) (k : ℕ) (t : ℝ) :
    (A + B * t) ^ k + (A - B * t) ^ k ≤ A ^ k * ((1 + t) ^ k + (1 - t) ^ k) := by
  have hA : 0 ≤ A := hB0.trans hBA
  have hsum (C : ℝ) : (A + C * t) ^ k + (A - C * t) ^ k = ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * A ^ j * C ^ (k - j) * (t ^ (k - j) + (-t) ^ (k - j)) := by
    rw [sub_eq_add_neg, add_pow, add_pow, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [mul_pow, show -(C * t) = C * (-t) by ring, mul_pow]; ring
  rw [hsum B, show A ^ k * ((1 + t) ^ k + (1 - t) ^ k) = (A + A * t) ^ k + (A - A * t) ^ k by
    rw [mul_add, ← mul_pow, ← mul_pow]; ring, hsum A]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rcases Nat.even_or_odd (k - j) with ⟨m, hm⟩ | hodd
  · have : 0 ≤ t ^ (k - j) + (-t) ^ (k - j) := by
      rw [hm, ← two_mul, Even.neg_pow (even_two_mul m) t]
      nlinarith [Even.pow_nonneg (even_two_mul m) t]
    gcongr
  · simp [Odd.neg_pow hodd t]
private lemma elastic_sigma_pow_integral_le (v vStar : R3) (k : ℕ) :
    (∫ σ : S2, (‖inelasticPostVelSigma 1 v vStar σ.1‖ ^ (2 * k) +
        ‖inelasticPostVelStarSigma 1 v vStar σ.1‖ ^ (2 * k)) ∂μS) ≤
      (4 * Real.pi) * (2 / ((k : ℝ) + 1)) * (‖v‖ ^ 2 + ‖vStar‖ ^ 2) ^ k := by
  obtain ⟨c, h, hh0, hhE, heq⟩ := elastic_sigma_norm_sq_add_sub v vStar
  let E : ℝ := ‖v‖ ^ 2 + ‖vStar‖ ^ 2
  have hcongr : (fun σ : S2 ↦ ‖inelasticPostVelSigma 1 v vStar σ.1‖ ^ (2 * k) +
      ‖inelasticPostVelStarSigma 1 v vStar σ.1‖ ^ (2 * k)) =
      fun σ : S2 ↦ (E / 2 + h * ⟪c.1, σ.1⟫_ℝ) ^ k + (E / 2 - h * ⟪c.1, σ.1⟫_ℝ) ^ k :=
    funext fun σ ↦ by rw [pow_mul, pow_mul, (heq σ).1, (heq σ).2]
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ (E / 2 + h * t) ^ k + (E / 2 - h * t) ^ k)
      volume (-1) 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ (E / 2) ^ k * ((1 + t) ^ k + (1 - t) ^ k))
      volume (-1) 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  have h1s : (∫ t in (-1 : ℝ)..1, (1 + t) ^ k) = 2 ^ (k + 1) / ((k : ℝ) + 1) := by
    rw [show (∫ t in (-1 : ℝ)..1, (1 + t) ^ k) = ∫ t in (-1 : ℝ)..1, (t + 1) ^ k from
        intervalIntegral.integral_congr fun _ _ ↦ by ring,
      intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u ^ k) 1,
      show (-1 : ℝ) + 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num, integral_pow,
      zero_pow (Nat.succ_ne_zero k), sub_zero]
  have h2s : (∫ t in (-1 : ℝ)..1, (1 - t) ^ k) = 2 ^ (k + 1) / ((k : ℝ) + 1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ k) 1, show (1 : ℝ) - 1 = 0 by
      norm_num, show (1 : ℝ) - (-1) = 2 by norm_num, integral_pow, zero_pow (Nat.succ_ne_zero k),
      sub_zero]
  have hadd := intervalIntegral.integral_add (μ := volume)
    (Continuous.intervalIntegrable (by fun_prop : Continuous fun t : ℝ ↦ (1 + t) ^ k) (-1) 1)
    (Continuous.intervalIntegrable (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ k) (-1) 1)
  have hivl : (∫ t in (-1 : ℝ)..1, ((1 + t) ^ k + (1 - t) ^ k)) = 4 * 2 ^ k / ((k : ℝ) + 1) := by
    rw [hadd, h1s, h2s, pow_succ]; ring
  rw [hcongr, sphereMeasure_def, MvPolynomial.integral_toSphere_comp_inner_fin_three c hint_lhs]
  have hmono := intervalIntegral.integral_mono (by norm_num : (-1 : ℝ) ≤ 1) hint_lhs hint_rhs
    fun t ↦ binomial_even_sum_le hh0 hhE k t
  rw [intervalIntegral.integral_const_mul, hivl] at hmono
  have hE : (E / 2) ^ k * 2 ^ k = E ^ k := by rw [← mul_pow, div_mul_cancel₀ _ two_ne_zero]
  refine (mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 2 * Real.pi)).trans_eq ?_
  calc 2 * Real.pi * ((E / 2) ^ k * (4 * 2 ^ k / ((k : ℝ) + 1)))
      = 8 * Real.pi / ((k : ℝ) + 1) * ((E / 2) ^ k * 2 ^ k) := by ring
    _ = (4 * Real.pi) * (2 / ((k : ℝ) + 1)) * E ^ k := by rw [hE]; ring
private lemma inelastic_sigma_pow_integral_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (v vStar : R3) (k : ℕ) :
    (∫ σ : S2, (‖inelasticPostVelSigma α v vStar σ.1‖ ^ (2 * k) +
        ‖inelasticPostVelStarSigma α v vStar σ.1‖ ^ (2 * k)) ∂μS) ≤
      4 * Real.pi * ((1 - restitutionBeta α) * (‖v‖ ^ (2 * k) + ‖vStar‖ ^ (2 * k)) +
        restitutionBeta α * (2 / ((k : ℝ) + 1)) * (‖v‖ ^ 2 + ‖vStar‖ ^ 2) ^ k) := by
  let β := restitutionBeta α
  have hβ0 : 0 ≤ β := (half_lt_restitutionBeta hα0).le.trans' (by norm_num)
  have hβ1 : β ≤ 1 := restitutionBeta_le_one hα1
  have hc1 : Integrable (fun σ : S2 ↦ ‖inelasticPostVelSigma α v vStar σ.1‖ ^ (2 * k) +
      ‖inelasticPostVelStarSigma α v vStar σ.1‖ ^ (2 * k)) μS := (by
    simp only [inelasticPostVelSigma_def, inelasticPostVelStarSigma_def]; fun_prop :
      Continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc2 : Integrable (fun σ : S2 ↦ ‖inelasticPostVelSigma 1 v vStar σ.1‖ ^ (2 * k) +
      ‖inelasticPostVelStarSigma 1 v vStar σ.1‖ ^ (2 * k)) μS := (by
    simp only [inelasticPostVelSigma_def, inelasticPostVelStarSigma_def]; fun_prop :
      Continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hconv (x y : R3) : ‖(1 - β) • x + β • y‖ ^ (2 * k) ≤
      (1 - β) * ‖x‖ ^ (2 * k) + β * ‖y‖ ^ (2 * k) := by
    have h1 := (norm_add_le ((1 - β) • x) (β • y)).trans (by rw [norm_smul, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr hβ1), Real.norm_of_nonneg hβ0])
    have h2 := (convexOn_pow (𝕜 := ℝ) (2 * k)).2 (mem_Ici.mpr (norm_nonneg x))
      (mem_Ici.mpr (norm_nonneg y)) (sub_nonneg.mpr hβ1) hβ0 (by ring)
    simp only [smul_eq_mul] at h2; exact (pow_le_pow_left₀ (norm_nonneg _) h1 _).trans h2
  have hσ_conv (σ : S2) : ‖inelasticPostVelSigma α v vStar σ.1‖ ^ (2 * k) +
      ‖inelasticPostVelStarSigma α v vStar σ.1‖ ^ (2 * k) ≤
      (1 - β) * (‖v‖ ^ (2 * k) + ‖vStar‖ ^ (2 * k)) + β * (‖inelasticPostVelSigma 1 v vStar σ.1‖ ^
        (2 * k) + ‖inelasticPostVelStarSigma 1 v vStar σ.1‖ ^ (2 * k)) := by
    have he1 : inelasticPostVelSigma α v vStar σ.1 =
        (1 - β) • v + β • inelasticPostVelSigma 1 v vStar σ.1 := by
      simp only [inelasticPostVelSigma_def, restitutionBeta_one, sub_self, zero_div, zero_smul,
        add_zero, one_div, β]; module
    have he2 : inelasticPostVelStarSigma α v vStar σ.1 =
        (1 - β) • vStar + β • inelasticPostVelStarSigma 1 v vStar σ.1 := by
      simp only [inelasticPostVelStarSigma_def, restitutionBeta_one, sub_self, zero_div, zero_smul,
        sub_zero, one_div, β]; module
    linarith [he1 ▸ hconv v (inelasticPostVelSigma 1 v vStar σ.1),
      he2 ▸ hconv vStar (inelasticPostVelStarSigma 1 v vStar σ.1)]
  have hmono := integral_mono hc1 ((integrable_const _).add (hc2.const_mul β)) hσ_conv
  have hadd := integral_add (integrable_const ((1 - β) * (‖v‖ ^ (2 * k) + ‖vStar‖ ^ (2 * k))))
    (hc2.const_mul β)
  dsimp only [Pi.add_apply] at hadd hmono
  rw [hadd, integral_const, smul_eq_mul, ← sphereArea_def, sphereArea_three, integral_const_mul]
    at hmono
  linarith [mul_le_mul_of_nonneg_left (elastic_sigma_pow_integral_le v vStar k) hβ0]
private lemma integral_sphereThree_inelastic_pow_diff_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (v vStar : R3) {k : ℕ} (hk : 2 ≤ k) :
    (∫ n : S2, |⟪v - vStar, n.1⟫_ℝ| * (‖postV α v vStar n.1‖ ^ (2 * k) +
        ‖postVStar α v vStar n.1‖ ^ (2 * k) - ‖v‖ ^ (2 * k) - ‖vStar‖ ^ (2 * k)) ∂μS) ≤
      2 * Real.pi * ‖v - vStar‖ * (-(1 / 6 : ℝ) * (‖v‖ ^ (2 * k) + ‖vStar‖ ^ (2 * k)) +
        (2 / ((k : ℝ) + 1)) * ∑ j ∈ Finset.Ico 1 k,
          (k.choose j : ℝ) * ‖v‖ ^ (2 * (k - j)) * ‖vStar‖ ^ (2 * j)) := by
  let fpos : S2 → ℝ := fun n ↦
    |⟪v - vStar, n.1⟫_ℝ| * (‖postV α v vStar n.1‖ ^ (2 * k) + ‖postVStar α v vStar n.1‖ ^ (2 * k))
  let fneg : S2 → ℝ := fun n ↦ |⟪v - vStar, n.1⟫_ℝ| * (‖v‖ ^ (2 * k) + ‖vStar‖ ^ (2 * k))
  have hpos_int : Integrable fpos μS := ((by
    dsimp only [fpos]; simp only [inelasticPostVel_def, inelasticPostVelStar_def]
    fun_prop : Continuous fpos)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hneg_int : Integrable fneg μS := (((continuous_const.inner continuous_subtype_val).abs).mul
    continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsplit : (∫ n : S2, |⟪v - vStar, n.1⟫_ℝ| * (‖postV α v vStar n.1‖ ^ (2 * k) +
      ‖postVStar α v vStar n.1‖ ^ (2 * k) - ‖v‖ ^ (2 * k) - ‖vStar‖ ^ (2 * k)) ∂μS) =
      (∫ n : S2, fpos n ∂μS) - (∫ n : S2, fneg n ∂μS) := by
    rw [← integral_sub hpos_int hneg_int]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  have hneg_eval : (∫ n : S2, fneg n ∂μS) =
      2 * Real.pi * ‖v - vStar‖ * (‖v‖ ^ (2 * k) + ‖vStar‖ ^ (2 * k)) := by
    dsimp only [fneg]; rw [integral_mul_const, integral_sphereThree_abs_inner]
  have hdoubling : (∫ n : S2, fpos n ∂μS) = (1 / 2 : ℝ) * ‖v - vStar‖ *
      ∫ σ : S2, (‖inelasticPostVelSigma α v vStar σ.1‖ ^ (2 * k) +
        ‖inelasticPostVelStarSigma α v vStar σ.1‖ ^ (2 * k)) ∂μS := by
    by_cases hne : v = vStar
    · subst hne; simp [fpos]
    · let u : S2 := ⟨‖vStar - v‖⁻¹ • (vStar - v),
        mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (sub_ne_zero.mpr (Ne.symm hne)))⟩
      let Φ : R3 → ℝ := fun w ↦
        ‖inelasticPostVelSigma α v vStar w‖ ^ (2 * k) +
          ‖inelasticPostVelStarSigma α v vStar w‖ ^ (2 * k)
      have hΦ_int : Integrable (fun σ : S2 ↦ Φ σ.1) μS :=
        ((by dsimp only [Φ]; simp only [inelasticPostVelSigma_def, inelasticPostVelStarSigma_def]
             fun_prop : Continuous Φ).comp
          continuous_subtype_val).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have hcongr : fpos = fun n : S2 ↦
          ‖v - vStar‖ * (|⟪u.1, n.1⟫_ℝ| * Φ (collisionSigmaDir u.1 n.1)) := by
        ext n; dsimp only [fpos, Φ]
        have hu : ‖v - vStar‖ • u.1 = -(v - vStar) := by
          change ‖v - vStar‖ • (‖vStar - v‖⁻¹ • (vStar - v)) = -(v - vStar)
          rw [norm_sub_rev vStar v, smul_smul,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)), one_smul]; abel
        have h := congrArg (fun x : R3 ↦ |⟪x, n.1⟫_ℝ|) hu
        simp only [inner_smul_left, conj_trivial, abs_mul, abs_of_nonneg (norm_nonneg _),
          inner_neg_left, abs_neg] at h
        rw [← h, inelasticPostVel_eq_sigma_collisionSigmaDir α hne n.1,
          inelasticPostVelStar_eq_sigma_collisionSigmaDir α hne n.1]; ring
      rw [hcongr, integral_const_mul,
        integral_sphereThree_abs_inner_collisionSigmaDir u hΦ_int]; ring
  have hbinom : (‖v‖ ^ 2 + ‖vStar‖ ^ 2) ^ k = (‖v‖ ^ (2 * k) + ‖vStar‖ ^ (2 * k)) +
      ∑ j ∈ Finset.Ico 1 k, (k.choose j : ℝ) * ‖v‖ ^ (2 * (k - j)) * ‖vStar‖ ^ (2 * j) := by
    rw [add_comm, add_pow, Finset.sum_range_succ, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
      Nat.sub_self, Nat.choose_self, ← pow_mul, zero_add]
    have hswap : ∑ j ∈ Finset.Ico 1 k, (‖vStar‖ ^ 2) ^ j * (‖v‖ ^ 2) ^ (k - j) * (k.choose j : ℝ) =
        ∑ j ∈ Finset.Ico 1 k, (k.choose j : ℝ) * ‖v‖ ^ (2 * (k - j)) * ‖vStar‖ ^ (2 * j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, ← pow_mul]; ring
    simp only [← pow_mul] at hswap; rw [hswap]; ring
  let β := restitutionBeta α
  have hcoeff : -β + β * (2 / ((k : ℝ) + 1)) ≤ -(1 / 6 : ℝ) := by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hβ_gt := half_lt_restitutionBeta hα0
    rw [← mul_neg_one β, ← mul_add,
      show (-1 + 2 / ((k : ℝ) + 1)) = -(((k : ℝ) - 1) / ((k : ℝ) + 1)) by field_simp; ring]
    have hfrac : 1 / 3 ≤ ((k : ℝ) - 1) / ((k : ℝ) + 1) := by rw [le_div_iff₀ hk1]; linarith
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right hcoeff
    (by positivity : 0 ≤ ‖v‖ ^ (2 * k) + ‖vStar‖ ^ (2 * k))
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (by positivity : 0 ≤ 2 / ((k : ℝ) + 1)) (restitutionBeta_le_one hα1))
    (Finset.sum_nonneg fun (j : ℕ) _ ↦ by positivity : 0 ≤ ∑ j ∈ Finset.Ico 1 k,
      (k.choose j : ℝ) * ‖v‖ ^ (2 * (k - j)) * ‖vStar‖ ^ (2 * j))
  have hinner : (1 - β) * (‖v‖ ^ (2 * k) + ‖vStar‖ ^ (2 * k)) + β * (2 / ((k : ℝ) + 1)) *
      (‖v‖ ^ 2 + ‖vStar‖ ^ 2) ^ k - (‖v‖ ^ (2 * k) + ‖vStar‖ ^ (2 * k)) ≤
      -(1 / 6 : ℝ) * (‖v‖ ^ (2 * k) + ‖vStar‖ ^ (2 * k)) + (2 / ((k : ℝ) + 1)) *
        ∑ j ∈ Finset.Ico 1 k, (k.choose j : ℝ) * ‖v‖ ^ (2 * (k - j)) * ‖vStar‖ ^ (2 * j) := by
    rw [hbinom]; calc _ = (-β + β * (2 / ((k : ℝ) + 1))) * (‖v‖ ^ (2 * k) + ‖vStar‖ ^ (2 * k)) +
        β * (2 / ((k : ℝ) + 1)) * ∑ j ∈ Finset.Ico 1 k,
          (k.choose j : ℝ) * ‖v‖ ^ (2 * (k - j)) * ‖vStar‖ ^ (2 * j) := by ring
      _ ≤ _ := add_le_add h1 h2
  have hcomb : (1 / 2 : ℝ) * ‖v - vStar‖ *
      (4 * Real.pi * ((1 - β) * (‖v‖ ^ (2 * k) + ‖vStar‖ ^ (2 * k)) +
        β * (2 / ((k : ℝ) + 1)) * (‖v‖ ^ 2 + ‖vStar‖ ^ 2) ^ k)) -
      2 * Real.pi * ‖v - vStar‖ * (‖v‖ ^ (2 * k) + ‖vStar‖ ^ (2 * k)) ≤ _ :=
    (mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 2 * Real.pi * ‖v - vStar‖)).trans'
      (by ring_nf; exact le_rfl)
  rw [hsplit, hdoubling, hneg_eval]
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left
    (inelastic_sigma_pow_integral_le hα0 hα1 v vStar k) (by positivity)) _).trans hcomb

/-! ### 5. Bobylev / MMR Barrier Closure and Uniform Gaussian Moment Bound -/
private lemma slice_negTerm_integral_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h : IsInelasticBoltzmannSolution α f₀ f)
    (h₀ : IsNormalizedInitialDatum f₀) {s : ℝ} (hs : 0 ≤ s)
    (hf_poly : ∀ n : ℕ, Integrable (fun v ↦ f s v * ‖v‖ ^ n) volume) (k : ℕ) :
    Integrable (fun p : R3 × R3 ↦ -(Real.pi / 3) *
        (f s p.1 * f s p.2 * ‖p.1 - p.2‖ * (‖p.1‖ ^ (2 * k) + ‖p.2‖ ^ (2 * k))))
      (volume.prod volume) ∧
    (∫ p : R3 × R3, -(Real.pi / 3) *
        (f s p.1 * f s p.2 * ‖p.1 - p.2‖ * (‖p.1‖ ^ (2 * k) + ‖p.2‖ ^ (2 * k)))
        ∂(volume.prod volume)) ≤
      -(2 * Real.pi / 3) * ((∫ v, f s v * ‖v‖ ^ (2 * k + 1)) - ∫ v, f s v * ‖v‖ ^ (2 * k)) := by
  have hi_1p : Integrable (fun v ↦ f s v * (1 + ‖v‖ ^ (2 * k + 1))) volume :=
    (integrable_mul_one_add_pow (by simpa [pow_zero] using hf_poly 0) (hf_poly (2 * k + 1))).1
  let g₁ : R3 × R3 → ℝ := fun p ↦ f s p.1 * f s p.2 * ‖p.1 - p.2‖ * ‖p.1‖ ^ (2 * k)
  let g₂ : R3 × R3 → ℝ := fun p ↦ f s p.1 * f s p.2 * ‖p.1 - p.2‖ * ‖p.2‖ ^ (2 * k)
  have hg1_meas : Measurable g₁ := (((h.measurable_time_slice s).comp continuous_fst.measurable).mul
    ((h.measurable_time_slice s).comp continuous_snd.measurable)).mul (by fun_prop) |>.mul
    (by fun_prop)
  have hg1_int : Integrable g₁ (volume.prod volume) := ((hi_1p.mul_prod hi_1p).const_mul 4).mono'
    hg1_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ by
      have hf12 := mul_nonneg (h.nonneg s hs p.1) (h.nonneg s hs p.2)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hf12 (norm_nonneg _))
        (pow_nonneg (norm_nonneg _) _))]
      have h1 : g₁ p ≤ f s p.1 * f s p.2 *
          ((‖p.1‖ + ‖p.2‖) * (‖p.1‖ ^ (2 * k) + ‖p.2‖ ^ (2 * k))) := by
        have hm := mul_le_mul (norm_sub_le p.1 p.2)
          (le_add_of_nonneg_right (pow_nonneg (norm_nonneg p.2) (2 * k)))
          (pow_nonneg (norm_nonneg p.1) (2 * k)) (by positivity)
        exact (mul_le_mul_of_nonneg_left hm hf12).trans_eq' (by dsimp [g₁]; ring)
      have h2 := mul_le_mul_of_nonneg_left
        (poly_pair_prod_le (norm_nonneg p.1) (norm_nonneg p.2) (2 * k)) hf12
      exact h1.trans (by linarith))
  have hg2_int : Integrable g₂ (volume.prod volume) :=
    ((Measure.measurePreserving_swap (μ := (volume : Measure R3))
      (ν := (volume : Measure R3))).integrable_comp_emb
      (Homeomorph.prodComm R3 R3).measurableEmbedding).mpr hg1_int |>.congr (ae_of_all _ fun p ↦ by
        dsimp only [Function.comp_apply, g₁, g₂, Prod.swap]; rw [norm_sub_rev]; ring)
  have hg2_eq : (∫ p : R3 × R3, g₂ p ∂(volume.prod volume)) =
      ∫ p : R3 × R3, g₁ p ∂(volume.prod volume) := by
    rw [← (Measure.measurePreserving_swap (μ := (volume : Measure R3))
      (ν := (volume : Measure R3))).integral_comp
      (Homeomorph.prodComm R3 R3).measurableEmbedding g₁]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      dsimp only [g₁, g₂, Prod.swap]; rw [norm_sub_rev]; ring)
  have hneg_eq : (fun p : R3 × R3 ↦ -(Real.pi / 3) * (f s p.1 * f s p.2 * ‖p.1 - p.2‖ *
      (‖p.1‖ ^ (2 * k) + ‖p.2‖ ^ (2 * k)))) =
      fun p : R3 × R3 ↦ -(Real.pi / 3) * (g₁ p + g₂ p) :=
    funext fun _ ↦ by dsimp only [g₁, g₂]; ring
  refine ⟨hneg_eq ▸ (hg1_int.add hg2_int).const_mul _, ?_⟩
  have h1 : Integrable (fun p : R3 × R3 ↦ f s p.1 * ‖p.1‖ ^ (2 * k + 1) * f s p.2)
      (volume.prod volume) := ((hf_poly (2 * k + 1)).mul_prod (hf_poly 0)).congr
    (ae_of_all _ fun _ ↦ by simp [pow_zero, mul_one])
  have h2 : Integrable (fun p : R3 × R3 ↦ f s p.1 * ‖p.1‖ ^ (2 * k) * (f s p.2 * ‖p.2‖))
      (volume.prod volume) := ((hf_poly (2 * k)).mul_prod (hf_poly 1)).congr
    (ae_of_all _ fun _ ↦ by simp [pow_one])
  have hlow_le := integral_mono (h1.sub h2) hg1_int fun p ↦ by
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_iff_le_add'.mpr (norm_le_norm_add_norm_sub' p.1 p.2))
      (mul_nonneg (h.nonneg s hs p.1) (h.nonneg s hs p.2))) (pow_nonneg (norm_nonneg p.1) (2 * k))
    change f s p.1 * ‖p.1‖ ^ (2 * k + 1) * f s p.2 -
        f s p.1 * ‖p.1‖ ^ (2 * k) * (f s p.2 * ‖p.2‖) ≤ g₁ p
    dsimp only [g₁]; rw [pow_succ]; linarith
  have hlow_le' : (∫ p : R3 × R3, f s p.1 * ‖p.1‖ ^ (2 * k + 1) * f s p.2 ∂(volume.prod volume)) -
      ∫ p : R3 × R3, f s p.1 * ‖p.1‖ ^ (2 * k) * (f s p.2 * ‖p.2‖) ∂(volume.prod volume) ≤
      ∫ p : R3 × R3, g₁ p ∂(volume.prod volume) := (integral_sub h1 h2).symm.trans_le hlow_le
  rw [integral_prod_mul (fun v ↦ f s v * ‖v‖ ^ (2 * k + 1)) (fun v ↦ f s v),
    integral_prod_mul (fun v ↦ f s v * ‖v‖ ^ (2 * k)) (fun v ↦ f s v * ‖v‖),
    h.integral_eq_one h₀ hs, mul_one] at hlow_le'
  have hM1 := h.integral_mul_norm_le_one h₀ hα0 hα1 hs
  have hM2k_nn : 0 ≤ ∫ v, f s v * ‖v‖ ^ (2 * k) :=
    integral_nonneg fun v ↦ mul_nonneg (h.nonneg s hs v) (pow_nonneg (norm_nonneg _) _)
  have hlow_2 : (∫ v, f s v * ‖v‖ ^ (2 * k + 1)) - ∫ v, f s v * ‖v‖ ^ (2 * k) ≤
      ∫ p : R3 × R3, g₁ p ∂(volume.prod volume) := by nlinarith
  rw [hneg_eq, integral_const_mul, integral_add hg1_int hg2_int, hg2_eq]; nlinarith [Real.pi_pos]
private lemma slice_posTerm_integral_eq {f : ℝ → R3 → ℝ} (s : ℝ)
    (hf_poly : ∀ n : ℕ, Integrable (fun v ↦ f s v * ‖v‖ ^ n) volume) (k : ℕ) :
    Integrable (fun p : R3 × R3 ↦ (4 * Real.pi / ((k : ℝ) + 1)) * (f s p.1 * f s p.2 *
      (‖p.1‖ + ‖p.2‖) * ∑ j ∈ Finset.Ico 1 k,
        (k.choose j : ℝ) * ‖p.1‖ ^ (2 * (k - j)) * ‖p.2‖ ^ (2 * j))) (volume.prod volume) ∧
    (∫ p : R3 × R3, (4 * Real.pi / ((k : ℝ) + 1)) * (f s p.1 * f s p.2 * (‖p.1‖ + ‖p.2‖) *
        ∑ j ∈ Finset.Ico 1 k, (k.choose j : ℝ) * ‖p.1‖ ^ (2 * (k - j)) * ‖p.2‖ ^ (2 * j))
        ∂(volume.prod volume)) = (8 * Real.pi / ((k : ℝ) + 1)) * ∑ j ∈ Finset.Ico 1 k,
      (k.choose j : ℝ) * (∫ v, f s v * ‖v‖ ^ (2 * (k - j) + 1)) * (∫ v, f s v * ‖v‖ ^ (2 * j)) := by
  have hpos_eq : (fun p : R3 × R3 ↦ (4 * Real.pi / ((k : ℝ) + 1)) * (f s p.1 * f s p.2 *
      (‖p.1‖ + ‖p.2‖) * ∑ j ∈ Finset.Ico 1 k,
        (k.choose j : ℝ) * ‖p.1‖ ^ (2 * (k - j)) * ‖p.2‖ ^ (2 * j))) =
      fun p : R3 × R3 ↦ ∑ j ∈ Finset.Ico 1 k, (4 * Real.pi / ((k : ℝ) + 1) * (k.choose j : ℝ)) *
        ((f s p.1 * ‖p.1‖ ^ (2 * (k - j) + 1)) * (f s p.2 * ‖p.2‖ ^ (2 * j)) +
         (f s p.1 * ‖p.1‖ ^ (2 * (k - j))) * (f s p.2 * ‖p.2‖ ^ (2 * j + 1))) := by
    ext p; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ, pow_succ]; ring
  have hint_j (j : ℕ) : Integrable (fun p : R3 × R3 ↦
      (4 * Real.pi / ((k : ℝ) + 1) * (k.choose j : ℝ)) *
        ((f s p.1 * ‖p.1‖ ^ (2 * (k - j) + 1)) * (f s p.2 * ‖p.2‖ ^ (2 * j)) +
         (f s p.1 * ‖p.1‖ ^ (2 * (k - j))) * (f s p.2 * ‖p.2‖ ^ (2 * j + 1))))
      (volume.prod volume) :=
    (((hf_poly _).mul_prod (hf_poly _)).add ((hf_poly _).mul_prod (hf_poly _))).const_mul _
  refine ⟨hpos_eq ▸ integrable_finsetSum _ fun j _ ↦ hint_j j, ?_⟩
  rw [hpos_eq, integral_finsetSum _ fun j _ ↦ hint_j j]
  have hterm (j : ℕ) : (∫ p : R3 × R3, (4 * Real.pi / ((k : ℝ) + 1) * (k.choose j : ℝ)) *
        ((f s p.1 * ‖p.1‖ ^ (2 * (k - j) + 1)) * (f s p.2 * ‖p.2‖ ^ (2 * j)) +
         (f s p.1 * ‖p.1‖ ^ (2 * (k - j))) * (f s p.2 * ‖p.2‖ ^ (2 * j + 1)))
        ∂(volume.prod volume)) = (4 * Real.pi / ((k : ℝ) + 1) * (k.choose j : ℝ)) *
      ((∫ v, f s v * ‖v‖ ^ (2 * (k - j) + 1)) * (∫ v, f s v * ‖v‖ ^ (2 * j)) +
       (∫ v, f s v * ‖v‖ ^ (2 * (k - j))) * (∫ v, f s v * ‖v‖ ^ (2 * j + 1))) := by
    rw [integral_const_mul, integral_add ((hf_poly _).mul_prod (hf_poly _))
      ((hf_poly _).mul_prod (hf_poly _)),
      integral_prod_mul (fun v ↦ f s v * ‖v‖ ^ (2 * (k - j) + 1)) (fun v ↦ f s v * ‖v‖ ^ (2 * j)),
      integral_prod_mul (fun v ↦ f s v * ‖v‖ ^ (2 * (k - j))) (fun v ↦ f s v * ‖v‖ ^ (2 * j + 1))]
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]
  have hflip : ∑ j ∈ Finset.Ico 1 k, (4 * Real.pi / ((k : ℝ) + 1) * (k.choose j : ℝ)) *
        ((∫ v, f s v * ‖v‖ ^ (2 * (k - j))) * (∫ v, f s v * ‖v‖ ^ (2 * j + 1))) =
      ∑ j ∈ Finset.Ico 1 k, (4 * Real.pi / ((k : ℝ) + 1) * (k.choose j : ℝ)) *
        ((∫ v, f s v * ‖v‖ ^ (2 * (k - j) + 1)) * (∫ v, f s v * ‖v‖ ^ (2 * j))) :=
    Finset.sum_bij (fun j _ ↦ k - j) (fun _ hj ↦ by rw [Finset.mem_Ico] at hj ⊢; omega)
      (fun _ h1 _ h2 _ ↦ by rw [Finset.mem_Ico] at h1 h2; omega)
      (fun m hm ↦ by rw [Finset.mem_Ico] at hm; exact ⟨k - m, Finset.mem_Ico.mpr
        ⟨by omega, by omega⟩, by omega⟩) (fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        have hch : (k.choose j : ℝ) = (k.choose (k - j) : ℝ) := by
          exact_mod_cast (Nat.choose_symm hj.2.le).symm
        rw [hch, Nat.sub_sub_self hj.2.le]; ring)
  rw [hflip, ← two_mul, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma slice_moment_diff_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h : IsInelasticBoltzmannSolution α f₀ f)
    (h₀ : IsNormalizedInitialDatum f₀) {s : ℝ} (hs : 0 ≤ s)
    (hf_poly : ∀ n : ℕ, Integrable (fun v ↦ f s v * ‖v‖ ^ n) volume) {k : ℕ} (hk : 2 ≤ k) :
    (1 / 4 : ℝ) * ∫ r : T3, wT(f s, r) * dQ3(α, fun v ↦ ‖v‖ ^ (2 * k), r) ∂μ3 ≤
      -(Real.pi / 6) * ((∫ v, f s v * ‖v‖ ^ (2 * k + 1)) - ∫ v, f s v * ‖v‖ ^ (2 * k)) +
        (2 * Real.pi / ((k : ℝ) + 1)) * ∑ j ∈ Finset.Ico 1 k,
          (k.choose j : ℝ) * (∫ v, f s v * ‖v‖ ^ (2 * (k - j) + 1)) *
            (∫ v, f s v * ‖v‖ ^ (2 * j)) := by
  have := sfinite_μ3
  have hi_1p : Integrable (fun v ↦ f s v * (1 + ‖v‖ ^ (2 * k + 1))) volume :=
    (integrable_mul_one_add_pow (by simpa [pow_zero] using hf_poly 0) (hf_poly (2 * k + 1))).1
  have hf_s : Measurable (f s) := h.measurable_time_slice s
  have hmeas_w : Measurable fun r : T3 ↦ wT(f s, r) :=
    ((by fun_prop : Continuous fun r : T3 ↦ |⟪r.1.1 - r.1.2, r.2.1⟫_ℝ|).measurable.mul
      (hf_s.comp continuous_fst.fst.measurable)).mul (hf_s.comp continuous_fst.snd.measurable)
  have hmeas_d : Measurable fun r : T3 ↦ dQ3(α, fun v ↦ ‖v‖ ^ (2 * k), r) := by
    have h1 : Continuous fun r : T3 ↦ postV α r.1.1 r.1.2 r.2.1 := by
      simp only [inelasticPostVel_def]; fun_prop
    have h2 : Continuous fun r : T3 ↦ postVStar α r.1.1 r.1.2 r.2.1 := by
      simp only [inelasticPostVelStar_def]; fun_prop
    exact ((((continuous_norm.pow _).comp h1).add ((continuous_norm.pow _).comp h2)).sub
      (continuous_norm.pow _ |>.comp continuous_fst.fst)).sub
      (continuous_norm.pow _ |>.comp continuous_fst.snd) |>.measurable
  have hΦ_int : Integrable (fun r : T3 ↦ wT(f s, r) * dQ3(α, fun v ↦ ‖v‖ ^ (2 * k), r)) μ3 :=
    ((integrable_triple_prod_pair hi_1p hi_1p).const_mul (4 * (2 * 2 ^ k + 1))).mono'
      (hmeas_w.mul hmeas_d).aestronglyMeasurable (ae_of_all _ fun r ↦
        (Real.norm_eq_abs _).symm ▸ wT_even_pow_dom_le hα0.le hα1 (by omega) (h.nonneg s hs)
          (fun v ↦ pow_nonneg (norm_nonneg v) _) (fun _ ↦ le_rfl) r)
  obtain ⟨hg1_int, hg1_eval⟩ := slice_negTerm_integral_le hα0.le hα1 h h₀ hs hf_poly k
  obtain ⟨hg2_int, hg2_eval⟩ := slice_posTerm_integral_eq s hf_poly k
  have hinner (p : R3 × R3) :
      (∫ n : S2, wT(f s, (p, n)) * dQ3(α, fun v ↦ ‖v‖ ^ (2 * k), (p, n)) ∂μS) ≤
        -(Real.pi / 3) * (f s p.1 * f s p.2 * ‖p.1 - p.2‖ * (‖p.1‖ ^ (2 * k) + ‖p.2‖ ^ (2 * k))) +
        (4 * Real.pi / ((k : ℝ) + 1)) * (f s p.1 * f s p.2 * (‖p.1‖ + ‖p.2‖) *
          ∑ j ∈ Finset.Ico 1 k, (k.choose j : ℝ) * ‖p.1‖ ^ (2 * (k - j)) * ‖p.2‖ ^ (2 * j)) := by
    have hsph : (∫ n : S2, wT(f s, (p, n)) * dQ3(α, fun v ↦ ‖v‖ ^ (2 * k), (p, n)) ∂μS) =
        f s p.1 * f s p.2 * ∫ n : S2, |⟪p.1 - p.2, n.1⟫_ℝ| * (‖postV α p.1 p.2 n.1‖ ^ (2 * k) +
          ‖postVStar α p.1 p.2 n.1‖ ^ (2 * k) - ‖p.1‖ ^ (2 * k) - ‖p.2‖ ^ (2 * k)) ∂μS := by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    have hf12 : 0 ≤ f s p.1 * f s p.2 := mul_nonneg (h.nonneg s hs p.1) (h.nonneg s hs p.2)
    have hle := mul_le_mul_of_nonneg_left
      (integral_sphereThree_inelastic_pow_diff_le hα0 hα1 p.1 p.2 hk) hf12
    have hpos_le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_sub_le p.1 p.2)
      (mul_nonneg hf12 (show 0 ≤ 4 * Real.pi / ((k : ℝ) + 1) by positivity)))
      (Finset.sum_nonneg fun _ _ ↦ by positivity : 0 ≤ ∑ j ∈ Finset.Ico 1 k,
        (k.choose j : ℝ) * ‖p.1‖ ^ (2 * (k - j)) * ‖p.2‖ ^ (2 * j))
    have hfac1 : f s p.1 * f s p.2 * (2 * Real.pi * ‖p.1 - p.2‖ * (-(1 / 6 : ℝ) *
        (‖p.1‖ ^ (2 * k) + ‖p.2‖ ^ (2 * k)) + (2 / ((k : ℝ) + 1)) * ∑ j ∈ Finset.Ico 1 k,
          (k.choose j : ℝ) * ‖p.1‖ ^ (2 * (k - j)) * ‖p.2‖ ^ (2 * j))) =
      -(Real.pi / 3) * (f s p.1 * f s p.2 * ‖p.1 - p.2‖ * (‖p.1‖ ^ (2 * k) + ‖p.2‖ ^ (2 * k))) +
        f s p.1 * f s p.2 * (4 * Real.pi / ((k : ℝ) + 1)) * ‖p.1 - p.2‖ * ∑ j ∈ Finset.Ico 1 k,
          (k.choose j : ℝ) * ‖p.1‖ ^ (2 * (k - j)) * ‖p.2‖ ^ (2 * j) := by ring
    rw [hsph]; linarith [hle, hpos_le, hfac1, show (4 * Real.pi / ((k : ℝ) + 1)) *
      (f s p.1 * f s p.2 * (‖p.1‖ + ‖p.2‖) * ∑ j ∈ Finset.Ico 1 k,
        (k.choose j : ℝ) * ‖p.1‖ ^ (2 * (k - j)) * ‖p.2‖ ^ (2 * j)) =
      f s p.1 * f s p.2 * (4 * Real.pi / ((k : ℝ) + 1)) * (‖p.1‖ + ‖p.2‖) *
        ∑ j ∈ Finset.Ico 1 k, (k.choose j : ℝ) * ‖p.1‖ ^ (2 * (k - j)) * ‖p.2‖ ^ (2 * j) by ring]
  have h1 : (∫ r : T3, wT(f s, r) * dQ3(α, fun v ↦ ‖v‖ ^ (2 * k), r) ∂μ3) ≤
      (∫ p : R3 × R3, -(Real.pi / 3) * (f s p.1 * f s p.2 * ‖p.1 - p.2‖ *
        (‖p.1‖ ^ (2 * k) + ‖p.2‖ ^ (2 * k))) ∂(volume.prod volume)) +
      ∫ p : R3 × R3, (4 * Real.pi / ((k : ℝ) + 1)) * (f s p.1 * f s p.2 * (‖p.1‖ + ‖p.2‖) *
        ∑ j ∈ Finset.Ico 1 k, (k.choose j : ℝ) * ‖p.1‖ ^ (2 * (k - j)) * ‖p.2‖ ^ (2 * j))
        ∂(volume.prod volume) := by
    rw [integral_prod _ hΦ_int, ← integral_add hg1_int hg2_int]
    exact integral_mono hΦ_int.integral_prod_left (hg1_int.add hg2_int) hinner
  have h2 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add hg1_eval hg2_eval.le))
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [mul_add, ← mul_assoc, ← mul_assoc] at h2
  rwa [show (1 / 4 : ℝ) * -(2 * Real.pi / 3) = -(Real.pi / 6) by ring,
    show (1 / 4 : ℝ) * (8 * Real.pi / ((k : ℝ) + 1)) = 2 * Real.pi / ((k : ℝ) + 1) by ring] at h2
private lemma double_sum_cross_bound {N : ℕ} (hN : 2 ≤ N) {x y : ℕ → ℝ}
    (hx : ∀ m, 0 ≤ x m) (hy : ∀ j, 0 ≤ y j) :
    ∑ k ∈ Finset.Icc 2 N, (1 / ((k : ℝ) + 1)) * ∑ j ∈ Finset.Ico 1 k, x (k - j) * y j ≤
      (1 / 3 : ℝ) * x 1 * y 1 + (1 / 4 : ℝ) * y 1 * (∑ m ∈ Finset.Icc 2 N, x m) +
        (1 / 4 : ℝ) * x 1 * (∑ j ∈ Finset.Icc 2 N, y j) +
        (1 / 5 : ℝ) * (∑ m ∈ Finset.Icc 2 N, x m) * (∑ j ∈ Finset.Icc 2 N, y j) := by
  let U := ∑ j ∈ Finset.Icc 2 N, y j; let W := ∑ m ∈ Finset.Icc 2 N, x m
  rw [← Finset.Ico_succ_right_eq_Icc 2 N, Order.succ_eq_add_one,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < N + 1),
    show (1 / (((2 : ℕ) : ℝ) + 1)) * ∑ j ∈ Finset.Ico 1 2, x (2 - j) * y j =
      (1 / 3 : ℝ) * x 1 * y 1 by rw [Nat.Ico_succ_singleton, Finset.sum_singleton]; norm_num; ring]
  have hsplit_k (k : ℕ) (hk : k ∈ Finset.Ico 3 (N + 1)) :
      (1 / ((k : ℝ) + 1)) * ∑ j ∈ Finset.Ico 1 k, x (k - j) * y j ≤
        (1 / 4 : ℝ) * y 1 * x (k - 1) + (1 / 4 : ℝ) * x 1 * y (k - 1) +
          (1 / 5 : ℝ) * ∑ j ∈ Finset.Ico 2 (k - 1), x (k - j) * y j := by
    rw [Finset.mem_Ico] at hk; rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k),
      show k = (k - 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega : 2 ≤ k - 1),
      show (k - 1 + 1) - (k - 1) = 1 by omega, show (k - 1 + 1) - 1 = k - 1 by omega, mul_add,
      mul_add]
    have hk4 : 1 / (((k - 1 + 1 : ℕ) : ℝ) + 1) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 4 ≤ k - 1 + 1 + 1))
    have h1 := mul_le_mul_of_nonneg_right hk4 (mul_nonneg (hx (k - 1)) (hy 1))
    have h2 := mul_le_mul_of_nonneg_right hk4 (mul_nonneg (hx 1) (hy (k - 1)))
    have h3 : (1 / (((k - 1 + 1 : ℕ) : ℝ) + 1)) *
        ∑ j ∈ Finset.Ico 2 (k - 1), x (k - 1 + 1 - j) * y j ≤
        (1 / 5 : ℝ) * ∑ j ∈ Finset.Ico 2 (k - 1), x (k - 1 + 1 - j) * y j := by
      rcases eq_or_lt_of_le hk.1 with hkeq | _
      · have hk3 : k - 1 = 2 := by omega
        rw [hk3, Finset.Ico_self]; simp
      · exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num)
          (by exact_mod_cast (by omega : 5 ≤ k - 1 + 1 + 1)))
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hx _) (hy j))
    linarith
  have hshift (z : ℕ → ℝ) (hz : ∀ m, 0 ≤ z m) :
      ∑ k ∈ Finset.Ico 3 (N + 1), z (k - 1) ≤ ∑ m ∈ Finset.Icc 2 N, z m := by
    have hsh : ∑ k ∈ Finset.Ico 3 (N + 1), z (k - 1) = ∑ m ∈ Finset.Ico 2 N, z m :=
      Finset.sum_bij (fun k _ ↦ k - 1) (fun _ hk ↦ by rw [Finset.mem_Ico] at hk ⊢; omega)
        (fun _ h1 _ h2 _ ↦ by rw [Finset.mem_Ico] at h1 h2; omega)
        (fun m hm ↦ by rw [Finset.mem_Ico] at hm; exact ⟨m + 1, Finset.mem_Ico.mpr
          ⟨by omega, by omega⟩, by omega⟩) (fun _ _ ↦ rfl)
    exact hsh ▸ Finset.sum_le_sum_of_subset_of_nonneg (fun _ hm ↦ by
      rw [Finset.mem_Ico] at hm; exact Finset.mem_Icc.mpr ⟨hm.1, by omega⟩) fun _ _ _ ↦ hz _
  have hsum3 : (∑ k ∈ Finset.Ico 3 (N + 1), ∑ j ∈ Finset.Ico 2 (k - 1), x (k - j) * y j) ≤
      W * U := by
    have hrewrite (k : ℕ) (hk : k ∈ Finset.Ico 3 (N + 1)) :
        ∑ j ∈ Finset.Ico 2 (k - 1), x (k - j) * y j =
          ∑ j ∈ Finset.Icc 2 N, if j + 2 ≤ k then x (k - j) * y j else 0 := by
      rw [Finset.mem_Ico] at hk; rw [← Finset.sum_filter]; congr 1; ext j
      simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc]; omega
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans_eq (by rw [← Finset.mul_sum])
    rw [Finset.mem_Icc] at hj
    let S := (Finset.Ico 3 (N + 1)).filter (j + 2 ≤ ·)
    rw [← Finset.sum_filter, ← Finset.sum_mul]; refine mul_le_mul_of_nonneg_right ?_ (hy j)
    have hinj : ∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ - j = k₂ - j → k₁ = k₂ := fun _ h1 _ h2 _ ↦ by
      simp only [S, Finset.mem_filter] at h1 h2; omega
    have himg : S.image (· - j) ⊆ Finset.Icc 2 N := fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc ∑ k ∈ S, x (k - j) = ∑ m ∈ S.image (· - j), x m := (Finset.sum_image hinj).symm
      _ ≤ W := Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ hx _
  have htail : ∑ k ∈ Finset.Ico 3 (N + 1),
        (1 / ((k : ℝ) + 1)) * ∑ j ∈ Finset.Ico 1 k, x (k - j) * y j ≤
      (1 / 4 : ℝ) * y 1 * W + (1 / 4 : ℝ) * x 1 * U + (1 / 5 : ℝ) * (W * U) := by
    calc ∑ k ∈ Finset.Ico 3 (N + 1), (1 / ((k : ℝ) + 1)) * ∑ j ∈ Finset.Ico 1 k, x (k - j) * y j
        ≤ ∑ k ∈ Finset.Ico 3 (N + 1), ((1 / 4 : ℝ) * y 1 * x (k - 1) + (1 / 4 : ℝ) * x 1 *
            y (k - 1) + (1 / 5 : ℝ) * ∑ j ∈ Finset.Ico 2 (k - 1), x (k - j) * y j) :=
          Finset.sum_le_sum hsplit_k
      _ = (1 / 4 : ℝ) * y 1 * (∑ k ∈ Finset.Ico 3 (N + 1), x (k - 1)) +
            (1 / 4 : ℝ) * x 1 * (∑ k ∈ Finset.Ico 3 (N + 1), y (k - 1)) +
            (1 / 5 : ℝ) * ∑ k ∈ Finset.Ico 3 (N + 1),
              ∑ j ∈ Finset.Ico 2 (k - 1), x (k - j) * y j := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left (hshift x hx) (mul_nonneg (by norm_num) (hy 1)))
            (mul_le_mul_of_nonneg_left (hshift y hy) (mul_nonneg (by norm_num) (hx 1))))
            (mul_le_mul_of_nonneg_left hsum3 (by norm_num))
  have hW : W = ∑ m ∈ Finset.Ico 2 (N + 1), x m := by
    dsimp only [W]; rw [← Order.succ_eq_add_one, Finset.Ico_succ_right_eq_Icc 2 N]
  have hU : U = ∑ j ∈ Finset.Ico 2 (N + 1), y j := by
    dsimp only [U]; rw [← Order.succ_eq_add_one, Finset.Ico_succ_right_eq_Icc 2 N]
  change (1 / 3 : ℝ) * x 1 * y 1 + ∑ k ∈ Finset.Ico 3 (N + 1), _ ≤ _; rw [← hW, ← hU]
  linarith [htail, show (1 / 5 : ℝ) * (W * U) = (1 / 5 * W) * U by ring]
private lemma sum_half_pow_eq (n : ℕ) :
    (∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m) = 2 - 2 * (1 / 2 : ℝ) ^ n := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private lemma trunc_gaussian_init_le {α : ℝ} {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ}
    (h : IsInelasticBoltzmannSolution α f₀ f) (h₀ : IsNormalizedInitialDatum f₀)
    {r₀ a₁ C₀ : ℝ} (hr₀ : 0 < r₀) (ha₁_pos : 0 < a₁) (ha₁_r₀ : a₁ ≤ r₀)
    (hinit : Integrable (fun v ↦ f₀ v * Real.exp (r₀ * ‖v‖ ^ 2)) volume)
    (hC₀ : max (∫ v, f₀ v * Real.exp (r₀ * ‖v‖ ^ 2)) 1 / r₀ ^ 2 ≤ C₀) (N : ℕ) :
    (∑ k ∈ Finset.Icc 2 N, (a₁ ^ k / (k.factorial : ℝ)) * ∫ v, f 0 v * ‖v‖ ^ (2 * k)) ≤
      C₀ * a₁ ^ 2 := by
  have hf0_poly (k : ℕ) : Integrable (fun v ↦ f 0 v * ‖v‖ ^ (2 * k)) volume := by
    simpa only [h.init] using
      (integrable_mul_norm_even_pow_of_gaussian h₀.measurable h₀.nonneg hr₀ hinit k).1
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum (Finset.Icc 2 N) fun k _ ↦ (hf0_poly k).const_mul _]
  have hle_pt (v : R3) : (∑ k ∈ Finset.Icc 2 N, (a₁ ^ k / (k.factorial : ℝ)) *
      (f 0 v * ‖v‖ ^ (2 * k))) ≤ (a₁ / r₀) ^ 2 * (f₀ v * Real.exp (r₀ * ‖v‖ ^ 2)) := by
    rw [h.init v]
    have hsum_le : (∑ k ∈ Finset.Icc 2 N, (a₁ ^ k / (k.factorial : ℝ)) * ‖v‖ ^ (2 * k)) ≤
        (a₁ / r₀) ^ 2 * Real.exp (r₀ * ‖v‖ ^ 2) := by
      calc (∑ k ∈ Finset.Icc 2 N, (a₁ ^ k / (k.factorial : ℝ)) * ‖v‖ ^ (2 * k))
          = ∑ k ∈ Finset.Icc 2 N,
              (a₁ / r₀) ^ k * ((r₀ * ‖v‖ ^ 2) ^ k / (k.factorial : ℝ)) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [mul_pow, ← pow_mul, mul_comm 2 k, div_pow]; field_simp [hr₀.ne']
        _ ≤ ∑ k ∈ Finset.Icc 2 N, (a₁ / r₀) ^ 2 * ((r₀ * ‖v‖ ^ 2) ^ k / (k.factorial : ℝ)) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one (div_nonneg ha₁_pos.le hr₀.le)
                ((div_le_one hr₀).mpr ha₁_r₀) (Finset.mem_Icc.mp hk).1) (by positivity)
        _ ≤ (a₁ / r₀) ^ 2 * Real.exp (r₀ * ‖v‖ ^ 2) := by
            rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
              ((Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
                (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)) fun _ _ _ ↦ by positivity).trans
                (Real.sum_le_exp_of_nonneg (by positivity) _)) (by positivity)
    calc _ = f₀ v * ∑ k ∈ Finset.Icc 2 N, (a₁ ^ k / (k.factorial : ℝ)) * ‖v‖ ^ (2 * k) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hsum_le (h₀.nonneg v)).trans_eq (by ring)
  have hmono := (integral_mono (integrable_finsetSum (Finset.Icc 2 N) fun k _ ↦
    (hf0_poly k).const_mul (a₁ ^ k / (k.factorial : ℝ))) (hinit.const_mul ((a₁ / r₀) ^ 2))
    hle_pt).trans_eq (integral_const_mul ((a₁ / r₀) ^ 2) _)
  have hA := mul_le_mul_of_nonneg_left (le_max_left (∫ v, f₀ v * Real.exp (r₀ * ‖v‖ ^ 2)) 1)
    (by positivity : 0 ≤ (a₁ / r₀) ^ 2)
  have hC₀_ge : (a₁ / r₀) ^ 2 * max (∫ v, f₀ v * Real.exp (r₀ * ‖v‖ ^ 2)) 1 ≤ C₀ * a₁ ^ 2 :=
    (mul_le_mul_of_nonneg_right hC₀ (sq_nonneg a₁)).trans_eq' (by rw [div_pow]; ring)
  exact hmono.trans ((mul_le_mul_of_nonneg_left (le_max_left _ 1)
    (by positivity : 0 ≤ (a₁ / r₀) ^ 2)).trans hC₀_ge)

private lemma trunc_gaussian_moment_chain {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h : IsInelasticBoltzmannSolution α f₀ f)
    (h₀ : IsNormalizedInitialDatum f₀) {s a₁ : ℝ} (hs : 0 ≤ s) (ha₁_pos : 0 < a₁)
    (ha₁_24 : a₁ ≤ 1 / 24) (hs_poly : ∀ n : ℕ, Integrable (fun v ↦ f s v * ‖v‖ ^ n) volume)
    {N : ℕ} (hN : 2 ≤ N) :
    let M := fun n ↦ ∫ v, f s v * ‖v‖ ^ n
    let U := ∑ k ∈ Finset.Icc 2 N, (a₁ ^ k / (k.factorial : ℝ)) * M (2 * k)
    let W := ∑ m ∈ Finset.Icc 2 N, (a₁ ^ m / (m.factorial : ℝ)) * M (2 * m + 1)
    let x1 := (a₁ ^ 1 / ((1 : ℕ).factorial : ℝ)) * M 3
    (a₁ ^ 1 / ((1 : ℕ).factorial : ℝ)) * M 2 ≤ a₁ ∧
    x1 ≤ (3 / 200 : ℝ) * (U / a₁) + 250000 * a₁ ∧
    a₁ * x1 ≤ (3 / 200 : ℝ) * U + 250000 * a₁ ^ 2 ∧ U ≤ (1 / 2 : ℝ) * W + 24 * a₁ ^ 2 := by
  intro M U W x1
  have hM_nn (n : ℕ) : 0 ≤ M n :=
    integral_nonneg fun v ↦ mul_nonneg (h.nonneg s hs v) (pow_nonneg (norm_nonneg _) _)
  have hy1_le : (a₁ ^ 1 / ((1 : ℕ).factorial : ℝ)) * M 2 ≤ a₁ := by
    have hM2 := h.integral_mul_norm_sq_le_one h₀ hα0.le hα1 hs
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    nlinarith [show M 2 = ∫ v, f s v * ‖v‖ ^ 2 from rfl]
  have hM3_le : M 3 ≤ (3 / 400 : ℝ) * M 4 + 250000 := by
    have hint := integral_mono (hs_poly 3) (((hs_poly 4).const_mul (3 / 400 : ℝ)).add
      ((h.integrable hs).const_mul 250000)) fun v ↦ by
        change f s v * ‖v‖ ^ 3 ≤ (3 / 400 : ℝ) * (f s v * ‖v‖ ^ 4) + 250000 * f s v
        nlinarith [h.nonneg s hs v, show (0 : ℝ) ≤ (1 / 400 : ℝ) * (‖v‖ - 100) ^ 2 *
          (3 * ‖v‖ ^ 2 + 200 * ‖v‖ + 10000) by positivity]
    change M 3 ≤ ∫ v, (3 / 400 : ℝ) * (f s v * ‖v‖ ^ 4) + 250000 * f s v at hint
    rwa [integral_add ((hs_poly 4).const_mul _) ((h.integrable hs).const_mul _),
      integral_const_mul, integral_const_mul, h.integral_eq_one h₀ hs, mul_one] at hint
  have hy2_le : (a₁ ^ 2 / 2) * M 4 ≤ U :=
    (show (a₁ ^ 2 / ((2 : ℕ).factorial : ℝ)) * M (2 * 2) = (a₁ ^ 2 / 2) * M 4 by
      norm_num [Nat.factorial]) ▸ Finset.single_le_sum (fun j _ ↦ mul_nonneg
        (div_nonneg (pow_nonneg ha₁_pos.le j) (Nat.cast_nonneg _)) (hM_nn (2 * j)))
        (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
  have hM4_le : M 4 ≤ (2 / a₁ ^ 2) * U := by
    have h1 := mul_le_mul_of_nonneg_left hy2_le (by positivity : 0 ≤ 2 / a₁ ^ 2)
    rwa [← mul_assoc, show (2 / a₁ ^ 2) * (a₁ ^ 2 / 2) = 1 by field_simp [ha₁_pos.ne'], one_mul]
      at h1
  have hx1_eq : x1 = a₁ * M 3 := by dsimp only [x1]; simp [Nat.factorial]
  have hx1_le : x1 ≤ (3 / 200 : ℝ) * (U / a₁) + 250000 * a₁ := by
    have h2 := mul_le_mul_of_nonneg_left hM4_le (by positivity : 0 ≤ a₁ * (3 / 400 : ℝ))
    rw [← mul_assoc, show a₁ * (3 / 400 : ℝ) * (2 / a₁ ^ 2) * U = (3 / 200 : ℝ) * (U / a₁)
      by field_simp [ha₁_pos.ne']; ring] at h2
    rw [hx1_eq]; nlinarith [mul_le_mul_of_nonneg_left hM3_le ha₁_pos.le]
  have ha1_x1 : a₁ * x1 ≤ (3 / 200 : ℝ) * U + 250000 * a₁ ^ 2 :=
    (mul_le_mul_of_nonneg_left hx1_le ha₁_pos.le).trans_eq (by field_simp [ha₁_pos.ne'])
  have hMk (k : ℕ) : M (2 * k) ≤ (1 / 2 : ℝ) * M (2 * k + 1) + 4 ^ k := by
    have hint := integral_mono (hs_poly (2 * k))
      (((hs_poly (2 * k + 1)).const_mul (1 / 2 : ℝ)).add ((h.integrable hs).const_mul (4 ^ k)))
      fun v ↦ by
        have hpow : ‖v‖ ^ (2 * k) ≤ (1 / 2 : ℝ) * ‖v‖ ^ (2 * k + 1) + 4 ^ k := by
          rcases le_or_gt ‖v‖ 2 with hv2 | hv2
          · linarith [pow_le_pow_left₀ (norm_nonneg _) hv2 (2 * k),
              show (2 : ℝ) ^ (2 * k) = 4 ^ k by rw [pow_mul]; norm_num,
              pow_nonneg (norm_nonneg v) (2 * k + 1)]
          · rw [pow_succ]; nlinarith [pow_nonneg (norm_nonneg v) (2 * k),
              pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k]
        change f s v * ‖v‖ ^ (2 * k) ≤
          (1 / 2 : ℝ) * (f s v * ‖v‖ ^ (2 * k + 1)) + (4 : ℝ) ^ k * f s v
        nlinarith [h.nonneg s hs v]
    change M (2 * k) ≤ ∫ v, (1 / 2 : ℝ) * (f s v * ‖v‖ ^ (2 * k + 1)) + (4 : ℝ) ^ k * f s v
      at hint
    rwa [integral_add ((hs_poly (2 * k + 1)).const_mul _) ((h.integrable hs).const_mul _),
      integral_const_mul, integral_const_mul, h.integral_eq_one h₀ hs, mul_one] at hint
  have hsum_tail :
      ∑ k ∈ Finset.Icc 2 N, (a₁ ^ k / (k.factorial : ℝ)) * (4 : ℝ) ^ k ≤ 24 * a₁ ^ 2 := by
    have hterm (k : ℕ) (hk : k ∈ Finset.Icc 2 N) :
        (a₁ ^ k / (k.factorial : ℝ)) * (4 : ℝ) ^ k ≤ 8 * a₁ ^ 2 * (1 / 2 : ℝ) ^ (k - 2) := by
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hfac : (2 : ℝ) ≤ (k.factorial : ℝ) := by
        exact_mod_cast (by decide : Nat.factorial 2 = 2) ▸ Nat.factorial_le hk2
      rw [div_mul_eq_mul_div, ← mul_pow, mul_comm a₁ 4, show (4 * a₁) ^ k =
        (4 * a₁) ^ 2 * (4 * a₁) ^ (k - 2) by rw [← pow_add, Nat.add_sub_of_le hk2], mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left (div_le_div₀ (pow_nonneg (by positivity) _)
        (pow_le_pow_left₀ (by positivity) (by linarith : 4 * a₁ ≤ 1 / 2) _) (by norm_num) hfac)
        (sq_nonneg _)).trans_eq (by ring)
    have hgeom : ∑ k ∈ Finset.Ico 2 (N + 1), (1 / 2 : ℝ) ^ (k - 2) =
        ∑ m ∈ Finset.range (N - 1), (1 / 2 : ℝ) ^ m :=
      Finset.sum_bij (fun k _ ↦ k - 2)
        (fun _ hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hk; omega))
        (fun _ h1 _ h2 _ ↦ by rw [Finset.mem_Ico] at h1 h2; omega)
        (fun m hm ↦ ⟨m + 2, Finset.mem_Ico.mpr
          ⟨by omega, by rw [Finset.mem_range] at hm; omega⟩, by omega⟩) (fun _ _ ↦ rfl)
    calc ∑ k ∈ Finset.Icc 2 N, (a₁ ^ k / (k.factorial : ℝ)) * (4 : ℝ) ^ k
        ≤ 8 * a₁ ^ 2 * ∑ k ∈ Finset.Ico 2 (N + 1), (1 / 2 : ℝ) ^ (k - 2) := by
          rw [Finset.mul_sum, ← Finset.Ico_succ_right_eq_Icc 2 N, Order.succ_eq_add_one]
          exact Finset.sum_le_sum fun k hk ↦ hterm k (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Ico.mp hk).1, Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2⟩)
      _ = 8 * a₁ ^ 2 * ∑ m ∈ Finset.range (N - 1), (1 / 2 : ℝ) ^ m := by rw [hgeom]
      _ ≤ 24 * a₁ ^ 2 := by
          rw [sum_half_pow_eq]
          have : 0 ≤ (1 / 2 : ℝ) ^ (N - 1) := by positivity
          nlinarith [sq_nonneg a₁]
  have hUW : U ≤ (1 / 2 : ℝ) * W + 24 * a₁ ^ 2 := calc
    U ≤ ∑ k ∈ Finset.Icc 2 N,
          (a₁ ^ k / (k.factorial : ℝ)) * ((1 / 2 : ℝ) * M (2 * k + 1) + 4 ^ k) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hMk k) (by positivity)
    _ = (1 / 2 : ℝ) * W + ∑ k ∈ Finset.Icc 2 N, (a₁ ^ k / (k.factorial : ℝ)) * (4 : ℝ) ^ k := by
        simp only [mul_add, Finset.sum_add_distrib, W, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (1 / 2 : ℝ) * W + 24 * a₁ ^ 2 := by linarith [hsum_tail]
  exact ⟨hy1_le, hx1_le, ha1_x1, hUW⟩

private lemma trunc_gaussian_band_nonpos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h : IsInelasticBoltzmannSolution α f₀ f)
    (h₀ : IsNormalizedInitialDatum f₀) {r₀ T s a₁ C₀ : ℝ} (hr₀ : 0 < r₀) (hT : 0 ≤ T)
    (hinit : Integrable (fun v ↦ f₀ v * Real.exp (r₀ * ‖v‖ ^ 2)) volume) (hs : s ∈ Icc 0 T)
    (ha₁_pos : 0 < a₁) (hC₀_ge : 4000000 ≤ C₀) (ha₁_24 : a₁ ≤ 1 / 24)
    (ha₁_C₀ : a₁ ≤ 1 / (4000 * C₀)) {N : ℕ} (hN : 2 ≤ N)
    (haU : C₀ * a₁ ^ 2 ≤ ∑ k ∈ Finset.Icc 2 N, (a₁ ^ k / (k.factorial : ℝ)) *
      ∫ v, f s v * ‖v‖ ^ (2 * k))
    (hUb : (∑ k ∈ Finset.Icc 2 N, (a₁ ^ k / (k.factorial : ℝ)) * ∫ v, f s v * ‖v‖ ^ (2 * k)) ≤
      2 * (C₀ * a₁ ^ 2)) :
    (∑ k ∈ Finset.Icc 2 N, (a₁ ^ k / (k.factorial : ℝ)) *
      ((1 / 4 : ℝ) * ∫ r : T3, wT(f s, r) * dQ3(α, fun v ↦ ‖v‖ ^ (2 * k), r) ∂μ3)) ≤ 0 := by
  have hs_poly : ∀ n : ℕ, Integrable (fun v ↦ f s v * ‖v‖ ^ n) volume := fun n ↦
    ((integrable_mul_norm_pow_of_gaussian_init hα0 hα1 h h₀ hr₀ hinit n hT).choose_spec.2 s hs).1
  let M : ℕ → ℝ := fun n ↦ ∫ v, f s v * ‖v‖ ^ n
  have hM_nn (n : ℕ) : 0 ≤ M n :=
    integral_nonneg fun v ↦ mul_nonneg (h.nonneg s hs.1 v) (pow_nonneg (norm_nonneg _) _)
  let x : ℕ → ℝ := fun m ↦ (a₁ ^ m / (m.factorial : ℝ)) * M (2 * m + 1)
  let y : ℕ → ℝ := fun j ↦ (a₁ ^ j / (j.factorial : ℝ)) * M (2 * j)
  have hx_nn (m : ℕ) : 0 ≤ x m := mul_nonneg (by positivity) (hM_nn _)
  have hy_nn (j : ℕ) : 0 ≤ y j := mul_nonneg (by positivity) (hM_nn _)
  have hGk_le (k : ℕ) (hk : k ∈ Finset.Icc 2 N) : (a₁ ^ k / (k.factorial : ℝ)) *
      ((1 / 4 : ℝ) * ∫ r : T3, wT(f s, r) * dQ3(α, fun v ↦ ‖v‖ ^ (2 * k), r) ∂μ3) ≤
      -(Real.pi / 6) * (x k - y k) + (2 * Real.pi) *
        ((1 / ((k : ℝ) + 1)) * ∑ j ∈ Finset.Ico 1 k, x (k - j) * y j) := by
    have hmul := mul_le_mul_of_nonneg_left
      (slice_moment_diff_bound hα0 hα1 h h₀ hs.1 hs_poly (Finset.mem_Icc.mp hk).1)
      (div_nonneg (pow_nonneg ha₁_pos.le k) (Nat.cast_nonneg k.factorial))
    have hsum_eq : (a₁ ^ k / (k.factorial : ℝ)) * ((2 * Real.pi / ((k : ℝ) + 1)) *
          ∑ j ∈ Finset.Ico 1 k, (k.choose j : ℝ) * M (2 * (k - j) + 1) * M (2 * j)) =
        (2 * Real.pi) * ((1 / ((k : ℝ) + 1)) * ∑ j ∈ Finset.Ico 1 k, x (k - j) * y j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := (Finset.mem_Ico.mp hj).2.le
      have hch : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) =
          (k.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
      dsimp only [x, y]
      rw [show a₁ ^ k = a₁ ^ (k - j) * a₁ ^ j by rw [← pow_add, Nat.sub_add_cancel hjk]]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j)), show (k : ℝ) + 1 ≠ 0 by positivity]
      rw [← hch]; ring
    exact hmul.trans_eq (by dsimp only [x, y, M]; rw [← hsum_eq]; ring)
  have hsum_bd := Finset.sum_le_sum hGk_le
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum_bd
  have hG_le := hsum_bd.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (double_sum_cross_bound hN hx_nn hy_nn) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) _)
  obtain ⟨hy1_le, hx1_le, ha1_x1, hU_le_W⟩ :=
    trunc_gaussian_moment_chain hα0 hα1 h h₀ hs.1 ha₁_pos ha₁_24 hs_poly hN
  let U := ∑ j ∈ Finset.Icc 2 N, y j; let W := ∑ m ∈ Finset.Icc 2 N, x m
  change y 1 ≤ a₁ at hy1_le; change x 1 ≤ (3 / 200 : ℝ) * (U / a₁) + 250000 * a₁ at hx1_le
  change a₁ * x 1 ≤ (3 / 200 : ℝ) * U + 250000 * a₁ ^ 2 at ha1_x1
  change U ≤ (1 / 2 : ℝ) * W + 24 * a₁ ^ 2 at hU_le_W
  change _ ≤ -(Real.pi / 6) * (W - U) + 2 * Real.pi * ((1 / 3 : ℝ) * x 1 * y 1 +
    (1 / 4 : ℝ) * y 1 * W + (1 / 4 : ℝ) * x 1 * U + (1 / 5 : ℝ) * W * U) at hG_le
  have hU_nn : 0 ≤ U := Finset.sum_nonneg fun _ _ ↦ hy_nn _
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ hx_nn _
  have hCa₁ : C₀ * a₁ ≤ 1 / 4000 :=
    (le_div_iff₀' (by linarith : 0 < C₀)).mp (ha₁_C₀.trans_eq (by ring))
  have hUa₁ : U / a₁ ≤ 1 / 2000 := by rw [div_le_iff₀ ha₁_pos]; nlinarith [hUb, hCa₁]
  have hU_small : U ≤ 1 / 48000 := by nlinarith [hUb, hCa₁]
  have ha1_tiny : a₁ ≤ 1 / 16000000000 :=
    ha₁_C₀.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hx1_small : x 1 ≤ 1 / 10000 := by linarith [hx1_le, hUa₁, ha1_tiny]
  have h2' : (1 / 2 : ℝ) * (a₁ * W) ≤ (1 / 48 : ℝ) * W := by nlinarith [ha₁_24, hW_nn]
  have hcoeff_bd : -(1 / 6 : ℝ) * (W - U) + 2 * ((1 / 3 : ℝ) * x 1 * y 1 + (1 / 4 : ℝ) * y 1 * W +
      (1 / 4 : ℝ) * x 1 * U + (1 / 5 : ℝ) * W * U) ≤
      -(1 / 8 : ℝ) * W + (1 / 6 + 1 / 100 + 1 / 20000 : ℝ) * U + (500000 / 3 : ℝ) * a₁ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hy1_le (hx_nn 1), mul_le_mul_of_nonneg_right hy1_le hW_nn,
      mul_le_mul_of_nonneg_right hx1_small hU_nn, mul_le_mul_of_nonneg_left hU_small hW_nn,
      h2', ha1_x1]
  have hcomb : (∑ k ∈ Finset.Icc 2 N, (a₁ ^ k / (k.factorial : ℝ)) * ((1 / 4 : ℝ) *
        ∫ r : T3, wT(f s, r) * dQ3(α, fun v ↦ ‖v‖ ^ (2 * k), r) ∂μ3)) ≤
      Real.pi * (-(1 / 8 : ℝ) * W + (1 / 6 + 1 / 100 + 1 / 20000 : ℝ) * U +
        (500000 / 3 : ℝ) * a₁ ^ 2) :=
    hG_le.trans ((mul_le_mul_of_nonneg_left hcoeff_bd Real.pi_pos.le).trans_eq' (by ring))
  have hW_to_U : -(1 / 8 : ℝ) * W ≤ -(1 / 4 : ℝ) * U + 6 * a₁ ^ 2 := by nlinarith [hU_le_W]
  have h4M : 4000000 * a₁ ^ 2 ≤ U := haU.trans' (mul_le_mul_of_nonneg_right hC₀_ge (sq_nonneg a₁))
  exact hcomb.trans (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (by linarith))

private lemma trunc_gaussian_integral_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h : IsInelasticBoltzmannSolution α f₀ f)
    (h₀ : IsNormalizedInitialDatum f₀) {r₀ a₁ T s : ℝ} (hr₀ : 0 < r₀) (hT : 0 ≤ T)
    (hinit : Integrable (fun v ↦ f₀ v * Real.exp (r₀ * ‖v‖ ^ 2)) volume) (hs : s ∈ Icc 0 T)
    (N : ℕ) :
    let U : ℝ → ℝ := fun τ ↦
      ∑ k ∈ Finset.Icc 2 N, (a₁ ^ k / (k.factorial : ℝ)) * ∫ v, f τ v * ‖v‖ ^ (2 * k)
    let G : ℝ → ℝ := fun τ ↦ ∑ k ∈ Finset.Icc 2 N, (a₁ ^ k / (k.factorial : ℝ)) *
      ((1 / 4 : ℝ) * ∫ r : T3, wT(f τ, r) * dQ3(α, fun v ↦ ‖v‖ ^ (2 * k), r) ∂μ3)
    IntegrableOn G (Icc 0 T) volume ∧ U s = U 0 + ∫ τ in (0 : ℝ)..s, G τ := by
  have := sfinite_μ3
  let Gk : ℕ → ℝ → ℝ := fun k τ ↦
    (1 / 4 : ℝ) * ∫ r : T3, wT(f τ, r) * dQ3(α, fun v ↦ ‖v‖ ^ (2 * k), r) ∂μ3
  have hk_int (k : ℕ) (hk : 2 ≤ k) : IntegrableOn (Gk k) (Icc 0 T) volume :=
    ((weak_even_pow_eq_of_gaussian_init hα0 hα1 h h₀ hr₀
      hinit hk le_rfl hT).1.integral_prod_left).const_mul _
  refine ⟨integrable_finsetSum (Finset.Icc 2 N) fun k hk ↦
    (hk_int k (Finset.mem_Icc.mp hk).1).const_mul _, ?_⟩
  have heach (k : ℕ) (hk : 2 ≤ k) : (∫ v, f s v * ‖v‖ ^ (2 * k)) -
      (∫ v, f 0 v * ‖v‖ ^ (2 * k)) = ∫ τ in (0 : ℝ)..s, Gk k τ := by
    obtain ⟨hq_int, hweak⟩ :=
      weak_even_pow_eq_of_gaussian_init hα0 hα1 h h₀ hr₀ hinit hk le_rfl hs.1
    rw [hweak, integral_prod _ hq_int, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hs.1, ← intervalIntegral.integral_const_mul]
  have hi (k : ℕ) (hk : k ∈ Finset.Icc 2 N) :
      IntervalIntegrable (fun τ ↦ (a₁ ^ k / (k.factorial : ℝ)) * Gk k τ) volume 0 s :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
      ((hk_int k (Finset.mem_Icc.mp hk).1).mono_set
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)))).const_mul _
  rw [intervalIntegral.integral_finsetSum hi]; simp_rw [intervalIntegral.integral_const_mul]
  have hsub : (∑ k ∈ Finset.Icc 2 N, (a₁ ^ k / (k.factorial : ℝ)) * ∫ τ in (0 : ℝ)..s, Gk k τ) =
      ∑ k ∈ Finset.Icc 2 N, (a₁ ^ k / (k.factorial : ℝ)) *
        ((∫ v, f s v * ‖v‖ ^ (2 * k)) - ∫ v, f 0 v * ‖v‖ ^ (2 * k)) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [heach k (Finset.mem_Icc.mp hk).1]
  rw [hsub]; simp only [mul_sub, Finset.sum_sub_distrib]; ring

private def uniformGaussC0 (r₀ I₀ : ℝ) : ℝ := max I₀ 1 / r₀ ^ 2 + 4000000
private def uniformGaussA1 (r₀ I₀ : ℝ) : ℝ :=
  min (min r₀ (1 / 24)) (1 / (4000 * uniformGaussC0 r₀ I₀))
private lemma uniformGaussC0_pos (r₀ I₀ : ℝ) : 0 < uniformGaussC0 r₀ I₀ := by
  dsimp only [uniformGaussC0]; positivity
private lemma uniformGaussA1_pos {r₀ : ℝ} (hr₀ : 0 < r₀) (I₀ : ℝ) :
    0 < uniformGaussA1 r₀ I₀ := by
  have hC₀ := uniformGaussC0_pos r₀ I₀
  dsimp only [uniformGaussA1]; exact lt_min (lt_min hr₀ (by norm_num)) (by positivity)

private lemma uniform_trunc_gaussian_moment_bound_of_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h : IsInelasticBoltzmannSolution α f₀ f)
    (h₀ : IsNormalizedInitialDatum f₀) {r₀ I₀ : ℝ} (hr₀ : 0 < r₀)
    (hinit : Integrable (fun v ↦ f₀ v * Real.exp (r₀ * ‖v‖ ^ 2)) volume)
    (hI₀ : (∫ v, f₀ v * Real.exp (r₀ * ‖v‖ ^ 2)) ≤ I₀) :
    ∀ T ≥ 0, ∀ t ∈ Icc 0 T, ∀ N ≥ 2,
      ∑ k ∈ Finset.Icc 2 N, (uniformGaussA1 r₀ I₀ ^ k / (k.factorial : ℝ)) *
        ∫ v, f t v * ‖v‖ ^ (2 * k) ≤ 2 * (uniformGaussC0 r₀ I₀ * uniformGaussA1 r₀ I₀ ^ 2) :=
  fun T hT t ht N hN ↦ barrier_le_of_integral_nonpos_on_band
    (a := uniformGaussC0 r₀ I₀ * uniformGaussA1 r₀ I₀ ^ 2)
    (b := 2 * (uniformGaussC0 r₀ I₀ * uniformGaussA1 r₀ I₀ ^ 2)) hT
    (lt_two_mul_self (mul_pos (uniformGaussC0_pos r₀ I₀)
      (sq_pos_of_pos (uniformGaussA1_pos hr₀ I₀))))
    (trunc_gaussian_integral_eq hα0 hα1 h h₀ hr₀ hT hinit ⟨le_rfl, hT⟩ N).1
    (fun s hs ↦ (trunc_gaussian_integral_eq hα0 hα1 h h₀ hr₀ hT hinit hs N).2)
    (trunc_gaussian_init_le h h₀ hr₀ (uniformGaussA1_pos hr₀ I₀)
      ((min_le_left _ _).trans (min_le_left _ _)) hinit
      ((div_le_div_of_nonneg_right (max_le_max_right 1 hI₀) (sq_nonneg r₀)).trans
        (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 4000000))) N)
    (fun s hs haU hUb ↦ trunc_gaussian_band_nonpos hα0 hα1 h h₀ hr₀ hT hinit hs
      (uniformGaussA1_pos hr₀ I₀) (le_add_of_nonneg_left (by positivity : 0 ≤ max I₀ 1 / r₀ ^ 2))
      ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _) hN haU hUb) t ht

private lemma trunc_exp_partial_sum_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h : IsInelasticBoltzmannSolution α f₀ f)
    (h₀ : IsNormalizedInitialDatum f₀) {r₀ a₁ b t : ℝ} (hr₀ : 0 < r₀) (ha₁ : 0 < a₁)
    (ht : 0 ≤ t) (hinit : Integrable (fun v ↦ f₀ v * Real.exp (r₀ * ‖v‖ ^ 2)) volume)
    (htrunc : ∀ N ≥ 2, ∑ k ∈ Finset.Icc 2 N, (a₁ ^ k / (k.factorial : ℝ)) *
      ∫ v, f t v * ‖v‖ ^ (2 * k) ≤ b) (N : ℕ) :
    Integrable (fun v ↦ f t v * ∑ k ∈ Finset.range (N + 1), (a₁ * ‖v‖ ^ 2) ^ k / k.factorial)
      volume ∧ (∫ v, f t v * ∑ k ∈ Finset.range (N + 1),
        (a₁ * ‖v‖ ^ 2) ^ k / (k.factorial : ℝ)) ≤ 1 + a₁ + b := by
  have hf_poly (k : ℕ) : Integrable (fun v ↦ f t v * ‖v‖ ^ (2 * k)) volume :=
    ((integrable_mul_norm_pow_of_gaussian_init hα0 hα1 h h₀ hr₀ hinit (2 * k) ht).choose_spec.2
      t ⟨ht, le_rfl⟩).1
  have heq : (fun v ↦ f t v * ∑ k ∈ Finset.range (N + 1), (a₁ * ‖v‖ ^ 2) ^ k /
        (k.factorial : ℝ)) = fun v ↦ ∑ k ∈ Finset.range (N + 1),
          (a₁ ^ k / (k.factorial : ℝ)) * (f t v * ‖v‖ ^ (2 * k)) := by
    ext v; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← pow_mul, mul_comm 2 k]; ring
  refine ⟨heq ▸ integrable_finsetSum _ fun k _ ↦ (hf_poly k).const_mul _, ?_⟩
  rw [heq, integral_finsetSum _ fun k _ ↦ (hf_poly k).const_mul _]; simp_rw [integral_const_mul]
  have hE1 := mul_le_mul_of_nonneg_left (h.integral_mul_norm_sq_le_one h₀ hα0.le hα1 ht) ha₁.le
  have hb0 : 0 ≤ b := le_trans (Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity)
    (integral_nonneg fun v ↦ mul_nonneg (h.nonneg t ht v) (pow_nonneg (norm_nonneg _) _)))
    (htrunc 2 le_rfl)
  rcases N with _ | _ | M
  · simp [h.integral_eq_one h₀ ht]; linarith
  · rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [h.integral_eq_one h₀ ht]; linarith
  · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < M + 3),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < M + 3),
      show M + 2 + 1 = Order.succ (M + 2) by rfl, Finset.Ico_succ_right_eq_Icc 2 (M + 2)]
    simp [h.integral_eq_one h₀ ht]; linarith [htrunc (M + 2) (by omega)]

/-- **Uniform-constant Gaussian moment propagation**: for fixed `r₀ > 0` and `I₀ ≥ 0`, provides
constants `a₁ > 0` and `K₂ > 0` depending strictly on `r₀` and `I₀` (independent of `α ∈ (0, 1]`,
`f₀`, and `f`) such that `∫ f(t, v) exp(a₁ ‖v‖²) dv ≤ K₂` for all `t ≥ 0` whenever
`∫ f₀(v) exp(r₀ ‖v‖²) dv ≤ I₀`. -/
theorem exists_uniform_gaussian_moment_bound_of_le {r₀ I₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ a₁ > 0, ∃ K₂ > 0, ∀ {α : ℝ}, 0 < α → α ≤ 1 → ∀ {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ},
      IsInelasticBoltzmannSolution α f₀ f → IsNormalizedInitialDatum f₀ →
      Integrable (fun v ↦ f₀ v * Real.exp (r₀ * ‖v‖ ^ 2)) volume →
      (∫ v, f₀ v * Real.exp (r₀ * ‖v‖ ^ 2)) ≤ I₀ → ∀ t ≥ 0,
        Integrable (fun v ↦ f t v * Real.exp (a₁ * ‖v‖ ^ 2)) volume ∧
          (∫ v, f t v * Real.exp (a₁ * ‖v‖ ^ 2)) ≤ K₂ := by
  let a₁ := uniformGaussA1 r₀ I₀; let b := 2 * (uniformGaussC0 r₀ I₀ * a₁ ^ 2)
  have ha₁ := uniformGaussA1_pos hr₀ I₀; have hC₀ := uniformGaussC0_pos r₀ I₀
  refine ⟨a₁, ha₁, 1 + a₁ + b, by positivity, fun {α} hα0 hα1 {f₀ f} h h₀ hinit hI₀ t ht ↦ ?_⟩
  have htrunc := uniform_trunc_gaussian_moment_bound_of_le hα0 hα1 h h₀ hr₀ hinit hI₀
  let g : R3 → ℝ := fun v ↦ f t v * Real.exp (a₁ * ‖v‖ ^ 2)
  let hseq : ℕ → R3 → ℝ := fun N v ↦
    f t v * ∑ k ∈ Finset.range (N + 1), (a₁ * ‖v‖ ^ 2) ^ k / (k.factorial : ℝ)
  have hg_meas : Measurable g := (h.measurable_time_slice t).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).measurable
  have hh_meas (N : ℕ) : Measurable (hseq N) := (h.measurable_time_slice t).mul
    (Finset.measurable_sum (Finset.range (N + 1)) fun k _ ↦
      (((continuous_const.mul (continuous_norm.pow 2)).pow k).div_const
        (k.factorial : ℝ)).measurable)
  have hh_nn (N : ℕ) (v : R3) : 0 ≤ hseq N v := mul_nonneg (h.nonneg t ht v)
    (Finset.sum_nonneg fun k _ ↦
      div_nonneg (pow_nonneg (mul_nonneg ha₁.le (sq_nonneg _)) k) (Nat.cast_nonneg _))
  have hh_mono (v : R3) : Monotone (fun N ↦ hseq N v) := fun _ _ hN ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right hN 1)) fun k _ _ ↦
        div_nonneg (pow_nonneg (mul_nonneg ha₁.le (sq_nonneg _)) k) (Nat.cast_nonneg _))
      (h.nonneg t ht v)
  have hh_lim (v : R3) : Tendsto (fun N ↦ hseq N v) atTop (𝓝 (g v)) := by
    have hexp : HasSum (fun k : ℕ ↦ (a₁ * ‖v‖ ^ 2) ^ k / (k.factorial : ℝ))
        (Real.exp (a₁ * ‖v‖ ^ 2)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (a₁ * ‖v‖ ^ 2)
    exact (hexp.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (f t v)
  exact integrable_of_monotone_tendsto_bound hg_meas
    (fun v ↦ mul_nonneg (h.nonneg t ht v) (Real.exp_pos _).le) hh_meas hh_nn hh_mono hh_lim
    (trunc_exp_partial_sum_le hα0 hα1 h h₀ hr₀ ha₁ ht hinit (htrunc t ht t ⟨ht, le_rfl⟩))
    (by positivity)

/-- **Uniform-in-time Gaussian moment propagation** (`\eqref{C_2_thm}`, Mischler–Mouhot–Ricard
Prop. 3.2-(ii)): for `0 < α ≤ 1`, any normalized initial datum `f₀` with finite Gaussian moment
`∫ f₀(v) exp(r₀ ‖v‖²) dv < ∞` (`r₀ > 0`), and any `IsInelasticBoltzmannSolution α f₀ f`, there
exist `a₁ > 0` and `K₂ > 0` such that `sup_{t ≥ 0} ∫ f(t, v) exp(a₁ ‖v‖²) dv ≤ K₂`. -/
theorem exists_uniform_gaussian_moment_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h : IsInelasticBoltzmannSolution α f₀ f)
    (h₀ : IsNormalizedInitialDatum f₀) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hinit : Integrable (fun v ↦ f₀ v * Real.exp (r₀ * ‖v‖ ^ 2)) volume) :
    ∃ a₁ > 0, ∃ K₂ > 0, ∀ t ≥ 0,
      Integrable (fun v ↦ f t v * Real.exp (a₁ * ‖v‖ ^ 2)) volume ∧
        (∫ v, f t v * Real.exp (a₁ * ‖v‖ ^ 2)) ≤ K₂ :=
  let ⟨a₁, ha₁, K₂, hK₂, hmain⟩ := exists_uniform_gaussian_moment_bound_of_le
    (I₀ := ∫ v, f₀ v * Real.exp (r₀ * ‖v‖ ^ 2)) hr₀
  ⟨a₁, ha₁, K₂, hK₂, hmain hα0 hα1 h h₀ hinit le_rfl⟩

/-- Uniform-in-time factorial bounds on all even polynomial moments `∫ f(t, v) ‖v‖ ^ (2 * k) dv`
for all `t ≥ 0` and `k : ℕ`, deduced directly from `exists_uniform_gaussian_moment_bound`. -/
theorem uniform_poly_moment_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h : IsInelasticBoltzmannSolution α f₀ f)
    (h₀ : IsNormalizedInitialDatum f₀) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hinit : Integrable (fun v ↦ f₀ v * Real.exp (r₀ * ‖v‖ ^ 2)) volume) :
    ∃ a₁ > 0, ∃ K₂ > 0, ∀ t ≥ 0, ∀ k : ℕ,
      Integrable (fun v ↦ f t v * ‖v‖ ^ (2 * k)) volume ∧
        (∫ v, f t v * ‖v‖ ^ (2 * k)) ≤ ((k.factorial : ℝ) / a₁ ^ k) * K₂ := by
  obtain ⟨a₁, ha₁, K₂, hK₂, hgauss⟩ := exists_uniform_gaussian_moment_bound hα0 hα1 h h₀ hr₀ hinit
  exact ⟨a₁, ha₁, K₂, hK₂, fun t ht k ↦
    let ⟨hint, hle⟩ := integrable_mul_norm_even_pow_of_gaussian (h.measurable_time_slice t)
      (h.nonneg t ht) ha₁ (hgauss t ht).1 k
    ⟨hint, hle.trans (mul_le_mul_of_nonneg_left (hgauss t ht).2 (by positivity))⟩⟩

end Papers.arxiv_2406_15077
end
