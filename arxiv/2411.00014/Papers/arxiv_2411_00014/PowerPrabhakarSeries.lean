module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dharmendra Kumar Singh, "On Generalized
   Free Electron Laser Equation", arXiv:2411.00014, https://arxiv.org/abs/2411.00014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.IncompleteMittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Papers.arxiv_2411_00014.Definitions
public import Papers.arxiv_2411_00014.VolterraUniqueness

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Data.Nat.Factorial.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Analytic Series Theory for Power-Weighted Cauchy-Convolution Prabhakar Series

Uniform convergence, continuity up to the origin, $C^\infty$ regularity, and term-by-term
integer-order differentiation on $(0, \infty)$ for the power-weighted Cauchy-convolution
Prabhakar series

$$\mathrm{powCauchyPrabhakar}\;\gamma\;\sigma\;c\;\omega\;\rho\;x\;\zeta\;\mu =
  \sum_{k=0}^\infty \omega^k \mu^{\gamma + \sigma k}
  E_{\rho, \gamma + 1 + \sigma k}^{[c; x]\star k}(i\zeta \mu^\rho),$$

supporting Theorems 2.1 and 2.2 of Dharmendra Kumar Singh, *On Generalized Free Electron Laser
Equation* (`arXiv:2411.00014`).

## Main declarations

- `Papers.«arxiv-2411.00014».felKernel`: the generalized FEL Volterra kernel
  $t^{b - 1} E_{\rho, b}^{[c, x]}(i\zeta t^\rho)$ with unfolding lemma `felKernel_def`.
- `Papers.«arxiv-2411.00014».powCauchyPrabhakar`: the power-weighted $k$-fold
  Cauchy-convolution Prabhakar series with unfolding lemma `powCauchyPrabhakar_def`.
- `Papers.«arxiv-2411.00014».continuousOn_powCauchyPrabhakar_Ioi`,
  `Papers.«arxiv-2411.00014».continuousOn_powCauchyPrabhakar_Icc`: continuity on $(0, \infty)$
  and, when $\gamma = 0 \vee \mathrm{Re}(\gamma) > 0$, on $[0, T]$.
- `Papers.«arxiv-2411.00014».hasDerivAt_powCauchyPrabhakar`,
  `Papers.«arxiv-2411.00014».contDiffOn_powCauchyPrabhakar_Ioi`,
  `Papers.«arxiv-2411.00014».iteratedDeriv_powCauchyPrabhakar`: $C^\infty$-smoothness and
  term-by-term $m$-th differentiation on $(0, \infty)$.

## Source correspondence

- Equations `(2.1)`, `(2.4)`, `(2.6)`, `(2.15)`, `(2.18)`, and `(2.20)` in `Sintu_1980_=+.tex`:
  uniform convergence, continuity, and term-by-term differentiation for the series defining
  $y_r(\mu)$ and $\aleph(\mu)$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2411_00014

/-! ### Generalized FEL Kernel and Power-Weighted Cauchy-Convolution Series -/

/-- The Volterra memory kernel $t^{b - 1} E_{\rho, b}^{[c, x]}(i\zeta t^\rho)$ appearing in the
generalized FEL equations `(2.1)` and `(2.15)`. -/
noncomputable def felKernel (b c : ℂ) (ρ x ζ t : ℝ) : ℂ :=
  (t : ℂ) ^ (b - 1) *
    Complex.upperIncompleteMittagLeffler (ρ : ℂ) b c x
      (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))

/-- Definitional unfolding of `felKernel`. -/
lemma felKernel_def (b c : ℂ) (ρ x ζ t : ℝ) :
    felKernel b c ρ x ζ t =
      (t : ℂ) ^ (b - 1) *
        Complex.upperIncompleteMittagLeffler (ρ : ℂ) b c x
          (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ)) := rfl

/-- Power-weighted $k$-fold Cauchy-convolution Prabhakar series
$\sum_{k=0}^\infty \omega^k \mu^{\gamma + \sigma k}
E_{\rho, \gamma + 1 + \sigma k}^{[c; x]\star k}(i\zeta \mu^\rho)$. -/
noncomputable def powCauchyPrabhakar
    (γ σ c «ω» : ℂ) (ρ x ζ μ : ℝ) : ℂ :=
  ∑' k : ℕ, «ω» ^ k * (μ : ℂ) ^ (γ + σ * (k : ℂ)) *
    Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
      (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ))

/-- Definitional unfolding of `powCauchyPrabhakar`. -/
lemma powCauchyPrabhakar_def (γ σ c «ω» : ℂ) (ρ x ζ μ : ℝ) :
    powCauchyPrabhakar γ σ c «ω» ρ x ζ μ =
      ∑' k : ℕ, «ω» ^ k * (μ : ℂ) ^ (γ + σ * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
          (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ)) := rfl

/-! ### Elementary Combinatorial and Stirling Majorants -/

private lemma ascPochhammer_eval_nonneg_of_nonneg (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ (ascPochhammer ℝ m).eval r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by linarith [Nat.cast_nonneg (α := ℝ) m])

private lemma ascPochhammer_eval_nat_le (N m : ℕ) :
    (ascPochhammer ℝ m).eval (N : ℝ) ≤ (m.factorial : ℝ) * ((Nat.choose (N + m) m : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    have hstep : (N : ℝ) + (m : ℝ) ≤ ((N + m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcomb : (N + m + 1) * (Nat.choose (N + m) m * m.factorial) =
        Nat.choose (N + (m + 1)) (m + 1) * (m + 1).factorial := by
      have hA := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m N)
      have hB := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (m + 1) N)
      rw [Nat.add_sub_cancel] at hA hB
      have hmul : ((N + m + 1) * (Nat.choose (N + m) m * m.factorial)) * N.factorial =
          (Nat.choose (N + (m + 1)) (m + 1) * (m + 1).factorial) * N.factorial := by
        calc ((N + m + 1) * (Nat.choose (N + m) m * m.factorial)) * N.factorial
            = (N + m + 1) * (Nat.choose (N + m) m * m.factorial * N.factorial) := by ring
          _ = (N + m + 1) * (N + m).factorial := by rw [hA]
          _ = (N + (m + 1)).factorial := by
              rw [show N + (m + 1) = (N + m) + 1 by omega, Nat.factorial_succ]
          _ = Nat.choose (N + (m + 1)) (m + 1) * (m + 1).factorial * N.factorial := hB.symm
      exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos N) hmul
    calc (ascPochhammer ℝ m).eval (N : ℝ) * ((N : ℝ) + (m : ℝ))
        ≤ ((m.factorial : ℝ) * ((Nat.choose (N + m) m : ℕ) : ℝ)) * ((N + m + 1 : ℕ) : ℝ) :=
          mul_le_mul ih hstep
            (by linarith [Nat.cast_nonneg (α := ℝ) m])
            (by positivity)
      _ = (((N + m + 1) * (Nat.choose (N + m) m * m.factorial) : ℕ) : ℝ) := by
          push_cast; ring
      _ = ((Nat.choose (N + (m + 1)) (m + 1) * (m + 1).factorial : ℕ) : ℝ) := by rw [hcomb]
      _ = ((m + 1).factorial : ℝ) * ((Nat.choose (N + (m + 1)) (m + 1) : ℕ) : ℝ) := by
          push_cast; ring

private lemma multichoose_real_le_two_pow {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    Ring.multichoose r m ≤ (2 : ℝ) ^ (Nat.ceil r + m) := by
  let N : ℕ := Nat.ceil r
  have hrN : r ≤ (N : ℝ) := Nat.le_ceil r
  have hmono : (ascPochhammer ℝ m).eval r ≤ (ascPochhammer ℝ m).eval (N : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      exact mul_le_mul ih (by linarith)
        (by linarith [Nat.cast_nonneg (α := ℝ) m])
        (ascPochhammer_eval_nonneg_of_nonneg m (Nat.cast_nonneg N))
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r m
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h1
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr m.factorial_pos
  have hchoose : ((Nat.choose (N + m) m : ℕ) : ℝ) ≤ (2 : ℝ) ^ (N + m) := by
    have hc : Nat.choose (N + m) m ≤ 2 ^ (N + m) := Nat.choose_le_two_pow _ _
    exact_mod_cast hc
  have hprod : (m.factorial : ℝ) * Ring.multichoose r m ≤
      (m.factorial : ℝ) * (2 : ℝ) ^ (N + m) := by
    calc (m.factorial : ℝ) * Ring.multichoose r m
        = (ascPochhammer ℝ m).eval r := h1
      _ ≤ (ascPochhammer ℝ m).eval (N : ℝ) := hmono
      _ ≤ (m.factorial : ℝ) * ((Nat.choose (N + m) m : ℕ) : ℝ) := ascPochhammer_eval_nat_le N m
      _ ≤ (m.factorial : ℝ) * (2 : ℝ) ^ (N + m) :=
          mul_le_mul_of_nonneg_left hchoose hfac.le
  exact le_of_mul_le_mul_left hprod hfac

private lemma realGamma_re_div_norm_Gamma_le {z : ℂ} (hz : 1 ≤ z.re) :
    Real.Gamma z.re / ‖Complex.Gamma z‖ ≤ Real.exp 4 * Real.exp (π * |z.im| / 2) := by
  have hz_pos : 0 < z.re := lt_of_lt_of_le zero_lt_one hz
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_pos
  have hz_norm_ge : 1 ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have harg_le : |z.arg| ≤ π / 2 :=
    (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_pos)).le
  have hδ : (0 : ℝ) < π / 2 := half_pos Real.pi_pos
  have hst_z := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := z) (δ := π / 2)
    hδ (half_lt_self Real.pi_pos) (by linarith) hz_ne
  have hst_re := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := (z.re : ℂ)) (δ := π / 2)
    hδ (half_lt_self Real.pi_pos)
    (by rw [Complex.arg_ofReal_of_nonneg hz_pos.le, abs_zero]; linarith)
    (Complex.ofReal_ne_zero.mpr hz_pos.ne')
  rw [Complex.Gamma_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (Real.Gamma_pos_of_pos hz_pos).le] at hst_re
  have hlow_z := (abs_le.mp hst_z).1
  have hhigh_re := (abs_le.mp hst_re).2
  rw [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.norm_real,
    Real.norm_of_nonneg hz_pos.le] at hhigh_re
  have hlog_mono : (z.re - 1 / 2) * Real.log z.re ≤ (z.re - 1 / 2) * Real.log ‖z‖ :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hz_pos (Complex.re_le_norm z)) (by linarith)
  have him_arg : z.im * z.arg ≤ π * |z.im| / 2 := by
    calc z.im * z.arg ≤ |z.im * z.arg| := le_abs_self _
      _ = |z.im| * |z.arg| := abs_mul _ _
      _ ≤ |z.im| * (π / 2) := mul_le_mul_of_nonneg_left harg_le (abs_nonneg _)
      _ = π * |z.im| / 2 := by ring
  have hrem_z : 2 / ((1 - Real.cos (π / 2)) ^ 3 * ‖z‖) ≤ 2 := by
    rw [Real.cos_pi_div_two]
    norm_num
    exact div_le_self (by norm_num) hz_norm_ge
  have hrem_re : 2 / ((1 - Real.cos (π / 2)) ^ 3 * z.re) ≤ 2 := by
    rw [Real.cos_pi_div_two]
    norm_num
    exact div_le_self (by norm_num) hz
  have hG_pos : 0 < ‖Complex.Gamma z‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hz_pos)
  have hlog_diff : Real.log (Real.Gamma z.re / ‖Complex.Gamma z‖) ≤ 4 + π * |z.im| / 2 := by
    rw [Real.log_div (Real.Gamma_pos_of_pos hz_pos).ne' hG_pos.ne']
    linarith [hlow_z, hhigh_re, hlog_mono, him_arg, hrem_z, hrem_re]
  rw [← Real.exp_add, ← Real.exp_log (div_pos (Real.Gamma_pos_of_pos hz_pos) hG_pos)]
  exact Real.exp_le_exp.mpr hlog_diff

private lemma realGamma_ge_exp_neg_two_of_Icc {y : ℝ} (hy1 : 1 ≤ y) (_hy2 : y ≤ 2) :
    Real.exp (-2) ≤ Real.Gamma y := by
  have hy_pos : 0 < y := by linarith
  have hsub : Ioo (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_trans zero_lt_one ht.1
  rw [Real.Gamma_eq_integral hy_pos]
  have hconst : ∫ _t in Ioo (1 : ℝ) 2, Real.exp (-2) = Real.exp (-2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num)]
    ring
  have hdom : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (y - 1)) (Ioo (1 : ℝ) 2) :=
    (Real.GammaIntegral_convergent hy_pos).mono_set hsub
  have hle1 : ∫ _t in Ioo (1 : ℝ) 2, Real.exp (-2) ≤
      ∫ t in Ioo (1 : ℝ) 2, Real.exp (-t) * t ^ (y - 1) := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) hdom measurableSet_Ioo fun t ht ↦ ?_
    have hexp : Real.exp (-2) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [ht.2])
    have hrpow : 1 ≤ t ^ (y - 1) := by
      calc (1 : ℝ) = (1 : ℝ) ^ (y - 1) := (Real.one_rpow (y - 1)).symm
        _ ≤ t ^ (y - 1) := Real.rpow_le_rpow zero_le_one ht.1.le (sub_nonneg.mpr hy1)
    calc Real.exp (-2) = Real.exp (-2) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-t) * t ^ (y - 1) :=
          mul_le_mul hexp hrpow zero_le_one (Real.exp_pos _).le
  have hle2 : ∫ t in Ioo (1 : ℝ) 2, Real.exp (-t) * t ^ (y - 1) ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (y - 1) := by
    refine setIntegral_mono_set (Real.GammaIntegral_convergent hy_pos) ?_
      (Eventually.of_forall fun _ ht ↦ hsub ht)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _)
  rw [← hconst]
  exact hle1.trans hle2

private lemma realGamma_add_nat_ge_factorial_mul {y : ℝ} (hy1 : 1 ≤ y) (k : ℕ) :
    (k.factorial : ℝ) * Real.Gamma y ≤ Real.Gamma (y + (k : ℝ)) := by
  have hy_pos : 0 < y := by linarith
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos_k : 0 < y + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hstep : ((k + 1 : ℕ) : ℝ) ≤ y + (k : ℝ) := by push_cast; linarith
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hpos_k.ne',
      Nat.factorial_succ, Nat.cast_mul]
    calc ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) * Real.Gamma y
        = ((k + 1 : ℕ) : ℝ) * ((k.factorial : ℝ) * Real.Gamma y) := by ring
      _ ≤ (y + (k : ℝ)) * Real.Gamma (y + (k : ℝ)) :=
          mul_le_mul hstep ih (mul_nonneg (Nat.cast_nonneg _) (Real.Gamma_pos_of_pos hy_pos).le)
            hpos_k.le

private lemma realGamma_ge_exp_neg_two_mul_floor_factorial_div_two_pow {x : ℝ} (hx : 2 ≤ x) :
    Real.exp (-2) * ((Nat.floor x).factorial : ℝ) / (2 : ℝ) ^ Nat.floor x ≤ Real.Gamma x := by
  let M : ℕ := Nat.floor x
  have hM2 : 2 ≤ M := Nat.le_floor hx
  have hM1 : 1 ≤ M := by omega
  let k : ℕ := M - 1
  let y : ℝ := x - (k : ℝ)
  have hMx : (M : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxM : x < (M : ℝ) + 1 := Nat.lt_floor_add_one x
  have hk_cast : (k : ℝ) = (M : ℝ) - 1 := by
    dsimp only [k]; rw [Nat.cast_sub hM1, Nat.cast_one]
  have hy1 : 1 ≤ y := by dsimp only [y]; linarith
  have hy2 : y ≤ 2 := by dsimp only [y]; linarith
  have hyk : y + (k : ℝ) = x := by dsimp only [y]; ring
  have hgam_x : Real.exp (-2) * (k.factorial : ℝ) ≤ Real.Gamma x := by
    calc Real.exp (-2) * (k.factorial : ℝ)
        = (k.factorial : ℝ) * Real.exp (-2) := by ring
      _ ≤ (k.factorial : ℝ) * Real.Gamma y :=
          mul_le_mul_of_nonneg_left (realGamma_ge_exp_neg_two_of_Icc hy1 hy2) (Nat.cast_nonneg _)
      _ ≤ Real.Gamma (y + (k : ℝ)) := realGamma_add_nat_ge_factorial_mul hy1 k
      _ = Real.Gamma x := by rw [hyk]
  have hfac_rel : (M.factorial : ℝ) = (M : ℝ) * (k.factorial : ℝ) := by
    have h : M = k + 1 := (Nat.sub_add_cancel hM1).symm
    conv_lhs => rw [h, Nat.factorial_succ, Nat.cast_mul, ← h]
  have hM_le_two : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
  rw [div_le_iff₀ (by positivity)]
  calc Real.exp (-2) * (M.factorial : ℝ)
      = (Real.exp (-2) * (k.factorial : ℝ)) * (M : ℝ) := by rw [hfac_rel]; ring
    _ ≤ Real.Gamma x * (2 : ℝ) ^ M :=
        mul_le_mul hgam_x hM_le_two (Nat.cast_nonneg _) (by positivity)

lemma summable_pow_div_floor_factorial {α δ : ℝ} (hδ : 0 < δ) (B : ℝ) :
    Summable fun k : ℕ ↦ |B| ^ k / ((Nat.floor (α + δ * (k : ℝ))).factorial : ℝ) := by
  let K₀ : ℕ := Nat.ceil (1 / δ) + 1
  have hK₀_pos : 1 ≤ K₀ := by omega
  have hK₀_step : 1 ≤ δ * (K₀ : ℝ) := by
    have h1 : 1 / δ ≤ (K₀ : ℝ) := (Nat.le_ceil (1 / δ)).trans (by exact_mod_cast Nat.le_succ _)
    have h2 := (div_le_iff₀ hδ).mp h1
    linarith
  have hres : ∀ r : ℕ, Summable fun m : ℕ ↦
      |B| ^ (K₀ * m + r) /
        ((Nat.floor (α + δ * ((K₀ * m + r : ℕ) : ℝ))).factorial : ℝ) := by
    intro r
    refine summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num) ?_
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((2 * |B| ^ K₀ - α - δ * (r : ℝ)) / (δ * (K₀ : ℝ)))
    filter_upwards [eventually_ge_atTop M₀, eventually_ge_atTop (Nat.ceil (max 0 (-α / δ)) + 1)]
      with m hm1 hm2
    have hnonneg : 0 ≤ α + δ * ((K₀ * m + r : ℕ) : ℝ) := by
      have hceil : -α / δ ≤ (m : ℝ) :=
        (le_max_right 0 (-α / δ)).trans
          ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hm2))
      have hm_le : (m : ℝ) ≤ ((K₀ * m + r : ℕ) : ℝ) := by
        have h1 : m ≤ K₀ * m + r :=
          le_trans (Nat.le_mul_of_pos_left m hK₀_pos) (Nat.le_add_right _ _)
        exact_mod_cast h1
      have h3 : -α ≤ (m : ℝ) * δ := (div_le_iff₀ hδ).mp hceil
      nlinarith [mul_comm δ (m : ℝ)]
    have hcast : ((K₀ * (m + 1) + r : ℕ) : ℝ) = ((K₀ * m + r : ℕ) : ℝ) + (K₀ : ℝ) := by
      push_cast; ring
    have hnonneg_succ : 0 ≤ α + δ * ((K₀ * (m + 1) + r : ℕ) : ℝ) := by
      rw [hcast]; nlinarith
    have hfloor_step : Nat.floor (α + δ * ((K₀ * m + r : ℕ) : ℝ)) + 1 ≤
        Nat.floor (α + δ * ((K₀ * (m + 1) + r : ℕ) : ℝ)) := by
      rw [Nat.le_floor_iff hnonneg_succ, hcast]
      have hfl := Nat.floor_le hnonneg
      have hcast_mr : ((K₀ * m + r : ℕ) : ℝ) = (K₀ : ℝ) * (m : ℝ) + (r : ℝ) := by
        push_cast; ring
      rw [hcast_mr] at hfl
      push_cast
      nlinarith
    have hfac_mono : (Nat.floor (α + δ * ((K₀ * m + r : ℕ) : ℝ)) + 1).factorial ≤
        (Nat.floor (α + δ * ((K₀ * (m + 1) + r : ℕ) : ℝ))).factorial :=
      Nat.factorial_le hfloor_step
    let F : ℕ := Nat.floor (α + δ * ((K₀ * m + r : ℕ) : ℝ))
    have hF_ge : 2 * |B| ^ K₀ ≤ (F : ℝ) + 1 := by
      have hgt : 2 * |B| ^ K₀ - α - δ * (r : ℝ) < (m : ℝ) * (δ * (K₀ : ℝ)) :=
        (div_lt_iff₀ (by positivity)).mp (lt_of_lt_of_le hM₀ (by exact_mod_cast hm1))
      have hlt_fl : α + δ * ((K₀ * m + r : ℕ) : ℝ) < (F : ℝ) + 1 := Nat.lt_floor_add_one _
      have hcast_mr : ((K₀ * m + r : ℕ) : ℝ) = (K₀ : ℝ) * (m : ℝ) + (r : ℝ) := by
        push_cast; ring
      rw [hcast_mr] at hlt_fl
      nlinarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hpow_eq : |B| ^ (K₀ * (m + 1) + r) = |B| ^ (K₀ * m + r) * |B| ^ K₀ := by
      rw [show K₀ * (m + 1) + r = (K₀ * m + r) + K₀ by ring, pow_add]
    have hfac_succ : ((F + 1).factorial : ℝ) = ((F : ℝ) + 1) * (F.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hdiv_le : |B| ^ K₀ / ((F : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc |B| ^ (K₀ * (m + 1) + r) /
            ((Nat.floor (α + δ * ((K₀ * (m + 1) + r : ℕ) : ℝ))).factorial : ℝ)
        ≤ (|B| ^ (K₀ * m + r) * |B| ^ K₀) / ((F + 1).factorial : ℝ) := by
            rw [hpow_eq]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (by exact_mod_cast hfac_mono)
      _ = (|B| ^ K₀ / ((F : ℝ) + 1)) * (|B| ^ (K₀ * m + r) / (F.factorial : ℝ)) := by
            rw [hfac_succ, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      _ ≤ (1 / 2 : ℝ) * (|B| ^ (K₀ * m + r) / (F.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right hdiv_le (by positivity)
  let f : ℕ → ℝ := fun k ↦ |B| ^ k / ((Nat.floor (α + δ * (k : ℝ))).factorial : ℝ)
  have hsum_fin : Summable fun m : ℕ ↦ ∑ r ∈ Finset.range K₀, f (K₀ * m + r) :=
    summable_sum (s := Finset.range K₀) fun r _ ↦ hres r
  have hrange_sum : ∀ N : ℕ, ∑ k ∈ Finset.range (K₀ * N), f k =
      ∑ m ∈ Finset.range N, ∑ r ∈ Finset.range K₀, f (K₀ * m + r) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ (n := N)]
  refine @summable_of_sum_le ℕ f
    (∑' m : ℕ, ∑ r ∈ Finset.range K₀, f (K₀ * m + r)) (fun _ ↦ by positivity) fun s ↦ ?_
  let N : ℕ := s.sup id + 1
  have hsub : s ⊆ Finset.range (K₀ * N) := fun k hk ↦ by
    have hk_le : k ≤ s.sup id := Finset.le_sup (f := id) hk
    have hkN : k < N := by omega
    have hmul : N ≤ K₀ * N := Nat.le_mul_of_pos_left N hK₀_pos
    exact Finset.mem_range.mpr (lt_of_lt_of_le hkN hmul)
  calc ∑ k ∈ s, f k ≤ ∑ k ∈ Finset.range (K₀ * N), f k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ m ∈ Finset.range N, ∑ r ∈ Finset.range K₀, f (K₀ * m + r) := hrange_sum N
    _ ≤ ∑' m : ℕ, ∑ r ∈ Finset.range K₀, f (K₀ * m + r) :=
        hsum_fin.sum_le_tsum (Finset.range N) fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

lemma norm_cauchyConvPrabhakar_shifted_le {β σ c : ℂ} (hσ : 0 < σ.re) (hc : 0 < c.re)
    {x : ℝ} (hx : 0 ≤ x) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 ≤ R) :
    ∃ (C₀ B : ℝ), 0 ≤ C₀ ∧ 0 ≤ B ∧
      ∀ (k : ℕ) (z : ℂ), ‖z‖ ≤ R →
        ‖Complex.cauchyConvPrabhakar (ρ : ℂ) (β + σ * (k : ℂ)) c x k z‖ ≤
          C₀ * (B ^ k / ((Nat.floor (β.re + σ.re * (k : ℝ))).factorial : ℝ)) := by
  let A : ℝ := (Real.Gamma c.re / ‖Complex.Gamma c‖) * (2 : ℝ) ^ Nat.ceil c.re
  have hA : 0 ≤ A := by positivity
  let R_m : ℝ := 2 * (2 : ℝ) ^ Nat.ceil ρ * R
  have hRm : 0 ≤ R_m := by positivity
  let S_m : ℝ := ∑' m : ℕ, R_m ^ m / ((Nat.floor (ρ * (m : ℝ))).factorial : ℝ)
  have hSm_sum : Summable fun m : ℕ ↦ R_m ^ m / ((Nat.floor (ρ * (m : ℝ))).factorial : ℝ) := by
    have h := summable_pow_div_floor_factorial (α := 0) hρ R_m
    simpa [abs_of_nonneg hRm] using h
  have hSm : 0 ≤ S_m := tsum_nonneg fun _ ↦ by positivity
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt ((2 - β.re) / σ.re)
  let N₁ : ℕ := max K₁ 1
  have hN₁_re : ∀ k : ℕ, N₁ ≤ k → 2 ≤ (β + σ * (k : ℂ)).re := fun k hk ↦ by
    have hgt : 2 - β.re < (K₁ : ℝ) * σ.re := (div_lt_iff₀ hσ).mp hK₁
    have hk_le : (K₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_left K₁ 1) hk
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero,
      sub_zero]
    nlinarith
  let B : ℝ := max 1 (A * Real.exp (π * |σ.im| / 2) * (2 : ℝ) ^ Nat.ceil σ.re)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB : 0 ≤ B := zero_le_one.trans hB1
  let tailConst : ℝ :=
    2 * Real.exp 6 * Real.exp (π * |β.im| / 2) * (2 : ℝ) ^ Nat.ceil |β.re| * S_m
  let pre_bound : ℝ := ∑ k ∈ Finset.range N₁,
    ((Nat.floor (β.re + σ.re * (k : ℝ))).factorial : ℝ) *
      ∑' m : ℕ, ‖Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k m /
        Complex.Gamma ((ρ : ℂ) * (m : ℂ) + (β + σ * (k : ℂ)))‖ * R ^ m
  let C₀ : ℝ := max tailConst pre_bound
  have hC₀ : 0 ≤ C₀ := (by positivity : 0 ≤ tailConst).trans (le_max_left _ _)
  refine ⟨C₀, B, hC₀, hB, fun k z hz ↦ ?_⟩
  have hsum_k := Complex.summable_norm_cauchyConvPrabhakar_term (ρ := (ρ : ℂ))
    (by simp [hρ]) (β + σ * (k : ℂ)) hc hx k z
  have hnorm_le : ‖Complex.cauchyConvPrabhakar (ρ : ℂ) (β + σ * (k : ℂ)) c x k z‖ ≤
      ∑' m : ℕ, ‖Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k m /
        Complex.Gamma ((ρ : ℂ) * (m : ℂ) + (β + σ * (k : ℂ)))‖ * R ^ m := by
    rw [Complex.cauchyConvPrabhakar_def]
    refine (norm_tsum_le_tsum_norm hsum_k).trans (Summable.tsum_le_tsum (fun m ↦ ?_) hsum_k ?_)
    · rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz m) (norm_nonneg _)
    · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
        (Complex.summable_norm_cauchyConvPrabhakar_term (ρ := (ρ : ℂ))
          (by simp [hρ]) (β + σ * (k : ℂ)) hc hx k (R : ℂ))
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR]
  rcases lt_or_ge k N₁ with hlt | hge
  · have hsingle : ((Nat.floor (β.re + σ.re * (k : ℝ))).factorial : ℝ) *
        (∑' m : ℕ, ‖Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k m /
          Complex.Gamma ((ρ : ℂ) * (m : ℂ) + (β + σ * (k : ℂ)))‖ * R ^ m) ≤ pre_bound :=
      Finset.single_le_sum
        (f := fun j : ℕ ↦ ((Nat.floor (β.re + σ.re * (j : ℝ))).factorial : ℝ) *
          ∑' m : ℕ, ‖Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) j m /
            Complex.Gamma ((ρ : ℂ) * (m : ℂ) + (β + σ * (j : ℂ)))‖ * R ^ m)
        (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ ↦ by positivity))
        (Finset.mem_range.mpr hlt)
    have hfac_pos : (0 : ℝ) < ((Nat.floor (β.re + σ.re * (k : ℝ))).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hBk : (1 : ℝ) ≤ B ^ k := one_le_pow₀ hB1
    calc ‖Complex.cauchyConvPrabhakar (ρ : ℂ) (β + σ * (k : ℂ)) c x k z‖
        ≤ ∑' m : ℕ, ‖Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k m /
            Complex.Gamma ((ρ : ℂ) * (m : ℂ) + (β + σ * (k : ℂ)))‖ * R ^ m := hnorm_le
      _ ≤ pre_bound / ((Nat.floor (β.re + σ.re * (k : ℝ))).factorial : ℝ) :=
          (le_div_iff₀' hfac_pos).mpr hsingle
      _ ≤ C₀ * (B ^ k / ((Nat.floor (β.re + σ.re * (k : ℝ))).factorial : ℝ)) := by
          rw [div_eq_mul_inv, mul_div_assoc']
          exact mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (le_mul_of_one_le_right hC₀ hBk)) (by positivity)
  · have hk2 : 2 ≤ β.re + σ.re * (k : ℝ) := by
      have h := hN₁_re k hge
      simpa only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        mul_zero, sub_zero] using h
    let Q : ℕ := Nat.floor (β.re + σ.re * (k : ℝ))
    have hQ_pos : (0 : ℝ) < (Q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hterm_m : ∀ m : ℕ,
        ‖Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k m /
          Complex.Gamma ((ρ : ℂ) * (m : ℂ) + (β + σ * (k : ℂ)))‖ * R ^ m ≤
        ((2 * Real.exp 6 * Real.exp (π * |β.im| / 2) * (2 : ℝ) ^ Nat.ceil |β.re|) *
          (B ^ k / (Q.factorial : ℝ))) *
          (R_m ^ m / ((Nat.floor (ρ * (m : ℝ))).factorial : ℝ)) := fun m ↦ by
      let w : ℂ := (ρ : ℂ) * (m : ℂ) + (β + σ * (k : ℂ))
      have hw_re : w.re = ρ * (m : ℝ) + (β.re + σ.re * (k : ℝ)) := by
        simp only [w, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
      have hw_ge2 : 2 ≤ w.re := by linarith [hw_re, hk2, show 0 ≤ ρ * (m : ℝ) by positivity]
      have hw_im : |w.im| ≤ |β.im| + |σ.im| * (k : ℝ) := by
        have him : w.im = β.im + σ.im * (k : ℝ) := by
          simp only [w, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.natCast_re, Complex.natCast_im, mul_zero, zero_mul, add_zero, zero_add]
        rw [him]
        calc |β.im + σ.im * (k : ℝ)| ≤ |β.im| + |σ.im * (k : ℝ)| := abs_add_le _ _
          _ = |β.im| + |σ.im| * (k : ℝ) := by rw [abs_mul, Nat.abs_cast]
      have hst := realGamma_re_div_norm_Gamma_le (z := w) (by linarith [hw_ge2])
      have hG_w : 0 < ‖Complex.Gamma w‖ :=
        norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))
      let P : ℕ := Nat.floor (ρ * (m : ℝ))
      have hPQ_le : P + Q ≤ Nat.floor w.re := by
        rw [Nat.le_floor_iff (by linarith), Nat.cast_add, hw_re]
        exact add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by linarith [hk2]))
      have hfac_pq : (P.factorial : ℝ) * (Q.factorial : ℝ) ≤ ((Nat.floor w.re).factorial : ℝ) := by
        have h1 : P.factorial * Q.factorial ≤ (P + Q).factorial := by
          have hch : 1 ≤ Nat.choose (P + Q) P := Nat.choose_pos (Nat.le_add_right P Q)
          have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right P Q)
          rw [Nat.add_sub_cancel_left, Nat.mul_assoc] at h2
          calc P.factorial * Q.factorial
              = 1 * (P.factorial * Q.factorial) := (one_mul _).symm
            _ ≤ Nat.choose (P + Q) P * (P.factorial * Q.factorial) :=
                Nat.mul_le_mul_right _ hch
            _ = (P + Q).factorial := h2
        exact_mod_cast h1.trans (Nat.factorial_le hPQ_le)
      have htwo_fl : (2 : ℝ) ^ Nat.floor w.re ≤ (2 : ℝ) ^ (P + Q + 1) := by
        have hfl_lt : (Nat.floor w.re : ℝ) < ((P + Q + 2 : ℕ) : ℝ) := by
          have h1 := Nat.floor_le (show 0 ≤ w.re by linarith)
          have h2 : ρ * (m : ℝ) < (P : ℝ) + 1 := Nat.lt_floor_add_one _
          have h3 : β.re + σ.re * (k : ℝ) < (Q : ℝ) + 1 := Nat.lt_floor_add_one _
          push_cast
          linarith [hw_re, h1, h2, h3]
        have hnat_le : Nat.floor w.re ≤ P + Q + 1 :=
          Nat.lt_succ_iff.mp (by exact_mod_cast hfl_lt)
        exact pow_le_pow_right₀ (by norm_num) hnat_le
      have hgam_low : Real.exp (-2) * ((P.factorial : ℝ) * (Q.factorial : ℝ)) /
          (2 : ℝ) ^ (P + Q + 1) ≤ Real.Gamma w.re :=
        (div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hfac_pq (Real.exp_pos _).le)
          (by positivity) htwo_fl).trans
          (realGamma_ge_exp_neg_two_mul_floor_factorial_div_two_pow hw_ge2)
      have hmc_le : ‖Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k m‖ ≤
          A ^ k * (2 : ℝ) ^ m := by
        have h1 := Complex.norm_cauchyConvPow_incompletePochhammerTerm_le hc hx k m
        have h2 := multichoose_real_le_two_pow (mul_nonneg (Nat.cast_nonneg k) hc.le) m
        have hceil : Nat.ceil ((k : ℝ) * c.re) ≤ Nat.ceil c.re * k := by
          rw [Nat.ceil_le, Nat.cast_mul, mul_comm (Nat.ceil c.re : ℝ) (k : ℝ)]
          exact mul_le_mul_of_nonneg_left (Nat.le_ceil c.re) (Nat.cast_nonneg k)
        have hpow : (2 : ℝ) ^ (Nat.ceil ((k : ℝ) * c.re) + m) ≤
            ((2 : ℝ) ^ Nat.ceil c.re) ^ k * (2 : ℝ) ^ m := by
          rw [← pow_mul, ← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hceil m)
        calc ‖Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k m‖
            ≤ (Real.Gamma c.re / ‖Complex.Gamma c‖) ^ k * Ring.multichoose ((k : ℝ) * c.re) m := h1
          _ ≤ (Real.Gamma c.re / ‖Complex.Gamma c‖) ^ k *
                (((2 : ℝ) ^ Nat.ceil c.re) ^ k * (2 : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_left (h2.trans hpow) (by positivity)
          _ = A ^ k * (2 : ℝ) ^ m := by dsimp only [A]; rw [mul_pow]; ring
      have hinvG : (‖Complex.Gamma w‖)⁻¹ ≤
          (Real.exp 6 * Real.exp (π * |w.im| / 2)) *
            ((2 : ℝ) ^ (P + Q + 1) / ((P.factorial : ℝ) * (Q.factorial : ℝ))) := by
        have h2 : (‖Complex.Gamma w‖)⁻¹ ≤
            (Real.exp 4 * Real.exp (π * |w.im| / 2)) / Real.Gamma w.re := by
          rw [inv_eq_one_div, div_le_div_iff₀ hG_w (Real.Gamma_pos_of_pos (by linarith))]
          rw [div_le_iff₀ hG_w] at hst
          linarith
        have h3 : (Real.Gamma w.re)⁻¹ ≤
            Real.exp 2 * ((2 : ℝ) ^ (P + Q + 1) / ((P.factorial : ℝ) * (Q.factorial : ℝ))) := by
          have hg := (div_le_iff₀ (by positivity)).mp hgam_low
          rw [inv_eq_one_div, mul_div_assoc',
            div_le_div_iff₀ (Real.Gamma_pos_of_pos (by linarith)) (by positivity), one_mul]
          calc (P.factorial : ℝ) * (Q.factorial : ℝ)
              = Real.exp 2 * (Real.exp (-2) * ((P.factorial : ℝ) * (Q.factorial : ℝ))) := by
                  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
            _ ≤ Real.exp 2 * (Real.Gamma w.re * (2 : ℝ) ^ (P + Q + 1)) :=
                mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le
            _ = Real.exp 2 * (2 : ℝ) ^ (P + Q + 1) * Real.Gamma w.re := by ring
        calc (‖Complex.Gamma w‖)⁻¹
            ≤ (Real.exp 4 * Real.exp (π * |w.im| / 2)) * (Real.Gamma w.re)⁻¹ := by
              simpa [div_eq_mul_inv] using h2
          _ ≤ (Real.exp 4 * Real.exp (π * |w.im| / 2)) *
                (Real.exp 2 * ((2 : ℝ) ^ (P + Q + 1) / ((P.factorial : ℝ) * (Q.factorial : ℝ)))) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = (Real.exp 6 * Real.exp (π * |w.im| / 2)) *
                ((2 : ℝ) ^ (P + Q + 1) / ((P.factorial : ℝ) * (Q.factorial : ℝ))) := by
              have hexp6 : Real.exp 4 * Real.exp 2 = Real.exp 6 := by
                rw [← Real.exp_add]; norm_num
              calc Real.exp 4 * Real.exp (π * |w.im| / 2) *
                      (Real.exp 2 *
                        ((2 : ℝ) ^ (P + Q + 1) / ((P.factorial : ℝ) * (Q.factorial : ℝ))))
                  = (Real.exp 4 * Real.exp 2) * Real.exp (π * |w.im| / 2) *
                      ((2 : ℝ) ^ (P + Q + 1) / ((P.factorial : ℝ) * (Q.factorial : ℝ))) := by ring
                _ = _ := by rw [hexp6]
      have hexp_im : Real.exp (π * |w.im| / 2) ≤
          Real.exp (π * |β.im| / 2) * (Real.exp (π * |σ.im| / 2)) ^ k := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      have hP_le : P ≤ m * Nat.ceil ρ := by
        refine Nat.floor_le_of_le ?_
        rw [Nat.cast_mul]
        nlinarith [Nat.le_ceil ρ, Nat.cast_nonneg (α := ℝ) m]
      have hQ_le : Q ≤ Nat.ceil |β.re| + k * Nat.ceil σ.re := by
        refine Nat.floor_le_of_le ?_
        rw [Nat.cast_add, Nat.cast_mul]
        nlinarith [le_abs_self β.re, Nat.le_ceil |β.re|, Nat.le_ceil σ.re,
          Nat.cast_nonneg (α := ℝ) k]
      have h2PQ : (2 : ℝ) ^ (P + Q + 1) ≤
          2 * (2 : ℝ) ^ Nat.ceil |β.re| * ((2 : ℝ) ^ Nat.ceil σ.re) ^ k *
            ((2 : ℝ) ^ Nat.ceil ρ) ^ m := by
        have h1 : P + Q + 1 ≤ 1 + Nat.ceil |β.re| + k * Nat.ceil σ.re + m * Nat.ceil ρ := by omega
        calc (2 : ℝ) ^ (P + Q + 1)
            ≤ (2 : ℝ) ^ (1 + Nat.ceil |β.re| + k * Nat.ceil σ.re + m * Nat.ceil ρ) :=
              pow_le_pow_right₀ (by norm_num) h1
          _ = 2 * (2 : ℝ) ^ Nat.ceil |β.re| * ((2 : ℝ) ^ Nat.ceil σ.re) ^ k *
                ((2 : ℝ) ^ Nat.ceil ρ) ^ m := by
              rw [pow_add, pow_add, pow_add, pow_one,
                mul_comm k (Nat.ceil σ.re), pow_mul,
                mul_comm m (Nat.ceil ρ), pow_mul]
      have hP_pos : (0 : ℝ) < (P.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      calc ‖Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k m /
              Complex.Gamma w‖ * R ^ m
          = ‖Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k m‖ *
              (‖Complex.Gamma w‖)⁻¹ * R ^ m := by rw [norm_div, div_eq_mul_inv]
        _ ≤ (A ^ k * (2 : ℝ) ^ m) *
              ((Real.exp 6 * (Real.exp (π * |β.im| / 2) * (Real.exp (π * |σ.im| / 2)) ^ k)) *
                ((2 * (2 : ℝ) ^ Nat.ceil |β.re| * ((2 : ℝ) ^ Nat.ceil σ.re) ^ k *
                  ((2 : ℝ) ^ Nat.ceil ρ) ^ m) /
                  ((P.factorial : ℝ) * (Q.factorial : ℝ)))) * R ^ m := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul hmc_le ?_ (by positivity) (by positivity)) (by positivity)
              refine hinvG.trans (mul_le_mul (mul_le_mul_of_nonneg_left hexp_im (by positivity))
                (div_le_div_of_nonneg_right h2PQ (by positivity)) (by positivity) (by positivity))
        _ = (2 * Real.exp 6 * Real.exp (π * |β.im| / 2) * (2 : ℝ) ^ Nat.ceil |β.re|) *
              ((A * Real.exp (π * |σ.im| / 2) * (2 : ℝ) ^ Nat.ceil σ.re) ^ k / (Q.factorial : ℝ)) *
              (R_m ^ m / (P.factorial : ℝ)) := by
              rw [show R_m ^ m = (2 : ℝ) ^ m * ((2 : ℝ) ^ Nat.ceil ρ) ^ m * R ^ m by
                    dsimp only [R_m]; rw [mul_pow, mul_pow],
                show A ^ k = (Real.Gamma c.re / ‖Complex.Gamma c‖) ^ k *
                    ((2 : ℝ) ^ Nat.ceil c.re) ^ k by
                    dsimp only [A]; rw [mul_pow]]
              field_simp [hQ_pos.ne', hP_pos.ne']
              dsimp only [A]
              rw [mul_pow, mul_pow]
              ring
        _ ≤ ((2 * Real.exp 6 * Real.exp (π * |β.im| / 2) * (2 : ℝ) ^ Nat.ceil |β.re|) *
              (B ^ k / (Q.factorial : ℝ))) *
              (R_m ^ m / (P.factorial : ℝ)) := by
              gcongr
              exact le_max_right _ _
    have hsum_rhs : Summable fun m : ℕ ↦
        ((2 * Real.exp 6 * Real.exp (π * |β.im| / 2) * (2 : ℝ) ^ Nat.ceil |β.re|) *
          (B ^ k / (Q.factorial : ℝ))) *
          (R_m ^ m / ((Nat.floor (ρ * (m : ℝ))).factorial : ℝ)) :=
      hSm_sum.mul_left _
    have htsum_le := Summable.tsum_le_tsum hterm_m
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_m hsum_rhs) hsum_rhs
    rw [tsum_mul_left] at htsum_le
    calc ‖Complex.cauchyConvPrabhakar (ρ : ℂ) (β + σ * (k : ℂ)) c x k z‖
        ≤ ∑' m : ℕ, ‖Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k m /
            Complex.Gamma ((ρ : ℂ) * (m : ℂ) + (β + σ * (k : ℂ)))‖ * R ^ m := hnorm_le
      _ ≤ (2 * Real.exp 6 * Real.exp (π * |β.im| / 2) * (2 : ℝ) ^ Nat.ceil |β.re|) *
            (B ^ k / (Q.factorial : ℝ)) * S_m := htsum_le
      _ = tailConst * (B ^ k / (Q.factorial : ℝ)) := by dsimp only [tailConst]; ring
      _ ≤ C₀ * (B ^ k / (Q.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-! ### Uniform Summability and Continuity of `powCauchyPrabhakar` -/

lemma exists_summable_bound_powCauchyPrabhakar_Icc
    (γ : ℂ) {σ c : ℂ} (hσ : 0 < σ.re) (hc : 0 < c.re) («ω» : ℂ)
    {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) {t₀ T : ℝ} (ht₀ : 0 < t₀) (hT : t₀ ≤ T) :
    ∃ M : ℕ → ℝ, Summable M ∧
      ∀ (k : ℕ) {μ : ℝ}, μ ∈ Icc t₀ T →
        ‖«ω» ^ k * (μ : ℂ) ^ (γ + σ * (k : ℂ)) *
          Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
            (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ))‖ ≤ M k := by
  have hT_pos : 0 < T := lt_of_lt_of_le ht₀ hT
  let R : ℝ := |ζ| * T ^ ρ
  obtain ⟨C₀, B, hC₀, hB, hbound⟩ := norm_cauchyConvPrabhakar_shifted_le
    (β := γ + 1) hσ hc hx (ρ := ρ) (R := R) hρ (by positivity)
  let base_γ : ℝ := max t₀⁻¹ T
  have hbase_γ : 1 ≤ base_γ := by
    rcases le_total 1 T with h1 | h1
    · exact h1.trans (le_max_right _ _)
    · exact (one_le_inv₀ ht₀).mpr (hT.trans h1) |>.trans (le_max_left _ _)
  let base_σ : ℝ := max 1 T
  have hbase_σ : 1 ≤ base_σ := le_max_left _ _
  let M : ℕ → ℝ := fun k ↦
    (C₀ * base_γ ^ |γ.re|) *
      ((‖«ω»‖ * base_σ ^ σ.re * B) ^ k /
        ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ))
  refine ⟨M, ?_, fun k μ hμ ↦ ?_⟩
  · have hs := (summable_pow_div_floor_factorial (α := (γ + 1).re) hσ
      (‖«ω»‖ * base_σ ^ σ.re * B)).mul_left (C₀ * base_γ ^ |γ.re|)
    refine hs.congr fun k ↦ ?_
    dsimp only [M]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (zero_le_one.trans hbase_σ) _)) hB)]
  · have hμ_pos : 0 < μ := lt_of_lt_of_le ht₀ hμ.1
    have hz_norm : ‖((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ)‖ ≤ R := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos hμ_pos, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hμ_pos.le hμ.2 hρ.le) (abs_nonneg _)
    have hpow_γ : μ ^ γ.re ≤ base_γ ^ |γ.re| := by
      rcases le_total 0 γ.re with hγ0 | hγ0
      · calc μ ^ γ.re ≤ T ^ γ.re := Real.rpow_le_rpow hμ_pos.le hμ.2 hγ0
          _ ≤ base_γ ^ γ.re := Real.rpow_le_rpow hT_pos.le (le_max_right _ _) hγ0
          _ = base_γ ^ |γ.re| := by rw [abs_of_nonneg hγ0]
      · have h1 : μ ^ γ.re ≤ t₀ ^ γ.re := by
          rw [← neg_neg γ.re, Real.rpow_neg ht₀.le, Real.rpow_neg hμ_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos ht₀ _)
            (Real.rpow_le_rpow ht₀.le hμ.1 (neg_nonneg.mpr hγ0))
        have h2 : t₀ ^ γ.re = (t₀⁻¹) ^ (-γ.re) := by
          rw [Real.inv_rpow ht₀.le, Real.rpow_neg ht₀.le, inv_inv]
        rw [h2, ← abs_of_nonpos hγ0] at h1
        exact h1.trans (Real.rpow_le_rpow (inv_nonneg.mpr ht₀.le) (le_max_left _ _) (abs_nonneg _))
    have hpow_σ : μ ^ (σ.re * (k : ℝ)) ≤ (base_σ ^ σ.re) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hbase_σ)]
      exact Real.rpow_le_rpow hμ_pos.le (hμ.2.trans (le_max_right _ _)) (by positivity)
    have hcpow_norm : ‖(μ : ℂ) ^ (γ + σ * (k : ℂ))‖ ≤ base_γ ^ |γ.re| * (base_σ ^ σ.re) ^ k := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hμ_pos]
      have hre : (γ + σ * (k : ℂ)).re = γ.re + σ.re * (k : ℝ) := by
        simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero,
          sub_zero]
      rw [hre, Real.rpow_add hμ_pos]
      exact mul_le_mul hpow_γ hpow_σ (Real.rpow_nonneg hμ_pos.le _) (by positivity)
    calc ‖«ω» ^ k * (μ : ℂ) ^ (γ + σ * (k : ℂ)) *
            Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
              (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ))‖
        = ‖«ω»‖ ^ k * ‖(μ : ℂ) ^ (γ + σ * (k : ℂ))‖ *
            ‖Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
              (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ))‖ := by
            rw [norm_mul, norm_mul, norm_pow]
      _ ≤ ‖«ω»‖ ^ k * (base_γ ^ |γ.re| * (base_σ ^ σ.re) ^ k) *
            (C₀ * (B ^ k / ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcpow_norm (by positivity))
            (hbound k _ hz_norm) (norm_nonneg _) (by positivity)
      _ = M k := by dsimp only [M]; rw [mul_pow, mul_pow]; ring

lemma summable_powCauchyPrabhakar_term {γ σ c : ℂ} (hσ : 0 < σ.re) (hc : 0 < c.re)
    («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    Summable fun k : ℕ ↦
      «ω» ^ k * (μ : ℂ) ^ (γ + σ * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
          (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ)) := by
  obtain ⟨M, hM_sum, hM⟩ := exists_summable_bound_powCauchyPrabhakar_Icc γ hσ hc «ω» hρ hx ζ
    hμ le_rfl
  exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ hM k ⟨le_rfl, le_rfl⟩) hM_sum).of_norm

lemma contDiffOn_ofReal_cpow_Ioi_local (c : ℂ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (t : ℂ) ^ c) (Ioi (0 : ℝ)) := by
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.log t) (Ioi (0 : ℝ)) :=
    Real.contDiffOn_log.mono fun t (ht : 0 < t) ↦ ht.ne'
  have hexp_c : ContDiff ℝ (⊤ : ℕ∞) Complex.exp :=
    (Complex.contDiff_exp (𝕜 := ℂ) (n := (⊤ : ℕ∞))).restrict_scalars ℝ
  have hexp :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Complex.exp ((Real.log t : ℂ) * c)) (Ioi (0 : ℝ)) :=
    hexp_c.comp_contDiffOn ((Complex.ofRealCLM.contDiff.comp_contDiffOn hlog).mul contDiffOn_const)
  refine hexp.congr fun t (ht : 0 < t) ↦ ?_
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.ofReal_log ht.le]

/-- Continuity of `powCauchyPrabhakar` on $(0, \infty)$ for any $\gamma \in \mathbb{C}$,
$\mathrm{Re}(\sigma) > 0$, $\mathrm{Re}(c) > 0$, $\rho > 0$, and $x \ge 0$. -/
theorem continuousOn_powCauchyPrabhakar_Ioi (γ : ℂ) {σ c : ℂ} (hσ : 0 < σ.re) (hc : 0 < c.re)
    («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) :
    ContinuousOn (powCauchyPrabhakar γ σ c «ω» ρ x ζ) (Ioi 0) := by
  intro μ (hμ : 0 < μ)
  have hsub : Icc (μ / 2) (μ + 1) ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le (half_pos hμ) ht.1
  obtain ⟨M, hM_sum, hM⟩ := exists_summable_bound_powCauchyPrabhakar_Icc γ hσ hc «ω» hρ hx ζ
    (half_pos hμ) ((half_lt_self hμ).le.trans (lt_add_one μ).le)
  have hcont_cc : ContinuousOn (powCauchyPrabhakar γ σ c «ω» ρ x ζ) (Icc (μ / 2) (μ + 1)) := by
    rw [show powCauchyPrabhakar γ σ c «ω» ρ x ζ = fun t : ℝ ↦ ∑' k : ℕ,
        «ω» ^ k * (t : ℂ) ^ (γ + σ * (k : ℂ)) *
          Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
            (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))
      from funext (powCauchyPrabhakar_def γ σ c «ω» ρ x ζ)]
    refine continuousOn_tsum (fun k ↦ ?_) hM_sum (fun k t ht ↦ hM k ht)
    have hent : ContDiff ℝ (⊤ : ℕ∞)
        (Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k) :=
      (contDiff_iff_contDiffAt.mpr fun z ↦
        (Complex.analyticOnNhd_cauchyConvPrabhakar (by simp [hρ]) _ hc hx k z
          (mem_univ z)).contDiffAt).restrict_scalars ℝ
    exact ((continuousOn_const.mul (contDiffOn_ofReal_cpow_Ioi_local _).continuousOn).mul
      (hent.continuous.comp_continuousOn (continuousOn_const.mul
        (contDiffOn_ofReal_cpow_Ioi_local _).continuousOn))).mono hsub
  exact (hcont_cc μ ⟨(half_lt_self hμ).le, (lt_add_one μ).le⟩).mono_left
    (nhdsWithin_le_of_mem
      (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (half_lt_self hμ) (lt_add_one μ))))

/-- Continuity of `powCauchyPrabhakar` up to the endpoint $0$, i.e. on $[0, T]$, whenever
$\gamma = 0 \vee \mathrm{Re}(\gamma) > 0$, $\mathrm{Re}(\sigma) > 0$, $\mathrm{Re}(c) > 0$,
$\rho > 0$, and $x \ge 0$. -/
theorem continuousOn_powCauchyPrabhakar_Icc {γ σ c : ℂ} (hγ : γ = 0 ∨ 0 < γ.re) (hσ : 0 < σ.re)
    (hc : 0 < c.re) («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) (T : ℝ) :
    ContinuousOn (powCauchyPrabhakar γ σ c «ω» ρ x ζ) (Icc 0 T) := by
  by_cases hT0 : T < 0
  · rw [Icc_eq_empty (not_le.mpr hT0)]; exact continuousOn_empty _
  have hT_nonneg : 0 ≤ T := le_of_not_gt hT0
  have hγ_re : 0 ≤ γ.re := hγ.elim (fun h ↦ by simp [h]) le_of_lt
  let R : ℝ := |ζ| * T ^ ρ
  obtain ⟨C₀, B, hC₀, hB, hbound⟩ := norm_cauchyConvPrabhakar_shifted_le
    (β := γ + 1) hσ hc hx (ρ := ρ) (R := R) hρ (by positivity)
  let base : ℝ := max 1 T
  have hbase1 : 1 ≤ base := le_max_left _ _
  let M : ℕ → ℝ := fun k ↦
    (C₀ * base ^ γ.re) *
      ((‖«ω»‖ * base ^ σ.re * B) ^ k /
        ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ))
  have hM_sum : Summable M := by
    have hs := (summable_pow_div_floor_factorial (α := (γ + 1).re) hσ
      (‖«ω»‖ * base ^ σ.re * B)).mul_left (C₀ * base ^ γ.re)
    refine hs.congr fun k ↦ ?_
    dsimp only [M]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (zero_le_one.trans hbase1) _)) hB)]
  rw [show powCauchyPrabhakar γ σ c «ω» ρ x ζ = fun t : ℝ ↦ ∑' k : ℕ,
      «ω» ^ k * (t : ℂ) ^ (γ + σ * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
          (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))
    from funext (powCauchyPrabhakar_def γ σ c «ω» ρ x ζ)]
  refine continuousOn_tsum (fun k ↦ ?_) hM_sum (fun k μ hμ ↦ ?_)
  · have hent : ContDiff ℝ (⊤ : ℕ∞)
        (Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k) :=
      (contDiff_iff_contDiffAt.mpr fun z ↦
        (Complex.analyticOnNhd_cauchyConvPrabhakar (by simp [hρ]) _ hc hx k z
          (mem_univ z)).contDiffAt).restrict_scalars ℝ
    have hcpow_cont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (γ + σ * (k : ℂ))) (Icc 0 T) := by
      cases k with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        rcases hγ with rfl | hpos
        · simp only [Complex.cpow_zero]; exact continuousOn_const
        · exact (Complex.continuous_ofReal_cpow_const hpos).continuousOn
      | succ k =>
        have hpos : 0 < (γ + σ * ((k + 1 : ℕ) : ℂ)).re := by
          simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
            mul_zero, sub_zero]
          have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          nlinarith
        exact (Complex.continuous_ofReal_cpow_const hpos).continuousOn
    exact (continuousOn_const.mul hcpow_cont).mul
      (hent.continuous.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal_cpow_const (by simpa using hρ)).continuousOn))
  · have hz_norm : ‖((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ)‖ ≤ R := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        Complex.norm_cpow_eq_rpow_re_of_nonneg hμ.1 (by simp [hρ.ne']), Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hμ.1 hμ.2 hρ.le) (abs_nonneg _)
    have hre_k : 0 ≤ (γ + σ * (k : ℂ)).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero,
        sub_zero]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hcpow_norm : ‖(μ : ℂ) ^ (γ + σ * (k : ℂ))‖ ≤ base ^ γ.re * (base ^ σ.re) ^ k := by
      rcases hμ.1.eq_or_lt with rfl | hμ_pos
      · rcases hre_k.eq_or_lt with h0 | hpos
        · have hk0 : k = 0 := by
            by_contra hne
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
            simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
              mul_zero, sub_zero] at h0
            nlinarith
          subst hk0
          have hγ0 : γ = 0 := hγ.elim id fun hp ↦ by simp at h0; linarith
          subst hγ0; simp
        · rw [Complex.ofReal_zero, Complex.zero_cpow (fun h ↦ by simp [h] at hpos), norm_zero]
          positivity
      · rw [Complex.norm_cpow_eq_rpow_re_of_pos hμ_pos]
        have hre : (γ + σ * (k : ℂ)).re = γ.re + σ.re * (k : ℝ) := by
          simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
            mul_zero, sub_zero]
        rw [hre, Real.rpow_add hμ_pos, ← Real.rpow_natCast,
          ← Real.rpow_mul (zero_le_one.trans hbase1)]
        exact mul_le_mul
          (Real.rpow_le_rpow hμ_pos.le (hμ.2.trans (le_max_right _ _)) hγ_re)
          (Real.rpow_le_rpow hμ_pos.le (hμ.2.trans (le_max_right _ _)) (by positivity))
          (Real.rpow_nonneg hμ_pos.le _) (by positivity)
    calc ‖«ω» ^ k * (μ : ℂ) ^ (γ + σ * (k : ℂ)) *
            Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
              (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ))‖
        = ‖«ω»‖ ^ k * ‖(μ : ℂ) ^ (γ + σ * (k : ℂ))‖ *
            ‖Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
              (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ))‖ := by
            rw [norm_mul, norm_mul, norm_pow]
      _ ≤ ‖«ω»‖ ^ k * (base ^ γ.re * (base ^ σ.re) ^ k) *
            (C₀ * (B ^ k / ((Nat.floor ((γ + 1).re + σ.re * (k : ℝ))).factorial : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcpow_norm (by positivity))
            (hbound k _ hz_norm) (norm_nonneg _) (by positivity)
      _ = M k := by dsimp only [M]; rw [mul_pow, mul_pow]; ring

/-! ### Term-by-Term Integer Differentiation and $C^\infty$ Regularity on $(0, \infty)$ -/

private lemma hasDerivAt_ofReal_cpow_const {w : ℂ} {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ w) (w * (y : ℂ) ^ (w - 1)) y := by
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.exp ((Real.log t : ℂ) * w))
      (Complex.exp ((Real.log y : ℂ) * w) * (((y : ℂ))⁻¹ * w)) y := by
    have hlog : HasDerivAt (fun t : ℝ ↦ (Real.log t : ℂ)) ((y : ℂ))⁻¹ y := by
      simpa using (Real.hasDerivAt_log hy.ne').ofReal_comp
    exact (Complex.hasDerivAt_exp _).comp y (hlog.mul_const w)
  have hev : (fun t : ℝ ↦ Complex.exp ((Real.log t : ℂ) * w)) =ᶠ[𝓝 y]
      fun t : ℝ ↦ (t : ℂ) ^ w := by
    filter_upwards [Ioi_mem_nhds hy] with t (ht : 0 < t)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.ofReal_log ht.le]
  refine (h1.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [Complex.ofReal_log hy.le, ← Complex.cpow_def_of_ne_zero hy_ne,
    sub_eq_add_neg, Complex.cpow_add _ _ hy_ne, Complex.cpow_neg_one]
  ring

private lemma hasDerivAt_powCauchyPrabhakar_term (γ σ : ℂ) {c : ℂ} (hc : 0 < c.re) («ω» : ℂ)
    {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) (k : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt
      (fun t : ℝ ↦ «ω» ^ k * (t : ℂ) ^ (γ + σ * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
          (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ)))
      («ω» ^ k * (μ : ℂ) ^ (γ - 1 + σ * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + σ * (k : ℂ)) c x k
          (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ))) μ := by
  let coeff : ℕ → ℂ := fun m ↦
    Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k m *
      ((ζ : ℂ) * Complex.I) ^ m
  let f_m : ℕ → ℝ → ℂ := fun m t ↦
    (coeff m / Complex.Gamma ((ρ : ℂ) * m + (γ + 1 + σ * (k : ℂ)))) *
      (t : ℂ) ^ (γ + σ * (k : ℂ) + (ρ : ℂ) * m)
  let g_m : ℕ → ℝ → ℂ := fun m t ↦
    (coeff m / Complex.Gamma ((ρ : ℂ) * m + (γ + σ * (k : ℂ)))) *
      (t : ℂ) ^ (γ - 1 + σ * (k : ℂ) + (ρ : ℂ) * m)
  have hterm_eq : ∀ t : ℝ, 0 < t →
      (t : ℂ) ^ (γ + σ * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
          (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ)) =
      ∑' m : ℕ, f_m m t := fun t ht ↦ by
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hs := (Complex.summable_norm_cauchyConvPrabhakar_term (ρ := (ρ : ℂ))
      (by simp [hρ]) (γ + 1 + σ * (k : ℂ)) hc hx k
      (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))).of_norm
    rw [Complex.cauchyConvPrabhakar_def, ← hs.tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    dsimp only [f_m, coeff]
    have hpow1 : ((t : ℂ) ^ (ρ : ℂ)) ^ m = (t : ℂ) ^ ((ρ : ℂ) * m) := by
      rw [Complex.cpow_def_of_ne_zero ht_ne, ← Complex.exp_nat_mul,
        Complex.cpow_def_of_ne_zero ht_ne]
      congr 1; ring
    have hpow2 : (t : ℂ) ^ (γ + σ * (k : ℂ)) * (t : ℂ) ^ ((ρ : ℂ) * m) =
        (t : ℂ) ^ (γ + σ * (k : ℂ) + (ρ : ℂ) * m) :=
      (Complex.cpow_add _ _ ht_ne).symm
    rw [mul_pow, hpow1]
    calc (t : ℂ) ^ (γ + σ * (k : ℂ)) *
            (Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k m /
              Complex.Gamma ((ρ : ℂ) * m + (γ + 1 + σ * (k : ℂ))) *
              (((ζ : ℂ) * Complex.I) ^ m * (t : ℂ) ^ ((ρ : ℂ) * m)))
        = (Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k m *
            ((ζ : ℂ) * Complex.I) ^ m /
            Complex.Gamma ((ρ : ℂ) * m + (γ + 1 + σ * (k : ℂ)))) *
            ((t : ℂ) ^ (γ + σ * (k : ℂ)) * (t : ℂ) ^ ((ρ : ℂ) * m)) := by ring
      _ = _ := by rw [hpow2]
  have hval_eq :
      (μ : ℂ) ^ (γ - 1 + σ * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + σ * (k : ℂ)) c x k
          (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ)) =
      ∑' m : ℕ, g_m m μ := by
    have hμ_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
    have hs := (Complex.summable_norm_cauchyConvPrabhakar_term (ρ := (ρ : ℂ))
      (by simp [hρ]) (γ + σ * (k : ℂ)) hc hx k
      (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ))).of_norm
    rw [Complex.cauchyConvPrabhakar_def, ← hs.tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    dsimp only [g_m, coeff]
    have hpow1 : ((μ : ℂ) ^ (ρ : ℂ)) ^ m = (μ : ℂ) ^ ((ρ : ℂ) * m) := by
      rw [Complex.cpow_def_of_ne_zero hμ_ne, ← Complex.exp_nat_mul,
        Complex.cpow_def_of_ne_zero hμ_ne]
      congr 1; ring
    have hpow2 : (μ : ℂ) ^ (γ - 1 + σ * (k : ℂ)) * (μ : ℂ) ^ ((ρ : ℂ) * m) =
        (μ : ℂ) ^ (γ - 1 + σ * (k : ℂ) + (ρ : ℂ) * m) :=
      (Complex.cpow_add _ _ hμ_ne).symm
    rw [mul_pow, hpow1]
    calc (μ : ℂ) ^ (γ - 1 + σ * (k : ℂ)) *
            (Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k m /
              Complex.Gamma ((ρ : ℂ) * m + (γ + σ * (k : ℂ))) *
              (((ζ : ℂ) * Complex.I) ^ m * (μ : ℂ) ^ ((ρ : ℂ) * m)))
        = (Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k m *
            ((ζ : ℂ) * Complex.I) ^ m /
            Complex.Gamma ((ρ : ℂ) * m + (γ + σ * (k : ℂ)))) *
            ((μ : ℂ) ^ (γ - 1 + σ * (k : ℂ)) * (μ : ℂ) ^ ((ρ : ℂ) * m)) := by ring
      _ = _ := by rw [hpow2]
  let w₀ : ℂ := γ - 1 + σ * (k : ℂ)
  let base_w : ℝ := max (μ / 2)⁻¹ (μ + 1)
  have hbase_w : 1 ≤ base_w := by
    rcases le_total 1 (μ + 1) with h1 | h1
    · exact h1.trans (le_max_right _ _)
    · exact (one_le_inv₀ (half_pos hμ)).mpr (by linarith) |>.trans (le_max_left _ _)
  let base_ρ : ℝ := max 1 (μ + 1)
  have hbase_ρ : 1 ≤ base_ρ := le_max_left _ _
  let u : ℕ → ℝ := fun m ↦
    base_w ^ |w₀.re| *
      ‖Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k m /
        Complex.Gamma ((ρ : ℂ) * m + (γ + σ * (k : ℂ))) *
        (((ζ : ℂ) * Complex.I) * ((base_ρ : ℝ) : ℂ) ^ (ρ : ℂ)) ^ m‖
  have hu_sum : Summable u :=
    (Complex.summable_norm_cauchyConvPrabhakar_term (ρ := (ρ : ℂ))
      (by simp [hρ]) (γ + σ * (k : ℂ)) hc hx k
      (((ζ : ℂ) * Complex.I) * ((base_ρ : ℝ) : ℂ) ^ (ρ : ℂ))).mul_left _
  have hsum_f : Summable fun m : ℕ ↦ f_m m μ := by
    have hμ_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
    have hs := ((Complex.summable_norm_cauchyConvPrabhakar_term (ρ := (ρ : ℂ))
      (by simp [hρ]) (γ + 1 + σ * (k : ℂ)) hc hx k
      (((ζ : ℂ) * Complex.I) * (μ : ℂ) ^ (ρ : ℂ))).of_norm).mul_left
      ((μ : ℂ) ^ (γ + σ * (k : ℂ)))
    refine hs.congr fun m ↦ ?_
    dsimp only [f_m, coeff]
    have hpow1 : ((μ : ℂ) ^ (ρ : ℂ)) ^ m = (μ : ℂ) ^ ((ρ : ℂ) * m) := by
      rw [Complex.cpow_def_of_ne_zero hμ_ne, ← Complex.exp_nat_mul,
        Complex.cpow_def_of_ne_zero hμ_ne]; congr 1; ring
    have hpow2 : (μ : ℂ) ^ (γ + σ * (k : ℂ)) * (μ : ℂ) ^ ((ρ : ℂ) * m) =
        (μ : ℂ) ^ (γ + σ * (k : ℂ) + (ρ : ℂ) * m) := (Complex.cpow_add _ _ hμ_ne).symm
    rw [mul_pow, hpow1, ← hpow2]; ring
  have htsum_deriv : HasDerivAt (fun t : ℝ ↦ ∑' m : ℕ, f_m m t) (∑' m : ℕ, g_m m μ) μ := by
    refine hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
      (fun m y (hy : y ∈ Ioo (μ / 2) (μ + 1)) ↦ ?_) (fun m y (hy : y ∈ Ioo (μ / 2) (μ + 1)) ↦ ?_)
      ⟨by linarith, by linarith⟩ hsum_f ⟨by linarith, by linarith⟩
    · have hy_pos : 0 < y := lt_trans (half_pos hμ) hy.1
      have hd :=
        (hasDerivAt_ofReal_cpow_const (w := γ + σ * (k : ℂ) + (ρ : ℂ) * m) hy_pos).const_mul
          (coeff m / Complex.Gamma ((ρ : ℂ) * m + (γ + 1 + σ * (k : ℂ))))
      refine hd.congr_deriv ?_
      dsimp only [g_m]
      have hexp : γ + σ * (k : ℂ) + (ρ : ℂ) * m - 1 = γ - 1 + σ * (k : ℂ) + (ρ : ℂ) * m := by ring
      rw [hexp]
      let w : ℂ := (ρ : ℂ) * m + (γ + σ * (k : ℂ))
      have hw1 : (ρ : ℂ) * m + (γ + 1 + σ * (k : ℂ)) = w + 1 := by dsimp only [w]; ring
      have hw2 : γ + σ * (k : ℂ) + (ρ : ℂ) * m = w := by dsimp only [w]; ring
      rw [hw1, hw2]
      by_cases hw0 : w = 0
      · dsimp only [coeff, w] at hw0 ⊢; simp [hw0]
      · rw [Complex.Gamma_add_one w hw0]; dsimp only [w] at hw0 ⊢; field_simp [hw0]
    · have hy_pos : 0 < y := lt_trans (half_pos hμ) hy.1
      have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
      have hbr_pos : 0 < base_ρ := zero_lt_one.trans_le hbase_ρ
      dsimp only [g_m, u, coeff]
      have hpow_y : (y : ℂ) ^ (γ - 1 + σ * (k : ℂ) + (ρ : ℂ) * m) =
          (y : ℂ) ^ w₀ * ((y : ℂ) ^ (ρ : ℂ)) ^ m := by
        have h1 : ((y : ℂ) ^ (ρ : ℂ)) ^ m = (y : ℂ) ^ ((ρ : ℂ) * m) := by
          rw [Complex.cpow_def_of_ne_zero hy_ne, ← Complex.exp_nat_mul,
            Complex.cpow_def_of_ne_zero hy_ne]; congr 1; ring
        rw [h1, ← Complex.cpow_add _ _ hy_ne]
      have hpow_w₀ : ‖(y : ℂ) ^ w₀‖ ≤ base_w ^ |w₀.re| := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
        rcases le_total 0 w₀.re with hw0 | hw0
        · calc y ^ w₀.re ≤ (μ + 1) ^ w₀.re := Real.rpow_le_rpow hy_pos.le hy.2.le hw0
            _ ≤ base_w ^ w₀.re := Real.rpow_le_rpow (by linarith) (le_max_right _ _) hw0
            _ = base_w ^ |w₀.re| := by rw [abs_of_nonneg hw0]
        · have h1 : y ^ w₀.re ≤ (μ / 2) ^ w₀.re := by
            rw [← neg_neg w₀.re, Real.rpow_neg (half_pos hμ).le, Real.rpow_neg hy_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hμ) _)
              (Real.rpow_le_rpow (half_pos hμ).le hy.1.le (neg_nonneg.mpr hw0))
          have h2 : (μ / 2) ^ w₀.re = ((μ / 2)⁻¹) ^ (-w₀.re) := by
            rw [Real.inv_rpow (half_pos hμ).le, Real.rpow_neg (half_pos hμ).le, inv_inv]
          rw [h2, ← abs_of_nonpos hw0] at h1
          exact h1.trans (Real.rpow_le_rpow (inv_nonneg.mpr (half_pos hμ).le)
            (le_max_left _ _) (abs_nonneg _))
      have hpow_m : ‖((y : ℂ) ^ (ρ : ℂ)) ^ m‖ ≤ ‖(((base_ρ : ℝ) : ℂ) ^ (ρ : ℂ)) ^ m‖ := by
        rw [norm_pow, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hbr_pos, Complex.ofReal_re]
        exact pow_le_pow_left₀ (Real.rpow_nonneg hy_pos.le _)
          (Real.rpow_le_rpow hy_pos.le (hy.2.le.trans (le_max_right _ _)) hρ.le) m
      rw [hpow_y]
      have h_lhs : ‖Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k m *
              ((ζ : ℂ) * Complex.I) ^ m /
              Complex.Gamma ((ρ : ℂ) * m + (γ + σ * (k : ℂ))) *
              ((y : ℂ) ^ w₀ * ((y : ℂ) ^ (ρ : ℂ)) ^ m)‖ =
          (‖Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k m‖ *
            ‖((ζ : ℂ) * Complex.I) ^ m‖ /
            ‖Complex.Gamma ((ρ : ℂ) * m + (γ + σ * (k : ℂ)))‖) *
            (‖(y : ℂ) ^ w₀‖ * ‖((y : ℂ) ^ (ρ : ℂ)) ^ m‖) := by
        rw [norm_mul, norm_div, norm_mul, norm_mul]
      have h_rhs : base_w ^ |w₀.re| *
            ‖Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k m /
              Complex.Gamma ((ρ : ℂ) * m + (γ + σ * (k : ℂ))) *
              (((ζ : ℂ) * Complex.I) * ((base_ρ : ℝ) : ℂ) ^ (ρ : ℂ)) ^ m‖ =
          (‖Complex.cauchyConvPow (Complex.incompletePochhammerTerm c x) k m‖ *
            ‖((ζ : ℂ) * Complex.I) ^ m‖ /
            ‖Complex.Gamma ((ρ : ℂ) * m + (γ + σ * (k : ℂ)))‖) *
            (base_w ^ |w₀.re| * ‖(((base_ρ : ℝ) : ℂ) ^ (ρ : ℂ)) ^ m‖) := by
        rw [mul_pow, norm_mul, norm_div, norm_mul]
        ring
      rw [h_lhs, h_rhs]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hpow_w₀ hpow_m (norm_nonneg _) (by positivity))
        (by positivity)
  have hev_term : (fun t : ℝ ↦ (t : ℂ) ^ (γ + σ * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
          (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))) =ᶠ[𝓝 μ]
      fun t : ℝ ↦ ∑' m : ℕ, f_m m t := by
    filter_upwards [Ioi_mem_nhds hμ] with t ht; exact hterm_eq t ht
  have hd_full : HasDerivAt
      (fun t : ℝ ↦ «ω» ^ k * (t : ℂ) ^ (γ + σ * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
          (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ)))
      («ω» ^ k * ∑' m : ℕ, g_m m μ) μ := by
    simpa only [mul_assoc] using (htsum_deriv.congr_of_eventuallyEq hev_term).const_mul («ω» ^ k)
  refine hd_full.congr_deriv ?_
  rw [← hval_eq]; ring

/-- First-order differentiability and term-by-term derivative of `powCauchyPrabhakar` on
$(0, \infty)$: $\frac{\mathrm{d}}{\mathrm{d}\mu} \mathrm{powCauchyPrabhakar}\;\gamma =
\mathrm{powCauchyPrabhakar}\;(\gamma - 1)$. -/
theorem hasDerivAt_powCauchyPrabhakar (γ : ℂ) {σ c : ℂ} (hσ : 0 < σ.re) (hc : 0 < c.re)
    («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt (powCauchyPrabhakar γ σ c «ω» ρ x ζ)
      (powCauchyPrabhakar (γ - 1) σ c «ω» ρ x ζ μ) μ := by
  obtain ⟨M, hM_sum, hM⟩ := exists_summable_bound_powCauchyPrabhakar_Icc (γ - 1) hσ hc «ω» hρ hx ζ
    (half_pos hμ) ((half_lt_self hμ).le.trans (lt_add_one μ).le)
  rw [show powCauchyPrabhakar γ σ c «ω» ρ x ζ = fun t : ℝ ↦ ∑' k : ℕ,
      «ω» ^ k * (t : ℂ) ^ (γ + σ * (k : ℂ)) *
        Complex.cauchyConvPrabhakar (ρ : ℂ) (γ + 1 + σ * (k : ℂ)) c x k
          (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ (ρ : ℂ))
    from funext (powCauchyPrabhakar_def γ σ c «ω» ρ x ζ),
    powCauchyPrabhakar_def]
  simp only [sub_add_cancel]
  refine hasDerivAt_tsum_of_isPreconnected hM_sum isOpen_Ioo isPreconnected_Ioo
    (fun k y (hy : y ∈ Ioo (μ / 2) (μ + 1)) ↦
      hasDerivAt_powCauchyPrabhakar_term γ σ hc «ω» hρ hx ζ k (lt_trans (half_pos hμ) hy.1))
    (fun k y (hy : y ∈ Ioo (μ / 2) (μ + 1)) ↦ by
      simpa [sub_add_cancel] using hM k ⟨hy.1.le, hy.2.le⟩)
    ⟨half_lt_self hμ, lt_add_one μ⟩
    (summable_powCauchyPrabhakar_term hσ hc «ω» hρ hx ζ hμ)
    ⟨half_lt_self hμ, lt_add_one μ⟩

/-- $C^\infty$-smoothness and term-by-term $m$-th derivative of `powCauchyPrabhakar` on
$(0, \infty)$: for every $m \in \mathbb{N}$, `powCauchyPrabhakar γ σ c «ω» ρ x ζ` is $C^m$ on
$(0, \infty)$ with `iteratedDeriv m ... μ = powCauchyPrabhakar (γ - m) σ c «ω» ρ x ζ μ`. -/
theorem contDiffOn_and_iteratedDeriv_powCauchyPrabhakar_Ioi
    (m : ℕ) (γ : ℂ) {σ c : ℂ} (hσ : 0 < σ.re) (hc : 0 < c.re) («ω» : ℂ)
    {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) :
    ContDiffOn ℝ m (powCauchyPrabhakar γ σ c «ω» ρ x ζ) (Ioi 0) ∧
      ∀ μ > 0, iteratedDeriv m (powCauchyPrabhakar γ σ c «ω» ρ x ζ) μ =
        powCauchyPrabhakar (γ - (m : ℂ)) σ c «ω» ρ x ζ μ := by
  induction m generalizing γ with
  | zero =>
    exact ⟨contDiffOn_zero.mpr (continuousOn_powCauchyPrabhakar_Ioi γ hσ hc «ω» hρ hx ζ),
      fun μ _ ↦ by simp⟩
  | succ m ih =>
    obtain ⟨hcd_m, hderiv_m⟩ := ih (γ - 1)
    have hderiv_eq : EqOn (deriv (powCauchyPrabhakar γ σ c «ω» ρ x ζ))
        (powCauchyPrabhakar (γ - 1) σ c «ω» ρ x ζ) (Ioi 0) := fun μ hμ ↦
      (hasDerivAt_powCauchyPrabhakar γ hσ hc «ω» hρ hx ζ hμ).deriv
    have hdiff : DifferentiableOn ℝ (powCauchyPrabhakar γ σ c «ω» ρ x ζ) (Ioi 0) := fun μ hμ ↦
      (hasDerivAt_powCauchyPrabhakar γ hσ hc «ω» hρ hx ζ hμ).differentiableAt.differentiableWithinAt
    have hcd_succ : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞)
        (powCauchyPrabhakar γ σ c «ω» ρ x ζ) (Ioi 0) :=
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi |>.mpr
        ⟨hdiff, by simp, hcd_m.congr hderiv_eq⟩
    refine ⟨hcd_succ, fun μ hμ ↦ ?_⟩
    rw [iteratedDeriv_succ']
    have hev : deriv (powCauchyPrabhakar γ σ c «ω» ρ x ζ) =ᶠ[𝓝 μ]
        powCauchyPrabhakar (γ - 1) σ c «ω» ρ x ζ := by
      filter_upwards [Ioi_mem_nhds hμ] with y hy; exact hderiv_eq hy
    rw [hev.iteratedDeriv_eq m, hderiv_m μ hμ]
    congr 1; push_cast; ring

/-- $C^m$-smoothness of `powCauchyPrabhakar` on $(0, \infty)$ for every $m \in \mathbb{N}$. -/
theorem contDiffOn_powCauchyPrabhakar_Ioi (m : ℕ) (γ : ℂ) {σ c : ℂ} (hσ : 0 < σ.re)
    (hc : 0 < c.re) («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) :
    ContDiffOn ℝ m (powCauchyPrabhakar γ σ c «ω» ρ x ζ) (Ioi 0) :=
  (contDiffOn_and_iteratedDeriv_powCauchyPrabhakar_Ioi m γ hσ hc «ω» hρ hx ζ).1

/-- Term-by-term $m$-th derivative of `powCauchyPrabhakar` on $(0, \infty)$. -/
theorem iteratedDeriv_powCauchyPrabhakar (m : ℕ) (γ : ℂ) {σ c : ℂ} (hσ : 0 < σ.re)
    (hc : 0 < c.re) («ω» : ℂ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    iteratedDeriv m (powCauchyPrabhakar γ σ c «ω» ρ x ζ) μ =
      powCauchyPrabhakar (γ - (m : ℂ)) σ c «ω» ρ x ζ μ :=
  (contDiffOn_and_iteratedDeriv_powCauchyPrabhakar_Ioi m γ hσ hc «ω» hρ hx ζ).2 μ hμ

end Papers.arxiv_2411_00014
