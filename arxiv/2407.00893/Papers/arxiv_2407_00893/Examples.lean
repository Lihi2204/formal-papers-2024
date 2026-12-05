module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Dong, Dongling Wang, "Mittag-Leffler
   stability of complete monotonicity-preserving schemes for time-dependent coefficients
   sub-diffusion equations", arXiv:2407.00893, https://arxiv.org/abs/2407.00893. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.RectangleSpectrum
public import Papers.arxiv_2407_00893.ContinuousDecay
public import Papers.arxiv_2407_00893.DiscreteDecay
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Section 5 Examples: Grünwald–Letnikov FODEs and Unit-Square Eigenmode Setup

Formalizes Section 5 (Subsection 5.1 and the $(0, 1)^2$ Dirichlet eigenmode/Poincaré setup of
Subsection 5.2) of Wen Dong and Dongling Wang, *Mittag-Leffler stability of complete
monotonicity-preserving schemes for time-dependent coefficients sub-diffusion equations*,
arXiv:2407.00893, under standard Lean axioms.

## Main declarations

- `observedDecayIndex`, `observedDecayIndex_def`, `observedDecayIndex_rpow`,
  `tendsto_observedDecayIndex_inv_one_add_rpow`,
  `tendsto_multiStep_observedDecayIndex_of_twoSided`: observed numerical decay index
  `\eqref{q_alpha}` and convergence to $(\alpha+\beta)/\gamma$.
- `grunwald_fode_wellposed_and_ml_stability`, `table1_grunwald_fode_decay`,
  `table2_grunwald_fode_decay`: Subsection 5.1 Grünwald–Letnikov FODE well-posedness,
  uniform Mittag-Leffler decay, and exact rational rates for the Table 1–2 parameters.
- `exampleInitialMode`, `unitSquareInitialDatum`, `unitSquare_firstDirichletEigenvalue_eq`,
  `unitSquare_poincare`, `unitSquare_poincare_sharp`, `unitSquare_classical_coercive`,
  `volume_unitSquareDomain`: exact $(0, 1)^2$ initial datum $10 \sin(\pi x_1) \sin(\pi x_2)$ and
  sharp Poincaré/coercivity constant $2\pi^2$.

## Source correspondence & errata (`CM-preserving_final.tex`, Section 5)

Eq. `\eqref{q_alpha}`, Subsection 5.1 (Eq. `\eqref{fode}`, Tables 1–2), and the $(0, 1)^2$
Dirichlet eigenmode setup of Subsection 5.2. Lines 814 and 826 print
$O(t_n^{(\alpha+\beta)/\gamma})$ missing the minus sign in the exponent; line 900 writes
$\mathcal{N}(u) = \Delta u$ instead of $-\Delta u$. Note that floating-point finite-element and
Grünwald–Letnikov simulation tables are numerical evaluations and are not executed as
floating-point runs here.
-/

public section

open Bornology Filter InnerProductSpace Laplacian _root_.MeasureTheory
  NumericalAnalysis Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2407_00893

/-! ### Observed Decay Index (`\eqref{q_alpha}`) -/

section DecayIndex

/-- Observed algebraic decay index
$r_\alpha^*(t_n) = -\ln(V_n / V_{n - m}) / \ln(t_n / t_{n - m})$ on a uniform time mesh
$t_k = k \tau$. -/
@[expose] noncomputable def observedDecayIndex (V : ℕ → ℝ) (τ : ℝ) (m n : ℕ) : ℝ :=
  -Real.log (V n / V (n - m)) / Real.log (((n : ℝ) * τ) / (((n - m : ℕ) : ℝ) * τ))

/-- Definitional expansion of `observedDecayIndex`. -/
lemma observedDecayIndex_def (V : ℕ → ℝ) (τ : ℝ) (m n : ℕ) :
    observedDecayIndex V τ m n =
      -Real.log (V n / V (n - m)) / Real.log (((n : ℝ) * τ) / (((n - m : ℕ) : ℝ) * τ)) :=
  rfl

private lemma log_time_ratio_pos {τ : ℝ} (hτ : 0 < τ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    0 < Real.log (((n : ℝ) * τ) / (((n - m : ℕ) : ℝ) * τ)) := by
  have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgt : 1 < ((n : ℝ) * τ) / (((n - m : ℕ) : ℝ) * τ) := by
    rw [one_lt_div (mul_pos hnm_pos hτ)]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : n - m < n)) hτ
  exact Real.log_pos hgt

/-- Exact value of `observedDecayIndex` for a pure power sequence $V_k = c (k \tau)^{-p}$. -/
theorem observedDecayIndex_rpow {c τ p : ℝ} (hc : 0 < c) (hτ : 0 < τ) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m < n) :
    observedDecayIndex (fun k ↦ c * ((k : ℝ) * τ) ^ (-p)) τ m n = p := by
  have hlog_pos : 0 < Real.log (((n : ℝ) * τ) / (((n - m : ℕ) : ℝ) * τ)) :=
    log_time_ratio_pos hτ hm hmn
  have htn : 0 < (n : ℝ) * τ := mul_pos (Nat.cast_pos.mpr (by omega)) hτ
  have htm : 0 < ((n - m : ℕ) : ℝ) * τ := mul_pos (Nat.cast_pos.mpr (by omega)) hτ
  have hratio : (c * ((n : ℝ) * τ) ^ (-p)) / (c * (((n - m : ℕ) : ℝ) * τ) ^ (-p)) =
      (((n : ℝ) * τ) / (((n - m : ℕ) : ℝ) * τ)) ^ (-p) := by
    rw [mul_div_mul_left _ _ hc.ne', Real.div_rpow htn.le htm.le]
  rw [observedDecayIndex_def, hratio, Real.log_rpow (div_pos htn htm), neg_mul, neg_neg,
    mul_div_cancel_right₀ p hlog_pos.ne']

private lemma rpow_neg_diff_le_ex {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hab : a ≤ b) :
    a ^ (-p) - b ^ (-p) ≤ p * a ^ (-p - 1) * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ (-p))
      (fun t ↦ -p * t ^ (-p - 1)) hlt (fun t ht ↦ (Real.continuousAt_rpow_const t (-p)
        (Or.inl (ha.trans_le ht.1).ne')).continuousWithinAt)
      (fun _ ht ↦ Real.hasDerivAt_rpow_const (p := -p) (Or.inl (ha.trans ht.1).ne'))
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hξeq
    have hξ_pow := Real.rpow_le_rpow_of_nonpos ha hξ.1.le (by linarith : -p - 1 ≤ 0)
    calc a ^ (-p) - b ^ (-p) = p * ξ ^ (-p - 1) * (b - a) := by linarith
      _ ≤ p * a ^ (-p - 1) * (b - a) := by gcongr

private lemma tendsto_nat_sub_mul_rpow_atTop {τ p : ℝ} (hτ : 0 < τ) (hp : 0 < p) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ p * ((n : ℝ) / ((n - m : ℕ) : ℝ)) *
      ((((n - m : ℕ) : ℝ) * τ) ^ (-p))) atTop (𝓝 0) := by
  have hsub : Tendsto (fun n : ℕ ↦ (n - m : ℕ)) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b + m, fun n hn ↦ by omega⟩
  have hcast : Tendsto (fun n : ℕ ↦ ((n - m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hsub
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - m : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h_inv : Tendsto (fun n : ℕ ↦ 1 - (m : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h_inv
    have h_inv' : Tendsto (fun n : ℕ ↦ ((n - m : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      refine h_inv.congr' ?_
      filter_upwards [eventually_ge_atTop (max m 1)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Nat.cast_sub (le_trans (le_max_left m 1) hn), sub_div, div_self hn_pos.ne']
    simpa only [inv_div, inv_one] using h_inv'.inv₀ one_ne_zero
  have hpow : Tendsto (fun n : ℕ ↦ (((n - m : ℕ) : ℝ) * τ) ^ (-p)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp).comp (hcast.atTop_mul_const hτ)
  simpa using (tendsto_const_nhds.mul hratio).mul hpow

/-- For any $c > 0$, $\tau > 0$, $p > 0$, and lag $m \ge 1$, the observed decay index of
$V_k = c / (1 + (k \tau)^p)$ converges to $p$ as $n \to \infty$. -/
theorem tendsto_observedDecayIndex_inv_one_add_rpow {c τ p : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (hp : 0 < p) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ observedDecayIndex (fun k ↦ c / (1 + ((k : ℝ) * τ) ^ p)) τ m n)
      atTop (𝓝 p) := by
  let g : ℕ → ℝ := fun n ↦ p * ((n : ℝ) / ((n - m : ℕ) : ℝ)) * ((((n - m : ℕ) : ℝ) * τ) ^ (-p))
  have hbound : ∀ᶠ n : ℕ in atTop,
      p - g n ≤ observedDecayIndex (fun k ↦ c / (1 + ((k : ℝ) * τ) ^ p)) τ m n ∧
        observedDecayIndex (fun k ↦ c / (1 + ((k : ℝ) * τ) ^ p)) τ m n ≤ p := by
    filter_upwards [eventually_ge_atTop (m + 1)] with n hn
    have hmn : m < n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have htn : 0 < (n : ℝ) * τ := mul_pos hn_pos hτ
    have htm : 0 < ((n - m : ℕ) : ℝ) * τ := mul_pos hnm_pos hτ
    have han : 0 < ((n : ℝ) * τ) ^ p := Real.rpow_pos_of_pos htn p
    have hbm : 0 < (((n - m : ℕ) : ℝ) * τ) ^ p := Real.rpow_pos_of_pos htm p
    have hlog_pos := log_time_ratio_pos hτ hm hmn
    have h_eq_r : ((n : ℝ) * τ) / (((n - m : ℕ) : ℝ) * τ) = (n : ℝ) / ((n - m : ℕ) : ℝ) :=
      mul_div_mul_right _ _ hτ.ne'
    have h_ratio_split :
        (c / (1 + ((n : ℝ) * τ) ^ p)) / (c / (1 + (((n - m : ℕ) : ℝ) * τ) ^ p)) =
          (((n : ℝ) / ((n - m : ℕ) : ℝ)) ^ (-p)) *
            ((1 + (((n - m : ℕ) : ℝ) * τ) ^ (-p)) / (1 + ((n : ℝ) * τ) ^ (-p))) := by
      have h1a : 1 + ((n : ℝ) * τ) ^ p = ((n : ℝ) * τ) ^ p * (1 + ((n : ℝ) * τ) ^ (-p)) := by
        rw [Real.rpow_neg htn.le, mul_add, mul_one, mul_inv_cancel₀ han.ne', add_comm]
      have h1b : 1 + (((n - m : ℕ) : ℝ) * τ) ^ p =
          (((n - m : ℕ) : ℝ) * τ) ^ p * (1 + (((n - m : ℕ) : ℝ) * τ) ^ (-p)) := by
        rw [Real.rpow_neg htm.le, mul_add, mul_one, mul_inv_cancel₀ hbm.ne', add_comm]
      have h_cancel :
          (c / (1 + ((n : ℝ) * τ) ^ p)) / (c / (1 + (((n - m : ℕ) : ℝ) * τ) ^ p)) =
            (1 + (((n - m : ℕ) : ℝ) * τ) ^ p) / (1 + ((n : ℝ) * τ) ^ p) := by
        field_simp [hc.ne']
      rw [h_cancel, h1a, h1b, Real.rpow_neg (div_pos hn_pos hnm_pos).le,
        Real.div_rpow hn_pos.le hnm_pos.le, inv_div,
        Real.mul_rpow hnm_pos.le hτ.le, Real.mul_rpow hn_pos.le hτ.le]
      have hτp : (0 : ℝ) < τ ^ p := Real.rpow_pos_of_pos hτ p
      have hden : 0 < 1 + ((n : ℝ) * τ) ^ (-p) := by positivity
      field_simp
    have h_log_split :
        observedDecayIndex (fun k ↦ c / (1 + ((k : ℝ) * τ) ^ p)) τ m n =
          p - Real.log ((1 + (((n - m : ℕ) : ℝ) * τ) ^ (-p)) / (1 + ((n : ℝ) * τ) ^ (-p))) /
            Real.log ((n : ℝ) / ((n - m : ℕ) : ℝ)) := by
      rw [observedDecayIndex_def, h_ratio_split, h_eq_r,
        Real.log_mul (by positivity) (by positivity),
        Real.log_rpow (div_pos hn_pos hnm_pos)]
      have hlog_r_ne : Real.log ((n : ℝ) / ((n - m : ℕ) : ℝ)) ≠ 0 := by
        rw [h_eq_r] at hlog_pos; exact hlog_pos.ne'
      field_simp [hlog_r_ne]; ring
    have htm_le_tn : ((n - m : ℕ) : ℝ) * τ ≤ (n : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le n m)) hτ.le
    have h_err_ge : 1 ≤ (1 + (((n - m : ℕ) : ℝ) * τ) ^ (-p)) / (1 + ((n : ℝ) * τ) ^ (-p)) := by
      rw [one_le_div (by positivity)]
      linarith [Real.rpow_le_rpow_of_nonpos htm htm_le_tn (neg_nonpos.mpr hp.le)]
    have h_err_log_nn :
        0 ≤ Real.log ((1 + (((n - m : ℕ) : ℝ) * τ) ^ (-p)) / (1 + ((n : ℝ) * τ) ^ (-p))) :=
      Real.log_nonneg h_err_ge
    have h_err_log_le :
        Real.log ((1 + (((n - m : ℕ) : ℝ) * τ) ^ (-p)) / (1 + ((n : ℝ) * τ) ^ (-p))) ≤
          (((n - m : ℕ) : ℝ) * τ) ^ (-p) - ((n : ℝ) * τ) ^ (-p) := by
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [div_sub_one (by positivity),
        show 1 + (((n - m : ℕ) : ℝ) * τ) ^ (-p) - (1 + ((n : ℝ) * τ) ^ (-p)) =
          (((n - m : ℕ) : ℝ) * τ) ^ (-p) - ((n : ℝ) * τ) ^ (-p) by ring]
      exact div_le_self (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos htm htm_le_tn
        (neg_nonpos.mpr hp.le))) (le_add_of_nonneg_right (Real.rpow_nonneg htn.le (-p)))
    have h_mvt : (((n - m : ℕ) : ℝ) * τ) ^ (-p) - ((n : ℝ) * τ) ^ (-p) ≤
        p * ((((n - m : ℕ) : ℝ) * τ) ^ (-p)) * ((m : ℝ) / ((n - m : ℕ) : ℝ)) := by
      have hdiff := rpow_neg_diff_le_ex hp htm htm_le_tn
      have hsub_eq : (n : ℝ) * τ - ((n - m : ℕ) : ℝ) * τ = (m : ℝ) * τ := by
        rw [Nat.cast_sub (le_of_lt hmn)]; ring
      rw [hsub_eq, show (-p - 1 : ℝ) = -p + -1 by ring, Real.rpow_add htm, Real.rpow_neg_one]
        at hdiff
      exact hdiff.trans_eq (by field_simp [hnm_pos.ne', hτ.ne'])
    have h_log_ge : (m : ℝ) / (n : ℝ) ≤ Real.log ((n : ℝ) / ((n - m : ℕ) : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hnm_pos hn_pos)
      rw [Real.log_div hnm_pos.ne' hn_pos.ne'] at h1
      rw [Real.log_div hn_pos.ne' hnm_pos.ne']
      rw [Nat.cast_sub (le_of_lt hmn)] at h1 ⊢
      linarith [show 1 - ((n : ℝ) - (m : ℝ)) / (n : ℝ) = (m : ℝ) / (n : ℝ) by
        field_simp [hn_pos.ne']; ring]
    have h_quot_le :
        Real.log ((1 + (((n - m : ℕ) : ℝ) * τ) ^ (-p)) / (1 + ((n : ℝ) * τ) ^ (-p))) /
          Real.log ((n : ℝ) / ((n - m : ℕ) : ℝ)) ≤ g n := by
      refine (div_le_div₀ (by linarith [h_err_log_le, h_mvt]) (h_err_log_le.trans h_mvt)
        (by positivity) h_log_ge).trans_eq ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      dsimp only [g]; field_simp [hm_pos.ne', hn_pos.ne', hnm_pos.ne']
    rw [h_log_split]
    rw [h_eq_r] at hlog_pos
    exact ⟨by linarith, by linarith [div_nonneg h_err_log_nn hlog_pos.le]⟩
  have hg_tend : Tendsto (fun n : ℕ ↦ p - g n) atTop (𝓝 p) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_nat_sub_mul_rpow_atTop hτ hp m)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg_tend tendsto_const_nhds
    (by filter_upwards [hbound] with n hn; exact hn.1)
    (by filter_upwards [hbound] with n hn; exact hn.2)

/-- For any positive sequence obeying two-sided Mittag-Leffler bounds
$C_1 / (1 + (n \tau)^p) \le V_n \le C_2 / (1 + (n \tau)^p)$, the baseline observed decay index
comparing $t_n$ against $t_1$ (`m = n - 1`) converges to $p$ as $n \to \infty$. -/
theorem tendsto_multiStep_observedDecayIndex_of_twoSided {V : ℕ → ℝ} {τ C₁ C₂ p : ℝ}
    (hτ : 0 < τ) (hC₁ : 0 < C₁) (hp : 0 < p)
    (hbd : ∀ n : ℕ, 1 ≤ n →
      C₁ / (1 + ((n : ℝ) * τ) ^ p) ≤ V n ∧ V n ≤ C₂ / (1 + ((n : ℝ) * τ) ^ p)) :
    Tendsto (fun n : ℕ ↦ observedDecayIndex V τ (n - 1) n) atTop (𝓝 p) := by
  have hC₂ : 0 < C₂ := by
    have ⟨hlo, hhi⟩ := hbd 1 le_rfl
    have h0 : 0 < C₁ / (1 + ((1 : ℕ) * τ) ^ p) := by positivity
    have hdiv : 0 < C₂ / (1 + ((1 : ℕ) * τ) ^ p) := h0.trans_le (hlo.trans hhi)
    rw [lt_div_iff₀ (by positivity : 0 < 1 + ((1 : ℕ) * τ) ^ p), zero_mul] at hdiv
    exact hdiv
  have hV1 : 0 < V 1 := lt_of_lt_of_le (by positivity) (hbd 1 le_rfl).1
  let B : ℝ := max |Real.log (C₁ / (2 * V 1))| |Real.log (C₂ / V 1)| + |p * Real.log τ|
  have h_err : ∀ᶠ n : ℕ in atTop,
      |observedDecayIndex V τ (n - 1) n - p| ≤ B / Real.log (n : ℝ) := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (τ⁻¹ + 1)
    filter_upwards [eventually_ge_atTop (max N₁ 2)] with n hn
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hsub1 : n - (n - 1) = 1 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlog_n : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    have hτn_ge1 : 1 ≤ (n : ℝ) * τ := by
      have hN₁n : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hn)
      have h1 : τ⁻¹ ≤ (n : ℝ) := by linarith [hN₁]
      exact (inv_mul_cancel₀ hτ.ne').symm.trans_le (mul_le_mul_of_nonneg_right h1 hτ.le)
    have hτn_p_ge1 : 1 ≤ ((n : ℝ) * τ) ^ p := Real.one_le_rpow hτn_ge1 hp.le
    have htn_pos : 0 < (n : ℝ) * τ := by positivity
    have ⟨hV_lo, hV_hi⟩ := hbd n (by omega)
    have hlo1 : (C₁ / (2 * V 1)) * ((n : ℝ) * τ) ^ (-p) ≤ V n / V 1 := by
      rw [Real.rpow_neg htn_pos.le, show (C₁ / (2 * V 1)) * (((n : ℝ) * τ) ^ p)⁻¹ =
          (C₁ / (2 * ((n : ℝ) * τ) ^ p)) / V 1 by ring]
      exact div_le_div_of_nonneg_right ((div_le_div_of_nonneg_left hC₁.le (by positivity)
        (by linarith)).trans hV_lo) hV1.le
    have hhi1 : V n / V 1 ≤ (C₂ / V 1) * ((n : ℝ) * τ) ^ (-p) := by
      rw [Real.rpow_neg htn_pos.le, show (C₂ / V 1) * (((n : ℝ) * τ) ^ p)⁻¹ =
          (C₂ / ((n : ℝ) * τ) ^ p) / V 1 by ring]
      exact div_le_div_of_nonneg_right (hV_hi.trans (div_le_div_of_nonneg_left hC₂.le
        (by positivity) (by linarith))) hV1.le
    have hlog_lo : Real.log (C₁ / (2 * V 1)) - p * Real.log (n : ℝ) - p * Real.log τ ≤
        Real.log (V n / V 1) := by
      have h1 := Real.log_le_log (by positivity) hlo1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow htn_pos,
        Real.log_mul hn_pos.ne' hτ.ne'] at h1
      linarith
    have hlog_hi : Real.log (V n / V 1) ≤
        Real.log (C₂ / V 1) - p * Real.log (n : ℝ) - p * Real.log τ := by
      have h1 := Real.log_le_log (div_pos (lt_of_lt_of_le (by positivity) hV_lo) hV1) hhi1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow htn_pos,
        Real.log_mul hn_pos.ne' hτ.ne'] at h1
      linarith
    have hobs_eq : observedDecayIndex V τ (n - 1) n = -Real.log (V n / V 1) / Real.log (n : ℝ) := by
      rw [observedDecayIndex_def, hsub1, Nat.cast_one, one_mul, mul_div_cancel_right₀ _ hτ.ne']
    rw [hobs_eq, show -Real.log (V n / V 1) / Real.log (n : ℝ) - p =
        (-Real.log (V n / V 1) - p * Real.log (n : ℝ)) / Real.log (n : ℝ) by
      field_simp [hlog_n.ne'], abs_div, abs_of_pos hlog_n]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hlog_n.le
    · linarith [le_abs_self (Real.log (C₂ / V 1)), neg_abs_le (p * Real.log τ),
        le_max_right |Real.log (C₁ / (2 * V 1))| |Real.log (C₂ / V 1)|]
    · linarith [neg_le_abs (Real.log (C₁ / (2 * V 1))), le_abs_self (p * Real.log τ),
        le_max_left |Real.log (C₁ / (2 * V 1))| |Real.log (C₂ / V 1)|]
  have hB_tend : Tendsto (fun n : ℕ ↦ B / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h_err.and (hB_tend (Iio_mem_nhds hε)))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hN₀ n hn).1 (hN₀ n hn).2

end DecayIndex

/-! ### Subsection 5.1: Nonlinear FODEs with Time-Dependent Coefficients (Tables 1–2) -/

section Subsection51

/-- Existence, uniqueness, strict positivity, uniform-in-$\tau$ Mittag-Leffler decay, and
asymptotic decay-index convergence for the homogeneous Grünwald–Letnikov discretization of
$D_{0^+}^\alpha y(t) + \nu t^\beta y(t)^\gamma = 0$. -/
theorem grunwald_fode_wellposed_and_ml_stability {α β γ ν y₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : -α < β) (hγ : 0 < γ) (hν : 0 < ν) (hy₀ : 0 < y₀) :
    ∃ C₅ > 0, ∃ C₆ > 0, ∀ τ > 0,
      ∃! y : ℕ → ℝ, y 0 = y₀ ∧ (∀ n : ℕ, 0 ≤ y n) ∧
        (∀ n : ℕ, 1 ≤ n →
          discreteCaputo (grunwaldCoeff α) α τ y n + ν * ((n : ℝ) * τ) ^ β * (y n) ^ γ = 0) ∧
        (∀ n : ℕ, 0 < y n ∧
          C₅ / (1 + ((n : ℝ) * τ) ^ ((α + β) / γ)) ≤ y n ∧
          y n ≤ C₆ / (1 + ((n : ℝ) * τ) ^ ((α + β) / γ))) ∧
        Tendsto (fun n : ℕ ↦ observedDecayIndex y τ (n - 1) n) atTop (𝓝 ((α + β) / γ)) := by
  have hω := grunwald_isCMPreservingWeights hα0 hα1
  obtain ⟨C₅, hC₅, C₆, hC₆, hml⟩ := homogeneous_ml_stability hω hβ hγ hν hy₀
  refine ⟨C₅, hC₅, C₆, hC₆, fun τ hτ ↦ ?_⟩
  obtain ⟨y, ⟨hy0, hy_nn, hy_eq⟩, hy_uniq⟩ :=
    existsUnique_nonneg_discreteSolution hω hτ hν hγ hy₀ β (fun _ _ ↦ le_rfl)
  have hbd := hml τ hτ y hy0 hy_nn hy_eq
  have hpos : ∀ n : ℕ, 0 < y n := fun n ↦
    lt_of_lt_of_le (div_pos hC₅ (by positivity)) (hbd n).1
  have htend : Tendsto (fun n : ℕ ↦ observedDecayIndex y τ (n - 1) n) atTop (𝓝 ((α + β) / γ)) :=
    tendsto_multiStep_observedDecayIndex_of_twoSided hτ hC₅ (div_pos (by linarith) hγ)
      (fun n _ ↦ hbd n)
  exact ⟨y, ⟨hy0, hy_nn, hy_eq, fun n ↦ ⟨hpos n, (hbd n).1, (hbd n).2⟩, htend⟩,
    fun z hz ↦ hy_uniq z ⟨hz.1, hz.2.1, hz.2.2.1⟩⟩

private lemma grunwald_fode_table_entry {α β γ r ν : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : -α < β) (hγ : 0 < γ) (hν : 0 < ν) (hr : (α + β) / γ = r) :
    ∃ C₅ > 0, ∃ C₆ > 0, ∀ τ > 0, ∃ y : ℕ → ℝ,
      y 0 = 5 ∧ (∀ n : ℕ, 0 < y n) ∧
        (∀ n : ℕ, 1 ≤ n →
          discreteCaputo (grunwaldCoeff α) α τ y n + ν * ((n : ℝ) * τ) ^ β * (y n) ^ γ = 0) ∧
        (∀ n : ℕ, C₅ / (1 + ((n : ℝ) * τ) ^ r) ≤ y n ∧ y n ≤ C₆ / (1 + ((n : ℝ) * τ) ^ r)) ∧
        Tendsto (fun n : ℕ ↦ observedDecayIndex y τ (n - 1) n) atTop (𝓝 r) := by
  obtain ⟨C₅, hC₅, C₆, hC₆, h⟩ :=
    grunwald_fode_wellposed_and_ml_stability hα0 hα1 hβ hγ hν (by norm_num : (0 : ℝ) < 5)
  refine ⟨C₅, hC₅, C₆, hC₆, fun τ hτ ↦ ?_⟩
  obtain ⟨y, hy, -⟩ := h τ hτ
  rw [hr] at hy
  exact ⟨y, hy.1, fun n ↦ (hy.2.2.2.1 n).1, hy.2.2.1,
    fun n ↦ ⟨(hy.2.2.2.1 n).2.1, (hy.2.2.2.1 n).2.2⟩, hy.2.2.2.2⟩

/-- Uniform Mittag-Leffler decay orders $\{14/5, 7/5, 7/10, 7/20, 7/40\}$ for the
Grünwald–Letnikov discretization of $D_{0^+}^\alpha y + \nu t^\beta y^\gamma = 0$ at
$\alpha = 2/5$, $\beta = 3/10$, $y_0 = 5$, and $\gamma \in \{1/4, 1/2, 1, 2, 4\}$. -/
theorem table1_grunwald_fode_decay {ν : ℝ} (hν : 0 < ν) :
    ∀ p ∈ ([(1 / 4, 14 / 5), (1 / 2, 7 / 5), (1, 7 / 10), (2, 7 / 20), (4, 7 / 40)] :
        List (ℝ × ℝ)),
      ∃ C₅ > 0, ∃ C₆ > 0, ∀ τ > 0, ∃ y : ℕ → ℝ,
        y 0 = 5 ∧ (∀ n : ℕ, 0 < y n) ∧
          (∀ n : ℕ, 1 ≤ n →
            discreteCaputo (grunwaldCoeff (2 / 5)) (2 / 5) τ y n +
              ν * ((n : ℝ) * τ) ^ (3 / 10 : ℝ) * (y n) ^ p.1 = 0) ∧
          (∀ n : ℕ, C₅ / (1 + ((n : ℝ) * τ) ^ p.2) ≤ y n ∧
            y n ≤ C₆ / (1 + ((n : ℝ) * τ) ^ p.2)) ∧
          Tendsto (fun n : ℕ ↦ observedDecayIndex y τ (n - 1) n) atTop (𝓝 p.2) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    exact grunwald_fode_table_entry (by norm_num) (by norm_num) (by norm_num) (by norm_num) hν
      (by norm_num)

/-- Uniform Mittag-Leffler decay orders $\{2, 1, 1/2, 1/4, 1/8\}$ for the
Grünwald–Letnikov discretization of $D_{0^+}^\alpha y + \nu t^\beta y^\gamma = 0$ at
$\alpha = 4/5$, $\beta = -3/10$, $y_0 = 5$, and $\gamma \in \{1/4, 1/2, 1, 2, 4\}$. -/
theorem table2_grunwald_fode_decay {ν : ℝ} (hν : 0 < ν) :
    ∀ p ∈ ([(1 / 4, 2), (1 / 2, 1), (1, 1 / 2), (2, 1 / 4), (4, 1 / 8)] : List (ℝ × ℝ)),
      ∃ C₅ > 0, ∃ C₆ > 0, ∀ τ > 0, ∃ y : ℕ → ℝ,
        y 0 = 5 ∧ (∀ n : ℕ, 0 < y n) ∧
          (∀ n : ℕ, 1 ≤ n →
            discreteCaputo (grunwaldCoeff (4 / 5)) (4 / 5) τ y n +
              ν * ((n : ℝ) * τ) ^ (-(3 / 10 : ℝ)) * (y n) ^ p.1 = 0) ∧
          (∀ n : ℕ, C₅ / (1 + ((n : ℝ) * τ) ^ p.2) ≤ y n ∧
            y n ≤ C₆ / (1 + ((n : ℝ) * τ) ^ p.2)) ∧
          Tendsto (fun n : ℕ ↦ observedDecayIndex y τ (n - 1) n) atTop (𝓝 p.2) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    exact grunwald_fode_table_entry (by norm_num) (by norm_num) (by norm_num) (by norm_num) hν
      (by norm_num)

end Subsection51

/-! ### Unit-Square Eigenmode and Sharp Poincaré Setup (`(0, 1)^2`) -/

section UnitSquareGeometry

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p

/-- Scalar multiplication commutes with `W1p.value` on $H^1_0((0, 1)^2)$. -/
lemma unitSquare_value_smul (c : ℝ) (u : W1p0 volume unitSquareDomain 2) :
    W1p.value ((c • u : W1p0 volume unitSquareDomain 2) : W1p volume unitSquareDomain 2) =
      c • W1p.value (u : W1p volume unitSquareDomain 2) := by
  have h := (W1p0.valueL (mu := volume) (Omega := unitSquareDomain) (p := 2)).map_smul c u
  simpa only [W1p0.valueL_apply] using h

/-- Initial datum $u_0(x_1, x_2) = 10 \sin(\pi x_1) \sin(\pi x_2)$ on $(0, 1)^2$. -/
@[expose] noncomputable def exampleInitialMode (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  10 * Real.sin (π * x 0) * Real.sin (π * x 1)

/-- Definitional expansion of `exampleInitialMode`. -/
lemma exampleInitialMode_def :
    exampleInitialMode = fun x : EuclideanSpace ℝ (Fin 2) ↦
      10 * Real.sin (π * x 0) * Real.sin (π * x 1) :=
  rfl

/-- Pointwise evaluation of `exampleInitialMode`. -/
@[simp]
lemma exampleInitialMode_apply (x : EuclideanSpace ℝ (Fin 2)) :
    exampleInitialMode x = 10 * Real.sin (π * x 0) * Real.sin (π * x 1) :=
  rfl

private lemma exampleInitialMode_eq_smul_boxSineMode :
    exampleInitialMode =
      (10 : ℝ) • boxSineMode (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1) := by
  ext x; simp [exampleInitialMode_apply, boxSineMode_apply, Fin.prod_univ_two, mul_assoc]

/-- `exampleInitialMode` is globally $C^\infty$. -/
theorem contDiff_exampleInitialMode : ContDiff ℝ ⊤ exampleInitialMode := by
  rw [exampleInitialMode_eq_smul_boxSineMode]
  exact contDiff_const.smul (contDiff_boxSineMode _ _ _)

/-- `exampleInitialMode` vanishes on $\partial (0, 1)^2$. -/
theorem exampleInitialMode_eq_zero_on_frontier {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :
    exampleInitialMode x = 0 := by
  rw [unitSquareDomain_def] at hx
  rw [exampleInitialMode_eq_smul_boxSineMode, Pi.smul_apply, smul_eq_mul,
    boxSineMode_eq_zero_on_frontier (fun _ : Fin 2 ↦ zero_lt_one) _ hx, mul_zero]

/-- `exampleInitialMode` is strictly positive on $(0, 1)^2$. -/
theorem exampleInitialMode_pos_of_mem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :
    0 < exampleInitialMode x := by
  rw [unitSquareDomain_def, coe_openBox] at hx
  have h0 := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hx 0).1)
    (mul_lt_of_lt_one_right Real.pi_pos (hx 0).2)
  have h1 := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hx 1).1)
    (mul_lt_of_lt_one_right Real.pi_pos (hx 1).2)
  rw [exampleInitialMode_apply]; positivity

/-- Exact Laplacian $-\Delta u_0 = 2\pi^2 u_0$. -/
theorem laplacian_exampleInitialMode (x : EuclideanSpace ℝ (Fin 2)) :
    Δ exampleInitialMode x = -(2 * π ^ 2) * exampleInitialMode x := by
  rw [exampleInitialMode_eq_smul_boxSineMode,
    laplacian_smul _ ((contDiff_boxSineMode _ _ _).of_le le_top).contDiffAt,
    laplacian_boxSineMode]
  simp only [Fin.sum_univ_two, Nat.cast_one, one_mul, sub_zero, div_one, Pi.smul_apply, smul_eq_mul]
  ring

/-- Exact $L^2((0, 1)^2)$ squared norm $\int_{(0, 1)^2} u_0(x)^2\,dx = 25$. -/
theorem setIntegral_sq_exampleInitialMode :
    ∫ x in (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), exampleInitialMode x ^ 2 = 25 := by
  have hsq : ∀ x : EuclideanSpace ℝ (Fin 2), exampleInitialMode x ^ 2 =
      (100 : ℝ) * boxSineMode (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1) x ^ 2 := by
    intro x; rw [exampleInitialMode_eq_smul_boxSineMode, Pi.smul_apply, smul_eq_mul, mul_pow]
    norm_num
  simp_rw [hsq, integral_const_mul, unitSquareDomain_def]
  rw [setIntegral_sq_boxSineMode (fun _ ↦ zero_lt_one) (fun _ ↦ one_pos), Fin.prod_univ_two]
  norm_num

private lemma exists_unitSquareFirstMode :
    ∃ u : W1p0 volume unitSquareDomain 2,
      W1p.value (u : W1p volume unitSquareDomain 2) =ᵐ[volume.restrict unitSquareDomain]
        boxSineMode (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1) ∧
      ∀ v : W1p0 volume unitSquareDomain 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume unitSquareDomain 2)
            (v : W1p volume unitSquareDomain 2) =
          (2 * π ^ 2) *
            ⟪W1p.value (u : W1p volume unitSquareDomain 2),
              W1p.value (v : W1p volume unitSquareDomain 2)⟫_ℝ := by
  have aux : ∀ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
      Ω = openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) →
      ∃ u : W1p0 volume Ω 2,
        W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω]
          boxSineMode (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1) ∧
        ∀ v : W1p0 volume Ω 2,
          energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
            (2 * π ^ 2) *
              ⟪W1p.value (u : W1p volume Ω 2), W1p.value (v : W1p volume Ω 2)⟫_ℝ := by
    rintro Ω rfl
    obtain ⟨u, hu1, hu2⟩ := exists_value_ae_eq_boxSineMode_and_energyFormH1_eq
      (a := fun _ : Fin 2 ↦ (0 : ℝ)) (b := fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ 1)
    refine ⟨u, hu1, fun v ↦ (hu2 v).trans ?_⟩
    simp only [Fin.sum_univ_two, Nat.cast_one, one_mul, sub_zero, div_one]; ring
  exact aux unitSquareDomain unitSquareDomain_def

private noncomputable def unitSquareFirstMode :
    {u : W1p0 volume unitSquareDomain 2 //
      W1p.value (u : W1p volume unitSquareDomain 2) =ᵐ[volume.restrict unitSquareDomain]
        boxSineMode (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1) ∧
      ∀ v : W1p0 volume unitSquareDomain 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume unitSquareDomain 2)
            (v : W1p volume unitSquareDomain 2) =
          (2 * π ^ 2) *
            ⟪W1p.value (u : W1p volume unitSquareDomain 2),
              W1p.value (v : W1p volume unitSquareDomain 2)⟫_ℝ} :=
  ⟨Classical.choose exists_unitSquareFirstMode, Classical.choose_spec exists_unitSquareFirstMode⟩

/-- The canonical $H^1_0((0, 1)^2)$ initial datum representing
$u_0(x_1, x_2) = 10 \sin(\pi x_1) \sin(\pi x_2)$. -/
noncomputable def unitSquareInitialDatum : W1p0 volume unitSquareDomain 2 :=
  (10 : ℝ) • unitSquareFirstMode.1

/-- `unitSquareInitialDatum` agrees a.e. on $(0, 1)^2$ with `exampleInitialMode`. -/
theorem unitSquareInitialDatum_value_ae :
    W1p.value (unitSquareInitialDatum : W1p volume unitSquareDomain 2)
      =ᵐ[volume.restrict unitSquareDomain] exampleInitialMode := by
  have hsmul : W1p.value (unitSquareInitialDatum : W1p volume unitSquareDomain 2) =
      (10 : ℝ) • W1p.value (unitSquareFirstMode.1 : W1p volume unitSquareDomain 2) :=
    unitSquare_value_smul 10 unitSquareFirstMode.1
  filter_upwards [Lp.coeFn_smul (10 : ℝ)
      (W1p.value (unitSquareFirstMode.1 : W1p volume unitSquareDomain 2)),
    unitSquareFirstMode.2.1] with x hx1 hx2
  rw [hsmul, hx1, Pi.smul_apply, smul_eq_mul, hx2, exampleInitialMode_eq_smul_boxSineMode,
    Pi.smul_apply, smul_eq_mul]

/-- `unitSquareInitialDatum` is nonnegative a.e. on $(0, 1)^2$. -/
theorem unitSquareInitialDatum_nonneg_ae :
    (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict unitSquareDomain]
      W1p.value (unitSquareInitialDatum : W1p volume unitSquareDomain 2) := by
  filter_upwards [unitSquareInitialDatum_value_ae,
    ae_restrict_mem unitSquareDomain.isOpen.measurableSet] with x hx hxΩ
  rw [Pi.zero_apply, hx]
  exact (exampleInitialMode_pos_of_mem hxΩ).le

/-- Exact $L^2((0, 1)^2)$ norm $\|u_0\|_{L^2((0, 1)^2)} = 5$. -/
theorem norm_unitSquareInitialDatum :
    ‖W1p.value (unitSquareInitialDatum : W1p volume unitSquareDomain 2)‖ = 5 := by
  let v := W1p.value (unitSquareInitialDatum : W1p volume unitSquareDomain 2)
  have hsq : ‖v‖ ^ 2 = 25 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc ∫ x in unitSquareDomain, inner ℝ (v x) (v x)
        = ∫ x in unitSquareDomain, exampleInitialMode x ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [unitSquareInitialDatum_value_ae] with x hx
          rw [hx, RCLike.inner_apply, conj_trivial, sq]
      _ = 25 := setIntegral_sq_exampleInitialMode
  nlinarith [norm_nonneg v]

/-- Exact first Dirichlet eigenvalue $\lambda_1((0, 1)^2) = 2\pi^2$ of $-\Delta$ on
`TauCeti.PDE.unitSquareDomain`. -/
theorem unitSquare_firstDirichletEigenvalue_eq
    (hcoeff : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x)
        ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x)) ⊤
        (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) :
    firstDirichletEigenvalue hcoeff hcoercive = 2 * π ^ 2 := by
  have aux : ∀ (Ω : Opens (EuclideanSpace ℝ (Fin 2))),
      Ω = openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) →
      ∀ (hc : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) x)
          ((0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x)
          ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x)) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
        (hco : IsCoercive (energyFormH1L0 hc)),
        firstDirichletEigenvalue hc hco = 2 * π ^ 2 := by
    rintro Ω rfl hc hco
    rw [firstDirichletEigenvalue_laplacian_openBox (fun _ : Fin 2 ↦ zero_lt_one) hc hco,
      Fin.sum_univ_two]
    norm_num [sub_zero, div_one]; ring
  exact aux unitSquareDomain unitSquareDomain_def hcoeff hcoercive

/-- Exact Poincaré inequality on $(0, 1)^2$ with sharp constant $2\pi^2$:
$2\pi^2 \|w\|_{L^2((0, 1)^2)}^2 \le \int_{(0, 1)^2} |\nabla w|^2$. -/
theorem unitSquare_poincare (w : W1p0 volume unitSquareDomain 2) :
    2 * π ^ 2 * ‖W1p.value (w : W1p volume unitSquareDomain 2)‖ ^ 2 ≤
      energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume unitSquareDomain 2)
        (w : W1p volume unitSquareDomain 2) := by
  have hbdd : IsBounded (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [unitSquareDomain_def]; exact isBounded_openBox _ _
  obtain ⟨hcoeff, hcoercive⟩ := exists_isCoercive_laplacian_of_isBounded (n := 1) hbdd
  have hsymm : ∀ u v : W1p0 volume unitSquareDomain 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume unitSquareDomain 2)
          (v : W1p volume unitSquareDomain 2) =
        energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p volume unitSquareDomain 2)
          (u : W1p volume unitSquareDomain 2) :=
    fun _ _ ↦ energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one) _ _
  have hle := firstDirichletEigenvalue_mul_norm_value_sq_le hcoeff hcoercive hsymm w
  rwa [unitSquare_firstDirichletEigenvalue_eq hcoeff hcoercive] at hle

/-- Sharpness of `unitSquare_poincare`: equality holds at `unitSquareInitialDatum`. -/
theorem unitSquare_poincare_sharp :
    2 * π ^ 2 * ‖W1p.value (unitSquareInitialDatum : W1p volume unitSquareDomain 2)‖ ^ 2 =
      energyFormH1 (fun _ ↦ 1) 0 0 (unitSquareInitialDatum : W1p volume unitSquareDomain 2)
        (unitSquareInitialDatum : W1p volume unitSquareDomain 2) := by
  let u₁ : W1p volume unitSquareDomain 2 := unitSquareFirstMode.1
  let u₀ : W1p volume unitSquareDomain 2 := unitSquareInitialDatum
  let v₁ := W1p.value u₁
  let v₀ := W1p.value u₀
  have h_eq : energyFormH1 (fun _ ↦ 1) 0 0 u₁ u₀ = 2 * π ^ 2 * ⟪v₁, v₀⟫_ℝ :=
    unitSquareFirstMode.2.2 unitSquareInitialDatum
  have hsmul : u₀ = (10 : ℝ) • u₁ := Submodule.coe_smul (10 : ℝ) unitSquareFirstMode.1
  have hv_smul : v₀ = (10 : ℝ) • v₁ := unitSquare_value_smul 10 unitSquareFirstMode.1
  calc 2 * π ^ 2 * ‖v₀‖ ^ 2
      = 2 * π ^ 2 * ⟪v₀, v₀⟫_ℝ := by rw [real_inner_self_eq_norm_sq]
    _ = 10 * (2 * π ^ 2 * ⟪v₁, v₀⟫_ℝ) := by
          have hin : ⟪v₀, v₀⟫_ℝ = 10 * ⟪v₁, v₀⟫_ℝ :=
            (congrArg (fun z : Lp ℝ 2 (volume.restrict (unitSquareDomain :
              Set (EuclideanSpace ℝ (Fin 2)))) ↦ ⟪z, v₀⟫_ℝ) hv_smul).trans
              (real_inner_smul_left v₁ v₀ 10)
          rw [hin]; ring
    _ = 10 * energyFormH1 (fun _ ↦ 1) 0 0 u₁ u₀ := by rw [← h_eq]
    _ = energyFormH1 (fun _ ↦ 1) 0 0 u₀ u₀ := by
          rw [hsmul]
          exact (energyFormH1_smul_left (fun _ ↦ 1) 0 0 (10 : ℝ) u₁ u₀).symm

/-- Coercive $L^2((0, 1)^2)$ structural inequality for the classical Laplacian
$\mathcal{N}(w) = -\Delta w$ on $(0, 1)^2$ with constant $1 / (2\pi^2)$. -/
theorem unitSquare_classical_coercive {w : W1p0 volume unitSquareDomain 2}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : ContDiffOn ℝ 2 h unitSquareDomain)
    (hw : W1p.value (w : W1p volume unitSquareDomain 2) =ᵐ[volume.restrict unitSquareDomain] h)
    (hΔ : MemLp (Δ h) 2 (volume.restrict unitSquareDomain)) :
    ‖W1p.value (w : W1p volume unitSquareDomain 2)‖ ^ 2 ≤
      (1 / (2 * π ^ 2)) *
        ∫ x in unitSquareDomain, W1p.value (w : W1p volume unitSquareDomain 2) x * (-Δ h x) := by
  have hgreen := energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul hh hw hΔ w
  have hpoinc := unitSquare_poincare w
  rw [hgreen] at hpoinc
  have hπ : 0 < 2 * π ^ 2 := by positivity
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hπ]
  refine hpoinc.trans_eq (integral_congr_ae (ae_of_all _ fun x ↦ by ring))

/-- Lebesgue area of `unitSquareDomain` equals $1$. -/
theorem volume_unitSquareDomain :
    volume (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
      (univ.pi fun _ : Fin 2 ↦ Ioo (0 : ℝ) 1) =
      (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x; rw [unitSquareDomain_def]; simp
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  rw [← hpre, hmp.measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
    volume_pi_pi, Fin.prod_univ_two, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, one_mul]

end UnitSquareGeometry

end Papers.arxiv_2407_00893
