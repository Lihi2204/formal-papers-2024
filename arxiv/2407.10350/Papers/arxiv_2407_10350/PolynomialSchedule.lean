module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Csaba László, "A proximal-gradient
   inertial algorithm with Tikhonov regularization: strong convergence to the minimal norm
   solution", arXiv:2407.10350, https://arxiv.org/abs/2407.10350. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10350.Defs
public import Papers.arxiv_2407_10350.DescentAndPillars
public import Papers.arxiv_2407_10350.TikhonovProperties
public import Papers.arxiv_2407_10350.Convergence
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Polynomial Parameter Schedules `(TIREPROG-p)` and Numerical Models

Formalization of Section 3 (, , `\eqref{tdiscgen11}`),
Section 1.2, and Section 4 (`proxgradtikhonovnew1.tex:718-754`) of László (2024),
establishing strong convergence and convergence rates for polynomial weights $t_k = (a k + 1)^q$
and Tikhonov schedule $\varepsilon_k = c / k^p$, together with the two quadratic/cubic Euclidean
models and an intended-domain strong-convergence instantiation.

## Main declarations

* `Papers.arxiv_2407_10350.polynomial_strong_convergence_and_rates`:
  Theorem 4, strong convergence to the minimal-norm minimizer and $o(k^{-p})$,
  $\mathcal{O}(k^{-p})$, and $o(k^{-p/2})$ rates when $1/2 \le q < 1$ and $p < 2 q$.
* `Papers.arxiv_2407_10350.polynomial_fast_energy_rates`: Theorem 5,
  $\mathcal{O}(k^{-2q})$ objective convergence rate when $1/2 \le q \le 1$ and $p \ge 2q$ (with
  $p > 2$ when $q = 1, a = 1/2$).
* `Papers.arxiv_2407_10350.model_convergence_polynomial_schedule`: Theorem 1,
  combined model convergence theorem for `(TIREPROG-p)`.
* `Papers.arxiv_2407_10350.exp1F`, `Papers.arxiv_2407_10350.exp1G`,
  `Papers.arxiv_2407_10350.exp1GradG`, `Papers.arxiv_2407_10350.exp1_isCompositeConvexProblem`,
  `Papers.arxiv_2407_10350.exp1_isMinNormMinimizer_zero`,
  `Papers.arxiv_2407_10350.exp1_proximalMap_eq`: Experiment 1 (`L718-723`) composite problem
  and closed-form proximal operator.
* `Papers.arxiv_2407_10350.exp2F`, `Papers.arxiv_2407_10350.exp2G`,
  `Papers.arxiv_2407_10350.exp2GradG`, `Papers.arxiv_2407_10350.exp2_isCompositeConvexProblem`,
  `Papers.arxiv_2407_10350.exp2_argminComposite_eq`,
  `Papers.arxiv_2407_10350.exp2_isMinNormMinimizer_zero`,
  `Papers.arxiv_2407_10350.exp2_proximalMap_eq`,
  `Papers.arxiv_2407_10350.exp2_tireprog_strong_convergence`: Experiment 2 (`L749-754`)
  composite problem, minimizer subspace, closed-form proximal operator, and non-vacuity strong
  convergence instantiation.

## Source correspondence

* , `\eqref{tdiscgen11}` (`proxgradtikhonovnew1.tex:602-648`):
  `polynomial_strong_convergence_and_rates`.
*  (`proxgradtikhonovnew1.tex:652-697`): `polynomial_fast_energy_rates`.
*  (`proxgradtikhonovnew1.tex:288-299`): `model_convergence_polynomial_schedule`.
* `proxgradtikhonovnew1.tex:718-723`: `exp1F`, `exp1G`, `exp1GradG`,
  `exp1_isCompositeConvexProblem`, `exp1_isMinNormMinimizer_zero`, `exp1_proximalMap_eq`.
* `proxgradtikhonovnew1.tex:749-754`: `exp2F`, `exp2G`, `exp2GradG`,
  `exp2_isCompositeConvexProblem`, `exp2_argminComposite_eq`, `exp2_isMinNormMinimizer_zero`,
  `exp2_proximalMap_eq`, `exp2_tireprog_strong_convergence`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2407_10350

/-! ### Auxiliary asymptotic and monotonicity estimates for polynomial schedules -/

section PolynomialEstimates

private lemma polyTikhonov_pos {c p : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    0 < polyTikhonov c p k := by
  rw [polyTikhonov_def]
  exact div_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.2 (by omega)) p)

private lemma polyTikhonov_antitoneOn {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    AntitoneOn (polyTikhonov c p) (Set.Ici 1) := by
  intro a ha b _ hab
  rw [polyTikhonov_def, polyTikhonov_def]
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.2 (by have := Set.mem_Ici.1 ha; omega)
  exact div_le_div_of_nonneg_left hc.le (Real.rpow_pos_of_pos ha_pos p)
    (Real.rpow_le_rpow ha_pos.le (Nat.cast_le.2 hab) hp.le)

private lemma tendsto_polyTikhonov_zero {c p : ℝ} (hp : 0 < p) :
    Tendsto (polyTikhonov c p) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ c * (k : ℝ) ^ (-p)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop).const_mul c
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with _ _
  rw [polyTikhonov_def, Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]

private lemma polyWeight_sq_mul_polyTikhonov {a q c p : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    polyWeight a q k ^ 2 * polyTikhonov c p k =
      c * (a * (k : ℝ) + 1) ^ (2 * q) * (k : ℝ) ^ (-p) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hbase_pos : 0 < a * (k : ℝ) + 1 := by positivity
  rw [polyWeight_def, polyTikhonov_def,
    ← Real.rpow_natCast ((a * (k : ℝ) + 1) ^ q) 2, ← Real.rpow_mul hbase_pos.le,
    Real.rpow_neg hk_pos.le, div_eq_mul_inv]
  simp only [Nat.cast_ofNat, mul_comm q 2]
  ring

private lemma polyTikhonov_sub_succ_le {c p : ℝ} (hc : 0 < c) (hp : 0 < p) {k : ℕ} (hk : 1 ≤ k) :
    polyTikhonov c p k - polyTikhonov c p (k + 1) ≤ c * p * (k : ℝ) ^ (-p - 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (-p))
    (fun x ↦ -p * x ^ (-p - 1)) (lt_add_one (k : ℝ))
    (fun x hx ↦ (Real.continuousAt_rpow_const x (-p)
      (Or.inl (hk_pos.trans_le hx.1).ne')).continuousWithinAt)
    (fun x hx ↦ by
      simpa using Real.hasDerivAt_rpow_const (p := -p) (Or.inl (hk_pos.trans hx.1).ne'))
  have hsub_one : ((k : ℝ) + 1) - (k : ℝ) = 1 := by ring
  rw [hsub_one, div_one] at hslope
  have hpow_le : ξ ^ (-p - 1) ≤ (k : ℝ) ^ (-p - 1) :=
    Real.rpow_le_rpow_of_nonpos hk_pos hξ.1.le (by linarith)
  rw [polyTikhonov_def, polyTikhonov_def]
  have hcast : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast, div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hk_pos.le,
    ← Real.rpow_neg hk1_pos.le]
  have hdiff : (k : ℝ) ^ (-p) - ((k : ℝ) + 1) ^ (-p) = p * ξ ^ (-p - 1) := by linarith
  calc c * (k : ℝ) ^ (-p) - c * ((k : ℝ) + 1) ^ (-p)
      = c * (p * ξ ^ (-p - 1)) := by rw [← mul_sub, hdiff]
    _ = (c * p) * ξ ^ (-p - 1) := by ring
    _ ≤ (c * p) * (k : ℝ) ^ (-p - 1) := by gcongr

private lemma polyWeight_liminf_pos {a q : ℝ} (hq1 : 1 / 2 ≤ q) (hq2 : q < 1) (ha1 : 0 < a)
    (ha2 : a ≤ 1 / (2 * q)) :
    0 < Filter.liminf
      (fun k ↦ (-(polyWeight a q k) ^ 2 + polyWeight a q k +
        (polyWeight a q (k - 1)) ^ 2) / polyWeight a q k) atTop := by
  have ht := isConditionT_polyWeight hq1 hq2.le ha1 ha2
  have hq_pos : 0 < q := by linarith
  have hlim : Tendsto
      (fun k ↦ (-(polyWeight a q k) ^ 2 + polyWeight a q k +
        (polyWeight a q (k - 1)) ^ 2) / polyWeight a q k) atTop (𝓝 1) := by
    have h1 : Tendsto
        (fun k ↦ 1 - (polyWeight a q k ^ 2 - polyWeight a q (k - 1) ^ 2) / polyWeight a q k)
        atTop (𝓝 1) := by
      have hsub : Tendsto
          (fun k ↦ (polyWeight a q k ^ 2 - polyWeight a q (k - 1) ^ 2) / polyWeight a q k)
          atTop (𝓝 0) := by
        have hdom : Tendsto (fun k : ℕ ↦ (2 * q * a) * (a * (k : ℝ) + 1) ^ (q - 1))
            atTop (𝓝 0) := by
          have hbase : Tendsto (fun k : ℕ ↦ a * (k : ℝ) + 1) atTop atTop :=
            Tendsto.atTop_add (tendsto_natCast_atTop_atTop.const_mul_atTop ha1) tendsto_const_nhds
          have hrpow : Tendsto (fun k : ℕ ↦ (a * (k : ℝ) + 1) ^ (q - 1)) atTop (𝓝 0) :=
            ((tendsto_rpow_neg_atTop (sub_pos.2 hq2)).comp hbase).congr fun k ↦ by
              dsimp only [Function.comp_def]
              rw [neg_sub]
          simpa using hrpow.const_mul (2 * q * a)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with k hk
          have hlt := (ht.2 k hk).1
          have hprev_nn : 0 ≤ polyWeight a q (k - 1) := (ht.pos (k - 1)).le
          exact div_nonneg (by nlinarith) (ht.pos k).le
        · filter_upwards [eventually_ge_atTop 1] with k hk
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
          have hprev_eq : a * ((k - 1 : ℕ) : ℝ) + 1 = a * (k : ℝ) + 1 - a := by
            rw [Nat.cast_sub hk, Nat.cast_one]
            ring
          have hprev_pos : 0 < a * ((k - 1 : ℕ) : ℝ) + 1 := by positivity
          set u : ℝ := a * (k : ℝ) + 1 - a
          set v : ℝ := a * (k : ℝ) + 1
          have hu_pos : 0 < u := by dsimp only [u]; linarith
          have hv_pos : 0 < v := by dsimp only [v]; positivity
          have huv : u < v := by dsimp only [u, v]; linarith
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ z ^ (2 * q))
            (fun z ↦ 2 * q * z ^ (2 * q - 1)) huv
            (fun z hz ↦ (Real.continuousAt_rpow_const z (2 * q)
              (Or.inl (hu_pos.trans_le hz.1).ne')).continuousWithinAt)
            (fun z hz ↦ by
              simpa using Real.hasDerivAt_rpow_const (p := 2 * q) (Or.inl (hu_pos.trans hz.1).ne'))
          have hv_sub_u : v - u = a := by dsimp only [u, v]; ring
          have hpow_ξ : ξ ^ (2 * q - 1) ≤ v ^ (2 * q - 1) :=
            Real.rpow_le_rpow (hu_pos.trans hξ.1).le hξ.2.le (by linarith)
          have hdiff_le : v ^ (2 * q) - u ^ (2 * q) ≤ 2 * q * a * v ^ (2 * q - 1) := by
            have h1 : v ^ (2 * q) - u ^ (2 * q) = 2 * q * ξ ^ (2 * q - 1) * a := by
              rw [hv_sub_u] at hslope
              exact (div_eq_iff ha1.ne').1 hslope.symm
            calc v ^ (2 * q) - u ^ (2 * q) = 2 * q * ξ ^ (2 * q - 1) * a := h1
              _ ≤ 2 * q * v ^ (2 * q - 1) * a := by gcongr
              _ = 2 * q * a * v ^ (2 * q - 1) := by ring
          have hsq_curr : polyWeight a q k ^ 2 = v ^ (2 * q) := by
            rw [polyWeight_def, ← Real.rpow_natCast ((a * (k : ℝ) + 1) ^ q) 2,
              ← Real.rpow_mul hv_pos.le]
            simp only [Nat.cast_ofNat, mul_comm q 2]
          have hsq_prev : polyWeight a q (k - 1) ^ 2 = u ^ (2 * q) := by
            rw [polyWeight_def, hprev_eq, ← Real.rpow_natCast (u ^ q) 2, ← Real.rpow_mul hu_pos.le]
            simp only [Nat.cast_ofNat, mul_comm q 2]
          rw [hsq_curr, hsq_prev, polyWeight_def]
          change (v ^ (2 * q) - u ^ (2 * q)) / v ^ q ≤ (2 * q * a) * v ^ (q - 1)
          calc (v ^ (2 * q) - u ^ (2 * q)) / v ^ q
              ≤ (2 * q * a * v ^ (2 * q - 1)) / v ^ q := by gcongr
            _ = (2 * q * a) * v ^ (q - 1) := by
                have hsplit : v ^ (2 * q - 1) = v ^ (q - 1) * v ^ q := by
                  rw [← Real.rpow_add hv_pos]
                  congr 1
                  ring
                rw [hsplit]
                have hvq_ne : v ^ q ≠ 0 := (Real.rpow_pos_of_pos hv_pos q).ne'
                field_simp
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hne := ht.ne_zero k
    field_simp
    ring
  rw [hlim.liminf_eq]
  exact zero_lt_one

private lemma polyWeight_sq_mul_polyTikhonov_mono {a q c p : ℝ} (ha1 : 0 < a) (hc : 0 < c)
    (hp2 : p < 2 * q) :
    ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k, k₁ ≤ k →
      polyWeight a q (k - 1) ^ 2 * polyTikhonov c p (k - 1) ≤
        polyWeight a q k ^ 2 * polyTikhonov c p k := by
  have hd_pos : 0 < a * (2 * q - p) := mul_pos ha1 (sub_pos.2 hp2)
  set x₀ : ℝ := max 1 (p / (a * (2 * q - p)))
  have hx₀_ge1 : 1 ≤ x₀ := le_max_left _ _
  have hx₀_pos : 0 < x₀ := zero_lt_one.trans_le hx₀_ge1
  set φ : ℝ → ℝ := fun x ↦ c * (a * x + 1) ^ (2 * q) * x ^ (-p)
  set φ' : ℝ → ℝ := fun x ↦
    c * (a * x + 1) ^ (2 * q - 1) * x ^ (-p - 1) * (a * (2 * q - p) * x - p)
  have hderiv : ∀ x : ℝ, x₀ ≤ x → HasDerivAt φ (φ' x) x := fun x hx ↦ by
    have hx_pos : 0 < x := hx₀_pos.trans_le hx
    have hax_pos : 0 < a * x + 1 := by positivity
    have hd1 : HasDerivAt (fun z : ℝ ↦ (a * z + 1) ^ (2 * q))
        (2 * q * (a * x + 1) ^ (2 * q - 1) * a) x := by
      have hlin : HasDerivAt (fun z : ℝ ↦ a * z + 1) a x := by
        simpa using ((hasDerivAt_id x).const_mul a).const_add 1
      change HasDerivAt ((fun w : ℝ ↦ w ^ (2 * q)) ∘ fun z : ℝ ↦ a * z + 1) _ x
      exact (Real.hasDerivAt_rpow_const (p := 2 * q) (Or.inl hax_pos.ne')).comp x hlin
    have hd2 : HasDerivAt (fun z : ℝ ↦ z ^ (-p)) (-p * x ^ (-p - 1)) x := by
      simpa using Real.hasDerivAt_rpow_const (p := -p) (Or.inl hx_pos.ne')
    have hmul := (hd1.const_mul c).mul hd2
    have heq : c * (2 * q * (a * x + 1) ^ (2 * q - 1) * a) * x ^ (-p) +
        c * (a * x + 1) ^ (2 * q) * (-p * x ^ (-p - 1)) = φ' x := by
      dsimp only [φ']
      have h1 : x ^ (-p) = x * x ^ (-p - 1) := by
        calc x ^ (-p) = x ^ ((1 : ℝ) + (-p - 1)) := by ring_nf
          _ = x ^ (1 : ℝ) * x ^ (-p - 1) := Real.rpow_add hx_pos 1 (-p - 1)
          _ = x * x ^ (-p - 1) := by rw [Real.rpow_one]
      have h2 : (a * x + 1) ^ (2 * q) = (a * x + 1) * (a * x + 1) ^ (2 * q - 1) := by
        calc (a * x + 1) ^ (2 * q) = (a * x + 1) ^ ((1 : ℝ) + (2 * q - 1)) := by ring_nf
          _ = (a * x + 1) ^ (1 : ℝ) * (a * x + 1) ^ (2 * q - 1) :=
              Real.rpow_add hax_pos 1 (2 * q - 1)
          _ = (a * x + 1) * (a * x + 1) ^ (2 * q - 1) := by rw [Real.rpow_one]
      rw [h1, h2]
      ring
    rwa [heq] at hmul
  refine ⟨Nat.ceil x₀ + 2, by omega, fun k hk ↦ ?_⟩
  have hk_prev1 : 1 ≤ k - 1 := by omega
  have hk1 : 1 ≤ k := by omega
  have hceil : x₀ ≤ (Nat.ceil x₀ : ℝ) := Nat.le_ceil x₀
  have hprev_ge : x₀ ≤ ((k - 1 : ℕ) : ℝ) := hceil.trans (Nat.cast_le.2 (by omega))
  have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := Nat.cast_lt.2 (by omega)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
    (fun x hx ↦ (hderiv x (hprev_ge.trans hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hderiv x (hprev_ge.trans hx.1.le))
  have hx_pos : 0 < ξ := hx₀_pos.trans (hprev_ge.trans_lt hξ.1)
  have hax_pos : 0 < a * ξ + 1 := by positivity
  have hξ_ge : p / (a * (2 * q - p)) ≤ ξ := (le_max_right 1 _).trans (hprev_ge.trans hξ.1.le)
  have hfac : 0 ≤ a * (2 * q - p) * ξ - p := by
    have hmul := (div_le_iff₀' hd_pos).1 hξ_ge
    linarith
  have hφ'_nn : 0 ≤ φ' ξ := by dsimp only [φ']; positivity
  have hsub_pos : 0 < (k : ℝ) - ((k - 1 : ℕ) : ℝ) := sub_pos.2 hlt
  have hφ_le : φ ((k - 1 : ℕ) : ℝ) ≤ φ (k : ℝ) := by
    have hmul : 0 ≤ φ' ξ * ((k : ℝ) - ((k - 1 : ℕ) : ℝ)) := mul_nonneg hφ'_nn hsub_pos.le
    rw [hslope, div_mul_cancel₀ _ hsub_pos.ne'] at hmul
    linarith
  rw [polyWeight_sq_mul_polyTikhonov ha1 hk_prev1, polyWeight_sq_mul_polyTikhonov ha1 hk1]
  exact hφ_le

private lemma tendsto_polyWeight_sq_mul_polyTikhonov {a q c p : ℝ} (ha1 : 0 < a) (hc : 0 < c)
    (hp1 : 0 < p) (hp2 : p < 2 * q) :
    Tendsto (fun k ↦ polyWeight a q k ^ 2 * polyTikhonov c p k) atTop atTop := by
  have hq_pos : 0 < q := by linarith
  have h1 : Tendsto (fun k : ℕ ↦ (c * a ^ (2 * q)) * (k : ℝ) ^ (2 * q - p)) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.2 hp2)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (mul_pos hc (Real.rpow_pos_of_pos ha1 (2 * q)))
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hak_nn : 0 ≤ a * (k : ℝ) := (mul_pos ha1 hk_pos).le
  rw [polyWeight_sq_mul_polyTikhonov ha1 hk]
  have hpow : (a * (k : ℝ)) ^ (2 * q) ≤ (a * (k : ℝ) + 1) ^ (2 * q) :=
    Real.rpow_le_rpow hak_nn (by linarith) (by positivity)
  have hsplit : (k : ℝ) ^ (2 * q - p) = (k : ℝ) ^ (2 * q) * (k : ℝ) ^ (-p) := by
    rw [← Real.rpow_add hk_pos, ← sub_eq_add_neg]
  calc (c * a ^ (2 * q)) * (k : ℝ) ^ (2 * q - p)
      = c * (a ^ (2 * q) * (k : ℝ) ^ (2 * q)) * (k : ℝ) ^ (-p) := by rw [hsplit]; ring
    _ = c * (a * (k : ℝ)) ^ (2 * q) * (k : ℝ) ^ (-p) := by rw [Real.mul_rpow ha1.le hk_pos.le]
    _ ≤ c * (a * (k : ℝ) + 1) ^ (2 * q) * (k : ℝ) ^ (-p) := by gcongr

private lemma tendsto_poly_diff_eps_zero {a q c p : ℝ} (hq1 : 1 / 2 ≤ q) (hq2 : q < 1)
    (ha1 : 0 < a) (hc : 0 < c) (hp1 : 0 < p) :
    Tendsto (fun k ↦ polyWeight a q k *
      (polyTikhonov c p k - polyTikhonov c p (k + 1)) / polyTikhonov c p k)
      atTop (𝓝 0) := by
  have hq_pos : 0 < q := by linarith
  have hdom : Tendsto (fun k : ℕ ↦ p * ((a + 1) * (k : ℝ)) ^ q * (k : ℝ) ^ (-1 : ℝ))
      atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ p * ((a + 1) * (k : ℝ)) ^ q * (k : ℝ) ^ (-1 : ℝ)) =ᶠ[atTop]
        (fun k : ℕ ↦ (p * (a + 1) ^ q) * (k : ℝ) ^ (q - 1)) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
      rw [Real.mul_rpow (by positivity) hk_pos.le]
      calc p * ((a + 1) ^ q * (k : ℝ) ^ q) * (k : ℝ) ^ (-1 : ℝ)
          = (p * (a + 1) ^ q) * ((k : ℝ) ^ q * (k : ℝ) ^ (-1 : ℝ)) := by ring
        _ = (p * (a + 1) ^ q) * (k : ℝ) ^ (q - 1) := by
          rw [← Real.rpow_add hk_pos, ← sub_eq_add_neg]
    have hlim0 : Tendsto (fun k : ℕ ↦ (p * (a + 1) ^ q) * (k : ℝ) ^ (q - 1)) atTop (𝓝 0) := by
      have hr : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (q - 1)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (sub_pos.2 hq2)).comp tendsto_natCast_atTop_atTop).congr
          fun k ↦ by dsimp only [Function.comp_def]; rw [neg_sub]
      simpa using hr.const_mul (p * (a + 1) ^ q)
    exact hlim0.congr' heq.symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hdiff_nn := sub_nonneg.2 (polyTikhonov_antitoneOn hc hp1
      (Set.mem_Ici.2 hk) (Set.mem_Ici.2 (by omega)) (Nat.le_succ k))
    have ht_nn : 0 ≤ polyWeight a q k := Real.rpow_nonneg (by positivity) q
    exact div_nonneg (mul_nonneg ht_nn hdiff_nn) (polyTikhonov_pos hc hk).le
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hk_ge1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    have hdiff_nn := sub_nonneg.2 (polyTikhonov_antitoneOn hc hp1
      (Set.mem_Ici.2 hk) (Set.mem_Ici.2 (by omega)) (Nat.le_succ k))
    have hdiff_le := polyTikhonov_sub_succ_le hc hp1 hk
    have ht_le : polyWeight a q k ≤ ((a + 1) * (k : ℝ)) ^ q := by
      rw [polyWeight_def]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hq_pos.le
    have hε_pos := polyTikhonov_pos (p := p) hc hk
    have hε_eq : polyTikhonov c p k = c * (k : ℝ) ^ (-p) := by
      rw [polyTikhonov_def, Real.rpow_neg hk_pos.le, div_eq_mul_inv]
    calc polyWeight a q k * (polyTikhonov c p k - polyTikhonov c p (k + 1)) /
            polyTikhonov c p k
        ≤ ((a + 1) * (k : ℝ)) ^ q * (c * p * (k : ℝ) ^ (-p - 1)) / (c * (k : ℝ) ^ (-p)) := by
          rw [← hε_eq]
          gcongr
      _ = p * ((a + 1) * (k : ℝ)) ^ q * (k : ℝ) ^ (-1 : ℝ) := by
          have hsplit : (k : ℝ) ^ (-p - 1) = (k : ℝ) ^ (-p) * (k : ℝ) ^ (-1 : ℝ) := by
            rw [← Real.rpow_add hk_pos, sub_eq_add_neg]
          rw [hsplit]
          have hc_ne : c ≠ 0 := hc.ne'
          have hkp_ne : (k : ℝ) ^ (-p) ≠ 0 := (Real.rpow_pos_of_pos hk_pos (-p)).ne'
          field_simp

end PolynomialEstimates

/-! ### Theorem 4: Strong convergence and rates for `(TIREPROG-p)` -/

section Theorem4

/-- **Theorem 4 (, `proxgradtikhonovnew1.tex:612-648`)**:
For `(TIREPROG-p)` with $t_k = (a k + 1)^q$, $\varepsilon_k = c / k^p$, $1/2 \le q < 1$,
$0 < a \le 1/(2q)$, $c > 0$, $0 < p < 2q$, and stepsize $0 < s < 1/L$:
1. $(x_k)$ converges strongly to the minimal-norm minimizer $x^*$;
2. $\|x_k - y_k\| = o(\sqrt{\varepsilon_k})$;
3. $(y_k)$ converges strongly to $x^*$;
4. $F_k(x_k) - F_k(\bar{x}_k) = o(k^{-p})$;
5. $(f + g)(x_k) - \min(f + g) = \mathcal{O}(k^{-p})$;
6. $\|x_k - x_{k-1}\| = o(k^{-p/2})$;
7. there exists $u_k \in \partial f(x_k) + \nabla g(x_k)$ with $\|u_k\| = o(k^{-p/2})$. -/
theorem polynomial_strong_convergence_and_rates {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H}
    {L a q c p s : ℝ} {x y : ℕ → H}
    (hprob : IsCompositeConvexProblem f g gradG L)
    (hq1 : 1 / 2 ≤ q) (hq2 : q < 1) (ha1 : 0 < a) (ha2 : a ≤ 1 / (2 * q))
    (hc : 0 < c) (hp1 : 0 < p) (hp2 : p < 2 * q) (hs0 : 0 < s) (hsL : s * L < 1)
    (hseq : IsTireprogSeq (polyWeight a q) gradG f s (polyTikhonov c p) x y) :
    let xStar := minNormMinimizer g f
    let xBar := tikhonovMinimizer g f (polyTikhonov c p)
    Tendsto x atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ ‖x k - y k‖ / Real.sqrt (polyTikhonov c p k)) atTop (𝓝 0) ∧
      Tendsto y atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ (tikhonovObj g f (polyTikhonov c p) k (x k) -
        tikhonovObj g f (polyTikhonov c p) k (xBar k)) / ((k : ℝ) ^ (-p))) atTop (𝓝 0) ∧
      Asymptotics.IsBigO atTop
        (fun k ↦ TauCeti.compositeObj g f (x k) - TauCeti.compositeObj g f xStar)
        (fun k ↦ (k : ℝ) ^ (-p)) ∧
      Tendsto (fun k ↦ ‖x k - x (k - 1)‖ / ((k : ℝ) ^ (-p / 2))) atTop (𝓝 0) ∧
      ∃ k₁ : ℕ, ∃ u : ℕ → H,
        (∀ k, k₁ ≤ k → u k - gradG (x k) ∈ TauCeti.subdifferential (innerₗ H) f (x k)) ∧
        Tendsto (fun k ↦ ‖u k‖ / ((k : ℝ) ^ (-p / 2))) atTop (𝓝 0) := by
  dsimp only
  set t := polyWeight a q
  set ε := polyTikhonov c p
  have ht : IsConditionT t := isConditionT_polyWeight hq1 hq2.le ha1 ha2
  have hε_pos : ∀ k, 1 ≤ k → 0 < ε k := fun k hk ↦ polyTikhonov_pos hc hk
  have hε_anti : AntitoneOn ε (Set.Ici 1) := polyTikhonov_antitoneOn hc hp1
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_polyTikhonov_zero hp1
  obtain ⟨k₁, _, hmono_t2e⟩ := polyWeight_sq_mul_polyTikhonov_mono ha1 hc hp2
  have hL_nn : 0 ≤ L := hprob.2.2.2.2.1.nonneg
  have h1_sL : 0 < 1 - s * L := sub_pos.2 hsL
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.1
    ((by simpa using hε_lim.const_mul s : Tendsto (fun k ↦ s * ε k) atTop (𝓝 0)).eventually
      (gt_mem_nhds h1_sL))
  set k₀ : ℕ := max k₁ (max k₂ 2)
  have hk₀_ge1 : 1 ≤ k₀ := by omega
  have hsLk₀ : s ≤ 1 / (L + ε k₀) := by
    have hLk₀ : 0 < L + ε k₀ := add_pos_of_nonneg_of_pos hL_nn (hε_pos k₀ hk₀_ge1)
    rw [le_div_iff₀ hLk₀]
    have hbound : s * ε k₀ < 1 - s * L := hk₂ k₀ (le_trans (le_max_left _ _) (le_max_right _ _))
    linarith [show s * (L + ε k₀) = s * L + s * ε k₀ by ring]
  obtain ⟨_, hF_rate, hcomp_bigO, hx_lim, hvel_rate, hxy_rate, hy_lim, u, hu_sub, hu_rate⟩ :=
    strong_convergence_and_rates hprob ht hseq hs0 hε_pos hε_anti hε_lim hk₀_ge1 hsLk₀
      (polyWeight_liminf_pos hq1 hq2 ha1 ha2)
      (fun k hk ↦ hmono_t2e k (by omega))
      (tendsto_polyWeight_sq_mul_polyTikhonov ha1 hc hp1 hp2)
      (tendsto_poly_diff_eps_zero hq1 hq2 ha1 hc hp1)
  set xStar := minNormMinimizer g f
  set xBar := tikhonovMinimizer g f ε
  have hεk_val : ∀ k : ℕ, 1 ≤ k → ε k = c * (k : ℝ) ^ (-p) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    dsimp only [ε]
    rw [polyTikhonov_def, Real.rpow_neg hk_pos.le, div_eq_mul_inv]
  have hF_orig : Tendsto (fun k ↦ (tikhonovObj g f (polyTikhonov c p) k (x k) -
      tikhonovObj g f (polyTikhonov c p) k (xBar k)) / ((k : ℝ) ^ (-p))) atTop (𝓝 0) := by
    refine (by simpa using hF_rate.const_mul c : Tendsto (fun k ↦ c *
      ((tikhonovObj g f ε k (x k) - tikhonovObj g f ε k (xBar k)) / ε k)) atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hc_ne : c ≠ 0 := hc.ne'
    have hkp_ne : (k : ℝ) ^ (-p) ≠ 0 := (Real.rpow_pos_of_pos hk_pos (-p)).ne'
    change c * ((tikhonovObj g f ε k (x k) - tikhonovObj g f ε k (xBar k)) / ε k) =
      (tikhonovObj g f ε k (x k) - tikhonovObj g f ε k (xBar k)) / ((k : ℝ) ^ (-p))
    rw [hεk_val k hk]
    field_simp
  have hcomp_orig : Asymptotics.IsBigO atTop
      (fun k ↦ TauCeti.compositeObj g f (x k) - TauCeti.compositeObj g f xStar)
      (fun k ↦ (k : ℝ) ^ (-p)) := by
    refine hcomp_bigO.trans (Asymptotics.isBigO_iff.2 ⟨c, ?_⟩)
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    rw [hεk_val k hk, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hsqrt_eps : ∀ k : ℕ, 1 ≤ k →
      Real.sqrt (ε k) = Real.sqrt c * (k : ℝ) ^ (-p / 2) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hpow_sq : ((k : ℝ) ^ (-p / 2)) ^ 2 = (k : ℝ) ^ (-p) := by
      calc ((k : ℝ) ^ (-p / 2)) ^ 2 = ((k : ℝ) ^ (-p / 2)) ^ (2 : ℝ) := by norm_cast
        _ = (k : ℝ) ^ ((-p / 2) * 2) := (Real.rpow_mul hk_pos.le _ _).symm
        _ = (k : ℝ) ^ (-p) := by congr 1; ring
    have hεk_sq : ε k = c * ((k : ℝ) ^ (-p / 2)) ^ 2 := by
      rw [hpow_sq, hεk_val k hk]
    rw [hεk_sq, Real.sqrt_mul hc.le, Real.sqrt_sq (Real.rpow_nonneg hk_pos.le _)]
  have hvel_orig : Tendsto (fun k ↦ ‖x k - x (k - 1)‖ / ((k : ℝ) ^ (-p / 2))) atTop (𝓝 0) := by
    refine (by simpa using hvel_rate.const_mul (Real.sqrt c) :
      Tendsto (fun k ↦ Real.sqrt c * (‖x k - x (k - 1)‖ / Real.sqrt (ε k))) atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    rw [hsqrt_eps k hk]
    have hsc_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
    have hkp_ne : (k : ℝ) ^ (-p / 2) ≠ 0 := (Real.rpow_pos_of_pos hk_pos (-p / 2)).ne'
    field_simp
  have hu_orig : Tendsto (fun k ↦ ‖u k‖ / ((k : ℝ) ^ (-p / 2))) atTop (𝓝 0) := by
    refine (by simpa using hu_rate.const_mul (Real.sqrt c) :
      Tendsto (fun k ↦ Real.sqrt c * (‖u k‖ / Real.sqrt (ε k))) atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    rw [hsqrt_eps k hk]
    have hsc_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
    have hkp_ne : (k : ℝ) ^ (-p / 2) ≠ 0 := (Real.rpow_pos_of_pos hk_pos (-p / 2)).ne'
    field_simp
  exact ⟨hx_lim, hxy_rate, hy_lim, hF_orig, hcomp_orig, hvel_orig, ⟨k₀ + 1, u, hu_sub, hu_orig⟩⟩

end Theorem4

/-! ### Theorem 5: Fast objective rates for `(TIREPROG-p)` -/

section Theorem5

private lemma tendsto_piSeq_atTop_of_rpow_le_alphaSeq {t : ℕ → ℝ} (ht : IsConditionT t)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {C q : ℝ} (hC : 0 < C) (hq : q ≤ 1)
    (hα_ge : ∀ᶠ k : ℕ in atTop, C * (k : ℝ) ^ (-q) ≤ alphaSeq t k) :
    Tendsto (piSeq t k₀) atTop atTop := by
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 hα_ge
  set K : ℕ := max k₀ K₁
  have hsum_inv_top : Tendsto (fun n ↦ ∑ i ∈ Finset.Icc K n, (i : ℝ)⁻¹) atTop atTop := by
    have hnot_sum : ¬ Summable (fun i : ℕ ↦ (i : ℝ)⁻¹) := Real.not_summable_natCast_inv
    rw [not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ ↦ inv_nonneg.2 (Nat.cast_nonneg _))]
      at hnot_sum
    have hdiff := (hnot_sum.comp (tendsto_add_atTop_nat 1)).atTop_add
      (tendsto_const_nhds (x := -(∑ i ∈ Finset.range K, (i : ℝ)⁻¹)))
    refine hdiff.congr' ?_
    filter_upwards [eventually_ge_atTop K] with n hn
    dsimp only [Function.comp_def]
    have hdecomp : Finset.range (n + 1) = Finset.range K ∪ Finset.Icc K n := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range K) (Finset.Icc K n) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [Finset.mem_range, Finset.mem_Icc] at hi1 hi2; omega
    rw [hdecomp, Finset.sum_union hdisj]; ring
  have hsum_α_top : Tendsto (fun n ↦ ∑ i ∈ Finset.Icc k₀ n, alphaSeq t i) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hsum_inv_top.const_mul_atTop hC)
    filter_upwards [eventually_ge_atTop K] with n hn
    calc C * ∑ i ∈ Finset.Icc K n, (i : ℝ)⁻¹
        = ∑ i ∈ Finset.Icc K n, C * (i : ℝ)⁻¹ := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.Icc K n, alphaSeq t i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_geK : K ≤ i := (Finset.mem_Icc.1 hi).1
          have hi_ge1 : (1 : ℝ) ≤ i :=
            Nat.one_le_cast.2 (hk₀.trans ((le_max_left _ _).trans hi_geK))
          have hinv_le : (i : ℝ)⁻¹ ≤ (i : ℝ) ^ (-q) := by
            rw [← Real.rpow_neg_one (i : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le hi_ge1 (by linarith)
          exact (mul_le_mul_of_nonneg_left hinv_le hC.le).trans
            (hK₁ i ((le_max_right k₀ K₁).trans hi_geK))
      _ ≤ ∑ i ∈ Finset.Icc k₀ n, alphaSeq t i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (le_max_left _ _) le_rfl)
            fun i hi _ ↦ (ht.alphaSeq_pos (hk₀.trans (Finset.mem_Icc.1 hi).1)).le
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_exp_atTop.comp hsum_α_top)
  filter_upwards [eventually_ge_atTop k₀] with n hn
  have hprod_pos : 0 < ∏ i ∈ Finset.Icc k₀ n, (1 - alphaSeq t i) :=
    Finset.prod_pos fun i hi ↦ by linarith [ht.alphaSeq_lt_one (hk₀.trans (Finset.mem_Icc.1 hi).1)]
  have hprod_le : ∏ i ∈ Finset.Icc k₀ n, (1 - alphaSeq t i) ≤
      Real.exp (-∑ i ∈ Finset.Icc k₀ n, alphaSeq t i) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀
      (fun i hi ↦ by linarith [ht.alphaSeq_lt_one (hk₀.trans (Finset.mem_Icc.1 hi).1)])
      (fun i _ ↦ Real.one_sub_le_exp_neg _)
  rw [piSeq_def]
  calc Real.exp (∑ i ∈ Finset.Icc k₀ n, alphaSeq t i)
      = (Real.exp (-∑ i ∈ Finset.Icc k₀ n, alphaSeq t i))⁻¹ := by rw [Real.exp_neg, inv_inv]
    _ ≤ (∏ i ∈ Finset.Icc k₀ n, (1 - alphaSeq t i))⁻¹ := inv_anti₀ hprod_pos hprod_le

private lemma alphaSeq_polyWeight_bounds_of_lt_one {a q : ℝ} (hq1 : 1 / 2 ≤ q) (hq2 : q < 1)
    (ha1 : 0 < a) (ha2 : a ≤ 1 / (2 * q)) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ k : ℕ in atTop,
      C₁ * (k : ℝ) ^ (-q) ≤ alphaSeq (polyWeight a q) k ∧
        alphaSeq (polyWeight a q) k ≤ C₂ * (k : ℝ) ^ (-q) := by
  have hq_pos : 0 < q := by linarith
  have hbase : Tendsto (fun k : ℕ ↦ a * (k : ℝ) + 1) atTop atTop :=
    Tendsto.atTop_add (tendsto_natCast_atTop_atTop.const_mul_atTop ha1) tendsto_const_nhds
  have hlim_q1 : Tendsto (fun k : ℕ ↦ (a * (k : ℝ) + 1) ^ (q - 1)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (sub_pos.2 hq2)).comp hbase).congr fun k ↦ by
      dsimp only [Function.comp_def]; rw [neg_sub]
  refine ⟨(1 / 2) * a ^ q / (a + 1) ^ (2 * q), by positivity,
    (a + 1) ^ q / (a / 2) ^ (2 * q), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2,
    hlim_q1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk hv_q1
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hprev_eq : a * ((k - 1 : ℕ) : ℝ) + 1 = a * (k : ℝ) + 1 - a := by
    rw [Nat.cast_sub hk1, Nat.cast_one]; ring
  have hprev_pos : 0 < a * ((k - 1 : ℕ) : ℝ) + 1 := by positivity
  set u : ℝ := a * (k : ℝ) + 1 - a
  set v : ℝ := a * (k : ℝ) + 1
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hv_pos : 0 < v := by dsimp only [v]; positivity
  have huv : u < v := by dsimp only [u, v]; linarith
  have hu_ge : (a / 2) * (k : ℝ) ≤ u := by
    have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.2 hk; dsimp only [u]; nlinarith
  have hv_le : v ≤ (a + 1) * (k : ℝ) := by
    have hk1' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk1; dsimp only [v]; nlinarith
  have hsq_curr : polyWeight a q k ^ 2 = v ^ (2 * q) := by
    rw [polyWeight_def, ← Real.rpow_natCast ((a * (k : ℝ) + 1) ^ q) 2, ← Real.rpow_mul hv_pos.le]
    simp only [Nat.cast_ofNat, mul_comm q 2]
  have hsq_prev : polyWeight a q (k - 1) ^ 2 = u ^ (2 * q) := by
    rw [polyWeight_def, hprev_eq, ← Real.rpow_natCast (u ^ q) 2, ← Real.rpow_mul hu_pos.le]
    simp only [Nat.cast_ofNat, mul_comm q 2]
  have hα_eq : alphaSeq (polyWeight a q) k = (u ^ (2 * q) - v ^ (2 * q) + v ^ q) / u ^ (2 * q) := by
    rw [alphaSeq_def, hsq_curr, hsq_prev, polyWeight_def]
    change (-v ^ (2 * q) + v ^ q + u ^ (2 * q)) / u ^ (2 * q) = _
    ring
  have hk_split : (k : ℝ) ^ (2 * q) = ((k : ℝ) ^ q) ^ 2 := by
    rw [← Real.rpow_natCast ((k : ℝ) ^ q) 2, ← Real.rpow_mul hk_pos.le]
    simp only [Nat.cast_ofNat, mul_comm q 2]
  have hkq_ne : (k : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos hk_pos q).ne'
  refine ⟨?_, ?_⟩
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ z ^ (2 * q))
      (fun z ↦ 2 * q * z ^ (2 * q - 1)) huv
      (fun z hz ↦ (Real.continuousAt_rpow_const z (2 * q)
        (Or.inl (hu_pos.trans_le hz.1).ne')).continuousWithinAt)
      (fun z hz ↦ by
        simpa using Real.hasDerivAt_rpow_const (p := 2 * q) (Or.inl (hu_pos.trans hz.1).ne'))
    have hv_sub_u : v - u = a := by dsimp only [u, v]; ring
    have haq2_le : 2 * q * a ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left ha2 (by positivity : 0 ≤ 2 * q)
      rwa [mul_one_div_cancel (by positivity : 2 * q ≠ 0)] at hmul
    have hdiff_le : v ^ (2 * q) - u ^ (2 * q) ≤ v ^ (2 * q - 1) := by
      have h1 : v ^ (2 * q) - u ^ (2 * q) = 2 * q * ξ ^ (2 * q - 1) * a := by
        rw [hv_sub_u] at hslope; exact (div_eq_iff ha1.ne').1 hslope.symm
      calc v ^ (2 * q) - u ^ (2 * q) = (2 * q * a) * ξ ^ (2 * q - 1) := by linarith
        _ ≤ 1 * v ^ (2 * q - 1) := mul_le_mul haq2_le
            (Real.rpow_le_rpow (hu_pos.trans hξ.1).le hξ.2.le (by linarith))
            (Real.rpow_nonneg (hu_pos.trans hξ.1).le _) zero_le_one
        _ = v ^ (2 * q - 1) := one_mul _
    have hv_pow_split : v ^ (2 * q - 1) = v ^ (q - 1) * v ^ q := by
      rw [← Real.rpow_add hv_pos]; congr 1; ring
    have hnum_ge : (1 / 2) * (a * (k : ℝ)) ^ q ≤ u ^ (2 * q) - v ^ (2 * q) + v ^ q := by
      have hvq_ge : (a * (k : ℝ)) ^ q ≤ v ^ q :=
        Real.rpow_le_rpow (by positivity) (by dsimp only [v]; linarith) hq_pos.le
      have h1 : (1 / 2) * v ^ q ≤ v ^ q - v ^ (2 * q - 1) := by
        rw [hv_pow_split]; nlinarith [Real.rpow_pos_of_pos hv_pos q]
      linarith
    have hden_le : u ^ (2 * q) ≤ ((a + 1) * (k : ℝ)) ^ (2 * q) :=
      Real.rpow_le_rpow hu_pos.le (huv.le.trans hv_le) (mul_pos (by norm_num) hq_pos).le
    have hnum_nn : 0 ≤ (1 / 2) * (a * (k : ℝ)) ^ q := by positivity
    rw [hα_eq]
    calc (1 / 2) * a ^ q / (a + 1) ^ (2 * q) * (k : ℝ) ^ (-q)
        = ((1 / 2) * (a * (k : ℝ)) ^ q) / ((a + 1) * (k : ℝ)) ^ (2 * q) := by
          rw [Real.mul_rpow ha1.le hk_pos.le, Real.mul_rpow (by positivity) hk_pos.le,
            Real.rpow_neg hk_pos.le, hk_split]; field_simp
      _ ≤ ((1 / 2) * (a * (k : ℝ)) ^ q) / u ^ (2 * q) :=
          div_le_div_of_nonneg_left hnum_nn (Real.rpow_pos_of_pos hu_pos _) hden_le
      _ ≤ (u ^ (2 * q) - v ^ (2 * q) + v ^ q) / u ^ (2 * q) :=
          div_le_div_of_nonneg_right hnum_ge (Real.rpow_nonneg hu_pos.le _)
  · have hnum_le : u ^ (2 * q) - v ^ (2 * q) + v ^ q ≤ ((a + 1) * (k : ℝ)) ^ q := by
      have huv_pow : u ^ (2 * q) ≤ v ^ (2 * q) :=
        Real.rpow_le_rpow hu_pos.le huv.le (by positivity)
      have hvq_le := Real.rpow_le_rpow hv_pos.le hv_le hq_pos.le
      linarith
    have hden_ge : ((a / 2) * (k : ℝ)) ^ (2 * q) ≤ u ^ (2 * q) :=
      Real.rpow_le_rpow (by positivity) hu_ge (mul_pos (by norm_num) hq_pos).le
    rw [hα_eq]
    calc (u ^ (2 * q) - v ^ (2 * q) + v ^ q) / u ^ (2 * q)
        ≤ ((a + 1) * (k : ℝ)) ^ q / u ^ (2 * q) :=
          div_le_div_of_nonneg_right hnum_le (Real.rpow_nonneg hu_pos.le _)
      _ ≤ ((a + 1) * (k : ℝ)) ^ q / ((a / 2) * (k : ℝ)) ^ (2 * q) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) q)
            (Real.rpow_pos_of_pos (by positivity) (2 * q)) hden_ge
      _ = (a + 1) ^ q / (a / 2) ^ (2 * q) * (k : ℝ) ^ (-q) := by
          rw [Real.mul_rpow (by positivity) hk_pos.le, Real.mul_rpow (by positivity) hk_pos.le,
            Real.rpow_neg hk_pos.le, hk_split]; field_simp

private lemma alphaSeq_polyWeight_one_eq (a : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    alphaSeq (polyWeight a 1) k =
      ((a - 2 * a ^ 2) * (k : ℝ) + (a - 1) ^ 2) / (a * (k : ℝ) + 1 - a) ^ 2 := by
  have ht_curr : polyWeight a 1 k = a * (k : ℝ) + 1 := by simp [polyWeight_def]
  have ht_prev : polyWeight a 1 (k - 1) = a * (k : ℝ) + 1 - a := by
    simp only [polyWeight_def, Real.rpow_one, Nat.cast_sub hk, Nat.cast_one]; ring
  rw [alphaSeq_def, ht_curr, ht_prev]; ring

private lemma alphaSeq_polyWeight_one_bounds_of_lt_half {a : ℝ} (ha1 : 0 < a) (ha2 : a < 1 / 2) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ k : ℕ in atTop,
      C₁ * (k : ℝ) ^ (-1 : ℝ) ≤ alphaSeq (polyWeight a 1) k ∧
        alphaSeq (polyWeight a 1) k ≤ C₂ * (k : ℝ) ^ (-1 : ℝ) := by
  have hc_pos : 0 < a - 2 * a ^ 2 := by nlinarith
  refine ⟨(a - 2 * a ^ 2) / (a + 1) ^ 2, by positivity,
    (a - 2 * a ^ 2 + (a - 1) ^ 2) / (a / 2) ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hk_ge1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk1
  have hk_ge2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.2 hk
  have hden1_pos : 0 < a * (k : ℝ) + 1 - a := by nlinarith
  have hden2_pos : 0 < (a / 2) * (k : ℝ) := by positivity
  have hden3_pos : 0 < (a + 1) * (k : ℝ) := by positivity
  have hden_ge : (a / 2) * (k : ℝ) ≤ a * (k : ℝ) + 1 - a := by nlinarith
  have hden_le : a * (k : ℝ) + 1 - a ≤ (a + 1) * (k : ℝ) := by nlinarith
  rw [alphaSeq_polyWeight_one_eq a hk1, Real.rpow_neg_one]
  refine ⟨?_, ?_⟩
  · calc (a - 2 * a ^ 2) / (a + 1) ^ 2 * (k : ℝ)⁻¹
        = ((a - 2 * a ^ 2) * (k : ℝ)) / ((a + 1) * (k : ℝ)) ^ 2 := by
          have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'; field_simp
      _ ≤ ((a - 2 * a ^ 2) * (k : ℝ) + (a - 1) ^ 2) / (a * (k : ℝ) + 1 - a) ^ 2 :=
          div_le_div₀ (by positivity) (by linarith [sq_nonneg (a - 1)]) (by positivity)
            (sq_le_sq.mpr (by rw [abs_of_pos hden1_pos, abs_of_pos hden3_pos]; exact hden_le))
  · calc ((a - 2 * a ^ 2) * (k : ℝ) + (a - 1) ^ 2) / (a * (k : ℝ) + 1 - a) ^ 2
        ≤ ((a - 2 * a ^ 2 + (a - 1) ^ 2) * (k : ℝ)) / ((a / 2) * (k : ℝ)) ^ 2 :=
          div_le_div₀ (by positivity) (by nlinarith [sq_nonneg (a - 1)]) (by positivity)
            (sq_le_sq.mpr (by rw [abs_of_pos hden2_pos, abs_of_pos hden1_pos]; exact hden_ge))
      _ = (a - 2 * a ^ 2 + (a - 1) ^ 2) / (a / 2) ^ 2 * (k : ℝ)⁻¹ := by
          have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'; field_simp

private lemma piSeq_polyWeight_half_one_bddAbove {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    BddAbove (Set.range (piSeq (polyWeight (1 / 2) 1) k₀)) := by
  have hk₀_pos : (0 : ℝ) < k₀ := Nat.cast_pos.2 (by omega)
  have hstep_val : ∀ i : ℕ, 1 ≤ i →
      1 - alphaSeq (polyWeight (1 / 2) 1) i =
        ((i : ℝ) * ((i : ℝ) + 2)) / ((i : ℝ) + 1) ^ 2 := fun i hi ↦ by
    have hi_pos : (0 : ℝ) < i := Nat.cast_pos.2 (by omega)
    have hden_eq : (1 / 2 * (i : ℝ) + 1 - 1 / 2) ^ 2 = ((i : ℝ) + 1) ^ 2 / 4 := by ring
    have hnum_eq : (1 / 2 - 2 * (1 / 2 : ℝ) ^ 2) * (i : ℝ) + (1 / 2 - 1 : ℝ) ^ 2 = 1 / 4 := by ring
    rw [alphaSeq_polyWeight_one_eq (1 / 2) hi, hden_eq, hnum_eq]
    have hi1_ne : (i : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hprod_eq : ∀ n : ℕ, k₀ ≤ n →
      ∏ i ∈ Finset.Icc k₀ n, (1 - alphaSeq (polyWeight (1 / 2) 1) i) =
        ((k₀ : ℝ) / ((k₀ : ℝ) + 1)) * (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.prod_singleton]
      rw [hstep_val k₀ hk₀]
      have hk₀_ne : (k₀ : ℝ) ≠ 0 := hk₀_pos.ne'
      have hk₀1_ne : (k₀ : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    | succ m hm ih =>
      have hsucc_eq : Finset.Icc k₀ (m + 1) = insert (m + 1) (Finset.Icc k₀ m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsucc_eq, Finset.prod_insert (by simp), ih, hstep_val (m + 1) (by omega),
        Nat.cast_add, Nat.cast_one]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
  refine ⟨((k₀ : ℝ) + 1) / (k₀ : ℝ), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : k₀ ≤ n
  · rw [piSeq_def, hprod_eq n hn, mul_inv, inv_div, inv_div]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hfrac_le : ((n : ℝ) + 1) / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc (((k₀ : ℝ) + 1) / (k₀ : ℝ)) * (((n : ℝ) + 1) / ((n : ℝ) + 2))
        ≤ (((k₀ : ℝ) + 1) / (k₀ : ℝ)) * 1 := by gcongr
      _ = ((k₀ : ℝ) + 1) / (k₀ : ℝ) := mul_one _
  · rw [piSeq_def, Finset.Icc_eq_empty (by omega), Finset.prod_empty, inv_one, one_le_div hk₀_pos]
    linarith

private lemma poly_t2_diff_eps_isBigO {a q c p : ℝ} (hq : 0 < q) (ha1 : 0 < a) (hc : 0 < c)
    (hp1 : 0 < p) :
    Asymptotics.IsBigO atTop
      (fun k ↦ polyWeight a q k ^ 2 *
        (polyTikhonov c p k - polyTikhonov c p (k + 1)))
      (fun k ↦ (k : ℝ) ^ (2 * q - p - 1)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨c * p * (a + 1) ^ (2 * q), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hdiff_nn := sub_nonneg.2 (polyTikhonov_antitoneOn hc hp1
    (Set.mem_Ici.2 hk) (Set.mem_Ici.2 (by omega)) (Nat.le_succ k))
  have hdiff_le := polyTikhonov_sub_succ_le hc hp1 hk
  have hbase_pos : 0 < a * (k : ℝ) + 1 := by positivity
  have ht2_eq : polyWeight a q k ^ 2 = (a * (k : ℝ) + 1) ^ (2 * q) := by
    rw [polyWeight_def, ← Real.rpow_natCast ((a * (k : ℝ) + 1) ^ q) 2, ← Real.rpow_mul hbase_pos.le]
    simp only [Nat.cast_ofNat, mul_comm q 2]
  have hk_ge1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have ht2_le : polyWeight a q k ^ 2 ≤ ((a + 1) * (k : ℝ)) ^ (2 * q) := by
    rw [ht2_eq]; exact Real.rpow_le_rpow hbase_pos.le (by linarith) (by positivity)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hdiff_nn),
    Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _)]
  calc polyWeight a q k ^ 2 * (polyTikhonov c p k - polyTikhonov c p (k + 1))
      ≤ ((a + 1) * (k : ℝ)) ^ (2 * q) * (c * p * (k : ℝ) ^ (-p - 1)) := by gcongr
    _ = c * p * (a + 1) ^ (2 * q) * (k : ℝ) ^ (2 * q - p - 1) := by
        rw [Real.mul_rpow (by positivity) hk_pos.le]
        have hsplit : (k : ℝ) ^ (2 * q) * (k : ℝ) ^ (-p - 1) = (k : ℝ) ^ (2 * q - p - 1) := by
          rw [← Real.rpow_add hk_pos]; congr 1; ring
        calc ((a + 1) ^ (2 * q) * (k : ℝ) ^ (2 * q)) * (c * p * (k : ℝ) ^ (-p - 1))
            = c * p * (a + 1) ^ (2 * q) * ((k : ℝ) ^ (2 * q) * (k : ℝ) ^ (-p - 1)) := by ring
          _ = c * p * (a + 1) ^ (2 * q) * (k : ℝ) ^ (2 * q - p - 1) := by rw [hsplit]

private lemma poly_t_eps_isBigO {a q c p : ℝ} (hq : 0 < q) (ha1 : 0 < a) (hc : 0 < c) :
    Asymptotics.IsBigO atTop (fun k ↦ polyWeight a q k * polyTikhonov c p k)
      (fun k ↦ (k : ℝ) ^ (q - p)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨c * (a + 1) ^ q, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hk_ge1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hε_pos := polyTikhonov_pos (p := p) hc hk
  have ht_le : polyWeight a q k ≤ ((a + 1) * (k : ℝ)) ^ q := by
    rw [polyWeight_def]; exact Real.rpow_le_rpow (by positivity) (by linarith) hq.le
  have hε_eq : polyTikhonov c p k = c * (k : ℝ) ^ (-p) := by
    rw [polyTikhonov_def, Real.rpow_neg hk_pos.le, div_eq_mul_inv]
  have ht_nn : 0 ≤ polyWeight a q k := by
    rw [polyWeight_def]; exact Real.rpow_nonneg (by positivity) q
  rw [Real.norm_of_nonneg (mul_nonneg ht_nn hε_pos.le),
    Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _), hε_eq]
  calc polyWeight a q k * (c * (k : ℝ) ^ (-p))
      ≤ ((a + 1) * (k : ℝ)) ^ q * (c * (k : ℝ) ^ (-p)) := by gcongr
    _ = c * (a + 1) ^ q * (k : ℝ) ^ (q - p) := by
        rw [Real.mul_rpow (by positivity) hk_pos.le]
        have hsplit : (k : ℝ) ^ q * (k : ℝ) ^ (-p) = (k : ℝ) ^ (q - p) := by
          rw [← Real.rpow_add hk_pos, ← sub_eq_add_neg]
        calc ((a + 1) ^ q * (k : ℝ) ^ q) * (c * (k : ℝ) ^ (-p))
            = c * (a + 1) ^ q * ((k : ℝ) ^ q * (k : ℝ) ^ (-p)) := by ring
          _ = c * (a + 1) ^ q * (k : ℝ) ^ (q - p) := by rw [hsplit]

private lemma rpow_isBigO_of_le {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    Asymptotics.IsBigO atTop (fun k : ℕ ↦ (k : ℝ) ^ r₁) (fun k : ℕ ↦ (k : ℝ) ^ r₂) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hk) h

private lemma isBigO_of_rpow_le_eventually {u : ℕ → ℝ} {C r : ℝ} (hC : 0 < C)
    (hu_nn : ∀ᶠ k : ℕ in atTop, 0 ≤ u k)
    (hge : ∀ᶠ k : ℕ in atTop, C * (k : ℝ) ^ r ≤ u k) :
    Asymptotics.IsBigO atTop (fun k : ℕ ↦ (k : ℝ) ^ r) u := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C⁻¹, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hu_nn, hge] with k hk hunn hle
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _), Real.norm_of_nonneg hunn,
    inv_mul_eq_div, le_div_iff₀' hC]
  exact hle

private lemma summable_of_isBigO_rpow_lt_neg_one {u : ℕ → ℝ} {r : ℝ} (hr : r < -1)
    (hu_nn : ∀ k : ℕ, 1 ≤ k → 0 ≤ u k)
    (hO : Asymptotics.IsBigO atTop u (fun k : ℕ ↦ (k : ℝ) ^ r)) :
    Summable u := by
  have hp_gt1 : 1 < -r := by linarith
  have hsum_rpow : Summable (fun k : ℕ ↦ (k : ℝ) ^ r) :=
    ((Real.summable_nat_rpow_inv (p := -r)).2 hp_gt1).congr fun k ↦ by
      rw [← Real.rpow_neg (Nat.cast_nonneg k), neg_neg]
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.1 hO
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  rw [← summable_nat_add_iff (N + 1)]
  refine Summable.of_nonneg_of_le (fun m ↦ hu_nn (m + (N + 1)) (by omega)) (fun m ↦ ?_)
    ((summable_nat_add_iff (N + 1)).2 (hsum_rpow.mul_left (max C 0)))
  have h1 := hN (m + (N + 1)) (by omega)
  rw [Real.norm_of_nonneg (hu_nn _ (by omega)),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- **Theorem 5 (, `proxgradtikhonovnew1.tex:652-697`)**:
For `(TIREPROG-p)` with $t_k = (a k + 1)^q$, $\varepsilon_k = c / k^p$, $1/2 \le q \le 1$,
$0 < a \le 1/(2q)$, $c > 0$, $p \ge 2q$ (with $p > 2$ when $q = 1$ and $a = 1/2$), and stepsize
$0 < s < 1/L$, the composite objective values satisfy
$(f + g)(x_k) - \min(f + g) = \mathcal{O}(k^{-2q})$ as $k \to +\infty$. -/
theorem polynomial_fast_energy_rates {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H}
    {L a q c p s : ℝ} {x y : ℕ → H}
    (hprob : IsCompositeConvexProblem f g gradG L)
    (hq1 : 1 / 2 ≤ q) (hq2 : q ≤ 1) (ha1 : 0 < a) (ha2 : a ≤ 1 / (2 * q))
    (hc : 0 < c) (hp : 2 * q ≤ p) (hspec : q = 1 → a = 1 / 2 → 2 < p)
    (hs0 : 0 < s) (hsL : s * L < 1)
    (hseq : IsTireprogSeq (polyWeight a q) gradG f s (polyTikhonov c p) x y) :
    let xStar := minNormMinimizer g f
    Asymptotics.IsBigO atTop
      (fun k ↦ TauCeti.compositeObj g f (x k) - TauCeti.compositeObj g f xStar)
      (fun k ↦ (k : ℝ) ^ (-(2 * q))) := by
  dsimp only
  set t := polyWeight a q
  set ε := polyTikhonov c p
  have ht : IsConditionT t := isConditionT_polyWeight hq1 hq2 ha1 ha2
  have hq_pos : 0 < q := by linarith
  have hp1 : 0 < p := by linarith
  have hε_pos : ∀ k, 1 ≤ k → 0 < ε k := fun k hk ↦ polyTikhonov_pos hc hk
  have hε_anti : AntitoneOn ε (Set.Ici 1) := polyTikhonov_antitoneOn hc hp1
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_polyTikhonov_zero hp1
  have hL_nn : 0 ≤ L := hprob.2.2.2.2.1.nonneg
  have h1_sL : 0 < 1 - s * L := sub_pos.2 hsL
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.1
    ((by simpa using hε_lim.const_mul s : Tendsto (fun k ↦ s * ε k) atTop (𝓝 0)).eventually
      (gt_mem_nhds h1_sL))
  set k₀ : ℕ := max k₂ 2
  have hk₀_ge1 : 1 ≤ k₀ := by omega
  have hsLk₀ : s ≤ 1 / (L + ε k₀) := by
    have hLk₀ : 0 < L + ε k₀ := add_pos_of_nonneg_of_pos hL_nn (hε_pos k₀ hk₀_ge1)
    rw [le_div_iff₀ hLk₀]
    have hbound : s * ε k₀ < 1 - s * L := hk₂ k₀ (le_max_left _ _)
    linarith [show s * (L + ε k₀) = s * L + s * ε k₀ by ring]
  have hcases :
      (Tendsto (piSeq t k₀) atTop atTop ∧
        Asymptotics.IsBigO atTop (fun k ↦ t k ^ 2 * (ε k - ε (k + 1))) (alphaSeq t) ∧
        Asymptotics.IsBigO atTop (fun k ↦ t k * ε k) (alphaSeq t)) ∨
      (BddAbove (Set.range (piSeq t k₀)) ∧
        Summable (fun k ↦ t k ^ 2 * (ε k - ε (k + 1))) ∧
        Summable (fun k ↦ t k * ε k)) := by
    rcases hq2.eq_or_lt with rfl | hq_lt
    · have ha_le_half : a ≤ 1 / 2 := by linarith
      rcases ha_le_half.eq_or_lt with rfl | ha_lt
      · right
        have hp_gt2 : 2 < p := hspec rfl rfl
        refine ⟨piSeq_polyWeight_half_one_bddAbove hk₀_ge1, ?_, ?_⟩
        · exact summable_of_isBigO_rpow_lt_neg_one (r := 2 * 1 - p - 1) (by linarith)
            (fun k hk ↦ mul_nonneg (sq_nonneg _)
              (sub_nonneg.2
                (hε_anti (Set.mem_Ici.2 hk) (Set.mem_Ici.2 (by omega)) (Nat.le_succ k))))
            (poly_t2_diff_eps_isBigO zero_lt_one (by norm_num) hc hp1)
        · exact summable_of_isBigO_rpow_lt_neg_one (r := 1 - p) (by linarith)
            (fun k hk ↦ mul_nonneg (Real.rpow_nonneg (by positivity) 1) (hε_pos k hk).le)
            (poly_t_eps_isBigO zero_lt_one (by norm_num) hc)
      · left
        obtain ⟨C₁, hC₁, _, _, hα_bounds⟩ := alphaSeq_polyWeight_one_bounds_of_lt_half ha1 ha_lt
        have hα_ge : ∀ᶠ k : ℕ in atTop, C₁ * (k : ℝ) ^ (-1 : ℝ) ≤ alphaSeq t k :=
          hα_bounds.mono fun _ h ↦ h.1
        have hinv_O_α := isBigO_of_rpow_le_eventually hC₁
          ((eventually_ge_atTop 1).mono fun k hk ↦ (ht.alphaSeq_pos hk).le) hα_ge
        refine ⟨tendsto_piSeq_atTop_of_rpow_le_alphaSeq ht hk₀_ge1 hC₁ le_rfl hα_ge, ?_, ?_⟩
        · exact ((poly_t2_diff_eps_isBigO zero_lt_one ha1 hc hp1).trans
            (rpow_isBigO_of_le (by linarith))).trans hinv_O_α
        · exact ((poly_t_eps_isBigO zero_lt_one ha1 hc).trans
            (rpow_isBigO_of_le (by linarith))).trans hinv_O_α
    · left
      obtain ⟨C₁, hC₁, _, _, hα_bounds⟩ := alphaSeq_polyWeight_bounds_of_lt_one hq1 hq_lt ha1 ha2
      have hα_ge : ∀ᶠ k : ℕ in atTop, C₁ * (k : ℝ) ^ (-q) ≤ alphaSeq t k :=
        hα_bounds.mono fun _ h ↦ h.1
      have hinv_O_α := isBigO_of_rpow_le_eventually hC₁
        ((eventually_ge_atTop 1).mono fun k hk ↦ (ht.alphaSeq_pos hk).le) hα_ge
      refine ⟨tendsto_piSeq_atTop_of_rpow_le_alphaSeq ht hk₀_ge1 hC₁ hq2 hα_ge, ?_, ?_⟩
      · exact ((poly_t2_diff_eps_isBigO hq_pos ha1 hc hp1).trans
          (rpow_isBigO_of_le (by linarith))).trans hinv_O_α
      · exact ((poly_t_eps_isBigO hq_pos ha1 hc).trans
          (rpow_isBigO_of_le (by linarith))).trans hinv_O_α
  obtain ⟨_, _, hcomp_bigO⟩ :=
    fast_energy_rates hprob ht hseq hs0 hε_pos hε_anti hε_lim hk₀_ge1 hsLk₀ hcases
  have hrhs_bigO : Asymptotics.IsBigO atTop (fun k ↦ 1 / t (k - 1) ^ 2 + ε k)
      (fun k ↦ (k : ℝ) ^ (-(2 * q))) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1 / (a / 2) ^ (2 * q) + c, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hk_ge1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk1
    have hk_ge2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.2 hk
    have hprev_eq : a * ((k - 1 : ℕ) : ℝ) + 1 = a * (k : ℝ) + 1 - a := by
      rw [Nat.cast_sub hk1, Nat.cast_one]; ring
    have hbase_ge : (a / 2) * (k : ℝ) ≤ a * ((k - 1 : ℕ) : ℝ) + 1 := by rw [hprev_eq]; nlinarith
    have ht_prev_sq : ((a / 2) * (k : ℝ)) ^ (2 * q) ≤ t (k - 1) ^ 2 := by
      dsimp only [t]
      rw [polyWeight_def, ← Real.rpow_natCast ((a * ((k - 1 : ℕ) : ℝ) + 1) ^ q) 2,
        ← Real.rpow_mul (by positivity)]
      simp only [Nat.cast_ofNat, mul_comm q 2]
      exact Real.rpow_le_rpow (by positivity) hbase_ge (by positivity)
    have h1 : 1 / t (k - 1) ^ 2 ≤ (1 / (a / 2) ^ (2 * q)) * (k : ℝ) ^ (-(2 * q)) := by
      calc 1 / t (k - 1) ^ 2 ≤ 1 / ((a / 2) * (k : ℝ)) ^ (2 * q) :=
            one_div_le_one_div_of_le (by positivity) ht_prev_sq
        _ = (1 / (a / 2) ^ (2 * q)) * (k : ℝ) ^ (-(2 * q)) := by
            rw [Real.mul_rpow (by positivity) hk_pos.le, Real.rpow_neg hk_pos.le]; field_simp
    have h2 : ε k ≤ c * (k : ℝ) ^ (-(2 * q)) := by
      have hneg_le : -p ≤ -(2 * q) := by linarith
      dsimp only [ε]
      rw [polyTikhonov_def, div_eq_mul_inv, ← Real.rpow_neg hk_pos.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk_ge1 hneg_le) hc.le
    rw [Real.norm_of_nonneg (add_nonneg (one_div_nonneg.2 (sq_nonneg _)) (hε_pos k hk1).le),
      Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _)]
    linarith [show (1 / (a / 2) ^ (2 * q) + c) * (k : ℝ) ^ (-(2 * q)) =
      (1 / (a / 2) ^ (2 * q)) * (k : ℝ) ^ (-(2 * q)) + c * (k : ℝ) ^ (-(2 * q)) by ring]
  exact hcomp_bigO.trans hrhs_bigO

end Theorem5

/-! ### Theorem 1: Model convergence result for `(TIREPROG-p)` -/

section Theorem1

/-- **Theorem 1 (, `proxgradtikhonovnew1.tex:288-299`)**:
Model convergence result for `(TIREPROG-p)` with $t_k = (a k + 1)^q$, $\varepsilon_k = c / k^p$,
$1/2 \le q \le 1$, $0 < a \le 1/(2q)$, $c, p > 0$, and $0 < s < 1/L$, combining the strong
convergence and rate regimes `(i)` ($q < 1, p < 2q$) and `(ii)` ($p \ge 2q$, with $p > 2$ when
$a = 1/2, q = 1$). -/
theorem model_convergence_polynomial_schedule {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H}
    {L a q c p s : ℝ} {x y : ℕ → H}
    (hprob : IsCompositeConvexProblem f g gradG L)
    (hq1 : 1 / 2 ≤ q) (hq2 : q ≤ 1) (ha1 : 0 < a) (ha2 : a ≤ 1 / (2 * q))
    (hc : 0 < c) (hp : 0 < p) (hs0 : 0 < s) (hsL : s * L < 1)
    (hseq : IsTireprogSeq (polyWeight a q) gradG f s (polyTikhonov c p) x y) :
    let xStar := minNormMinimizer g f
    let xBar := tikhonovMinimizer g f (polyTikhonov c p)
    (q < 1 → p < 2 * q →
      Tendsto x atTop (𝓝 xStar) ∧
        Tendsto (fun k ↦ ‖x k - y k‖ / Real.sqrt (polyTikhonov c p k)) atTop (𝓝 0) ∧
        Tendsto y atTop (𝓝 xStar) ∧
        Tendsto (fun k ↦ (tikhonovObj g f (polyTikhonov c p) k (x k) -
          tikhonovObj g f (polyTikhonov c p) k (xBar k)) / ((k : ℝ) ^ (-p))) atTop (𝓝 0) ∧
        Asymptotics.IsBigO atTop
          (fun k ↦ TauCeti.compositeObj g f (x k) - TauCeti.compositeObj g f xStar)
          (fun k ↦ (k : ℝ) ^ (-p)) ∧
        Tendsto (fun k ↦ ‖x k - x (k - 1)‖ / ((k : ℝ) ^ (-p / 2))) atTop (𝓝 0) ∧
        ∃ k₁ : ℕ, ∃ u : ℕ → H,
          (∀ k, k₁ ≤ k → u k - gradG (x k) ∈ TauCeti.subdifferential (innerₗ H) f (x k)) ∧
          Tendsto (fun k ↦ ‖u k‖ / ((k : ℝ) ^ (-p / 2))) atTop (𝓝 0)) ∧
    (2 * q ≤ p → (q = 1 → a = 1 / 2 → 2 < p) →
      Asymptotics.IsBigO atTop
        (fun k ↦ TauCeti.compositeObj g f (x k) - TauCeti.compositeObj g f xStar)
        (fun k ↦ (k : ℝ) ^ (-(2 * q)))) :=
  ⟨fun hq_lt hp_lt ↦ polynomial_strong_convergence_and_rates hprob hq1 hq_lt ha1 ha2 hc hp hp_lt
      hs0 hsL hseq,
   fun hp_ge hspec ↦ polynomial_fast_energy_rates hprob hq1 hq2 ha1 ha2 hc hp_ge hspec
      hs0 hsL hseq⟩

end Theorem1

/-! ### Section 4 numerical experiment models and intended-domain instantiation -/

section NumericalModels

/-- Nonsmooth cubic-norm objective $f(x, y) = \sqrt{(x^2 + y^2)^3} = \|(x, y)\|^3$ in Experiment 1
(`proxgradtikhonovnew1.tex:718`). -/
def exp1F (z : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ((‖z‖ ^ 3 : ℝ) : EReal)

/-- Definitional unfolding of `exp1F`. -/
theorem exp1F_def (z : EuclideanSpace ℝ (Fin 2)) :
    exp1F z = ((‖z‖ ^ 3 : ℝ) : EReal) := by
  unfold exp1F; rfl

/-- Smooth quadratic objective $g(x, y) = (4x - 3y)^2$ in Experiment 1
(`proxgradtikhonovnew1.tex:720`). -/
def exp1G (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (4 * z 0 - 3 * z 1) ^ 2

/-- Definitional unfolding of `exp1G`. -/
theorem exp1G_def (z : EuclideanSpace ℝ (Fin 2)) :
    exp1G z = (4 * z 0 - 3 * z 1) ^ 2 := by
  unfold exp1G; rfl

/-- Gradient $\nabla g(x, y) = (8(4x - 3y), -6(4x - 3y))$ in Experiment 1
(`proxgradtikhonovnew1.tex:720`). -/
def exp1GradG (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[8 * (4 * z 0 - 3 * z 1), -6 * (4 * z 0 - 3 * z 1)]

/-- Definitional unfolding of `exp1GradG`. -/
theorem exp1GradG_def (z : EuclideanSpace ℝ (Fin 2)) :
    exp1GradG z = !₂[8 * (4 * z 0 - 3 * z 1), -6 * (4 * z 0 - 3 * z 1)] := by
  unfold exp1GradG; rfl

private lemma euclidean2_norm_sq (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma euclidean2_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_two, mul_comm]

private lemma convex_epigraph_coe_of_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    Convex ℝ {p : E × ℝ | ((φ p.1 : ℝ) : EReal) ≤ p.2} := by
  rintro ⟨u, r₁⟩ hr₁ ⟨v, r₂⟩ hr₂ a b ha hb hab
  simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst] at hr₁ hr₂ ⊢
  have hconv := hφ.2 (mem_univ u) (mem_univ v) ha hb hab
  simp only [smul_eq_mul] at hconv
  change φ (a • u + b • v) ≤ a * r₁ + b * r₂
  nlinarith

/-- Standing composite convex problem verification for Experiment 1 with $L = 40\sqrt{2}$
(`proxgradtikhonovnew1.tex:718-723`). -/
theorem exp1_isCompositeConvexProblem :
    IsCompositeConvexProblem exp1F exp1G exp1GradG (40 * Real.sqrt 2) := by
  have hprop : TauCeti.IsProper exp1F := by
    rw [TauCeti.isProper_def]; exact ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
  refine ⟨hprop, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_coe_real_ereal.comp (continuous_norm.pow 3)).lowerSemicontinuous
  · have hconv_cube : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 3) := by
      refine ⟨convex_univ, fun (u : EuclideanSpace ℝ (Fin 2)) _ (v : EuclideanSpace ℝ (Fin 2)) _
          a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
        calc ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
          _ = a * ‖u‖ + b * ‖v‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have hpow2 : (a * ‖u‖ + b * ‖v‖) ^ 3 ≤ a * ‖u‖ ^ 3 + b * ‖v‖ ^ 3 := by
        have hb_eq : b = 1 - a := by linarith
        subst hb_eq
        have hdiff : a * ‖u‖ ^ 3 + (1 - a) * ‖v‖ ^ 3 - (a * ‖u‖ + (1 - a) * ‖v‖) ^ 3 =
            a * (1 - a) * (‖u‖ - ‖v‖) ^ 2 * ((a + 1) * ‖u‖ + (2 - a) * ‖v‖) := by ring
        have hnn : 0 ≤ a * (1 - a) * (‖u‖ - ‖v‖) ^ 2 * ((a + 1) * ‖u‖ + (2 - a) * ‖v‖) := by
          have : 0 ≤ (a + 1) * ‖u‖ + (2 - a) * ‖v‖ := by
            have := norm_nonneg u; have := norm_nonneg v; nlinarith
          positivity
        linarith
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 3).trans hpow2
    simpa only [exp1F_def] using convex_epigraph_coe_of_convexOn hconv_cube
  · refine ⟨convex_univ, fun (x : EuclideanSpace ℝ (Fin 2)) _ (y : EuclideanSpace ℝ (Fin 2)) _
      a b ha hb hab ↦ ?_⟩
    simp only [exp1G_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    have hid : a * (4 * x 0 - 3 * x 1) ^ 2 + (1 - a) * (4 * y 0 - 3 * y 1) ^ 2 -
        (4 * (a * x 0 + (1 - a) * y 0) - 3 * (a * x 1 + (1 - a) * y 1)) ^ 2 =
        a * (1 - a) * ((4 * x 0 - 3 * x 1) - (4 * y 0 - 3 * y 1)) ^ 2 := by ring
    have hnn : 0 ≤ a * (1 - a) * ((4 * x 0 - 3 * x 1) - (4 * y 0 - 3 * y 1)) ^ 2 :=
      mul_nonneg (mul_nonneg ha (by linarith)) (sq_nonneg _)
    linarith
  · refine ⟨by positivity, fun z ↦ ?_, fun x y ↦ ?_⟩
    · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2))
        (div_pos hε (by norm_num : (0 : ℝ) < 25))] with h hh
      rw [mem_ball_zero_iff] at hh
      simp only [exp1G_def, exp1GradG_def, innerSL_apply_apply, euclidean2_inner,
        PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hid : (4 * (z 0 + h 0) - 3 * (z 1 + h 1)) ^ 2 - (4 * z 0 - 3 * z 1) ^ 2 -
          (8 * (4 * z 0 - 3 * z 1) * h 0 + -6 * (4 * z 0 - 3 * z 1) * h 1) =
          (4 * h 0 - 3 * h 1) ^ 2 := by ring
      have hsq : (4 * h 0 - 3 * h 1) ^ 2 ≤ 25 * ‖h‖ ^ 2 := by
        rw [euclidean2_norm_sq h]; nlinarith [sq_nonneg (3 * h 0 + 4 * h 1)]
      rw [hid, Real.norm_of_nonneg (sq_nonneg _)]
      calc (4 * h 0 - 3 * h 1) ^ 2 ≤ 25 * ‖h‖ ^ 2 := hsq
        _ = (25 * ‖h‖) * ‖h‖ := by ring
        _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right ((lt_div_iff₀' (by norm_num)).1 hh).le
            (norm_nonneg h)
    · have hsub : ‖exp1GradG x - exp1GradG y‖ ^ 2 ≤ (50 * ‖x - y‖) ^ 2 := by
        rw [mul_pow, euclidean2_norm_sq (exp1GradG x - exp1GradG y), euclidean2_norm_sq (x - y)]
        simp only [PiLp.sub_apply, exp1GradG_def, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        nlinarith [sq_nonneg (3 * (x 0 - y 0) + 4 * (x 1 - y 1))]
      have h50 : ‖exp1GradG x - exp1GradG y‖ ≤ 50 * ‖x - y‖ := by
        nlinarith [norm_nonneg (exp1GradG x - exp1GradG y), norm_nonneg (x - y)]
      have hL_ge : (50 : ℝ) ≤ 40 * Real.sqrt 2 := by
        have hsq : (50 : ℝ) ^ 2 ≤ (40 * Real.sqrt 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      exact h50.trans (mul_le_mul_of_nonneg_right hL_ge (norm_nonneg _))
  · refine ⟨0, mem_argminComposite_iff.2 fun z ↦ ?_⟩
    rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def, exp1G_def, exp1F_def]
    simp only [PiLp.zero_apply, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, norm_zero, EReal.coe_zero, add_zero]
    exact add_nonneg (EReal.coe_nonneg.2 (sq_nonneg _))
      (EReal.coe_nonneg.2 (pow_nonneg (norm_nonneg z) 3))

/-- `0` is the minimal-norm minimizer in Experiment 1 (`proxgradtikhonovnew1.tex:723`). -/
theorem exp1_isMinNormMinimizer_zero : IsMinNormMinimizer exp1G exp1F 0 := by
  refine ⟨?_, fun _ _ ↦ by simp⟩
  rw [mem_argminComposite_iff]
  intro z
  rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def, exp1G_def, exp1F_def]
  simp only [PiLp.zero_apply, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, norm_zero, EReal.coe_zero, add_zero]
  exact add_nonneg (EReal.coe_nonneg.2 (sq_nonneg _))
    (EReal.coe_nonneg.2 (pow_nonneg (norm_nonneg z) 3))

/-- Closed-form proximal operator of `s • exp1F` (`proxgradtikhonovnew1.tex:719`) for `0 < s`. -/
theorem exp1_proximalMap_eq {s : ℝ} (hs : 0 < s) (z : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.proximalMap exp1F (Real.toNNReal s) z =
      (2 / (1 + Real.sqrt (1 + 12 * s * ‖z‖))) • z := by
  have hτ : 0 < Real.toNNReal s := Real.toNNReal_pos.2 hs
  have hτ_coe : (Real.toNNReal s : ℝ) = s := Real.coe_toNNReal s hs.le
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent exp1_isCompositeConvexProblem.1
    exp1_isCompositeConvexProblem.2.2.1 exp1_isCompositeConvexProblem.2.1 hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential exp1_isCompositeConvexProblem.1
    exp1_isCompositeConvexProblem.2.2.1 hτ]
  change ((Real.toNNReal s : ℝ)⁻¹ •
      (z - (2 / (1 + Real.sqrt (1 + 12 * s * ‖z‖))) • z)) ∈
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ ((‖w‖ ^ 3 : ℝ) : EReal)) _
  rw [TauCeti.mem_subdifferential_coe_iff, hτ_coe]
  intro w
  rw [innerₗ_apply_apply]
  set r : ℝ := ‖z‖
  have hr_nn : 0 ≤ r := norm_nonneg z
  have hrad_ge1 : 1 ≤ 1 + 12 * s * r := by nlinarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt (1 + 12 * s * r) := by simpa using Real.sqrt_le_sqrt hrad_ge1
  set α : ℝ := 2 / (1 + Real.sqrt (1 + 12 * s * r))
  have hα_pos : 0 < α := by positivity
  have hα_le1 : α ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  set p : EuclideanSpace ℝ (Fin 2) := α • z
  have hp_norm : ‖p‖ = α * r := by rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
  have hα_quad : 3 * α ^ 2 * r = s⁻¹ * (1 - α) := by
    have hsqrt_eq : Real.sqrt (1 + 12 * s * r) = 2 / α - 1 := by
      dsimp only [α]
      have hden_ne : 1 + Real.sqrt (1 + 12 * s * r) ≠ 0 := by linarith
      field_simp; ring
    have hsq : 1 + 12 * s * r = (2 / α - 1) ^ 2 := by
      rw [← hsqrt_eq, Real.sq_sqrt (by linarith)]
    have hα_ne : α ≠ 0 := hα_pos.ne'
    have hs_ne : s ≠ 0 := hs.ne'
    have hmul : (1 + 12 * s * r) * α ^ 2 = (2 - α) ^ 2 := by rw [hsq]; field_simp
    have h1 : 3 * α ^ 2 * r * s = 1 - α := by linarith
    calc 3 * α ^ 2 * r = s⁻¹ * (3 * α ^ 2 * r * s) := by field_simp
      _ = s⁻¹ * (1 - α) := by rw [h1]
  have hsub_eq : s⁻¹ • (z - p) = (3 * ‖p‖) • p := by
    have hzp : z - p = (1 - α) • z := by dsimp only [p]; rw [sub_smul, one_smul]
    rw [hzp, smul_smul, ← hα_quad]
    dsimp only [p]
    rw [hp_norm, smul_smul]
    congr 1; ring
  rw [hsub_eq, real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq,
    real_inner_comm p w]
  have hcs : ⟪p, w⟫ ≤ ‖p‖ * ‖w‖ := real_inner_le_norm p w
  have hcube : 3 * ‖p‖ ^ 2 * ‖w‖ - 2 * ‖p‖ ^ 3 ≤ ‖w‖ ^ 3 := by
    have hnn : 0 ≤ (‖w‖ - ‖p‖) ^ 2 * (‖w‖ + 2 * ‖p‖) :=
      mul_nonneg (sq_nonneg _) (by linarith [norm_nonneg w, norm_nonneg p])
    linarith [show ‖w‖ ^ 3 - (3 * ‖p‖ ^ 2 * ‖w‖ - 2 * ‖p‖ ^ 3) =
      (‖w‖ - ‖p‖) ^ 2 * (‖w‖ + 2 * ‖p‖) by ring]
  nlinarith [norm_nonneg p]

/-- Convex quadratic objective $f(x, y) = \frac{1}{2}(x + 2y)^2$ in Experiment 2
(`proxgradtikhonovnew1.tex:749`). -/
def exp2F (z : EuclideanSpace ℝ (Fin 2)) : EReal :=
  (((1 / 2 : ℝ) * (z 0 + 2 * z 1) ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `exp2F`. -/
theorem exp2F_def (z : EuclideanSpace ℝ (Fin 2)) :
    exp2F z = (((1 / 2 : ℝ) * (z 0 + 2 * z 1) ^ 2 : ℝ) : EReal) := by
  unfold exp2F; rfl

/-- Smooth quadratic objective $g(x, y) = \frac{1}{4}(x + 2y)^2$ in Experiment 2
(`proxgradtikhonovnew1.tex:752`). -/
def exp2G (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 4 : ℝ) * (z 0 + 2 * z 1) ^ 2

/-- Definitional unfolding of `exp2G`. -/
theorem exp2G_def (z : EuclideanSpace ℝ (Fin 2)) :
    exp2G z = (1 / 4 : ℝ) * (z 0 + 2 * z 1) ^ 2 := by
  unfold exp2G; rfl

/-- Gradient $\nabla g(x, y) = \left(\frac{1}{2}(x + 2y), x + 2y\right)$ in Experiment 2
(`proxgradtikhonovnew1.tex:752`). -/
def exp2GradG (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 / 2 : ℝ) * (z 0 + 2 * z 1), z 0 + 2 * z 1]

/-- Definitional unfolding of `exp2GradG`. -/
theorem exp2GradG_def (z : EuclideanSpace ℝ (Fin 2)) :
    exp2GradG z = !₂[(1 / 2 : ℝ) * (z 0 + 2 * z 1), z 0 + 2 * z 1] := by
  unfold exp2GradG; rfl

/-- Standing composite convex problem verification for Experiment 2 with $L = \sqrt{10}$
(`proxgradtikhonovnew1.tex:749-754`). -/
theorem exp2_isCompositeConvexProblem :
    IsCompositeConvexProblem exp2F exp2G exp2GradG (Real.sqrt 10) := by
  have hprop : TauCeti.IsProper exp2F := by
    rw [TauCeti.isProper_def]; exact ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
  refine ⟨hprop, ?_, ?_, ?_, ?_, ?_⟩
  · have hcont : Continuous
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (z 0 + 2 * z 1) ^ 2) := by
      fun_prop
    exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  · have hconv_quad : ConvexOn ℝ Set.univ
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (z 0 + 2 * z 1) ^ 2) := by
      refine ⟨convex_univ, fun (u : EuclideanSpace ℝ (Fin 2)) _
          (v : EuclideanSpace ℝ (Fin 2)) _ a b ha hb hab ↦ ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      have hid : a * ((1 / 2 : ℝ) * (u 0 + 2 * u 1) ^ 2) +
          (1 - a) * ((1 / 2 : ℝ) * (v 0 + 2 * v 1) ^ 2) -
          (1 / 2 : ℝ) * ((a * u 0 + (1 - a) * v 0) + 2 * (a * u 1 + (1 - a) * v 1)) ^ 2 =
          (1 / 2 : ℝ) * a * (1 - a) * ((u 0 + 2 * u 1) - (v 0 + 2 * v 1)) ^ 2 := by ring
      have hnn : 0 ≤ (1 / 2 : ℝ) * a * (1 - a) * ((u 0 + 2 * u 1) - (v 0 + 2 * v 1)) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) (by linarith)) (sq_nonneg _)
      linarith
    simpa only [exp2F_def] using convex_epigraph_coe_of_convexOn hconv_quad
  · refine ⟨convex_univ, fun (x : EuclideanSpace ℝ (Fin 2)) _ (y : EuclideanSpace ℝ (Fin 2)) _
      a b ha hb hab ↦ ?_⟩
    simp only [exp2G_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    have hid : a * ((1 / 4 : ℝ) * (x 0 + 2 * x 1) ^ 2) +
        (1 - a) * ((1 / 4 : ℝ) * (y 0 + 2 * y 1) ^ 2) -
        (1 / 4 : ℝ) * ((a * x 0 + (1 - a) * y 0) + 2 * (a * x 1 + (1 - a) * y 1)) ^ 2 =
        (1 / 4 : ℝ) * a * (1 - a) * ((x 0 + 2 * x 1) - (y 0 + 2 * y 1)) ^ 2 := by ring
    have hnn : 0 ≤ (1 / 4 : ℝ) * a * (1 - a) * ((x 0 + 2 * x 1) - (y 0 + 2 * y 1)) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) (by linarith)) (sq_nonneg _)
    linarith
  · refine ⟨Real.sqrt_nonneg 10, fun z ↦ ?_, fun x y ↦ ?_⟩
    · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2))
        (div_pos hε (by norm_num : (0 : ℝ) < 2))] with h hh
      rw [mem_ball_zero_iff] at hh
      simp only [exp2G_def, exp2GradG_def, innerSL_apply_apply, euclidean2_inner,
        PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hid : (1 / 4 : ℝ) * ((z 0 + h 0) + 2 * (z 1 + h 1)) ^ 2 -
          (1 / 4 : ℝ) * (z 0 + 2 * z 1) ^ 2 -
          ((1 / 2 : ℝ) * (z 0 + 2 * z 1) * h 0 + (z 0 + 2 * z 1) * h 1) =
          (1 / 4 : ℝ) * (h 0 + 2 * h 1) ^ 2 := by ring
      have hsq : (1 / 4 : ℝ) * (h 0 + 2 * h 1) ^ 2 ≤ 2 * ‖h‖ ^ 2 := by
        rw [euclidean2_norm_sq h]; nlinarith [sq_nonneg (2 * h 0 - h 1)]
      rw [hid, Real.norm_of_nonneg (by positivity)]
      calc (1 / 4 : ℝ) * (h 0 + 2 * h 1) ^ 2 ≤ 2 * ‖h‖ ^ 2 := hsq
        _ = (2 * ‖h‖) * ‖h‖ := by ring
        _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right ((lt_div_iff₀' (by norm_num)).1 hh).le
            (norm_nonneg h)
    · have hsub : ‖exp2GradG x - exp2GradG y‖ ^ 2 ≤ ((5 / 2 : ℝ) * ‖x - y‖) ^ 2 := by
        rw [mul_pow, euclidean2_norm_sq (exp2GradG x - exp2GradG y), euclidean2_norm_sq (x - y)]
        simp only [PiLp.sub_apply, exp2GradG_def, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        nlinarith [sq_nonneg (2 * (x 0 - y 0) - (x 1 - y 1))]
      have h52 : ‖exp2GradG x - exp2GradG y‖ ≤ (5 / 2 : ℝ) * ‖x - y‖ := by
        nlinarith [norm_nonneg (exp2GradG x - exp2GradG y), norm_nonneg (x - y)]
      have hL_ge : (5 / 2 : ℝ) ≤ Real.sqrt 10 := by
        have hsq : (5 / 2 : ℝ) ^ 2 ≤ Real.sqrt 10 ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 10]
      exact h52.trans (mul_le_mul_of_nonneg_right hL_ge (norm_nonneg _))
  · refine ⟨0, mem_argminComposite_iff.2 fun z ↦ ?_⟩
    simp only [TauCeti.erealCompositeObj_def, exp2G_def, exp2F_def, PiLp.zero_apply, mul_zero,
      add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, EReal.coe_zero]
    exact add_nonneg (EReal.coe_nonneg.2 (by positivity)) (EReal.coe_nonneg.2 (by positivity))

/-- Characterization of the minimizer subspace $\arg\min (f + g) = \{(x, y) : x + 2y = 0\}$
in Experiment 2 (`proxgradtikhonovnew1.tex:753`). -/
theorem exp2_argminComposite_eq :
    argminComposite exp2G exp2F = {z : EuclideanSpace ℝ (Fin 2) | z 0 + 2 * z 1 = 0} := by
  ext z
  rw [mem_argminComposite_iff, Set.mem_ofPred_eq]
  refine ⟨fun hmin ↦ ?_, fun hz w ↦ ?_⟩
  · have h0 := hmin 0
    simp only [TauCeti.erealCompositeObj_def, exp2G_def, exp2F_def, PiLp.zero_apply, mul_zero,
      add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, EReal.coe_zero,
      ← EReal.coe_add] at h0
    have h0' : (1 / 4 : ℝ) * (z 0 + 2 * z 1) ^ 2 + (1 / 2 : ℝ) * (z 0 + 2 * z 1) ^ 2 ≤ 0 :=
      EReal.coe_le_coe_iff.1 h0
    have hsq0 : (z 0 + 2 * z 1) ^ 2 = 0 := by nlinarith [sq_nonneg (z 0 + 2 * z 1)]
    exact sq_eq_zero_iff.1 hsq0
  · simp only [TauCeti.erealCompositeObj_def, exp2G_def, exp2F_def, hz, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, EReal.coe_zero, add_zero]
    exact add_nonneg (EReal.coe_nonneg.2 (by positivity)) (EReal.coe_nonneg.2 (by positivity))

/-- `0` is the minimal-norm minimizer in Experiment 2 (`proxgradtikhonovnew1.tex:753`). -/
theorem exp2_isMinNormMinimizer_zero : IsMinNormMinimizer exp2G exp2F 0 := by
  refine ⟨?_, fun _ _ ↦ by simp⟩
  rw [exp2_argminComposite_eq]
  simp

/-- Closed-form proximal operator of `s • exp2F` (`proxgradtikhonovnew1.tex:750`) for `0 < s`. -/
theorem exp2_proximalMap_eq {s : ℝ} (hs : 0 < s) (z : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.proximalMap exp2F (Real.toNNReal s) z =
      !₂[(4 * s + 1) / (5 * s + 1) * z 0 - 2 * s / (5 * s + 1) * z 1,
        -2 * s / (5 * s + 1) * z 0 + (s + 1) / (5 * s + 1) * z 1] := by
  have hτ : 0 < Real.toNNReal s := Real.toNNReal_pos.2 hs
  have hτ_coe : (Real.toNNReal s : ℝ) = s := Real.coe_toNNReal s hs.le
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent exp2_isCompositeConvexProblem.1
    exp2_isCompositeConvexProblem.2.2.1 exp2_isCompositeConvexProblem.2.1 hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential exp2_isCompositeConvexProblem.1
    exp2_isCompositeConvexProblem.2.2.1 hτ]
  change ((Real.toNNReal s : ℝ)⁻¹ • _) ∈
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ (((1 / 2 : ℝ) * (w 0 + 2 * w 1) ^ 2 : ℝ) : EReal)) _
  rw [TauCeti.mem_subdifferential_coe_iff, hτ_coe]
  intro w
  rw [innerₗ_apply_apply, euclidean2_inner]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  set p₀ : ℝ := (4 * s + 1) / (5 * s + 1) * z 0 - 2 * s / (5 * s + 1) * z 1
  set p₁ : ℝ := -2 * s / (5 * s + 1) * z 0 + (s + 1) / (5 * s + 1) * z 1
  have hs_ne : s ≠ 0 := hs.ne'
  have hden_ne : 5 * s + 1 ≠ 0 := by positivity
  have h1 : s⁻¹ * (z 0 - p₀) = p₀ + 2 * p₁ := by dsimp only [p₀, p₁]; field_simp; ring
  have h2 : s⁻¹ * (z 1 - p₁) = 2 * (p₀ + 2 * p₁) := by dsimp only [p₀, p₁]; field_simp; ring
  rw [h1, h2]
  have hid : (1 / 2 : ℝ) * (w 0 + 2 * w 1) ^ 2 -
      ((1 / 2 : ℝ) * (p₀ + 2 * p₁) ^ 2 +
        ((w 0 - p₀) * (p₀ + 2 * p₁) + (w 1 - p₁) * (2 * (p₀ + 2 * p₁)))) =
      (1 / 2 : ℝ) * ((w 0 + 2 * w 1) - (p₀ + 2 * p₁)) ^ 2 := by ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * ((w 0 + 2 * w 1) - (p₀ + 2 * p₁)) ^ 2 := by positivity
  linarith

/-- Intended-domain non-vacuity instantiation (`proxgradtikhonovnew1.tex:755-764`):
for $a = 1/2$, $q = 19/20$, $c = 3$, $p = 17/10$, $s = 31/1000$, and $x_0 = x_1 = (-1, 1)$, all
hypotheses of Theorem 4 hold on Experiment 2 and the canonical `(TIREPROG-p)` iterate sequence
converges strongly in norm to the unique minimal-norm minimizer $(0, 0)$. -/
theorem exp2_tireprog_strong_convergence :
    Tendsto
      (tireprogX (polyWeight (1 / 2) (19 / 20)) exp2GradG exp2F (31 / 1000)
        (polyTikhonov 3 (17 / 10)) !₂[-1, 1] !₂[-1, 1])
      atTop (𝓝 0) := by
  have hsL : (31 / 1000 : ℝ) * Real.sqrt 10 < 1 := by
    have hsq : ((31 / 1000 : ℝ) * Real.sqrt 10) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 10]
  have hmain := (polynomial_strong_convergence_and_rates exp2_isCompositeConvexProblem
    (by norm_num : (1 / 2 : ℝ) ≤ 19 / 20) (by norm_num : (19 / 20 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1 / (2 * (19 / 20)))
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 17 / 10)
    (by norm_num : (17 / 10 : ℝ) < 2 * (19 / 20)) (by norm_num : (0 : ℝ) < 31 / 1000) hsL
    (isTireprogSeq_tireprog _ _ _ _ _ (!₂[-1, 1] : EuclideanSpace ℝ (Fin 2))
      (!₂[-1, 1] : EuclideanSpace ℝ (Fin 2)))).1
  have hmin_eq : minNormMinimizer exp2G exp2F = 0 :=
    (minNormMinimizer_unique exp2_isCompositeConvexProblem exp2_isMinNormMinimizer_zero).symm
  rwa [hmin_eq] at hmain

end NumericalModels

end Papers.arxiv_2407_10350

end
