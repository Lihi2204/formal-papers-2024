module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Probabilistic
   degenerate derangement polynomials", arXiv:2410.09394, https://arxiv.org/abs/2410.09394.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09394.Polynomials
public import PaperLib.Analysis.Analytic.TaylorHadamard

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Analytic.ExtractZeros

/-!
# Taylor Composition, Power-Series `degLog` Substitutions, and `degLogParam`

Analytic and formal power-series infrastructure connecting `TauCeti.taylorSeries`,
`PowerSeries.degLog`, `PowerSeries.degExp`, and the degenerate logarithm parameterization
$\degLogParam(\lambda, t) = \frac{1}{\lambda}\log(1 + \lambda t)$.

## Main declarations

- `Papers.arxiv_2410_09394.taylorSeries_comp_zero`: Taylor series of $f \circ g$ at $0$ when
  $f$ and $g$ are analytic at $0$ and $g(0) = 0$.
- `Papers.arxiv_2410_09394.inv_factorial_smul_degLog_pow`,
  `Papers.arxiv_2410_09394.coeff_subst_degLog`: algebraic power-series `degLog` substitution
  identities via `Nat.signedStirlingFirst` and `degenerateStirlingFirst`.
- `Papers.arxiv_2410_09394.degExp_neg_one_subst_degCompositionalLog_neg_mul_X`:
  formal inverse identity $e_\lambda^{-1}(\log_\lambda(1 - xX)) = (1 - xX)^{-1}$.
- `Papers.arxiv_2410_09394.degLogParam`,
  `Papers.arxiv_2410_09394.degenerateExp_eq_exp_degLogParam`,
  `Papers.arxiv_2410_09394.analyticAt_degLogParam`,
  `Papers.arxiv_2410_09394.taylorSeries_degLogParam`,
  `Papers.arxiv_2410_09394.hasSum_degLogParam`: real analytic parameterization linking
  `Real.degenerateExp`, `Real.exp`, and `PowerSeries.degLog`.
- `Papers.arxiv_2410_09394.hasFPowerSeriesAt_of_hasSum_ev`: helper converting an exponential
  generating `HasSum` on $|t| < r$ into `HasFPowerSeriesAt` at $0$.

## Source correspondence

- `main.tex`:
  - Eq. `\eqref{41}`: `degExp_neg_one_subst_degCompositionalLog_neg_mul_X`
  - Eq. `\eqref{42}`: `degLogParam`, `degenerateExp_eq_exp_degLogParam`,
    `taylorSeries_degLogParam`

## Formalization Notes

None in this prerequisite module.
-/

public section

namespace Papers.arxiv_2410_09394

open Filter Finset Function Topology
open scoped ENNReal NNReal PowerSeries

/-! ### Taylor composition and algebraic `degLog` substitution -/

section TaylorComposition

private lemma eq_partialSum_dslope_add_pow_mul (f : ℝ → ℝ) :
    ∀ N : ℕ, ∀ z : ℝ,
      f z = (∑ k ∈ Finset.range (N + 1), (swap dslope 0)^[k] f 0 * z ^ k) +
        z ^ (N + 1) * (swap dslope 0)^[N + 1] f z
  | 0, z => by
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, iterate_zero, id_eq, pow_zero,
      mul_one, pow_one, iterate_one]
    change f z = f 0 + z * dslope f 0 z
    by_cases hz : z = 0
    · subst hz; ring
    · rw [dslope_of_ne _ hz, slope_def_field, sub_zero, mul_div_cancel₀ _ hz]; ring
  | N + 1, z => by
    have ih := eq_partialSum_dslope_add_pow_mul f N z
    have hstep : (swap dslope 0)^[N + 1] f z =
        (swap dslope 0)^[N + 1] f 0 + z * (swap dslope 0)^[N + 2] f z := by
      rw [show (swap dslope 0)^[N + 2] f z = dslope ((swap dslope 0)^[N + 1] f) 0 z by
        rw [iterate_succ_apply']]
      by_cases hz : z = 0
      · subst hz; ring
      · rw [dslope_of_ne _ hz, slope_def_field, sub_zero, mul_div_cancel₀ _ hz]; ring
    rw [ih, hstep, Finset.sum_range_succ (n := N + 1)]; ring

private lemma coeff_le_of_mul_X_pow {N n : ℕ} (hn : n ≤ N) (r : ℝ⟦X⟧) :
    PowerSeries.coeff n (PowerSeries.X ^ (N + 1) * r) = 0 := by
  have hord : (N + 1 : ℕ∞) ≤ (PowerSeries.X ^ (N + 1) * r).order :=
    le_trans (by rw [PowerSeries.order_X_pow]; exact le_self_add) (PowerSeries.le_order_mul _ _)
  exact PowerSeries.coeff_of_lt_order n
    (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_of_le hn) hord)

/-- Formal Taylor series of a composition $f \circ g$ at $0$ when $f$ and $g$ are analytic at
$0$ and $g(0) = 0$. -/
theorem taylorSeries_comp_zero {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (hg0 : g 0 = 0) :
    TauCeti.taylorSeries (f ∘ g) 0 =
      (TauCeti.taylorSeries f 0).subst (TauCeti.taylorSeries g 0) := by
  have hsub : PowerSeries.HasSubst (TauCeti.taylorSeries g 0) := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero'
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries]
    simpa using hg0
  have hg_factor : ∀ t : ℝ, g t = t * dslope g 0 t := fun t ↦ by
    by_cases ht : t = 0
    · subst ht; simp [hg0]
    · rw [dslope_of_ne _ ht, slope_def_field, sub_zero, hg0, sub_zero, mul_div_cancel₀ _ ht]
  ext N
  let F : ℕ → ℝ → ℝ := fun k t ↦ (swap dslope 0)^[k] f 0 * g t ^ k
  have hF_an : ∀ k : ℕ, AnalyticAt ℝ (F k) 0 := fun k ↦ analyticAt_const.mul (hg.pow k)
  let P : ℝ → ℝ := fun z ↦ ∑ k ∈ Finset.range (N + 1), (swap dslope 0)^[k] f 0 * z ^ k
  have hP_sum : (P ∘ g) = ∑ k ∈ Finset.range (N + 1), F k := by ext t; simp [P, F, Finset.sum_apply]
  have hP_an : AnalyticAt ℝ (P ∘ g) 0 := hP_sum ▸ Finset.analyticAt_sum _ fun k _ ↦ hF_an k
  let R : ℝ → ℝ := fun t ↦ dslope g 0 t ^ (N + 1) * (swap dslope 0)^[N + 1] f (g t)
  have hR_an : AnalyticAt ℝ R 0 :=
    ((hg.dslope 0).pow (N + 1)).mul ((hf.iterate_dslope (N + 1)).comp_of_eq hg hg0)
  have hrem_an : AnalyticAt ℝ (((id : ℝ → ℝ) ^ (N + 1)) * R) 0 :=
    (analyticAt_id.pow (N + 1)).mul hR_an
  have hfg_eq : (f ∘ g) = (P ∘ g) + (((id : ℝ → ℝ) ^ (N + 1)) * R) := by
    ext t; dsimp [P, R, Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    rw [eq_partialSum_dslope_add_pow_mul f N (g t)]
    conv_lhs => arg 2; arg 1; rw [hg_factor t, mul_pow]
    rw [congrFun (iterate_succ_apply (swap dslope 0) N f) (g t)]; ring
  rw [hfg_eq, TauCeti.taylorSeries_add hP_an hrem_an, map_add]
  have hrem_zero :
      PowerSeries.coeff N (TauCeti.taylorSeries (((id : ℝ → ℝ) ^ (N + 1)) * R) 0) = 0 := by
    rw [TauCeti.taylorSeries_mul (analyticAt_id.pow (N + 1)) hR_an,
      TauCeti.taylorSeries_pow analyticAt_id (N + 1),
      show (id : ℝ → ℝ) = fun t ↦ t - (0 : ℝ) from funext fun t ↦ (sub_zero t).symm,
      TauCeti.taylorSeries_sub_const]
    exact coeff_le_of_mul_X_pow le_rfl _
  rw [hrem_zero, add_zero, hP_sum, TauCeti.taylorSeries_sum _ _ fun k _ ↦ hF_an k, map_sum,
    PowerSeries.coeff_subst' hsub]
  have hfin : (fun d : ℕ ↦ PowerSeries.coeff d (TauCeti.taylorSeries f 0) •
      PowerSeries.coeff N (TauCeti.taylorSeries g 0 ^ d)).support ⊆
      (Finset.range (N + 1) : Set ℕ) := by
    intro d hd
    rw [Function.mem_support] at hd; rw [Finset.mem_coe, Finset.mem_range]; by_contra hnot; apply hd
    have hcc : PowerSeries.constantCoeff (TauCeti.taylorSeries g 0) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries]
      simpa using hg0
    have hord := PowerSeries.le_order_pow_of_constantCoeff_eq_zero d hcc
    rw [PowerSeries.coeff_of_lt_order N
      (lt_of_lt_of_le (by exact_mod_cast Nat.le_of_not_lt hnot) hord), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hfin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show F k = (swap dslope 0)^[k] f 0 • (g ^ k) from rfl, TauCeti.taylorSeries_smul,
    TauCeti.taylorSeries_pow hg k, PowerSeries.coeff_smul, TauCeti.coeff_taylorSeries]

/-- Formal identity $\frac{1}{k!} (L_\lambda(X))^k = \sum_{j=0}^{\infty} S_1(j, k) \lambda^{j-k}
\frac{X^j}{j!}$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem inv_factorial_smul_degLog_pow {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (k : ℕ) :
    algebraMap ℚ R (1 / (k.factorial : ℚ)) • PowerSeries.degLog lam ^ k =
      PowerSeries.mk fun j ↦ algebraMap ℚ R (1 / (j.factorial : ℚ)) *
        (Nat.signedStirlingFirst j k : R) * lam ^ (j - k) := by
  let T : Polynomial ℚ := Polynomial.X
  have hpow_poly : PowerSeries.C (T ^ k) *
      (PowerSeries.C (algebraMap ℚ (Polynomial ℚ) (1 / (k.factorial : ℚ))) *
        PowerSeries.degLog T ^ k) =
      PowerSeries.C (T ^ k) * PowerSeries.mk fun j ↦
        algebraMap ℚ (Polynomial ℚ) (1 / (j.factorial : ℚ)) *
          (Nat.signedStirlingFirst j k : Polynomial ℚ) * T ^ (j - k) := by
    have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hkinv : algebraMap ℚ (Polynomial ℚ) (1 / (k.factorial : ℚ)) *
        (k.factorial : Polynomial ℚ) = 1 := by
      rw [← map_natCast (algebraMap ℚ (Polynomial ℚ)) k.factorial, ← map_mul,
        one_div_mul_cancel hk_ne, map_one]
    have hlhs : PowerSeries.C (T ^ k) *
        (PowerSeries.C (algebraMap ℚ (Polynomial ℚ) (1 / (k.factorial : ℚ))) *
          PowerSeries.degLog T ^ k) =
        PowerSeries.C (algebraMap ℚ (Polynomial ℚ) (1 / (k.factorial : ℚ))) *
          PowerSeries.rescale T (PowerSeries.log (Polynomial ℚ) ^ k) := by
      calc PowerSeries.C (T ^ k) * (PowerSeries.C (algebraMap ℚ (Polynomial ℚ)
            (1 / (k.factorial : ℚ))) * PowerSeries.degLog T ^ k)
          = PowerSeries.C (algebraMap ℚ (Polynomial ℚ) (1 / (k.factorial : ℚ))) *
              (PowerSeries.C T * PowerSeries.degLog T) ^ k := by rw [map_pow, mul_pow]; ring
        _ = PowerSeries.C (algebraMap ℚ (Polynomial ℚ) (1 / (k.factorial : ℚ))) *
              PowerSeries.rescale T (PowerSeries.log (Polynomial ℚ) ^ k) := by
                rw [PowerSeries.C_mul_degLog, map_pow]
    have hres_C : ∀ c : Polynomial ℚ,
        PowerSeries.rescale T (PowerSeries.C c) = PowerSeries.C c := fun c ↦ by
      refine PowerSeries.ext fun j ↦ ?_; cases j <;> simp [PowerSeries.coeff_rescale]
    rw [hlhs, PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow,
      PowerSeries.smul_eq_C_mul, map_mul, hres_C, ← mul_assoc, ← map_mul, hkinv, map_one, one_mul]
    refine PowerSeries.ext fun j ↦ ?_
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_stirlingFirstPow, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk]
    by_cases hjk : j < k
    · simp [Nat.signedStirlingFirst_eq_zero_of_lt hjk]
    · have hpow : T ^ k * T ^ (j - k) = T ^ j := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_not_lt hjk)]
      have hrat : algebraMap ℚ (Polynomial ℚ) ((Nat.signedStirlingFirst j k : ℚ) / j.factorial) =
          algebraMap ℚ (Polynomial ℚ) (1 / (j.factorial : ℚ)) *
            (Nat.signedStirlingFirst j k : Polynomial ℚ) := by
        rw [← map_intCast (algebraMap ℚ (Polynomial ℚ)), ← map_mul]; congr 1; ring
      rw [hrat, ← hpow]; ring
  have hpoly : PowerSeries.C (algebraMap ℚ (Polynomial ℚ) (1 / (k.factorial : ℚ))) *
      PowerSeries.degLog T ^ k =
      PowerSeries.mk fun j ↦ algebraMap ℚ (Polynomial ℚ) (1 / (j.factorial : ℚ)) *
        (Nat.signedStirlingFirst j k : Polynomial ℚ) * T ^ (j - k) := by
    refine PowerSeries.ext fun j ↦ ?_
    have hc := congrArg (PowerSeries.coeff j) hpow_poly
    conv_lhs at hc => rw [PowerSeries.coeff_C_mul]
    conv_rhs at hc => rw [PowerSeries.coeff_C_mul]
    exact mul_left_cancel₀ (pow_ne_zero k Polynomial.X_ne_zero) hc
  let ev : Polynomial ℚ →+* R := Polynomial.eval₂RingHom (algebraMap ℚ R) lam
  have hev : ∀ q : ℚ, ev (algebraMap ℚ (Polynomial ℚ) q) = algebraMap ℚ R q := fun q ↦ by simp [ev]
  have hevX : ev T = lam := by simp [ev, T]
  have hmap_poly := congrArg (PowerSeries.map ev) hpoly
  rw [map_mul, PowerSeries.map_C, hev, map_pow, PowerSeries.map_degLog, hevX] at hmap_poly
  refine PowerSeries.ext fun j ↦ ?_
  have hc := congrArg (PowerSeries.coeff j) hmap_poly
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk, RingHom.map_mul,
    RingHom.map_mul, hev, map_intCast, RingHom.map_pow, hevX] at hc
  rw [show PowerSeries.coeff j (algebraMap ℚ R (1 / (k.factorial : ℚ)) •
      PowerSeries.degLog lam ^ k) =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) * PowerSeries.coeff j (PowerSeries.degLog lam ^ k) by
        exact (PowerSeries.coeff_smul (R := R) (S := R) j _ _).trans (smul_eq_mul _ _),
    PowerSeries.coeff_mk]
  exact hc

/-- Substitution of `PowerSeries.degLog lam` into any exponential generating series transforms
coefficients via `degenerateStirlingFirst`:
$[X^n]\, \bigl(\sum_m \frac{a_m}{m!} X^m\bigr)(L_\lambda(X))
= \frac{1}{n!} \sum_{m=0}^n S_{1,\lambda}(n, m)\, a_m$. -/
theorem coeff_subst_degLog {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (a : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.mk fun m ↦ algebraMap ℚ R (1 / (m.factorial : ℚ)) * a m).subst
          (PowerSeries.degLog lam)) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        ∑ m ∈ Finset.range (n + 1), degenerateStirlingFirst lam n m * a m := by
  have hsub : PowerSeries.HasSubst (PowerSeries.degLog lam) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [PowerSeries.coeff_subst' hsub]
  have hfin : (fun m : ℕ ↦ PowerSeries.coeff m (PowerSeries.mk fun j ↦
      algebraMap ℚ R (1 / (j.factorial : ℚ)) * a j) •
      PowerSeries.coeff n (PowerSeries.degLog lam ^ m)).support ⊆
      (Finset.range (n + 1) : Set ℕ) := by
    intro m hm
    rw [Function.mem_support] at hm; rw [Finset.mem_coe, Finset.mem_range]; by_contra hnot; apply hm
    have hord := PowerSeries.le_order_pow_of_constantCoeff_eq_zero m
      (PowerSeries.constantCoeff_degLog lam)
    rw [PowerSeries.coeff_of_lt_order n
      (lt_of_lt_of_le (by exact_mod_cast Nat.le_of_not_lt hnot) hord), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hfin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [PowerSeries.coeff_mk, smul_eq_mul]
  have hid := congrArg (PowerSeries.coeff n) (inv_factorial_smul_degLog_pow lam m)
  rw [PowerSeries.coeff_smul (R := R) (S := R) n, smul_eq_mul, PowerSeries.coeff_mk] at hid
  rw [show algebraMap ℚ R (1 / (m.factorial : ℚ)) * a m * PowerSeries.coeff n
      (PowerSeries.degLog lam ^ m) =
      a m * (algebraMap ℚ R (1 / (m.factorial : ℚ)) *
        PowerSeries.coeff n (PowerSeries.degLog lam ^ m)) by ring, hid, degenerateStirlingFirst_def]
  ring

/-- Formal inverse identity
$e_\lambda^{-1}(\log_\lambda(1 - xX)) = (1 - xX)^{-1}$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem degExp_neg_one_subst_degCompositionalLog_neg_mul_X {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam x : R) :
    (PowerSeries.degExp lam (-1)).subst
        ((degCompositionalLog lam).subst (-(PowerSeries.C x * PowerSeries.X))) =
      PowerSeries.rescale x (PowerSeries.invOneSubPow R 1).val := by
  have hsub1 : PowerSeries.HasSubst (degCompositionalLog lam) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hsub2 : PowerSeries.HasSubst (-(PowerSeries.C x * PowerSeries.X)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hlog : (PowerSeries.degExp lam (-1)).subst (degCompositionalLog lam) =
      PowerSeries.rescale (-1 : R) (PowerSeries.invOneSubPow R 1).val := by
    rw [degExp_subst_degCompositionalLog]
    have hq : (PowerSeries.exp ℚ).subst (PowerSeries.C (-1 : ℚ) * PowerSeries.log ℚ) =
        PowerSeries.rescale (-1 : ℚ) (PowerSeries.invOneSubPow ℚ 1).val := by
      rw [PowerSeries.subst_exp_C_mul_log, show (-1 : ℚ) = -((1 : ℕ) : ℚ) by norm_num,
        PowerSeries.binomialSeries_neg_natCast]
      rfl
    have hsubq : PowerSeries.HasSubst (PowerSeries.C (-1 : ℚ) * PowerSeries.log ℚ) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [PowerSeries.constantCoeff_log])
    have hmap := congrArg (MvPowerSeries.map (algebraMap ℚ R)) hq
    rw [PowerSeries.map_subst hsubq (PowerSeries.exp ℚ)] at hmap
    change ((PowerSeries.exp ℚ).map (algebraMap ℚ R)).subst
        ((PowerSeries.C (-1 : ℚ) * PowerSeries.log ℚ).map (algebraMap ℚ R)) =
      (PowerSeries.rescale (-1 : ℚ) (PowerSeries.invOneSubPow ℚ 1).val).map
        (algebraMap ℚ R) at hmap
    rw [PowerSeries.map_exp, map_mul, PowerSeries.map_C, map_neg, map_one,
      PowerSeries.map_log] at hmap
    refine hmap.trans ?_
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose (S := ℚ) (d := 0),
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose (S := R) (d := 0),
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    simp [map_pow]
  rw [← PowerSeries.subst_comp_subst_apply hsub1 hsub2, hlog]
  have hres : (-(PowerSeries.C x * PowerSeries.X) : R⟦X⟧) = (-x) • PowerSeries.X := by
    rw [PowerSeries.smul_eq_C_mul, map_neg, neg_mul]
  rw [hres, ← PowerSeries.rescale_eq_subst, PowerSeries.rescale_rescale]
  simp only [neg_mul, one_mul, neg_neg]

/-- Convert a real exponential generating series `HasSum` on $|t| < r$ ($r > 0$) into
`HasFPowerSeriesAt` at $0$. -/
theorem hasFPowerSeriesAt_of_hasSum_ev {f : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hsum : ∀ t : ℝ, |t| < r → HasSum (fun n : ℕ ↦ c n * (t ^ n / (n.factorial : ℝ))) (f t)) :
    HasFPowerSeriesAt f
      (FormalMultilinearSeries.ofScalars ℝ fun n : ℕ ↦ c n / (n.factorial : ℝ)) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ fun n : ℕ ↦ c n / (n.factorial : ℝ)
  let s : ℝ≥0 := ⟨r / 2, by positivity⟩
  have hs_lt : |(r / 2 : ℝ)| < r := by rw [abs_of_pos (by positivity)]; linarith
  obtain ⟨B, hB⟩ := ((hsum (r / 2) hs_lt).summable.tendsto_atTop_zero.norm).bddAbove_range
  have hbound : ∀ n : ℕ, ‖p n‖ * (s : ℝ) ^ n ≤ B := fun n ↦ by
    have hs_eq : (s : ℝ) = r / 2 := rfl
    rw [show ‖p n‖ * (s : ℝ) ^ n = ‖c n * ((r / 2) ^ n / (n.factorial : ℝ))‖ by
      dsimp [p]
      rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, hs_eq,
        abs_div, abs_mul, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < r / 2),
        abs_of_nonneg (Nat.cast_nonneg n.factorial : 0 ≤ (n.factorial : ℝ))]
      ring]
    exact hB ⟨n, rfl⟩
  have hsr : (s : ℝ≥0∞) = ENNReal.ofReal (r / 2) := ENNReal.ofReal_coe_nnreal.symm
  refine ⟨ENNReal.ofReal (r / 2),
    HasFPowerSeriesOnBall.mk ?_ (ENNReal.ofReal_pos.mpr (by positivity)) fun {t} ht ↦ ?_⟩
  · rw [← hsr]
    exact FormalMultilinearSeries.le_radius_of_bound p B hbound
  · have htabs : |t| < r := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_lt_ofReal_iff (by positivity)] at ht
      linarith
    rw [zero_add]
    refine (hsum t htabs).congr_fun fun n ↦ ?_
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]; ring

end TaylorComposition

/-! ### Degenerate logarithm parameterization -/

section DegLogParam

/-- Parameterization $L_\lambda(t) = \frac{1}{\lambda} \log(1 + \lambda t)$ for
$\lambda \neq 0$, continuously extended at $\lambda = 0$ by $L_0(t) = t$. -/
noncomputable def degLogParam (lam t : ℝ) : ℝ :=
  if lam = 0 then t else Real.log (1 + lam * t) / lam

/-- Definitional formula for `degLogParam`. -/
theorem degLogParam_def (lam t : ℝ) :
    degLogParam lam t = if lam = 0 then t else Real.log (1 + lam * t) / lam := (rfl)

@[simp]
theorem degLogParam_zero_left (t : ℝ) : degLogParam 0 t = t := by simp [degLogParam_def]

@[simp]
theorem degLogParam_zero_arg (lam : ℝ) : degLogParam lam 0 = 0 := by
  by_cases h : lam = 0 <;> simp [degLogParam_def, h]

/-- Evaluation for nonzero $\lambda$: $L_\lambda(t) = \frac{1}{\lambda} \log(1 + \lambda t)$. -/
theorem degLogParam_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    degLogParam lam t = Real.log (1 + lam * t) / lam := by simp [degLogParam_def, hlam]

/-- Exact exponential representation $e_\lambda^x(t) = \exp(L_\lambda(t) x)$ whenever
$1 + \lambda t > 0$. -/
theorem degenerateExp_eq_exp_degLogParam {lam : ℝ} (x t : ℝ) (hpos : 0 < 1 + lam * t) :
    Real.degenerateExp lam x t = Real.exp (degLogParam lam t * x) := by
  by_cases hlam : lam = 0
  · subst hlam; simp [mul_comm]
  · rw [Real.degenerateExp_of_ne_zero hlam, degLogParam_of_ne_zero hlam, Real.rpow_def_of_pos hpos]
    congr 1; ring

/-- Analyticity of `degLogParam lam` at $0$ for every $\lambda \in \mathbb{R}$. -/
theorem analyticAt_degLogParam (lam : ℝ) : AnalyticAt ℝ (degLogParam lam) 0 := by
  by_cases hlam : lam = 0
  · subst hlam; rw [show degLogParam 0 = id from funext degLogParam_zero_left]; exact analyticAt_id
  · rw [show degLogParam lam = fun t ↦ Real.log (1 + lam * t) / lam from
      funext (degLogParam_of_ne_zero hlam)]
    have hlin : AnalyticAt ℝ (fun t : ℝ ↦ (1 : ℝ) + lam * t) 0 := by fun_prop
    exact (hlin.log (by norm_num)).div (analyticAt_const (𝕜 := ℝ)) hlam

/-- The formal Taylor series of `degLogParam lam` at $0$ equals `PowerSeries.degLog lam`. -/
theorem taylorSeries_degLogParam (lam : ℝ) :
    TauCeti.taylorSeries (degLogParam lam) 0 = PowerSeries.degLog lam := by
  by_cases hlam : lam = 0
  · subst hlam
    rw [show degLogParam 0 = fun t : ℝ ↦ t - 0 from funext fun t ↦ by simp,
      TauCeti.taylorSeries_sub_const, PowerSeries.degLog_zero]
  · have han := analyticAt_degLogParam lam
    have hpos : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 < 1 + lam * t := by
      have hc : Continuous (fun t : ℝ ↦ (1 : ℝ) + lam * t) := by fun_prop
      exact (hc.tendsto 0).eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) + lam * 0 ∈ Set.Ioi 0))
    have hderiv_ev : (fun t : ℝ ↦ (1 + lam * t) * deriv (degLogParam lam) t) =ᶠ[𝓝 0] 1 := by
      filter_upwards [hpos] with t ht
      have h1 : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) + lam * u) lam t := by
        simpa only [zero_add, mul_one] using
          ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul lam)).congr_of_eventuallyEq
            (Eventually.of_forall fun u ↦ by simp)
      have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + lam * u)) (lam / (1 + lam * t)) t := by
        simpa [mul_comm] using h1.log ht.ne'
      have hg : HasDerivAt (degLogParam lam) ((lam / (1 + lam * t)) / lam) t :=
        (hlog.div_const lam).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ degLogParam_of_ne_zero hlam u)
      rw [hg.deriv, div_div, mul_comm (1 + lam * t) lam, ← div_div, div_self hlam, one_div,
        mul_inv_cancel₀ ht.ne', Pi.one_apply]
    have hlin_an : AnalyticAt ℝ (fun t : ℝ ↦ (1 : ℝ) + lam * t) 0 := by fun_prop
    have hts := TauCeti.taylorSeries_congr hderiv_ev
    rw [show (fun t : ℝ ↦ (1 + lam * t) * deriv (degLogParam lam) t) =
          (fun t : ℝ ↦ 1 + lam * t) * deriv (degLogParam lam) from rfl,
      TauCeti.taylorSeries_mul hlin_an han.deriv, TauCeti.taylorSeries_one,
      ← AnalyticAt.derivative_taylorSeries han] at hts
    have hlin_ts : TauCeti.taylorSeries (fun t : ℝ ↦ (1 : ℝ) + lam * t) 0 =
        1 + PowerSeries.C lam * PowerSeries.X := by
      have h1_an : AnalyticAt ℝ (fun _ : ℝ ↦ (1 : ℝ)) 0 := analyticAt_const
      have h2_an : AnalyticAt ℝ (fun t : ℝ ↦ lam * t) 0 := by fun_prop
      have hmul_id : TauCeti.taylorSeries (fun t : ℝ ↦ lam * t) 0 =
          PowerSeries.C lam * PowerSeries.X := by
        rw [show (fun t : ℝ ↦ lam * t) = lam • (fun t : ℝ ↦ t - (0 : ℝ)) from
              funext fun t ↦ by simp [smul_eq_mul],
          TauCeti.taylorSeries_smul, TauCeti.taylorSeries_sub_const, PowerSeries.smul_eq_C_mul]
      rw [show (fun t : ℝ ↦ (1 : ℝ) + lam * t) = (fun _ ↦ 1) + fun t : ℝ ↦ lam * t from rfl,
        TauCeti.taylorSeries_add h1_an h2_an, TauCeti.taylorSeries_const, map_one, hmul_id]
    rw [hlin_ts] at hts
    have hdeg_deriv :
        (1 + PowerSeries.C lam * PowerSeries.X) * PowerSeries.derivative (PowerSeries.degLog lam) =
          1 := by
      have hdr : PowerSeries.derivative (PowerSeries.degLog lam) =
          PowerSeries.mk fun k : ℕ ↦ (-lam) ^ k := by
        ext k
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_degLog_succ, PowerSeries.coeff_mk]
        have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
        simp only [eq_ratCast]; push_cast; field_simp [hk]
      rw [hdr]; ext n; cases n with
      | zero => simp [add_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      | succ n =>
        simp [add_mul, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, pow_succ']
    let d : ℝ⟦X⟧ := TauCeti.taylorSeries (degLogParam lam) 0 - PowerSeries.degLog lam
    have hunit : IsUnit (1 + PowerSeries.C lam * PowerSeries.X) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp
    have hd0 : PowerSeries.derivative d = 0 :=
      hunit.mul_right_eq_zero.mp (by dsimp [d]; rw [map_sub, mul_sub, hts, hdeg_deriv, sub_self])
    have hd_zero : d = 0 := by
      ext n; cases n with
      | zero =>
        dsimp [d]
        rw [map_sub, TauCeti.coeff_taylorSeries, iterate_zero, id_eq, degLogParam_zero_arg,
          PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_degLog, map_zero,
          sub_self]
      | succ n =>
        have hc := congrArg (PowerSeries.coeff n) hd0
        rw [PowerSeries.coeff_derivative, map_zero] at hc
        exact mul_eq_zero.mp hc |>.resolve_right (by positivity)
    exact sub_eq_zero.mp hd_zero

/-- Convergent real power series for `degLogParam lam` whenever $|\lambda t| < 1$. -/
theorem hasSum_degLogParam {lam t : ℝ} (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ (daeheeNumber n : ℝ) * lam ^ n * t ^ (n + 1) / (n.factorial : ℝ))
      (degLogParam lam t) := by
  by_cases hlam : lam = 0
  · subst hlam; simp only [degLogParam_zero_left]
    refine (hasSum_single (0 : ℕ) (f := fun n : ℕ ↦ if n = 0 then t else 0)
      fun n hn ↦ by simp [hn]).congr_fun fun n ↦ ?_
    cases n with
    | zero => simp [daeheeNumber_zero]
    | succ n => simp
  · by_cases ht0 : t = 0
    · subst ht0; simp only [degLogParam_zero_arg, pow_succ, mul_zero, zero_div]; exact hasSum_zero
    · have hd := (Real.hasSum_daeheeNumber_div_factorial ht (mul_ne_zero hlam ht0)).mul_left t
      refine hd.congr_fun (fun n ↦ ?_) |>.trans_eq ?_
      · rw [mul_pow]; ring
      · rw [degLogParam_of_ne_zero hlam]; field_simp [hlam, ht0]

end DegLogParam

end Papers.arxiv_2410_09394
