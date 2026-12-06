module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Shengbo Zhao, "Omega Theorems
   for Logarithmic Derivatives of Zeta and L-functions Near the 1-line", arXiv:2404.17250,
   https://arxiv.org/abs/2404.17250. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17250.ApproxLogDeriv

import Papers.arxiv_2404_17250.DirichletLineResonator
import Papers.arxiv_2404_17250.ZetaResonatorMoments
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv

/-!
# Counterexample to the Literal `O(log q)` Bound of Lemma 2.2 Under Unbounded `Y`

This module formally refutes the literal Part 1 conclusion of Lemma 2.2 (`\label{approximateL}`,
`PNMLB.tex:294-309`) when no upper bound on `Y` relative to `q` is
imposed, showing that `‖logDeriv χ.LFunction (σ_A(q) + iξ)‖ ≤ C * Real.log q / (σ_A(q) - σ₀)`
cannot hold uniformly over all `Y ≥ 3` and `ξ ∈ [t - Y, t + Y]` even for `q = 3` and `χ ≠ 1`
under `χ.RiemannHypothesis` (or `GeneralizedRiemannHypothesis`), using only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `not_exists_norm_logDeriv_LFunction_le_of_isZeroFreeRect_of_riemannHypothesis`: disproof of
  the literal `O(log q / (σ_A(q) - σ₀))` conclusion of Lemma 2.2, Part 1 at `q = 3` and `χ ≠ 1`
  under explicit `(hRH : χ.RiemannHypothesis)`, proved via `DirichletLineResonator` under
  standard Lean axioms only.
- `not_exists_norm_logDeriv_LFunction_le_of_isZeroFreeRect_of_generalizedRiemannHypothesis`:
  corresponding disproof of the full universally quantified literal statement of Lemma 2.2, Part 1
  under explicit `(hGRH : GeneralizedRiemannHypothesis)`.

## Source correspondence

- `PNMLB.tex` (`arXiv:2404.17250v1`), Section 2, Lemma 2.2 (`\label{approximateL}`, lines 294–309).

## Formalization Notes

See `README.md#formalization-notes` §2: in `PNMLB.tex:307`, `[Koukoulopoulos2019, Lemma 11.4]`
is cited with `O(log q)` instead of `O(log (q * (|ξ| + 2)))`. Without either a polynomial cap
such as `Y ≤ 3 * q` (`exists_norm_logDeriv_LFunction_le_of_isZeroFreeRect_of_le`) or the
`log (q * (Y + 4))` factor (`exists_norm_logDeriv_LFunction_le_of_isZeroFreeRect`), the literal
statement fails as `Y = |ξ| → ∞` because `logDeriv χ.LFunction (3/4 + iξ)` is unbounded along
the line `Re s = 3/4`.
-/

public section

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology ArithmeticFunction LSeries.notation

namespace Papers.arxiv_2404_17250

/-! ### 1. Left-Line Upper Bound Along `Re w = 3/4` -/

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun T ↦ ∑ i ∈ s, f i T) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha, zero_add] using
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_aux {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, Integrable (f i)) :
    ∫ x : ℝ, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma norm_charPlus_le_one (χ : DirichletCharacter ℂ 3) (U : Finset ℕ) :
    ‖charPlus χ U‖ ≤ 1 := by
  rw [charPlus_def, Complex.norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun p _ ↦ χ.norm_le_one p)

private lemma norm_charMinus_le_one (χ : DirichletCharacter ℂ 3) (V : Finset ℕ) :
    ‖charMinus χ V‖ ≤ 1 := by
  rw [charMinus_def, Complex.norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
    (fun p _ ↦ by rw [norm_star]; exact χ.norm_le_one p)

private lemma lhs_integral_norm_le
    {χ : DirichletCharacter ℂ 3}
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 < p)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hbd_line : ∀ ξ : ℝ, ‖logDeriv χ.LFunction ((3 / 4 : ℂ) + (ξ : ℂ) * I)‖ ≤ M) :
    ∀ᶠ T : ℝ in atTop,
      ‖∫ y : ℝ, (-logDeriv χ.LFunction ((3 / 4 : ℂ) + (y : ℂ) * I)) *
          resPlus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) *
          resMinus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) *
          gaussFactor T ((3 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
        (M + 1 / 4) * ((2 : ℝ) ^ S.card) * (T * Real.sqrt (2 * Real.pi)) := by
  have hS_pr : ∀ p ∈ S, p.Prime := fun p hp ↦ (hS p hp).1
  set offPairs := (S.powerset ×ˢ S.powerset).filter fun uv ↦ uv.1 ≠ uv.2
  have hterm_zero : ∀ uv ∈ offPairs, Tendsto (fun T : ℝ ↦
      gaussianWindow (T * Real.log ((gProd uv.1 : ℝ) / (gProd uv.2 : ℝ)))) atTop (𝓝 0) := by
    intro uv huv
    have hmem := Finset.mem_filter.mp huv
    have hpair := Finset.mem_product.mp hmem.1
    have hU := Finset.mem_powerset.mp hpair.1
    have hV := Finset.mem_powerset.mp hpair.2
    have hg_ne : gProd uv.1 ≠ gProd uv.2 := fun hEq ↦ hmem.2 (gProd_inj hS_pr hU hV hEq)
    have hrat_pos : 0 < (gProd uv.1 : ℝ) / (gProd uv.2 : ℝ) := by
      have := gProd_pos hS_pr hU; have := gProd_pos hS_pr hV; positivity
    have hrat_ne1 : (gProd uv.1 : ℝ) / (gProd uv.2 : ℝ) ≠ 1 := fun h1 ↦ by
      have hg_pos2 : (0 : ℝ) < (gProd uv.2 : ℝ) := by exact_mod_cast gProd_pos hS_pr hV
      have hcast : (gProd uv.1 : ℝ) = (gProd uv.2 : ℝ) :=
        (div_eq_one_iff_eq hg_pos2.ne').mp h1
      exact hg_ne (by exact_mod_cast hcast)
    have hlog_ne : Real.log ((gProd uv.1 : ℝ) / (gProd uv.2 : ℝ)) ≠ 0 := fun h0 ↦
      hrat_ne1 ((Real.log_eq_zero.mp h0).resolve_left hrat_pos.ne' |>.resolve_right (by linarith))
    have hsq : Tendsto (fun T : ℝ ↦
        -(T * Real.log ((gProd uv.1 : ℝ) / (gProd uv.2 : ℝ))) ^ 2 / 2) atTop atBot := by
      have hmul : Tendsto (fun T : ℝ ↦ T * |Real.log ((gProd uv.1 : ℝ) / (gProd uv.2 : ℝ))|)
          atTop atTop :=
        tendsto_id.atTop_mul_const (abs_pos.mpr hlog_ne)
      have hev_abs : ∀ᶠ T : ℝ in atTop,
          T * |Real.log ((gProd uv.1 : ℝ) / (gProd uv.2 : ℝ))| =
            |T * Real.log ((gProd uv.1 : ℝ) / (gProd uv.2 : ℝ))| :=
        (eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ by rw [abs_mul, abs_of_nonneg hT]
      have hnorm : Tendsto (fun T : ℝ ↦
          (|T * Real.log ((gProd uv.1 : ℝ) / (gProd uv.2 : ℝ))|) ^ 2 / 2) atTop atTop :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (hmul.congr' hev_abs)).atTop_div_const (by norm_num)
      simpa only [Function.comp_def, neg_div, sq_abs] using tendsto_neg_atTop_atBot.comp hnorm
    simpa only [Function.comp_def, gaussianWindow_def] using Real.tendsto_exp_atBot.comp hsq
  have hsum_zero : Tendsto (fun T : ℝ ↦
      ∑ uv ∈ offPairs, M * gaussianWindow (T * Real.log ((gProd uv.1 : ℝ) / (gProd uv.2 : ℝ))))
      atTop (𝓝 0) := by
    have h1 := tendsto_finset_sum_zero offPairs fun uv huv ↦ by
      simpa only [mul_zero] using (hterm_zero uv huv).const_mul M
    exact h1
  have hev_off : ∀ᶠ T : ℝ in atTop,
      (∑ uv ∈ offPairs, M * gaussianWindow (T * Real.log ((gProd uv.1 : ℝ) / (gProd uv.2 : ℝ)))) ≤
        (1 / 4 : ℝ) * (2 : ℝ) ^ S.card :=
    hsum_zero.eventually (ge_mem_nhds (mul_pos (by norm_num) (pow_pos zero_lt_two _)))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hev_off] with T hT hoff_le
  have hT_pos : 0 < T := by linarith
  have hgf_re : ∀ y : ℝ,
      gaussFactor T ((3 / 4 : ℂ) + (y : ℂ) * I) = (gaussianWindow (y / T) : ℂ) :=
    gaussFactor_vertical_three_quarters T
  have hres_re : ∀ y : ℝ,
      resPlus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) *
        resMinus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) =
        ((‖resPlus S χ ((3 / 4 : ℂ) + (y : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) := fun y ↦ by
    rw [resMinus_three_quarters_eq_star S hS_pr χ y, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have heq_sum : (fun y : ℝ ↦
      resPlus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) *
        resMinus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) * (gaussianWindow (y / T) : ℂ)) =
      fun y : ℝ ↦ ∑ U ∈ S.powerset, ∑ V ∈ S.powerset,
        charPlus χ U * charMinus χ V *
          (gProd U : ℂ) ^ (-(y : ℂ) * I) * (gProd V : ℂ) ^ ((y : ℂ) * I) *
          (gaussianWindow (y / T) : ℂ) := by
    ext y
    rw [resPlus_eq_sum S hS_pr, resMinus_eq_sum S hS_pr, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun V _ ↦ ?_
    have hsub1 : (3 / 4 : ℂ) - ((3 / 4 : ℂ) + (y : ℂ) * I) = -(y : ℂ) * I := by ring
    have hsub2 : ((3 / 4 : ℂ) + (y : ℂ) * I) - (3 / 4 : ℂ) = (y : ℂ) * I := by ring
    rw [hsub1, hsub2]; ring
  have hterm_int : ∀ U ∈ S.powerset, ∀ V ∈ S.powerset,
      Integrable (fun y : ℝ ↦
        charPlus χ U * charMinus χ V *
          (gProd U : ℂ) ^ (-(y : ℂ) * I) * (gProd V : ℂ) ^ ((y : ℂ) * I) *
          (gaussianWindow (y / T) : ℂ)) := fun U hU V hV ↦ by
    have hgU_pos : (0 : ℝ) < (gProd U : ℝ) := by
      exact_mod_cast gProd_pos hS_pr (Finset.mem_powerset.mp hU)
    have hgV_pos : (0 : ℝ) < (gProd V : ℝ) := by
      exact_mod_cast gProd_pos hS_pr (Finset.mem_powerset.mp hV)
    have hcont : Continuous (fun y : ℝ ↦
        charPlus χ U * charMinus χ V *
          (gProd U : ℂ) ^ (-(y : ℂ) * I) * (gProd V : ℂ) ^ ((y : ℂ) * I) *
          (gaussianWindow (y / T) : ℂ)) :=
      (((continuous_const.mul (continuous_const.cpow
        (continuous_ofReal.neg.mul continuous_const)
        (fun _ ↦ Or.inl (by simpa using hgU_pos)))).mul
        (continuous_const.cpow (continuous_ofReal.mul continuous_const)
          (fun _ ↦ Or.inl (by simpa using hgV_pos)))).mul
          (continuous_ofReal.comp (continuous_gaussianWindow.comp (continuous_id.div_const T))))
    refine ((integrable_exp_neg_div_sq hT_pos).const_mul 1).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have hc1 : ‖charPlus χ U‖ ≤ 1 := norm_charPlus_le_one χ U
    have hc2 : ‖charMinus χ V‖ ≤ 1 := norm_charMinus_le_one χ V
    have hnU : ‖(gProd U : ℂ) ^ (-(y : ℂ) * I)‖ = 1 := by
      rw [Complex.norm_natCast_cpow_of_pos (gProd_pos hS_pr (Finset.mem_powerset.mp hU))]
      simp
    have hnV : ‖(gProd V : ℂ) ^ ((y : ℂ) * I)‖ = 1 := by
      rw [Complex.norm_natCast_cpow_of_pos (gProd_pos hS_pr (Finset.mem_powerset.mp hV))]
      simp
    have hgw : ‖(gaussianWindow (y / T) : ℂ)‖ = Real.exp (-y ^ 2 / (2 * T ^ 2)) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gaussianWindow_pos _),
        gaussianWindow_def]
      congr 1; ring
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hnU, hnV, hgw, mul_one, mul_one, one_mul]
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (norm_nonneg _) hc2).trans hc1) (Real.exp_pos _).le).trans_eq
      (one_mul _)
  have hnorm_le_int :
      ‖∫ y : ℝ, (-logDeriv χ.LFunction ((3 / 4 : ℂ) + (y : ℂ) * I)) *
          resPlus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) *
          resMinus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) *
          gaussFactor T ((3 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
        M * (∫ y : ℝ, resPlus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) *
          resMinus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) *
          (gaussianWindow (y / T) : ℂ)).re := by
    have hcongr_int :
        (fun y : ℝ ↦ resPlus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) *
          resMinus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) * (gaussianWindow (y / T) : ℂ)) =
        fun y : ℝ ↦ ((‖resPlus S χ ((3 / 4 : ℂ) + (y : ℂ) * I)‖ ^ 2 *
          gaussianWindow (y / T) : ℝ) : ℂ) := by
      ext y; rw [hres_re y, Complex.ofReal_mul]
    have hint_re :
        (∫ y : ℝ, resPlus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) *
          resMinus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) *
          (gaussianWindow (y / T) : ℂ)).re =
        ∫ y : ℝ, ‖resPlus S χ ((3 / 4 : ℂ) + (y : ℂ) * I)‖ ^ 2 * gaussianWindow (y / T) := by
      have hof :
          ((∫ y : ℝ, ‖resPlus S χ ((3 / 4 : ℂ) + (y : ℂ) * I)‖ ^ 2 *
              gaussianWindow (y / T) : ℝ) : ℂ) =
            ∫ y : ℝ, ((‖resPlus S χ ((3 / 4 : ℂ) + (y : ℂ) * I)‖ ^ 2 *
              gaussianWindow (y / T) : ℝ) : ℂ) :=
        integral_ofReal.symm
      rw [hcongr_int, ← hof, Complex.ofReal_re]
    rw [hint_re, ← integral_const_mul]
    refine norm_integral_le_integral_norm _ |>.trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (Filter.Eventually.of_forall fun y ↦ ?_))
    · have hint_c : Integrable (fun y : ℝ ↦
          resPlus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) *
            resMinus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) * (gaussianWindow (y / T) : ℂ)) := by
        rw [heq_sum]
        exact integrable_finset_sum_aux _ fun U hU ↦ integrable_finset_sum_aux _ fun V hV ↦
          hterm_int U hU V hV
      rw [hcongr_int] at hint_c
      simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hint_c.re.const_mul M
    · dsimp only
      rw [norm_mul, norm_mul, norm_mul, norm_neg, resMinus_three_quarters_eq_star S hS_pr χ y,
        norm_star, mul_assoc ‖logDeriv χ.LFunction ((3 / 4 : ℂ) + (y : ℂ) * I)‖, ← sq,
        hgf_re y, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gaussianWindow_pos _),
        mul_assoc ‖logDeriv χ.LFunction ((3 / 4 : ℂ) + (y : ℂ) * I)‖]
      exact mul_le_mul_of_nonneg_right (hbd_line y)
        (mul_nonneg (sq_nonneg _) (gaussianWindow_nonneg _))
  have heval_sum :
      (∫ y : ℝ, resPlus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) *
        resMinus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) * (gaussianWindow (y / T) : ℂ)) =
      ∑ U ∈ S.powerset, ∑ V ∈ S.powerset,
        charPlus χ U * charMinus χ V *
          ((T * Real.sqrt (2 * Real.pi) *
            gaussianWindow (T * Real.log ((gProd U : ℝ) / (gProd V : ℝ))) : ℝ) : ℂ) := by
    rw [heq_sum, integral_finset_sum_aux _ fun U hU ↦ integrable_finset_sum_aux _ fun V hV ↦
      hterm_int U hU V hV]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    rw [integral_finset_sum_aux _ fun V hV ↦ hterm_int U hU V hV]
    refine Finset.sum_congr rfl fun V hV ↦ ?_
    have hgU_pos : (0 : ℝ) < (gProd U : ℝ) := by
      exact_mod_cast gProd_pos hS_pr (Finset.mem_powerset.mp hU)
    have hgV_pos : (0 : ℝ) < (gProd V : ℝ) := by
      exact_mod_cast gProd_pos hS_pr (Finset.mem_powerset.mp hV)
    have hterm_eq : (fun y : ℝ ↦ charPlus χ U * charMinus χ V *
        (gProd U : ℂ) ^ (-(y : ℂ) * I) * (gProd V : ℂ) ^ ((y : ℂ) * I) *
        (gaussianWindow (y / T) : ℂ)) =
        fun y : ℝ ↦ (charPlus χ U * charMinus χ V) *
          ((((gProd U : ℝ) / (gProd V : ℝ) : ℝ) : ℂ) ^ (-(y : ℂ) * I) *
            (gaussianWindow (y / T) : ℂ)) := by
      ext y
      have hpow : (gProd U : ℂ) ^ (-(y : ℂ) * I) * (gProd V : ℂ) ^ ((y : ℂ) * I) =
          (((gProd U : ℝ) / (gProd V : ℝ) : ℝ) : ℂ) ^ (-(y : ℂ) * I) := by
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (gProd_pos hS_pr
              (Finset.mem_powerset.mp hU)).ne'),
          Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (gProd_pos hS_pr
            (Finset.mem_powerset.mp hV)).ne'),
          Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_pos hgU_pos hgV_pos).ne'),
          ← Complex.exp_add, ← Complex.ofReal_natCast (gProd U),
          ← Complex.ofReal_natCast (gProd V), ← Complex.ofReal_log hgU_pos.le,
          ← Complex.ofReal_log hgV_pos.le,
          ← Complex.ofReal_log (div_pos hgU_pos hgV_pos).le, Real.log_div hgU_pos.ne' hgV_pos.ne']
        congr 1; push_cast; ring
      calc charPlus χ U * charMinus χ V * (gProd U : ℂ) ^ (-(y : ℂ) * I) *
            (gProd V : ℂ) ^ ((y : ℂ) * I) * (gaussianWindow (y / T) : ℂ)
          = (charPlus χ U * charMinus χ V) *
              (((gProd U : ℂ) ^ (-(y : ℂ) * I) * (gProd V : ℂ) ^ ((y : ℂ) * I)) *
                (gaussianWindow (y / T) : ℂ)) := by ring
        _ = (charPlus χ U * charMinus χ V) *
              ((((gProd U : ℝ) / (gProd V : ℝ) : ℝ) : ℂ) ^ (-(y : ℂ) * I) *
                (gaussianWindow (y / T) : ℂ)) := by rw [hpow]
    rw [hterm_eq, integral_const_mul,
      integral_rpow_neg_im_mul_gaussianWindow _ (div_pos hgU_pos hgV_pos) hT_pos]
  have hre_le :
      (∑ U ∈ S.powerset, ∑ V ∈ S.powerset,
        charPlus χ U * charMinus χ V *
          ((T * Real.sqrt (2 * Real.pi) *
            gaussianWindow (T * Real.log ((gProd U : ℝ) / (gProd V : ℝ))) : ℝ) : ℂ)).re ≤
      ((2 : ℝ) ^ S.card) * (T * Real.sqrt (2 * Real.pi)) +
        (∑ uv ∈ offPairs,
          gaussianWindow (T * Real.log ((gProd uv.1 : ℝ) / (gProd uv.2 : ℝ)))) *
          (T * Real.sqrt (2 * Real.pi)) := by
    rw [← Finset.sum_product']
    have hsplit : S.powerset ×ˢ S.powerset =
        (S.powerset ×ˢ S.powerset).filter (fun uv ↦ uv.1 = uv.2) ∪ offPairs := by
      ext uv; simp only [offPairs, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint ((S.powerset ×ˢ S.powerset).filter (fun uv ↦ uv.1 = uv.2))
        offPairs := by
      rw [Finset.disjoint_filter]; intro uv _ h1 h2; exact h2 h1
    rw [hsplit, Finset.sum_union hdisj, Complex.add_re]
    refine add_le_add ?_ ?_
    · rw [Finset.sum_filter]
      have hdiag : (∑ uv ∈ S.powerset ×ˢ S.powerset,
          if uv.1 = uv.2 then charPlus χ uv.1 * charMinus χ uv.2 *
            ((T * Real.sqrt (2 * Real.pi) *
              gaussianWindow (T * Real.log ((gProd uv.1 : ℝ) / (gProd uv.2 : ℝ))) : ℝ) : ℂ)
          else 0) =
          ((((2 : ℝ) ^ S.card * (T * Real.sqrt (2 * Real.pi)) : ℝ)) : ℂ) := by
        rw [Finset.sum_product]
        dsimp only
        have hinner : ∀ U ∈ S.powerset, (∑ V ∈ S.powerset,
            if U = V then charPlus χ U * charMinus χ V *
              ((T * Real.sqrt (2 * Real.pi) *
                gaussianWindow (T * Real.log ((gProd U : ℝ) / (gProd V : ℝ))) : ℝ) : ℂ)
            else 0) = ((T * Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := fun U hU ↦ by
          rw [Finset.sum_ite_eq S.powerset U]; simp only [hU, ↓reduceIte]
          have hg_pos : (0 : ℝ) < (gProd U : ℝ) := by
            exact_mod_cast gProd_pos hS_pr (Finset.mem_powerset.mp hU)
          rw [div_self hg_pos.ne', Real.log_one, mul_zero,
            show gaussianWindow 0 = 1 by rw [gaussianWindow_def]; simp, mul_one]
          have hcm : charPlus χ U * charMinus χ U = 1 := by
            rw [charPlus_def, charMinus_def, ← Finset.prod_mul_distrib]
            refine Finset.prod_eq_one fun p hp ↦ ?_
            have hp_cop : p.Coprime 3 := by
              simpa only [gProd_def, Finset.prod_singleton] using
                gProd_coprime_three hS
                  (Finset.singleton_subset_iff.mpr (Finset.mem_powerset.mp hU hp))
            exact (dirichletChar_norm_eq_one_and_mul_star χ hp_cop).2
          rw [hcm, one_mul]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
        push_cast; ring
      rw [hdiag, Complex.ofReal_re]
    · rw [Complex.re_sum]
      calc ∑ uv ∈ offPairs, (charPlus χ uv.1 * charMinus χ uv.2 *
            ((T * Real.sqrt (2 * Real.pi) *
              gaussianWindow (T * Real.log ((gProd uv.1 : ℝ) / (gProd uv.2 : ℝ))) : ℝ) : ℂ)).re
          ≤ ∑ uv ∈ offPairs, ‖charPlus χ uv.1 * charMinus χ uv.2 *
              ((T * Real.sqrt (2 * Real.pi) *
                gaussianWindow (T * Real.log ((gProd uv.1 : ℝ) / (gProd uv.2 : ℝ))) : ℝ) : ℂ)‖ :=
            Finset.sum_le_sum fun _ _ ↦ Complex.re_le_norm _
        _ ≤ ∑ uv ∈ offPairs,
              gaussianWindow (T * Real.log ((gProd uv.1 : ℝ) / (gProd uv.2 : ℝ))) *
                (T * Real.sqrt (2 * Real.pi)) := by
            refine Finset.sum_le_sum fun uv _ ↦ ?_
            have hc1 : ‖charPlus χ uv.1‖ ≤ 1 := norm_charPlus_le_one χ uv.1
            have hc2 : ‖charMinus χ uv.2‖ ≤ 1 := norm_charMinus_le_one χ uv.2
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (by positivity) (gaussianWindow_nonneg _))]
            calc ‖charPlus χ uv.1‖ * ‖charMinus χ uv.2‖ *
                  (T * Real.sqrt (2 * Real.pi) *
                    gaussianWindow (T * Real.log ((gProd uv.1 : ℝ) / (gProd uv.2 : ℝ))))
                ≤ 1 * (T * Real.sqrt (2 * Real.pi) *
                    gaussianWindow (T * Real.log ((gProd uv.1 : ℝ) / (gProd uv.2 : ℝ)))) :=
                  mul_le_mul_of_nonneg_right
                    ((mul_le_of_le_one_right (norm_nonneg _) hc2).trans hc1)
                    (mul_nonneg (mul_nonneg hT_pos.le (Real.sqrt_nonneg _))
                      (gaussianWindow_nonneg _))
              _ = gaussianWindow (T * Real.log ((gProd uv.1 : ℝ) / (gProd uv.2 : ℝ))) *
                    (T * Real.sqrt (2 * Real.pi)) := by ring
        _ = (∑ uv ∈ offPairs,
              gaussianWindow (T * Real.log ((gProd uv.1 : ℝ) / (gProd uv.2 : ℝ)))) *
              (T * Real.sqrt (2 * Real.pi)) := by rw [Finset.sum_mul]
  rw [heval_sum] at hnorm_le_int
  calc ‖∫ y : ℝ, (-logDeriv χ.LFunction ((3 / 4 : ℂ) + (y : ℂ) * I)) *
          resPlus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) *
          resMinus S χ ((3 / 4 : ℂ) + (y : ℂ) * I) *
          gaussFactor T ((3 / 4 : ℂ) + (y : ℂ) * I)‖
      ≤ M * (((2 : ℝ) ^ S.card) * (T * Real.sqrt (2 * Real.pi)) +
          (∑ uv ∈ offPairs,
            gaussianWindow (T * Real.log ((gProd uv.1 : ℝ) / (gProd uv.2 : ℝ)))) *
            (T * Real.sqrt (2 * Real.pi))) :=
        hnorm_le_int.trans (mul_le_mul_of_nonneg_left hre_le hM_nn)
    _ = M * ((2 : ℝ) ^ S.card) * (T * Real.sqrt (2 * Real.pi)) +
          (∑ uv ∈ offPairs, M *
            gaussianWindow (T * Real.log ((gProd uv.1 : ℝ) / (gProd uv.2 : ℝ)))) *
            (T * Real.sqrt (2 * Real.pi)) := by
        rw [mul_add, ← mul_assoc M (∑ uv ∈ offPairs, _) _, Finset.mul_sum]; ring
    _ ≤ M * ((2 : ℝ) ^ S.card) * (T * Real.sqrt (2 * Real.pi)) +
          ((1 / 4 : ℝ) * (2 : ℝ) ^ S.card) * (T * Real.sqrt (2 * Real.pi)) := by
        gcongr
    _ = (M + 1 / 4) * ((2 : ℝ) ^ S.card) * (T * Real.sqrt (2 * Real.pi)) := by ring

/-! ### 2. Right-Line Lower Bound Along `Re w = 2` and Main Disproof -/

private noncomputable def erratumTerm (χ : DirichletCharacter ℂ 3) (T : ℝ) (k : ℕ)
    (U V : Finset ℕ) : ℂ :=
  if k = 0 then 0 else
    (Λ k : ℂ) * χ k * charPlus χ U * charMinus χ V *
      (((gProd U : ℝ) ^ (3 / 4 : ℝ) * (gProd V : ℝ) ^ (-3 / 4 : ℝ) : ℝ) : ℂ) *
      ((((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ)) ^ (-3 / 4 : ℝ) *
        gaussianWindow (T * Real.log ((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ))) : ℝ) : ℂ)

private lemma erratumTerm_simp {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (χ : DirichletCharacter ℂ 3) (T : ℝ) {k : ℕ} {U V : Finset ℕ}
    (hU : U ∈ S.powerset) (hV : V ∈ S.powerset) (hk : k ≠ 0) :
    erratumTerm χ T k U V =
      (Λ k : ℂ) * χ k * charPlus χ U * charMinus χ V *
        (((k : ℝ) ^ (-3 / 4 : ℝ) : ℝ) : ℂ) *
        (gaussianWindow (T * Real.log ((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ))) : ℂ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hgU_pos : (0 : ℝ) < (gProd U : ℝ) := by
    exact_mod_cast gProd_pos hS (Finset.mem_powerset.mp hU)
  have hgV_pos : (0 : ℝ) < (gProd V : ℝ) := by
    exact_mod_cast gProd_pos hS (Finset.mem_powerset.mp hV)
  have hpow_id : (gProd U : ℝ) ^ (3 / 4 : ℝ) * (gProd V : ℝ) ^ (-3 / 4 : ℝ) *
      ((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ)) ^ (-3 / 4 : ℝ) = (k : ℝ) ^ (-3 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos hgU_pos, Real.rpow_def_of_pos hgV_pos,
      Real.rpow_def_of_pos (div_pos (mul_pos hk_pos hgU_pos) hgV_pos),
      Real.rpow_def_of_pos hk_pos, ← Real.exp_add, ← Real.exp_add,
      Real.log_div (mul_pos hk_pos hgU_pos).ne' hgV_pos.ne',
      Real.log_mul hk_pos.ne' hgU_pos.ne']
    congr 1; ring
  simp only [erratumTerm, hk, ↓reduceIte]
  have h_eq : (((gProd U : ℝ) ^ (3 / 4 : ℝ) * (gProd V : ℝ) ^ (-3 / 4 : ℝ) : ℝ) : ℂ) *
      ((((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ)) ^ (-3 / 4 : ℝ) *
        gaussianWindow (T * Real.log ((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ))) : ℝ) : ℂ) =
      (((k : ℝ) ^ (-3 / 4 : ℝ) : ℝ) : ℂ) *
        (gaussianWindow (T * Real.log ((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ))) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    calc ((gProd U : ℝ) ^ (3 / 4 : ℝ) * (gProd V : ℝ) ^ (-3 / 4 : ℝ)) *
          (((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ)) ^ (-3 / 4 : ℝ) *
            gaussianWindow (T * Real.log ((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ))))
        = ((gProd U : ℝ) ^ (3 / 4 : ℝ) * (gProd V : ℝ) ^ (-3 / 4 : ℝ) *
            ((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ)) ^ (-3 / 4 : ℝ)) *
            gaussianWindow (T * Real.log ((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ))) := by ring
      _ = (k : ℝ) ^ (-3 / 4 : ℝ) *
            gaussianWindow (T * Real.log ((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ))) := by
          rw [hpow_id]
  calc (Λ k : ℂ) * χ k * charPlus χ U * charMinus χ V *
        (((gProd U : ℝ) ^ (3 / 4 : ℝ) * (gProd V : ℝ) ^ (-3 / 4 : ℝ) : ℝ) : ℂ) *
        ((((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ)) ^ (-3 / 4 : ℝ) *
          gaussianWindow (T * Real.log ((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ))) : ℝ) : ℂ)
      = (Λ k : ℂ) * χ k * charPlus χ U * charMinus χ V *
        ((((gProd U : ℝ) ^ (3 / 4 : ℝ) * (gProd V : ℝ) ^ (-3 / 4 : ℝ) : ℝ) : ℂ) *
          ((((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ)) ^ (-3 / 4 : ℝ) *
            gaussianWindow (T * Real.log ((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ))) : ℝ) : ℂ)) := by
          ring
    _ = (Λ k : ℂ) * χ k * charPlus χ U * charMinus χ V *
          (((k : ℝ) ^ (-3 / 4 : ℝ) : ℝ) : ℂ) *
          (gaussianWindow (T * Real.log ((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ))) : ℂ) := by
          rw [h_eq]; ring

private lemma sum_norm_offdiag_tail_le
    {χ : DirichletCharacter ℂ 3} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 < p)
    {T : ℝ} (hT : 1 ≤ T) {k : ℕ}
    (hk_ge : Nat.ceil (Real.exp 2 * (gProd S : ℝ)) + 1 ≤ k) :
    ∑ U ∈ S.powerset, ∑ V ∈ S.powerset,
        ‖if k * gProd U = gProd V then (0 : ℂ) else erratumTerm χ T k U V‖ ≤
      ((2 : ℝ) ^ S.card) ^ 2 * (gProd S : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-T ^ 2) *
        (Λ k / (k : ℝ) ^ (5 / 4 : ℝ)) := by
  have hS_pr : ∀ p ∈ S, p.Prime := fun p hp ↦ (hS p hp).1
  set M_S : ℕ := gProd S
  have hM_S_pos : 0 < M_S := gProd_pos hS_pr Finset.Subset.rfl
  have hk_pos_nat : 0 < k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos_nat
  calc ∑ U ∈ S.powerset, ∑ V ∈ S.powerset,
          ‖if k * gProd U = gProd V then (0 : ℂ) else erratumTerm χ T k U V‖
      ≤ ∑ _U ∈ S.powerset, ∑ _V ∈ S.powerset,
          (M_S : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-T ^ 2) * (Λ k / (k : ℝ) ^ (5 / 4 : ℝ)) := by
        refine Finset.sum_le_sum fun U hU ↦ Finset.sum_le_sum fun V hV ↦ ?_
        split_ifs with hdiag_eq
        · simp only [norm_zero]; positivity
        · rw [erratumTerm_simp hS_pr χ T hU hV hk_pos_nat.ne', norm_mul, norm_mul, norm_mul,
            norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hk_pos _),
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gaussianWindow_pos _)]
          have hc1 : ‖χ k‖ ≤ 1 := χ.norm_le_one k
          have hc2 : ‖charPlus χ U‖ ≤ 1 := norm_charPlus_le_one χ U
          have hc3 : ‖charMinus χ V‖ ≤ 1 := norm_charMinus_le_one χ V
          have hcoeff_le : Λ k * ‖χ k‖ * ‖charPlus χ U‖ * ‖charMinus χ V‖ ≤ Λ k := by
            have hmul1 : ‖χ k‖ * ‖charPlus χ U‖ * ‖charMinus χ V‖ ≤ 1 :=
              (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hc3).trans
                ((mul_le_of_le_one_right (norm_nonneg _) hc2).trans hc1)
            calc Λ k * ‖χ k‖ * ‖charPlus χ U‖ * ‖charMinus χ V‖
                = Λ k * (‖χ k‖ * ‖charPlus χ U‖ * ‖charMinus χ V‖) := by ring
              _ ≤ Λ k * 1 := mul_le_mul_of_nonneg_left hmul1 ArithmeticFunction.vonMangoldt_nonneg
              _ = Λ k := mul_one _
          have hgU_ge1 : (1 : ℝ) ≤ (gProd U : ℝ) := by
            exact_mod_cast gProd_pos hS_pr (Finset.mem_powerset.mp hU)
          have hgV_le : (gProd V : ℝ) ≤ (M_S : ℝ) := by
            have : gProd V ≤ M_S := by
              dsimp only [M_S]
              rw [gProd_def, gProd_def]
              exact Finset.prod_le_prod_of_subset_of_one_le (Finset.mem_powerset.mp hV)
                fun p hp _ ↦ (hS p hp).1.one_lt.le
            exact_mod_cast this
          have hgV_pos : (0 : ℝ) < (gProd V : ℝ) := by
            exact_mod_cast gProd_pos hS_pr (Finset.mem_powerset.mp hV)
          have hk_exp : Real.exp 2 * (M_S : ℝ) ≤ (k : ℝ) := by
            have h1 : Real.exp 2 * (M_S : ℝ) ≤ ((Nat.ceil (Real.exp 2 * (M_S : ℝ)) : ℕ) : ℝ) :=
              Nat.le_ceil _
            have h2 : (Nat.ceil (Real.exp 2 * (M_S : ℝ)) : ℝ) ≤ (k : ℝ) := by
              exact_mod_cast (by omega : Nat.ceil (Real.exp 2 * (M_S : ℝ)) ≤ k)
            linarith
          have hratio_ge : Real.exp 2 ≤ (k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ) := by
            calc Real.exp 2 = Real.exp 2 * (M_S : ℝ) / (M_S : ℝ) := by
                  field_simp [Nat.cast_ne_zero.mpr hM_S_pos.ne']
              _ ≤ (k : ℝ) / (M_S : ℝ) := div_le_div_of_nonneg_right hk_exp (by positivity)
              _ ≤ (k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ) := by
                  rw [div_le_div_iff₀ (by positivity) hgV_pos]
                  calc (k : ℝ) * (gProd V : ℝ) ≤ (k : ℝ) * (M_S : ℝ) := by gcongr
                    _ = (k : ℝ) * 1 * (M_S : ℝ) := by ring
                    _ ≤ (k : ℝ) * (gProd U : ℝ) * (M_S : ℝ) := by gcongr
          set u : ℝ := Real.log ((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ))
          have hu2 : 2 ≤ u := by
            have h := Real.log_le_log (Real.exp_pos 2) hratio_ge
            rwa [Real.log_exp] at h
          have hexp_gauss : gaussianWindow (T * u) ≤ Real.exp (-T ^ 2) * Real.exp (-u / 2) := by
            rw [gaussianWindow_def, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hT2 : 0 ≤ (T ^ 2 - 1 / 2) * (u ^ 2 - 4) :=
              mul_nonneg (by nlinarith) (by nlinarith)
            have hu2' : 0 ≤ (u - 2) ^ 2 := sq_nonneg _
            nlinarith
          have hexp_u : Real.exp (-u / 2) ≤ (M_S : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-1 / 2 : ℝ) := by
            have harg : Real.exp (-u / 2) =
                ((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ)) ^ (-1 / 2 : ℝ) := by
              dsimp only [u]; rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring
            rw [harg]
            have hlow : (k : ℝ) / (M_S : ℝ) ≤ (k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hgV_pos]
              calc (k : ℝ) * (gProd V : ℝ) ≤ (k : ℝ) * (M_S : ℝ) := by gcongr
                _ = (k : ℝ) * 1 * (M_S : ℝ) := by ring
                _ ≤ (k : ℝ) * (gProd U : ℝ) * (M_S : ℝ) := by gcongr
            have hr1 : ((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ)) ^ (-1 / 2 : ℝ) ≤
                ((k : ℝ) / (M_S : ℝ)) ^ (-1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by norm_num)
            have hr2 : ((k : ℝ) / (M_S : ℝ)) ^ (-1 / 2 : ℝ) =
                (M_S : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-1 / 2 : ℝ) := by
              rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
                Real.rpow_def_of_pos hk_pos, ← Real.exp_add,
                Real.log_div hk_pos.ne' (by positivity)]
              congr 1; ring
            exact hr1.trans_eq hr2
          have hk_54 : (k : ℝ) ^ (-3 / 4 : ℝ) * (k : ℝ) ^ (-1 / 2 : ℝ) =
              (1 : ℝ) / (k : ℝ) ^ (5 / 4 : ℝ) := by
            rw [← Real.rpow_add hk_pos, one_div, ← Real.rpow_neg hk_pos.le]
            congr 1; norm_num
          have hgw_le : gaussianWindow (T * u) ≤
              Real.exp (-T ^ 2) * ((M_S : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-1 / 2 : ℝ)) :=
            hexp_gauss.trans (mul_le_mul_of_nonneg_left hexp_u (Real.exp_pos _).le)
          calc Λ k * ‖χ k‖ * ‖charPlus χ U‖ * ‖charMinus χ V‖ *
                (k : ℝ) ^ (-3 / 4 : ℝ) * gaussianWindow (T * u)
              ≤ Λ k * (k : ℝ) ^ (-3 / 4 : ℝ) * gaussianWindow (T * u) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_nonneg hk_pos.le _))
                  (gaussianWindow_nonneg _)
            _ ≤ Λ k * (k : ℝ) ^ (-3 / 4 : ℝ) *
                  (Real.exp (-T ^ 2) * ((M_S : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-1 / 2 : ℝ))) :=
                mul_le_mul_of_nonneg_left hgw_le
                  (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hk_pos.le _))
            _ = (M_S : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-T ^ 2) *
                  (Λ k * ((k : ℝ) ^ (-3 / 4 : ℝ) * (k : ℝ) ^ (-1 / 2 : ℝ))) := by ring
            _ = (M_S : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-T ^ 2) *
                  (Λ k / (k : ℝ) ^ (5 / 4 : ℝ)) := by rw [hk_54, mul_one_div]
    _ = ((2 : ℝ) ^ S.card) ^ 2 * (M_S : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-T ^ 2) *
          (Λ k / (k : ℝ) ^ (5 / 4 : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]
        ring

private lemma rhs_integral_re_ge
    {χ : DirichletCharacter ℂ 3}
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 < p) (hS_ne : S.Nonempty)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hsumS : 4 * (M + 1) ≤ ∑ p ∈ S, Real.log (p : ℝ) * (p : ℝ) ^ (-3 / 4 : ℝ)) :
    ∀ᶠ T : ℝ in atTop,
      ((M + 1) * ((2 : ℝ) ^ S.card)) * (T * Real.sqrt (2 * Real.pi)) ≤
        (∫ y : ℝ, (-logDeriv χ.LFunction ((2 : ℂ) + (y : ℂ) * I)) *
          resPlus S χ ((2 : ℂ) + (y : ℂ) * I) *
          resMinus S χ ((2 : ℂ) + (y : ℂ) * I) *
          gaussFactor T ((2 : ℂ) + (y : ℂ) * I)).re := by
  have hS_pr : ∀ p ∈ S, p.Prime := fun p hp ↦ (hS p hp).1
  set M_S : ℕ := gProd S
  have hM_S_pos : 0 < M_S := gProd_pos hS_pr Finset.Subset.rfl
  set K₁ : ℕ := Nat.ceil (Real.exp 2 * (M_S : ℝ)) + 1
  set offdiag := fun (T : ℝ) (k : ℕ) (U V : Finset ℕ) ↦
    if k * gProd U = gProd V then (0 : ℂ) else erratumTerm χ T k U V
  have hhead_zero : ∀ k ∈ Finset.range K₁, ∀ U ∈ S.powerset, ∀ V ∈ S.powerset,
      Tendsto (fun T : ℝ ↦ ‖offdiag T k U V‖) atTop (𝓝 0) := by
    intro k _ U hU V hV
    dsimp only [offdiag]
    by_cases hdiag : k * gProd U = gProd V
    · simp [hdiag]
    · by_cases hk : k = 0
      · simp [erratumTerm, hk]
      · simp only [hdiag, ↓reduceIte]
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
        have hgU_pos : (0 : ℝ) < (gProd U : ℝ) := by
          exact_mod_cast gProd_pos hS_pr (Finset.mem_powerset.mp hU)
        have hgV_pos : (0 : ℝ) < (gProd V : ℝ) := by
          exact_mod_cast gProd_pos hS_pr (Finset.mem_powerset.mp hV)
        have hrat_ne1 : (k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ) ≠ 1 := fun h1 ↦ by
          have hcast : (k : ℝ) * (gProd U : ℝ) = (gProd V : ℝ) :=
            (div_eq_one_iff_eq hgV_pos.ne').mp h1
          exact hdiag (by exact_mod_cast hcast)
        have hrat_pos : 0 < (k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ) := by positivity
        have hlog_ne : Real.log ((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ)) ≠ 0 := fun h0 ↦
          hrat_ne1 (((Real.log_eq_zero.mp h0).resolve_left hrat_pos.ne').resolve_right
            (by linarith))
        have hnorm_eq : ∀ T : ℝ, ‖erratumTerm χ T k U V‖ =
            ‖(Λ k : ℂ) * χ k * charPlus χ U * charMinus χ V *
                (((k : ℝ) ^ (-3 / 4 : ℝ) : ℝ) : ℂ)‖ *
              gaussianWindow (T * Real.log ((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ))) := fun T ↦ by
          rw [erratumTerm_simp hS_pr χ T hU hV hk, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (gaussianWindow_pos _)]
        simp_rw [hnorm_eq]
        have hgw : Tendsto (fun T : ℝ ↦
            gaussianWindow (T * Real.log ((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ))))
            atTop (𝓝 0) := by
          have hmul := tendsto_id.atTop_mul_const (abs_pos.mpr hlog_ne)
          have hev_abs : ∀ᶠ T : ℝ in atTop,
              T * |Real.log ((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ))| =
                |T * Real.log ((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ))| :=
            (eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ by rw [abs_mul, abs_of_nonneg hT]
          have hnorm : Tendsto (fun T : ℝ ↦
              -(|T * Real.log ((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ))|) ^ 2 / 2) atTop atBot := by
            simpa only [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp
              (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
                (hmul.congr' hev_abs)).atTop_div_const (by norm_num))
          simp_rw [gaussianWindow_def]
          simpa only [Function.comp_def, sq_abs] using Real.tendsto_exp_atBot.comp hnorm
        simpa only [mul_zero] using hgw.const_mul _
  have hhead_sum_zero : Tendsto (fun T : ℝ ↦
      ∑ k ∈ Finset.range K₁, ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, ‖offdiag T k U V‖) atTop (𝓝 0) :=
    tendsto_finset_sum_zero (Finset.range K₁) fun k hk ↦
      tendsto_finset_sum_zero S.powerset fun U hU ↦
        tendsto_finset_sum_zero S.powerset fun V hV ↦ hhead_zero k hk U hU V hV
  set C_tail : ℝ := ((2 : ℝ) ^ S.card) ^ 2 * (M_S : ℝ) ^ (1 / 2 : ℝ) *
    (∑' k : ℕ, Λ k / (k : ℝ) ^ (5 / 4 : ℝ))
  have htail_zero : Tendsto (fun T : ℝ ↦ C_tail * Real.exp (-T ^ 2)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun T : ℝ ↦ -T ^ 2) atTop atBot := by
      simpa only [Function.comp_def] using
        tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hneg).const_mul C_tail
  have hzero : Tendsto (fun T : ℝ ↦
      (∑ k ∈ Finset.range K₁, ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, ‖offdiag T k U V‖) +
        C_tail * Real.exp (-T ^ 2)) atTop (𝓝 0) := by
    simpa only [add_zero] using hhead_sum_zero.add htail_zero
  have hev_small : ∀ᶠ T : ℝ in atTop,
      (∑ k ∈ Finset.range K₁, ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, ‖offdiag T k U V‖) +
        C_tail * Real.exp (-T ^ 2) ≤ (2 : ℝ) ^ S.card :=
    hzero.eventually (ge_mem_nhds (pow_pos zero_lt_two _))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hev_small] with T hT hsmall
  have hT_pos : 0 < T := by linarith
  have hI_eq :
      ∫ y : ℝ, (-logDeriv χ.LFunction ((2 : ℂ) + (y : ℂ) * I)) *
          resPlus S χ ((2 : ℂ) + (y : ℂ) * I) *
          resMinus S χ ((2 : ℂ) + (y : ℂ) * I) *
          gaussFactor T ((2 : ℂ) + (y : ℂ) * I) =
        ((T * Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ∑' k : ℕ, ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, erratumTerm χ T k U V := by
    set termIntegrand : ℕ → ℝ → ℂ := fun k y ↦
      LSeries.term (fun m ↦ (χ ↑m : ℂ) * (Λ m : ℂ)) ((2 : ℂ) + (y : ℂ) * I) k *
        resPlus S χ ((2 : ℂ) + (y : ℂ) * I) *
        resMinus S χ ((2 : ℂ) + (y : ℂ) * I) *
        gaussFactor T ((2 : ℂ) + (y : ℂ) * I)
    set C_R : ℝ := ∏ p ∈ S, 2 * (1 + (p : ℝ) ^ (5 / 4 : ℝ))
    have hCR_nn : 0 ≤ C_R := Finset.prod_nonneg fun p _ ↦ by positivity
    have hcongr_tsum : ∀ y : ℝ,
        (-logDeriv χ.LFunction ((2 : ℂ) + (y : ℂ) * I)) *
          resPlus S χ ((2 : ℂ) + (y : ℂ) * I) *
          resMinus S χ ((2 : ℂ) + (y : ℂ) * I) *
          gaussFactor T ((2 : ℂ) + (y : ℂ) * I) =
        ∑' k : ℕ, termIntegrand k y := fun y ↦ by
      have hs_re : ((2 : ℂ) + (y : ℂ) * I).re = 2 := by simp
      have hlog := χ.logDeriv_LFunction_eq_neg_LSeries (by rw [hs_re]; norm_num)
      rw [hlog, neg_neg, LSeries, ← tsum_mul_right, ← tsum_mul_right, ← tsum_mul_right]
      rfl
    have hk_bd : ∀ (k : ℕ) (y : ℝ), ‖termIntegrand k y‖ ≤
        ((Λ k / (k : ℝ) ^ (2 : ℝ)) * C_R * Real.exp 1) * Real.exp (-y ^ 2 / (2 * T ^ 2)) :=
      fun k y ↦ by
        dsimp only [termIntegrand]
        rw [mul_assoc (LSeries.term (fun m ↦ (χ ↑m : ℂ) * (Λ m : ℂ)) ((2 : ℂ) + (y : ℂ) * I) k),
          norm_mul, norm_mul,
          mul_assoc ‖LSeries.term (fun m ↦ (χ ↑m : ℂ) * (Λ m : ℂ)) ((2 : ℂ) + (y : ℂ) * I) k‖]
        have h1 := norm_lSeriesTerm_vonMangoldt_le χ y k
        have h2 : ‖resPlus S χ ((2 : ℂ) + (y : ℂ) * I) *
            resMinus S χ ((2 : ℂ) + (y : ℂ) * I)‖ ≤ C_R := by
          simpa only [Complex.ofReal_ofNat] using
            norm_resPlus_mul_resMinus_le S hS_pr χ (x := 2) (y := y) (by norm_num) le_rfl
        have h3 : ‖gaussFactor T ((2 : ℂ) + (y : ℂ) * I)‖ ≤
            Real.exp 1 * Real.exp (-y ^ 2 / (2 * T ^ 2)) := by
          simpa only [Complex.ofReal_ofNat] using
            norm_gaussFactor_le hT (x := 2) (y := y) (by norm_num) le_rfl
        calc ‖LSeries.term (fun m ↦ (χ ↑m : ℂ) * (Λ m : ℂ)) ((2 : ℂ) + (y : ℂ) * I) k‖ *
              (‖resPlus S χ ((2 : ℂ) + (y : ℂ) * I) *
                resMinus S χ ((2 : ℂ) + (y : ℂ) * I)‖ *
              ‖gaussFactor T ((2 : ℂ) + (y : ℂ) * I)‖)
            ≤ (Λ k / (k : ℝ) ^ (2 : ℝ)) * (C_R * (Real.exp 1 * Real.exp (-y ^ 2 / (2 * T ^ 2)))) :=
              mul_le_mul h1 (mul_le_mul h2 h3 (norm_nonneg _) hCR_nn) (by positivity)
                (by positivity)
          _ = (Λ k / (k : ℝ) ^ (2 : ℝ)) * C_R * Real.exp 1 * Real.exp (-y ^ 2 / (2 * T ^ 2)) := by
              ring
    have hk_int : ∀ k : ℕ, Integrable (termIntegrand k) := fun k ↦ by
      have hcont : Continuous (termIntegrand k) := by
        have hterm_cont : Continuous (fun y : ℝ ↦
            LSeries.term (fun m ↦ (χ ↑m : ℂ) * (Λ m : ℂ)) ((2 : ℂ) + (y : ℂ) * I) k) := by
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp [LSeries.term_zero, continuous_const]
          · simp_rw [LSeries.term_of_ne_zero hk.ne']
            exact continuous_const.div (continuous_const.cpow
              (continuous_const.add (continuous_ofReal.mul continuous_const))
              (fun _ ↦ Or.inl (by
                simpa only [Complex.natCast_re] using (Nat.cast_pos.mpr hk : (0 : ℝ) < (k : ℝ)))))
              (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hk.ne')))
        exact (((hterm_cont.mul ((differentiable_resPlus S hS_pr χ).continuous.comp
          (continuous_const.add (continuous_ofReal.mul continuous_const)))).mul
          ((differentiable_resMinus S hS_pr χ).continuous.comp
            (continuous_const.add (continuous_ofReal.mul continuous_const)))).mul
          ((differentiable_gaussFactor T).continuous.comp
            (continuous_const.add (continuous_ofReal.mul continuous_const))))
      refine ((integrable_exp_neg_div_sq hT_pos).const_mul
        ((Λ k / (k : ℝ) ^ (2 : ℝ)) * C_R * Real.exp 1)).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall (hk_bd k))
    have hnorm_sum : Summable fun k : ℕ ↦ ∫ y : ℝ, ‖termIntegrand k y‖ := by
      set G_int : ℝ := ∫ y : ℝ, Real.exp (-y ^ 2 / (2 * T ^ 2))
      have hG_nn : 0 ≤ G_int := integral_nonneg fun _ ↦ (Real.exp_pos _).le
      refine ((summable_vonMangoldt_div_rpow (by norm_num : (1 : ℝ) < 2)).mul_right
        (C_R * Real.exp 1 * G_int)).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
      calc ∫ y : ℝ, ‖termIntegrand k y‖
          ≤ ∫ y : ℝ, ((Λ k / (k : ℝ) ^ (2 : ℝ)) * C_R * Real.exp 1) *
              Real.exp (-y ^ 2 / (2 * T ^ 2)) :=
            integral_mono (hk_int k).norm ((integrable_exp_neg_div_sq hT_pos).const_mul _)
              (hk_bd k)
        _ = (Λ k / (k : ℝ) ^ (2 : ℝ)) * (C_R * Real.exp 1 * G_int) := by
            rw [integral_const_mul]; ring
    have hlintegral : (∑' k : ℕ, ∫⁻ y : ℝ, ‖termIntegrand k y‖ₑ) ≠ ⊤ := by
      simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hk_int _)]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_sum]
      exact ENNReal.ofReal_ne_top
    simp_rw [hcongr_tsum]
    rw [MeasureTheory.integral_tsum (fun k ↦ (hk_int k).aestronglyMeasurable) hlintegral]
    have hterm_val : ∀ k : ℕ,
        ∫ y : ℝ, termIntegrand k y =
          ((T * Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
            ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, erratumTerm χ T k U V := fun k ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have h0 : termIntegrand 0 = fun _ ↦ 0 := by
          ext y; simp [termIntegrand, LSeries.term_zero]
        have ht0 : ∀ U V, erratumTerm χ T 0 U V = 0 := fun U V ↦ by simp [erratumTerm]
        simp [h0, ht0]
      · have hfin_int : ∀ U ∈ S.powerset, ∀ V ∈ S.powerset,
            Integrable (fun y : ℝ ↦
              ((Λ k : ℂ) * χ k * charPlus χ U * charMinus χ V *
                (((gProd U : ℝ) ^ (3 / 4 : ℝ) * (gProd V : ℝ) ^ (-3 / 4 : ℝ) : ℝ) : ℂ)) *
                ((((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ) : ℝ) : ℂ) ^
                  (-((2 : ℂ) + (y : ℂ) * I)) * gaussFactor T ((2 : ℂ) + (y : ℂ) * I))) :=
          fun U hU V hV ↦ by
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
            have hgU_pos : (0 : ℝ) < (gProd U : ℝ) := by
              exact_mod_cast gProd_pos hS_pr (Finset.mem_powerset.mp hU)
            have hgV_pos : (0 : ℝ) < (gProd V : ℝ) := by
              exact_mod_cast gProd_pos hS_pr (Finset.mem_powerset.mp hV)
            exact (integrable_rpow_neg_mul_gaussFactor _
              (div_pos (mul_pos hk_pos hgU_pos) hgV_pos) hT (by norm_num) le_rfl).const_mul _
        have heq_fin : termIntegrand k = fun y : ℝ ↦
            ∑ U ∈ S.powerset, ∑ V ∈ S.powerset,
              ((Λ k : ℂ) * χ k * charPlus χ U * charMinus χ V *
                (((gProd U : ℝ) ^ (3 / 4 : ℝ) * (gProd V : ℝ) ^ (-3 / 4 : ℝ) : ℝ) : ℂ)) *
                ((((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ) : ℝ) : ℂ) ^
                  (-((2 : ℂ) + (y : ℂ) * I)) * gaussFactor T ((2 : ℂ) + (y : ℂ) * I)) := by
          ext y
          dsimp only [termIntegrand]
          set t : ℂ := (χ ↑k : ℂ) * (Λ k : ℂ) / (k : ℂ) ^ ((2 : ℂ) + (y : ℂ) * I)
          rw [LSeries.term_of_ne_zero hk.ne', resPlus_eq_sum S hS_pr, resMinus_eq_sum S hS_pr]
          change t * (∑ U ∈ S.powerset, _) * (∑ V ∈ S.powerset, _) * _ = _
          rw [Finset.mul_sum (a := t), Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun U hU ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun V hV ↦ ?_
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
          have hgU_pos : (0 : ℝ) < (gProd U : ℝ) := by
            exact_mod_cast gProd_pos hS_pr (Finset.mem_powerset.mp hU)
          have hgV_pos : (0 : ℝ) < (gProd V : ℝ) := by
            exact_mod_cast gProd_pos hS_pr (Finset.mem_powerset.mp hV)
          set w : ℂ := (2 : ℂ) + (y : ℂ) * I
          have hw_split : (k : ℂ) ^ (-w) * (gProd U : ℂ) ^ ((3 / 4 : ℂ) - w) *
              (gProd V : ℂ) ^ (w - (3 / 4 : ℂ)) =
              (((gProd U : ℝ) ^ (3 / 4 : ℝ) * (gProd V : ℝ) ^ (-3 / 4 : ℝ) : ℝ) : ℂ) *
                (((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ) : ℝ) : ℂ) ^ (-w) := by
            rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hk.ne'),
              Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (gProd_pos hS_pr
                (Finset.mem_powerset.mp hU)).ne'),
              Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (gProd_pos hS_pr
                (Finset.mem_powerset.mp hV)).ne'),
              Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr
                (div_pos (mul_pos hk_pos hgU_pos) hgV_pos).ne'),
              Real.rpow_def_of_pos hgU_pos, Real.rpow_def_of_pos hgV_pos,
              Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp,
              ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
              ← Complex.ofReal_natCast k, ← Complex.ofReal_natCast (gProd U),
              ← Complex.ofReal_natCast (gProd V),
              ← Complex.ofReal_log (Nat.cast_nonneg k), ← Complex.ofReal_log hgU_pos.le,
              ← Complex.ofReal_log hgV_pos.le,
              ← Complex.ofReal_log (div_pos (mul_pos hk_pos hgU_pos) hgV_pos).le,
              Real.log_div (mul_pos hk_pos hgU_pos).ne' hgV_pos.ne',
              Real.log_mul hk_pos.ne' hgU_pos.ne']
            congr 1; push_cast; ring
          have hdiv_pow : ((χ ↑k : ℂ) * (Λ k : ℂ)) / (k : ℂ) ^ w =
              (Λ k : ℂ) * χ k * (k : ℂ) ^ (-w) := by
            rw [Complex.cpow_neg, div_eq_mul_inv]; ring
          calc ((χ ↑k : ℂ) * (Λ k : ℂ) / (k : ℂ) ^ w) *
                (charPlus χ U * (gProd U : ℂ) ^ (3 / 4 - w)) *
                (charMinus χ V * (gProd V : ℂ) ^ (w - 3 / 4)) * gaussFactor T w
              = (Λ k : ℂ) * χ k * charPlus χ U * charMinus χ V *
                  ((k : ℂ) ^ (-w) * (gProd U : ℂ) ^ (3 / 4 - w) *
                    (gProd V : ℂ) ^ (w - 3 / 4)) * gaussFactor T w := by
                rw [hdiv_pow]; ring
            _ = ((Λ k : ℂ) * χ k * charPlus χ U * charMinus χ V *
                  (((gProd U : ℝ) ^ (3 / 4 : ℝ) * (gProd V : ℝ) ^ (-3 / 4 : ℝ) : ℝ) : ℂ)) *
                  ((((k : ℝ) * (gProd U : ℝ) / (gProd V : ℝ) : ℝ) : ℂ) ^ (-w) *
                    gaussFactor T w) := by
                rw [hw_split]; ring
        rw [heq_fin, integral_finset_sum_aux _ fun U hU ↦ integrable_finset_sum_aux _ fun V hV ↦
          hfin_int U hU V hV, Finset.mul_sum]
        refine Finset.sum_congr rfl fun U hU ↦ ?_
        rw [integral_finset_sum_aux _ fun V hV ↦ hfin_int U hU V hV, Finset.mul_sum]
        refine Finset.sum_congr rfl fun V hV ↦ ?_
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        have hgU_pos : (0 : ℝ) < (gProd U : ℝ) := by
          exact_mod_cast gProd_pos hS_pr (Finset.mem_powerset.mp hU)
        have hgV_pos : (0 : ℝ) < (gProd V : ℝ) := by
          exact_mod_cast gProd_pos hS_pr (Finset.mem_powerset.mp hV)
        rw [integral_const_mul, integral_rpow_neg_mul_gaussFactor_two_eq _
          (div_pos (mul_pos hk_pos hgU_pos) hgV_pos) hT]
        simp only [erratumTerm, hk.ne', ↓reduceIte]; push_cast; ring
    simp_rw [hterm_val]
    rw [tsum_mul_left]
  set diag : ℕ → Finset ℕ → Finset ℕ → ℂ := fun k U V ↦
    if k * gProd U = gProd V then erratumTerm χ T k U V else 0
  have hdiag_vanish : ∀ k : ℕ, M_S < k →
      (∑ U ∈ S.powerset, ∑ V ∈ S.powerset, diag k U V) = 0 := fun k hk ↦ by
    refine Finset.sum_eq_zero fun U hU ↦ Finset.sum_eq_zero fun V hV ↦ ?_
    have hgU1 : 1 ≤ gProd U := gProd_pos hS_pr (Finset.mem_powerset.mp hU)
    have hgV_le : gProd V ≤ M_S := by
      dsimp only [M_S]
      rw [gProd_def, gProd_def]
      exact Finset.prod_le_prod_of_subset_of_one_le (Finset.mem_powerset.mp hV)
        fun p hp _ ↦ (hS p hp).1.one_lt.le
    have : k * gProd U ≠ gProd V := by nlinarith
    simp [diag, this]
  have hterm_eq_split : ∀ k U V, erratumTerm χ T k U V = diag k U V + offdiag T k U V :=
    fun k U V ↦ by dsimp only [diag, offdiag]; split_ifs <;> ring
  have hdiag_summ : Summable fun k : ℕ ↦ ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, diag k U V :=
    summable_of_ne_finset_zero (s := Finset.Iic M_S) fun k hk ↦
      hdiag_vanish k (Nat.lt_of_not_le (by simpa using hk))
  have hoff_summ : Summable fun k : ℕ ↦ ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, offdiag T k U V := by
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦
        if k < K₁ then ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, ‖offdiag T k U V‖
        else ((2 : ℝ) ^ S.card) ^ 2 * (M_S : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-T ^ 2) *
          (Λ k / (k : ℝ) ^ (5 / 4 : ℝ))) ?_ fun k ↦ ?_
    · have h1 : Summable fun k : ℕ ↦
          if k < K₁ then ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, ‖offdiag T k U V‖ else 0 :=
        summable_of_ne_finset_zero (s := Finset.range K₁) fun k hk ↦ by
          simp [show ¬ k < K₁ by simpa using hk]
      have h2 := (summable_vonMangoldt_div_rpow (by norm_num : (1 : ℝ) < 5 / 4)).mul_left
        (((2 : ℝ) ^ S.card) ^ 2 * (M_S : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-T ^ 2))
      refine (h1.add h2).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      split_ifs
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)
    · by_cases hk_lt : k < K₁
      · simp only [hk_lt, ↓reduceIte]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun U _ ↦ norm_sum_le _ _)
      · simp only [hk_lt, ↓reduceIte]
        exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun U _ ↦ norm_sum_le _ _)).trans
          (sum_norm_offdiag_tail_le hS hT (Nat.le_of_not_lt hk_lt))
  have hsplit_tsum :
      (∑' k : ℕ, ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, erratumTerm χ T k U V) =
        (∑' k : ℕ, ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, diag k U V) +
        (∑' k : ℕ, ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, offdiag T k U V) := by
    rw [← hdiag_summ.tsum_add hoff_summ]
    refine tsum_congr fun k ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun V _ ↦ hterm_eq_split k U V
  have hdiag_val :
      (∑' k : ℕ, ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, diag k U V) =
        (((2 : ℝ) ^ (S.card - 1) *
          ∑ p ∈ S, Real.log (p : ℝ) * (p : ℝ) ^ (-3 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 M_S) fun k hk ↦ ?_]
    · rw [Finset.sum_comm]
      have hU_swap :
          (∑ U ∈ S.powerset, ∑ x ∈ Finset.Icc 1 M_S, ∑ V ∈ S.powerset, diag x U V) =
          ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, ∑ k ∈ Finset.Icc 1 M_S, diag k U V :=
        Finset.sum_congr rfl fun U _ ↦ Finset.sum_comm
      rw [hU_swap]
      have hterm_diag :
          (∑ U ∈ S.powerset, ∑ V ∈ S.powerset, ∑ k ∈ Finset.Icc 1 M_S, diag k U V) =
          ∑ p ∈ S, ∑ U ∈ (S.erase p).powerset,
            ((Real.log (p : ℝ) * (p : ℝ) ^ (-3 / 4 : ℝ) : ℝ) : ℂ) := by
        have hLHS :
            (∑ U ∈ S.powerset, ∑ V ∈ S.powerset, ∑ k ∈ Finset.Icc 1 M_S, diag k U V) =
            ∑ U ∈ S.powerset, ∑ p ∈ S \ U,
              ((Real.log (p : ℝ) * (p : ℝ) ^ (-3 / 4 : ℝ) : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun U hU ↦ ?_
          have hU_sub : U ⊆ S := Finset.mem_powerset.mp hU
          have hV_sum :
              (∑ V ∈ S.powerset, ∑ k ∈ Finset.Icc 1 M_S, diag k U V) =
              ∑ k ∈ Finset.Icc 1 M_S, ∑ V ∈ S.powerset, diag k U V := Finset.sum_comm
          rw [hV_sum]
          have honly : ∀ k ∈ Finset.Icc 1 M_S, k ∉ S \ U →
              (∑ V ∈ S.powerset, diag k U V) = 0 := fun k hk_icc hk_not ↦ by
            refine Finset.sum_eq_zero fun V hV ↦ ?_
            have hV_sub := Finset.mem_powerset.mp hV
            dsimp only [diag]
            split_ifs with hEq
            · by_cases hΛ : Λ k = 0
              · rw [erratumTerm_simp hS_pr χ T hU hV (by
                  have := (Finset.mem_Icc.mp hk_icc).1; omega), hΛ, Complex.ofReal_zero, zero_mul,
                  zero_mul, zero_mul, zero_mul, zero_mul]
              · obtain ⟨p, hpS, hpU, rfl, rfl⟩ :=
                  (vonMangoldt_mul_gProd_eq_iff hS_pr hU_sub hV_sub hΛ).mp hEq
                exact absurd (Finset.mem_sdiff.mpr ⟨hpS, hpU⟩) hk_not
            · rfl
          rw [← Finset.sum_filter_of_ne (p := fun k ↦ k ∈ S \ U)
            (fun k hk hne ↦ by by_contra hnot; exact hne (honly k hk hnot))]
          have hsub_icc : Finset.filter (fun k ↦ k ∈ S \ U) (Finset.Icc 1 M_S) = S \ U := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, and_iff_right_iff_imp]
            rintro ⟨hpS, _⟩
            refine ⟨(hS p hpS).1.pos, ?_⟩
            dsimp only [M_S]
            rw [gProd_def]
            exact Finset.single_le_prod (fun q hq ↦ (hS q hq).1.one_lt.le) hpS
          rw [hsub_icc]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hp_mem := Finset.mem_sdiff.mp hp
          have hp_pr := hS p hp_mem.1
          have hins_mem : insert p U ∈ S.powerset :=
            Finset.mem_powerset.mpr (Finset.insert_subset hp_mem.1 hU_sub)
          rw [Finset.sum_eq_single (insert p U) (fun V hV hV_ne ↦ ?_)
              (fun h_abs ↦ absurd hins_mem h_abs)]
          · have hEq : p * gProd U = gProd (insert p U) := (gProd_insert hp_mem.2).symm
            simp only [diag, hEq, ↓reduceIte]
            rw [erratumTerm_simp hS_pr χ T hU hins_mem hp_pr.1.ne_zero]
            have hΛp : Λ p = Real.log (p : ℝ) := ArithmeticFunction.vonMangoldt_apply_prime hp_pr.1
            have hcpow : charPlus χ U * charMinus χ (insert p U) * χ p = 1 := by
              rw [charMinus_def, Finset.prod_insert hp_mem.2, charPlus_def]
              have hr_cop : ∀ r ∈ U, r.Coprime 3 := fun r hr ↦ by
                simpa only [gProd_def, Finset.prod_singleton] using
                  gProd_coprime_three hS (Finset.singleton_subset_iff.mpr (hU_sub hr))
              have hp_cop : p.Coprime 3 := by
                simpa only [gProd_def, Finset.prod_singleton] using
                  gProd_coprime_three hS (Finset.singleton_subset_iff.mpr hp_mem.1)
              have hprod_one : ∏ r ∈ U, (χ r * star (χ r)) = 1 := Finset.prod_eq_one fun r hr ↦
                (dirichletChar_norm_eq_one_and_mul_star χ (hr_cop r hr)).2
              have hp_one : χ p * star (χ p) = 1 :=
                (dirichletChar_norm_eq_one_and_mul_star χ hp_cop).2
              calc (∏ r ∈ U, χ r) * (star (χ p) * ∏ r ∈ U, star (χ r)) * χ p
                  = (χ p * star (χ p)) * ∏ r ∈ U, (χ r * star (χ r)) := by
                    rw [Finset.prod_mul_distrib]; ring
                _ = 1 * 1 := by rw [hp_one, hprod_one]
                _ = 1 := one_mul 1
            have hgw0 : gaussianWindow (T * Real.log ((p : ℝ) * (gProd U : ℝ) /
                (gProd (insert p U) : ℝ))) = 1 := by
              have hcast : (p : ℝ) * (gProd U : ℝ) = (gProd (insert p U) : ℝ) := by
                exact_mod_cast hEq
              have hg_pos : (0 : ℝ) < (gProd (insert p U) : ℝ) := by
                exact_mod_cast gProd_pos hS_pr (Finset.mem_powerset.mp hins_mem)
              rw [hcast, div_self hg_pos.ne', Real.log_one, mul_zero, gaussianWindow_def]
              simp
            rw [hΛp, hgw0, Complex.ofReal_one, mul_one]
            calc (Real.log (p : ℝ) : ℂ) * χ p * charPlus χ U * charMinus χ (insert p U) *
                  (((p : ℝ) ^ (-3 / 4 : ℝ) : ℝ) : ℂ)
                = (charPlus χ U * charMinus χ (insert p U) * χ p) *
                    (((Real.log (p : ℝ) * (p : ℝ) ^ (-3 / 4 : ℝ) : ℝ) : ℂ)) := by
                  push_cast; ring
              _ = ((Real.log (p : ℝ) * (p : ℝ) ^ (-3 / 4 : ℝ) : ℝ) : ℂ) := by rw [hcpow, one_mul]
          · dsimp only [diag]
            split_ifs with hEq
            · exfalso
              have hΛ : Λ p ≠ 0 := by
                rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr.1]
                exact (Real.log_pos (by exact_mod_cast hp_pr.1.one_lt)).ne'
              obtain ⟨p', _, _, hp_eq, hV_eq⟩ :=
                (vonMangoldt_mul_gProd_eq_iff hS_pr hU_sub (Finset.mem_powerset.mp hV) hΛ).mp hEq
              subst hp_eq
              exact hV_ne hV_eq
            · rfl
        rw [hLHS]
        have h1 : ∀ U ∈ S.powerset,
            (∑ p ∈ S \ U, ((Real.log (p : ℝ) * (p : ℝ) ^ (-3 / 4 : ℝ) : ℝ) : ℂ)) =
            ∑ p ∈ S, if p ∉ U then ((Real.log (p : ℝ) * (p : ℝ) ^ (-3 / 4 : ℝ) : ℝ) : ℂ)
              else 0 := fun U _ ↦ by
          rw [← Finset.sum_filter, show S.filter (fun p ↦ p ∉ U) = S \ U by ext p; simp]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [← Finset.sum_filter]
        congr 1
        ext U
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
      rw [hterm_diag, Finset.sum_congr rfl fun p hp ↦ by
        rw [Finset.sum_const, Finset.card_powerset, Finset.card_erase_of_mem hp, nsmul_eq_mul]]
      push_cast; rw [Finset.mul_sum]
    · simp only [Finset.mem_Icc, not_and, not_le] at hk
      rcases eq_or_ne k 0 with rfl | hne
      · exact Finset.sum_eq_zero fun U _ ↦ Finset.sum_eq_zero fun V _ ↦ by
          simp [diag, erratumTerm]
      · exact hdiag_vanish k (hk (Nat.pos_of_ne_zero hne))
  have hoff_norm_le :
      ‖∑' k : ℕ, ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, offdiag T k U V‖ ≤
        (2 : ℝ) ^ S.card := by
    refine (norm_tsum_le_tsum_norm hoff_summ.norm).trans ?_
    have hsplit_head :
        (∑' k : ℕ, ‖∑ U ∈ S.powerset, ∑ V ∈ S.powerset, offdiag T k U V‖) =
          (∑ k ∈ Finset.range K₁, ‖∑ U ∈ S.powerset, ∑ V ∈ S.powerset, offdiag T k U V‖) +
          (∑' k : ℕ, if k < K₁ then 0 else
            ‖∑ U ∈ S.powerset, ∑ V ∈ S.powerset, offdiag T k U V‖) := by
      have h1 : Summable fun k : ℕ ↦
          if k < K₁ then ‖∑ U ∈ S.powerset, ∑ V ∈ S.powerset, offdiag T k U V‖ else 0 :=
        summable_of_ne_finset_zero (s := Finset.range K₁) fun k hk ↦ by
          simp [show ¬ k < K₁ by simpa using hk]
      have h2 : Summable fun k : ℕ ↦
          if k < K₁ then 0 else ‖∑ U ∈ S.powerset, ∑ V ∈ S.powerset, offdiag T k U V‖ :=
        hoff_summ.norm.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun k ↦ by split_ifs <;> simp)
      have hsum_fin : (∑ k ∈ Finset.range K₁,
            ‖∑ U ∈ S.powerset, ∑ V ∈ S.powerset, offdiag T k U V‖) =
          ∑' k : ℕ, if k < K₁ then
            ‖∑ U ∈ S.powerset, ∑ V ∈ S.powerset, offdiag T k U V‖ else 0 := by
        rw [tsum_eq_sum (s := Finset.range K₁) fun k hk ↦ by simp [show ¬ k < K₁ by simpa using hk]]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
      rw [hsum_fin, ← h1.tsum_add h2]
      exact tsum_congr fun k ↦ by by_cases hk : k < K₁ <;> simp [hk]
    rw [hsplit_head]
    have hhead_le :
        (∑ k ∈ Finset.range K₁, ‖∑ U ∈ S.powerset, ∑ V ∈ S.powerset, offdiag T k U V‖) ≤
        ∑ k ∈ Finset.range K₁, ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, ‖offdiag T k U V‖ :=
      Finset.sum_le_sum fun k _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun U _ ↦ norm_sum_le _ _)
    have htail_le :
        (∑' k : ℕ, if k < K₁ then 0 else
          ‖∑ U ∈ S.powerset, ∑ V ∈ S.powerset, offdiag T k U V‖) ≤
        C_tail * Real.exp (-T ^ 2) := by
      have htail_summ : Summable fun k : ℕ ↦
          if k < K₁ then 0 else ‖∑ U ∈ S.powerset, ∑ V ∈ S.powerset, offdiag T k U V‖ :=
        hoff_summ.norm.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun k ↦ by split_ifs <;> simp)
      have hdom_summ : Summable fun k : ℕ ↦
          ((2 : ℝ) ^ S.card) ^ 2 * (M_S : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-T ^ 2) *
            (Λ k / (k : ℝ) ^ (5 / 4 : ℝ)) :=
        (summable_vonMangoldt_div_rpow (by norm_num : (1 : ℝ) < 5 / 4)).mul_left _
      have hle_each : ∀ k : ℕ,
          (if k < K₁ then 0 else ‖∑ U ∈ S.powerset, ∑ V ∈ S.powerset, offdiag T k U V‖) ≤
          ((2 : ℝ) ^ S.card) ^ 2 * (M_S : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-T ^ 2) *
            (Λ k / (k : ℝ) ^ (5 / 4 : ℝ)) := fun k ↦ by
        by_cases hk_lt : k < K₁
        · simp only [hk_lt, ↓reduceIte]; positivity
        · simp only [hk_lt, ↓reduceIte]
          exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun U _ ↦ norm_sum_le _ _)).trans
            (sum_norm_offdiag_tail_le hS hT (Nat.le_of_not_lt hk_lt))
      calc (∑' k : ℕ, if k < K₁ then 0 else
            ‖∑ U ∈ S.powerset, ∑ V ∈ S.powerset, offdiag T k U V‖)
          ≤ ∑' k : ℕ, ((2 : ℝ) ^ S.card) ^ 2 * (M_S : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-T ^ 2) *
              (Λ k / (k : ℝ) ^ (5 / 4 : ℝ)) := htail_summ.tsum_le_tsum hle_each hdom_summ
        _ = C_tail * Real.exp (-T ^ 2) := by
            rw [tsum_mul_left]; dsimp only [C_tail]; ring
    exact (add_le_add hhead_le htail_le).trans hsmall
  have hre_total :
      (M + 1) * ((2 : ℝ) ^ S.card) ≤
        (∑' k : ℕ, ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, erratumTerm χ T k U V).re := by
    rw [hsplit_tsum, Complex.add_re, hdiag_val, Complex.ofReal_re]
    have hdiag_ge : 2 * (M + 1) * ((2 : ℝ) ^ S.card) ≤
        (2 : ℝ) ^ (S.card - 1) * ∑ p ∈ S, Real.log (p : ℝ) * (p : ℝ) ^ (-3 / 4 : ℝ) := by
      have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
      have h2eq : (2 : ℝ) ^ S.card = 2 * (2 : ℝ) ^ (S.card - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hcard_pos]
      rw [h2eq]
      calc 2 * (M + 1) * (2 * (2 : ℝ) ^ (S.card - 1))
          = (2 : ℝ) ^ (S.card - 1) * (4 * (M + 1)) := by ring
        _ ≤ (2 : ℝ) ^ (S.card - 1) * ∑ p ∈ S, Real.log (p : ℝ) * (p : ℝ) ^ (-3 / 4 : ℝ) := by
            gcongr
    have hoff_re_ge : -((2 : ℝ) ^ S.card) ≤
        (∑' k : ℕ, ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, offdiag T k U V).re := by
      have h := Complex.abs_re_le_norm
        (∑' k : ℕ, ∑ U ∈ S.powerset, ∑ V ∈ S.powerset, offdiag T k U V)
      linarith [(abs_le.mp (h.trans hoff_norm_le)).1]
    have h_m1 : (2 : ℝ) ^ S.card ≤ (M + 1) * (2 : ℝ) ^ S.card :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  rw [hI_eq, Complex.re_ofReal_mul, mul_comm (T * Real.sqrt (2 * Real.pi))]
  exact mul_le_mul_of_nonneg_right hre_total (mul_nonneg hT_pos.le (Real.sqrt_nonneg _))

/-- **Disproof of literal Lemma 2.2 Part 1 (for fixed `χ ≠ 1` modulo `3` under
`χ.RiemannHypothesis`)**: there is no constant `C > 0` such that
`‖logDeriv χ.LFunction (σ_A(3) + ξ * I)‖ ≤ C * log 3 / (σ_A(3) - σ₀)` holds uniformly across
all `A > 0`, `Y ≥ 3`, `|t| ≤ 9`, `1/2 ≤ σ₀ < σ_A(3)`, `IsZeroFreeRectDirichlet χ σ₀ t Y`,
and `ξ ∈ [t - Y, t + Y]` when no upper bound on `Y` relative to `q = 3` is assumed. Proved under
explicit `(hRH : χ.RiemannHypothesis)` with standard Lean axioms only. -/
theorem not_exists_norm_logDeriv_LFunction_le_of_isZeroFreeRect_of_riemannHypothesis
    {χ : DirichletCharacter ℂ 3} (hχ : χ ≠ 1) (hRH : χ.RiemannHypothesis) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ {A Y t σ₀ ξ : ℝ},
      0 < A → 3 ≤ Y → |t| ≤ 3 * (3 : ℝ) →
      1 / 2 ≤ σ₀ → σ₀ < sigmaNearOneDirichlet A 3 →
      IsZeroFreeRectDirichlet χ σ₀ t Y →
      ξ ∈ Set.Icc (t - Y) (t + Y) →
      ‖logDeriv χ.LFunction ((sigmaNearOneDirichlet A 3 : ℂ) + (ξ : ℂ) * I)‖ ≤
        C * Real.log (3 : ℝ) / (sigmaNearOneDirichlet A 3 - σ₀) := by
  rintro ⟨C, hC, hbound⟩
  have h3_gt : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hL₂_pos : 0 < iterLog2 (3 : ℝ) := iterLog2_pos h3_gt
  set A : ℝ := (1 / 4 : ℝ) * iterLog2 (3 : ℝ)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hσA_eq : sigmaNearOneDirichlet A 3 = (3 / 4 : ℝ) := by
    rw [sigmaNearOneDirichlet_def]
    dsimp only [A]
    field_simp [hL₂_pos.ne']
    ring
  set M : ℝ := 4 * C * Real.log 3
  have hM_nn : 0 ≤ M := by positivity
  have hbd_line : ∀ ξ : ℝ, ‖logDeriv χ.LFunction ((3 / 4 : ℂ) + (ξ : ℂ) * I)‖ ≤ M := fun ξ ↦ by
    set Y : ℝ := |ξ| + 3
    have hzf : IsZeroFreeRectDirichlet χ (1 / 2) 0 Y :=
      isZeroFreeRectDirichlet_of_riemannHypothesis hRH hχ le_rfl 0 Y
    have hξ_mem : ξ ∈ Set.Icc ((0 : ℝ) - Y) ((0 : ℝ) + Y) := by
      simp only [zero_sub, zero_add, Set.mem_Icc, Y]
      have := abs_le.mp (le_rfl : |ξ| ≤ |ξ|)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hb := hbound hA_pos (by dsimp only [Y]; linarith [abs_nonneg ξ]) (by norm_num) le_rfl
      (by rw [hσA_eq]; norm_num) hzf hξ_mem
    rw [hσA_eq, show (3 / 4 : ℝ) - 1 / 2 = (1 / 4 : ℝ) by norm_num] at hb
    rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num]
    calc ‖logDeriv χ.LFunction (((3 / 4 : ℝ) : ℂ) + (ξ : ℂ) * I)‖
        ≤ C * Real.log 3 / (1 / 4) := hb
      _ = M := by dsimp only [M]; ring
  obtain ⟨P, hP4, hsumS⟩ := exists_prime_finset_sum_log_div_rpow_ge (4 * (M + 1))
  set S : Finset ℕ := (Finset.Ioc 3 P).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime ∧ 3 < p := fun p hp ↦ by
    have hm := Finset.mem_filter.mp hp
    exact ⟨hm.2, (Finset.mem_Ioc.mp hm.1).1⟩
  have hS_pr : ∀ p ∈ S, p.Prime := fun p hp ↦ (hS p hp).1
  have hS_ne : S.Nonempty := by
    by_contra h_emp
    rw [Finset.not_nonempty_iff_eq_empty] at h_emp
    rw [h_emp, Finset.sum_empty] at hsumS
    linarith
  have hev_lhs := lhs_integral_norm_le hS hM_nn hbd_line
  have hev_rhs := rhs_integral_re_ge (χ := χ) hS hS_ne hM_nn hsumS
  obtain ⟨T, ⟨hT1, hlhs, hrhs⟩⟩ := ((eventually_ge_atTop (1 : ℝ)).and (hev_lhs.and hev_rhs)).exists
  have hshift := contour_shift_integrals_eq hχ hRH hS_pr hM_nn hT1 hbd_line
  have h_re_le_norm :
      (∫ y : ℝ, (-logDeriv χ.LFunction ((2 : ℂ) + (y : ℂ) * I)) *
        resPlus S χ ((2 : ℂ) + (y : ℂ) * I) *
        resMinus S χ ((2 : ℂ) + (y : ℂ) * I) *
        gaussFactor T ((2 : ℂ) + (y : ℂ) * I)).re ≤
      (M + 1 / 4) * ((2 : ℝ) ^ S.card) * (T * Real.sqrt (2 * Real.pi)) := by
    rw [← hshift]
    exact (Complex.re_le_norm _).trans hlhs
  have h_gap : ((M + 1) * ((2 : ℝ) ^ S.card)) * (T * Real.sqrt (2 * Real.pi)) ≤
      (M + 1 / 4) * ((2 : ℝ) ^ S.card) * (T * Real.sqrt (2 * Real.pi)) := hrhs.trans h_re_le_norm
  have h_pos_fac : 0 < ((2 : ℝ) ^ S.card) * (T * Real.sqrt (2 * Real.pi)) := by positivity
  nlinarith

/-- **Disproof of literal Lemma 2.2, Part 1 (under
`GeneralizedRiemannHypothesis`)**: there is no uniform `C > 0` satisfying `PNMLB.tex:300` without
an upper bound on `Y` relative to `q` (or replacing `log q` by `log (q * (Y + 4))`). Proved
under explicit `(hGRH : GeneralizedRiemannHypothesis)` with standard Lean axioms only. -/
theorem not_exists_norm_logDeriv_LFunction_le_of_isZeroFreeRect_of_generalizedRiemannHypothesis
    (hGRH : GeneralizedRiemannHypothesis) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      q.Prime → 3 ≤ q → χ ≠ 1 → ∀ {A Y t σ₀ ξ : ℝ},
      0 < A → 3 ≤ Y → |t| ≤ 3 * (q : ℝ) →
      1 / 2 ≤ σ₀ → σ₀ < sigmaNearOneDirichlet A q →
      IsZeroFreeRectDirichlet χ σ₀ t Y →
      ξ ∈ Set.Icc (t - Y) (t + Y) →
      ‖logDeriv χ.LFunction ((sigmaNearOneDirichlet A q : ℂ) + (ξ : ℂ) * I)‖ ≤
        C * Real.log (q : ℝ) / (sigmaNearOneDirichlet A q - σ₀) := by
  obtain ⟨χ, hχ⟩ := nonprincipalFinset_nonempty (by norm_num : 3 ≤ 3)
  rw [mem_nonprincipalFinset] at hχ
  intro ⟨C, hC, hbound⟩
  exact not_exists_norm_logDeriv_LFunction_le_of_isZeroFreeRect_of_riemannHypothesis hχ
    (hGRH.dirichlet χ) ⟨C, hC, fun hA hY ht hσ₀ hσ_lt hzf hξ ↦
      hbound χ Nat.prime_three (le_refl 3) hχ hA hY ht hσ₀ hσ_lt hzf hξ⟩

end Papers.arxiv_2404_17250
