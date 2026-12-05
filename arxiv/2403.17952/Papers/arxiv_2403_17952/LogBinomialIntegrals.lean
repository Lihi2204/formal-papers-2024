module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ende Pan, Ce Xu, "Mneimneh-type Binomial
   Sums of Multiple Harmonic-type Sums", arXiv:2403.17952, https://arxiv.org/abs/2403.17952.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2403_17952.IteratedIntegrals
public import Papers.arxiv_2403_17952.LogIntegrals

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Logarithmic-Binomial Integrals (Section 3.1, Proposition 3.5)

This module formalizes Proposition 3.5 of Section 3.1 of Ende Pan and
Ce Xu, *Mneimneh-type Binomial Sums of Multiple Harmonic-type Sums* (`arXiv:2403.17952`), together
with the degree-$0$ case, the cleared-denominator identity valid at $\alpha = -1$, and the
logarithmic kernel integral used in the proof of Theorem 1.3.

## Main declarations

- `Papers.arxiv_2403_17952.integral_one_add_mul_pow_eq`
- `Papers.arxiv_2403_17952.integral_log_one_sub_pow_mul_one_add_mul_eq_cleared`
- `Papers.arxiv_2403_17952.integral_log_one_sub_pow_mul_one_add_mul_eq`
- `Papers.arxiv_2403_17952.integral_log_one_sub_pow_div_mul_one_add_mul_sub_one_eq`

## Source correspondence

- Proposition 3.5: `integral_log_one_sub_pow_mul_one_add_mul_eq`,
  `integral_log_one_sub_pow_mul_one_add_mul_eq_cleared`, `integral_one_add_mul_pow_eq`
- Section 3.2 (equation `\label{equ:Mneimneh-type-mhtss-2-anh}` integral step):
  `integral_log_one_sub_pow_div_mul_one_add_mul_sub_one_eq`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_17952

open Filter Finset MeasureTheory Set
open scoped Topology

section LogBinomialProp35

private lemma intervalIntegrable_neg_log_pow_mul_cont {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (m : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ (-Real.log t) ^ m * f t) volume 0 1 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hlog : IntervalIntegrable (fun u : ℝ ↦ (-Real.log u) ^ m) volume 0 1 := by
    have h1 := (intervalIntegrable_pow_mul_log_one_sub 0 m).comp_sub_left (1 : ℝ)
    simp only [sub_zero, sub_self, pow_zero, one_mul, sub_sub_cancel] at h1
    refine (h1.symm.const_mul ((-1 : ℝ) ^ m)).congr fun u _ ↦ ?_
    rw [← mul_pow]; ring
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hlog ⊢
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (-Real.log t) ^ m * f t)
      (volume.restrict (Set.Ioo 0 1)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioo
    exact ((((Real.continuousAt_log ht.1.ne').neg).pow m).continuousWithinAt).mul
      (hf.mono Ioo_subset_Icc_self t ht)
  refine (hlog.const_mul |C|).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hln : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_neg ht.1 ht.2).le
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hln, mul_comm |C|]
  exact mul_le_mul_of_nonneg_left ((hC t (Ioo_subset_Icc_self ht)).trans (le_abs_self C))
    (pow_nonneg hln m)

private lemma tendsto_neg_log_pow_mul_id_nhdsGT_zero (m : ℕ) :
    Tendsto (fun t : ℝ ↦ (-Real.log t) ^ m * t) (𝓝[>] 0) (𝓝 0) := by
  cases m with
  | zero =>
    exact ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).congr fun _ ↦ by simp
  | succ m =>
    have hd : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
    have hbase := (tendsto_log_mul_rpow_nhdsGT_zero
      (by positivity : 0 < 1 / ((m + 1 : ℕ) : ℝ))).neg
    rw [neg_zero] at hbase
    have hp := hbase.pow (m + 1)
    rw [zero_pow (Nat.succ_ne_zero m)] at hp
    refine hp.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    have ht0 : 0 < t := ht
    rw [← neg_mul, mul_pow, ← Real.rpow_natCast (t ^ (1 / ((m + 1 : ℕ) : ℝ))) (m + 1),
      ← Real.rpow_mul ht0.le, one_div_mul_cancel hd.ne', Real.rpow_one]

private lemma integral_neg_log_pow_ibp {g g' : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc 0 1))
    (hg'_cont : ContinuousOn g' (Set.Icc 0 1))
    (hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hg0 : ∃ h : ℝ → ℝ, ContinuousOn h (Set.Icc 0 1) ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t = t * h t)
    {m : ℕ} (hm : 1 ≤ m) :
    (∫ t in (0 : ℝ)..1, (-Real.log t) ^ m / (m.factorial : ℝ) * g' t) =
      ∫ t in (0 : ℝ)..1, (-Real.log t) ^ (m - 1) / ((m - 1).factorial : ℝ) * (g t / t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  obtain ⟨h, hh_cont, hgh⟩ := hg0
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ (-Real.log t) ^ (k + 1) / ((k + 1).factorial : ℝ) * g' t) volume 0 1 :=
    ((intervalIntegrable_neg_log_pow_mul_cont hg'_cont (k + 1)).const_mul
      (((k + 1).factorial : ℝ)⁻¹)).congr fun _ _ ↦ by ring
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ (-Real.log t) ^ k / (k.factorial : ℝ) * (g t / t)) volume 0 1 := by
    have h1 : IntervalIntegrable
        (fun t : ℝ ↦ (-Real.log t) ^ k / (k.factorial : ℝ) * h t) volume 0 1 :=
      ((intervalIntegrable_neg_log_pow_mul_cont hh_cont k).const_mul
        ((k.factorial : ℝ)⁻¹)).congr fun _ _ ↦ by ring
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h1 ⊢
    refine h1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    rw [hgh t ht, mul_div_cancel_left₀ _ ht.1.ne']
  let P : ℝ → ℝ := fun t ↦ (-Real.log t) ^ (k + 1) / ((k + 1).factorial : ℝ) * g t
  have hP_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt P
        ((-Real.log t) ^ (k + 1) / ((k + 1).factorial : ℝ) * g' t -
          (-Real.log t) ^ k / (k.factorial : ℝ) * (g t / t)) t := fun t ht ↦ by
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hd_log : HasDerivAt (fun x : ℝ ↦ (-Real.log x) ^ (k + 1) / ((k + 1).factorial : ℝ))
        (-((-Real.log t) ^ k / (k.factorial : ℝ) / t)) t := by
      have h1 := ((Real.hasDerivAt_log ht.1.ne').neg.pow (k + 1)).div_const ((k + 1).factorial : ℝ)
      refine h1.congr_deriv ?_
      simp only [Pi.neg_apply, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      field_simp [hk1, hfac, ht.1.ne']
    refine (hd_log.mul (hg_deriv t ht)).congr_deriv ?_
    ring
  have hP0 : Tendsto P (𝓝[>] 0) (𝓝 0) := by
    have hh0 : Tendsto h (𝓝[>] 0) (𝓝 (h 0)) := by
      have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
      have hcont0 := (hh_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto
      refine hcont0.mono_left (le_inf nhdsWithin_le_nhds ?_)
      rw [Filter.le_principal_iff]
      exact Filter.mem_of_superset hmem Ioo_subset_Icc_self
    have hlim := ((tendsto_neg_log_pow_mul_id_nhdsGT_zero (k + 1)).mul hh0).div_const
      ((k + 1).factorial : ℝ)
    rw [zero_mul, zero_div] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    dsimp only [P]
    rw [hgh t ht]
    ring
  have hP1 : Tendsto P (𝓝[<] 1) (𝓝 0) := by
    have hg1 : Tendsto g (𝓝[<] 1) (𝓝 (g 1)) := by
      have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
      refine (hg_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds ?_)
      rw [Filter.le_principal_iff]
      exact Filter.mem_of_superset hmem Ioo_subset_Icc_self
    have hlog1 : Tendsto (fun t : ℝ ↦ (-Real.log t) ^ (k + 1) / ((k + 1).factorial : ℝ))
        (𝓝[<] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ (-Real.log t) ^ (k + 1) / ((k + 1).factorial : ℝ)) 1 :=
        (((Real.continuousAt_log one_ne_zero).neg).pow (k + 1)).div_const _
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
      simpa [Real.log_one, zero_pow (Nat.succ_ne_zero k)] using ht
    simpa [P] using hlog1.mul hg1
  have hdiff_zero : (∫ t in (0 : ℝ)..1,
      ((-Real.log t) ^ (k + 1) / ((k + 1).factorial : ℝ) * g' t -
        (-Real.log t) ^ k / (k.factorial : ℝ) * (g t / t))) = 0 := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hP_deriv
      (hint_lhs.sub hint_rhs) hP0 hP1
    simpa using h1
  rw [intervalIntegral.integral_sub hint_lhs hint_rhs] at hdiff_zero
  linarith

private lemma integral_neg_log_pow_div_factorial_mul_polyKernel (a : ℝ) (j m : ℕ) :
    (∫ t in (0 : ℝ)..1,
        (-Real.log t) ^ m / (m.factorial : ℝ) * (((a * t + 1) ^ j - 1) / t)) =
      ∑ u : {u : Fin (m + 1) → Fin j // Antitone u},
        ((a + 1) ^ ((u.1 (Fin.last m) : ℕ) + 1) - 1) /
          ∏ i : Fin (m + 1), (((u.1 i : ℕ) + 1 : ℝ)) := by
  induction m generalizing j with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      integral_real_polyKernel a j zero_le_one]
    symm
    refine sum_bij (fun u _ ↦ (u.1 0 : ℕ) + 1)
      (fun u _ ↦ mem_Icc.mpr ⟨Nat.succ_pos _, (u.1 0).2⟩)
      (fun u₁ _ u₂ _ h ↦ Subtype.ext (funext fun i ↦ Fin.ext (by
        have hi : i = 0 := Fin.eq_zero i; subst hi; exact Nat.succ.inj h)))
      (fun l hl ↦ ⟨⟨fun _ ↦ ⟨l - 1, by have := mem_Icc.mp hl; omega⟩, antitone_const⟩, mem_univ _,
        Nat.sub_add_cancel (mem_Icc.mp hl).1⟩)
      fun u _ ↦ by
        change ((a + 1) ^ ((u.1 0 : ℕ) + 1) - 1) / ∏ i : Fin 1, (((u.1 i : ℕ) + 1 : ℝ)) = _
        rw [Fin.prod_univ_one]
        simp only [mul_one, Nat.cast_add, Nat.cast_one]
  | succ m ih =>
    let v : ℝ → ℝ := fun t ↦ ∑ l ∈ Icc 1 j, ((a * t + 1) ^ l - 1) / (l : ℝ)
    let v' : ℝ → ℝ := fun t ↦ ∑ k ∈ range j, a * (a * t + 1) ^ k
    have hv_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt v (v' t) t := fun t _ ↦ by
      have h1 : HasDerivAt v (∑ l ∈ Icc 1 j, a * (a * t + 1) ^ (l - 1)) t := by
        refine HasDerivAt.fun_sum fun l hl ↦ ?_
        have hl1 : 1 ≤ l := (mem_Icc.mp hl).1
        have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hlin : HasDerivAt (fun x : ℝ ↦ a * x + 1) a t := by
          simpa using ((hasDerivAt_id t).const_mul a).add_const 1
        refine (((hlin.pow l).sub_const 1).div_const (l : ℝ)).congr_deriv ?_
        field_simp [hl0]
      refine h1.congr_deriv ?_
      refine sum_bij (fun l _ ↦ l - 1)
        (fun l hl ↦ mem_range.mpr (by have := mem_Icc.mp hl; omega))
        (fun l₁ hl₁ l₂ hl₂ h ↦ by
          have := (mem_Icc.mp hl₁).1; have := (mem_Icc.mp hl₂).1; omega)
        (fun k hk ↦ ⟨k + 1, mem_Icc.mpr ⟨Nat.succ_pos k, mem_range.mp hk⟩, Nat.add_sub_cancel k 1⟩)
        fun _ _ ↦ rfl
    have hv0 : ∃ h : ℝ → ℝ, ContinuousOn h (Set.Icc 0 1) ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, v t = t * h t := by
      refine ⟨fun t ↦ ∑ l ∈ Icc 1 j, (1 / (l : ℝ)) * ∑ k ∈ range l, a * (a * t + 1) ^ k,
        (by fun_prop : Continuous fun t : ℝ ↦
          ∑ l ∈ Icc 1 j, (1 / (l : ℝ)) * ∑ k ∈ range l, a * (a * t + 1) ^ k).continuousOn,
        fun t _ ↦ ?_⟩
      dsimp only [v]
      rw [mul_sum]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [one_add_mul_pow_sub_one_eq_sum]
      ring
    have hibp := integral_neg_log_pow_ibp
      (by fun_prop : Continuous v).continuousOn (by fun_prop : Continuous v').continuousOn
      hv_deriv hv0 (Nat.succ_pos m)
    have hcongr : (∫ t in (0 : ℝ)..1,
        (-Real.log t) ^ (m + 1) / ((m + 1).factorial : ℝ) * (((a * t + 1) ^ j - 1) / t)) =
        ∫ t in (0 : ℝ)..1, (-Real.log t) ^ (m + 1) / ((m + 1).factorial : ℝ) * v' t := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      dsimp only [v']
      rw [one_add_mul_pow_sub_one_eq_sum, mul_div_cancel_left₀ _ ht.1.ne']
    rw [hcongr, hibp, Nat.succ_sub_one]
    have hsplit : (fun t : ℝ ↦ (-Real.log t) ^ m / (m.factorial : ℝ) * (v t / t)) =
        fun t : ℝ ↦ ∑ l ∈ Icc 1 j, (1 / (l : ℝ)) *
          ((-Real.log t) ^ m / (m.factorial : ℝ) * (((a * t + 1) ^ l - 1) / t)) := by
      ext t; dsimp only [v]; rw [sum_div, mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, ih]
      rw [antitone_cons_succ_sum]
      refine sum_bij (fun l hl ↦ ⟨l - 1, by have := mem_Icc.mp hl; omega⟩)
        (fun _ _ ↦ mem_univ _)
        (fun l₁ hl₁ l₂ hl₂ h ↦ by
          have := (mem_Icc.mp hl₁).1; have := (mem_Icc.mp hl₂).1
          have := congrArg Fin.val h; dsimp at this; omega)
        (fun head _ ↦ ⟨(head : ℕ) + 1, mem_Icc.mpr ⟨Nat.succ_pos _, head.2⟩,
          Fin.ext (Nat.add_sub_cancel _ 1)⟩)
        fun l hl ↦ ?_
      have hl1 : 1 ≤ l := (mem_Icc.mp hl).1
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl1
      simp only [Nat.add_sub_cancel]
      rw [mul_sum]
      refine sum_congr rfl fun u _ ↦ ?_
      conv_rhs => rw [Fin.prod_univ_succ]
      have hlast_eq : Fin.last (m + 1) = (Fin.last m).succ := rfl
      rw [hlast_eq]
      simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_add, Nat.cast_one]
      rw [div_mul_div_comm, one_mul]
    · intro l _
      have hcont := (intervalIntegrable_neg_log_pow_mul_cont
        (by fun_prop : Continuous fun t : ℝ ↦ ∑ k ∈ range l, a * (a * t + 1) ^ k).continuousOn m)
        |>.const_mul ((1 / (l : ℝ)) * ((m.factorial : ℝ)⁻¹))
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hcont ⊢
      refine hcont.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      rw [one_add_mul_pow_sub_one_eq_sum, mul_div_cancel_left₀ _ ht.1.ne']
      ring

/-- Degree-$0$ logarithmic-binomial integral on $[0, 1]$: for $1 \le j$ and $\alpha \ne 0$,
$\int_0^1 (1 + \alpha t)^{j-1}\,dt = \frac{(\alpha + 1)^j - 1}{\alpha j}$. -/
theorem integral_one_add_mul_pow_eq {j : ℕ} (hj : 1 ≤ j) {α : ℝ} (hα : α ≠ 0) :
    (∫ t in (0 : ℝ)..1, (1 + α * t) ^ (j - 1)) = ((α + 1) ^ j - 1) / (α * (j : ℝ)) := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (1 + α * x) ^ j / (α * (j : ℝ))) ((1 + α * t) ^ (j - 1)) t :=
    fun t _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 + α * x) α t := by
        simpa using ((hasDerivAt_id t).const_mul α).const_add 1
      refine ((hlin.pow j).div_const (α * (j : ℝ))).congr_deriv ?_
      field_simp [hα, hj0]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 + α * t) ^ (j - 1)).intervalIntegrable 0 1)]
  simp [add_comm, sub_div]

private lemma integral_log_one_sub_pow_mul_one_add_mul_eq_of_ne_neg_one {j m : ℕ} (hj : 1 ≤ j)
    (hm : 1 ≤ m) {α : ℝ} (hα : α ≠ 0) (hα1 : α + 1 ≠ 0) :
    (∫ t in (0 : ℝ)..1, Real.log (1 - t) ^ m * (1 + α * t) ^ (j - 1)) =
      (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) * ((α + 1) ^ j / (α * (j : ℝ))) *
        ∑ u : {u : Fin m → Fin j // Antitone u},
          ((α + 1) ^ (-((u.1 ⟨m - 1, by omega⟩ : ℕ) + 1 : ℤ)) - 1) /
            ∏ i : Fin m, (((u.1 i : ℕ) + 1 : ℝ)) := by
  let a : ℝ := -α / (α + 1)
  have ha0 : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hα) hα1
  have ha1 : a + 1 = (α + 1)⁻¹ := by
    dsimp only [a]; field_simp [hα1]; ring
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let g : ℝ → ℝ := fun t ↦ (a * t + 1) ^ j - 1
  let g' : ℝ → ℝ := fun t ↦ a * (j : ℝ) * (a * t + 1) ^ (j - 1)
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ a * x + 1) a t := by
      simpa using ((hasDerivAt_id t).const_mul a).add_const 1
    refine ((hlin.pow j).sub_const 1).congr_deriv ?_
    dsimp only [g']; ring
  have hg0 : ∃ h : ℝ → ℝ, ContinuousOn h (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t = t * h t :=
    ⟨fun t ↦ ∑ k ∈ range j, a * (a * t + 1) ^ k,
      (by fun_prop : Continuous fun t : ℝ ↦ ∑ k ∈ range j, a * (a * t + 1) ^ k).continuousOn,
      fun t _ ↦ one_add_mul_pow_sub_one_eq_sum a j t⟩
  have hibp := integral_neg_log_pow_ibp (by fun_prop : Continuous g).continuousOn
    (by fun_prop : Continuous g').continuousOn hg_deriv hg0 hm
  have hker := integral_neg_log_pow_div_factorial_mul_polyKernel a j (m - 1)
  have hsub1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hrhs_eq : (∫ t in (0 : ℝ)..1,
        (-Real.log t) ^ (m - 1) / ((m - 1).factorial : ℝ) * (g t / t)) =
      ∑ u : {u : Fin m → Fin j // Antitone u},
        ((α + 1) ^ (-((u.1 ⟨m - 1, by omega⟩ : ℕ) + 1 : ℤ)) - 1) /
          ∏ i : Fin m, (((u.1 i : ℕ) + 1 : ℝ)) := by
    rw [show (fun t : ℝ ↦ (-Real.log t) ^ (m - 1) / ((m - 1).factorial : ℝ) * (g t / t)) =
        fun t : ℝ ↦ (-Real.log t) ^ (m - 1) / ((m - 1).factorial : ℝ) * (((a * t + 1) ^ j - 1) / t)
        from rfl, hker]
    let e : {u : Fin (m - 1 + 1) → Fin j // Antitone u} ≃
        {u : Fin m → Fin j // Antitone u} :=
      ⟨fun u ↦ ⟨fun i ↦ u.1 (i.cast hsub1.symm), fun _ _ h ↦ u.2 h⟩,
       fun u ↦ ⟨fun i ↦ u.1 (i.cast hsub1), fun _ _ h ↦ u.2 h⟩,
       fun _ ↦ Subtype.ext (funext fun _ ↦ rfl), fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)⟩
    rw [← e.symm.sum_comp]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [← (finCongr hsub1).prod_comp]
    have hpow : (a + 1) ^ ((u.1 ⟨m - 1, by omega⟩ : ℕ) + 1) =
        (α + 1) ^ (-((u.1 ⟨m - 1, by omega⟩ : ℕ) + 1 : ℤ)) := by
      rw [ha1, inv_pow, ← zpow_natCast, ← zpow_neg]
      push_cast
      rfl
    simp only [e, Equiv.coe_fn_symm_mk, Fin.last, Fin.cast_mk, hpow]
    rfl
  rw [hrhs_eq] at hibp
  have hsub_t : (∫ t in (0 : ℝ)..1, Real.log (1 - t) ^ m * (1 + α * t) ^ (j - 1)) =
      (-1 : ℝ) ^ m * (α + 1) ^ (j - 1) *
        ∫ t in (0 : ℝ)..1, (-Real.log t) ^ m * (a * t + 1) ^ (j - 1) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ Real.log (1 - t) ^ m * (1 + α * t) ^ (j - 1)) (1 : ℝ) (a := 0) (b := 1)
    simp only [sub_zero, sub_self, sub_sub_cancel] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hlin : 1 + α * (1 - t) = (α + 1) * (a * t + 1) := by
      dsimp only [a]; field_simp [hα1]; ring
    have hsign : Real.log t ^ m = (-1 : ℝ) ^ m * (-Real.log t) ^ m := by
      rw [← mul_pow]; ring
    rw [hlin, mul_pow, hsign]
    ring
  have hpull : (∫ t in (0 : ℝ)..1, (-Real.log t) ^ m / (m.factorial : ℝ) * g' t) =
      (a * (j : ℝ) / (m.factorial : ℝ)) *
        ∫ t in (0 : ℝ)..1, (-Real.log t) ^ m * (a * t + 1) ^ (j - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [g']; ring
  rw [hpull] at hibp
  have hbase : (∫ t in (0 : ℝ)..1, (-Real.log t) ^ m * (a * t + 1) ^ (j - 1)) =
      ((m.factorial : ℝ) / (a * (j : ℝ))) *
        ∑ u : {u : Fin m → Fin j // Antitone u},
          ((α + 1) ^ (-((u.1 ⟨m - 1, by omega⟩ : ℕ) + 1 : ℤ)) - 1) /
            ∏ i : Fin m, (((u.1 i : ℕ) + 1 : ℝ)) := by
    have hne : a * (j : ℝ) / (m.factorial : ℝ) ≠ 0 :=
      div_ne_zero (mul_ne_zero ha0 hj0) hfac_ne
    have h := congrArg ((a * (j : ℝ) / (m.factorial : ℝ))⁻¹ * ·) hibp
    rw [inv_mul_cancel_left₀ hne, inv_div] at h
    exact h
  rw [hsub_t, hbase]
  have hcoeff : (-1 : ℝ) ^ m * (α + 1) ^ (j - 1) * ((m.factorial : ℝ) / (a * (j : ℝ))) =
      (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) * ((α + 1) ^ j / (α * (j : ℝ))) := by
    dsimp only [a]
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp [hα, hα1, hj0]
  rw [← mul_assoc, hcoeff]

/-- Logarithmic-binomial integral evaluation on $[0, 1]$ (cleared-denominator form valid for
all $\alpha \ne 0$, including $\alpha = -1$): for $1 \le j$, $1 \le m$, and $\alpha \ne 0$,
$\int_0^1 \log^m(1 - t)(1 + \alpha t)^{j-1}\,dt
  = (-1)^{m+1} \frac{m!}{\alpha j} \sum_{j \ge j_1 \ge \cdots \ge j_m \ge 1}
      \frac{(\alpha + 1)^{j - j_m} - (\alpha + 1)^j}{j_1 \cdots j_m}$. -/
theorem integral_log_one_sub_pow_mul_one_add_mul_eq_cleared {j m : ℕ} (hj : 1 ≤ j) (hm : 1 ≤ m)
    {α : ℝ} (hα : α ≠ 0) :
    (∫ t in (0 : ℝ)..1, Real.log (1 - t) ^ m * (1 + α * t) ^ (j - 1)) =
      (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) / (α * (j : ℝ)) *
        ∑ u : {u : Fin m → Fin j // Antitone u},
          ((α + 1) ^ (j - ((u.1 ⟨m - 1, by omega⟩ : ℕ) + 1)) - (α + 1) ^ j) /
            ∏ i : Fin m, (((u.1 i : ℕ) + 1 : ℝ)) := by
  have heq_of_ne : ∀ β : ℝ, β ≠ 0 → β + 1 ≠ 0 →
      (∫ t in (0 : ℝ)..1, Real.log (1 - t) ^ m * (1 + β * t) ^ (j - 1)) =
        (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) / (β * (j : ℝ)) *
          ∑ u : {u : Fin m → Fin j // Antitone u},
            ((β + 1) ^ (j - ((u.1 ⟨m - 1, by omega⟩ : ℕ) + 1)) - (β + 1) ^ j) /
              ∏ i : Fin m, (((u.1 i : ℕ) + 1 : ℝ)) := fun β hβ hβ1 ↦ by
    rw [integral_log_one_sub_pow_mul_one_add_mul_eq_of_ne_neg_one hj hm hβ hβ1]
    have hrew : (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) * ((β + 1) ^ j / (β * (j : ℝ))) =
        (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) / (β * (j : ℝ)) * (β + 1) ^ j := by ring
    rw [hrew, mul_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun u _ ↦ ?_
    have hle : (u.1 ⟨m - 1, by omega⟩ : ℕ) + 1 ≤ j := (u.1 ⟨m - 1, by omega⟩).2
    have hpow : (β + 1) ^ j * (β + 1) ^ (-((u.1 ⟨m - 1, by omega⟩ : ℕ) + 1 : ℤ)) =
        (β + 1) ^ (j - ((u.1 ⟨m - 1, by omega⟩ : ℕ) + 1)) := by
      rw [← zpow_natCast (β + 1) j, ← zpow_add₀ hβ1,
        show (j : ℤ) + -((u.1 ⟨m - 1, by omega⟩ : ℕ) + 1 : ℤ) =
          ((j - ((u.1 ⟨m - 1, by omega⟩ : ℕ) + 1) : ℕ) : ℤ) by omega,
        zpow_natCast]
    calc (β + 1) ^ j * (((β + 1) ^ (-((u.1 ⟨m - 1, by omega⟩ : ℕ) + 1 : ℤ)) - 1) /
            ∏ i : Fin m, (((u.1 i : ℕ) + 1 : ℝ)))
        = ((β + 1) ^ j * (β + 1) ^ (-((u.1 ⟨m - 1, by omega⟩ : ℕ) + 1 : ℤ)) - (β + 1) ^ j) /
            ∏ i : Fin m, (((u.1 i : ℕ) + 1 : ℝ)) := by ring
      _ = ((β + 1) ^ (j - ((u.1 ⟨m - 1, by omega⟩ : ℕ) + 1)) - (β + 1) ^ j) /
            ∏ i : Fin m, (((u.1 i : ℕ) + 1 : ℝ)) := by rw [hpow]
  by_cases hα1 : α + 1 ≠ 0
  · exact heq_of_ne α hα hα1
  · push Not at hα1
    have hα_eq : α = -1 := by linarith
    subst hα_eq
    let F : ℝ → ℝ := fun β ↦ ∫ t in (0 : ℝ)..1, Real.log (1 - t) ^ m * (1 + β * t) ^ (j - 1)
    let G : ℝ → ℝ := fun β ↦ (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) / (β * (j : ℝ)) *
      ∑ u : {u : Fin m → Fin j // Antitone u},
        ((β + 1) ^ (j - ((u.1 ⟨m - 1, by omega⟩ : ℕ) + 1)) - (β + 1) ^ j) /
          ∏ i : Fin m, (((u.1 i : ℕ) + 1 : ℝ))
    have hF_eq : ∀ β : ℝ, F β = ∑ k ∈ range j,
        ((j - 1).choose k : ℝ) * β ^ k * ∫ t in (0 : ℝ)..1, t ^ k * Real.log (1 - t) ^ m := by
      intro β
      dsimp only [F]
      have hexp : (fun t : ℝ ↦ Real.log (1 - t) ^ m * (1 + β * t) ^ (j - 1)) =
          fun t : ℝ ↦ ∑ k ∈ range j,
            (((j - 1).choose k : ℝ) * β ^ k) * (t ^ k * Real.log (1 - t) ^ m) := by
        ext t
        rw [show j = j - 1 + 1 by omega, add_comm 1 (β * t), add_pow, mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [one_pow, mul_one, mul_pow]; ring
      rw [hexp, intervalIntegral.integral_finsetSum fun k _ ↦
        (intervalIntegrable_pow_mul_log_one_sub k m).const_mul _]
      simp_rw [intervalIntegral.integral_const_mul]
    have hF_cont : Continuous F := by
      rw [show F = fun β ↦ ∑ k ∈ range j,
        ((j - 1).choose k : ℝ) * β ^ k * ∫ t in (0 : ℝ)..1, t ^ k * Real.log (1 - t) ^ m from
        funext hF_eq]
      fun_prop
    have hG_cont : ContinuousAt G (-1) := by
      have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hden : (-1 : ℝ) * (j : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hj0
      refine (continuousAt_const.div (continuousAt_id.mul continuousAt_const) hden).mul ?_
      exact (by fun_prop : Continuous fun β : ℝ ↦
        ∑ u : {u : Fin m → Fin j // Antitone u},
          ((β + 1) ^ (j - ((u.1 ⟨m - 1, by omega⟩ : ℕ) + 1)) - (β + 1) ^ j) /
            ∏ i : Fin m, (((u.1 i : ℕ) + 1 : ℝ))).continuousAt
    have hev : F =ᶠ[𝓝[≠] (-1 : ℝ)] G := by
      have hmem : {β : ℝ | β ≠ 0} ∈ 𝓝 (-1 : ℝ) :=
        isOpen_ne.mem_nhds (by norm_num)
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with β hβ0 hβ1
      have hβne : β ≠ -1 := Set.mem_compl_singleton_iff.mp hβ1
      exact heq_of_ne β hβ0 (by intro h; exact hβne (by linarith))
    exact tendsto_nhds_unique
      ((hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      (hG_cont.tendsto.mono_left nhdsWithin_le_nhds)

/-- Logarithmic-binomial integral evaluation on $[0, 1]$: for $1 \le j$, $1 \le m$, and
$\alpha \in \mathbb{R} \setminus \{0, -1\}$,
$\int_0^1 \log^m(1 - t)(1 + \alpha t)^{j-1}\,dt
  = (-1)^{m+1} m! \frac{(\alpha + 1)^j}{\alpha j}
      \sum_{j \ge j_1 \ge \cdots \ge j_m \ge 1} \frac{(\alpha + 1)^{-j_m} - 1}{j_1 \cdots j_m}$. -/
theorem integral_log_one_sub_pow_mul_one_add_mul_eq {j m : ℕ} (hj : 1 ≤ j) (hm : 1 ≤ m)
    {α : ℝ} (hα : α ≠ 0) (hα1 : α + 1 ≠ 0) :
    (∫ t in (0 : ℝ)..1, Real.log (1 - t) ^ m * (1 + α * t) ^ (j - 1)) =
      (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) * ((α + 1) ^ j / (α * (j : ℝ))) *
        ∑ u : {u : Fin m → Fin j // Antitone u},
          ((α + 1) ^ (-((u.1 ⟨m - 1, by omega⟩ : ℕ) + 1 : ℤ)) - 1) /
            ∏ i : Fin m, (((u.1 i : ℕ) + 1 : ℝ)) :=
  integral_log_one_sub_pow_mul_one_add_mul_eq_of_ne_neg_one hj hm hα hα1

/-- Logarithmic kernel integral evaluation on $[0, 1]$: for $j \in \mathbb{N}_0$, $1 \le r$, and
$\alpha \in \mathbb{R}$,
$\int_0^1 \frac{\log^{r-1}(1 - z)\bigl((\alpha z + 1)^j - 1\bigr)}{z}\,dz
  = (-1)^{r-1} (r - 1)! \sum_{j \ge n_1 \ge \cdots \ge n_r \ge 1}
      \frac{(\alpha + 1)^{n_1} - (\alpha + 1)^{n_1 - n_r}}{n_1 \cdots n_r}$. -/
theorem integral_log_one_sub_pow_div_mul_one_add_mul_sub_one_eq (j : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (α : ℝ) :
    (∫ z in (0 : ℝ)..1, Real.log (1 - z) ^ (r - 1) * (((α * z + 1) ^ j - 1) / z)) =
      (-1 : ℝ) ^ (r - 1) * ((r - 1).factorial : ℝ) *
        ∑ u : {u : Fin r → Fin j // Antitone u},
          ((α + 1) ^ ((u.1 ⟨0, by omega⟩ : ℕ) + 1) -
            (α + 1) ^ (((u.1 ⟨0, by omega⟩ : ℕ) + 1) - ((u.1 ⟨r - 1, by omega⟩ : ℕ) + 1))) /
            ∏ i : Fin r, (((u.1 i : ℕ) + 1 : ℝ)) := by
  by_cases hα : α = 0
  · subst hα
    have hlhs :
        (∫ z in (0 : ℝ)..1, Real.log (1 - z) ^ (r - 1) * (((0 * z + 1) ^ j - 1) / z)) = 0 := by
      simp
    have hrhs : (∑ u : {u : Fin r → Fin j // Antitone u},
        ((0 + 1 : ℝ) ^ ((u.1 ⟨0, by omega⟩ : ℕ) + 1) -
          (0 + 1 : ℝ) ^ (((u.1 ⟨0, by omega⟩ : ℕ) + 1) - ((u.1 ⟨r - 1, by omega⟩ : ℕ) + 1))) /
          ∏ i : Fin r, (((u.1 i : ℕ) + 1 : ℝ))) = 0 := by
      simp
    rw [hlhs, hrhs, mul_zero]
  · have hcongr :
        (∫ z in (0 : ℝ)..1, Real.log (1 - z) ^ (r - 1) * (((α * z + 1) ^ j - 1) / z)) =
        ∫ z in (0 : ℝ)..1, ∑ k ∈ range j, α * (Real.log (1 - z) ^ (r - 1) * (1 + α * z) ^ k) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
      rw [one_add_mul_pow_sub_one_eq_sum, mul_div_cancel_left₀ _ hz.1.ne', mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
    have hint_k : ∀ k ∈ range j,
        IntervalIntegrable (fun z : ℝ ↦ α * (Real.log (1 - z) ^ (r - 1) * (1 + α * z) ^ k))
          volume 0 1 := fun k _ ↦ by
      have h1 : IntervalIntegrable
          (fun u : ℝ ↦ (-Real.log u) ^ (r - 1) * (1 + α * (1 - u)) ^ k) volume 0 1 :=
        intervalIntegrable_neg_log_pow_mul_cont
          (by fun_prop : Continuous fun u : ℝ ↦ (1 + α * (1 - u)) ^ k).continuousOn (r - 1)
      have h2 := (h1.comp_sub_left (1 : ℝ)).symm
      simp only [sub_zero, sub_self, sub_sub_cancel] at h2
      refine (h2.const_mul (α * (-1 : ℝ) ^ (r - 1))).congr fun u _ ↦ ?_
      have hsign : Real.log (1 - u) ^ (r - 1) =
          (-1 : ℝ) ^ (r - 1) * (-Real.log (1 - u)) ^ (r - 1) := by
        rw [← mul_pow]; ring
      rw [hsign]; ring
    rw [hcongr, intervalIntegral.integral_finsetSum hint_k]
    simp_rw [intervalIntegral.integral_const_mul]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr
    simp only [Nat.add_sub_cancel]
    cases d with
    | zero =>
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one]
      have hterm : ∀ k ∈ range j,
          α * (∫ z in (0 : ℝ)..1, (1 + α * z) ^ k) =
            ((α + 1) ^ (k + 1) - 1) / ((k + 1 : ℕ) : ℝ) := fun k _ ↦ by
        have h := integral_one_add_mul_pow_eq (j := k + 1) (Nat.succ_pos k) hα
        simp only [Nat.add_sub_cancel] at h
        rw [h]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hα, hk1]
      rw [sum_congr rfl hterm]
      symm
      refine sum_bij (fun u _ ↦ (u.1 0 : ℕ)) (fun u _ ↦ mem_range.mpr (u.1 0).2)
        (fun u₁ _ u₂ _ h ↦ Subtype.ext (funext fun i ↦ Fin.ext (by
          have hi : i = 0 := Fin.eq_zero i; subst hi; exact h)))
        (fun k hk ↦ ⟨⟨fun _ ↦ ⟨k, mem_range.mp hk⟩, antitone_const⟩, mem_univ _, rfl⟩)
        fun u _ ↦ by
          change ((α + 1) ^ ((u.1 0 : ℕ) + 1) - (α + 1) ^ (((u.1 0 : ℕ) + 1) - ((u.1 0 : ℕ) + 1))) /
            ∏ i : Fin 1, (((u.1 i : ℕ) + 1 : ℝ)) = _
          rw [Fin.prod_univ_one, Nat.sub_self, pow_zero]
          simp only [Nat.cast_add, Nat.cast_one]
    | succ d =>
      rw [antitone_cons_succ_sum]
      rw [mul_sum]
      refine sum_bij (fun k hk ↦ ⟨k, mem_range.mp hk⟩) (fun _ _ ↦ mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Fin.val h)
        (fun head _ ↦ ⟨(head : ℕ), mem_range.mpr head.2, Fin.ext rfl⟩)
        fun k hk ↦ ?_
      have hprop := integral_log_one_sub_pow_mul_one_add_mul_eq_cleared
        (j := k + 1) (m := d + 1) (Nat.succ_pos k) (Nat.succ_pos d) hα
      simp only [Nat.add_sub_cancel] at hprop
      rw [hprop, mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun v _ ↦ ?_
      conv_rhs => rw [Fin.prod_univ_succ]
      have hzero_eq : (⟨0, by omega⟩ : Fin (d + 2)) = 0 := rfl
      have hlast_eq : (⟨d + 1, by omega⟩ : Fin (d + 2)) = (⟨d, by omega⟩ : Fin (d + 1)).succ := rfl
      rw [hzero_eq, hlast_eq]
      simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_add, Nat.cast_one]
      have hpow_neg : (-1 : ℝ) ^ (d + 1 + 1) = -((-1 : ℝ) ^ (d + 1)) := by rw [pow_succ]; ring
      rw [hpow_neg]
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hα, hk1]
      ring

end LogBinomialProp35

end Papers.arxiv_2403_17952
