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

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Higher-Order Sensitivity Products and $L^p$ Product Difference Bounds

Formalizes Section 4.2 (`Higher order sensitivities`, `SDE_analysis.tex:491-581`) of
Michael B. Giles, *Strong convergence of path sensitivities* (`arXiv:2411.15930v1`):
1. Algebraic telescoping decomposition for $k$-fold products of scalar random variables and the
   $k$-fold Hölder expectation inequality.
2. The $L^p$ product-difference bound (`SDE_analysis.tex:542-556`): for $k \ge 1$, $p \ge 1$
   (in particular $p \ge 2$), and scalar random variables $u_i, v_i$ ($i \in \mathrm{Fin}\,k$)
   with $pk$-th moments bounded by $C_{pk}$ and $pk$-th difference moments bounded by $D_{pk}$,
   $$\mathbb{E}\left[\left|\prod_{i=1}^k u_i - \prod_{i=1}^k v_i\right|^p\right]
     \le k^p \, C_{pk}^{1 - 1/k} \, D_{pk}^{1/k}.$$
3. Second-order sensitivity SDE drift and diffusion coefficients (`SDE_analysis.tex:504-506`)
   and general $k$-th order sensitivity forcing monomials (`SDE_analysis.tex:511-521`).

## Main declarations

* `Papers.«arxiv-2411.15930».finset_prod_sub_prod_eq_sum`: telescoping identity for products on
  `Fin k`.
* `Papers.«arxiv-2411.15930».integral_prod_le_prod_integral_rpow`: $k$-fold Hölder inequality on a
  measure space.
* `Papers.«arxiv-2411.15930».integral_abs_prod_sub_prod_rpow_le`: $L^p$ product difference
  estimate (`SDE_analysis.tex:542-556`).
* `Papers.«arxiv-2411.15930».secondOrderSensitivityDrift`,
  `Papers.«arxiv-2411.15930».secondOrderSensitivityDiff`,
  `Papers.«arxiv-2411.15930».higherOrderSensitivityMonomial`: higher-order sensitivity SDE forcing
  terms (`SDE_analysis.tex:504-521`).

## Source correspondence

* `SDE_analysis.tex` (`arXiv:2411.15930v1`):
  * Section 4.2 (`SDE_analysis.tex:504-506`, `511-521`): `secondOrderSensitivityDrift`,
    `secondOrderSensitivityDiff`, `higherOrderSensitivityMonomial`.
  * Section 4.2 Lemma 4 (`SDE_analysis.tex:542-556`, proof `557-581`):
    `finset_prod_sub_prod_eq_sum`, `integral_prod_le_prod_integral_rpow`,
    `integral_abs_prod_sub_prod_rpow_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators ENNReal

namespace Papers.arxiv_2411_15930

/-! ### Algebraic telescoping identity for $k$-fold products -/

section TelescopingProduct

/-- Telescoping decomposition of a $k$-fold product difference (`SDE_analysis.tex:561-563`):
$$\prod_{i \in \mathrm{Fin}\,k} u_i - \prod_{i \in \mathrm{Fin}\,k} v_i
  = \sum_{j \in \mathrm{Fin}\,k}
    \left(\prod_{i < j} v_i\right)(u_j - v_j)\left(\prod_{i > j} u_i\right).$$ -/
theorem finset_prod_sub_prod_eq_sum {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (u v : Fin k → R),
      (∏ i : Fin k, u i) - (∏ i : Fin k, v i) =
        ∑ j : Fin k,
          (∏ i ∈ univ.filter (· < j), v i) * (u j - v j) *
            (∏ i ∈ univ.filter (j < ·), u i)
  | 0, _, _ => by simp
  | k + 1, u, v => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have h0_lt : (univ.filter fun i : Fin (k + 1) ↦ i < 0) = ∅ := by
      ext i; simp
    have h0_gt : (univ.filter fun i : Fin (k + 1) ↦ 0 < i) =
        univ.map (Fin.succEmb k) := by
      ext i; cases i using Fin.cases with
      | zero => simp
      | succ j => simp [Fin.succ_pos]
    rw [h0_lt, h0_gt, prod_empty, one_mul, prod_map]
    have h_head : (u 0 - v 0) * (∏ x : Fin k, u (Fin.succEmb k x)) =
        1 * (u 0 - v 0) * (∏ i : Fin k, u i.succ) := by
      simp [one_mul]
    rw [h_head]
    have h_ih := finset_prod_sub_prod_eq_sum k (fun i ↦ u i.succ) (fun i ↦ v i.succ)
    have h_tail : (∑ j : Fin k,
        (∏ i ∈ univ.filter (· < j.succ), v i) * (u j.succ - v j.succ) *
          (∏ i ∈ univ.filter (j.succ < ·), u i)) =
        v 0 * ((∏ i : Fin k, u i.succ) - (∏ i : Fin k, v i.succ)) := by
      rw [h_ih, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      have hlt_j : (univ.filter fun i : Fin (k + 1) ↦ i < j.succ) =
          insert 0 ((univ.filter fun i : Fin k ↦ i < j).map (Fin.succEmb k)) := by
        ext i; cases i using Fin.cases with
        | zero => simp [Fin.succ_pos]
        | succ m => simp [Fin.succ_lt_succ_iff]
      have hgt_j : (univ.filter fun i : Fin (k + 1) ↦ j.succ < i) =
          (univ.filter fun i : Fin k ↦ j < i).map (Fin.succEmb k) := by
        ext i; cases i using Fin.cases with
        | zero => simp
        | succ m => simp [Fin.succ_lt_succ_iff]
      rw [hlt_j, prod_insert (by simp), prod_map, hgt_j, prod_map]
      change (v 0 * ∏ i ∈ univ.filter (· < j), v i.succ) * (u j.succ - v j.succ) *
          (∏ i ∈ univ.filter (j < ·), u i.succ) =
        v 0 * ((∏ i ∈ univ.filter (· < j), v i.succ) * (u j.succ - v j.succ) *
          (∏ i ∈ univ.filter (j < ·), u i.succ))
      ring
    rw [h_tail]
    ring

end TelescopingProduct

/-! ### $k$-fold Hölder inequality and $L^p$ product difference estimate -/

section HolderAndProductBound

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma finset_prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (y : ℝ) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, f i ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha,
      mul_rpow (hf a (mem_insert_self a s)) (prod_nonneg fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma integrable_sum_of_mem {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact sum_insert ha
    rw [hsum]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma integral_sum_of_mem {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact sum_insert ha
    rw [hsum, integral_add (hf a (mem_insert_self a s))
      (integrable_sum_of_mem s fun i hi ↦ hf i (mem_insert_of_mem hi)),
      sum_insert ha, ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma aestronglyMeasurable_finset_prod {ι : Type*} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) P) :
    AEStronglyMeasurable (fun ω ↦ ∏ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aestronglyMeasurable_const
  | insert a s ha ih =>
    have hprod : (fun ω ↦ ∏ i ∈ insert a s, f i ω) = fun ω ↦ f a ω * ∏ i ∈ s, f i ω := by
      ext ω; exact prod_insert ha
    rw [hprod]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma memLp_rpow_of_integrable_rpow {g : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hg_meas : AEStronglyMeasurable g P)
    (hg_nn : ∀ ω, 0 ≤ g ω) (hg_int : Integrable (fun ω ↦ g ω ^ r) P) :
    MemLp g (ENNReal.ofReal r) P := by
  have hr_ne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hr_ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le]
  · have hcongr : (fun ω ↦ ‖g ω‖ₑ ^ r) = fun ω ↦ ENNReal.ofReal (g ω ^ r) := by
      ext ω
      rw [Real.eNorm_eq_ofReal (hg_nn ω), ENNReal.ofReal_rpow_of_nonneg (hg_nn ω) hr.le]
    rw [hcongr]
    exact (hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦ rpow_nonneg (hg_nn ω) r)).mp
      hg_int.hasFiniteIntegral
  · exact hg_meas

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf₀ : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have ha0 := hf₀ a (mem_insert_self a s)
    have hag := hfg a (mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := prod_nonneg fun i hi ↦ hf₀ i (mem_insert_of_mem hi)
    exact mul_le_mul hag (ih (fun i hi ↦ hf₀ i (mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (mem_insert_of_mem hi))) hs0 (ha0.trans hag)

private lemma integrable_mul_of_holderConjugate_nonneg {f g : Ω → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q)
    (hf_meas : AEStronglyMeasurable f P) (hg_meas : AEStronglyMeasurable g P)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hf_int : Integrable (fun ω ↦ f ω ^ p) P) (hg_int : Integrable (fun ω ↦ g ω ^ q) P) :
    Integrable (fun ω ↦ f ω * g ω) P := by
  refine ((hf_int.const_mul (1 / p)).add (hg_int.const_mul (1 / q))).mono'
    (hf_meas.mul hg_meas) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hf_nn ω) (hg_nn ω))]
  simpa [div_eq_inv_mul] using Real.young_inequality_of_nonneg (hf_nn ω) (hg_nn ω) hpq

private lemma integrable_prod_rpow_of_memLp_pow {k : ℕ}
    {f : Fin k → Ω → ℝ} (hf_meas : ∀ i, AEStronglyMeasurable (f i) P)
    (hf_nonneg : ∀ i ω, 0 ≤ f i ω)
    (hf_int : ∀ i, Integrable (fun ω ↦ f i ω ^ k) P) :
    ∀ s : Finset (Fin k), s.Nonempty →
      Integrable (fun ω ↦ (∏ i ∈ s, f i ω) ^ ((k : ℝ) / (s.card : ℝ))) P := by
  intro s hs
  induction s using Finset.induction_on with
  | empty => exact absurd hs not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs_ne : s.Nonempty
    · have hcard_s : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
      have hcard_as : (insert a s).card = s.card + 1 := card_insert_of_notMem ha
      have hcard_pos : 0 < ((insert a s).card : ℝ) := by rw [hcard_as]; positivity
      have hp : 1 < ((insert a s).card : ℝ) := by
        rw [hcard_as, Nat.cast_add, Nat.cast_one]; linarith
      have hconj : (((insert a s).card : ℝ)).HolderConjugate
          (((insert a s).card : ℝ) / (s.card : ℝ)) := by
        rw [Real.holderConjugate_iff]
        refine ⟨hp, ?_⟩
        rw [hcard_as, Nat.cast_add, Nat.cast_one]
        field_simp [hcard_s.ne']
        ring
      have h_int_a : Integrable
          (fun ω ↦ (f a ω ^ ((k : ℝ) / ((insert a s).card : ℝ))) ^ ((insert a s).card : ℝ)) P := by
        refine (hf_int a).congr (.of_forall fun ω ↦ ?_)
        dsimp only
        rw [← rpow_mul (hf_nonneg a ω), div_mul_cancel₀ _ hcard_pos.ne', rpow_natCast]
      have h_int_s : Integrable
          (fun ω ↦ ((∏ i ∈ s, f i ω) ^ ((k : ℝ) / ((insert a s).card : ℝ))) ^
            (((insert a s).card : ℝ) / (s.card : ℝ))) P := by
        refine (ih hs_ne).congr (.of_forall fun ω ↦ ?_)
        have hprod_nn : 0 ≤ ∏ i ∈ s, f i ω := prod_nonneg fun i _ ↦ hf_nonneg i ω
        dsimp only
        rw [← rpow_mul hprod_nn, div_mul_div_cancel₀ hcard_pos.ne']
      have h_meas_a : AEStronglyMeasurable
          (fun ω ↦ f a ω ^ ((k : ℝ) / ((insert a s).card : ℝ))) P :=
        (Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable (hf_meas a)
      have h_meas_s : AEStronglyMeasurable
          (fun ω ↦ (∏ i ∈ s, f i ω) ^ ((k : ℝ) / ((insert a s).card : ℝ))) P :=
        (Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable
          (aestronglyMeasurable_finset_prod s fun i _ ↦ hf_meas i)
      refine (integrable_mul_of_holderConjugate_nonneg hconj h_meas_a h_meas_s
        (fun ω ↦ rpow_nonneg (hf_nonneg a ω) _)
        (fun ω ↦ rpow_nonneg (prod_nonneg fun i _ ↦ hf_nonneg i ω) _)
        h_int_a h_int_s).congr (.of_forall fun ω ↦ ?_)
      have hprod_nn : 0 ≤ ∏ i ∈ s, f i ω := prod_nonneg fun i _ ↦ hf_nonneg i ω
      dsimp only
      rw [prod_insert ha, mul_rpow (hf_nonneg a ω) hprod_nn]
    · rw [not_nonempty_iff_eq_empty] at hs_ne
      subst hs_ne
      simp only [insert_empty_eq, card_singleton, Nat.cast_one, div_one, prod_singleton,
        rpow_natCast]
      exact hf_int a

private lemma integral_finset_prod_rpow_le {k : ℕ}
    {f : Fin k → Ω → ℝ} (hf_meas : ∀ i, AEStronglyMeasurable (f i) P)
    (hf_nonneg : ∀ i ω, 0 ≤ f i ω)
    (hf_int : ∀ i, Integrable (fun ω ↦ f i ω ^ k) P) :
    ∀ s : Finset (Fin k), s.Nonempty →
      ∫ ω, (∏ i ∈ s, f i ω) ^ ((k : ℝ) / (s.card : ℝ)) ∂P ≤
        ∏ i ∈ s, (∫ ω, f i ω ^ k ∂P) ^ ((1 : ℝ) / (s.card : ℝ)) := by
  intro s hs
  induction s using Finset.induction_on with
  | empty => exact absurd hs not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs_ne : s.Nonempty
    · have hcard_s : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
      have hcard_as : (insert a s).card = s.card + 1 := card_insert_of_notMem ha
      have hcard_pos : 0 < ((insert a s).card : ℝ) := by rw [hcard_as]; positivity
      have hp : 1 < ((insert a s).card : ℝ) := by
        rw [hcard_as, Nat.cast_add, Nat.cast_one]; linarith
      have hconj : (((insert a s).card : ℝ)).HolderConjugate
          (((insert a s).card : ℝ) / (s.card : ℝ)) := by
        rw [Real.holderConjugate_iff]
        refine ⟨hp, ?_⟩
        rw [hcard_as, Nat.cast_add, Nat.cast_one]
        field_simp [hcard_s.ne']
        ring
      have hq_pos : 0 < ((insert a s).card : ℝ) / (s.card : ℝ) := div_pos hcard_pos hcard_s
      have h_int_a : Integrable
          (fun ω ↦ (f a ω ^ ((k : ℝ) / ((insert a s).card : ℝ))) ^ ((insert a s).card : ℝ)) P := by
        refine (hf_int a).congr (.of_forall fun ω ↦ ?_)
        dsimp only
        rw [← rpow_mul (hf_nonneg a ω), div_mul_cancel₀ _ hcard_pos.ne', rpow_natCast]
      have h_int_s : Integrable
          (fun ω ↦ ((∏ i ∈ s, f i ω) ^ ((k : ℝ) / ((insert a s).card : ℝ))) ^
            (((insert a s).card : ℝ) / (s.card : ℝ))) P := by
        refine (integrable_prod_rpow_of_memLp_pow hf_meas hf_nonneg hf_int s hs_ne).congr
          (.of_forall fun ω ↦ ?_)
        have hprod_nn : 0 ≤ ∏ i ∈ s, f i ω := prod_nonneg fun i _ ↦ hf_nonneg i ω
        dsimp only
        rw [← rpow_mul hprod_nn, div_mul_div_cancel₀ hcard_pos.ne']
      have h_meas_a : AEStronglyMeasurable
          (fun ω ↦ f a ω ^ ((k : ℝ) / ((insert a s).card : ℝ))) P :=
        (Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable (hf_meas a)
      have h_meas_s : AEStronglyMeasurable
          (fun ω ↦ (∏ i ∈ s, f i ω) ^ ((k : ℝ) / ((insert a s).card : ℝ))) P :=
        (Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable
          (aestronglyMeasurable_finset_prod s fun i _ ↦ hf_meas i)
      have h_fa := memLp_rpow_of_integrable_rpow hcard_pos h_meas_a
        (fun ω ↦ rpow_nonneg (hf_nonneg a ω) _) h_int_a
      have h_fs := memLp_rpow_of_integrable_rpow hq_pos h_meas_s
        (fun ω ↦ rpow_nonneg (prod_nonneg fun i _ ↦ hf_nonneg i ω) _) h_int_s
      have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
        (.of_forall fun ω ↦ rpow_nonneg (hf_nonneg a ω) _)
        (.of_forall fun ω ↦ rpow_nonneg (prod_nonneg fun i _ ↦ hf_nonneg i ω) _)
        h_fa h_fs
      have heq_lhs : (fun ω ↦ (∏ i ∈ insert a s, f i ω) ^ ((k : ℝ) / ((insert a s).card : ℝ))) =
          fun ω ↦ f a ω ^ ((k : ℝ) / ((insert a s).card : ℝ)) *
            (∏ i ∈ s, f i ω) ^ ((k : ℝ) / ((insert a s).card : ℝ)) := by
        ext ω
        rw [prod_insert ha, mul_rpow (hf_nonneg a ω) (prod_nonneg fun i _ ↦ hf_nonneg i ω)]
      have heq_a : ∫ ω, (f a ω ^ ((k : ℝ) / ((insert a s).card : ℝ))) ^
          ((insert a s).card : ℝ) ∂P = ∫ ω, f a ω ^ k ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ by
          dsimp only
          rw [← rpow_mul (hf_nonneg a ω), div_mul_cancel₀ _ hcard_pos.ne', rpow_natCast])
      have heq_s : ∫ ω, ((∏ i ∈ s, f i ω) ^ ((k : ℝ) / ((insert a s).card : ℝ))) ^
          (((insert a s).card : ℝ) / (s.card : ℝ)) ∂P =
          ∫ ω, (∏ i ∈ s, f i ω) ^ ((k : ℝ) / (s.card : ℝ)) ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ by
          have hprod_nn : 0 ≤ ∏ i ∈ s, f i ω := prod_nonneg fun i _ ↦ hf_nonneg i ω
          dsimp only; rw [← rpow_mul hprod_nn, div_mul_div_cancel₀ hcard_pos.ne'])
      rw [heq_lhs]
      refine hholder.trans ?_
      rw [heq_a, heq_s, one_div_div, prod_insert ha]
      have h_ih_rpow : (∫ ω, (∏ i ∈ s, f i ω) ^ ((k : ℝ) / (s.card : ℝ)) ∂P) ^
          ((s.card : ℝ) / ((insert a s).card : ℝ)) ≤
          ∏ i ∈ s, (∫ ω, f i ω ^ k ∂P) ^ ((1 : ℝ) / ((insert a s).card : ℝ)) := by
        refine (rpow_le_rpow (integral_nonneg fun ω ↦ rpow_nonneg
          (prod_nonneg fun i _ ↦ hf_nonneg i ω) _) (ih hs_ne) (by positivity)).trans ?_
        rw [finset_prod_rpow_eq s _
          (fun i _ ↦ rpow_nonneg (integral_nonneg fun ω ↦ pow_nonneg (hf_nonneg i ω) k) _) _]
        refine finset_prod_le_prod_nonneg s
          (fun i _ ↦ rpow_nonneg (rpow_nonneg
            (integral_nonneg fun ω ↦ pow_nonneg (hf_nonneg i ω) k) _) _)
          fun i _ ↦ ?_
        rw [← rpow_mul (integral_nonneg fun ω ↦ pow_nonneg (hf_nonneg i ω) k)]
        field_simp [hcard_s.ne']
        exact le_rfl
      exact mul_le_mul_of_nonneg_left h_ih_rpow
        (rpow_nonneg (integral_nonneg fun ω ↦ pow_nonneg (hf_nonneg a ω) k) _)
    · rw [not_nonempty_iff_eq_empty] at hs_ne
      subst hs_ne
      simp only [insert_empty_eq, card_singleton, Nat.cast_one, div_one, prod_singleton,
        rpow_natCast, rpow_one, le_rfl]

/-- **$k$-fold Hölder inequality** on a measure space (`SDE_analysis.tex:573-579`): for $k \ge 1$
and nonnegative functions $f_i$ ($i \in \mathrm{Fin}\,k$) with $f_i^k \in L^1(P)$,
$$\int_\Omega \prod_{i \in \mathrm{Fin}\,k} f_i(\omega)\,dP(\omega)
  \le \prod_{i \in \mathrm{Fin}\,k} \left(\int_\Omega f_i(\omega)^k\,dP(\omega)\right)^{1/k}.$$ -/
theorem integral_prod_le_prod_integral_rpow {k : ℕ} (hk : 1 ≤ k)
    {f : Fin k → Ω → ℝ} (hf_meas : ∀ i, AEStronglyMeasurable (f i) P)
    (hf_nonneg : ∀ i ω, 0 ≤ f i ω)
    (hf_int : ∀ i, Integrable (fun ω ↦ f i ω ^ k) P) :
    Integrable (fun ω ↦ ∏ i : Fin k, f i ω) P ∧
      ∫ ω, ∏ i : Fin k, f i ω ∂P ≤
        ∏ i : Fin k, (∫ ω, f i ω ^ k ∂P) ^ ((1 : ℝ) / (k : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have huniv : (univ : Finset (Fin k)).Nonempty :=
    univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
  have hint := integrable_prod_rpow_of_memLp_pow hf_meas hf_nonneg hf_int univ huniv
  have hle := integral_finset_prod_rpow_le hf_meas hf_nonneg hf_int univ huniv
  simp only [card_univ, Fintype.card_fin, div_self hk_ne, rpow_one] at hint hle
  exact ⟨hint, hle⟩

/-- **$L^p$ bound for $k$-fold product differences** (`SDE_analysis.tex:542-556`,
Section 4.2 Lemma): for any $k \ge 1$, $p \ge 1$ (in particular $p \ge 2$), and scalar random
variables $u_i, v_i : \Omega \to \mathbb{R}$ ($i \in \mathrm{Fin}\,k$) such that $|u_i|^{pk}$,
$|v_i|^{pk}$, and $|u_i - v_i|^{pk}$ are integrable with expectations bounded by $C_{pk}$ and
$D_{pk}$,
$$\mathbb{E}\left[\left|\prod_{i=1}^k u_i - \prod_{i=1}^k v_i\right|^p\right]
  \le k^p \, C_{pk}^{1 - 1 / k} \, D_{pk}^{1 / k}.$$ -/
theorem integral_abs_prod_sub_prod_rpow_le {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 ≤ p)
    {u v : Fin k → Ω → ℝ} {C_pk D_pk : ℝ}
    (hu_meas : ∀ i, AEStronglyMeasurable (u i) P)
    (hv_meas : ∀ i, AEStronglyMeasurable (v i) P)
    (hu_int : ∀ i, Integrable (fun ω ↦ |u i ω| ^ (p * (k : ℝ))) P)
    (hv_int : ∀ i, Integrable (fun ω ↦ |v i ω| ^ (p * (k : ℝ))) P)
    (huv_int : ∀ i, Integrable (fun ω ↦ |u i ω - v i ω| ^ (p * (k : ℝ))) P)
    (hu_le : ∀ i, ∫ ω, |u i ω| ^ (p * (k : ℝ)) ∂P ≤ C_pk)
    (hv_le : ∀ i, ∫ ω, |v i ω| ^ (p * (k : ℝ)) ∂P ≤ C_pk)
    (huv_le : ∀ i, ∫ ω, |u i ω - v i ω| ^ (p * (k : ℝ)) ∂P ≤ D_pk) :
    ∫ ω, |(∏ i : Fin k, u i ω) - (∏ i : Fin k, v i ω)| ^ p ∂P ≤
      (k : ℝ) ^ p * C_pk ^ (1 - (1 : ℝ) / (k : ℝ)) * D_pk ^ ((1 : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hC_nn : 0 ≤ C_pk :=
    (integral_nonneg fun ω ↦ rpow_nonneg (abs_nonneg _) _).trans (hu_le ⟨0, hk⟩)
  have hD_nn : 0 ≤ D_pk :=
    (integral_nonneg fun ω ↦ rpow_nonneg (abs_nonneg _) _).trans (huv_le ⟨0, hk⟩)
  let term (j : Fin k) (ω : Ω) : ℝ :=
    (∏ i ∈ univ.filter (· < j), v i ω) * (u j ω - v j ω) *
      (∏ i ∈ univ.filter (j < ·), u i ω)
  let factor (j i : Fin k) (ω : Ω) : ℝ :=
    if i < j then |v i ω| ^ p else if i = j then |u j ω - v j ω| ^ p else |u i ω| ^ p
  have hfactor_meas (j i : Fin k) : AEStronglyMeasurable (factor j i) P := by
    dsimp [factor]
    split_ifs
    · exact (Real.continuous_rpow_const (q := p)).comp_aestronglyMeasurable (hv_meas i).norm
    · exact (Real.continuous_rpow_const (q := p)).comp_aestronglyMeasurable
        ((hu_meas j).sub (hv_meas j)).norm
    · exact (Real.continuous_rpow_const (q := p)).comp_aestronglyMeasurable (hu_meas i).norm
  have hfactor_nn (j i : Fin k) (ω : Ω) : 0 ≤ factor j i ω := by
    dsimp [factor]; split_ifs <;> exact rpow_nonneg (abs_nonneg _) p
  have hfactor_pow (j i : Fin k) (ω : Ω) :
      factor j i ω ^ k =
        if i < j then |v i ω| ^ (p * (k : ℝ))
        else if i = j then |u j ω - v j ω| ^ (p * (k : ℝ))
        else |u i ω| ^ (p * (k : ℝ)) := by
    dsimp [factor]
    split_ifs <;> rw [← rpow_natCast, ← rpow_mul (abs_nonneg _)]
  have hfactor_int (j i : Fin k) : Integrable (fun ω ↦ factor j i ω ^ k) P := by
    simp_rw [hfactor_pow]
    split_ifs
    · exact hv_int i
    · exact huv_int j
    · exact hu_int i
  have hterm_rpow_eq (j : Fin k) (ω : Ω) :
      |term j ω| ^ p = ∏ i : Fin k, factor j i ω := by
    have hprod_split : (∏ i : Fin k, factor j i ω) =
        (∏ i ∈ univ.filter (· < j), factor j i ω) * factor j j ω *
          (∏ i ∈ univ.filter (j < ·), factor j i ω) := by
      have huniv_eq : (univ : Finset (Fin k)) =
          insert j (univ.filter (· < j) ∪ univ.filter (j < ·)) := by
        ext i; simp only [mem_univ, mem_insert, mem_union, mem_filter, true_and]
        constructor
        · intro _
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · exact Or.inr (Or.inl hlt)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hgt)
        · intro _; trivial
      have hj_notMem : j ∉ univ.filter (· < j) ∪ univ.filter (j < ·) := by simp
      have hdisj : Disjoint (univ.filter (· < j)) (univ.filter (j < ·)) :=
        disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
      conv_lhs => rw [huniv_eq, prod_insert hj_notMem, prod_union hdisj]
      ring
    have hlt_prod : (∏ i ∈ univ.filter (· < j), factor j i ω) =
        |∏ i ∈ univ.filter (· < j), v i ω| ^ p := by
      rw [Finset.abs_prod, finset_prod_rpow_eq _ _ (fun _ _ ↦ abs_nonneg _) _]
      refine prod_congr rfl fun i hi ↦ ?_
      have hij : i < j := (mem_filter.mp hi).2
      simp [factor, hij]
    have hgt_prod : (∏ i ∈ univ.filter (j < ·), factor j i ω) =
        |∏ i ∈ univ.filter (j < ·), u i ω| ^ p := by
      rw [Finset.abs_prod, finset_prod_rpow_eq _ _ (fun _ _ ↦ abs_nonneg _) _]
      refine prod_congr rfl fun i hi ↦ ?_
      have hji : j < i := (mem_filter.mp hi).2
      simp [factor, not_lt_of_gt hji, hji.ne']
    have heq_j : factor j j ω = |u j ω - v j ω| ^ p := by simp [factor]
    rw [hprod_split, hlt_prod, heq_j, hgt_prod]
    dsimp [term]
    rw [abs_mul, abs_mul, mul_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _),
      mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hholder_j (j : Fin k) :
      Integrable (fun ω ↦ |term j ω| ^ p) P ∧
        ∫ ω, |term j ω| ^ p ∂P ≤ C_pk ^ (1 - (1 : ℝ) / (k : ℝ)) * D_pk ^ ((1 : ℝ) / (k : ℝ)) := by
    simp_rw [hterm_rpow_eq j]
    obtain ⟨hint_j, hle_j⟩ :=
      integral_prod_le_prod_integral_rpow hk (hfactor_meas j) (hfactor_nn j) (hfactor_int j)
    refine ⟨hint_j, hle_j.trans ?_⟩
    have hprod_factors :
        (∏ i : Fin k, (∫ ω, factor j i ω ^ k ∂P) ^ ((1 : ℝ) / (k : ℝ))) ≤
          ∏ i : Fin k, (if i = j then D_pk else C_pk) ^ ((1 : ℝ) / (k : ℝ)) := by
      gcongr with i _
      simp_rw [hfactor_pow]
      by_cases hlt : i < j
      · have hne : i ≠ j := ne_of_lt hlt
        simp [hlt, hne, hv_le i]
      · by_cases heq : i = j
        · subst heq
          simp [huv_le i]
        · simp [hlt, heq, hu_le i]
    refine hprod_factors.trans_eq ?_
    have herase : (∏ i ∈ univ.erase j,
        (if i = j then D_pk else C_pk) ^ ((1 : ℝ) / (k : ℝ))) =
        C_pk ^ (1 - (1 : ℝ) / (k : ℝ)) := by
      have hconst : (∏ i ∈ univ.erase j,
          (if i = j then D_pk else C_pk) ^ ((1 : ℝ) / (k : ℝ))) =
          ∏ _ ∈ univ.erase j, C_pk ^ ((1 : ℝ) / (k : ℝ)) :=
        prod_congr rfl fun i hi ↦ by simp [(mem_erase.mp hi).1]
      rw [hconst, prod_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin,
        ← rpow_natCast, ← rpow_mul hC_nn, Nat.cast_sub hk, Nat.cast_one]
      congr 1
      field_simp [hk_pos.ne']
    have hsplit_j : (∏ i : Fin k, (if i = j then D_pk else C_pk) ^ ((1 : ℝ) / (k : ℝ))) =
        D_pk ^ ((1 : ℝ) / (k : ℝ)) *
          ∏ i ∈ univ.erase j, (if i = j then D_pk else C_pk) ^ ((1 : ℝ) / (k : ℝ)) := by
      rw [← mul_prod_erase univ _ (mem_univ j)]
      simp
    rw [hsplit_j, herase, mul_comm]
  have hpoint (ω : Ω) :
      |(∏ i : Fin k, u i ω) - (∏ i : Fin k, v i ω)| ^ p ≤
        (k : ℝ) ^ (p - 1) * ∑ j : Fin k, |term j ω| ^ p := by
    rw [finset_prod_sub_prod_eq_sum]
    have habs_sum : |∑ j : Fin k, term j ω| ≤ ∑ j : Fin k, |term j ω| := abs_sum_le_sum_abs _ _
    refine (rpow_le_rpow (abs_nonneg _) habs_sum hp_pos.le).trans ?_
    simpa [card_univ, Fintype.card_fin] using
      Real.rpow_sum_le_const_mul_sum_rpow (univ : Finset (Fin k))
        (fun j ↦ |term j ω|) hp
  have hrhs_int : Integrable (fun ω ↦ (k : ℝ) ^ (p - 1) * ∑ j : Fin k, |term j ω| ^ p) P :=
    (integrable_sum_of_mem univ fun j _ ↦ (hholder_j j).1).const_mul _
  have hlhs_meas : AEStronglyMeasurable
      (fun ω ↦ |(∏ i : Fin k, u i ω) - (∏ i : Fin k, v i ω)| ^ p) P :=
    (Real.continuous_rpow_const (q := p)).comp_aestronglyMeasurable
      (((aestronglyMeasurable_finset_prod univ fun i _ ↦ hu_meas i).sub
        (aestronglyMeasurable_finset_prod univ fun i _ ↦ hv_meas i)).norm)
  have hmono := integral_mono_ae
    (hrhs_int.mono' hlhs_meas (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) _)]; exact hpoint ω))
    hrhs_int (.of_forall hpoint)
  refine hmono.trans ?_
  rw [integral_const_mul, integral_sum_of_mem univ fun j _ ↦ (hholder_j j).1]
  have hsum_le : ∑ j : Fin k, ∫ ω, |term j ω| ^ p ∂P ≤
      (k : ℝ) * (C_pk ^ (1 - (1 : ℝ) / (k : ℝ)) * D_pk ^ ((1 : ℝ) / (k : ℝ))) := by
    refine (sum_le_sum fun j _ ↦ (hholder_j j).2).trans_eq ?_
    simp [card_univ, Fintype.card_fin]
  calc (k : ℝ) ^ (p - 1) * ∑ j : Fin k, ∫ ω, |term j ω| ^ p ∂P
      ≤ (k : ℝ) ^ (p - 1) *
          ((k : ℝ) * (C_pk ^ (1 - (1 : ℝ) / (k : ℝ)) * D_pk ^ ((1 : ℝ) / (k : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum_le (rpow_nonneg hk_pos.le _)
    _ = ((k : ℝ) ^ (p - 1) * (k : ℝ)) *
          C_pk ^ (1 - (1 : ℝ) / (k : ℝ)) * D_pk ^ ((1 : ℝ) / (k : ℝ)) := by ring
    _ = (k : ℝ) ^ p * C_pk ^ (1 - (1 : ℝ) / (k : ℝ)) * D_pk ^ ((1 : ℝ) / (k : ℝ)) := by
        rw [← rpow_add_one hk_pos.ne', sub_add_cancel]

end HolderAndProductBound

/-! ### Higher-order sensitivity SDE forcing structures (`SDE_analysis.tex:504-521`) -/

section HigherOrderStructure

/-- Second-order pathwise sensitivity SDE drift coefficient
$\ddot{a}(\theta, S) + 2 \dot{a}'(\theta, S) \dot{S} + a''(\theta, S) \dot{S}^2
  + a'(\theta, S) \ddot{S}$ (`SDE_analysis.tex:504`). -/
def secondOrderSensitivityDrift (a' a'' da' dda : ℝ → ℝ → ℝ) (θ S dS ddS : ℝ) : ℝ :=
  dda θ S + 2 * da' θ S * dS + a'' θ S * dS ^ 2 + a' θ S * ddS

/-- Unapplied definition of `secondOrderSensitivityDrift`. -/
lemma secondOrderSensitivityDrift_def (a' a'' da' dda : ℝ → ℝ → ℝ) :
    secondOrderSensitivityDrift a' a'' da' dda =
      fun θ S dS ddS ↦
        dda θ S + 2 * da' θ S * dS + a'' θ S * dS ^ 2 + a' θ S * ddS := rfl

/-- Pointwise evaluation of `secondOrderSensitivityDrift`. -/
@[simp] theorem secondOrderSensitivityDrift_apply (a' a'' da' dda : ℝ → ℝ → ℝ)
    (θ S dS ddS : ℝ) :
    secondOrderSensitivityDrift a' a'' da' dda θ S dS ddS =
      dda θ S + 2 * da' θ S * dS + a'' θ S * dS ^ 2 + a' θ S * ddS := rfl

/-- Second-order pathwise sensitivity SDE diffusion coefficient
$\ddot{b}(\theta, S) + 2 \dot{b}'(\theta, S) \dot{S} + b''(\theta, S) \dot{S}^2
  + b'(\theta, S) \ddot{S}$ (`SDE_analysis.tex:505`). -/
def secondOrderSensitivityDiff (b' b'' db' ddb : ℝ → ℝ → ℝ) (θ S dS ddS : ℝ) : ℝ :=
  ddb θ S + 2 * db' θ S * dS + b'' θ S * dS ^ 2 + b' θ S * ddS

/-- Unapplied definition of `secondOrderSensitivityDiff`. -/
lemma secondOrderSensitivityDiff_def (b' b'' db' ddb : ℝ → ℝ → ℝ) :
    secondOrderSensitivityDiff b' b'' db' ddb =
      fun θ S dS ddS ↦
        ddb θ S + 2 * db' θ S * dS + b'' θ S * dS ^ 2 + b' θ S * ddS := rfl

/-- Pointwise evaluation of `secondOrderSensitivityDiff`. -/
@[simp] theorem secondOrderSensitivityDiff_apply (b' b'' db' ddb : ℝ → ℝ → ℝ)
    (θ S dS ddS : ℝ) :
    secondOrderSensitivityDiff b' b'' db' ddb θ S dS ddS =
      ddb θ S + 2 * db' θ S * dS + b'' θ S * dS ^ 2 + b' θ S * ddS := rfl

/-- Generic monomial forcing term
$\frac{\partial^{i+j} f}{\partial \theta^i \partial S^j}(\theta, S)
  \prod_{l=1}^{k-1} (S^{(l)})^{q_l}$
appearing in the $k$-th order sensitivity SDE (`SDE_analysis.tex:517-518`). -/
def higherOrderSensitivityMonomial {k : ℕ} (delf : ℝ → ℝ → ℝ)
    (q : Fin (k - 1) → ℕ) (θ S : ℝ) (Sderiv : Fin (k - 1) → ℝ) : ℝ :=
  delf θ S * ∏ l : Fin (k - 1), Sderiv l ^ q l

/-- Unapplied definition of `higherOrderSensitivityMonomial`. -/
lemma higherOrderSensitivityMonomial_def {k : ℕ} (delf : ℝ → ℝ → ℝ)
    (q : Fin (k - 1) → ℕ) :
    higherOrderSensitivityMonomial delf q =
      fun θ S Sderiv ↦ delf θ S * ∏ l : Fin (k - 1), Sderiv l ^ q l := rfl

/-- Pointwise evaluation of `higherOrderSensitivityMonomial`. -/
@[simp] theorem higherOrderSensitivityMonomial_apply {k : ℕ} (delf : ℝ → ℝ → ℝ)
    (q : Fin (k - 1) → ℕ) (θ S : ℝ) (Sderiv : Fin (k - 1) → ℝ) :
    higherOrderSensitivityMonomial delf q θ S Sderiv =
      delf θ S * ∏ l : Fin (k - 1), Sderiv l ^ q l := rfl

end HigherOrderStructure

end Papers.arxiv_2411_15930
