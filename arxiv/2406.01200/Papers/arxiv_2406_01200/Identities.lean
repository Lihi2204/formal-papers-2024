module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuankui Ma, Taekyun Kim, and Dae San Kim,
   "Probabilistic Lah numbers and Lah-Bell polynomials", arXiv:2406.01200 (v1),
   https://arxiv.org/abs/2406.01200v1. Copyright (c) 2024 Yuankui Ma, Taekyun Kim, and Dae San Kim,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_01200/README.md.
-/

public import PaperLib.Combinatorics.Enumerative.LahBell
public import Papers.arxiv_2406_01200.Basic

import TauCeti.Probability.Moments.Basic
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Combinatorial and Forward-Difference Identities for Probabilistic Lah–Bell Objects

Classical `Y = 1` specializations, multi-step forward-difference expectation formulas, and
exponential partial/complete Bell polynomial identities for the probabilistic Lah numbers
`Papers.arxiv_2406_01200.probLahNumber` and probabilistic Lah–Bell polynomials
`Papers.arxiv_2406_01200.probLahBellPoly`.

## Main declarations

- `Papers.arxiv_2406_01200.probLahNumber_const_one`,
  `Papers.arxiv_2406_01200.probLahBellPoly_const_one`,
  `Papers.arxiv_2406_01200.eval_probLahBellPoly_const_one`: classical `Y = 1` specializations to
  `Nat.lahNumber` and `Polynomial.lahBellPoly`.
- `Papers.arxiv_2406_01200.integrable_multiFwdDiff_ascPochhammer_eval`,
  `Papers.arxiv_2406_01200.probLahNumber_eq_integral_multiFwdDiff`,
  `Papers.arxiv_2406_01200.probLahNumber_eq_integral_multiFwdDiff_all`: expectation representation
  of `probLahNumber` via the multi-step forward difference `Combinatorics.multiFwdDiff` along
  independent copies of `Y`.
- `Papers.arxiv_2406_01200.probLahNumber_eq_expPartialBellPoly`,
  `Papers.arxiv_2406_01200.eval_probLahBellPoly_eq_sum_expPartialBellPoly`,
  `Papers.arxiv_2406_01200.eval_probLahBellPoly_eq_expCompleteBellPoly`: representations of
  `probLahNumber` and `probLahBellPoly` in terms of `Combinatorics.expPartialBellPoly` and
  `Combinatorics.expCompleteBellPoly` evaluated at rising-factorial moments.
- `Papers.arxiv_2406_01200.expPartialBellPoly_probLahBellPoly_eq_sum_stirlingSecond`,
  `Papers.arxiv_2406_01200.eval_probLahBellPoly_eq_sum_choose_mul_expPartialBellPoly`,
  `Papers.arxiv_2406_01200.eval_probLahBellPoly_eq_sum_descPochhammer_mul_expPartialBellPoly`,
  `Papers.arxiv_2406_01200.sum_choose_mul_pow_probLahNumber_eq_expPartialBellPoly`: Stirling,
  binomial, and weighted partial Bell polynomial identities connecting `probLahNumber` and
  `probLahBellPoly`.

## Source correspondence

Source file: `main.tex` (`arXiv:2406.01200v1`, Section 2):
- `\label{16}`, `\label{21}`: `probLahNumber_const_one`, `probLahBellPoly_const_one`,
  `eval_probLahBellPoly_const_one`.
- `\label{20}`: `integrable_multiFwdDiff_ascPochhammer_eval`,
  `probLahNumber_eq_integral_multiFwdDiff`, `probLahNumber_eq_integral_multiFwdDiff_all`.
- `\label{25}`: `eval_probLahBellPoly_eq_sum_expPartialBellPoly`,
  `eval_probLahBellPoly_eq_expCompleteBellPoly`.
- `\label{28}`: `eval_probLahBellPoly_eq_sum_choose_mul_expPartialBellPoly`,
  `eval_probLahBellPoly_eq_sum_descPochhammer_mul_expPartialBellPoly`.
- `\label{31}`: `sum_choose_mul_pow_probLahNumber_eq_expPartialBellPoly`.
- `\label{32}`: `expPartialBellPoly_probLahBellPoly_eq_sum_stirlingSecond`.
- `\label{35}`: `probLahNumber_eq_expPartialBellPoly`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2406_01200

open Combinatorics Filter Finset MeasureTheory Polynomial ProbabilityTheory
open scoped PowerSeries Topology

/-! ### Classical `Y = 1` specializations -/

private lemma mem_interior_integrableExpSet_const_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ∈ interior (integrableExpSet (fun _ : Ω ↦ (1 : ℝ)) P) :=
  mem_interior.mpr ⟨Set.univ, fun _ _ ↦ integrable_const _, isOpen_univ, trivial⟩

private lemma taylorSeries_const_one_eq_invOneSubPow_sub_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    TauCeti.taylorSeries (fun t : ℝ ↦ (∫ _, ((1 - t)⁻¹ : ℝ) ^ (1 : ℝ) ∂P) - 1) 0 =
      (PowerSeries.invOneSubPow ℝ 1 : ℝ⟦X⟧) - 1 := by
  ext n
  rw [taylorSeries_integral_inv_one_sub_rpow_sub_one (mem_interior_integrableExpSet_const_one P),
    PowerSeries.coeff_mk]
  cases n with
  | zero => simp [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  | succ m =>
    have hmf : ((m + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    simp [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, inv_mul_cancel₀ hmf]

/-- When $Y = 1$ identically on a probability space, the probabilistic Lah number $L_Y(n, k)$
reduces to the unsigned Lah number $L(n, k)$. -/
@[simp]
theorem probLahNumber_const_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n k : ℕ) :
    probLahNumber (fun _ : Ω ↦ (1 : ℝ)) P n k = (Nat.lahNumber n k : ℝ) := by
  have h := congrArg (PowerSeries.coeff n) (PowerSeries.lahPow_eq_inv_factorial_smul_pow (R := ℝ) k)
  rw [PowerSeries.coeff_lahPow, PowerSeries.coeff_smul, smul_eq_mul, eq_ratCast, eq_ratCast] at h
  push_cast at h
  rw [probLahNumber_eq_coeff_taylorSeries (mem_interior_integrableExpSet_const_one P) n k,
    taylorSeries_const_one_eq_invOneSubPow_sub_one P, mul_assoc, ← one_div, ← h]
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hnf]

/-- When $Y = 1$ identically on a probability space, the probabilistic Lah–Bell polynomial
$B_n^{(L, Y)}(X)$ reduces to the classical Lah–Bell polynomial $B_n^L(X)$. -/
@[simp]
theorem probLahBellPoly_const_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) :
    probLahBellPoly (fun _ : Ω ↦ (1 : ℝ)) P n = Polynomial.lahBellPoly ℝ n := by
  rw [probLahBellPoly_def, Polynomial.lahBellPoly_def]
  simp only [probLahNumber_const_one]

/-- Pointwise evaluation at $x \in \mathbb{R}$ of the $Y = 1$ specialization
$B_n^{(L, 1)}(x) = B_n^L(x)$ on a probability space. -/
theorem eval_probLahBellPoly_const_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (x : ℝ) :
    (probLahBellPoly (fun _ : Ω ↦ (1 : ℝ)) P n).eval x = (Polynomial.lahBellPoly ℝ n).eval x := by
  rw [probLahBellPoly_const_one]

/-! ### Forward-difference expectation representation and Bell polynomial identities -/

private lemma exists_pos_integrable_exp_of_mem_interior' {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hY : 0 ∈ interior (integrableExpSet Y P)) :
    ∃ r > 0, ∀ u, |u| < r → Integrable (fun ω ↦ Real.exp (u * Y ω)) P := by
  obtain ⟨r, hr0, hrball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hY
  exact ⟨r, hr0, fun u hu ↦
    interior_subset (hrball (by simpa [Metric.mem_ball, dist_zero_right] using hu))⟩

private lemma factorial_mul_choose_eq_descPochhammer_eval (x : ℝ) (k : ℕ) :
    (k.factorial : ℝ) * Ring.choose x k = (descPochhammer ℝ k).eval x := by
  have h := PowerSeries.factorial_mul_coeff_binomialSeries x k
  rwa [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one] at h

private lemma subst_rescale_exp_eq_subst_C_mul' {G : ℝ⟦X⟧} (hG0 : PowerSeries.constantCoeff G = 0)
    (a : ℝ) :
    (PowerSeries.rescale a (PowerSeries.exp ℝ)).subst G =
      (PowerSeries.exp ℝ).subst (PowerSeries.C a * G) := by
  have haG0 : PowerSeries.constantCoeff (PowerSeries.C a * G) = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_C, hG0, mul_zero]
  ext m
  rw [PowerSeries.coeff_subst_eq_sum_range _ hG0 m, PowerSeries.coeff_subst_eq_sum_range _ haG0 m]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_rescale, mul_pow, ← map_pow, PowerSeries.coeff_C_mul]
  simp only [smul_eq_mul]
  ring

private lemma subst_exp_C_mul_pow {G : ℝ⟦X⟧} (hG0 : PowerSeries.constantCoeff G = 0) (x : ℝ)
    (k : ℕ) :
    ((PowerSeries.exp ℝ).subst (PowerSeries.C x * G)) ^ k =
      (PowerSeries.exp ℝ).subst (PowerSeries.C ((k : ℝ) * x) * G) := by
  have hsub : PowerSeries.HasSubst G := .of_constantCoeff_zero' hG0
  induction k with
  | zero =>
    ext m
    rw [pow_zero, Nat.cast_zero, zero_mul, map_zero, zero_mul,
      PowerSeries.coeff_subst_eq_sum_range _ (by simp) m]
    cases m with
    | zero => simp [PowerSeries.coeff_exp]
    | succ m =>
      rw [Finset.sum_range_succ' _ (m + 1)]
      simp [PowerSeries.coeff_exp]
  | succ k ih =>
    have harg : (k : ℝ) * x + x = ((k + 1 : ℕ) : ℝ) * x := by push_cast; ring
    rw [pow_succ, ih, ← subst_rescale_exp_eq_subst_C_mul' hG0,
      ← subst_rescale_exp_eq_subst_C_mul' hG0, ← PowerSeries.coe_substAlgHom hsub,
      ← map_mul, PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.coe_substAlgHom,
      subst_rescale_exp_eq_subst_C_mul' hG0, harg]

section ProbabilityMeasure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
variable (hY : 0 ∈ interior (integrableExpSet Y P))
include hY

section ForwardDifference

variable {Y_seq : ℕ → Ω → ℝ} (h_indep : iIndepFun Y_seq P)
  (h_ident : ∀ j, IdentDistrib (Y_seq j) Y P P)
include h_indep h_ident

private lemma mem_interior_integrableExpSet_add_finsetSum (x : ℝ) (I : Finset ℕ) :
    0 ∈ interior (integrableExpSet (fun ω ↦ x + ∑ j ∈ I, Y_seq j ω) P) := by
  obtain ⟨r, hr0, hr⟩ := exists_pos_integrable_exp_of_mem_interior' hY
  have hmeas : ∀ j ∈ I, AEMeasurable (Y_seq j) P := fun j _ ↦ (h_ident j).aemeasurable_fst
  refine mem_interior.mpr ⟨Metric.ball 0 r, fun u hu ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hr0⟩
  have hu' : |u| < r := by simpa [Metric.mem_ball, dist_zero_right] using hu
  have hsum : Integrable (fun ω ↦ Real.exp (u * ∑ j ∈ I, Y_seq j ω)) P :=
    h_indep.integrable_exp_mul_sum_of_aemeasurable hmeas fun j _ ↦ by
      rw [← mgf_pos_iff, mgf_congr_identDistrib (h_ident j)]
      exact mgf_pos (hr u hu')
  exact (hsum.const_mul (Real.exp (u * x))).congr (ae_of_all _ fun ω ↦ by
    dsimp only; rw [← Real.exp_add, mul_add])

private lemma integral_ascPochhammer_finsetSum_eq_of_card_eq {I J : Finset ℕ} (hcard : #I = #J)
    (n : ℕ) :
    (∫ ω, (ascPochhammer ℝ n).eval (∑ j ∈ I, Y_seq j ω) ∂P) =
      ∫ ω, (ascPochhammer ℝ n).eval (∑ j ∈ J, Y_seq j ω) ∂P := by
  obtain ⟨r, hr0, _⟩ := exists_pos_integrable_exp_of_mem_interior' hY
  have hR : 0 < 1 - Real.exp (-r) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr0))
  have hSI : 0 ∈ interior (integrableExpSet (fun ω ↦ ∑ j ∈ I, Y_seq j ω) P) := by
    simpa using mem_interior_integrableExpSet_add_finsetSum hY h_indep h_ident 0 I
  have hSJ : 0 ∈ interior (integrableExpSet (fun ω ↦ ∑ j ∈ J, Y_seq j ω) P) := by
    simpa using mem_interior_integrableExpSet_add_finsetSum hY h_indep h_ident 0 J
  have hmeasI : ∀ j ∈ I, AEMeasurable (Y_seq j) P := fun j _ ↦ (h_ident j).aemeasurable_fst
  have hmeasJ : ∀ j ∈ J, AEMeasurable (Y_seq j) P := fun j _ ↦ (h_ident j).aemeasurable_fst
  have hmgf : ∀ j, mgf (Y_seq j) P = mgf Y P := fun j ↦ mgf_congr_identDistrib (h_ident j)
  let gI : ℝ → ℝ := fun t ↦ (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (∑ j ∈ I, Y_seq j ω) ∂P) - 1
  let gJ : ℝ → ℝ := fun t ↦ (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (∑ j ∈ J, Y_seq j ω) ∂P) - 1
  have hev : gI =ᶠ[𝓝 0] gJ := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const :
      IsOpen {t : ℝ | |t| < 1 - Real.exp (-r)}).mem_nhds (by simpa using hR)] with t ht
    simp only [gI, gJ]
    rw [integral_inv_one_sub_rpow_eq_mgf ht, integral_inv_one_sub_rpow_eq_mgf ht,
      h_indep.mgf_sum_of_aemeasurable hmeasI, h_indep.mgf_sum_of_aemeasurable hmeasJ]
    simp [hmgf, hcard]
  have hc := congrArg (PowerSeries.coeff n) (TauCeti.taylorSeries_congr hev)
  rw [taylorSeries_integral_inv_one_sub_rpow_sub_one hSI,
    taylorSeries_integral_inv_one_sub_rpow_sub_one hSJ, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk] at hc
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte] at hc
    exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hc

/-- Integrability of the $m$-step forward difference $\Delta_{Y_0, \dots, Y_{m-1}} \langle x
\rangle_n$ along a sequence of mutually independent copies of $Y$ when
`0 ∈ interior (integrableExpSet Y P)`. -/
theorem integrable_multiFwdDiff_ascPochhammer_eval (n m : ℕ) (x : ℝ) :
    Integrable
      (fun ω ↦ multiFwdDiff (fun i : Fin m ↦ Y_seq i ω) (fun z : ℝ ↦ (ascPochhammer ℝ n).eval z) x)
      P := by
  have hexp :
      (fun ω ↦ multiFwdDiff (fun i : Fin m ↦ Y_seq i ω)
        (fun z : ℝ ↦ (ascPochhammer ℝ n).eval z) x) =
        fun ω ↦ ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
          (-1 : ℝ) ^ (m - #s) *
            (ascPochhammer ℝ n).eval (x + ∑ j ∈ s.map ⟨Fin.val, Fin.val_injective⟩, Y_seq j ω) := by
    ext ω
    rw [multiFwdDiff_apply_eq_sum_powerset]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [zsmul_eq_mul, Finset.sum_map]
    push_cast; rfl
  rw [hexp]
  exact integrable_finsetSum _ fun s _ ↦
    (integrable_ascPochhammer_eval
      (mem_interior_integrableExpSet_add_finsetSum hY h_indep h_ident x
        (s.map ⟨Fin.val, Fin.val_injective⟩)) n).const_mul _

/-- Forward-difference expectation formula $L_Y(n, m) = \frac{1}{m!}
\mathbb{E}[\Delta_{Y_0, \dots, Y_{m-1}} \langle 0 \rangle_n]$ for $m \le n$ along mutually
independent copies of $Y$. -/
theorem probLahNumber_eq_integral_multiFwdDiff {n m : ℕ} (hmn : m ≤ n) :
    probLahNumber Y P n m = ((m.factorial : ℝ)⁻¹) *
      ∫ ω, multiFwdDiff (fun i : Fin m ↦ Y_seq i ω)
        (fun z : ℝ ↦ (ascPochhammer ℝ n).eval z) 0 ∂P := by
  rw [probLahNumber_eq_sum_ascPochhammer_partialSum hY h_indep h_ident hmn]
  congr 1
  have hterm_int : ∀ s : Finset (Fin m),
      Integrable (fun ω ↦ (-1 : ℝ) ^ (m - #s) *
        (ascPochhammer ℝ n).eval (∑ i ∈ s, Y_seq i ω)) P := fun s ↦ by
    have h0 := mem_interior_integrableExpSet_add_finsetSum hY h_indep h_ident 0
      (s.map ⟨Fin.val, Fin.val_injective⟩)
    simpa [Finset.sum_map] using
      (integrable_ascPochhammer_eval h0 n).const_mul ((-1 : ℝ) ^ (m - #s))
  have hint :
      (∫ ω, multiFwdDiff (fun i : Fin m ↦ Y_seq i ω)
        (fun z : ℝ ↦ (ascPochhammer ℝ n).eval z) 0 ∂P) =
        ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
          (-1 : ℝ) ^ (m - #s) *
            ∫ ω, (ascPochhammer ℝ n).eval (∑ j ∈ Finset.range #s, Y_seq j ω) ∂P := by
    have hcongr :
        (fun ω ↦ multiFwdDiff (fun i : Fin m ↦ Y_seq i ω)
          (fun z : ℝ ↦ (ascPochhammer ℝ n).eval z) 0) =
          fun ω ↦ ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
            (-1 : ℝ) ^ (m - #s) * (ascPochhammer ℝ n).eval (∑ i ∈ s, Y_seq i ω) := by
      ext ω
      rw [multiFwdDiff_apply_eq_sum_powerset]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [zero_add, zsmul_eq_mul]; push_cast; rfl
    rw [hcongr, integral_finsetSum _ fun s _ ↦ hterm_int s]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    have hmap :
        (∫ ω, (ascPochhammer ℝ n).eval (∑ i ∈ s, Y_seq i ω) ∂P) =
          ∫ ω, (ascPochhammer ℝ n).eval
            (∑ j ∈ s.map ⟨Fin.val, Fin.val_injective⟩, Y_seq j ω) ∂P := by
      simp only [Finset.sum_map]; rfl
    rw [hmap]
    exact integral_ascPochhammer_finsetSum_eq_of_card_eq hY h_indep h_ident (by simp) n
  have hmaps : ∀ s ∈ (Finset.univ : Finset (Fin m)).powerset, #s ∈ Finset.range (m + 1) :=
    fun s _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s))
  rw [hint, ← Finset.sum_fiberwise_of_maps_to' hmaps
    (fun l ↦ (-1 : ℝ) ^ (m - l) *
      ∫ ω, (ascPochhammer ℝ n).eval (∑ j ∈ Finset.range l, Y_seq j ω) ∂P)]
  simp_rw [← Finset.powersetCard_eq_filter, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]

/-- Unconditional forward-difference expectation formula $L_Y(n, m) = \frac{1}{m!}
\mathbb{E}[\Delta_{Y_0, \dots, Y_{m-1}} \langle 0 \rangle_n]$ for all $n, m \in \mathbb{N}$ along
mutually independent copies of $Y$. -/
theorem probLahNumber_eq_integral_multiFwdDiff_all (n m : ℕ) :
    probLahNumber Y P n m = ((m.factorial : ℝ)⁻¹) *
      ∫ ω, multiFwdDiff (fun i : Fin m ↦ Y_seq i ω)
        (fun z : ℝ ↦ (ascPochhammer ℝ n).eval z) 0 ∂P := by
  rcases le_or_gt m n with hmn | hnm
  · exact probLahNumber_eq_integral_multiFwdDiff hY h_indep h_ident hmn
  · rw [probLahNumber_eq_zero_of_lt hY hnm]
    have hzero : ∀ ω,
        multiFwdDiff (fun i : Fin m ↦ Y_seq i ω) (fun z : ℝ ↦ (ascPochhammer ℝ n).eval z) 0 = 0 :=
      fun ω ↦ congrFun (multiFwdDiff_ascPochhammer_eq_zero_of_lt hnm (fun i : Fin m ↦ Y_seq i ω)) 0
    simp [hzero]

end ForwardDifference

/-! ### Exponential partial and complete Bell polynomial identities -/

private lemma constantCoeff_taylorSeries_rpow_sub_one :
    PowerSeries.constantCoeff
      (TauCeti.taylorSeries (fun t : ℝ ↦ (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1) 0) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    taylorSeries_integral_inv_one_sub_rpow_sub_one hY, PowerSeries.coeff_mk]
  simp

/-- Representation of `probLahNumber Y P n k` via the exponential partial Bell polynomial
$L_Y(n, k) = B_{n, k}(\mathbb{E}[\langle Y \rangle_1], \mathbb{E}[\langle Y \rangle_2], \dots)$
under `0 ∈ interior (integrableExpSet Y P)`. -/
theorem probLahNumber_eq_expPartialBellPoly (n k : ℕ) :
    probLahNumber Y P n k =
      expPartialBellPoly n k (fun j ↦ ∫ ω, (ascPochhammer ℝ j).eval (Y ω) ∂P) := by
  let G : ℝ⟦X⟧ := TauCeti.taylorSeries (fun t : ℝ ↦ (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1) 0
  have hbell := PowerSeries.coeff_pow_eq_expPartialBellPoly
    (constantCoeff_taylorSeries_rpow_sub_one hY) n k
  have hlhs : PowerSeries.coeff n (algebraMap ℚ ℝ (1 / (k.factorial : ℚ)) • G ^ k) =
      probLahNumber Y P n k / (n.factorial : ℝ) := by
    have hegf := congrArg (PowerSeries.coeff n) (probLahNumber_egf_eq_taylorSeries hY k)
    rw [PowerSeries.coeff_mk] at hegf
    rw [hegf, PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul, eq_ratCast]
    push_cast; ring
  have hcongr : expPartialBellPoly n k (fun j ↦ (j.factorial : ℝ) * PowerSeries.coeff j G) =
      expPartialBellPoly n k (fun j ↦ ∫ ω, (ascPochhammer ℝ j).eval (Y ω) ∂P) :=
    expPartialBellPoly_congr fun j hj1 _ ↦ by
      have hj0 : j ≠ 0 := Nat.ne_of_gt hj1
      have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      rw [show G = TauCeti.taylorSeries (fun t : ℝ ↦ (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1) 0 from
        rfl, taylorSeries_integral_inv_one_sub_rpow_sub_one hY, PowerSeries.coeff_mk]
      simp [hj0, mul_inv_cancel_left₀ hjf]
  rw [hlhs, hcongr, eq_ratCast] at hbell
  push_cast at hbell
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hnf] at hbell
  exact hbell

/-- Expression of $B_n^{(L, Y)}(x)$ as a sum of exponential partial Bell polynomials
$\sum_{k=0}^{n} B_{n, k}(x \mathbb{E}[\langle Y \rangle_1], \dots,
x \mathbb{E}[\langle Y \rangle_{n - k + 1}])$. -/
theorem eval_probLahBellPoly_eq_sum_expPartialBellPoly (n : ℕ) (x : ℝ) :
    (probLahBellPoly Y P n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        expPartialBellPoly n k (fun j ↦ x * ∫ ω, (ascPochhammer ℝ j).eval (Y ω) ∂P) := by
  rw [eval_probLahBellPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [probLahNumber_eq_expPartialBellPoly hY n k, expPartialBellPoly_smul, mul_comm]

/-- Expression of $B_n^{(L, Y)}(x)$ via the complete exponential Bell polynomial
$B_n(x \mathbb{E}[\langle Y \rangle_1], \dots, x \mathbb{E}[\langle Y \rangle_n])$. -/
theorem eval_probLahBellPoly_eq_expCompleteBellPoly (n : ℕ) (x : ℝ) :
    (probLahBellPoly Y P n).eval x =
      expCompleteBellPoly n (fun j ↦ x * ∫ ω, (ascPochhammer ℝ j).eval (Y ω) ∂P) := by
  rw [expCompleteBellPoly_def, eval_probLahBellPoly_eq_sum_expPartialBellPoly hY n x]

/-- Partial Bell polynomial of `probLahBellPoly` values expressed via Stirling numbers of the second
kind and `probLahNumber`:
$B_{n, k}(B_1^{(L, Y)}(x), \dots, B_{n - k + 1}^{(L, Y)}(x)) =
\sum_{j=k}^{n} \genfrac{\{}{\}}{0pt}{}{j}{k} L_Y(n, j) x^j$. -/
theorem expPartialBellPoly_probLahBellPoly_eq_sum_stirlingSecond (n k : ℕ) (x : ℝ) :
    expPartialBellPoly n k (fun m ↦ (probLahBellPoly Y P m).eval x) =
      ∑ j ∈ Finset.Icc k n, (Nat.stirlingSecond j k : ℝ) * probLahNumber Y P n j * x ^ j := by
  let G : ℝ⟦X⟧ := TauCeti.taylorSeries (fun t : ℝ ↦ (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1) 0
  let u : ℝ⟦X⟧ := PowerSeries.C x * G
  have hu0 : PowerSeries.constantCoeff u = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_C, constantCoeff_taylorSeries_rpow_sub_one hY, mul_zero]
  have hu : PowerSeries.HasSubst u := .of_constantCoeff_zero' hu0
  let f : ℝ⟦X⟧ := (PowerSeries.exp ℝ).subst u - 1
  have hf_eq :
      f = PowerSeries.mk (fun m ↦ (probLahBellPoly Y P m).eval x / (m.factorial : ℝ)) - 1 := by
    dsimp only [f, u, G]
    rw [← probLahBellPoly_egf_eq_subst_exp hY x]
  have hf0 : PowerSeries.constantCoeff f = 0 := by
    rw [hf_eq, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, PowerSeries.coeff_mk,
      PowerSeries.coeff_one]
    simp
  have hbell := PowerSeries.coeff_pow_eq_expPartialBellPoly hf0 n k
  have hcongr : expPartialBellPoly n k (fun m ↦ (m.factorial : ℝ) * PowerSeries.coeff m f) =
      expPartialBellPoly n k (fun m ↦ (probLahBellPoly Y P m).eval x) :=
    expPartialBellPoly_congr fun m hm1 _ ↦ by
      have hm0 : m ≠ 0 := Nat.ne_of_gt hm1
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [hf_eq, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one, ite_eq_right hm0, sub_zero]
      field_simp [hmf]
  have hsubst : (PowerSeries.stirlingSecondPow ℝ k).subst u =
      algebraMap ℚ ℝ (1 / (k.factorial : ℚ)) • f ^ k := by
    rw [PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow,
      PowerSeries.subst_smul hu, PowerSeries.subst_pow hu, PowerSeries.subst_sub hu,
      PowerSeries.subst_one]
  have hcoeff := congrArg (PowerSeries.coeff n) hsubst
  rw [PowerSeries.coeff_subst_eq_sum_range _ hu0 n, hbell, hcongr, eq_ratCast] at hcoeff
  push_cast at hcoeff
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmul : expPartialBellPoly n k (fun m ↦ (probLahBellPoly Y P m).eval x) =
      ∑ j ∈ Finset.range (n + 1),
        (n.factorial : ℝ) *
          (PowerSeries.coeff j (PowerSeries.stirlingSecondPow ℝ k) *
            PowerSeries.coeff n (u ^ j)) := by
    have h1 :
        (n.factorial : ℝ) *
            (1 / (n.factorial : ℝ) *
              expPartialBellPoly n k fun m ↦ (probLahBellPoly Y P m).eval x) =
          (n.factorial : ℝ) *
            ∑ j ∈ Finset.range (n + 1),
              PowerSeries.coeff j (PowerSeries.stirlingSecondPow ℝ k) •
                PowerSeries.coeff n (u ^ j) :=
      congrArg ((n.factorial : ℝ) * ·) hcoeff.symm
    rw [← mul_assoc, mul_one_div_cancel hnf, one_mul, Finset.mul_sum] at h1
    exact h1.trans (Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul])
  rw [hmul]
  have hterm : ∀ j, (n.factorial : ℝ) *
      (PowerSeries.coeff j (PowerSeries.stirlingSecondPow ℝ k) * PowerSeries.coeff n (u ^ j)) =
        (Nat.stirlingSecond j k : ℝ) * probLahNumber Y P n j * x ^ j := fun j ↦ by
    rw [PowerSeries.coeff_stirlingSecondPow, eq_ratCast, show u ^ j = PowerSeries.C (x ^ j) * G ^ j
      by rw [mul_pow, map_pow], PowerSeries.coeff_C_mul, probLahNumber_eq_coeff_taylorSeries hY n j]
    change (n.factorial : ℝ) *
        ((((Nat.stirlingSecond j k : ℚ) / (j.factorial : ℚ) : ℚ) : ℝ) *
          (x ^ j * PowerSeries.coeff n (G ^ j))) =
      (Nat.stirlingSecond j k : ℝ) *
        ((n.factorial : ℝ) * (j.factorial : ℝ)⁻¹ * PowerSeries.coeff n (G ^ j)) * x ^ j
    push_cast
    rw [div_eq_mul_inv]
    ring
  simp_rw [hterm]
  refine (Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2))
    fun j hj hnot ↦ ?_).symm
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjk : j < k := by rw [Finset.mem_Icc, not_and_or] at hnot; omega
  rw [Nat.stirlingSecond_eq_zero_of_lt hjk, Nat.cast_zero, zero_mul, zero_mul]

/-- Falling-factorial partial Bell expansion
$B_n^{(L, Y)}(x) = \sum_{k=0}^{n} (x)_k\,
B_{n, k}(B_1^{(L, Y)}(1), \dots, B_{n - k + 1}^{(L, Y)}(1))$. -/
theorem eval_probLahBellPoly_eq_sum_descPochhammer_mul_expPartialBellPoly (n : ℕ) (x : ℝ) :
    (probLahBellPoly Y P n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (descPochhammer ℝ k).eval x *
          expPartialBellPoly n k (fun j ↦ (probLahBellPoly Y P j).eval 1) := by
  have hexpand : ∀ k ∈ Finset.range (n + 1),
      expPartialBellPoly n k (fun j ↦ (probLahBellPoly Y P j).eval 1) =
        ∑ j ∈ Finset.range (n + 1), (Nat.stirlingSecond j k : ℝ) * probLahNumber Y P n j := by
    intro k _
    rw [expPartialBellPoly_probLahBellPoly_eq_sum_stirlingSecond hY n k 1]
    simp_rw [one_pow, mul_one]
    refine Finset.sum_subset
      (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2))
      fun j hj hnot ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjk : j < k := by rw [Finset.mem_Icc, not_and_or] at hnot; omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hjk, Nat.cast_zero, zero_mul]
  symm
  calc
    ∑ k ∈ Finset.range (n + 1),
        (descPochhammer ℝ k).eval x *
          expPartialBellPoly n k (fun j ↦ (probLahBellPoly Y P j).eval 1)
        = ∑ k ∈ Finset.range (n + 1),
            ∑ j ∈ Finset.range (n + 1),
              probLahNumber Y P n j *
                ((Nat.stirlingSecond j k : ℝ) * (descPochhammer ℝ k).eval x) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hexpand k hk, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j ∈ Finset.range (n + 1),
          probLahNumber Y P n j *
            ∑ k ∈ Finset.range (n + 1),
              (Nat.stirlingSecond j k : ℝ) * (descPochhammer ℝ k).eval x := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ j ∈ Finset.range (n + 1), probLahNumber Y P n j * x ^ j := by
          refine Finset.sum_congr rfl fun j hj ↦ congrArg (probLahNumber Y P n j * ·) ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub :
              ∑ k ∈ Finset.range (j + 1),
                  (Nat.stirlingSecond j k : ℝ) * (descPochhammer ℝ k).eval x =
                ∑ k ∈ Finset.range (n + 1),
                  (Nat.stirlingSecond j k : ℝ) * (descPochhammer ℝ k).eval x :=
            Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjn)) fun k _ hkj ↦ by
              have hlt : j < k := by simp only [Finset.mem_range, not_lt] at hkj; omega
              rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
          rw [← hsub]
          have hpow := congrArg (Polynomial.eval x) (X_pow_eq_sum_stirlingSecond_descPochhammer ℝ j)
          simpa [Polynomial.eval_finsetSum, smul_eq_mul] using hpow.symm
    _ = (probLahBellPoly Y P n).eval x := (eval_probLahBellPoly Y P n x).symm

/-- Binomial-coefficient partial Bell expansion
$B_n^{(L, Y)}(x) = \sum_{k=0}^{n} k! \binom{x}{k}
B_{n, k}(B_1^{(L, Y)}(1), \dots, B_{n - k + 1}^{(L, Y)}(1))$. -/
theorem eval_probLahBellPoly_eq_sum_choose_mul_expPartialBellPoly (n : ℕ) (x : ℝ) :
    (probLahBellPoly Y P n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (k.factorial : ℝ) * Ring.choose x k *
          expPartialBellPoly n k (fun j ↦ (probLahBellPoly Y P j).eval 1) := by
  simp_rw [factorial_mul_choose_eq_descPochhammer_eval]
  exact eval_probLahBellPoly_eq_sum_descPochhammer_mul_expPartialBellPoly hY n x

/-- Weighted partial Bell polynomial identity ($k \le n$):
$\sum_{j=0}^{n - k} \binom{n}{k} k^j x^j L_Y(n - k, j) =
B_{n, k}(B_0^{(L, Y)}(x), 2 B_1^{(L, Y)}(x), \dots, (n - k + 1) B_{n - k}^{(L, Y)}(x))$. -/
theorem sum_choose_mul_pow_probLahNumber_eq_expPartialBellPoly {n k : ℕ} (hkn : k ≤ n) (x : ℝ) :
    ∑ j ∈ Finset.range (n - k + 1),
      (n.choose k : ℝ) * (k : ℝ) ^ j * x ^ j * probLahNumber Y P (n - k) j =
      expPartialBellPoly n k (fun m ↦ (m : ℝ) * (probLahBellPoly Y P (m - 1)).eval x) := by
  let G : ℝ⟦X⟧ := TauCeti.taylorSeries (fun t : ℝ ↦ (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1) 0
  have hG0 := constantCoeff_taylorSeries_rpow_sub_one hY
  let f : ℝ⟦X⟧ := PowerSeries.X * (PowerSeries.exp ℝ).subst (PowerSeries.C x * G)
  have hf0 : PowerSeries.constantCoeff f = 0 := by simp [f]
  have hbell := PowerSeries.coeff_pow_eq_expPartialBellPoly hf0 n k
  have hcongr : expPartialBellPoly n k (fun m ↦ (m.factorial : ℝ) * PowerSeries.coeff m f) =
      expPartialBellPoly n k (fun m ↦ (m : ℝ) * (probLahBellPoly Y P (m - 1)).eval x) :=
    expPartialBellPoly_congr fun m hm1 _ ↦ by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm1
      have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hc := congrArg (PowerSeries.coeff r) (probLahBellPoly_egf_eq_subst_exp hY x).symm
      rw [PowerSeries.coeff_mk] at hc
      rw [show f = PowerSeries.X * (PowerSeries.exp ℝ).subst (PowerSeries.C x * G) from rfl,
        PowerSeries.coeff_succ_X_mul, hc, Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast; field_simp [hrf]
  have hf_pow : f ^ k = PowerSeries.X ^ k *
      PowerSeries.mk (fun m ↦ (probLahBellPoly Y P m).eval ((k : ℝ) * x) / (m.factorial : ℝ)) := by
    rw [show f = PowerSeries.X * (PowerSeries.exp ℝ).subst (PowerSeries.C x * G) from rfl,
      mul_pow, subst_exp_C_mul_pow hG0 x k, ← probLahBellPoly_egf_eq_subst_exp hY ((k : ℝ) * x)]
  rw [hcongr, hf_pow, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul', ite_eq_left hkn,
    PowerSeries.coeff_mk, smul_eq_mul, eq_ratCast, eq_ratCast] at hbell
  push_cast at hbell
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnkf : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hscalar :
      expPartialBellPoly n k (fun m ↦ (m : ℝ) * (probLahBellPoly Y P (m - 1)).eval x) =
        (n.choose k : ℝ) * (probLahBellPoly Y P (n - k)).eval ((k : ℝ) * x) := by
    have h1 :
        (n.factorial : ℝ) *
            (1 / (n.factorial : ℝ) *
              expPartialBellPoly n k fun m ↦ (m : ℝ) * (probLahBellPoly Y P (m - 1)).eval x) =
          (n.factorial : ℝ) *
            (1 / (k.factorial : ℝ) *
              ((probLahBellPoly Y P (n - k)).eval ((k : ℝ) * x) / ((n - k).factorial : ℝ))) :=
      congrArg ((n.factorial : ℝ) * ·) hbell.symm
    rw [← mul_assoc, mul_one_div_cancel hnf, one_mul] at h1
    rw [h1, ← hch]
    field_simp [hkf, hnkf]
  rw [hscalar, eval_probLahBellPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow]; ring

end ProbabilityMeasure

end Papers.arxiv_2406_01200
