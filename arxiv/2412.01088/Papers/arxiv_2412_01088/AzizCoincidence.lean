module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. A. Rather, Ishfaq Dar, Suhail Gulzar,
   "On the zeros of certain composite polynomials and an operator preserving inequalities",
   arXiv:2412.01088v1, https://arxiv.org/abs/2412.01088v1, DOI:
   https://doi.org/10.1007/s11139-020-00261-2. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.PolarDerivative
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Analysis.Complex.Norm
public import Papers.arxiv_2412_01088.Defs

import PaperLib.RingTheory.Derivation.VariableSlice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Aziz's Coincidence Lemma and Formal-Degree Laguerre Polar-Derivative Step

This module formalizes Lemma 2.1 of Rather, Dar, and Gulzar (`arXiv:2412.01088`) — Abdul Aziz's
coincidence theorem for symmetric multi-affine complex polynomials on closed disks — together with
a formal-degree extension of Laguerre's exterior-disk polar-derivative theorem (`p.natDegree ≤ d`)
and the symmetric multi-affine polynomial encoding of `mardenCompositeLinearMap`.

## Main declarations

* `Papers.«arxiv-2412.01088».le_norm_sub_of_isRoot_polarDeriv_of_natDegree_le`: formal-degree
  exterior-disk Laguerre polar-derivative theorem when `p.natDegree ≤ d`.
* `Papers.«arxiv-2412.01088».aziz_coincidence`: Lemma 2.1 (`\label{lm1}`) of `arXiv:2412.01088`.
* `Papers.«arxiv-2412.01088».mardenCompositeMultiPoly`: symmetric multi-affine representation of
  `mardenCompositeLinearMap` in the roots of `f`.

## Source correspondence

* `main.tex`: Lemma 2.1 (`\label{lm1}`) and symmetric multi-affine
  decomposition used in the proof of Theorem 1 (`\label{th1}`).
-/

public section

namespace Papers.arxiv_2412_01088

open Polynomial
open scoped ComplexConjugate Polynomial

private lemma norm_inv_add_conj_div_le_iff_ext {z w : ℂ} (hzw : z ≠ w) {R : ℝ}
    (hzR : ‖z‖ < R) :
    ‖(z - w)⁻¹ + conj z / ((R ^ 2 - ‖z‖ ^ 2 : ℝ) : ℂ)‖ ≤ R / (R ^ 2 - ‖z‖ ^ 2) ↔ R ≤ ‖w‖ := by
  have hR0 : 0 ≤ R := (norm_nonneg z).trans hzR.le
  have hE : 0 < R ^ 2 - ‖z‖ ^ 2 := by
    linarith [pow_lt_pow_left₀ hzR (norm_nonneg z) (by decide : 2 ≠ 0)]
  set E : ℝ := R ^ 2 - ‖z‖ ^ 2
  have hsub_ne : z - w ≠ 0 := sub_ne_zero.mpr hzw
  have hzn : 0 < ‖z - w‖ ^ 2 := by positivity
  have hden : 0 < E * ‖z - w‖ ^ 2 := mul_pos hE hzn
  have halg : (z - w)⁻¹ + conj z / (E : ℂ) = ((E : ℂ) + conj z * (z - w)) / ((z - w) * (E : ℂ)) :=
    by field_simp [hsub_ne, Complex.ofReal_ne_zero.mpr hE.ne']
  have hz_conj : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnum : ‖(E : ℂ) + conj z * (z - w)‖ ^ 2 - R ^ 2 * ‖z - w‖ ^ 2 = E * (R ^ 2 - ‖w‖ ^ 2) := by
    have hexp : (E : ℂ) + conj z * (z - w) = ((R ^ 2 : ℝ) : ℂ) - conj z * w := by
      calc (E : ℂ) + conj z * (z - w)
          = ((R ^ 2 - ‖z‖ ^ 2 : ℝ) : ℂ) + conj z * z - conj z * w := by ring
        _ = ((R ^ 2 : ℝ) : ℂ) - conj z * w := by rw [hz_conj]; push_cast; ring
    rw [hexp]
    have hzs : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hws : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hE_def : E = R ^ 2 - ‖z‖ ^ 2 := rfl
    rw [hE_def, hzs, hws]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_im, Complex.ofReal_im,
      Complex.mul_im, zero_sub]
    ring
  have hsq :
      ‖(z - w)⁻¹ + conj z / (E : ℂ)‖ ^ 2 - (R / E) ^ 2 =
        (R ^ 2 - ‖w‖ ^ 2) / (E * ‖z - w‖ ^ 2) := by
    rw [halg, norm_div, norm_mul, Complex.norm_of_nonneg hE.le, div_pow, mul_pow, div_pow]
    calc
      ‖(E : ℂ) + conj z * (z - w)‖ ^ 2 / (‖z - w‖ ^ 2 * E ^ 2) - R ^ 2 / E ^ 2
          = (‖(E : ℂ) + conj z * (z - w)‖ ^ 2 - R ^ 2 * ‖z - w‖ ^ 2) /
              (‖z - w‖ ^ 2 * E ^ 2) := by field_simp [hzn.ne', hE.ne']
      _ = (R ^ 2 - ‖w‖ ^ 2) / (E * ‖z - w‖ ^ 2) := by rw [hnum]; field_simp [hzn.ne', hE.ne']
  refine ⟨fun hle ↦ ?_, fun hwR ↦ ?_⟩
  · have hsub : (R ^ 2 - ‖w‖ ^ 2) / (E * ‖z - w‖ ^ 2) ≤ 0 := by
      rw [← hsq]; linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2]
    have hle0 : R ^ 2 - ‖w‖ ^ 2 ≤ 0 := (div_le_iff₀ hden).mp hsub |>.trans_eq (zero_mul _)
    exact le_of_sq_le_sq (by linarith) (norm_nonneg w)
  · have hpow : (R ^ 2 - ‖w‖ ^ 2) / (E * ‖z - w‖ ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [pow_le_pow_left₀ hR0 hwR 2]) hden.le
    exact le_of_sq_le_sq (by linarith [hsq]) (div_nonneg hR0 hE.le)

private lemma norm_mean_sub_le_of_forall_ext {m : Multiset ℂ} (hm : 1 ≤ m.card) (c : ℂ) {ρ : ℝ}
    (h : ∀ v ∈ m, ‖v - c‖ ≤ ρ) :
    ‖((m.card : ℂ))⁻¹ * m.sum - c‖ ≤ ρ := by
  have hcard_pos : (0 : ℝ) < m.card := by exact_mod_cast (show 0 < m.card by omega)
  have hcard_ne : (m.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrewrite : ((m.card : ℂ))⁻¹ * m.sum - c =
      ((m.card : ℂ))⁻¹ * (m.map fun v ↦ v - c).sum := by
    rw [Multiset.sum_map_sub, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate,
      nsmul_eq_mul]
    field_simp [hcard_ne]
  rw [hrewrite, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hcard_pos]
  calc
    ‖(m.map fun v ↦ v - c).sum‖
        ≤ ((m.map fun v ↦ v - c).map fun w ↦ ‖w‖).sum := norm_multiset_sum_le _
    _ = (m.map fun v ↦ ‖v - c‖).sum := by rw [Multiset.map_map]; rfl
    _ ≤ (m.map fun _ ↦ ρ).sum := Multiset.sum_map_le_sum_map _ _ h
    _ = m.card * ρ := by rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]

/-- Formal-degree extension of Laguerre's exterior-disk polar-derivative theorem: if `1 ≤ d`,
`p ≠ 0`, `p.natDegree ≤ d`, every complex root `r` of `p` satisfies `R ≤ ‖r - c‖`, and
`‖ζ - c‖ < R`, then `polarDeriv d ζ p ≠ 0` and every root `z` of `polarDeriv d ζ p` satisfies
`R ≤ ‖z - c‖`. -/
theorem le_norm_sub_of_isRoot_polarDeriv_of_natDegree_le {d : ℕ} (hd : 1 ≤ d) {p : ℂ[X]}
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ d) {c ζ : ℂ} {R : ℝ}
    (hr : ∀ r ∈ p.rootSet ℂ, R ≤ ‖r - c‖) (hζ : ‖ζ - c‖ < R) :
    polarDeriv d ζ p ≠ 0 ∧ ∀ z : ℂ, (polarDeriv d ζ p).IsRoot z → R ≤ ‖z - c‖ := by
  have hne : polarDeriv d ζ p ≠ 0 := by
    rcases eq_or_lt_of_le hdeg with h_eq | _
    · rw [← h_eq]
      exact polarDeriv_ne_zero_of_le_norm_sub hp (h_eq ▸ hd) hr hζ
    · intro h0
      have hc := congrArg (fun q : ℂ[X] ↦ q.coeff p.natDegree) h0
      rw [coeff_polarDeriv, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), mul_zero,
        add_zero, coeff_zero] at hc
      have hdiff_ne : ((d : ℤ) - (p.natDegree : ℤ) : ℂ) ≠ 0 := by
        exact_mod_cast (by omega : (d : ℤ) - (p.natDegree : ℤ) ≠ 0)
      exact (mul_ne_zero hdiff_ne (leadingCoeff_ne_zero.mpr hp)) hc
  refine ⟨hne, fun z hz ↦ ?_⟩
  by_contra! hz_lt
  have hzp : p.eval z ≠ 0 := fun hpz ↦
    (hr z ((mem_rootSet_of_ne hp).mpr (by simpa [coe_aeval_eq_eval] using hpz))).not_gt hz_lt
  have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzζ : z ≠ ζ := by
    rintro rfl
    have hev : (polarDeriv d z p).eval z = 0 := hz
    rw [eval_polarDeriv_self, mul_eq_zero] at hev
    exact hzp (hev.resolve_left hdc)
  have hdiv : ((d : ℤ) - (p.natDegree : ℤ) : ℂ) +
      (p.roots.map fun r ↦ (ζ - r) / (z - r)).sum = 0 := by
    rw [← (IsAlgClosed.splits p).eval_polarDeriv_div_eval hp d ζ hzp]
    have hev0 : (polarDeriv d ζ p).eval z = 0 := hz
    rw [hev0, zero_div]
  have hcongr : p.roots.map (fun r ↦ (ζ - r) / (z - r)) =
      p.roots.map (fun r ↦ (1 : ℂ) + (ζ - z) * (z - r)⁻¹) := by
    refine Multiset.map_congr rfl fun r hr_mem ↦ ?_
    have hzr : z - r ≠ 0 := sub_ne_zero.mpr fun h ↦ hzp (h ▸ (mem_roots hp).mp hr_mem)
    field_simp [hzr]
    ring
  rw [hcongr, Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, nsmul_one,
    (IsAlgClosed.splits p).natDegree_eq_card_roots, Multiset.sum_map_mul_left] at hdiv
  have hsum_eq : (d : ℂ) + (ζ - z) * (p.roots.map fun r ↦ (z - r)⁻¹).sum = 0 := by
    linear_combination hdiv
  have hinv_mean : (z - ζ)⁻¹ = (d : ℂ)⁻¹ * (p.roots.map fun r ↦ (z - r)⁻¹).sum := by
    have hsub2 : z - ζ ≠ 0 := sub_ne_zero.mpr hzζ
    have hlin : (z - ζ) * (p.roots.map fun r ↦ (z - r)⁻¹).sum = (d : ℂ) := by
      linear_combination -hsum_eq
    calc
      (z - ζ)⁻¹ =
          (z - ζ)⁻¹ * ((d : ℂ)⁻¹ * ((z - ζ) * (p.roots.map fun r ↦ (z - r)⁻¹).sum)) := by
        rw [hlin, inv_mul_cancel₀ hdc, mul_one]
      _ = (d : ℂ)⁻¹ * (((z - ζ)⁻¹ * (z - ζ)) * (p.roots.map fun r ↦ (z - r)⁻¹).sum) := by ring
      _ = (d : ℂ)⁻¹ * (p.roots.map fun r ↦ (z - r)⁻¹).sum := by rw [inv_mul_cancel₀ hsub2, one_mul]
  set E : ℝ := R ^ 2 - ‖z - c‖ ^ 2
  have hE : 0 < E := by
    have hzc : 0 ≤ ‖z - c‖ := norm_nonneg _
    linarith [pow_lt_pow_left₀ hz_lt hzc (by decide : 2 ≠ 0)]
  set a : ℂ := -conj (z - c) / (E : ℂ)
  set ρ : ℝ := R / E
  set m : Multiset ℂ :=
    (p.roots.map fun r ↦ (z - r)⁻¹) + Multiset.replicate (d - p.natDegree) (0 : ℂ)
  have hm_card : m.card = d := by
    have hcard_le : p.roots.card ≤ d :=
      (IsAlgClosed.splits p).natDegree_eq_card_roots ▸ hdeg
    rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate,
      (IsAlgClosed.splits p).natDegree_eq_card_roots]
    omega
  have hm_sum : m.sum = (p.roots.map fun r ↦ (z - r)⁻¹).sum := by
    simp [m]
  have hm_ball : ∀ v ∈ m, ‖v - a‖ ≤ ρ := by
    intro v hv
    rcases Multiset.mem_add.mp hv with hv1 | hv2
    · rcases Multiset.mem_map.mp hv1 with ⟨r, hr_mem, rfl⟩
      have hzr : z ≠ r := fun h ↦ hzp (h ▸ (mem_roots hp).mp hr_mem)
      have hr_ge : R ≤ ‖r - c‖ := hr r ((mem_rootSet_of_ne hp).mpr
        (by simpa [coe_aeval_eq_eval] using (mem_roots hp).mp hr_mem))
      have hinv :=
        (norm_inv_add_conj_div_le_iff_ext (fun heq ↦ hzr (by linear_combination heq)) hz_lt).mpr
          hr_ge
      rw [show z - r = (z - c) - (r - c) by ring]
      simpa only [a, ρ, sub_neg_eq_add, neg_div] using hinv
    · rw [(Multiset.mem_replicate.mp hv2).2, zero_sub, norm_neg]
      dsimp only [a, ρ]
      rw [norm_div, norm_neg, Complex.norm_conj, Complex.norm_of_nonneg hE.le]
      exact div_le_div_of_nonneg_right hz_lt.le hE.le
  have hmean := norm_mean_sub_le_of_forall_ext (hm_card ▸ hd) a hm_ball
  rw [hm_card, hm_sum, ← hinv_mean] at hmean
  have hmean' : ‖((z - c) - (ζ - c))⁻¹ + conj (z - c) / (E : ℂ)‖ ≤ R / E := by
    rw [show (z - c) - (ζ - c) = z - ζ by ring]
    simpa only [a, ρ, sub_neg_eq_add, neg_div] using hmean
  linarith [(norm_inv_add_conj_div_le_iff_ext (fun h ↦ hzζ (by linear_combination h)) hz_lt).mp
    hmean']

private lemma aeval_derivative_eq_sum_pderiv {n : ℕ} (φ : Fin n → ℂ[X])
    (F : MvPolynomial (Fin n) ℂ) :
    (MvPolynomial.aeval φ F).derivative =
      ∑ i : Fin n, MvPolynomial.aeval φ (MvPolynomial.pderiv i F) * (φ i).derivative := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j ih =>
    simp only [map_mul, MvPolynomial.aeval_X, derivative_mul, ih, Finset.sum_mul,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, add_mul]
    rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    · rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro i _ hij
        simp [Ne.symm hij]
      · intro hj
        exact absurd (Finset.mem_univ j) hj

private lemma eval_aeval_eq_mvEval {n : ℕ} (φ : Fin n → ℂ[X]) (F : MvPolynomial (Fin n) ℂ)
    (α : ℂ) :
    (MvPolynomial.aeval φ F).eval α = MvPolynomial.eval (fun i ↦ (φ i).eval α) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i ih => simp [ih]

private lemma aeval_eq_of_notMem_vars {σ : Type*} {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {f g : σ → A} {p : MvPolynomial σ R}
    (hfg : ∀ i ∈ p.vars, f i = g i) :
    MvPolynomial.aeval f p = MvPolynomial.aeval g p := by
  classical
  have hmem : ∀ s ∈ p.support, ∀ i ∈ s.support, f i = g i := fun s hs i hi ↦
    hfg i ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨s, hs, hi⟩)
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
    map_finsuppProd, map_finsuppProd]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  dsimp only
  simp only [map_pow, MvPolynomial.aeval_X, hmem s hs i hi]

private lemma slice_decomp_of_degreeOf_le_one {σ : Type*} {R : Type*} [CommRing R] (u : σ)
    {F : MvPolynomial σ R} (hdeg : F.degreeOf u ≤ 1) :
    F = MvPolynomial.coeffOf u F 0 + MvPolynomial.coeffOf u F 1 * MvPolynomial.X u ∧
      MvPolynomial.pderiv u F = MvPolynomial.coeffOf u F 1 ∧
      u ∉ (MvPolynomial.coeffOf u F 0).vars ∧
      u ∉ (MvPolynomial.coeffOf u F 1).vars := by
  have hsum := MvPolynomial.sum_coeffOf_mul_X_pow u F
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg with h0 | h1
  · have hc1 : MvPolynomial.coeffOf u F 1 = 0 :=
      MvPolynomial.coeffOf_eq_zero_of_degreeOf_lt (by omega)
    have hpd : MvPolynomial.pderiv u F = 0 := by
      rw [MvPolynomial.pderiv_eq_sum_coeffOf, h0, Finset.range_zero, Finset.sum_empty]
    rw [h0, zero_add, Finset.sum_range_one, pow_zero, mul_one] at hsum
    refine ⟨?_, by rw [hpd, hc1],
      MvPolynomial.notMem_vars_coeffOf u F 0, MvPolynomial.notMem_vars_coeffOf u F 1⟩
    rw [hc1, zero_mul, add_zero, hsum]
  · have hpd := MvPolynomial.pderiv_eq_coeffOf_one_of_degreeOf_eq_one h1
    rw [h1, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one] at hsum
    exact ⟨hsum.symm, hpd, MvPolynomial.notMem_vars_coeffOf u F 0,
      MvPolynomial.notMem_vars_coeffOf u F 1⟩

private lemma card_filter_le_val {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ k ≤ (i : ℕ)).card = n - k := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i : Fin n ↦ k ≤ (i : ℕ))
  have hcomp : (Finset.univ.filter fun i : Fin n ↦ ¬ k ≤ (i : ℕ)).card = k := by
    have hbij : (Finset.univ.filter fun i : Fin n ↦ ¬ k ≤ (i : ℕ)) =
        (Finset.range k).attach.image fun j ↦
          ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) hk⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun hi ↦ ⟨i.1, hi, Fin.ext rfl⟩,
        fun ⟨m, hm, him⟩ ↦ by simpa [← him] using hm⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  simp only [Finset.card_univ, Fintype.card_fin] at hsplit
  omega

private lemma polarDeriv_step_of_symm_multiaffine {n k : ℕ} (hk : k < n)
    {F : MvPolynomial (Fin n) ℂ} (hF_sym : F.IsSymmetric)
    (hF_deg : ∀ i : Fin n, F.degreeOf i ≤ 1) (w : Fin n → ℂ) :
    let φ : ℕ → Fin n → ℂ[X] := fun j i ↦ if (i : ℕ) < j then C (w i) else X
    polarDeriv (n - k) (w ⟨k, hk⟩) (MvPolynomial.aeval (φ k) F) =
      C ((n - k : ℕ) : ℂ) * MvPolynomial.aeval (φ (k + 1)) F := by
  intro φ
  set k₀ : Fin n := ⟨k, hk⟩
  have hderiv : (MvPolynomial.aeval (φ k) F).derivative =
      ((n - k : ℕ) : ℂ[X]) * MvPolynomial.aeval (φ k) (MvPolynomial.pderiv k₀ F) := by
    rw [aeval_derivative_eq_sum_pderiv]
    have hterm : ∀ i : Fin n,
        MvPolynomial.aeval (φ k) (MvPolynomial.pderiv i F) * (φ k i).derivative =
          if k ≤ (i : ℕ) then MvPolynomial.aeval (φ k) (MvPolynomial.pderiv k₀ F) else 0 := by
      intro i
      by_cases hi : k ≤ (i : ℕ)
      · have hnot : ¬ (i : ℕ) < k := by omega
        have hderiv_X : (φ k i).derivative = 1 := by simp [φ, hnot]
        rw [hderiv_X, mul_one, ite_eq_left hi]
        let τ : Equiv.Perm (Fin n) := Equiv.swap k₀ i
        have hsym_eq : MvPolynomial.rename τ F = F := hF_sym τ
        have hpd : MvPolynomial.pderiv i F = MvPolynomial.rename τ (MvPolynomial.pderiv k₀ F) := by
          have h1 := MvPolynomial.pderiv_rename τ.injective k₀ F
          simp only [τ, Equiv.swap_apply_left, hsym_eq] at h1
          exact h1
        rw [hpd, MvPolynomial.aeval_rename]
        have hfun : φ k ∘ τ = φ k := by
          funext j
          dsimp only [Function.comp_def, φ, τ]
          rcases eq_or_ne j k₀ with rfl | hjk
          · rw [Equiv.swap_apply_left, ite_eq_right hnot, ite_eq_right (by simp [k₀])]
          · rcases eq_or_ne j i with rfl | hji
            · rw [Equiv.swap_apply_right, ite_eq_right (by simp [k₀]), ite_eq_right hnot]
            · rw [Equiv.swap_apply_of_ne_of_ne hjk hji]
        rw [hfun]
      · have hlt : (i : ℕ) < k := by omega
        have hderiv_C : (φ k i).derivative = 0 := by simp [φ, hlt]
        rw [hderiv_C, mul_zero, ite_eq_right hi]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [card_filter_le_val hk.le]
  obtain ⟨hF_eq, hpd_eq, hvars0, hvars1⟩ := slice_decomp_of_degreeOf_le_one k₀ (hF_deg k₀)
  set A := MvPolynomial.coeffOf k₀ F 1
  set B := MvPolynomial.coeffOf k₀ F 0
  have hagree : ∀ j ≠ k₀, φ (k + 1) j = φ k j := fun j hjk ↦ by
    dsimp only [φ]
    have hne_nat : (j : ℕ) ≠ k := fun h ↦ hjk (Fin.ext h)
    by_cases h1 : (j : ℕ) < k
    · have h2 : (j : ℕ) < k + 1 := by omega
      simp [h1, h2]
    · have h2 : ¬ (j : ℕ) < k + 1 := by omega
      simp [h1, h2]
  have hA_eq : MvPolynomial.aeval (φ (k + 1)) A = MvPolynomial.aeval (φ k) A :=
    aeval_eq_of_notMem_vars fun j hj ↦ hagree j fun hjk ↦ hvars1 (hjk ▸ hj)
  have hB_eq : MvPolynomial.aeval (φ (k + 1)) B = MvPolynomial.aeval (φ k) B :=
    aeval_eq_of_notMem_vars fun j hj ↦ hagree j fun hjk ↦ hvars0 (hjk ▸ hj)
  have hfk : MvPolynomial.aeval (φ k) F =
      MvPolynomial.aeval (φ k) B + MvPolynomial.aeval (φ k) A * X := by
    conv_lhs => rw [hF_eq]
    simp [φ, k₀]
  have hfk1 : MvPolynomial.aeval (φ (k + 1)) F =
      MvPolynomial.aeval (φ k) B + MvPolynomial.aeval (φ k) A * C (w k₀) := by
    conv_lhs => rw [hF_eq]
    rw [map_add, map_mul, hB_eq, hA_eq, MvPolynomial.aeval_X]
    simp [φ, k₀]
  rw [polarDeriv_apply, hderiv, hpd_eq, hfk, hfk1, C_eq_natCast]
  ring

private lemma natDegree_aeval_le_sub {n k : ℕ} (hk : k ≤ n) {F : MvPolynomial (Fin n) ℂ}
    (hF_deg : ∀ i : Fin n, F.degreeOf i ≤ 1) (w : Fin n → ℂ) :
    (MvPolynomial.aeval (fun i : Fin n ↦ if (i : ℕ) < k then C (w i) else X) F).natDegree ≤
      n - k := by
  classical
  let φ : Fin n → ℂ[X] := fun i ↦ if (i : ℕ) < k then C (w i) else X
  conv_lhs => rw [F.as_sum, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd]
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [Finsupp.prod]
  refine (natDegree_prod_le _ _).trans ?_
  simp_rw [map_pow, MvPolynomial.aeval_X]
  change ∑ i ∈ s.support, (φ i ^ s i).natDegree ≤ n - k
  have hle_sum : ∑ i ∈ s.support, (φ i ^ s i).natDegree ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ)), 1 := by
    calc
      ∑ i ∈ s.support, (φ i ^ s i).natDegree
          ≤ ∑ i ∈ s.support, (if k ≤ (i : ℕ) then 1 else 0) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hsi : s i ≤ 1 := (MvPolynomial.monomial_le_degreeOf i hs).trans (hF_deg i)
            by_cases hi : k ≤ (i : ℕ)
            · have hnot : ¬ (i : ℕ) < k := by omega
              rw [ite_eq_left hi]
              refine natDegree_pow_le.trans ?_
              simp only [φ, ite_eq_right hnot, natDegree_X, mul_one]
              exact hsi
            · have hlt : (i : ℕ) < k := by omega
              rw [ite_eq_right hi]
              simp only [φ, ite_eq_left hlt, ← C_pow, natDegree_C, le_refl]
      _ ≤ ∑ i : Fin n, (if k ≤ (i : ℕ) then 1 else 0) :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦ by split_ifs <;> norm_num
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ)), 1 := by
            simp
  refine hle_sum.trans_eq ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one, card_filter_le_val hk]

/-- **Aziz's Coincidence Lemma** (Aziz 1985; Rather, Dar, and Gulzar `arXiv:2412.01088`,
Lemma 2.1): if `G` is a symmetric complex polynomial in `n` variables that is affine-linear in
each variable separately (`∀ i, G.degreeOf i ≤ 1`, hence total degree at most `n`) and
`w₁, ..., wₙ` lie in a closed disk `Metric.closedBall c r` (`0 ≤ r`), then there exists
`α ∈ Metric.closedBall c r` such that `G(α, ..., α) = G(w₁, ..., wₙ)`. -/
theorem aziz_coincidence {n : ℕ} {G : MvPolynomial (Fin n) ℂ}
    (hG_sym : G.IsSymmetric) (hG_deg : ∀ i : Fin n, G.degreeOf i ≤ 1) {c : ℂ} {r : ℝ}
    (hr : 0 ≤ r) {w : Fin n → ℂ} (hw : ∀ i : Fin n, w i ∈ Metric.closedBall c r) :
    ∃ α ∈ Metric.closedBall c r,
      MvPolynomial.eval (fun _ ↦ α) G = MvPolynomial.eval w G := by
  classical
  rcases eq_or_ne n 0 with rfl | _
  · refine ⟨c, Metric.mem_closedBall_self hr, ?_⟩
    exact congrArg (fun f ↦ MvPolynomial.eval f G) (Subsingleton.elim _ w)
  by_contra! hne
  let K : ℂ := MvPolynomial.eval w G
  let F : MvPolynomial (Fin n) ℂ := G - MvPolynomial.C K
  have hF_sym : F.IsSymmetric := fun τ ↦ by
    simp only [F, map_sub, hG_sym τ, MvPolynomial.rename_C]
  have hF_deg : ∀ i : Fin n, F.degreeOf i ≤ 1 := fun i ↦ by
    dsimp only [F]
    rw [sub_eq_add_neg]
    exact (MvPolynomial.degreeOf_add_le i G _).trans
      (max_le (hG_deg i) (by simp [MvPolynomial.degreeOf_neg]))
  let φ : ℕ → Fin n → ℂ[X] := fun k i ↦ if (i : ℕ) < k then C (w i) else X
  let f : ℕ → ℂ[X] := fun k ↦ MvPolynomial.aeval (φ k) F
  have hstep : ∀ k ≤ n, ∀ α ∈ Metric.closedBall c r, (f k).eval α ≠ 0 := by
    intro k hk
    induction k with
    | zero =>
      intro α hα h0
      have hG0 : MvPolynomial.eval (fun _ ↦ α) G = K := by
        have hev : (f 0).eval α = MvPolynomial.eval (fun _ ↦ α) F := by
          dsimp only [f]
          rw [eval_aeval_eq_mvEval]
          simp [φ]
        rw [hev, show F = G - MvPolynomial.C K by rfl, map_sub, MvPolynomial.eval_C,
          sub_eq_zero] at h0
        exact h0
      exact hne α hα hG0
    | succ k ih =>
      have hk_lt : k < n := hk
      have ihk := ih hk_lt.le
      have hfk_ne : f k ≠ 0 := fun h0 ↦
        ihk c (Metric.mem_closedBall_self hr) (by simp [h0])
      have hfk_deg : (f k).natDegree ≤ n - k := natDegree_aeval_le_sub hk_lt.le hF_deg w
      let S : Finset ℝ := (f k).roots.toFinset.image fun z ↦ ‖z - c‖
      set R : ℝ := if hS : S.Nonempty then S.min' hS else r + 1
      have hR_gt : r < R := by
        dsimp only [R]
        split_ifs with hS
        · obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := Finset.mem_image.mp (S.min'_mem hS)
          rw [← hz₀_eq]
          by_contra! hle
          have hz₀_ball : z₀ ∈ Metric.closedBall c r := by
            rwa [Metric.mem_closedBall, dist_eq_norm]
          exact ihk z₀ hz₀_ball ((mem_roots hfk_ne).mp (Multiset.mem_toFinset.mp hz₀_mem))
        · linarith
      have hr_ge : ∀ z₀ ∈ (f k).rootSet ℂ, R ≤ ‖z₀ - c‖ := by
        intro z₀ hz₀
        rw [mem_rootSet_of_ne hfk_ne, coe_aeval_eq_eval] at hz₀
        have hz₀_mem : ‖z₀ - c‖ ∈ S :=
          Finset.mem_image.mpr ⟨z₀, Multiset.mem_toFinset.mpr ((mem_roots hfk_ne).mpr hz₀), rfl⟩
        have hS : S.Nonempty := ⟨_, hz₀_mem⟩
        simpa [R, hS] using Finset.min'_le S _ hz₀_mem
      have hwk_lt : ‖w ⟨k, hk_lt⟩ - c‖ < R := by
        have hwk_le : ‖w ⟨k, hk_lt⟩ - c‖ ≤ r := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hw ⟨k, hk_lt⟩
        exact hwk_le.trans_lt hR_gt
      have hlag := (le_norm_sub_of_isRoot_polarDeriv_of_natDegree_le (d := n - k) (by omega)
        hfk_ne hfk_deg hr_ge hwk_lt).2
      have hrel := polarDeriv_step_of_symm_multiaffine hk_lt hF_sym hF_deg w
      intro α hα h0
      have hroot : (polarDeriv (n - k) (w ⟨k, hk_lt⟩) (f k)).IsRoot α := by
        rw [IsRoot.def, hrel, eval_mul, eval_C, show (f (k + 1)).eval α = 0 from h0, mul_zero]
      have hα_ge : R ≤ ‖α - c‖ := hlag α hroot
      have hα_le : ‖α - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hα
      linarith
  have hn_eval : (f n).eval c = 0 := by
    have hφn : φ n = fun i ↦ C (w i) := by
      ext i
      simp [φ, i.isLt]
    have hfn_eq : f n = C (MvPolynomial.eval w F) := by
      dsimp only [f]
      rw [hφn]
      clear hstep
      induction F using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i ih => simp [ih]
    have hFw : MvPolynomial.eval w F = 0 := by
      simp [F, K]
    rw [hfn_eq, hFw, C_0, eval_zero]
  exact hstep n le_rfl c (Metric.mem_closedBall_self hr) hn_eval

/-- Symmetric multi-affine polynomial representation of
`(mardenCompositeLinearMap m lam σ f).eval w` when `f = C a * ∏ i : Fin n, (X - C (ζ i))`. -/
noncomputable def mardenCompositeMultiPoly (n m : ℕ) (lam : ℕ → ℂ) (σ a w : ℂ) :
    MvPolynomial (Fin n) ℂ :=
  MvPolynomial.C a *
    ∑ k ∈ Finset.range (m + 1),
      MvPolynomial.C (lam k * (σ * w) ^ k) *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k),
          ∏ i ∈ S, (MvPolynomial.C w - MvPolynomial.X i)

/-- The multivariate polynomial `mardenCompositeMultiPoly` is symmetric in `Fin n`. -/
theorem isSymmetric_mardenCompositeMultiPoly (n m : ℕ) (lam : ℕ → ℂ) (σ a w : ℂ) :
    (mardenCompositeMultiPoly n m lam σ a w).IsSymmetric := by
  intro τ
  rw [mardenCompositeMultiPoly, map_mul, MvPolynomial.rename_C, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, MvPolynomial.rename_C, map_sum]
  congr 1
  refine Finset.sum_bijective (fun S : Finset (Fin n) ↦ S.map τ.toEmbedding)
    ⟨fun S₁ S₂ h ↦ Finset.map_injective τ.toEmbedding h, fun T ↦ ?_⟩ ?_ ?_
  · refine ⟨T.map τ.symm.toEmbedding, ?_⟩
    ext x
    simp
  · intro S
    simp [Finset.mem_powersetCard]
  · intro S _
    rw [map_prod, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp

/-- Every variable has partial degree at most `1` in `mardenCompositeMultiPoly`. -/
theorem degreeOf_mardenCompositeMultiPoly_le_one (n m : ℕ) (lam : ℕ → ℂ) (σ a w : ℂ)
    (i : Fin n) :
    (mardenCompositeMultiPoly n m lam σ a w).degreeOf i ≤ 1 := by
  classical
  rw [mardenCompositeMultiPoly]
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  simp only [MvPolynomial.degreeOf_C, zero_add]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _ ↦ ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  simp only [MvPolynomial.degreeOf_C, zero_add]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  have hprod_le : ∀ T : Finset (Fin n),
      (∏ j ∈ T, (MvPolynomial.C w - MvPolynomial.X j : MvPolynomial (Fin n) ℂ)).degreeOf i ≤ 1 := by
    intro T
    by_cases hi : i ∈ T
    · rw [← Finset.mul_prod_erase T _ hi]
      refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      have h1 :
          ((MvPolynomial.C w - MvPolynomial.X i : MvPolynomial (Fin n) ℂ)).degreeOf i ≤ 1 := by
        rw [sub_eq_add_neg]
        refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le (by simp) ?_)
        rw [MvPolynomial.degreeOf_neg, MvPolynomial.degreeOf_X]
        split_ifs <;> omega
      have h2 : (∏ j ∈ T.erase i,
          (MvPolynomial.C w - MvPolynomial.X j : MvPolynomial (Fin n) ℂ)).degreeOf i = 0 := by
        by_contra hne
        have hmem : i ∈ (∏ j ∈ T.erase i,
            (MvPolynomial.C w - MvPolynomial.X j : MvPolynomial (Fin n) ℂ)).vars :=
          MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne
        have hsub := MvPolynomial.vars_prod (s := T.erase i)
          (f := fun j ↦ (MvPolynomial.C w - MvPolynomial.X j : MvPolynomial (Fin n) ℂ)) hmem
        rcases Finset.mem_biUnion.mp hsub with ⟨j, hj, hij⟩
        rw [sub_eq_add_neg] at hij
        have hij' := MvPolynomial.vars_add_subset _ _ hij
        simp only [MvPolynomial.vars_C, Finset.empty_union, MvPolynomial.vars_neg,
          MvPolynomial.vars_X, Finset.mem_singleton] at hij'
        exact (Finset.ne_of_mem_erase hj) hij'.symm
      omega
    · by_cases hzero : (∏ j ∈ T,
          (MvPolynomial.C w - MvPolynomial.X j : MvPolynomial (Fin n) ℂ)).degreeOf i = 0
      · omega
      · exfalso
        have hmem := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hzero
        have hsub := MvPolynomial.vars_prod (s := T)
          (f := fun j ↦ (MvPolynomial.C w - MvPolynomial.X j : MvPolynomial (Fin n) ℂ)) hmem
        rcases Finset.mem_biUnion.mp hsub with ⟨j, hj, hij⟩
        rw [sub_eq_add_neg] at hij
        have hij' := MvPolynomial.vars_add_subset _ _ hij
        simp only [MvPolynomial.vars_C, Finset.empty_union, MvPolynomial.vars_neg,
          MvPolynomial.vars_X, Finset.mem_singleton] at hij'
        exact hi (hij' ▸ hj)
  exact hprod_le S

private lemma prod_X_add_C_coeff_eq {n k : ℕ} (hk : k ≤ n) (g : Fin n → ℂ) :
    (∏ i : Fin n, (X + C (g i))).coeff k =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k), ∏ i ∈ S, g i := by
  classical
  have hprod : (∏ i : Fin n, (X + C (g i))) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        C (∏ i ∈ S, g i) * X ^ (n - S.card) := by
    simp_rw [add_comm X (C (g _))]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hcard_sdiff : ((Finset.univ : Finset (Fin n)) \ S).card = n - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS), Finset.card_univ,
        Fintype.card_fin]
    simp only [Finset.prod_const, hcard_sdiff, map_prod]
  rw [hprod, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow]
  have hfilter : ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      (∏ i ∈ S, g i) * (if k = n - S.card then (1 : ℂ) else 0) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset with S.card = n - k, ∏ i ∈ S, g i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hSn : S.card ≤ n := by
      simpa [Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_card (Finset.mem_powerset.mp hS)
    have hiff : k = n - S.card ↔ S.card = n - k := by omega
    by_cases h1 : k = n - S.card
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1), mul_one]
    · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1), mul_zero]
  rw [hfilter, Finset.powersetCard_eq_filter]

/-- Evaluating `mardenCompositeMultiPoly` at a tuple `ζ` of roots of
`f = C a * ∏ i, (X - C (ζ i))` recovers `(mardenCompositeLinearMap m lam σ f).eval w`. -/
theorem eval_mardenCompositeMultiPoly_eq {n m : ℕ} (hm : m ≤ n) (lam : ℕ → ℂ) (σ a w : ℂ)
    (ζ : Fin n → ℂ) {f : ℂ[X]} (hf : f = C a * ∏ i : Fin n, (X - C (ζ i))) :
    MvPolynomial.eval ζ (mardenCompositeMultiPoly n m lam σ a w) =
      (mardenCompositeLinearMap m lam σ f).eval w := by
  rw [mardenCompositeMultiPoly, map_mul, MvPolynomial.eval_C, map_sum,
    eval_mardenCompositeLinearMap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hm
  have hfac : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hcomp : f.comp (X + C w) = C a * ∏ i : Fin n, (X + C (w - ζ i)) := by
    rw [hf, mul_comp, C_comp, prod_comp]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [sub_comp, X_comp, C_comp, C_sub]
    ring
  have hderiv : (derivative^[k] f).eval w / (Nat.factorial k : ℂ) =
      a * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k), ∏ i ∈ S, (w - ζ i) := by
    rw [eval_iterate_derivative_eq_factorial_mul_coeff_comp, mul_div_cancel_left₀ _ hfac, hcomp,
      coeff_C_mul, prod_X_add_C_coeff_eq hkn]
  simp only [map_mul, MvPolynomial.eval_C, map_sum, map_prod, map_sub, MvPolynomial.eval_X]
  calc
    a * (lam k * (σ * w) ^ k *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k), ∏ i ∈ S, (w - ζ i))
        = lam k * (a * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k),
            ∏ i ∈ S, (w - ζ i)) * (σ * w) ^ k := by ring
    _ = lam k * ((derivative^[k] f).eval w / (Nat.factorial k : ℂ)) * (σ * w) ^ k := by
          rw [hderiv]
    _ = lam k * (derivative^[k] f).eval w * (σ * w) ^ k / (Nat.factorial k : ℂ) := by ring

/-- Evaluating `mardenCompositeMultiPoly` along the diagonal `fun _ ↦ α` yields
`a * (w - α) ^ n * (mardenMultiplierPoly n m lam).eval (σ * w / (w - α))` whenever `w ≠ α`. -/
theorem eval_diag_mardenCompositeMultiPoly_of_ne {n m : ℕ} (hm : m ≤ n) (lam : ℕ → ℂ)
    (σ a w α : ℂ) (hwα : w ≠ α) :
    MvPolynomial.eval (fun _ ↦ α) (mardenCompositeMultiPoly n m lam σ a w) =
      a * (w - α) ^ n * (mardenMultiplierPoly n m lam).eval (σ * w / (w - α)) := by
  have hne : w - α ≠ 0 := sub_ne_zero.mpr hwα
  rw [mardenCompositeMultiPoly, map_mul, MvPolynomial.eval_C, eval_mardenMultiplierPoly,
    Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hm
  have hsum_eq :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k),
        ∏ _i ∈ S, (w - α) =
      ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k), (w - α) ^ (n - k) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
  have hprod :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k),
        ∏ _i ∈ S, (w - α) =
      (Nat.choose n k : ℂ) * (w - α) ^ (n - k) := by
    rw [hsum_eq, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      Nat.choose_symm hkn, nsmul_eq_mul]
  simp only [map_mul, MvPolynomial.eval_C, map_sum, map_prod, map_sub, MvPolynomial.eval_X]
  rw [hprod]
  have hpow : (w - α) ^ (n - k) * (σ * w) ^ k = (w - α) ^ n * (σ * w / (w - α)) ^ k := by
    rw [div_pow]
    have hmul : (w - α) ^ n = (w - α) ^ (n - k) * (w - α) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [hmul]
    field_simp [pow_ne_zero k hne]
  calc
    a * (lam k * (σ * w) ^ k * ((Nat.choose n k : ℂ) * (w - α) ^ (n - k)))
        = a * ((Nat.choose n k : ℂ) * lam k * ((w - α) ^ (n - k) * (σ * w) ^ k)) := by ring
    _ = a * (w - α) ^ n * ((Nat.choose n k : ℂ) * lam k * (σ * w / (w - α)) ^ k) := by
          rw [hpow]; ring

end Papers.arxiv_2412_01088

end
