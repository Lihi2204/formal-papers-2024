module

/- Source paper attribution (adapted work):
Title: On other two representations of the C-recursive integer sequences by terms in modular
arithmetic
Authors: Mihai Prunescu
Source: arXiv:2406.06436, https://arxiv.org/abs/2406.06436
Copyright: Copyright (c) 2024 Mihai Prunescu
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2406_06436.GrowthBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Generalized Monic Polynomials and Asymptotic Dominance

This module formalizes generalized monic polynomials `y ↦ y ^ r_s + ∑ c_i y ^ r_i + c_0` with
positive real exponents `0 < r_i < r_s`, their canonicity predicate, embedding of monic integer
polynomials, and asymptotic dominance `f(y) > g(y) > 0` for large `y`.

## Main declarations

* `GenMonicPoly`, `GenMonicPoly.IsCanonical`, `GenMonicPoly.eval`, `GenMonicPoly.ofMonic`:
  generalized monic polynomials, canonicity predicate, real evaluation, and conversion from monic
  `ℤ[X]` polynomials.
* `GenMonicPoly.tendsto_eval_div_rpow_deg`, `GenMonicPoly.tendsto_eval_atTop`,
  `GenMonicPoly.exists_pos`, `GenMonicPoly.tendsto_sub_eval_atTop`,
  `GenMonicPoly.exists_lt_and_pos`, `exists_eval_gt_genMonicPoly_of_monic`: asymptotic dominance
  `f(y) > g(y) > 0` for generalized monic polynomials and monic integer polynomials.

## Source correspondence

* Section 3 (`arXiv:2406.06436`, `LemmaGeneralizedPolynomials`): `GenMonicPoly`,
  `GenMonicPoly.IsCanonical`, `GenMonicPoly.eval`, `GenMonicPoly.ofMonic`,
  `GenMonicPoly.exists_lt_and_pos`, `exists_eval_gt_genMonicPoly_of_monic`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_06436

open Finset Filter Polynomial Topology

section GeneralizedPolynomials

/-- A generalized monic polynomial
`y ↦ y ^ deg + ∑ (c, r) ∈ terms, c * y ^ r + constTerm`,
represented by its leading exponent `deg`, constant term `constTerm`, and non-constant
`(coefficient, exponent)` pairs `terms`. -/
@[ext]
structure GenMonicPoly where
  /-- The leading exponent of the monic leading term. -/
  deg : ℝ
  /-- The constant term `c₀`. -/
  constTerm : ℝ
  /-- The non-constant intermediate `(coefficient, exponent)` pairs `(cᵢ, rᵢ)`. -/
  terms : List (ℝ × ℝ)

namespace GenMonicPoly

/-- A generalized monic polynomial is canonical when its leading exponent is positive and every
intermediate term exponent lies strictly between `0` and `deg`. -/
def IsCanonical (p : GenMonicPoly) : Prop :=
  0 < p.deg ∧ ∀ t ∈ p.terms, 0 < t.2 ∧ t.2 < p.deg

/-- Definitional equality for `GenMonicPoly.IsCanonical`. -/
theorem isCanonical_def (p : GenMonicPoly) :
    p.IsCanonical = (0 < p.deg ∧ ∀ t ∈ p.terms, 0 < t.2 ∧ t.2 < p.deg) :=
  rfl

/-- Characterization of `GenMonicPoly.IsCanonical`. -/
@[simp, grind =]
theorem isCanonical_iff (p : GenMonicPoly) :
    p.IsCanonical ↔ 0 < p.deg ∧ ∀ t ∈ p.terms, 0 < t.2 ∧ t.2 < p.deg :=
  Iff.rfl

/-- Evaluates a generalized monic polynomial `p` at `y : ℝ` as
`y ^ p.deg + (p.terms.map fun t ↦ t.1 * y ^ t.2).sum + p.constTerm`. -/
noncomputable def eval (p : GenMonicPoly) (y : ℝ) : ℝ :=
  y ^ p.deg + (p.terms.map fun t ↦ t.1 * y ^ t.2).sum + p.constTerm

/-- Explicit evaluation formula for `GenMonicPoly.eval`. -/
theorem eval_def (p : GenMonicPoly) (y : ℝ) :
    p.eval y = y ^ p.deg + (p.terms.map fun t ↦ t.1 * y ^ t.2).sum + p.constTerm :=
  rfl

/-- Evaluation of a `GenMonicPoly` built directly from its constructor fields. -/
@[simp, grind =]
theorem eval_mk (deg constTerm : ℝ) (terms : List (ℝ × ℝ)) (y : ℝ) :
    (⟨deg, constTerm, terms⟩ : GenMonicPoly).eval y =
      y ^ deg + (terms.map fun t ↦ t.1 * y ^ t.2).sum + constTerm :=
  rfl

/-- Converts a polynomial `P : ℤ[X]` into a `GenMonicPoly` with leading degree `(P.natDegree : ℝ)`,
constant term `(P.coeff 0 : ℝ)`, and intermediate terms for degrees `1 ≤ k < P.natDegree`. When
`P.Monic` and `0 < P.natDegree`, it is canonical and agrees with
`(P.map (Int.castRingHom ℝ)).eval y` for all `y : ℝ` (in particular for `0 < y`). -/
def ofMonic (P : ℤ[X]) : GenMonicPoly where
  deg := (P.natDegree : ℝ)
  constTerm := (P.coeff 0 : ℝ)
  terms := (List.range (P.natDegree - 1)).map fun i ↦
    ((P.coeff (i + 1) : ℝ), ((i + 1 : ℕ) : ℝ))

/-- Explicit constructor formula for `GenMonicPoly.ofMonic`. -/
theorem ofMonic_def (P : ℤ[X]) :
    ofMonic P =
      ⟨(P.natDegree : ℝ), (P.coeff 0 : ℝ),
        (List.range (P.natDegree - 1)).map fun i ↦
          ((P.coeff (i + 1) : ℝ), ((i + 1 : ℕ) : ℝ))⟩ :=
  rfl

/-- The leading exponent of `ofMonic P` equals `(P.natDegree : ℝ)`. -/
@[simp, grind =]
theorem ofMonic_deg (P : ℤ[X]) : (ofMonic P).deg = (P.natDegree : ℝ) :=
  rfl

/-- The constant term of `ofMonic P` equals `(P.coeff 0 : ℝ)`. -/
@[simp, grind =]
theorem ofMonic_constTerm (P : ℤ[X]) : (ofMonic P).constTerm = (P.coeff 0 : ℝ) :=
  rfl

/-- The intermediate term list of `ofMonic P`. -/
@[simp, grind =]
theorem ofMonic_terms (P : ℤ[X]) :
    (ofMonic P).terms =
      (List.range (P.natDegree - 1)).map fun i ↦
        ((P.coeff (i + 1) : ℝ), ((i + 1 : ℕ) : ℝ)) :=
  rfl

/-- For any `P : ℤ[X]` with `0 < P.natDegree`, `GenMonicPoly.ofMonic P` is canonical. -/
theorem isCanonical_ofMonic {P : ℤ[X]} (hdeg : 0 < P.natDegree) : (ofMonic P).IsCanonical := by
  rw [isCanonical_iff, ofMonic_deg, ofMonic_terms]
  refine ⟨Nat.cast_pos.mpr hdeg, fun t ht ↦ ?_⟩
  simp only [List.mem_map, List.mem_range] at ht
  obtain ⟨i, hi, rfl⟩ := ht
  dsimp only
  exact ⟨by positivity, by exact_mod_cast (by omega : i + 1 < P.natDegree)⟩

private lemma sum_map_list_range (m : ℕ) (f : ℕ → ℝ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

/-- For a monic integer polynomial `P : ℤ[X]` with `0 < P.natDegree`, evaluating
`GenMonicPoly.ofMonic P` at any `y : ℝ` (in particular `0 < y`) agrees with
`(P.map (Int.castRingHom ℝ)).eval y`. -/
theorem eval_ofMonic {P : ℤ[X]} (hP : P.Monic) (hdeg : 0 < P.natDegree) (y : ℝ) :
    (ofMonic P).eval y = (P.map (Int.castRingHom ℝ)).eval y := by
  rw [eval_def, ofMonic_deg, ofMonic_constTerm, ofMonic_terms, List.map_map]
  have hlist :
      ((List.range (P.natDegree - 1)).map
          ((fun t : ℝ × ℝ ↦ t.1 * y ^ t.2) ∘
            fun i : ℕ ↦ ((P.coeff (i + 1) : ℝ), ((i + 1 : ℕ) : ℝ)))).sum =
        ∑ i ∈ Finset.range (P.natDegree - 1), (P.coeff (i + 1) : ℝ) * y ^ (i + 1) := by
    rw [sum_map_list_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Function.comp_apply, Real.rpow_natCast]
  rw [hlist, Real.rpow_natCast]
  let Q : ℝ[X] := P.map (Int.castRingHom ℝ)
  have hQ_deg : Q.natDegree = P.natDegree := hP.natDegree_map (Int.castRingHom ℝ)
  have hQ_eval : Q.eval y = ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k : ℝ) * y ^ k := by
    rw [eval_eq_sum_range' (hQ_deg ▸ Nat.lt_succ_self P.natDegree), hQ_deg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Q]
  rw [show (P.map (Int.castRingHom ℝ)).eval y = Q.eval y from rfl, hQ_eval,
    Finset.sum_range_succ, hP.coeff_natDegree, Int.cast_one, one_mul]
  have hrange :
      Finset.range P.natDegree = Finset.range ((P.natDegree - 1) + 1) :=
    congrArg Finset.range (Nat.sub_add_cancel hdeg).symm
  rw [hrange, Finset.sum_range_succ', pow_zero, mul_one]
  ring

private lemma tendsto_list_sum_rpow_sub_deg (d : ℝ) (l : List (ℝ × ℝ))
    (hl : ∀ t ∈ l, t.2 < d) :
    Tendsto (fun y : ℝ ↦ (l.map fun t ↦ t.1 * y ^ (t.2 - d)).sum) atTop (𝓝 0) := by
  induction l with
  | nil => simp
  | cons a ts ih =>
    have ha : a.2 < d := hl a (by simp)
    have hts : ∀ t ∈ ts, t.2 < d := fun t ht ↦ hl t (by simp [ht])
    have hpow : Tendsto (fun y : ℝ ↦ y ^ (a.2 - d)) atTop (𝓝 0) := by
      have hneg : a.2 - d = -(d - a.2) := by ring
      simpa only [hneg] using tendsto_rpow_neg_atTop (sub_pos.mpr ha)
    have hhead : Tendsto (fun y : ℝ ↦ a.1 * y ^ (a.2 - d)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := a.1)).mul hpow
    simpa only [List.map_cons, List.sum_cons, add_zero] using hhead.add (ih hts)

private lemma sum_map_mul_rpow_div (l : List (ℝ × ℝ)) {y d : ℝ} (hy : 0 < y) :
    (l.map fun t ↦ t.1 * y ^ t.2).sum / y ^ d = (l.map fun t ↦ t.1 * y ^ (t.2 - d)).sum := by
  induction l with
  | nil => simp
  | cons a ts ih =>
    simp only [List.map_cons, List.sum_cons, add_div, ih, mul_div_assoc, Real.rpow_sub hy]

/-- For a canonical generalized monic polynomial `p`, `p.eval y / y ^ p.deg` converges to `1` as
`y → +∞`. -/
theorem tendsto_eval_div_rpow_deg (p : GenMonicPoly) (hp : p.IsCanonical) :
    Tendsto (fun y : ℝ ↦ p.eval y / y ^ p.deg) atTop (𝓝 1) := by
  have hterms := tendsto_list_sum_rpow_sub_deg p.deg p.terms fun t ht ↦ (hp.2 t ht).2
  have hconst : Tendsto (fun y : ℝ ↦ p.constTerm * y ^ (-p.deg)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := p.constTerm)).mul (tendsto_rpow_neg_atTop hp.1)
  have hsum :
      Tendsto
        (fun y : ℝ ↦
          1 + (p.terms.map fun t ↦ t.1 * y ^ (t.2 - p.deg)).sum + p.constTerm * y ^ (-p.deg))
        atTop (𝓝 1) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).add hterms).add hconst
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hpow_ne : y ^ p.deg ≠ 0 := (Real.rpow_pos_of_pos hy p.deg).ne'
  rw [eval_def, add_div, add_div, div_self hpow_ne, sum_map_mul_rpow_div p.terms hy,
    div_eq_mul_inv, ← Real.rpow_neg hy.le]

/-- Every canonical generalized monic polynomial diverges to `+∞` as `y → +∞`. -/
theorem tendsto_eval_atTop (p : GenMonicPoly) (hp : p.IsCanonical) :
    Tendsto p.eval atTop atTop := by
  have hmul :
      Tendsto (fun y : ℝ ↦ (p.eval y / y ^ p.deg) * y ^ p.deg) atTop atTop :=
    Filter.Tendsto.pos_mul_atTop zero_lt_one (tendsto_eval_div_rpow_deg p hp)
      (tendsto_rpow_atTop hp.1)
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hpow_ne : y ^ p.deg ≠ 0 := (Real.rpow_pos_of_pos hy p.deg).ne'
  exact div_mul_cancel₀ (p.eval y) hpow_ne

/-- Every canonical generalized monic polynomial is eventually strictly positive. -/
theorem exists_pos (p : GenMonicPoly) (hp : p.IsCanonical) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ < y → 0 < p.eval y := by
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.mp ((tendsto_eval_atTop p hp).eventually_gt_atTop 0)
  exact ⟨y₀, fun y hy ↦ hy₀ y hy.le⟩

/-- If `f` and `g` are canonical generalized monic polynomials with `g.deg < f.deg`, then
`y ↦ f.eval y - g.eval y` diverges to `+∞` as `y → +∞`. -/
theorem tendsto_sub_eval_atTop {f g : GenMonicPoly} (hf : f.IsCanonical) (hg : g.IsCanonical)
    (hdeg : g.deg < f.deg) :
    Tendsto (fun y : ℝ ↦ f.eval y - g.eval y) atTop atTop := by
  have hsub_deg : Tendsto (fun y : ℝ ↦ y ^ (g.deg - f.deg)) atTop (𝓝 0) := by
    have hneg : g.deg - f.deg = -(f.deg - g.deg) := by ring
    simpa only [hneg] using tendsto_rpow_neg_atTop (sub_pos.mpr hdeg)
  have hratio :
      Tendsto (fun y : ℝ ↦ f.eval y / y ^ f.deg - (g.eval y / y ^ g.deg) * y ^ (g.deg - f.deg))
        atTop (𝓝 1) := by
    simpa only [one_mul, sub_zero, mul_zero] using
      (tendsto_eval_div_rpow_deg f hf).sub ((tendsto_eval_div_rpow_deg g hg).mul hsub_deg)
  have hmul :
      Tendsto
        (fun y : ℝ ↦
          (f.eval y / y ^ f.deg - (g.eval y / y ^ g.deg) * y ^ (g.deg - f.deg)) * y ^ f.deg)
        atTop atTop :=
    Filter.Tendsto.pos_mul_atTop zero_lt_one hratio (tendsto_rpow_atTop hf.1)
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hf_ne : y ^ f.deg ≠ 0 := (Real.rpow_pos_of_pos hy f.deg).ne'
  have hg_ne : y ^ g.deg ≠ 0 := (Real.rpow_pos_of_pos hy g.deg).ne'
  rw [sub_mul, div_mul_cancel₀ _ hf_ne, Real.rpow_sub hy]
  field_simp [hg_ne, hf_ne]

/-- **Comparison lemma for generalized monic polynomials (`LemmaGeneralizedPolynomials`):** if
`f` and `g` are canonical generalized monic polynomials with `g.deg < f.deg`, then there exists
`y₀ : ℝ` such that `g.eval y < f.eval y` and `0 < g.eval y` for all `y > y₀`. -/
theorem exists_lt_and_pos {f g : GenMonicPoly} (hf : f.IsCanonical) (hg : g.IsCanonical)
    (hdeg : g.deg < f.deg) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ < y → g.eval y < f.eval y ∧ 0 < g.eval y := by
  have hev :=
    ((tendsto_sub_eval_atTop hf hg hdeg).eventually_gt_atTop 0).and
      ((tendsto_eval_atTop g hg).eventually_gt_atTop 0)
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.mp hev
  refine ⟨y₀, fun y hy ↦ ?_⟩
  obtain ⟨hdiff, hgpos⟩ := hy₀ y hy.le
  exact ⟨sub_pos.mp hdiff, hgpos⟩

end GenMonicPoly

/-- Comparison between an integer monic polynomial `P : ℤ[X]` and a canonical generalized monic
polynomial `g` of strictly smaller degree `g.deg < (P.natDegree : ℝ)`: there exists `y₀ : ℝ` such
that `g.eval y < (P.map (Int.castRingHom ℝ)).eval y` and `0 < g.eval y` for all `y > y₀`. -/
theorem exists_eval_gt_genMonicPoly_of_monic {P : ℤ[X]} (hP : P.Monic) {g : GenMonicPoly}
    (hg : g.IsCanonical) (hdeg : g.deg < (P.natDegree : ℝ)) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ < y → g.eval y < (P.map (Int.castRingHom ℝ)).eval y ∧ 0 < g.eval y := by
  have hPdeg : 0 < P.natDegree := Nat.cast_pos.mp (hg.1.trans hdeg)
  obtain ⟨y₀, hy₀⟩ :=
    GenMonicPoly.exists_lt_and_pos (GenMonicPoly.isCanonical_ofMonic hPdeg) hg hdeg
  refine ⟨y₀, fun y hy ↦ ?_⟩
  simpa only [GenMonicPoly.eval_ofMonic hP hPdeg y] using hy₀ y hy

end GeneralizedPolynomials

section Witnesses

private def fibNat : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fibNat (n + 1) + fibNat n

/-- Non-vacuity witness: the Fibonacci recurrence polynomial `X ^ 2 - X - 1` yields a canonical
generalized monic polynomial dominating `Y ^ (4 / 3) + Y ^ (2 / 3) + Y ^ (1 / 3)`, and the
explicit Fibonacci bound `|F n| < 5 ^ (n + 1)` holds for all `n : ℕ`. -/
example :
    (GenMonicPoly.ofMonic (recurrencePoly 2 ![-1, -1])).IsCanonical ∧
      (∃ y₀ : ℝ, ∀ y : ℝ, y₀ < y →
        (⟨4 / 3, 0, [(1, 2 / 3), (1, 1 / 3)]⟩ : GenMonicPoly).eval y <
          ((recurrencePoly 2 ![-1, -1]).map (Int.castRingHom ℝ)).eval y ∧
          0 < (⟨4 / 3, 0, [(1, 2 / 3), (1, 1 / 3)]⟩ : GenMonicPoly).eval y) ∧
      (∀ n : ℕ, |(fibNat n : ℤ)| < (5 : ℤ) ^ (n + 1)) := by
  have hdeg : (recurrencePoly 2 ![-1, -1] : ℤ[X]).natDegree = 2 :=
    natDegree_recurrencePoly 2 ![-1, -1]
  have hcan_poly : (GenMonicPoly.ofMonic (recurrencePoly 2 ![-1, -1])).IsCanonical :=
    GenMonicPoly.isCanonical_ofMonic (by omega)
  let g : GenMonicPoly := ⟨4 / 3, 0, [(1, 2 / 3), (1, 1 / 3)]⟩
  have hcan_g : g.IsCanonical := by
    rw [GenMonicPoly.isCanonical_iff]
    refine ⟨by norm_num, fun t ht ↦ ?_⟩
    simp only [g, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> norm_num
  have hdom : g.deg < ((recurrencePoly 2 ![-1, -1] : ℤ[X]).natDegree : ℝ) := by
    rw [hdeg]
    dsimp [g]
    norm_num
  have hrec : IsHomogRecurrence 2 ![-1, -1] (fun n ↦ (fibNat n : ℤ)) := by
    intro n
    simp [fibNat, Fin.sum_univ_two]
    ring
  have hα : (2 : ℤ) * ∑ j : Fin 2, |(![(-1 : ℤ), -1] j)| < 5 := by
    simp [Fin.sum_univ_two]
  have hinit : ∀ j : Fin 2, |(fibNat (j : ℕ) : ℤ)| < (5 : ℤ) ^ ((j : ℕ) + 1) := by
    intro j
    fin_cases j <;> simp [fibNat]
  refine ⟨hcan_poly,
    exists_eval_gt_genMonicPoly_of_monic (monic_recurrencePoly 2 ![-1, -1]) hcan_g hdom,
    fun n ↦ abs_lt_pow_succ_of_bound hrec hα hinit n⟩

end Witnesses

end Papers.arxiv_2406_06436

end
