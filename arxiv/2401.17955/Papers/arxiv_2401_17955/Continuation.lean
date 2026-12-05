module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Borisov, "Locally Integer Polynomial Functions", arXiv:2401.17955,
https://arxiv.org/abs/2401.17955v1. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2401_17955/README.md. -/

public import PaperLib.RingTheory.Polynomial.IntValued
public import Papers.arxiv_2401_17955.Defs

import Mathlib.RingTheory.Int.Basic

/-!
# Locally Integer Polynomial Functions: LIP Continuation and Exchange Formula

This module formalizes the first part of Section 4 of Alexander Borisov,
*Locally Integer Polynomial Functions* (`arXiv:2401.17955`, lines 313–363 and 379–390): LIP
continuations along subset inclusions, uniqueness of LIP continuations, the triangular-number
obstruction on `{-1, 0, 1}`, the Lagrange exchange formula, and the counterexample and repaired
two-point LIP continuation obstruction theorem.

## Main declarations

* `Papers.arxiv_2401_17955.IsLIPContinuation`,
  `Papers.arxiv_2401_17955.IsLIPContinuation.unique`: LIP continuations along `U ⊆ V` and their
  uniqueness when `U` is infinite.
* `Papers.arxiv_2401_17955.triangularFun`,
  `Papers.arxiv_2401_17955.interpPoly_triangularFun_neg_one_zero`,
  `Papers.arxiv_2401_17955.interpPoly_triangularFun_zero_one`,
  `Papers.arxiv_2401_17955.interpPoly_triangularFun_not_mem_range_intCast`: triangular-number
  obstruction on `{-1, 0, 1}`.
* `Papers.arxiv_2401_17955.interpPoly_insert_sub_interpPoly_insert`,
  `Papers.arxiv_2401_17955.interpPolyOn_insert_sub_interpPolyOn_insert`: the Lagrange exchange
  formula on `ℤ` and on subsets `U : Set ℤ`.
* `Papers.arxiv_2401_17955.theorem_eight_literal_counterexample`,
  `Papers.arxiv_2401_17955.two_le_natAbs_sub_of_interpPoly_not_mem_range`,
  `Papers.arxiv_2401_17955.exists_lip_continuation_pair_of_interpPoly_not_mem_range`,
* `Papers.arxiv_2401_17955.two_le_natAbs_sub_of_intValuedInt`,
  `Papers.arxiv_2401_17955.exists_lip_continuation_pair_of_intValuedInt`,
  `Papers.arxiv_2401_17955.exists_intValuedInt_repaired_theorem_eight_witness`,
  `Papers.arxiv_2401_17955.not_isLIP_of_extends_pair`: counterexample to the literal formulation
  and repaired two-point continuation obstruction theorem with standing-hypothesis witness.

## Source correspondence

All references are to Section 4 of `main.tex` (lines 313–390):

* Definition 4 (lines 317–319) -> `IsLIPContinuation`, `isLIPContinuation_def`,
  `isLIPContinuation_iff`.
* Remark 5 (lines 321–322) -> `IsLIPContinuation.unique`.
* Example 2 (lines 329–330) -> `triangularFun`, `interpPoly_triangularFun_neg_one_zero`,
  `interpPoly_triangularFun_zero_one`, `interpPoly_triangularFun_triple`,
  `interpPoly_triangularFun_not_mem_range_intCast`.
* Theorem 8 (lines 332–363) -> `theorem_eight_literal_counterexample`,
  `two_le_natAbs_sub_of_interpPoly_not_mem_range`,
  `exists_lip_continuation_pair_of_interpPoly_not_mem_range`,
  `two_le_natAbs_sub_of_intValuedInt`, `exists_lip_continuation_pair_of_intValuedInt`,
  `exists_intValuedInt_repaired_theorem_eight_witness`, `not_isLIP_of_extends_pair`.
* Lemma 6 (lines 381–389) -> `interpPoly_insert_sub_interpPoly_insert`,
  `interpPolyOn_insert_sub_interpPolyOn_insert`.

## Formalization Notes

In `arXiv:2401.17955v1`, Section 4, Theorem 8 (lines 332–337) prints `f(x) \in \mathbb{Z}[x]`
rather than `f(x) \in \mathrm{Int}(\mathbb{Z}) \subseteq \mathbb{Q}[x]` and omits the
hypothesis `f_{X \sqcup \{a,b\}} \notin \mathbb{Z}[x]` used in the proof (line 348). Without
`f_{X \sqcup \{a,b\}} \notin \mathbb{Z}[x]`, the integer-valued non-integer polynomial
`p(x) = \binom{x}{2}(x - 2) ∈ Polynomial.intValuedInt` on `X = {2}`, `a = 0`, `b = 1`
satisfies all literal hypotheses (agreeing with `0 ∈ ℤ[x]` on `{0, 2}` and `{1, 2}`) while
`|a - b| = 1 < 2` (`theorem_eight_literal_counterexample`). Adding
`interpPoly f (insert a (insert b X)) ∉ Set.range (Polynomial.map (Int.castRingHom ℚ))` restores
both conclusions (`two_le_natAbs_sub_of_interpPoly_not_mem_range`,
`exists_lip_continuation_pair_of_interpPoly_not_mem_range`, `two_le_natAbs_sub_of_intValuedInt`,
and `exists_lip_continuation_pair_of_intValuedInt`).
-/

@[expose] public section

namespace Papers.arxiv_2401_17955

open Polynomial

/-! ### LIP continuation and uniqueness -/

/-- A locally integer polynomial function `g : LIP V` is a **LIP continuation** of `f : LIP U` along
`hUV : U ⊆ V` if restricting `g` to `U` yields `f`. -/
def IsLIPContinuation {U V : Set ℤ} (hUV : U ⊆ V) (f : LIP U) (g : LIP V) : Prop :=
  restrict hUV g = f

/-- Definitional unfolding of `IsLIPContinuation`. -/
theorem isLIPContinuation_def {U V : Set ℤ} (hUV : U ⊆ V) (f : LIP U) (g : LIP V) :
    IsLIPContinuation hUV f g = (restrict hUV g = f) :=
  rfl

/-- Characterization of `IsLIPContinuation`. -/
@[simp, grind =]
theorem isLIPContinuation_iff {U V : Set ℤ} {hUV : U ⊆ V} {f : LIP U} {g : LIP V} :
    IsLIPContinuation hUV f g ↔ restrict hUV g = f :=
  Iff.rfl

/-- Evaluating a LIP continuation `g : LIP V` of `f : LIP U` at `x : U` gives `(f : U → ℤ) x`. -/
theorem IsLIPContinuation.coe_apply {U V : Set ℤ} {hUV : U ⊆ V} {f : LIP U} {g : LIP V}
    (h : IsLIPContinuation hUV f g) (x : U) :
    (g : V → ℤ) (Set.inclusion hUV x) = (f : U → ℤ) x := by
  have hx := congrArg (fun k : LIP U ↦ (k : U → ℤ) x) h
  simpa using hx

/-- When `U : Set ℤ` is infinite and `U ⊆ V`, a LIP continuation of `f : LIP U` to `V` is unique
if it exists. -/
theorem IsLIPContinuation.unique {U V : Set ℤ} (hU : U.Infinite) (hUV : U ⊆ V)
    {f : LIP U} {g₁ g₂ : LIP V} (h₁ : IsLIPContinuation hUV f g₁)
    (h₂ : IsLIPContinuation hUV f g₂) : g₁ = g₂ :=
  restrict_injective hU hUV (h₁.trans h₂.symm)

/-! ### Triangular-number example on `{-1, 0, 1}` -/

/-- The triangular-number function `x ↦ x * (x + 1) / 2` on `ℤ`. -/
def triangularFun (x : ℤ) : ℤ :=
  x * (x + 1) / 2

/-- Definitional unfolding of `triangularFun`. -/
theorem triangularFun_def (x : ℤ) : triangularFun x = x * (x + 1) / 2 :=
  rfl

/-- Exact division identity `2 * triangularFun x = x * (x + 1)`. -/
theorem two_mul_triangularFun (x : ℤ) : 2 * triangularFun x = x * (x + 1) := by
  rw [triangularFun_def]
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmul : (k + k) * (k + k + 1) = (k * (2 * k + 1)) * 2 := by ring
    rw [hmul, Int.mul_ediv_cancel _ (by decide)]; ring
  · have hmul : (2 * k + 1) * (2 * k + 1 + 1) = ((2 * k + 1) * (k + 1)) * 2 := by ring
    rw [hmul, Int.mul_ediv_cancel _ (by decide)]; ring

/-- On `{-1, 0}`, `triangularFun` is interpolated by the zero polynomial. -/
theorem interpPoly_triangularFun_neg_one_zero : interpPoly triangularFun {-1, 0} = 0 := by
  symm
  refine eq_interpPoly_of_degree_lt_of_eval_eq ?_ fun x hx ↦ ?_
  · rw [Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [triangularFun_def]

/-- On `{0, 1}`, `triangularFun` is interpolated by `Polynomial.X`. -/
theorem interpPoly_triangularFun_zero_one :
    interpPoly triangularFun {0, 1} = Polynomial.X := by
  symm
  refine eq_interpPoly_of_degree_lt_of_eval_eq ?_ fun x hx ↦ ?_
  · rw [Polynomial.degree_X, Finset.card_pair (by decide)]
    exact WithBot.coe_lt_coe.mpr (by decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [triangularFun_def]

/-- On `{-1, 0, 1}`, `triangularFun` is interpolated by `(1 / 2 : ℚ) • (X * (X + 1))`. -/
theorem interpPoly_triangularFun_triple :
    interpPoly triangularFun {-1, 0, 1} = (1 / 2 : ℚ) • (Polynomial.X * (Polynomial.X + 1)) := by
  symm
  refine eq_interpPoly_of_degree_lt_of_eval_eq ?_ fun x hx ↦ ?_
  · have hdeg : ((1 / 2 : ℚ) • (Polynomial.X * (Polynomial.X + 1) : Polynomial ℚ)).degree ≤ 2 := by
      refine (Polynomial.degree_smul_le _ _).trans ((Polynomial.degree_mul_le _ _).trans ?_)
      rw [Polynomial.degree_X]
      have hdeg1 : (Polynomial.X + (1 : Polynomial ℚ)).degree ≤ 1 := by
        refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
        · rw [Polynomial.degree_X]
        · exact Polynomial.degree_one_le.trans (WithBot.coe_le_coe.mpr zero_le_one)
      calc
        (1 : WithBot ℕ) + (Polynomial.X + (1 : Polynomial ℚ)).degree ≤ 1 + 1 :=
          add_le_add_right hdeg1 1
        _ = 2 := by norm_num
    rw [show ({-1, 0, 1} : Finset ℤ).card = 3 by decide]
    exact lt_of_le_of_lt hdeg (WithBot.coe_lt_coe.mpr (by decide))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num [triangularFun_def]

/-- On `{-1, 0, 1}`, the Lagrange interpolant of `triangularFun` does not have integer
coefficients. -/
theorem interpPoly_triangularFun_not_mem_range_intCast :
    interpPoly triangularFun {-1, 0, 1} ∉ Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
  rw [interpPoly_triangularFun_triple]
  rintro ⟨q, hq⟩
  have hc : (q.coeff 2 : ℚ) = 1 / 2 := by
    have h := congrArg (fun p : Polynomial ℚ ↦ p.coeff 2) hq
    simpa [mul_add, Polynomial.coeff_X] using h
  have h1 : (2 : ℚ) * (q.coeff 2 : ℚ) = 1 := by linarith
  have h2 : (2 : ℤ) * q.coeff 2 = 1 := by exact_mod_cast h1
  omega

/-! ### Exchange formula -/

private lemma monic_prod_X_sub_C {R : Type*} [CommRing R] {ι : Type*}
    (X : Finset ι) (v : ι → R) :
    (∏ z ∈ X, (Polynomial.X - Polynomial.C (v z))).Monic :=
  Polynomial.monic_prod_of_monic X (fun z ↦ Polynomial.X - Polynomial.C (v z))
    fun z _ ↦ Polynomial.monic_X_sub_C (v z)

private lemma natDegree_prod_X_sub_C {R : Type*} [CommRing R] [Nontrivial R] {ι : Type*}
    (X : Finset ι) (v : ι → R) :
    (∏ z ∈ X, (Polynomial.X - Polynomial.C (v z))).natDegree = X.card := by
  simp [Polynomial.natDegree_prod_of_monic (h := fun z _ ↦ Polynomial.monic_X_sub_C (v z))]

private lemma coeff_card_prod_X_sub_C {R : Type*} [CommRing R] [Nontrivial R] {ι : Type*}
    (X : Finset ι) (v : ι → R) :
    (∏ z ∈ X, (Polynomial.X - Polynomial.C (v z))).coeff X.card = 1 := by
  rw [← natDegree_prod_X_sub_C X v, ← Polynomial.leadingCoeff,
    (monic_prod_X_sub_C X v).leadingCoeff]

private lemma prod_X_sub_C_mem_range_intCast (X : Finset ℤ) :
    (∏ z ∈ X, (Polynomial.X - Polynomial.C (z : ℚ))) ∈
      Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
  refine ⟨∏ z ∈ X, (Polynomial.X - Polynomial.C z), ?_⟩
  simp [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X]

private lemma mem_range_intCast_of_C_mul_prod_mem_range_intCast {X : Finset ℤ} {c : ℚ}
    (h : Polynomial.C c * ∏ z ∈ X, (Polynomial.X - Polynomial.C (z : ℚ)) ∈
      Set.range (Polynomial.map (Int.castRingHom ℚ))) :
    c ∈ Set.range (Int.cast : ℤ → ℚ) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q.coeff X.card, ?_⟩
  have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff X.card) hq
  simp only [Polynomial.coeff_C_mul, coeff_card_prod_X_sub_C, mul_one,
    Polynomial.coeff_map, Int.coe_castRingHom] at hc
  exact hc

private lemma C_mem_range_intCast_of_mem_range {c : ℚ} (hc : c ∈ Set.range (Int.cast : ℤ → ℚ)) :
    Polynomial.C c ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
  obtain ⟨n, rfl⟩ := hc
  exact ⟨Polynomial.C n, by simp⟩

private lemma add_mem_range_intCast {p q : Polynomial ℚ}
    (hp : p ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hq : q ∈ Set.range (Polynomial.map (Int.castRingHom ℚ))) :
    p + q ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
  obtain ⟨p₀, rfl⟩ := hp
  obtain ⟨q₀, rfl⟩ := hq
  exact ⟨p₀ + q₀, Polynomial.map_add _⟩

private lemma sub_mem_range_intCast {p q : Polynomial ℚ}
    (hp : p ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hq : q ∈ Set.range (Polynomial.map (Int.castRingHom ℚ))) :
    p - q ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
  obtain ⟨p₀, rfl⟩ := hp
  obtain ⟨q₀, rfl⟩ := hq
  exact ⟨p₀ - q₀, Polynomial.map_sub _⟩

private lemma mul_mem_range_intCast {p q : Polynomial ℚ}
    (hp : p ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hq : q ∈ Set.range (Polynomial.map (Int.castRingHom ℚ))) :
    p * q ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
  obtain ⟨p₀, rfl⟩ := hp
  obtain ⟨q₀, rfl⟩ := hq
  exact ⟨p₀ * q₀, Polynomial.map_mul _⟩

private lemma sub_eq_C_mul_sub_mul_of_insert_eq {P Pa Pb M : Polynomial ℚ} {a b c : ℚ}
    (h1 : P = Pb + Polynomial.C c * ((Polynomial.X - Polynomial.C b) * M))
    (h2 : P = Pa + Polynomial.C c * ((Polynomial.X - Polynomial.C a) * M)) :
    Pa - Pb = Polynomial.C (c * (a - b)) * M := by
  have hdiff :
      (Pb + Polynomial.C c * ((Polynomial.X - Polynomial.C b) * M)) -
        (Pa + Polynomial.C c * ((Polynomial.X - Polynomial.C a) * M)) = 0 := by
    rw [← h1, ← h2, sub_self]
  have hlin : (Polynomial.X - Polynomial.C b) - (Polynomial.X - Polynomial.C a) =
      Polynomial.C (a - b) := by
    rw [map_sub]; ring
  calc
    Pa - Pb = Polynomial.C c *
        (((Polynomial.X - Polynomial.C b) - (Polynomial.X - Polynomial.C a)) * M) := by
      have hr : (Pa - Pb) - Polynomial.C c *
          (((Polynomial.X - Polynomial.C b) - (Polynomial.X - Polynomial.C a)) * M) =
          -((Pb + Polynomial.C c * ((Polynomial.X - Polynomial.C b) * M)) -
            (Pa + Polynomial.C c * ((Polynomial.X - Polynomial.C a) * M))) := by ring
      rw [hdiff, neg_zero] at hr
      exact sub_eq_zero.mp hr
    _ = Polynomial.C (c * (a - b)) * M := by rw [hlin, map_mul]; ring

/-- **Exchange Formula**: for `a, b ∉ X` with `a ≠ b`, the difference between the Lagrange
interpolants of `f : ℤ → ℤ` on `insert a X` and `insert b X` equals
`C (c * (a - b)) * ∏ z ∈ X, (X - C z)`, where `c` is the coefficient of `X ^ (X.card + 1)` in
`interpPoly f (insert a (insert b X))`. -/
theorem interpPoly_insert_sub_interpPoly_insert (f : ℤ → ℤ) {X : Finset ℤ} {a b : ℤ}
    (ha : a ∉ X) (hb : b ∉ X) (hab : a ≠ b) :
    interpPoly f (insert a X) - interpPoly f (insert b X) =
      Polynomial.C ((interpPoly f (insert a (insert b X))).coeff (X.card + 1) *
        ((a : ℚ) - (b : ℚ))) * ∏ z ∈ X, (Polynomial.X - Polynomial.C (z : ℚ)) := by
  have h1 := interpPoly_insert_eq f (a := a) (X := insert b X) (by simp [ha, hab])
  have h2 := interpPoly_insert_eq f (a := b) (X := insert a X) (by simp [hb, hab.symm])
  rw [Finset.insert_comm b a X] at h2
  rw [Finset.card_insert_of_notMem hb, Finset.prod_insert hb] at h1
  rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha] at h2
  exact sub_eq_C_mul_sub_mul_of_insert_eq h1 h2

/-- Subtype-domain **Exchange Formula** for `interpPolyOn` on `U : Set ℤ`. -/
theorem interpPolyOn_insert_sub_interpPolyOn_insert {U : Set ℤ} (f : U → ℤ) {X : Finset U}
    {a b : U} (ha : a ∉ X) (hb : b ∉ X) (hab : a ≠ b) :
    interpPolyOn f (insert a X) - interpPolyOn f (insert b X) =
      Polynomial.C ((interpPolyOn f (insert a (insert b X))).coeff (X.card + 1) *
        (((a : ℤ) : ℚ) - ((b : ℤ) : ℚ))) *
        ∏ z ∈ X, (Polynomial.X - Polynomial.C ((z : ℤ) : ℚ)) := by
  have h1 := interpPolyOn_insert_eq f (a := a) (X := insert b X) (by simp [ha, hab])
  have h2 := interpPolyOn_insert_eq f (a := b) (X := insert a X) (by simp [hb, hab.symm])
  rw [Finset.insert_comm b a X] at h2
  rw [Finset.card_insert_of_notMem hb, Finset.prod_insert hb] at h1
  rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha] at h2
  exact sub_eq_C_mul_sub_mul_of_insert_eq h1 h2

/-! ### Obstructions to simultaneous LIP continuation and Example 3 -/

/-- Counterexample to the literal formulation of Theorem 8 in `arXiv:2401.17955v1`
(lines 332–337): the integer-valued non-integer polynomial
`p(x) = \binom{x}{2}(x - 2) ∈ Polynomial.intValuedInt` on `X = {2}`, `a = 0`, `b = 1` agrees
with the integer polynomial `0` on `insert 0 X = {0, 2}` and `insert 1 X = {1, 2}`, yet
`|0 - 1| = 1 < 2` because its interpolant on `{0, 1, 2}` is `0 ∈ ℤ[x]`. -/
theorem theorem_eight_literal_counterexample :
    ∃ (p : Polynomial.intValuedInt) (X : Finset ℤ) (a b : ℤ),
      X.Nonempty ∧
      a ∉ X ∧
      b ∉ X ∧
      a ≠ b ∧
      (p : Polynomial ℚ) ∉ Set.range (Polynomial.map (Int.castRingHom ℚ)) ∧
      (let f : ℤ → ℤ := fun x ↦ Polynomial.intValuedEvalAlgHom Int.cast_injective x p
      interpPoly f (insert a X) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) ∧
      interpPoly f (insert b X) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ))) ∧
      (∃ pa : Polynomial ℤ, ∀ x ∈ insert a X,
        (pa.map (Int.castRingHom ℚ)).eval (x : ℚ) = (p : Polynomial ℚ).eval (x : ℚ)) ∧
      (∃ pb : Polynomial ℤ, ∀ x ∈ insert b X,
        (pb.map (Int.castRingHom ℚ)).eval (x : ℚ) = (p : Polynomial ℚ).eval (x : ℚ)) ∧
      (a - b).natAbs < 2 := by
  have hp_mem :
      Ring.choose (Polynomial.X : ℚ[X]) 2 * (Polynomial.X - Polynomial.C 2) ∈
        Polynomial.intValuedInt :=
    (Polynomial.intValuedInt).mul_mem Polynomial.ringChoose_X_two_mem_intValued
      ((Polynomial.intValuedInt).sub_mem Polynomial.X_mem_intValued
        (by simpa using Polynomial.C_algebraMap_mem_intValued (R := ℤ) (S := ℚ) 2))
  let p : Polynomial.intValuedInt :=
    ⟨Ring.choose (Polynomial.X : ℚ[X]) 2 * (Polynomial.X - Polynomial.C 2), hp_mem⟩
  have hp_eval_zero : ∀ x ∈ ({0, 1, 2} : Finset ℤ),
      (p : Polynomial ℚ).eval (x : ℚ) = 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · have h0 : (Ring.choose (Polynomial.X : ℚ[X]) 2).eval (0 : ℚ) = 0 := by
        rw [show (0 : ℚ) = ((0 : ℤ) : ℚ) from rfl, Polynomial.eval_intCast_ringChoose_X,
          Ring.choose_zero_succ]
      simp [p, h0]
    · have h1 : (Ring.choose (Polynomial.X : ℚ[X]) 2).eval (1 : ℚ) = 0 := by
        rw [show (1 : ℚ) = ((1 : ℤ) : ℚ) from rfl, Polynomial.eval_intCast_ringChoose_X,
          show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, Ring.choose_natCast]
        norm_num
      simp [p, h1]
    · simp [p]
  refine ⟨p, {2}, 0, 1, ⟨2, Finset.mem_singleton_self 2⟩, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, by decide⟩
  · rintro ⟨q, hq⟩
    have hv := congrArg (fun s : Polynomial ℚ ↦ s.eval (2 : ℚ)) hq
    simp only [p, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, mul_zero] at hv
    rw [show (2 : ℚ) = Int.castRingHom ℚ (2 : ℤ) from rfl, Polynomial.eval_map,
      Polynomial.eval₂_at_apply, eq_intCast] at hv
    have hq2 : q.eval (2 : ℤ) = 0 := by exact_mod_cast hv
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq2
    have hmul :
        Ring.choose (Polynomial.X : ℚ[X]) 2 * (Polynomial.X - Polynomial.C (2 : ℚ)) =
          r.map (Int.castRingHom ℚ) * (Polynomial.X - Polynomial.C (2 : ℚ)) := by
      calc
        Ring.choose (Polynomial.X : ℚ[X]) 2 * (Polynomial.X - Polynomial.C (2 : ℚ)) =
            q.map (Int.castRingHom ℚ) := hq.symm
        _ = ((Polynomial.X - Polynomial.C (2 : ℤ)) * r).map (Int.castRingHom ℚ) := by rw [hr]
        _ = r.map (Int.castRingHom ℚ) * (Polynomial.X - Polynomial.C (2 : ℚ)) := by
          rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
            eq_intCast, Int.cast_ofNat, mul_comm]
    have hchoose := mul_right_cancel₀ (Polynomial.X_sub_C_ne_zero (2 : ℚ)) hmul
    exact Polynomial.ringChoose_X_two_notMem_range_map_intCast ⟨r, hchoose.symm⟩
  · have hf_zero : ∀ x ∈ ({0, 1, 2} : Finset ℤ),
        Polynomial.intValuedEvalAlgHom Int.cast_injective x p = 0 := by
      intro x hx
      apply Int.cast_injective (α := ℚ)
      have halg := Polynomial.algebraMap_intValuedEvalAlgHom Int.cast_injective x p
      simpa [hp_eval_zero x hx] using halg
    refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩
    · rw [Polynomial.map_zero]
      refine eq_interpPoly_of_degree_lt_of_eval_eq ?_ fun x hx ↦ ?_
      · rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · have hx3 : x ∈ ({0, 1, 2} : Finset ℤ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          tauto
        simp [hf_zero x hx3]
    · rw [Polynomial.map_zero]
      refine eq_interpPoly_of_degree_lt_of_eval_eq ?_ fun x hx ↦ ?_
      · rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · have hx3 : x ∈ ({0, 1, 2} : Finset ℤ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          tauto
        simp [hf_zero x hx3]
  · refine ⟨0, fun x hx ↦ ?_⟩
    have hx3 : x ∈ ({0, 1, 2} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto
    simp [hp_eval_zero x hx3]
  · refine ⟨0, fun x hx ↦ ?_⟩
    have hx3 : x ∈ ({0, 1, 2} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto
    simp [hp_eval_zero x hx3]

/-- **Repaired Theorem 8, Part 1**: if `f : ℤ → ℤ` has integer polynomial interpolants on
`insert a X` and `insert b X` (where `a, b ∉ X` and `a ≠ b`), while its interpolant on
`insert a (insert b X)` does not have integer coefficients, then `2 ≤ (a - b).natAbs`. -/
theorem two_le_natAbs_sub_of_interpPoly_not_mem_range
    {X : Finset ℤ} {a b : ℤ} (ha : a ∉ X) (hb : b ∉ X) (hab : a ≠ b) {f : ℤ → ℤ}
    (hXa : interpPoly f (insert a X) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hXb : interpPoly f (insert b X) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hXab : interpPoly f (insert a (insert b X)) ∉ Set.range (Polynomial.map (Int.castRingHom ℚ))) :
    2 ≤ (a - b).natAbs := by
  have ha' : a ∉ insert b X := by simp [ha, hab]
  set c : ℚ := (interpPoly f (insert a (insert b X))).coeff (X.card + 1)
  have hc_not_int : c ∉ Set.range (Int.cast : ℤ → ℚ) := by
    intro hc
    have hins := interpPoly_insert_eq f ha'
    rw [Finset.card_insert_of_notMem hb] at hins
    apply hXab
    rw [hins]
    exact add_mem_range_intCast hXb
      (mul_mem_range_intCast (C_mem_range_intCast_of_mem_range hc)
        (prod_X_sub_C_mem_range_intCast (insert b X)))
  have hexch := interpPoly_insert_sub_interpPoly_insert f ha hb hab
  have hprod_mem :
      Polynomial.C (c * ((a : ℚ) - (b : ℚ))) *
        ∏ z ∈ X, (Polynomial.X - Polynomial.C (z : ℚ)) ∈
        Set.range (Polynomial.map (Int.castRingHom ℚ)) := by
    rw [← hexch]
    exact sub_mem_range_intCast hXa hXb
  obtain ⟨k, hk⟩ := mem_range_intCast_of_C_mul_prod_mem_range_intCast hprod_mem
  by_contra hlt
  have hne0 : (a - b).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hab)
  have habs1 : (a - b).natAbs = 1 := by omega
  rcases Int.natAbs_eq_iff.mp habs1 with h1 | hm1
  · have h1Q : (a : ℚ) - (b : ℚ) = 1 := by exact_mod_cast h1
    rw [h1Q, mul_one] at hk
    exact hc_not_int ⟨k, hk⟩
  · have hm1Q : (a : ℚ) - (b : ℚ) = -1 := by exact_mod_cast hm1
    rw [hm1Q, mul_neg_one] at hk
    exact hc_not_int ⟨-k, by push_cast; linarith⟩

private lemma isCoprime_sub_of_isCoprime_sub_diff {x a b : ℤ}
    (h : IsCoprime (x - a) (a - b)) : IsCoprime (x - a) (x - b) := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u - v, v, ?_⟩
  calc
    (u - v) * (x - a) + v * (x - b) = u * (x - a) + v * (a - b) := by ring
    _ = 1 := huv

private lemma coprime_set_infinite {a b : ℤ} (hab : a ≠ b) :
    {x : ℤ | IsCoprime (x - a) (a - b)}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℤ ↦ a + 1 + k * (a - b)) ?_ ?_
  · intro k₁ k₂ hk
    have hmul : k₁ * (a - b) = k₂ * (a - b) := by linarith
    exact mul_right_cancel₀ (sub_ne_zero.mpr hab) hmul
  · intro k
    exact ⟨1, -k, by ring⟩

private lemma step_poly_diff_identity {c d γ a b x : ℤ}
    (hcd : c * (x - a) - d * (x - b) = -γ) :
    Polynomial.C γ + Polynomial.C c * (Polynomial.X - Polynomial.C a) -
      Polynomial.C d * (Polynomial.X - Polynomial.C b) =
        Polynomial.C (c - d) * (Polynomial.X - Polynomial.C x) := by
  have hconst : γ - c * a + d * b = -(c - d) * x := by linarith
  calc
    Polynomial.C γ + Polynomial.C c * (Polynomial.X - Polynomial.C a) -
        Polynomial.C d * (Polynomial.X - Polynomial.C b) =
      Polynomial.C (c - d) * Polynomial.X + Polynomial.C (γ - c * a + d * b) := by
      simp only [map_sub, map_add, map_mul]; ring
    _ = Polynomial.C (c - d) * Polynomial.X + Polynomial.C (-(c - d) * x) := by rw [hconst]
    _ = Polynomial.C (c - d) * (Polynomial.X - Polynomial.C x) := by
      simp only [map_sub, map_mul, map_neg]; ring

private structure ContinuationStepData
    (X : Finset ℤ) (a b : ℤ) (f : ℤ → ℤ) (σ : ℕ → ℤ) (n : ℕ) where
  pts : Finset ℤ
  pa : Polynomial ℤ
  pb : Polynomial ℤ
  gamma : ℤ
  pts_eq : pts = X ∪ (Finset.range n).image σ
  a_notMem : a ∉ pts
  b_notMem : b ∉ pts
  eval_pa_base : ∀ x ∈ insert a X, pa.eval x = f x
  eval_pb_base : ∀ x ∈ insert b X, pb.eval x = f x
  eval_eq_on : ∀ x ∈ pts, pa.eval x = pb.eval x
  diff_eq : pa - pb = Polynomial.C gamma * ∏ z ∈ pts, (Polynomial.X - Polynomial.C z)

private noncomputable def buildContinuationStep
    {X : Finset ℤ} {a b : ℤ} (ha : a ∉ X) (hb : b ∉ X) (hab : a ≠ b) {f : ℤ → ℤ}
    (hXa : interpPoly f (insert a X) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hXb : interpPoly f (insert b X) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    {U : Set ℤ} (haU : a ∉ U) (hbU : b ∉ U)
    (hV : ∀ x ∈ U, x ∉ X → IsCoprime (x - a) (a - b))
    (σ : ℕ → ℤ) (hσ_mem : ∀ k : ℕ, σ k ∈ U) (hσ_notMem : ∀ k : ℕ, σ k ∉ X)
    (hσ_inj : Function.Injective σ) :
    ∀ n : ℕ, ContinuationStepData X a b f σ n
  | 0 => by
    let pa0 : Polynomial ℤ := Classical.choose hXa
    let pb0 : Polynomial ℤ := Classical.choose hXb
    have hpa0 : pa0.map (Int.castRingHom ℚ) = interpPoly f (insert a X) := Classical.choose_spec hXa
    have hpb0 : pb0.map (Int.castRingHom ℚ) = interpPoly f (insert b X) := Classical.choose_spec hXb
    have heval_pa0 : ∀ x ∈ insert a X, pa0.eval x = f x := by
      intro x hx
      apply Int.cast_injective (α := ℚ)
      have hv := congrArg (fun p : Polynomial ℚ ↦ p.eval (x : ℚ)) hpa0
      simpa [eval_interpPoly_of_mem f hx] using hv
    have heval_pb0 : ∀ x ∈ insert b X, pb0.eval x = f x := by
      intro x hx
      apply Int.cast_injective (α := ℚ)
      have hv := congrArg (fun p : Polynomial ℚ ↦ p.eval (x : ℚ)) hpb0
      simpa [eval_interpPoly_of_mem f hx] using hv
    let γ0 : ℤ := pa0.coeff X.card - pb0.coeff X.card
    have hdiff0 : pa0 - pb0 = Polynomial.C γ0 * ∏ z ∈ X, (Polynomial.X - Polynomial.C z) := by
      apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      rw [Polynomial.map_sub, hpa0, hpb0, interpPoly_insert_eq f ha, interpPoly_insert_eq f hb]
      have hc1 : (interpPoly f (insert a X)).coeff X.card = (pa0.coeff X.card : ℚ) := by
        rw [← hpa0, Polynomial.coeff_map, Int.coe_castRingHom]
      have hc2 : (interpPoly f (insert b X)).coeff X.card = (pb0.coeff X.card : ℚ) := by
        rw [← hpb0, Polynomial.coeff_map, Int.coe_castRingHom]
      rw [hc1, hc2]
      simp only [γ0, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_prod,
        Polynomial.map_X, Int.coe_castRingHom, map_sub]
      ring
    have heq0 : ∀ x ∈ X, pa0.eval x = pb0.eval x := by
      intro x hx
      have hd := congrArg (Polynomial.eval x) hdiff0
      have hprod0 : (∏ z ∈ X, (Polynomial.X - Polynomial.C z)).eval x = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hx (by simp)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, hprod0, mul_zero] at hd
      exact sub_eq_zero.mp hd
    exact
      { pts := X
        pa := pa0
        pb := pb0
        gamma := γ0
        pts_eq := by simp
        a_notMem := ha
        b_notMem := hb
        eval_pa_base := heval_pa0
        eval_pb_base := heval_pb0
        eval_eq_on := heq0
        diff_eq := hdiff0 }
  | n + 1 => by
    let prev := buildContinuationStep ha hb hab hXa hXb haU hbU hV σ hσ_mem hσ_notMem hσ_inj n
    let xn : ℤ := σ n
    have hxn_notMem_prev : xn ∉ prev.pts := by
      rw [prev.pts_eq, Finset.mem_union, Finset.mem_image]
      rintro (hxX | ⟨k, hk, hkeq⟩)
      · exact hσ_notMem n hxX
      · have hkn : k = n := hσ_inj hkeq
        rw [Finset.mem_range] at hk
        omega
    have hcop : IsCoprime (xn - a) (xn - b) :=
      isCoprime_sub_of_isCoprime_sub_diff (hV xn (hσ_mem n) (hσ_notMem n))
    have hbez : ∃ p : ℤ × ℤ, p.1 * (xn - a) - p.2 * (xn - b) = -prev.gamma := by
      obtain ⟨u, v, huv⟩ := hcop
      refine ⟨(-prev.gamma * u, prev.gamma * v), ?_⟩
      dsimp only
      calc
        -prev.gamma * u * (xn - a) - prev.gamma * v * (xn - b) =
            -prev.gamma * (u * (xn - a) + v * (xn - b)) := by ring
        _ = -prev.gamma * 1 := by rw [huv]
        _ = -prev.gamma := by ring
    let c : ℤ := (Classical.choose hbez).1
    let d : ℤ := (Classical.choose hbez).2
    have hcd : c * (xn - a) - d * (xn - b) = -prev.gamma := Classical.choose_spec hbez
    let Mn : Polynomial ℤ := ∏ z ∈ prev.pts, (Polynomial.X - Polynomial.C z)
    let paNext : Polynomial ℤ := prev.pa + Polynomial.C c * ((Polynomial.X - Polynomial.C a) * Mn)
    let pbNext : Polynomial ℤ := prev.pb + Polynomial.C d * ((Polynomial.X - Polynomial.C b) * Mn)
    let ptsNext : Finset ℤ := insert xn prev.pts
    have hptsNext_eq : ptsNext = X ∪ (Finset.range (n + 1)).image σ := by
      dsimp only [ptsNext]
      rw [prev.pts_eq, Finset.range_add_one, Finset.image_insert, Finset.union_insert]
    have ha_notMem' : a ∉ ptsNext := by
      rw [Finset.mem_insert, not_or]
      refine ⟨fun hax ↦ haU (hax ▸ hσ_mem n), prev.a_notMem⟩
    have hb_notMem' : b ∉ ptsNext := by
      rw [Finset.mem_insert, not_or]
      refine ⟨fun hbx ↦ hbU (hbx ▸ hσ_mem n), prev.b_notMem⟩
    have hMn_eval_of_mem : ∀ x ∈ prev.pts, Mn.eval x = 0 := by
      intro x hx
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hx (by simp)
    have hdiffNext : paNext - pbNext =
        Polynomial.C (c - d) * ∏ z ∈ ptsNext, (Polynomial.X - Polynomial.C z) := by
      rw [Finset.prod_insert hxn_notMem_prev]
      have hsub :
          paNext - pbNext =
            (Polynomial.C prev.gamma + Polynomial.C c * (Polynomial.X - Polynomial.C a) -
              Polynomial.C d * (Polynomial.X - Polynomial.C b)) * Mn := by
        calc
          paNext - pbNext = (prev.pa - prev.pb) +
              (Polynomial.C c * (Polynomial.X - Polynomial.C a) -
                Polynomial.C d * (Polynomial.X - Polynomial.C b)) * Mn := by
            dsimp only [paNext, pbNext]; ring
          _ = (Polynomial.C prev.gamma + Polynomial.C c * (Polynomial.X - Polynomial.C a) -
                Polynomial.C d * (Polynomial.X - Polynomial.C b)) * Mn := by
            rw [prev.diff_eq]; dsimp only [Mn]; ring
      rw [hsub, step_poly_diff_identity hcd]
      ring
    have heval_eq_on' : ∀ x ∈ ptsNext, paNext.eval x = pbNext.eval x := by
      intro x hx
      have hd := congrArg (Polynomial.eval x) hdiffNext
      have hprod0 : (∏ z ∈ ptsNext, (Polynomial.X - Polynomial.C z)).eval x = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hx (by simp)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, hprod0, mul_zero] at hd
      exact sub_eq_zero.mp hd
    exact
      { pts := ptsNext
        pa := paNext
        pb := pbNext
        gamma := c - d
        pts_eq := hptsNext_eq
        a_notMem := ha_notMem'
        b_notMem := hb_notMem'
        eval_pa_base := by
          intro x hx
          simp only [Finset.mem_insert] at hx
          rcases hx with hxa | hxX
          · rw [hxa]
            simp [paNext, prev.eval_pa_base a (Finset.mem_insert_self a X)]
          · have hx_prev : x ∈ prev.pts := by
              rw [prev.pts_eq]; exact Finset.mem_union_left _ hxX
            simp [paNext, hMn_eval_of_mem x hx_prev,
              prev.eval_pa_base x (Finset.mem_insert_of_mem hxX)]
        eval_pb_base := by
          intro x hx
          simp only [Finset.mem_insert] at hx
          rcases hx with hxb | hxX
          · rw [hxb]
            simp [pbNext, prev.eval_pb_base b (Finset.mem_insert_self b X)]
          · have hx_prev : x ∈ prev.pts := by
              rw [prev.pts_eq]; exact Finset.mem_union_left _ hxX
            simp [pbNext, hMn_eval_of_mem x hx_prev,
              prev.eval_pb_base x (Finset.mem_insert_of_mem hxX)]
        eval_eq_on := heval_eq_on'
        diff_eq := hdiffNext }

private lemma buildContinuationStep_pa_agree
    {X : Finset ℤ} {a b : ℤ} (ha : a ∉ X) (hb : b ∉ X) (hab : a ≠ b) {f : ℤ → ℤ}
    (hXa : interpPoly f (insert a X) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hXb : interpPoly f (insert b X) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    {U : Set ℤ} (haU : a ∉ U) (hbU : b ∉ U)
    (hV : ∀ x ∈ U, x ∉ X → IsCoprime (x - a) (a - b))
    (σ : ℕ → ℤ) (hσ_mem : ∀ k : ℕ, σ k ∈ U) (hσ_notMem : ∀ k : ℕ, σ k ∉ X)
    (hσ_inj : Function.Injective σ) :
    ∀ {m n : ℕ}, m ≤ n →
      ∀ x ∈ (buildContinuationStep ha hb hab hXa hXb haU hbU hV σ hσ_mem hσ_notMem hσ_inj m).pts,
        (buildContinuationStep ha hb hab hXa hXb haU hbU hV σ hσ_mem hσ_notMem hσ_inj n).pa.eval x =
          (buildContinuationStep ha hb hab hXa hXb haU hbU hV σ hσ_mem hσ_notMem
            hσ_inj m).pa.eval x := by
  intro m n hmn
  induction hmn with
  | refl => intro _ _; rfl
  | @step k hk ih =>
    intro x hxm
    have hxk :
        x ∈ (buildContinuationStep ha hb hab hXa hXb haU hbU hV σ
          hσ_mem hσ_notMem hσ_inj k).pts := by
      have hm_sub :
          (buildContinuationStep ha hb hab hXa hXb haU hbU hV σ hσ_mem hσ_notMem hσ_inj m).pts ⊆
            (buildContinuationStep ha hb hab hXa hXb haU hbU hV σ
              hσ_mem hσ_notMem hσ_inj k).pts := by
        rw [(buildContinuationStep ha hb hab hXa hXb haU hbU hV σ hσ_mem hσ_notMem hσ_inj m).pts_eq,
          (buildContinuationStep ha hb hab hXa hXb haU hbU hV σ hσ_mem hσ_notMem hσ_inj k).pts_eq]
        exact Finset.union_subset_union_right (Finset.image_subset_image (Finset.range_mono hk))
      exact hm_sub hxm
    have hprod0 :
        (∏ z ∈ (buildContinuationStep ha hb hab hXa hXb haU hbU hV σ hσ_mem hσ_notMem hσ_inj k).pts,
          (Polynomial.X - Polynomial.C z)).eval x = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hxk (by simp)
    dsimp only [buildContinuationStep]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, hprod0, mul_zero, add_zero]
    exact ih x hxm

/-- Any function on `insert a (insert b U)` extending both `ga : LIP (insert a U)` and
`gb : LIP (insert b U)` fails `IsLIP` whenever `ga` and `gb` agree with `f : ℤ → ℤ` on
`insert a X` and `insert b X` respectively, while `interpPoly f (insert a (insert b X))` does not
have integer coefficients. -/
theorem not_isLIP_of_extends_pair
    {X : Finset ℤ} {a b : ℤ} {U : Set ℤ} (hXU : (X : Set ℤ) ⊆ U) {f : ℤ → ℤ}
    (hXab : interpPoly f (insert a (insert b X)) ∉ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    {ga : LIP (insert a U)} {gb : LIP (insert b U)}
    (hgaX : ∀ x (hx : x ∈ insert a X),
      (ga : ↥(insert a U) → ℤ)
        ⟨x, Set.insert_subset_insert hXU (Finset.coe_insert a X ▸ Finset.mem_coe.mpr hx)⟩ = f x)
    (hgbX : ∀ x (hx : x ∈ insert b X),
      (gb : ↥(insert b U) → ℤ)
        ⟨x, Set.insert_subset_insert hXU (Finset.coe_insert b X ▸ Finset.mem_coe.mpr hx)⟩ = f x)
    {gab : ↥(insert a (insert b U)) → ℤ}
    (hgab_a : ∀ x : ↥(insert a U),
      gab (Set.inclusion (Set.insert_subset_insert (Set.subset_insert b U)) x) =
        (ga : ↥(insert a U) → ℤ) x)
    (hgab_b : ∀ x : ↥(insert b U),
      gab (Set.inclusion (Set.subset_insert a (insert b U)) x) =
        (gb : ↥(insert b U) → ℤ) x) :
    ¬ IsLIP gab := by
  classical
  intro hlip
  let Y : Finset ↥(insert a (insert b U)) :=
    (insert a (insert b X)).subtype (fun z ↦ z ∈ insert a (insert b U))
  have hY_image : Y.image Subtype.val = insert a (insert b X) := by
    ext z
    simp only [Y, Finset.mem_image, Finset.mem_subtype, Finset.mem_insert]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · rintro (hza | hzb | hzX)
      · rw [hza]
        exact ⟨⟨a, Set.mem_insert a _⟩, Or.inl rfl, rfl⟩
      · rw [hzb]
        exact ⟨⟨b, Set.mem_insert_of_mem a (Set.mem_insert b _)⟩, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨⟨z, Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (hXU hzX))⟩,
          Or.inr (Or.inr hzX), rfl⟩
  have hY_eq_f : ∀ y ∈ Y, gab y = f (y : ℤ) := by
    intro y hy
    have hy' : (y : ℤ) ∈ insert a (insert b X) := by simpa [Y] using hy
    simp only [Finset.mem_insert] at hy'
    rcases hy' with hya | hyb | hyX
    · let ya : ↥(insert a U) := ⟨(y : ℤ), by simp [hya]⟩
      have hinc : Set.inclusion (Set.insert_subset_insert (Set.subset_insert b U)) ya = y := by
        ext; rfl
      rw [← hinc, hgab_a ya]
      exact hgaX (y : ℤ) (by simp [hya])
    · let yb : ↥(insert b U) := ⟨(y : ℤ), by simp [hyb]⟩
      have hinc : Set.inclusion (Set.subset_insert a (insert b U)) yb = y := by
        ext; rfl
      rw [← hinc, hgab_b yb]
      exact hgbX (y : ℤ) (by simp [hyb])
    · let ya : ↥(insert a U) := ⟨(y : ℤ), Set.mem_insert_of_mem a (hXU hyX)⟩
      have hinc : Set.inclusion (Set.insert_subset_insert (Set.subset_insert b U)) ya = y := by
        ext; rfl
      rw [← hinc, hgab_a ya]
      exact hgaX (y : ℤ) (Finset.mem_insert_of_mem hyX)
  have hpoly_eq : interpPolyOn gab Y = interpPoly f (insert a (insert b X)) := by
    refine eq_interpPoly_of_degree_lt_of_eval_eq ?_ ?_
    · rw [← hY_image, Finset.card_image_of_injective Y Subtype.coe_injective]
      exact degree_interpPolyOn_lt gab Y
    · intro z hz
      rw [← hY_image, Finset.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rw [eval_interpPolyOn_of_mem gab hy, hY_eq_f y hy]
  have hmem := (isLIP_iff_forall_interpPolyOn_mem_range_intCast.mp hlip) Y
  rw [hpoly_eq] at hmem
  exact hXab hmem

/-- **Repaired Theorem 8, Part 2**: under the hypotheses of
`two_le_natAbs_sub_of_interpPoly_not_mem_range`, setting `V = {x : ℤ | IsCoprime (x - a) (a - b)}`
and `U = X ∪ V`, the set `U` is infinite, omits `a` and `b`, and carries a LIP function `g`
continuing simultaneously to `ga : LIP (insert a U)` and `gb : LIP (insert b U)` agreeing with `f`
on `insert a X` and `insert b X` respectively, whereas their combined extension to
`insert a (insert b U)` is not LIP. -/
theorem exists_lip_continuation_pair_of_interpPoly_not_mem_range
    {X : Finset ℤ} {a b : ℤ} (ha : a ∉ X) (hb : b ∉ X) (hab : a ≠ b) {f : ℤ → ℤ}
    (hXa : interpPoly f (insert a X) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hXb : interpPoly f (insert b X) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hXab : interpPoly f (insert a (insert b X)) ∉ Set.range (Polynomial.map (Int.castRingHom ℚ))) :
    let V : Set ℤ := {x : ℤ | IsCoprime (x - a) (a - b)}
    let U : Set ℤ := (X : Set ℤ) ∪ V
    U.Infinite ∧ a ∉ U ∧ b ∉ U ∧
      ∃ (g : LIP U) (ga : LIP (insert a U)) (gb : LIP (insert b U)),
        IsLIPContinuation (Set.subset_insert a U) g ga ∧
        IsLIPContinuation (Set.subset_insert b U) g gb ∧
        (∀ x (hx : x ∈ insert a X),
          (ga : ↥(insert a U) → ℤ)
            ⟨x, Set.insert_subset_insert (Set.subset_union_left (s := (X : Set ℤ)))
              (Finset.coe_insert a X ▸ Finset.mem_coe.mpr hx)⟩ = f x) ∧
        (∀ x (hx : x ∈ insert b X),
          (gb : ↥(insert b U) → ℤ)
            ⟨x, Set.insert_subset_insert (Set.subset_union_left (s := (X : Set ℤ)))
              (Finset.coe_insert b X ▸ Finset.mem_coe.mpr hx)⟩ = f x) ∧
        ∃ gab : ↥(insert a (insert b U)) → ℤ,
          (∀ x : ↥(insert a U),
            gab (Set.inclusion (Set.insert_subset_insert (Set.subset_insert b U)) x) =
              (ga : ↥(insert a U) → ℤ) x) ∧
          (∀ x : ↥(insert b U),
            gab (Set.inclusion (Set.subset_insert a (insert b U)) x) =
              (gb : ↥(insert b U) → ℤ) x) ∧
          ¬ IsLIP gab := by
  intro V U
  have h2le : 2 ≤ (a - b).natAbs :=
    two_le_natAbs_sub_of_interpPoly_not_mem_range ha hb hab hXa hXb hXab
  have hU_inf : U.Infinite := (coprime_set_infinite hab).mono Set.subset_union_right
  have haU : a ∉ U := by
    rintro (haX | haV)
    · exact ha haX
    · change IsCoprime (a - a) (a - b) at haV
      rw [sub_self, isCoprime_zero_left] at haV
      rcases Int.isUnit_iff.mp haV with h1 | hm1 <;> omega
  have hbU : b ∉ U := by
    rintro (hbX | hbV)
    · exact hb hbX
    · change IsCoprime (b - a) (a - b) at hbV
      have hneg : b - a = -(a - b) := by ring
      rw [hneg, IsCoprime.neg_left_iff, isCoprime_self] at hbV
      rcases Int.isUnit_iff.mp hbV with h1 | hm1 <;> omega
  have hV_cond : ∀ x ∈ U, x ∉ X → IsCoprime (x - a) (a - b) := fun x hxU hxX ↦
    hxU.elim (fun h ↦ absurd h hxX) id
  let W : Set ℤ := U \ (X : Set ℤ)
  have hW_inf : W.Infinite := hU_inf.sdiff X.finite_toSet
  have _ : Infinite W := hW_inf.to_subtype
  let _ : Encodable W := Encodable.ofCountable W
  let equivW : ℕ ≃ W := (Denumerable.ofEncodableOfInfinite W).eqv.symm
  let σ : ℕ → ℤ := fun k ↦ (equivW k : ℤ)
  have hσ_mem : ∀ k : ℕ, σ k ∈ U := fun k ↦ (equivW k).2.1
  have hσ_notMem : ∀ k : ℕ, σ k ∉ X := fun k ↦ (equivW k).2.2
  have hσ_inj : Function.Injective σ := Subtype.coe_injective.comp equivW.injective
  let step := buildContinuationStep ha hb hab hXa hXb haU hbU hV_cond σ hσ_mem hσ_notMem hσ_inj
  have hU_covered : ∀ x ∈ U, ∃ n : ℕ, x ∈ (step n).pts := by
    intro x hxU
    by_cases hxX : x ∈ X
    · exact ⟨0, by rw [(step 0).pts_eq]; exact Finset.mem_union_left _ hxX⟩
    · let w : W := ⟨x, hxU, hxX⟩
      refine ⟨equivW.symm w + 1, ?_⟩
      rw [(step (equivW.symm w + 1)).pts_eq]
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨equivW.symm w,
        Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩)
      change ((equivW (equivW.symm w) : W) : ℤ) = x
      rw [equivW.apply_symm_apply]
  let idxOf : U → ℕ := fun u ↦ Classical.choose (hU_covered (u : ℤ) u.2)
  have hidxOf_spec : ∀ u : U, (u : ℤ) ∈ (step (idxOf u)).pts :=
    fun u ↦ Classical.choose_spec (hU_covered (u : ℤ) u.2)
  let g0 : U → ℤ := fun u ↦ (step (idxOf u)).pa.eval (u : ℤ)
  have hg0_eval_pa :
      ∀ (n : ℕ) (u : U), (u : ℤ) ∈ (step n).pts → (step n).pa.eval (u : ℤ) = g0 u := by
    intro n u hun
    rcases le_total (idxOf u) n with hle | hle
    · exact buildContinuationStep_pa_agree ha hb hab hXa hXb haU hbU
        hV_cond σ hσ_mem hσ_notMem hσ_inj hle (u : ℤ) (hidxOf_spec u)
    · exact (buildContinuationStep_pa_agree ha hb hab hXa hXb haU hbU
        hV_cond σ hσ_mem hσ_notMem hσ_inj hle (u : ℤ) hun).symm
  have hg0_eval_pb :
      ∀ (n : ℕ) (u : U), (u : ℤ) ∈ (step n).pts → (step n).pb.eval (u : ℤ) = g0 u := by
    intro n u hun
    rw [← (step n).eval_eq_on (u : ℤ) hun]
    exact hg0_eval_pa n u hun
  classical
  let ga0 : ↥(insert a U) → ℤ := fun y ↦
    if hy : (y : ℤ) ∈ U then g0 ⟨(y : ℤ), hy⟩ else f a
  let gb0 : ↥(insert b U) → ℤ := fun y ↦
    if hy : (y : ℤ) ∈ U then g0 ⟨(y : ℤ), hy⟩ else f b
  have hga_isLIP : IsLIP ga0 := by
    intro S
    let N : ℕ := S.sup (fun y ↦ if hy : (y : ℤ) ∈ U then idxOf ⟨(y : ℤ), hy⟩ else 0)
    refine ⟨(step N).pa, fun y hyS ↦ ?_⟩
    by_cases hyU : (y : ℤ) ∈ U
    · have hle : idxOf ⟨(y : ℤ), hyU⟩ ≤ N := by
        have hle' := Finset.le_sup (f := fun z : ↥(insert a U) ↦
          if hz : (z : ℤ) ∈ U then idxOf ⟨(z : ℤ), hz⟩ else 0) hyS
        simpa [hyU] using hle'
      have hy_in_N : (y : ℤ) ∈ (step N).pts := by
        have hsub : (step (idxOf ⟨(y : ℤ), hyU⟩)).pts ⊆ (step N).pts := by
          rw [(step (idxOf ⟨(y : ℤ), hyU⟩)).pts_eq, (step N).pts_eq]
          exact Finset.union_subset_union_right (Finset.image_subset_image (Finset.range_mono hle))
        exact hsub (hidxOf_spec ⟨(y : ℤ), hyU⟩)
      simp only [ga0, dite_eq_left hyU]
      exact (hg0_eval_pa N ⟨(y : ℤ), hyU⟩ hy_in_N).symm
    · have hya : (y : ℤ) = a := y.2.elim id (fun h ↦ absurd h hyU)
      simp only [ga0, dite_eq_right hyU, hya]
      exact ((step N).eval_pa_base a (Finset.mem_insert_self a X)).symm
  have hgb_isLIP : IsLIP gb0 := by
    intro S
    let N : ℕ := S.sup (fun y ↦ if hy : (y : ℤ) ∈ U then idxOf ⟨(y : ℤ), hy⟩ else 0)
    refine ⟨(step N).pb, fun y hyS ↦ ?_⟩
    by_cases hyU : (y : ℤ) ∈ U
    · have hle : idxOf ⟨(y : ℤ), hyU⟩ ≤ N := by
        have hle' := Finset.le_sup (f := fun z : ↥(insert b U) ↦
          if hz : (z : ℤ) ∈ U then idxOf ⟨(z : ℤ), hz⟩ else 0) hyS
        simpa [hyU] using hle'
      have hy_in_N : (y : ℤ) ∈ (step N).pts := by
        have hsub : (step (idxOf ⟨(y : ℤ), hyU⟩)).pts ⊆ (step N).pts := by
          rw [(step (idxOf ⟨(y : ℤ), hyU⟩)).pts_eq, (step N).pts_eq]
          exact Finset.union_subset_union_right (Finset.image_subset_image (Finset.range_mono hle))
        exact hsub (hidxOf_spec ⟨(y : ℤ), hyU⟩)
      simp only [gb0, dite_eq_left hyU]
      exact (hg0_eval_pb N ⟨(y : ℤ), hyU⟩ hy_in_N).symm
    · have hyb : (y : ℤ) = b := y.2.elim id (fun h ↦ absurd h hyU)
      simp only [gb0, dite_eq_right hyU, hyb]
      exact ((step N).eval_pb_base b (Finset.mem_insert_self b X)).symm
  let ga : LIP (insert a U) := ⟨ga0, hga_isLIP⟩
  let gb : LIP (insert b U) := ⟨gb0, hgb_isLIP⟩
  let g : LIP U := restrict (Set.subset_insert a U) ga
  have hcont_a : IsLIPContinuation (Set.subset_insert a U) g ga := rfl
  have hcont_b : IsLIPContinuation (Set.subset_insert b U) g gb := by
    ext u
    change gb0 (Set.inclusion (Set.subset_insert b U) u) =
      ga0 (Set.inclusion (Set.subset_insert a U) u)
    simp only [ga0, gb0, dite_eq_left u.2]
  have hgaX : ∀ x (hx : x ∈ insert a X),
      (ga : ↥(insert a U) → ℤ)
        ⟨x, Set.insert_subset_insert (Set.subset_union_left (s := (X : Set ℤ)))
          (Finset.coe_insert a X ▸ Finset.mem_coe.mpr hx)⟩ = f x := by
    intro x hx
    change ga0 ⟨x, _⟩ = f x
    by_cases hxU : x ∈ U
    · have hx0 : x ∈ (step 0).pts := by
        rw [(step 0).pts_eq]
        rcases Finset.mem_insert.mp hx with rfl | hxX
        · exact absurd hxU haU
        · exact Finset.mem_union_left _ hxX
      simp only [ga0, dite_eq_left hxU]
      rw [← hg0_eval_pa 0 ⟨x, hxU⟩ hx0]
      exact (step 0).eval_pa_base x hx
    · rcases Finset.mem_insert.mp hx with rfl | hxX
      · simp only [ga0, dite_eq_right haU]
      · exact absurd (Set.subset_union_left hxX) hxU
  have hgbX : ∀ x (hx : x ∈ insert b X),
      (gb : ↥(insert b U) → ℤ)
        ⟨x, Set.insert_subset_insert (Set.subset_union_left (s := (X : Set ℤ)))
          (Finset.coe_insert b X ▸ Finset.mem_coe.mpr hx)⟩ = f x := by
    intro x hx
    change gb0 ⟨x, _⟩ = f x
    by_cases hxU : x ∈ U
    · have hx0 : x ∈ (step 0).pts := by
        rw [(step 0).pts_eq]
        rcases Finset.mem_insert.mp hx with rfl | hxX
        · exact absurd hxU hbU
        · exact Finset.mem_union_left _ hxX
      simp only [gb0, dite_eq_left hxU]
      rw [← hg0_eval_pb 0 ⟨x, hxU⟩ hx0]
      exact (step 0).eval_pb_base x hx
    · rcases Finset.mem_insert.mp hx with rfl | hxX
      · simp only [gb0, dite_eq_right hbU]
      · exact absurd (Set.subset_union_left hxX) hxU
  let gab : ↥(insert a (insert b U)) → ℤ := fun y ↦
    if hy : (y : ℤ) ∈ insert b U then gb0 ⟨(y : ℤ), hy⟩ else f a
  have hgab_a : ∀ x : ↥(insert a U),
      gab (Set.inclusion (Set.insert_subset_insert (Set.subset_insert b U)) x) =
        (ga : ↥(insert a U) → ℤ) x := by
    intro x
    change gab ⟨(x : ℤ), _⟩ = ga0 x
    by_cases hxU : (x : ℤ) ∈ U
    · have hxbU : (x : ℤ) ∈ insert b U := Set.mem_insert_of_mem b hxU
      simp only [gab, ga0, gb0, dite_eq_left hxbU, dite_eq_left hxU]
    · have hxa : (x : ℤ) = a := x.2.elim id (fun h ↦ absurd h hxU)
      have hnot_bU : (x : ℤ) ∉ insert b U := by
        rw [hxa, Set.mem_insert_iff, not_or]; exact ⟨hab, haU⟩
      simp only [gab, ga0, dite_eq_right hnot_bU, dite_eq_right hxU]
  have hgab_b : ∀ x : ↥(insert b U),
      gab (Set.inclusion (Set.subset_insert a (insert b U)) x) =
        (gb : ↥(insert b U) → ℤ) x := by
    intro x
    change gab ⟨(x : ℤ), _⟩ = gb0 x
    simp only [gab, dite_eq_left x.2]
  refine ⟨hU_inf, haU, hbU, g, ga, gb, hcont_a, hcont_b, hgaX, hgbX, gab, hgab_a, hgab_b,
    not_isLIP_of_extends_pair Set.subset_union_left hXab hgaX hgbX hgab_a hgab_b⟩

/-- **Repaired Theorem 8, Part 1 (`Polynomial.intValuedInt` form)**: if
`p : Polynomial.intValuedInt` has integer polynomial interpolants on `insert a X` and
`insert b X` (where `a, b ∉ X` and `a ≠ b`), while its interpolant on `insert a (insert b X)`
does not have integer coefficients, then `2 ≤ (a - b).natAbs`. -/
theorem two_le_natAbs_sub_of_intValuedInt
    (p : Polynomial.intValuedInt) {X : Finset ℤ} {a b : ℤ}
    (ha : a ∉ X) (hb : b ∉ X) (hab : a ≠ b)
    (hXa : interpPoly (fun x : ℤ ↦ Polynomial.intValuedEvalAlgHom Int.cast_injective x p)
      (insert a X) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hXb : interpPoly (fun x : ℤ ↦ Polynomial.intValuedEvalAlgHom Int.cast_injective x p)
      (insert b X) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hXab : interpPoly (fun x : ℤ ↦ Polynomial.intValuedEvalAlgHom Int.cast_injective x p)
      (insert a (insert b X)) ∉ Set.range (Polynomial.map (Int.castRingHom ℚ))) :
    2 ≤ (a - b).natAbs :=
  two_le_natAbs_sub_of_interpPoly_not_mem_range ha hb hab hXa hXb hXab

/-- **Repaired Theorem 8, Part 2 (`Polynomial.intValuedInt` form)**: under the hypotheses of
`two_le_natAbs_sub_of_intValuedInt`, setting `V = {x : ℤ | IsCoprime (x - a) (a - b)}` and
`U = X ∪ V`, the set `U` is infinite, omits `a` and `b`, and carries a LIP function `g` continuing
simultaneously to `ga : LIP (insert a U)` and `gb : LIP (insert b U)` agreeing with `p` on
`insert a X` and `insert b X` respectively, whereas their combined extension to
`insert a (insert b U)` is not LIP. -/
theorem exists_lip_continuation_pair_of_intValuedInt
    (p : Polynomial.intValuedInt) {X : Finset ℤ} {a b : ℤ}
    (ha : a ∉ X) (hb : b ∉ X) (hab : a ≠ b)
    (hXa : interpPoly (fun x : ℤ ↦ Polynomial.intValuedEvalAlgHom Int.cast_injective x p)
      (insert a X) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hXb : interpPoly (fun x : ℤ ↦ Polynomial.intValuedEvalAlgHom Int.cast_injective x p)
      (insert b X) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)))
    (hXab : interpPoly (fun x : ℤ ↦ Polynomial.intValuedEvalAlgHom Int.cast_injective x p)
      (insert a (insert b X)) ∉ Set.range (Polynomial.map (Int.castRingHom ℚ))) :
    let f : ℤ → ℤ := fun x ↦ Polynomial.intValuedEvalAlgHom Int.cast_injective x p
    let V : Set ℤ := {x : ℤ | IsCoprime (x - a) (a - b)}
    let U : Set ℤ := (X : Set ℤ) ∪ V
    U.Infinite ∧ a ∉ U ∧ b ∉ U ∧
      ∃ (g : LIP U) (ga : LIP (insert a U)) (gb : LIP (insert b U)),
        IsLIPContinuation (Set.subset_insert a U) g ga ∧
        IsLIPContinuation (Set.subset_insert b U) g gb ∧
        (∀ x (hx : x ∈ insert a X),
          (ga : ↥(insert a U) → ℤ)
            ⟨x, Set.insert_subset_insert (Set.subset_union_left (s := (X : Set ℤ)))
              (Finset.coe_insert a X ▸ Finset.mem_coe.mpr hx)⟩ = f x ∧
          (p : Polynomial ℚ).eval (x : ℚ) =
            ((ga : ↥(insert a U) → ℤ)
              ⟨x, Set.insert_subset_insert (Set.subset_union_left (s := (X : Set ℤ)))
                (Finset.coe_insert a X ▸ Finset.mem_coe.mpr hx)⟩ : ℤ)) ∧
        (∀ x (hx : x ∈ insert b X),
          (gb : ↥(insert b U) → ℤ)
            ⟨x, Set.insert_subset_insert (Set.subset_union_left (s := (X : Set ℤ)))
              (Finset.coe_insert b X ▸ Finset.mem_coe.mpr hx)⟩ = f x ∧
          (p : Polynomial ℚ).eval (x : ℚ) =
            ((gb : ↥(insert b U) → ℤ)
              ⟨x, Set.insert_subset_insert (Set.subset_union_left (s := (X : Set ℤ)))
                (Finset.coe_insert b X ▸ Finset.mem_coe.mpr hx)⟩ : ℤ)) ∧
        ∃ gab : ↥(insert a (insert b U)) → ℤ,
          (∀ x : ↥(insert a U),
            gab (Set.inclusion (Set.insert_subset_insert (Set.subset_insert b U)) x) =
              (ga : ↥(insert a U) → ℤ) x) ∧
          (∀ x : ↥(insert b U),
            gab (Set.inclusion (Set.subset_insert a (insert b U)) x) =
              (gb : ↥(insert b U) → ℤ) x) ∧
          ¬ IsLIP gab := by
  intro f V U
  obtain ⟨hU_inf, haU, hbU, g, ga, gb, hca, hcb, hgaX, hgbX, gab, hgab_a, hgab_b, hgab⟩ :=
    exists_lip_continuation_pair_of_interpPoly_not_mem_range ha hb hab hXa hXb hXab
  refine ⟨hU_inf, haU, hbU, g, ga, gb, hca, hcb, fun x hx ↦ ?_, fun x hx ↦ ?_,
    gab, hgab_a, hgab_b, hgab⟩
  · have hfx := hgaX x hx
    refine ⟨hfx, ?_⟩
    rw [hfx]
    exact (Polynomial.algebraMap_intValuedEvalAlgHom Int.cast_injective x p).symm
  · have hfx := hgbX x hx
    refine ⟨hfx, ?_⟩
    rw [hfx]
    exact (Polynomial.algebraMap_intValuedEvalAlgHom Int.cast_injective x p).symm

/-- Non-vacuity of the standing hypotheses of the repaired Theorem 8
(`two_le_natAbs_sub_of_intValuedInt` and `exists_lip_continuation_pair_of_intValuedInt`):
`p(x) = \binom{x}{2} ∈ Polynomial.intValuedInt \ ℤ[x]` on `X = {1}`, `a = 0`, `b = 2` satisfies
all hypotheses simultaneously. -/
theorem exists_intValuedInt_repaired_theorem_eight_witness :
    ∃ (p : Polynomial.intValuedInt) (X : Finset ℤ) (a b : ℤ),
      X.Nonempty ∧
      a ∉ X ∧
      b ∉ X ∧
      a ≠ b ∧
      (p : Polynomial ℚ) ∉ Set.range (Polynomial.map (Int.castRingHom ℚ)) ∧
      (let f : ℤ → ℤ := fun x ↦ Polynomial.intValuedEvalAlgHom Int.cast_injective x p
      interpPoly f (insert a X) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) ∧
      interpPoly f (insert b X) ∈ Set.range (Polynomial.map (Int.castRingHom ℚ)) ∧
      interpPoly f (insert a (insert b X)) ∉ Set.range (Polynomial.map (Int.castRingHom ℚ))) := by
  let p : Polynomial.intValuedInt :=
    ⟨Ring.choose (Polynomial.X : ℚ[X]) 2, Polynomial.ringChoose_X_two_mem_intValued⟩
  let f : ℤ → ℤ := fun x ↦ Polynomial.intValuedEvalAlgHom Int.cast_injective x p
  have hf_nat : ∀ n : ℕ, f (n : ℤ) = (n.choose 2 : ℤ) := by
    intro n
    apply Int.cast_injective (α := ℚ)
    have halg := Polynomial.algebraMap_intValuedEvalAlgHom Int.cast_injective (n : ℤ) p
    have hch : (p : Polynomial ℚ).eval ((n : ℤ) : ℚ) = ((n.choose 2 : ℤ) : ℚ) := by
      rw [Polynomial.eval_intCast_ringChoose_X, Ring.choose_natCast]
    exact halg.trans hch
  refine ⟨p, {1}, 0, 2, ⟨1, Finset.mem_singleton_self 1⟩, by decide, by decide, by decide,
    Polynomial.ringChoose_X_two_notMem_range_map_intCast, ?_, ?_, ?_⟩
  · refine ⟨0, eq_interpPoly_of_degree_lt_of_eval_eq ?_ fun x hx ↦ ?_⟩
    · rw [Polynomial.map_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simpa using congrArg (Int.cast : ℤ → ℚ) (hf_nat 0).symm
      · simpa using congrArg (Int.cast : ℤ → ℚ) (hf_nat 1).symm
  · refine ⟨Polynomial.X - Polynomial.C 1, eq_interpPoly_of_degree_lt_of_eval_eq ?_ fun x hx ↦ ?_⟩
    · rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      refine (Polynomial.degree_sub_le _ _).trans_lt ?_
      rw [Polynomial.degree_X]
      exact max_lt (WithBot.coe_lt_coe.mpr (by decide))
        (Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide)))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · norm_num; exact congrArg (Int.cast : ℤ → ℚ) (hf_nat 2).symm
      · norm_num; exact congrArg (Int.cast : ℤ → ℚ) (hf_nat 1).symm
  · rintro ⟨q, hq⟩
    have hev : ∀ n : ℕ, n ∈ ({0, 2} : Finset ℕ) → q.eval (n : ℤ) = f (n : ℤ) := by
      intro n hn
      apply Int.cast_injective (α := ℚ)
      have hv := congrArg (fun r : Polynomial ℚ ↦ r.eval ((n : ℤ) : ℚ)) hq
      have hx' : (n : ℤ) ∈ insert (0 : ℤ) (insert (2 : ℤ) ({1} : Finset ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl <;> decide
      rw [eval_interpPoly_of_mem f hx', show ((n : ℤ) : ℚ) = Int.castRingHom ℚ (n : ℤ) from rfl,
        Polynomial.eval_map, Polynomial.eval₂_at_apply, eq_intCast] at hv
      exact hv
    have hq0 : q.eval (0 : ℤ) = 0 := (hev 0 (by decide)).trans (hf_nat 0)
    have hq2 : q.eval (2 : ℤ) = 1 := (hev 2 (by decide)).trans (hf_nat 2)
    have hdvd := Polynomial.sub_dvd_eval_sub (2 : ℤ) (0 : ℤ) q
    rw [hq2, hq0] at hdvd
    omega

end Papers.arxiv_2401_17955
