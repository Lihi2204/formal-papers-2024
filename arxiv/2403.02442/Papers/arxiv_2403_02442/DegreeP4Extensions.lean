module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grant Moles, "Non-Abelian extensions of
   degree $p^3$ and $p^4$ in characteristic $p>2$", arXiv:2403.02442 (v1),
   https://arxiv.org/abs/2403.02442v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Papers.arxiv_2403_02442.DegreeP3Extensions
public import Papers.arxiv_2403_02442.DegreeP4Forward
public import Papers.arxiv_2403_02442.DegreeP4Presentation
public import Papers.arxiv_2403_02442.WittPolynomials

import PaperLib.FieldTheory.Galois.ArtinSchreier
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02442.ArtinSchreierScaffold
import Papers.arxiv_2403_02442.GroupPresentations

/-!
# Converse and Equivalence for Degree-$p^4$ Extensions with Group $G_{\vec{a},\vec{b}}$

This module formalizes the sharp converse of Theorem 3.1 under $a_1 b_3 = 0$ and the two-way
equivalence (for arbitrary $a_1 b_3 = 0$ and for Table 1 parameters `IsTable1Param`). Subgroup
lattice structure, the forward construction, and the $a_1 = b_3 = 1$ counterexample live in
`DegreeP4GroupSubgroups`, `DegreeP4Forward`, and `DegreeP4Counterexample`. All results are proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_02442.theorem_3_1_converse_with_generators`,
  `Papers.arxiv_2403_02442.theorem_3_1_converse`: sharp converse establishing Galoisness and an
  explicit Galois-group isomorphism from a degree-$p^4$ Artin–Schreier tower satisfying
  $a_1 b_3 = 0$.
* `Papers.arxiv_2403_02442.theorem_3_1_iff`,
  `Papers.arxiv_2403_02442.theorem_3_1_table1_iff`: two-way characterizations for arbitrary
  parameters satisfying $a_1 b_3 = 0$ and for Table 1 parameters (`IsTable1Param`).

## Source correspondence

* `GaloisResearchPaper.tex`:
  * Section 3, Theorem 3.1, converse direction and Table 1 equivalence (lines 74--106, 236--244,
    291--314): `theorem_3_1_converse_with_generators`, `theorem_3_1_converse`,
    `theorem_3_1_iff`, `theorem_3_1_table1_iff`.

## Formalization Notes

* Section 3, Theorem 3.1 converse (lines 236--244 and 291--314 of
  `GaloisResearchPaper.tex`, `arXiv:2403.02442v1`): Theorem 3.1
  states the parameter bounds $a_0, a_1, b_0, b_1, b_3 \in \{0, 1\}$ and $b_2 \in \{0, 1, \alpha\}$
  without explicitly imposing $a_1 b_3 = 0$ (which is noted in the forward-direction proof on
  line 268 and holds for all Table 1 rows, and is similarly omitted in the proof on line 304).
  The converse fails when $a_1 = b_3 = 1$ (see `DegreeP4Counterexample`). Moreover, on line 279
  and line 293 the proof refers to $a_0 b_3 = 0$, whereas the compatibility identity used on lines
  268 and 304 is $a_1 b_3 = 0$ (several Table 1 rows have $a_0 = b_3 = 1$, and all nine Table 1
  rows satisfy $a_1 b_3 = 0$). Adding $a_1 b_3 = 0$ (or restricting to Table 1 parameters) makes
  the converse true (`theorem_3_1_converse`, `theorem_3_1_table1_iff`).
-/

public section

open Polynomial IntermediateField

namespace Papers.arxiv_2403_02442

/-! ### 1. Converse Helpers, Automorphism Relations, and Lift Bijectivity -/

private lemma aut_map_zmodCast4 {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    {p : ℕ} [CharP L p] (σ : Gal(L/K₀)) (c : ZMod p) :
    σ (ZMod.cast c : L) = (ZMod.cast c : L) :=
  RingHom.map_zmodCast σ.toRingHom c

private lemma aut_wittC₁Eval_fix {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    {p : ℕ} [CharP L p] (σ : Gal(L/K₀)) {x : L} (hσx : σ x = x) :
    σ (wittC₁Eval p x) = wittC₁Eval p x := by
  change σ.toRingHom (wittC₁Eval p x) = wittC₁Eval p x
  rw [map_wittC₁Eval p σ.toRingHom]
  change wittC₁Eval p (σ x) = wittC₁Eval p x
  rw [hσx]

private lemma zmodCast_mul_eq_zero_of_mul_eq_zero {L : Type*} [Field L] {p : ℕ} [CharP L p]
    {a b : ZMod p} (hab : a * b = 0) : (ZMod.cast a : L) * (ZMod.cast b : L) = 0 := by
  rw [← ZMod.castHom_apply (h := dvd_rfl) a, ← ZMod.castHom_apply (h := dvd_rfl) b,
    ← map_mul, hab, map_zero]

private lemma wittD₁Eval_add_one_eq_add_wp {L : Type*} [Field L] {p : ℕ} [Fact p.Prime]
    [CharP L p] (x : L) :
    wittD₁Eval p (x + 1) = wittD₁Eval p x + ((wittC₁Eval p x) ^ p - wittC₁Eval p x) := by
  have h := wp_wittC₁Eval p x
  linear_combination -h

private lemma binomTwoEval_add_one_eq {L : Type*} [Field L] {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) [CharP L p] (x : L) :
    binomTwoEval p (x + 1) = binomTwoEval p x + x := by
  have h := binomTwoEval_add_one_sub hp x
  linear_combination h

private lemma sum_range_natCast_eq_zero_of_odd' {L : Type*} [Field L] {p : ℕ}
    (hp_prime : p.Prime) (hp : p ≠ 2) [CharP L p] :
    (∑ j ∈ Finset.range p, (j : L)) = 0 := by
  have htwo : (2 : L) ≠ 0 := by
    intro h2
    have hdvd := (CharP.cast_eq_zero_iff L p 2).mp h2
    have hp_ge3 : 3 ≤ p := by
      rcases hp_prime.eq_two_or_odd with rfl | hodd
      · exact (hp rfl).elim
      · have h2p := hp_prime.two_le; omega
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have hdiv : 2 * (p * (p - 1) / 2) = p * (p - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd
  have hid : (2 : L) * ∑ j ∈ Finset.range p, (j : L) = (p : L) * ((p : L) - 1) := by
    rw [← Nat.cast_ofNat, ← Nat.cast_sum, Finset.sum_range_id, ← Nat.cast_mul, hdiv]
    cases p with
    | zero => exact (hp_prime.ne_zero rfl).elim
    | succ p' => push_cast; ring
  rw [CharP.cast_eq_zero L p, zero_mul] at hid
  exact (mul_eq_zero.mp hid).resolve_left htwo

private lemma pow_aut_x₃_eq_add_sum {K₀ K₄ : Type*} [Field K₀] [Field K₄] [Algebra K₀ K₄]
    {p : ℕ} [CharP K₄ p] {a₀ a₁ : ZMod p} {x₁ x₂ x₃ : K₄} {g₁ : Gal(K₄/K₀)}
    (hg₁x₁ : g₁ x₁ = x₁ + 1) (hg₁x₂ : g₁ x₂ = x₂)
    (hg₁x₃ : g₁ x₃ = x₃ + (ZMod.cast a₀ : K₄) * x₂ + (ZMod.cast a₁ : K₄) * wittC₁Eval p x₁)
    (j : ℕ) :
    (g₁ ^ j) x₃ = x₃ + (j : K₄) * ((ZMod.cast a₀ : K₄) * x₂) +
      (ZMod.cast a₁ : K₄) * ∑ i ∈ Finset.range j, wittC₁Eval p (x₁ + i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpow₁_C₁ : ∀ i : ℕ, g₁ (wittC₁Eval p (x₁ + i)) =
        wittC₁Eval p (x₁ + ((i + 1 : ℕ) : K₄)) := fun i ↦ by
      change g₁.toRingHom (wittC₁Eval p (x₁ + i)) = _
      rw [map_wittC₁Eval p g₁.toRingHom, map_add, map_natCast]
      change wittC₁Eval p (g₁ x₁ + i) = _
      rw [hg₁x₁, Nat.cast_add, Nat.cast_one]
      ring_nf
    have hsum_shift : ∑ i ∈ Finset.range j, g₁ (wittC₁Eval p (x₁ + i)) =
        ∑ i ∈ Finset.range j, wittC₁Eval p (x₁ + ((i + 1 : ℕ) : K₄)) :=
      Finset.sum_congr rfl fun i _ ↦ hpow₁_C₁ i
    have hsum_succ : wittC₁Eval p x₁ +
        ∑ i ∈ Finset.range j, wittC₁Eval p (x₁ + ((i + 1 : ℕ) : K₄)) =
        ∑ i ∈ Finset.range (j + 1), wittC₁Eval p (x₁ + i) := by
      rw [Finset.sum_range_succ' (fun i ↦ wittC₁Eval p (x₁ + i)) j, Nat.cast_zero,
        add_zero, add_comm]
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_add, map_add, hg₁x₃, map_mul, map_mul,
      map_natCast, aut_map_zmodCast4 g₁ a₀, hg₁x₂, map_mul, aut_map_zmodCast4 g₁ a₁,
      map_sum, hsum_shift]
    calc x₃ + (ZMod.cast a₀ : K₄) * x₂ + (ZMod.cast a₁ : K₄) * wittC₁Eval p x₁ +
          (j : K₄) * ((ZMod.cast a₀ : K₄) * x₂) +
          (ZMod.cast a₁ : K₄) *
            ∑ i ∈ Finset.range j, wittC₁Eval p (x₁ + ((i + 1 : ℕ) : K₄))
        = x₃ + ((j + 1 : ℕ) : K₄) * ((ZMod.cast a₀ : K₄) * x₂) +
            (ZMod.cast a₁ : K₄) * (wittC₁Eval p x₁ +
              ∑ i ∈ Finset.range j, wittC₁Eval p (x₁ + ((i + 1 : ℕ) : K₄))) := by
            push_cast; ring
      _ = _ := by rw [hsum_succ]

private lemma degreeP4_aut_relations_of_gen_eq {K₀ K₄ : Type*} [Field K₀] [Field K₄]
    [Algebra K₀ K₄] {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) [CharP K₀ p] [CharP K₄ p]
    {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (hab : a₁ * b₃ = 0)
    {x₁ x₂ x₃ x₄ : K₄} (htop : IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set K₄) = ⊤)
    {g₁ g₂ g₃ g₄ : Gal(K₄/K₀)}
    (hg₁x₁ : g₁ x₁ = x₁ + 1) (hg₁x₂ : g₁ x₂ = x₂)
    (hg₁x₃ : g₁ x₃ = x₃ + (ZMod.cast a₀ : K₄) * x₂ + (ZMod.cast a₁ : K₄) * wittC₁Eval p x₁)
    (hg₁x₄ : g₁ x₄ = x₄ + (ZMod.cast b₀ : K₄) * x₂ + (ZMod.cast b₁ : K₄) * wittC₁Eval p x₁ +
      (ZMod.cast b₃ : K₄) * x₃)
    (hg₂x₁ : g₂ x₁ = x₁) (hg₂x₂ : g₂ x₂ = x₂ + 1) (hg₂x₃ : g₂ x₃ = x₃)
    (hg₂x₄ : g₂ x₄ = x₄ + (ZMod.cast b₂ : K₄) * wittC₁Eval p x₂)
    (hg₃x₁ : g₃ x₁ = x₁) (hg₃x₂ : g₃ x₂ = x₂) (hg₃x₃ : g₃ x₃ = x₃ + 1) (hg₃x₄ : g₃ x₄ = x₄)
    (hg₄x₁ : g₄ x₁ = x₁) (hg₄x₂ : g₄ x₂ = x₂) (hg₄x₃ : g₄ x₃ = x₃) (hg₄x₄ : g₄ x₄ = x₄ + 1) :
    g₁ ^ p = g₃ ^ a₁.val * g₄ ^ b₁.val ∧
    g₂ ^ p = g₄ ^ b₂.val ∧
    g₃ ^ p = 1 ∧
    g₄ ^ p = 1 ∧
    g₄ * g₁ = g₁ * g₄ ∧
    g₄ * g₂ = g₂ * g₄ ∧
    g₄ * g₃ = g₃ * g₄ ∧
    g₃ * g₂ = g₂ * g₃ ∧
    g₃ * g₁ = g₁ * g₃ * g₄ ^ b₃.val ∧
    g₂ * g₁ = g₁ * g₂ * g₃ ^ a₀.val * g₄ ^ b₀.val := by
  have hp_prime : p.Prime := Fact.out
  have hg₁x₁_sub : g₁ x₁ - x₁ = 1 := sub_eq_iff_eq_add'.mpr hg₁x₁
  have hg₂x₂_sub : g₂ x₂ - x₂ = 1 := sub_eq_iff_eq_add'.mpr hg₂x₂
  have hg₃x₃_sub : g₃ x₃ - x₃ = 1 := sub_eq_iff_eq_add'.mpr hg₃x₃
  have hg₄x₄_sub : g₄ x₄ - x₄ = 1 := sub_eq_iff_eq_add'.mpr hg₄x₄
  have hg₄_pow_fix (k : ℕ) :
      (g₄ ^ k) x₁ = x₁ ∧ (g₄ ^ k) x₂ = x₂ ∧ (g₄ ^ k) x₃ = x₃ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
        ih.1, ih.2.1, ih.2.2, hg₄x₁, hg₄x₂, hg₄x₃]
      exact ⟨rfl, rfl, rfl⟩
  have hg₃_pow_fix (k : ℕ) :
      (g₃ ^ k) x₁ = x₁ ∧ (g₃ ^ k) x₂ = x₂ ∧ (g₃ ^ k) x₄ = x₄ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
        ih.1, ih.2.1, ih.2.2, hg₃x₁, hg₃x₂, hg₃x₄]
      exact ⟨rfl, rfl, rfl⟩
  have hg₂_pow_fix (k : ℕ) : (g₂ ^ k) x₁ = x₁ ∧ (g₂ ^ k) x₃ = x₃ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih.1, ih.2, hg₂x₁, hg₂x₃]
      exact ⟨rfl, rfl⟩
  have hg₁_pow_fix₂ (k : ℕ) : (g₁ ^ k) x₂ = x₂ := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hg₁x₂]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine algEquiv_ext_of_adjoin_four htop ?_ ?_ ?_ ?_
    · rw [aut_pow_apply_of_sub_eq_one hg₁x₁_sub p, CharP.cast_eq_zero K₄ p, add_zero,
        AlgEquiv.mul_apply, (hg₄_pow_fix b₁.val).1, (hg₃_pow_fix a₁.val).1]
    · rw [hg₁_pow_fix₂ p, AlgEquiv.mul_apply, (hg₄_pow_fix b₁.val).2.1, (hg₃_pow_fix a₁.val).2.1]
    · have hg₁x₃_sub : g₁ x₃ - x₃ =
          (ZMod.cast a₀ : K₄) * x₂ + (ZMod.cast a₁ : K₄) * wittC₁Eval p x₁ := by
        rw [hg₁x₃]; ring
      have hterm (j : ℕ) :
          (g₁ ^ j) ((ZMod.cast a₀ : K₄) * x₂ + (ZMod.cast a₁ : K₄) * wittC₁Eval p x₁) =
            (ZMod.cast a₀ : K₄) * x₂ +
              (ZMod.cast a₁ : K₄) * (g₁ ^ j) (wittC₁Eval p x₁) := by
        rw [map_add, map_mul, map_mul, aut_map_zmodCast4 (g₁ ^ j) a₀,
          aut_map_zmodCast4 (g₁ ^ j) a₁, hg₁_pow_fix₂ j]
      rw [aut_pow_apply_eq_add_sum_range hg₁x₃_sub p, Finset.sum_congr rfl fun j _ ↦ hterm j,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        CharP.cast_eq_zero K₄ p, zero_mul, zero_add, ← Finset.mul_sum,
        sum_pow_aut_wittC₁Eval_eq_one g₁ hg₁x₁_sub, mul_one, AlgEquiv.mul_apply,
        (hg₄_pow_fix b₁.val).2.2, aut_zmod_pow_apply_of_sub_eq_one hg₃x₃_sub a₁]
    · have hg₁x₄_sub : g₁ x₄ - x₄ =
          (ZMod.cast b₀ : K₄) * x₂ + (ZMod.cast b₁ : K₄) * wittC₁Eval p x₁ +
            (ZMod.cast b₃ : K₄) * x₃ := by
        rw [hg₁x₄]; ring
      have ha₁b₃ : (ZMod.cast b₃ : K₄) * (ZMod.cast a₁ : K₄) = 0 := by
        rw [mul_comm]; exact zmodCast_mul_eq_zero_of_mul_eq_zero hab
      have hterm (j : ℕ) :
          (g₁ ^ j) ((ZMod.cast b₀ : K₄) * x₂ + (ZMod.cast b₁ : K₄) * wittC₁Eval p x₁ +
            (ZMod.cast b₃ : K₄) * x₃) =
            (ZMod.cast b₀ : K₄) * x₂ + (ZMod.cast b₁ : K₄) * (g₁ ^ j) (wittC₁Eval p x₁) +
              (ZMod.cast b₃ : K₄) * x₃ +
              (j : K₄) * ((ZMod.cast b₃ : K₄) * ((ZMod.cast a₀ : K₄) * x₂)) := by
        rw [map_add, map_add, map_mul, map_mul, map_mul, aut_map_zmodCast4 (g₁ ^ j) b₀,
          aut_map_zmodCast4 (g₁ ^ j) b₁, aut_map_zmodCast4 (g₁ ^ j) b₃, hg₁_pow_fix₂ j,
          pow_aut_x₃_eq_add_sum hg₁x₁ hg₁x₂ hg₁x₃ j]
        calc (ZMod.cast b₀ : K₄) * x₂ + (ZMod.cast b₁ : K₄) * (g₁ ^ j) (wittC₁Eval p x₁) +
              (ZMod.cast b₃ : K₄) * (x₃ + (j : K₄) * ((ZMod.cast a₀ : K₄) * x₂) +
                (ZMod.cast a₁ : K₄) * ∑ i ∈ Finset.range j, wittC₁Eval p (x₁ + i))
            = (ZMod.cast b₀ : K₄) * x₂ + (ZMod.cast b₁ : K₄) * (g₁ ^ j) (wittC₁Eval p x₁) +
                (ZMod.cast b₃ : K₄) * x₃ +
                (j : K₄) * ((ZMod.cast b₃ : K₄) * ((ZMod.cast a₀ : K₄) * x₂)) +
                ((ZMod.cast b₃ : K₄) * (ZMod.cast a₁ : K₄)) *
                  ∑ i ∈ Finset.range j, wittC₁Eval p (x₁ + i) := by ring
          _ = _ := by rw [ha₁b₃, zero_mul, add_zero]
      have hg₃_cast : (g₃ ^ a₁.val) (ZMod.cast b₁ : K₄) = (ZMod.cast b₁ : K₄) :=
        aut_map_zmodCast4 (g₃ ^ a₁.val) b₁
      rw [aut_pow_apply_eq_add_sum_range hg₁x₄_sub p, Finset.sum_congr rfl fun j _ ↦ hterm j,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul,
        CharP.cast_eq_zero K₄ p, zero_mul, zero_mul, ← Finset.mul_sum,
        sum_pow_aut_wittC₁Eval_eq_one g₁ hg₁x₁_sub, mul_one, ← Finset.sum_mul,
        sum_range_natCast_eq_zero_of_odd' hp_prime hp, zero_mul, AlgEquiv.mul_apply,
        aut_zmod_pow_apply_of_sub_eq_one hg₄x₄_sub b₁, map_add, hg₃_cast,
        (hg₃_pow_fix a₁.val).2.2]
      ring
  · refine algEquiv_ext_of_adjoin_four htop ?_ ?_ ?_ ?_
    · rw [(hg₂_pow_fix p).1, (hg₄_pow_fix b₂.val).1]
    · rw [aut_pow_apply_of_sub_eq_one hg₂x₂_sub p, CharP.cast_eq_zero K₄ p, add_zero,
        (hg₄_pow_fix b₂.val).2.1]
    · rw [(hg₂_pow_fix p).2, (hg₄_pow_fix b₂.val).2.2]
    · have hg₂x₄_sub : g₂ x₄ - x₄ = (ZMod.cast b₂ : K₄) * wittC₁Eval p x₂ := by
        rw [hg₂x₄]; ring
      have hterm (j : ℕ) : (g₂ ^ j) ((ZMod.cast b₂ : K₄) * wittC₁Eval p x₂) =
          (ZMod.cast b₂ : K₄) * (g₂ ^ j) (wittC₁Eval p x₂) := by
        rw [map_mul, aut_map_zmodCast4 (g₂ ^ j) b₂]
      rw [aut_pow_apply_eq_add_sum_range hg₂x₄_sub p, Finset.sum_congr rfl fun j _ ↦ hterm j,
        ← Finset.mul_sum, sum_pow_aut_wittC₁Eval_eq_one g₂ hg₂x₂_sub, mul_one,
        aut_zmod_pow_apply_of_sub_eq_one hg₄x₄_sub b₂]
  · refine algEquiv_ext_of_adjoin_four htop ?_ ?_ ?_ ?_
    · exact (hg₃_pow_fix p).1
    · exact (hg₃_pow_fix p).2.1
    · rw [aut_pow_apply_of_sub_eq_one hg₃x₃_sub p, CharP.cast_eq_zero K₄ p, add_zero,
        AlgEquiv.one_apply]
    · exact (hg₃_pow_fix p).2.2
  · refine algEquiv_ext_of_adjoin_four htop ?_ ?_ ?_ ?_
    · exact (hg₄_pow_fix p).1
    · exact (hg₄_pow_fix p).2.1
    · exact (hg₄_pow_fix p).2.2
    · rw [aut_pow_apply_of_sub_eq_one hg₄x₄_sub p, CharP.cast_eq_zero K₄ p, add_zero,
        AlgEquiv.one_apply]
  · refine algEquiv_ext_of_adjoin_four htop ?_ ?_ ?_ ?_
    · simp [AlgEquiv.mul_apply, hg₁x₁, hg₄x₁]
    · simp [AlgEquiv.mul_apply, hg₁x₂, hg₄x₂]
    · simp only [AlgEquiv.mul_apply, hg₁x₃, hg₄x₃, map_add, map_mul, aut_map_zmodCast4 g₄,
        hg₄x₂, aut_wittC₁Eval_fix g₄ hg₄x₁]
    · simp only [AlgEquiv.mul_apply, hg₁x₄, hg₄x₄, map_add, map_mul, map_one,
        aut_map_zmodCast4 g₄, hg₄x₂, aut_wittC₁Eval_fix g₄ hg₄x₁, hg₄x₃]
      ring
  · refine algEquiv_ext_of_adjoin_four htop ?_ ?_ ?_ ?_
    · simp [AlgEquiv.mul_apply, hg₂x₁, hg₄x₁]
    · simp [AlgEquiv.mul_apply, hg₂x₂, hg₄x₂]
    · simp [AlgEquiv.mul_apply, hg₂x₃, hg₄x₃]
    · simp only [AlgEquiv.mul_apply, hg₂x₄, hg₄x₄, map_add, map_mul, map_one,
        aut_map_zmodCast4 g₄, aut_wittC₁Eval_fix g₄ hg₄x₂]
      ring
  · refine algEquiv_ext_of_adjoin_four htop ?_ ?_ ?_ ?_
    · simp [AlgEquiv.mul_apply, hg₃x₁, hg₄x₁]
    · simp [AlgEquiv.mul_apply, hg₃x₂, hg₄x₂]
    · simp [AlgEquiv.mul_apply, hg₃x₃, hg₄x₃]
    · simp [AlgEquiv.mul_apply, hg₃x₄, hg₄x₄]
  · refine algEquiv_ext_of_adjoin_four htop ?_ ?_ ?_ ?_
    · simp [AlgEquiv.mul_apply, hg₂x₁, hg₃x₁]
    · simp [AlgEquiv.mul_apply, hg₂x₂, hg₃x₂]
    · simp [AlgEquiv.mul_apply, hg₂x₃, hg₃x₃]
    · simp only [AlgEquiv.mul_apply, hg₂x₄, hg₃x₄, map_add, map_mul, aut_map_zmodCast4 g₃,
        aut_wittC₁Eval_fix g₃ hg₃x₂]
  · refine algEquiv_ext_of_adjoin_four htop ?_ ?_ ?_ ?_
    · simp [AlgEquiv.mul_apply, (hg₄_pow_fix b₃.val).1, hg₃x₁, hg₁x₁]
    · simp [AlgEquiv.mul_apply, (hg₄_pow_fix b₃.val).2.1, hg₃x₂, hg₁x₂]
    · simp only [AlgEquiv.mul_apply, (hg₄_pow_fix b₃.val).2.2, hg₃x₃, hg₁x₃, map_add, map_mul,
        map_one, aut_map_zmodCast4 g₃, hg₃x₂, aut_wittC₁Eval_fix g₃ hg₃x₁]
      ring
    · simp only [AlgEquiv.mul_apply, aut_zmod_pow_apply_of_sub_eq_one hg₄x₄_sub b₃, map_add,
        hg₃x₄, aut_map_zmodCast4 g₃, aut_map_zmodCast4 g₁, hg₁x₄, map_mul, hg₃x₂,
        aut_wittC₁Eval_fix g₃ hg₃x₁, hg₃x₃]
      ring
  · refine algEquiv_ext_of_adjoin_four htop ?_ ?_ ?_ ?_
    · simp [AlgEquiv.mul_apply, (hg₄_pow_fix b₀.val).1, (hg₃_pow_fix a₀.val).1, hg₂x₁, hg₁x₁]
    · simp [AlgEquiv.mul_apply, (hg₄_pow_fix b₀.val).2.1, (hg₃_pow_fix a₀.val).2.1, hg₂x₂, hg₁x₂]
    · simp only [AlgEquiv.mul_apply, (hg₄_pow_fix b₀.val).2.2,
        aut_zmod_pow_apply_of_sub_eq_one hg₃x₃_sub a₀, map_add, hg₂x₃, aut_map_zmodCast4 g₂,
        aut_map_zmodCast4 g₁, hg₁x₃, map_mul, hg₂x₂, aut_wittC₁Eval_fix g₂ hg₂x₁]
      ring
    · have h1w : g₁ (wittC₁Eval p x₂) = wittC₁Eval p x₂ := aut_wittC₁Eval_fix g₁ hg₁x₂
      have h2w : g₂ (wittC₁Eval p x₁) = wittC₁Eval p x₁ := aut_wittC₁Eval_fix g₂ hg₂x₁
      have hg₃_cast : (g₃ ^ a₀.val) (ZMod.cast b₀ : K₄) = (ZMod.cast b₀ : K₄) :=
        aut_map_zmodCast4 (g₃ ^ a₀.val) b₀
      simp only [AlgEquiv.mul_apply, aut_zmod_pow_apply_of_sub_eq_one hg₄x₄_sub b₀, map_add,
        (hg₃_pow_fix a₀.val).2.2, hg₃_cast, hg₂x₄, h1w, h2w,
        aut_map_zmodCast4 g₂, aut_map_zmodCast4 g₁, hg₁x₄, map_mul, hg₂x₂, hg₂x₃]
      ring

private lemma degreeP4_liftHom_bijective_of_gen_eq {K₀ K₄ : Type*} [Field K₀] [Field K₄]
    [Algebra K₀ K₄] {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) [CharP K₀ p] [CharP K₄ p]
    (hdeg : Module.finrank K₀ K₄ = p ^ 4)
    {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (hab : a₁ * b₃ = 0)
    {x₁ x₂ x₃ x₄ : K₄} (htop : IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set K₄) = ⊤)
    {g₁ g₂ g₃ g₄ : Gal(K₄/K₀)}
    (hg₁x₁ : g₁ x₁ = x₁ + 1) (hg₁x₂ : g₁ x₂ = x₂)
    (hg₁x₃ : g₁ x₃ = x₃ + (ZMod.cast a₀ : K₄) * x₂ + (ZMod.cast a₁ : K₄) * wittC₁Eval p x₁)
    (hg₁x₄ : g₁ x₄ = x₄ + (ZMod.cast b₀ : K₄) * x₂ + (ZMod.cast b₁ : K₄) * wittC₁Eval p x₁ +
      (ZMod.cast b₃ : K₄) * x₃)
    (hg₂x₁ : g₂ x₁ = x₁) (hg₂x₂ : g₂ x₂ = x₂ + 1) (hg₂x₃ : g₂ x₃ = x₃)
    (hg₂x₄ : g₂ x₄ = x₄ + (ZMod.cast b₂ : K₄) * wittC₁Eval p x₂)
    (hg₃x₁ : g₃ x₁ = x₁) (hg₃x₂ : g₃ x₂ = x₂) (hg₃x₃ : g₃ x₃ = x₃ + 1) (hg₃x₄ : g₃ x₄ = x₄)
    (hg₄x₁ : g₄ x₁ = x₁) (hg₄x₂ : g₄ x₂ = x₂) (hg₄x₃ : g₄ x₃ = x₃) (hg₄x₄ : g₄ x₄ = x₄ + 1) :
    IsGalois K₀ K₄ ∧
      ∃ φ : Gal(K₄/K₀) ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃,
        φ.symm (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃) = g₁ ∧
        φ.symm (.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃) = g₂ ∧
        φ.symm (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃) = g₃ ∧
        φ.symm (.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃) = g₄ := by
  have hp_prime : p.Prime := Fact.out
  let _ : FiniteDimensional K₀ K₄ := Module.finite_of_finrank_pos (hdeg ▸ pow_pos hp_prime.pos 4)
  obtain ⟨hrel₁, hrel₂, hrel₃, hrel₄, hrel₄₁, hrel₄₂, hrel₄₃, hrel₃₂, hrel₃₁, hrel₂₁⟩ :=
    degreeP4_aut_relations_of_gen_eq hp hab htop hg₁x₁ hg₁x₂ hg₁x₃ hg₁x₄
      hg₂x₁ hg₂x₂ hg₂x₃ hg₂x₄ hg₃x₁ hg₃x₂ hg₃x₃ hg₃x₄ hg₄x₁ hg₄x₂ hg₄x₃ hg₄x₄
  let f : DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ →* Gal(K₄/K₀) :=
    DegreeP4Group.liftHom g₁ g₂ g₃ g₄ hrel₁ hrel₂ hrel₃ hrel₄ hrel₄₁ hrel₄₂ hrel₄₃ hrel₃₂ hrel₃₁
      hrel₂₁
  have hg₁x₁_sub : g₁ x₁ - x₁ = 1 := sub_eq_iff_eq_add'.mpr hg₁x₁
  have hg₂x₂_sub : g₂ x₂ - x₂ = 1 := sub_eq_iff_eq_add'.mpr hg₂x₂
  have hg₃x₃_sub : g₃ x₃ - x₃ = 1 := sub_eq_iff_eq_add'.mpr hg₃x₃
  have hg₄x₄_sub : g₄ x₄ - x₄ = 1 := sub_eq_iff_eq_add'.mpr hg₄x₄
  have hg₄_pow_fix (k : ℕ) : (g₄ ^ k) x₁ = x₁ ∧ (g₄ ^ k) x₂ = x₂ ∧ (g₄ ^ k) x₃ = x₃ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
        ih.1, ih.2.1, ih.2.2, hg₄x₁, hg₄x₂, hg₄x₃]
      exact ⟨rfl, rfl, rfl⟩
  have hg₃_pow_fix (k : ℕ) : (g₃ ^ k) x₁ = x₁ ∧ (g₃ ^ k) x₂ = x₂ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih.1, ih.2, hg₃x₁, hg₃x₂]
      exact ⟨rfl, rfl⟩
  have hg₂_pow_fix₁ (k : ℕ) : (g₂ ^ k) x₁ = x₁ := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hg₂x₁]
  have hf_inj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro γ hγ
    obtain ⟨⟨e₁, e₂, e₃, e₄⟩, rfl⟩ := DegreeP4Group.normalFormMap_surjective p a₀ a₁ b₀ b₁ b₂ b₃ γ
    rw [MonoidHom.mem_ker, DegreeP4Group.normalFormMap_def, map_mul, map_mul, map_mul,
      map_pow, map_pow, map_pow, map_pow, DegreeP4Group.liftHom_σ₁, DegreeP4Group.liftHom_σ₂,
      DegreeP4Group.liftHom_σ₃, DegreeP4Group.liftHom_σ₄] at hγ
    have he₁ : e₁ = 0 := by
      have hx := AlgEquiv.congr_fun hγ x₁
      simp only [AlgEquiv.mul_apply, AlgEquiv.one_apply, (hg₄_pow_fix e₄.val).1,
        (hg₃_pow_fix e₃.val).1, hg₂_pow_fix₁ e₂.val,
        aut_zmod_pow_apply_of_sub_eq_one hg₁x₁_sub e₁] at hx
      have h0 : (ZMod.cast e₁ : K₄) = (ZMod.cast (0 : ZMod p) : K₄) := by
        rw [ZMod.cast_zero]; linear_combination hx
      exact ZMod.castHom_injective K₄ h0
    subst he₁
    rw [ZMod.val_zero, pow_zero, one_mul] at hγ
    have he₂ : e₂ = 0 := by
      have hx := AlgEquiv.congr_fun hγ x₂
      simp only [AlgEquiv.mul_apply, AlgEquiv.one_apply, (hg₄_pow_fix e₄.val).2.1,
        (hg₃_pow_fix e₃.val).2, aut_zmod_pow_apply_of_sub_eq_one hg₂x₂_sub e₂] at hx
      have h0 : (ZMod.cast e₂ : K₄) = (ZMod.cast (0 : ZMod p) : K₄) := by
        rw [ZMod.cast_zero]; linear_combination hx
      exact ZMod.castHom_injective K₄ h0
    subst he₂
    rw [ZMod.val_zero, pow_zero, one_mul] at hγ
    have he₃ : e₃ = 0 := by
      have hx := AlgEquiv.congr_fun hγ x₃
      simp only [AlgEquiv.mul_apply, AlgEquiv.one_apply, (hg₄_pow_fix e₄.val).2.2,
        aut_zmod_pow_apply_of_sub_eq_one hg₃x₃_sub e₃] at hx
      have h0 : (ZMod.cast e₃ : K₄) = (ZMod.cast (0 : ZMod p) : K₄) := by
        rw [ZMod.cast_zero]; linear_combination hx
      exact ZMod.castHom_injective K₄ h0
    subst he₃
    rw [ZMod.val_zero, pow_zero, one_mul] at hγ
    have he₄ : e₄ = 0 := by
      have hx := AlgEquiv.congr_fun hγ x₄
      simp only [AlgEquiv.one_apply, aut_zmod_pow_apply_of_sub_eq_one hg₄x₄_sub e₄] at hx
      have h0 : (ZMod.cast e₄ : K₄) = (ZMod.cast (0 : ZMod p) : K₄) := by
        rw [ZMod.cast_zero]; linear_combination hx
      exact ZMod.castHom_injective K₄ h0
    subst he₄
    exact DegreeP4Group.normalFormMap_zero p a₀ a₁ b₀ b₁ b₂ b₃
  have hdvd : Nat.card Gal(K₄/K₀) ∣ p ^ 4 := hdeg ▸ card_aut_dvd_finrank
  have hcard_le : Nat.card Gal(K₄/K₀) ≤ p ^ 4 := Nat.le_of_dvd (pow_pos hp_prime.pos 4) hdvd
  have hfin_aut : Finite Gal(K₄/K₀) :=
    Nat.finite_of_card_ne_zero fun h0 ↦ by
      rw [h0] at hdvd
      exact (pow_pos hp_prime.pos 4).ne' (zero_dvd_iff.mp hdvd)
  have hcard_ge : p ^ 4 ≤ Nat.card Gal(K₄/K₀) := by
    rw [← DegreeP4Group.natCard_of_mul_eq_zero hp hab]
    exact Nat.card_le_card_of_injective f hf_inj
  have hcard_aut : Nat.card Gal(K₄/K₀) = p ^ 4 := le_antisymm hcard_le hcard_ge
  have hgal : IsGalois K₀ K₄ :=
    IsGalois.of_card_aut_eq_finrank K₀ K₄ (hcard_aut.trans hdeg.symm)
  let _ := Fintype.ofFinite (DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃)
  let _ := Fintype.ofFinite Gal(K₄/K₀)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          DegreeP4Group.natCard_of_mul_eq_zero hp hab, hcard_aut]⟩
  let φ : Gal(K₄/K₀) ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃ := (MulEquiv.ofBijective f hf_bij).symm
  refine ⟨hgal, φ, ?_, ?_, ?_, ?_⟩
  · exact DegreeP4Group.liftHom_σ₁ g₁ g₂ g₃ g₄ hrel₁ hrel₂ hrel₃ hrel₄ hrel₄₁ hrel₄₂ hrel₄₃ hrel₃₂
      hrel₃₁ hrel₂₁
  · exact DegreeP4Group.liftHom_σ₂ g₁ g₂ g₃ g₄ hrel₁ hrel₂ hrel₃ hrel₄ hrel₄₁ hrel₄₂ hrel₄₃ hrel₃₂
      hrel₃₁ hrel₂₁
  · exact DegreeP4Group.liftHom_σ₃ g₁ g₂ g₃ g₄ hrel₁ hrel₂ hrel₃ hrel₄ hrel₄₁ hrel₄₂ hrel₄₃ hrel₃₂
      hrel₃₁ hrel₂₁
  · exact DegreeP4Group.liftHom_σ₄ g₁ g₂ g₃ g₄ hrel₁ hrel₂ hrel₃ hrel₄ hrel₄₁ hrel₄₂ hrel₄₃ hrel₃₂
      hrel₃₁ hrel₂₁

private lemma exists_degreeP4_converse_lifts {K₀ K₄ : Type*} [Field K₀] [Field K₄]
    [Algebra K₀ K₄] {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) [CharP K₀ p] [CharP K₄ p]
    {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (hab : a₁ * b₃ = 0)
    {x₁ x₂ x₃ x₄ : K₄} {β₁ β₂ β₃ β₄ : K₀}
    (htop_sup : K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯ ⊔ K₀⟮x₄⟯ = ⊤)
    (hdeg_K₃ : Module.finrank K₀ ↥(K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯) = p ^ 3)
    (hx₄_not_K₃ : x₄ ∉ K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯)
    (hwp₁ : x₁ ^ p - x₁ = algebraMap K₀ K₄ β₁)
    (hwp₂ : x₂ ^ p - x₂ = algebraMap K₀ K₄ β₂)
    (hwp₃ : x₃ ^ p - x₃ =
      (ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
        (ZMod.cast a₁ : K₄) * wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃)
    (hwp₄ : x₄ ^ p - x₄ =
      (ZMod.cast b₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
        (ZMod.cast b₁ : K₄) * wittD₁Eval p x₁ +
        (ZMod.cast b₂ : K₄) * wittD₁Eval p x₂ +
        (ZMod.cast b₃ : K₄) *
          ((ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * binomTwoEval p x₁ +
            algebraMap K₀ K₄ β₃ * x₁) +
        algebraMap K₀ K₄ β₄) :
    ∃ g₁ g₂ g₃ g₄ : Gal(K₄/K₀),
      (g₁ x₁ = x₁ + 1 ∧ g₁ x₂ = x₂ ∧
        g₁ x₃ = x₃ + (ZMod.cast a₀ : K₄) * x₂ + (ZMod.cast a₁ : K₄) * wittC₁Eval p x₁ ∧
        g₁ x₄ = x₄ + (ZMod.cast b₀ : K₄) * x₂ + (ZMod.cast b₁ : K₄) * wittC₁Eval p x₁ +
          (ZMod.cast b₃ : K₄) * x₃) ∧
      (g₂ x₁ = x₁ ∧ g₂ x₂ = x₂ + 1 ∧ g₂ x₃ = x₃ ∧
        g₂ x₄ = x₄ + (ZMod.cast b₂ : K₄) * wittC₁Eval p x₂) ∧
      (g₃ x₁ = x₁ ∧ g₃ x₂ = x₂ ∧ g₃ x₃ = x₃ + 1 ∧ g₃ x₄ = x₄) ∧
      (g₄ x₁ = x₁ ∧ g₄ x₂ = x₂ ∧ g₄ x₃ = x₃ ∧ g₄ x₄ = x₄ + 1) := by
  let K₃ : IntermediateField K₀ K₄ := K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯
  let _ : CharP K₃ p := charP_of_injective_algebraMap (algebraMap K₀ K₃).injective p
  have hx₁_K₃ : x₁ ∈ K₃ :=
    (le_sup_left : K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ≤ K₃)
      ((le_sup_left : K₀⟮x₁⟯ ≤ K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯) (IntermediateField.mem_adjoin_simple_self K₀ x₁))
  have hx₂_K₃ : x₂ ∈ K₃ :=
    (le_sup_left : K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ≤ K₃)
      ((le_sup_right : K₀⟮x₂⟯ ≤ K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯) (IntermediateField.mem_adjoin_simple_self K₀ x₂))
  have hx₃_K₃ : x₃ ∈ K₃ :=
    (le_sup_right : K₀⟮x₃⟯ ≤ K₃) (IntermediateField.mem_adjoin_simple_self K₀ x₃)
  let y₁ : K₃ := ⟨x₁, hx₁_K₃⟩
  let y₂ : K₃ := ⟨x₂, hx₂_K₃⟩
  let y₃ : K₃ := ⟨x₃, hx₃_K₃⟩
  let u₄_K₃ : K₃ :=
    (ZMod.cast b₀ : K₃) * algebraMap K₀ K₃ β₂ * y₁ +
      (ZMod.cast b₁ : K₃) * wittD₁Eval p y₁ +
      (ZMod.cast b₂ : K₃) * wittD₁Eval p y₂ +
      (ZMod.cast b₃ : K₃) *
        ((ZMod.cast a₀ : K₃) * algebraMap K₀ K₃ β₂ * binomTwoEval p y₁ +
          algebraMap K₀ K₃ β₃ * y₁) +
      algebraMap K₀ K₃ β₄
  have hu₄_val : (u₄_K₃ : K₄) =
      (ZMod.cast b₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
        (ZMod.cast b₁ : K₄) * wittD₁Eval p x₁ +
        (ZMod.cast b₂ : K₄) * wittD₁Eval p x₂ +
        (ZMod.cast b₃ : K₄) *
          ((ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * binomTwoEval p x₁ +
            algebraMap K₀ K₄ β₃ * x₁) +
        algebraMap K₀ K₄ β₄ := by
    change K₃.val.toRingHom u₄_K₃ = _
    simp only [u₄_K₃, map_add, map_mul, RingHom.map_zmodCast K₃.val.toRingHom,
      map_wittD₁Eval p K₃.val.toRingHom, map_binomTwoEval p K₃.val.toRingHom]
    rfl
  have hx₄_wp : x₄ ^ p - x₄ ∈ K₃ := by rw [hwp₄, ← hu₄_val]; exact u₄_K₃.2
  have htop_K₃ : IntermediateField.adjoin K₀ ({y₁, y₂, y₃} : Set K₃) = ⊤ := by
    refine IntermediateField.lift_injective K₃ ?_
    rw [IntermediateField.lift_top, IntermediateField.lift_adjoin]
    have himg : (Subtype.val : K₃ → K₄) '' {y₁, y₂, y₃} = {x₁, x₂, x₃} := by
      ext z; simp [y₁, y₂, y₃]
    rw [himg, ← sup_adjoin_three_eq_adjoin]
  have hy_wp₁ : y₁ ^ p - y₁ = algebraMap K₀ K₃ β₁ := K₃.val.injective (by simpa [y₁] using hwp₁)
  have hy_wp₂ : y₂ ^ p - y₂ = algebraMap K₀ K₃ β₂ := K₃.val.injective (by simpa [y₂] using hwp₂)
  have hy_wp₃ : y₃ ^ p - y₃ =
      (ZMod.cast a₀ : K₃) * algebraMap K₀ K₃ β₂ * y₁ +
        (ZMod.cast a₁ : K₃) * wittD₁Eval p y₁ + algebraMap K₀ K₃ β₃ := by
    apply K₃.val.injective
    change (y₃ : K₄) ^ p - (y₃ : K₄) = K₃.val.toRingHom _
    simp only [map_add, map_mul, RingHom.map_zmodCast K₃.val.toRingHom,
      map_wittD₁Eval p K₃.val.toRingHom]
    exact hwp₃
  obtain ⟨hK₃_gal, ψ, hψ₁y₁, hψ₁y₂, hψ₁y₃, hψ₂y₁, hψ₂y₂, hψ₂y₃, hψ₃y₁, hψ₃y₂, hψ₃y₃⟩ :=
    proposition_2_2_converse_with_generators hdeg_K₃ htop_K₃ hy_wp₁ hy_wp₂ hy_wp₃
  have hx₄_top : (K₃⟮x₄⟯ : IntermediateField K₃ K₄) = ⊤ :=
    adjoin_top_of_sup_adjoin_eq_top K₃ htop_sup
  have hx₄_not_bot : x₄ ∉ (⊥ : IntermediateField K₃ K₄) := fun hmem ↦ by
    obtain ⟨e, he⟩ := IntermediateField.mem_bot.mp hmem
    exact hx₄_not_K₃ ((show x₄ = e.1 from he.symm) ▸ e.2)
  have hx₄_K₃_wp : x₄ ^ p - x₄ = algebraMap K₃ K₄ u₄_K₃ := by rw [hwp₄, ← hu₄_val]; rfl
  obtain ⟨-, g₄, hg₄_K₃, hg₄x₄⟩ :=
    exists_aut_fixing_of_sup_adjoin_eq_top K₃ hx₄_wp hx₄_not_K₃ htop_sup
  let τ₃ : Gal(K₃/K₀) := ψ.symm (.σ₃ p a₀ a₁)
  let τ₂ : Gal(K₃/K₀) := ψ.symm (.σ₂ p a₀ a₁)
  let τ₁ : Gal(K₃/K₀) := ψ.symm (.σ₁ p a₀ a₁)
  have hτ₃_wp : x₄ ^ p - x₄ = algebraMap K₃ K₄ (τ₃ u₄_K₃) := by
    have hfix : τ₃ u₄_K₃ = u₄_K₃ := by
      change τ₃.toRingHom u₄_K₃ = u₄_K₃
      simp only [u₄_K₃, map_add, map_mul, RingHom.map_zmodCast τ₃.toRingHom,
        map_wittD₁Eval p τ₃.toRingHom, map_binomTwoEval p τ₃.toRingHom]
      have hβ₂ : τ₃.toRingHom (algebraMap K₀ K₃ β₂) = algebraMap K₀ K₃ β₂ := τ₃.commutes β₂
      have hβ₃ : τ₃.toRingHom (algebraMap K₀ K₃ β₃) = algebraMap K₀ K₃ β₃ := τ₃.commutes β₃
      have hβ₄ : τ₃.toRingHom (algebraMap K₀ K₃ β₄) = algebraMap K₀ K₃ β₄ := τ₃.commutes β₄
      have hy₁' : τ₃.toRingHom y₁ = y₁ := hψ₃y₁
      have hy₂' : τ₃.toRingHom y₂ = y₂ := hψ₃y₂
      rw [hβ₂, hβ₃, hβ₄, hy₁', hy₂']
    rw [hfix, hx₄_K₃_wp]
  let g₃ : Gal(K₄/K₀) := liftAutArtinSchreier hx₄_K₃_wp hx₄_not_bot hx₄_top τ₃ hτ₃_wp
  have hg₃_alg : ∀ e : K₃, g₃ (algebraMap K₃ K₄ e) = algebraMap K₃ K₄ (τ₃ e) :=
    liftAutArtinSchreier_algebraMap hx₄_K₃_wp hx₄_not_bot hx₄_top τ₃ hτ₃_wp
  let w₂ : K₄ := x₄ + (ZMod.cast b₂ : K₄) * wittC₁Eval p x₂
  have hτ₂_wp : w₂ ^ p - w₂ = algebraMap K₃ K₄ (τ₂ u₄_K₃) := by
    have hexp : w₂ ^ p - w₂ =
        (x₄ ^ p - x₄) + (((ZMod.cast b₂ : K₄) * wittC₁Eval p x₂) ^ p -
          (ZMod.cast b₂ : K₄) * wittC₁Eval p x₂) := by
      dsimp [w₂]; rw [add_pow_char]; ring
    have hτ₂_u₄ : algebraMap K₃ K₄ (τ₂ u₄_K₃) =
        (ZMod.cast b₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
          (ZMod.cast b₁ : K₄) * wittD₁Eval p x₁ +
          (ZMod.cast b₂ : K₄) * wittD₁Eval p (x₂ + 1) +
          (ZMod.cast b₃ : K₄) *
            ((ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * binomTwoEval p x₁ +
              algebraMap K₀ K₄ β₃ * x₁) +
          algebraMap K₀ K₄ β₄ := by
      have hτ₂_eq : τ₂ u₄_K₃ =
          (ZMod.cast b₀ : K₃) * algebraMap K₀ K₃ β₂ * y₁ +
            (ZMod.cast b₁ : K₃) * wittD₁Eval p y₁ +
            (ZMod.cast b₂ : K₃) * wittD₁Eval p (y₂ + 1) +
            (ZMod.cast b₃ : K₃) *
              ((ZMod.cast a₀ : K₃) * algebraMap K₀ K₃ β₂ * binomTwoEval p y₁ +
                algebraMap K₀ K₃ β₃ * y₁) +
            algebraMap K₀ K₃ β₄ := by
        change τ₂.toRingHom u₄_K₃ = _
        simp only [u₄_K₃, map_add, map_mul, RingHom.map_zmodCast τ₂.toRingHom,
          map_wittD₁Eval p τ₂.toRingHom, map_binomTwoEval p τ₂.toRingHom]
        have hβ₂ : τ₂.toRingHom (algebraMap K₀ K₃ β₂) = algebraMap K₀ K₃ β₂ := τ₂.commutes β₂
        have hβ₃ : τ₂.toRingHom (algebraMap K₀ K₃ β₃) = algebraMap K₀ K₃ β₃ := τ₂.commutes β₃
        have hβ₄ : τ₂.toRingHom (algebraMap K₀ K₃ β₄) = algebraMap K₀ K₃ β₄ := τ₂.commutes β₄
        have hy₁' : τ₂.toRingHom y₁ = y₁ := hψ₂y₁
        have hy₂' : τ₂.toRingHom y₂ = y₂ + 1 := hψ₂y₂
        rw [hβ₂, hβ₃, hβ₄, hy₁', hy₂']
      rw [hτ₂_eq]
      change K₃.val.toRingHom _ = _
      simp only [map_add, map_mul, map_one, RingHom.map_zmodCast K₃.val.toRingHom,
        map_wittD₁Eval p K₃.val.toRingHom, map_binomTwoEval p K₃.val.toRingHom]
      rfl
    rw [hexp, hwp₄, zmodCast_mul_pow_sub_self p b₂ (wittC₁Eval p x₂), wp_wittC₁Eval p x₂,
      hτ₂_u₄, wittD₁Eval_add_one_eq_add_wp x₂]
    ring
  let g₂ : Gal(K₄/K₀) := liftAutArtinSchreier hx₄_K₃_wp hx₄_not_bot hx₄_top τ₂ hτ₂_wp
  have hg₂_alg : ∀ e : K₃, g₂ (algebraMap K₃ K₄ e) = algebraMap K₃ K₄ (τ₂ e) :=
    liftAutArtinSchreier_algebraMap hx₄_K₃_wp hx₄_not_bot hx₄_top τ₂ hτ₂_wp
  let w₁ : K₄ :=
    x₄ + (ZMod.cast b₀ : K₄) * x₂ + (ZMod.cast b₁ : K₄) * wittC₁Eval p x₁ +
      (ZMod.cast b₃ : K₄) * x₃
  have hτ₁_wp : w₁ ^ p - w₁ = algebraMap K₃ K₄ (τ₁ u₄_K₃) := by
    have hexp : w₁ ^ p - w₁ =
        (x₄ ^ p - x₄) +
          (((ZMod.cast b₀ : K₄) * x₂) ^ p - (ZMod.cast b₀ : K₄) * x₂) +
          (((ZMod.cast b₁ : K₄) * wittC₁Eval p x₁) ^ p -
            (ZMod.cast b₁ : K₄) * wittC₁Eval p x₁) +
          (((ZMod.cast b₃ : K₄) * x₃) ^ p - (ZMod.cast b₃ : K₄) * x₃) := by
      dsimp [w₁]
      rw [add_pow_char, add_pow_char, add_pow_char]
      ring
    have hτ₁_u₄ : algebraMap K₃ K₄ (τ₁ u₄_K₃) =
        (ZMod.cast b₀ : K₄) * algebraMap K₀ K₄ β₂ * (x₁ + 1) +
          (ZMod.cast b₁ : K₄) * wittD₁Eval p (x₁ + 1) +
          (ZMod.cast b₂ : K₄) * wittD₁Eval p x₂ +
          (ZMod.cast b₃ : K₄) *
            ((ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * binomTwoEval p (x₁ + 1) +
              algebraMap K₀ K₄ β₃ * (x₁ + 1)) +
          algebraMap K₀ K₄ β₄ := by
      have hτ₁_eq : τ₁ u₄_K₃ =
          (ZMod.cast b₀ : K₃) * algebraMap K₀ K₃ β₂ * (y₁ + 1) +
            (ZMod.cast b₁ : K₃) * wittD₁Eval p (y₁ + 1) +
            (ZMod.cast b₂ : K₃) * wittD₁Eval p y₂ +
            (ZMod.cast b₃ : K₃) *
              ((ZMod.cast a₀ : K₃) * algebraMap K₀ K₃ β₂ * binomTwoEval p (y₁ + 1) +
                algebraMap K₀ K₃ β₃ * (y₁ + 1)) +
            algebraMap K₀ K₃ β₄ := by
        change τ₁.toRingHom u₄_K₃ = _
        simp only [u₄_K₃, map_add, map_mul, RingHom.map_zmodCast τ₁.toRingHom,
          map_wittD₁Eval p τ₁.toRingHom, map_binomTwoEval p τ₁.toRingHom]
        have hβ₂ : τ₁.toRingHom (algebraMap K₀ K₃ β₂) = algebraMap K₀ K₃ β₂ := τ₁.commutes β₂
        have hβ₃ : τ₁.toRingHom (algebraMap K₀ K₃ β₃) = algebraMap K₀ K₃ β₃ := τ₁.commutes β₃
        have hβ₄ : τ₁.toRingHom (algebraMap K₀ K₃ β₄) = algebraMap K₀ K₃ β₄ := τ₁.commutes β₄
        have hy₁' : τ₁.toRingHom y₁ = y₁ + 1 := hψ₁y₁
        have hy₂' : τ₁.toRingHom y₂ = y₂ := hψ₁y₂
        rw [hβ₂, hβ₃, hβ₄, hy₁', hy₂']
      rw [hτ₁_eq]
      change K₃.val.toRingHom _ = _
      simp only [map_add, map_mul, map_one, RingHom.map_zmodCast K₃.val.toRingHom,
        map_wittD₁Eval p K₃.val.toRingHom, map_binomTwoEval p K₃.val.toRingHom]
      rfl
    have ha₁b₃ : (ZMod.cast b₃ : K₄) * (ZMod.cast a₁ : K₄) = 0 := by
      rw [mul_comm]; exact zmodCast_mul_eq_zero_of_mul_eq_zero hab
    have hzero : (ZMod.cast b₃ : K₄) * (ZMod.cast a₁ : K₄) * wittD₁Eval p x₁ = 0 := by
      rw [ha₁b₃, zero_mul]
    rw [hexp, hwp₄, zmodCast_mul_pow_sub_self p b₀ x₂, hwp₂,
      zmodCast_mul_pow_sub_self p b₁ (wittC₁Eval p x₁), wp_wittC₁Eval p x₁,
      zmodCast_mul_pow_sub_self p b₃ x₃, hwp₃, hτ₁_u₄, wittD₁Eval_add_one_eq_add_wp x₁,
      binomTwoEval_add_one_eq hp x₁]
    calc (ZMod.cast b₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
          (ZMod.cast b₁ : K₄) * wittD₁Eval p x₁ +
          (ZMod.cast b₂ : K₄) * wittD₁Eval p x₂ +
          (ZMod.cast b₃ : K₄) *
            ((ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * binomTwoEval p x₁ +
              algebraMap K₀ K₄ β₃ * x₁) +
          algebraMap K₀ K₄ β₄ +
          (ZMod.cast b₀ : K₄) * algebraMap K₀ K₄ β₂ +
          (ZMod.cast b₁ : K₄) *
            (wittD₁Eval p x₁ + ((wittC₁Eval p x₁) ^ p - wittC₁Eval p x₁) - wittD₁Eval p x₁) +
          (ZMod.cast b₃ : K₄) *
            ((ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
              (ZMod.cast a₁ : K₄) * wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃)
        = (ZMod.cast b₀ : K₄) * algebraMap K₀ K₄ β₂ * (x₁ + 1) +
            (ZMod.cast b₁ : K₄) * (wittD₁Eval p x₁ + ((wittC₁Eval p x₁) ^ p - wittC₁Eval p x₁)) +
            (ZMod.cast b₂ : K₄) * wittD₁Eval p x₂ +
            (ZMod.cast b₃ : K₄) *
              ((ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * (binomTwoEval p x₁ + x₁) +
                algebraMap K₀ K₄ β₃ * (x₁ + 1)) +
            algebraMap K₀ K₄ β₄ +
            (ZMod.cast b₃ : K₄) * (ZMod.cast a₁ : K₄) * wittD₁Eval p x₁ := by ring
      _ = _ := by rw [hzero, add_zero]
  let g₁ : Gal(K₄/K₀) := liftAutArtinSchreier hx₄_K₃_wp hx₄_not_bot hx₄_top τ₁ hτ₁_wp
  have hg₁_alg : ∀ e : K₃, g₁ (algebraMap K₃ K₄ e) = algebraMap K₃ K₄ (τ₁ e) :=
    liftAutArtinSchreier_algebraMap hx₄_K₃_wp hx₄_not_bot hx₄_top τ₁ hτ₁_wp
  refine ⟨g₁, g₂, g₃, g₄, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    hg₄_K₃ x₁ y₁.2, hg₄_K₃ x₂ y₂.2, hg₄_K₃ x₃ y₃.2, hg₄x₄⟩
  · simpa [y₁] using (hg₁_alg y₁).trans (congrArg K₃.val hψ₁y₁)
  · simpa [y₂] using (hg₁_alg y₂).trans (congrArg K₃.val hψ₁y₂)
  · have hval : (algebraMap K₃ K₄ (τ₁ y₃) : K₄) =
        x₃ + (ZMod.cast a₀ : K₄) * x₂ + (ZMod.cast a₁ : K₄) * wittC₁Eval p x₁ := by
      have h := congrArg K₃.val hψ₁y₃
      have hval' : K₃.val (y₃ + (ZMod.cast a₀ : K₃) * y₂ + (ZMod.cast a₁ : K₃) * wittC₁Eval p y₁) =
          K₃.val.toRingHom
            (y₃ + (ZMod.cast a₀ : K₃) * y₂ + (ZMod.cast a₁ : K₃) * wittC₁Eval p y₁) := rfl
      change K₃.val (τ₁ y₃) = _
      rw [h, hval']
      simp only [map_add, map_mul, RingHom.map_zmodCast K₃.val.toRingHom,
        map_wittC₁Eval p K₃.val.toRingHom]
      rfl
    exact (hg₁_alg y₃).trans hval
  · have hg := liftAutArtinSchreier_gen hx₄_K₃_wp hx₄_not_bot hx₄_top τ₁ hτ₁_wp
    dsimp [w₁] at hg
    linear_combination hg
  · simpa [y₁] using (hg₂_alg y₁).trans (congrArg K₃.val hψ₂y₁)
  · simpa [y₂] using (hg₂_alg y₂).trans (congrArg K₃.val hψ₂y₂)
  · simpa [y₃] using (hg₂_alg y₃).trans (congrArg K₃.val hψ₂y₃)
  · exact liftAutArtinSchreier_gen hx₄_K₃_wp hx₄_not_bot hx₄_top τ₂ hτ₂_wp
  · simpa [y₁] using (hg₃_alg y₁).trans (congrArg K₃.val hψ₃y₁)
  · simpa [y₂] using (hg₃_alg y₂).trans (congrArg K₃.val hψ₃y₂)
  · simpa [y₃] using (hg₃_alg y₃).trans (congrArg K₃.val hψ₃y₃)
  · exact liftAutArtinSchreier_gen hx₄_K₃_wp hx₄_not_bot hx₄_top τ₃ hτ₃_wp

/-- Generator-explicit converse for degree-$p^4$ Artin–Schreier towers with group
$G_{\vec{a},\vec{b}}$: for an odd prime $p$ and parameters
$a_0, a_1, b_0, b_1, b_2, b_3 \in \mathbb{Z}/p\mathbb{Z}$ satisfying $a_1 b_3 = 0$, if
$K_4 = K_0(x_1, x_2, x_3, x_4)$ has degree $p^4$ over $K_0$ and $x_1, x_2, x_3, x_4$ satisfy the
four Artin–Schreier equations, then $K_4 / K_0$ is Galois with
$\mathrm{Gal}(K_4 / K_0) \simeq_* G_{\vec{a},\vec{b}}$ and explicit automorphism actions on
$x_1, x_2, x_3, x_4$. -/
theorem theorem_3_1_converse_with_generators {K₀ K₄ : Type*} [Field K₀] [Field K₄]
    [Algebra K₀ K₄] {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) [CharP K₀ p]
    (hdeg : Module.finrank K₀ K₄ = p ^ 4) {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (hab : a₁ * b₃ = 0)
    {x₁ x₂ x₃ x₄ : K₄} {β₁ β₂ β₃ β₄ : K₀}
    (htop : IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set K₄) = ⊤)
    (hwp₁ : x₁ ^ p - x₁ = algebraMap K₀ K₄ β₁)
    (hwp₂ : x₂ ^ p - x₂ = algebraMap K₀ K₄ β₂)
    (hwp₃ :
      have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
      x₃ ^ p - x₃ =
        (ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
          (ZMod.cast a₁ : K₄) * wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃)
    (hwp₄ :
      have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
      x₄ ^ p - x₄ =
        (ZMod.cast b₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
          (ZMod.cast b₁ : K₄) * wittD₁Eval p x₁ +
          (ZMod.cast b₂ : K₄) * wittD₁Eval p x₂ +
          (ZMod.cast b₃ : K₄) *
            ((ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * binomTwoEval p x₁ +
              algebraMap K₀ K₄ β₃ * x₁) +
          algebraMap K₀ K₄ β₄) :
    have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
    IsGalois K₀ K₄ ∧
      ∃ φ : Gal(K₄/K₀) ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃,
        (φ.symm (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)) x₁ - x₁ = 1 ∧
        (φ.symm (.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)) x₂ - x₂ = 1 ∧
        (φ.symm (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)) x₂ - x₂ = 0 ∧
        (φ.symm (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)) x₃ - x₃ = 1 ∧
        (φ.symm (.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)) x₃ - x₃ = 0 ∧
        (φ.symm (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)) x₃ - x₃ =
          (ZMod.cast a₀ : K₄) * x₂ + (ZMod.cast a₁ : K₄) * wittC₁Eval p x₁ ∧
        (φ.symm (.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)) x₄ - x₄ = 1 ∧
        (φ.symm (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)) x₄ - x₄ = 0 ∧
        (φ.symm (.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)) x₄ - x₄ =
          (ZMod.cast b₂ : K₄) * wittC₁Eval p x₂ ∧
        (φ.symm (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)) x₄ - x₄ =
          (ZMod.cast b₀ : K₄) * x₂ + (ZMod.cast b₁ : K₄) * wittC₁Eval p x₁ +
            (ZMod.cast b₃ : K₄) * x₃ := by
  let _ : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
  let K₁ : IntermediateField K₀ K₄ := K₀⟮x₁⟯
  let K₂ : IntermediateField K₀ K₄ := K₁ ⊔ K₀⟮x₂⟯
  let K₃ : IntermediateField K₀ K₄ := K₂ ⊔ K₀⟮x₃⟯
  let _ : CharP K₁ p := charP_of_injective_algebraMap (algebraMap K₀ K₁).injective p
  let _ : CharP K₂ p := charP_of_injective_algebraMap (algebraMap K₀ K₂).injective p
  let _ : CharP K₃ p := charP_of_injective_algebraMap (algebraMap K₀ K₃).injective p
  have htop_sup : K₀⟮x₁⟯ ⊔ K₀⟮x₂⟯ ⊔ K₀⟮x₃⟯ ⊔ K₀⟮x₄⟯ = ⊤ :=
    (sup_adjoin_four_eq_adjoin x₁ x₂ x₃ x₄).trans htop
  have hx₁_wp : x₁ ^ p - x₁ ∈ (⊥ : IntermediateField K₀ K₄) :=
    hwp₁ ▸ (⊥ : IntermediateField K₀ K₄).algebraMap_mem β₁
  have hx₂_wp : x₂ ^ p - x₂ ∈ K₁ := hwp₂ ▸ K₁.algebraMap_mem β₂
  let x₁_K₁ : K₁ := ⟨x₁, IntermediateField.mem_adjoin_simple_self K₀ x₁⟩
  let u₃_K₁ : K₁ := (ZMod.cast a₀ : K₁) * algebraMap K₀ K₁ β₂ * x₁_K₁ +
    (ZMod.cast a₁ : K₁) * wittD₁Eval p x₁_K₁ + algebraMap K₀ K₁ β₃
  have hu₃_val : (u₃_K₁ : K₄) =
      (ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
        (ZMod.cast a₁ : K₄) * wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃ := by
    change K₁.val.toRingHom u₃_K₁ = _
    simp only [u₃_K₁, map_add, map_mul, RingHom.map_zmodCast K₁.val.toRingHom,
      map_wittD₁Eval p K₁.val.toRingHom]
    rfl
  have hx₃_wp : x₃ ^ p - x₃ ∈ K₂ := by
    rw [hwp₃, ← hu₃_val]
    exact (le_sup_left : K₁ ≤ K₂) u₃_K₁.2
  have hx₁_K₃ : x₁ ∈ K₃ :=
    (le_sup_left : K₂ ≤ K₃)
      ((le_sup_left : K₁ ≤ K₂) (IntermediateField.mem_adjoin_simple_self K₀ x₁))
  have hx₂_K₃ : x₂ ∈ K₃ :=
    (le_sup_left : K₂ ≤ K₃)
      ((le_sup_right : K₀⟮x₂⟯ ≤ K₂) (IntermediateField.mem_adjoin_simple_self K₀ x₂))
  have hx₃_K₃ : x₃ ∈ K₃ :=
    (le_sup_right : K₀⟮x₃⟯ ≤ K₃) (IntermediateField.mem_adjoin_simple_self K₀ x₃)
  let u₄_K₃ : K₃ :=
    (ZMod.cast b₀ : K₃) * algebraMap K₀ K₃ β₂ * ⟨x₁, hx₁_K₃⟩ +
      (ZMod.cast b₁ : K₃) * wittD₁Eval p (⟨x₁, hx₁_K₃⟩ : K₃) +
      (ZMod.cast b₂ : K₃) * wittD₁Eval p (⟨x₂, hx₂_K₃⟩ : K₃) +
      (ZMod.cast b₃ : K₃) *
        ((ZMod.cast a₀ : K₃) * algebraMap K₀ K₃ β₂ * binomTwoEval p (⟨x₁, hx₁_K₃⟩ : K₃) +
          algebraMap K₀ K₃ β₃ * ⟨x₁, hx₁_K₃⟩) +
      algebraMap K₀ K₃ β₄
  have hu₄_val : (u₄_K₃ : K₄) = (ZMod.cast b₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
      (ZMod.cast b₁ : K₄) * wittD₁Eval p x₁ + (ZMod.cast b₂ : K₄) * wittD₁Eval p x₂ +
      (ZMod.cast b₃ : K₄) * ((ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * binomTwoEval p x₁ +
        algebraMap K₀ K₄ β₃ * x₁) + algebraMap K₀ K₄ β₄ := by
    change K₃.val.toRingHom u₄_K₃ = _
    simp only [u₄_K₃, map_add, map_mul, RingHom.map_zmodCast K₃.val.toRingHom,
      map_wittD₁Eval p K₃.val.toRingHom, map_binomTwoEval p K₃.val.toRingHom]
    rfl
  have hx₄_wp : x₄ ^ p - x₄ ∈ K₃ := by rw [hwp₄, ← hu₄_val]; exact u₄_K₃.2
  obtain ⟨-, -, -, -, hx₄_not_K₃, -, -, hdeg_K₃⟩ :=
    artinSchreierTower4_finrank_and_notMem hx₁_wp hx₂_wp hx₃_wp hx₄_wp htop_sup hdeg
  obtain ⟨g₁, g₂, g₃, g₄, ⟨hg₁x₁, hg₁x₂, hg₁x₃, hg₁x₄⟩, ⟨hg₂x₁, hg₂x₂, hg₂x₃, hg₂x₄⟩,
      ⟨hg₃x₁, hg₃x₂, hg₃x₃, hg₃x₄⟩, hg₄x₁, hg₄x₂, hg₄x₃, hg₄x₄⟩ :=
    exists_degreeP4_converse_lifts hp hab htop_sup hdeg_K₃ hx₄_not_K₃ hwp₁ hwp₂ hwp₃ hwp₄
  obtain ⟨hgal, φ, hφ₁, hφ₂, hφ₃, hφ₄⟩ :=
    degreeP4_liftHom_bijective_of_gen_eq hp hdeg hab htop hg₁x₁ hg₁x₂ hg₁x₃ hg₁x₄
      hg₂x₁ hg₂x₂ hg₂x₃ hg₂x₄ hg₃x₁ hg₃x₂ hg₃x₃ hg₃x₄ hg₄x₁ hg₄x₂ hg₄x₃ hg₄x₄
  refine ⟨hgal, φ, ?_⟩
  rw [hφ₁, hφ₂, hφ₃, hφ₄]
  refine ⟨sub_eq_iff_eq_add'.mpr hg₁x₁, sub_eq_iff_eq_add'.mpr hg₂x₂, sub_eq_zero.mpr hg₁x₂,
    sub_eq_iff_eq_add'.mpr hg₃x₃, sub_eq_zero.mpr hg₂x₃, ?_, sub_eq_iff_eq_add'.mpr hg₄x₄,
    sub_eq_zero.mpr hg₃x₄, ?_, ?_⟩
  · rw [hg₁x₃]; ring
  · rw [hg₂x₄]; ring
  · rw [hg₁x₄]; ring

/-- Converse Artin–Schreier characterization for degree-$p^4$ extensions with group
$G_{\vec{a},\vec{b}}$: for an odd prime $p$ and parameters satisfying $a_1 b_3 = 0$, any
degree-$p^4$ Artin–Schreier tower $K_4 = K_0(x_1, x_2, x_3, x_4)$ defined by the four
Artin–Schreier equations is Galois with $\mathrm{Gal}(K_4 / K_0) \simeq_* G_{\vec{a},\vec{b}}$. -/
theorem theorem_3_1_converse {K₀ K₄ : Type*} [Field K₀] [Field K₄] [Algebra K₀ K₄]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) [CharP K₀ p]
    (hdeg : Module.finrank K₀ K₄ = p ^ 4) {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (hab : a₁ * b₃ = 0)
    {x₁ x₂ x₃ x₄ : K₄} {β₁ β₂ β₃ β₄ : K₀}
    (htop : IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set K₄) = ⊤)
    (hwp₁ : x₁ ^ p - x₁ = algebraMap K₀ K₄ β₁)
    (hwp₂ : x₂ ^ p - x₂ = algebraMap K₀ K₄ β₂)
    (hwp₃ :
      have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
      x₃ ^ p - x₃ =
        (ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
          (ZMod.cast a₁ : K₄) * wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃)
    (hwp₄ :
      have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
      x₄ ^ p - x₄ = (ZMod.cast b₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
        (ZMod.cast b₁ : K₄) * wittD₁Eval p x₁ + (ZMod.cast b₂ : K₄) * wittD₁Eval p x₂ +
        (ZMod.cast b₃ : K₄) * ((ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * binomTwoEval p x₁ +
          algebraMap K₀ K₄ β₃ * x₁) + algebraMap K₀ K₄ β₄) :
    IsGalois K₀ K₄ ∧ Nonempty (Gal(K₄/K₀) ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) := by
  obtain ⟨hgal, φ, -⟩ :=
    theorem_3_1_converse_with_generators hp hdeg hab htop hwp₁ hwp₂ hwp₃ hwp₄
  exact ⟨hgal, ⟨φ⟩⟩

/-- Two-way Artin–Schreier characterization of degree-$p^4$ Galois extensions with Galois group
`DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃` when $p \neq 2$ and $a_1 b_3 = 0$. -/
theorem theorem_3_1_iff {K₀ K₄ : Type*} [Field K₀] [Field K₄] [Algebra K₀ K₄]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) [CharP K₀ p] (hdeg : Module.finrank K₀ K₄ = p ^ 4)
    {a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (hab : a₁ * b₃ = 0) :
    have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
    (IsGalois K₀ K₄ ∧ Nonempty (Gal(K₄/K₀) ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃)) ↔
      ∃ (x₁ x₂ x₃ x₄ : K₄) (β₁ β₂ β₃ β₄ : K₀),
        IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set K₄) = ⊤ ∧
        x₁ ^ p - x₁ = algebraMap K₀ K₄ β₁ ∧ x₂ ^ p - x₂ = algebraMap K₀ K₄ β₂ ∧
        x₃ ^ p - x₃ =
          (ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
            (ZMod.cast a₁ : K₄) * wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃ ∧
        x₄ ^ p - x₄ = (ZMod.cast b₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
          (ZMod.cast b₁ : K₄) * wittD₁Eval p x₁ + (ZMod.cast b₂ : K₄) * wittD₁Eval p x₂ +
          (ZMod.cast b₃ : K₄) * ((ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * binomTwoEval p x₁ +
            algebraMap K₀ K₄ β₃ * x₁) + algebraMap K₀ K₄ β₄ := by
  let _ : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
  refine ⟨?_, ?_⟩
  · rintro ⟨hgal, ⟨φ⟩⟩
    obtain ⟨x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄, htop, hwp₁, hwp₂, hwp₃, hwp₄, -⟩ :=
      theorem_3_1_forward hp hdeg φ
    exact ⟨x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄, htop, hwp₁, hwp₂, hwp₃, hwp₄⟩
  · rintro ⟨x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄, htop, hwp₁, hwp₂, hwp₃, hwp₄⟩
    exact theorem_3_1_converse hp hdeg hab htop hwp₁ hwp₂ hwp₃ hwp₄

/-- Two-way Artin–Schreier characterization of degree-$p^4$ Galois extensions for parameter tuples
satisfying `IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃` (which automatically implies $a_1 b_3 = 0$):
for every odd prime $p$, $K_4 / K_0$ is Galois of degree $p^4$ with group $G_{\vec{a},\vec{b}}$
if and only if $K_4 = K_0(x_1, x_2, x_3, x_4)$ is defined by the four Artin–Schreier equations. -/
theorem theorem_3_1_table1_iff {K₀ K₄ : Type*} [Field K₀] [Field K₄] [Algebra K₀ K₄]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) [CharP K₀ p] (hdeg : Module.finrank K₀ K₄ = p ^ 4)
    {α a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (htab : IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃) :
    have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
    (IsGalois K₀ K₄ ∧ Nonempty (Gal(K₄/K₀) ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃)) ↔
      ∃ (x₁ x₂ x₃ x₄ : K₄) (β₁ β₂ β₃ β₄ : K₀),
        IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set K₄) = ⊤ ∧
        x₁ ^ p - x₁ = algebraMap K₀ K₄ β₁ ∧ x₂ ^ p - x₂ = algebraMap K₀ K₄ β₂ ∧
        x₃ ^ p - x₃ =
          (ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
            (ZMod.cast a₁ : K₄) * wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃ ∧
        x₄ ^ p - x₄ = (ZMod.cast b₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
          (ZMod.cast b₁ : K₄) * wittD₁Eval p x₁ + (ZMod.cast b₂ : K₄) * wittD₁Eval p x₂ +
          (ZMod.cast b₃ : K₄) * ((ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * binomTwoEval p x₁ +
            algebraMap K₀ K₄ β₃ * x₁) + algebraMap K₀ K₄ β₄ :=
  theorem_3_1_iff hp hdeg htab.mul_eq_zero

end Papers.arxiv_2403_02442

