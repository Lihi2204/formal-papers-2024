module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpitha P. Bharathi, Monaldo Mastrolilli,
   "Ideal Membership Problem for Boolean Minority and Dual Discriminator", arXiv:2410.22102,
   https://arxiv.org/abs/2410.22102, DOI: https://doi.org/10.1137/23m1556010. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22102.MinorityLex
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3.2: Boolean Product Expansion, Walsh–Hadamard Orthogonality, and Algorithm 1

This module formalizes Section 3.2.1 (`eq:mod2expansion`, Lemma 3.5 `lem:q in Boolean Terms`),
Walsh–Hadamard character orthogonality on `{0, 1}^F`, and the executable conversion Algorithm 1
(`alg:conversion`: `alg1Step`, `runAlg1OnMonoms`, `minorityRawGB`, `minorityTruncatedGB`) together
with its constant-in-`n` dictionary bounds (`puTermBound`, `puNumBound`, `IsMinorityBasisPoly`).

## Main definitions

* `Papers.arxiv_2410_22102.polyParity`: Boolean parity combination of polynomials.
* `Papers.arxiv_2410_22102.alg1Step`, `Papers.arxiv_2410_22102.runAlg1OnMonoms`,
  `Papers.arxiv_2410_22102.minorityRawGB`, `Papers.arxiv_2410_22102.minorityTruncatedGB`:
  executable conversion Algorithm 1 (`alg:conversion`, `main.tex:741–770`).

## Main results

* `Papers.arxiv_2410_22102.prod_eq_boolean_term_expansion`: Equation (`eq:mod2expansion`).
* `Papers.arxiv_2410_22102.lem_q_in_boolean_terms`: Lemma 3.5 (`lem:q in Boolean Terms`).
* `Papers.arxiv_2410_22102.whChar_linearIndependent_on_free`: Walsh–Hadamard linear independence.
-/

public section

namespace Papers.arxiv_2410_22102

open MvPolynomial PaperLib PaperLib.MonomialOrder PaperLib.Polymorphism
open scoped _root_.MonomialOrder

/-! ### Section 3.2.1: Product of Boolean functions (`eq:mod2expansion`) & Walsh–Hadamard basis -/

/-- Example 3.4 (`main.tex:690–692`): `G₁ = {x₀ - x₁ - x₂ + 2 x₁ x₂, x₁² - x₁, x₂² - x₂}` is a
`lex` Gröbner basis of `Ideal.span G₁` with all pairwise `S`-polynomials reducing to `0`. -/
theorem example_groebner_lex_three_vars :
    _root_.MonomialOrder.lex.IsGroebnerBasis
        ({X 0 - X 1 - X 2 + 2 * X 1 * X 2, X 1 ^ 2 - X 1, X 2 ^ 2 - X 2} :
          Set (MvPolynomial (Fin 3) ℚ))
        (Ideal.span {X 0 - X 1 - X 2 + 2 * X 1 * X 2, X 1 ^ 2 - X 1, X 2 ^ 2 - X 2}) ∧
      ∀ g₁ ∈ ({X 0 - X 1 - X 2 + 2 * X 1 * X 2, X 1 ^ 2 - X 1, X 2 ^ 2 - X 2} :
          Set (MvPolynomial (Fin 3) ℚ)),
        ∀ g₂ ∈ ({X 0 - X 1 - X 2 + 2 * X 1 * X 2, X 1 ^ 2 - X 1, X 2 ^ 2 - X 2} :
            Set (MvPolynomial (Fin 3) ℚ)),
          _root_.MonomialOrder.lex.IsRemainder
            (_root_.MonomialOrder.lex.sPolynomial g₁ g₂)
            {X 0 - X 1 - X 2 + 2 * X 1 * X 2, X 1 ^ 2 - X 1, X 2 ^ 2 - X 2} 0 := by
  let R1' : MvPolynomial (Fin 3) ℚ := X 0 - X 1 - X 2 + 2 * X 1 * X 2
  let G₁ : Set (MvPolynomial (Fin 3) ℚ) := {R1', X 1 ^ 2 - X 1, X 2 ^ 2 - X 2}
  have hGB : _root_.MonomialOrder.lex.IsGroebnerBasis G₁ (Ideal.span G₁) := by
    refine (buchberger_criterion _root_.MonomialOrder.lex rfl).2 fun g₁ hg₁ g₂ hg₂ hne ↦ ?_
    have hdeg1 : _root_.MonomialOrder.lex.degree R1' = Finsupp.single 0 1 := by
      dsimp only [R1']; rw [← example_min1.1]; exact example_min1.2.1
    have hdeg2 := (lex_degree_boolSquarePoly (n := 3) 1).2.1
    have hdeg3 := (lex_degree_boolSquarePoly (n := 3) 2).2.1
    have hvar : ∀ g ∈ G₁, ∃ i : Fin 3, ∃ e ≥ 1,
        (g = R1' ∧ i = 0 ∨ g = X 1 ^ 2 - X 1 ∧ i = 1 ∨ g = X 2 ^ 2 - X 2 ∧ i = 2) ∧
        _root_.MonomialOrder.lex.degree g = Finsupp.single i e := by
      rintro g (rfl | rfl | rfl)
      · exact ⟨0, 1, le_rfl, Or.inl ⟨rfl, rfl⟩, hdeg1⟩
      · exact ⟨1, 2, by omega, Or.inr (Or.inl ⟨rfl, rfl⟩), hdeg2⟩
      · exact ⟨2, 2, by omega, Or.inr (Or.inr ⟨rfl, rfl⟩), hdeg3⟩
    obtain ⟨i₁, e₁, _, hc₁, hd₁⟩ := hvar g₁ hg₁
    obtain ⟨i₂, e₂, _, hc₂, hd₂⟩ := hvar g₂ hg₂
    have hine : i₁ ≠ i₂ := by
      rcases hc₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hc₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact absurd rfl hne | decide
    refine isRemainder_sPolynomial_zero_of_disjoint hg₁ hg₂ ?_
    rw [hd₁, hd₂]
    refine Finset.disjoint_left.2 fun k hk₁ hk₂ ↦ ?_
    have h1 : k = i₁ := by
      by_contra h; exact (Finsupp.mem_support_iff.1 hk₁) (Finsupp.single_eq_of_ne h)
    have h2 : k = i₂ := by
      by_contra h; exact (Finsupp.mem_support_iff.1 hk₂) (Finsupp.single_eq_of_ne h)
    exact hine (h1.symm.trans h2)
  exact ⟨hGB, fun _ h₁ _ h₂ ↦ hGB.isRemainder_sPolynomial_zero h₁ h₂⟩

section BooleanProductAndWalshHadamard

/-- The polynomial parity sum `f₁ ⊕ f₂ ⊕ ⋯ ⊕ f_k := (1 - ∏_{t ∈ T} (1 - 2 f_t)) / 2` of a finite
family of Boolean-valued polynomials. -/
@[expose]
noncomputable def polyParity {σ : Type*} {ι : Type*} (T : Finset ι)
    (f : ι → MvPolynomial σ ℚ) : MvPolynomial σ ℚ :=
  C (1 / 2 : ℚ) * (1 - ∏ t ∈ T, (1 - 2 * f t))

local instance instCommutativeXor : Std.Commutative xor := ⟨Bool.xor_comm⟩
local instance instAssociativeXor : Std.Associative xor := ⟨Bool.xor_assoc⟩

/-- Evaluating `polyParity T f` at a point `x` where each `eval x (f t) = boolToRat (b t)` gives
the exact Boolean parity `boolToRat (T.fold xor false b)`. -/
theorem eval_polyParity {σ ι : Type*} (T : Finset ι) (f : ι → MvPolynomial σ ℚ)
    (x : σ → ℚ) (b : ι → Bool) (hb : ∀ t ∈ T, eval x (f t) = boolToRat (b t)) :
    eval x (polyParity T f) = boolToRat (T.fold xor false b) := by
  classical
  have hprod : ∏ t ∈ T, (1 - 2 * eval x (f t)) = boolSign (T.fold xor false b) := by
    induction T using Finset.induction with
    | empty => simp [boolSign_false]
    | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.fold_insert has, boolSign_xor,
        hb a (Finset.mem_insert_self a s), one_sub_two_mul_boolToRat,
        ih fun t ht ↦ hb t (Finset.mem_insert_of_mem ht)]
  rw [polyParity, map_mul, eval_C, map_sub, map_one, map_prod]
  simp only [map_sub, map_one, map_mul, map_ofNat]
  rw [hprod]
  cases T.fold xor false b <;>
    norm_num [boolSign_false, boolSign_true, boolToRat_false, boolToRat_true]

/-- **Equation (`eq:mod2expansion`, `main.tex:712–717`).** For any nonempty finite family
`{f_t}_{t ∈ [m]}` (`m ≥ 1`) of polynomials in `ℚ[X]`, their product expands identically into
alternating sums of Boolean parity terms `polyParity T f` with leading denominator `2^(m - 1)`. -/
theorem prod_eq_boolean_term_expansion {σ : Type*} {m : ℕ} (hm : 1 ≤ m)
    (f : Fin m → MvPolynomial σ ℚ) :
    ∏ i : Fin m, f i =
      C ((1 / 2 : ℚ) ^ (m - 1)) *
        ∑ T ∈ (Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty,
          C ((-1 : ℚ) ^ (T.card - 1)) * polyParity T f := by
  classical
  have hfac : ∀ i : Fin m, f i = C (1 / 2 : ℚ) * (1 + -(1 - 2 * f i)) := fun i ↦ by
    have h2 : C (1 / 2 : ℚ) * (2 : MvPolynomial σ ℚ) = 1 := by
      rw [← map_ofNat C 2, ← map_mul]; norm_num
    calc f i = (C (1 / 2 : ℚ) * 2) * f i := by rw [h2, one_mul]
      _ = C (1 / 2 : ℚ) * (1 + -(1 - 2 * f i)) := by ring
  conv_lhs => arg 2; ext i; rw [hfac i]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_one_add]
  have hsplit : ∑ T ∈ (Finset.univ : Finset (Fin m)).powerset,
      ∏ i ∈ T, -(1 - 2 * f i) =
      1 + ∑ T ∈ (Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty,
        C ((-1 : ℚ) ^ T.card) * ∏ i ∈ T, (1 - 2 * f i) := by
    have he : (∅ : Finset (Fin m)) ∈ (Finset.univ : Finset (Fin m)).powerset :=
      Finset.empty_mem_powerset _
    rw [← Finset.add_sum_erase _ _ he]
    have her : (Finset.univ : Finset (Fin m)).powerset.erase ∅ =
        (Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty := by
      ext T; simp [Finset.nonempty_iff_ne_empty, and_comm]
    rw [her]
    simp only [Finset.prod_empty, add_right_inj]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.prod_neg, show ((-1 : MvPolynomial σ ℚ) ^ T.card) = C ((-1 : ℚ) ^ T.card) by simp]
  have hbinom_zero : ∑ T ∈ (Finset.univ : Finset (Fin m)).powerset,
      ((-1 : ℚ) ^ T.card) = 0 := by
    have := (add_pow (-1 : ℚ) 1 m).symm
    rw [neg_add_cancel, zero_pow (by omega)] at this
    rw [← this, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst : ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard k, (-1 : ℚ) ^ t.card =
        ∑ _t ∈ (Finset.univ : Finset (Fin m)).powersetCard k, (-1 : ℚ) ^ k :=
      Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_powersetCard.1 ht).2]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    simp [mul_comm]
  have hnonempty_one : ∑ T ∈ (Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty,
      ((-1 : ℚ) ^ (T.card - 1)) = 1 := by
    have he : (∅ : Finset (Fin m)) ∈ (Finset.univ : Finset (Fin m)).powerset :=
      Finset.empty_mem_powerset _
    rw [← Finset.add_sum_erase _ _ he] at hbinom_zero
    have her : (Finset.univ : Finset (Fin m)).powerset.erase ∅ =
        (Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty := by
      ext T; simp [Finset.nonempty_iff_ne_empty, and_comm]
    rw [her, Finset.card_empty, pow_zero] at hbinom_zero
    have hneg : ∀ T ∈ (Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty,
        (-1 : ℚ) ^ T.card = -((-1 : ℚ) ^ (T.card - 1)) := fun T hT ↦ by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.mem_filter.1 hT).2.card_pos
      rw [hk, show 1 + k - 1 = k by omega, pow_add]; ring
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hbinom_zero
    linarith
  have hpow_m : (C (1 / 2 : ℚ) : MvPolynomial σ ℚ) ^ m =
      C ((1 / 2 : ℚ) ^ (m - 1)) * C (1 / 2 : ℚ) := by
    rw [← map_pow, ← map_mul, ← pow_succ, Nat.sub_add_cancel hm]
  rw [hsplit, hpow_m]
  simp only [polyParity]
  have hrhs : ∑ T ∈ (Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty,
      C ((-1 : ℚ) ^ (T.card - 1)) * (C (1 / 2 : ℚ) * (1 - ∏ t ∈ T, (1 - 2 * f t))) =
      C (1 / 2 : ℚ) * (C (∑ T ∈ (Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty,
        (-1 : ℚ) ^ (T.card - 1)) +
        ∑ T ∈ (Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty,
          C ((-1 : ℚ) ^ T.card) * ∏ t ∈ T, (1 - 2 * f t)) := by
    rw [map_sum, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hneg : (-1 : ℚ) ^ T.card = -((-1 : ℚ) ^ (T.card - 1)) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.mem_filter.1 hT).2.card_pos
      rw [hk, show 1 + k - 1 = k by omega, pow_add]; ring
    rw [hneg, map_neg]
    ring
  rw [hrhs, hnonempty_one, map_one, mul_assoc]

/-- **Lemma 3.5 (`lem:q in Boolean Terms`, `main.tex:729–731`).** For every nonconstant monomial
`q = X i₀ * ⋯ * X i_{k-1}` (`k ≥ 1`) and RREF system `(P, S, α)` with `f_i = M(S_i, α_i)` for
`i ∈ P` and `f_i = X i` for `i ∉ P`, `q` is congruent modulo `Ideal.span G₁` to the exact
alternating linear combination of Boolean parity terms `polyParity T (fun t ↦ f (idx t))`. -/
theorem lem_q_in_boolean_terms {n : ℕ} (P : Finset (Fin n))
    (S : Fin n → Finset (Fin n)) (α : Fin n → Bool) {k : ℕ} (hk : 1 ≤ k)
    (idx : Fin k → Fin n) :
    (∏ t : Fin k, X (idx t)) -
      C ((1 / 2 : ℚ) ^ (k - 1)) *
        ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset.filter Finset.Nonempty,
          C ((-1 : ℚ) ^ (T.card - 1)) *
            polyParity T
              (fun t ↦ if idx t ∈ P then regLift (S (idx t)) (α (idx t)) else X (idx t)) ∈
      Ideal.span (lexBasisOfRREF P S α) := by
  let f : Fin n → MvPolynomial (Fin n) ℚ := fun i ↦
    if i ∈ P then regLift (S i) (α i) else X i
  rw [← prod_eq_boolean_term_expansion hk (fun t ↦ f (idx t))]
  have hvar : ∀ i : Fin n, X i - f i ∈ Ideal.span (lexBasisOfRREF P S α) := by
    intro i
    dsimp only [f]
    split_ifs with hi
    · exact Ideal.subset_span (Set.mem_union_left _ ⟨i, hi, rfl⟩)
    · simp
  have hprod : ∀ s : Finset (Fin k),
      (∏ t ∈ s, X (idx t)) - (∏ t ∈ s, f (idx t)) ∈ Ideal.span (lexBasisOfRREF P S α) := by
    classical
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.prod_insert hat, Finset.prod_insert hat]
      have hdecomp : X (idx a) * (∏ u ∈ t, X (idx u)) - f (idx a) * (∏ u ∈ t, f (idx u)) =
          (∏ u ∈ t, X (idx u)) * (X (idx a) - f (idx a)) +
          f (idx a) * ((∏ u ∈ t, X (idx u)) - (∏ u ∈ t, f (idx u))) := by ring
      rw [hdecomp]
      exact (Ideal.span _).add_mem
        ((Ideal.span _).mul_mem_left _ (hvar (idx a)))
        ((Ideal.span _).mul_mem_left _ ih)
  exact hprod Finset.univ

/-- **Walsh–Hadamard character orthogonality and linear independence on `{0, 1}^F`.** If a linear
combination `∑ U ∈ 𝒰, c_U χ_U` over subsets `U ⊆ F` vanishes on every Boolean point
`y : Fin n → Bool` (varying freely over `F`), then `c_U = 0` for every `U ∈ 𝒰`. -/
theorem whChar_linearIndependent_on_free {n : ℕ} (F : Finset (Fin n))
    (𝒰 : Finset (Finset (Fin n))) (h𝒰 : ∀ U ∈ 𝒰, U ⊆ F) (c : Finset (Fin n) → ℚ)
    (hzero : ∀ y : Fin n → Bool,
      ∑ U ∈ 𝒰, c U * eval (fun i ↦ boolToRat (y i)) (whChar U) = 0) :
    ∀ U ∈ 𝒰, c U = 0 := by
  classical
  intro U₀ hU₀
  have hU₀F : U₀ ⊆ F := h𝒰 U₀ hU₀
  let box : Finset (F → Bool) := Finset.univ
  let liftY : (F → Bool) → Fin n → Bool := fun z i ↦ if hi : i ∈ F then z ⟨i, hi⟩ else false
  have hev : ∀ (z : F → Bool) (U : Finset (Fin n)), U ⊆ F →
      eval (fun i ↦ boolToRat (liftY z i)) (whChar U) =
        ∏ j : F, if j.1 ∈ U then boolSign (z j) else 1 := by
    intro z U hUF
    rw [whChar_eq_prod, map_prod]
    symm
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : F ↦ j.1 ∈ U)]
    have h1 : (∏ j ∈ Finset.univ.filter (fun j : F ↦ ¬ j.1 ∈ U),
        if j.1 ∈ U then boolSign (z j) else 1) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by simp [(Finset.mem_filter.1 hj).2]
    rw [h1, mul_one]
    refine Finset.prod_bij (fun j _ ↦ j.1)
      (fun j hj ↦ (Finset.mem_filter.1 hj).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, hUF hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩)
      (fun j hj ↦ by
        have hjU := (Finset.mem_filter.1 hj).2
        simp [hjU, liftY, j.2, one_sub_two_mul_boolToRat])
  have horth : ∀ U ∈ 𝒰,
      ∑ z : F → Bool, eval (fun i ↦ boolToRat (liftY z i)) (whChar U) *
        eval (fun i ↦ boolToRat (liftY z i)) (whChar U₀) =
      if U = U₀ then (2 : ℚ) ^ F.card else 0 := by
    intro U hU
    have hUF : U ⊆ F := h𝒰 U hU
    have hterm : ∀ z : F → Bool,
        eval (fun i ↦ boolToRat (liftY z i)) (whChar U) *
          eval (fun i ↦ boolToRat (liftY z i)) (whChar U₀) =
        ∏ j : F, if xor (decide (j.1 ∈ U)) (decide (j.1 ∈ U₀)) then boolSign (z j) else 1 := by
      intro z
      rw [hev z U hUF, hev z U₀ hU₀F, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases h1 : j.1 ∈ U <;> by_cases h2 : j.1 ∈ U₀ <;> cases z j <;>
        norm_num [h1, h2, boolSign_false, boolSign_true]
    simp_rw [hterm]
    have hfact : (∑ z : F → Bool,
        ∏ j : F, if xor (decide (j.1 ∈ U)) (decide (j.1 ∈ U₀)) then boolSign (z j) else 1) =
        ∏ j : F, ∑ b : Bool,
          if xor (decide (j.1 ∈ U)) (decide (j.1 ∈ U₀)) then boolSign b else 1 := by
      rw [Fintype.prod_sum]
    rw [hfact]
    split_ifs with heq
    · subst heq
      simp
    · have hex : ∃ i ∈ F, xor (decide (i ∈ U)) (decide (i ∈ U₀)) = true := by
        by_contra hall
        push Not at hall
        apply heq
        ext i
        by_cases hiF : i ∈ F
        · have h := hall i hiF
          by_cases h1 : i ∈ U <;> by_cases h2 : i ∈ U₀ <;> simp_all
        · exact ⟨fun h ↦ absurd (hUF h) hiF, fun h ↦ absurd (hU₀F h) hiF⟩
      obtain ⟨i, hiF, hxor⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨i, hiF⟩) ?_
      simp [hxor, boolSign_false, boolSign_true]
  have hsum0 : ∑ z : F → Bool,
      (∑ U ∈ 𝒰, c U * eval (fun i ↦ boolToRat (liftY z i)) (whChar U)) *
        eval (fun i ↦ boolToRat (liftY z i)) (whChar U₀) = 0 :=
    Finset.sum_eq_zero fun z _ ↦ by rw [hzero (liftY z), zero_mul]
  simp_rw [Finset.sum_mul, mul_assoc] at hsum0
  rw [Finset.sum_comm] at hsum0
  simp_rw [← Finset.mul_sum] at hsum0
  rw [Finset.sum_eq_single U₀
    (fun U hU hne ↦ by rw [horth U hU, ite_eq_right hne, mul_zero])
    (fun h ↦ absurd hU₀ h), horth U₀ hU₀, ite_eq_left rfl] at hsum0
  exact (mul_eq_zero.1 hsum0).resolve_right (pow_ne_zero _ (by norm_num))

end BooleanProductAndWalshHadamard

/-! ### Section 3.2.2: Executable Algorithm 1 (`alg:conversion`), Lemma 3.6 & Theorem 3.7 -/

section ConversionAlgorithm

/-- Enumerate the `2^m` Walsh–Hadamard `(signBit, freeMask)` terms of `∏_{i ∈ q} M(f_i)` for a
monomial `q : RawMonom` of length `m`; the final entry corresponds to the full product (the
longest Boolean term `f_{i₁} ⊕ ⋯ ⊕ f_{i_m}`), and `dropLast` lists all `2^m - 1` proper
submonomials. -/
@[expose]
def subseqTerms (n : ℕ) (varExpr : List BVRow) (q : RawMonom) : List (Bool × List Bool) :=
  q.foldl
    (fun acc i ↦
      let e := varExpr.getD i (zeroBits n, false)
      acc.flatMap fun p ↦ [(p.1, p.2), (xor (!p.1) e.2, xorBits p.2 e.1)])
    [(false, zeroBits n)]

/-- Base case `subseqTerms n varExpr [] = [(false, zeroBits n)]`. -/
theorem subseqTerms_nil (n : ℕ) (varExpr : List BVRow) :
    subseqTerms n varExpr [] = [(false, zeroBits n)] := rfl

/-- Appending one variable `i` doubles `subseqTerms` via `flatMap`. -/
theorem subseqTerms_append_singleton (n : ℕ) (varExpr : List BVRow) (rs : RawMonom) (i : ℕ) :
    subseqTerms n varExpr (rs ++ [i]) =
      (subseqTerms n varExpr rs).flatMap fun p ↦
        let e := varExpr.getD i (zeroBits n, false)
        [(p.1, p.2), (xor (!p.1) e.2, xorBits p.2 e.1)] := by
  simp [subseqTerms]

/-- Free-variable Walsh–Hadamard mask `charMask` of the longest Boolean term of `q`. -/
@[expose]
def monomCharMask (n : ℕ) (varExpr : List BVRow) (q : RawMonom) : List Bool :=
  q.foldl (fun u i ↦ xorBits u (varExpr.getD i (zeroBits n, false)).1) (zeroBits n)

/-- Base case `monomCharMask n varExpr [] = zeroBits n`. -/
theorem monomCharMask_nil (n : ℕ) (varExpr : List BVRow) :
    monomCharMask n varExpr [] = zeroBits n := rfl

/-- Appending one variable `i` XORs `monomCharMask` with
`(varExpr.getD i (zeroBits n, false)).1`. -/
theorem monomCharMask_append_singleton (n : ℕ) (varExpr : List BVRow) (qs : RawMonom) (i : ℕ) :
    monomCharMask n varExpr (qs ++ [i]) =
      xorBits (monomCharMask n varExpr qs) (varExpr.getD i (zeroBits n, false)).1 := by
  simp [monomCharMask]

/-- Sign bit `charSign` of the longest Boolean term of `q` in the Walsh–Hadamard expansion of
`∏_{i ∈ q} M(f_i)`. -/
@[expose]
def monomCharSign (varExpr : List BVRow) (q : RawMonom) : Bool :=
  q.foldl (fun s i ↦ xor (!s) (varExpr.getD i ([], false)).2) false

/-- State `(G₂, dict)` of Algorithm 1 (`alg:conversion`, `main.tex:741–770`): `G₂` accumulates the
monic reduced `degLex` basis elements discovered so far, and `dict` maps each distinct free-variable
character mask `U` of an accepted basis monomial `b ∈ B(G₂)` to an integer-coefficient polynomial
`P_U` supported on `B(G₂)` satisfying `P_U ≡ χ_U (mod I_C)`. -/
abbrev Alg1State : Type := List RawPoly × List (List Bool × RawPoly)

/-- One `d`-independent iteration of Algorithm 1 (`alg:conversion`, `main.tex:751–767`) processing
candidate monomial `q`. -/
@[expose]
def alg1Step (n : ℕ) (varExpr : List BVRow) (st : Alg1State) (q : RawMonom) : Alg1State :=
  let G2 := st.1
  let dict := st.2
  if G2.any (fun g ↦ (rawMonomDiv q (g.headD ([], 0)).1).isSome) then
    st
  else
    let terms := subseqTerms n varExpr q
    let last := terms.getLastD (false, zeroBits n)
    let proper := terms.dropLast
    let sumProper : RawPoly := proper.foldl
      (fun acc pr ↦
        let pu := ((dict.find? fun kv ↦ decide (kv.1 = pr.2)).map Prod.snd).getD []
        if pr.1 then rawPolySub acc pu else rawPolyAdd acc pu)
      []
    let twoPow : ℚ := ((2 : ℚ) ^ q.length)
    match dict.find? (fun kv ↦ decide (kv.1 = last.2)) with
    | none =>
        let diff := rawPolySub (rawPolyMonom q twoPow) sumProper
        let pu := if last.1 then rawPolyNeg diff else diff
        (G2, dict ++ [(last.2, pu)])
    | some kv =>
        let tot := if last.1 then rawPolySub sumProper kv.2 else rawPolyAdd sumProper kv.2
        let g := rawPolySub (rawPolyMonom q 1) (rawPolySmul twoPow⁻¹ tot)
        (G2 ++ [g], dict)

/-- Execute Algorithm 1 over a sorted list `monoms` of candidate monomials. -/
@[expose]
def runAlg1OnMonoms (n : ℕ) (varExpr : List BVRow) (monoms : List RawMonom) : Alg1State :=
  monoms.foldl (alg1Step n varExpr) ([], [(zeroBits n, [([], 1)])])

/-- Equation characterization of `alg1Step` via its divisibility guard and dictionary lookup. -/
theorem alg1Step_eq_ite (n : ℕ) (varExpr : List BVRow) (st : Alg1State) (q : RawMonom) :
    alg1Step n varExpr st q =
      if st.1.any (fun g ↦ (rawMonomDiv q (g.headD ([], 0)).1).isSome) then st
      else
        let terms := subseqTerms n varExpr q
        let last := terms.getLastD (false, zeroBits n)
        let proper := terms.dropLast
        let sumProper : RawPoly := proper.foldl
          (fun acc pr ↦
            let pu := ((st.2.find? fun kv ↦ decide (kv.1 = pr.2)).map Prod.snd).getD []
            if pr.1 then rawPolySub acc pu else rawPolyAdd acc pu)
          []
        let twoPow : ℚ := ((2 : ℚ) ^ q.length)
        match st.2.find? (fun kv ↦ decide (kv.1 = last.2)) with
        | none =>
            let diff := rawPolySub (rawPolyMonom q twoPow) sumProper
            let pu := if last.1 then rawPolyNeg diff else diff
            (st.1, st.2 ++ [(last.2, pu)])
        | some kv =>
            let tot := if last.1 then rawPolySub sumProper kv.2 else rawPolyAdd sumProper kv.2
            let g := rawPolySub (rawPolyMonom q 1) (rawPolySmul twoPow⁻¹ tot)
            (st.1 ++ [g], st.2) := rfl

/-- Initial state `runAlg1OnMonoms n varExpr [] = ([], [(zeroBits n, [([], 1)])])`. -/
theorem runAlg1OnMonoms_nil (n : ℕ) (varExpr : List BVRow) :
    runAlg1OnMonoms n varExpr [] = ([], [(zeroBits n, [([], 1)])]) := rfl

/-- Step equation `runAlg1OnMonoms n varExpr (ls ++ [x]) = alg1Step ...`. -/
theorem runAlg1OnMonoms_append_singleton (n : ℕ) (varExpr : List BVRow) (ls : List RawMonom)
    (x : RawMonom) :
    runAlg1OnMonoms n varExpr (ls ++ [x]) =
      alg1Step n varExpr (runAlg1OnMonoms n varExpr ls) x := by
  simp [runAlg1OnMonoms]

/-- Fold characterization of `runAlg1OnMonoms`. -/
theorem runAlg1OnMonoms_eq_foldl (n : ℕ) (varExpr : List BVRow) (monoms : List RawMonom) :
    runAlg1OnMonoms n varExpr monoms =
      monoms.foldl (alg1Step n varExpr) ([], [(zeroBits n, [([], 1)])]) := rfl

/-- Full raw executable computation of the `d`-truncated reduced monic `degLex` Gröbner basis from
a compiled equation list `eqs` and candidate monomial queue `monoms`: runs GF(2) RREF first,
returning `{1}` if inconsistent (when `d` is arbitrary, `1` has total degree `0 ≤ d`!) and running
Algorithm 1 otherwise. -/
@[expose]
def minorityRawGBFromMonoms (templates : List (List (List ℕ × Bool)))
    (ri : RawInstance) (monoms : List RawMonom) : List RawPoly :=
  let n := ri.1
  let eqs := compileMinorityEqs templates ri
  match gf2RREFPivots n eqs with
  | none => [[([], 1)]]
  | some pivots =>
      let varExpr := pivotsToVarExpr n pivots
      canonRawBasis (runAlg1OnMonoms n varExpr monoms).1

/-- Match characterization of `minorityRawGBFromMonoms` on `gf2RREFPivots`. -/
theorem minorityRawGBFromMonoms_eq_match (templates : List (List (List ℕ × Bool)))
    (ri : RawInstance) (monoms : List RawMonom) :
    minorityRawGBFromMonoms templates ri monoms =
      match gf2RREFPivots ri.1 (compileMinorityEqs templates ri) with
      | none => [[([], 1)]]
      | some pivots =>
          canonRawBasis (runAlg1OnMonoms ri.1 (pivotsToVarExpr ri.1 pivots) monoms).1 := rfl

/-- Full raw executable `d`-truncated reduced monic `degLex` Gröbner basis for a Boolean
minority-closed CSP instance `ri : RawInstance`. -/
@[expose]
def minorityRawGB (templates : List (List (List ℕ × Bool))) (d : ℕ) (ri : RawInstance) :
    List RawPoly :=
  minorityRawGBFromMonoms templates ri (enumMonomsPosUpTo ri.1 d)

/-- `minorityRawGB` evaluates `minorityRawGBFromMonoms` on `enumMonomsPosUpTo ri.1 d`. -/
theorem minorityRawGB_eq_fromMonoms (templates : List (List (List ℕ × Bool))) (d : ℕ)
    (ri : RawInstance) :
    minorityRawGB templates d ri =
      minorityRawGBFromMonoms templates ri (enumMonomsPosUpTo ri.1 d) :=
  rfl

/-- The `d`-truncated reduced monic `degLex` Gröbner basis `G₂ ⊆ ℚ[x₀, …, x_{n-1}]` computed by
Algorithm 1 for a Boolean minority-closed language `Γ` and instance `C : Instance Γ`. -/
@[expose]
noncomputable def minorityTruncatedGB {Γ : Language booleanDomain} (hΓ : Γ.IsMinorityClosed)
    (d : ℕ) (C : Instance Γ) : Finset (MvPolynomial (Fin C.numVars) ℚ) :=
  ((minorityRawGB (minorityRawTemplates hΓ) d (instanceToRaw Γ C)).map
    (rawToMvPoly C.numVars)).toFinset

/-- `minorityTruncatedGB` maps `minorityRawGB` into `Finset (MvPolynomial (Fin C.numVars) ℚ)`. -/
theorem minorityTruncatedGB_eq_toFinset {Γ : Language booleanDomain} (hΓ : Γ.IsMinorityClosed)
    (d : ℕ) (C : Instance Γ) :
    minorityTruncatedGB hΓ d C =
      ((minorityRawGB (minorityRawTemplates hΓ) d (instanceToRaw Γ C)).map
        (rawToMvPoly C.numVars)).toFinset := rfl

/-- Constant-in-`n` upper bound on the number of terms of any dictionary polynomial `P_U` of degree
at most `m`. -/
@[expose]
def puTermBound : ℕ → ℕ
  | 0 => 1
  | m + 1 => 1 + 2 ^ (m + 1) * puTermBound m

/-- Step equation for `puTermBound`. -/
theorem puTermBound_succ (m : ℕ) : puTermBound (m + 1) = 1 + 2 ^ (m + 1) * puTermBound m := rfl

/-- Constant-in-`n` upper bound on the integer coefficient magnitude `|coeff|` of any dictionary
polynomial `P_U` of degree at most `m`. -/
@[expose]
def puNumBound : ℕ → ℕ
  | 0 => 1
  | m + 1 => 2 ^ (m + 1) * (1 + puNumBound m)

/-- Base case `puNumBound 0 = 1`. -/
theorem puNumBound_zero : puNumBound 0 = 1 := rfl

/-- Step equation for `puNumBound`. -/
theorem puNumBound_succ (m : ℕ) : puNumBound (m + 1) = 2 ^ (m + 1) * (1 + puNumBound m) := rfl

/-- Monotonicity of `puTermBound`. -/
theorem puTermBound_mono : Monotone puTermBound :=
  monotone_nat_of_le_succ fun m ↦ by
    dsimp only [puTermBound]
    have h1 : 1 * puTermBound m ≤ 2 ^ (m + 1) * puTermBound m :=
      Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))
    omega

/-- Monotonicity of `puNumBound`. -/
theorem puNumBound_mono : Monotone puNumBound :=
  monotone_nat_of_le_succ fun m ↦ by
    dsimp only [puNumBound]
    have h1 : 1 * (1 + puNumBound m) ≤ 2 ^ (m + 1) * (1 + puNumBound m) :=
      Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))
    omega

/-- Walsh–Hadamard expansion and subsequence characterization of `subseqTerms`. -/
theorem subseqTerms_spec {n : ℕ} {varExpr : List BVRow}
    (hve : varExpr.length = n ∧ ∀ e ∈ varExpr, e.1.length = n) (q : RawMonom) :
    (subseqTerms n varExpr q).length = 2 ^ q.length ∧
      (subseqTerms n varExpr q).getLastD (false, zeroBits n) =
        (monomCharSign varExpr q, monomCharMask n varExpr q) ∧
      (∀ pr ∈ (subseqTerms n varExpr q).dropLast,
        ∃ sub : RawMonom, sub.Sublist q ∧ sub.length < q.length ∧
          pr = (monomCharSign varExpr sub, monomCharMask n varExpr sub)) ∧
      (∀ pr ∈ subseqTerms n varExpr q, pr.2.length = n) ∧
      ∀ b : Fin n → Bool,
        ((q.map fun i ↦
          eval (fun k ↦ boolToRat (b k))
            (regLift (maskSupport n (varExpr.getD i (zeroBits n, false)).1)
              (varExpr.getD i (zeroBits n, false)).2)).prod) =
        ((2 : ℚ) ^ q.length)⁻¹ *
          ((subseqTerms n varExpr q).map fun pr ↦
            boolSign pr.1 * eval (fun k ↦ boolToRat (b k)) (whChar (maskSupport n pr.2))).sum := by
  induction q using List.reverseRecOn with
  | nil =>
    have hemp : maskSupport n (List.replicate n false) = ∅ := by
      ext j; simp [mem_maskSupport_iff, List.getD_eq_getElem?_getD]
    simp [subseqTerms, monomCharSign, monomCharMask, zeroBits_eq_replicate, boolSign_false,
      hemp, whChar_empty]
  | append_singleton qs i ih =>
    obtain ⟨hlen, hlast, hprop, hmlen, hprod⟩ := ih
    let e := varExpr.getD i (zeroBits n, false)
    have helen : e.1.length = n := by
      by_cases hi : i < varExpr.length
      · have he : e = varExpr[i] := by simp [e, List.getD_eq_getElem?_getD, hi]
        rw [he]; exact hve.2 _ (List.getElem_mem hi)
      · have hnone : varExpr[i]? = none := List.getElem?_eq_none (not_lt.1 hi)
        simp [e, List.getD_eq_getElem?_getD, hnone, zeroBits_eq_replicate]
    have he2 : (varExpr.getD i ([], false)).2 = e.2 := by
      by_cases hi : i < varExpr.length
      · simp [e, List.getD_eq_getElem?_getD, hi]
      · have hnone : varExpr[i]? = none := List.getElem?_eq_none (not_lt.1 hi)
        simp [e, List.getD_eq_getElem?_getD, hnone]
    set old := subseqTerms n varExpr qs
    have hold_ne : old ≠ [] := List.ne_nil_of_length_pos (by rw [hlen]; positivity)
    have hts_eq : subseqTerms n varExpr (qs ++ [i]) =
        old.flatMap fun p ↦ [(p.1, p.2), (xor (!p.1) e.2, xorBits p.2 e.1)] := by
      simp [subseqTerms, List.foldl_append, e, old]
    have hlen' : (subseqTerms n varExpr (qs ++ [i])).length = 2 ^ (qs ++ [i]).length := by
      have htwo : ∀ l : List (Bool × List Bool),
          (l.flatMap fun p ↦ [(p.1, p.2), (xor (!p.1) e.2, xorBits p.2 e.1)]).length =
            l.length * 2 := by
        intro l
        induction l with
        | nil => simp
        | cons _ ls ih' =>
          rw [List.flatMap_cons, List.length_append, ih', List.length_cons]
          dsimp only [List.length]; omega
      rw [hts_eq, htwo, hlen, List.length_append, List.length_singleton, pow_succ]
    have hsplit_old : old = old.dropLast ++ [old.getLast hold_ne] :=
      (List.dropLast_append_getLast hold_ne).symm
    have hgetLast : old.getLast hold_ne =
        (monomCharSign varExpr qs, monomCharMask n varExpr qs) := by
      have hg : ∀ (l : List (Bool × List Bool)) (hl : l ≠ []),
          l.getLastD (false, zeroBits n) = l.getLast hl := by
        intro l hl
        cases l using List.reverseRecOn with
        | nil => exact absurd rfl hl
        | append_singleton _ _ => simp
      rwa [← hg old hold_ne]
    have hts_split : subseqTerms n varExpr (qs ++ [i]) =
        ((old.dropLast.flatMap fun p ↦ [(p.1, p.2), (xor (!p.1) e.2, xorBits p.2 e.1)]) ++
          [(monomCharSign varExpr qs, monomCharMask n varExpr qs)]) ++
        [(monomCharSign varExpr (qs ++ [i]), monomCharMask n varExpr (qs ++ [i]))] := by
      rw [hts_eq]
      conv_lhs => rw [hsplit_old]
      simp only [List.flatMap_append, hgetLast, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, monomCharSign, monomCharMask, List.foldl_append, List.foldl_cons,
        List.foldl_nil, he2, List.append_assoc]
      rfl
    have hmlen' : ∀ pr ∈ subseqTerms n varExpr (qs ++ [i]), pr.2.length = n := by
      rw [hts_eq]
      intro pr hpr
      obtain ⟨p, hp, hpr'⟩ := List.mem_flatMap.1 hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr'
      rcases hpr' with rfl | rfl
      · exact hmlen p hp
      · exact length_xorBits (hmlen p hp) helen
    refine ⟨hlen', ?_, ?_, hmlen', fun b ↦ ?_⟩
    · rw [hts_split, List.getLastD_concat]
    · rw [hts_split, List.dropLast_concat]
      intro pr hpr
      rcases List.mem_append.1 hpr with h1 | h2
      · obtain ⟨p, hp, hpr'⟩ := List.mem_flatMap.1 h1
        obtain ⟨sub, hsub, hslen, rfl⟩ := hprop p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr'
        rcases hpr' with rfl | rfl
        · exact ⟨sub, hsub.trans (List.sublist_append_left qs [i]), by simp; omega, rfl⟩
        · exact ⟨sub ++ [i], hsub.append (List.Sublist.refl [i]), by simp; omega,
            by simp only [monomCharSign, monomCharMask, List.foldl_append, List.foldl_cons,
              List.foldl_nil, he2]; rfl⟩
      · rw [List.mem_singleton.1 h2]
        exact ⟨qs, List.sublist_append_left qs [i], by simp, rfl⟩
    · rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        hprod b, hts_eq, List.length_append, List.length_singleton, pow_succ, mul_inv]
      have hflat_sum : ∀ l : List (Bool × List Bool), (∀ p ∈ l, p.2.length = n) →
          ((l.flatMap fun p ↦ [(p.1, p.2), (xor (!p.1) e.2, xorBits p.2 e.1)]).map fun pr ↦
            boolSign pr.1 * eval (fun k ↦ boolToRat (b k)) (whChar (maskSupport n pr.2))).sum =
          ((l.map fun pr ↦
            boolSign pr.1 * eval (fun k ↦ boolToRat (b k)) (whChar (maskSupport n pr.2))).sum) *
          (1 - boolSign e.2 * eval (fun k ↦ boolToRat (b k)) (whChar (maskSupport n e.1))) := by
        intro l hl
        induction l with
        | nil => simp
        | cons p ps ih' =>
          have hpl : p.2.length = n := hl p List.mem_cons_self
          have hps := ih' fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
          have hwh_xor : eval (fun k ↦ boolToRat (b k)) (whChar (maskSupport n (xorBits p.2 e.1))) =
              eval (fun k ↦ boolToRat (b k)) (whChar (maskSupport n p.2)) *
                eval (fun k ↦ boolToRat (b k)) (whChar (maskSupport n e.1)) := by
            rw [eval_whChar_maskSupport (length_xorBits hpl helen),
              eval_whChar_maskSupport hpl, eval_whChar_maskSupport helen,
              evalBits_xorBits (hpl.trans helen.symm), boolSign_xor]
          have hsgn : boolSign (xor (!p.1) e.2) = -(boolSign p.1 * boolSign e.2) := by
            cases p.1 <;> cases e.2 <;> norm_num [boolSign_false, boolSign_true]
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
            List.map_nil, List.sum_cons, List.sum_nil, add_zero, hps, hwh_xor, hsgn]
          ring
      rw [hflat_sum old hmlen]
      simp only [e, regLift_eq_whChar, map_mul, eval_C, map_sub, map_one]
      ring

/-- Soundness and mask-length guarantees of `pivotsToVarExpr`. -/
theorem pivotsToVarExpr_spec {n : ℕ} {pivots : List (ℕ × BVRow)}
    (hpiv : IsRREFPivotTable n pivots) :
    (pivotsToVarExpr n pivots).length = n ∧
      (∀ e ∈ pivotsToVarExpr n pivots,
        e.1.length = n ∧ ∀ q ∈ pivots, e.1.getD q.1 false = false) ∧
      ∀ b : Fin n → Bool,
        SatisfiesPivots pivots (fun i ↦ if h : i < n then b ⟨i, h⟩ else false) →
        ∀ i : Fin n,
          boolToRat (b i) =
            eval (fun k ↦ boolToRat (b k))
              (regLift (maskSupport n ((pivotsToVarExpr n pivots).getD i.val (zeroBits n, false)).1)
                ((pivotsToVarExpr n pivots).getD i.val (zeroBits n, false)).2) := by
  let ve := pivotsToVarExpr n pivots
  have hlen : ve.length = n := by simp [ve, pivotsToVarExpr_eq_map_range]
  have hget : ∀ i : Fin n, ve.getD i.val (zeroBits n, false) =
      match pivots.find? (fun pr ↦ decide (pr.1 = i.val)) with
      | some pr => pr.2
      | none => (unitBits n i.val, false) := fun i ↦ by
    dsimp only [ve]
    rw [pivotsToVarExpr_eq_map_range, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.2, Option.map_some, Option.getD_some]
    rfl
  refine ⟨hlen, fun e he ↦ ?_, fun b hsat i ↦ ?_⟩
  · simp only [pivotsToVarExpr_eq_map_range, List.mem_map, List.mem_range] at he
    obtain ⟨i, _, rfl⟩ := he
    cases hf : pivots.find? (fun pr ↦ decide (pr.1 = i)) with
    | some pr =>
      have hpr := List.mem_of_find?_eq_some hf
      exact ⟨hpiv.supp_len pr hpr, hpiv.supp_no_pivot pr hpr⟩
    | none =>
      refine ⟨by simp [unitBits_eq_map_range], fun q hq ↦ ?_⟩
      have hne : q.1 ≠ i := by
        have := List.find?_eq_none.1 hf q hq
        simpa using this
      rw [getD_unitBits]
      simp [hne]
  · rw [show pivotsToVarExpr n pivots = ve from rfl, hget i]
    cases hf : pivots.find? (fun pr ↦ decide (pr.1 = i.val)) with
    | some pr =>
      dsimp only
      have hpr := List.mem_of_find?_eq_some hf
      have hpi : pr.1 = i.val :=
        of_decide_eq_true (List.find?_some (p := fun x : ℕ × BVRow ↦ decide (x.1 = i.val)) hf)
      rw [eval_regLift_maskSupport (hpiv.supp_len pr hpr)]
      have hs := hsat pr hpr
      simp only [hpi, i.2, dite_true] at hs
      rw [hs]
    | none =>
      dsimp only
      have hulen : (unitBits n i.val).length = n := by simp [unitBits_eq_map_range]
      rw [eval_regLift_maskSupport hulen, evalBits_unitBits i.2]
      simp [i.2]

/-- Integer-coefficient and term-count bounds for `rawPolyAdd` and `rawPolySub`. -/
theorem int_poly_add_sub_bounds {n d M₁ M₂ A₁ A₂ : ℕ} {p₁ p₂ : RawPoly}
    (hwf₁ : RawPoly.WF n p₁) (hwf₂ : RawPoly.WF n p₂)
    (hl₁ : p₁.length ≤ M₁) (hl₂ : p₂.length ≤ M₂)
    (ht₁ : ∀ t ∈ p₁, t.1.length ≤ d ∧ t.2.den = 1 ∧ t.2.num.natAbs ≤ A₁)
    (ht₂ : ∀ t ∈ p₂, t.1.length ≤ d ∧ t.2.den = 1 ∧ t.2.num.natAbs ≤ A₂)
    (sgn : Bool) :
    RawPoly.WF n (if sgn then rawPolySub p₁ p₂ else rawPolyAdd p₁ p₂) ∧
      (if sgn then rawPolySub p₁ p₂ else rawPolyAdd p₁ p₂).length ≤ M₁ + M₂ ∧
      ∀ t ∈ (if sgn then rawPolySub p₁ p₂ else rawPolyAdd p₁ p₂),
        t.1.length ≤ d ∧ t.2.den = 1 ∧ t.2.num.natAbs ≤ A₁ + A₂ ∧
          (t.1 ∈ p₁.map Prod.fst ∨ t.1 ∈ p₂.map Prod.fst) := by
  have hadd : ∀ {q₂ : RawPoly}, RawPoly.WF n q₂ → q₂.length ≤ M₂ →
      (∀ t ∈ q₂, t.1.length ≤ d ∧ t.2.den = 1 ∧ t.2.num.natAbs ≤ A₂ ∧
        t.1 ∈ p₂.map Prod.fst) →
      let r := rawPolyAdd p₁ q₂
      RawPoly.WF n r ∧ r.length ≤ M₁ + M₂ ∧
        ∀ t ∈ r, t.1.length ≤ d ∧ t.2.den = 1 ∧ t.2.num.natAbs ≤ A₁ + A₂ ∧
          (t.1 ∈ p₁.map Prod.fst ∨ t.1 ∈ p₂.map Prod.fst) := by
    intro q₂ hq₂ hlq₂ htq₂
    have hwf := (rawPolyAdd_spec hwf₁ hq₂).1
    let upd₁ := p₁.map fun t ↦
      match q₂.find? (fun s ↦ decide (s.1 = t.1)) with
      | none => t
      | some s => (t.1, t.2 + s.2)
    let only₂ := q₂.filter fun s ↦ !(p₁.any fun t ↦ decide (t.1 = s.1))
    let comb := (upd₁ ++ only₂).filter fun t ↦ decide (t.2 ≠ 0)
    have hnd₁ : p₁.Pairwise (fun a b ↦ a.1 ≠ b.1) :=
      hwf₁.2.imp fun h heq ↦ by rw [heq, rawMonomLt_irrefl] at h; cases h
    have hnd₂ : q₂.Pairwise (fun a b ↦ a.1 ≠ b.1) :=
      hq₂.2.imp fun h heq ↦ by rw [heq, rawMonomLt_irrefl] at h; cases h
    have hfu : ∀ u : RawMonom × ℚ,
        (match q₂.find? (fun s : RawMonom × ℚ ↦ decide (s.1 = u.1)) with
         | none => u | some s => (u.1, u.2 + s.2)).1 = u.1 := fun u ↦ by
      cases q₂.find? (fun s : RawMonom × ℚ ↦ decide (s.1 = u.1)) <;> rfl
    have hnd_c : comb.Pairwise (fun a b ↦ a.1 ≠ b.1) := by
      refine List.Pairwise.filter _
        (List.pairwise_append.2 ⟨?_, hnd₂.filter _, fun a ha b hb ↦ ?_⟩)
      · rw [List.pairwise_map]
        exact hnd₁.imp fun {a b} hne heq ↦ hne ((hfu a).symm.trans (heq.trans (hfu b)))
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
        rw [hfu u]
        intro heq
        have hany : (p₁.any fun v ↦ decide (v.1 = b.1)) = true :=
          List.any_eq_true.2 ⟨u, hu, decide_eq_true heq⟩
        have hnot := (List.mem_filter.1 hb).2
        simp [hany] at hnot
    obtain ⟨hperm, _⟩ := sortDescRawPoly_spec comb hnd_c
    have hlen : (rawPolyAdd p₁ q₂).length ≤ M₁ + M₂ := by
      change (sortDescRawPoly comb).length ≤ M₁ + M₂
      rw [hperm.length_eq]
      refine (List.length_filter_le _ _).trans ?_
      rw [List.length_append]
      have hu : upd₁.length ≤ M₁ := by simpa [upd₁] using hl₁
      have ho : only₂.length ≤ M₂ := (List.length_filter_le _ _).trans hlq₂
      omega
    refine ⟨hwf, hlen, fun t ht ↦ ?_⟩
    have htc := (List.mem_filter.1 (hperm.mem_iff.1 ht)).1
    rcases List.mem_append.1 htc with h1 | h2
    · obtain ⟨u, hu, heq⟩ := List.mem_map.1 h1
      obtain ⟨hud, huden, hunum⟩ := ht₁ u hu
      cases hf : q₂.find? (fun s ↦ decide (s.1 = u.1)) with
      | none =>
        rw [hf] at heq; subst heq; dsimp only
        exact ⟨hud, huden, by omega, Or.inl (List.mem_map_of_mem hu)⟩
      | some s =>
        rw [hf] at heq; subst heq; dsimp only
        obtain ⟨_, hsden, hsnum, _⟩ := htq₂ s (List.mem_of_find?_eq_some hf)
        have hu_int : u.2 = (u.2.num : ℚ) := by
          rw [← Rat.num_div_den u.2, huden]; simp
        have hs_int : s.2 = (s.2.num : ℚ) := by
          rw [← Rat.num_div_den s.2, hsden]; simp
        have hsum_int : u.2 + s.2 = ((u.2.num + s.2.num : ℤ) : ℚ) := by
          rw [hu_int, hs_int]; push_cast; rfl
        refine ⟨hud, by rw [hsum_int, Rat.den_intCast], ?_,
          Or.inl (List.mem_map_of_mem (f := Prod.fst) hu)⟩
        rw [hsum_int, Rat.num_intCast]
        exact (Int.natAbs_add_le _ _).trans (by omega)
    · have hq := (List.mem_filter.1 h2).1
      obtain ⟨hd', hden', hnum', hmem'⟩ := htq₂ t hq
      exact ⟨hd', hden', by omega, Or.inr hmem'⟩
  cases sgn
  · exact hadd hwf₂ hl₂ fun t ht ↦
      ⟨(ht₂ t ht).1, (ht₂ t ht).2.1, (ht₂ t ht).2.2, List.mem_map_of_mem ht⟩
  · exact hadd (rawPolyNeg_spec hwf₂).1 (by simpa [rawPolyNeg_eq_map] using hl₂) fun t ht ↦ by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
      obtain ⟨hsd, hsden, hsnum⟩ := ht₂ s hs
      exact ⟨hsd, by rw [Rat.den_neg_eq_den, hsden],
        by rw [Rat.num_neg_eq_neg_num, Int.natAbs_neg]; exact hsnum,
        List.mem_map.2 ⟨s, hs, rfl⟩⟩

/-- Structural and numeric properties of each basis element `g ∈ G₂` produced by Algorithm 1:
monic, in `I_C`, degree `m ≤ d`, bounded term count and dyadic coefficients `den ∣ 2^m`, and at
most ONE same-degree tail term whose coefficient is `±1`. -/
structure IsMinorityBasisPoly {Γ : Language booleanDomain} (C : Instance Γ) (d : ℕ)
    (B : List RawMonom) (g : RawPoly) : Prop where
  /-- Canonical polynomial well-formedness. -/
  wf : RawPoly.WF C.numVars g
  /-- Nonempty monic head `(q, 1) :: tail` with `1 ≤ q.length ≤ d`, tail monomials in `B`,
  bounded size and dyadic coefficients, and at most one degree-`q.length` tail term (with coeff
  `±1`). -/
  shape : ∃ (q : RawMonom) (tail : RawPoly),
    g = (q, 1) :: tail ∧
    1 ≤ q.length ∧ q.length ≤ d ∧
    rawToMvPoly C.numVars g ∈ C.combinatorialIdeal ∧
    tail.length ≤ 2 ^ q.length * puTermBound q.length ∧
    (∀ t ∈ tail, t.1 ∈ B ∧ rawMonomLt t.1 q = true ∧
      t.2.den ∣ 2 ^ q.length ∧ t.2.num.natAbs ≤ 2 ^ q.length * puNumBound q.length) ∧
    ((∀ t ∈ tail, t.1.length < q.length) ∨
     (∃ b : RawMonom, ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ (b, s) ∈ tail ∧ b.length = q.length ∧
       ∀ t ∈ tail, t ≠ (b, s) → t.1.length < q.length))


end ConversionAlgorithm

end Papers.arxiv_2410_22102
