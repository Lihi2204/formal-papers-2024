module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Potechin and Aaron Zhang, "Bounds on
   the Total Coefficient Size of Nullstellensatz Proofs of the Pigeonhole Principle",
   lipics-icalp-2024-117, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2024.117. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.lipics_icalp_2024_117.PigeonholeDual

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total Coefficient Size Lower Bound for the Pigeonhole Principle

This module formalizes Section 3.1 and Theorem 1 of *Bounds on the Total Coefficient Size of
Nullstellensatz Proofs of the Pigeonhole Principle* (`lipics-icalp-2024-117`,
`doi:10.4230/LIPIcs.ICALP.2024.117`):

- **Definitions 18–23, Lemmas 19 & 24–25, Corollary 21**: Allowed hole sets `H_{W,i}`, flipped
  weakenings `W_S^{flip}`, signed weakenings `W_{i₁,i₂}^{\{-1,0,1\}}`, and the Cauchy–Schwarz
  upper bound `|𝔼(D W)| ≤ n⁻¹ 2^{-(n-1)} ‖D‖` over all weakenings `W` of `FPHP_n` and `PHP_n`.
- **Lemma 26 & Corollary 27**: Exact alternating-sum identity for `‖D‖²` via the `m_S` pairing
  involution and the bound `𝔼(D²) ≤ (n + 1)! / n^n`.
- **Theorem 1**: Every Nullstellensatz proof of `PHP_n` or `FPHP_n` (`n ≥ 1`) has total
  coefficient size at least `(n · 2^{n-1} / √(n + 1)) √(n! / n^n) = Ω(n^{3/4} (2 / √e)^n)`.
-/

public section

namespace Papers.lipics_icalp_2024_117

open MvPolynomial Cslib.Logic.PL

private theorem nat_factorial_cast_eq' {a b : ℕ} (h : a = b + 1) :
    (a.factorial : ℝ) = (a : ℝ) * (b.factorial : ℝ) := by
  subst h
  rw [Nat.factorial_succ]
  push_cast
  ring

/-! ### Definitions 18–23, Lemmas 19 & 24–25, Corollary 21: Weakening bounds -/

/-- Allowed holes for pigeon `i` under a Boolean monomial `m` (Definition 18). -/
@[expose] def monomialAllowedHoles (n : ℕ) (m : BoolMonomial (PHPVar n)) (i : Fin (n + 1)) :
    Finset (Fin n) :=
  Finset.univ.filter fun j ↦ (∀ j', (i, j') ∈ m.pos → j' = j) ∧ (i, j) ∉ m.neg

/-- Allowed holes `H_{W, i}` for pigeon `i` under a weakening `W = r · (x_{i₁, j} x_{i₂, j})`
of a hole axiom (Definition 18). -/
@[expose] def holeWeakeningAllowedHoles (n : ℕ) (r : BoolMonomial (PHPVar n))
    (i₁ i₂ : Fin (n + 1)) (j : Fin n) (i : Fin (n + 1)) : Finset (Fin n) :=
  monomialAllowedHoles n r i ∩ (if i = i₁ ∨ i = i₂ then {j} else Finset.univ)

/-- Evaluation of a Boolean monomial on a functional assignment is characterized by
`monomialAllowedHoles`. -/
theorem eval_boolMonomial_pigeonIndicator {n : ℕ} (m : BoolMonomial (PHPVar n))
    (f : FuncAssign n) :
    eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f)) (m.toPoly ℝ) =
      if ∀ i : Fin (n + 1), f i ∈ monomialAllowedHoles n m i then 1 else 0 := by
  rw [BoolMonomial.eval_toPoly]
  have hiff : m.satisfies (Algebraic.pigeonIndicator f) ↔
      ∀ i : Fin (n + 1), f i ∈ monomialAllowedHoles n m i := by
    simp only [BoolMonomial.satisfies_iff, Algebraic.pigeonIndicator, monomialAllowedHoles,
      Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, decide_eq_false_iff_not,
      Prod.forall]
    constructor
    · rintro ⟨hpos, hneg⟩ i
      exact ⟨fun j' hj' ↦ hpos i j' hj', fun hj ↦ hneg i (f i) hj rfl⟩
    · intro h
      exact ⟨fun i j' hj' ↦ (h i).1 j' hj', fun i j hj heq ↦ (h i).2 (heq ▸ hj)⟩
  by_cases hs : m.satisfies (Algebraic.pigeonIndicator f)
  · simp [hs, hiff.1 hs]
  · simp [hs, (not_iff_not.2 hiff).1 hs]

/-- Exact characterization of `H_{W, i}` (Definition 18): a hole-axiom weakening evaluates to `1`
on a functional assignment `f` iff `f i ∈ H_{W, i}` for every pigeon `i`. -/
theorem eval_holeWeakening_pigeonIndicator {n : ℕ} (r : BoolMonomial (PHPVar n))
    (i₁ i₂ : Fin (n + 1)) (j : Fin n) (f : FuncAssign n) :
    eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f))
        (r.toPoly ℝ * phpHoleAxiom n i₁ i₂ j) =
      if ∀ i : Fin (n + 1), f i ∈ holeWeakeningAllowedHoles n r i₁ i₂ j i then 1 else 0 := by
  rw [map_mul, eval_boolMonomial_pigeonIndicator, eval_phpHoleAxiom_pigeonIndicator]
  have hiff : ((∀ i, f i ∈ monomialAllowedHoles n r i) ∧ (f i₁ = j ∧ f i₂ = j)) ↔
      ∀ i, f i ∈ holeWeakeningAllowedHoles n r i₁ i₂ j i := by
    simp only [holeWeakeningAllowedHoles, Finset.mem_inter]
    constructor
    · rintro ⟨hm, h1, h2⟩ i
      refine ⟨hm i, ?_⟩
      split_ifs with hi
      · rcases hi with rfl | rfl <;> simp [h1, h2]
      · exact Finset.mem_univ _
    · intro h
      refine ⟨fun i ↦ (h i).1, ?_, ?_⟩
      · simpa using (h i₁).2
      · simpa using (h i₂).2
  by_cases h1 : ∀ i, f i ∈ monomialAllowedHoles n r i <;> by_cases h2 : f i₁ = j ∧ f i₂ = j <;>
    simp [h1, h2, ← hiff]

/-- Construct a canonical Boolean monomial whose allowed hole sets on functional assignments are
exactly `H i` for every pigeon `i`. -/
@[expose] def monomialOfAllowedHoles (n : ℕ) (H : Fin (n + 1) → Finset (Fin n)) :
    BoolMonomial (PHPVar n) where
  pos := ∅
  neg := Finset.univ.filter fun p : PHPVar n ↦ p.2 ∉ H p.1
  disjoint := Finset.disjoint_empty_left _

theorem monomialAllowedHoles_ofAllowedHoles (n : ℕ) (H : Fin (n + 1) → Finset (Fin n))
    (i : Fin (n + 1)) :
    monomialAllowedHoles n (monomialOfAllowedHoles n H) i = H i := by
  ext j
  simp [monomialAllowedHoles, monomialOfAllowedHoles]

/-- **Lemma 19**: if `W` is a weakening of a hole axiom `x_{i₁, j} x_{i₂, j}` (`i₁ ≠ i₂`) and
some pigeon `i ∉ {i₁, i₂}` has `H_{W, i} = [n]` (which for `n ≥ 2` follows automatically from
`H_{W, i} = [n]`), then `𝔼(D W) = 0`. -/
theorem lemma19_phpExpect_phpDual_mul_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (r : BoolMonomial (PHPVar n)) {i₁ i₂ : Fin (n + 1)} (h12 : i₁ ≠ i₂) (j : Fin n)
    {i : Fin (n + 1)} (hi1 : i ≠ i₁) (hi2 : i ≠ i₂)
    (hi : holeWeakeningAllowedHoles n r i₁ i₂ j i = Finset.univ) :
    phpExpect n (fun f ↦ phpDual n f *
      eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f))
        (r.toPoly ℝ * phpHoleAxiom n i₁ i₂ j)) = 0 := by
  let Wf : FuncAssign n → ℝ := fun f ↦
    eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f))
      (r.toPoly ℝ * phpHoleAxiom n i₁ i₂ j)
  have hWf (f : FuncAssign n) :
      Wf f = if ∀ k : Fin (n + 1), f k ∈ holeWeakeningAllowedHoles n r i₁ i₂ j k then 1 else 0 :=
    eval_holeWeakening_pigeonIndicator r i₁ i₂ j f
  have hindep : ∀ f₁ f₂ : FuncAssign n, (∀ k ≠ i, f₁ k = f₂ k) → Wf f₁ = Wf f₂ := by
    intro f₁ f₂ hf
    rw [hWf, hWf]
    have hiff : (∀ k, f₁ k ∈ holeWeakeningAllowedHoles n r i₁ i₂ j k) ↔
        ∀ k, f₂ k ∈ holeWeakeningAllowedHoles n r i₁ i₂ j k := by
      refine forall_congr' fun k ↦ ?_
      by_cases hki : k = i
      · subst hki; simp [hi]
      · rw [hf k hki]
    simp [hiff]
  change phpExpect n (fun f ↦ phpDual n f * Wf f) = 0
  rw [lemma16_phpExpect_phpDual_mul hn i Wf hindep]
  have hzero : (fun f ↦ injIndicator n (Finset.univ.erase i) f * Wf f) = fun _ ↦ 0 := by
    funext f
    rw [hWf, injIndicator_eq_ite]
    split_ifs with hinj hall
    · exfalso
      have hf1 : f i₁ = j := by
        have hm := hall i₁
        simp only [holeWeakeningAllowedHoles, Finset.mem_inter, true_or, ↓reduceIte,
          Finset.mem_singleton] at hm
        exact hm.2
      have hf2 : f i₂ = j := by
        have hm := hall i₂
        simp only [holeWeakeningAllowedHoles, Finset.mem_inter, or_true, ↓reduceIte,
          Finset.mem_singleton] at hm
        exact hm.2
      have hmem1 : i₁ ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hi1.symm, Finset.mem_univ _⟩
      have hmem2 : i₂ ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hi2.symm, Finset.mem_univ _⟩
      exact h12 (hinj (Finset.mem_coe.2 hmem1) (Finset.mem_coe.2 hmem2) (hf1.trans hf2.symm))
    · simp
    · simp
    · simp
  rw [hzero, phpExpect_const hn]

/-- For `n ≥ 2`, `H_{W, i} = [n]` automatically implies `i ∉ {i₁, i₂}`, recovering the
unconditional phrasing of Lemma 19. -/
theorem lemma19_of_two_le {n : ℕ} (hn : 2 ≤ n)
    (r : BoolMonomial (PHPVar n)) {i₁ i₂ : Fin (n + 1)} (h12 : i₁ ≠ i₂) (j : Fin n)
    {i : Fin (n + 1)} (hi : holeWeakeningAllowedHoles n r i₁ i₂ j i = Finset.univ) :
    phpExpect n (fun f ↦ phpDual n f *
      eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f))
        (r.toPoly ℝ * phpHoleAxiom n i₁ i₂ j)) = 0 := by
  have hi1 : i ≠ i₁ := by
    intro h; subst h
    have hcard : (holeWeakeningAllowedHoles n r i i₂ j i).card ≤ 1 := by
      refine (Finset.card_le_card Finset.inter_subset_right).trans ?_
      simp
    rw [hi, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hi2 : i ≠ i₂ := by
    intro h; subst h
    have hcard : (holeWeakeningAllowedHoles n r i₁ i j i).card ≤ 1 := by
      refine (Finset.card_le_card Finset.inter_subset_right).trans ?_
      simp
    rw [hi, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  exact lemma19_phpExpect_phpDual_mul_eq_zero (by omega) r h12 j hi1 hi2 hi

/-- At `n = 1`, the literal condition `H_{W, i} = [1]` holds for the hole axiom
`W = x_{0,0} x_{1,0}` at `i = 0` even though `W` contains `x_{0,0}` and `𝔼(D W) = 1 ≠ 0`
(Formalization Note for Lemma 19). -/
theorem lemma19_n_eq_one_boundary :
    holeWeakeningAllowedHoles 1 BoolMonomial.one 0 1 0 0 = Finset.univ ∧
      phpExpect 1 (fun f ↦ phpDual 1 f *
        eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f))
          (BoolMonomial.one.toPoly ℝ * phpHoleAxiom 1 0 1 0)) = 1 := by
  constructor
  · ext j
    fin_cases j
    simp [holeWeakeningAllowedHoles, monomialAllowedHoles]
  · have hW : ∀ f : FuncAssign 1,
        eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f))
          (BoolMonomial.one.toPoly ℝ * phpHoleAxiom 1 0 1 0) = 1 := by
      intro f
      rw [BoolMonomial.toPoly_one, one_mul, eval_phpHoleAxiom_pigeonIndicator]
      have h0 : f 0 = 0 := Subsingleton.elim _ _
      have h1 : f 1 = 0 := Subsingleton.elim _ _
      simp [h0, h1]
    simp_rw [hW, mul_one]
    rw [corollary17_phpExpect_phpDual le_rfl]
    norm_num

/-- **Definition 20 (`W_S^{flip}`)**: the canonical flipped weakening multiplier for
`r · x_{i₁, j} x_{i₂, j}` and `S ⊆ [n+1] \ {i₁, i₂}`. -/
@[expose] def flipMultiplier (n : ℕ) (r : BoolMonomial (PHPVar n))
    (i₁ i₂ : Fin (n + 1)) (j : Fin n) (S : Finset (Fin (n + 1))) :
    BoolMonomial (PHPVar n) :=
  monomialOfAllowedHoles n fun i ↦
    if i ∈ S then (holeWeakeningAllowedHoles n r i₁ i₂ j i)ᶜ
    else holeWeakeningAllowedHoles n r i₁ i₂ j i

/-- The flipped weakening polynomial `W_S^{flip}` (Definition 20). -/
@[expose] noncomputable def flipWeakening (n : ℕ) (r : BoolMonomial (PHPVar n))
    (i₁ i₂ : Fin (n + 1)) (j : Fin n) (S : Finset (Fin (n + 1))) :
    MvPolynomial (Literal (PHPVar n)) ℝ :=
  (flipMultiplier n r i₁ i₂ j S).toPoly ℝ * phpHoleAxiom n i₁ i₂ j

/-- Allowed hole sets of `flipWeakening` match Definition 20 identically whenever
`i₁ ∉ S` and `i₂ ∉ S`. -/
theorem holeWeakeningAllowedHoles_flipWeakening {n : ℕ} (r : BoolMonomial (PHPVar n))
    {i₁ i₂ : Fin (n + 1)} (j : Fin n) {S : Finset (Fin (n + 1))}
    (h1 : i₁ ∉ S) (h2 : i₂ ∉ S) (i : Fin (n + 1)) :
    holeWeakeningAllowedHoles n (flipMultiplier n r i₁ i₂ j S) i₁ i₂ j i =
      if i ∈ S then (holeWeakeningAllowedHoles n r i₁ i₂ j i)ᶜ
      else holeWeakeningAllowedHoles n r i₁ i₂ j i := by
  rw [holeWeakeningAllowedHoles, flipMultiplier, monomialAllowedHoles_ofAllowedHoles]
  by_cases hmem : i ∈ S
  · have hnot : ¬ (i = i₁ ∨ i = i₂) := by
      rintro (rfl | rfl)
      · exact h1 hmem
      · exact h2 hmem
    simp [hmem, hnot]
  · simp only [hmem, ↓reduceIte]
    by_cases hor : i = i₁ ∨ i = i₂
    · simp only [hor, ↓reduceIte]
      refine Finset.inter_eq_left.2 ?_
      rw [holeWeakeningAllowedHoles]
      exact Finset.inter_subset_right.trans (by simp [hor])
    · simp [hor]

/-- **Corollary 21**: for any weakening `W` of `x_{i₁, j} x_{i₂, j}` (`i₁ ≠ i₂`) and any
`S ⊆ [n+1] \ {i₁, i₂}`, `𝔼(D W_S^{flip}) = (-1)^{|S|} · 𝔼(D W)`. -/
theorem corollary21_phpExpect_phpDual_mul_flipWeakening {n : ℕ} (hn : 1 ≤ n)
    (r : BoolMonomial (PHPVar n)) {i₁ i₂ : Fin (n + 1)} (h12 : i₁ ≠ i₂) (j : Fin n)
    {S : Finset (Fin (n + 1))} (h1 : i₁ ∉ S) (h2 : i₂ ∉ S) :
    phpExpect n (fun f ↦ phpDual n f *
        eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f))
          (flipWeakening n r i₁ i₂ j S)) =
      (-1 : ℝ) ^ S.card *
        phpExpect n (fun f ↦ phpDual n f *
          eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f))
            (r.toPoly ℝ * phpHoleAxiom n i₁ i₂ j)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero, one_mul]
    congr 1
    funext f
    congr 1
    rw [flipWeakening, eval_holeWeakening_pigeonIndicator, eval_holeWeakening_pigeonIndicator]
    simp [holeWeakeningAllowedHoles_flipWeakening r j h1 h2]
  | insert i₃ S hi₃ ih =>
    have hi₃1 : i₃ ≠ i₁ := fun h ↦ h1 (h ▸ Finset.mem_insert_self i₃ S)
    have hi₃2 : i₃ ≠ i₂ := fun h ↦ h2 (h ▸ Finset.mem_insert_self i₃ S)
    have h1' : i₁ ∉ S := fun h ↦ h1 (Finset.mem_insert_of_mem h)
    have h2' : i₂ ∉ S := fun h ↦ h2 (Finset.mem_insert_of_mem h)
    let r' : BoolMonomial (PHPVar n) :=
      monomialOfAllowedHoles n fun i ↦
        if i = i₃ then Finset.univ
        else if i ∈ S then (holeWeakeningAllowedHoles n r i₁ i₂ j i)ᶜ
        else holeWeakeningAllowedHoles n r i₁ i₂ j i
    have hH' (i : Fin (n + 1)) :
        holeWeakeningAllowedHoles n r' i₁ i₂ j i =
          if i = i₃ then Finset.univ
          else if i ∈ S then (holeWeakeningAllowedHoles n r i₁ i₂ j i)ᶜ
          else holeWeakeningAllowedHoles n r i₁ i₂ j i := by
      rw [holeWeakeningAllowedHoles, monomialAllowedHoles_ofAllowedHoles]
      by_cases heq : i = i₃
      · subst heq
        have hnot : ¬ (i = i₁ ∨ i = i₂) := by
          rintro (rfl | rfl)
          · exact hi₃1 rfl
          · exact hi₃2 rfl
        simp [hnot]
      · by_cases hmem : i ∈ S
        · have hnot : ¬ (i = i₁ ∨ i = i₂) := by
            rintro (rfl | rfl)
            · exact h1' hmem
            · exact h2' hmem
          simp [heq, hmem, hnot]
        · simp only [heq, hmem, ↓reduceIte]
          by_cases hor : i = i₁ ∨ i = i₂
          · simp only [hor, ↓reduceIte]
            refine Finset.inter_eq_left.2 ?_
            rw [holeWeakeningAllowedHoles]
            exact Finset.inter_subset_right.trans (by simp [hor])
          · simp [hor]
    have hsum_eval (f : FuncAssign n) :
        eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f))
            (flipWeakening n r i₁ i₂ j S) +
          eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f))
            (flipWeakening n r i₁ i₂ j (insert i₃ S)) =
        eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f))
            (r'.toPoly ℝ * phpHoleAxiom n i₁ i₂ j) := by
      rw [flipWeakening, flipWeakening, eval_holeWeakening_pigeonIndicator,
        eval_holeWeakening_pigeonIndicator, eval_holeWeakening_pigeonIndicator]
      simp_rw [holeWeakeningAllowedHoles_flipWeakening r j h1' h2',
        holeWeakeningAllowedHoles_flipWeakening r j h1 h2, hH']
      by_cases hother : ∀ i ≠ i₃,
          f i ∈ (if i ∈ S then (holeWeakeningAllowedHoles n r i₁ i₂ j i)ᶜ
            else holeWeakeningAllowedHoles n r i₁ i₂ j i)
      · have hrhs : ∀ i : Fin (n + 1),
            f i ∈ (if i = i₃ then Finset.univ
              else if i ∈ S then (holeWeakeningAllowedHoles n r i₁ i₂ j i)ᶜ
              else holeWeakeningAllowedHoles n r i₁ i₂ j i) := fun i ↦ by
          by_cases hi : i = i₃
          · simp [hi]
          · simpa [hi] using hother i hi
        by_cases hfi₃ : f i₃ ∈ holeWeakeningAllowedHoles n r i₁ i₂ j i₃
        · have hl1 : ∀ i : Fin (n + 1),
              f i ∈ (if i ∈ S then (holeWeakeningAllowedHoles n r i₁ i₂ j i)ᶜ
                else holeWeakeningAllowedHoles n r i₁ i₂ j i) := fun i ↦ by
            by_cases hi : i = i₃
            · subst hi; simp [hi₃, hfi₃]
            · exact hother i hi
          have hl2 : ¬ ∀ i : Fin (n + 1),
              f i ∈ (if i ∈ insert i₃ S then (holeWeakeningAllowedHoles n r i₁ i₂ j i)ᶜ
                else holeWeakeningAllowedHoles n r i₁ i₂ j i) := fun hall ↦ by
            have := hall i₃
            simp [hfi₃] at this
          simp only [hl1, hl2, hrhs, ↓reduceIte, add_zero]
        · have hl1 : ¬ ∀ i : Fin (n + 1),
              f i ∈ (if i ∈ S then (holeWeakeningAllowedHoles n r i₁ i₂ j i)ᶜ
                else holeWeakeningAllowedHoles n r i₁ i₂ j i) := fun hall ↦ by
            have := hall i₃
            simp [hi₃, hfi₃] at this
          have hl2 : ∀ i : Fin (n + 1),
              f i ∈ (if i ∈ insert i₃ S then (holeWeakeningAllowedHoles n r i₁ i₂ j i)ᶜ
                else holeWeakeningAllowedHoles n r i₁ i₂ j i) := fun i ↦ by
            by_cases hi : i = i₃
            · subst hi; simp [hfi₃]
            · simpa [Finset.mem_insert, hi] using hother i hi
          simp only [hl1, hl2, hrhs, ↓reduceIte, zero_add]
      · push Not at hother
        rcases hother with ⟨i₀, hi₀3, hnot⟩
        have hl1 : ¬ ∀ i : Fin (n + 1),
            f i ∈ (if i ∈ S then (holeWeakeningAllowedHoles n r i₁ i₂ j i)ᶜ
              else holeWeakeningAllowedHoles n r i₁ i₂ j i) :=
          fun hall ↦ hnot (hall i₀)
        have hl2 : ¬ ∀ i : Fin (n + 1),
            f i ∈ (if i ∈ insert i₃ S then (holeWeakeningAllowedHoles n r i₁ i₂ j i)ᶜ
              else holeWeakeningAllowedHoles n r i₁ i₂ j i) := fun hall ↦ by
          have := hall i₀
          simp only [Finset.mem_insert, hi₀3, false_or] at this
          exact hnot this
        have hrhs : ¬ ∀ i : Fin (n + 1),
            f i ∈ (if i = i₃ then Finset.univ
              else if i ∈ S then (holeWeakeningAllowedHoles n r i₁ i₂ j i)ᶜ
              else holeWeakeningAllowedHoles n r i₁ i₂ j i) := fun hall ↦ by
          have := hall i₀
          simp only [hi₀3, ↓reduceIte] at this
          exact hnot this
        simp only [hl1, hl2, hrhs, ↓reduceIte, add_zero]
    have hzero := lemma19_phpExpect_phpDual_mul_eq_zero hn r' h12 j hi₃1 hi₃2 (by simp [hH'])
    have hadd :
        phpExpect n (fun f ↦ phpDual n f *
            eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f))
              (flipWeakening n r i₁ i₂ j S)) +
          phpExpect n (fun f ↦ phpDual n f *
            eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f))
              (flipWeakening n r i₁ i₂ j (insert i₃ S))) = 0 := by
      rw [← phpExpect_add]
      convert hzero using 2
      funext f
      rw [← mul_add, hsum_eval f]
    rw [Finset.card_insert_of_notMem hi₃, pow_succ]
    have hih := ih h1' h2'
    linarith

/-- **Definition 23 (`W_{i₁, i₂}^{\{-1,0,1\}}`)**: signed function on functional assignments
associated to a weakening `W = r · x_{i₁, j} x_{i₂, j}`. -/
@[expose] def signedWeakening (n : ℕ) (r : BoolMonomial (PHPVar n))
    (i₁ i₂ : Fin (n + 1)) (j : Fin n) (f : FuncAssign n) : ℝ :=
  if f i₁ ∈ holeWeakeningAllowedHoles n r i₁ i₂ j i₁ ∧
      f i₂ ∈ holeWeakeningAllowedHoles n r i₁ i₂ j i₂ then
    (-1 : ℝ) ^ (((Finset.univ.erase i₁).erase i₂).filter
      (fun i₃ ↦ f i₃ ∉ holeWeakeningAllowedHoles n r i₁ i₂ j i₃)).card
  else 0

/-- **Lemma 24 (first identity)**:
`W_{i₁, i₂}^{\{-1,0,1\}} = ∑_{S ⊆ [n+1] \ {i₁, i₂}} (-1)^{|S|} W_S^{flip}`. -/
theorem lemma24_signedWeakening_eq_sum {n : ℕ} (r : BoolMonomial (PHPVar n))
    (i₁ i₂ : Fin (n + 1)) (j : Fin n) (f : FuncAssign n) :
    signedWeakening n r i₁ i₂ j f =
      ∑ S ∈ ((Finset.univ.erase i₁).erase i₂).powerset,
        (-1 : ℝ) ^ S.card *
          eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f))
            (flipWeakening n r i₁ i₂ j S) := by
  let rest : Finset (Fin (n + 1)) := (Finset.univ.erase i₁).erase i₂
  let V : Finset (Fin (n + 1)) :=
    rest.filter (fun i₃ ↦ f i₃ ∉ holeWeakeningAllowedHoles n r i₁ i₂ j i₃)
  have hS_not (S : Finset (Fin (n + 1))) (hS : S ∈ rest.powerset) : i₁ ∉ S ∧ i₂ ∉ S := by
    have hsub : S ⊆ rest := Finset.mem_powerset.1 hS
    exact ⟨fun h ↦ (Finset.notMem_erase i₁ Finset.univ)
        (Finset.mem_of_mem_erase (hsub h)),
      fun h ↦ (Finset.notMem_erase i₂ _) (hsub h)⟩
  rw [signedWeakening]
  split_ifs with h12
  · have hVmem : V ∈ rest.powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
    rw [Finset.sum_eq_single V]
    · have hVnot := hS_not V hVmem
      rw [flipWeakening, eval_holeWeakening_pigeonIndicator]
      have hall : ∀ i : Fin (n + 1),
          f i ∈ holeWeakeningAllowedHoles n (flipMultiplier n r i₁ i₂ j V) i₁ i₂ j i := by
        intro i
        rw [holeWeakeningAllowedHoles_flipWeakening r j hVnot.1 hVnot.2]
        by_cases hi : i ∈ V
        · simp only [hi, ↓reduceIte, Finset.mem_compl]
          exact (Finset.mem_filter.1 hi).2
        · simp only [hi, ↓reduceIte]
          by_cases hi1 : i = i₁
          · exact hi1 ▸ h12.1
          · by_cases hi2 : i = i₂
            · exact hi2 ▸ h12.2
            · have hirest : i ∈ rest :=
                Finset.mem_erase.2 ⟨hi2, Finset.mem_erase.2 ⟨hi1, Finset.mem_univ i⟩⟩
              by_contra hnot
              exact hi (Finset.mem_filter.2 ⟨hirest, hnot⟩)
      simp [hall, V, rest]
    · intro S hS hSV
      have hSnot := hS_not S hS
      rw [flipWeakening, eval_holeWeakening_pigeonIndicator]
      have hnotall : ¬ ∀ i : Fin (n + 1),
          f i ∈ holeWeakeningAllowedHoles n (flipMultiplier n r i₁ i₂ j S) i₁ i₂ j i := by
        intro hall
        apply hSV
        ext i
        constructor
        · intro hiS
          have hirest : i ∈ rest := Finset.mem_powerset.1 hS hiS
          have hfi := hall i
          rw [holeWeakeningAllowedHoles_flipWeakening r j hSnot.1 hSnot.2] at hfi
          simp only [hiS, ↓reduceIte, Finset.mem_compl] at hfi
          exact Finset.mem_filter.2 ⟨hirest, hfi⟩
        · intro hiV
          have hfi := hall i
          rw [holeWeakeningAllowedHoles_flipWeakening r j hSnot.1 hSnot.2] at hfi
          by_contra hiS
          simp only [hiS, ↓reduceIte] at hfi
          exact (Finset.mem_filter.1 hiV).2 hfi
      simp [hnotall]
    · intro hVnot
      exact (hVnot hVmem).elim
  · symm
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hSnot := hS_not S hS
    rw [flipWeakening, eval_holeWeakening_pigeonIndicator]
    have hnotall : ¬ ∀ i : Fin (n + 1),
        f i ∈ holeWeakeningAllowedHoles n (flipMultiplier n r i₁ i₂ j S) i₁ i₂ j i := by
      intro hall
      apply h12
      have hf1 := hall i₁
      have hf2 := hall i₂
      rw [holeWeakeningAllowedHoles_flipWeakening r j hSnot.1 hSnot.2] at hf1 hf2
      simp only [hSnot.1, hSnot.2, ↓reduceIte] at hf1 hf2
      exact ⟨hf1, hf2⟩
    simp [hnotall]

/-- **Lemma 24 (second identity)**: `𝔼(D · W_{i₁, i₂}^{\{-1,0,1\}}) = 2^{n-1} · 𝔼(D · W)`. -/
theorem lemma24_phpExpect_phpDual_mul_signedWeakening {n : ℕ} (hn : 1 ≤ n)
    (r : BoolMonomial (PHPVar n)) {i₁ i₂ : Fin (n + 1)} (h12 : i₁ ≠ i₂) (j : Fin n) :
    phpExpect n (fun f ↦ phpDual n f * signedWeakening n r i₁ i₂ j f) =
      (2 : ℝ) ^ (n - 1) *
        phpExpect n (fun f ↦ phpDual n f *
          eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f))
            (r.toPoly ℝ * phpHoleAxiom n i₁ i₂ j)) := by
  let rest : Finset (Fin (n + 1)) := (Finset.univ.erase i₁).erase i₂
  have hcard_rest : rest.card = n - 1 := by
    have hmem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.2 ⟨h12.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ i₁),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hfun : (fun f ↦ phpDual n f * signedWeakening n r i₁ i₂ j f) =
      fun f ↦ ∑ S ∈ rest.powerset,
        (-1 : ℝ) ^ S.card * (phpDual n f *
          eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f))
            (flipWeakening n r i₁ i₂ j S)) := by
    funext f
    rw [lemma24_signedWeakening_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ by ring
  rw [hfun, phpExpect_sum]
  have hterm : ∀ S ∈ rest.powerset,
      phpExpect n (fun f ↦ (-1 : ℝ) ^ S.card * (phpDual n f *
        eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f))
          (flipWeakening n r i₁ i₂ j S))) =
      phpExpect n (fun f ↦ phpDual n f *
        eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f))
          (r.toPoly ℝ * phpHoleAxiom n i₁ i₂ j)) := by
    intro S hS
    have hsub : S ⊆ rest := Finset.mem_powerset.1 hS
    have h1 : i₁ ∉ S := fun h ↦
      (Finset.notMem_erase i₁ Finset.univ) (Finset.mem_of_mem_erase (hsub h))
    have h2 : i₂ ∉ S := fun h ↦ (Finset.notMem_erase i₂ _) (hsub h)
    rw [phpExpect_mul_const_left, corollary21_phpExpect_phpDual_mul_flipWeakening hn r h12 j h1 h2,
      ← mul_assoc, ← mul_pow]
    simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powerset, hcard_rest,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- L² norm bound for `signedWeakening`: `‖W_{i₁, i₂}^{\{-1,0,1\}}‖ ≤ n⁻¹`. -/
theorem phpNorm_signedWeakening_le {n : ℕ} (hn : 1 ≤ n)
    (r : BoolMonomial (PHPVar n)) {i₁ i₂ : Fin (n + 1)} (h12 : i₁ ≠ i₂) (j : Fin n) :
    phpNorm n (signedWeakening n r i₁ i₂ j) ≤ (n : ℝ)⁻¹ := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hsq_le : phpExpect n (fun f ↦ signedWeakening n r i₁ i₂ j f ^ 2) ≤ ((n : ℝ)⁻¹) ^ 2 := by
    have hpt : ∀ f : FuncAssign n,
        signedWeakening n r i₁ i₂ j f ^ 2 ≤ if f i₁ = j ∧ f i₂ = j then 1 else 0 := by
      intro f
      rw [signedWeakening]
      split_ifs with h12_mem h12_eq
      · rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      · exfalso
        have hf1 : f i₁ = j := by
          have := h12_mem.1
          simp only [holeWeakeningAllowedHoles, Finset.mem_inter, true_or, ↓reduceIte,
            Finset.mem_singleton] at this
          exact this.2
        have hf2 : f i₂ = j := by
          have := h12_mem.2
          simp only [holeWeakeningAllowedHoles, Finset.mem_inter, or_true, ↓reduceIte,
            Finset.mem_singleton] at this
          exact this.2
        exact h12_eq ⟨hf1, hf2⟩
      · norm_num
      · norm_num
    have hsum_eq :
        ∑ f : FuncAssign n, (if f i₁ = j ∧ f i₂ = j then (1 : ℝ) else 0) =
          (n : ℝ) ^ (n - 1) := by
      let S : Finset (FuncAssign n) :=
        Finset.univ.filter (fun f : FuncAssign n ↦ f i₁ = j ∧ f i₂ = j)
      have hcard : S.card = n ^ (n - 1) := by
        let rest : Finset (Fin (n + 1)) := (Finset.univ.erase i₁).erase i₂
        have hcard_rest : rest.card = n - 1 := by
          have hmem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.2 ⟨h12.symm, Finset.mem_univ _⟩
          rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ i₁),
            Finset.card_univ, Fintype.card_fin]
          omega
        let e : ({k : Fin (n + 1) // k ∈ rest} → Fin n) ≃ S :=
          { toFun := fun g ↦
              ⟨fun k ↦ if hk : k ∈ rest then g ⟨k, hk⟩ else j,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, by
                  have h1 : i₁ ∉ rest := fun h ↦
                    (Finset.notMem_erase i₁ Finset.univ) (Finset.mem_of_mem_erase h)
                  have h2 : i₂ ∉ rest := Finset.notMem_erase i₂ _
                  simp [h1, h2]⟩⟩
            invFun := fun f k ↦ f.1 k.1
            left_inv := fun g ↦ by funext ⟨k, hk⟩; simp [hk]
            right_inv := fun ⟨f, hf⟩ ↦ by
              apply Subtype.ext
              funext k
              have h12f := (Finset.mem_filter.1 hf).2
              by_cases hk : k ∈ rest
              · simp [hk]
              · simp only [hk, ↓reduceDIte]
                have hor : k = i₁ ∨ k = i₂ := by
                  by_contra hnot
                  push Not at hnot
                  exact hk (Finset.mem_erase.2 ⟨hnot.2,
                    Finset.mem_erase.2 ⟨hnot.1, Finset.mem_univ k⟩⟩)
                rcases hor with rfl | rfl
                · exact h12f.1.symm
                · exact h12f.2.symm }
        rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
          Fintype.card_fin, hcard_rest]
      rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul, mul_one, Nat.cast_pow]
    calc
      phpExpect n (fun f ↦ signedWeakening n r i₁ i₂ j f ^ 2)
          ≤ phpExpect n (fun f ↦ if f i₁ = j ∧ f i₂ = j then 1 else 0) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ ↦ hpt f)
              (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg n) _))
      _ = ((n : ℝ) ^ (n + 1))⁻¹ * (n : ℝ) ^ (n - 1) := by
            rw [phpExpect_eq_inv_mul_sum, hsum_eq]
      _ = ((n : ℝ)⁻¹) ^ 2 := by
            have hexp : n + 1 = (n - 1) + 2 := by omega
            rw [hexp, pow_add]
            field_simp [hn0]
  have hnorm_sq : phpNorm n (signedWeakening n r i₁ i₂ j) ^ 2 ≤ ((n : ℝ)⁻¹) ^ 2 := by
    rwa [phpNorm_sq]
  have hnn1 : 0 ≤ phpNorm n (signedWeakening n r i₁ i₂ j) := Real.sqrt_nonneg _
  have hnn2 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  nlinarith

/-- **Lemma 25 (pointwise weakening bound)**: for EVERY weakening `W` of `FPHP_n` (and hence of
`PHP_n`), `|𝔼(D W)| ≤ n⁻¹ · 2^{-(n-1)} · ‖D‖`. -/
theorem lemma25_abs_phpExpect_phpDual_mul_weakening_le {n : ℕ} (hn : 1 ≤ n)
    {W : MvPolynomial (Literal (PHPVar n)) ℝ} (hW : IsWeakening (fphpAxioms n) W) :
    |phpExpect n (fun f ↦ phpDual n f *
        eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f)) W)| ≤
      (n : ℝ)⁻¹ * ((2 : ℝ) ^ (n - 1))⁻¹ * phpNorm n (phpDual n) := by
  rcases hW with ⟨k, r, rfl⟩
  have hmem : fphpAxioms n k ∈ fphpAxiomList n := fphpAxioms_mem_list n k
  have hnonneg : 0 ≤ (n : ℝ)⁻¹ * ((2 : ℝ) ^ (n - 1))⁻¹ * phpNorm n (phpDual n) :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  rcases mem_fphpAxiomList_iff.1 hmem with hphp | ⟨i, j₁, j₂, hlt, hax⟩
  · rcases mem_phpAxiomList_iff.1 hphp with ⟨i, hax⟩ | ⟨i₁, i₂, j, hlt, hax⟩
    · have hzero : ∀ f : FuncAssign n,
          eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f))
            (r.toPoly ℝ * fphpAxioms n k) = 0 := fun f ↦ by
        rw [hax, map_mul, eval_phpPigeonAxiom_pigeonIndicator, mul_zero]
      rw [phpExpect_eq_zero_of_forall_zero n (fun f ↦ by rw [hzero f, mul_zero]), abs_zero]
      exact hnonneg
    · rw [hax]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
      have h24 := lemma24_phpExpect_phpDual_mul_signedWeakening hn r hlt.ne j
      have heq : phpExpect n (fun f ↦ phpDual n f *
            eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f))
              (r.toPoly ℝ * phpHoleAxiom n i₁ i₂ j)) =
          ((2 : ℝ) ^ (n - 1))⁻¹ * phpInner n (phpDual n) (signedWeakening n r i₁ i₂ j) := by
        rw [phpInner_eq_expect, h24, inv_mul_cancel_left₀ h2pos.ne']
      rw [heq, abs_mul, abs_of_pos (inv_pos.2 h2pos)]
      calc
        ((2 : ℝ) ^ (n - 1))⁻¹ * |phpInner n (phpDual n) (signedWeakening n r i₁ i₂ j)|
            ≤ ((2 : ℝ) ^ (n - 1))⁻¹ *
                (phpNorm n (phpDual n) * phpNorm n (signedWeakening n r i₁ i₂ j)) :=
              mul_le_mul_of_nonneg_left (abs_phpInner_le_mul_phpNorm n _ _) (by positivity)
        _ ≤ ((2 : ℝ) ^ (n - 1))⁻¹ * (phpNorm n (phpDual n) * (n : ℝ)⁻¹) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left
                (phpNorm_signedWeakening_le hn r hlt.ne j) (Real.sqrt_nonneg _)
        _ = (n : ℝ)⁻¹ * ((2 : ℝ) ^ (n - 1))⁻¹ * phpNorm n (phpDual n) := by ring
  · have hzero : ∀ f : FuncAssign n,
        eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f))
          (r.toPoly ℝ * fphpAxioms n k) = 0 := fun f ↦ by
      rw [hax, map_mul, eval_phpFuncAxiom_pigeonIndicator f i hlt.ne, mul_zero]
    rw [phpExpect_eq_zero_of_forall_zero n (fun f ↦ by rw [hzero f, mul_zero]), abs_zero]
    exact hnonneg

/-- `‖D‖ > 0` for all `n ≥ 1` (follows from `𝔼(D) = n! / n^n > 0` and Cauchy–Schwarz). -/
theorem phpNorm_phpDual_pos {n : ℕ} (hn : 1 ≤ n) : 0 < phpNorm n (phpDual n) := by
  have h1 : phpExpect n (phpDual n) = phpInner n (phpDual n) (fun _ ↦ 1) := by
    simp [phpInner_eq_expect]
  have hcs := abs_phpInner_le_mul_phpNorm n (phpDual n) (fun _ ↦ 1)
  have hnorm1 : phpNorm n (fun _ ↦ (1 : ℝ)) = 1 := by
    rw [phpNorm_eq_sqrt, phpInner_eq_expect]
    simp [phpExpect_const hn]
  rw [hnorm1, mul_one, ← h1, corollary17_phpExpect_phpDual hn] at hcs
  have hpos : (0 : ℝ) < (n.factorial : ℝ) / (n : ℝ) ^ n := by positivity
  exact lt_of_lt_of_le hpos ((le_abs_self _).trans hcs)

/-- **Lemma 25 (dual value bound)**: for any `M > 0` upper-bounding `|𝔼(D W)|` over all weakenings
`W`, the dual value `𝔼(D) / M` is at least `(n! / n^n) · (n · 2^{n-1} / ‖D‖)`. -/
theorem lemma25_dual_value_ge {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hMpos : 0 < M)
    (hMle : M ≤ (n : ℝ)⁻¹ * ((2 : ℝ) ^ (n - 1))⁻¹ * phpNorm n (phpDual n)) :
    ((n.factorial : ℝ) / (n : ℝ) ^ n) *
        ((n : ℝ) * (2 : ℝ) ^ (n - 1) / phpNorm n (phpDual n)) ≤
      phpExpect n (phpDual n) / M := by
  rw [corollary17_phpExpect_phpDual hn]
  have hDpos : 0 < phpNorm n (phpDual n) := phpNorm_phpDual_pos hn
  have hn0 : (0 : ℝ) < n := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  have hfac : (0 : ℝ) < (n.factorial : ℝ) / (n : ℝ) ^ n := by positivity
  have hinv : ((n : ℝ)⁻¹ * ((2 : ℝ) ^ (n - 1))⁻¹ * phpNorm n (phpDual n))⁻¹ ≤ M⁻¹ :=
    inv_anti₀ hMpos hMle
  calc
    ((n.factorial : ℝ) / (n : ℝ) ^ n) *
        ((n : ℝ) * (2 : ℝ) ^ (n - 1) / phpNorm n (phpDual n))
        = ((n.factorial : ℝ) / (n : ℝ) ^ n) *
            ((n : ℝ)⁻¹ * ((2 : ℝ) ^ (n - 1))⁻¹ * phpNorm n (phpDual n))⁻¹ := by
          field_simp [hn0.ne', h2pos.ne', hDpos.ne']
    _ ≤ ((n.factorial : ℝ) / (n : ℝ) ^ n) * M⁻¹ :=
          mul_le_mul_of_nonneg_left hinv hfac.le
    _ = ((n.factorial : ℝ) / (n : ℝ) ^ n) / M := by ring

/-! ### Lemma 26 & Corollary 27: Computing and upper-bounding `‖D‖²` -/

private theorem neg_one_pow_eq_of_even_add {a b : ℕ} (h : Even (a + b)) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  have h1 : (-1 : ℝ) ^ a * (-1 : ℝ) ^ b = 1 := by
    rw [← pow_add]
    exact h.neg_one_pow
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · rw [ha.neg_one_pow, hb.neg_one_pow]
  · rw [ha.neg_one_pow, hb.neg_one_pow] at h1; norm_num at h1
  · rw [ha.neg_one_pow, hb.neg_one_pow] at h1; norm_num at h1
  · rw [ha.neg_one_pow, hb.neg_one_pow]

/-- **Lemma 26**: exact formula for the squared L² norm of `D`:
`‖D‖² = (n! / n^n) · (n + 1)! · ∑_{c=0}^n ((-1)^{n-c} / (n + 1 - c)) · (1 / (n^{n-c} c!))`. -/
theorem lemma26_phpNorm_sq_phpDual {n : ℕ} (hn : 1 ≤ n) :
    phpNorm n (phpDual n) ^ 2 =
      ((n.factorial : ℝ) / (n : ℝ) ^ n) * ((n + 1).factorial : ℝ) *
        ∑ c ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ (n - c) / ((n + 1 - c : ℕ) : ℝ)) *
            (1 / ((n : ℝ) ^ (n - c) * (c.factorial : ℝ))) := by
  classical
  let proper : Finset (Finset (Fin (n + 1))) :=
    Finset.univ.filter (fun S : Finset (Fin (n + 1)) ↦ S ≠ Finset.univ)
  have hcard_le (S : Finset (Fin (n + 1))) (hS : S ∈ proper) : S.card ≤ n := by
    have hne : S ≠ Finset.univ := (Finset.mem_filter.1 hS).2
    have hlt : S.card < (Finset.univ : Finset (Fin (n + 1))).card :=
      Finset.card_lt_card (ssubset_iff_subset_ne.2 ⟨Finset.subset_univ S, hne⟩)
    simp only [Finset.card_univ, Fintype.card_fin] at hlt
    omega
  rw [phpNorm_sq]
  have hexpand : phpExpect n (fun f ↦ phpDual n f ^ 2) =
      ∑ p ∈ proper ×ˢ proper,
        (dualCoeff n p.1 * dualCoeff n p.2) *
          phpExpect n (fun f ↦ injIndicator n p.1 f * injIndicator n p.2 f) := by
    have hfun : (fun f ↦ phpDual n f ^ 2) =
        fun f ↦ ∑ p ∈ proper ×ˢ proper,
          (dualCoeff n p.1 * dualCoeff n p.2) * (injIndicator n p.1 f * injIndicator n p.2 f) := by
      funext f
      rw [sq, phpDual_eq_sum, Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ by ring
    rw [hfun, phpExpect_sum]
    refine Finset.sum_congr rfl fun p _ ↦ phpExpect_mul_const_left n _ _
  rw [hexpand]
  have hterm : ∀ p ∈ proper ×ˢ proper,
      (dualCoeff n p.1 * dualCoeff n p.2) *
          phpExpect n (fun f ↦ injIndicator n p.1 f * injIndicator n p.2 f) =
        ((n.factorial : ℝ) / (n : ℝ) ^ n) *
          (((n - (p.1 ∩ p.2).card).factorial : ℝ) / (n : ℝ) ^ (n - (p.1 ∩ p.2).card)) *
          (-1 : ℝ) ^ (p.1.card + p.2.card) := by
    rintro ⟨S, T⟩ hp
    rcases Finset.mem_product.1 hp with ⟨hS, hT⟩
    have hSle : S.card ≤ n := hcard_le S hS
    have hTle : T.card ≤ n := hcard_le T hT
    have hSTle : (S ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
    have hsdiff : (T \ S).card = T.card - (S ∩ T).card := by
      have := Finset.card_sdiff_add_card_inter T S
      rw [Finset.inter_comm] at this
      omega
    rw [phpExpect_injIndicator_mul hn S T hSle hTle, dualCoeff_eq, dualCoeff_eq]
    have hsign : (-1 : ℝ) ^ (n - S.card) * (-1 : ℝ) ^ (n - T.card) =
        (-1 : ℝ) ^ (S.card + T.card) := by
      rw [← pow_add]
      refine neg_one_pow_eq_of_even_add ⟨n, ?_⟩
      omega
    have hexp1 : (n : ℝ) ^ (n - S.card) * (n : ℝ) ^ S.card = (n : ℝ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hSle]
    have hexp2 : (n : ℝ) ^ (n - T.card) * (n : ℝ) ^ (T \ S).card =
        (n : ℝ) ^ (n - (S ∩ T).card) := by
      rw [← pow_add, hsdiff]
      congr 1
      omega
    have hfacS : ((n - S.card).factorial : ℝ) ≠ 0 := by positivity
    have hfacT : ((n - T.card).factorial : ℝ) ≠ 0 := by positivity
    have hp1 : (n : ℝ) ^ (n - S.card) ≠ 0 := by positivity
    have hp2 : (n : ℝ) ^ S.card ≠ 0 := by positivity
    have hp3 : (n : ℝ) ^ (n - T.card) ≠ 0 := by positivity
    have hp4 : (n : ℝ) ^ (T \ S).card ≠ 0 := by positivity
    calc
      (((-1 : ℝ) ^ (n - S.card) * ((n - S.card).factorial : ℝ)) / (n : ℝ) ^ (n - S.card) *
          (((-1 : ℝ) ^ (n - T.card) * ((n - T.card).factorial : ℝ)) / (n : ℝ) ^ (n - T.card))) *
        ((n.factorial : ℝ) / (((n - S.card).factorial : ℝ) * (n : ℝ) ^ S.card) *
          (((n - (S ∩ T).card).factorial : ℝ) /
            (((n - T.card).factorial : ℝ) * (n : ℝ) ^ (T \ S).card)))
          = ((n.factorial : ℝ) / ((n : ℝ) ^ (n - S.card) * (n : ℝ) ^ S.card)) *
            (((n - (S ∩ T).card).factorial : ℝ) /
              ((n : ℝ) ^ (n - T.card) * (n : ℝ) ^ (T \ S).card)) *
            ((-1 : ℝ) ^ (n - S.card) * (-1 : ℝ) ^ (n - T.card)) := by
          field_simp [hfacS, hfacT, hp1, hp2, hp3, hp4]
      _ = ((n.factorial : ℝ) / (n : ℝ) ^ n) *
          (((n - (S ∩ T).card).factorial : ℝ) / (n : ℝ) ^ (n - (S ∩ T).card)) *
          (-1 : ℝ) ^ (S.card + T.card) := by
          rw [hexp1, hexp2, hsign]
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1))
      (g := fun p : Finset (Fin (n + 1)) × Finset (Fin (n + 1)) ↦ (p.1 ∩ p.2).card)
      (fun p hp ↦ Finset.mem_range.2 (Nat.lt_succ_of_le
        ((Finset.card_le_card Finset.inter_subset_left).trans
          (hcard_le p.1 (Finset.mem_product.1 hp).1))))]
  have hinner : ∀ c ∈ Finset.range (n + 1),
      ∑ p ∈ (proper ×ˢ proper).filter (fun p ↦ (p.1 ∩ p.2).card = c),
        ((n.factorial : ℝ) / (n : ℝ) ^ n) *
          (((n - (p.1 ∩ p.2).card).factorial : ℝ) / (n : ℝ) ^ (n - (p.1 ∩ p.2).card)) *
          (-1 : ℝ) ^ (p.1.card + p.2.card) =
      ((n.factorial : ℝ) / (n : ℝ) ^ n) * ((n + 1).factorial : ℝ) *
        (((-1 : ℝ) ^ (n - c) / ((n + 1 - c : ℕ) : ℝ)) *
          (1 / ((n : ℝ) ^ (n - c) * (c.factorial : ℝ)))) := by
    intro c hc
    have hcle : c ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)
    let Pc := (proper ×ˢ proper).filter
      (fun p : Finset (Fin (n + 1)) × Finset (Fin (n + 1)) ↦ (p.1 ∩ p.2).card = c)
    have hpull :
        ∑ p ∈ Pc,
          ((n.factorial : ℝ) / (n : ℝ) ^ n) *
            (((n - (p.1 ∩ p.2).card).factorial : ℝ) / (n : ℝ) ^ (n - (p.1 ∩ p.2).card)) *
            (-1 : ℝ) ^ (p.1.card + p.2.card) =
        ((n.factorial : ℝ) / (n : ℝ) ^ n) *
          (((n - c).factorial : ℝ) / (n : ℝ) ^ (n - c)) *
          ∑ p ∈ Pc, (-1 : ℝ) ^ (p.1.card + p.2.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.1 hp).2]
    rw [hpull]
    let mS : Finset (Fin (n + 1)) → Fin (n + 1) := fun S ↦
      if h : (Finset.univ \ S).Nonempty then (Finset.univ \ S).min' h else 0
    have hmS_notMem (S : Finset (Fin (n + 1))) (hS : S ∈ proper) : mS S ∉ S := by
      have hne : S ≠ Finset.univ := (Finset.mem_filter.1 hS).2
      have hnon : (Finset.univ \ S).Nonempty := Finset.sdiff_nonempty.2 (by
        intro hsub; exact hne (Finset.eq_univ_iff_forall.2 fun x ↦ hsub (Finset.mem_univ x)))
      have hmin : (Finset.univ \ S).min' hnon ∈ Finset.univ \ S := Finset.min'_mem _ hnon
      simpa [mS, hnon] using (Finset.mem_sdiff.1 hmin).2
    let unpaired := Pc.filter fun p ↦ p.2 = Finset.univ.erase (mS p.1)
    let paired := Pc.filter fun p ↦ p.2 ≠ Finset.univ.erase (mS p.1)
    have hsplit : ∑ p ∈ Pc, (-1 : ℝ) ^ (p.1.card + p.2.card) =
        (∑ p ∈ unpaired, (-1 : ℝ) ^ (p.1.card + p.2.card)) +
        (∑ p ∈ paired, (-1 : ℝ) ^ (p.1.card + p.2.card)) :=
      (Finset.sum_filter_add_sum_filter_not Pc _ _).symm
    have hpaired_zero : ∑ p ∈ paired, (-1 : ℝ) ^ (p.1.card + p.2.card) = 0 := by
      let swap : Finset (Fin (n + 1)) × Finset (Fin (n + 1)) →
          Finset (Fin (n + 1)) × Finset (Fin (n + 1)) := fun p ↦
        (p.1, if mS p.1 ∈ p.2 then p.2.erase (mS p.1) else insert (mS p.1) p.2)
      have hswap_mem : ∀ p ∈ paired, swap p ∈ paired := by
        rintro ⟨S, T⟩ hp
        rcases Finset.mem_filter.1 hp with ⟨hpPc, hTne⟩
        rcases Finset.mem_filter.1 hpPc with ⟨hpProd, hcard⟩
        rcases Finset.mem_product.1 hpProd with ⟨hS, hT⟩
        have hm : mS S ∉ S := hmS_notMem S hS
        have hinter : S ∩ (swap (S, T)).2 = S ∩ T := by
          ext x
          simp only [swap, Finset.mem_inter]
          by_cases hx : x = mS S
          · subst hx; simp [hm]
          · split_ifs <;> simp [hx]
        have hT'prop : (swap (S, T)).2 ∈ proper := by
          simp only [proper, Finset.mem_filter, Finset.mem_univ, true_and, swap]
          split_ifs with hmem
          · intro heq
            exact (Finset.notMem_erase (mS S) T) (by rw [heq]; exact Finset.mem_univ (mS S))
          · intro heq
            apply hTne
            ext x
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            constructor
            · intro hx hxm; subst hxm; exact hmem hx
            · intro hxm
              have hx : x ∈ insert (mS S) T := by rw [heq]; exact Finset.mem_univ x
              exact (Finset.mem_insert.1 hx).resolve_left hxm
        have hT'ne : (swap (S, T)).2 ≠ Finset.univ.erase (mS S) := by
          simp only [swap]
          split_ifs with hmem
          · intro heq
            have hTeq : T = Finset.univ := by
              rw [← Finset.insert_erase hmem, heq, Finset.insert_erase (Finset.mem_univ _)]
            exact (Finset.mem_filter.1 hT).2 hTeq
          · intro heq
            have : mS S ∈ Finset.univ.erase (mS S) := heq ▸ Finset.mem_insert_self (mS S) T
            exact (Finset.notMem_erase (mS S) Finset.univ) this
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hS, hT'prop⟩, by
          show ((swap (S, T)).1 ∩ (swap (S, T)).2).card = c
          change (S ∩ (swap (S, T)).2).card = c
          rw [hinter]
          exact hcard⟩, hT'ne⟩
      have hswap_inv : ∀ p ∈ paired, swap (swap p) = p := by
        rintro ⟨S, T⟩ _
        simp only [swap]
        by_cases hmem : mS S ∈ T
        · simp [hmem, Finset.insert_erase hmem]
        · simp [hmem, Finset.erase_insert hmem]
      have hswap_neg : ∀ p ∈ paired,
          (-1 : ℝ) ^ ((swap p).1.card + (swap p).2.card) =
            - ((-1 : ℝ) ^ (p.1.card + p.2.card)) := by
        rintro ⟨S, T⟩ _
        simp only [swap]
        by_cases hmem : mS S ∈ T
        · simp only [hmem, ↓reduceIte]
          have hcard : T.card = (T.erase (mS S)).card + 1 := (Finset.card_erase_add_one hmem).symm
          rw [hcard, ← add_assoc, pow_succ]
          ring
        · simp only [hmem, ↓reduceIte, Finset.card_insert_of_notMem hmem, ← add_assoc, pow_succ]
          ring
      have hsame : ∑ p ∈ paired, (-1 : ℝ) ^ (p.1.card + p.2.card) =
          ∑ p ∈ paired, (-1 : ℝ) ^ ((swap p).1.card + (swap p).2.card) := by
        refine (Finset.sum_bij (fun p _ ↦ swap p) hswap_mem
          (fun a ha b hb hab ↦ by rw [← hswap_inv a ha, ← hswap_inv b hb, hab])
          (fun b hb ↦ ⟨swap b, hswap_mem b hb, hswap_inv b hb⟩) (fun _ _ ↦ rfl)).symm
      have hneg : ∑ p ∈ paired, (-1 : ℝ) ^ ((swap p).1.card + (swap p).2.card) =
          - ∑ p ∈ paired, (-1 : ℝ) ^ (p.1.card + p.2.card) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl hswap_neg
      linarith
    have hunpaired_val : ∑ p ∈ unpaired, (-1 : ℝ) ^ (p.1.card + p.2.card) =
        (-1 : ℝ) ^ (n - c) * (((n + 1).choose c : ℕ) : ℝ) := by
      let Cset : Finset (Finset (Fin (n + 1))) := Finset.univ.powersetCard c
      have hbij : ∑ p ∈ unpaired, (-1 : ℝ) ^ (p.1.card + p.2.card) =
          ∑ S ∈ Cset, (-1 : ℝ) ^ (n - c) := by
        refine (Finset.sum_bij (fun S _ ↦ (S, Finset.univ.erase (mS S)))
          (fun S hS ↦ ?_) (fun a _ b _ hab ↦ (Prod.mk.inj hab).1)
          (fun p hp ↦ ?_) (fun S hS ↦ ?_)).symm
        · have hScard : S.card = c := (Finset.mem_powersetCard.1 hS).2
          have hSprop : S ∈ proper := by
            simp only [proper, Finset.mem_filter, Finset.mem_univ, true_and]
            intro heq
            rw [heq, Finset.card_univ, Fintype.card_fin] at hScard
            omega
          have hTprop : Finset.univ.erase (mS S) ∈ proper := by
            simp only [proper, Finset.mem_filter, Finset.mem_univ, true_and]
            intro heq
            have hmem : mS S ∈ Finset.univ.erase (mS S) := by rw [heq]; exact Finset.mem_univ _
            exact (Finset.notMem_erase (mS S) Finset.univ) hmem
          have hinter : S ∩ Finset.univ.erase (mS S) = S := by
            refine Finset.inter_eq_left.2 fun x hx ↦ Finset.mem_erase.2 ⟨?_, Finset.mem_univ x⟩
            intro hxm; subst hxm; exact hmS_notMem S hSprop hx
          exact Finset.mem_filter.2 ⟨Finset.mem_filter.2
            ⟨Finset.mem_product.2 ⟨hSprop, hTprop⟩, by rw [hinter, hScard]⟩, rfl⟩
        · rcases Finset.mem_filter.1 hp with ⟨hpPc, hTeq⟩
          rcases Finset.mem_filter.1 hpPc with ⟨hpProd, hcard⟩
          have hSprop : p.1 ∈ proper := (Finset.mem_product.1 hpProd).1
          have hinter : p.1 ∩ p.2 = p.1 := by
            rw [hTeq]
            refine Finset.inter_eq_left.2 fun x hx ↦ Finset.mem_erase.2 ⟨?_, Finset.mem_univ x⟩
            intro hxm; subst hxm; exact hmS_notMem p.1 hSprop hx
          refine ⟨p.1, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by rwa [← hinter]⟩,
            Prod.ext rfl hTeq.symm⟩
        · have hScard : S.card = c := (Finset.mem_powersetCard.1 hS).2
          have hTcard : (Finset.univ.erase (mS S)).card = n := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            omega
          rw [hScard, hTcard]
          exact neg_one_pow_eq_of_even_add ⟨n, by omega⟩
      rw [hbij, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_comm]
    rw [hsplit, hpaired_zero, add_zero, hunpaired_val]
    have hchoose : (((n + 1).choose c : ℕ) : ℝ) =
        ((n + 1).factorial : ℝ) / ((c.factorial : ℝ) * ((n + 1 - c).factorial : ℝ)) := by
      have hmul := Nat.choose_mul_factorial_mul_factorial (show c ≤ n + 1 by omega)
      have hcast : (((n + 1).choose c : ℕ) : ℝ) * (c.factorial : ℝ) *
          ((n + 1 - c).factorial : ℝ) = ((n + 1).factorial : ℝ) := by
        exact_mod_cast hmul
      have hfc : (c.factorial : ℝ) ≠ 0 := by positivity
      have hfnc : ((n + 1 - c).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hfc, hfnc]
      linarith
    have hfac_step := nat_factorial_cast_eq' (show n + 1 - c = (n - c) + 1 by omega)
    have hpos1 : ((n + 1 - c : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show n + 1 - c ≠ 0 by omega)
    have hpos2 : ((n - c).factorial : ℝ) ≠ 0 := by positivity
    have hpos3 : (c.factorial : ℝ) ≠ 0 := by positivity
    have hpow : (n : ℝ) ^ (n - c) ≠ 0 := by positivity
    rw [hchoose, hfac_step]
    field_simp [hpos1, hpos2, hpos3, hpow]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

private theorem alternating_sum_bounds (m : ℕ) (b : ℕ → ℝ)
    (hanti : ∀ k < m, b (k + 1) ≤ b k) (hnn : 0 ≤ b m) :
    0 ≤ ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * b k ∧
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * b k ≤ b 0 := by
  induction m generalizing b with
  | zero =>
    simp [hnn]
  | succ m ih =>
    have hstep := ih (fun k ↦ b (k + 1)) (fun k hk ↦ hanti (k + 1) (by omega)) hnn
    have hsplit : ∑ k ∈ Finset.range (m + 2), (-1 : ℝ) ^ k * b k =
        b 0 - ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * b (k + 1) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, pow_succ]
      have hneg : ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (-1 : ℝ) * b (k + 1) =
          - ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * b (k + 1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hneg]
      ring
    have hb1 : b 1 ≤ b 0 := hanti 0 (by omega)
    rw [hsplit]
    constructor <;> linarith [hstep.1, hstep.2]

/-- **Corollary 27**: `𝔼(D²) ≤ (n + 1)! / n^n`. -/
theorem corollary27_phpExpect_phpDual_sq_le {n : ℕ} (hn : 1 ≤ n) :
    phpExpect n (fun f ↦ phpDual n f ^ 2) ≤ ((n + 1).factorial : ℝ) / (n : ℝ) ^ n := by
  rw [← phpNorm_sq, lemma26_phpNorm_sq_phpDual hn]
  let b : ℕ → ℝ := fun k ↦
    1 / (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k * ((n - k).factorial : ℝ))
  have hrefl :
      ∑ c ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ (n - c) / ((n + 1 - c : ℕ) : ℝ)) *
            (1 / ((n : ℝ) ^ (n - c) * (c.factorial : ℝ))) =
        ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * b k := by
    rw [← Finset.sum_range_reflect (fun k ↦ (-1 : ℝ) ^ k * b k) (n + 1)]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hcle : c ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)
    have h1 : n + 1 - 1 - c = n - c := by omega
    have h2 : n - (n - c) = c := by omega
    have h3 : n - c + 1 = n + 1 - c := by omega
    simp only [b, h1, h2, h3]
    ring
  have hanti : ∀ k < n, b (k + 1) ≤ b k := by
    intro k hk
    simp only [b]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hfac := nat_factorial_cast_eq' (show n - k = (n - (k + 1)) + 1 by omega)
    rw [hfac, pow_succ]
    have hnk : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
    have hk12 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + 1 ≤ k + 1 + 1)
    have hfac_nn : (0 : ℝ) ≤ ((n - (k + 1)).factorial : ℝ) := by positivity
    have hpow_nn : (0 : ℝ) ≤ (n : ℝ) ^ k := by positivity
    calc
      ((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k * (((n - k : ℕ) : ℝ) * ((n - (k + 1)).factorial : ℝ))
          = ((k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) *
              ((n : ℝ) ^ k * ((n - (k + 1)).factorial : ℝ)) := by ring
      _ ≤ ((k + 1 + 1 : ℕ) : ℝ) * (n : ℝ) * ((n : ℝ) ^ k * ((n - (k + 1)).factorial : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hpow_nn hfac_nn)
            exact mul_le_mul hk12 hnk (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = ((k + 1 + 1 : ℕ) : ℝ) * ((n : ℝ) ^ k * (n : ℝ)) * ((n - (k + 1)).factorial : ℝ) := by
            ring
  have hnn : 0 ≤ b n := by simp only [b]; positivity
  have hsum_le : ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * b k ≤ 1 / (n.factorial : ℝ) := by
    have hb0 : b 0 = 1 / (n.factorial : ℝ) := by simp [b]
    exact (alternating_sum_bounds n b hanti hnn).2.trans_eq hb0
  rw [hrefl]
  have hpre_nn : 0 ≤ ((n.factorial : ℝ) / (n : ℝ) ^ n) * ((n + 1).factorial : ℝ) := by positivity
  calc
    ((n.factorial : ℝ) / (n : ℝ) ^ n) * ((n + 1).factorial : ℝ) *
        ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * b k
        ≤ ((n.factorial : ℝ) / (n : ℝ) ^ n) * ((n + 1).factorial : ℝ) *
            (1 / (n.factorial : ℝ)) := mul_le_mul_of_nonneg_left hsum_le hpre_nn
    _ = ((n + 1).factorial : ℝ) / (n : ℝ) ^ n := by
          have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
          field_simp [hfac]

/-! ### Theorem 1: Exponential lower bound for `FPHP_n` and `PHP_n` -/

/-- **Theorem 1 (exact finite-`n` bound for `FPHP_n`)**: for all `n ≥ 1`, every Nullstellensatz
proof of the functional pigeonhole principle `FPHP_n` has total coefficient size at least
`(n · 2^{n-1} / √(n + 1)) · √(n! / n^n)`. -/
theorem theorem1_fphp_lower_bound_exact {n : ℕ} (hn : 1 ≤ n)
    (P : NSProof (PHPVar n) (fphpAxioms n)) :
    ((n : ℝ) * (2 : ℝ) ^ (n - 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        Real.sqrt ((n.factorial : ℝ) / (n : ℝ) ^ n) ≤
      P.totalCoeffSize := by
  have hn0 : (0 : ℝ) < n := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  have hDpos : 0 < phpNorm n (phpDual n) := phpNorm_phpDual_pos hn
  let M : ℝ := (n : ℝ)⁻¹ * ((2 : ℝ) ^ (n - 1))⁻¹ * phpNorm n (phpDual n)
  have hMpos : 0 < M := by positivity
  let Dnorm : (PHPVar n → Bool) → ℝ := liftFuncDual n (fun f ↦ M⁻¹ * phpDual n f)
  have hDnorm_W : ∀ W, IsWeakening (fphpAxioms n) W → |dualEval Dnorm W| ≤ 1 := by
    intro W hW
    rw [dualEval_liftFuncDual]
    have hmul : phpExpect n (fun f ↦ M⁻¹ * phpDual n f *
          eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f)) W) =
        M⁻¹ * phpExpect n (fun f ↦ phpDual n f *
          eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f)) W) := by
      rw [← phpExpect_mul_const_left]
      congr 1; funext f; ring
    rw [hmul, abs_mul, abs_of_pos (inv_pos.2 hMpos)]
    calc
      M⁻¹ * |phpExpect n (fun f ↦ phpDual n f *
          eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f)) W)|
          ≤ M⁻¹ * M :=
            mul_le_mul_of_nonneg_left (lemma25_abs_phpExpect_phpDual_mul_weakening_le hn hW)
              (by positivity)
      _ = 1 := inv_mul_cancel₀ hMpos.ne'
  have hdual : dualEval Dnorm 1 ≤ P.totalCoeffSize :=
    proposition12_weak_duality Dnorm hDnorm_W P
  have hDnorm_1 : dualEval Dnorm 1 = phpExpect n (phpDual n) / M := by
    rw [dualEval_liftFuncDual]
    simp only [map_one, mul_one, phpExpect_mul_const_left, div_eq_inv_mul]
  rw [hDnorm_1] at hdual
  have hnorm_le : phpNorm n (phpDual n) ≤ Real.sqrt (((n + 1).factorial : ℝ) / (n : ℝ) ^ n) := by
    rw [phpNorm_eq_sqrt, phpInner_self_eq_expect_sq]
    exact Real.sqrt_le_sqrt (corollary27_phpExpect_phpDual_sq_le hn)
  have hinv_norm : (Real.sqrt (((n + 1).factorial : ℝ) / (n : ℝ) ^ n))⁻¹ ≤
      (phpNorm n (phpDual n))⁻¹ := inv_anti₀ hDpos hnorm_le
  have hstep1 : ((n.factorial : ℝ) / (n : ℝ) ^ n) *
      ((n : ℝ) * (2 : ℝ) ^ (n - 1) / Real.sqrt (((n + 1).factorial : ℝ) / (n : ℝ) ^ n)) ≤
      phpExpect n (phpDual n) / M := by
    refine le_trans ?_ (lemma25_dual_value_ge hn hMpos le_rfl)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_norm (by positivity)
  have halg :
      ((n.factorial : ℝ) / (n : ℝ) ^ n) *
        ((n : ℝ) * (2 : ℝ) ^ (n - 1) / Real.sqrt (((n + 1).factorial : ℝ) / (n : ℝ) ^ n)) =
      ((n : ℝ) * (2 : ℝ) ^ (n - 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        Real.sqrt ((n.factorial : ℝ) / (n : ℝ) ^ n) := by
    have hfac1 : ((n + 1).factorial : ℝ) / (n : ℝ) ^ n =
        ((n + 1 : ℕ) : ℝ) * ((n.factorial : ℝ) / (n : ℝ) ^ n) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac1, Real.sqrt_mul (Nat.cast_nonneg _)]
    have hs1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hs2 : Real.sqrt ((n.factorial : ℝ) / (n : ℝ) ^ n) ≠ 0 := by positivity
    have hnn_pow : (n : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hs1, hs2, hnn_pow]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hnn_pow]
  linarith [halg, hstep1, hdual]

/-- **Theorem 1 (exact finite-`n` bound for `PHP_n`)**: for all `n ≥ 1`, every Nullstellensatz
proof of the pigeonhole principle `PHP_n` has total coefficient size at least
`(n · 2^{n-1} / √(n + 1)) · √(n! / n^n)`. -/
theorem theorem1_php_lower_bound_exact {n : ℕ} (hn : 1 ≤ n)
    (P : NSProof (PHPVar n) (phpAxioms n)) :
    ((n : ℝ) * (2 : ℝ) ^ (n - 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        Real.sqrt ((n.factorial : ℝ) / (n : ℝ) ^ n) ≤
      P.totalCoeffSize := by
  obtain ⟨Q, hQ⟩ := exists_fphp_nsProof_of_php P
  rw [← hQ]
  exact theorem1_fphp_lower_bound_exact hn Q

private theorem sqrt_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih]

private theorem stirling_explicit_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    ((2 * Real.pi) ^ ((1 : ℝ) / 4) / (2 * Real.sqrt 2)) *
        (n : ℝ) ^ ((3 : ℝ) / 4) * (2 / Real.sqrt (Real.exp 1)) ^ n ≤
      ((n : ℝ) * (2 : ℝ) ^ (n - 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        Real.sqrt ((n.factorial : ℝ) / (n : ℝ) ^ n) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : Real.sqrt (n : ℝ) / Real.sqrt 2 ≤ (n : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (show n + 1 ≤ 2 * n by omega)
    have hsqrt_le : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt hn1_le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc
      Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)
          ≤ Real.sqrt (n : ℝ) * (Real.sqrt 2 * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
      _ = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt 2 := by ring
      _ = (n : ℝ) * Real.sqrt 2 := by rw [hsq]
  have hst := Stirling.le_factorial_stirling n
  have hdiv : Real.sqrt (2 * Real.pi * (n : ℝ)) / (Real.exp 1) ^ n ≤
      (n.factorial : ℝ) / (n : ℝ) ^ n := by
    rw [div_pow] at hst
    have hnp : (0 : ℝ) < (n : ℝ) ^ n := by positivity
    rw [div_le_div_iff₀ (by positivity) hnp]
    have hep : (0 : ℝ) < (Real.exp 1) ^ n := by positivity
    calc
      Real.sqrt (2 * Real.pi * (n : ℝ)) * (n : ℝ) ^ n
          = Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) ^ n / (Real.exp 1) ^ n) *
              (Real.exp 1) ^ n := by field_simp [hep.ne']
      _ ≤ (n.factorial : ℝ) * (Real.exp 1) ^ n := mul_le_mul_of_nonneg_right hst hep.le
  have h2 : (2 * Real.pi) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) /
        (Real.sqrt (Real.exp 1)) ^ n ≤
      Real.sqrt ((n.factorial : ℝ) / (n : ℝ) ^ n) := by
    have hsqrt_div := Real.sqrt_le_sqrt hdiv
    rw [Real.sqrt_div (by positivity), sqrt_pow_nonneg he_pos.le] at hsqrt_div
    have hquart :
        Real.sqrt (Real.sqrt (2 * Real.pi * (n : ℝ))) =
          (2 * Real.pi) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        Real.mul_rpow hpi_pos.le hn_pos.le]
      norm_num
    rwa [hquart] at hsqrt_div
  have hpow2 : (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n / 2 := by
    have hsub : n = (n - 1) + 1 := by omega
    conv_rhs => rw [hsub, pow_succ]
    ring
  have hrpow : Real.sqrt (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]
    norm_num
  have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
  have hprod2 := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n - 1))
  calc
    ((2 * Real.pi) ^ ((1 : ℝ) / 4) / (2 * Real.sqrt 2)) *
        (n : ℝ) ^ ((3 : ℝ) / 4) * (2 / Real.sqrt (Real.exp 1)) ^ n
        = (2 : ℝ) ^ (n - 1) * ((Real.sqrt (n : ℝ) / Real.sqrt 2) *
            ((2 * Real.pi) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) /
              (Real.sqrt (Real.exp 1)) ^ n)) := by
          rw [hpow2, div_pow, ← hrpow]
          ring
    _ ≤ (2 : ℝ) ^ (n - 1) * (((n : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
          Real.sqrt ((n.factorial : ℝ) / (n : ℝ) ^ n)) := hprod2
    _ = ((n : ℝ) * (2 : ℝ) ^ (n - 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)) *
          Real.sqrt ((n.factorial : ℝ) / (n : ℝ) ^ n) := by ring

/-- **Theorem 1 (for functional PHP)**: there is an explicit universal constant `C > 0` such that
for all `n ≥ 1`, every Nullstellensatz proof of `FPHP_n` has total coefficient size at least
`C · n^{3/4} · (2 / √e)^n`. -/
theorem theorem1_fphp_lower_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ P : NSProof (PHPVar n) (fphpAxioms n),
      C * (n : ℝ) ^ ((3 : ℝ) / 4) * (2 / Real.sqrt (Real.exp 1)) ^ n ≤ P.totalCoeffSize := by
  refine ⟨(2 * Real.pi) ^ ((1 : ℝ) / 4) / (2 * Real.sqrt 2), by positivity, fun n hn P ↦ ?_⟩
  exact (stirling_explicit_lower_bound hn).trans (theorem1_fphp_lower_bound_exact hn P)

/-- **Theorem 1 (for PHP)**: there is an explicit universal constant `C > 0` such that for all
`n ≥ 1`, every Nullstellensatz proof of `PHP_n` has total coefficient size at least
`C · n^{3/4} · (2 / √e)^n`. -/
theorem theorem1_php_lower_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ P : NSProof (PHPVar n) (phpAxioms n),
      C * (n : ℝ) ^ ((3 : ℝ) / 4) * (2 / Real.sqrt (Real.exp 1)) ^ n ≤ P.totalCoeffSize := by
  refine ⟨(2 * Real.pi) ^ ((1 : ℝ) / 4) / (2 * Real.sqrt 2), by positivity, fun n hn P ↦ ?_⟩
  exact (stirling_explicit_lower_bound hn).trans (theorem1_php_lower_bound_exact hn P)

end Papers.lipics_icalp_2024_117
