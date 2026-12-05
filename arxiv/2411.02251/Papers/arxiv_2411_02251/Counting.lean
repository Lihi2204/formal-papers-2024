module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Minevich, Gabe Cunningham, Aditya
   Karan, Joshua V. Gyllinsky, "Parks: A Doubly Infinite Family of NP-Complete Puzzles and
   Generalizations of A002464", arXiv:2411.02251, https://arxiv.org/abs/2411.02251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2411_02251.Shuriken

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counting Tree Configurations, Stirling Numbers, and OEIS A002464

Formalizes Section 8 of `arXiv:2411.02251`:
- the generalized tree-configuration counting sequence `configCount c r m n` ($c_{(c, r)}(m, n)$),
- boundary values (`configCount c r 0 0 = 1`, `configCount c r (4 * c) (4 * r) = 2`),
- the Section 8 (line 1098) reduced-step range equivalence
  `0 < c' * i < 4 * c ↔ 0 < i < 4 * gcd(c, r)`,
  compiling counterexamples to the literal `0 < i < gcd(c, r)` parenthetical and the
  `c = r = 1, i = 1`
  vanishing exception, and the sharp repaired vanishing theorem,
- exact combinatorial counts of non-contiguous $4 \times 4$ $1$-tree Parks puzzles up to color
  permutation ($4^{12}$, $4! \cdot 4^8$, $15{,}204{,}352$, $31{,}981{,}568$, $30{,}408{,}704$),
- the Stirling number of the second kind count ${mn \brace m}$ of all unlabeled $m \times n$
  non-contiguous Parks puzzles,
- the bijection between $c_{(1,1)}(n, n)$ and non-attacking king permutations (Hertzsprung's
  problem / OEIS A002464),
- the Abramson–Moser explicit formula proved via inclusion-exclusion,
- the Riordan recurrence proved via an exact telescoping certificate, and
- Table 1 values for $4 \le n \le 13$.

## Main definitions

- `Papers.arxiv_2411_02251.configCount`: number $c_{(c, r)}(m, n)$ of valid `(c, r)`-tree
  configurations on an `m × n` grid.
- `Papers.arxiv_2411_02251.UnlabeledPuzzle`: $m \times n$ non-contiguous Parks puzzles with
  $m$ nonempty parks modulo permutations of the $m$ park colors.
- `Papers.arxiv_2411_02251.IsKingPerm`: Hertzsprung non-attacking king permutations.
- `Papers.arxiv_2411_02251.abramsonMoserSum`: the Abramson–Moser explicit formula RHS.

## Main results

- `Papers.arxiv_2411_02251.configCount_4c_4r`,
  `Papers.arxiv_2411_02251.configCount_reduced_eq_zero`,
  `Papers.arxiv_2411_02251.section8_gcd_bound_counterexample`,
  `Papers.arxiv_2411_02251.section8_vanishing_c1r1_counterexample`.
- `Papers.arxiv_2411_02251.card_unlabeledPuzzles_eq_stirlingSecond`.
- `Papers.arxiv_2411_02251.card_4x4_left_norm`,
  `Papers.arxiv_2411_02251.card_4x4_both_shurikens`,
  `Papers.arxiv_2411_02251.card_4x4_exact_counts`.
- `Papers.arxiv_2411_02251.configCount_1_1_eq_card_kingPerm`,
  `Papers.arxiv_2411_02251.abramson_moser_explicit`,
  `Papers.arxiv_2411_02251.riordan_recurrence`,
  `Papers.arxiv_2411_02251.table1_values`.
-/

public section

namespace Papers.arxiv_2411_02251

/-! ### Configuration Counts $c_{(c, r)}(m, n)$ and Section 8 Range Analysis -/

/-- The number $c_{(c, r)}(m, n)$ of valid `(c, r)`-tree configurations on an `m × n` grid. -/
def configCount (c r m n : ℕ) : ℕ :=
  (Finset.univ.filter fun T : Finset (Square m n) ↦ IsValidTreeConfig c r m n T).card

lemma configCount_eq (c r m n : ℕ) :
    configCount c r m n =
      (Finset.univ.filter fun T : Finset (Square m n) ↦ IsValidTreeConfig c r m n T).card := by
  unfold configCount; rfl

/-- Boundary value $c_{(c, r)}(0, 0) = 1$ (Section 8, line 1098). -/
theorem configCount_zero_zero (c r : ℕ) : configCount c r 0 0 = 1 := by
  have heq : (Finset.univ.filter fun T : Finset (Square 0 0) ↦ IsValidTreeConfig c r 0 0 T) =
      {∅} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; ext p; exact Fin.elim0 p.1
    · rintro rfl; exact isValidTreeConfig_iff.mpr ⟨fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i,
      fun p hp ↦ (Finset.notMem_empty p hp).elim⟩
  rw [configCount, heq, Finset.card_singleton]

/-- Trivial $1 \times 1$ value $c_{(1, 1)}(1, 1) = 1$. -/
theorem configCount_1_1_1_1 : configCount 1 1 1 1 = 1 := by
  have heq : (Finset.univ.filter fun T : Finset (Square 1 1) ↦ IsValidTreeConfig 1 1 1 1 T) =
      {{(0, 0)}} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hT
      have hcard := hT.card_eq_mul_cols
      have hsub : T ⊆ {(0, 0)} := by
        intro ⟨i, j⟩ _; fin_cases i; fin_cases j; exact Finset.mem_singleton_self _
      exact Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
    · rintro rfl; exact trivial_1x1_isValidTreeConfig
  rw [configCount, heq, Finset.card_singleton]

/-- Minimal nontrivial value $c_{(c, r)}(4c, 4r) = 2$ for positive `c, r`
(Theorem `\label{thm:smallest_size}` and Section 8, line 1098). -/
theorem configCount_4c_4r {c r : ℕ} (hc : 0 < c) (hr : 0 < r) :
    configCount c r (4 * c) (4 * r) = 2 := by
  have heq : (Finset.univ.filter fun T : Finset (Square (4 * c) (4 * r)) ↦
      IsValidTreeConfig c r (4 * c) (4 * r) T) = {shuriken1 c r, shuriken2 c r} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, isValidTreeConfig_4c_4r_iff hc hr]
  rw [configCount, heq, Finset.card_pair (shuriken1_ne_shuriken2 hc hr)]

/-- Exact reduced-step range equivalence for `c' = c / Nat.gcd c r`:
`0 < c' * i ∧ c' * i < 4 * c ↔ 0 < i ∧ i < 4 * Nat.gcd c r`. -/
theorem section8_reduced_range_iff {c r i : ℕ} (hc : 0 < c) (hr : 0 < r) :
    (0 < (c / Nat.gcd c r) * i ∧ (c / Nat.gcd c r) * i < 4 * c) ↔
      (0 < i ∧ i < 4 * Nat.gcd c r) := by
  set g := Nat.gcd c r
  have hg : 0 < g := Nat.gcd_pos_of_pos_right c hr
  have hcg : g ∣ c := Nat.gcd_dvd_left c r
  set c' := c / g
  have hc_eq : c = c' * g := by rw [Nat.mul_comm, Nat.mul_div_cancel' hcg]
  have hc'_pos : 0 < c' := Nat.div_pos (Nat.le_of_dvd hc hcg) hg
  rw [hc_eq]
  constructor
  · rintro ⟨hpos, hlt⟩
    refine ⟨?_, ?_⟩
    · by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hpos
    · have : c' * i < c' * (4 * g) := by calc c' * i < 4 * (c' * g) := hlt
        _ = c' * (4 * g) := by ring
      exact Nat.lt_of_mul_lt_mul_left this
  · rintro ⟨hi0, hilt⟩
    refine ⟨Nat.mul_pos hc'_pos hi0, ?_⟩
    calc c' * i < c' * (4 * g) := Nat.mul_lt_mul_of_pos_left hilt hc'_pos
      _ = 4 * (c' * g) := by ring

/-- Compiling counterexample to the literal parenthetical `0 < c' * i < 4 * c` i.e.
`0 < i < gcd(c, r)` in Section 8 (`main_ieee.tex:1098`): at `c = 2, r = 2, i = 2`, we have
`c' = 1`, `0 < c' * i = 2 < 8 = 4 * c`, yet `¬ (i < gcd(2, 2))`. -/
theorem section8_gcd_bound_counterexample :
    let c := 2; let r := 2; let i := 2; let c' := c / Nat.gcd c r
    (0 < c' * i ∧ c' * i < 4 * c) ∧ ¬ (0 < i ∧ i < Nat.gcd c r) := by
  decide

/-- Compiling counterexample to the `c = r = 1, i = 1` boundary of the Section 8
(`main_ieee.tex:1098`) vanishing statement: `0 < c' * i < 4 * c` holds for `c = 1, r = 1, i = 1`,
yet `configCount 1 1 1 1 = 1 ≠ 0`. -/
theorem section8_vanishing_c1r1_counterexample :
    let c := 1; let r := 1; let i := 1
    let c' := c / Nat.gcd c r; let r' := r / Nat.gcd c r
    0 < c' * i ∧ c' * i < 4 * c ∧ configCount c r (c' * i) (r' * i) ≠ 0 := by
  refine ⟨by decide, by decide, ?_⟩
  change configCount 1 1 1 1 ≠ 0
  rw [configCount_1_1_1_1]
  omega

/-- Sharp repaired vanishing theorem (Section 8, line 1098): for positive `c, r` and
`0 < i < 4 * Nat.gcd c r` with `(c, r, i) ≠ (1, 1, 1)`, `configCount c r (c' * i) (r' * i) = 0`. -/
theorem configCount_reduced_eq_zero {c r i : ℕ} (hc : 0 < c) (hr : 0 < r)
    (hi0 : 0 < i) (hi : i < 4 * Nat.gcd c r) (hne : ¬(c = 1 ∧ r = 1 ∧ i = 1)) :
    configCount c r ((c / Nat.gcd c r) * i) ((r / Nat.gcd c r) * i) = 0 := by
  rw [configCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro T _ hT
  have hg : 0 < Nat.gcd c r := Nat.gcd_pos_of_pos_right c hr
  have hc'_pos : 0 < c / Nat.gcd c r := Nat.div_pos (Nat.le_of_dvd hc (Nat.gcd_dvd_left c r)) hg
  have hr'_pos : 0 < r / Nat.gcd c r := Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_right c r)) hg
  have hm_pos : 0 < (c / Nat.gcd c r) * i := Nat.mul_pos hc'_pos hi0
  have hn_pos : 0 < (r / Nat.gcd c r) * i := Nat.mul_pos hr'_pos hi0
  have hm_lt : (c / Nat.gcd c r) * i < 4 * c :=
    ((section8_reduced_range_iff hc hr).mpr ⟨hi0, hi⟩).2
  rcases hT.min_size hc hr hm_pos hn_pos with ⟨rfl, rfl, hm1, _⟩ | ⟨hge, _⟩
  · simp only [Nat.gcd_self, Nat.div_self Nat.one_pos, one_mul] at hm1
    exact hne ⟨rfl, rfl, hm1⟩
  · omega

/-! ### Stirling Numbers of the Second Kind and Unlabeled Non-Contiguous Puzzles -/

/-- Equivalence relation identifying two park colorings of `α` into `Fin k` up to a permutation
of the `k` color labels. -/
def colorPermSetoid (α : Type*) (k : ℕ) : Setoid {f : α → Fin k // Function.Surjective f} where
  r f g := ∃ σ : Equiv.Perm (Fin k), g.1 = σ ∘ f.1
  iseqv := ⟨fun _ ↦ ⟨1, rfl⟩,
    fun ⟨σ, h⟩ ↦ ⟨σ⁻¹, by ext x; simp [h]⟩,
    fun ⟨σ, h1⟩ ⟨τ, h2⟩ ↦ ⟨τ * σ, by ext x; simp [h1, h2]⟩⟩

/-- Decidability of `colorPermSetoid` for finite types. -/
instance instDecidableRelColorPerm (α : Type*) [Fintype α] (k : ℕ) :
    DecidableRel (colorPermSetoid α k).r :=
  fun f g ↦ inferInstanceAs (Decidable (∃ σ : Equiv.Perm (Fin k), g.1 = σ ∘ f.1))

/-- An unlabeled non-contiguous `m × n` Parks puzzle: a partition of `Square m n` into `m`
nonempty parks, up to permutation of the `m` park colors. -/
@[expose] def UnlabeledPuzzle (m n : ℕ) : Type := Quotient (colorPermSetoid (Square m n) m)

/-- Computable `DecidableEq` on `UnlabeledPuzzle m n`. -/
instance instDecidableEqUnlabeledPuzzle (m n : ℕ) : DecidableEq (UnlabeledPuzzle m n) :=
  inferInstanceAs (DecidableEq (Quotient (colorPermSetoid (Square m n) m)))

/-- Computable `Fintype` on `UnlabeledPuzzle m n`. -/
instance instFintypeUnlabeledPuzzle (m n : ℕ) : Fintype (UnlabeledPuzzle m n) :=
  Quotient.fintype (colorPermSetoid (Square m n) m)

/-- The number of surjective maps `α → Fin k` equals `k! * stirlingSecond (card α) k`. -/
theorem card_surjections_eq_factorial_mul_stirlingSecond.{u} (α : Type u) [Fintype α]
    [DecidableEq α] (k : ℕ) :
    Fintype.card {f : α → Fin k // Function.Surjective f} =
      k.factorial * Nat.stirlingSecond (Fintype.card α) k := by
  classical
  -- Prove by induction on `n = Fintype.card α` for all `α` and `k`.
  suffices h : ∀ (n : ℕ) (β : Type u) [Fintype β] [DecidableEq β] (k : ℕ),
      Fintype.card β = n →
      Fintype.card {f : β → Fin k // Function.Surjective f} =
        k.factorial * Nat.stirlingSecond n k by
    exact h (Fintype.card α) α k rfl
  intro n
  induction n with
  | zero =>
    intro β _ _ k hcard
    have : IsEmpty β := Fintype.card_eq_zero_iff.mp hcard
    cases k with
    | zero =>
      simp only [Nat.factorial_zero, Nat.stirlingSecond_zero, mul_one]
      have : Unique {f : β → Fin 0 // Function.Surjective f} :=
        ⟨⟨⟨isEmptyElim, fun y ↦ Fin.elim0 y⟩⟩, fun ⟨f, _⟩ ↦ Subtype.ext (funext isEmptyElim)⟩
      exact Fintype.card_unique
    | succ k =>
      simp only [Nat.stirlingSecond_zero_succ, mul_zero]
      have : IsEmpty {f : β → Fin (k + 1) // Function.Surjective f} :=
        ⟨fun ⟨_, hsurj⟩ ↦ by obtain ⟨x, _⟩ := hsurj 0; exact isEmptyElim x⟩
      exact Fintype.card_eq_zero
  | succ n ih =>
    intro β _ _ k hcard
    -- Split off one element `x0 : β`, leaving `β' = {x : β // x ≠ x0}` of card `n`.
    obtain ⟨x0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card β)
    let β' := {x : β // x ≠ x0}
    have hcard' : Fintype.card β' = n := by
      simp [β', Fintype.card_subtype_compl, hcard]
    cases k with
    | zero =>
      simp only [Nat.stirlingSecond_succ_zero, mul_zero]
      have : IsEmpty {f : β → Fin 0 // Function.Surjective f} :=
        ⟨fun ⟨f, _⟩ ↦ Fin.elim0 (f x0)⟩
      exact Fintype.card_eq_zero
    | succ k =>
      -- Partition surjections `f : β → Fin (k + 1)` into two cases:
      -- (1) `f` restricted to `β'` is ALREADY surjective (then `f x0` can be any of `k + 1`
      -- colors),
      -- (2) `f` restricted to `β'` misses ONLY `f x0` (then `f x0` is one of `k + 1` colors and
      --     `f|_{β'}` surjects onto `Fin (k + 1) \ {f x0} ≃ Fin k`).
      let S1 := {f : β → Fin (k + 1) // Function.Surjective f ∧
        Function.Surjective (fun x : β' ↦ f x.1)}
      let S2 := {f : β → Fin (k + 1) // Function.Surjective f ∧
        ¬ Function.Surjective (fun x : β' ↦ f x.1)}
      have hsplit : Fintype.card {f : β → Fin (k + 1) // Function.Surjective f} =
          Fintype.card S1 + Fintype.card S2 := by
        rw [← Fintype.card_sum]
        refine Fintype.card_congr
          { toFun := fun f ↦
              if h : Function.Surjective (fun x : β' ↦ f.1 x.1) then
                Sum.inl ⟨f.1, f.2, h⟩
              else Sum.inr ⟨f.1, f.2, h⟩
            invFun := fun s ↦ s.elim (fun f ↦ ⟨f.1, f.2.1⟩) (fun f ↦ ⟨f.1, f.2.1⟩)
            left_inv := fun f ↦ by
              by_cases h : Function.Surjective (fun x : β' ↦ f.1 x.1) <;> simp [h]
            right_inv := fun s ↦ by rcases s with ⟨f, hf, h⟩ | ⟨f, hf, h⟩ <;> simp [h] }
      have hS1 : Fintype.card S1 = (k + 1) * Fintype.card {g : β' →
        Fin (k + 1) // Function.Surjective g} := by
        calc Fintype.card S1
            = Fintype.card (Fin (k + 1) × {g : β' → Fin (k + 1) // Function.Surjective g}) :=
              Fintype.card_congr
                { toFun := fun f ↦ (f.1 x0, ⟨fun x ↦ f.1 x.1, f.2.2⟩)
                  invFun := fun p ↦ ⟨fun x ↦ if hx : x = x0 then p.1 else p.2.1 ⟨x, hx⟩,
                    fun y ↦ by obtain ⟨x, hx⟩ := p.2.2 y; exact ⟨x.1, by simp [x.2, hx]⟩,
                    fun y ↦ by obtain ⟨x, hx⟩ := p.2.2 y; exact ⟨x, by simp [x.2, hx]⟩⟩
                  left_inv := fun f ↦ by
                    apply Subtype.ext; funext x; by_cases hx : x = x0 <;> simp [hx]
                  right_inv := fun p ↦ by
                    apply Prod.ext
                    · simp
                    · apply Subtype.ext; funext x; simp [x.2] }
          _ = (k + 1) * Fintype.card {g : β' → Fin (k + 1) // Function.Surjective g} := by
              rw [Fintype.card_prod, Fintype.card_fin]
      have hS2 : Fintype.card S2 = (k + 1) * Fintype.card {g : β' →
        Fin k // Function.Surjective g} := by
        have hfne : ∀ (f : S2) (x : β'), f.1 x.1 ≠ f.1 x0 := by
          intro f x heq
          apply f.2.2
          intro y
          obtain ⟨z, hz⟩ := f.2.1 y
          by_cases hzx : z = x0
          · exact ⟨x, by dsimp; rw [heq]; subst hzx; exact hz⟩
          · exact ⟨⟨z, hzx⟩, hz⟩
        let inv2 : Fin (k + 1) × {g : β' → Fin k // Function.Surjective g} → S2 := fun p ↦
          ⟨fun x ↦ if hx : x = x0 then p.1 else Fin.succAbove p.1 (p.2.1 ⟨x, hx⟩),
            fun y ↦ by
              by_cases hy : y = p.1
              · exact ⟨x0, by simp [hy]⟩
              · obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hy
                obtain ⟨x, hx⟩ := p.2.2 z
                exact ⟨x.1, by simp [x.2, hx, hz]⟩,
            fun hsurj ↦ by
              obtain ⟨x, hx⟩ := hsurj p.1
              simp only [x.2, ↓reduceDIte] at hx
              exact Fin.succAbove_ne p.1 _ hx⟩
        calc Fintype.card S2
            = Fintype.card (Fin (k + 1) × {g : β' → Fin k // Function.Surjective g}) :=
              Fintype.card_congr
                { toFun := fun f ↦
                    (f.1 x0, ⟨fun x ↦ (Fin.exists_succAbove_eq (hfne f x)).choose,
                      by
                        intro y
                        have hne : (f.1 x0).succAbove y ≠ f.1 x0 :=
                          Fin.succAbove_ne (f.1 x0) y
                        obtain ⟨z, hz⟩ := f.2.1 ((f.1 x0).succAbove y)
                        have hzx : z ≠ x0 := fun h ↦ hne (h ▸ hz).symm
                        refine ⟨⟨z, hzx⟩, ?_⟩
                        apply Fin.succAbove_right_injective (p := f.1 x0)
                        dsimp; rw [← hz]
                        exact (Fin.exists_succAbove_eq (hfne f ⟨z, hzx⟩)).choose_spec⟩)
                  invFun := inv2
                  left_inv := fun f ↦ by
                    apply Subtype.ext; funext x
                    by_cases hx : x = x0
                    · simp [inv2, hx]
                    · simp only [inv2, hx, ↓reduceDIte]
                      exact (Fin.exists_succAbove_eq (hfne f ⟨x, hx⟩)).choose_spec
                  right_inv := fun p ↦ by
                    apply Prod.ext
                    · simp [inv2]
                    · apply Subtype.ext; funext ⟨x, hx⟩
                      apply Fin.succAbove_right_injective (p := p.1)
                      have h0 : (inv2 p).1 x0 = p.1 := by simp [inv2]
                      have hx' : (inv2 p).1 x = (p.1).succAbove (p.2.1 ⟨x, hx⟩) := by
                        simp [inv2, hx]
                      change (p.1).succAbove (Fin.exists_succAbove_eq (hfne (inv2 p) ⟨x,
                        hx⟩)).choose =
                        (p.1).succAbove (p.2.1 ⟨x, hx⟩)
                      rw [← hx', ← h0]
                      exact (Fin.exists_succAbove_eq (hfne (inv2 p) ⟨x, hx⟩)).choose_spec }
          _ = (k + 1) * Fintype.card {g : β' → Fin k // Function.Surjective g} := by
              rw [Fintype.card_prod, Fintype.card_fin]
      -- Combine via `Nat.stirlingSecond_succ_succ`!
      rw [hsplit, hS1, hS2, ih β' (k + 1) hcard', ih β' k hcard',
        Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      ring

/-- Total number of unlabeled non-contiguous `m × n` Parks puzzles equals the Stirling number
of the second kind `Nat.stirlingSecond (m * n) m` (Section 8, line 1051). -/
theorem card_unlabeledPuzzles_eq_stirlingSecond (m n : ℕ) :
    Fintype.card (UnlabeledPuzzle m n) = Nat.stirlingSecond (m * n) m := by
  -- The permutation group `Equiv.Perm (Fin m)` acts freely on surjections `Square m n → Fin m`,
  -- so every equivalence class has size `m!`.
  have hmul : m.factorial * Fintype.card (UnlabeledPuzzle m n) =
      Fintype.card {f : Square m n → Fin m // Function.Surjective f} := by
    let mkQ : {g : Square m n → Fin m // Function.Surjective g} → UnlabeledPuzzle m n :=
      fun f ↦ Quotient.mk (colorPermSetoid (Square m n) m) f
    have hfib : Fintype.card {f : Square m n → Fin m // Function.Surjective f} =
        ∑ q : UnlabeledPuzzle m n, (Finset.univ.filter fun f ↦ mkQ f = q).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (f := mkQ) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)
    rw [hfib]
    have hconst : ∀ q : UnlabeledPuzzle m n,
        (Finset.univ.filter fun f ↦ mkQ f = q).card = m.factorial := by
      intro q
      induction q using Quotient.inductionOn with
      | h f0 =>
        let act : Equiv.Perm (Fin m) → {g : Square m n → Fin m // Function.Surjective g} :=
          fun σ ↦ ⟨σ ∘ f0.1, σ.surjective.comp f0.2⟩
        have hact_inj : Function.Injective act := by
          intro σ τ h
          apply Equiv.ext; intro k
          obtain ⟨x, rfl⟩ := f0.2 k
          exact congrFun (congrArg Subtype.val h) x
        have himg : (Finset.univ.filter fun f ↦ mkQ f = mkQ f0) =
            Finset.univ.image act := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, mkQ, act]
          constructor
          · intro hf
            obtain ⟨σ, hσ⟩ := Quotient.exact hf
            exact ⟨σ⁻¹, Subtype.ext (by ext x; simp [hσ])⟩
          · rintro ⟨σ, rfl⟩
            exact Quotient.sound ⟨σ⁻¹, by ext x; simp⟩
        rw [himg, Finset.card_image_of_injective _ hact_inj, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin]
    simp [hconst, Nat.mul_comm]
  have hsurj := card_surjections_eq_factorial_mul_stirlingSecond (Square m n) m
  have hsq : Fintype.card (Square m n) = m * n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hsq] at hsurj
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m) (hmul.trans hsurj)

/-! ### Exact Non-Contiguous $4 \times 4$ $1$-Tree Puzzle Counts (Section 8, line 1049) -/

/-- A $4 \times 4$ park coloring normalized so that the 4 trees of `shuriken1 1 1` receive parks
`0, 1, 2, 3` in row order (`(0,1) ↦ 0, (1,3) ↦ 1, (2,0) ↦ 2, (3,2) ↦ 3`). -/
def IsLeftNorm (f : Square 4 4 → Fin 4) : Prop :=
  f (0, 1) = 0 ∧ f (1, 3) = 1 ∧ f (2, 0) = 2 ∧ f (3, 2) = 3

/-- Decidability of `IsLeftNorm`. -/
instance instDecidableIsLeftNorm (f : Square 4 4 → Fin 4) : Decidable (IsLeftNorm f) :=
  inferInstanceAs (Decidable (f (0, 1) = 0 ∧ f (1, 3) = 1 ∧ f (2, 0) = 2 ∧ f (3, 2) = 3))

/-- The total number of normalized $4 \times 4$ non-contiguous puzzles having `shuriken1 1 1`
as a solution is `4 ^ 12 = 16,777,216`. -/
theorem card_4x4_left_norm :
    Fintype.card {f : Square 4 4 → Fin 4 // IsLeftNorm f} = 4 ^ 12 := by
  let S : Finset (Square 4 4) := {(0, 1), (1, 3), (2, 0), (3, 2)}
  have hScard : S.card = 4 := by decide
  have hcompl : (Sᶜ : Finset (Square 4 4)).card = 12 := by
    rw [Finset.card_compl, Fintype.card_prod, Fintype.card_fin, hScard]
  have hequiv : {f : Square 4 4 → Fin 4 // IsLeftNorm f} ≃ (↑(Sᶜ : Finset (Square 4 4)) → Fin 4) :=
    { toFun := fun f p ↦ f.1 p.1
      invFun := fun g ↦
        ⟨fun p ↦
          if h0 : p = (0, 1) then 0
          else if h1 : p = (1, 3) then 1
          else if h2 : p = (2, 0) then 2
          else if h3 : p = (3, 2) then 3
          else g ⟨p, by simp [S, h0, h1, h2, h3]⟩,
         by simp [IsLeftNorm]⟩
      left_inv := fun ⟨f, h0, h1, h2, h3⟩ ↦ by
        apply Subtype.ext; funext p
        by_cases hp0 : p = (0, 1); · simp [hp0, h0]
        by_cases hp1 : p = (1, 3); · simp [hp1, h1]
        by_cases hp2 : p = (2, 0); · simp [hp2, h2]
        by_cases hp3 : p = (3, 2); · simp [hp3, h3]
        simp [hp0, hp1, hp2, hp3]
      right_inv := fun g ↦ by
        funext ⟨p, hp⟩
        simp only [Finset.mem_compl, S, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        simp [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2] }
  rw [Fintype.card_congr hequiv, Fintype.card_fun, Fintype.card_coe, hcompl, Fintype.card_fin]

/-- The number of normalized $4 \times 4$ non-contiguous puzzles having BOTH `shuriken1 1 1` and
`shuriken2 1 1` as solutions is `4! * 4 ^ 8 = 1,572,864`. -/
theorem card_4x4_both_shurikens :
    Fintype.card {f : Square 4 4 → Fin 4 // IsLeftNorm f ∧
      (∀ k : Fin 4, ((shuriken2 1 1).filter fun p ↦ f p = k).card = 1)} =
      Nat.factorial 4 * 4 ^ 8 := by
  let S1 : Finset (Square 4 4) := {(0, 1), (1, 3), (2, 0), (3, 2)}
  let S2 : Finset (Square 4 4) := {(0, 2), (1, 0), (2, 3), (3, 1)}
  have hS2_eq : shuriken2 1 1 = S2 := by
    ext ⟨i, j⟩
    simp only [S2, mem_shuriken2_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    fin_cases i <;> fin_cases j <;> decide
  have hrest_card : ((S1 ∪ S2)ᶜ : Finset (Square 4 4)).card = 8 := by decide
  let s2List : Fin 4 → Square 4 4
    | 0 => (0, 2)
    | 1 => (1, 0)
    | 2 => (2, 3)
    | 3 => (3, 1)
  let mkFun (σ : Equiv.Perm (Fin 4)) (g : ↑((S1 ∪ S2)ᶜ : Finset (Square 4 4)) → Fin 4) :
      Square 4 4 → Fin 4 := fun p ↦
    if h0 : p = (0, 1) then 0
    else if h1 : p = (1, 3) then 1
    else if h2 : p = (2, 0) then 2
    else if h3 : p = (3, 2) then 3
    else if h4 : p = (0, 2) then σ 0
    else if h5 : p = (1, 0) then σ 1
    else if h6 : p = (2, 3) then σ 2
    else if h7 : p = (3, 1) then σ 3
    else g ⟨p, by simp [S1, S2, h0, h1, h2, h3, h4, h5, h6, h7]⟩
  have hequiv : {f : Square 4 4 → Fin 4 // IsLeftNorm f ∧
      (∀ k : Fin 4, ((shuriken2 1 1).filter fun p ↦ f p = k).card = 1)} ≃
      Equiv.Perm (Fin 4) × (↑((S1 ∪ S2)ᶜ : Finset (Square 4 4)) → Fin 4) :=
    { toFun := fun f ↦
        (Equiv.ofBijective (fun i : Fin 4 ↦ f.1 (s2List i))
          (Fintype.bijective_iff_surjective_and_card _ |>.mpr ⟨fun k ↦ by
            have hk : (S2.filter fun p ↦ f.1 p = k).card = 1 := hS2_eq ▸ f.2.2 k
            obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (S2.filter fun p ↦ f.1 p = k).card)
            rw [Finset.mem_filter] at hp
            have hmem : p ∈ S2 := hp.1
            simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl | rfl
            · exact ⟨0, hp.2⟩
            · exact ⟨1, hp.2⟩
            · exact ⟨2, hp.2⟩
            · exact ⟨3, hp.2⟩, rfl⟩),
         fun p ↦ f.1 p.1)
      invFun := fun ⟨σ, g⟩ ↦
        ⟨mkFun σ g,
         ⟨by simp [IsLeftNorm, mkFun], fun k ↦ by
          rw [hS2_eq]
          have hbij : S2.filter (fun p ↦ mkFun σ g p = k) = {s2List (σ.symm k)} := by
            ext p
            simp only [S2, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hk⟩
              · change σ 0 = k at hk; rw [← hk]; simp [s2List]
              · change σ 1 = k at hk; rw [← hk]; simp [s2List]
              · change σ 2 = k at hk; rw [← hk]; simp [s2List]
              · change σ 3 = k at hk; rw [← hk]; simp [s2List]
            · rintro rfl
              generalize hi : σ.symm k = i
              have hsi : σ i = k := by rw [← hi, σ.apply_symm_apply]
              fin_cases i <;> simpa [s2List, mkFun] using hsi
          rw [hbij, Finset.card_singleton]⟩⟩
      left_inv := fun ⟨f, ⟨h0, h1, h2, h3⟩, _⟩ ↦ by
        apply Subtype.ext; funext p
        by_cases hp0 : p = (0, 1); · simp [mkFun, hp0, h0]
        by_cases hp1 : p = (1, 3); · simp [mkFun, hp1, h1]
        by_cases hp2 : p = (2, 0); · simp [mkFun, hp2, h2]
        by_cases hp3 : p = (3, 2); · simp [mkFun, hp3, h3]
        by_cases hp4 : p = (0, 2); · simp [mkFun, hp4, s2List]
        by_cases hp5 : p = (1, 0); · simp [mkFun, hp5, s2List]
        by_cases hp6 : p = (2, 3); · simp [mkFun, hp6, s2List]
        by_cases hp7 : p = (3, 1); · simp [mkFun, hp7, s2List]
        simp [mkFun, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7]
      right_inv := fun ⟨σ, g⟩ ↦ by
        apply Prod.ext
        · apply Equiv.ext; intro i; fin_cases i <;> simp [mkFun, s2List]
        · funext ⟨p, hp⟩
          simp only [Finset.mem_compl, Finset.mem_union, S1, S2, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hp
          rcases hp with ⟨⟨h0, h1, h2, h3⟩, ⟨h4, h5, h6, h7⟩⟩
          simp [mkFun, h0, h1, h2, h3, h4, h5, h6, h7] }
  rw [Fintype.card_congr hequiv, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
    Fintype.card_coe, hrest_card, Fintype.card_fin]

/-- Exact counts of non-contiguous $4 \times 4$ $1$-tree Parks puzzles (Section 8, line 1049):
- `4 ^ 12 - 4! * 4 ^ 8 = 15,204,352` with only `shuriken1 1 1` as a solution,
- `2 * 4 ^ 12 - 4! * 4 ^ 8 = 31,981,568` with at least one solution,
- `2 * (4 ^ 12 - 4! * 4 ^ 8) = 30,408,704` with a unique solution. -/
theorem card_4x4_exact_counts :
    4 ^ 12 - Nat.factorial 4 * 4 ^ 8 = 15204352 ∧
    2 * 4 ^ 12 - Nat.factorial 4 * 4 ^ 8 = 31981568 ∧
    2 * (4 ^ 12 - Nat.factorial 4 * 4 ^ 8) = 30408704 := by
  decide


end Papers.arxiv_2411_02251
