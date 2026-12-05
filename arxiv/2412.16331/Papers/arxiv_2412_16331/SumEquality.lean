module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas Mifrani, "Efficient points in a sum of
   sets of alternatives", arXiv:2412.16331, https://arxiv.org/abs/2412.16331. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16331.Defs
public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Finite.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.NormNum

/-!
# Equality of Efficient Sets for Sums of Alternatives

This module formalizes the core Section 3 sum-equality theorems, stability results, and finite
efficiency existence theorems from Anas Mifrani, *Efficient points in a sum of sets of
alternatives* (`arXiv:2412.16331`):

- Sufficient conditions for $\mathscr{E}(A + B) = \mathscr{E}(A)$: the empty efficient set
  criterion (`thm0`), the dominated-perturbation theorem (`thm1`), its finite-sum inductive
  extension (`rem_generalized_equality`, `rem_generalized_equality_fin`), and the Yu–Ehrgott
  specialization to the nonpositive orthant of $\mathbb{R}^q$ (`isIsotone_ge`,
  `yuEhrgott_efficientSet_add_nonpos`) and bridge to `Multiobjective.IsEfficient`
  (`mem_efficientSet_ge_iff_isEfficient`, `yuEhrgott_multiobjective_add_nonpos`).
- Necessary conditions / failure criteria for $\mathscr{E}(A + B) = \mathscr{E}(A)$ when $B$
  strictly lies below or above $0_G$ (`thm2`, `thm3`).
- Stability invariance under singleton translation (`lem1`, `isStable_add_singleton_iff`), fixed
  finite sets under singleton translation (`lem2`), and equivalence of $\mathscr{E}(A + \{b\}) =
  \mathscr{E}(A)$, $A + \{b\} = A$, and $b = 0_G$ for finite stable sets (`cor1`).
- The White–Berge finite kernel theorem (`thm4`, `thm4_nonempty`, `thm4_exists_efficient`) and its
  linear-order specialization (`rem_thm4_linearOrder`).
- Joint-satisfiability and non-vacuity checks on $\mathbb{R}^2$ under the coordinatewise order
  (`thm1_fin2_nonvacuous`, `thm2_fin2_nonvacuous`, `thm3_fin2_nonvacuous`, `lem2_fin2_nonvacuous`,
  `cor1_fin2_nonvacuous`, `thm4_fin2_nonvacuous`).

## Main declarations

- `Papers.arxiv_2412_16331.thm0`
- `Papers.arxiv_2412_16331.thm1`
- `Papers.arxiv_2412_16331.rem_generalized_equality`
- `Papers.arxiv_2412_16331.rem_generalized_equality_fin`
- `Papers.arxiv_2412_16331.isIsotone_ge`
- `Papers.arxiv_2412_16331.yuEhrgott_efficientSet_add_nonpos`
- `Papers.arxiv_2412_16331.mem_efficientSet_ge_iff_isEfficient`
- `Papers.arxiv_2412_16331.yuEhrgott_multiobjective_add_nonpos`
- `Papers.arxiv_2412_16331.thm2`
- `Papers.arxiv_2412_16331.thm3`
- `Papers.arxiv_2412_16331.lem1`
- `Papers.arxiv_2412_16331.isStable_add_singleton_iff`
- `Papers.arxiv_2412_16331.lem2`
- `Papers.arxiv_2412_16331.cor1`
- `Papers.arxiv_2412_16331.thm4`
- `Papers.arxiv_2412_16331.thm4_nonempty`
- `Papers.arxiv_2412_16331.thm4_exists_efficient`
- `Papers.arxiv_2412_16331.rem_thm4_linearOrder`

## Source correspondence

- Section 1 (`sn-article.tex`, line 174) & Section 3 (`sn-article.tex`, lines 278–320):
  `thm0`, `thm1`, `rem_generalized_equality`, `rem_generalized_equality_fin`, `isIsotone_ge`,
  `yuEhrgott_efficientSet_add_nonpos`, `mem_efficientSet_ge_iff_isEfficient`,
  `yuEhrgott_multiobjective_add_nonpos`.
- Section 3 (`sn-article.tex`, lines 345–407): `thm2`, `thm3`, `lem1`,
  `isStable_add_singleton_iff`, `lem2`, `cor1`.
- Section 3 (`sn-article.tex`, lines 454–460): `thm4`, `thm4_nonempty`, `thm4_exists_efficient`,
  `rem_thm4_linearOrder`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_16331

open Order
open scoped Pointwise

/-! ### Sufficient and necessary conditions for sum equality -/

section SumEqualityTheorems

variable {G : Type*} [AddGroup G]

/-- Under isotonicity (P3), if `efficientSet R A = ∅`, then `efficientSet R (A + B) =
efficientSet R A` for any subset `B`. -/
theorem thm0 {R : G → G → Prop} {A B : Set G}
    (hIso : IsIsotone R) (hEmpty : efficientSet R A = ∅) :
    efficientSet R (A + B) = efficientSet R A := by
  rw [hEmpty]
  ext z
  simp only [Set.mem_empty_iff_false, iff_false, mem_efficientSet_iff, Set.mem_add]
  rintro ⟨⟨a, ha, b, hb, rfl⟩, hmin⟩
  have haNotEff : a ∉ efficientSet R A := by
    rw [hEmpty]
    exact Set.notMem_empty a
  simp only [mem_efficientSet_iff, ha, true_and, not_forall, not_not] at haNotEff
  obtain ⟨a', ha', ha'Pa⟩ := haNotEff
  have hdom : StrictPart R (a' + b) (a + b) := (isIsotone_strictPart hIso).add_right b ha'Pa
  exact hmin (a' + b) (Set.add_mem_add ha' hb) hdom

/-- Under transitivity (P1), antisymmetry (P2), and isotonicity (P3), if `0 ∈ B` and every
`b ∈ B` satisfies `R 0 b`, then `efficientSet R (A + B) = efficientSet R A`. -/
theorem thm1 {R : G → G → Prop} {A B : Set G}
    (hTrans : ∀ x y z, R x y → R y z → R x z)
    (hAnti : ∀ x y, R x y → R y x → x = y)
    (hIso : IsIsotone R) (h0B : (0 : G) ∈ B) (h0R : ∀ b ∈ B, R 0 b) :
    efficientSet R (A + B) = efficientSet R A := by
  ext w
  simp only [mem_efficientSet_iff_imp, Set.mem_add]
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hmin⟩
    have haR : R a (a + b) := by simpa using hIso.add_left a (h0R b hb)
    have hwa : R (a + b) a := hmin a ⟨a, ha, 0, h0B, add_zero a⟩ haR
    have heq : a = a + b := hAnti a (a + b) haR hwa
    rw [← heq] at hmin ⊢
    refine ⟨ha, fun a' ha' ha'R ↦ ?_⟩
    exact hmin a' ⟨a', ha', 0, h0B, add_zero a'⟩ ha'R
  · rintro ⟨hwA, hmin⟩
    refine ⟨⟨w, hwA, 0, h0B, add_zero w⟩, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩ habRw
    have haRab : R a (a + b) := by simpa using hIso.add_left a (h0R b hb)
    have haRw : R a w := hTrans a (a + b) w haRab habRw
    have hwRa : R w a := hmin a ha haRw
    exact hTrans w a (a + b) hwRa haRab

/-- Inductive extension of the dominated-perturbation equality to a finite list `Bs` of summand
sets: if every `B ∈ Bs` contains `0` and satisfies `∀ b ∈ B, R 0 b`, then
`efficientSet R (A + Bs.sum) = efficientSet R A`. -/
theorem rem_generalized_equality {R : G → G → Prop}
    (hTrans : ∀ x y z, R x y → R y z → R x z)
    (hAnti : ∀ x y, R x y → R y x → x = y)
    (hIso : IsIsotone R) {A : Set G} {Bs : List (Set G)}
    (h0B : ∀ B ∈ Bs, (0 : G) ∈ B) (h0R : ∀ B ∈ Bs, ∀ b ∈ B, R 0 b) :
    efficientSet R (A + Bs.sum) = efficientSet R A := by
  induction Bs generalizing A with
  | nil => simp
  | cons B Bs ih =>
    have h0_head : (0 : G) ∈ B := h0B B List.mem_cons_self
    have hR_head : ∀ b ∈ B, R 0 b := h0R B List.mem_cons_self
    have h0_tail : ∀ B' ∈ Bs, (0 : G) ∈ B' := fun B' hB' ↦ h0B B' (List.mem_cons_of_mem B hB')
    have hR_tail : ∀ B' ∈ Bs, ∀ b ∈ B', R 0 b := fun B' hB' ↦ h0R B' (List.mem_cons_of_mem B hB')
    rw [List.sum_cons, ← add_assoc, ih h0_tail hR_tail, thm1 hTrans hAnti hIso h0_head hR_head]

/-- Indexed finite-family specialization of `rem_generalized_equality` over `B : Fin n → Set G`. -/
theorem rem_generalized_equality_fin {R : G → G → Prop}
    (hTrans : ∀ x y z, R x y → R y z → R x z)
    (hAnti : ∀ x y, R x y → R y x → x = y)
    (hIso : IsIsotone R) {A : Set G} {n : ℕ} (B : Fin n → Set G)
    (h0B : ∀ i, (0 : G) ∈ B i) (h0R : ∀ i, ∀ b ∈ B i, R 0 b) :
    efficientSet R (A + (List.ofFn B).sum) = efficientSet R A := by
  refine rem_generalized_equality hTrans hAnti hIso ?_ ?_
  · intro X hX
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hX
    exact h0B i
  · intro X hX
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hX
    exact h0R i

/-- Under isotonicity (P3), if `efficientSet R (A + B)` is nonempty and `0` strictly dominates
every `b ∈ B`, then `efficientSet R (A + B) ≠ efficientSet R A`. -/
theorem thm2 {R : G → G → Prop} {A B : Set G}
    (hIso : IsIsotone R) (hNE : (efficientSet R (A + B)).Nonempty)
    (h0Pb : ∀ b ∈ B, StrictPart R 0 b) :
    efficientSet R (A + B) ≠ efficientSet R A := by
  intro hEq
  obtain ⟨z, hz⟩ := hNE
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hz.1
  have hzA : a + b ∈ efficientSet R A := hEq ▸ hz
  have hdom : StrictPart R a (a + b) := by
    simpa using (isIsotone_strictPart hIso).add_left a (h0Pb b hb)
  exact hzA.2 a ha hdom

/-- Under isotonicity (P3), if `efficientSet R A` is nonempty and some `b ∈ B` strictly
dominates `0`, then `efficientSet R (A + B) ≠ efficientSet R A`. -/
theorem thm3 {R : G → G → Prop} {A B : Set G}
    (hIso : IsIsotone R) (hNE : (efficientSet R A).Nonempty)
    (hbP0 : ∃ b ∈ B, StrictPart R b 0) :
    efficientSet R (A + B) ≠ efficientSet R A := by
  intro hEq
  obtain ⟨a, ha⟩ := hNE
  obtain ⟨b, hb, hbP⟩ := hbP0
  have haAB : a ∈ efficientSet R (A + B) := hEq.symm ▸ ha
  have hdom : StrictPart R (a + b) a := by
    simpa using (isIsotone_strictPart hIso).add_left a hbP
  exact haAB.2 (a + b) (Set.add_mem_add ha.1 hb) hdom

end SumEqualityTheorems

/-! ### Yu–Ehrgott specialization to the coordinatewise order on `Fin q → ℝ` -/

section YuEhrgott

/-- The coordinatewise "larger-is-better" relation `(· ≥ ·)` on `Fin q → ℝ` is isotone (P3). -/
theorem isIsotone_ge {q : ℕ} :
    IsIsotone (· ≥ · : (Fin q → ℝ) → (Fin q → ℝ) → Prop) := by
  intro g g' z h
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · exact add_le_add_right (h i) (z i)
  · exact add_le_add_left (h i) (z i)

/-- Yu–Ehrgott identity: adding the nonpositive orthant `{d : Fin q → ℝ | ∀ i, d i ≤ 0}` leaves
the efficient set of any `A : Set (Fin q → ℝ)` under `(· ≥ ·)` unchanged. -/
theorem yuEhrgott_efficientSet_add_nonpos (q : ℕ) (A : Set (Fin q → ℝ)) :
    efficientSet (· ≥ ·) (A + {d : Fin q → ℝ | ∀ i, d i ≤ 0}) = efficientSet (· ≥ ·) A := by
  refine thm1 (fun _ _ _ h1 h2 ↦ le_trans h2 h1) (fun _ _ h1 h2 ↦ le_antisymm h2 h1)
    isIsotone_ge (fun _ ↦ le_rfl) (fun _ hd ↦ hd)

/-- Bridge to `Multiobjective.IsEfficient`: `g` is efficient in `S : Set (Fin q → ℝ)` under the
coordinatewise "larger-is-better" order `(· ≥ ·)` if and only if it is Pareto efficient for the
negated identity objective `fun x i ↦ -x i`. -/
theorem mem_efficientSet_ge_iff_isEfficient {q : ℕ} {S : Set (Fin q → ℝ)} {g : Fin q → ℝ} :
    g ∈ efficientSet (· ≥ ·) S ↔ Multiobjective.IsEfficient S (fun x i ↦ -x i) g := by
  simp only [mem_efficientSet_iff, Multiobjective.isEfficient_iff, strictPart_iff, Pi.lt_def,
    Pi.le_def, neg_le_neg_iff, neg_lt_neg_iff, not_forall, not_le]

/-- Yu–Ehrgott identity phrased in terms of `Multiobjective.IsEfficient` on `Fin q → ℝ`. -/
theorem yuEhrgott_multiobjective_add_nonpos (q : ℕ) (A : Set (Fin q → ℝ)) :
    {g : Fin q → ℝ | Multiobjective.IsEfficient (A + {d : Fin q → ℝ | ∀ i, d i ≤ 0})
      (fun x i ↦ -x i) g} =
    {g : Fin q → ℝ | Multiobjective.IsEfficient A (fun x i ↦ -x i) g} := by
  ext g
  simp only [Set.mem_ofPred_eq, ← mem_efficientSet_ge_iff_isEfficient,
    yuEhrgott_efficientSet_add_nonpos]

end YuEhrgott

/-! ### Stability and singleton translations -/

section StabilityAndSingletons

variable {G : Type*} [AddGroup G]

/-- Under isotonicity (P3), stability is invariant under translating `A` by any singleton `{b}`. -/
theorem isStable_add_singleton_iff {R : G → G → Prop} {A : Set G}
    (b : G) (hIso : IsIsotone R) :
    IsStable R (A + {b}) ↔ IsStable R A := by
  simp only [isStable_iff_forall, Set.mem_add, Set.mem_singleton_iff]
  constructor
  · rintro h x hx y hy hsp
    exact h (x + b) ⟨x, hx, b, rfl, rfl⟩ (y + b) ⟨y, hy, b, rfl, rfl⟩
      (((isIsotone_strictPart hIso).add_right_iff b y x).mpr hsp)
  · rintro h _ ⟨x, hx, b₁, hb₁, rfl⟩ _ ⟨y, hy, b₂, hb₂, rfl⟩ hsp
    rw [hb₁, hb₂] at hsp
    exact h x hx y hy (((isIsotone_strictPart hIso).add_right_iff b y x).mp hsp)

/-- Under isotonicity (P3), if `A` is stable under `R`, then so is `A + {b}` for every `b ∈ G`. -/
theorem lem1 {R : G → G → Prop} {A : Set G} (b : G)
    (hIso : IsIsotone R) (hStab : IsStable R A) :
    IsStable R (A + {b}) :=
  (isStable_add_singleton_iff b hIso).mpr hStab

/-- For a finite nonempty set `A` in an additive group `G`, if `R` is reflexive, antisymmetric
(P2), and satisfies (P4) and (P5) on `{b}`, then `A + {b} = A` holds if and only if `b = 0`. -/
theorem lem2 {R : G → G → Prop} {A : Set G} {b : G}
    (hRefl : ∀ x, R x x) (hAnti : ∀ x y, R x y → R y x → x = y)
    (hP4 : IsPropP4 R {b}) (hP5 : IsPropP5 R {b})
    (hAfin : A.Finite) (hAne : A.Nonempty) :
    A + {b} = A ↔ b = 0 := by
  constructor
  · intro hEq
    obtain ⟨a₀, ha₀⟩ := hAne
    have hmem : ∀ n : ℕ, a₀ + n • b ∈ A := by
      intro n
      induction n with
      | zero => simpa using ha₀
      | succ k ih =>
        rw [succ_nsmul, ← add_assoc, ← hEq]
        exact Set.add_mem_add ih (Set.mem_singleton b)
    obtain ⟨i, j, hij, hijEq⟩ := hAfin.exists_lt_map_eq_of_forall_mem (f := fun n ↦ a₀ + n • b)
      hmem
    have hj : j = i + (j - i) := (Nat.add_sub_of_le hij.le).symm
    have hmul : a₀ + i • b = (a₀ + i • b) + (j - i) • b := by
      calc
        a₀ + i • b = a₀ + j • b := hijEq
        _ = a₀ + (i + (j - i)) • b := by rw [← hj]
        _ = a₀ + (i • b + (j - i) • b) := by rw [add_nsmul]
        _ = (a₀ + i • b) + (j - i) • b := (add_assoc _ _ _).symm
    have hpb0 : (j - i) • b = 0 := by simpa using hmul
    have hpPos : 0 < j - i := Nat.sub_pos_of_lt hij
    have hR0 : R ((j - i) • b) 0 := hpb0 ▸ hRefl 0
    have h0R : R 0 ((j - i) • b) := hpb0 ▸ hRefl 0
    have hbR0 : R b 0 := hP4.toP4' (j - i) hpPos b rfl hR0
    have h0Rb : R 0 b := hP5.toP5' (j - i) hpPos b rfl h0R
    exact hAnti b 0 hbR0 h0Rb
  · rintro rfl
    simp

/-- For a finite nonempty stable set `A` under a reflexive relation satisfying (P2)–(P5) on `{b}`,
`efficientSet R (A + {b}) = efficientSet R A`, `A + {b} = A`, and `b = 0` are equivalent. -/
theorem cor1 {R : G → G → Prop} {A : Set G} {b : G}
    (hRefl : ∀ x, R x x) (hAnti : ∀ x y, R x y → R y x → x = y)
    (hIso : IsIsotone R) (hP4 : IsPropP4 R {b}) (hP5 : IsPropP5 R {b})
    (hAfin : A.Finite) (hAne : A.Nonempty) (hStab : IsStable R A) :
    (efficientSet R (A + {b}) = efficientSet R A ↔ A + {b} = A) ∧ (A + {b} = A ↔ b = 0) := by
  refine ⟨⟨fun hEq ↦ ?_, fun hEq ↦ congrArg (efficientSet R) hEq⟩,
    lem2 hRefl hAnti hP4 hP5 hAfin hAne⟩
  have hStabAB : IsStable R (A + {b}) := lem1 b hIso hStab
  rw [← hStabAB, hEq, hStab]

end StabilityAndSingletons

/-! ### White–Berge finite kernel theorem -/

section FiniteKernel

/-- On a finite set `A` equipped with a reflexive and transitive relation `R`, every point `a ∈ A`
is weakly dominated by an efficient point `a' ∈ efficientSet R A` (and strictly dominated when
`a ∉ efficientSet R A`). -/
theorem thm4_exists_efficient {G : Type*} {R : G → G → Prop} {A : Set G}
    (hRefl : ∀ x, R x x) (hTrans : ∀ x y z, R x y → R y z → R x z)
    (hAfin : A.Finite) :
    ∀ a ∈ A, ∃ a' ∈ efficientSet R A, R a' a ∧ (a ∉ efficientSet R A → StrictPart R a' a) := by
  classical
  let S : Finset G := hAfin.toFinset
  have hmemS : ∀ x, x ∈ S ↔ x ∈ A := fun x ↦ hAfin.mem_toFinset
  have claim : ∀ n : ℕ, ∀ x ∈ A, (S.filter (fun y ↦ StrictPart R y x)).card = n →
      ∃ a' ∈ efficientSet R A, R a' x ∧ (x ∉ efficientSet R A → StrictPart R a' x) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx hcard
      by_cases hxEff : x ∈ efficientSet R A
      · exact ⟨x, hxEff, hRefl x, fun h ↦ (h hxEff).elim⟩
      · have hxEff' : x ∉ efficientSet R A := hxEff
        simp only [mem_efficientSet_iff, hx, true_and, not_forall, not_not] at hxEff'
        obtain ⟨y, hyA, hyPx⟩ := hxEff'
        have hsub :
            S.filter (fun z ↦ StrictPart R z y) ⊂ S.filter (fun z ↦ StrictPart R z x) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨y, ?_, ?_⟩
            · simp only [Finset.mem_filter, hmemS]
              exact ⟨hyA, hyPx⟩
            · simp only [Finset.mem_filter, not_and]
              intro _ h
              exact strictPart_irrefl R y h
          · intro z hz
            simp only [Finset.mem_filter] at hz ⊢
            refine ⟨hz.1, hTrans z y x hz.2.1 hyPx.1, fun hxz ↦ ?_⟩
            exact hz.2.2 (hTrans y x z hyPx.1 hxz)
        have hcardLt : (S.filter (fun z ↦ StrictPart R z y)).card < n := by
          rw [← hcard]
          exact Finset.card_lt_card hsub
        obtain ⟨a', ha'Eff, ha'Ry, _⟩ := ih _ hcardLt y hyA rfl
        have ha'Px : StrictPart R a' x :=
          ⟨hTrans a' y x ha'Ry hyPx.1, fun hxa' ↦ hyPx.2 (hTrans x a' y hxa' ha'Ry)⟩
        exact ⟨a', ha'Eff, ha'Px.1, fun _ ↦ ha'Px⟩
  intro a ha
  exact claim _ a ha rfl

/-- On a finite nonempty set `A` equipped with a reflexive and transitive relation `R`, the
efficient set `efficientSet R A` is nonempty. -/
theorem thm4_nonempty {G : Type*} {R : G → G → Prop} {A : Set G}
    (hRefl : ∀ x, R x x) (hTrans : ∀ x y z, R x y → R y z → R x z)
    (hAfin : A.Finite) (hAne : A.Nonempty) :
    (efficientSet R A).Nonempty := by
  obtain ⟨a, ha⟩ := hAne
  obtain ⟨a', ha'Eff, _⟩ := thm4_exists_efficient hRefl hTrans hAfin a ha
  exact ⟨a', ha'Eff⟩

/-- White–Berge finite kernel theorem: on a finite nonempty set `A` equipped with a reflexive and
transitive relation `R`, `efficientSet R A` is nonempty and every `a ∈ A` is weakly dominated by
some `a' ∈ efficientSet R A` (and strictly dominated whenever `a ∉ efficientSet R A`). -/
theorem thm4 {G : Type*} {R : G → G → Prop} {A : Set G}
    (hRefl : ∀ x, R x x) (hTrans : ∀ x y z, R x y → R y z → R x z)
    (hAfin : A.Finite) (hAne : A.Nonempty) :
    (efficientSet R A).Nonempty ∧
      ∀ a ∈ A, ∃ a' ∈ efficientSet R A, R a' a ∧ (a ∉ efficientSet R A → StrictPart R a' a) :=
  ⟨thm4_nonempty hRefl hTrans hAfin hAne, thm4_exists_efficient hRefl hTrans hAfin⟩

/-- Specialization of the finite kernel theorem to a total order: on a finite nonempty subset
`A` of a `[LinearOrder G]`, there is a unique efficient element under `(· ≥ ·)`, and it maximizes
`(· ≥ ·)` over `A`. -/
theorem rem_thm4_linearOrder {G : Type*} [LinearOrder G] {A : Set G}
    (hAfin : A.Finite) (hAne : A.Nonempty) :
    ∃ m ∈ A, efficientSet (· ≥ ·) A = {m} ∧ ∀ a ∈ A, m ≥ a := by
  obtain ⟨m, hmEff⟩ := thm4_nonempty (R := (· ≥ ·))
    (fun _ ↦ le_rfl) (fun _ _ _ h1 h2 ↦ le_trans h2 h1) hAfin hAne
  have hmMax : ∀ a ∈ A, m ≥ a := by
    intro a ha
    by_contra hnot
    have hlt : m < a := lt_of_not_ge hnot
    exact hmEff.2 a ha ⟨hlt.le, not_le_of_gt hlt⟩
  refine ⟨m, hmEff.1, ?_, hmMax⟩
  ext x
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hxEff
    have hxm : m ≤ x := by
      by_contra hnot
      have hlt : x < m := lt_of_not_ge hnot
      exact hxEff.2 m hmEff.1 ⟨hlt.le, not_le_of_gt hlt⟩
    exact le_antisymm (hmMax x hxEff.1) hxm
  · rintro rfl
    exact hmEff

end FiniteKernel

/-! ### Non-vacuity and joint-satisfiability checks on `Fin 2 → ℝ` -/

section NonVacuity

private lemma list_sum_eq_length_nsmul {G : Type*} [AddGroup G] {b : G}
    (L : List G) (hb : ∀ x ∈ L, x = b) : L.sum = L.length • b := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx : x = b := hb x List.mem_cons_self
    have hxs : xs.sum = xs.length • b := ih fun y hy ↦ hb y (List.mem_cons_of_mem x hy)
    rw [List.sum_cons, List.length_cons, succ_nsmul', hx, hxs]

/-- Under the coordinatewise order `(· ≥ ·)` on `Fin q → ℝ`, property (P4) holds on every
singleton `{b}`. -/
theorem isPropP4_ge_singleton (q : ℕ) (b : Fin q → ℝ) :
    IsPropP4 (· ≥ · : (Fin q → ℝ) → (Fin q → ℝ) → Prop) {b} := by
  rw [isPropP4_iff_list]
  intro L hne hmem hsum
  have hbL : ∀ x ∈ L, x = b := fun x hx ↦ hmem x hx
  have hsumEq : L.sum = L.length • b := list_sum_eq_length_nsmul L hbL
  have hlenPos : (0 : ℝ) < (L.length : ℝ) := by
    exact Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)
  have hbNonneg : b ≥ 0 := by
    intro i
    have hi : 0 ≤ (L.length : ℝ) * b i := by
      simpa [hsumEq, nsmul_eq_mul] using hsum i
    exact (mul_nonneg_iff_of_pos_left hlenPos).mp hi
  cases L with
  | nil => exact (hne rfl).elim
  | cons x _ =>
    exact ⟨x, List.mem_cons_self, (hbL x List.mem_cons_self).symm ▸ hbNonneg⟩

/-- Under the coordinatewise order `(· ≥ ·)` on `Fin q → ℝ`, property (P5) holds on every
singleton `{b}`. -/
theorem isPropP5_ge_singleton (q : ℕ) (b : Fin q → ℝ) :
    IsPropP5 (· ≥ · : (Fin q → ℝ) → (Fin q → ℝ) → Prop) {b} := by
  rw [isPropP5_iff_list]
  intro L hne hmem hsum
  have hbL : ∀ x ∈ L, x = b := fun x hx ↦ hmem x hx
  have hsumEq : L.sum = L.length • b := list_sum_eq_length_nsmul L hbL
  have hlenPos : (0 : ℝ) < (L.length : ℝ) := by
    exact Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)
  have hbNonpos : (0 : Fin q → ℝ) ≥ b := by
    intro i
    have hi : (L.length : ℝ) * b i ≤ 0 := by
      simpa [hsumEq, nsmul_eq_mul] using hsum i
    have hiNeg : 0 ≤ (L.length : ℝ) * (-b i) := by
      simpa [mul_neg] using neg_nonneg.mpr hi
    exact neg_nonneg.mp ((mul_nonneg_iff_of_pos_left hlenPos).mp hiNeg)
  cases L with
  | nil => exact (hne rfl).elim
  | cons x _ =>
    exact ⟨x, List.mem_cons_self, (hbL x List.mem_cons_self).symm ▸ hbNonpos⟩

/-- Non-vacuity check for `thm1` on `Fin 2 → ℝ`: all hypotheses are jointly satisfied on a
nontrivial finite set `A` with dominated and efficient points and a nontrivial perturbation set
`B ≠ {0}`, yielding `efficientSet (· ≥ ·) (A + B) = efficientSet (· ≥ ·) A`. -/
theorem thm1_fin2_nonvacuous :
    ∃ (A B : Set (Fin 2 → ℝ)),
      (∀ x y z : Fin 2 → ℝ, x ≥ y → y ≥ z → x ≥ z) ∧
      (∀ x y : Fin 2 → ℝ, x ≥ y → y ≥ x → x = y) ∧
      IsIsotone (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) ∧
      ((0 : Fin 2 → ℝ) ∈ B) ∧
      (∀ b ∈ B, (0 : Fin 2 → ℝ) ≥ b) ∧
      A.Nonempty ∧ B ≠ {0} ∧
      efficientSet (· ≥ ·) (A + B) = efficientSet (· ≥ ·) A ∧
      (efficientSet (· ≥ ·) A).Nonempty ∧
      efficientSet (· ≥ ·) A ≠ A := by
  let a₁ : Fin 2 → ℝ := ![1, 0]
  let a₂ : Fin 2 → ℝ := ![0, 1]
  let a₀ : Fin 2 → ℝ := ![0, 0]
  let b₁ : Fin 2 → ℝ := ![-1, 0]
  let A : Set (Fin 2 → ℝ) := {a₁, a₂, a₀}
  let B : Set (Fin 2 → ℝ) := {0, b₁}
  have hTrans : ∀ x y z : Fin 2 → ℝ, x ≥ y → y ≥ z → x ≥ z := fun _ _ _ h1 h2 ↦ le_trans h2 h1
  have hAnti : ∀ x y : Fin 2 → ℝ, x ≥ y → y ≥ x → x = y := fun _ _ h1 h2 ↦ le_antisymm h2 h1
  have hIso : IsIsotone (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) := isIsotone_ge
  have h0B : (0 : Fin 2 → ℝ) ∈ B := by simp [B]
  have h0R : ∀ b ∈ B, (0 : Fin 2 → ℝ) ≥ b := by
    intro b hb i
    rcases hb with rfl | rfl
    · exact le_rfl
    · match i with
      | ⟨0, _⟩ => norm_num [b₁]
      | ⟨1, _⟩ => norm_num [b₁]
  have hEq : efficientSet (· ≥ ·) (A + B) = efficientSet (· ≥ ·) A :=
    thm1 hTrans hAnti hIso h0B h0R
  refine ⟨A, B, hTrans, hAnti, hIso, h0B, h0R, ⟨a₁, by simp [A]⟩, ?_, hEq, ?_, ?_⟩
  · intro hB
    have hb1 : b₁ ∈ ({0} : Set (Fin 2 → ℝ)) := hB ▸ (by simp [B] : b₁ ∈ B)
    have h0 : b₁ 0 = (0 : Fin 2 → ℝ) 0 := congrFun hb1 0
    norm_num [b₁] at h0
  · refine ⟨a₁, ?_⟩
    simp only [mem_efficientSet_iff, A, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
      true_and]
    rintro g (rfl | rfl | rfl) hsp
    · exact strictPart_irrefl _ _ hsp
    · have h0 : (a₂ 0 : ℝ) ≥ a₁ 0 := hsp.1 0
      norm_num [a₁, a₂] at h0
    · have h0 : (a₀ 0 : ℝ) ≥ a₁ 0 := hsp.1 0
      norm_num [a₁, a₀] at h0
  · intro hEff
    have ha0Eff : a₀ ∈ efficientSet (· ≥ ·) A := hEff.symm ▸ (by simp [A] : a₀ ∈ A)
    have hsp : StrictPart (· ≥ ·) a₁ a₀ := by
      refine ⟨fun i ↦ ?_, fun hle ↦ ?_⟩
      · match i with
        | ⟨0, _⟩ => norm_num [a₁, a₀]
        | ⟨1, _⟩ => norm_num [a₁, a₀]
      · have h0 := hle 0
        norm_num [a₁, a₀] at h0
    exact ha0Eff.2 a₁ (by simp [A]) hsp

/-- Non-vacuity check for `lem2` on `Fin 2 → ℝ`: all hypotheses are jointly satisfied on a
nontrivial finite set `A` and a nonzero shift `b`, certifying `A + {b} ≠ A`. -/
theorem lem2_fin2_nonvacuous :
    ∃ (A : Set (Fin 2 → ℝ)) (b : Fin 2 → ℝ),
      (∀ x : Fin 2 → ℝ, x ≥ x) ∧
      (∀ x y : Fin 2 → ℝ, x ≥ y → y ≥ x → x = y) ∧
      IsPropP4 (· ≥ ·) {b} ∧
      IsPropP5 (· ≥ ·) {b} ∧
      A.Finite ∧ A.Nonempty ∧ A.Nontrivial ∧
      b ≠ 0 ∧ A + {b} ≠ A := by
  let a₁ : Fin 2 → ℝ := ![1, 0]
  let a₂ : Fin 2 → ℝ := ![0, 1]
  let b : Fin 2 → ℝ := ![1, -1]
  let A : Set (Fin 2 → ℝ) := {a₁, a₂}
  have hRefl : ∀ x : Fin 2 → ℝ, x ≥ x := fun _ ↦ le_rfl
  have hAnti : ∀ x y : Fin 2 → ℝ, x ≥ y → y ≥ x → x = y := fun _ _ h1 h2 ↦ le_antisymm h2 h1
  have hP4 : IsPropP4 (· ≥ ·) {b} := isPropP4_ge_singleton 2 b
  have hP5 : IsPropP5 (· ≥ ·) {b} := isPropP5_ge_singleton 2 b
  have hAfin : A.Finite := (Set.finite_singleton a₂).insert a₁
  have hAne : A.Nonempty := ⟨a₁, by simp [A]⟩
  have hb0 : b ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [b] at h0
  have hNotEq : A + {b} ≠ A := (lem2 hRefl hAnti hP4 hP5 hAfin hAne).not.mpr hb0
  refine ⟨A, b, hRefl, hAnti, hP4, hP5, hAfin, hAne, ⟨a₁, by simp [A], a₂, by simp [A], ?_⟩,
    hb0, hNotEq⟩
  intro h
  have h0 := congrFun h 0
  norm_num [a₁, a₂] at h0

/-- Non-vacuity check for `cor1` on `Fin 2 → ℝ`: all hypotheses are jointly satisfied on a
nontrivial finite stable set `A` and a nonzero shift `b`, certifying
`efficientSet (· ≥ ·) (A + {b}) ≠ efficientSet (· ≥ ·) A` and `A + {b} ≠ A`. -/
theorem cor1_fin2_nonvacuous :
    ∃ (A : Set (Fin 2 → ℝ)) (b : Fin 2 → ℝ),
      (∀ x : Fin 2 → ℝ, x ≥ x) ∧
      (∀ x y : Fin 2 → ℝ, x ≥ y → y ≥ x → x = y) ∧
      IsIsotone (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) ∧
      IsPropP4 (· ≥ ·) {b} ∧
      IsPropP5 (· ≥ ·) {b} ∧
      A.Finite ∧ A.Nonempty ∧ IsStable (· ≥ ·) A ∧
      A.Nontrivial ∧ b ≠ 0 ∧
      efficientSet (· ≥ ·) (A + {b}) ≠ efficientSet (· ≥ ·) A ∧
      A + {b} ≠ A := by
  let a₁ : Fin 2 → ℝ := ![1, 0]
  let a₂ : Fin 2 → ℝ := ![0, 1]
  let b : Fin 2 → ℝ := ![1, -1]
  let A : Set (Fin 2 → ℝ) := {a₁, a₂}
  have hRefl : ∀ x : Fin 2 → ℝ, x ≥ x := fun _ ↦ le_rfl
  have hAnti : ∀ x y : Fin 2 → ℝ, x ≥ y → y ≥ x → x = y := fun _ _ h1 h2 ↦ le_antisymm h2 h1
  have hIso : IsIsotone (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) := isIsotone_ge
  have hP4 : IsPropP4 (· ≥ ·) {b} := isPropP4_ge_singleton 2 b
  have hP5 : IsPropP5 (· ≥ ·) {b} := isPropP5_ge_singleton 2 b
  have hAfin : A.Finite := (Set.finite_singleton a₂).insert a₁
  have hAne : A.Nonempty := ⟨a₁, by simp [A]⟩
  have hStab : IsStable (· ≥ ·) A := by
    rw [isStable_iff_forall]
    rintro x (rfl | rfl) y (rfl | rfl) hsp
    · exact strictPart_irrefl _ _ hsp
    · have h0 := hsp.1 0
      norm_num [a₁, a₂] at h0
    · have h1 := hsp.1 1
      norm_num [a₁, a₂] at h1
    · exact strictPart_irrefl _ _ hsp
  have hb0 : b ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [b] at h0
  have hCor := cor1 hRefl hAnti hIso hP4 hP5 hAfin hAne hStab
  have hNotAdd : A + {b} ≠ A := hCor.2.not.mpr hb0
  have hNotEff : efficientSet (· ≥ ·) (A + {b}) ≠ efficientSet (· ≥ ·) A := hCor.1.not.mpr hNotAdd
  refine ⟨A, b, hRefl, hAnti, hIso, hP4, hP5, hAfin, hAne, hStab,
    ⟨a₁, by simp [A], a₂, by simp [A], ?_⟩, hb0, hNotEff, hNotAdd⟩
  intro h
  have h0 := congrFun h 0
  norm_num [a₁, a₂] at h0

/-- Non-vacuity check for `thm4` on `Fin 2 → ℝ`: on a nontrivial finite unstable set `A`, all
hypotheses and conclusions of `thm4` are satisfied. -/
theorem thm4_fin2_nonvacuous :
    ∃ (A : Set (Fin 2 → ℝ)),
      (∀ x : Fin 2 → ℝ, x ≥ x) ∧
      (∀ x y z : Fin 2 → ℝ, x ≥ y → y ≥ z → x ≥ z) ∧
      A.Finite ∧ A.Nonempty ∧
      A.Nontrivial ∧ efficientSet (· ≥ ·) A ≠ A ∧
      (efficientSet (· ≥ ·) A).Nonempty ∧
      ∀ a ∈ A, ∃ a' ∈ efficientSet (· ≥ ·) A,
        a' ≥ a ∧ (a ∉ efficientSet (· ≥ ·) A → StrictPart (· ≥ ·) a' a) := by
  let a₁ : Fin 2 → ℝ := ![1, 0]
  let a₂ : Fin 2 → ℝ := ![0, 1]
  let a₀ : Fin 2 → ℝ := ![0, 0]
  let A : Set (Fin 2 → ℝ) := {a₁, a₂, a₀}
  have hRefl : ∀ x : Fin 2 → ℝ, x ≥ x := fun _ ↦ le_rfl
  have hTrans : ∀ x y z : Fin 2 → ℝ, x ≥ y → y ≥ z → x ≥ z := fun _ _ _ h1 h2 ↦ le_trans h2 h1
  have hAfin : A.Finite := ((Set.finite_singleton a₀).insert a₂).insert a₁
  have hAne : A.Nonempty := ⟨a₁, by simp [A]⟩
  obtain ⟨hEffNE, hKernel⟩ := thm4 hRefl hTrans hAfin hAne
  refine ⟨A, hRefl, hTrans, hAfin, hAne, ⟨a₁, by simp [A], a₀, by simp [A], ?_⟩, ?_,
    hEffNE, hKernel⟩
  · intro h
    have h0 := congrFun h 0
    norm_num [a₁, a₀] at h0
  · intro hEff
    have ha0Eff : a₀ ∈ efficientSet (· ≥ ·) A := hEff.symm ▸ (by simp [A] : a₀ ∈ A)
    have hsp : StrictPart (· ≥ ·) a₁ a₀ := by
      refine ⟨fun i ↦ ?_, fun hle ↦ ?_⟩
      · match i with
        | ⟨0, _⟩ => norm_num [a₁, a₀]
        | ⟨1, _⟩ => norm_num [a₁, a₀]
      · have h0 := hle 0
        norm_num [a₁, a₀] at h0
    exact ha0Eff.2 a₁ (by simp [A]) hsp

/-- Non-vacuity check for `thm2` on `Fin 2 → ℝ` using a nontrivial set `A` with multiple efficient
points and a dominated point, together with a nontrivial shift set `B` strictly below `0`. -/
theorem thm2_fin2_nonvacuous :
    ∃ (A B : Set (Fin 2 → ℝ)),
      IsIsotone (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) ∧
      A.Nontrivial ∧ B.Nontrivial ∧ efficientSet (· ≥ ·) A ≠ A ∧
      (efficientSet (· ≥ ·) (A + B)).Nonempty ∧
      (∀ b ∈ B, StrictPart (· ≥ ·) 0 b) ∧
      efficientSet (· ≥ ·) (A + B) ≠ efficientSet (· ≥ ·) A := by
  let a₁ : Fin 2 → ℝ := ![1, 0]
  let a₂ : Fin 2 → ℝ := ![0, 1]
  let a₀ : Fin 2 → ℝ := ![0, 0]
  let A : Set (Fin 2 → ℝ) := {a₁, a₂, a₀}
  let b₁ : Fin 2 → ℝ := ![-1, -1]
  let b₂ : Fin 2 → ℝ := ![-2, -2]
  let B : Set (Fin 2 → ℝ) := {b₁, b₂}
  have h0P : ∀ b ∈ B, StrictPart (· ≥ ·) 0 b := by
    rintro b (rfl | rfl)
    · refine ⟨fun i ↦ ?_, fun hle ↦ ?_⟩
      · match i with | ⟨0, _⟩ => norm_num [b₁] | ⟨1, _⟩ => norm_num [b₁]
      · have h0 := hle 0; norm_num [b₁] at h0
    · refine ⟨fun i ↦ ?_, fun hle ↦ ?_⟩
      · match i with | ⟨0, _⟩ => norm_num [b₂] | ⟨1, _⟩ => norm_num [b₂]
      · have h0 := hle 0; norm_num [b₂] at h0
  have hNE : (efficientSet (· ≥ ·) (A + B)).Nonempty := by
    refine ⟨a₁ + b₁, ⟨Set.add_mem_add (by simp [A]) (by simp [B]), ?_⟩⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩ hsp
    have h0le : (a + b) 0 ≥ (a₁ + b₁) 0 := hsp.1 0
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl
    · exact strictPart_irrefl _ _ hsp
    · norm_num [a₁, b₁, b₂] at h0le
    · norm_num [a₁, a₂, b₁] at h0le
    · norm_num [a₁, a₂, b₁, b₂] at h0le
    · norm_num [a₁, a₀, b₁] at h0le
    · norm_num [a₁, a₀, b₁, b₂] at h0le
  have hAnt : A.Nontrivial := ⟨a₁, by simp [A], a₀, by simp [A], fun h ↦ by
    have h0 := congrFun h 0; norm_num [a₁, a₀] at h0⟩
  have hBnt : B.Nontrivial := ⟨b₁, by simp [B], b₂, by simp [B], fun h ↦ by
    have h0 := congrFun h 0; norm_num [b₁, b₂] at h0⟩
  have hEffNe : efficientSet (· ≥ ·) A ≠ A := by
    intro hEff
    have ha0Eff : a₀ ∈ efficientSet (· ≥ ·) A := hEff.symm ▸ (by simp [A] : a₀ ∈ A)
    have hsp : StrictPart (· ≥ ·) a₁ a₀ := by
      refine ⟨fun i ↦ ?_, fun hle ↦ ?_⟩
      · match i with | ⟨0, _⟩ => norm_num [a₁, a₀] | ⟨1, _⟩ => norm_num [a₁, a₀]
      · have h0 := hle 0; norm_num [a₁, a₀] at h0
    exact ha0Eff.2 a₁ (by simp [A]) hsp
  exact ⟨A, B, isIsotone_ge, hAnt, hBnt, hEffNe, hNE, h0P, thm2 isIsotone_ge hNE h0P⟩

/-- Non-vacuity check for `thm3` on `Fin 2 → ℝ` using a nontrivial set `A` with multiple efficient
points and a dominated point, together with a nontrivial shift set `B` strictly above `0`. -/
theorem thm3_fin2_nonvacuous :
    ∃ (A B : Set (Fin 2 → ℝ)),
      IsIsotone (· ≥ · : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) ∧
      A.Nontrivial ∧ B.Nontrivial ∧ efficientSet (· ≥ ·) A ≠ A ∧
      (efficientSet (· ≥ ·) A).Nonempty ∧
      (∃ b ∈ B, StrictPart (· ≥ ·) b 0) ∧
      efficientSet (· ≥ ·) (A + B) ≠ efficientSet (· ≥ ·) A := by
  let a₁ : Fin 2 → ℝ := ![1, 0]
  let a₂ : Fin 2 → ℝ := ![0, 1]
  let a₀ : Fin 2 → ℝ := ![0, 0]
  let A : Set (Fin 2 → ℝ) := {a₁, a₂, a₀}
  let b₁ : Fin 2 → ℝ := ![1, 1]
  let b₂ : Fin 2 → ℝ := ![2, 2]
  let B : Set (Fin 2 → ℝ) := {b₁, b₂}
  have hbP : ∃ b ∈ B, StrictPart (· ≥ ·) b 0 := by
    refine ⟨b₁, by simp [B], fun i ↦ ?_, fun hle ↦ ?_⟩
    · match i with | ⟨0, _⟩ => norm_num [b₁] | ⟨1, _⟩ => norm_num [b₁]
    · have h0 := hle 0; norm_num [b₁] at h0
  have hNE : (efficientSet (· ≥ ·) A).Nonempty := by
    refine ⟨a₁, by simp [A], ?_⟩
    rintro g (rfl | rfl | rfl) hsp
    · exact strictPart_irrefl _ _ hsp
    · have h0 := hsp.1 0; norm_num [a₁, a₂] at h0
    · have h0 := hsp.1 0; norm_num [a₁, a₀] at h0
  have hAnt : A.Nontrivial := ⟨a₁, by simp [A], a₀, by simp [A], fun h ↦ by
    have h0 := congrFun h 0; norm_num [a₁, a₀] at h0⟩
  have hBnt : B.Nontrivial := ⟨b₁, by simp [B], b₂, by simp [B], fun h ↦ by
    have h0 := congrFun h 0; norm_num [b₁, b₂] at h0⟩
  have hEffNe : efficientSet (· ≥ ·) A ≠ A := by
    intro hEff
    have ha0Eff : a₀ ∈ efficientSet (· ≥ ·) A := hEff.symm ▸ (by simp [A] : a₀ ∈ A)
    have hsp : StrictPart (· ≥ ·) a₁ a₀ := by
      refine ⟨fun i ↦ ?_, fun hle ↦ ?_⟩
      · match i with | ⟨0, _⟩ => norm_num [a₁, a₀] | ⟨1, _⟩ => norm_num [a₁, a₀]
      · have h0 := hle 0; norm_num [a₁, a₀] at h0
    exact ha0Eff.2 a₁ (by simp [A]) hsp
  exact ⟨A, B, isIsotone_ge, hAnt, hBnt, hEffNe, hNE, hbP, thm3 isIsotone_ge hNE hbP⟩

end NonVacuity

end Papers.arxiv_2412_16331
