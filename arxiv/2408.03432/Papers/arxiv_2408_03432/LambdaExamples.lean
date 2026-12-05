module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda and Helmut Länger,
   "Algebras and varieties where Sasaki operations form an adjoint pair",
   arXiv:2408.03432 (v1), https://arxiv.org/abs/2408.03432. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2408_03432.Defs
public import Papers.arxiv_2408_03432.FiniteCarriers

/-!
# Section 3 Concrete `λ`-Lattice Models and Counterexamples

This module formalizes the concrete `λ`-lattice models, counterexamples, and direct-power
constructions from Section 3 of Chajda and Länger, *Algebras and varieties where Sasaki operations
form an adjoint pair* (`arXiv:2408.03432v1`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_03432.Fig3Elem.instLambdaLattice`,
  `Papers.arxiv_2408_03432.Fig3Elem.instBoundedOrder`,
  `Papers.arxiv_2408_03432.Fig3Elem.instCompl`,
  `Papers.arxiv_2408_03432.Fig3Elem.sup_not_monotone`,
  `Papers.arxiv_2408_03432.Fig3Elem.not_lattice`,
  `Papers.arxiv_2408_03432.Fig3Elem.condD1`, `Papers.arxiv_2408_03432.Fig3Elem.condE1`,
  `Papers.arxiv_2408_03432.Fig3Elem.condA1_sasaki`,
  `Papers.arxiv_2408_03432.Fig3Elem.not_condA2_sasaki`,
  `Papers.arxiv_2408_03432.Fig3Elem.no_compl_condD2_and_condE2`: the 6-element non-lattice
  `λ`-lattice of Figure 3 and Example 3.3 satisfying `(A1)` but not `(A2)`, together with the
  impossibility of defining any unary operation satisfying both `(D2)` and `(E2)`.
- `Papers.arxiv_2408_03432.Fig4Elem.instPartialOrder`,
  `Papers.arxiv_2408_03432.Fig4Elem.instBoundedOrder`,
  `Papers.arxiv_2408_03432.Fig4Elem.instCompl`,
  `Papers.arxiv_2408_03432.Fig4Elem.instLambdaLattice`,
  `Papers.arxiv_2408_03432.Fig4Elem.compl_antitone`,
  `Papers.arxiv_2408_03432.Fig4Elem.compl_involutive`,
  `Papers.arxiv_2408_03432.Fig4Elem.not_isAdjointPair_sasaki_of_order`: the 10-element bounded
  poset with antitone involution of Figure 4, showing that no compatible `λ`-lattice structure
  yields adjoint Sasaki operations `(S2)`.
- `Papers.arxiv_2408_03432.Fig5Elem.instLambdaLattice`,
  `Papers.arxiv_2408_03432.Fig5Elem.instBoundedOrder`,
  `Papers.arxiv_2408_03432.Fig5Elem.instCompl`,
  `Papers.arxiv_2408_03432.Fig5Elem.condA2_sasaki`,
  `Papers.arxiv_2408_03432.Fig5Elem.not_condA1_sasaki`,
  `Papers.arxiv_2408_03432.Fig5Elem.not_identityC2`: the 10-element crown `λ`-lattice of Figure 5
  and Example 3.4 satisfying `(A2)` without `(A1)` or `(C2)`.
- `Papers.arxiv_2408_03432.fanoThird`,
  `Papers.arxiv_2408_03432.Fig6Elem.instLambdaLattice`,
  `Papers.arxiv_2408_03432.Fig6Elem.instBoundedOrder`,
  `Papers.arxiv_2408_03432.Fig6Elem.instCompl`,
  `Papers.arxiv_2408_03432.Fig6Elem.compl_sup`, `Papers.arxiv_2408_03432.Fig6Elem.compl_inf`,
  `Papers.arxiv_2408_03432.Fig6Elem.sup_inf_compl`,
  `Papers.arxiv_2408_03432.Fig6Elem.inf_sup_compl`,
  `Papers.arxiv_2408_03432.Fig6Elem.identityC1`, `Papers.arxiv_2408_03432.Fig6Elem.identityC2`,
  `Papers.arxiv_2408_03432.Fig6Elem.not_condE1`, `Papers.arxiv_2408_03432.Fig6Elem.not_condE2`,
  `Papers.arxiv_2408_03432.Fig6Elem.sasakiMul_eq_inf`,
  `Papers.arxiv_2408_03432.Fig6Elem.sasakiImp_eq_compl_sup`,
  `Papers.arxiv_2408_03432.Fig6Elem.not_condA1_sasaki`,
  `Papers.arxiv_2408_03432.Fig6Elem.not_condA2_sasaki`: the 16-element Fano-plane `λ`-lattice
  of Figure 6 satisfying `(C1)` and `(C2)` while violating `(E1)`, `(E2)`, `(A1)`, and `(A2)`.
- `Papers.arxiv_2408_03432.Fig7Elem.instLambdaLattice`,
  `Papers.arxiv_2408_03432.Fig7Elem.instBoundedOrder`,
  `Papers.arxiv_2408_03432.Fig7Elem.instCompl`,
  `Papers.arxiv_2408_03432.Fig7Elem.sasakiMul_table`,
  `Papers.arxiv_2408_03432.Fig7Elem.sasakiImp_table`,
  `Papers.arxiv_2408_03432.Fig7Elem.isAdjointPair_sasaki`,
  `Papers.arxiv_2408_03432.Fig7Elem.condD1`, `Papers.arxiv_2408_03432.Fig7Elem.condD2`,
  `Papers.arxiv_2408_03432.Fig7Elem.not_identityC1`,
  `Papers.arxiv_2408_03432.Fig7Elem.not_identityC2`,
  `Papers.arxiv_2408_03432.Fig7Elem.finPow_isAdjointPair_sasaki`,
  `Papers.arxiv_2408_03432.Fig7Elem.finPow_not_lattice`: the 6-element non-lattice `λ`-lattice of
  Figure 7 and Example 3.9 and its finite direct powers `Fin (n + 1) → Fig7Elem`.

## Source correspondence

Corresponds to Section 3 concrete examples of `main.tex`
(`arXiv:2408.03432v1`):

- Figure 3 & Example 3.3 (lines 449–482, 579, 619–667): `Fig3Elem.instLambdaLattice`,
  `Fig3Elem.instBoundedOrder`, `Fig3Elem.instCompl`, `Fig3Elem.sup_not_monotone`,
  `Fig3Elem.not_lattice`, `Fig3Elem.condD1`, `Fig3Elem.condE1`, `Fig3Elem.condA1_sasaki`,
  `Fig3Elem.not_condA2_sasaki`, `Fig3Elem.no_compl_condD2_and_condE2`.
- Figure 4 (lines 519–578): `Fig4Elem.instPartialOrder`, `Fig4Elem.instBoundedOrder`,
  `Fig4Elem.instCompl`, `Fig4Elem.instLambdaLattice`, `Fig4Elem.compl_antitone`,
  `Fig4Elem.compl_involutive`, `Fig4Elem.not_isAdjointPair_sasaki_of_order`.
- Figure 5, Example 3.4, & Remark 3.5 (lines 671–754):
  `Fig5Elem.instLambdaLattice`, `Fig5Elem.instBoundedOrder`, `Fig5Elem.instCompl`,
  `Fig5Elem.condA2_sasaki`, `Fig5Elem.not_condA1_sasaki`, `Fig5Elem.not_identityC2`.
- Figure 6 Fano-plane `λ`-lattice (lines 803–886): `fanoThird`, `Fig6Elem.instLambdaLattice`,
  `Fig6Elem.instBoundedOrder`, `Fig6Elem.instCompl`, `Fig6Elem.compl_sup`, `Fig6Elem.compl_inf`,
  `Fig6Elem.sup_inf_compl`, `Fig6Elem.inf_sup_compl`, `Fig6Elem.identityC1`,
  `Fig6Elem.identityC2`, `Fig6Elem.not_condE1`, `Fig6Elem.not_condE2`,
  `Fig6Elem.sasakiMul_eq_inf`, `Fig6Elem.sasakiImp_eq_compl_sup`, `Fig6Elem.not_condA1_sasaki`,
  `Fig6Elem.not_condA2_sasaki`.
- Figure 7, Example 3.9, & direct powers (lines 892–968):
  `Fig7Elem.instLambdaLattice`, `Fig7Elem.instBoundedOrder`, `Fig7Elem.instCompl`,
  `Fig7Elem.sasakiMul_table`, `Fig7Elem.sasakiImp_table`, `Fig7Elem.isAdjointPair_sasaki`,
  `Fig7Elem.condD1`, `Fig7Elem.condD2`, `Fig7Elem.not_identityC1`, `Fig7Elem.not_identityC2`,
  `Fig7Elem.finPow_isAdjointPair_sasaki`, `Fig7Elem.finPow_not_lattice`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_03432

/-! ### Figure 3 & Example 3.3: 6-Element Non-Lattice `λ`-Lattice Satisfying `(A1)` Only -/

namespace Fig3Elem

/-- Explicit join table for `Fig3Elem` (`a ⊔ b = b ⊔ a = d`, `c ⊔ d = d ⊔ c = one`). -/
def sup : Fig3Elem → Fig3Elem → Fig3Elem
  | zero, y => y | x, zero => x
  | one, _ | _, one => one
  | a, a => a | b, b => b | c, c => c | d, d => d
  | a, b | b, a => d
  | c, d | d, c => one
  | a, c | c, a | b, c | c, b => c
  | a, d | d, a | b, d | d, b => d

/-- Explicit meet table for `Fig3Elem` (`a ⊓ b = b ⊓ a = zero`, `c ⊓ d = d ⊓ c = b`). -/
def inf : Fig3Elem → Fig3Elem → Fig3Elem
  | zero, _ | _, zero => zero
  | one, y => y | x, one => x
  | a, a => a | b, b => b | c, c => c | d, d => d
  | a, b | b, a => zero
  | c, d | d, c => b
  | a, c | c, a | a, d | d, a => a
  | b, c | c, b | b, d | d, b => b

/-- Explicit unary complement table for `Fig3Elem` (`0'=1, a'=1, b'=1, c'=d, d'=c, 1'=0`). -/
def complFn : Fig3Elem → Fig3Elem
  | zero => one | a => one | b => one | c => d | d => c | one => zero

/-- Join operation `⊔` of the 6-element `λ`-lattice in Figure 3 (`a ⊔ b = d`). -/
instance instMax : Max Fig3Elem := ⟨sup⟩
/-- Meet operation `⊓` of the 6-element `λ`-lattice in Figure 3 (`c ⊓ d = b`). -/
instance instMin : Min Fig3Elem := ⟨inf⟩

/-- The 6-element algebra `Fig3Elem` is a `LambdaLattice` with `a ⊔ b = d` and `c ⊓ d = b`. -/
instance instLambdaLattice : LambdaLattice Fig3Elem :=
  LambdaLattice.mkOfSupInf
    (fun x y ↦ by cases x <;> cases y <;> rfl)
    (fun x y ↦ by cases x <;> cases y <;> rfl)
    (fun x y z ↦ by cases x <;> cases y <;> cases z <;> rfl)
    (fun x y z ↦ by cases x <;> cases y <;> cases z <;> rfl)
    (fun x y ↦ by cases x <;> cases y <;> rfl)
    (fun x y ↦ by cases x <;> cases y <;> rfl)

/-- Decidable induced order on `Fig3Elem`. -/
instance instDecidableLE : DecidableRel (α := Fig3Elem) (· ≤ ·) :=
  fun x y ↦ inferInstanceAs (Decidable (x ⊔ y = y))

/-- Bounded order on `Fig3Elem` with `⊥ = zero` and `⊤ = one`. -/
instance instBoundedOrder : BoundedOrder Fig3Elem where
  top := one
  le_top x := by cases x <;> rfl
  bot := zero
  bot_le x := by cases x <;> rfl

/-- Unary operation `'` on `Fig3Elem` (`0'=1, a'=1, b'=1, c'=d, d'=c, 1'=0`) from Example 3.3. -/
instance instCompl : Compl Fig3Elem := ⟨complFn⟩

lemma bot_def : (⊥ : Fig3Elem) = zero := rfl
lemma top_def : (⊤ : Fig3Elem) = one := rfl
@[simp, grind =] lemma compl_zero : (zero : Fig3Elem)ᶜ = one := rfl
@[simp, grind =] lemma compl_a : (a : Fig3Elem)ᶜ = one := rfl
@[simp, grind =] lemma compl_b : (b : Fig3Elem)ᶜ = one := rfl
@[simp, grind =] lemma compl_c : (c : Fig3Elem)ᶜ = d := rfl
@[simp, grind =] lemma compl_d : (d : Fig3Elem)ᶜ = c := rfl
@[simp, grind =] lemma compl_one : (one : Fig3Elem)ᶜ = zero := rfl

/-- In `Fig3Elem`, `a ≤ c` holds. -/
theorem a_le_c : (a : Fig3Elem) ≤ c := rfl
/-- In `Fig3Elem`, `a ⊔ b = d`. -/
theorem a_sup_b : (a : Fig3Elem) ⊔ b = d := rfl
/-- In `Fig3Elem`, `c ⊔ b = c`. -/
theorem c_sup_b : (c : Fig3Elem) ⊔ b = c := rfl
/-- In `Fig3Elem`, `d` is not below `c`. -/
theorem not_d_le_c : ¬ ((d : Fig3Elem) ≤ c) := by decide

/-- Join on `Fig3Elem` is not monotone (`a ≤ c`, yet `a ⊔ b = d ≰ c = c ⊔ b`). -/
theorem sup_not_monotone : ¬ ∀ x y z : Fig3Elem, x ≤ y → x ⊔ z ≤ y ⊔ z :=
  fun h ↦ not_d_le_c (h a c b a_le_c)

/-- `d = a ⊔ b` is not the least upper bound of `{a, b}` in `Fig3Elem`. -/
theorem not_isLUB_sup : ¬ IsLUB {(a : Fig3Elem), b} (a ⊔ b) := by
  intro h
  have hc : c ∈ upperBounds {(a : Fig3Elem), b} := by
    intro x hx; rcases hx with rfl | rfl <;> decide
  exact not_d_le_c (h.2 hc)

/-- `Fig3Elem` cannot carry a `Lattice` structure compatible with its partial order. -/
theorem not_lattice (inst : Lattice Fig3Elem) :
    inst.toPartialOrder ≠ (inferInstance : PartialOrder Fig3Elem) := by
  intro h
  have hle : ∀ u v : Fig3Elem, @LE.le Fig3Elem inst.toLE u v ↔ u ≤ v := fun u v ↦ by rw [h]
  have hubc : @Max.max Fig3Elem inst.toMax a b ≤ c := (hle _ c).mp
    (@sup_le Fig3Elem inst.toSemilatticeSup a b c ((hle a c).mpr rfl) ((hle b c).mpr rfl))
  have hubd : @Max.max Fig3Elem inst.toMax a b ≤ d := (hle _ d).mp
    (@sup_le Fig3Elem inst.toSemilatticeSup a b d ((hle a d).mpr rfl) ((hle b d).mpr rfl))
  have haub : a ≤ @Max.max Fig3Elem inst.toMax a b :=
    (hle a _).mp (@le_sup_left Fig3Elem inst.toSemilatticeSup a b)
  have hbub : b ≤ @Max.max Fig3Elem inst.toMax a b :=
    (hle b _).mp (@le_sup_right Fig3Elem inst.toSemilatticeSup a b)
  generalize @Max.max Fig3Elem inst.toMax a b = u at hubc hubd haub hbub
  cases u
  · exact absurd haub (by decide)
  · exact absurd hbub (by decide)
  · exact absurd haub (by decide)
  · exact absurd hubd (by decide)
  · exact absurd hubc (by decide)
  · exact absurd hubc (by decide)

/-- `Fig3Elem` satisfies condition `(D1)`. -/
theorem condD1 : LambdaLattice.CondD1 Fig3Elem := by
  intro x y; cases x <;> cases y <;> decide

/-- `Fig3Elem` satisfies condition `(E1)`. -/
theorem condE1 : LambdaLattice.CondE1 Fig3Elem := by
  intro x y z hxy; cases x <;> cases y <;> cases z <;> revert hxy <;> decide

/-- The Sasaki operations `(S2)` on `Fig3Elem` satisfy condition `(A1)`. -/
theorem condA1_sasaki :
    CondA1 (LambdaLattice.sasakiMul (A := Fig3Elem)) LambdaLattice.sasakiImp := by
  intro x y z h; cases x <;> cases y <;> cases z <;> revert h <;> decide

/-- The Sasaki operations `(S2)` on `Fig3Elem` fail condition `(A2)`
(`0 ≤ c → 0`, `0 ⊙ c = b ≰ 0`). -/
theorem not_condA2_sasaki :
    ¬ CondA2 (LambdaLattice.sasakiMul (A := Fig3Elem)) LambdaLattice.sasakiImp := by
  intro h
  have h1 : (zero : Fig3Elem) ≤ LambdaLattice.sasakiImp c zero := by decide
  have h2 : ¬ (LambdaLattice.sasakiMul (zero : Fig3Elem) c ≤ zero) := by decide
  exact h2 (h zero c zero h1)

/-- No unary operation `'` on `Fig3Elem` can simultaneously satisfy `(D2)` and `(E2)`. -/
theorem no_compl_condD2_and_condE2 (compl : Fig3Elem → Fig3Elem) :
    ¬ (@LambdaLattice.CondD2 Fig3Elem _ ⟨compl⟩ ∧ @LambdaLattice.CondE2 Fig3Elem _ ⟨compl⟩) := by
  rintro ⟨hD2, hE2⟩
  have hc0 : (compl c ⊔ (c ⊓ zero)) ⊓ c ≤ c ⊓ zero := hD2 c zero
  have hcc : compl c ⊓ c ≤ zero := by
    have hcz : (c : Fig3Elem) ⊓ zero = zero := rfl
    have hsup : compl c ⊔ (zero : Fig3Elem) = compl c := LambdaLattice.sup_bot_eq (compl c)
    rwa [hcz, hsup] at hc0
  have hcompl_c : compl c = zero := by
    cases h : compl c <;> rw [h] at hcc <;> revert hcc <;> decide
  have had : (a : Fig3Elem) ≤ d := rfl
  have he : (a ⊔ compl c) ⊓ c ≤ (d ⊔ compl c) ⊓ c := hE2 a d c had
  rw [hcompl_c] at he
  have hle : (a : Fig3Elem) ≤ b := he
  revert hle; decide

end Fig3Elem

/-! ### Figure 4: 10-Element Bounded Poset with Involution Failing Adjointness -/

namespace Fig4Elem

/-- Boolean order relation of the 10-element poset of Figure 4. -/
def le : Fig4Elem → Fig4Elem → Bool
  | zero, _ | _, one => true
  | a, a | b, b | c, c | d, d => true
  | aCompl, aCompl | bCompl, bCompl | cCompl, cCompl | dCompl, dCompl => true
  | a, dCompl | a, cCompl | a, bCompl => true
  | b, dCompl | b, aCompl => true
  | c, dCompl | c, aCompl => true
  | d, cCompl | d, bCompl | d, aCompl => true
  | _, _ => false

/-- Involution `'` on `Fig4Elem` (`0 ↔ 1`, `x ↔ x'`). -/
def complFn : Fig4Elem → Fig4Elem
  | zero => one | a => aCompl | b => bCompl | c => cCompl | d => dCompl
  | aCompl => a | bCompl => b | cCompl => c | dCompl => d | one => zero

/-- The 10-element partial order of Figure 4. -/
instance instPartialOrder : PartialOrder Fig4Elem where
  le x y := le x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> revert hxy hyz <;> decide
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> revert hxy hyx <;> decide

/-- Decidability of `≤` on `Fig4Elem`. -/
instance instDecidableLE : DecidableRel (α := Fig4Elem) (· ≤ ·) :=
  fun x y ↦ inferInstanceAs (Decidable (le x y = true))

/-- Bounded order on `Fig4Elem` with `⊥ = zero` and `⊤ = one`. -/
instance instBoundedOrder : BoundedOrder Fig4Elem where
  top := one
  le_top x := by cases x <;> rfl
  bot := zero
  bot_le x := by cases x <;> rfl

/-- Antitone involution `'` on `Fig4Elem` (`0 ↔ 1`, `x ↔ x'`). -/
instance instCompl : Compl Fig4Elem := ⟨complFn⟩

lemma bot_def : (⊥ : Fig4Elem) = zero := rfl
lemma top_def : (⊤ : Fig4Elem) = one := rfl
@[simp, grind =] lemma compl_zero : (zero : Fig4Elem)ᶜ = one := rfl
@[simp, grind =] lemma compl_a : (a : Fig4Elem)ᶜ = aCompl := rfl
@[simp, grind =] lemma compl_b : (b : Fig4Elem)ᶜ = bCompl := rfl
@[simp, grind =] lemma compl_c : (c : Fig4Elem)ᶜ = cCompl := rfl
@[simp, grind =] lemma compl_d : (d : Fig4Elem)ᶜ = dCompl := rfl
@[simp, grind =] lemma compl_aCompl : (aCompl : Fig4Elem)ᶜ = a := rfl
@[simp, grind =] lemma compl_bCompl : (bCompl : Fig4Elem)ᶜ = b := rfl
@[simp, grind =] lemma compl_cCompl : (cCompl : Fig4Elem)ᶜ = c := rfl
@[simp, grind =] lemma compl_dCompl : (dCompl : Fig4Elem)ᶜ = d := rfl
@[simp, grind =] lemma compl_one : (one : Fig4Elem)ᶜ = zero := rfl

/-- The unary operation `ᶜ` on `Fig4Elem` is an involution (`xᶜᶜ = x`). -/
theorem compl_involutive : Function.Involutive (Compl.compl : Fig4Elem → Fig4Elem) := by
  intro x; cases x <;> rfl

/-- The unary operation `ᶜ` on `Fig4Elem` is antitone (`x ≤ y → yᶜ ≤ xᶜ`). -/
theorem compl_antitone : Antitone (Compl.compl : Fig4Elem → Fig4Elem) := by
  intro x y hxy; cases x <;> cases y <;> revert hxy <;> decide

/-- Symmetric upper-cone witness for incomparable pairs in `Fig4Elem`. -/
def upperWitness : Fig4Elem → Fig4Elem → Fig4Elem
  | a, b | b, a | a, c | c, a | b, c | c, b => dCompl
  | a, d | d, a => cCompl
  | b, d | d, b | c, d | d, c => aCompl
  | _, _ => one

/-- Symmetric lower-cone witness for incomparable pairs in `Fig4Elem`. -/
def lowerWitness : Fig4Elem → Fig4Elem → Fig4Elem
  | dCompl, cCompl | cCompl, dCompl | dCompl, bCompl | bCompl, dCompl => a
  | cCompl, bCompl | bCompl, cCompl => a
  | dCompl, aCompl | aCompl, dCompl => b
  | cCompl, aCompl | aCompl, cCompl | bCompl, aCompl | aCompl, bCompl => d
  | _, _ => zero

/-- A concrete `LambdaLattice` structure extending the partial order of `Fig4Elem`. -/
instance instLambdaLattice : LambdaLattice Fig4Elem :=
  LambdaLattice.ofPoset upperWitness lowerWitness
    (fun x y _ ↦ by cases x <;> cases y <;> rfl)
    (fun x y h ↦ by
      cases x <;> cases y <;>
        first | exact absurd (by decide) h.1 | exact absurd (by decide) h.2
              | exact ⟨by decide, by decide⟩)
    (fun x y _ ↦ by cases x <;> cases y <;> rfl)
    (fun x y h ↦ by
      cases x <;> cases y <;>
        first | exact absurd (by decide) h.1 | exact absurd (by decide) h.2
              | exact ⟨by decide, by decide⟩)

/-- In any `LambdaLattice` inducing `Fig4Elem`'s order, `x ⊔ xᶜ = one`. -/
theorem sup_compl_eq_top (inst : LambdaLattice Fig4Elem)
    (hord : inst.toPartialOrder = instPartialOrder) (x : Fig4Elem) :
    @Max.max Fig4Elem inst.toMax x xᶜ = one := by
  have h1 : x ≤ @Max.max Fig4Elem inst.toMax x xᶜ := by
    rw [← hord]; exact @LambdaLattice.le_sup_left Fig4Elem inst x xᶜ
  have h2 : xᶜ ≤ @Max.max Fig4Elem inst.toMax x xᶜ := by
    rw [← hord]; exact @LambdaLattice.le_sup_right Fig4Elem inst x xᶜ
  generalize @Max.max Fig4Elem inst.toMax x xᶜ = u at h1 h2
  cases x <;> cases u <;> revert h1 h2 <;> decide

/-- In any `LambdaLattice` inducing `Fig4Elem`'s order, `x ⊓ xᶜ = zero`. -/
theorem inf_compl_eq_bot (inst : LambdaLattice Fig4Elem)
    (hord : inst.toPartialOrder = instPartialOrder) (x : Fig4Elem) :
    @Min.min Fig4Elem inst.toMin x xᶜ = zero := by
  have h1 : @Min.min Fig4Elem inst.toMin x xᶜ ≤ x := by
    rw [← hord]; exact @LambdaLattice.inf_le_left Fig4Elem inst x xᶜ
  have h2 : @Min.min Fig4Elem inst.toMin x xᶜ ≤ xᶜ := by
    rw [← hord]; exact @LambdaLattice.inf_le_right Fig4Elem inst x xᶜ
  generalize @Min.min Fig4Elem inst.toMin x xᶜ = l at h1 h2
  cases x <;> cases l <;> revert h1 h2 <;> decide

/-- Regardless of how `⊔` and `⊓` are chosen on incomparable pairs of `Fig4Elem`, the Sasaki
operations `(S2)` never form an adjoint pair. -/
theorem not_isAdjointPair_sasaki_of_order (inst : LambdaLattice Fig4Elem)
    (hord : inst.toPartialOrder = instPartialOrder) :
    ¬ @IsAdjointPair Fig4Elem inst.toPreorder
      (@LambdaLattice.sasakiMul Fig4Elem inst _)
      (@LambdaLattice.sasakiImp Fig4Elem inst _) := by
  intro hadj
  cases inst
  dsimp only at hord
  subst hord
  rename_i toMax toMin sup_comm inf_comm sup_left_assoc inf_left_assoc
    sup_inf_self inf_sup_self le_iff_sup_eq
  let inst' : LambdaLattice Fig4Elem :=
    { toPartialOrder := instPartialOrder, toMax := toMax, toMin := toMin,
      sup_comm := sup_comm, inf_comm := inf_comm, sup_left_assoc := sup_left_assoc,
      inf_left_assoc := inf_left_assoc, sup_inf_self := sup_inf_self,
      inf_sup_self := inf_sup_self, le_iff_sup_eq := le_iff_sup_eq }
  have hinf_b : @Min.min Fig4Elem toMin aCompl b = b :=
    (@LambdaLattice.inf_eq_right Fig4Elem inst' aCompl b).mpr rfl
  have hinf_c : @Min.min Fig4Elem toMin aCompl c = c :=
    (@LambdaLattice.inf_eq_right Fig4Elem inst' aCompl c).mpr rfl
  have hinf_0 : @Min.min Fig4Elem toMin aCompl zero = zero :=
    (@LambdaLattice.inf_eq_right Fig4Elem inst' aCompl zero).mpr rfl
  have hsup_0 : @Max.max Fig4Elem toMax a zero = a :=
    (@LambdaLattice.sup_eq_left Fig4Elem inst' a zero).mpr rfl
  have hmul_le_b : @LambdaLattice.sasakiMul Fig4Elem inst' _ b aCompl ≤ b := by
    apply hadj.2 b aCompl b
    change b ≤ @Max.max Fig4Elem toMax aComplᶜ (@Min.min Fig4Elem toMin aCompl b)
    rw [compl_aCompl, hinf_b]
    exact @LambdaLattice.le_sup_right Fig4Elem inst' a b
  have hmul_le_c : @LambdaLattice.sasakiMul Fig4Elem inst' _ b aCompl ≤ c := by
    apply hadj.2 b aCompl c
    change b ≤ @Max.max Fig4Elem toMax aComplᶜ (@Min.min Fig4Elem toMin aCompl c)
    rw [compl_aCompl, hinf_c]
    have ha_ac : a ≤ @Max.max Fig4Elem toMax a c := @LambdaLattice.le_sup_left Fig4Elem inst' a c
    have hc_ac : c ≤ @Max.max Fig4Elem toMax a c := @LambdaLattice.le_sup_right Fig4Elem inst' a c
    generalize @Max.max Fig4Elem toMax a c = u at ha_ac hc_ac
    cases u <;> revert ha_ac hc_ac <;> decide
  have hmul_not_le_0 : ¬ (@LambdaLattice.sasakiMul Fig4Elem inst' _ b aCompl ≤ zero) := by
    intro h0
    have hb_le_a : b ≤ a := by
      have h := hadj.1 b aCompl zero h0
      change b ≤ @Max.max Fig4Elem toMax aComplᶜ (@Min.min Fig4Elem toMin aCompl zero) at h
      rwa [compl_aCompl, hinf_0, hsup_0] at h
    exact absurd hb_le_a (by decide)
  have hm_eq : @LambdaLattice.sasakiMul Fig4Elem inst' _ b aCompl =
      @Min.min Fig4Elem toMin (@Max.max Fig4Elem toMax b aComplᶜ) aCompl := rfl
  generalize @Min.min Fig4Elem toMin (@Max.max Fig4Elem toMax b aComplᶜ) aCompl = m at hm_eq
  rw [hm_eq] at hmul_le_b hmul_le_c hmul_not_le_0
  cases m <;> revert hmul_le_b hmul_le_c hmul_not_le_0 <;> decide

/-- The concrete `LambdaLattice` on `Fig4Elem` has non-adjoint Sasaki operations `(S2)`. -/
theorem not_isAdjointPair_sasaki :
    ¬ IsAdjointPair (LambdaLattice.sasakiMul (A := Fig4Elem)) LambdaLattice.sasakiImp :=
  not_isAdjointPair_sasaki_of_order instLambdaLattice rfl

end Fig4Elem

/-! ### Figure 5, Example 3.4, & Remark 3.5: Crown `λ`-Lattice -/

namespace Fig5Elem

/-- Explicit join table for `Fig5Elem` (`x ⊔ y ∈ B' \ {x', y'}` for distinct `x, y ∈ B`). -/
def sup : Fig5Elem → Fig5Elem → Fig5Elem
  | zero, y => y | x, zero => x
  | one, _ | _, one => one
  | a, a => a | b, b => b | c, c => c | d, d => d
  | aCompl, aCompl => aCompl | bCompl, bCompl => bCompl
  | cCompl, cCompl => cCompl | dCompl, dCompl => dCompl
  | a, b | b, a => cCompl
  | a, c | c, a | a, d | d, a => bCompl
  | b, c | c, b | b, d | d, b | c, d | d, c => aCompl
  | a, aCompl | aCompl, a | b, bCompl | bCompl, b => one
  | c, cCompl | cCompl, c | d, dCompl | dCompl, d => one
  | aCompl, bCompl | bCompl, aCompl | aCompl, cCompl | cCompl, aCompl => one
  | aCompl, dCompl | dCompl, aCompl | bCompl, cCompl | cCompl, bCompl => one
  | bCompl, dCompl | dCompl, bCompl | cCompl, dCompl | dCompl, cCompl => one
  | a, y => y | x, a => x
  | b, y => y | x, b => x
  | c, y => y | x, c => x
  | d, y => y | x, d => x

/-- Explicit meet table for `Fig5Elem` (`x' ⊓ y' = zero` for distinct `x, y ∈ B`). -/
def inf : Fig5Elem → Fig5Elem → Fig5Elem
  | zero, _ | _, zero => zero
  | one, y => y | x, one => x
  | a, a => a | b, b => b | c, c => c | d, d => d
  | aCompl, aCompl => aCompl | bCompl, bCompl => bCompl
  | cCompl, cCompl => cCompl | dCompl, dCompl => dCompl
  | a, bCompl | bCompl, a | a, cCompl | cCompl, a | a, dCompl | dCompl, a => a
  | b, aCompl | aCompl, b | b, cCompl | cCompl, b | b, dCompl | dCompl, b => b
  | c, aCompl | aCompl, c | c, bCompl | bCompl, c | c, dCompl | dCompl, c => c
  | d, aCompl | aCompl, d | d, bCompl | bCompl, d | d, cCompl | cCompl, d => d
  | _, _ => zero

/-- Involution `'` on `Fig5Elem` (`0 ↔ 1`, `x ↔ x'`). -/
def complFn : Fig5Elem → Fig5Elem
  | zero => one | a => aCompl | b => bCompl | c => cCompl | d => dCompl
  | aCompl => a | bCompl => b | cCompl => c | dCompl => d | one => zero

/-- Join operation `⊔` of the 10-element crown `λ`-lattice of Figure 5 and Example 3.4. -/
instance instMax : Max Fig5Elem := ⟨sup⟩
/-- Meet operation `⊓` of the 10-element crown `λ`-lattice of Figure 5 and Example 3.4. -/
instance instMin : Min Fig5Elem := ⟨inf⟩

/-- The 10-element crown algebra `Fig5Elem` forms a `LambdaLattice`. -/
instance instLambdaLattice : LambdaLattice Fig5Elem :=
  LambdaLattice.mkOfSupInf
    (fun x y ↦ by cases x <;> cases y <;> rfl)
    (fun x y ↦ by cases x <;> cases y <;> rfl)
    (fun x y z ↦ by cases x <;> cases y <;> cases z <;> rfl)
    (fun x y z ↦ by cases x <;> cases y <;> cases z <;> rfl)
    (fun x y ↦ by cases x <;> cases y <;> rfl)
    (fun x y ↦ by cases x <;> cases y <;> rfl)

/-- Decidable induced order on `Fig5Elem`. -/
instance instDecidableLE : DecidableRel (α := Fig5Elem) (· ≤ ·) :=
  fun x y ↦ inferInstanceAs (Decidable (x ⊔ y = y))

/-- Bounded order on `Fig5Elem` with `⊥ = zero` and `⊤ = one`. -/
instance instBoundedOrder : BoundedOrder Fig5Elem where
  top := one
  le_top x := by cases x <;> rfl
  bot := zero
  bot_le x := by cases x <;> rfl

/-- Antitone involution `'` on `Fig5Elem` (`0 ↔ 1`, `x ↔ x'`). -/
instance instCompl : Compl Fig5Elem := ⟨complFn⟩

lemma bot_def : (⊥ : Fig5Elem) = zero := rfl
lemma top_def : (⊤ : Fig5Elem) = one := rfl
@[simp, grind =] lemma compl_zero : (zero : Fig5Elem)ᶜ = one := rfl
@[simp, grind =] lemma compl_a : (a : Fig5Elem)ᶜ = aCompl := rfl
@[simp, grind =] lemma compl_b : (b : Fig5Elem)ᶜ = bCompl := rfl
@[simp, grind =] lemma compl_c : (c : Fig5Elem)ᶜ = cCompl := rfl
@[simp, grind =] lemma compl_d : (d : Fig5Elem)ᶜ = dCompl := rfl
@[simp, grind =] lemma compl_aCompl : (aCompl : Fig5Elem)ᶜ = a := rfl
@[simp, grind =] lemma compl_bCompl : (bCompl : Fig5Elem)ᶜ = b := rfl
@[simp, grind =] lemma compl_cCompl : (cCompl : Fig5Elem)ᶜ = c := rfl
@[simp, grind =] lemma compl_dCompl : (dCompl : Fig5Elem)ᶜ = d := rfl
@[simp, grind =] lemma compl_one : (one : Fig5Elem)ᶜ = zero := rfl

/-- `ᶜ` on `Fig5Elem` is an antitone involution and complementation. -/
theorem compl_involutive : Function.Involutive (Compl.compl : Fig5Elem → Fig5Elem) := by
  intro x; cases x <;> rfl

theorem compl_antitone : Antitone (Compl.compl : Fig5Elem → Fig5Elem) := by
  intro x y hxy; cases x <;> cases y <;> revert hxy <;> decide

theorem sup_compl_eq_top (x : Fig5Elem) : x ⊔ xᶜ = one := by cases x <;> rfl
theorem inf_compl_eq_bot (x : Fig5Elem) : x ⊓ xᶜ = zero := by cases x <;> rfl

/-- `Fig5Elem` is not a lattice (`a ≤ d'`, yet `a ⊔ b = c' ≰ d' = d' ⊔ b`). -/
theorem not_lattice (inst : Lattice Fig5Elem) :
    inst.toPartialOrder ≠ (inferInstance : PartialOrder Fig5Elem) := by
  intro h
  have hle : ∀ u v : Fig5Elem, @LE.le Fig5Elem inst.toLE u v ↔ u ≤ v := fun u v ↦ by rw [h]
  have hubc : @Max.max Fig5Elem inst.toMax a b ≤ cCompl := (hle _ cCompl).mp
    (@sup_le Fig5Elem inst.toSemilatticeSup a b cCompl ((hle a cCompl).mpr rfl)
      ((hle b cCompl).mpr rfl))
  have hubd : @Max.max Fig5Elem inst.toMax a b ≤ dCompl := (hle _ dCompl).mp
    (@sup_le Fig5Elem inst.toSemilatticeSup a b dCompl ((hle a dCompl).mpr rfl)
      ((hle b dCompl).mpr rfl))
  have ha : a ≤ @Max.max Fig5Elem inst.toMax a b :=
    (hle a _).mp (@le_sup_left Fig5Elem inst.toSemilatticeSup a b)
  have hb : b ≤ @Max.max Fig5Elem inst.toMax a b :=
    (hle b _).mp (@le_sup_right Fig5Elem inst.toSemilatticeSup a b)
  generalize @Max.max Fig5Elem inst.toMax a b = u at hubc hubd ha hb
  cases u <;> first
    | exact absurd ha (by decide)
    | exact absurd hb (by decide)
    | exact absurd hubc (by decide)
    | exact absurd hubd (by decide)

/-- Example 3.4: the Sasaki operations `(S2)` on `Fig5Elem` satisfy `(A2)`. -/
theorem condA2_sasaki :
    CondA2 (LambdaLattice.sasakiMul (A := Fig5Elem)) LambdaLattice.sasakiImp := by
  intro x y z h; cases x <;> cases y <;> cases z <;> revert h <;> decide

/-- Example 3.4: the Sasaki operations `(S2)` on `Fig5Elem` fail `(A1)`
(`a ⊙ c' = 0 ≤ 0`, yet `a ≰ c = c' → 0`). -/
theorem not_condA1_sasaki :
    ¬ CondA1 (LambdaLattice.sasakiMul (A := Fig5Elem)) LambdaLattice.sasakiImp := by
  intro h
  have h1 : LambdaLattice.sasakiMul (a : Fig5Elem) cCompl ≤ zero := by decide
  have h2 : ¬ ((a : Fig5Elem) ≤ LambdaLattice.sasakiImp cCompl zero) := by decide
  exact h2 (h a cCompl zero h1)

/-- Remark 3.5: `Fig5Elem` fails identity `(C2)` at `(x, y) = (a', b)`. -/
theorem not_identityC2 : ¬ LambdaLattice.IdentityC2 Fig5Elem := by
  intro h
  have h1 := h aCompl b
  revert h1; decide

end Fig5Elem

/-! ### Figure 6: 16-Element Fano-Plane `λ`-Lattice Satisfying `(C1)` and `(C2)` -/

/-- The third point `F(x, y)` on the unique Fano line `{x, y, F(x, y)}` through distinct points
`x, y : FanoPoint` of Figure 6 (`{a,b,c}, {a,d,f}, {a,e,g}, {b,d,g}, {b,e,f}, {c,d,e}, {c,f,g}`),
and `x` when `x = y`. -/
def fanoThird : FanoPoint → FanoPoint → FanoPoint
  | .a, .a => .a | .b, .b => .b | .c, .c => .c | .d, .d => .d
  | .e, .e => .e | .f, .f => .f | .g, .g => .g
  | .a, .b | .b, .a => .c | .a, .c | .c, .a => .b | .b, .c | .c, .b => .a
  | .a, .d | .d, .a => .f | .a, .f | .f, .a => .d | .d, .f | .f, .d => .a
  | .a, .e | .e, .a => .g | .a, .g | .g, .a => .e | .e, .g | .g, .e => .a
  | .b, .d | .d, .b => .g | .b, .g | .g, .b => .d | .d, .g | .g, .d => .b
  | .b, .e | .e, .b => .f | .b, .f | .f, .b => .e | .e, .f | .f, .e => .b
  | .c, .d | .d, .c => .e | .c, .e | .e, .c => .d | .d, .e | .e, .d => .c
  | .c, .f | .f, .c => .g | .c, .g | .g, .c => .f | .f, .g | .g, .f => .c

lemma fanoThird_comm (p q : FanoPoint) : fanoThird p q = fanoThird q p := by
  cases p <;> cases q <;> rfl

lemma fanoThird_self (p : FanoPoint) : fanoThird p p = p := by
  cases p <;> rfl

lemma fanoThird_ne_left {p q : FanoPoint} (h : p ≠ q) : fanoThird p q ≠ p := by
  cases p <;> cases q <;> revert h <;> decide

lemma fanoThird_ne_right {p q : FanoPoint} (h : p ≠ q) : fanoThird p q ≠ q := by
  cases p <;> cases q <;> revert h <;> decide

lemma fanoThird_left_third {p q : FanoPoint} (h : p ≠ q) : fanoThird p (fanoThird p q) = q := by
  cases p <;> cases q <;> revert h <;> decide

namespace Fig6Elem

/-- Boolean order relation of the 16-element Fano-plane poset of Figure 6. -/
def le : Fig6Elem → Fig6Elem → Bool
  | bot, _ | _, top => true
  | pt p, pt q => decide (p = q)
  | co p, co q => decide (p = q)
  | pt p, co q => decide (p ≠ q)
  | _, _ => false

/-- Join operation table for `Fig6Elem` (`pt p ⊔ pt q = co (fanoThird p q)` for `p ≠ q`). -/
def sup : Fig6Elem → Fig6Elem → Fig6Elem
  | bot, y => y | x, bot => x
  | top, _ | _, top => top
  | pt p, pt q => if p = q then pt p else co (fanoThird p q)
  | pt p, co q => if p = q then top else co q
  | co q, pt p => if p = q then top else co q
  | co p, co q => if p = q then co p else top

/-- Meet operation table for `Fig6Elem` (`co p ⊓ co q = pt (fanoThird p q)` for `p ≠ q`). -/
def inf : Fig6Elem → Fig6Elem → Fig6Elem
  | bot, _ | _, bot => bot
  | top, y => y | x, top => x
  | pt p, pt q => if p = q then pt p else bot
  | pt p, co q => if p = q then bot else pt p
  | co q, pt p => if p = q then bot else pt p
  | co p, co q => if p = q then co p else pt (fanoThird p q)

/-- Involution `'` on `Fig6Elem` (`bot ↔ top`, `pt p ↔ co p`). -/
def complFn : Fig6Elem → Fig6Elem
  | bot => top | pt p => co p | co p => pt p | top => bot

/-- Join operation `⊔` of the 16-element Fano-plane `λ`-lattice of Figure 6. -/
instance instMax : Max Fig6Elem := ⟨sup⟩
/-- Meet operation `⊓` of the 16-element Fano-plane `λ`-lattice of Figure 6. -/
instance instMin : Min Fig6Elem := ⟨inf⟩

lemma sup_comm_aux (x y : Fig6Elem) : sup x y = sup y x := by
  cases x with
  | bot | top => cases y <;> rfl
  | pt p =>
    cases y with
    | bot | top => rfl
    | pt q =>
      simp only [sup]
      by_cases h : p = q
      · subst h; simp
      · have h' : q ≠ p := Ne.symm h
        simp [h, h', fanoThird_comm]
    | co q => rfl
  | co p =>
    cases y with
    | bot | top | pt q => rfl
    | co q =>
      simp only [sup]
      by_cases h : p = q
      · subst h; simp
      · have h' : q ≠ p := Ne.symm h
        simp [h, h']

lemma inf_comm_aux (x y : Fig6Elem) : inf x y = inf y x := by
  cases x with
  | bot | top => cases y <;> rfl
  | pt p =>
    cases y with
    | bot | top => rfl
    | pt q =>
      simp only [inf]
      by_cases h : p = q
      · subst h; simp
      · have h' : q ≠ p := Ne.symm h
        simp [h, h']
    | co q => rfl
  | co p =>
    cases y with
    | bot | top | pt q => rfl
    | co q =>
      simp only [inf]
      by_cases h : p = q
      · subst h; simp
      · have h' : q ≠ p := Ne.symm h
        simp [h, h', fanoThird_comm]

lemma le_trans_aux {x y z : Fig6Elem} (hxy : le x y = true) (hyz : le y z = true) :
    le x z = true := by
  cases x <;> cases y <;> cases z <;> simp_all [le]

lemma le_sup_left_aux (x y : Fig6Elem) : le x (sup x y) = true := by
  cases x with
  | bot | top => cases y <;> simp [le, sup]
  | pt p =>
    cases y with
    | bot | top => simp [le, sup]
    | pt q =>
      simp only [sup]
      split_ifs with h
      · simp [le]
      · simp only [le, decide_eq_true_eq]; exact (fanoThird_ne_left h).symm
    | co q =>
      simp only [sup]
      split_ifs with h <;> simp [le, h]
  | co p =>
    cases y with
    | bot | top => simp [le, sup]
    | pt q =>
      simp only [sup]
      split_ifs with h <;> simp [le]
    | co q =>
      simp only [sup]
      split_ifs with h <;> simp [le]

lemma inf_le_left_aux (x y : Fig6Elem) : le (inf x y) x = true := by
  cases x with
  | bot | top => cases y <;> simp [le, inf]
  | pt p =>
    cases y with
    | bot | top => simp [le, inf]
    | pt q =>
      simp only [inf]
      split_ifs with h <;> simp [le]
    | co q =>
      simp only [inf]
      split_ifs with h <;> simp [le]
  | co p =>
    cases y with
    | bot | top => simp [le, inf]
    | pt q =>
      simp only [inf]
      split_ifs with h <;> simp [le, h]
    | co q =>
      simp only [inf]
      split_ifs with h
      · simp [le]
      · exact decide_eq_true (fanoThird_ne_left h)

lemma sup_of_le_aux {x y : Fig6Elem} (h : le x y = true) : sup x y = y := by
  cases x <;> cases y <;> simp_all [le, sup]

lemma inf_of_le_aux {x y : Fig6Elem} (h : le x y = true) : inf x y = x := by
  cases x <;> cases y <;> simp_all [le, inf]

/-- The 16-element Fano-plane algebra `Fig6Elem` forms a `LambdaLattice`. -/
instance instLambdaLattice : LambdaLattice Fig6Elem :=
  LambdaLattice.mkOfSupInf
    sup_comm_aux
    inf_comm_aux
    (fun x y z ↦ sup_of_le_aux (le_trans_aux (le_sup_left_aux x y) (le_sup_left_aux (sup x y) z)))
    (fun x y z ↦ by
      change inf x (inf (inf x y) z) = inf (inf x y) z
      rw [inf_comm_aux x]
      exact inf_of_le_aux (le_trans_aux (inf_le_left_aux (inf x y) z) (inf_le_left_aux x y)))
    (fun x y ↦ by
      change sup x (inf x y) = x
      rw [sup_comm_aux]
      exact sup_of_le_aux (inf_le_left_aux x y))
    (fun x y ↦ inf_of_le_aux (le_sup_left_aux x y))

/-- Decidable induced order on `Fig6Elem`. -/
instance instDecidableLE : DecidableRel (α := Fig6Elem) (· ≤ ·) :=
  fun x y ↦ inferInstanceAs (Decidable (x ⊔ y = y))

/-- Bounded order on `Fig6Elem` with `⊥ = bot` and `⊤ = top`. -/
instance instBoundedOrder : BoundedOrder Fig6Elem where
  top := top
  le_top x := by cases x <;> rfl
  bot := bot
  bot_le x := by cases x <;> rfl

/-- Antitone involution `'` on `Fig6Elem` (`bot ↔ top`, `pt p ↔ co p`). -/
instance instCompl : Compl Fig6Elem := ⟨complFn⟩

lemma bot_def : (⊥ : Fig6Elem) = bot := rfl
lemma top_def : (⊤ : Fig6Elem) = top := rfl
@[simp, grind =] lemma compl_bot : (bot : Fig6Elem)ᶜ = top := rfl
@[simp, grind =] lemma compl_pt (p : FanoPoint) : (pt p)ᶜ = co p := rfl
@[simp, grind =] lemma compl_co (p : FanoPoint) : (co p)ᶜ = pt p := rfl
@[simp, grind =] lemma compl_top : (top : Fig6Elem)ᶜ = bot := rfl

private lemma le_iff_aux (x y : Fig6Elem) : x ≤ y ↔ le x y = true := by
  change sup x y = y ↔ le x y = true
  refine ⟨fun h ↦ ?_, sup_of_le_aux⟩
  have h1 := le_sup_left_aux x y
  rwa [h] at h1

/-- `Fig6Elem` is not a lattice (`pt .a ≤ co .b`, yet `pt .a ⊔ pt .d = co .f ≰ co .b`). -/
theorem not_lattice (inst : Lattice Fig6Elem) :
    inst.toPartialOrder ≠ (inferInstance : PartialOrder Fig6Elem) := by
  intro h
  have hle : ∀ u v : Fig6Elem, @LE.le Fig6Elem inst.toLE u v ↔ u ≤ v := fun u v ↦ by rw [h]
  have hubf : @Max.max Fig6Elem inst.toMax (pt .a) (pt .d) ≤ co .f := (hle _ (co .f)).mp
    (@sup_le Fig6Elem inst.toSemilatticeSup (pt .a) (pt .d) (co .f)
      ((hle (pt .a) (co .f)).mpr rfl) ((hle (pt .d) (co .f)).mpr rfl))
  have hubb : @Max.max Fig6Elem inst.toMax (pt .a) (pt .d) ≤ co .b := (hle _ (co .b)).mp
    (@sup_le Fig6Elem inst.toSemilatticeSup (pt .a) (pt .d) (co .b)
      ((hle (pt .a) (co .b)).mpr rfl) ((hle (pt .d) (co .b)).mpr rfl))
  have ha : pt .a ≤ @Max.max Fig6Elem inst.toMax (pt .a) (pt .d) :=
    (hle (pt .a) _).mp (@le_sup_left Fig6Elem inst.toSemilatticeSup (pt .a) (pt .d))
  have hd : pt .d ≤ @Max.max Fig6Elem inst.toMax (pt .a) (pt .d) :=
    (hle (pt .d) _).mp (@le_sup_right Fig6Elem inst.toSemilatticeSup (pt .a) (pt .d))
  generalize @Max.max Fig6Elem inst.toMax (pt .a) (pt .d) = u at hubf hubb ha hd
  cases u with
  | bot => exact absurd ha (by decide)
  | top => exact absurd hubf (by decide)
  | pt p => cases p <;> first | exact absurd ha (by decide) | exact absurd hd (by decide)
  | co p => cases p <;> first | exact absurd hubf (by decide) | exact absurd hubb (by decide)

/-- `ᶜ` on `Fig6Elem` is an antitone involution and complementation. -/
theorem compl_involutive : Function.Involutive (Compl.compl : Fig6Elem → Fig6Elem) := by
  intro x; cases x <;> rfl

theorem compl_antitone : Antitone (Compl.compl : Fig6Elem → Fig6Elem) := by
  intro x y hxy
  rw [le_iff_aux] at hxy ⊢
  cases x with
  | bot | top => cases y <;> simp_all [le]
  | pt p =>
    cases y with
    | bot | top => simp_all [le]
    | pt q | co q =>
      by_cases h : p = q <;> simp_all [le, Ne.symm]
  | co p =>
    cases y with
    | bot | top => simp_all [le]
    | pt q | co q =>
      by_cases h : p = q <;> simp_all [le]

theorem sup_compl_eq_top (x : Fig6Elem) : x ⊔ xᶜ = top := by
  cases x <;> simp [Max.max, sup]

theorem inf_compl_eq_bot (x : Fig6Elem) : x ⊓ xᶜ = bot := by
  cases x <;> simp [Min.min, inf]

/-- De Morgan law `(x ⊔ y)ᶜ = xᶜ ⊓ yᶜ` on `Fig6Elem`. -/
theorem compl_sup (x y : Fig6Elem) : (x ⊔ y)ᶜ = xᶜ ⊓ yᶜ := by
  cases x with
  | bot | top => cases y <;> simp [Max.max, Min.min, sup, inf]
  | pt p =>
    cases y with
    | bot | top => simp [Max.max, Min.min, sup, inf]
    | pt q =>
      simp only [Max.max, Min.min, sup, inf, compl_pt]
      split_ifs <;> rfl
    | co q =>
      simp only [Max.max, Min.min, sup, inf, compl_pt, compl_co]
      by_cases h : p = q
      · subst h; simp
      · have h' : q ≠ p := Ne.symm h
        simp [h, h']
  | co p =>
    cases y with
    | bot | top => simp [Max.max, Min.min, sup, inf]
    | pt q =>
      simp only [Max.max, Min.min, sup, inf, compl_pt, compl_co]
      by_cases h : p = q
      · subst h; simp
      · have h' : q ≠ p := Ne.symm h
        simp [h, h']
    | co q =>
      simp only [Max.max, Min.min, sup, inf, compl_co]
      split_ifs <;> rfl

/-- De Morgan law `(x ⊓ y)ᶜ = xᶜ ⊔ yᶜ` on `Fig6Elem`. -/
theorem compl_inf (x y : Fig6Elem) : (x ⊓ y)ᶜ = xᶜ ⊔ yᶜ := by
  have h := congrArg Compl.compl (compl_sup xᶜ yᶜ)
  simpa [compl_involutive _] using h.symm

/-- Identity `(1)` of Figure 6: `(x ⊔ y) ⊓ yᶜ = x ⊓ yᶜ`. -/
theorem sup_inf_compl (x y : Fig6Elem) : (x ⊔ y) ⊓ yᶜ = x ⊓ yᶜ := by
  cases x with
  | bot | top => cases y <;> simp [Max.max, Min.min, sup, inf]
  | pt p =>
    cases y with
    | bot | top => simp [Max.max, Min.min, sup, inf]
    | pt q =>
      change inf (sup (pt p) (pt q)) (co q) = inf (pt p) (co q)
      simp only [sup, inf]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hfq : fanoThird p q ≠ q := fanoThird_ne_right hpq
        have h3 : fanoThird (fanoThird p q) q = p := by
          rw [fanoThird_comm _ q, fanoThird_comm p q]; exact fanoThird_left_third (Ne.symm hpq)
        simp [hpq, hfq, h3]
    | co q =>
      change inf (sup (pt p) (co q)) (pt q) = inf (pt p) (pt q)
      simp only [sup, inf]
      by_cases hpq : p = q
      · subst hpq; simp
      · simp [hpq]
  | co p =>
    cases y with
    | bot | top => simp [Max.max, Min.min, sup, inf]
    | pt q =>
      change inf (sup (co p) (pt q)) (co q) = inf (co p) (co q)
      simp only [sup, inf]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hqp : q ≠ p := Ne.symm hpq
        simp [hpq, hqp]
    | co q =>
      change inf (sup (co p) (co q)) (pt q) = inf (co p) (pt q)
      simp only [sup, inf]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hqp : q ≠ p := Ne.symm hpq
        simp [hpq, hqp]

/-- Dual identity `(2)` of Figure 6: `(x ⊓ y) ⊔ yᶜ = x ⊔ yᶜ`. -/
theorem inf_sup_compl (x y : Fig6Elem) : (x ⊓ y) ⊔ yᶜ = x ⊔ yᶜ := by
  apply compl_involutive.injective
  rw [compl_sup, compl_inf, compl_sup]
  exact sup_inf_compl xᶜ yᶜ

/-- `Fig6Elem` satisfies identity `(C1)`. -/
theorem identityC1 : LambdaLattice.IdentityC1 Fig6Elem := by
  intro x y
  have h := sup_inf_compl x yᶜ
  rw [compl_involutive] at h
  rw [h, LambdaLattice.sup_comm yᶜ (x ⊓ y), inf_sup_compl x y]

/-- `Fig6Elem` satisfies identity `(C2)`. -/
theorem identityC2 : LambdaLattice.IdentityC2 Fig6Elem := by
  intro x y
  have h1 := inf_sup_compl y x
  rw [LambdaLattice.inf_comm y x, LambdaLattice.sup_comm _ xᶜ] at h1
  have h2 := sup_inf_compl y xᶜ
  rw [compl_involutive] at h2
  rw [h1, h2, LambdaLattice.inf_comm]

/-- `Fig6Elem` fails condition `(E1)` at `(x, y, z) = (pt .a, co .b, co .d)`. -/
theorem not_condE1 : ¬ LambdaLattice.CondE1 Fig6Elem := by
  intro h
  have h1 : (pt .a : Fig6Elem) ≤ co .b := by decide
  have h2 := h (pt .a) (co .b) (co .d) h1
  revert h2; decide

/-- `Fig6Elem` fails condition `(E2)` at `(x, y, z) = (pt .b, co .a, co .d)`. -/
theorem not_condE2 : ¬ LambdaLattice.CondE2 Fig6Elem := by
  intro h
  have h1 : (pt .b : Fig6Elem) ≤ co .a := by decide
  have h2 := h (pt .b) (co .a) (co .d) h1
  revert h2; decide

/-- On `Fig6Elem`, the Sasaki product `(S2)` collapses to meet `x ⊓ y`. -/
theorem sasakiMul_eq_inf (x y : Fig6Elem) : LambdaLattice.sasakiMul x y = x ⊓ y := by
  have h := sup_inf_compl x yᶜ
  rwa [compl_involutive] at h

/-- On `Fig6Elem`, the Sasaki implication `(S2)` collapses to `xᶜ ⊔ y`. -/
theorem sasakiImp_eq_compl_sup (x y : Fig6Elem) : LambdaLattice.sasakiImp x y = xᶜ ⊔ y := by
  have h := inf_sup_compl y x
  rw [LambdaLattice.inf_comm y x, LambdaLattice.sup_comm _ xᶜ, LambdaLattice.sup_comm y xᶜ] at h
  exact h

/-- The Sasaki operations `(S2)` on `Fig6Elem` fail condition `(A1)`. -/
theorem not_condA1_sasaki :
    ¬ CondA1 (LambdaLattice.sasakiMul (A := Fig6Elem)) LambdaLattice.sasakiImp := by
  intro h
  have h1 : LambdaLattice.sasakiMul (co .a : Fig6Elem) (co .b) ≤ co .d := by decide
  have h2 : ¬ ((co .a : Fig6Elem) ≤ LambdaLattice.sasakiImp (co .b) (co .d)) := by decide
  exact h2 (h (co .a) (co .b) (co .d) h1)

/-- The Sasaki operations `(S2)` on `Fig6Elem` fail condition `(A2)`. -/
theorem not_condA2_sasaki :
    ¬ CondA2 (LambdaLattice.sasakiMul (A := Fig6Elem)) LambdaLattice.sasakiImp := by
  intro h
  have h1 : (pt .d : Fig6Elem) ≤ LambdaLattice.sasakiImp (co .a) (pt .b) := by decide
  have h2 : ¬ (LambdaLattice.sasakiMul (pt .d : Fig6Elem) (co .a) ≤ pt .b) := by decide
  exact h2 (h (pt .d) (co .a) (pt .b) h1)

end Fig6Elem

/-! ### Figure 7, Example 3.9, & Direct Powers: Non-Lattice Adjoint Models -/

namespace Fig7Elem

/-- Explicit join table for `Fig7Elem` (`a ⊔ b = b ⊔ a = one`, `c ⊔ d = d ⊔ c = one`). -/
def sup : Fig7Elem → Fig7Elem → Fig7Elem
  | zero, y => y | x, zero => x
  | one, _ | _, one => one
  | a, a => a | b, b => b | c, c => c | d, d => d
  | a, b | b, a | c, d | d, c => one
  | a, c | c, a | b, c | c, b => c
  | a, d | d, a | b, d | d, b => d

/-- Explicit meet table for `Fig7Elem` (`a ⊓ b = b ⊓ a = zero`, `c ⊓ d = d ⊓ c = zero`). -/
def inf : Fig7Elem → Fig7Elem → Fig7Elem
  | zero, _ | _, zero => zero
  | one, y => y | x, one => x
  | a, a => a | b, b => b | c, c => c | d, d => d
  | a, b | b, a | c, d | d, c => zero
  | a, c | c, a | a, d | d, a => a
  | b, c | c, b | b, d | d, b => b

/-- Involution `'` on `Fig7Elem` (`0 ↔ 1`, `a ↔ b`, `c ↔ d`). -/
def complFn : Fig7Elem → Fig7Elem
  | zero => one | a => b | b => a | c => d | d => c | one => zero

/-- Join operation `⊔` of the 6-element `λ`-lattice of Figure 7 (`a ⊔ b = 1`). -/
instance instMax : Max Fig7Elem := ⟨sup⟩
/-- Meet operation `⊓` of the 6-element `λ`-lattice of Figure 7 (`c ⊓ d = 0`). -/
instance instMin : Min Fig7Elem := ⟨inf⟩

/-- The 6-element algebra `Fig7Elem` is a `LambdaLattice` with `a ⊔ b = 1` and `c ⊓ d = 0`. -/
instance instLambdaLattice : LambdaLattice Fig7Elem :=
  LambdaLattice.mkOfSupInf
    (fun x y ↦ by cases x <;> cases y <;> rfl)
    (fun x y ↦ by cases x <;> cases y <;> rfl)
    (fun x y z ↦ by cases x <;> cases y <;> cases z <;> rfl)
    (fun x y z ↦ by cases x <;> cases y <;> cases z <;> rfl)
    (fun x y ↦ by cases x <;> cases y <;> rfl)
    (fun x y ↦ by cases x <;> cases y <;> rfl)

/-- Decidable induced order on `Fig7Elem`. -/
instance instDecidableLE : DecidableRel (α := Fig7Elem) (· ≤ ·) :=
  fun x y ↦ inferInstanceAs (Decidable (x ⊔ y = y))

/-- Bounded order on `Fig7Elem` with `⊥ = zero` and `⊤ = one`. -/
instance instBoundedOrder : BoundedOrder Fig7Elem where
  top := one
  le_top x := by cases x <;> rfl
  bot := zero
  bot_le x := by cases x <;> rfl

/-- Involutive complementation `'` on `Fig7Elem` (`0 ↔ 1`, `a ↔ b`, `c ↔ d`) from Example 3.9. -/
instance instCompl : Compl Fig7Elem := ⟨complFn⟩

lemma bot_def : (⊥ : Fig7Elem) = zero := rfl
lemma top_def : (⊤ : Fig7Elem) = one := rfl
@[simp, grind =] lemma compl_zero : (zero : Fig7Elem)ᶜ = one := rfl
@[simp, grind =] lemma compl_a : (a : Fig7Elem)ᶜ = b := rfl
@[simp, grind =] lemma compl_b : (b : Fig7Elem)ᶜ = a := rfl
@[simp, grind =] lemma compl_c : (c : Fig7Elem)ᶜ = d := rfl
@[simp, grind =] lemma compl_d : (d : Fig7Elem)ᶜ = c := rfl
@[simp, grind =] lemma compl_one : (one : Fig7Elem)ᶜ = zero := rfl

/-- `ᶜ` on `Fig7Elem` is an involution (`xᶜᶜ = x`) and complementation (`x ⊔ xᶜ = 1`,
`x ⊓ xᶜ = 0`). -/
theorem compl_involutive : Function.Involutive (Compl.compl : Fig7Elem → Fig7Elem) := by
  intro x; cases x <;> rfl

theorem sup_compl_eq_top (x : Fig7Elem) : x ⊔ xᶜ = one := by cases x <;> rfl
theorem inf_compl_eq_bot (x : Fig7Elem) : x ⊓ xᶜ = zero := by cases x <;> rfl

/-- `Fig7Elem` is not a lattice (`a ≤ c`, yet `a ⊔ b = 1 ≰ c = c ⊔ b`). -/
theorem not_lattice (inst : Lattice Fig7Elem) :
    inst.toPartialOrder ≠ (inferInstance : PartialOrder Fig7Elem) := by
  intro h
  have hle : ∀ u v : Fig7Elem, @LE.le Fig7Elem inst.toLE u v ↔ u ≤ v := fun u v ↦ by rw [h]
  have hubc : @Max.max Fig7Elem inst.toMax a b ≤ c := (hle _ c).mp
    (@sup_le Fig7Elem inst.toSemilatticeSup a b c ((hle a c).mpr rfl) ((hle b c).mpr rfl))
  have hubd : @Max.max Fig7Elem inst.toMax a b ≤ d := (hle _ d).mp
    (@sup_le Fig7Elem inst.toSemilatticeSup a b d ((hle a d).mpr rfl) ((hle b d).mpr rfl))
  have ha : a ≤ @Max.max Fig7Elem inst.toMax a b :=
    (hle a _).mp (@le_sup_left Fig7Elem inst.toSemilatticeSup a b)
  have hb : b ≤ @Max.max Fig7Elem inst.toMax a b :=
    (hle b _).mp (@le_sup_right Fig7Elem inst.toSemilatticeSup a b)
  generalize @Max.max Fig7Elem inst.toMax a b = u at hubc hubd ha hb
  cases u
  · exact absurd ha (by decide)
  · exact absurd hb (by decide)
  · exact absurd ha (by decide)
  · exact absurd hubd (by decide)
  · exact absurd hubc (by decide)
  · exact absurd hubc (by decide)

/-- The canonical element order `[0, a, b, c, d, 1]` used in the Example 3.9 operation tables. -/
def tableElems : List Fig7Elem := [zero, a, b, c, d, one]

/-- Exact 6×6 operation table for `LambdaLattice.sasakiMul` (`⊙`) on `Fig7Elem` (Example 3.9). -/
theorem sasakiMul_table :
    tableElems.map (fun x ↦ tableElems.map (LambdaLattice.sasakiMul x)) =
      [[zero, zero, zero, zero, zero, zero],
       [zero, a,    zero, zero, zero, a],
       [zero, zero, b,    zero, zero, b],
       [zero, a,    b,    c,    zero, c],
       [zero, a,    b,    zero, d,    d],
       [zero, a,    b,    c,    d,    one]] := by
  decide

/-- Exact 6×6 operation table for `LambdaLattice.sasakiImp` (`→`) on `Fig7Elem` (Example 3.9). -/
theorem sasakiImp_table :
    tableElems.map (fun x ↦ tableElems.map (LambdaLattice.sasakiImp x)) =
      [[one,  one,  one,  one,  one,  one],
       [b,    one,  b,    one,  one,  one],
       [a,    a,    one,  one,  one,  one],
       [d,    d,    d,    one,  d,    one],
       [c,    c,    c,    c,    one,  one],
       [zero, a,    b,    c,    d,    one]] := by
  decide

/-- Example 3.9: the Sasaki operations `(S2)` on `Fig7Elem` form an adjoint
pair. -/
theorem isAdjointPair_sasaki :
    IsAdjointPair (LambdaLattice.sasakiMul (A := Fig7Elem)) LambdaLattice.sasakiImp := by
  refine ⟨fun x y z h ↦ ?_, fun x y z h ↦ ?_⟩ <;>
    cases x <;> cases y <;> cases z <;> revert h <;> decide

/-- `Fig7Elem` satisfies condition `(D1)`. -/
theorem condD1 : LambdaLattice.CondD1 Fig7Elem := by
  intro x y; cases x <;> cases y <;> decide

/-- `Fig7Elem` satisfies condition `(D2)`. -/
theorem condD2 : LambdaLattice.CondD2 Fig7Elem := by
  intro x y; cases x <;> cases y <;> decide

/-- `Fig7Elem` fails identity `(C1)` at `(x, y) = (c, a)`. -/
theorem not_identityC1 : ¬ LambdaLattice.IdentityC1 Fig7Elem := by
  intro h; have h1 := h c a; revert h1; decide

/-- `Fig7Elem` fails identity `(C2)` at `(x, y) = (c, a)`. -/
theorem not_identityC2 : ¬ LambdaLattice.IdentityC2 Fig7Elem := by
  intro h; have h1 := h c a; revert h1; decide

/-- Any indexed direct product of `λ`-lattices with unary operations whose Sasaki operations
`(S2)` form adjoint pairs again has adjoint Sasaki operations `(S2)`. -/
theorem pi_isAdjointPair_sasaki {ι : Type*} {A : ι → Type*}
    [∀ i, LambdaLattice (A i)] [∀ i, Compl (A i)]
    (hadj : ∀ i : ι, IsAdjointPair
      (LambdaLattice.sasakiMul (A := A i)) LambdaLattice.sasakiImp) :
    IsAdjointPair (LambdaLattice.sasakiMul (A := ∀ i, A i)) LambdaLattice.sasakiImp := by
  rw [isAdjointPair_iff_le_iff]
  intro x y z
  rw [Pi.le_def, Pi.le_def]
  exact forall_congr' fun i ↦ (isAdjointPair_iff_le_iff.mp (hadj i)) (x i) (y i) (z i)

/-- For every `n : ℕ`, the direct power `Fin (n + 1) → Fig7Elem` has adjoint Sasaki operations
`(S2)`. -/
theorem finPow_isAdjointPair_sasaki (n : ℕ) :
    IsAdjointPair (LambdaLattice.sasakiMul (A := Fin (n + 1) → Fig7Elem))
      LambdaLattice.sasakiImp :=
  pi_isAdjointPair_sasaki fun _ ↦ isAdjointPair_sasaki

/-- For every `n : ℕ`, the direct power `Fin (n + 1) → Fig7Elem` is not a lattice. -/
theorem finPow_not_lattice (n : ℕ) (inst : Lattice (Fin (n + 1) → Fig7Elem)) :
    inst.toPartialOrder ≠ (inferInstance : PartialOrder (Fin (n + 1) → Fig7Elem)) := by
  intro h
  have hle : ∀ u v : Fin (n + 1) → Fig7Elem,
      @LE.le (Fin (n + 1) → Fig7Elem) inst.toLE u v ↔ u ≤ v := fun u v ↦ by rw [h]
  let i0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let fa : Fin (n + 1) → Fig7Elem := fun _ ↦ a
  let fb : Fin (n + 1) → Fig7Elem := fun _ ↦ b
  let fc : Fin (n + 1) → Fig7Elem := fun _ ↦ c
  let fd : Fin (n + 1) → Fig7Elem := fun _ ↦ d
  have hubc : @Max.max (Fin (n + 1) → Fig7Elem) inst.toMax fa fb ≤ fc := (hle _ fc).mp
    (@sup_le (Fin (n + 1) → Fig7Elem) inst.toSemilatticeSup fa fb fc
      ((hle fa fc).mpr fun _ ↦ rfl) ((hle fb fc).mpr fun _ ↦ rfl))
  have hubd : @Max.max (Fin (n + 1) → Fig7Elem) inst.toMax fa fb ≤ fd := (hle _ fd).mp
    (@sup_le (Fin (n + 1) → Fig7Elem) inst.toSemilatticeSup fa fb fd
      ((hle fa fd).mpr fun _ ↦ rfl) ((hle fb fd).mpr fun _ ↦ rfl))
  have ha : fa ≤ @Max.max (Fin (n + 1) → Fig7Elem) inst.toMax fa fb :=
    (hle fa _).mp (@le_sup_left (Fin (n + 1) → Fig7Elem) inst.toSemilatticeSup fa fb)
  have hb : fb ≤ @Max.max (Fin (n + 1) → Fig7Elem) inst.toMax fa fb :=
    (hle fb _).mp (@le_sup_right (Fin (n + 1) → Fig7Elem) inst.toSemilatticeSup fa fb)
  have hubc0 : (@Max.max (Fin (n + 1) → Fig7Elem) inst.toMax fa fb) i0 ≤ c := hubc i0
  have hubd0 : (@Max.max (Fin (n + 1) → Fig7Elem) inst.toMax fa fb) i0 ≤ d := hubd i0
  have ha0 : a ≤ (@Max.max (Fin (n + 1) → Fig7Elem) inst.toMax fa fb) i0 := ha i0
  have hb0 : b ≤ (@Max.max (Fin (n + 1) → Fig7Elem) inst.toMax fa fb) i0 := hb i0
  obtain ⟨u0, hu0⟩ :
      ∃ u0 : Fig7Elem, (@Max.max (Fin (n + 1) → Fig7Elem) inst.toMax fa fb) i0 = u0 := ⟨_, rfl⟩
  rw [hu0] at hubc0 hubd0 ha0 hb0
  cases u0
  · exact absurd ha0 (by decide)
  · exact absurd hb0 (by decide)
  · exact absurd ha0 (by decide)
  · exact absurd hubd0 (by decide)
  · exact absurd hubc0 (by decide)
  · exact absurd hubc0 (by decide)

end Fig7Elem

end Papers.arxiv_2408_03432
