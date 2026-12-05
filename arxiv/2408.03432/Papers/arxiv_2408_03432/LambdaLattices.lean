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
import Mathlib.Tactic.TFAE

/-!
# General Theory of Sasaki Operations on `λ`-Lattices

This module formalizes the general order-theoretic and universal-algebraic theory of Section 3
(*$\lambda$-lattices*) of Chajda and Länger, *Algebras and varieties where Sasaki operations form
an adjoint pair* (`arXiv:2408.03432v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_03432.LambdaLattice.IdentityC1.condD1`,
  `Papers.arxiv_2408_03432.LambdaLattice.IdentityC2.condD2`,
  `Papers.arxiv_2408_03432.LambdaLattice.CondE1.condF1`,
  `Papers.arxiv_2408_03432.LambdaLattice.CondE2.condF2`: structural implications among
  conditions `(C1)`–`(F2)`.
- `Papers.arxiv_2408_03432.LambdaLattice.sup_compl_eq_top_of_condA1`,
  `Papers.arxiv_2408_03432.LambdaLattice.inf_compl_eq_bot_of_condA2`,
  `Papers.arxiv_2408_03432.LambdaLattice.sup_compl_and_inf_compl_of_isAdjointPair`,
  `Papers.arxiv_2408_03432.LambdaLattice.isCompl_of_isAdjointPair_sasaki`: complement identities
  forced by `(A1)`, `(A2)`, and Sasaki adjointness on `λ`-lattices with bounds.
- `Papers.arxiv_2408_03432.LambdaLattice.toLatticeOfMonotone`,
  `Papers.arxiv_2408_03432.LambdaLattice.exists_lattice_iff_monotone`,
  `Papers.arxiv_2408_03432.LambdaLattice.monotone_prod_of_monotone_left`,
  `Papers.arxiv_2408_03432.LambdaLattice.monotone_prod_iff_monotone_left`: characterization of
  when a `λ`-lattice is a lattice via monotonicity of `⊔` and `⊓` with respect to the induced
  order.
- `Papers.arxiv_2408_03432.LambdaLattice.condA1_sasaki_of_condD1_condF1`,
  `Papers.arxiv_2408_03432.LambdaLattice.condA2_sasaki_of_condD2_condF2`,
  `Papers.arxiv_2408_03432.LambdaLattice.isAdjointPair_sasaki_of_condD_condF`: sufficient
  conditions `(D1)`+`(F1)` and `(D2)`+`(F2)` for `(A1)` and `(A2)`.
- `Papers.arxiv_2408_03432.LambdaLattice.tfae_isAdjointPair_sasaki`,
  `Papers.arxiv_2408_03432.LambdaLattice.isAdjointPair_iff_condE1_condE2`,
  `Papers.arxiv_2408_03432.LambdaLattice.isAdjointPair_iff_condF1_condF2`: equivalence of
  Sasaki adjointness, `(E1) ∧ (E2)`, and `(F1) ∧ (F2)` under `(D1)` and `(D2)`.
- `Papers.arxiv_2408_03432.LambdaLattice.monotone_prod_of_surjective_compl`,
  `Papers.arxiv_2408_03432.LambdaLattice.exists_lattice_of_surjective_compl`: lattice collapse
  for `λ`-lattices with surjective unary operation satisfying `(C1)`, `(C2)`, and Sasaki
  adjointness.
- `Papers.arxiv_2408_03432.LambdaLattice.condA1_sasaki_prod`,
  `Papers.arxiv_2408_03432.LambdaLattice.condA2_sasaki_prod`,
  `Papers.arxiv_2408_03432.LambdaLattice.isAdjointPair_sasaki_prod`,
  `Papers.arxiv_2408_03432.LambdaLattice.condA1_sasaki_pi`,
  `Papers.arxiv_2408_03432.LambdaLattice.condA2_sasaki_pi`,
  `Papers.arxiv_2408_03432.LambdaLattice.isAdjointPair_sasaki_pi`,
  `Papers.arxiv_2408_03432.LambdaLattice.subtypeLambdaLattice`,
  `Papers.arxiv_2408_03432.LambdaLattice.subtypeCompl`,
  `Papers.arxiv_2408_03432.LambdaLattice.condA1_sasaki_subtype`,
  `Papers.arxiv_2408_03432.LambdaLattice.condA2_sasaki_subtype`,
  `Papers.arxiv_2408_03432.LambdaLattice.isAdjointPair_sasaki_subtype`: closure of `(A1)`,
  `(A2)`, and Sasaki adjointness under binary products, arbitrary indexed products, and
  subalgebras.

## Source correspondence

Corresponds to Section 3 of `main.tex` (`arXiv:2408.03432v1`):

- Implications `(C1) → (D1)`, `(C2) → (D2)`, `(E1) → (F1)`, `(E2) → (F2)` (lines 483–493,
  581–592): `IdentityC1.condD1`, `IdentityC2.condD2`, `CondE1.condF1`, `CondE2.condF2`.
- `\label{lem2}`: `sup_compl_eq_top_of_condA1`, `inf_compl_eq_bot_of_condA2`,
  `sup_compl_and_inf_compl_of_isAdjointPair`, `isCompl_of_isAdjointPair_sasaki`.
- Theorem 2.14 of `[CL11]` (cited at lines 579 and 798): `toLatticeOfMonotone`,
  `exists_lattice_iff_monotone`, `monotone_prod_of_monotone_left`,
  `monotone_prod_iff_monotone_left`.
- `\label{prop1}`: `condA1_sasaki_of_condD1_condF1`, `condA2_sasaki_of_condD2_condF2`,
  `isAdjointPair_sasaki_of_condD_condF`.
- `\label{th3}`: `tfae_isAdjointPair_sasaki`, `isAdjointPair_iff_condE1_condE2`,
  `isAdjointPair_iff_condF1_condF2`.
- `\label{th5}`: `monotone_left_of_surjective_compl`, `monotone_prod_of_surjective_compl`,
  `exists_lattice_of_surjective_compl`.
- Direct products and subalgebras preservation (lines 966–969): `condA1_sasaki_prod`,
  `condA2_sasaki_prod`, `isAdjointPair_sasaki_prod`, `condA1_sasaki_pi`, `condA2_sasaki_pi`,
  `isAdjointPair_sasaki_pi`, `subtypeLambdaLattice`, `subtypeCompl`, `condA1_sasaki_subtype`,
  `condA2_sasaki_subtype`, `isAdjointPair_sasaki_subtype`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_03432

namespace LambdaLattice

/-! ### Implications among Conditions `(C1)`–`(F2)` -/

section ConditionImplications
variable {A : Type*} [LambdaLattice A] [Compl A]

/-- Identity `(C1)` implies inequality condition `(D1)` on any `λ`-lattice with `ᶜ`. -/
theorem IdentityC1.condD1 (h : IdentityC1 A) : CondD1 A :=
  fun x y ↦ (h x y).ge

/-- Identity `(C2)` implies inequality condition `(D2)` on any `λ`-lattice with `ᶜ`. -/
theorem IdentityC2.condD2 (h : IdentityC2 A) : CondD2 A :=
  fun x y ↦ (h x y).le

/-- Compatibility condition `(E1)` implies weak compatibility condition `(F1)`. -/
theorem CondE1.condF1 (h : CondE1 A) : CondF1 A :=
  fun x y z hxyz ↦ h (sasakiMul x y) z y hxyz

/-- Compatibility condition `(E2)` implies weak compatibility condition `(F2)`. -/
theorem CondE2.condF2 (h : CondE2 A) : CondF2 A :=
  fun x y z hxyz ↦ h x (sasakiImp y z) y hxyz

end ConditionImplications

/-! ### Complement Identities from Sasaki Conditions -/

section ComplementIdentities

/-- If a `λ`-lattice `A` with top element `⊤` and unary operation `ᶜ` satisfies condition `(A1)`
for the Sasaki operations `(S2)`, then `x ⊔ xᶜ = ⊤` for every `x : A`. -/
theorem sup_compl_eq_top_of_condA1 {A : Type*} [LambdaLattice A] [Compl A] [OrderTop A]
    (hA1 : CondA1 (sasakiMul (A := A)) sasakiImp) (x : A) : x ⊔ xᶜ = ⊤ := by
  have h1 : (⊤ : A) ≤ sasakiImp x ⊤ := hA1 ⊤ x ⊤ le_top
  rw [sasakiImp_top_right, sup_comm] at h1
  exact le_antisymm le_top h1

/-- If a `λ`-lattice `A` with bottom element `⊥` and unary operation `ᶜ` satisfies condition `(A2)`
for the Sasaki operations `(S2)`, then `x ⊓ xᶜ = ⊥` for every `x : A`. -/
theorem inf_compl_eq_bot_of_condA2 {A : Type*} [LambdaLattice A] [Compl A] [OrderBot A]
    (hA2 : CondA2 (sasakiMul (A := A)) sasakiImp) (x : A) : x ⊓ xᶜ = ⊥ := by
  have h1 : sasakiMul (⊥ : A) x ≤ ⊥ := hA2 ⊥ x ⊥ bot_le
  rw [sasakiMul_bot_left, inf_comm] at h1
  exact le_antisymm h1 bot_le

/-- If a bounded `λ`-lattice `A` with unary operation `ᶜ` has Sasaki operations `(S2)` forming an
adjoint pair, then `x ⊔ xᶜ = ⊤` and `x ⊓ xᶜ = ⊥` for every `x : A`. -/
theorem sup_compl_and_inf_compl_of_isAdjointPair {A : Type*} [LambdaLattice A] [Compl A]
    [BoundedOrder A] (hadj : IsAdjointPair (sasakiMul (A := A)) sasakiImp) (x : A) :
    x ⊔ xᶜ = ⊤ ∧ x ⊓ xᶜ = ⊥ :=
  ⟨sup_compl_eq_top_of_condA1 hadj.1 x, inf_compl_eq_bot_of_condA2 hadj.2 x⟩

end ComplementIdentities

/-! ### Compatibility with the Induced Order and Lattice Characterization -/

section LatticeCharacterization

/-- Joint monotonicity of `⊔` and `⊓` on `A × A` follows from left-argument monotonicity in each
variable in any `λ`-lattice. -/
theorem monotone_prod_of_monotone_left {A : Type*} [LambdaLattice A]
    (h : (∀ z : A, Monotone (· ⊔ z)) ∧ (∀ z : A, Monotone (· ⊓ z))) :
    Monotone (fun p : A × A ↦ p.1 ⊔ p.2) ∧ Monotone (fun p : A × A ↦ p.1 ⊓ p.2) := by
  refine ⟨fun p q hpq ↦ ?_, fun p q hpq ↦ ?_⟩
  · calc p.1 ⊔ p.2 ≤ q.1 ⊔ p.2 := h.1 p.2 hpq.1
      _ = p.2 ⊔ q.1 := sup_comm q.1 p.2
      _ ≤ q.2 ⊔ q.1 := h.1 q.1 hpq.2
      _ = q.1 ⊔ q.2 := sup_comm q.2 q.1
  · calc p.1 ⊓ p.2 ≤ q.1 ⊓ p.2 := h.2 p.2 hpq.1
      _ = p.2 ⊓ q.1 := inf_comm q.1 p.2
      _ ≤ q.2 ⊓ q.1 := h.2 q.1 hpq.2
      _ = q.1 ⊓ q.2 := inf_comm q.2 q.1

/-- In a `λ`-lattice `A`, joint monotonicity of `⊔` and `⊓` on `A × A` is equivalent to
monotonicity in the first argument for every fixed second argument. -/
theorem monotone_prod_iff_monotone_left {A : Type*} [LambdaLattice A] :
    (Monotone (fun p : A × A ↦ p.1 ⊔ p.2) ∧ Monotone (fun p : A × A ↦ p.1 ⊓ p.2)) ↔
      ((∀ z : A, Monotone (· ⊔ z)) ∧ (∀ z : A, Monotone (· ⊓ z))) := by
  refine ⟨fun ⟨hsup, hinf⟩ ↦ ⟨fun z x y hxy ↦ hsup (show (x, z) ≤ (y, z) from ⟨hxy, le_rfl⟩),
    fun z x y hxy ↦ hinf (show (x, z) ≤ (y, z) from ⟨hxy, le_rfl⟩)⟩,
    monotone_prod_of_monotone_left⟩

/-- Promote a `λ`-lattice whose binary operations `⊔` and `⊓` are monotone with respect to the
induced order to a `Lattice` with the exact same `toPartialOrder`, `toMax`, and `toMin`. -/
@[expose, instance_reducible]
def toLatticeOfMonotone {A : Type*} [inst : LambdaLattice A]
    (hsup : Monotone (fun p : A × A ↦ p.1 ⊔ p.2))
    (hinf : Monotone (fun p : A × A ↦ p.1 ⊓ p.2)) : Lattice A where
  toPartialOrder := inst.toPartialOrder
  sup := inst.max
  inf := inst.min
  le_sup_left := LambdaLattice.le_sup_left
  le_sup_right := LambdaLattice.le_sup_right
  sup_le a b c hac hbc := by
    have h := hsup (show (a, b) ≤ (c, c) from ⟨hac, hbc⟩)
    dsimp only at h
    rwa [LambdaLattice.sup_idem] at h
  inf_le_left := LambdaLattice.inf_le_left
  inf_le_right := LambdaLattice.inf_le_right
  le_inf a b c hab hac := by
    have h := hinf (show (a, a) ≤ (b, c) from ⟨hab, hac⟩)
    dsimp only at h
    rwa [LambdaLattice.inf_idem] at h

/-- `LambdaLattice.toLatticeOfMonotone` preserves `toPartialOrder` definitionally. -/
lemma toLatticeOfMonotone_toPartialOrder {A : Type*} [inst : LambdaLattice A]
    (hsup : Monotone (fun p : A × A ↦ p.1 ⊔ p.2))
    (hinf : Monotone (fun p : A × A ↦ p.1 ⊓ p.2)) :
    (toLatticeOfMonotone hsup hinf).toPartialOrder = inst.toPartialOrder := rfl

/-- `LambdaLattice.toLatticeOfMonotone` preserves `toMax` definitionally. -/
lemma toLatticeOfMonotone_toMax {A : Type*} [inst : LambdaLattice A]
    (hsup : Monotone (fun p : A × A ↦ p.1 ⊔ p.2))
    (hinf : Monotone (fun p : A × A ↦ p.1 ⊓ p.2)) :
    (toLatticeOfMonotone hsup hinf).toMax = inst.toMax := rfl

/-- `LambdaLattice.toLatticeOfMonotone` preserves `toMin` definitionally. -/
lemma toLatticeOfMonotone_toMin {A : Type*} [inst : LambdaLattice A]
    (hsup : Monotone (fun p : A × A ↦ p.1 ⊔ p.2))
    (hinf : Monotone (fun p : A × A ↦ p.1 ⊓ p.2)) :
    (toLatticeOfMonotone hsup hinf).toMin = inst.toMin := rfl

/-- A `λ`-lattice `A` arises from a `Lattice A` structure with the exact same order, join, and
meet if and only if `⊔` and `⊓` are monotone with respect to the induced order. -/
theorem exists_lattice_iff_monotone {A : Type*} [inst : LambdaLattice A] :
    (Monotone (fun p : A × A ↦ p.1 ⊔ p.2) ∧ Monotone (fun p : A × A ↦ p.1 ⊓ p.2)) ↔
      ∃ L : Lattice A, L.toPartialOrder = inst.toPartialOrder ∧
        L.toMax = inst.toMax ∧ L.toMin = inst.toMin := by
  constructor
  · rintro ⟨hsup, hinf⟩
    exact ⟨toLatticeOfMonotone hsup hinf, rfl, rfl, rfl⟩
  · rintro ⟨L, hpo, hmax, hmin⟩
    refine ⟨fun p q hpq ↦ ?_, fun p q hpq ↦ ?_⟩
    · have h1 : @LE.le A L.toPartialOrder.toLE p.1 q.1 := by rw [hpo]; exact hpq.1
      have h2 : @LE.le A L.toPartialOrder.toLE p.2 q.2 := by rw [hpo]; exact hpq.2
      have hs := @sup_le_sup A L.toSemilatticeSup p.1 q.1 p.2 q.2 h1 h2
      dsimp only
      rwa [← hpo, ← hmax]
    · have h1 : @LE.le A L.toPartialOrder.toLE p.1 q.1 := by rw [hpo]; exact hpq.1
      have h2 : @LE.le A L.toPartialOrder.toLE p.2 q.2 := by rw [hpo]; exact hpq.2
      have hi : @LE.le A L.toPartialOrder.toLE (@Min.min A L.toMin p.1 p.2)
          (@Min.min A L.toMin q.1 q.2) :=
        @_root_.le_inf A L.toSemilatticeInf _ _ _
          (@Preorder.le_trans A L.toPartialOrder.toPreorder _ _ _
            (@_root_.inf_le_left A L.toSemilatticeInf p.1 p.2) h1)
          (@Preorder.le_trans A L.toPartialOrder.toPreorder _ _ _
            (@_root_.inf_le_right A L.toSemilatticeInf p.1 p.2) h2)
      dsimp only
      rwa [← hpo, ← hmin]

/-- A `λ`-lattice `A` admits a compatible `Lattice A` structure if and only if `(· ⊔ z)` and
`(· ⊓ z)` are monotone for every `z : A`. -/
theorem exists_lattice_iff_monotone_left {A : Type*} [inst : LambdaLattice A] :
    ((∀ z : A, Monotone (· ⊔ z)) ∧ (∀ z : A, Monotone (· ⊓ z))) ↔
      ∃ L : Lattice A, L.toPartialOrder = inst.toPartialOrder ∧
        L.toMax = inst.toMax ∧ L.toMin = inst.toMin :=
  monotone_prod_iff_monotone_left.symm.trans exists_lattice_iff_monotone

end LatticeCharacterization

/-! ### Sufficient Conditions and Equivalence for Sasaki Adjointness -/

section SasakiAdjointness
variable {A : Type*} [LambdaLattice A] [Compl A]

/-- If a `λ`-lattice `A` with unary operation `ᶜ` satisfies `(D1)` and `(F1)`, then its Sasaki
operations `(S2)` satisfy condition `(A1)`. -/
theorem condA1_sasaki_of_condD1_condF1 (hD1 : CondD1 A) (hF1 : CondF1 A) :
    CondA1 (sasakiMul (A := A)) sasakiImp := by
  intro a b c habc
  have hb_mul : b ⊓ sasakiMul a b = sasakiMul a b := by
    rw [inf_comm]
    exact (le_iff_inf_eq (sasakiMul a b) b).mp (sasakiMul_le_right a b)
  calc a ≤ a ⊔ bᶜ := le_sup_left a bᶜ
    _ ≤ bᶜ ⊔ ((a ⊔ bᶜ) ⊓ b) := hD1 a b
    _ = bᶜ ⊔ sasakiMul a b := by rw [sasakiMul_def]
    _ = bᶜ ⊔ (b ⊓ sasakiMul a b) := by rw [hb_mul]
    _ ≤ bᶜ ⊔ (b ⊓ c) := hF1 a b c habc
    _ = sasakiImp b c := (sasakiImp_def b c).symm

/-- If a `λ`-lattice `A` with unary operation `ᶜ` satisfies `(D2)` and `(F2)`, then its Sasaki
operations `(S2)` satisfy condition `(A2)`. -/
theorem condA2_sasaki_of_condD2_condF2 (hD2 : CondD2 A) (hF2 : CondF2 A) :
    CondA2 (sasakiMul (A := A)) sasakiImp := by
  intro a b c habc
  have himp_sup : sasakiImp b c ⊔ bᶜ = sasakiImp b c := by
    rw [sup_comm]
    exact (le_iff_sup_eq bᶜ (sasakiImp b c)).mp (le_sasakiImp_left b c)
  calc sasakiMul a b = (a ⊔ bᶜ) ⊓ b := sasakiMul_def a b
    _ ≤ (sasakiImp b c ⊔ bᶜ) ⊓ b := hF2 a b c habc
    _ = sasakiImp b c ⊓ b := by rw [himp_sup]
    _ = (bᶜ ⊔ (b ⊓ c)) ⊓ b := by rw [sasakiImp_def]
    _ ≤ b ⊓ c := hD2 b c
    _ ≤ c := inf_le_right b c

/-- If a `λ`-lattice `A` with unary operation `ᶜ` satisfies `(D1)`, `(D2)`, `(F1)`, and `(F2)`,
then its Sasaki operations `(S2)` form an adjoint pair. -/
theorem isAdjointPair_sasaki_of_condD_condF (hD1 : CondD1 A) (hD2 : CondD2 A)
    (hF1 : CondF1 A) (hF2 : CondF2 A) :
    IsAdjointPair (sasakiMul (A := A)) sasakiImp :=
  ⟨condA1_sasaki_of_condD1_condF1 hD1 hF1, condA2_sasaki_of_condD2_condF2 hD2 hF2⟩

/-- In a `λ`-lattice `A` with unary operation `ᶜ` satisfying `(D1)` and `(D2)`, the following are
equivalent: (i) the Sasaki operations `(S2)` form an adjoint pair, (ii) `(E1)` and `(E2)` hold,
and (iii) `(F1)` and `(F2)` hold. -/
theorem tfae_isAdjointPair_sasaki (hD1 : CondD1 A) (hD2 : CondD2 A) :
    [IsAdjointPair (sasakiMul (A := A)) sasakiImp,
      CondE1 A ∧ CondE2 A,
      CondF1 A ∧ CondF2 A].TFAE := by
  tfae_have 1 → 2 := fun hadj ↦
    ⟨fun x y z hxy ↦ hadj.mono_right hxy, fun x y z hxy ↦ hadj.mono_left hxy⟩
  tfae_have 2 → 3 := fun ⟨hE1, hE2⟩ ↦ ⟨hE1.condF1, hE2.condF2⟩
  tfae_have 3 → 1 := fun ⟨hF1, hF2⟩ ↦ isAdjointPair_sasaki_of_condD_condF hD1 hD2 hF1 hF2
  tfae_finish

/-- Under `(D1)` and `(D2)`, the Sasaki operations `(S2)` form an adjoint pair if and only if
conditions `(E1)` and `(E2)` hold. -/
theorem isAdjointPair_iff_condE1_condE2 (hD1 : CondD1 A) (hD2 : CondD2 A) :
    IsAdjointPair (sasakiMul (A := A)) sasakiImp ↔ CondE1 A ∧ CondE2 A :=
  (tfae_isAdjointPair_sasaki hD1 hD2).out 1 2

/-- Under `(D1)` and `(D2)`, the Sasaki operations `(S2)` form an adjoint pair if and only if
conditions `(F1)` and `(F2)` hold. -/
theorem isAdjointPair_iff_condF1_condF2 (hD1 : CondD1 A) (hD2 : CondD2 A) :
    IsAdjointPair (sasakiMul (A := A)) sasakiImp ↔ CondF1 A ∧ CondF2 A :=
  (tfae_isAdjointPair_sasaki hD1 hD2).out 1 3

end SasakiAdjointness

/-! ### Lattice Collapse under Surjective `ᶜ` and `(C1)`, `(C2)` -/

section LatticeCollapse

/-- If a `λ`-lattice `A` with surjective unary operation `ᶜ` satisfies `(C1)` and `(C2)` and its
Sasaki operations `(S2)` form an adjoint pair, then `(· ⊔ z)` and `(· ⊓ z)` are monotone for
every `z : A`. -/
theorem monotone_left_of_surjective_compl {A : Type*} [LambdaLattice A] [Compl A]
    (hsurj : Function.Surjective (Compl.compl : A → A))
    (hC1 : IdentityC1 A) (hC2 : IdentityC2 A)
    (hadj : IsAdjointPair (sasakiMul (A := A)) sasakiImp) :
    (∀ z : A, Monotone (· ⊔ z)) ∧ (∀ z : A, Monotone (· ⊓ z)) := by
  refine ⟨fun c a b hab ↦ ?_, fun c a b hab ↦ ?_⟩
  · obtain ⟨d, rfl⟩ := hsurj c
    have hd_mul (x : A) : d ⊓ sasakiMul x d = sasakiMul x d := by
      rw [inf_comm]
      exact (le_iff_inf_eq (sasakiMul x d) d).mp (sasakiMul_le_right x d)
    have hrepr (x : A) : x ⊔ dᶜ = sasakiImp d (sasakiMul x d) := by
      rw [← hC1 x d, ← sasakiMul_def x d, sasakiImp_def, hd_mul x]
    dsimp only
    rw [hrepr a, hrepr b]
    exact hadj.mono_right (hadj.mono_left hab)
  · have hc_imp (x : A) : sasakiImp c x ⊔ cᶜ = sasakiImp c x := by
      rw [sup_comm]
      exact (le_iff_sup_eq cᶜ (sasakiImp c x)).mp (le_sasakiImp_left c x)
    have hrepr (x : A) : c ⊓ x = sasakiMul (sasakiImp c x) c := by
      rw [← hC2 c x, ← sasakiImp_def c x, sasakiMul_def, hc_imp x]
    dsimp only
    rw [inf_comm a c, inf_comm b c, hrepr a, hrepr b]
    exact hadj.mono_left (hadj.mono_right hab)

/-- If a `λ`-lattice `A` with surjective unary operation `ᶜ` satisfies `(C1)` and `(C2)` and its
Sasaki operations `(S2)` form an adjoint pair, then `⊔` and `⊓` are jointly monotone on `A × A`. -/
theorem monotone_prod_of_surjective_compl {A : Type*} [LambdaLattice A] [Compl A]
    (hsurj : Function.Surjective (Compl.compl : A → A))
    (hC1 : IdentityC1 A) (hC2 : IdentityC2 A)
    (hadj : IsAdjointPair (sasakiMul (A := A)) sasakiImp) :
    Monotone (fun p : A × A ↦ p.1 ⊔ p.2) ∧ Monotone (fun p : A × A ↦ p.1 ⊓ p.2) :=
  monotone_prod_of_monotone_left (monotone_left_of_surjective_compl hsurj hC1 hC2 hadj)

/-- If a `λ`-lattice `A` with surjective unary operation `ᶜ` satisfies `(C1)` and `(C2)` and its
Sasaki operations `(S2)` form an adjoint pair, then `A` is a lattice with the exact same
`toPartialOrder`, `toMax`, and `toMin`. -/
theorem exists_lattice_of_surjective_compl {A : Type*} [inst : LambdaLattice A] [Compl A]
    (hsurj : Function.Surjective (Compl.compl : A → A))
    (hC1 : IdentityC1 A) (hC2 : IdentityC2 A)
    (hadj : IsAdjointPair (sasakiMul (A := A)) sasakiImp) :
    ∃ L : Lattice A, L.toPartialOrder = inst.toPartialOrder ∧
      L.toMax = inst.toMax ∧ L.toMin = inst.toMin :=
  exists_lattice_iff_monotone.mp (monotone_prod_of_surjective_compl hsurj hC1 hC2 hadj)

end LatticeCollapse

/-! ### Preservation under Direct Products and Subalgebras -/

section Products

/-- Condition `(A1)` for the Sasaki operations `(S2)` is preserved under binary direct products. -/
theorem condA1_sasaki_prod {A B : Type*} [LambdaLattice A] [Compl A] [LambdaLattice B] [Compl B]
    (hA : CondA1 (sasakiMul (A := A)) sasakiImp)
    (hB : CondA1 (sasakiMul (A := B)) sasakiImp) :
    CondA1 (sasakiMul (A := A × B)) sasakiImp :=
  fun x y z hxyz ↦ ⟨hA x.1 y.1 z.1 hxyz.1, hB x.2 y.2 z.2 hxyz.2⟩

/-- Condition `(A2)` for the Sasaki operations `(S2)` is preserved under binary direct products. -/
theorem condA2_sasaki_prod {A B : Type*} [LambdaLattice A] [Compl A] [LambdaLattice B] [Compl B]
    (hA : CondA2 (sasakiMul (A := A)) sasakiImp)
    (hB : CondA2 (sasakiMul (A := B)) sasakiImp) :
    CondA2 (sasakiMul (A := A × B)) sasakiImp :=
  fun x y z hxyz ↦ ⟨hA x.1 y.1 z.1 hxyz.1, hB x.2 y.2 z.2 hxyz.2⟩

/-- Adjointness of the Sasaki operations `(S2)` is preserved under binary direct products. -/
theorem isAdjointPair_sasaki_prod {A B : Type*} [LambdaLattice A] [Compl A]
    [LambdaLattice B] [Compl B]
    (hA : IsAdjointPair (sasakiMul (A := A)) sasakiImp)
    (hB : IsAdjointPair (sasakiMul (A := B)) sasakiImp) :
    IsAdjointPair (sasakiMul (A := A × B)) sasakiImp :=
  ⟨condA1_sasaki_prod hA.1 hB.1, condA2_sasaki_prod hA.2 hB.2⟩

/-- Condition `(A1)` for the Sasaki operations `(S2)` is preserved under arbitrary indexed
direct products. -/
theorem condA1_sasaki_pi {ι : Type*} {A : ι → Type*} [∀ i, LambdaLattice (A i)]
    [∀ i, Compl (A i)] (h : ∀ i, CondA1 (sasakiMul (A := A i)) sasakiImp) :
    CondA1 (sasakiMul (A := ∀ i, A i)) sasakiImp :=
  fun x y z hxyz i ↦ h i (x i) (y i) (z i) (hxyz i)

/-- Condition `(A2)` for the Sasaki operations `(S2)` is preserved under arbitrary indexed
direct products. -/
theorem condA2_sasaki_pi {ι : Type*} {A : ι → Type*} [∀ i, LambdaLattice (A i)]
    [∀ i, Compl (A i)] (h : ∀ i, CondA2 (sasakiMul (A := A i)) sasakiImp) :
    CondA2 (sasakiMul (A := ∀ i, A i)) sasakiImp :=
  fun x y z hxyz i ↦ h i (x i) (y i) (z i) (hxyz i)

/-- Adjointness of the Sasaki operations `(S2)` is preserved under arbitrary indexed direct
products. -/
theorem isAdjointPair_sasaki_pi {ι : Type*} {A : ι → Type*} [∀ i, LambdaLattice (A i)]
    [∀ i, Compl (A i)] (h : ∀ i, IsAdjointPair (sasakiMul (A := A i)) sasakiImp) :
    IsAdjointPair (sasakiMul (A := ∀ i, A i)) sasakiImp :=
  ⟨condA1_sasaki_pi fun i ↦ (h i).1, condA2_sasaki_pi fun i ↦ (h i).2⟩

end Products

section Subalgebras

/-- A subset `S : Set A` of a `λ`-lattice `A` closed under `⊔` and `⊓` inherits a `LambdaLattice`
structure with the induced subtype order and restricted operations. -/
@[expose, instance_reducible]
def subtypeLambdaLattice {A : Type*} [LambdaLattice A] (S : Set A)
    (hsup : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S)
    (hinf : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) : LambdaLattice S where
  toPartialOrder := Subtype.partialOrder _
  max x y := ⟨x.1 ⊔ y.1, hsup x.1 x.2 y.1 y.2⟩
  min x y := ⟨x.1 ⊓ y.1, hinf x.1 x.2 y.1 y.2⟩
  sup_comm x y := Subtype.ext (sup_comm x.1 y.1)
  inf_comm x y := Subtype.ext (inf_comm x.1 y.1)
  sup_left_assoc x y z := Subtype.ext (sup_left_assoc x.1 y.1 z.1)
  inf_left_assoc x y z := Subtype.ext (inf_left_assoc x.1 y.1 z.1)
  sup_inf_self x y := Subtype.ext (sup_inf_self x.1 y.1)
  inf_sup_self x y := Subtype.ext (inf_sup_self x.1 y.1)
  le_iff_sup_eq x y := by
    rw [Subtype.mk_le_mk, Subtype.ext_iff]
    exact le_iff_sup_eq x.1 y.1

/-- The order on `subtypeLambdaLattice` agrees with the ambient order on `A`. -/
lemma subtypeLambdaLattice_le_iff {A : Type*} [LambdaLattice A] (S : Set A)
    (hsup : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S)
    (hinf : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) (x y : S) :
    @LE.le S (subtypeLambdaLattice S hsup hinf).toLE x y ↔ (x : A) ≤ (y : A) := Iff.rfl

/-- Join in `subtypeLambdaLattice` coerces to the ambient join in `A`. -/
lemma subtypeLambdaLattice_coe_sup {A : Type*} [LambdaLattice A] (S : Set A)
    (hsup : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S)
    (hinf : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) (x y : S) :
    ((@Max.max S (subtypeLambdaLattice S hsup hinf).toMax x y : S) : A) = (x : A) ⊔ (y : A) := rfl

/-- Meet in `subtypeLambdaLattice` coerces to the ambient meet in `A`. -/
lemma subtypeLambdaLattice_coe_inf {A : Type*} [LambdaLattice A] (S : Set A)
    (hsup : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S)
    (hinf : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) (x y : S) :
    ((@Min.min S (subtypeLambdaLattice S hsup hinf).toMin x y : S) : A) = (x : A) ⊓ (y : A) := rfl

/-- A subset `S : Set A` closed under `ᶜ` inherits a `Compl S` operation restricting `ᶜ`. -/
@[expose, instance_reducible]
def subtypeCompl {A : Type*} [Compl A] (S : Set A)
    (hcompl : ∀ x ∈ S, xᶜ ∈ S) : Compl S where
  compl x := ⟨x.1ᶜ, hcompl x.1 x.2⟩

/-- The unary operation in `subtypeCompl` coerces to the ambient `ᶜ` on `A`. -/
lemma subtypeCompl_coe {A : Type*} [Compl A] (S : Set A)
    (hcompl : ∀ x ∈ S, xᶜ ∈ S) (x : S) :
    ((@Compl.compl S (subtypeCompl S hcompl) x : S) : A) = (x : A)ᶜ := rfl

/-- The Sasaki product `(S2)` on a subalgebra `S` coerces to the ambient Sasaki product in `A`. -/
lemma subtype_coe_sasakiMul {A : Type*} [LambdaLattice A] [Compl A] (S : Set A)
    (hsup : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S)
    (hinf : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S)
    (hcompl : ∀ x ∈ S, xᶜ ∈ S) (x y : S) :
    ((@sasakiMul S (subtypeLambdaLattice S hsup hinf) (subtypeCompl S hcompl) x y : S) : A) =
      sasakiMul (x : A) (y : A) := rfl

/-- The Sasaki implication `(S2)` on a subalgebra `S` coerces to the ambient Sasaki implication
in `A`. -/
lemma subtype_coe_sasakiImp {A : Type*} [LambdaLattice A] [Compl A] (S : Set A)
    (hsup : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S)
    (hinf : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S)
    (hcompl : ∀ x ∈ S, xᶜ ∈ S) (x y : S) :
    ((@sasakiImp S (subtypeLambdaLattice S hsup hinf) (subtypeCompl S hcompl) x y : S) : A) =
      sasakiImp (x : A) (y : A) := rfl

/-- Condition `(A1)` for the Sasaki operations `(S2)` is inherited by every subalgebra `S`
closed under `⊔`, `⊓`, and `ᶜ`. -/
theorem condA1_sasaki_subtype {A : Type*} [LambdaLattice A] [Compl A]
    (hA1 : CondA1 (sasakiMul (A := A)) sasakiImp) (S : Set A)
    (hsup : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S)
    (hinf : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S)
    (hcompl : ∀ x ∈ S, xᶜ ∈ S) :
    let _ : LambdaLattice S := subtypeLambdaLattice S hsup hinf
    let _ : Compl S := subtypeCompl S hcompl
    CondA1 (sasakiMul (A := S)) sasakiImp := by
  intro _ _ x y z hxyz
  exact hA1 x.val y.val z.val hxyz

/-- Condition `(A2)` for the Sasaki operations `(S2)` is inherited by every subalgebra `S`
closed under `⊔`, `⊓`, and `ᶜ`. -/
theorem condA2_sasaki_subtype {A : Type*} [LambdaLattice A] [Compl A]
    (hA2 : CondA2 (sasakiMul (A := A)) sasakiImp) (S : Set A)
    (hsup : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S)
    (hinf : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S)
    (hcompl : ∀ x ∈ S, xᶜ ∈ S) :
    let _ : LambdaLattice S := subtypeLambdaLattice S hsup hinf
    let _ : Compl S := subtypeCompl S hcompl
    CondA2 (sasakiMul (A := S)) sasakiImp := by
  intro _ _ x y z hxyz
  exact hA2 x.val y.val z.val hxyz

/-- Adjointness of the Sasaki operations `(S2)` is inherited by every subalgebra `S` closed
under `⊔`, `⊓`, and `ᶜ`. -/
theorem isAdjointPair_sasaki_subtype {A : Type*} [LambdaLattice A] [Compl A]
    (hadj : IsAdjointPair (sasakiMul (A := A)) sasakiImp) (S : Set A)
    (hsup : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S)
    (hinf : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S)
    (hcompl : ∀ x ∈ S, xᶜ ∈ S) :
    let _ : LambdaLattice S := subtypeLambdaLattice S hsup hinf
    let _ : Compl S := subtypeCompl S hcompl
    IsAdjointPair (sasakiMul (A := S)) sasakiImp :=
  ⟨condA1_sasaki_subtype hadj.1 S hsup hinf hcompl,
   condA2_sasaki_subtype hadj.2 S hsup hinf hcompl⟩

end Subalgebras

end LambdaLattice

end Papers.arxiv_2408_03432
