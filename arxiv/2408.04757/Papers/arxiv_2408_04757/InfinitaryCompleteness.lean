module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Castaño, José Patricio Díaz Varela,
   Gabriel Savoy, "Strong standard completeness theorems for S5-modal Lukasiewicz logics",
   arXiv:2408.04757, https://arxiv.org/abs/2408.04757v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04757.InfinitaryCalculus
public import Papers.arxiv_2408_04757.SimpleMonadicEmbedding

import PaperLib.Algebra.MVAlgebra.Hyperarchimedean
import Papers.arxiv_2408_04757.FinitaryCompleteness

/-!
# Infinitary Strong Standard Completeness for `S5(ℒ)_∞` and `S5_k(ℒ)_∞`

Formalizes the infinitary Lindenbaum–Tarski monadic MV-algebra `S5AxInfLindenbaum Ax Γ`
(`L_Γ`), the simplicity theorem for consistent `□`-prelinear infinitary extensions (together with
an explicit counterexample on `Γ = Set.univ` showing that consistency cannot be omitted), the
strong standard completeness theorem for `S5(ℒ)_∞` with respect to `S5([0, 1]_Ł)`, equivalence
with Kułacka's unboxed infinitary calculus `S5(ℒ)_∞'`, strong standard completeness for the
bounded-width logic `S5_k(ℒ)_∞` with respect to `S5_k([0, 1]_Ł)`, and strict separation and
non-vacuity witnesses, proved completely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_04757.s5AxInfLindenbaumSetoid`, `S5AxInfLindenbaum`, `S5InfLindenbaum`,
  `S5WidthInfLindenbaum`: provable bi-implication setoid and infinitary Lindenbaum–Tarski
  quotient monadic MV-algebras for `S5AxInfProvable Ax Γ`, `S5InfProvable Γ`, and
  `S5WidthInfProvable k Γ`.
- `Papers.arxiv_2408_04757.S5AxInfLindenbaum.hasWidthLe_widthInfLindenbaum`,
  `S5AxInfLindenbaum.isSimpleMonadicMV_of_isBoxPrelinear`,
  `S5InfLindenbaum.isSimpleMonadicMV_of_isBoxPrelinear`,
  `unguarded_boxPrelinear_lindenbaum_not_simple`: bounded-width verification on
  `S5WidthInfLindenbaum k Γ`, simplicity of consistent `□`-prelinear infinitary Lindenbaum
  algebras, and counterexample to the unguarded statement without consistency.
- `Papers.arxiv_2408_04757.S5InfProvable.iff_s5EntailsStd`,
  `Papers.arxiv_2408_04757.S5InfProvable.iff_s5InfPrimeProvable`,
  `Papers.arxiv_2408_04757.S5InfPrimeProvable.iff_s5EntailsStd`: strong standard completeness
  for `S5(ℒ)_∞` and `S5(ℒ)_∞'` over countable propositional variables.
- `Papers.arxiv_2408_04757.S5WidthInfProvable.iff_s5WidthEntailsStd`: strong standard
  completeness for `S5_k(ℒ)_∞` with respect to `S5_k([0, 1]_Ł)`.
- `Papers.arxiv_2408_04757.S5InfProvable.strict_extension_witness`,
  `S5WidthInfProvable.strict_extension_witness`,
  `S5WidthInfProvable.not_provable_empty_succ_widthAxiom`,
  `S5InfProvable.not_provable_empty_bot`, `S5WidthInfProvable.not_provable_empty_bot`:
  strict separation between infinitary and finitary calculi, strict width hierarchy in
  `S5_k(ℒ)_∞`, and consistency witnesses.

## Source correspondence

Corresponds to Castaño, Díaz Varela, and Savoy (`arXiv:2408.04757v1`,
`main.tex`):
- Section 3 (`main.tex` lines 534–540): infinitary Lindenbaum–Tarski algebra `L_Γ`
  (`S5AxInfLindenbaum`, `S5InfLindenbaum`, `S5WidthInfLindenbaum`).
- Section 3 (`main.tex` lines 550–556, ):
  `S5AxInfLindenbaum.isSimpleMonadicMV_of_isBoxPrelinear` (repaired with explicit consistency
  `¬ S5AxInfProvable Ax Γ .bot`) and `unguarded_boxPrelinear_lindenbaum_not_simple` (counterexample
  on `Γ = Set.univ`).
- Section 3 (`main.tex` lines 574–583, ):
  `S5InfProvable.iff_s5EntailsStd`.
- Section 3 (`main.tex` lines 593–602): `S5InfProvable.iff_s5InfPrimeProvable` and
  `S5InfPrimeProvable.iff_s5EntailsStd`.
- Section 3 (`main.tex` lines 604–633, ):
  `S5AxInfLindenbaum.hasWidthLe_widthInfLindenbaum` and `S5WidthInfProvable.iff_s5WidthEntailsStd`.

## Formalization Notes

- Lemma  (`main.tex` lines 550–556,
  `arXiv:2408.04757v1`) omits the consistency hypothesis `Γ ⊬ ⊥`: for the inconsistent
  `□`-prelinear theory `Γ = Fm` (`Set.univ`), `L_Γ` is the trivial one-element algebra and
  therefore not simple (`unguarded_boxPrelinear_lindenbaum_not_simple`). Adding consistency
  `¬ S5AxInfProvable Ax Γ .bot` restores validity
  (`S5AxInfLindenbaum.isSimpleMonadicMV_of_isBoxPrelinear`).
  See `Papers/arxiv_2408_04757/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2408_04757

open MVAlgebra MonadicMVAlgebra PaperLib PaperLib.MVAlgebra

universe u

/-! ### Section 1: Infinitary Lindenbaum–Tarski Algebra `S5AxInfLindenbaum` and Simplicity -/

section InfinitaryLindenbaum

namespace S5AxInfProvable

/-- Introduction of infinitary provable bi-implication from mutual implications. -/
theorem iff_intro {P : Type u} {Ax Γ : Set (S5Formula P)} {φ ψ : S5Formula P}
    (h₁ : S5AxInfProvable Ax Γ (.impl φ ψ)) (h₂ : S5AxInfProvable Ax Γ (.impl ψ φ)) :
    S5AxInfProvable Ax Γ (.iff φ ψ) := by
  have hcomb : S5AxProvable Ax Γ (.impl (.impl φ ψ) (.impl (.impl ψ φ) (.iff φ ψ))) := by
    rw [S5Formula.iff_def]
    exact .curry (.le_meet (.bl_a2 _ _) (.impl_trans (.bl_a3 _ _) (.bl_a2 _ _)))
  exact .mp h₂ (.mp h₁ (.of_finitary hcomb))

/-- Reflexivity of implication in `S5AxInfProvable`. -/
theorem impl_refl {P : Type u} {Ax Γ : Set (S5Formula P)} (φ : S5Formula P) :
    S5AxInfProvable Ax Γ (.impl φ φ) := .of_finitary (.impl_refl φ)

/-- Antitonicity/monotonicity of implication in `S5AxInfProvable`. -/
theorem impl_mono {P : Type u} {Ax Γ : Set (S5Formula P)}
    {φ₁ φ₂ ψ₁ ψ₂ : S5Formula P} (hφ : S5AxInfProvable Ax Γ (.impl φ₂ φ₁))
    (hψ : S5AxInfProvable Ax Γ (.impl ψ₁ ψ₂)) :
    S5AxInfProvable Ax Γ (.impl (.impl φ₁ ψ₁) (.impl φ₂ ψ₂)) :=
  .impl_trans (.mp hφ (.of_finitary (.bl_a1 φ₂ φ₁ ψ₁)))
    (.mp hψ (.of_finitary (.perm (.bl_a1 φ₂ ψ₁ ψ₂))))

/-- Left monotonicity of strong conjunction in `S5AxInfProvable`. -/
theorem conj_mono_left {P : Type u} {Ax Γ : Set (S5Formula P)}
    {φ₁ φ₂ : S5Formula P} (h : S5AxInfProvable Ax Γ (.impl φ₁ φ₂)) (ψ : S5Formula P) :
    S5AxInfProvable Ax Γ (.impl (.conj φ₁ ψ) (.conj φ₂ ψ)) :=
  .mp (.mp (.of_finitary (.curry (.impl_refl (.conj φ₂ ψ))))
      (.mp h (.of_finitary (.bl_a1 φ₁ φ₂ (.impl ψ (.conj φ₂ ψ))))))
    (.of_finitary (.bl_a5a _ _ _))

/-- Monotonicity of strong conjunction in both arguments in `S5AxInfProvable`. -/
theorem conj_mono {P : Type u} {Ax Γ : Set (S5Formula P)}
    {φ₁ φ₂ ψ₁ ψ₂ : S5Formula P} (hφ : S5AxInfProvable Ax Γ (.impl φ₁ φ₂))
    (hψ : S5AxInfProvable Ax Γ (.impl ψ₁ ψ₂)) :
    S5AxInfProvable Ax Γ (.impl (.conj φ₁ ψ₁) (.conj φ₂ ψ₂)) :=
  .impl_trans (conj_mono_left hφ ψ₁)
    (.impl_trans (.of_finitary (.bl_a3 φ₂ ψ₁))
      (.impl_trans (conj_mono_left hψ φ₂) (.of_finitary (.bl_a3 ψ₂ φ₂))))

/-- Antecedent permutation for `S5AxInfProvable`. -/
theorem perm {P : Type u} {Ax Γ : Set (S5Formula P)} {φ ψ χ : S5Formula P}
    (h : S5AxInfProvable Ax Γ (.impl φ (.impl ψ χ))) :
    S5AxInfProvable Ax Γ (.impl ψ (.impl φ χ)) :=
  .mp (.impl_trans (.of_finitary (.bl_a3 ψ φ)) (.mp h (.of_finitary (.bl_a5a φ ψ χ))))
    (.of_finitary (.bl_a5b ψ φ χ))

/-- Join elimination in the antecedent for `S5AxInfProvable`. -/
theorem join_le {P : Type u} {Ax Γ : Set (S5Formula P)} {φ ψ χ : S5Formula P}
    (h₁ : S5AxInfProvable Ax Γ (.impl φ χ)) (h₂ : S5AxInfProvable Ax Γ (.impl ψ χ)) :
    S5AxInfProvable Ax Γ (.impl (.join φ ψ) χ) := by
  have hc₁ : S5AxInfProvable Ax Γ (.impl (.impl φ ψ) (.impl (.join φ ψ) χ)) := by
    have hjl : S5AxProvable Ax Γ (.impl (.join φ ψ) ((φ.impl ψ).impl ψ)) := by
      rw [S5Formula.join_def]; exact .meet_le_left _ _
    exact perm (.impl_trans (.of_finitary hjl)
      (.mp h₂ (.of_finitary (.perm (.bl_a1 (.impl φ ψ) ψ χ)))))
  have hc₂ : S5AxInfProvable Ax Γ (.impl (.impl ψ φ) (.impl (.join φ ψ) χ)) := by
    have hjr : S5AxProvable Ax Γ (.impl (.join φ ψ) ((ψ.impl φ).impl φ)) := by
      rw [S5Formula.join_def]; exact .meet_le_right _ _
    exact perm (.impl_trans (.of_finitary hjr)
      (.mp h₁ (.of_finitary (.perm (.bl_a1 (.impl ψ φ) φ χ)))))
  exact .mp hc₂ (.mp hc₁ (.of_finitary (.bl_a6 φ ψ (.impl (.join φ ψ) χ))))

/-- Meet introduction in the consequent for `S5AxInfProvable`. -/
theorem le_meet {P : Type u} {Ax Γ : Set (S5Formula P)} {φ ψ χ : S5Formula P}
    (h₁ : S5AxInfProvable Ax Γ (.impl χ φ)) (h₂ : S5AxInfProvable Ax Γ (.impl χ ψ)) :
    S5AxInfProvable Ax Γ (.impl χ (.meet φ ψ)) := by
  have hc₁ : S5AxInfProvable Ax Γ (.impl (.impl φ ψ) (.impl χ (.meet φ ψ))) := by
    have hcur : S5AxProvable Ax Γ (.impl φ (.impl (.impl φ ψ) (.meet φ ψ))) := by
      rw [S5Formula.meet_def]; exact .curry (.impl_refl (.conj φ (.impl φ ψ)))
    exact perm (S5AxInfProvable.impl_trans h₁ (.of_finitary hcur))
  have hc₂ : S5AxInfProvable Ax Γ (.impl (.impl ψ φ) (.impl χ (.meet φ ψ))) := by
    have hsym : S5AxInfProvable Ax Γ (.impl (.meet ψ φ) (.meet φ ψ)) :=
      .of_finitary (by rw [S5Formula.meet_def, S5Formula.meet_def]; exact .bl_a4 ψ φ)
    have hcur : S5AxProvable Ax Γ (.impl ψ (.impl (.impl ψ φ) (.meet ψ φ))) := by
      rw [S5Formula.meet_def]; exact .curry (.impl_refl (.conj ψ (.impl ψ φ)))
    exact .impl_trans (perm (S5AxInfProvable.impl_trans h₂ (.of_finitary hcur)))
      (impl_mono (impl_refl χ) hsym)
  exact .mp hc₂ (.mp hc₁ (.of_finitary (.bl_a6 φ ψ (.impl χ (.meet φ ψ)))))

/-- Monotonicity of necessity `□` in `S5AxInfProvable`. -/
theorem box_mono {P : Type u} {Ax Γ : Set (S5Formula P)} {φ ψ : S5Formula P}
    (h : S5AxInfProvable Ax Γ (.impl φ ψ)) :
    S5AxInfProvable Ax Γ (.impl (.box φ) (.box ψ)) :=
  .mp (.nec (.impl_trans (.of_finitary (.modal_box_counit φ)) h))
    (.of_finitary (.modal_box_imp_right (.box φ) ψ))

/-- Monotonicity of possibility `⋄` in `S5AxInfProvable`. -/
theorem dia_mono {P : Type u} {Ax Γ : Set (S5Formula P)} {φ ψ : S5Formula P}
    (h : S5AxInfProvable Ax Γ (.impl φ ψ)) :
    S5AxInfProvable Ax Γ (.impl (.dia φ) (.dia ψ)) :=
  .mp (.nec (.impl_trans h (.of_finitary (.modal_dia_unit ψ))))
    (.of_finitary (.modal_box_imp_left φ (.dia ψ)))

end S5AxInfProvable

/-- Infinitary provable bi-implication setoid `φ ≡_{Ax, Γ}^∞ ψ` on `S5Formula P`. -/
def s5AxInfLindenbaumSetoid {P : Type u} (Ax Γ : Set (S5Formula P)) : Setoid (S5Formula P) where
  r φ ψ := S5AxInfProvable Ax Γ (.iff φ ψ)
  iseqv :=
    { refl := fun φ ↦ S5AxInfProvable.iff_intro (.impl_refl φ) (.impl_refl φ)
      symm := fun h ↦ S5AxInfProvable.iff_intro (.iff_elim_right h) (.iff_elim_left h)
      trans := fun h₁ h₂ ↦ S5AxInfProvable.iff_intro
        (.impl_trans (.iff_elim_left h₁) (.iff_elim_left h₂))
        (.impl_trans (.iff_elim_right h₂) (.iff_elim_right h₁)) }

@[simp] theorem s5AxInfLindenbaumSetoid_r {P : Type u} {Ax Γ : Set (S5Formula P)}
    {φ ψ : S5Formula P} :
    (s5AxInfLindenbaumSetoid Ax Γ).r φ ψ ↔ S5AxInfProvable Ax Γ (.iff φ ψ) := by rfl

/-- Characterization of equivalence in `s5AxInfLindenbaumSetoid Ax Γ` via infinitary provable
bi-implication. -/
theorem s5AxInfLindenbaumSetoid_equiv_iff {P : Type u} {Ax Γ : Set (S5Formula P)}
    {φ ψ : S5Formula P} :
    @HasEquiv.Equiv (S5Formula P) (@instHasEquivOfSetoid _ (s5AxInfLindenbaumSetoid Ax Γ)) φ ψ ↔
      S5AxInfProvable Ax Γ (.iff φ ψ) := by rfl

/-- Infinitary Lindenbaum–Tarski quotient algebra `Fm / ≡_{Ax, Γ}^∞` of an axiomatic extension
`Ax` of `S5(ℒ)_∞` over a theory `Γ`. -/
abbrev S5AxInfLindenbaum {P : Type u} (Ax Γ : Set (S5Formula P)) : Type u :=
  Quotient (s5AxInfLindenbaumSetoid Ax Γ)

/-- Infinitary Lindenbaum–Tarski algebra of `S5(ℒ)_∞` over `Γ`. -/
abbrev S5InfLindenbaum {P : Type u} (Γ : Set (S5Formula P)) : Type u := S5AxInfLindenbaum ∅ Γ

/-- Infinitary Lindenbaum–Tarski algebra of `S5_k(ℒ)_∞` over `Γ`. -/
abbrev S5WidthInfLindenbaum {P : Type u} (k : ℕ) (Γ : Set (S5Formula P)) : Type u :=
  S5AxInfLindenbaum (widthAxiomSet k) Γ

namespace S5AxInfLindenbaum
variable {P : Type u} {Ax Γ : Set (S5Formula P)}

/-- Equivalence class `[φ]_{Ax, Γ}^∞` of `φ` in `S5AxInfLindenbaum Ax Γ`. -/
def mk (Ax Γ : Set (S5Formula P)) (φ : S5Formula P) : S5AxInfLindenbaum Ax Γ :=
  Quotient.mk (s5AxInfLindenbaumSetoid Ax Γ) φ

theorem mk_def (Ax Γ : Set (S5Formula P)) (φ : S5Formula P) :
    mk Ax Γ φ = Quotient.mk (s5AxInfLindenbaumSetoid Ax Γ) φ := by rfl

/-- Surjectivity of `mk Ax Γ : S5Formula P → S5AxInfLindenbaum Ax Γ`. -/
theorem mk_surjective (Ax Γ : Set (S5Formula P)) : Function.Surjective (mk Ax Γ) :=
  Quotient.mk_surjective

@[simp, grind =] theorem mk_eq_mk_iff {φ ψ : S5Formula P} :
    mk Ax Γ φ = mk Ax Γ ψ ↔ S5AxInfProvable Ax Γ (.iff φ ψ) := by
  rw [mk_def, mk_def]; exact Quotient.eq.trans s5AxInfLindenbaumSetoid_equiv_iff

/-- Partial order on `S5AxInfLindenbaum Ax Γ` induced by infinitary provable implication. -/
instance instPartialOrder : PartialOrder (S5AxInfLindenbaum Ax Γ) where
  le := Quotient.lift₂ (fun φ ψ ↦ S5AxInfProvable Ax Γ (.impl φ ψ)) fun _ _ _ _ hφ hψ ↦ propext
    ⟨fun h ↦ S5AxInfProvable.impl_trans
        (.iff_elim_right (s5AxInfLindenbaumSetoid_equiv_iff.mp hφ))
        (.impl_trans h (.iff_elim_left (s5AxInfLindenbaumSetoid_equiv_iff.mp hψ))),
     fun h ↦ S5AxInfProvable.impl_trans
        (.iff_elim_left (s5AxInfLindenbaumSetoid_equiv_iff.mp hφ))
        (.impl_trans h (.iff_elim_right (s5AxInfLindenbaumSetoid_equiv_iff.mp hψ)))⟩
  le_refl a := Quotient.inductionOn a S5AxInfProvable.impl_refl
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ S5AxInfProvable.impl_trans
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h₁ h₂ ↦
    Quotient.sound (s5AxInfLindenbaumSetoid_equiv_iff.mpr (S5AxInfProvable.iff_intro h₁ h₂))

@[simp, grind =] theorem mk_le_mk_iff {φ ψ : S5Formula P} :
    mk Ax Γ φ ≤ mk Ax Γ ψ ↔ S5AxInfProvable Ax Γ (.impl φ ψ) := by rfl

/-- Lattice structure on `S5AxInfLindenbaum Ax Γ` with join `∨` and meet `∧`. -/
instance instLattice : Lattice (S5AxInfLindenbaum Ax Γ) where
  sup := Quotient.map₂ S5Formula.join fun _ _ hφ _ _ hψ ↦
    s5AxInfLindenbaumSetoid_equiv_iff.mpr <| S5AxInfProvable.iff_intro
      (S5AxInfProvable.join_le
        (.impl_trans (.iff_elim_left (s5AxInfLindenbaumSetoid_equiv_iff.mp hφ))
          (.of_finitary (.le_join_left _ _)))
        (.impl_trans (.iff_elim_left (s5AxInfLindenbaumSetoid_equiv_iff.mp hψ))
          (.of_finitary (.le_join_right _ _))))
      (S5AxInfProvable.join_le
        (.impl_trans (.iff_elim_right (s5AxInfLindenbaumSetoid_equiv_iff.mp hφ))
          (.of_finitary (.le_join_left _ _)))
        (.impl_trans (.iff_elim_right (s5AxInfLindenbaumSetoid_equiv_iff.mp hψ))
          (.of_finitary (.le_join_right _ _))))
  le_sup_left a b := Quotient.inductionOn₂ a b fun _ _ ↦ .of_finitary (.le_join_left _ _)
  le_sup_right a b := Quotient.inductionOn₂ a b fun _ _ ↦ .of_finitary (.le_join_right _ _)
  sup_le a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ S5AxInfProvable.join_le
  inf := Quotient.map₂ S5Formula.meet fun _ _ hφ _ _ hψ ↦
    s5AxInfLindenbaumSetoid_equiv_iff.mpr <| S5AxInfProvable.iff_intro
      (S5AxInfProvable.le_meet
        (.impl_trans (.of_finitary (.meet_le_left _ _))
          (.iff_elim_left (s5AxInfLindenbaumSetoid_equiv_iff.mp hφ)))
        (.impl_trans (.of_finitary (.meet_le_right _ _))
          (.iff_elim_left (s5AxInfLindenbaumSetoid_equiv_iff.mp hψ))))
      (S5AxInfProvable.le_meet
        (.impl_trans (.of_finitary (.meet_le_left _ _))
          (.iff_elim_right (s5AxInfLindenbaumSetoid_equiv_iff.mp hφ)))
        (.impl_trans (.of_finitary (.meet_le_right _ _))
          (.iff_elim_right (s5AxInfLindenbaumSetoid_equiv_iff.mp hψ))))
  inf_le_left a b := Quotient.inductionOn₂ a b fun _ _ ↦ .of_finitary (.meet_le_left _ _)
  inf_le_right a b := Quotient.inductionOn₂ a b fun _ _ ↦ .of_finitary (.meet_le_right _ _)
  le_inf a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ S5AxInfProvable.le_meet

private theorem mk_sup (φ ψ : S5Formula P) : mk Ax Γ φ ⊔ mk Ax Γ ψ = mk Ax Γ (.join φ ψ) := by rfl
private theorem mk_inf (φ ψ : S5Formula P) : mk Ax Γ φ ⊓ mk Ax Γ ψ = mk Ax Γ (.meet φ ψ) := by rfl

/-- Bounded order structure on `S5AxInfLindenbaum Ax Γ` with `⊥ = [⊥]` and `⊤ = [⊤]`. -/
instance instBoundedOrder : BoundedOrder (S5AxInfLindenbaum Ax Γ) where
  bot := mk Ax Γ .bot
  bot_le a := Quotient.inductionOn a fun φ ↦ by
    rw [← mk_def]; exact mk_le_mk_iff.mpr (.of_finitary (.bl_a7 φ))
  top := mk Ax Γ .top
  le_top a := Quotient.inductionOn a fun φ ↦ by
    rw [← mk_def]; exact mk_le_mk_iff.mpr (.of_finitary (.impl_top φ))

/-- Zero element `0 = ⊥` on `S5AxInfLindenbaum Ax Γ`. -/
instance instZero : Zero (S5AxInfLindenbaum Ax Γ) where zero := ⊥

/-- Commutative monoid structure on `S5AxInfLindenbaum Ax Γ` induced by `*`. -/
instance instCommMonoid : CommMonoid (S5AxInfLindenbaum Ax Γ) where
  mul := Quotient.map₂ S5Formula.conj fun _ _ hφ _ _ hψ ↦
    s5AxInfLindenbaumSetoid_equiv_iff.mpr <| S5AxInfProvable.iff_intro
      (S5AxInfProvable.conj_mono (.iff_elim_left (s5AxInfLindenbaumSetoid_equiv_iff.mp hφ))
        (.iff_elim_left (s5AxInfLindenbaumSetoid_equiv_iff.mp hψ)))
      (S5AxInfProvable.conj_mono (.iff_elim_right (s5AxInfLindenbaumSetoid_equiv_iff.mp hφ))
        (.iff_elim_right (s5AxInfLindenbaumSetoid_equiv_iff.mp hψ)))
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun φ ψ χ ↦
    Quotient.sound <| s5AxInfLindenbaumSetoid_equiv_iff.mpr <| S5AxInfProvable.iff_intro
      (.of_finitary (.conj_assoc_left φ ψ χ)) (.of_finitary (.conj_assoc_right φ ψ χ))
  one := ⊤
  one_mul a := Quotient.inductionOn a fun φ ↦ by
    rw [← mk_def]; change mk Ax Γ (.conj .top φ) = mk Ax Γ φ
    exact mk_eq_mk_iff.mpr (S5AxInfProvable.iff_intro
      (.of_finitary (.top_conj φ)) (.of_finitary (.conj_top_intro φ)))
  mul_one a := Quotient.inductionOn a fun φ ↦ by
    rw [← mk_def]; change mk Ax Γ (.conj φ .top) = mk Ax Γ φ
    exact mk_eq_mk_iff.mpr (S5AxInfProvable.iff_intro
      (.impl_trans (.of_finitary (.bl_a3 φ .top)) (.of_finitary (.top_conj φ)))
      (.impl_trans (.of_finitary (.conj_top_intro φ)) (.of_finitary (.bl_a3 .top φ))))
  mul_comm a b := Quotient.inductionOn₂ a b fun φ ψ ↦
    Quotient.sound <| s5AxInfLindenbaumSetoid_equiv_iff.mpr <| S5AxInfProvable.iff_intro
      (.of_finitary (.bl_a3 φ ψ)) (.of_finitary (.bl_a3 ψ φ))

private theorem mk_mul (φ ψ : S5Formula P) : mk Ax Γ φ * mk Ax Γ ψ = mk Ax Γ (.conj φ ψ) := by rfl

/-- Basic Logic algebra (`BLAlgebra`) structure on `S5AxInfLindenbaum Ax Γ`. -/
instance instBLAlgebra : BLAlgebra (S5AxInfLindenbaum Ax Γ) where
  zero_eq_bot := by rfl
  one_eq_top := by rfl
  resid := Quotient.map₂ S5Formula.impl fun _ _ hφ _ _ hψ ↦
    s5AxInfLindenbaumSetoid_equiv_iff.mpr <| S5AxInfProvable.iff_intro
      (S5AxInfProvable.impl_mono (.iff_elim_right (s5AxInfLindenbaumSetoid_equiv_iff.mp hφ))
        (.iff_elim_left (s5AxInfLindenbaumSetoid_equiv_iff.mp hψ)))
      (S5AxInfProvable.impl_mono (.iff_elim_left (s5AxInfLindenbaumSetoid_equiv_iff.mp hφ))
        (.iff_elim_right (s5AxInfLindenbaumSetoid_equiv_iff.mp hψ)))
  le_resid_iff a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ by
    change S5AxInfProvable Ax Γ _ ↔ S5AxInfProvable Ax Γ _
    exact ⟨fun h ↦ .mp h (.of_finitary (.bl_a5a _ _ _)),
      fun h ↦ .mp h (.of_finitary (.bl_a5b _ _ _))⟩
  inf_eq_mul_resid a b := Quotient.inductionOn₂ a b fun φ ψ ↦ by
    rw [← mk_def, ← mk_def, mk_inf]; change mk Ax Γ (.meet φ ψ) = mk Ax Γ (.conj φ (.impl φ ψ))
    exact congrArg (mk Ax Γ) (S5Formula.meet_def φ ψ)
  resid_sup_resid a b := Quotient.inductionOn₂ a b fun φ ψ ↦ by
    refine le_antisymm le_top ?_
    change mk Ax Γ .top ≤ mk Ax Γ (.join (.impl φ ψ) (.impl ψ φ))
    exact mk_le_mk_iff.mpr (.of_finitary (.prelin φ ψ))

private theorem mk_resid (φ ψ : S5Formula P) :
    BLAlgebra.resid (mk Ax Γ φ) (mk Ax Γ ψ) = mk Ax Γ (.impl φ ψ) := by rfl

/-- Verification that `S5AxInfLindenbaum Ax Γ` satisfies double-negation elimination. -/
theorem isMVAlgebra : BLAlgebra.IsMVAlgebra (S5AxInfLindenbaum Ax Γ) :=
  BLAlgebra.isMVAlgebra_iff_neg_neg_le.mpr fun a ↦ Quotient.inductionOn a fun φ ↦ by
    rw [← mk_def, BLAlgebra.neg_def, BLAlgebra.neg_def]
    change BLAlgebra.resid (BLAlgebra.resid (mk Ax Γ φ) (mk Ax Γ .bot)) (mk Ax Γ .bot) ≤ mk Ax Γ φ
    rw [mk_resid, mk_resid, ← S5Formula.neg_def, ← S5Formula.neg_def, mk_le_mk_iff]
    exact .of_finitary (.luk_dn φ)

/-- Canonical `MonadicMVAlgebra` structure on the infinitary Lindenbaum–Tarski quotient
`S5AxInfLindenbaum Ax Γ` with `mExists [φ] = [⋄ φ]` and `mForall [φ] = [□ φ]`. -/
instance instMonadicMVAlgebra : MonadicMVAlgebra (S5AxInfLindenbaum Ax Γ) where
  toMVAlgebra := isMVAlgebra.toMVAlgebra
  mExists := Quotient.map S5Formula.dia fun _ _ h ↦
    s5AxInfLindenbaumSetoid_equiv_iff.mpr <| S5AxInfProvable.iff_intro
      (S5AxInfProvable.dia_mono (.iff_elim_left (s5AxInfLindenbaumSetoid_equiv_iff.mp h)))
      (S5AxInfProvable.dia_mono (.iff_elim_right (s5AxInfLindenbaumSetoid_equiv_iff.mp h)))
  mForall := Quotient.map S5Formula.box fun _ _ h ↦
    s5AxInfLindenbaumSetoid_equiv_iff.mpr <| S5AxInfProvable.iff_intro
      (S5AxInfProvable.box_mono (.iff_elim_left (s5AxInfLindenbaumSetoid_equiv_iff.mp h)))
      (S5AxInfProvable.box_mono (.iff_elim_right (s5AxInfLindenbaumSetoid_equiv_iff.mp h)))
  mForall_imp_self a := Quotient.inductionOn a fun φ ↦ by
    rw [isMVAlgebra.mvImp_toMVAlgebra, isMVAlgebra.mvOne_toMVAlgebra]
    exact BLAlgebra.resid_eq_one_iff.mpr (by
      change mk Ax Γ (.box φ) ≤ mk Ax Γ φ
      exact mk_le_mk_iff.mpr (.of_finitary (.modal_box_counit φ)))
  mForall_imp_mForall a b := Quotient.inductionOn₂ a b fun φ ψ ↦ by
    rw [isMVAlgebra.mvImp_toMVAlgebra, isMVAlgebra.mvImp_toMVAlgebra]
    change mk Ax Γ (.box (.impl φ (.box ψ))) = mk Ax Γ (.impl (.dia φ) (.box ψ))
    rw [mk_eq_mk_iff]
    exact S5AxInfProvable.iff_intro (.of_finitary (.modal_box_imp_left φ (.box ψ)))
      (.impl_trans (.of_finitary (.imp_box_of_isModalComb (.impl (.dia φ) (.box ψ))))
        (.box_mono (.of_finitary (.impl_mono (.modal_dia_unit φ) (.impl_refl (.box ψ))))))
  mForall_mForall_imp a b := Quotient.inductionOn₂ a b fun φ ψ ↦ by
    rw [isMVAlgebra.mvImp_toMVAlgebra, isMVAlgebra.mvImp_toMVAlgebra]
    change mk Ax Γ (.box (.impl (.box φ) ψ)) = mk Ax Γ (.impl (.box φ) (.box ψ))
    rw [mk_eq_mk_iff]
    exact S5AxInfProvable.iff_intro (.of_finitary (.modal_box_imp_right (.box φ) ψ))
      (.impl_trans (.of_finitary (.imp_box_of_isModalComb (.impl (.box φ) (.box ψ))))
        (.box_mono (.of_finitary (.impl_mono (.impl_refl (.box φ)) (.modal_box_counit ψ)))))
  mForall_mExists_sup a b := Quotient.inductionOn₂ a b fun φ ψ ↦ by
    rw [isMVAlgebra.mvSup_toMVAlgebra, isMVAlgebra.mvSup_toMVAlgebra]
    change mk Ax Γ (.box (.join (.dia φ) ψ)) = mk Ax Γ (.join (.dia φ) (.box ψ))
    have hcomm₁ : mk Ax Γ (.join (.dia φ) ψ) = mk Ax Γ (.join ψ (.dia φ)) := by
      rw [← mk_sup, ← mk_sup, sup_comm]
    have hcomm₂ : mk Ax Γ (.join (.box ψ) (.dia φ)) = mk Ax Γ (.join (.dia φ) (.box ψ)) := by
      rw [← mk_sup, ← mk_sup, sup_comm]
    refine le_antisymm ?_ ?_
    · have hbox : mk Ax Γ (.box (.join (.dia φ) ψ)) = mk Ax Γ (.box (.join ψ (.dia φ))) := by
        rw [mk_eq_mk_iff] at hcomm₁ ⊢
        exact S5AxInfProvable.iff_intro (.box_mono (.iff_elim_left hcomm₁))
          (.box_mono (.iff_elim_right hcomm₁))
      rw [hbox, ← hcomm₂, mk_le_mk_iff]
      exact .of_finitary (.modal_box_join ψ (.dia φ))
    · rw [← mk_sup]
      refine sup_le ?_ (mk_le_mk_iff.mpr (.box_mono (.of_finitary (.le_join_right (.dia φ) ψ))))
      rw [mk_le_mk_iff]
      exact .impl_trans (.of_finitary (.imp_box_of_isModalComb (.dia φ)))
        (.box_mono (.of_finitary (.le_join_left (.dia φ) ψ)))
  mExists_mvMul_self a := Quotient.inductionOn a fun φ ↦ by
    rw [isMVAlgebra.mvMul_toMVAlgebra, isMVAlgebra.mvMul_toMVAlgebra]
    change mk Ax Γ (.dia (.conj φ φ)) = mk Ax Γ (.conj (.dia φ) (.dia φ))
    exact mk_eq_mk_iff.mpr (.of_finitary (.modal_dia_conj_self φ))

@[simp, grind =] theorem mk_bot : mk Ax Γ .bot = (mvZero : S5AxInfLindenbaum Ax Γ) :=
  isMVAlgebra.mvZero_toMVAlgebra.symm

@[simp, grind =] theorem mk_top : mk Ax Γ .top = (mvOne : S5AxInfLindenbaum Ax Γ) :=
  isMVAlgebra.mvOne_toMVAlgebra.symm

@[simp, grind =] theorem mk_neg (φ : S5Formula P) : mk Ax Γ (.neg φ) = mvNeg (mk Ax Γ φ) := by
  rw [show (mvNeg (mk Ax Γ φ) : S5AxInfLindenbaum Ax Γ) = BLAlgebra.neg (mk Ax Γ φ) from
    isMVAlgebra.mvNeg_toMVAlgebra _, BLAlgebra.neg_def,
    show (0 : S5AxInfLindenbaum Ax Γ) = mk Ax Γ .bot by rfl, mk_resid, S5Formula.neg_def]

@[simp, grind =] theorem mk_conj (φ ψ : S5Formula P) :
    mk Ax Γ (.conj φ ψ) = mvMul (mk Ax Γ φ) (mk Ax Γ ψ) := by
  rw [← mk_mul]; exact (isMVAlgebra.mvMul_toMVAlgebra _ _).symm

@[simp, grind =] theorem mk_impl (φ ψ : S5Formula P) :
    mk Ax Γ (.impl φ ψ) = mvImp (mk Ax Γ φ) (mk Ax Γ ψ) := by
  rw [← mk_resid]; exact (isMVAlgebra.mvImp_toMVAlgebra _ _).symm

@[simp, grind =] theorem mk_meet (φ ψ : S5Formula P) :
    mk Ax Γ (.meet φ ψ) = mvInf (mk Ax Γ φ) (mk Ax Γ ψ) := by
  rw [← mk_inf]; exact (isMVAlgebra.mvInf_toMVAlgebra _ _).symm

@[simp, grind =] theorem mk_join (φ ψ : S5Formula P) :
    mk Ax Γ (.join φ ψ) = mvSup (mk Ax Γ φ) (mk Ax Γ ψ) := by
  rw [← mk_sup]; exact (isMVAlgebra.mvSup_toMVAlgebra _ _).symm

theorem mvLe_mk_iff {φ ψ : S5Formula P} :
    mvLe (mk Ax Γ φ) (mk Ax Γ ψ) ↔ S5AxInfProvable Ax Γ (.impl φ ψ) :=
  (isMVAlgebra.mvLe_toMVAlgebra_iff _ _).trans mk_le_mk_iff

@[simp, grind =] theorem mk_box (φ : S5Formula P) :
    mk Ax Γ (.box φ) = mForall (mk Ax Γ φ) := by rfl

@[simp, grind =] theorem mk_dia (φ : S5Formula P) :
    mk Ax Γ (.dia φ) = mExists (mk Ax Γ φ) := by rfl

@[simp, grind =] theorem mk_pow (φ : S5Formula P) (n : ℕ) :
    mk Ax Γ (.pow φ n) = mvPow (mk Ax Γ φ) n := by
  induction n with | zero => simp [mvPow_zero] | succ n ih => simp [mvPow_succ, ih]

variable (Ax Γ) in
/-- Evaluating `φ` under the canonical atomic valuation `p ↦ [p]_{Ax, Γ}^∞` yields
`[φ]_{Ax, Γ}^∞`. -/
theorem evalMMV_mk_atom (φ : S5Formula P) :
    S5Formula.evalMMV (fun p ↦ mk Ax Γ (.atom p)) φ = mk Ax Γ φ := by
  induction φ with
  | atom _ | bot => simp
  | conj _ _ ih₁ ih₂ | impl _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ ih | dia _ ih => simp [ih]

theorem mk_eq_mvOne_iff {φ : S5Formula P} :
    mk Ax Γ φ = mvOne ↔ S5AxInfProvable Ax Γ φ := by
  rw [← mk_top, mk_eq_mk_iff]
  exact ⟨fun h ↦ .mp (.of_finitary .top) (.iff_elim_right h),
    fun h ↦ S5AxInfProvable.iff_intro (.of_finitary (.impl_top φ)) (.wk h .top)⟩

@[simp, grind =] theorem mk_eq_one_iff {φ : S5Formula P} :
    (mk Ax Γ φ = (1 : S5AxInfLindenbaum Ax Γ)) ↔ S5AxInfProvable Ax Γ φ := by
  rw [← isMVAlgebra.mvOne_toMVAlgebra]; exact mk_eq_mvOne_iff

/-- Nontriviality of `S5AxInfLindenbaum Ax Γ` is equivalent to consistency
(`¬ S5AxInfProvable Ax Γ ⊥`). -/
theorem nontrivial_iff_not_provable_bot :
    Nontrivial (S5AxInfLindenbaum Ax Γ) ↔ ¬ S5AxInfProvable Ax Γ .bot := by
  rw [nontrivial_iff_mvOne_ne_mvZero, ne_eq, eq_comm, ← mk_bot, mk_eq_mvOne_iff]

/-- Every infinitary bounded-width Lindenbaum–Tarski algebra `S5WidthInfLindenbaum k Γ` satisfies
`HasWidthLe` at bound `k`. -/
theorem hasWidthLe_widthInfLindenbaum (k : ℕ) (Γ : Set (S5Formula P)) :
    HasWidthLe (S5WidthInfLindenbaum k Γ) k := by
  rw [hasWidthLe_iff]
  intro x
  let χ : Fin (k + 1) → S5Formula P := fun i ↦
    Classical.choose (mk_surjective (widthAxiomSet k) Γ (x i))
  have hχ (i : Fin (k + 1)) : mk (widthAxiomSet k) Γ (χ i) = x i :=
    Classical.choose_spec (mk_surjective (widthAxiomSet k) Γ (x i))
  have heq : widthTerm x = S5Formula.evalMMV x (S5Formula.widthAxiom S5Formula.atom) := by
    rw [S5Formula.evalMMV_widthAxiom, widthTerm_def]; simp
  have heval : S5Formula.evalMMV x (S5Formula.widthAxiom S5Formula.atom) =
      mk (widthAxiomSet k) Γ (S5Formula.widthAxiom χ) := by
    rw [← evalMMV_mk_atom (widthAxiomSet k) Γ (S5Formula.widthAxiom χ),
      S5Formula.evalMMV_widthAxiom, S5Formula.evalMMV_widthAxiom]
    simp [evalMMV_mk_atom, hχ]
  rw [heq, heval, mk_eq_mvOne_iff]
  exact .ax_ext (mem_widthAxiomSet.mpr ⟨χ, rfl⟩)

/-- **Lemma 3.9 (repaired)** (`main.tex` lines 550–556): if `Γ` is consistent
(`¬ S5AxInfProvable Ax Γ ⊥`) and `□`-prelinear, then `S5AxInfLindenbaum Ax Γ` is a simple monadic
MV-algebra. -/
theorem isSimpleMonadicMV_of_isBoxPrelinear (hcons : ¬ S5AxInfProvable Ax Γ .bot)
    (hpre : IsBoxPrelinear Γ) : IsSimpleMonadicMV (S5AxInfLindenbaum Ax Γ) := by
  rw [isSimpleMonadicMV_iff_isSimple_existsSubalgebra]
  have hntE : Nontrivial (existsSubalgebra (S5AxInfLindenbaum Ax Γ)) :=
    nontrivial_existsSubalgebra_iff.mpr (nontrivial_iff_not_provable_bot.mpr hcons)
  have hchain : IsMVChain (existsSubalgebra (S5AxInfLindenbaum Ax Γ)) := by
    rw [isMVChain_iff]
    refine ⟨hntE, fun u v ↦ ?_⟩
    obtain ⟨α, hα⟩ := mk_surjective Ax Γ (u : S5AxInfLindenbaum Ax Γ)
    obtain ⟨β, hβ⟩ := mk_surjective Ax Γ (v : S5AxInfLindenbaum Ax Γ)
    have hu : mk Ax Γ (.box α) = (u : S5AxInfLindenbaum Ax Γ) := by
      rw [mk_box, hα]; exact mem_existsSubalgebra_iff_mForall_eq.mp u.2
    have hv : mk Ax Γ (.box β) = (v : S5AxInfLindenbaum Ax Γ) := by
      rw [mk_box, hβ]; exact mem_existsSubalgebra_iff_mForall_eq.mp v.2
    rcases isBoxPrelinear_iff.mp hpre α β with hαβ | hβα
    · left; rw [mvLe_def, Subtype.ext_iff]
      change mvAdd (mvNeg (u : S5AxInfLindenbaum Ax Γ)) (v : S5AxInfLindenbaum Ax Γ) = mvOne
      rw [← mvLe_def, ← hu, ← hv, mvLe_mk_iff]; exact .hyp hαβ
    · right; rw [mvLe_def, Subtype.ext_iff]
      change mvAdd (mvNeg (v : S5AxInfLindenbaum Ax Γ)) (u : S5AxInfLindenbaum Ax Γ) = mvOne
      rw [← mvLe_def, ← hu, ← hv, mvLe_mk_iff]; exact .hyp hβα
  refine isSimple_of_mvChain_pow_archimedean hchain fun u v hpow ↦ ?_
  obtain ⟨α, hα⟩ := mk_surjective Ax Γ (u : S5AxInfLindenbaum Ax Γ)
  obtain ⟨β, hβ⟩ := mk_surjective Ax Γ (v : S5AxInfLindenbaum Ax Γ)
  have hu : mk Ax Γ (.box α) = (u : S5AxInfLindenbaum Ax Γ) := by
    rw [mk_box, hα]; exact mem_existsSubalgebra_iff_mForall_eq.mp u.2
  have hv : mk Ax Γ (.box β) = (v : S5AxInfLindenbaum Ax Γ) := by
    rw [mk_box, hβ]; exact mem_existsSubalgebra_iff_mForall_eq.mp v.2
  have hprem : ∀ n : ℕ,
      S5AxInfProvable Ax Γ (.join (.box .bot) (.impl (.box α) (.pow (.box β) n))) := fun n ↦ by
    have hle : mvLe (mk Ax Γ (.box α)) (mk Ax Γ (.pow (.box β) n)) := by
      rw [hu, mk_pow, hv]
      have hsub : mvLe u (mvPow v n) := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [mvPow_zero]; exact mvLe_one u
        · exact hpow n hn
      have hmap := (existsSubalgebra (S5AxInfLindenbaum Ax Γ)).subtype.map_mvLe hsub
      simpa [MVSubalgebra.subtype_apply, (existsSubalgebra _).subtype.map_mvPow] using hmap
    exact .mp (mvLe_mk_iff.mp hle) (.of_finitary (.le_join_right (.box .bot) _))
  have hconcl : mk Ax Γ (.join (.box .bot) (.impl (.box α) (.conj (.box α) (.box β)))) = mvOne :=
    mk_eq_mvOne_iff.mpr (.box_inf hprem)
  rw [mk_join, mk_box, mk_bot, mForall_mvZero, mvSup_eq_right_of_mvLe (zero_mvLe _),
    mk_impl, mk_conj, hu, hv] at hconcl
  have hle_mul : mvLe (u : S5AxInfLindenbaum Ax Γ) (mvMul (u : S5AxInfLindenbaum Ax Γ)
      (v : S5AxInfLindenbaum Ax Γ)) := mvLe_iff_mvImp_eq_one.mpr hconcl
  exact Subtype.ext (mvLe_antisymm hle_mul (mvMul_le_left _ _))

end S5AxInfLindenbaum

/-- Specialization of repaired Lemma 3.9 to `S5(ℒ)_∞`: if `Γ` is consistent
(`¬ S5InfProvable Γ ⊥`) and `□`-prelinear, then `S5InfLindenbaum Γ` is a simple monadic
MV-algebra. -/
theorem S5InfLindenbaum.isSimpleMonadicMV_of_isBoxPrelinear {P : Type u} {Γ : Set (S5Formula P)}
    (hcons : ¬ S5InfProvable Γ .bot) (hpre : IsBoxPrelinear Γ) :
    IsSimpleMonadicMV (S5InfLindenbaum Γ) :=
  S5AxInfLindenbaum.isSimpleMonadicMV_of_isBoxPrelinear (s5InfProvable_iff.not.mp hcons) hpre

/-- Counterexample to the unguarded statement of Lemma 3.9 (`main.tex` lines 550–552) omitting
consistency: `Γ = Set.univ` is a `□`-prelinear theory of `S5(ℒ)_∞`, yet `S5InfLindenbaum Set.univ`
is trivial (`Subsingleton`), fails to be simple (`¬ IsSimpleMonadicMV`), and has empty
maximal-filter space (`IsEmpty (MaxMVFilter _)`). -/
theorem unguarded_boxPrelinear_lindenbaum_not_simple :
    let Γ : Set (S5Formula PUnit) := Set.univ
    IsInfTheory Γ ∧ IsBoxPrelinear Γ ∧ Subsingleton (S5InfLindenbaum Γ) ∧
      ¬ IsSimpleMonadicMV (S5InfLindenbaum Γ) ∧ IsEmpty (MaxMVFilter (S5InfLindenbaum Γ)) := by
  let Γ : Set (S5Formula PUnit) := Set.univ
  have hsub : Subsingleton (S5InfLindenbaum Γ) := ⟨fun a b ↦ Quotient.inductionOn₂ a b fun φ ψ ↦
    Quotient.sound (s5AxInfLindenbaumSetoid_equiv_iff.mpr (.hyp trivial))⟩
  refine ⟨isInfTheory_iff.mpr fun _ _ ↦ trivial, isBoxPrelinear_iff.mpr fun _ _ ↦ Or.inl trivial,
    hsub, fun hS ↦ ?_, ⟨fun M ↦ ?_⟩⟩
  · exact not_nontrivial_iff_subsingleton.mpr hsub (isSimpleMonadicMV_iff.mp hS).1
  · exact (MVAlgebra.Filter.isProper_iff M.1).mp M.2.isProper
      (Subsingleton.elim (mvOne : S5InfLindenbaum Γ) mvZero ▸ M.1.mvOne_mem)

end InfinitaryLindenbaum

/-! ### Section 2: Strong Standard Completeness for `S5(ℒ)_∞` and `S5(ℒ)_∞'` -/

section InfinitaryGeneralCompleteness

private theorem not_bot_of_not_provable {P : Type u} {Ax Γ : Set (S5Formula P)}
    {φ : S5Formula P} (h : ¬ S5AxInfProvable Ax Γ φ) : ¬ S5AxInfProvable Ax Γ .bot :=
  fun hbot ↦ h (.mp hbot (.of_finitary (.bl_a7 φ)))

/-- **Theorem 3.11** (`main.tex` lines 574–583): `S5(ℒ)_∞` is strongly complete with respect to
`S5([0, 1]_Ł)` over countable sets of atomic propositional variables, i.e.
`Γ ⊢_{S5(ℒ)_∞} φ ↔ Γ ⊨_{S5([0, 1]_Ł)} φ`. -/
theorem S5InfProvable.iff_s5EntailsStd {P : Type u} [Countable P]
    {Γ : Set (S5Formula P)} {φ : S5Formula P} :
    S5InfProvable Γ φ ↔ S5EntailsStd Γ φ := by
  refine ⟨S5InfProvable.sound_std, fun hent ↦ ?_⟩
  rw [s5EntailsStd_iff] at hent
  by_contra hnot
  obtain ⟨Γ_star, hsub, _, hpre, hnot_star⟩ := S5InfProvable.exists_isBoxPrelinear_extension hnot
  have hcons : ¬ S5InfProvable Γ_star .bot := by
    rw [s5InfProvable_iff]; exact not_bot_of_not_provable (s5InfProvable_iff.not.mp hnot_star)
  have hS : IsSimpleMonadicMV (S5InfLindenbaum Γ_star) :=
    S5InfLindenbaum.isSimpleMonadicMV_of_isBoxPrelinear hcons hpre
  obtain ⟨hne, h, _⟩ := simple_monadic_monadicMVHom_standard hS
  let _ : Nonempty (MaxMVFilter (S5InfLindenbaum Γ_star)) := hne
  let _ : MonadicMVAlgebra (StandardFunctionalMMV (MaxMVFilter (S5InfLindenbaum Γ_star))) :=
    FunctionalMMV.ofUnitInterval (MaxMVFilter (S5InfLindenbaum Γ_star))
  let v : P → StandardFunctionalMMV (MaxMVFilter (S5InfLindenbaum Γ_star)) :=
    fun p ↦ h (S5AxInfLindenbaum.mk ∅ Γ_star (.atom p))
  have hv_eval (ψ : S5Formula P) :
      @S5Formula.evalMMV P (StandardFunctionalMMV (MaxMVFilter (S5InfLindenbaum Γ_star)))
        (FunctionalMMV.ofUnitInterval (MaxMVFilter (S5InfLindenbaum Γ_star))) v ψ =
      h (S5AxInfLindenbaum.mk ∅ Γ_star ψ) := by
    change S5Formula.evalMMV (h ∘ fun p ↦ S5AxInfLindenbaum.mk ∅ Γ_star (.atom p)) ψ = _
    rw [← h.map_evalMMV, S5AxInfLindenbaum.evalMMV_mk_atom]
  let K : S5Model.{u, 0, u} P unitInterval := standardFunctionalToS5Model v
  have hK : K.IsSafe := S5Model.isSafe_unitInterval K
  have hmod : K.IsModelOf hK Γ := by
    rw [S5Model.isModelOf_iff]
    intro ψ hψ M
    have heq : hK.truthValue ψ M =
        (@S5Formula.evalMMV P _ (FunctionalMMV.ofUnitInterval _) v ψ) M :=
      truthValue_standardFunctionalToS5Model_ofUnitInterval v ψ M
    rw [heq, hv_eval ψ, S5AxInfLindenbaum.mk_eq_mvOne_iff.mpr (.hyp (hsub hψ)), h.map_mvOne,
      FunctionalMMV.mvOne_apply]
  have hφ : h (S5AxInfLindenbaum.mk ∅ Γ_star φ) = mvOne := by
    refine FunctionalMMV.ext fun M ↦ ?_
    have heq : hK.truthValue φ M =
        (@S5Formula.evalMMV P _ (FunctionalMMV.ofUnitInterval _) v φ) M :=
      truthValue_standardFunctionalToS5Model_ofUnitInterval v φ M
    rw [← hv_eval φ, ← heq]
    exact (S5Model.modelsFormula_iff hK).mp (hent K hK hmod) M
  have hφ_one : S5AxInfLindenbaum.mk ∅ Γ_star φ = mvOne :=
    ‹Function.Injective h› (hφ.trans h.map_mvOne.symm)
  exact hnot_star (s5InfProvable_iff.mpr (S5AxInfLindenbaum.mk_eq_mvOne_iff.mp hφ_one))

/-- **Theorem 3.12** (`main.tex` lines 593–602): `S5(ℒ)_∞` and Kułacka's unboxed infinitary
calculus `S5(ℒ)_∞'` prove the exact same consequences over countable propositional variables. -/
theorem S5InfProvable.iff_s5InfPrimeProvable {P : Type u} [Countable P]
    {Γ : Set (S5Formula P)} {φ : S5Formula P} :
    S5InfProvable Γ φ ↔ S5InfPrimeProvable Γ φ :=
  ⟨S5InfProvable.to_prime, fun h ↦ S5InfProvable.iff_s5EntailsStd.mpr h.sound_std⟩

/-- Strong standard completeness of Kułacka's unboxed infinitary calculus `S5(ℒ)_∞'` over
countable propositional variables: `Γ ⊢_{S5(ℒ)_∞'} φ ↔ Γ ⊨_{S5([0, 1]_Ł)} φ`. -/
theorem S5InfPrimeProvable.iff_s5EntailsStd {P : Type u} [Countable P]
    {Γ : Set (S5Formula P)} {φ : S5Formula P} :
    S5InfPrimeProvable Γ φ ↔ S5EntailsStd Γ φ :=
  (S5InfProvable.iff_s5InfPrimeProvable).symm.trans S5InfProvable.iff_s5EntailsStd

end InfinitaryGeneralCompleteness

/-! ### Section 3: Bounded-Width Infinitary Strong Standard Completeness (`S5_k(ℒ)_∞`) -/

section InfinitaryWidthCompleteness

/-- **Theorem 3.15** (`main.tex` lines 624–633): `S5_k(ℒ)_∞` is strongly complete with respect to
`S5_k([0, 1]_Ł)` over countable propositional variables, i.e., for every `k : ℕ`,
`Γ ⊢_{S5_k(ℒ)_∞} φ ↔ Γ ⊨_{S5_k([0, 1]_Ł)} φ`. -/
theorem S5WidthInfProvable.iff_s5WidthEntailsStd {P : Type u} [Countable P] (k : ℕ)
    {Γ : Set (S5Formula P)} {φ : S5Formula P} :
    S5WidthInfProvable k Γ φ ↔ S5WidthEntailsStd k Γ φ := by
  refine ⟨S5WidthInfProvable.sound_std, fun hent ↦ ?_⟩
  rw [s5WidthEntailsStd_iff] at hent
  by_contra hnot
  obtain ⟨Γ_star, hsub, _, hpre, hnot_star⟩ :=
    S5AxInfProvable.exists_isBoxPrelinear_extension (s5WidthInfProvable_iff.not.mp hnot)
  have hcons : ¬ S5AxInfProvable (widthAxiomSet k) Γ_star .bot :=
    not_bot_of_not_provable hnot_star
  have hS : IsSimpleMonadicMV (S5WidthInfLindenbaum k Γ_star) :=
    S5AxInfLindenbaum.isSimpleMonadicMV_of_isBoxPrelinear hcons hpre
  obtain ⟨⟨r, hr_pos, hr_le, h, h_inj⟩, _⟩ :=
    simple_widthLe_embedding_standard hS (S5AxInfLindenbaum.hasWidthLe_widthInfLindenbaum k Γ_star)
  let _ : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
  let _ : MonadicMVAlgebra (StandardFunctionalMMV (Fin r)) := FunctionalMMV.ofUnitInterval (Fin r)
  let v : P → StandardFunctionalMMV (Fin r) :=
    fun p ↦ h (S5AxInfLindenbaum.mk (widthAxiomSet k) Γ_star (.atom p))
  have hv_eval (ψ : S5Formula P) :
      @S5Formula.evalMMV P (StandardFunctionalMMV (Fin r)) (FunctionalMMV.ofUnitInterval (Fin r))
        v ψ = h (S5AxInfLindenbaum.mk (widthAxiomSet k) Γ_star ψ) := by
    change S5Formula.evalMMV (h ∘ fun p ↦ S5AxInfLindenbaum.mk (widthAxiomSet k) Γ_star (.atom p))
      ψ = _
    rw [← h.map_evalMMV, S5AxInfLindenbaum.evalMMV_mk_atom]
  let K : S5Model.{u, 0, u} P unitInterval :=
    ⟨ULift.{u} (Fin r), ⟨ULift.up ⟨0, hr_pos⟩⟩, fun x p ↦ v p x.down⟩
  have hK : K.IsSafe := S5Model.isSafe_unitInterval K
  have hcard : Cardinal.mk K.X ≤ (k : Cardinal.{u}) := by
    rw [cardinal_mk_le_nat_iff]
    refine ⟨inferInstance, ?_⟩
    change Nat.card (ULift.{u} (Fin r)) ≤ k
    rw [Nat.card_ulift, Nat.card_fin]
    exact hr_le
  have hK_eq_pull (ψ : S5Formula P) (x : ULift.{u} (Fin r)) :
      hK.truthValue ψ x = h (S5AxInfLindenbaum.mk (widthAxiomSet k) Γ_star ψ) x.down := by
    rw [← hv_eval ψ, ← truthValue_standardFunctionalToS5Model_ofUnitInterval v ψ x.down]
    induction ψ generalizing x with
    | atom p => simp [K]
    | bot => simp
    | conj ψ₁ ψ₂ ih₁ ih₂ => simp [ih₁ x, ih₂ x]
    | impl ψ₁ ψ₂ ih₁ ih₂ => simp [ih₁ x, ih₂ x]
    | box ψ₀ ih =>
      rw [S5Model.IsSafe.truthValue_unitInterval_box, S5Model.IsSafe.truthValue_unitInterval_box]
      exact le_antisymm
        (le_iInf fun i ↦ (iInf_le _ (ULift.up i)).trans_eq (ih (ULift.up i)))
        (le_iInf fun y ↦ (iInf_le _ y.down).trans_eq (ih y).symm)
    | dia ψ₀ ih =>
      rw [S5Model.IsSafe.truthValue_unitInterval_dia, S5Model.IsSafe.truthValue_unitInterval_dia]
      exact le_antisymm
        (iSup_le fun y ↦ (ih y).le.trans (le_iSup _ y.down))
        (iSup_le fun i ↦ (ih (ULift.up i)).symm.le.trans (le_iSup _ (ULift.up i)))
  have hmod : K.IsModelOf hK Γ := by
    rw [S5Model.isModelOf_iff]
    intro ψ hψ x
    rw [hK_eq_pull ψ x, S5AxInfLindenbaum.mk_eq_mvOne_iff.mpr (.hyp (hsub hψ)), h.map_mvOne,
      FunctionalMMV.mvOne_apply]
  have hφ : h (S5AxInfLindenbaum.mk (widthAxiomSet k) Γ_star φ) = mvOne := by
    refine FunctionalMMV.ext fun i ↦ ?_
    have hm := (S5Model.modelsFormula_iff hK).mp (hent K hcard hK hmod) (ULift.up i)
    simpa [hK_eq_pull φ (ULift.up i), FunctionalMMV.mvOne_apply] using hm
  have hφ_one : S5AxInfLindenbaum.mk (widthAxiomSet k) Γ_star φ = mvOne :=
    h_inj (hφ.trans h.map_mvOne.symm)
  exact hnot_star (S5AxInfLindenbaum.mk_eq_mvOne_iff.mp hφ_one)

end InfinitaryWidthCompleteness

/-! ### Section 4: Strict Separation and Non-Vacuity Witnesses -/

section NonVacuityAndSeparation

@[instance_reducible]
private def idMonadicMVAlgebra (A : Type*) [MVAlgebra A] : MonadicMVAlgebra A where
  mExists := id
  mForall := id
  mForall_imp_self x := mvImp_self x
  mForall_imp_mForall _ _ := rfl
  mForall_mForall_imp _ _ := rfl
  mForall_mExists_sup _ _ := rfl
  mExists_mvMul_self _ := rfl

/-- Degeneracy at width `k = 0`: `S5_0(ℒ)_∞` derives falsity `⊥`. -/
theorem S5WidthInfProvable.zero_bot {P : Type u} {Γ : Set (S5Formula P)} :
    S5WidthInfProvable 0 Γ .bot :=
  s5WidthInfProvable_iff.mpr (.of_finitary (s5WidthProvable_iff.mp S5WidthProvable.zero_bot))

/-- Syntactic consistency of `S5(ℒ)_∞`: `⊥` is unprovable from `∅`. -/
theorem S5InfProvable.not_provable_empty_bot {P : Type u} :
    ¬ S5InfProvable (∅ : Set (S5Formula P)) .bot := fun h ↦ by
  let K : S5Model.{u, 0, u} P unitInterval := ⟨ULift.{u} PUnit, ⟨⟨PUnit.unit⟩⟩, fun _ _ ↦ mvZero⟩
  have hK := S5Model.isSafe_unitInterval K
  have hbot := (s5EntailsStd_iff.mp h.sound_std) K hK
    ((S5Model.isModelOf_iff hK).mpr fun _ hmem _ ↦ False.elim (Set.notMem_empty _ hmem))
  have hbot0 := (S5Model.modelsFormula_iff hK).mp hbot ⟨PUnit.unit⟩
  rw [hK.truthValue_bot] at hbot0
  exact (nontrivial_iff_mvOne_ne_mvZero.mp (isMVChain_iff.mp isMVChain_unitInterval).1) hbot0.symm

/-- Syntactic consistency of `S5_k(ℒ)_∞` for every positive width bound `1 ≤ k`. -/
theorem S5WidthInfProvable.not_provable_empty_bot {P : Type u} {k : ℕ} (hk : 1 ≤ k) :
    ¬ S5WidthInfProvable k (∅ : Set (S5Formula P)) .bot := fun h ↦ by
  let K : S5Model.{u, 0, u} P unitInterval := ⟨ULift.{u} PUnit, ⟨⟨PUnit.unit⟩⟩, fun _ _ ↦ mvZero⟩
  have hcard : Cardinal.mk K.X ≤ (k : Cardinal.{u}) := by
    rw [cardinal_mk_le_nat_iff]; exact ⟨inferInstance, by simpa using hk⟩
  have hK := S5Model.isSafe_unitInterval K
  have hbot := (s5WidthEntailsStd_iff.mp h.sound_std) K hcard hK
    ((S5Model.isModelOf_iff hK).mpr fun _ hmem _ ↦ False.elim (Set.notMem_empty _ hmem))
  have hbot0 := (S5Model.modelsFormula_iff hK).mp hbot ⟨PUnit.unit⟩
  rw [hK.truthValue_bot] at hbot0
  exact (nontrivial_iff_mvOne_ne_mvZero.mp (isMVChain_iff.mp isMVChain_unitInterval).1) hbot0.symm

/-- Strict width hierarchy in `S5_k(ℒ)_∞`: `(W_k)` holds in `S5_k(ℒ)_∞` and fails in
`S5_{k+1}(ℒ)_∞`. -/
theorem S5WidthInfProvable.not_provable_empty_succ_widthAxiom (k : ℕ) :
    S5WidthInfProvable k (∅ : Set (S5Formula (Fin (k + 1)))) (S5Formula.widthAxiom S5Formula.atom) ∧
      ¬ S5WidthInfProvable (k + 1) (∅ : Set (S5Formula (Fin (k + 1))))
        (S5Formula.widthAxiom S5Formula.atom) :=
  ⟨s5WidthInfProvable_iff.mpr (.ax_ext (mem_widthAxiomSet.mpr ⟨S5Formula.atom, rfl⟩)),
   fun h ↦ not_s5WidthEntailsStd_succ_widthAxiom k h.sound_std⟩

/-- Strict separation of `S5(ℒ)_∞` from finitary `S5(ℒ)`: on the infinite Archimedean premise
set `Γ = {p₀ → p₁^n | n : ℕ}` and `φ = p₀ → (p₀ * p₁)`, `Γ ⊢_{S5(ℒ)_∞} φ` holds whereas
`Γ ⊬_{S5(ℒ)} φ`. -/
theorem S5InfProvable.strict_extension_witness :
    ∃ (Γ : Set (S5Formula (Fin 2))) (φ : S5Formula (Fin 2)),
      S5InfProvable Γ φ ∧ ¬ S5Provable Γ φ := by
  obtain ⟨Γ, φ, hent, hnot⟩ := S5EntailsStd_not_implies_s5Provable
  exact ⟨Γ, φ, S5InfProvable.iff_s5EntailsStd.mpr hent, hnot⟩

/-- Strict separation of `S5_k(ℒ)_∞` from finitary `S5_k(ℒ)` for every positive width `1 ≤ k`:
on `Γ = {p₀ → p₁^n | n : ℕ}` and `φ = p₀ → (p₀ * p₁)`, `Γ ⊢_{S5_k(ℒ)_∞} φ` holds whereas
`Γ ⊬_{S5_k(ℒ)} φ`. -/
theorem S5WidthInfProvable.strict_extension_witness {k : ℕ} (hk : 1 ≤ k) :
    ∃ (Γ : Set (S5Formula (Fin 2))) (φ : S5Formula (Fin 2)),
      S5WidthInfProvable k Γ φ ∧ ¬ S5WidthProvable k Γ φ := by
  let Γ : Set (S5Formula (Fin 2)) := Set.range fun n : ℕ ↦ .impl (.atom 0) (.pow (.atom 1) n)
  let φ : S5Formula (Fin 2) := .impl (.atom 0) (.conj (.atom 0) (.atom 1))
  refine ⟨Γ, φ, ?_, fun hprov ↦ ?_⟩
  · refine (S5WidthInfProvable.iff_s5WidthEntailsStd k).mpr ?_
    rw [s5WidthEntailsStd_iff]
    intro K _ hK hmod
    rw [S5Model.modelsFormula_iff]
    intro x
    rw [hK.truthValue_impl, hK.truthValue_conj, ← mvLe_iff_mvImp_eq_one]
    by_cases hw : K.e x 1 = mvOne
    · rw [hK.truthValue_atom, hK.truthValue_atom, hw, mvMul_one]; exact mvLe_refl _
    · have hw_lt : (K.e x 1 : ℝ) < 1 :=
        lt_of_le_of_ne (K.e x 1).2.2 fun h ↦ hw (Subtype.ext (h.trans coe_mvOne_icc.symm))
      have hpos : (0 : ℝ) < 1 - (K.e x 1 : ℝ) := sub_pos.mpr hw_lt
      obtain ⟨n, hn⟩ := exists_nat_ge (1 / (1 - (K.e x 1 : ℝ)))
      have hprod : 1 ≤ (n : ℝ) * (1 - (K.e x 1 : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_right hn hpos.le
        rwa [one_div, inv_mul_cancel₀ hpos.ne'] at hm
      have hpow0 : mvPow (K.e x 1) n = mvZero := by
        have hns : mvNSMul n (mvNeg (K.e x 1)) = mvOne := by
          apply Subtype.ext
          rw [coe_mvOne_icc]
          have hle1 : (1 : ℝ) ≤ min ((n : ℝ) * ((mvNeg (K.e x 1) : unitInterval) : ℝ)) 1 :=
            le_min (by rw [coe_mvNeg_icc]; linarith) le_rfl
          have hnsmul : ∀ m : ℕ, ((mvNSMul m (mvNeg (K.e x 1)) : unitInterval) : ℝ) =
              min ((m : ℝ) * ((mvNeg (K.e x 1) : unitInterval) : ℝ)) 1 := fun m ↦ by
            induction m with
            | zero => simp [coe_mvZero_icc]
            | succ m ih =>
              rw [mvNSMul_succ, coe_mvAdd_icc, ih]
              change min (min _ 1 + _) 1 = min (((m + 1 : ℕ) : ℝ) * _) 1
              rcases le_total ((m : ℝ) * ((mvNeg (K.e x 1) : unitInterval) : ℝ)) 1 with hm | hm
              · rw [min_eq_left hm]; congr 1; push_cast; ring
              · rw [min_eq_right hm, min_eq_right (le_add_of_nonneg_right (mvNeg (K.e x 1)).2.1),
                  min_eq_right (by push_cast; nlinarith [(mvNeg (K.e x 1)).2.1])]
          rw [hnsmul n]
          exact le_antisymm (min_le_right _ _) hle1
        rw [← mvNeg_neg (mvPow _ n), mvNeg_mvPow, hns, mvNeg_one]
      have hmem := (S5Model.isModelOf_iff hK).mp hmod
        (.impl (.atom 0) (.pow (.atom 1) n)) ⟨n, rfl⟩ x
      rw [hK.truthValue_impl, hK.truthValue_pow, hK.truthValue_atom, hK.truthValue_atom, hpow0,
        mvImp_zero] at hmem
      have hu0 : K.e x 0 = mvZero := by
        have h := congrArg mvNeg hmem; rwa [mvNeg_neg, mvNeg_one] at h
      rw [hK.truthValue_atom, hu0]; exact zero_mvLe _
  · let _ : MonadicMVAlgebra ChangChain := idMonadicMVAlgebra ChangChain
    have hWk (x : Fin (k + 1) → ChangChain) :
        S5Formula.evalMMV x (S5Formula.widthAxiom S5Formula.atom) = mvOne := by
      rw [S5Formula.evalMMV_widthAxiom, ← mvLe_iff_mvImp_eq_one, ofAsResiduatedLattice_le_iff]
      let p₀ : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} :=
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.mpr Nat.zero_lt_one⟩
      refine (Finset.inf_le (Finset.mem_univ p₀)).trans ?_
      simp only [S5Formula.evalMMV_atom]
      change toAsResiduatedLattice (mvSup (x p₀.1.1) (x p₀.1.2)) ≤ _
      rw [toAsResiduatedLattice_mvSup]
      exact sup_le (Finset.le_sup (f := fun i : Fin (k + 1) ↦ toAsResiduatedLattice (x i))
          (Finset.mem_univ p₀.1.1))
        (Finset.le_sup (f := fun i : Fin (k + 1) ↦ toAsResiduatedLattice (x i))
          (Finset.mem_univ p₀.1.2))
    let v : Fin 2 → ChangChain := fun i ↦ if i = 0 then ChangChain.eps else mvNeg ChangChain.eps
    have hv_Γ : ∀ ψ ∈ Γ, S5Formula.evalMMV v ψ = mvOne := by
      rintro _ ⟨n, rfl⟩
      rw [S5Formula.evalMMV_impl, S5Formula.evalMMV_atom, S5Formula.evalMMV_pow,
        S5Formula.evalMMV_atom, ← mvLe_iff_mvImp_eq_one]
      have hinf := mvNeg_mvLe_mvNeg_iff.mpr
        ((isInfinitesimal_iff_forall_mvNSMul_le_mvNeg ChangChain.eps).mp
          ChangChain.isInfinitesimal_eps n)
      rwa [mvNeg_neg, mvNeg_mvNSMul] at hinf
    have hφ := (S5WidthProvable.iff_forall_evalMMV_eq_one.mp hprov) ChangChain hWk v hv_Γ
    rw [S5Formula.evalMMV_impl, S5Formula.evalMMV_conj, S5Formula.evalMMV_atom,
      S5Formula.evalMMV_atom] at hφ
    change mvImp ChangChain.eps (mvMul ChangChain.eps (mvNeg ChangChain.eps)) = mvOne at hφ
    rw [mvMul_mvNeg_self, mvImp_zero] at hφ
    have h0 := congrArg mvNeg hφ
    rw [mvNeg_neg, mvNeg_one] at h0
    exact ChangChain.eps_ne_mvZero h0

end NonVacuityAndSeparation

end Papers.arxiv_2408_04757
