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

public import Papers.arxiv_2408_04757.S5HilbertSoundness
public import PaperLib.Logic.Propositional.BasicLogic.LindenbaumAlgebra

/-!
# Lindenbaum–Tarski Monadic MV-Algebras and Equivalent Algebraic Semantics

Formalizes the Lindenbaum–Tarski quotient algebra `S5AxLindenbaum Ax Γ` for any axiomatic
extension `Ax` of `S5(ℒ)`, its `MonadicMVAlgebra` structure, universal evaluation homomorphism
bijection `S5AxLindenbaum.homEquiv`, algebraic soundness and completeness for `S5AxProvable`,
embedding of Basic Logic tautologies (`S5AxProvable.of_blProvable_empty`), equivalent algebraic
semantics translations for `S5(ℒ)` and `S5_k(ℒ)`, consistency, and strict separation of `S5_k(ℒ)`
from `S5(ℒ)` via `(W_k)` countermodels, proved completely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_04757.s5AxLindenbaumSetoid`, `S5AxLindenbaum`, `S5Lindenbaum`,
  `S5WidthLindenbaum`: provable bi-implication setoid and Lindenbaum–Tarski quotient algebras for
  `S5AxProvable Ax Γ`, `S5Provable Γ`, and `S5WidthProvable k Γ`.
- `Papers.arxiv_2408_04757.S5AxLindenbaum.instMonadicMVAlgebra`, `S5AxLindenbaum.lift`,
  `S5AxLindenbaum.homEquiv`: monadic MV-algebra instance on `S5AxLindenbaum Ax Γ` and universal
  quotient bijection with valuations validating `Ax` and `Γ`.
- `Papers.arxiv_2408_04757.S5AxProvable.evalMMV_eq_one`, `S5AxProvable.of_blProvable_empty`,
  `S5AxProvable.listMeet_iff`, `S5AxProvable.iff_forall_evalMMV_eq_one`: algebraic soundness,
  propositional BL embedding, finite syntactic conjunctions, and algebraic completeness.
- `Papers.arxiv_2408_04757.S5Provable.iff_forall_evalMMV_eq_one`,
  `S5Provable.iff_forall_evalMMV_eq_one_ulift`, `S5Provable.equational_consequence_iff`,
  `S5Provable.iff_top_interderivable`, `S5WidthProvable.iff_forall_evalMMV_eq_one`,
  `S5WidthProvable.equational_consequence_iff`: equivalent algebraic semantics translations for
  `S5(ℒ)` and `S5_k(ℒ)`.
- `Papers.arxiv_2408_04757.S5Provable.not_provable_empty_bot`,
  `S5WidthProvable.not_provable_empty_bot`, `S5Provable.not_provable_empty_widthAxiom`:
  consistency of `S5(ℒ)` and `S5_k(ℒ)` (`1 ≤ k`) and strict separation of `(W_k)` from `S5(ℒ)`.

## Source correspondence

Corresponds to Castaño, Díaz Varela, and Savoy (`arXiv:2408.04757v1`,
`main.tex`):
- Section 2.2 (`main.tex` lines 297–303): equivalent algebraic semantics of `S5(ℒ)` and `𝕄𝕄𝕍`.
- Section 2.3 (`main.tex` lines 321–330): Lindenbaum algebra and equivalent algebraic semantics of
  `S5_k(ℒ)` and `𝕄𝕄𝕍_k`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_04757

open MVAlgebra MonadicMVAlgebra PaperLib PaperLib.MVAlgebra

universe u v w

/-! ### Section 1: Lindenbaum–Tarski `MonadicMVAlgebra` `S5AxLindenbaum` -/

/-- Provable bi-implication setoid `φ ≡_{Ax, Γ} ψ` on `S5Formula P`. -/
def s5AxLindenbaumSetoid {P : Type u} (Ax Γ : Set (S5Formula P)) : Setoid (S5Formula P) where
  r φ ψ := S5AxProvable Ax Γ (.iff φ ψ)
  iseqv :=
    { refl := fun φ ↦ S5AxProvable.iff_intro (.impl_refl φ) (.impl_refl φ)
      symm := fun h ↦ S5AxProvable.iff_intro (.iff_elim_right h) (.iff_elim_left h)
      trans := fun h₁ h₂ ↦ S5AxProvable.iff_intro
        (.impl_trans (.iff_elim_left h₁) (.iff_elim_left h₂))
        (.impl_trans (.iff_elim_right h₂) (.iff_elim_right h₁)) }

@[simp] theorem s5AxLindenbaumSetoid_r {P : Type u} {Ax Γ : Set (S5Formula P)}
    {φ ψ : S5Formula P} :
    (s5AxLindenbaumSetoid Ax Γ).r φ ψ ↔ S5AxProvable Ax Γ (.iff φ ψ) := by rfl

/-- Characterization of equivalence in `s5AxLindenbaumSetoid Ax Γ` via provable bi-implication. -/
theorem s5AxLindenbaumSetoid_equiv_iff {P : Type u} {Ax Γ : Set (S5Formula P)}
    {φ ψ : S5Formula P} :
    @HasEquiv.Equiv (S5Formula P) (@instHasEquivOfSetoid _ (s5AxLindenbaumSetoid Ax Γ)) φ ψ ↔
      S5AxProvable Ax Γ (.iff φ ψ) := by rfl

/-- Lindenbaum–Tarski quotient algebra `Fm / ≡_{Ax, Γ}` of an axiomatic extension `Ax` of `S5(ℒ)`
over a theory `Γ`. -/
abbrev S5AxLindenbaum {P : Type u} (Ax Γ : Set (S5Formula P)) : Type u :=
  Quotient (s5AxLindenbaumSetoid Ax Γ)

/-- Lindenbaum–Tarski algebra of `S5(ℒ)` over `Γ`. -/
abbrev S5Lindenbaum {P : Type u} (Γ : Set (S5Formula P)) : Type u := S5AxLindenbaum ∅ Γ

/-- Lindenbaum–Tarski algebra of `S5_k(ℒ)` over `Γ`. -/
abbrev S5WidthLindenbaum {P : Type u} (k : ℕ) (Γ : Set (S5Formula P)) : Type u :=
  S5AxLindenbaum (widthAxiomSet k) Γ

namespace S5AxLindenbaum
variable {P : Type u} {Ax Γ : Set (S5Formula P)}

/-- Equivalence class `[φ]_{Ax, Γ}` of `φ` in `S5AxLindenbaum Ax Γ`. -/
def mk (Ax Γ : Set (S5Formula P)) (φ : S5Formula P) : S5AxLindenbaum Ax Γ :=
  Quotient.mk (s5AxLindenbaumSetoid Ax Γ) φ

theorem mk_def (Ax Γ : Set (S5Formula P)) (φ : S5Formula P) :
    mk Ax Γ φ = Quotient.mk (s5AxLindenbaumSetoid Ax Γ) φ := by rfl

/-- Surjectivity of the canonical quotient map `mk Ax Γ : S5Formula P → S5AxLindenbaum Ax Γ`. -/
theorem mk_surjective (Ax Γ : Set (S5Formula P)) : Function.Surjective (mk Ax Γ) :=
  Quotient.mk_surjective

@[simp, grind =] theorem mk_eq_mk_iff {φ ψ : S5Formula P} :
    mk Ax Γ φ = mk Ax Γ ψ ↔ S5AxProvable Ax Γ (.iff φ ψ) := by
  rw [mk_def, mk_def]; exact Quotient.eq.trans s5AxLindenbaumSetoid_equiv_iff

/-- Partial order on `S5AxLindenbaum Ax Γ` induced by provable implication. -/
instance instPartialOrder : PartialOrder (S5AxLindenbaum Ax Γ) where
  le := Quotient.lift₂ (fun φ ψ ↦ S5AxProvable Ax Γ (.impl φ ψ)) fun _ _ _ _ hφ hψ ↦ propext
    ⟨fun h ↦ S5AxProvable.impl_trans (.iff_elim_right (s5AxLindenbaumSetoid_equiv_iff.mp hφ))
        (.impl_trans h (.iff_elim_left (s5AxLindenbaumSetoid_equiv_iff.mp hψ))),
     fun h ↦ S5AxProvable.impl_trans (.iff_elim_left (s5AxLindenbaumSetoid_equiv_iff.mp hφ))
        (.impl_trans h (.iff_elim_right (s5AxLindenbaumSetoid_equiv_iff.mp hψ)))⟩
  le_refl a := Quotient.inductionOn a S5AxProvable.impl_refl
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ S5AxProvable.impl_trans
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h₁ h₂ ↦
    Quotient.sound (s5AxLindenbaumSetoid_equiv_iff.mpr (S5AxProvable.iff_intro h₁ h₂))

@[simp, grind =] theorem mk_le_mk_iff {φ ψ : S5Formula P} :
    mk Ax Γ φ ≤ mk Ax Γ ψ ↔ S5AxProvable Ax Γ (.impl φ ψ) := by rfl

/-- Lattice structure on `S5AxLindenbaum Ax Γ` with join `∨` and meet `∧`. -/
instance instLattice : Lattice (S5AxLindenbaum Ax Γ) where
  sup := Quotient.map₂ S5Formula.join fun _ _ hφ _ _ hψ ↦
    s5AxLindenbaumSetoid_equiv_iff.mpr <|
      S5AxProvable.iff_intro
        (.join_le
          (.impl_trans (.iff_elim_left (s5AxLindenbaumSetoid_equiv_iff.mp hφ))
            (.le_join_left _ _))
          (.impl_trans (.iff_elim_left (s5AxLindenbaumSetoid_equiv_iff.mp hψ))
            (.le_join_right _ _)))
        (.join_le
          (.impl_trans (.iff_elim_right (s5AxLindenbaumSetoid_equiv_iff.mp hφ))
            (.le_join_left _ _))
          (.impl_trans (.iff_elim_right (s5AxLindenbaumSetoid_equiv_iff.mp hψ))
            (.le_join_right _ _)))
  le_sup_left a b := Quotient.inductionOn₂ a b S5AxProvable.le_join_left
  le_sup_right a b := Quotient.inductionOn₂ a b S5AxProvable.le_join_right
  sup_le a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ S5AxProvable.join_le
  inf := Quotient.map₂ S5Formula.meet fun _ _ hφ _ _ hψ ↦
    s5AxLindenbaumSetoid_equiv_iff.mpr <|
      S5AxProvable.iff_intro
        (.le_meet
          (.impl_trans (.meet_le_left _ _)
            (.iff_elim_left (s5AxLindenbaumSetoid_equiv_iff.mp hφ)))
          (.impl_trans (.meet_le_right _ _)
            (.iff_elim_left (s5AxLindenbaumSetoid_equiv_iff.mp hψ))))
        (.le_meet
          (.impl_trans (.meet_le_left _ _)
            (.iff_elim_right (s5AxLindenbaumSetoid_equiv_iff.mp hφ)))
          (.impl_trans (.meet_le_right _ _)
            (.iff_elim_right (s5AxLindenbaumSetoid_equiv_iff.mp hψ))))
  inf_le_left a b := Quotient.inductionOn₂ a b S5AxProvable.meet_le_left
  inf_le_right a b := Quotient.inductionOn₂ a b S5AxProvable.meet_le_right
  le_inf a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ S5AxProvable.le_meet

private theorem mk_sup (φ ψ : S5Formula P) : mk Ax Γ φ ⊔ mk Ax Γ ψ = mk Ax Γ (.join φ ψ) := by rfl
private theorem mk_inf (φ ψ : S5Formula P) : mk Ax Γ φ ⊓ mk Ax Γ ψ = mk Ax Γ (.meet φ ψ) := by rfl

/-- Bounded order structure on `S5AxLindenbaum Ax Γ` with `⊥ = [⊥]` and `⊤ = [⊤]`. -/
instance instBoundedOrder : BoundedOrder (S5AxLindenbaum Ax Γ) where
  bot := mk Ax Γ .bot
  bot_le a := Quotient.inductionOn a fun φ ↦ by
    rw [← mk_def]; exact mk_le_mk_iff.mpr (S5AxProvable.bl_a7 φ)
  top := mk Ax Γ .top
  le_top a := Quotient.inductionOn a fun φ ↦ by
    rw [← mk_def]; exact mk_le_mk_iff.mpr (S5AxProvable.impl_top φ)

/-- Zero element `0 = ⊥` on `S5AxLindenbaum Ax Γ`. -/
instance instZero : Zero (S5AxLindenbaum Ax Γ) where zero := ⊥

/-- Commutative monoid structure on `S5AxLindenbaum Ax Γ` induced by strong conjunction `*`. -/
instance instCommMonoid : CommMonoid (S5AxLindenbaum Ax Γ) where
  mul := Quotient.map₂ S5Formula.conj fun _ _ hφ _ _ hψ ↦
    s5AxLindenbaumSetoid_equiv_iff.mpr <|
      S5AxProvable.iff_intro
        (.conj_mono (.iff_elim_left (s5AxLindenbaumSetoid_equiv_iff.mp hφ))
          (.iff_elim_left (s5AxLindenbaumSetoid_equiv_iff.mp hψ)))
        (.conj_mono (.iff_elim_right (s5AxLindenbaumSetoid_equiv_iff.mp hφ))
          (.iff_elim_right (s5AxLindenbaumSetoid_equiv_iff.mp hψ)))
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun φ ψ χ ↦
    Quotient.sound <| s5AxLindenbaumSetoid_equiv_iff.mpr <|
      S5AxProvable.iff_intro (.conj_assoc_left φ ψ χ) (.conj_assoc_right φ ψ χ)
  one := ⊤
  one_mul a := Quotient.inductionOn a fun φ ↦ by
    rw [← mk_def]; change mk Ax Γ (.conj .top φ) = mk Ax Γ φ
    exact mk_eq_mk_iff.mpr (S5AxProvable.iff_intro (.top_conj φ) (.conj_top_intro φ))
  mul_one a := Quotient.inductionOn a fun φ ↦ by
    rw [← mk_def]; change mk Ax Γ (.conj φ .top) = mk Ax Γ φ
    exact mk_eq_mk_iff.mpr (S5AxProvable.iff_intro
      (.impl_trans (.bl_a3 φ .top) (.top_conj φ))
      (.impl_trans (.conj_top_intro φ) (.bl_a3 .top φ)))
  mul_comm a b := Quotient.inductionOn₂ a b fun φ ψ ↦
    Quotient.sound <| s5AxLindenbaumSetoid_equiv_iff.mpr <|
      S5AxProvable.iff_intro (.bl_a3 φ ψ) (.bl_a3 ψ φ)

private theorem mk_mul (φ ψ : S5Formula P) : mk Ax Γ φ * mk Ax Γ ψ = mk Ax Γ (.conj φ ψ) := by rfl

/-- Basic Logic algebra (`BLAlgebra`) structure on `S5AxLindenbaum Ax Γ`. -/
instance instBLAlgebra : BLAlgebra (S5AxLindenbaum Ax Γ) where
  zero_eq_bot := by rfl
  one_eq_top := by rfl
  resid := Quotient.map₂ S5Formula.impl fun _ _ hφ _ _ hψ ↦
    s5AxLindenbaumSetoid_equiv_iff.mpr <|
      S5AxProvable.iff_intro
        (.impl_mono (.iff_elim_right (s5AxLindenbaumSetoid_equiv_iff.mp hφ))
          (.iff_elim_left (s5AxLindenbaumSetoid_equiv_iff.mp hψ)))
        (.impl_mono (.iff_elim_left (s5AxLindenbaumSetoid_equiv_iff.mp hφ))
          (.iff_elim_right (s5AxLindenbaumSetoid_equiv_iff.mp hψ)))
  le_resid_iff a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ by
    change S5AxProvable Ax Γ _ ↔ S5AxProvable Ax Γ _
    exact ⟨fun h ↦ S5AxProvable.uncurry h, fun h ↦ S5AxProvable.curry h⟩
  inf_eq_mul_resid a b := Quotient.inductionOn₂ a b fun φ ψ ↦ by
    rw [← mk_def, ← mk_def, mk_inf]; change mk Ax Γ (.meet φ ψ) = mk Ax Γ (.conj φ (.impl φ ψ))
    exact congrArg (mk Ax Γ) (S5Formula.meet_def φ ψ)
  resid_sup_resid a b := Quotient.inductionOn₂ a b fun φ ψ ↦ by
    refine le_antisymm le_top ?_
    change mk Ax Γ .top ≤ mk Ax Γ (.join (.impl φ ψ) (.impl ψ φ))
    exact mk_le_mk_iff.mpr (S5AxProvable.prelin φ ψ)

private theorem mk_resid (φ ψ : S5Formula P) :
    BLAlgebra.resid (mk Ax Γ φ) (mk Ax Γ ψ) = mk Ax Γ (.impl φ ψ) := by rfl

/-- Verification that `S5AxLindenbaum Ax Γ` satisfies double-negation elimination
(`IsMVAlgebra`). -/
theorem isMVAlgebra : BLAlgebra.IsMVAlgebra (S5AxLindenbaum Ax Γ) :=
  BLAlgebra.isMVAlgebra_iff_neg_neg_le.mpr fun a ↦ Quotient.inductionOn a fun φ ↦ by
    rw [← mk_def, BLAlgebra.neg_def, BLAlgebra.neg_def]
    change BLAlgebra.resid (BLAlgebra.resid (mk Ax Γ φ) (mk Ax Γ .bot)) (mk Ax Γ .bot) ≤ mk Ax Γ φ
    rw [mk_resid, mk_resid, ← S5Formula.neg_def, ← S5Formula.neg_def, mk_le_mk_iff]
    exact S5AxProvable.luk_dn φ

/-- Canonical `MonadicMVAlgebra` structure on the Lindenbaum–Tarski quotient
`S5AxLindenbaum Ax Γ` with `mExists [φ] = [⋄ φ]` and `mForall [φ] = [□ φ]`. -/
instance instMonadicMVAlgebra : MonadicMVAlgebra (S5AxLindenbaum Ax Γ) where
  toMVAlgebra := isMVAlgebra.toMVAlgebra
  mExists := Quotient.map S5Formula.dia fun _ _ h ↦
    s5AxLindenbaumSetoid_equiv_iff.mpr <|
      S5AxProvable.iff_intro
        (.dia_mono (.iff_elim_left (s5AxLindenbaumSetoid_equiv_iff.mp h)))
        (.dia_mono (.iff_elim_right (s5AxLindenbaumSetoid_equiv_iff.mp h)))
  mForall := Quotient.map S5Formula.box fun _ _ h ↦
    s5AxLindenbaumSetoid_equiv_iff.mpr <|
      S5AxProvable.iff_intro
        (.box_mono (.iff_elim_left (s5AxLindenbaumSetoid_equiv_iff.mp h)))
        (.box_mono (.iff_elim_right (s5AxLindenbaumSetoid_equiv_iff.mp h)))
  mForall_imp_self a := Quotient.inductionOn a fun φ ↦ by
    rw [isMVAlgebra.mvImp_toMVAlgebra, isMVAlgebra.mvOne_toMVAlgebra]
    exact BLAlgebra.resid_eq_one_iff.mpr (by
      change mk Ax Γ (.box φ) ≤ mk Ax Γ φ
      exact mk_le_mk_iff.mpr (S5AxProvable.modal_box_counit φ))
  mForall_imp_mForall a b := Quotient.inductionOn₂ a b fun φ ψ ↦ by
    rw [isMVAlgebra.mvImp_toMVAlgebra, isMVAlgebra.mvImp_toMVAlgebra]
    change mk Ax Γ (.box (.impl φ (.box ψ))) = mk Ax Γ (.impl (.dia φ) (.box ψ))
    rw [mk_eq_mk_iff]
    exact S5AxProvable.iff_intro (S5AxProvable.modal_box_imp_left φ (.box ψ))
      (S5AxProvable.impl_trans
        (S5AxProvable.imp_box_of_isModalComb (.impl (.dia φ) (.box ψ)))
        (S5AxProvable.box_mono (.impl_mono (.modal_dia_unit φ) (.impl_refl (.box ψ)))))
  mForall_mForall_imp a b := Quotient.inductionOn₂ a b fun φ ψ ↦ by
    rw [isMVAlgebra.mvImp_toMVAlgebra, isMVAlgebra.mvImp_toMVAlgebra]
    change mk Ax Γ (.box (.impl (.box φ) ψ)) = mk Ax Γ (.impl (.box φ) (.box ψ))
    rw [mk_eq_mk_iff]
    exact S5AxProvable.iff_intro (S5AxProvable.modal_box_imp_right (.box φ) ψ)
      (S5AxProvable.impl_trans
        (S5AxProvable.imp_box_of_isModalComb (.impl (.box φ) (.box ψ)))
        (S5AxProvable.box_mono (.impl_mono (.impl_refl (.box φ)) (.modal_box_counit ψ))))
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
        exact S5AxProvable.iff_intro (.box_mono (.iff_elim_left hcomm₁))
          (.box_mono (.iff_elim_right hcomm₁))
      rw [hbox, ← hcomm₂, mk_le_mk_iff]
      exact S5AxProvable.modal_box_join ψ (.dia φ)
    · rw [← mk_sup]
      refine sup_le ?_ (mk_le_mk_iff.mpr (S5AxProvable.box_mono (.le_join_right (.dia φ) ψ)))
      rw [mk_le_mk_iff]
      exact S5AxProvable.impl_trans (S5AxProvable.imp_box_of_isModalComb (.dia φ))
        (S5AxProvable.box_mono (.le_join_left (.dia φ) ψ))
  mExists_mvMul_self a := Quotient.inductionOn a fun φ ↦ by
    rw [isMVAlgebra.mvMul_toMVAlgebra, isMVAlgebra.mvMul_toMVAlgebra]
    change mk Ax Γ (.dia (.conj φ φ)) = mk Ax Γ (.conj (.dia φ) (.dia φ))
    exact mk_eq_mk_iff.mpr (S5AxProvable.modal_dia_conj_self φ)

@[simp, grind =] theorem mk_bot : mk Ax Γ .bot = (mvZero : S5AxLindenbaum Ax Γ) := by
  exact isMVAlgebra.mvZero_toMVAlgebra.symm

@[simp, grind =] theorem mk_top : mk Ax Γ .top = (mvOne : S5AxLindenbaum Ax Γ) := by
  exact isMVAlgebra.mvOne_toMVAlgebra.symm

@[simp, grind =] theorem mk_neg (φ : S5Formula P) : mk Ax Γ (.neg φ) = mvNeg (mk Ax Γ φ) := by
  rw [show (mvNeg (mk Ax Γ φ) : S5AxLindenbaum Ax Γ) = BLAlgebra.neg (mk Ax Γ φ) from
    isMVAlgebra.mvNeg_toMVAlgebra _, BLAlgebra.neg_def,
    show (0 : S5AxLindenbaum Ax Γ) = mk Ax Γ .bot by rfl, mk_resid, S5Formula.neg_def]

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
    mvLe (mk Ax Γ φ) (mk Ax Γ ψ) ↔ S5AxProvable Ax Γ (.impl φ ψ) :=
  (isMVAlgebra.mvLe_toMVAlgebra_iff _ _).trans mk_le_mk_iff

@[simp, grind =] theorem mk_box (φ : S5Formula P) : mk Ax Γ (.box φ) = mForall (mk Ax Γ φ) := by
  rfl

@[simp, grind =] theorem mk_dia (φ : S5Formula P) : mk Ax Γ (.dia φ) = mExists (mk Ax Γ φ) := by
  rfl

@[simp, grind =] theorem mk_pow (φ : S5Formula P) (n : ℕ) :
    mk Ax Γ (.pow φ n) = mvPow (mk Ax Γ φ) n := by
  induction n with | zero => simp [mvPow_zero] | succ n ih => simp [mvPow_succ, ih]

variable (Ax Γ) in
/-- Evaluating `φ` under the canonical atomic valuation `p ↦ [p]_{Ax, Γ}` yields `[φ]_{Ax, Γ}`. -/
theorem evalMMV_mk_atom (φ : S5Formula P) :
    S5Formula.evalMMV (fun p ↦ mk Ax Γ (.atom p)) φ = mk Ax Γ φ := by
  induction φ with
  | atom _ => simp
  | bot => simp
  | conj _ _ ih₁ ih₂ | impl _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ ih | dia _ ih => simp [ih]

theorem mk_eq_mvOne_iff {φ : S5Formula P} :
    mk Ax Γ φ = mvOne ↔ S5AxProvable Ax Γ φ := by
  rw [← mk_top, mk_eq_mk_iff, S5AxProvable.iff_iff]
  exact ⟨fun ⟨_, h₂⟩ ↦ S5AxProvable.mp .top h₂,
    fun h ↦ ⟨S5AxProvable.impl_top φ, S5AxProvable.wk h .top⟩⟩

@[simp, grind =] theorem mk_eq_one_iff {φ : S5Formula P} :
    (mk Ax Γ φ = (1 : S5AxLindenbaum Ax Γ)) ↔ S5AxProvable Ax Γ φ := by
  rw [← isMVAlgebra.mvOne_toMVAlgebra]; exact mk_eq_mvOne_iff

/-- Nontriviality of `S5AxLindenbaum Ax Γ` is equivalent to consistency
(`¬ S5AxProvable Ax Γ ⊥`). -/
theorem nontrivial_iff_not_provable_bot :
    Nontrivial (S5AxLindenbaum Ax Γ) ↔ ¬ S5AxProvable Ax Γ .bot := by
  rw [nontrivial_iff_mvOne_ne_mvZero, ne_eq, eq_comm, ← mk_bot, mk_eq_mvOne_iff]

end S5AxLindenbaum

namespace S5AxProvable
variable {P : Type u} {Ax Γ : Set (S5Formula P)}

private theorem mvImp_bl_a1 {B : Type*} [MVAlgebra B] (a b c : B) :
    mvImp (mvImp a b) (mvImp (mvImp b c) (mvImp a c)) = mvOne := by
  rw [← mvLe_iff_mvImp_eq_one, ← toAsResiduatedLattice_le_iff,
    ← toAsResiduatedLattice_mvImp_eq_resid, ← toAsResiduatedLattice_mvImp_eq_resid,
    ← toAsResiduatedLattice_mvImp_eq_resid, ← toAsResiduatedLattice_mvImp_eq_resid]
  exact BLAlgebra.resid_le_resid_resid _ _ _

private theorem mvImp_bl_a2 {B : Type*} [MVAlgebra B] (a b : B) : mvImp (mvMul a b) a = mvOne := by
  rw [← mvLe_iff_mvImp_eq_one, ← toAsResiduatedLattice_le_iff, toAsResiduatedLattice_mvMul]
  exact BLAlgebra.mul_le_left _ _

private theorem mvImp_bl_a3 {B : Type*} [MVAlgebra B] (a b : B) :
    mvImp (mvMul a b) (mvMul b a) = mvOne := by rw [mvMul_comm, mvImp_self]

private theorem mvImp_bl_a4 {B : Type*} [MVAlgebra B] (a b : B) :
    mvImp (mvMul a (mvImp a b)) (mvMul b (mvImp b a)) = mvOne := by
  rw [← mvInf_eq_mvMul_mvImp, ← mvInf_eq_mvMul_mvImp, ← toAsResiduatedLattice.apply_eq_iff_eq]
  rw [← toAsResiduatedLattice_mvImp_eq_resid, toAsResiduatedLattice_mvOne,
    toAsResiduatedLattice_mvInf, toAsResiduatedLattice_mvInf, inf_comm, BLAlgebra.resid_self]

private theorem mvImp_bl_a5a {B : Type*} [MVAlgebra B] (a b c : B) :
    mvImp (mvImp a (mvImp b c)) (mvImp (mvMul a b) c) = mvOne := by
  rw [← mvLe_iff_mvImp_eq_one, ← toAsResiduatedLattice_le_iff,
    ← toAsResiduatedLattice_mvImp_eq_resid, ← toAsResiduatedLattice_mvImp_eq_resid,
    ← toAsResiduatedLattice_mvImp_eq_resid, toAsResiduatedLattice_mvMul,
    BLAlgebra.resid_resid_eq_mul_resid]

private theorem mvImp_bl_a5b {B : Type*} [MVAlgebra B] (a b c : B) :
    mvImp (mvImp (mvMul a b) c) (mvImp a (mvImp b c)) = mvOne := by
  rw [← mvLe_iff_mvImp_eq_one, ← toAsResiduatedLattice_le_iff,
    ← toAsResiduatedLattice_mvImp_eq_resid, ← toAsResiduatedLattice_mvImp_eq_resid,
    ← toAsResiduatedLattice_mvImp_eq_resid, toAsResiduatedLattice_mvMul,
    BLAlgebra.resid_resid_eq_mul_resid]

private theorem mvImp_bl_a6 {B : Type*} [MVAlgebra B] (a b c : B) :
    mvImp (mvImp (mvImp a b) c) (mvImp (mvImp (mvImp b a) c) c) = mvOne := by
  rw [← mvLe_iff_mvImp_eq_one, ← toAsResiduatedLattice_le_iff,
    ← toAsResiduatedLattice_mvImp_eq_resid, ← toAsResiduatedLattice_mvImp_eq_resid,
    ← toAsResiduatedLattice_mvImp_eq_resid, ← toAsResiduatedLattice_mvImp_eq_resid,
    ← toAsResiduatedLattice_mvImp_eq_resid, BLAlgebra.le_resid_iff]
  refine (BLAlgebra.mul_le_inf _ _).trans ?_
  rw [← BLAlgebra.sup_resid, BLAlgebra.resid_sup_resid, BLAlgebra.one_resid]

/-- Algebraic soundness of `S5AxProvable Ax Γ` in any `MonadicMVAlgebra A`. -/
theorem evalMMV_eq_one {A : Type v} [MonadicMVAlgebra A] {φ : S5Formula P}
    (h : S5AxProvable Ax Γ φ) (v : P → A)
    (hAx : ∀ α ∈ Ax, S5Formula.evalMMV v α = mvOne)
    (hΓ : ∀ ψ ∈ Γ, S5Formula.evalMMV v ψ = mvOne) :
    S5Formula.evalMMV v φ = mvOne := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | ax_ext hmem => exact hAx _ hmem
  | bl_a1 α β γ => simp [mvImp_bl_a1]
  | bl_a2 α β => simp [mvImp_bl_a2]
  | bl_a3 α β => simp [mvImp_bl_a3]
  | bl_a4 α β => simp [mvImp_bl_a4]
  | bl_a5a α β γ => simp [mvImp_bl_a5a]
  | bl_a5b α β γ => simp [mvImp_bl_a5b]
  | bl_a6 α β γ => simp [mvImp_bl_a6]
  | bl_a7 α => simp
  | luk_dn α => simp
  | modal_box_counit α => simp [mForall_imp_self]
  | modal_dia_unit α => simp [← mvLe_iff_mvImp_eq_one, mvLe_mExists]
  | modal_box_imp_right hν α =>
    simp only [S5Formula.evalMMV_impl, S5Formula.evalMMV_box]
    rw [mForall_mvImp_const_of_mem_range
      (mem_existsSubalgebra.mp (S5Formula.evalMMV_mem_existsSubalgebra_of_isModalComb v hν)),
      mvImp_self]
  | modal_box_imp_left α hν =>
    simp only [S5Formula.evalMMV_impl, S5Formula.evalMMV_box, S5Formula.evalMMV_dia]
    rw [mForall_mvImp_of_mem_range _
      (mem_existsSubalgebra.mp (S5Formula.evalMMV_mem_existsSubalgebra_of_isModalComb v hν)),
      mvImp_self]
  | modal_box_join α hν =>
    simp only [S5Formula.evalMMV_impl, S5Formula.evalMMV_box, S5Formula.evalMMV_join]
    rw [mForall_mvSup_of_mem_range _
      (mem_existsSubalgebra.mp (S5Formula.evalMMV_mem_existsSubalgebra_of_isModalComb v hν)),
      mvImp_self]
  | modal_dia_conj_self α => simp [mExists_mvMul_self, mvImp_self, mvInf_self]
  | mp _ _ ih₁ ih₂ => rw [S5Formula.evalMMV_impl, ih₁, one_mvImp] at ih₂; exact ih₂
  | nec _ ih => rw [S5Formula.evalMMV_box, ih, mForall_mvOne]

/-- Provable bi-implication implies equal evaluation in every `MonadicMVAlgebra A` validating
`Ax` and `Γ`. -/
theorem evalMMV_eq_of_iff {A : Type v} [MonadicMVAlgebra A] {φ ψ : S5Formula P}
    (h : S5AxProvable Ax Γ (.iff φ ψ)) (v : P → A)
    (hAx : ∀ α ∈ Ax, S5Formula.evalMMV v α = mvOne)
    (hΓ : ∀ χ ∈ Γ, S5Formula.evalMMV v χ = mvOne) :
    S5Formula.evalMMV v φ = S5Formula.evalMMV v ψ :=
  (S5Formula.evalMMV_iff_eq_one_iff v φ ψ).mp (h.evalMMV_eq_one v hAx hΓ)

/-- Every propositional Basic Logic tautology `BLProvable ∅ ψ` embeds as a theorem of
`S5AxProvable Ax Γ`. -/
theorem of_blProvable_empty {ψ : BLFormula P} (h : BLProvable ∅ ψ) :
    S5AxProvable Ax Γ (.ofBLFormula ψ) := by
  rw [← S5AxLindenbaum.mk_eq_mvOne_iff (Ax := Ax) (Γ := Γ), ← S5AxLindenbaum.evalMMV_mk_atom,
    S5Formula.evalMMV_ofBLFormula]
  have h1 := h.evalBL_eq_one (toAsResiduatedLattice ∘ fun p ↦ S5AxLindenbaum.mk Ax Γ (.atom p))
    fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem)
  exact (congrArg ofAsResiduatedLattice h1).trans
    (by rw [← toAsResiduatedLattice_mvOne, ofAsResiduatedLattice_toAsResiduatedLattice])

@[simp, grind =] theorem listMeet_iff {l : List (S5Formula P)} :
    S5AxProvable Ax Γ (.listMeet l) ↔ ∀ ψ ∈ l, S5AxProvable Ax Γ ψ := by
  induction l with
  | nil => simp [S5AxProvable.top]
  | cons φ l ih =>
    simp only [S5Formula.listMeet_cons, List.mem_cons, forall_eq_or_imp, ← ih]
    refine ⟨fun h ↦ ⟨mp h (meet_le_left _ _), mp h (meet_le_right _ _)⟩,
      fun ⟨h₁, h₂⟩ ↦ mp top (le_meet (wk h₁ .top) (wk h₂ .top))⟩

/-- Algebraic soundness and completeness of `S5AxProvable Ax Γ` with respect to `MonadicMVAlgebra`s
validating `Ax`. -/
theorem iff_forall_evalMMV_eq_one {φ : S5Formula P} :
    S5AxProvable Ax Γ φ ↔
      ∀ (A : Type u) [MonadicMVAlgebra A] (v : P → A),
        (∀ α ∈ Ax, S5Formula.evalMMV v α = mvOne) →
        (∀ ψ ∈ Γ, S5Formula.evalMMV v ψ = mvOne) →
        S5Formula.evalMMV v φ = mvOne := by
  refine ⟨fun h _ _ v hAx hΓ ↦ h.evalMMV_eq_one v hAx hΓ, fun hall ↦ ?_⟩
  rw [← S5AxLindenbaum.mk_eq_mvOne_iff (Ax := Ax) (Γ := Γ), ← S5AxLindenbaum.evalMMV_mk_atom]
  exact hall (S5AxLindenbaum Ax Γ) (fun p ↦ S5AxLindenbaum.mk Ax Γ (.atom p))
    (fun α hα ↦ by
      rw [S5AxLindenbaum.evalMMV_mk_atom, S5AxLindenbaum.mk_eq_mvOne_iff]; exact .ax_ext hα)
    (fun ψ hψ ↦ by
      rw [S5AxLindenbaum.evalMMV_mk_atom, S5AxLindenbaum.mk_eq_mvOne_iff]; exact .hyp hψ)

end S5AxProvable

namespace S5AxLindenbaum
variable {P : Type u} {Ax Γ : Set (S5Formula P)}

/-- Universal quotient homomorphism `S5AxLindenbaum Ax Γ → A` induced by a valuation `v : P → A`
validating `Ax` and `Γ`. -/
def lift {A : Type v} [MonadicMVAlgebra A] (v : P → A)
    (hAx : ∀ α ∈ Ax, S5Formula.evalMMV v α = mvOne)
    (hΓ : ∀ ψ ∈ Γ, S5Formula.evalMMV v ψ = mvOne) :
    MonadicMVHom (S5AxLindenbaum Ax Γ) A where
  toFun := Quotient.lift (S5Formula.evalMMV v) fun _ _ h ↦
    (s5AxLindenbaumSetoid_equiv_iff.mp h).evalMMV_eq_of_iff v hAx hΓ
  map_mvZero' := by rw [← mk_bot, mk_def]; exact S5Formula.evalMMV_bot v
  map_mvNeg' a := Quotient.inductionOn a fun φ ↦ by
    rw [← mk_def, ← mk_neg, mk_def]; exact S5Formula.evalMMV_neg v φ
  map_mvAdd' a b := Quotient.inductionOn₂ a b fun φ ψ ↦ by
    have hadd : mvAdd (mk Ax Γ φ) (mk Ax Γ ψ) = mk Ax Γ (.impl (.neg φ) ψ) := by
      rw [mk_impl, mk_neg, mvImp_def, mvNeg_neg]
    rw [← mk_def, ← mk_def, hadd, mk_def]
    change S5Formula.evalMMV v (.impl (.neg φ) ψ) =
      mvAdd (S5Formula.evalMMV v φ) (S5Formula.evalMMV v ψ)
    rw [S5Formula.evalMMV_impl, S5Formula.evalMMV_neg, mvImp_def, mvNeg_neg]
  map_mExists' a := Quotient.inductionOn a fun φ ↦ by
    rw [← mk_def, ← mk_dia, mk_def]; exact S5Formula.evalMMV_dia v φ
  map_mForall' a := Quotient.inductionOn a fun φ ↦ by
    rw [← mk_def, ← mk_box, mk_def]; exact S5Formula.evalMMV_box v φ

@[simp, grind =] theorem lift_mk {A : Type v} [MonadicMVAlgebra A] (v : P → A)
    (hAx : ∀ α ∈ Ax, S5Formula.evalMMV v α = mvOne)
    (hΓ : ∀ ψ ∈ Γ, S5Formula.evalMMV v ψ = mvOne) (φ : S5Formula P) :
    lift v hAx hΓ (mk Ax Γ φ) = S5Formula.evalMMV v φ := by rfl

/-- Universal bijection between `MonadicMVHom (S5AxLindenbaum Ax Γ) A` and valuations `v : P → A`
validating `Ax` and `Γ`. -/
def homEquiv (Ax Γ : Set (S5Formula P)) (A : Type v) [MonadicMVAlgebra A] :
    MonadicMVHom (S5AxLindenbaum Ax Γ) A ≃
      {v : P → A // (∀ α ∈ Ax, S5Formula.evalMMV v α = mvOne) ∧
        (∀ ψ ∈ Γ, S5Formula.evalMMV v ψ = mvOne)} where
  toFun f := ⟨fun p ↦ f (mk Ax Γ (.atom p)),
    ⟨fun α hα ↦ by
        change S5Formula.evalMMV (f ∘ fun p ↦ mk Ax Γ (.atom p)) α = mvOne
        rw [← f.map_evalMMV, evalMMV_mk_atom, mk_eq_mvOne_iff.mpr (.ax_ext hα), f.map_mvOne],
     fun ψ hψ ↦ by
        change S5Formula.evalMMV (f ∘ fun p ↦ mk Ax Γ (.atom p)) ψ = mvOne
        rw [← f.map_evalMMV, evalMMV_mk_atom, mk_eq_mvOne_iff.mpr (.hyp hψ), f.map_mvOne]⟩⟩
  invFun v := lift v.1 v.2.1 v.2.2
  left_inv f := MonadicMVHom.ext fun q ↦ Quotient.inductionOn q fun φ ↦ by
    rw [← mk_def]
    change S5Formula.evalMMV (f ∘ fun p ↦ mk Ax Γ (.atom p)) φ = f (mk Ax Γ φ)
    rw [← f.map_evalMMV, evalMMV_mk_atom]
  right_inv v := Subtype.ext (funext fun _ ↦ by simp)

@[simp, grind =] theorem homEquiv_apply {A : Type v} [MonadicMVAlgebra A]
    (f : MonadicMVHom (S5AxLindenbaum Ax Γ) A) (p : P) :
    (homEquiv Ax Γ A f).1 p = f (mk Ax Γ (.atom p)) := by rfl

@[simp, grind =] theorem homEquiv_symm_apply {A : Type v} [MonadicMVAlgebra A]
    (v : {v : P → A // (∀ α ∈ Ax, S5Formula.evalMMV v α = mvOne) ∧
      (∀ ψ ∈ Γ, S5Formula.evalMMV v ψ = mvOne)}) :
    (homEquiv Ax Γ A).symm v = lift v.1 v.2.1 v.2.2 := by rfl

end S5AxLindenbaum

/-! ### Section 2: Equivalent Algebraic Semantics, Consistency, and `(W_k)` Separation -/

section EquivalentAlgebraicSemantics

/-- Consequence translation of the equivalent algebraic semantics of `S5(ℒ)`: `Γ ⊢_{S5(ℒ)} φ`
holds if and only if `{ψ ≈ 1 | ψ ∈ Γ} ⊨_{𝕄𝕄𝕍} φ ≈ 1` across all monadic MV-algebras. -/
theorem S5Provable.iff_forall_evalMMV_eq_one {P : Type u} {Γ : Set (S5Formula P)}
    {φ : S5Formula P} :
    S5Provable Γ φ ↔
      ∀ (A : Type u) [MonadicMVAlgebra A] (v : P → A),
        (∀ ψ ∈ Γ, S5Formula.evalMMV v ψ = mvOne) → S5Formula.evalMMV v φ = mvOne := by
  rw [s5Provable_iff, S5AxProvable.iff_forall_evalMMV_eq_one]
  exact ⟨fun h A _ v hΓ ↦ h A v (fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem)) hΓ,
    fun h A _ v _ hΓ ↦ h A v hΓ⟩

/-- Universe-lifted consequence completeness of `S5(ℒ)` across `Type (max u w)`. -/
theorem S5Provable.iff_forall_evalMMV_eq_one_ulift {P : Type u} {Γ : Set (S5Formula P)}
    {φ : S5Formula P} :
    S5Provable Γ φ ↔
      ∀ (A : Type (max u w)) [MonadicMVAlgebra A] (v : P → A),
        (∀ ψ ∈ Γ, S5Formula.evalMMV v ψ = mvOne) → S5Formula.evalMMV v φ = mvOne := by
  rw [S5Provable.iff_forall_evalMMV_eq_one]
  refine ⟨fun h A _ v hΓ ↦ S5AxProvable.evalMMV_eq_one
      (s5Provable_iff.mp (S5Provable.iff_forall_evalMMV_eq_one.mpr h)) v
      (fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem)) hΓ,
    fun h A _ v hΓ ↦ ?_⟩
  let e := monadicMVEquivULift.{max u w, u} A
  have h1 := h (ULift.{max u w} A) (e ∘ v) fun ψ hψ ↦ by
    rw [← e.map_evalMMV, hΓ ψ hψ, e.map_mvOne]
  rw [← e.map_evalMMV, ← e.map_mvOne] at h1
  exact e.injective h1

/-- Blok–Pigozzi equational consequence translation for `S5(ℒ)` and `𝕄𝕄𝕍`: an equational
quasi-consequence `E ⊨_{𝕄𝕄𝕍} φ₁ ≈ φ₂` holds iff `{(α ≡ β) | (α, β) ∈ E} ⊢_{S5(ℒ)}
(φ₁ ≡ φ₂)`. -/
theorem S5Provable.equational_consequence_iff {P : Type u}
    (E : Set (S5Formula P × S5Formula P)) (φ₁ φ₂ : S5Formula P) :
    (∀ (A : Type u) [MonadicMVAlgebra A] (v : P → A),
      (∀ e ∈ E, S5Formula.evalMMV v e.1 = S5Formula.evalMMV v e.2) →
      S5Formula.evalMMV v φ₁ = S5Formula.evalMMV v φ₂) ↔
    S5Provable ((fun e ↦ S5Formula.iff e.1 e.2) '' E) (.iff φ₁ φ₂) := by
  rw [S5Provable.iff_forall_evalMMV_eq_one]
  refine ⟨fun h A _ v hE ↦ (S5Formula.evalMMV_iff_eq_one_iff v φ₁ φ₂).mpr (h A v fun e he ↦
      (S5Formula.evalMMV_iff_eq_one_iff v e.1 e.2).mp (hE _ ⟨e, he, rfl⟩)),
    fun h A _ v hE ↦ (S5Formula.evalMMV_iff_eq_one_iff v φ₁ φ₂).mp (h A v ?_)⟩
  rintro _ ⟨e, he, rfl⟩
  exact (S5Formula.evalMMV_iff_eq_one_iff v e.1 e.2).mpr (hE e he)

/-- Mutual interderivability between `φ` and `φ ≡ ⊤` in `S5(ℒ)`. -/
theorem S5Provable.iff_top_interderivable {P : Type u} (φ : S5Formula P) :
    S5Provable {φ} (.iff φ .top) ∧ S5Provable {.iff φ .top} φ := by
  rw [s5Provable_iff, s5Provable_iff]
  exact ⟨S5AxProvable.iff_intro (.impl_top φ) (.wk (.hyp (Set.mem_singleton φ)) .top),
   S5AxProvable.mp .top (.iff_elim_right (.hyp (Set.mem_singleton _)))⟩

/-- Equivalent algebraic semantics of `S5_k(ℒ)`: `Γ ⊢_{S5_k(ℒ)} φ` iff `φ ≈ 1` follows from
`{ψ ≈ 1 | ψ ∈ Γ}` in every `MonadicMVAlgebra` validating the schema `(W_k)`. -/
theorem S5WidthProvable.iff_forall_evalMMV_eq_one {P : Type u} {k : ℕ}
    {Γ : Set (S5Formula P)} {φ : S5Formula P} :
    S5WidthProvable k Γ φ ↔
      ∀ (A : Type u) [MonadicMVAlgebra A],
        (∀ x : Fin (k + 1) → A,
          S5Formula.evalMMV x (S5Formula.widthAxiom S5Formula.atom) = mvOne) →
        ∀ (v : P → A), (∀ ψ ∈ Γ, S5Formula.evalMMV v ψ = mvOne) →
          S5Formula.evalMMV v φ = mvOne := by
  rw [s5WidthProvable_iff]
  refine ⟨fun h A _ hWk v hΓ ↦ S5AxProvable.evalMMV_eq_one h v ?_ hΓ, fun hall ↦ ?_⟩
  · rintro _ hmem
    obtain ⟨χ, rfl⟩ := mem_widthAxiomSet.mp hmem
    have heq : S5Formula.evalMMV v (S5Formula.widthAxiom χ) =
        S5Formula.evalMMV (fun i ↦ S5Formula.evalMMV v (χ i))
          (S5Formula.widthAxiom S5Formula.atom) := by
      rw [S5Formula.evalMMV_widthAxiom, S5Formula.evalMMV_widthAxiom]; simp
    rw [heq]; exact hWk _
  · rw [← S5AxLindenbaum.mk_eq_mvOne_iff, ← S5AxLindenbaum.evalMMV_mk_atom]
    refine hall (S5WidthLindenbaum k Γ) (fun x ↦ ?_)
      (fun p ↦ S5AxLindenbaum.mk (widthAxiomSet k) Γ (.atom p)) (fun ψ hψ ↦ ?_)
    · let χ : Fin (k + 1) → S5Formula P := fun i ↦
        Classical.choose (S5AxLindenbaum.mk_surjective (widthAxiomSet k) Γ (x i))
      have hχ (i : Fin (k + 1)) : S5AxLindenbaum.mk (widthAxiomSet k) Γ (χ i) = x i :=
        Classical.choose_spec (S5AxLindenbaum.mk_surjective (widthAxiomSet k) Γ (x i))
      have heq : S5Formula.evalMMV x (S5Formula.widthAxiom S5Formula.atom) =
          S5Formula.evalMMV (fun p ↦ S5AxLindenbaum.mk (widthAxiomSet k) Γ (.atom p))
            (S5Formula.widthAxiom χ) := by
        rw [S5Formula.evalMMV_widthAxiom, S5Formula.evalMMV_widthAxiom]
        simp [S5AxLindenbaum.evalMMV_mk_atom, hχ]
      rw [heq, S5AxLindenbaum.evalMMV_mk_atom, S5AxLindenbaum.mk_eq_mvOne_iff]
      exact .ax_ext (mem_widthAxiomSet.mpr ⟨χ, rfl⟩)
    · rw [S5AxLindenbaum.evalMMV_mk_atom, S5AxLindenbaum.mk_eq_mvOne_iff]
      exact .hyp hψ

/-- Equational quasi-consequence translation for `S5_k(ℒ)` and monadic MV-algebras of width at
most `k`. -/
theorem S5WidthProvable.equational_consequence_iff {P : Type u} {k : ℕ}
    (E : Set (S5Formula P × S5Formula P)) (φ₁ φ₂ : S5Formula P) :
    (∀ (A : Type u) [MonadicMVAlgebra A],
      (∀ x : Fin (k + 1) → A,
        S5Formula.evalMMV x (S5Formula.widthAxiom S5Formula.atom) = mvOne) →
      ∀ (v : P → A), (∀ e ∈ E, S5Formula.evalMMV v e.1 = S5Formula.evalMMV v e.2) →
        S5Formula.evalMMV v φ₁ = S5Formula.evalMMV v φ₂) ↔
    S5WidthProvable k ((fun e ↦ S5Formula.iff e.1 e.2) '' E) (.iff φ₁ φ₂) := by
  rw [S5WidthProvable.iff_forall_evalMMV_eq_one]
  refine ⟨fun h A _ hWk v hE ↦
      (S5Formula.evalMMV_iff_eq_one_iff v φ₁ φ₂).mpr (h A hWk v fun e he ↦
        (S5Formula.evalMMV_iff_eq_one_iff v e.1 e.2).mp (hE _ ⟨e, he, rfl⟩)),
    fun h A _ hWk v hE ↦
      (S5Formula.evalMMV_iff_eq_one_iff v φ₁ φ₂).mp (h A hWk v ?_)⟩
  rintro _ ⟨e, he, rfl⟩
  exact (S5Formula.evalMMV_iff_eq_one_iff v e.1 e.2).mpr (hE e he)

private theorem unitInterval_mvOne_ne_mvZero : (mvOne : unitInterval) ≠ mvZero :=
  nontrivial_iff_mvOne_ne_mvZero.mp (isMVChain_iff.mp isMVChain_unitInterval).1

/-- Syntactic consistency of `S5(ℒ)`: falsity `⊥` is not provable from `∅`. -/
theorem S5Provable.not_provable_empty_bot {P : Type u} :
    ¬ S5Provable (∅ : Set (S5Formula P)) .bot := fun h ↦ by
  let K : S5Model.{u, 0, u} P unitInterval := ⟨ULift.{u} PUnit, ⟨⟨PUnit.unit⟩⟩, fun _ _ ↦ mvZero⟩
  have hK := S5Model.isSafe_unitInterval K
  have hbot := (s5EntailsStd_iff.mp h.sound_std) K hK
    ((S5Model.isModelOf_iff hK).mpr fun _ hmem _ ↦ False.elim (Set.notMem_empty _ hmem))
  have hbot0 := (S5Model.modelsFormula_iff hK).mp hbot ⟨PUnit.unit⟩
  rw [hK.truthValue_bot] at hbot0
  exact unitInterval_mvOne_ne_mvZero hbot0.symm

/-- Syntactic consistency of `S5_k(ℒ)` for every positive width bound `1 ≤ k`. -/
theorem S5WidthProvable.not_provable_empty_bot {P : Type u} {k : ℕ} (hk : 1 ≤ k) :
    ¬ S5WidthProvable k (∅ : Set (S5Formula P)) .bot := fun h ↦ by
  let K : S5Model.{u, 0, u} P unitInterval := ⟨ULift.{u} PUnit, ⟨⟨PUnit.unit⟩⟩, fun _ _ ↦ mvZero⟩
  have hcard : Cardinal.mk K.X ≤ (k : Cardinal.{u}) := by
    rw [cardinal_mk_le_nat_iff]; exact ⟨inferInstance, by simpa using hk⟩
  have hK := S5Model.isSafe_unitInterval K
  have hbot := (s5WidthEntailsStd_iff.mp h.sound_std) K hcard hK
    ((S5Model.isModelOf_iff hK).mpr fun _ hmem _ ↦ False.elim (Set.notMem_empty _ hmem))
  have hbot0 := (S5Model.modelsFormula_iff hK).mp hbot ⟨PUnit.unit⟩
  rw [hK.truthValue_bot] at hbot0
  exact unitInterval_mvOne_ne_mvZero hbot0.symm

/-- Strict separation of `S5_k(ℒ)` from `S5(ℒ)`: the bounded-width schema `(W_k)` on `k + 1`
atoms is refuted in a `(k + 1)`-world `[0, 1]_Ł` model and hence unprovable in `S5(ℒ)`. -/
theorem S5Provable.not_provable_empty_widthAxiom (k : ℕ) :
    ¬ S5Provable (∅ : Set (S5Formula (Fin (k + 1)))) (S5Formula.widthAxiom S5Formula.atom) := by
  intro h
  let K : S5Model.{0, 0, 0} (Fin (k + 1)) unitInterval :=
    ⟨Fin (k + 1), ⟨0⟩, fun j i ↦ if j = i then mvZero else mvOne⟩
  have hK := S5Model.isSafe_unitInterval K
  have h1 := (S5Model.modelsFormula_iff hK).mp ((s5EntailsStd_iff.mp h.sound_std) K hK
    ((S5Model.isModelOf_iff hK).mpr fun _ hmem _ ↦ False.elim (Set.notMem_empty _ hmem))) 0
  rw [S5Formula.widthAxiom_def, hK.truthValue_impl] at h1
  have hL : hK.truthValue (.listMeet
      ((((List.finRange (k + 1)).product (List.finRange (k + 1))).filter
        (fun p ↦ decide (p.1 < p.2))).map
        (fun p ↦ S5Formula.box (.join (.atom p.1) (.atom p.2))))) 0 = mvOne := by
    apply toAsResiduatedLattice.injective
    rw [hK.truthValue_listMeet, toAsResiduatedLattice_ofAsResiduatedLattice,
      toAsResiduatedLattice_mvOne, BLAlgebra.one_eq_top]
    suffices ∀ l : List (S5Formula (Fin (k + 1))),
        (∀ ψ ∈ l, toAsResiduatedLattice (hK.truthValue ψ 0) = ⊤) →
        (l.map (fun ψ ↦ toAsResiduatedLattice (hK.truthValue ψ 0))).foldr (· ⊓ ·) ⊤ = ⊤ by
      refine this _ ?_
      simp only [List.mem_map, List.mem_filter, List.pair_mem_product, List.mem_finRange,
        true_and, decide_eq_true_eq, Prod.exists]
      rintro _ ⟨i₁, i₂, hlt, rfl⟩
      rw [← BLAlgebra.one_eq_top, ← toAsResiduatedLattice_mvOne]
      congr 1
      rw [hK.truthValue_unitInterval_box]
      refine le_antisymm (mvLe_icc_iff.mp (mvLe_one _)) (le_iInf fun j ↦ ?_)
      rw [hK.truthValue_join, hK.truthValue_atom, hK.truthValue_atom, ← mvLe_icc_iff]
      by_cases hj : j = i₁
      · subst hj
        change mvLe mvOne (mvSup (if j = j then mvZero else mvOne)
          (if j = i₂ then mvZero else mvOne))
        simp only [↓reduceIte, hlt.ne]
        rw [mvSup_eq_right_of_mvLe (mvLe_one _)]
        exact mvLe_refl _
      · change mvLe mvOne (mvSup (if j = i₁ then mvZero else mvOne)
          (if j = i₂ then mvZero else mvOne))
        simp only [hj, ↓reduceIte]
        rw [mvSup_comm, mvSup_eq_right_of_mvLe (mvLe_one _)]
        exact mvLe_refl _
    intro l hl; induction l with | nil => rfl | cons ψ l ih =>
      simp [hl ψ List.mem_cons_self, ih fun χ hχ ↦ hl χ (List.mem_cons_of_mem ψ hχ)]
  have hR : hK.truthValue (.listJoin
      ((List.finRange (k + 1)).map (fun i ↦ S5Formula.box (.atom i)))) 0 = mvZero := by
    apply toAsResiduatedLattice.injective
    rw [hK.truthValue_listJoin, toAsResiduatedLattice_ofAsResiduatedLattice,
      toAsResiduatedLattice_mvZero_eq_zero, BLAlgebra.zero_eq_bot]
    suffices ∀ l : List (S5Formula (Fin (k + 1))),
        (∀ ψ ∈ l, toAsResiduatedLattice (hK.truthValue ψ 0) = ⊥) →
        (l.map (fun ψ ↦ toAsResiduatedLattice (hK.truthValue ψ 0))).foldr (· ⊔ ·) ⊥ = ⊥ by
      refine this _ ?_
      simp only [List.mem_map, List.mem_finRange, true_and]
      rintro _ ⟨i, rfl⟩
      rw [← BLAlgebra.zero_eq_bot, ← toAsResiduatedLattice_mvZero_eq_zero]
      congr 1
      rw [hK.truthValue_unitInterval_box]
      refine le_antisymm ((iInf_le _ i).trans ?_) (mvLe_icc_iff.mp (zero_mvLe _))
      rw [hK.truthValue_atom]; change (if i = i then (mvZero : unitInterval) else mvOne) ≤ mvZero
      simp
    intro l hl; induction l with | nil => rfl | cons ψ l ih =>
      simp [hl ψ List.mem_cons_self, ih fun χ hχ ↦ hl χ (List.mem_cons_of_mem ψ hχ)]
  rw [hL, hR, one_mvImp] at h1
  exact unitInterval_mvOne_ne_mvZero h1.symm

end EquivalentAlgebraicSemantics

end Papers.arxiv_2408_04757
