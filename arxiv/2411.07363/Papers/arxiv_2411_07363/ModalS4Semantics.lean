module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safal Raman Aryal, "Intuitionistic logic,
   dual intuitionistic logic, and modality", arXiv:2411.07363 (v1),
   https://arxiv.org/abs/2411.07363. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Intuitionistic.ModalEmbedding
public import Mathlib.Topology.AlexandrovDiscrete
public import Papers.arxiv_2411_07363.CoheytingAlgebra
public import Papers.arxiv_2411_07363.HeytingOpenSets

/-!
# Section 4: Kripke Semantics, Modal Hierarchy, and Topological Completeness of S4

This module formalizes Section 4 (*Kripke semantics*) of Safal Raman Aryal, *Intuitionistic logic,
dual intuitionistic logic, and modality* (`arXiv:2411.07363v1`), under standard Lean axioms.

## Main declarations

- `primeFilterSpecDualEquiv`, `preimage_primeFilterSpecDualEquiv_stoneBasisSet`,
  `instReflPrimeFilterSpecLe`, `instIsTransPrimeFilterSpecLe`: complement bijection
  `PrimeFilterSpec Hᵒᵈ ≃ PrimeFilterSpec H` and the $\mathsf{S4}$ spectral Kripke frame.
- `KripkeFrameObj`, `KripkeModelObj`, `KripkeModelObj.Forces`, `ModelValid`, `KripkeFrameObj.Valid`,
  `frameClassThm`, `formulaSetMod`, `IsSoundForClass`, `IsCompleteForClass`: Kripke frames, models,
  forcing, $\mathrm{Thm}$, and $\mathrm{Mod}$.
- `evalPropAtom`, `IsPropTautology`, `IsNormalModalLogic`, `NormalModalDerivable`, `ProvableK`,
  `ProvableT`, `ProvableS4`, `ProvableS5`, `ProvableS4B`, `provableS5_iff_provableS4B`: normal modal
  logics and the $\mathsf{K} \subseteq \mathsf{T} \subseteq \mathsf{S4} \subseteq \mathsf{S5}$
  hierarchy.
- `frameValid_axiomT_iff_refl`, `frameValid_s4_iff_refl_trans`, `frameValid_s5_iff_equivalence`,
  `not_frameValid_imp_box_fin3ParityRel`, `frameValid_imp_box_iff_subsingleton_rel`: frame
  correspondences and discrete-collapse analysis of $\varphi \to \Box \varphi$.
- `TopSetAlgebra`, `topEval`, `isOpen_topEval_box`, `isClosed_topEval_diamond`, `ClosedElem`,
  `closedElemOrderIsoOpenElemDual`, `openElemTopSetOrderIso`, `closedElemTopSetOrderIso`:
  topological interior algebras and $\Diamond$-closed co-Heyting algebras.
- `LindenbaumS4`, `CanonicalS4Space`, `canonicalS4OpenHom`, `canonicalS4ClosedHom`,
  `provableS4_iff_topologicalValid`, `provableS4_tfae`, `DualIntFormula.toModalFormula`,
  `evalModalAlgebra_dualToModalFormula`: Lindenbaum–Tarski interior algebra, topological
  completeness of $\mathsf{S4}$, and dual modal embedding.
- `topAccessibilityRel`, `sound_topAccessibilityRel_of_provableS4`,
  `topEval_eq_kripkeTruthSet_iff_alexandrovDiscrete`, `CofiniteNat`,
  `interior_cofiniteEvenSet_ne_boxRel`: specialization frames, `AlexandrovDiscrete` Kripke
  agreement, and cofinite-$\mathbb{N}$ counterexample.
- `ForkWorld`, `forkRel`, `forkVal1`, `fork_satisfies_diamond_and_diamond_neg`,
  `fork_satisfies_diamond_boundary`, `not_satisfies_diamond_boundary_of_symmetric`,
  `forkLiteralNonReflRel`, `not_reflexive_forkLiteralNonReflRel`, `forkVal2`,
  `truthSet_fork2_diamond_imp`, `truthSet_fork2_coimp_p_q`, `truthSet_fork2_coimp_q_p`: concrete
  three-world $\mathsf{S4}$ fork models.

## Source correspondence

- Shared spectral space (`coheyting.tex`, lines 950–955, 1134–1137): `primeFilterSpecDualEquiv`,
  `preimage_primeFilterSpecDualEquiv_stoneBasisSet`, `instReflPrimeFilterSpecLe`,
  `instIsTransPrimeFilterSpecLe`.
- Definitions 4.0.1–4.0.3 (`coheyting.tex`, lines 958–1004): `KripkeFrameObj`, `KripkeModelObj`,
  `KripkeModelObj.Forces`, `ModelValid`, `KripkeFrameObj.Valid`, `frameClassThm`, `formulaSetMod`,
  `IsSoundForClass`, `IsCompleteForClass`.
- Definitions 4.0.4–4.0.5 (`coheyting.tex`, lines 1006–1041): `IsPropTautology`,
  `IsNormalModalLogic`, `ProvableK`, `ProvableT`, `ProvableS4`, `ProvableS5`, `ProvableS4B`,
  `provableS5_iff_provableS4B`, `frameValid_s4_iff_refl_trans`, `frameValid_s5_iff_equivalence`,
  `not_frameValid_imp_box_fin3ParityRel`, `frameValid_imp_box_iff_subsingleton_rel`.
- Theorem 4.0.1 & summary diagram (`coheyting.tex`, lines 1047–1100, 1141–1160): `TopSetAlgebra`,
  `topEval`, `ClosedElem`, `LindenbaumS4`, `CanonicalS4Space`, `canonicalS4OpenHom`,
  `canonicalS4ClosedHom`, `provableS4_iff_topologicalValid`, `provableS4_tfae`,
  `DualIntFormula.toModalFormula`, `evalModalAlgebra_dualToModalFormula`.
- Proposition 4.0.1 (`coheyting.tex`, lines 1105–1136): `topAccessibilityRel`,
  `sound_topAccessibilityRel_of_provableS4`, `topEval_eq_kripkeTruthSet_iff_alexandrovDiscrete`,
  `alexandrovDiscrete_tfae`, `CofiniteNat`, `interior_cofiniteEvenSet_ne_boxRel`.
- Examples 4.0.1 & 4.0.2 (`coheyting.tex`, lines 1165–1207): `ForkWorld`, `forkRel`, `forkVal1`,
  `fork_satisfies_diamond_boundary`, `not_satisfies_diamond_boundary_of_symmetric`,
  `forkLiteralNonReflRel`, `truthSet_fork2_diamond_imp`, `truthSet_fork2_coimp_p_q`,
  `truthSet_fork2_coimp_q_p`.
-/

@[expose] public section

namespace Papers.arxiv_2411_07363
open Order OrderDual Set TopologicalSpace
open scoped Heyting
universe u v w

/-! ### Shared Spectral Space of $H$ and $H^{\mathrm{op}}$ -/

section SharedSpectrum

/-- Complement bijection between `PrimeFilterSpec Hᵒᵈ` and `PrimeFilterSpec H`. -/
def primeFilterSpecDualEquiv (H : Type u) [DistribLattice H] :
    PrimeFilterSpec Hᵒᵈ ≃ PrimeFilterSpec H where
  toFun P := ⟨⟨P.2.toPrimePair.I⟩, by
    rw [Order.PFilter.isPrime_iff]
    refine ⟨fun a b hab ha hb ↦
        hb (P.1.mem_of_le (toDual_le_toDual.mpr hab) (Classical.not_not.mp ha)),
      let ⟨x, hx⟩ := P.1.nonempty; ⟨ofDual x, fun hnx ↦ hnx hx⟩,
      fun a ha b hb ↦ ⟨a ⊔ b, fun hab ↦ hab (P.1.inf_mem (Classical.not_not.mp ha)
        (Classical.not_not.mp hb)), le_sup_left, le_sup_right⟩⟩⟩
  invFun Q := ⟨{ dual :=
      { carrier := ofDual ⁻¹' (ofDual ⁻¹' (Q.1 : Set H)ᶜ)
        lower' := fun {x y} hxy hx hyQ ↦ hx (Q.1.mem_of_le hxy hyQ)
        nonempty' := let ⟨a, ha⟩ := Q.2.toPrimePair.I.nonempty
          ⟨toDual (toDual a), (Set.ext_iff.mp Q.2.toPrimePair.compl_F_eq_I.symm a).mp ha⟩
        directed' := fun x hx y hy ↦ ⟨x ⊔ y,
          fun hxy ↦ (Order.PFilter.sup_mem_iff.mp hxy).elim hx hy, le_sup_left, le_sup_right⟩ } },
    by
      rw [Order.PFilter.isPrime_iff]
      refine ⟨fun x y hxy hx hy ↦
          hy (Q.1.mem_of_le (ofDual_le_ofDual.mpr hxy) (Classical.not_not.mp hx)),
        let ⟨a, ha⟩ := Q.1.nonempty; ⟨toDual a, fun hna ↦ hna ha⟩,
        fun x hx y hy ↦ ⟨x ⊔ y, fun hxy ↦ hxy (Q.1.inf_mem (Classical.not_not.mp hx)
          (Classical.not_not.mp hy)), le_sup_left, le_sup_right⟩⟩⟩
  left_inv _ := by ext; exact Classical.not_not
  right_inv _ := by ext; exact Classical.not_not

/-- Membership characterization for `primeFilterSpecDualEquiv H`. -/
@[simp, grind =] theorem mem_primeFilterSpecDualEquiv_iff {H : Type u} [DistribLattice H]
    (P : PrimeFilterSpec Hᵒᵈ) (h : H) :
    h ∈ (primeFilterSpecDualEquiv H P).1 ↔ toDual h ∉ P.1 := Iff.rfl

/-- Membership characterization for `(primeFilterSpecDualEquiv H).symm`. -/
@[simp, grind =] theorem mem_primeFilterSpecDualEquiv_symm_iff {H : Type u} [DistribLattice H]
    (Q : PrimeFilterSpec H) (x : Hᵒᵈ) :
    x ∈ ((primeFilterSpecDualEquiv H).symm Q).1 ↔ ofDual x ∉ Q.1 := Iff.rfl

/-- Contravariance of `primeFilterSpecDualEquiv H` with respect to filter inclusion. -/
theorem primeFilterSpecDualEquiv_le_iff {H : Type u} [DistribLattice H]
    (P Q : PrimeFilterSpec Hᵒᵈ) :
    primeFilterSpecDualEquiv H P ≤ primeFilterSpecDualEquiv H Q ↔ Q ≤ P :=
  ⟨fun h x hxQ ↦ by by_contra hxP; exact @h (ofDual x) hxP hxQ, fun h _ haP haQ ↦ haP (h haQ)⟩

/-- Preimage of `stoneBasisSet h` under `primeFilterSpecDualEquiv H`. -/
theorem preimage_primeFilterSpecDualEquiv_stoneBasisSet {H : Type u} [DistribLattice H] (h : H) :
    primeFilterSpecDualEquiv H ⁻¹' stoneBasisSet h = (stoneBasisSet (toDual h))ᶜ := rfl

/-- Filter inclusion `(· ≤ ·)` on `PrimeFilterSpec H` is reflexive. -/
instance instReflPrimeFilterSpecLe (H : Type u) [DistribLattice H] :
    Std.Refl ((· ≤ ·) : PrimeFilterSpec H → PrimeFilterSpec H → Prop) := ⟨fun _ ↦ le_rfl⟩

/-- Filter inclusion `(· ≤ ·)` on `PrimeFilterSpec H` is transitive. -/
instance instIsTransPrimeFilterSpecLe (H : Type u) [DistribLattice H] :
    IsTrans (PrimeFilterSpec H) (· ≤ ·) := ⟨fun _ _ _ ↦ le_trans⟩

end SharedSpectrum

/-! ### Kripke Frames, Kripke Models, Validity, `Thm`, and `Mod` -/

section KripkeFoundations

/-- Bundled relational Kripke frame `(W, R)` over a world carrier `W`. -/
structure KripkeFrameObj (W : Type w) where
  /-- Binary accessibility relation `R ⊆ W × W` between worlds. -/
  relSet : Set (W × W)

/-- Binary accessibility relation `R : W → W → Prop` of a Kripke frame `F`. -/
abbrev KripkeFrameObj.rel {W : Type w} (F : KripkeFrameObj W) (w u : W) : Prop :=
  (w, u) ∈ F.relSet

/-- Bundled relational Kripke model `(W, R, V)` over propositional variables `P` and worlds `W`. -/
structure KripkeModelObj (P : Type u) (W : Type w) extends KripkeFrameObj W where
  /-- Valuation `V : P → Set W` assigning to each atomic proposition `p` the worlds forcing `p`. -/
  val : P → Set W

namespace KripkeModelObj
variable {P : Type u} {W : Type w}

/-- World satisfaction (`w ⊨ φ`) in a bundled Kripke model `M`. -/
def Forces (M : KripkeModelObj P W) (w : W) (φ : UnimodalFormula P) : Prop :=
  UnimodalFormula.satisfies M.rel M.val w φ

/-- Definitional unfolding of `KripkeModelObj.Forces`. -/
theorem forces_def (M : KripkeModelObj P W) (w : W) (φ : UnimodalFormula P) :
    M.Forces w φ = UnimodalFormula.satisfies M.rel M.val w φ := rfl

/-- Atomic satisfaction: `w` forces `var p` iff `w ∈ M.val p`. -/
@[simp, grind =] theorem forces_var (M : KripkeModelObj P W) (w : W) (p : P) :
    M.Forces w (.var p) ↔ w ∈ M.val p := Iff.rfl

/-- Falsum `bot` is never forced at any world in `M`. -/
@[simp] theorem forces_bot (M : KripkeModelObj P W) (w : W) : ¬ M.Forces w .bot := id

/-- Negation forcing clause: `w` forces `φ.neg` iff `w` does not force `φ`. -/
@[simp, grind =] theorem forces_neg (M : KripkeModelObj P W) (w : W) (φ : UnimodalFormula P) :
    M.Forces w φ.neg ↔ ¬ M.Forces w φ := Iff.rfl
/-- Material implication forcing clause in implicational form. -/
@[simp, grind =] theorem forces_imp (M : KripkeModelObj P W) (w : W) (φ ψ : UnimodalFormula P) :
    M.Forces w (φ.imp ψ) ↔ (M.Forces w φ → M.Forces w ψ) := Iff.rfl
/-- Material implication forcing clause in disjunctive form: `¬ M.Forces w φ ∨ M.Forces w ψ`. -/
theorem forces_imp_iff_not_or (M : KripkeModelObj P W) (w : W) (φ ψ : UnimodalFormula P) :
    M.Forces w (φ.imp ψ) ↔ (¬ M.Forces w φ ∨ M.Forces w ψ) := by classical exact imp_iff_not_or
/-- Conjunction forcing clause in `M`. -/
@[simp, grind =] theorem forces_and (M : KripkeModelObj P W) (w : W) (φ ψ : UnimodalFormula P) :
    M.Forces w (φ.and ψ) ↔ M.Forces w φ ∧ M.Forces w ψ :=
  UnimodalFormula.satisfies_and M.rel M.val w φ ψ
/-- Disjunction forcing clause in `M`. -/
@[simp, grind =] theorem forces_or (M : KripkeModelObj P W) (w : W) (φ ψ : UnimodalFormula P) :
    M.Forces w (φ.or ψ) ↔ M.Forces w φ ∨ M.Forces w ψ :=
  UnimodalFormula.satisfies_or M.rel M.val w φ ψ
/-- Necessity forcing clause: `w` forces `□φ` iff every `R`-accessible world `u` forces `φ`. -/
@[simp, grind =] theorem forces_box (M : KripkeModelObj P W) (w : W) (φ : UnimodalFormula P) :
    M.Forces w (.box φ) ↔ ∀ u, M.rel w u → M.Forces u φ := Iff.rfl
/-- Possibility forcing clause: `w` forces `◇φ` iff some `R`-accessible world `u` forces `φ`. -/
@[simp, grind =] theorem forces_diamond (M : KripkeModelObj P W) (w : W) (φ : UnimodalFormula P) :
    M.Forces w φ.diamond ↔ ∃ u, M.rel w u ∧ M.Forces u φ :=
  UnimodalFormula.satisfies_diamond M.rel M.val w φ
end KripkeModelObj

/-- Global validity of a modal formula `φ` across all worlds of a Kripke model `M`. -/
def ModelValid {P : Type u} {W : Type w} (M : KripkeModelObj P W) (φ : UnimodalFormula P) : Prop :=
  ∀ w : W, M.Forces w φ
/-- Frame validity on a bundled `KripkeFrameObj W`. -/
def KripkeFrameObj.Valid {P : Type u} {W : Type w} (F : KripkeFrameObj W)
    (φ : UnimodalFormula P) : Prop := UnimodalFormula.FrameValid F.rel φ
/-- Equivalence between `F.Valid φ` and validity in all Kripke models over `F`. -/
@[simp, grind =] theorem KripkeFrameObj.valid_iff_forall_modelValid {P : Type u} {W : Type w}
    (F : KripkeFrameObj W) (φ : UnimodalFormula P) :
    F.Valid φ ↔ ∀ V : P → Set W, ModelValid ⟨F, V⟩ φ := Iff.rfl

/-- Theory operator $\mathrm{Thm}(C)$ returning all modal formulas valid on every frame in `C`. -/
def frameClassThm {P : Type u} (C : Set (Σ W : Type w, W → W → Prop)) : Set (UnimodalFormula P) :=
  {φ | ∀ F ∈ C, UnimodalFormula.FrameValid F.2 φ}
/-- Membership characterization for `frameClassThm C`. -/
@[simp, grind =] theorem mem_frameClassThm_iff {P : Type u} {C : Set (Σ W : Type w, W → W → Prop)}
    {φ : UnimodalFormula P} :
    φ ∈ frameClassThm C ↔ ∀ F ∈ C, UnimodalFormula.FrameValid F.2 φ := Iff.rfl
/-- Frame-model operator $\mathrm{Mod}(X)$ returning all Kripke frames validating `X`. -/
def formulaSetMod {P : Type u} (X : Set (UnimodalFormula P)) : Set (Σ W : Type w, W → W → Prop) :=
  {F | ∀ φ ∈ X, UnimodalFormula.FrameValid F.2 φ}
/-- Membership characterization for `formulaSetMod X`. -/
@[simp, grind =] theorem mem_formulaSetMod_iff {P : Type u} {X : Set (UnimodalFormula P)}
    {F : Σ W : Type w, W → W → Prop} :
    F ∈ formulaSetMod X ↔ ∀ φ ∈ X, UnimodalFormula.FrameValid F.2 φ := Iff.rfl
/-- Antitone Galois polarity between `formulaSetMod` and `frameClassThm`. -/
theorem subset_frameClassThm_iff_subset_formulaSetMod {P : Type u}
    (X : Set (UnimodalFormula P)) (C : Set (Σ W : Type w, W → W → Prop)) :
    X ⊆ frameClassThm C ↔ C ⊆ formulaSetMod X :=
  ⟨fun h _ hFC _ hφX ↦ h hφX _ hFC, fun h _ hφX _ hFC ↦ h hFC _ hφX⟩
/-- Soundness of a modal logic `L` with respect to a frame class `C`: `L ⊆ frameClassThm C`. -/
def IsSoundForClass {P : Type u} (L : Set (UnimodalFormula P))
    (C : Set (Σ W : Type w, W → W → Prop)) : Prop := L ⊆ frameClassThm C
/-- Completeness of a frame class `C` with respect to a modal logic `L`: `frameClassThm C ⊆ L`. -/
def IsCompleteForClass {P : Type u} (L : Set (UnimodalFormula P))
    (C : Set (Σ W : Type w, W → W → Prop)) : Prop := frameClassThm C ⊆ L

end KripkeFoundations

/-! ### Normal Modal Logics and the $\mathsf{K} \subseteq \mathsf{T} \subseteq \mathsf{S4} \subseteq
\mathsf{S5}$ Hierarchy -/

section ModalHierarchy

/-- Propositional truth-table evaluation under `v : UnimodalFormula P → Bool`, treating atomic
variables and `box` subformulas as propositional atoms. -/
def evalPropAtom {P : Type u} (v : UnimodalFormula P → Bool) : UnimodalFormula P → Bool
  | .var p => v (.var p)
  | .bot => false
  | .imp φ ψ => (!evalPropAtom v φ) || evalPropAtom v ψ
  | .box φ => v (.box φ)

/-- Evaluation of `φ.neg` under `evalPropAtom v` negates `evalPropAtom v φ`. -/
theorem evalPropAtom_neg {P : Type u} (v : UnimodalFormula P → Bool) (φ : UnimodalFormula P) :
    evalPropAtom v φ.neg = !evalPropAtom v φ := by
  simp only [UnimodalFormula.neg_def, evalPropAtom, Bool.or_false]

/-- Evaluation of `.top` under `evalPropAtom v` is `true`. -/
theorem evalPropAtom_top {P : Type u} (v : UnimodalFormula P → Bool) :
    evalPropAtom v .top = true := by
  simp only [UnimodalFormula.top_def, evalPropAtom_neg, evalPropAtom, Bool.not_false]

/-- Evaluation of `φ.or ψ` under `evalPropAtom v` is Boolean disjunction. -/
theorem evalPropAtom_or {P : Type u} (v : UnimodalFormula P → Bool) (φ ψ : UnimodalFormula P) :
    evalPropAtom v (φ.or ψ) = (evalPropAtom v φ || evalPropAtom v ψ) := by
  simp only [UnimodalFormula.or_def, evalPropAtom_neg, evalPropAtom, Bool.not_not]

/-- Evaluation of `φ.and ψ` under `evalPropAtom v` is Boolean conjunction. -/
theorem evalPropAtom_and {P : Type u} (v : UnimodalFormula P → Bool) (φ ψ : UnimodalFormula P) :
    evalPropAtom v (φ.and ψ) = (evalPropAtom v φ && evalPropAtom v ψ) := by
  cases h1 : evalPropAtom v φ <;> cases h2 : evalPropAtom v ψ <;>
    simp only [UnimodalFormula.and_def, evalPropAtom_neg, evalPropAtom, h1, h2] <;> rfl

/-- A unimodal formula `φ` is a propositional tautology if `evalPropAtom v φ = true` for all `v`. -/
def IsPropTautology {P : Type u} (φ : UnimodalFormula P) : Prop :=
  ∀ v : UnimodalFormula P → Bool, evalPropAtom v φ = true

/-- Łukasiewicz's first Hilbert axiom `φ → (ψ → φ)` is a propositional tautology. -/
theorem isPropTautology_axK {P : Type u} (φ ψ : UnimodalFormula P) :
    IsPropTautology (φ.imp (ψ.imp φ)) := fun v ↦ by
  simp only [evalPropAtom]; cases evalPropAtom v φ <;> cases evalPropAtom v ψ <;> rfl

/-- Łukasiewicz's Frege distribution axiom `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
theorem isPropTautology_axS {P : Type u} (φ ψ χ : UnimodalFormula P) :
    IsPropTautology ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))) := fun v ↦ by
  simp only [evalPropAtom]
  cases evalPropAtom v φ <;> cases evalPropAtom v ψ <;> cases evalPropAtom v χ <;> rfl

/-- Łukasiewicz's contraposition axiom `(¬φ → ¬ψ) → (ψ → φ)` is a propositional tautology. -/
theorem isPropTautology_axContra {P : Type u} (φ ψ : UnimodalFormula P) :
    IsPropTautology ((φ.neg.imp ψ.neg).imp (ψ.imp φ)) := fun v ↦ by
  simp only [evalPropAtom, evalPropAtom_neg]
  cases evalPropAtom v φ <;> cases evalPropAtom v ψ <;> rfl

private theorem isPropTautology_imp_trans {P : Type u} (φ ψ χ : UnimodalFormula P) :
    IsPropTautology ((φ.imp ψ).imp ((ψ.imp χ).imp (φ.imp χ))) := fun v ↦ by
  simp only [evalPropAtom]
  cases evalPropAtom v φ <;> cases evalPropAtom v ψ <;> cases evalPropAtom v χ <;> rfl

/-- Every propositional tautology evaluates to `⊤` in every normal modal algebra `A`. -/
theorem evalModalAlgebra_eq_top_of_isPropTautology {P : Type u} {A : Type v} [ModalAlgebra A]
    (w : P → A) {φ : UnimodalFormula P} (hφ : IsPropTautology φ) :
    UnimodalFormula.evalModalAlgebra w φ = ⊤ := by
  apply ModalAlgebra.stoneModalHom_injective; rw [map_top]; ext U
  simp only [ModalAlgebra.mem_stoneModalHom_iff, KripkeFrame.ComplexAlgebra.mem_top_iff, iff_true]
  classical
  let vU : UnimodalFormula P → Bool := fun ψ ↦ decide (UnimodalFormula.evalModalAlgebra w ψ ∈ U.1)
  have heval : ∀ ψ : UnimodalFormula P,
      evalPropAtom vU ψ = decide (UnimodalFormula.evalModalAlgebra w ψ ∈ U.1) := fun ψ ↦ by
    induction ψ with
    | var _ | box _ => rfl
    | bot => simp only [evalPropAtom, UnimodalFormula.evalModalAlgebra_bot, U.1.bot_notMem,
        decide_false]
    | imp α β ihα ihβ =>
      simp only [evalPropAtom, ihα, ihβ, UnimodalFormula.evalModalAlgebra_imp,
        Order.PFilter.sup_mem_iff, Order.PFilter.compl_mem_iff_notMem]
      by_cases h1 : UnimodalFormula.evalModalAlgebra w α ∈ U.1 <;>
        by_cases h2 : UnimodalFormula.evalModalAlgebra w β ∈ U.1 <;> simp [h1, h2]
  exact of_decide_eq_true ((heval φ).symm.trans (hφ vU))

/-- Every propositional tautology is valid on every Kripke frame `(W, R)`. -/
theorem frameValid_of_isPropTautology {P : Type u} {W : Type w} (R : W → W → Prop)
    {φ : UnimodalFormula P} (hφ : IsPropTautology φ) :
    UnimodalFormula.FrameValid R φ := fun V w ↦ by
  have hset : KripkeFrame.ComplexAlgebra.ofSet (R := R) (UnimodalFormula.truthSet R V φ) = ⊤ :=
    (UnimodalFormula.ofSet_truthSet_eq_evalModalAlgebra R V φ).trans
      (evalModalAlgebra_eq_top_of_isPropTautology
        (fun p ↦ KripkeFrame.ComplexAlgebra.ofSet (R := R) (V p)) hφ)
  have hw : w ∈ (⊤ : KripkeFrame.ComplexAlgebra R) := trivial
  rwa [← hset, KripkeFrame.ComplexAlgebra.mem_ofSet_iff, UnimodalFormula.mem_truthSet_iff] at hw

/-- Predicate characterizing a normal modal logic `L`. -/
def IsNormalModalLogic {P : Type u} (L : Set (UnimodalFormula P)) : Prop :=
  (∀ φ : UnimodalFormula P, IsPropTautology φ → φ ∈ L) ∧
    (∀ φ ψ : UnimodalFormula P,
      (UnimodalFormula.box (φ.imp ψ)).imp ((UnimodalFormula.box φ).imp (.box ψ)) ∈ L) ∧
    (∀ φ ψ : UnimodalFormula P, φ ∈ L → φ.imp ψ ∈ L → ψ ∈ L) ∧
    (∀ φ : UnimodalFormula P, φ ∈ L → UnimodalFormula.box φ ∈ L)

/-- For any class `C` of Kripke frames, `frameClassThm C` is a normal modal logic. -/
theorem isNormalModalLogic_frameClassThm {P : Type u} (C : Set (Σ W : Type w, W → W → Prop)) :
    IsNormalModalLogic (frameClassThm (P := P) C) :=
  ⟨fun _ hφ F _ ↦ frameValid_of_isPropTautology F.2 hφ,
    fun φ ψ F _ ↦ UnimodalFormula.frameValid_axiomK F.2 φ ψ,
    fun _ _ hφ himp F hFC V w ↦ himp F hFC V w (hφ F hFC V w),
    fun _ hφ F hFC V _ u _ ↦ hφ F hFC V u⟩

/-- Normal modal Hilbert derivability generated by an extra axiom set `Ax`. -/
inductive NormalModalDerivable {P : Type u} (Ax : Set (UnimodalFormula P)) :
    UnimodalFormula P → Prop
  | ax {φ : UnimodalFormula P} : φ ∈ Ax → NormalModalDerivable Ax φ
  | propTaut {φ : UnimodalFormula P} : IsPropTautology φ → NormalModalDerivable Ax φ
  | axiomK (φ ψ : UnimodalFormula P) : NormalModalDerivable Ax
      ((UnimodalFormula.box (φ.imp ψ)).imp ((UnimodalFormula.box φ).imp (.box ψ)))
  | mp {φ ψ : UnimodalFormula P} :
      NormalModalDerivable Ax φ → NormalModalDerivable Ax (φ.imp ψ) → NormalModalDerivable Ax ψ
  | nec {φ : UnimodalFormula P} : NormalModalDerivable Ax φ → NormalModalDerivable Ax (.box φ)

/-- Monotonicity of `NormalModalDerivable` in the generating axiom set. -/
theorem NormalModalDerivable.mono {P : Type u} {Ax₁ Ax₂ : Set (UnimodalFormula P)}
    (hsub : Ax₁ ⊆ Ax₂) {φ : UnimodalFormula P} (h : NormalModalDerivable Ax₁ φ) :
    NormalModalDerivable Ax₂ φ := by
  induction h with
  | ax hmem => exact .ax (hsub hmem)
  | propTaut ht => exact .propTaut ht
  | axiomK α β => exact .axiomK α β
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec _ ih => exact .nec ih

/-- Every `NormalModalDerivable Ax` forms a normal modal logic. -/
theorem isNormalModalLogic_normalModalDerivable {P : Type u} (Ax : Set (UnimodalFormula P)) :
    IsNormalModalLogic {φ | NormalModalDerivable Ax φ} :=
  ⟨fun _ ↦ .propTaut, .axiomK, fun _ _ ↦ .mp, fun _ ↦ .nec⟩

/-- Soundness of `NormalModalDerivable Ax` on any Kripke frame validating `Ax`. -/
theorem NormalModalDerivable.sound_frameValid {P : Type u} {W : Type w} {R : W → W → Prop}
    {Ax : Set (UnimodalFormula P)} (hAx : ∀ ψ ∈ Ax, UnimodalFormula.FrameValid R ψ)
    {φ : UnimodalFormula P} (h : NormalModalDerivable Ax φ) : UnimodalFormula.FrameValid R φ := by
  induction h with
  | ax hmem => exact hAx _ hmem
  | propTaut ht => exact frameValid_of_isPropTautology R ht
  | axiomK α β => exact UnimodalFormula.frameValid_axiomK R α β
  | mp _ _ ih₁ ih₂ => exact fun V w ↦ ih₂ V w (ih₁ V w)
  | nec _ ih => exact fun V _ u _ ↦ ih V u

/-- Axiom schema instances of $\mathsf{T}$: $\{\Box \psi \to \psi \mid \psi\}$. -/
def axiomSetT (P : Type u) : Set (UnimodalFormula P) :=
  {θ | ∃ ψ : UnimodalFormula P, θ = (UnimodalFormula.box ψ).imp ψ}

/-- Axiom schema instances of $\mathsf{S4}$: $\mathsf{T} \cup \{\Box \psi \to \Box \Box \psi\}$. -/
def axiomSetS4 (P : Type u) : Set (UnimodalFormula P) :=
  axiomSetT P ∪ {θ | ∃ ψ : UnimodalFormula P, θ = (UnimodalFormula.box ψ).imp (.box (.box ψ))}

/-- Axiom schema instances of $\mathsf{S5}$ (Euclidean presentation). -/
def axiomSetS5 (P : Type u) : Set (UnimodalFormula P) :=
  axiomSetS4 P ∪ {θ | ∃ ψ : UnimodalFormula P, θ = ψ.diamond.imp (.box ψ.diamond)}

/-- Axiom schema instances of $\mathsf{S4B}$ (Brouwer presentation of $\mathsf{S5}$). -/
def axiomSetS4B (P : Type u) : Set (UnimodalFormula P) :=
  axiomSetS4 P ∪ {θ | ∃ ψ : UnimodalFormula P, θ = ψ.imp (.box ψ.diamond)}

/-- Hilbert derivability in the minimal normal modal logic $\mathsf{K}$. -/
abbrev ProvableK {P : Type u} : UnimodalFormula P → Prop := NormalModalDerivable ∅
/-- Hilbert derivability in the reflexive normal modal logic $\mathsf{T}$. -/
abbrev ProvableT {P : Type u} : UnimodalFormula P → Prop := NormalModalDerivable (axiomSetT P)
/-- Hilbert derivability in the reflexive-transitive normal modal logic $\mathsf{S4}$. -/
abbrev ProvableS4 {P : Type u} : UnimodalFormula P → Prop := NormalModalDerivable (axiomSetS4 P)
/-- Hilbert derivability in $\mathsf{S5}$ via Euclidean negative introspection. -/
abbrev ProvableS5 {P : Type u} : UnimodalFormula P → Prop := NormalModalDerivable (axiomSetS5 P)
/-- Hilbert derivability in $\mathsf{S5}$ via the Brouwer symmetry schema over $\mathsf{S4}$. -/
abbrev ProvableS4B {P : Type u} : UnimodalFormula P → Prop := NormalModalDerivable (axiomSetS4B P)

/-- Instance of $\Box \varphi \to \varphi$ in `ProvableS4`. -/
theorem ProvableS4.axiomT {P : Type u} (φ : UnimodalFormula P) :
    ProvableS4 ((UnimodalFormula.box φ).imp φ) := .ax (Or.inl ⟨φ, rfl⟩)

/-- Instance of $\Box \varphi \to \Box \Box \varphi$ in `ProvableS4`. -/
theorem ProvableS4.axiom4 {P : Type u} (φ : UnimodalFormula P) :
    ProvableS4 ((UnimodalFormula.box φ).imp (.box (.box φ))) := .ax (Or.inr ⟨φ, rfl⟩)

/-- Hierarchy inclusion $\mathsf{K} \subseteq \mathsf{T}$. -/
theorem ProvableK.toProvableT {P : Type u} {φ : UnimodalFormula P} (h : ProvableK φ) :
    ProvableT φ := h.mono (Set.empty_subset _)

/-- Hierarchy inclusion $\mathsf{T} \subseteq \mathsf{S4}$. -/
theorem ProvableT.toProvableS4 {P : Type u} {φ : UnimodalFormula P} (h : ProvableT φ) :
    ProvableS4 φ := h.mono Set.subset_union_left

/-- Hierarchy inclusion $\mathsf{S4} \subseteq \mathsf{S5}$. -/
theorem ProvableS4.toProvableS5 {P : Type u} {φ : UnimodalFormula P} (h : ProvableS4 φ) :
    ProvableS5 φ := h.mono Set.subset_union_left

/-- Equivalence of the Euclidean ($\Diamond \varphi \to \Box \Diamond \varphi$) and Brouwer
($\varphi \to \Box \Diamond \varphi$) axiomatizations of $\mathsf{S5}$ over $\mathsf{S4}$. -/
theorem provableS5_iff_provableS4B {P : Type u} {φ : UnimodalFormula P} :
    ProvableS5 φ ↔ ProvableS4B φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | propTaut ht => exact .propTaut ht
    | axiomK α β => exact .axiomK α β
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    | nec _ ih => exact .nec ih
    | ax hmem =>
      rcases hmem with hS4 | ⟨α, rfl⟩; · exact .ax (Or.inl hS4)
      have hdne : IsPropTautology ((UnimodalFormula.box α.neg).imp α.diamond.neg) := fun v ↦ by
        simp only [UnimodalFormula.diamond_def, evalPropAtom, evalPropAtom_neg]
        cases v (.box α.neg) <;> rfl
      have h1 : ProvableS4B ((UnimodalFormula.box α.neg).imp (.box α.diamond.neg)) :=
        .mp (.mp (.nec (.propTaut hdne)) (.axiomK _ _))
          (.mp (.ax (Or.inl (Or.inr ⟨α.neg, rfl⟩))) (.propTaut (isPropTautology_imp_trans _ _ _)))
      have hdd : ProvableS4B (α.diamond.diamond.imp α.diamond) :=
        .mp h1 (.propTaut fun v ↦ by
          simp only [UnimodalFormula.diamond_def, evalPropAtom, evalPropAtom_neg]
          cases v (.box α.neg) <;> cases v (.box ((UnimodalFormula.box α.neg).neg.neg)) <;> rfl)
      exact .mp (.mp (.nec hdd) (.axiomK _ _))
        (.mp (.ax (Or.inr ⟨α.diamond, rfl⟩)) (.propTaut (isPropTautology_imp_trans _ _ _)))
  · induction h with
    | propTaut ht => exact .propTaut ht
    | axiomK α β => exact .axiomK α β
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    | nec _ ih => exact .nec ih
    | ax hmem =>
      rcases hmem with hS4 | ⟨α, rfl⟩; · exact .ax (Or.inl hS4)
      have hle_diam : ProvableS5 (α.imp α.diamond) :=
        .mp (.ax (Or.inl (Or.inl ⟨α.neg, rfl⟩))) (.propTaut fun v ↦ by
          simp only [UnimodalFormula.diamond_def, evalPropAtom, evalPropAtom_neg]
          cases evalPropAtom v α <;> cases v (.box α.neg) <;> rfl)
      exact .mp (.ax (Or.inr ⟨α, rfl⟩))
        (.mp hle_diam (.propTaut (isPropTautology_imp_trans _ _ _)))

/-- Relational Kripke soundness of $\mathsf{S4}$ on reflexive and transitive frames. -/
theorem ProvableS4.sound_frameValid {P : Type u} {W : Type w} {R : W → W → Prop}
    [hrefl : Std.Refl R] [htrans : IsTrans W R] {φ : UnimodalFormula P} (h : ProvableS4 φ) :
    UnimodalFormula.FrameValid R φ :=
  NormalModalDerivable.sound_frameValid (by
    rintro _ (⟨α, rfl⟩ | ⟨α, rfl⟩)
    · exact fun _ w hw ↦ hw w (hrefl.refl w)
    · exact fun _ _ hw u hwu v huv ↦ hw v (htrans.trans _ u v hwu huv)) h

/-- Relational Kripke soundness of $\mathsf{S5}$ on equivalence frames. -/
theorem ProvableS5.sound_frameValid {P : Type u} {W : Type w} {R : W → W → Prop}
    (heqv : Equivalence R) {φ : UnimodalFormula P} (h : ProvableS5 φ) :
    UnimodalFormula.FrameValid R φ :=
  NormalModalDerivable.sound_frameValid (by
    rintro _ ((⟨α, rfl⟩ | ⟨α, rfl⟩) | ⟨α, rfl⟩)
    · exact fun _ w hw ↦ hw w (heqv.refl w)
    · exact fun _ _ hw u hwu v huv ↦ hw v (heqv.trans hwu huv)
    · intro V w hdiam u hwu
      obtain ⟨v, hwv, hv⟩ := (UnimodalFormula.satisfies_diamond R V w α).mp hdiam
      exact (UnimodalFormula.satisfies_diamond R V u α).mpr
        ⟨v, heqv.trans (heqv.symm hwu) hwv, hv⟩) h

/-- Exact Kripke frame correspondence for the $\mathsf{T}$ schema $\Box \varphi \to \varphi$. -/
theorem frameValid_axiomT_iff_refl {W : Type w} (R : W → W → Prop) :
    (∀ φ : UnimodalFormula Unit, UnimodalFormula.FrameValid R ((UnimodalFormula.box φ).imp φ)) ↔
      Std.Refl R :=
  ⟨fun h ↦ ⟨fun w ↦ h (.var ()) (fun _ ↦ {u | R w u}) w fun _ hwu ↦ hwu⟩,
    fun hr _ _ w hw ↦ hw w (hr.refl w)⟩

/-- Exact Kripke frame correspondence for $\mathsf{S4}$. -/
theorem frameValid_s4_iff_refl_trans {W : Type w} (R : W → W → Prop) :
    (∀ φ : UnimodalFormula Unit, ProvableS4 φ → UnimodalFormula.FrameValid R φ) ↔
      Std.Refl R ∧ IsTrans W R :=
  ⟨fun h ↦ ⟨⟨fun w ↦ h _ (ProvableS4.axiomT (.var ())) (fun _ ↦ {x | R w x}) w fun _ hwx ↦ hwx⟩,
      ⟨fun w u v hwu huv ↦ h _ (ProvableS4.axiom4 (.var ()))
        (fun _ ↦ {x | R w x}) w (fun _ hwx ↦ hwx) u hwu v huv⟩⟩,
    fun ⟨_, _⟩ _ hφ ↦ ProvableS4.sound_frameValid hφ⟩

/-- Exact Kripke frame correspondence for $\mathsf{S5}$. -/
theorem frameValid_s5_iff_equivalence {W : Type w} (R : W → W → Prop) :
    (∀ φ : UnimodalFormula Unit, ProvableS5 φ → UnimodalFormula.FrameValid R φ) ↔
      Equivalence R := by
  refine ⟨fun h ↦ ⟨fun w ↦ h _ (ProvableS4.axiomT (.var ())).toProvableS5
      (fun _ ↦ {x | R w x}) w fun _ hwx ↦ hwx, fun {w u} hwu ↦ ?_,
    fun {w u v} hwu huv ↦ h _ (ProvableS4.axiom4 (.var ())).toProvableS5
      (fun _ ↦ {x | R w x}) w (fun _ hwx ↦ hwx) u hwu v huv⟩,
    fun heqv _ hφ ↦ ProvableS5.sound_frameValid heqv hφ⟩
  have hB : ProvableS5 ((UnimodalFormula.var ()).imp (.box (UnimodalFormula.var ()).diamond)) :=
    provableS5_iff_provableS4B.mpr (.ax (Or.inr ⟨.var (), rfl⟩))
  obtain ⟨z, huz, rfl⟩ := (UnimodalFormula.satisfies_diamond R _ u (.var ())).mp
    (h _ hB (fun _ ↦ {w}) w rfl u hwu)
  exact huz

/-- The parity equivalence relation `w.1 % 2 = v.1 % 2` on `Fin 3`, partitioning worlds into
`{0, 2}` and `{1}`. -/
def fin3ParityRel (w v : Fin 3) : Prop := w.1 % 2 = v.1 % 2

/-- `fin3ParityRel` is a non-discrete, non-universal equivalence relation on `Fin 3`. -/
theorem equivalence_fin3ParityRel : Equivalence fin3ParityRel :=
  ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Counterexample refuting frame validity of $p \to \Box p$ on `(Fin 3, fin3ParityRel)`. -/
theorem not_frameValid_imp_box_fin3ParityRel :
    ¬ UnimodalFormula.FrameValid fin3ParityRel
      ((UnimodalFormula.var ()).imp (.box (.var ()))) := fun hvalid ↦
  (by decide : (2 : Fin 3) ≠ 0) (hvalid (fun _ ↦ {0}) 0 rfl 2 rfl)

/-- Sharp frame correspondence for $\varphi \to \Box \varphi$: all instances are valid iff
`∀ w v : W, R w v → w = v`. -/
theorem frameValid_imp_box_iff_subsingleton_rel {W : Type w} (R : W → W → Prop) :
    (∀ φ : UnimodalFormula Unit, UnimodalFormula.FrameValid R (φ.imp (.box φ))) ↔
      ∀ w v : W, R w v → w = v :=
  ⟨fun h w v hwv ↦ (h (.var ()) (fun _ ↦ {w}) w rfl v hwv : v ∈ ({w} : Set W)).symm,
    fun h _ _ w hw u hwu ↦ h w u hwu ▸ hw⟩

end ModalHierarchy

/-! ### McKinsey–Tarski Topological Semantics, $\Diamond$-Closed Co-Heyting Algebras, and
Completeness of $\mathsf{S4}$ -/

section TopologicalS4

/-- Topological subset algebra `TopSetAlgebra X` of a topological space `X`, wrapping `Set X` so
that `box` acts as `interior` and `diamond` acts as `closure`. -/
@[ext]
structure TopSetAlgebra (X : Type w) [TopologicalSpace X] where
  /-- Construct a `TopSetAlgebra X` element from a subset `s : Set X`. -/
  ofSet ::
  /-- Underlying subset of `X`. -/
  toSet : Set X

namespace TopSetAlgebra
variable {X : Type w} [TopologicalSpace X]

/-- Equivalence between `Set X` and `TopSetAlgebra X`. -/
def equivSet : Set X ≃ TopSetAlgebra X := ⟨ofSet, toSet, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Normal modal algebra structure on `TopSetAlgebra X` with necessity `interior`. -/
instance instModalAlgebra : ModalAlgebra (TopSetAlgebra X) :=
  { equivSet.symm.booleanAlgebra with
    box s := ofSet (interior s.toSet)
    box_top := congrArg ofSet interior_univ
    box_inf s t := congrArg ofSet (interior_inter (s := s.toSet) (t := t.toSet)) }

/-- Interior ($\mathsf{S4}$) modal algebra instance on `TopSetAlgebra X`. -/
instance instIsInteriorAlgebra : ModalAlgebra.IsInteriorAlgebra (TopSetAlgebra X) where
  box_le _ := interior_subset
  box_le_box_box _ := interior_interior.symm.subset

/-- Underlying set of `⊤ : TopSetAlgebra X` is `Set.univ`. -/
@[simp, grind =] theorem toSet_top : (⊤ : TopSetAlgebra X).toSet = Set.univ := rfl
/-- Underlying set of `sᶜ` is `s.toSetᶜ`. -/
@[grind =] theorem toSet_compl (s : TopSetAlgebra X) : (sᶜ).toSet = s.toSetᶜ := rfl
/-- Necessity on `TopSetAlgebra X` acts on underlying sets as `interior`. -/
@[simp, grind =] theorem toSet_box (s : TopSetAlgebra X) :
    (ModalAlgebra.box s).toSet = interior s.toSet := rfl

/-- Dual possibility on `TopSetAlgebra X` acts on underlying sets as `closure`. -/
@[simp, grind =] theorem toSet_diamond (s : TopSetAlgebra X) :
    (ModalAlgebra.diamond s).toSet = closure s.toSet := by
  rw [ModalAlgebra.diamond_def, toSet_compl, toSet_box, toSet_compl,
    closure_eq_compl_interior_compl]

end TopSetAlgebra

/-- Topological McKinsey–Tarski evaluation $\mathcal{O}_\varphi \subseteq X$ under `V : P → Set X`,
interpreting `box` as `interior` and `diamond` as `closure`. -/
def topEval {P : Type u} {X : Type w} [TopologicalSpace X] (V : P → Set X) :
    UnimodalFormula P → Set X
  | .var p => V p
  | .bot => ∅
  | .imp φ ψ => (topEval V φ)ᶜ ∪ topEval V ψ
  | .box φ => interior (topEval V φ)

/-- Identification of `topEval V φ` with algebraic evaluation in `TopSetAlgebra X`. -/
@[simp, grind =] theorem topEval_eq_evalModalAlgebra {P : Type u} {X : Type w} [TopologicalSpace X]
    (V : P → Set X) (φ : UnimodalFormula P) :
    topEval V φ =
      (UnimodalFormula.evalModalAlgebra (fun p ↦ TopSetAlgebra.ofSet (V p)) φ).toSet := by
  induction φ with
  | var _ | bot => rfl
  | imp _ _ ihφ ihψ => change (topEval V _)ᶜ ∪ topEval V _ = _; rw [ihφ, ihψ]; rfl
  | box _ ih => change interior (topEval V _) = _; rw [ih]; rfl

/-- Topological evaluation of `box φ` equals `interior (topEval V φ)`. -/
theorem topEval_box {P : Type u} {X : Type w} [TopologicalSpace X] (V : P → Set X)
    (φ : UnimodalFormula P) : topEval V (.box φ) = interior (topEval V φ) := rfl

/-- Topological evaluation of `φ.diamond` equals `closure (topEval V φ)`. -/
theorem topEval_diamond {P : Type u} {X : Type w} [TopologicalSpace X] (V : P → Set X)
    (φ : UnimodalFormula P) : topEval V φ.diamond = closure (topEval V φ) := by
  simp only [topEval_eq_evalModalAlgebra, UnimodalFormula.evalModalAlgebra_diamond,
    TopSetAlgebra.toSet_diamond]

/-- For every valuation `V` and formula `φ`, `topEval V (.box φ)` is open in `X`. -/
theorem isOpen_topEval_box {P : Type u} {X : Type w} [TopologicalSpace X] (V : P → Set X)
    (φ : UnimodalFormula P) : IsOpen (topEval V (.box φ)) := isOpen_interior

/-- For every valuation `V` and formula `φ`, `topEval V φ.diamond` is closed in `X`. -/
theorem isClosed_topEval_diamond {P : Type u} {X : Type w} [TopologicalSpace X] (V : P → Set X)
    (φ : UnimodalFormula P) : IsClosed (topEval V φ.diamond) := by
  rw [topEval_diamond]; exact isClosed_closure

/-! #### The Co-Heyting Algebra of $\Diamond$-Closed Elements -/

/-- Bundled carrier $\mathcal{C}(A) = \{a \in A \mid \Diamond a = a\}$ of $\Diamond$-closed
elements of a normal modal algebra `A`. -/
abbrev ClosedElem (A : Type u) [ModalAlgebra A] : Type u :=
  {a : A // ModalAlgebra.diamond a = a}

namespace ClosedElem
section Basic
variable {A : Type u} [ModalAlgebra A]

/-- Fixed-point equation `ModalAlgebra.diamond (a : A) = a` for `a : ClosedElem A`. -/
@[simp, grind =] theorem diamond_coe (a : ClosedElem A) : ModalAlgebra.diamond (a : A) = a := a.2
/-- Bottom element `⊥` of `ClosedElem A`. -/
instance instBot : Bot (ClosedElem A) := ⟨⟨⊥, ModalAlgebra.diamond_bot⟩⟩
/-- Binary join `⊔` on `ClosedElem A`. -/
instance instSup : Max (ClosedElem A) where
  max a b := ⟨(a : A) ⊔ b, by rw [ModalAlgebra.diamond_sup, a.2, b.2]⟩
/-- Coercion of `⊥ : ClosedElem A` is `⊥`. -/
@[simp, norm_cast, grind =] theorem coe_bot : ((⊥ : ClosedElem A) : A) = ⊥ := rfl
/-- Coercion of `a ⊔ b : ClosedElem A` is `(a : A) ⊔ b`. -/
@[simp, norm_cast, grind =] theorem coe_sup (a b : ClosedElem A) :
    ((a ⊔ b : ClosedElem A) : A) = (a : A) ⊔ b := rfl

end Basic

section InteriorCoheyting
variable {A : Type u} [ModalAlgebra A] [ModalAlgebra.IsInteriorAlgebra A]

/-- Top element `⊤` of `ClosedElem A` in an interior algebra. -/
instance instTop : Top (ClosedElem A) := ⟨⟨⊤, ModalAlgebra.diamond_top⟩⟩

/-- Binary meet `⊓` on `ClosedElem A` in an interior algebra. -/
instance instInf : Min (ClosedElem A) where
  min a b := ⟨(a : A) ⊓ b, le_antisymm
    ((ModalAlgebra.diamond_inf_le (a : A) (b : A)).trans_eq (by rw [a.2, b.2]))
    (ModalAlgebra.le_diamond _)⟩

/-- Co-Heyting difference `a \ b = ◇(a ⊓ bᶜ)` on `ClosedElem A`. -/
instance instSDiff : SDiff (ClosedElem A) where
  sdiff a b := ⟨ModalAlgebra.diamond ((a : A) ⊓ (b : A)ᶜ), ModalAlgebra.diamond_diamond _⟩

/-- Co-Heyting negation `￢a = ◇(aᶜ)` on `ClosedElem A`. -/
instance instHNot : HNot (ClosedElem A) where
  hnot a := ⟨ModalAlgebra.diamond (a : A)ᶜ, ModalAlgebra.diamond_diamond _⟩

/-- Coercion of `⊤ : ClosedElem A` is `⊤`. -/
@[simp, norm_cast, grind =] theorem coe_top : ((⊤ : ClosedElem A) : A) = ⊤ := rfl
/-- Coercion of `a ⊓ b : ClosedElem A` is `(a : A) ⊓ b`. -/
@[simp, norm_cast, grind =] theorem coe_inf (a b : ClosedElem A) :
    ((a ⊓ b : ClosedElem A) : A) = (a : A) ⊓ b := rfl
/-- Coercion of co-Heyting subtraction `a \ b : ClosedElem A` is `◇(a ⊓ bᶜ)`. -/
@[norm_cast, grind =] theorem coe_sdiff (a b : ClosedElem A) :
    ((a \ b : ClosedElem A) : A) = ModalAlgebra.diamond ((a : A) ⊓ (b : A)ᶜ) := rfl
/-- Coercion of co-Heyting negation `￢a : ClosedElem A` is `◇(aᶜ)`. -/
@[norm_cast, grind =] theorem coe_hnot (a : ClosedElem A) :
    ((￢a : ClosedElem A) : A) = ModalAlgebra.diamond (a : A)ᶜ := rfl

/-- Bounded order instance on `ClosedElem A`. -/
instance instBoundedOrder : BoundedOrder (ClosedElem A) :=
  BoundedOrder.lift Subtype.val (fun _ _ ↦ id) coe_top coe_bot

/-- Distributive lattice instance on `ClosedElem A`. -/
instance instDistribLattice : DistribLattice (ClosedElem A) :=
  Subtype.coe_injective.distribLattice Subtype.val .rfl .rfl coe_sup coe_inf

/-- Dual McKinsey–Tarski co-Heyting algebra structure on `ClosedElem A`. -/
instance instCoheytingAlgebra : CoheytingAlgebra (ClosedElem A) :=
  { CoheytingAlgebra.ofSDiff (· \ ·) fun a b c ↦ by
      have hd : ModalAlgebra.diamond ((a : A) ⊓ (b : A)ᶜ) ≤ (c : A) ↔ (a : A) ⊓ (b : A)ᶜ ≤ c :=
        ⟨fun h ↦ (ModalAlgebra.le_diamond _).trans h,
          fun h ↦ (ModalAlgebra.diamond_mono h).trans_eq c.2⟩
      change ModalAlgebra.diamond ((a : A) ⊓ (b : A)ᶜ) ≤ (c : A) ↔ (a : A) ≤ (b : A) ⊔ c
      rw [hd, ← _root_.sdiff_eq, _root_.sdiff_le_iff] with
    hnot := HNot.hnot
    top_sdiff a := Subtype.ext <| by
      change ModalAlgebra.diamond (⊤ ⊓ (a : A)ᶜ) = ModalAlgebra.diamond (a : A)ᶜ; rw [top_inf_eq] }

end InteriorCoheyting
end ClosedElem

/-- Complement order isomorphism between `ClosedElem A` and `(ModalAlgebra.OpenElem A)ᵒᵈ`. -/
def closedElemOrderIsoOpenElemDual (A : Type u) [ModalAlgebra A] :
    ClosedElem A ≃o (ModalAlgebra.OpenElem A)ᵒᵈ where
  toFun a := toDual (ModalAlgebra.OpenElem.mk (a : A)ᶜ <| by
    rw [ModalAlgebra.isOpenElem_iff, ← ModalAlgebra.compl_diamond, a.2])
  invFun b := ⟨((ofDual b : ModalAlgebra.OpenElem A) : A)ᶜ, by
    rw [ModalAlgebra.diamond_def, compl_compl, (ofDual b).box_coe]⟩
  left_inv a := by apply Subtype.ext; change (a : A)ᶜᶜ = a; exact compl_compl (a : A)
  right_inv b := ofDual.injective (ModalAlgebra.OpenElem.ext (compl_compl _))
  map_rel_iff' {a b} := by
    change toDual (ModalAlgebra.OpenElem.mk (a : A)ᶜ _) ≤
      toDual (ModalAlgebra.OpenElem.mk (b : A)ᶜ _) ↔ a ≤ b
    rw [toDual_le_toDual, ← ModalAlgebra.OpenElem.coe_le_coe, ModalAlgebra.OpenElem.coe_mk,
      ModalAlgebra.OpenElem.coe_mk, compl_le_compl_iff_le, Subtype.coe_le_coe]

/-- Order isomorphism identifying `ModalAlgebra.OpenElem (TopSetAlgebra X)` with `Opens X`. -/
def openElemTopSetOrderIso (X : Type w) [TopologicalSpace X] :
    ModalAlgebra.OpenElem (TopSetAlgebra X) ≃o TopologicalSpace.Opens X where
  toFun U := ⟨(U : TopSetAlgebra X).toSet,
    interior_eq_iff_isOpen.mp (congrArg TopSetAlgebra.toSet U.box_coe)⟩
  invFun V := ModalAlgebra.OpenElem.mk (TopSetAlgebra.ofSet (V : Set X))
    (TopSetAlgebra.ext V.isOpen.interior_eq)
  left_inv _ := ModalAlgebra.OpenElem.ext rfl
  right_inv _ := TopologicalSpace.Opens.ext rfl
  map_rel_iff' := Iff.rfl

/-- Order isomorphism identifying `ClosedElem (TopSetAlgebra X)` with `Closeds X`. -/
def closedElemTopSetOrderIso (X : Type w) [TopologicalSpace X] :
    ClosedElem (TopSetAlgebra X) ≃o TopologicalSpace.Closeds X where
  toFun C := ⟨(C : TopSetAlgebra X).toSet, closure_eq_iff_isClosed.mp
    ((TopSetAlgebra.toSet_diamond _).symm.trans (congrArg TopSetAlgebra.toSet C.2))⟩
  invFun D := ⟨TopSetAlgebra.ofSet (D : Set X),
    TopSetAlgebra.ext ((TopSetAlgebra.toSet_diamond _).trans D.isClosed.closure_eq)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := TopologicalSpace.Closeds.ext rfl
  map_rel_iff' := Iff.rfl

/-! #### Lindenbaum–Tarski Interior Algebra of $\mathsf{S4}$ and Topological Completeness -/

/-- Propositional syllogism in `ProvableS4`. -/
theorem provableS4_syll {P : Type u} {φ ψ χ : UnimodalFormula P}
    (h1 : ProvableS4 (φ.imp ψ)) (h2 : ProvableS4 (ψ.imp χ)) : ProvableS4 (φ.imp χ) :=
  .mp h2 (.mp h1 (.propTaut (isPropTautology_imp_trans φ ψ χ)))

/-- Monotonicity of `box` over `imp` in `ProvableS4`. -/
theorem provableS4_box_imp {P : Type u} {φ ψ : UnimodalFormula P}
    (h : ProvableS4 (φ.imp ψ)) : ProvableS4 ((UnimodalFormula.box φ).imp (.box ψ)) :=
  .mp (.nec h) (.axiomK φ ψ)

/-- Mutual $\mathsf{S4}$-provability equivalence relation on `UnimodalFormula P`. -/
def lindenbaumS4Setoid (P : Type u) : Setoid (UnimodalFormula P) where
  r φ ψ := ProvableS4 (φ.imp ψ) ∧ ProvableS4 (ψ.imp φ)
  iseqv :=
    { refl φ := by
        have hid : ProvableS4 (φ.imp φ) := .propTaut fun v ↦ by
          simp only [evalPropAtom]; cases evalPropAtom v φ <;> rfl
        exact ⟨hid, hid⟩
      symm h := h.symm
      trans h1 h2 := ⟨provableS4_syll h1.1 h2.1, provableS4_syll h2.2 h1.2⟩ }

/-- The Lindenbaum–Tarski quotient carrier `LindenbaumS4 P` of $\mathsf{S4}$ over `P`. -/
abbrev LindenbaumS4 (P : Type u) : Type u := Quotient (lindenbaumS4Setoid P)

namespace LindenbaumS4

variable {P : Type u}

/-- Equivalence class `[φ]` of a modal formula `φ` in `LindenbaumS4 P`. -/
abbrev mk (φ : UnimodalFormula P) : LindenbaumS4 P := Quotient.mk (lindenbaumS4Setoid P) φ

private theorem s4_mp2 {α β γ : UnimodalFormula P} (ha : ProvableS4 α) (hb : ProvableS4 β)
    (ht : IsPropTautology (α.imp (β.imp γ))) : ProvableS4 γ := .mp hb (.mp ha (.propTaut ht))

/-- Normal `ModalAlgebra` structure on `LindenbaumS4 P` with `box [φ] = [□φ]`. -/
instance instModalAlgebra : ModalAlgebra (LindenbaumS4 P) where
  le := Quotient.lift₂ (s₁ := lindenbaumS4Setoid P) (s₂ := lindenbaumS4Setoid P)
    (fun φ ψ ↦ ProvableS4 (φ.imp ψ)) <| by
      intro _ _ _ _ h1 h2
      exact propext ⟨fun h ↦ provableS4_syll h1.2 (provableS4_syll h h2.1),
        fun h ↦ provableS4_syll h1.1 (provableS4_syll h h2.2)⟩
  top := mk .top
  bot := mk .bot
  compl := Quotient.map (sa := lindenbaumS4Setoid P) (sb := lindenbaumS4Setoid P)
    UnimodalFormula.neg <| by
      intro φ ψ h
      refine ⟨.mp h.2 (.propTaut fun v ↦ ?_), .mp h.1 (.propTaut fun v ↦ ?_)⟩ <;>
        (simp only [evalPropAtom, evalPropAtom_neg]
         cases evalPropAtom v φ <;> cases evalPropAtom v ψ <;> rfl)
  sup := Quotient.map₂ (sa := lindenbaumS4Setoid P) (sb := lindenbaumS4Setoid P)
    (sc := lindenbaumS4Setoid P) UnimodalFormula.or <| by
      intro a₁ a₂ ha b₁ b₂ hb
      refine ⟨s4_mp2 ha.1 hb.1 fun v ↦ ?_, s4_mp2 ha.2 hb.2 fun v ↦ ?_⟩ <;>
        (simp only [evalPropAtom, evalPropAtom_or]; cases evalPropAtom v a₁ <;>
          cases evalPropAtom v a₂ <;> cases evalPropAtom v b₁ <;> cases evalPropAtom v b₂ <;> rfl)
  inf := Quotient.map₂ (sa := lindenbaumS4Setoid P) (sb := lindenbaumS4Setoid P)
    (sc := lindenbaumS4Setoid P) UnimodalFormula.and <| by
      intro a₁ a₂ ha b₁ b₂ hb
      refine ⟨s4_mp2 ha.1 hb.1 fun v ↦ ?_, s4_mp2 ha.2 hb.2 fun v ↦ ?_⟩ <;>
        (simp only [evalPropAtom, evalPropAtom_and]; cases evalPropAtom v a₁ <;>
          cases evalPropAtom v a₂ <;> cases evalPropAtom v b₁ <;> cases evalPropAtom v b₂ <;> rfl)
  himp := Quotient.map₂ (sa := lindenbaumS4Setoid P) (sb := lindenbaumS4Setoid P)
    (sc := lindenbaumS4Setoid P) (fun φ ψ ↦ ψ.or φ.neg) <| by
      intro a₁ a₂ ha b₁ b₂ hb
      refine ⟨s4_mp2 hb.1 ha.2 fun v ↦ ?_, s4_mp2 hb.2 ha.1 fun v ↦ ?_⟩ <;>
        (simp only [evalPropAtom, evalPropAtom_or, evalPropAtom_neg]; cases evalPropAtom v a₁ <;>
          cases evalPropAtom v a₂ <;> cases evalPropAtom v b₁ <;> cases evalPropAtom v b₂ <;> rfl)
  sdiff := Quotient.map₂ (sa := lindenbaumS4Setoid P) (sb := lindenbaumS4Setoid P)
    (sc := lindenbaumS4Setoid P) (fun φ ψ ↦ φ.and ψ.neg) <| by
      intro a₁ a₂ ha b₁ b₂ hb
      refine ⟨s4_mp2 ha.1 hb.2 fun v ↦ ?_, s4_mp2 ha.2 hb.1 fun v ↦ ?_⟩ <;>
        (simp only [evalPropAtom, evalPropAtom_and, evalPropAtom_neg]; cases evalPropAtom v a₁ <;>
          cases evalPropAtom v a₂ <;> cases evalPropAtom v b₁ <;> cases evalPropAtom v b₂ <;> rfl)
  le_refl := by
    exact Quotient.ind fun φ ↦ .propTaut fun v ↦ by
      simp only [evalPropAtom]; cases evalPropAtom v φ <;> rfl
  le_trans := by exact fun x y z ↦ Quotient.inductionOn₃ x y z fun _ _ _ ↦ provableS4_syll
  le_antisymm := by exact Quotient.ind₂ fun _ _ h1 h2 ↦ Quotient.sound ⟨h1, h2⟩
  le_sup_left := by
    exact Quotient.ind₂ fun φ ψ ↦ .propTaut fun v ↦ by
      simp only [evalPropAtom, evalPropAtom_or]
      cases evalPropAtom v φ <;> cases evalPropAtom v ψ <;> rfl
  le_sup_right := by
    exact Quotient.ind₂ fun φ ψ ↦ .propTaut fun v ↦ by
      simp only [evalPropAtom, evalPropAtom_or]
      cases evalPropAtom v φ <;> cases evalPropAtom v ψ <;> rfl
  sup_le := by
    exact fun x y z ↦ Quotient.inductionOn₃ x y z fun φ ψ χ h1 h2 ↦ s4_mp2 h1 h2 fun v ↦ by
      simp only [evalPropAtom, evalPropAtom_or]
      cases evalPropAtom v φ <;> cases evalPropAtom v ψ <;> cases evalPropAtom v χ <;> rfl
  inf_le_left := by
    exact Quotient.ind₂ fun φ ψ ↦ .propTaut fun v ↦ by
      simp only [evalPropAtom, evalPropAtom_and]
      cases evalPropAtom v φ <;> cases evalPropAtom v ψ <;> rfl
  inf_le_right := by
    exact Quotient.ind₂ fun φ ψ ↦ .propTaut fun v ↦ by
      simp only [evalPropAtom, evalPropAtom_and]
      cases evalPropAtom v φ <;> cases evalPropAtom v ψ <;> rfl
  le_inf := by
    exact fun x y z ↦ Quotient.inductionOn₃ x y z fun φ ψ χ h1 h2 ↦ s4_mp2 h1 h2 fun v ↦ by
      simp only [evalPropAtom, evalPropAtom_and]
      cases evalPropAtom v φ <;> cases evalPropAtom v ψ <;> cases evalPropAtom v χ <;> rfl
  le_top := by
    exact Quotient.ind fun φ ↦ .propTaut fun v ↦ by
      simp only [evalPropAtom, evalPropAtom_top]; cases evalPropAtom v φ <;> rfl
  bot_le := by
    exact Quotient.ind fun φ ↦ .propTaut fun v ↦ by
      simp only [evalPropAtom]; cases evalPropAtom v φ <;> rfl
  le_sup_inf := by
    exact fun x y z ↦ Quotient.inductionOn₃ x y z fun φ ψ χ ↦ .propTaut fun v ↦ by
      simp only [evalPropAtom, evalPropAtom_or, evalPropAtom_and]
      cases evalPropAtom v φ <;> cases evalPropAtom v ψ <;> cases evalPropAtom v χ <;> rfl
  inf_compl_le_bot := by
    exact Quotient.ind fun φ ↦ .propTaut fun v ↦ by
      simp only [evalPropAtom, evalPropAtom_and, evalPropAtom_neg]; cases evalPropAtom v φ <;> rfl
  top_le_sup_compl := by
    exact Quotient.ind fun φ ↦ .propTaut fun v ↦ by
      simp only [evalPropAtom, evalPropAtom_top, evalPropAtom_or, evalPropAtom_neg]
      cases evalPropAtom v φ <;> rfl
  sdiff_eq := by exact Quotient.ind₂ fun _ _ ↦ rfl
  himp_eq := by exact Quotient.ind₂ fun _ _ ↦ rfl
  box := Quotient.map (sa := lindenbaumS4Setoid P) (sb := lindenbaumS4Setoid P)
    UnimodalFormula.box <| by intro _ _ h; exact ⟨provableS4_box_imp h.1, provableS4_box_imp h.2⟩
  box_top := by
    exact Quotient.sound ⟨ProvableS4.axiomT .top, .mp (.nec (.propTaut evalPropAtom_top))
      (.propTaut fun v ↦ by simp [evalPropAtom, evalPropAtom_top])⟩
  box_inf := by
    refine Quotient.ind₂ fun φ ψ ↦ Quotient.sound ?_
    have hp1 := provableS4_box_imp (φ := φ.and ψ) (ψ := φ) (.propTaut fun v ↦ by
      simp only [evalPropAtom, evalPropAtom_and]
      cases evalPropAtom v φ <;> cases evalPropAtom v ψ <;> rfl)
    have hp2 := provableS4_box_imp (φ := φ.and ψ) (ψ := ψ) (.propTaut fun v ↦ by
      simp only [evalPropAtom, evalPropAtom_and]
      cases evalPropAtom v φ <;> cases evalPropAtom v ψ <;> rfl)
    have hcur := provableS4_syll (provableS4_box_imp (φ := φ) (ψ := ψ.imp (φ.and ψ))
      (.propTaut fun v ↦ by
        simp only [evalPropAtom, evalPropAtom_and]
        cases evalPropAtom v φ <;> cases evalPropAtom v ψ <;> rfl)) (.axiomK ψ (φ.and ψ))
    exact ⟨s4_mp2 hp1 hp2 fun v ↦ by
        simp only [evalPropAtom, evalPropAtom_and]
        cases v (.box (φ.and ψ)) <;> cases v (.box φ) <;> cases v (.box ψ) <;> rfl,
      .mp hcur (.propTaut fun v ↦ by
        simp only [evalPropAtom, evalPropAtom_and]
        cases v (.box φ) <;> cases v (.box ψ) <;> cases v (.box (φ.and ψ)) <;> rfl)⟩

/-- `LindenbaumS4 P` is an interior ($\mathsf{S4}$) modal algebra. -/
instance instIsInteriorAlgebra : ModalAlgebra.IsInteriorAlgebra (LindenbaumS4 P) where
  box_le := by exact Quotient.ind ProvableS4.axiomT
  box_le_box_box := by exact Quotient.ind ProvableS4.axiom4

/-- Evaluating a formula `φ` in `LindenbaumS4 P` under `p ↦ [var p]` recovers `[φ]`. -/
@[simp, grind =] theorem evalModalAlgebra_mk_var (φ : UnimodalFormula P) :
    UnimodalFormula.evalModalAlgebra (fun p ↦ mk (.var p)) φ = mk φ := by
  induction φ with
  | var _ | bot => rfl
  | imp α β ihα ihβ =>
    rw [UnimodalFormula.evalModalAlgebra_imp, ihα, ihβ]
    refine Quotient.sound ⟨.propTaut fun v ↦ ?_, .propTaut fun v ↦ ?_⟩ <;>
      (simp only [evalPropAtom, evalPropAtom_or, evalPropAtom_neg]
       cases evalPropAtom v α <;> cases evalPropAtom v β <;> rfl)
  | box α ih => rw [UnimodalFormula.evalModalAlgebra_box, ih]; rfl

/-- An equivalence class `mk φ` in `LindenbaumS4 P` equals `⊤` if and only if `ProvableS4 φ`. -/
@[simp, grind =] theorem mk_eq_top_iff (φ : UnimodalFormula P) :
    mk φ = (⊤ : LindenbaumS4 P) ↔ ProvableS4 φ := by
  change Quotient.mk (lindenbaumS4Setoid P) φ = Quotient.mk (lindenbaumS4Setoid P) .top ↔ _
  rw [Quotient.eq]
  refine ⟨fun ⟨_, h⟩ ↦ .mp (.propTaut evalPropAtom_top) h, fun h ↦ ⟨?_, ?_⟩⟩
  · exact .propTaut fun v ↦ by
      simp only [evalPropAtom, evalPropAtom_top]; cases evalPropAtom v φ <;> rfl
  · exact .mp h (.propTaut fun v ↦ by
      simp only [evalPropAtom, evalPropAtom_top]; cases evalPropAtom v φ <;> rfl)

/-- The $\Box$-open elements of `LindenbaumS4 P` are precisely `{[□φ] | φ}`. -/
theorem range_mk_box_eq_isOpenElem :
    {q : LindenbaumS4 P | ∃ φ : UnimodalFormula P, q = mk (.box φ)} =
      {q : LindenbaumS4 P | ModalAlgebra.IsOpenElem q} :=
  Set.ext fun q ↦ ⟨fun ⟨φ, hq⟩ ↦ hq ▸ ModalAlgebra.isOpenElem_box (mk φ),
    Quotient.inductionOn q fun φ hopen ↦ ⟨φ, hopen.box_eq.symm⟩⟩

/-- The $\Diamond$-closed elements of `LindenbaumS4 P` are precisely `{[◇φ] | φ}`. -/
theorem range_mk_diamond_eq_closedElem :
    {q : LindenbaumS4 P | ∃ φ : UnimodalFormula P, q = mk φ.diamond} =
      {q : LindenbaumS4 P | ModalAlgebra.diamond q = q} := by
  ext q
  have hd (φ : UnimodalFormula P) : mk φ.diamond = ModalAlgebra.diamond (mk φ) := by
    rw [← evalModalAlgebra_mk_var φ.diamond, UnimodalFormula.evalModalAlgebra_diamond,
      evalModalAlgebra_mk_var]
  refine ⟨fun ⟨φ, hq⟩ ↦ ?_, Quotient.inductionOn q fun φ hcl ↦ ⟨φ, hcl.symm.trans (hd φ).symm⟩⟩
  subst hq; change ModalAlgebra.diamond (mk φ.diamond) = mk φ.diamond
  rw [hd, ModalAlgebra.diamond_diamond]

end LindenbaumS4

/-! #### Alexandrov Upper-Set Topology on Preordered Frames and Canonical $\mathsf{S4}$ Space -/

/-- Alexandrov upper-set topology on `W` induced by a binary relation `R`. -/
@[instance_reducible]
def alexandrovSpaceOfRel {W : Type w} (R : W → W → Prop) : TopologicalSpace W where
  IsOpen U := ∀ w v : W, R w v → w ∈ U → v ∈ U
  isOpen_univ := fun _ _ _ _ ↦ trivial
  isOpen_inter := fun _ _ hs ht w v hwv hw ↦ ⟨hs w v hwv hw.1, ht w v hwv hw.2⟩
  isOpen_sUnion := fun _ hS w v hwv ⟨U, hUS, hwU⟩ ↦ ⟨U, hUS, hS U hUS w v hwv hwU⟩

private theorem interior_alexandrovSpaceOfRel {W : Type w} {R : W → W → Prop}
    (hrefl : ∀ w, R w w) (htrans : ∀ w u v, R w u → R u v → R w v) (s : Set W) :
    @interior W (alexandrovSpaceOfRel R) s = KripkeFrame.boxRel R s := by
  let t : TopologicalSpace W := alexandrovSpaceOfRel R
  have hopen : ∀ w v, R w v → w ∈ @interior W t s → v ∈ @interior W t s := @isOpen_interior W t s
  exact Subset.antisymm (fun w hw v hwv ↦ @interior_subset W t s v (hopen w v hwv hw))
    (@interior_maximal W t s (KripkeFrame.boxRel R s) (fun w hw ↦ hw w (hrefl w))
      fun w v hwv hw u hvu ↦ hw u (htrans w v u hwv hvu))

private theorem topEval_alexandrovSpaceOfRel {P : Type u} {W : Type w} {R : W → W → Prop}
    (hrefl : ∀ w, R w w) (htrans : ∀ w u v, R w u → R u v → R w v)
    (V : P → Set W) (φ : UnimodalFormula P) :
    @topEval P W (alexandrovSpaceOfRel R) V φ = UnimodalFormula.truthSet R V φ := by
  let _ : TopologicalSpace W := alexandrovSpaceOfRel R
  induction φ with
  | var _ | bot => rfl
  | imp _ _ ihα ihβ =>
    change (topEval V _)ᶜ ∪ topEval V _ = _; rw [UnimodalFormula.truthSet_imp, ihα, ihβ]
  | box α ih =>
    change interior (topEval V α) = _
    rw [ih, interior_alexandrovSpaceOfRel hrefl htrans, UnimodalFormula.truthSet_box]

/-- Canonical topological space `CanonicalS4Space P` associated to `LindenbaumS4 P`. -/
structure CanonicalS4Space (P : Type u) where
  /-- Construct a point of `CanonicalS4Space P` from an ultrafilter of `LindenbaumS4 P`. -/
  ofUlt ::
  /-- Underlying ultrafilter of `LindenbaumS4 P`. -/
  toUlt : ModalAlgebra.PrimeFilter (LindenbaumS4 P)

/-- Topological space structure on `CanonicalS4Space P`. -/
instance instTopologicalSpaceCanonicalS4Space (P : Type u) :
    TopologicalSpace (CanonicalS4Space P) :=
  alexandrovSpaceOfRel fun U V ↦ ModalAlgebra.ultrafilterRel U.toUlt V.toUlt

/-- Injective modal algebra homomorphism from `LindenbaumS4 P` into
`TopSetAlgebra (CanonicalS4Space P)`. -/
def canonicalS4TopModalHom (P : Type u) :
    ModalHom (LindenbaumS4 P) (TopSetAlgebra (CanonicalS4Space P)) where
  toFun a := TopSetAlgebra.ofSet {U : CanonicalS4Space P | a ∈ U.toUlt.1}
  map_sup' a b := TopSetAlgebra.ext (Set.ext fun U ↦
    @Order.PFilter.sup_mem_iff (LindenbaumS4 P) _ U.toUlt.1 U.toUlt.2 a b)
  map_inf' _ _ := TopSetAlgebra.ext (Set.ext fun U ↦ U.toUlt.1.inf_mem_iff)
  map_top' := TopSetAlgebra.ext (Set.ext fun U ↦ iff_of_true U.toUlt.1.top_mem trivial)
  map_bot' := TopSetAlgebra.ext (Set.ext fun U ↦ iff_of_false U.toUlt.1.bot_notMem id)
  map_box' a := by
    apply TopSetAlgebra.ext; rw [TopSetAlgebra.toSet_box]
    have hrefl : ∀ U : CanonicalS4Space P, ModalAlgebra.ultrafilterRel U.toUlt U.toUlt :=
      fun U ↦ ModalAlgebra.ultrafilterRel_refl_of_box_le ModalAlgebra.box_le U.toUlt
    have htrans : ∀ U V W : CanonicalS4Space P, ModalAlgebra.ultrafilterRel U.toUlt V.toUlt →
        ModalAlgebra.ultrafilterRel V.toUlt W.toUlt → ModalAlgebra.ultrafilterRel U.toUlt W.toUlt :=
      fun U V W ↦ ModalAlgebra.ultrafilterRel_trans_of_box_le_box_box ModalAlgebra.box_le_box_box
        U.toUlt V.toUlt W.toUlt
    change {U : CanonicalS4Space P | ModalAlgebra.box a ∈ U.toUlt.1} =
      @interior (CanonicalS4Space P) (instTopologicalSpaceCanonicalS4Space P)
        {U : CanonicalS4Space P | a ∈ U.toUlt.1}
    rw [interior_alexandrovSpaceOfRel hrefl htrans]; ext U
    simp only [Set.mem_ofPred_eq, KripkeFrame.mem_boxRel_iff,
      ModalAlgebra.box_mem_iff_forall_ultrafilterRel]
    exact ⟨fun h V hUV ↦ h V.toUlt hUV, fun h Q hUQ ↦ h ⟨Q⟩ hUQ⟩

/-- `canonicalS4TopModalHom P` is injective. -/
theorem canonicalS4TopModalHom_injective (P : Type u) :
    Function.Injective (canonicalS4TopModalHom P) := fun _ _ hab ↦ by
  apply ModalAlgebra.stoneModalHom_injective (α := LindenbaumS4 P)
  ext Q; exact Set.ext_iff.mp (congrArg TopSetAlgebra.toSet hab) ⟨Q⟩

/-- Injective Heyting algebra homomorphism embedding `ModalAlgebra.OpenElem (LindenbaumS4 P)` into
`TopologicalSpace.Opens (CanonicalS4Space P)`. -/
def canonicalS4OpenHom (P : Type u) :
    HeytingHom (ModalAlgebra.OpenElem (LindenbaumS4 P))
      (TopologicalSpace.Opens (CanonicalS4Space P)) :=
  (openElemTopSetOrderIso (CanonicalS4Space P) : HeytingHom _ _).comp
    (canonicalS4TopModalHom P).openElemHom

/-- `canonicalS4OpenHom P` is injective. -/
theorem canonicalS4OpenHom_injective (P : Type u) :
    Function.Injective (canonicalS4OpenHom P) := fun _ _ hab ↦
  ModalAlgebra.OpenElem.ext <| canonicalS4TopModalHom_injective P <|
    congrArg ModalAlgebra.OpenElem.val ((openElemTopSetOrderIso (CanonicalS4Space P)).injective hab)

/-- Co-Heyting homomorphism from `ClosedElem (LindenbaumS4 P)` to
`ClosedElem (TopSetAlgebra (CanonicalS4Space P))`. -/
def canonicalS4ClosedElemHom (P : Type u) :
    CoheytingHom (ClosedElem (LindenbaumS4 P))
      (ClosedElem (TopSetAlgebra (CanonicalS4Space P))) where
  toFun c := ⟨canonicalS4TopModalHom P c.1, by rw [← map_diamond, c.2]⟩
  map_sup' a b := Subtype.ext (map_sup (canonicalS4TopModalHom P) a.1 b.1)
  map_inf' a b := Subtype.ext (map_inf (canonicalS4TopModalHom P) a.1 b.1)
  map_top' := Subtype.ext (map_top (canonicalS4TopModalHom P))
  map_sdiff' a b := Subtype.ext <| by
    change canonicalS4TopModalHom P (ModalAlgebra.diamond (a.1 ⊓ b.1ᶜ)) =
      ModalAlgebra.diamond (canonicalS4TopModalHom P a.1 ⊓ (canonicalS4TopModalHom P b.1)ᶜ)
    rw [map_diamond, map_inf, map_compl]

/-- Injective co-Heyting algebra homomorphism embedding `ClosedElem (LindenbaumS4 P)` into
`TopologicalSpace.Closeds (CanonicalS4Space P)`. -/
def canonicalS4ClosedHom (P : Type u) :
    CoheytingHom (ClosedElem (LindenbaumS4 P))
      (TopologicalSpace.Closeds (CanonicalS4Space P)) :=
  (closedElemTopSetOrderIso (CanonicalS4Space P) : CoheytingHom _ _).comp
    (canonicalS4ClosedElemHom P)

/-- `canonicalS4ClosedHom P` is injective. -/
theorem canonicalS4ClosedHom_injective (P : Type u) :
    Function.Injective (canonicalS4ClosedHom P) := fun _ _ hab ↦
  Subtype.ext <| canonicalS4TopModalHom_injective P <|
    congrArg Subtype.val ((closedElemTopSetOrderIso (CanonicalS4Space P)).injective hab)

/-- Soundness of `ProvableS4` in arbitrary interior ($\mathsf{S4}$) modal algebras. -/
theorem ProvableS4.evalModalAlgebra_eq_top {P : Type u} {A : Type v} [ModalAlgebra A]
    [ModalAlgebra.IsInteriorAlgebra A] (v : P → A) {φ : UnimodalFormula P} (h : ProvableS4 φ) :
    UnimodalFormula.evalModalAlgebra v φ = ⊤ := by
  induction h with
  | propTaut ht => exact evalModalAlgebra_eq_top_of_isPropTautology v ht
  | axiomK α β =>
    simp only [UnimodalFormula.evalModalAlgebra_imp, UnimodalFormula.evalModalAlgebra_box]
    rw [sup_comm, ← himp_eq, sup_comm, ← himp_eq, himp_eq_top_iff, sup_comm, ← himp_eq]
    exact ModalAlgebra.box_himp_le _ _
  | ax hmem =>
    rcases hmem with ⟨α, rfl⟩ | ⟨α, rfl⟩ <;>
      (simp only [UnimodalFormula.evalModalAlgebra_imp, UnimodalFormula.evalModalAlgebra_box]
       rw [sup_comm, ← himp_eq, himp_eq_top_iff])
    exacts [ModalAlgebra.box_le _, ModalAlgebra.box_le_box_box _]
  | mp _ _ ih₁ ih₂ =>
    rw [UnimodalFormula.evalModalAlgebra_imp, ih₁, compl_top, bot_sup_eq] at ih₂; exact ih₂
  | nec _ ih => rw [UnimodalFormula.evalModalAlgebra_box, ih, ModalAlgebra.box_top]

/-- Soundness of `ProvableS4` in McKinsey–Tarski topological semantics across all spaces. -/
theorem ProvableS4.topEval_eq_univ {P : Type u} {X : Type w} [TopologicalSpace X]
    (V : P → Set X) {φ : UnimodalFormula P} (h : ProvableS4 φ) : topEval V φ = Set.univ := by
  rw [topEval_eq_evalModalAlgebra, ProvableS4.evalModalAlgebra_eq_top _ h, TopSetAlgebra.toSet_top]

/-- Four-way equivalence (`List.TFAE`) for $\mathsf{S4}$ derivability, interior-algebra validity,
reflexive-transitive Kripke frame validity, and McKinsey–Tarski topological validity. -/
theorem provableS4_tfae {P : Type u} (φ : UnimodalFormula P) :
    [ProvableS4 φ,
      ∀ (A : Type u) [ModalAlgebra A] [ModalAlgebra.IsInteriorAlgebra A] (v : P → A),
        UnimodalFormula.evalModalAlgebra v φ = ⊤,
      ∀ (W : Type u) (R : W → W → Prop) [Std.Refl R] [IsTrans W R],
        UnimodalFormula.FrameValid R φ,
      ∀ (X : Type u) [TopologicalSpace X] (V : P → Set X), topEval V φ = Set.univ].TFAE := by
  tfae_have 1 → 2 := fun h _ _ _ v ↦ ProvableS4.evalModalAlgebra_eq_top v h
  tfae_have 2 → 4 := fun h X _ V ↦ by
    rw [topEval_eq_evalModalAlgebra, h (TopSetAlgebra X) (fun p ↦ TopSetAlgebra.ofSet (V p)),
      TopSetAlgebra.toSet_top]
  tfae_have 4 → 3 := fun h W R hr ht V w ↦ Set.eq_univ_iff_forall.mp
    ((topEval_alexandrovSpaceOfRel hr.refl ht.trans V φ).symm.trans
      (@h W (alexandrovSpaceOfRel R) V)) w
  tfae_have 3 → 1 := fun h ↦ by
    let A := LindenbaumS4 P
    let R := ModalAlgebra.ultrafilterRel (α := A)
    have hr : Std.Refl R := ⟨ModalAlgebra.ultrafilterRel_refl_of_box_le ModalAlgebra.box_le⟩
    have ht : IsTrans (ModalAlgebra.PrimeFilter A) R :=
      ⟨ModalAlgebra.ultrafilterRel_trans_of_box_le_box_box ModalAlgebra.box_le_box_box⟩
    let Vcan : P → Set (ModalAlgebra.PrimeFilter A) := fun p ↦
      (KripkeFrame.ComplexAlgebra.ofSet (R := R)).symm
        (ModalAlgebra.stoneModalHom A (LindenbaumS4.mk (.var p)))
    have hset : KripkeFrame.ComplexAlgebra.ofSet (R := R)
        (UnimodalFormula.truthSet R Vcan φ) = ⊤ := by
      ext U; simp only [KripkeFrame.ComplexAlgebra.mem_ofSet_iff, UnimodalFormula.mem_truthSet_iff,
        KripkeFrame.ComplexAlgebra.mem_top_iff, iff_true]
      exact @h (ModalAlgebra.PrimeFilter A) R hr ht Vcan U
    have heval : ModalAlgebra.stoneModalHom A (LindenbaumS4.mk φ) = ⊤ := by
      rw [← LindenbaumS4.evalModalAlgebra_mk_var φ,
        UnimodalFormula.map_evalModalAlgebra (ModalAlgebra.stoneModalHom A)]
      exact (UnimodalFormula.ofSet_truthSet_eq_evalModalAlgebra R Vcan φ).symm.trans hset
    rw [← map_top (ModalAlgebra.stoneModalHom A)] at heval
    exact (LindenbaumS4.mk_eq_top_iff φ).mp (ModalAlgebra.stoneModalHom_injective heval)
  tfae_finish

/-- McKinsey–Tarski topological soundness and completeness of $\mathsf{S4}$. -/
theorem provableS4_iff_topologicalValid {P : Type u} (φ : UnimodalFormula P) :
    ProvableS4 φ ↔
      ∀ (X : Type u) [TopologicalSpace X] (V : P → Set X), topEval V φ = Set.univ :=
  (provableS4_tfae φ).out 1 4

/-! #### Dual Gödel–McKinsey–Tarski Modal Embedding of Dual Intuitionistic Logic -/

/-- Dual Gödel–McKinsey–Tarski modal diamond translation $(-)^{\Diamond}$. -/
def DualIntFormula.toModalFormula {P : Type u} : DualIntFormula P → UnimodalFormula P
  | .var p => (UnimodalFormula.var p).diamond
  | .top => .top
  | .bot => .bot
  | .and φ ψ => φ.toModalFormula.and ψ.toModalFormula
  | .or φ ψ => φ.toModalFormula.or ψ.toModalFormula
  | .coimp φ ψ => (φ.toModalFormula.and ψ.toModalFormula.neg).diamond

/-- Closed valuation $v_{\mathcal{C}} : P \to \mathrm{ClosedElem}\,A$ sending `p` to `◇(v p)`. -/
def closedValuation {P : Type u} {A : Type v} [ModalAlgebra A] [ModalAlgebra.IsInteriorAlgebra A]
    (v : P → A) : P → ClosedElem A :=
  fun p ↦ ⟨ModalAlgebra.diamond (v p), ModalAlgebra.diamond_diamond (v p)⟩

/-- Algebraic evaluation identity for the dual Gödel–McKinsey–Tarski translation. -/
@[simp, grind =] theorem evalModalAlgebra_dualToModalFormula {P : Type u} {A : Type v}
    [ModalAlgebra A] [ModalAlgebra.IsInteriorAlgebra A] (v : P → A) (χ : DualIntFormula P) :
    UnimodalFormula.evalModalAlgebra v χ.toModalFormula =
      ((χ.eval (closedValuation v) : ClosedElem A) : A) := by
  induction χ with
  | var _ => simp only [DualIntFormula.toModalFormula, UnimodalFormula.evalModalAlgebra_diamond,
      UnimodalFormula.evalModalAlgebra_var, DualIntFormula.eval_var, closedValuation]
  | bot => simp only [DualIntFormula.toModalFormula, UnimodalFormula.evalModalAlgebra_bot,
      DualIntFormula.eval_bot, ClosedElem.coe_bot]
  | top => simp only [DualIntFormula.toModalFormula, UnimodalFormula.evalModalAlgebra_top,
      DualIntFormula.eval_top, ClosedElem.coe_top]
  | and _ _ ihφ ihψ => simp only [DualIntFormula.toModalFormula,
      UnimodalFormula.evalModalAlgebra_and, ihφ, ihψ, DualIntFormula.eval_and, ClosedElem.coe_inf]
  | or _ _ ihφ ihψ => simp only [DualIntFormula.toModalFormula,
      UnimodalFormula.evalModalAlgebra_or, ihφ, ihψ, DualIntFormula.eval_or, ClosedElem.coe_sup]
  | coimp _ _ ihφ ihψ =>
    simp only [DualIntFormula.toModalFormula, UnimodalFormula.evalModalAlgebra_diamond,
      UnimodalFormula.evalModalAlgebra_and, UnimodalFormula.evalModalAlgebra_neg, ihφ, ihψ,
      DualIntFormula.eval_coimp, ClosedElem.coe_sdiff]

end TopologicalS4

/-! ### Topological Specialization Kripke Frames and `AlexandrovDiscrete` Exactness -/

section SpecializationFrames

/-- Topologically induced Kripke accessibility relation: `x` accesses `y` iff every open set
containing `x` contains `y`. -/
def topAccessibilityRel {X : Type w} [TopologicalSpace X] (x y : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → y ∈ U

/-- Equivalence between `topAccessibilityRel x y` and topological specialization `y ⤳ x`. -/
theorem topAccessibilityRel_iff_specializes {X : Type w} [TopologicalSpace X] {x y : X} :
    topAccessibilityRel x y ↔ y ⤳ x := specializes_iff_forall_open.symm

/-- For every topological space `X`, `topAccessibilityRel` is reflexive (`Std.Refl`). -/
theorem reflexive_topAccessibilityRel (X : Type w) [TopologicalSpace X] :
    Std.Refl (topAccessibilityRel (X := X)) := ⟨fun _ _ _ hx ↦ hx⟩

/-- For every topological space `X`, `topAccessibilityRel` is transitive (`IsTrans`). -/
theorem transitive_topAccessibilityRel (X : Type w) [TopologicalSpace X] :
    IsTrans X (topAccessibilityRel (X := X)) :=
  ⟨fun _ _ _ hxy hyz U hU hx ↦ hyz U hU (hxy U hU hx)⟩

/-- Unconditional Kripke soundness on arbitrary topological spaces. -/
theorem sound_topAccessibilityRel_of_provableS4 {P : Type u} (X : Type w) [TopologicalSpace X]
    {φ : UnimodalFormula P} (h : ProvableS4 φ) :
    UnimodalFormula.FrameValid (topAccessibilityRel (X := X)) φ := by
  have _ := reflexive_topAccessibilityRel X; have _ := transitive_topAccessibilityRel X
  exact ProvableS4.sound_frameValid h

/-- Unconditional one-way interior inclusion on every topological space `X`. -/
theorem interior_subset_boxRel_topAccessibilityRel {X : Type w} [TopologicalSpace X] (s : Set X) :
    interior s ⊆ {x : X | ∀ y, topAccessibilityRel x y → y ∈ s} :=
  fun _ hx _ hxy ↦ interior_subset (hxy (interior s) isOpen_interior hx)

/-- Unconditional one-way closure inclusion on every topological space `X`. -/
theorem diamondRel_topAccessibilityRel_subset_closure {X : Type w} [TopologicalSpace X]
    (s : Set X) : {x : X | ∃ y, topAccessibilityRel x y ∧ y ∈ s} ⊆ closure s := by
  rintro x ⟨y, hxy, hys⟩; rw [mem_closure_iff]; exact fun U hU hxU ↦ ⟨y, hxy U hU hxU, hys⟩

/-- Four-way equivalence (`List.TFAE`) characterizing pointwise agreement between topological
semantics on `X` and relational Kripke semantics on `(X, topAccessibilityRel)`. -/
theorem alexandrovDiscrete_tfae (X : Type w) [TopologicalSpace X] :
    [AlexandrovDiscrete X,
      ∀ s : Set X, interior s = {x | ∀ y, topAccessibilityRel x y → y ∈ s},
      ∀ s : Set X, closure s = {x | ∃ y, topAccessibilityRel x y ∧ y ∈ s},
      ∀ (P : Type) (V : P → Set X) (φ : UnimodalFormula P),
        topEval V φ = UnimodalFormula.truthSet topAccessibilityRel V φ].TFAE := by
  tfae_have 1 → 2 := fun hAlex s ↦ by
    refine Subset.antisymm (interior_subset_boxRel_topAccessibilityRel s) ?_
    refine interior_maximal (fun x hx ↦ hx x ((reflexive_topAccessibilityRel X).refl x)) ?_
    rw [@isOpen_iff_forall_specializes X _ hAlex]
    exact fun y x hyx hx z hyz ↦ hx z ((transitive_topAccessibilityRel X).trans x y z
      (topAccessibilityRel_iff_specializes.mpr hyx) hyz)
  tfae_have 2 → 3 := fun hint s ↦ by
    rw [closure_eq_compl_interior_compl, hint sᶜ]
    ext x; simp only [mem_compl_iff, Set.mem_ofPred_eq]; push Not; rfl
  tfae_have 3 → 2 := fun hcl s ↦ by
    rw [interior_eq_compl_closure_compl, hcl sᶜ]
    ext x; simp only [mem_compl_iff, Set.mem_ofPred_eq]; push Not; rfl
  tfae_have 2 → 4 := fun hint P V φ ↦ by
    induction φ with
    | var _ | bot => rfl
    | imp _ _ ihα ihβ =>
      change (topEval V _)ᶜ ∪ topEval V _ = _; rw [UnimodalFormula.truthSet_imp, ihα, ihβ]
    | box α ih =>
      change interior (topEval V α) = _
      rw [ih, hint, UnimodalFormula.truthSet_box, KripkeFrame.boxRel_def]
  tfae_have 4 → 2 := fun heq s ↦ heq Unit (fun _ ↦ s) (.box (.var ()))
  tfae_have 2 → 1 := fun hint ↦ ⟨fun S hS ↦ by
    rw [← interior_eq_iff_isOpen]
    refine Subset.antisymm interior_subset fun x hx ↦ ?_
    rw [hint]; exact fun y hxy U hUS ↦ hxy U (hS U hUS) (hx U hUS)⟩
  tfae_finish

/-- Sharp characterization of topological/Kripke semantic agreement via `AlexandrovDiscrete X`. -/
theorem topEval_eq_kripkeTruthSet_iff_alexandrovDiscrete (X : Type w) [TopologicalSpace X] :
    (∀ (P : Type) (V : P → Set X) (φ : UnimodalFormula P),
      topEval V φ = UnimodalFormula.truthSet topAccessibilityRel V φ) ↔
      AlexandrovDiscrete X := (alexandrovDiscrete_tfae X).out 4 1

/-- Natural numbers equipped with the cofinite topology (`T1Space`, non-Alexandrov). -/
structure CofiniteNat where
  /-- Construct a point of `CofiniteNat` from a natural number. -/
  ofNat ::
  /-- Underlying natural number. -/
  val : ℕ

/-- Cofinite topology on `CofiniteNat`: open iff empty or finite complement. -/
instance instTopologicalSpaceCofiniteNat : TopologicalSpace CofiniteNat where
  IsOpen U := U = ∅ ∨ Uᶜ.Finite
  isOpen_univ := Or.inr (by rw [Set.compl_univ]; exact Set.finite_empty)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs; · exact Or.inl (Set.empty_inter t)
    rcases ht with rfl | ht; · exact Or.inl (Set.inter_empty s)
    exact Or.inr (by rw [Set.compl_inter]; exact hs.union ht)
  isOpen_sUnion S hS := by
    by_cases hne : ∃ U ∈ S, U ≠ ∅
    · obtain ⟨U, hUS, hUne⟩ := hne
      exact Or.inr (((hS U hUS).resolve_left hUne).subset
        (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hUS)))
    · push Not at hne; exact Or.inl (Set.sUnion_eq_empty.mpr hne)

/-- `CofiniteNat` is a `T1Space`. -/
instance instT1SpaceCofiniteNat : T1Space CofiniteNat where
  t1 x := isOpen_compl_iff.mp (Or.inr (by rw [compl_compl]; exact Set.finite_singleton x))

/-- On `CofiniteNat`, `topAccessibilityRel x y` holds if and only if `x = y`. -/
@[simp, grind =] theorem topAccessibilityRel_cofiniteNat_iff (x y : CofiniteNat) :
    topAccessibilityRel x y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ (reflexive_topAccessibilityRel CofiniteNat).refl x⟩
  by_contra hne
  exact h ({y}ᶜ) (Or.inr (by rw [compl_compl]; exact Set.finite_singleton y)) hne rfl

/-- The subset of even numbers in `CofiniteNat`. -/
def cofiniteEvenSet : Set CofiniteNat := {x | x.val % 2 = 0}

private theorem infinite_cofiniteEvenSet_compl : cofiniteEvenSetᶜ.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ CofiniteNat.ofNat (2 * k + 1))
    (fun a b hab ↦ by have hval : 2 * a + 1 = 2 * b + 1 := congrArg CofiniteNat.val hab; omega)
    (fun k ↦ by change ¬ ((2 * k + 1) % 2 = 0); omega)

/-- The interior of `cofiniteEvenSet` in `CofiniteNat` is empty. -/
theorem interior_cofiniteEvenSet_eq_empty : interior cofiniteEvenSet = ∅ := by
  have hopen := isOpen_interior (s := cofiniteEvenSet)
  change interior cofiniteEvenSet = ∅ ∨ (interior cofiniteEvenSet)ᶜ.Finite at hopen
  exact hopen.resolve_right fun hfin ↦
    infinite_cofiniteEvenSet_compl (hfin.subset (Set.compl_subset_compl.mpr interior_subset))

/-- Counterexample refuting unrestricted interior/Kripke agreement on `CofiniteNat`. -/
theorem interior_cofiniteEvenSet_ne_boxRel :
    interior cofiniteEvenSet ≠
      {x : CofiniteNat | ∀ y, topAccessibilityRel x y → y ∈ cofiniteEvenSet} := by
  rw [interior_cofiniteEvenSet_eq_empty]; intro h
  have h0 : CofiniteNat.ofNat 0 ∈
      {x : CofiniteNat | ∀ y, topAccessibilityRel x y → y ∈ cofiniteEvenSet} := by
    simp only [Set.mem_ofPred_eq, topAccessibilityRel_cofiniteNat_iff]; rintro _ rfl; rfl
  rw [← h] at h0; exact h0

/-- `CofiniteNat` is not `AlexandrovDiscrete`. -/
theorem not_alexandrovDiscrete_cofiniteNat : ¬ AlexandrovDiscrete CofiniteNat := fun h ↦ by
  have hint : ∀ s : Set CofiniteNat, interior s = {x | ∀ y, topAccessibilityRel x y → y ∈ s} :=
    ((alexandrovDiscrete_tfae CofiniteNat).out 1 2).mp h
  exact interior_cofiniteEvenSet_ne_boxRel (hint cofiniteEvenSet)

end SpecializationFrames

/-! ### Three-World $\mathsf{S4}$ Fork Models for Paraconsistent Boundaries and Co-Implication -/

section ForkExamples

/-- Three-world carrier `Fin 3` (`w₀ = 0`, `w₁ = 1`, `w₂ = 2`) for the $\mathsf{S4}$ fork models. -/
abbrev ForkWorld : Type := Fin 3
/-- Reflexive and transitive two-branch fork relation on `ForkWorld`. -/
def forkRel (w u : ForkWorld) : Prop := w = u ∨ w = 0
/-- Decidability of `forkRel`. -/
instance instDecidableRelForkRel : DecidableRel forkRel :=
  fun w u ↦ inferInstanceAs (Decidable (w = u ∨ w = 0))
/-- `forkRel` is reflexive (`Std.Refl`). -/
instance reflexive_forkRel : Std.Refl forkRel := ⟨fun _ ↦ Or.inl rfl⟩
/-- `forkRel` is transitive (`IsTrans`). -/
instance transitive_forkRel : IsTrans ForkWorld forkRel where
  trans := by rintro w u v (rfl | rfl) (rfl | rfl) <;> simp [forkRel]
/-- `forkRel` is not symmetric (`¬ Std.Symm forkRel`). -/
theorem not_symmetric_forkRel : ¬ Std.Symm forkRel := fun hsymm ↦
  (by decide : ¬ forkRel 1 0) (hsymm.symm 0 1 (Or.inr rfl))
/-- Single-variable valuation `V(p) = {1}` on `ForkWorld`. -/
def forkVal1 : Unit → Set ForkWorld := fun _ ↦ {1}

/-- At the root world `0`, `ForkWorld` under `forkVal1` satisfies `◇p ∧ ◇¬p`. -/
theorem fork_satisfies_diamond_and_diamond_neg :
    UnimodalFormula.satisfies forkRel forkVal1 0
      ((UnimodalFormula.var ()).diamond.and (UnimodalFormula.var ()).neg.diamond) := by
  rw [UnimodalFormula.satisfies_and, UnimodalFormula.satisfies_diamond,
    UnimodalFormula.satisfies_diamond]
  exact ⟨⟨1, Or.inr rfl, rfl⟩, ⟨2, Or.inr rfl, by change (2 : ForkWorld) ∉ ({1} : Set _); decide⟩⟩

/-- At the root world `0`, `ForkWorld` under `forkVal1` satisfies the $\Diamond$-closed boundary
`◇p ∧ ◇¬◇p` (`(DualIntFormula.var ()).boundary.toModalFormula`). -/
theorem fork_satisfies_diamond_boundary :
    UnimodalFormula.satisfies forkRel forkVal1 0
      ((UnimodalFormula.var ()).diamond.and (UnimodalFormula.var ()).diamond.neg.diamond) := by
  rw [UnimodalFormula.satisfies_and, UnimodalFormula.satisfies_diamond,
    UnimodalFormula.satisfies_diamond]
  refine ⟨⟨1, Or.inr rfl, rfl⟩, ⟨2, Or.inr rfl, ?_⟩⟩
  rw [UnimodalFormula.satisfies_neg, UnimodalFormula.satisfies_diamond]
  rintro ⟨u, h2u, hu1⟩
  have hu2 : u = 2 := by rcases h2u with rfl | h20; exacts [rfl, absurd h20 (by decide)]
  exact absurd (hu2.symm.trans hu1) (by decide)

/-- On any symmetric and transitive ($\mathsf{S5}$) Kripke frame `(W, R)`, the $\Diamond$-closed
co-Heyting boundary `◇φ ∧ ◇¬◇φ` is unsatisfiable at every world `w`. -/
theorem not_satisfies_diamond_boundary_of_symmetric {P : Type u} {W : Type w}
    {R : W → W → Prop} [hsymm : Std.Symm R] [htrans : IsTrans W R]
    (V : P → Set W) (w : W) (φ : UnimodalFormula P) :
    ¬ UnimodalFormula.satisfies R V w (φ.diamond.and φ.diamond.neg.diamond) := by
  rw [UnimodalFormula.satisfies_and, UnimodalFormula.satisfies_diamond,
    UnimodalFormula.satisfies_diamond]
  rintro ⟨⟨u₁, hwu₁, hu₁⟩, ⟨u₂, hwu₂, hnu₂⟩⟩
  rw [UnimodalFormula.satisfies_neg, UnimodalFormula.satisfies_diamond] at hnu₂
  exact hnu₂ ⟨u₁, htrans.trans u₂ w u₁ (hsymm.symm w u₂ hwu₂) hwu₁, hu₁⟩

/-- Literal four-pair relation `{(0, 1), (0, 2), (1, 1), (2, 2)}` on `ForkWorld`. -/
def forkLiteralNonReflRel (w u : ForkWorld) : Prop :=
  (w = 0 ∧ u = 1) ∨ (w = 0 ∧ u = 2) ∨ (w = 1 ∧ u = 1) ∨ (w = 2 ∧ u = 2)
/-- Decidability of `forkLiteralNonReflRel`. -/
instance instDecidableRelForkLiteralNonReflRel : DecidableRel forkLiteralNonReflRel :=
  fun w u ↦ inferInstanceAs
    (Decidable ((w = 0 ∧ u = 1) ∨ (w = 0 ∧ u = 2) ∨ (w = 1 ∧ u = 1) ∨ (w = 2 ∧ u = 2)))
/-- `forkLiteralNonReflRel` omits `(0, 0)` and is not reflexive (`¬ Std.Refl`). -/
theorem not_reflexive_forkLiteralNonReflRel : ¬ Std.Refl forkLiteralNonReflRel :=
  fun h ↦ (by decide : ¬ forkLiteralNonReflRel 0 0) (h.refl 0)
/-- Adjoining `(0, 0)` to `forkLiteralNonReflRel` recovers `forkRel`. -/
theorem forkRel_iff_insert_zero_zero (w u : ForkWorld) :
    forkRel w u ↔ (w = 0 ∧ u = 0) ∨ forkLiteralNonReflRel w u := by
  fin_cases w <;> fin_cases u <;> decide

/-- Two-variable valuation on `ForkWorld` with `V(p) = {1}` (`false`) and `V(q) = {2}` (`true`). -/
def forkVal2 : Bool → Set ForkWorld | false => {1} | true => {2}

/-- World-level forcing properties on `(ForkWorld, forkRel, forkVal2)`. -/
theorem fork2_world_satisfactions :
    UnimodalFormula.satisfies forkRel forkVal2 0 (.diamond (.var false)) ∧
      UnimodalFormula.satisfies forkRel forkVal2 0 (.diamond (.var true)) ∧
      UnimodalFormula.satisfies forkRel forkVal2 1
        ((UnimodalFormula.var false).and (.neg (.var true))) ∧
      UnimodalFormula.satisfies forkRel forkVal2 2
        ((UnimodalFormula.var true).and (.neg (.var false))) :=
  ⟨(UnimodalFormula.satisfies_diamond _ _ _ _).mpr ⟨1, Or.inr rfl, rfl⟩,
    (UnimodalFormula.satisfies_diamond _ _ _ _).mpr ⟨2, Or.inr rfl, rfl⟩,
    (UnimodalFormula.satisfies_and _ _ _ _ _).mpr
      ⟨rfl, by change (1 : ForkWorld) ∉ ({2} : Set ForkWorld); decide⟩,
    (UnimodalFormula.satisfies_and _ _ _ _ _).mpr
      ⟨rfl, by change (2 : ForkWorld) ∉ ({1} : Set ForkWorld); decide⟩⟩

private theorem truthSet_fork2_diamond_p :
    UnimodalFormula.truthSet forkRel forkVal2 (.diamond (.var false)) = {0, 1} := by
  ext w; rw [UnimodalFormula.mem_truthSet_iff, UnimodalFormula.satisfies_diamond]
  fin_cases w <;> simp [forkRel, forkVal2]

private theorem truthSet_fork2_diamond_q :
    UnimodalFormula.truthSet forkRel forkVal2 (.diamond (.var true)) = {0, 2} := by
  ext w; rw [UnimodalFormula.mem_truthSet_iff, UnimodalFormula.satisfies_diamond]
  fin_cases w <;> simp [forkRel, forkVal2]

/-- In `(ForkWorld, forkRel, forkVal2)`, `(◇p).imp (◇q)` has truth set `{0, 2}`. -/
theorem truthSet_fork2_diamond_imp :
    UnimodalFormula.truthSet forkRel forkVal2
      (((UnimodalFormula.var false).diamond).imp ((UnimodalFormula.var true).diamond)) =
      {0, 2} := by
  rw [UnimodalFormula.truthSet_imp, truthSet_fork2_diamond_p, truthSet_fork2_diamond_q]
  ext w; fin_cases w <;> decide

/-- In `(ForkWorld, forkRel, forkVal2)`, `((DualIntFormula.var false).coimp (.var true))`
translated via `toModalFormula` (`◇(◇p ∧ ¬◇q)`) has truth set `{0, 1}`. -/
theorem truthSet_fork2_coimp_p_q :
    UnimodalFormula.truthSet forkRel forkVal2
      ((DualIntFormula.var false).coimp (.var true)).toModalFormula = {0, 1} := by
  change UnimodalFormula.truthSet forkRel forkVal2
    (((UnimodalFormula.var false).diamond.and
      (UnimodalFormula.var true).diamond.neg).diamond) = {0, 1}
  rw [UnimodalFormula.truthSet_diamond, UnimodalFormula.truthSet_and, UnimodalFormula.truthSet_neg,
    truthSet_fork2_diamond_p, truthSet_fork2_diamond_q]
  ext w; rw [KripkeFrame.mem_diamondRel_iff]
  fin_cases w <;> simp only [forkRel, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff] <;> decide

/-- In `(ForkWorld, forkRel, forkVal2)`, `((DualIntFormula.var true).coimp (.var false))`
translated via `toModalFormula` (`◇(◇q ∧ ¬◇p)`) has truth set `{0, 2}`. -/
theorem truthSet_fork2_coimp_q_p :
    UnimodalFormula.truthSet forkRel forkVal2
      ((DualIntFormula.var true).coimp (.var false)).toModalFormula = {0, 2} := by
  change UnimodalFormula.truthSet forkRel forkVal2
    (((UnimodalFormula.var true).diamond.and
      (UnimodalFormula.var false).diamond.neg).diamond) = {0, 2}
  rw [UnimodalFormula.truthSet_diamond, UnimodalFormula.truthSet_and, UnimodalFormula.truthSet_neg,
    truthSet_fork2_diamond_p, truthSet_fork2_diamond_q]
  ext w; rw [KripkeFrame.mem_diamondRel_iff]
  fin_cases w <;> simp only [forkRel, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff] <;> decide

end ForkExamples
end Papers.arxiv_2411_07363
