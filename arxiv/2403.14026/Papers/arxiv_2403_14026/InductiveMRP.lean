module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willem Conradie, Krishna Manoorkar,
   Alessandra Palmigiano, Mattia Panettiere, "Modal reduction principles: a parametric shift to
   graphs", arXiv:2403.14026, https://arxiv.org/abs/2403.14026. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_14026.GraphBasedModels

/-!
# Inductive Modal Reduction Principles and Their ALBA Outputs

Section 2.5 (`\label{ssec:mrp}`, lines 1076–1128) of Conradie, Manoorkar, Palmigiano, and
Panettiere, *"Modal reduction principles: a parametric shift to graphs"* (`arXiv:2403.14026v1`).

## Main declarations

- `Papers.arxiv_2403_14026.PureBoxWord`, `PureDiaWord`, `BoxWord`, `DiaWord`, `UnaryModalWord`,
  `StarModalWord`: unary modal word grammars over $\{\Box\}$, $\{\Diamond\}$,
  $\{\Box, \blacksquare\}$, $\{\Diamond, \Diamondblack\}$, $\mathcal{L}$, and $\mathcal{L}^*$.
- `PureBoxWord.leftAdj`, `PureDiaWord.rightAdj`: syntactic adjoint transformations $\mathsf{LA}$
  and $\mathsf{RA}$ together with their complete-lattice Galois connection lemmas.
- `InductiveMRPTypeA`, `InductiveMRPTypeB`, `AnalyticInductiveMRP`, `IsInductiveMRP`,
  `IsAnalyticInductiveMRP`: inductive and analytic inductive modal reduction principles and their
  sound and equivalent ALBA outputs on complete lattices, graph-based frames, and Kripke frames.

## Source correspondence

- `MRP_graph.tex`, §2.5 (`\label{ssec:mrp}`, lines 1076–1128, Example 1): `PureBoxWord`,
  `PureDiaWord`, `BoxWord`, `DiaWord`, `UnaryModalWord`, `StarModalWord`, `PureBoxWord.leftAdj`,
  `PureDiaWord.rightAdj`, `UnaryModalWord.IsGoodAntecedent`, `UnaryModalWord.IsGoodConsequent`,
  `InductiveMRPTypeA`, `InductiveMRPTypeB`, `AnalyticInductiveMRP`, `IsInductiveMRP`,
  `IsAnalyticInductiveMRP`, `InductiveMRPTypeA.forall_evalOp_le_iff`,
  `InductiveMRPTypeA.validSequent_graphBasedFrame_iff`,
  `InductiveMRPTypeA.validSequent_kripkeLFrame_iff`, `InductiveMRPTypeB.forall_evalOp_le_iff`,
  `InductiveMRPTypeB.validSequent_graphBasedFrame_iff`,
  `InductiveMRPTypeB.validSequent_kripkeLFrame_iff`, `example1TypeAMRP_spec`,
  `example1AnalyticMRP_spec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_14026
open OrderDual Set

/-! ### 1. Unary modal words and syntactic adjoints -/

/-- Unary modal words built exclusively from $\Box$. -/
inductive PureBoxWord : Type
  /-- Variable hole. -/ | var : PureBoxWord
  /-- Prefix $\Box$. -/ | box (w : PureBoxWord) : PureBoxWord
  deriving DecidableEq, Inhabited

/-- Unary modal words built exclusively from $\Diamond$. -/
inductive PureDiaWord : Type
  /-- Variable hole. -/ | var : PureDiaWord
  /-- Prefix $\Diamond$. -/ | dia (w : PureDiaWord) : PureDiaWord
  deriving DecidableEq, Inhabited

/-- Unary $\mathcal{L}^*$-words built from $\{\Box, \blacksquare\}$. -/
inductive BoxWord : Type
  /-- Variable hole. -/ | var : BoxWord
  /-- Prefix $\Box$. -/ | box (w : BoxWord) : BoxWord
  /-- Prefix $\blacksquare$. -/ | blackBox (w : BoxWord) : BoxWord
  deriving DecidableEq, Inhabited

/-- Unary $\mathcal{L}^*$-words built from $\{\Diamond, \Diamondblack\}$. -/
inductive DiaWord : Type
  /-- Variable hole. -/ | var : DiaWord
  /-- Prefix $\Diamond$. -/ | dia (w : DiaWord) : DiaWord
  /-- Prefix $\Diamondblack$. -/ | blackDia (w : DiaWord) : DiaWord
  deriving DecidableEq, Inhabited

/-- Unary $\mathcal{L}$-words built from $\{\Box, \Diamond\}$. -/
inductive UnaryModalWord : Type
  /-- Variable hole. -/ | var : UnaryModalWord
  /-- Prefix $\Box$. -/ | box (w : UnaryModalWord) : UnaryModalWord
  /-- Prefix $\Diamond$. -/ | dia (w : UnaryModalWord) : UnaryModalWord
  deriving DecidableEq, Inhabited

/-- Unary $\mathcal{L}^*$-words built from $\{\Box, \Diamond, \blacksquare, \Diamondblack\}$. -/
inductive StarModalWord : Type
  /-- Variable hole. -/ | var : StarModalWord
  /-- Prefix $\Box$. -/ | box (w : StarModalWord) : StarModalWord
  /-- Prefix $\Diamond$. -/ | dia (w : StarModalWord) : StarModalWord
  /-- Prefix $\blacksquare$. -/ | blackBox (w : StarModalWord) : StarModalWord
  /-- Prefix $\Diamondblack$. -/ | blackDia (w : StarModalWord) : StarModalWord
  deriving DecidableEq, Inhabited

namespace StarModalWord
/-- Word composition $\theta[\eta / !u]$ substituting `u` at the unique variable of `w`. -/
@[simp] def comp : StarModalWord → StarModalWord → StarModalWord
  | .var, u => u | .box w, u => .box (w.comp u) | .dia w, u => .dia (w.comp u)
  | .blackBox w, u => .blackBox (w.comp u) | .blackDia w, u => .blackDia (w.comp u)

@[simp] lemma comp_var (w : StarModalWord) : comp w .var = w := by induction w <;> simp_all
lemma comp_assoc (w₁ w₂ w₃ : StarModalWord) : comp (comp w₁ w₂) w₃ = comp w₁ (comp w₂ w₃) := by
  induction w₁ <;> simp_all

/-- Syntactic application of a unary $\mathcal{L}^*$-word to an $\mathcal{L}^*$-formula. -/
@[simp] def toNDModalStarFormula {P : Type*} :
    StarModalWord → NDModalStarFormula P → NDModalStarFormula P
  | .var, φ => φ | .box w, φ => .box (w.toNDModalStarFormula φ)
  | .dia w, φ => .dia (w.toNDModalStarFormula φ)
  | .blackBox w, φ => .blackBox (w.toNDModalStarFormula φ)
  | .blackDia w, φ => .blackDia (w.toNDModalStarFormula φ)

@[simp] lemma toNDModalStarFormula_comp {P : Type*} (w₁ w₂ : StarModalWord)
    (φ : NDModalStarFormula P) :
    (w₁.comp w₂).toNDModalStarFormula φ = w₁.toNDModalStarFormula (w₂.toNDModalStarFormula φ) := by
  induction w₁ <;> simp_all

/-- Evaluation of a unary $\mathcal{L}^*$-word on `L` with four unary operations. -/
@[simp] def evalOp {L : Type*} (bOp dOp bbOp bdOp : L → L) : StarModalWord → L → L
  | .var, x => x | .box w, x => bOp (w.evalOp bOp dOp bbOp bdOp x)
  | .dia w, x => dOp (w.evalOp bOp dOp bbOp bdOp x)
  | .blackBox w, x => bbOp (w.evalOp bOp dOp bbOp bdOp x)
  | .blackDia w, x => bdOp (w.evalOp bOp dOp bbOp bdOp x)

@[simp] lemma evalOp_comp {L : Type*} (bOp dOp bbOp bdOp : L → L) (w₁ w₂ : StarModalWord) (x : L) :
    (w₁.comp w₂).evalOp bOp dOp bbOp bdOp x =
      w₁.evalOp bOp dOp bbOp bdOp (w₂.evalOp bOp dOp bbOp bdOp x) := by induction w₁ <;> simp_all

lemma evalOp_mono {L : Type*} [Preorder L] {bOp dOp bbOp bdOp : L → L} (hb : Monotone bOp)
    (hd : Monotone dOp) (hbb : Monotone bbOp) (hbd : Monotone bdOp) (w : StarModalWord) :
    Monotone (w.evalOp bOp dOp bbOp bdOp) := by
  induction w with
  | var => exact monotone_id | box _ ih => exact hb.comp ih | dia _ ih => exact hd.comp ih
  | blackBox _ ih => exact hbb.comp ih | blackDia _ ih => exact hbd.comp ih
end StarModalWord

/-- Evaluation of a `StarModalWord` on the complex algebra of a graph-based frame. -/
def GraphBasedFrame.evalStarWord {Z : Type*} (F : GraphBasedFrame Z) (w : StarModalWord)
    (c : F.ConceptLattice) : F.ConceptLattice :=
  w.evalOp F.boxConcept F.diaConcept F.blackBoxConcept F.blackDiaConcept c

lemma GraphBasedFrame.evalStarWord_def {Z : Type*} (F : GraphBasedFrame Z) (w : StarModalWord)
    (c : F.ConceptLattice) : F.evalStarWord w c =
      w.evalOp F.boxConcept F.diaConcept F.blackBoxConcept F.blackDiaConcept c := rfl

@[simp] lemma GraphBasedFrame.evalStarWord_var {Z : Type*} (F : GraphBasedFrame Z)
    (c : F.ConceptLattice) : F.evalStarWord .var c = c := rfl
@[simp] lemma GraphBasedFrame.evalStarWord_box {Z : Type*} (F : GraphBasedFrame Z)
    (w : StarModalWord) (c : F.ConceptLattice) :
    F.evalStarWord (.box w) c = F.boxConcept (F.evalStarWord w c) := rfl
@[simp] lemma GraphBasedFrame.evalStarWord_dia {Z : Type*} (F : GraphBasedFrame Z)
    (w : StarModalWord) (c : F.ConceptLattice) :
    F.evalStarWord (.dia w) c = F.diaConcept (F.evalStarWord w c) := rfl
@[simp] lemma GraphBasedFrame.evalStarWord_blackBox {Z : Type*} (F : GraphBasedFrame Z)
    (w : StarModalWord) (c : F.ConceptLattice) :
    F.evalStarWord (.blackBox w) c = F.blackBoxConcept (F.evalStarWord w c) := rfl
@[simp] lemma GraphBasedFrame.evalStarWord_blackDia {Z : Type*} (F : GraphBasedFrame Z)
    (w : StarModalWord) (c : F.ConceptLattice) :
    F.evalStarWord (.blackDia w) c = F.blackDiaConcept (F.evalStarWord w c) := rfl
@[simp] lemma GraphBasedFrame.evalStarWord_comp {Z : Type*} (F : GraphBasedFrame Z)
    (w₁ w₂ : StarModalWord) (c : F.ConceptLattice) :
    F.evalStarWord (w₁.comp w₂) c = F.evalStarWord w₁ (F.evalStarWord w₂ c) :=
  StarModalWord.evalOp_comp _ _ _ _ w₁ w₂ c

/-- Evaluation of a `StarModalWord` on the powerset algebra of a Kripke $\mathcal{L}$-frame. -/
def KripkeLFrame.evalStarWord {W : Type*} (X : KripkeLFrame W) (w : StarModalWord)
    (S : Set W) : Set W :=
  w.evalOp X.relBox.core X.relDia.preimage X.relBlackBox.core X.relBlackDia.preimage S

lemma KripkeLFrame.evalStarWord_def {W : Type*} (X : KripkeLFrame W) (w : StarModalWord)
    (S : Set W) : X.evalStarWord w S =
      w.evalOp X.relBox.core X.relDia.preimage X.relBlackBox.core X.relBlackDia.preimage S := rfl

@[simp] lemma KripkeLFrame.evalStarWord_var {W : Type*} (X : KripkeLFrame W) (S : Set W) :
    X.evalStarWord .var S = S := rfl
@[simp] lemma KripkeLFrame.evalStarWord_box {W : Type*} (X : KripkeLFrame W)
    (w : StarModalWord) (S : Set W) :
    X.evalStarWord (.box w) S = X.relBox.core (X.evalStarWord w S) := rfl
@[simp] lemma KripkeLFrame.evalStarWord_dia {W : Type*} (X : KripkeLFrame W)
    (w : StarModalWord) (S : Set W) :
    X.evalStarWord (.dia w) S = X.relDia.preimage (X.evalStarWord w S) := rfl
@[simp] lemma KripkeLFrame.evalStarWord_blackBox {W : Type*} (X : KripkeLFrame W)
    (w : StarModalWord) (S : Set W) :
    X.evalStarWord (.blackBox w) S = X.relBlackBox.core (X.evalStarWord w S) := rfl
@[simp] lemma KripkeLFrame.evalStarWord_blackDia {W : Type*} (X : KripkeLFrame W)
    (w : StarModalWord) (S : Set W) :
    X.evalStarWord (.blackDia w) S = X.relBlackDia.preimage (X.evalStarWord w S) := rfl
@[simp] lemma KripkeLFrame.evalStarWord_comp {W : Type*} (X : KripkeLFrame W)
    (w₁ w₂ : StarModalWord) (S : Set W) :
    X.evalStarWord (w₁.comp w₂) S = X.evalStarWord w₁ (X.evalStarWord w₂ S) :=
  StarModalWord.evalOp_comp _ _ _ _ w₁ w₂ S

@[simp] lemma GraphBasedModel.evalStarFormula_toNDModalStarFormula {Z P : Type*}
    (M : GraphBasedModel Z P) (w : StarModalWord) (φ : NDModalStarFormula P) :
    M.evalStarFormula (w.toNDModalStarFormula φ) =
      M.frame.evalStarWord w (M.evalStarFormula φ) := by
  induction w <;> simp_all

@[simp] lemma KripkeLFrame.evalStarFormula_toNDModalStarFormula {W P : Type*}
    (X : KripkeLFrame W) (V : P → Set W) (w : StarModalWord) (φ : NDModalStarFormula P) :
    X.evalStarFormula V (w.toNDModalStarFormula φ) = X.evalStarWord w (X.evalStarFormula V φ) := by
  induction w <;> simp_all

namespace BoxWord
/-- Embedding of $\{\Box, \blacksquare\}$-words into `StarModalWord`. -/
@[simp] def toStar : BoxWord → StarModalWord
  | .var => .var | .box w => .box w.toStar | .blackBox w => .blackBox w.toStar
/-- Composition of $\{\Box, \blacksquare\}$-words. -/
@[simp] def comp : BoxWord → BoxWord → BoxWord
  | .var, u => u | .box w, u => .box (w.comp u) | .blackBox w, u => .blackBox (w.comp u)
@[simp] lemma comp_var (w : BoxWord) : comp w .var = w := by induction w <;> simp_all
@[simp] lemma toStar_comp (w₁ w₂ : BoxWord) : (comp w₁ w₂).toStar = w₁.toStar.comp w₂.toStar := by
  induction w₁ <;> simp_all
end BoxWord

namespace DiaWord
/-- Embedding of $\{\Diamond, \Diamondblack\}$-words into `StarModalWord`. -/
@[simp] def toStar : DiaWord → StarModalWord
  | .var => .var | .dia w => .dia w.toStar | .blackDia w => .blackDia w.toStar
/-- Composition of $\{\Diamond, \Diamondblack\}$-words. -/
@[simp] def comp : DiaWord → DiaWord → DiaWord
  | .var, u => u | .dia w, u => .dia (w.comp u) | .blackDia w, u => .blackDia (w.comp u)
@[simp] lemma comp_var (w : DiaWord) : comp w .var = w := by induction w <;> simp_all
@[simp] lemma toStar_comp (w₁ w₂ : DiaWord) : (comp w₁ w₂).toStar = w₁.toStar.comp w₂.toStar := by
  induction w₁ <;> simp_all
end DiaWord

namespace UnaryModalWord
/-- Embedding of $\{\Box, \Diamond\}$-words into `StarModalWord`. -/
@[simp] def toStar : UnaryModalWord → StarModalWord
  | .var => .var | .box w => .box w.toStar | .dia w => .dia w.toStar
/-- Composition of $\{\Box, \Diamond\}$-words. -/
@[simp] def comp : UnaryModalWord → UnaryModalWord → UnaryModalWord
  | .var, u => u | .box w, u => .box (w.comp u) | .dia w, u => .dia (w.comp u)
@[simp] lemma comp_var (w : UnaryModalWord) : comp w .var = w := by induction w <;> simp_all
lemma comp_assoc (w₁ w₂ w₃ : UnaryModalWord) : comp (comp w₁ w₂) w₃ = comp w₁ (comp w₂ w₃) := by
  induction w₁ <;> simp_all
@[simp] lemma toStar_comp (w₁ w₂ : UnaryModalWord) :
    (comp w₁ w₂).toStar = w₁.toStar.comp w₂.toStar := by induction w₁ <;> simp_all

/-- Formula $w(p) \in \mathcal{L}$ obtained by applying a unary modal word to variable `p`. -/
@[simp] def toNDModalFormula {P : Type*} : UnaryModalWord → P → NDModalFormula P
  | .var, p => .var p | .box w, p => .box (w.toNDModalFormula p)
  | .dia w, p => .dia (w.toNDModalFormula p)

@[simp] lemma toNDModalFormula_toStar {P : Type*} (w : UnaryModalWord) (p : P) :
    (toNDModalFormula w p).toStar = w.toStar.toNDModalStarFormula (.var p) := by
  induction w <;> simp_all
end UnaryModalWord

@[simp] lemma GraphBasedModel.evalFormula_toNDModalFormula {Z P : Type*}
    (M : GraphBasedModel Z P) (w : UnaryModalWord) (p : P) :
    M.evalFormula (w.toNDModalFormula p) = M.frame.evalStarWord w.toStar (M.val p) := by
  rw [← M.evalStarFormula_toStar, UnaryModalWord.toNDModalFormula_toStar,
    M.evalStarFormula_toNDModalStarFormula]; rfl

@[simp] lemma KripkeLFrame.evalFormula_toNDModalFormula {W P : Type*}
    (X : KripkeLFrame W) (V : P → Set W) (w : UnaryModalWord) (p : P) :
    X.evalFormula V (w.toNDModalFormula p) = X.evalStarWord w.toStar (V p) := by
  rw [← X.evalStarFormula_toStar, UnaryModalWord.toNDModalFormula_toStar,
    X.evalStarFormula_toNDModalStarFormula]; rfl

lemma GraphBasedFrame.validSequent_toNDModalFormula_iff {Z P : Type*} (F : GraphBasedFrame Z)
    (s t : UnaryModalWord) (p : P) :
    F.ValidSequent (s.toNDModalFormula p) (t.toNDModalFormula p) ↔
      ∀ c : F.ConceptLattice, F.evalStarWord s.toStar c ≤ F.evalStarWord t.toStar c := by
  rw [F.validSequent_iff_forall_evalFormula_le]
  exact ⟨fun h c ↦ by simpa only [GraphBasedModel.evalFormula_toNDModalFormula] using h fun _ ↦ c,
    fun h V ↦ by simpa only [GraphBasedModel.evalFormula_toNDModalFormula] using h (V p)⟩

lemma KripkeLFrame.validSequent_toNDModalFormula_iff {W P : Type*} (X : KripkeLFrame W)
    (s t : UnaryModalWord) (p : P) :
    X.ValidSequent (s.toNDModalFormula p) (t.toNDModalFormula p) ↔
      ∀ S : Set W, X.evalStarWord s.toStar S ⊆ X.evalStarWord t.toStar S := by
  rw [X.validSequent_iff]
  exact ⟨fun h S ↦ by simpa only [KripkeLFrame.evalFormula_toNDModalFormula] using h fun _ ↦ S,
    fun h V ↦ by simpa only [KripkeLFrame.evalFormula_toNDModalFormula] using h (V p)⟩

namespace PureBoxWord
/-- Embedding of pure $\Box$-words into `UnaryModalWord`. -/
@[simp] def toUnary : PureBoxWord → UnaryModalWord | .var => .var | .box w => .box w.toUnary
/-- Embedding of pure $\Box$-words into `BoxWord`. -/
@[simp] def toBoxWord : PureBoxWord → BoxWord | .var => .var | .box w => .box w.toBoxWord
@[simp] lemma toBoxWord_toStar (w : PureBoxWord) : (toBoxWord w).toStar = (toUnary w).toStar := by
  induction w <;> simp_all
lemma toUnary_ne_dia (w : PureBoxWord) (u : UnaryModalWord) : w.toUnary ≠ .dia u := by
  cases w <;> simp

/-- Syntactic left adjoint $\mathsf{LA}(\theta)$ reversing $\Box$ into $\Diamondblack$. -/
@[simp] def leftAdj : PureBoxWord → DiaWord
  | .var => .var | .box w => w.leftAdj.comp (.blackDia .var)

/-- Galois connection $\mathsf{LA}(\theta) \dashv \theta$ induced by `bdOp ⊣ bOp`. -/
theorem gc_leftAdj {L : Type*} [Preorder L] (bOp dOp bbOp bdOp : L → L)
    (gc₁ : GaloisConnection bdOp bOp) (w : PureBoxWord) :
    GaloisConnection (w.leftAdj.toStar.evalOp bOp dOp bbOp bdOp)
      (w.toUnary.toStar.evalOp bOp dOp bbOp bdOp) := by
  induction w with
  | var => exact fun _ _ ↦ Iff.rfl
  | box _ ih => intro a b; simpa using (ih (bdOp a) b).trans (gc₁ a _)
end PureBoxWord

namespace PureDiaWord
/-- Embedding of pure $\Diamond$-words into `UnaryModalWord`. -/
@[simp] def toUnary : PureDiaWord → UnaryModalWord | .var => .var | .dia w => .dia w.toUnary
/-- Embedding of pure $\Diamond$-words into `DiaWord`. -/
@[simp] def toDiaWord : PureDiaWord → DiaWord | .var => .var | .dia w => .dia w.toDiaWord
@[simp] lemma toDiaWord_toStar (w : PureDiaWord) : (toDiaWord w).toStar = (toUnary w).toStar := by
  induction w <;> simp_all
lemma toUnary_ne_box (w : PureDiaWord) (u : UnaryModalWord) : w.toUnary ≠ .box u := by
  cases w <;> simp

/-- Syntactic right adjoint $\mathsf{RA}(\theta)$ reversing $\Diamond$ into $\blacksquare$. -/
@[simp] def rightAdj : PureDiaWord → BoxWord
  | .var => .var | .dia w => w.rightAdj.comp (.blackBox .var)

/-- Galois connection $\theta \dashv \mathsf{RA}(\theta)$ induced by `dOp ⊣ bbOp`. -/
theorem gc_rightAdj {L : Type*} [Preorder L] (bOp dOp bbOp bdOp : L → L)
    (gc₂ : GaloisConnection dOp bbOp) (w : PureDiaWord) :
    GaloisConnection (w.toUnary.toStar.evalOp bOp dOp bbOp bdOp)
      (w.rightAdj.toStar.evalOp bOp dOp bbOp bdOp) := by
  induction w with
  | var => exact fun _ _ ↦ Iff.rfl
  | dia _ ih => intro a b; simpa using (gc₂ _ b).trans (ih a (bbOp b))
end PureDiaWord

/-! ### 2. Inductive and analytic inductive MRPs and ALBA equivalence -/

namespace UnaryModalWord
/-- An antecedent word $s(p)$ is *good* if $s = \varphi(\alpha(p))$. -/
def IsGoodAntecedent (s : UnaryModalWord) : Prop :=
  ∃ (φ : PureDiaWord) (α : PureBoxWord), s = φ.toUnary.comp α.toUnary
/-- A consequent word $t(p)$ is *good* if $t = \psi(\delta(p))$. -/
def IsGoodConsequent (t : UnaryModalWord) : Prop :=
  ∃ (ψ : PureBoxWord) (δ : PureDiaWord), t = ψ.toUnary.comp δ.toUnary
/-- Maximal leading prefix of $\Box$ connectives of a unary modal word. -/
@[simp] def leadBoxes : UnaryModalWord → PureBoxWord
  | .box w => .box w.leadBoxes | .var => .var | .dia _ => .var
/-- Remainder after stripping the maximal leading prefix of $\Box$ connectives. -/
@[simp] def afterLeadBoxes : UnaryModalWord → UnaryModalWord
  | .box w => w.afterLeadBoxes | .var => .var | .dia w => .dia w
lemma leadBoxes_comp_afterLeadBoxes (w : UnaryModalWord) :
    (leadBoxes w).toUnary.comp w.afterLeadBoxes = w := by induction w <;> simp_all
lemma afterLeadBoxes_ne_box (w u : UnaryModalWord) : afterLeadBoxes w ≠ .box u := by
  induction w <;> simp_all
lemma afterLeadBoxes_comp_pureDia (ψ : PureBoxWord) (δ : PureDiaWord) :
    (ψ.toUnary.comp δ.toUnary).afterLeadBoxes = δ.toUnary := by
  induction ψ with | var => cases δ <;> rfl | box _ ih => exact ih

/-- Maximal leading prefix of $\Diamond$ connectives of a unary modal word. -/
@[simp] def leadDias : UnaryModalWord → PureDiaWord
  | .dia w => .dia w.leadDias | .var => .var | .box _ => .var
/-- Remainder after stripping the maximal leading prefix of $\Diamond$ connectives. -/
@[simp] def afterLeadDias : UnaryModalWord → UnaryModalWord
  | .dia w => w.afterLeadDias | .var => .var | .box w => .box w
lemma leadDias_comp_afterLeadDias (w : UnaryModalWord) :
    (leadDias w).toUnary.comp w.afterLeadDias = w := by induction w <;> simp_all
lemma afterLeadDias_ne_dia (w u : UnaryModalWord) : afterLeadDias w ≠ .dia u := by
  induction w <;> simp_all
lemma afterLeadDias_comp_pureBox (φ : PureDiaWord) (α : PureBoxWord) :
    (φ.toUnary.comp α.toUnary).afterLeadDias = α.toUnary := by
  induction φ with | var => cases α <;> rfl | dia _ ih => exact ih
end UnaryModalWord

/-- Syntactic decomposition of a type (a) inductive MRP
$\varphi[\alpha(p)/!y] \le \psi[\chi(p)/!x]$. -/
structure InductiveMRPTypeA where
  /-- Outer antecedent $\Diamond$-prefix $\varphi(!y)$. -/ φ : PureDiaWord
  /-- Inner antecedent $\Box$-prefix $\alpha(p)$. -/ α : PureBoxWord
  /-- Outer consequent $\Box$-prefix $\psi(!x)$. -/ ψ : PureBoxWord
  /-- Inner consequent remainder $\chi(p)$. -/ χ : UnaryModalWord
  /-- Principal connective of $\chi(p)$ is $\Diamond$ whenever $\chi(p) \ne p$. -/
  hχ : ∀ w, χ ≠ .box w

namespace InductiveMRPTypeA
/-- Antecedent word $\varphi(\alpha(p))$ of a type (a) inductive MRP. -/
def antecedent (m : InductiveMRPTypeA) : UnaryModalWord := m.φ.toUnary.comp m.α.toUnary
/-- Consequent word $\psi(\chi(p))$ of a type (a) inductive MRP. -/
def consequent (m : InductiveMRPTypeA) : UnaryModalWord := m.ψ.toUnary.comp m.χ
/-- Pure diamond/black-diamond word $\mathsf{LA}(\psi)[\varphi / !u]$. -/
def albaLhsDia (m : InductiveMRPTypeA) : DiaWord := m.ψ.leftAdj.comp m.φ.toDiaWord
/-- ALBA output left-hand side $\mathsf{LA}(\psi)[\varphi[\mathbf{j}/!y]/!u]$. -/
def albaLhs (m : InductiveMRPTypeA) : StarModalWord := m.albaLhsDia.toStar
/-- ALBA output right-hand side $\chi[\mathsf{LA}(\alpha)[\mathbf{j}/!u]/p]$. -/
def albaRhs (m : InductiveMRPTypeA) : StarModalWord := m.χ.toStar.comp m.α.leftAdj.toStar
lemma antecedent_def (m : InductiveMRPTypeA) : m.antecedent = m.φ.toUnary.comp m.α.toUnary := rfl
lemma consequent_def (m : InductiveMRPTypeA) : m.consequent = m.ψ.toUnary.comp m.χ := rfl
lemma albaLhsDia_def (m : InductiveMRPTypeA) : m.albaLhsDia = m.ψ.leftAdj.comp m.φ.toDiaWord := rfl
lemma albaLhs_def (m : InductiveMRPTypeA) : m.albaLhs = m.albaLhsDia.toStar := rfl
lemma albaRhs_def (m : InductiveMRPTypeA) : m.albaRhs = m.χ.toStar.comp m.α.leftAdj.toStar := rfl

lemma albaRhs_not_box (m : InductiveMRPTypeA) (u : StarModalWord) :
    m.albaRhs ≠ .box u ∧ m.albaRhs ≠ .blackBox u := by
  rcases h : m.χ with _ | w | w
  · simp only [albaRhs, h, UnaryModalWord.toStar, StarModalWord.comp]; cases m.α.leftAdj <;> simp
  · exact absurd h (m.hχ w)
  · simp [albaRhs, h]

/-- General algebraic ALBA equivalence for type (a) inductive MRPs on a complete lattice. -/
theorem forall_evalOp_le_iff {L : Type*} [CompleteLattice L] {bOp dOp bbOp bdOp : L → L}
    (gc₁ : GaloisConnection bdOp bOp) (gc₂ : GaloisConnection dOp bbOp)
    {J : Set L} (hJ : IsSupDense J) (m : InductiveMRPTypeA) :
    (∀ c : L, m.antecedent.toStar.evalOp bOp dOp bbOp bdOp c ≤
        m.consequent.toStar.evalOp bOp dOp bbOp bdOp c) ↔
      ∀ j ∈ J, m.albaLhs.evalOp bOp dOp bbOp bdOp j ≤ m.albaRhs.evalOp bOp dOp bbOp bdOp j := by
  have hχ := StarModalWord.evalOp_mono gc₁.monotone_u gc₂.monotone_l gc₂.monotone_u gc₁.monotone_l
    m.χ.toStar
  have gcψ := m.ψ.gc_leftAdj bOp dOp bbOp bdOp gc₁
  have gcα := m.α.gc_leftAdj bOp dOp bbOp bdOp gc₁
  have gcφ := m.φ.gc_rightAdj bOp dOp bbOp bdOp gc₂
  refine ⟨fun h j _ ↦ ?_, fun h c ↦ ?_⟩
  · simp only [albaLhs, albaLhsDia, DiaWord.toStar_comp, PureDiaWord.toDiaWord_toStar,
      StarModalWord.evalOp_comp, albaRhs]
    refine (gcψ _ _).mpr ((gcφ.monotone_l (gcα.le_u_l j)).trans ?_)
    simpa only [antecedent, consequent, UnaryModalWord.toStar_comp, StarModalWord.evalOp_comp] using
      h (m.α.leftAdj.toStar.evalOp bOp dOp bbOp bdOp j)
  · simp only [antecedent, consequent, UnaryModalWord.toStar_comp, StarModalWord.evalOp_comp]
    rw [hJ.eq_sSup (m.α.toUnary.toStar.evalOp bOp dOp bbOp bdOp c), gcφ.l_sSup]
    refine iSup₂_le fun j hj ↦ (gcψ _ _).mp ?_
    have hj1 := h j hj.1
    simp only [albaLhs, albaLhsDia, DiaWord.toStar_comp, PureDiaWord.toDiaWord_toStar,
      StarModalWord.evalOp_comp, albaRhs] at hj1
    exact hj1.trans (hχ ((gcα _ _).mpr hj.2))

/-- Frame-validity ALBA equivalence for type (a) inductive MRPs on a graph-based frame. -/
theorem validSequent_graphBasedFrame_iff {Z P : Type*} (m : InductiveMRPTypeA)
    (F : GraphBasedFrame Z) (p : P) :
    F.ValidSequent (m.antecedent.toNDModalFormula p) (m.consequent.toNDModalFormula p) ↔
      ∀ a : Z, F.evalStarWord m.albaLhs (F.atomConcept a) ≤
        F.evalStarWord m.albaRhs (F.atomConcept a) := by
  rw [F.validSequent_toNDModalFormula_iff]
  simpa only [GraphBasedFrame.evalStarWord, forall_mem_range] using m.forall_evalOp_le_iff
    F.gc_blackDiaConcept_boxConcept F.gc_diaConcept_blackBoxConcept F.isSupDense_range_atomConcept
end InductiveMRPTypeA

/-- Syntactic decomposition of a type (b) inductive MRP
$\varphi[\zeta(p)/!y] \le \psi[\delta(p)/!x]$. -/
structure InductiveMRPTypeB where
  /-- Outer antecedent $\Diamond$-prefix $\varphi(!y)$. -/ φ : PureDiaWord
  /-- Inner antecedent remainder $\zeta(p)$. -/ ζ : UnaryModalWord
  /-- Outer consequent $\Box$-prefix $\psi(!x)$. -/ ψ : PureBoxWord
  /-- Inner consequent $\Diamond$-prefix $\delta(p)$. -/ δ : PureDiaWord
  /-- Principal connective of $\zeta(p)$ is $\Box$ whenever $\zeta(p) \ne p$. -/
  hζ : ∀ w, ζ ≠ .dia w

namespace InductiveMRPTypeB
/-- Antecedent word $\varphi(\zeta(p))$ of a type (b) inductive MRP. -/
def antecedent (m : InductiveMRPTypeB) : UnaryModalWord := m.φ.toUnary.comp m.ζ
/-- Consequent word $\psi(\delta(p))$ of a type (b) inductive MRP. -/
def consequent (m : InductiveMRPTypeB) : UnaryModalWord := m.ψ.toUnary.comp m.δ.toUnary
/-- ALBA output left-hand side $\zeta[\mathsf{RA}(\delta)[\mathbf{m}/!u]/p]$. -/
def albaLhs (m : InductiveMRPTypeB) : StarModalWord := m.ζ.toStar.comp m.δ.rightAdj.toStar
/-- Pure box/black-box word $\mathsf{RA}(\varphi)[\psi / !u]$. -/
def albaRhsBox (m : InductiveMRPTypeB) : BoxWord := m.φ.rightAdj.comp m.ψ.toBoxWord
/-- ALBA output right-hand side $\mathsf{RA}(\varphi)[\psi[\mathbf{m}/!y]/!u]$. -/
def albaRhs (m : InductiveMRPTypeB) : StarModalWord := m.albaRhsBox.toStar
lemma antecedent_def (m : InductiveMRPTypeB) : m.antecedent = m.φ.toUnary.comp m.ζ := rfl
lemma consequent_def (m : InductiveMRPTypeB) : m.consequent = m.ψ.toUnary.comp m.δ.toUnary := rfl
lemma albaLhs_def (m : InductiveMRPTypeB) : m.albaLhs = m.ζ.toStar.comp m.δ.rightAdj.toStar := rfl
lemma albaRhsBox_def (m : InductiveMRPTypeB) : m.albaRhsBox = m.φ.rightAdj.comp m.ψ.toBoxWord := rfl
lemma albaRhs_def (m : InductiveMRPTypeB) : m.albaRhs = m.albaRhsBox.toStar := rfl

lemma albaLhs_not_dia (m : InductiveMRPTypeB) (u : StarModalWord) :
    m.albaLhs ≠ .dia u ∧ m.albaLhs ≠ .blackDia u := by
  rcases h : m.ζ with _ | w | w
  · simp only [albaLhs, h, UnaryModalWord.toStar, StarModalWord.comp]; cases m.δ.rightAdj <;> simp
  · simp [albaLhs, h]
  · exact absurd h (m.hζ w)

/-- General algebraic ALBA equivalence for type (b) inductive MRPs on a complete lattice. -/
theorem forall_evalOp_le_iff {L : Type*} [CompleteLattice L] {bOp dOp bbOp bdOp : L → L}
    (gc₁ : GaloisConnection bdOp bOp) (gc₂ : GaloisConnection dOp bbOp)
    {M : Set L} (hM : IsInfDense M) (m : InductiveMRPTypeB) :
    (∀ c : L, m.antecedent.toStar.evalOp bOp dOp bbOp bdOp c ≤
        m.consequent.toStar.evalOp bOp dOp bbOp bdOp c) ↔
      ∀ x ∈ M, m.albaLhs.evalOp bOp dOp bbOp bdOp x ≤ m.albaRhs.evalOp bOp dOp bbOp bdOp x := by
  have hζ := StarModalWord.evalOp_mono gc₁.monotone_u gc₂.monotone_l gc₂.monotone_u gc₁.monotone_l
    m.ζ.toStar
  have gcφ := m.φ.gc_rightAdj bOp dOp bbOp bdOp gc₂
  have gcδ := m.δ.gc_rightAdj bOp dOp bbOp bdOp gc₂
  have gcψ := m.ψ.gc_leftAdj bOp dOp bbOp bdOp gc₁
  refine ⟨fun h x _ ↦ ?_, fun h c ↦ ?_⟩
  · simp only [albaLhs, albaRhs, albaRhsBox, BoxWord.toStar_comp, PureBoxWord.toBoxWord_toStar,
      StarModalWord.evalOp_comp]
    refine (gcφ _ _).mp (le_trans ?_ (gcψ.monotone_u (gcδ.l_u_le x)))
    simpa only [antecedent, consequent, UnaryModalWord.toStar_comp, StarModalWord.evalOp_comp] using
      h (m.δ.rightAdj.toStar.evalOp bOp dOp bbOp bdOp x)
  · simp only [antecedent, consequent, UnaryModalWord.toStar_comp, StarModalWord.evalOp_comp]
    rw [hM.eq_sInf (m.δ.toUnary.toStar.evalOp bOp dOp bbOp bdOp c), gcψ.u_sInf]
    refine le_iInf₂ fun x hx ↦ (gcφ _ _).mpr ?_
    have hx1 := h x hx.1
    simp only [albaLhs, albaRhs, albaRhsBox, BoxWord.toStar_comp, PureBoxWord.toBoxWord_toStar,
      StarModalWord.evalOp_comp] at hx1
    exact (hζ ((gcδ _ _).mp hx.2)).trans hx1

/-- Frame-validity ALBA equivalence for type (b) inductive MRPs on a graph-based frame. -/
theorem validSequent_graphBasedFrame_iff {Z P : Type*} (m : InductiveMRPTypeB)
    (F : GraphBasedFrame Z) (p : P) :
    F.ValidSequent (m.antecedent.toNDModalFormula p) (m.consequent.toNDModalFormula p) ↔
      ∀ x : Z, F.evalStarWord m.albaLhs (F.coatomConcept x) ≤
        F.evalStarWord m.albaRhs (F.coatomConcept x) := by
  rw [F.validSequent_toNDModalFormula_iff]
  simpa only [GraphBasedFrame.evalStarWord, forall_mem_range] using m.forall_evalOp_le_iff
    F.gc_blackDiaConcept_boxConcept F.gc_diaConcept_blackBoxConcept F.isInfDense_range_coatomConcept
end InductiveMRPTypeB

/-- Complete join-density of singletons in `Set W`. -/
lemma isSupDense_range_singleton (W : Type*) : IsSupDense (Set.range (singleton : W → Set W)) :=
  isSupDense_iff_eq_sSup.mpr fun S ↦ subset_antisymm
    (fun a ha ↦ le_sSup (s := {x ∈ Set.range (singleton : W → Set W) | x ⊆ S})
      ⟨⟨a, rfl⟩, singleton_subset_iff.mpr ha⟩ (mem_singleton a))
    (sSup_le fun _ hB ↦ hB.2)

/-- Complete meet-density of co-singletons `{x}ᶜ` in `Set W`. -/
lemma isInfDense_range_compl_singleton (W : Type*) :
    IsInfDense (Set.range (fun x : W ↦ ({x} : Set W)ᶜ)) :=
  isInfDense_iff_eq_sInf.mpr fun S ↦ subset_antisymm (le_sInf fun _ hB ↦ hB.2) fun x hx ↦
    by_contra fun hxS ↦ sInf_le (s := {y ∈ Set.range (fun z : W ↦ ({z} : Set W)ᶜ) | S ⊆ y})
      ⟨⟨x, rfl⟩, fun _ hz hzx ↦ hxS (hzx ▸ hz)⟩ hx (mem_singleton x)

/-- Kripke-validity ALBA equivalence for type (a) inductive MRPs. -/
theorem InductiveMRPTypeA.validSequent_kripkeLFrame_iff {W P : Type*} (m : InductiveMRPTypeA)
    (X : KripkeLFrame W) (p : P) :
    X.ValidSequent (m.antecedent.toNDModalFormula p) (m.consequent.toNDModalFormula p) ↔
      ∀ a : W, X.evalStarWord m.albaLhs {a} ⊆ X.evalStarWord m.albaRhs {a} := by
  rw [X.validSequent_toNDModalFormula_iff]
  simpa only [KripkeLFrame.evalStarWord, forall_mem_range] using
    m.forall_evalOp_le_iff X.gc_blackDia_box X.gc_dia_blackBox (isSupDense_range_singleton W)

/-- Kripke-validity ALBA equivalence for type (b) inductive MRPs. -/
theorem InductiveMRPTypeB.validSequent_kripkeLFrame_iff {W P : Type*} (m : InductiveMRPTypeB)
    (X : KripkeLFrame W) (p : P) :
    X.ValidSequent (m.antecedent.toNDModalFormula p) (m.consequent.toNDModalFormula p) ↔
      ∀ x : W, X.evalStarWord m.albaLhs {x}ᶜ ⊆ X.evalStarWord m.albaRhs {x}ᶜ := by
  rw [X.validSequent_toNDModalFormula_iff]
  simpa only [KripkeLFrame.evalStarWord, forall_mem_range] using
    m.forall_evalOp_le_iff X.gc_blackDia_box X.gc_dia_blackBox (isInfDense_range_compl_singleton W)

/-- Syntactic decomposition of an *analytic inductive* MRP
$\varphi[\alpha(p)/!y] \le \psi[\delta(p)/!x]$. -/
structure AnalyticInductiveMRP where
  /-- Outer antecedent $\Diamond$-prefix $\varphi(!y)$. -/ φ : PureDiaWord
  /-- Inner antecedent $\Box$-prefix $\alpha(p)$. -/ α : PureBoxWord
  /-- Outer consequent $\Box$-prefix $\psi(!x)$. -/ ψ : PureBoxWord
  /-- Inner consequent $\Diamond$-prefix $\delta(p)$. -/ δ : PureDiaWord

namespace AnalyticInductiveMRP
/-- Antecedent word $\varphi(\alpha(p))$ of an analytic inductive MRP. -/
def antecedent (m : AnalyticInductiveMRP) : UnaryModalWord := m.φ.toUnary.comp m.α.toUnary
/-- Consequent word $\psi(\delta(p))$ of an analytic inductive MRP. -/
def consequent (m : AnalyticInductiveMRP) : UnaryModalWord := m.ψ.toUnary.comp m.δ.toUnary
/-- Viewing an analytic inductive MRP as a type (a) inductive MRP with $\chi = \delta$. -/
def toTypeA (m : AnalyticInductiveMRP) : InductiveMRPTypeA :=
  ⟨m.φ, m.α, m.ψ, m.δ.toUnary, m.δ.toUnary_ne_box⟩
/-- Viewing an analytic inductive MRP as a type (b) inductive MRP with $\zeta = \alpha$. -/
def toTypeB (m : AnalyticInductiveMRP) : InductiveMRPTypeB :=
  ⟨m.φ, m.α.toUnary, m.ψ, m.δ, m.α.toUnary_ne_dia⟩
@[simp] lemma toTypeA_antecedent (m : AnalyticInductiveMRP) :
    (toTypeA m).antecedent = m.antecedent := rfl
@[simp] lemma toTypeA_consequent (m : AnalyticInductiveMRP) :
    (toTypeA m).consequent = m.consequent := rfl
@[simp] lemma toTypeB_antecedent (m : AnalyticInductiveMRP) :
    (toTypeB m).antecedent = m.antecedent := rfl
@[simp] lemma toTypeB_consequent (m : AnalyticInductiveMRP) :
    (toTypeB m).consequent = m.consequent := rfl
end AnalyticInductiveMRP

/-- A modal reduction principle $s(p) \le t(p)$ is *inductive* if either $s$ or $t$ is good. -/
def IsInductiveMRP (s t : UnaryModalWord) : Prop := s.IsGoodAntecedent ∨ t.IsGoodConsequent
/-- A modal reduction principle $s(p) \le t(p)$ is *analytic inductive* if both sides are good. -/
def IsAnalyticInductiveMRP (s t : UnaryModalWord) : Prop := s.IsGoodAntecedent ∧ t.IsGoodConsequent

lemma exists_inductiveMRPTypeA_iff (s t : UnaryModalWord) :
    (∃ m : InductiveMRPTypeA, m.antecedent = s ∧ m.consequent = t) ↔ s.IsGoodAntecedent :=
  ⟨fun ⟨m, hs, _⟩ ↦ ⟨m.φ, m.α, hs.symm⟩,
    fun ⟨φ, α, hs⟩ ↦ ⟨⟨φ, α, t.leadBoxes, t.afterLeadBoxes, t.afterLeadBoxes_ne_box⟩,
      hs.symm, t.leadBoxes_comp_afterLeadBoxes⟩⟩

lemma exists_inductiveMRPTypeB_iff (s t : UnaryModalWord) :
    (∃ m : InductiveMRPTypeB, m.antecedent = s ∧ m.consequent = t) ↔ t.IsGoodConsequent :=
  ⟨fun ⟨m, _, ht⟩ ↦ ⟨m.ψ, m.δ, ht.symm⟩,
    fun ⟨ψ, δ, ht⟩ ↦ ⟨⟨s.leadDias, s.afterLeadDias, ψ, δ, s.afterLeadDias_ne_dia⟩,
      s.leadDias_comp_afterLeadDias, ht.symm⟩⟩

lemma isInductiveMRP_iff (s t : UnaryModalWord) :
    IsInductiveMRP s t ↔ (∃ m : InductiveMRPTypeA, m.antecedent = s ∧ m.consequent = t) ∨
      (∃ m : InductiveMRPTypeB, m.antecedent = s ∧ m.consequent = t) := by
  rw [IsInductiveMRP, exists_inductiveMRPTypeA_iff, exists_inductiveMRPTypeB_iff]

lemma isAnalyticInductiveMRP_iff (s t : UnaryModalWord) :
    IsAnalyticInductiveMRP s t ↔ ∃ m : AnalyticInductiveMRP, m.antecedent = s ∧ m.consequent = t :=
  ⟨fun ⟨⟨φ, α, hs⟩, ⟨ψ, δ, ht⟩⟩ ↦ ⟨⟨φ, α, ψ, δ⟩, hs.symm, ht.symm⟩,
    fun ⟨m, hs, ht⟩ ↦ ⟨⟨m.φ, m.α, hs.symm⟩, ⟨m.ψ, m.δ, ht.symm⟩⟩⟩

/-! ### 3. Worked inductive and analytic inductive ALBA outputs -/

/-- The non-analytic type (a) inductive MRP $\Diamond\Diamond\Box\Box p \le \Box\Diamond\Box p$. -/
def example1TypeAMRP : InductiveMRPTypeA :=
  ⟨.dia (.dia .var), .box (.box .var), .box .var, .dia (.box .var), fun _ ↦ by simp⟩
@[simp] lemma example1TypeAMRP_antecedent :
    example1TypeAMRP.antecedent = .dia (.dia (.box (.box .var))) := rfl
@[simp] lemma example1TypeAMRP_consequent :
    example1TypeAMRP.consequent = .box (.dia (.box .var)) := rfl

/-- Verification of $\Diamond\Diamond\Box\Box p \le \Box\Diamond\Box p$ and its ALBA output
$\Diamondblack\Diamond\Diamond \mathbf{j} \le \Diamond\Box\Diamondblack\Diamondblack \mathbf{j}$. -/
theorem example1TypeAMRP_spec :
    example1TypeAMRP.antecedent.IsGoodAntecedent ∧
      ¬ example1TypeAMRP.consequent.IsGoodConsequent ∧
      ¬ IsAnalyticInductiveMRP example1TypeAMRP.antecedent example1TypeAMRP.consequent ∧
      example1TypeAMRP.albaLhs = .blackDia (.dia (.dia .var)) ∧
      example1TypeAMRP.albaRhs = .dia (.box (.blackDia (.blackDia .var))) := by
  have hng : ¬ example1TypeAMRP.consequent.IsGoodConsequent := by
    rintro ⟨ψ, δ, h⟩
    have h1 := (congrArg UnaryModalWord.afterLeadBoxes h).trans
      (UnaryModalWord.afterLeadBoxes_comp_pureDia ψ δ)
    simp only [example1TypeAMRP_consequent, UnaryModalWord.afterLeadBoxes] at h1
    cases δ with
    | var => simp at h1
    | dia δ' => exact δ'.toUnary_ne_box .var (by simpa using h1.symm)
  exact ⟨⟨example1TypeAMRP.φ, example1TypeAMRP.α, rfl⟩, hng, fun h ↦ hng h.2, rfl, rfl⟩

/-- The analytic inductive MRP
$\Diamond\Box\Box p \le \Box\Box\Box\Diamond\Diamond\Diamond\Diamond p$. -/
def example1AnalyticMRP : AnalyticInductiveMRP :=
  ⟨.dia .var, .box (.box .var), .box (.box (.box .var)), .dia (.dia (.dia (.dia .var)))⟩

/-- Solving $\Diamond\Box\Box p \le \Box\Box\Box\Diamond\Diamond\Diamond\Diamond p$ as type (b)
yields $\Box\Box\blacksquare\blacksquare\blacksquare\blacksquare \mathbf{m} \le
\blacksquare\Box\Box\Box \mathbf{m}$. -/
theorem example1AnalyticMRP_spec :
    IsAnalyticInductiveMRP example1AnalyticMRP.antecedent example1AnalyticMRP.consequent ∧
      example1AnalyticMRP.toTypeB.albaLhs =
        .box (.box (.blackBox (.blackBox (.blackBox (.blackBox .var))))) ∧
      example1AnalyticMRP.toTypeB.albaRhs = .blackBox (.box (.box (.box .var))) :=
  ⟨⟨⟨example1AnalyticMRP.φ, example1AnalyticMRP.α, rfl⟩,
    ⟨example1AnalyticMRP.ψ, example1AnalyticMRP.δ, rfl⟩⟩, rfl, rfl⟩

end Papers.arxiv_2403_14026
