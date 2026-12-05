module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nino Guallart, "Modal Semantics for
   Reasoning with Probability and Uncertainty", arXiv:2404.15461 (v1),
   https://arxiv.org/abs/2404.15461. Original paper copyright (c) 2024 Nino Guallart, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Correspondence
public import PaperLib.MeasureTheory.Capacity.BeliefFunction

/-!
# Core Definitions for Probabilistic Kripke and Belief Neighbourhood Semantics

This module defines the shared syntactic and semantic carriers for Nino Guallart, *Modal Semantics
for Reasoning with Probability and Uncertainty* (`arXiv:2404.15461v1`,
`main.tex`, Sections 3 and 4, lines 93–145, 283–295):

- `Papers.arxiv_2404_15461.UnitRat`: rational probability and belief thresholds
  $\alpha \in [0, 1] \cap \mathbb{Q}$, their linear order, real coercion `UnitRat.toReal`, and
  involutive dual `UnitRat.symm` ($\alpha \mapsto 1 - \alpha$).
- `Papers.arxiv_2404_15461.ProbModalFormula`: recursive syntax of the modal language
  $\mathcal{L}_{PR}$ with primitive negation, disjunction, probability threshold operator
  $B_{\ge \alpha}$, and belief threshold operator $\underline{B}_{\ge \alpha}$, together with all
  derived propositional, probability, and belief connectives (`and`, `imp`, `iff`, `top`, `bot`,
  `probLe`, `probEq`, `probLt`, `probGt`, `belLe`, `belEq`, `belLt`, `belGt`).
- `Papers.arxiv_2404_15461.ProbKripkeFrame` and `Papers.arxiv_2404_15461.ProbKripkeModel`:
  probabilistic Kripke frames $\langle W, \mu \rangle$ and models $\langle W, \mu, v \rangle$.
- `Papers.arxiv_2404_15461.BeliefNbhdFrame` and `Papers.arxiv_2404_15461.BeliefNbhdModel`:
  Dempster–Shafer belief neighbourhood frames $\langle W, b \rangle$ and models
  $\langle W, b, v \rangle$.

## Main declarations

- `Papers.arxiv_2404_15461.UnitRat`, `UnitRat.toReal`, `UnitRat.symm`: rational thresholds in
  $[0, 1] \cap \mathbb{Q}$ and basic order/algebraic API.
- `Papers.arxiv_2404_15461.ProbModalFormula`: syntax of $\mathcal{L}_{PR}$ and derived
  connectives.
- `Papers.arxiv_2404_15461.ProbKripkeFrame`, `Papers.arxiv_2404_15461.ProbKripkeModel`:
  probabilistic Kripke frames and models.
- `Papers.arxiv_2404_15461.BeliefNbhdFrame`, `Papers.arxiv_2404_15461.BeliefNbhdModel`:
  belief neighbourhood frames and models.

## Source correspondence

- `main.tex`, Section 3 (`\label{sect1}`, lines 93–108):
  `UnitRat`, `UnitRat.toReal`, `UnitRat.symm`, `ProbModalFormula`, and derived connectives
  `ProbModalFormula.and`, `ProbModalFormula.imp`, `ProbModalFormula.iff`, `ProbModalFormula.top`,
  `ProbModalFormula.bot`, `ProbModalFormula.probLe`, `ProbModalFormula.probEq`,
  `ProbModalFormula.probLt`, `ProbModalFormula.probGt`, `ProbModalFormula.belLe`,
  `ProbModalFormula.belEq`, `ProbModalFormula.belLt`, `ProbModalFormula.belGt`.
- `main.tex`, Section 4.1 (`\label{prm-k}`, lines 119–131):
  `ProbKripkeFrame`, `ProbKripkeModel`.
- `main.tex`, Section 4.2 (lines 284–294):
  `BeliefNbhdFrame`, `BeliefNbhdModel`.

## Formalization Notes

In `main.tex` line 74 (Section 2, item 3 of the belief function definition, titled
"Superadditivity"), `$=$` is printed where `$\geqslant$` is intended (compare line 292, item 2,
which states the superadditivity inequality with `$\geqslant$`); `BeliefNbhdFrame` uses
`MeasureTheory.IsBeliefFunction` with the standard superadditivity inequality `$\geqslant$`.
-/

@[expose] public section

namespace Papers.arxiv_2404_15461

universe u w

/-! ### Rational Probability Thresholds in $[0, 1] \cap \mathbb{Q}$ -/

/-- A rational probability threshold $\alpha \in [0, 1] \cap \mathbb{Q}$. -/
@[ext]
structure UnitRat where
  /-- Underlying rational number in $[0, 1]$. -/
  val : ℚ
  /-- Nonnegativity $0 \le \alpha$. -/
  nonneg : 0 ≤ val
  /-- Upper bound $\alpha \le 1$. -/
  le_one : val ≤ 1
  deriving DecidableEq

namespace UnitRat

/-- Zero threshold $0 \in [0, 1] \cap \mathbb{Q}$. -/
instance instZero : Zero UnitRat where
  zero := ⟨0, le_rfl, zero_le_one⟩

/-- Unit threshold $1 \in [0, 1] \cap \mathbb{Q}$. -/
instance instOne : One UnitRat where
  one := ⟨1, zero_le_one, le_rfl⟩

/-- Default inhabitant $0$ of `UnitRat`. -/
instance instInhabited : Inhabited UnitRat := ⟨0⟩

/-- `UnitRat` is nontrivial since $0 \ne 1$. -/
instance instNontrivial : Nontrivial UnitRat :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg val h)⟩⟩

/-- Linear order on `UnitRat` induced from `ℚ` via `UnitRat.val`. -/
instance instLinearOrder : LinearOrder UnitRat where
  le α β := α.val ≤ β.val
  lt α β := α.val < β.val
  le_refl α := le_refl α.val
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := UnitRat.ext (le_antisymm h₁ h₂)
  le_total α β := le_total α.val β.val
  toDecidableLE α β := inferInstanceAs (Decidable (α.val ≤ β.val))
  toDecidableEq := inferInstance
  toDecidableLT α β := inferInstanceAs (Decidable (α.val < β.val))

/-- Order comparison `α ≤ β` on `UnitRat` unfolds to `α.val ≤ β.val` in `ℚ`. -/
lemma le_def {α β : UnitRat} : α ≤ β ↔ α.val ≤ β.val := Iff.rfl

/-- Strict order comparison `α < β` on `UnitRat` unfolds to `α.val < β.val` in `ℚ`. -/
lemma lt_def {α β : UnitRat} : α < β ↔ α.val < β.val := Iff.rfl

@[simp, grind =] theorem val_le_val {α β : UnitRat} : α.val ≤ β.val ↔ α ≤ β := Iff.rfl

@[simp, grind =] theorem val_lt_val {α β : UnitRat} : α.val < β.val ↔ α < β := Iff.rfl

@[simp, grind =] theorem val_inj {α β : UnitRat} : α.val = β.val ↔ α = β :=
  ⟨UnitRat.ext, congrArg val⟩

@[simp, grind =] theorem zero_val : (0 : UnitRat).val = 0 := rfl

@[simp, grind =] theorem one_val : (1 : UnitRat).val = 1 := rfl

/-- Every `α : UnitRat` satisfies `0 ≤ α`. -/
@[simp] theorem zero_le (α : UnitRat) : (0 : UnitRat) ≤ α := α.nonneg

/-- Every `α : UnitRat` satisfies `α ≤ 1`. -/
@[simp] theorem le_one_elem (α : UnitRat) : α ≤ (1 : UnitRat) := α.le_one

/-- Real value `(α.val : ℝ) ∈ [0, 1]` of a rational threshold `α : UnitRat`. -/
def toReal (α : UnitRat) : ℝ := (α.val : ℝ)

/-- Definitional expansion of `UnitRat.toReal`. -/
lemma toReal_def (α : UnitRat) : α.toReal = (α.val : ℝ) := rfl

@[simp, grind =] theorem toReal_zero : (0 : UnitRat).toReal = 0 := by simp [toReal_def]

@[simp, grind =] theorem toReal_one : (1 : UnitRat).toReal = 1 := by simp [toReal_def]

@[simp, grind .] theorem toReal_nonneg (α : UnitRat) : 0 ≤ α.toReal :=
  Rat.cast_nonneg.mpr α.nonneg

@[simp, grind .] theorem toReal_le_one (α : UnitRat) : α.toReal ≤ 1 := by
  simpa [toReal_def] using (Rat.cast_le (K := ℝ)).mpr α.le_one

/-- The real value of any `α : UnitRat` lies in `Set.Icc 0 1`. -/
theorem toReal_mem_Icc (α : UnitRat) : α.toReal ∈ Set.Icc 0 1 :=
  ⟨α.toReal_nonneg, α.toReal_le_one⟩

@[simp, grind =] theorem toReal_le_toReal {α β : UnitRat} : α.toReal ≤ β.toReal ↔ α ≤ β :=
  Rat.cast_le

@[simp, grind =] theorem toReal_lt_toReal {α β : UnitRat} : α.toReal < β.toReal ↔ α < β :=
  Rat.cast_lt

@[simp, grind =] theorem toReal_inj {α β : UnitRat} : α.toReal = β.toReal ↔ α = β :=
  Rat.cast_inj.trans val_inj

/-- Dual rational threshold $1 - \alpha \in [0, 1] \cap \mathbb{Q}$ of `α : UnitRat`. -/
def symm (α : UnitRat) : UnitRat :=
  ⟨1 - α.val, sub_nonneg.mpr α.le_one, sub_le_self 1 α.nonneg⟩

/-- Definitional expansion of `UnitRat.symm`. -/
lemma symm_def (α : UnitRat) :
    α.symm = ⟨1 - α.val, sub_nonneg.mpr α.le_one, sub_le_self 1 α.nonneg⟩ := rfl

@[simp, grind =] theorem symm_val (α : UnitRat) : α.symm.val = 1 - α.val := rfl

@[simp, grind =] theorem symm_symm (α : UnitRat) : α.symm.symm = α := by ext; simp

@[simp, grind =] theorem symm_zero : (0 : UnitRat).symm = 1 := by ext; simp

@[simp, grind =] theorem symm_one : (1 : UnitRat).symm = 0 := by ext; simp

@[simp, grind =] theorem toReal_symm (α : UnitRat) : α.symm.toReal = 1 - α.toReal := by
  simp [toReal_def]

@[simp, grind =] theorem symm_le_symm {α β : UnitRat} : α.symm ≤ β.symm ↔ β ≤ α := by
  rw [← val_le_val, symm_val, symm_val, sub_le_sub_iff_left, val_le_val]

@[simp, grind =] theorem symm_lt_symm {α β : UnitRat} : α.symm < β.symm ↔ β < α := by
  rw [← val_lt_val, symm_val, symm_val, sub_lt_sub_iff_left, val_lt_val]

@[simp, grind =] theorem symm_inj {α β : UnitRat} : α.symm = β.symm ↔ α = β :=
  ⟨fun h ↦ by simpa using congrArg symm h, congrArg symm⟩

end UnitRat

/-! ### Syntax of the Probabilistic and Belief Modal Language $\mathcal{L}_{PR}$ -/

/-- Formulas of the modal language $\mathcal{L}_{PR}$ over an atomic proposition type `At`, with
primitive negation, disjunction, probability threshold operator $B_{\ge \alpha}$, and belief
(lower-probability) threshold operator $\underline{B}_{\ge \alpha}$ for $\alpha \in [0, 1] \cap
\mathbb{Q}$. -/
inductive ProbModalFormula (At : Type u) : Type u
  /-- Atomic proposition $p \in \mathrm{At}$. -/
  | atom (p : At) : ProbModalFormula At
  /-- Classical negation $\neg \varphi$. -/
  | neg (φ : ProbModalFormula At) : ProbModalFormula At
  /-- Classical disjunction $\varphi \lor \psi$. -/
  | or (φ ψ : ProbModalFormula At) : ProbModalFormula At
  /-- Probability threshold modality $B_{\ge \alpha} \varphi$ ("probability at least $\alpha$"). -/
  | probGe (α : UnitRat) (φ : ProbModalFormula At) : ProbModalFormula At
  /-- Belief threshold modality $\underline{B}_{\ge \alpha} \varphi$ ("lower probability at least
  $\alpha$"). -/
  | belGe (α : UnitRat) (φ : ProbModalFormula At) : ProbModalFormula At
  deriving DecidableEq

namespace ProbModalFormula

section Syntax

variable {At : Type u}

/-- Derived conjunction $\varphi \land \psi := \neg (\neg \varphi \lor \neg \psi)$. -/
def and (φ ψ : ProbModalFormula At) : ProbModalFormula At := (φ.neg.or ψ.neg).neg

/-- Definitional expansion of `ProbModalFormula.and`. -/
lemma and_def (φ ψ : ProbModalFormula At) : φ.and ψ = (φ.neg.or ψ.neg).neg := rfl

/-- Derived material implication $\varphi \to \psi := \neg \varphi \lor \psi$. -/
def imp (φ ψ : ProbModalFormula At) : ProbModalFormula At := φ.neg.or ψ

/-- Definitional expansion of `ProbModalFormula.imp`. -/
lemma imp_def (φ ψ : ProbModalFormula At) : φ.imp ψ = φ.neg.or ψ := rfl

/-- Derived biconditional $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to
\varphi)$. -/
def iff (φ ψ : ProbModalFormula At) : ProbModalFormula At := (φ.imp ψ).and (ψ.imp φ)

/-- Definitional expansion of `ProbModalFormula.iff`. -/
lemma iff_def (φ ψ : ProbModalFormula At) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Derived tautology $\top_p := p \lor \neg p$ built from an atomic proposition `p : At`. -/
def top (p : At) : ProbModalFormula At := (atom p).or (atom p).neg

/-- Definitional expansion of `ProbModalFormula.top`. -/
lemma top_def (p : At) : top p = (atom p).or (atom p).neg := rfl

/-- Derived contradiction $\bot_p := p \land \neg p$ built from an atomic proposition `p : At`. -/
def bot (p : At) : ProbModalFormula At := (atom p).and (atom p).neg

/-- Definitional expansion of `ProbModalFormula.bot`. -/
lemma bot_def (p : At) : bot p = (atom p).and (atom p).neg := rfl

/-- Derived upper probability threshold $B_{\le \alpha} \varphi := B_{\ge 1 - \alpha} \neg \varphi$.
-/
def probLe (α : UnitRat) (φ : ProbModalFormula At) : ProbModalFormula At :=
  probGe α.symm φ.neg

/-- Definitional expansion of `ProbModalFormula.probLe`. -/
lemma probLe_def (α : UnitRat) (φ : ProbModalFormula At) :
    probLe α φ = probGe α.symm φ.neg := rfl

/-- Derived exact probability modality $B_{= \alpha} \varphi := B_{\ge \alpha} \varphi \land
B_{\le \alpha} \varphi$. -/
def probEq (α : UnitRat) (φ : ProbModalFormula At) : ProbModalFormula At :=
  (probGe α φ).and (probLe α φ)

/-- Definitional expansion of `ProbModalFormula.probEq`. -/
lemma probEq_def (α : UnitRat) (φ : ProbModalFormula At) :
    probEq α φ = (probGe α φ).and (probLe α φ) := rfl

/-- Derived strict upper probability modality $B_{< \alpha} \varphi := \neg B_{\ge \alpha} \varphi$.
-/
def probLt (α : UnitRat) (φ : ProbModalFormula At) : ProbModalFormula At :=
  (probGe α φ).neg

/-- Definitional expansion of `ProbModalFormula.probLt`. -/
lemma probLt_def (α : UnitRat) (φ : ProbModalFormula At) :
    probLt α φ = (probGe α φ).neg := rfl

/-- Derived strict lower probability modality $B_{> \alpha} \varphi :=
\neg B_{\ge 1 - \alpha} \neg \varphi$. -/
def probGt (α : UnitRat) (φ : ProbModalFormula At) : ProbModalFormula At :=
  (probGe α.symm φ.neg).neg

/-- Definitional expansion of `ProbModalFormula.probGt`. -/
lemma probGt_def (α : UnitRat) (φ : ProbModalFormula At) :
    probGt α φ = (probGe α.symm φ.neg).neg := rfl

/-- Derived syntactic upper belief threshold $\underline{B}_{\le \alpha} \varphi :=
\underline{B}_{\ge 1 - \alpha} \neg \varphi$. -/
def belLe (α : UnitRat) (φ : ProbModalFormula At) : ProbModalFormula At :=
  belGe α.symm φ.neg

/-- Definitional expansion of `ProbModalFormula.belLe`. -/
lemma belLe_def (α : UnitRat) (φ : ProbModalFormula At) :
    belLe α φ = belGe α.symm φ.neg := rfl

/-- Derived syntactic exact belief modality $\underline{B}_{= \alpha} \varphi :=
\underline{B}_{\ge \alpha} \varphi \land \underline{B}_{\le \alpha} \varphi$. -/
def belEq (α : UnitRat) (φ : ProbModalFormula At) : ProbModalFormula At :=
  (belGe α φ).and (belLe α φ)

/-- Definitional expansion of `ProbModalFormula.belEq`. -/
lemma belEq_def (α : UnitRat) (φ : ProbModalFormula At) :
    belEq α φ = (belGe α φ).and (belLe α φ) := rfl

/-- Derived strict upper belief modality $\underline{B}_{< \alpha} \varphi :=
\neg \underline{B}_{\ge \alpha} \varphi$. -/
def belLt (α : UnitRat) (φ : ProbModalFormula At) : ProbModalFormula At :=
  (belGe α φ).neg

/-- Definitional expansion of `ProbModalFormula.belLt`. -/
lemma belLt_def (α : UnitRat) (φ : ProbModalFormula At) :
    belLt α φ = (belGe α φ).neg := rfl

/-- Derived syntactic strict lower belief modality $\underline{B}_{> \alpha} \varphi :=
\neg \underline{B}_{\ge 1 - \alpha} \neg \varphi$. -/
def belGt (α : UnitRat) (φ : ProbModalFormula At) : ProbModalFormula At :=
  (belGe α.symm φ.neg).neg

/-- Definitional expansion of `ProbModalFormula.belGt`. -/
lemma belGt_def (α : UnitRat) (φ : ProbModalFormula At) :
    belGt α φ = (belGe α.symm φ.neg).neg := rfl

end Syntax

end ProbModalFormula

/-! ### Probabilistic Kripke and Belief Neighbourhood Frames and Models -/

/-- A probabilistic Kripke frame over a world type `W`, assigning to each pair of worlds `(w, w')`
a nonnegative transition probability `μ w w'` with `∑' w' : W, μ w w' = 1` at every world `w`. -/
@[ext]
structure ProbKripkeFrame (W : Type w) where
  /-- Transition probability weight `μ w w'` from world `w` to world `w'`. -/
  μ : W → W → ℝ
  /-- Pointwise nonnegativity `0 ≤ μ w w'`. -/
  nonneg : ∀ w w' : W, 0 ≤ μ w w'
  /-- Row-sum normalization `∑' w' : W, μ w w' = 1` for each world `w`. -/
  tsum_eq_one : ∀ w : W, ∑' w' : W, μ w w' = 1

/-- A probabilistic Kripke model $\mathcal{M}^P_K = \langle W, \mu, R, v \rangle$ over atomic
propositions `At` and worlds `W`, consisting of a `ProbKripkeFrame W` (which determines $R$ via
`ProbKripkeFrame.rel`) and an atomic valuation `val : At → Set W`. -/
@[ext]
structure ProbKripkeModel (At : Type u) (W : Type w) where
  /-- Underlying probabilistic Kripke frame on `W`. -/
  frame : ProbKripkeFrame W
  /-- Atomic valuation assigning to each `p : At` the set of worlds satisfying `p`. -/
  val : At → Set W

/-- A belief neighbourhood frame on a world carrier `W`, assigning to each world `w : W` a
Dempster–Shafer belief function `F.b w : Set W → ℝ` on the power-set Boolean algebra `Set W`. -/
@[ext]
structure BeliefNbhdFrame (W : Type w) where
  /-- Pointwise belief valuation `b w X` assigned at world `w` to proposition `X ⊆ W`. -/
  b : W → Set W → ℝ
  /-- For every world `w : W`, `b w` is a Dempster–Shafer belief function on `Set W`. -/
  isBelief : ∀ w : W, MeasureTheory.IsBeliefFunction (b w)

/-- A belief neighbourhood model $\mathcal{M}^B_N = \langle W, b, \{N_{\geqslant \alpha}\}, v
\rangle$ over atomic propositions `At` and worlds `W`, consisting of a `BeliefNbhdFrame W` and an
atomic valuation `val : At → Set W`. -/
@[ext]
structure BeliefNbhdModel (At : Type u) (W : Type w) where
  /-- Underlying belief neighbourhood frame on `W`. -/
  frame : BeliefNbhdFrame W
  /-- Atomic valuation assigning to each `p : At` the set of worlds satisfying `p`. -/
  val : At → Set W

end Papers.arxiv_2404_15461
