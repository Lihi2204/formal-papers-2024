module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shay Allen Logan, Blane Worley,
   "Hyperformalism for Bunched Natural Deduction Systems", arXiv:2409.10418,
   https://arxiv.org/abs/2409.10418, DOI: https://doi.org/10.1007/s10992-025-09802-w. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Image
public import Papers.arxiv_2409_10418.Logics

/-!
# Depth Substitutions, Context Action, and Natural Deduction Hyperformalism

Depth substitutions on $\mathcal{L}$, $\mathcal{L}^-$, and $\mathcal{B}$, shifted depth
substitutions, equivalence of weak and strong depth invariance, the one-hole context substitution
lemma, closure of $\mathbf{hB}$ and $\mathbf{hDR}^-$ under depth substitutions (with a refutation
for $\mathbf{hDR}$), and the action of depth substitutions on $\mathbf{B}$-derivations
($\mathbf{Bd}$), $\mathbf{B}$-derivable rules ($\mathbf{Bdr}$), and provable consecutions of
$\mathbf{B}$ from Sections 2 and 3 of Shay Allen Logan and Blaine Worley, *Hyperformalism for
Bunched Natural Deduction Systems* (`arXiv:2409.10418`).

## Main declarations

* `Papers.arxiv_2409_10418.DepthSubst`, `Papers.arxiv_2409_10418.DepthSubstMinus`,
  `Papers.arxiv_2409_10418.DepthSubstMinus.toDepthSubst`,
  `Papers.arxiv_2409_10418.DepthSubst.applyFormula`,
  `Papers.arxiv_2409_10418.DepthSubst.applyBunch`,
  `Papers.arxiv_2409_10418.DepthSubstMinus.apply`,
  `Papers.arxiv_2409_10418.DepthSubst.occursVar_applyBunch_iff_of_atomic`,
  `Papers.arxiv_2409_10418.DepthSubstMinus.occursVar_apply_iff_of_atomic`: depth substitutions
  and atomic occurrence-depth correspondences.
* `Papers.arxiv_2409_10418.IsWeaklyDepthInvariant`,
  `Papers.arxiv_2409_10418.IsStronglyDepthInvariant`,
  `Papers.arxiv_2409_10418.IsWeaklyDepthInvariantMinus`,
  `Papers.arxiv_2409_10418.IsStronglyDepthInvariantMinus`,
  `Papers.arxiv_2409_10418.DepthSubst.shift`, `Papers.arxiv_2409_10418.DepthSubstMinus.shift`,
  `Papers.arxiv_2409_10418.isWeaklyDepthInvariant_iff_isStronglyDepthInvariant`,
  `Papers.arxiv_2409_10418.isWeaklyDepthInvariantMinus_iff_isStronglyDepthInvariantMinus`:
  weak/strong depth invariance and shifted depth substitutions.
* `Papers.arxiv_2409_10418.DepthSubst.applyFormulaCtx`,
  `Papers.arxiv_2409_10418.DepthSubst.applyBunchCtx`,
  `Papers.arxiv_2409_10418.DepthSubst.applySubexprCtx`,
  `Papers.arxiv_2409_10418.DepthSubst.applyFormula_fill`,
  `Papers.arxiv_2409_10418.DepthSubst.applyBunch_fill`,
  `Papers.arxiv_2409_10418.DepthSubst.applyBunch_fill_formulaCtx`,
  `Papers.arxiv_2409_10418.DepthSubst.applyBunch_fillFormula_subexprCtx`: context substitution
  lemmas.
* `Papers.arxiv_2409_10418.HB.apply_depthSubst`,
  `Papers.arxiv_2409_10418.HDRMinus.apply_depthSubst`,
  `Papers.arxiv_2409_10418.isStronglyDepthInvariantMinus_hdrMinus`,
  `Papers.arxiv_2409_10418.isWeaklyDepthInvariantMinus_hdrMinus`,
  `Papers.arxiv_2409_10418.not_isWeaklyDepthInvariantMinus_hdr`: depth-substitution closure of
  $\mathbf{hB}$ and $\mathbf{hDR}^-$, and counterexample for $\mathbf{hDR}$.
* `Papers.arxiv_2409_10418.DepthSubst.applyConsecution`,
  `Papers.arxiv_2409_10418.DepthSubst.applyPseudoderiv`,
  `Papers.arxiv_2409_10418.IsBDeriv.apply_depthSubst`,
  `Papers.arxiv_2409_10418.exists_multiple_bunchCtx_cut_depths`,
  `Papers.arxiv_2409_10418.not_forall_exists_single_shift_bDerivableRule`,
  `Papers.arxiv_2409_10418.bDerivableRule_depthSubst_finset`,
  `Papers.arxiv_2409_10418.bDerivableRule_depthSubst_of_openLeafList`,
  `Papers.arxiv_2409_10418.BProvable.apply_depthSubst`,
  `Papers.arxiv_2409_10418.BProves.apply_depthSubst`,
  `Papers.arxiv_2409_10418.bProvesImpBunchSet`,
  `Papers.arxiv_2409_10418.isStronglyDepthInvariant_bProvesImpBunchSet`,
  `Papers.arxiv_2409_10418.isWeaklyDepthInvariant_bProvesImpBunchSet`: action of depth
  substitutions on $\mathbf{Bd}$, $\mathbf{Bdr}$, and $\mathbf{B}$, plus concrete bunch-set
  invariance witnesses.

## Source correspondence

* `main4.tex`, Section 2 (`lines 328–395`): `DepthSubst`, `DepthSubstMinus`,
  `DepthSubstMinus.toDepthSubst`,
  `DepthSubst.applyFormula`, `DepthSubst.applyBunch`, `DepthSubstMinus.apply`,
  `DepthSubst.occursVar_applyBunch_iff_of_atomic`,
  `DepthSubstMinus.occursVar_apply_iff_of_atomic`, `IsWeaklyDepthInvariant`,
  `IsStronglyDepthInvariant`, `IsWeaklyDepthInvariantMinus`, `IsStronglyDepthInvariantMinus`,
  `DepthSubst.shift`, `DepthSubstMinus.shift`, `DepthSubst.applyBunch_shift`,
  `isWeaklyDepthInvariant_iff_isStronglyDepthInvariant`, `DepthSubst.applyFormula_fill`,
  `DepthSubst.applyBunch_fill`, `DepthSubst.applyBunch_fill_formulaCtx`,
  `HDRMinus.apply_depthSubst`, `not_isWeaklyDepthInvariantMinus_hdr`,
  `isStronglyDepthInvariant_bProvesImpBunchSet`, `isWeaklyDepthInvariant_bProvesImpBunchSet`.
* `main4.tex`, Section 3 (`lines 449–512`, Footnote 2): `DepthSubst.applyConsecution`,
  `DepthSubst.applyPseudoderiv`, `DepthSubst.root_applyPseudoderiv`,
  `DepthSubst.exists_openLeafList_applyPseudoderiv`, `IsBDeriv.apply_depthSubst`,
  `exists_multiple_bunchCtx_cut_depths`, `not_forall_exists_single_shift_bDerivableRule`,
  `bDerivableRule_depthSubst_finset`, `bDerivableRule_depthSubst_of_openLeafList`,
  `BProvable.apply_depthSubst`, `BProves.apply_depthSubst`.

## Formalization notes

* **Section 3, Corollary `\label{cor:dep_der_rules}` (`main4.tex`,
  lines 502–507)**: The displayed statement writes one shift $n_i \in \mathbb{Z}$ per premise in
  $\{X_i \vdash A_i\}_{i=1}^m$, whereas a single premise in $\Gamma$ can label multiple open leaves
  of $T \in \mathbf{Bd}$ at distinct depths; for
  $\langle \{p_1 \vdash p_2\} \mid p_1 ; p_1 \vdash p_2 \circ p_2 \rangle \in \mathbf{Bdr}$ via
  $(\circ\mathrm{I})$, no single $n_1 \in \mathbb{Z}$ works under a depth substitution separating
  depths $-1$ and $0$
  (`Papers.arxiv_2409_10418.not_forall_exists_single_shift_bDerivableRule`). Indexing shifts
  over open-leaf occurrences of $T$ or over a finite subset of $\Gamma \times \mathbb{Z}$ matches
  the proof via $d^n(T)$ unconditionally in Lean under standard Lean axioms
  (`Papers.arxiv_2409_10418.bDerivableRule_depthSubst_finset`,
  `Papers.arxiv_2409_10418.bDerivableRule_depthSubst_of_openLeafList`).
* **Section 3, Footnote 2 (`main4.tex`, line 450)**: When a
  context-eliminating rule replaces an expression by an identical bunch (e.g. $X = A$ in `[Cut]` on
  $A ; A \vdash B$), multiple `BunchCtx` witnesses at distinct hole depths (`-1` vs `0`) satisfy
  `IsValidBRuleInstance` (`exists_multiple_bunchCtx_cut_depths`), while any chosen valid witness
  preserves `IsBDeriv` (`IsBDeriv.apply_depthSubst`).
-/

@[expose] public section

namespace Papers.arxiv_2409_10418

/-! ### Section 2: Depth Substitutions on $\mathcal{L}$, $\mathcal{B}$, and $\mathcal{L}^-$ -/

/-- A depth substitution $d : \mathbb{Z} \times \mathsf{At} \to \mathcal{L}$. -/
abbrev DepthSubst : Type := ℤ → Atom → Formula
/-- A fusion-free depth substitution $d : \mathbb{Z} \times \mathsf{At} \to \mathcal{L}^-$. -/
abbrev DepthSubstMinus : Type := ℤ → Atom → FormulaMinus

/-- Coercion of a fusion-free depth substitution to `DepthSubst` via `FormulaMinus.toFormula`. -/
def DepthSubstMinus.toDepthSubst (d : DepthSubstMinus) : DepthSubst := fun n p ↦ (d n p).toFormula
theorem DepthSubstMinus.toDepthSubst_def (d : DepthSubstMinus) :
    d.toDepthSubst = fun n p ↦ (d n p).toFormula := rfl
@[simp, grind =] theorem DepthSubstMinus.toDepthSubst_apply (d : DepthSubstMinus) (n : ℤ)
    (p : Atom) : d.toDepthSubst n p = (d n p).toFormula := rfl

namespace DepthSubst

/-- Recursive action $d^n(A)$ of `d : DepthSubst` at integer depth `n` on $A \in \mathcal{L}$. -/
def applyFormula (d : DepthSubst) (n : ℤ) : Formula → Formula
  | .atom p => d n p | .neg A => .neg (d.applyFormula n A)
  | .conj A B => .conj (d.applyFormula n A) (d.applyFormula n B)
  | .disj A B => .disj (d.applyFormula n A) (d.applyFormula n B)
  | .imp A B => .imp (d.applyFormula (n + 1) A) (d.applyFormula (n + 1) B)
  | .fusion A B => .fusion (d.applyFormula (n - 1) A) (d.applyFormula n B)

theorem applyFormula_def (d : DepthSubst) (n : ℤ) (A : Formula) :
    d.applyFormula n A = match A with
      | .atom p => d n p | .neg B => .neg (d.applyFormula n B)
      | .conj B C => .conj (d.applyFormula n B) (d.applyFormula n C)
      | .disj B C => .disj (d.applyFormula n B) (d.applyFormula n C)
      | .imp B C => .imp (d.applyFormula (n + 1) B) (d.applyFormula (n + 1) C)
      | .fusion B C => .fusion (d.applyFormula (n - 1) B) (d.applyFormula n C) := by cases A <;> rfl

section
variable (d : DepthSubst) (n : ℤ) (p : Atom) (A B : Formula)
@[simp, grind =] theorem applyFormula_atom : d.applyFormula n (.atom p) = d n p := rfl
@[simp, grind =] theorem applyFormula_neg :
    d.applyFormula n (.neg A) = .neg (d.applyFormula n A) := rfl
@[simp, grind =] theorem applyFormula_conj :
    d.applyFormula n (.conj A B) = .conj (d.applyFormula n A) (d.applyFormula n B) := rfl
@[simp, grind =] theorem applyFormula_disj :
    d.applyFormula n (.disj A B) = .disj (d.applyFormula n A) (d.applyFormula n B) := rfl
@[simp, grind =] theorem applyFormula_imp :
    d.applyFormula n (.imp A B) = .imp (d.applyFormula (n + 1) A) (d.applyFormula (n + 1) B) := rfl
@[simp, grind =] theorem applyFormula_fusion :
    d.applyFormula n (.fusion A B) = .fusion (d.applyFormula (n - 1) A) (d.applyFormula n B) := rfl
end

/-- Recursive action $d^n(X)$ of `d : DepthSubst` at integer depth `n` on $X \in \mathcal{B}$. -/
def applyBunch (d : DepthSubst) (n : ℤ) : Bunch → Bunch
  | .atomic A => .atomic (d.applyFormula n A)
  | .comma X Y => .comma (d.applyBunch n X) (d.applyBunch n Y)
  | .semi X Y => .semi (d.applyBunch (n - 1) X) (d.applyBunch n Y)

theorem applyBunch_def (d : DepthSubst) (n : ℤ) (X : Bunch) :
    d.applyBunch n X = match X with
      | .atomic A => .atomic (d.applyFormula n A)
      | .comma Y Z => .comma (d.applyBunch n Y) (d.applyBunch n Z)
      | .semi Y Z => .semi (d.applyBunch (n - 1) Y) (d.applyBunch n Z) := by cases X <;> rfl

section
variable (d : DepthSubst) (n : ℤ) (A : Formula) (X Y : Bunch)
@[simp, grind =] theorem applyBunch_atomic :
    d.applyBunch n (.atomic A) = .atomic (d.applyFormula n A) := rfl
@[simp, grind =] theorem applyBunch_comma :
    d.applyBunch n (.comma X Y) = .comma (d.applyBunch n X) (d.applyBunch n Y) := rfl
@[simp, grind =] theorem applyBunch_semi :
    d.applyBunch n (.semi X Y) = .semi (d.applyBunch (n - 1) X) (d.applyBunch n Y) := rfl
end

end DepthSubst

namespace DepthSubstMinus

/-- Recursive action $d^n(A)$ of `d : DepthSubstMinus` at depth `n` on $A \in \mathcal{L}^-$. -/
def apply (d : DepthSubstMinus) (n : ℤ) : FormulaMinus → FormulaMinus
  | .atom p => d n p | .neg A => .neg (d.apply n A)
  | .conj A B => .conj (d.apply n A) (d.apply n B)
  | .disj A B => .disj (d.apply n A) (d.apply n B)
  | .imp A B => .imp (d.apply (n + 1) A) (d.apply (n + 1) B)

theorem apply_def (d : DepthSubstMinus) (n : ℤ) (A : FormulaMinus) :
    d.apply n A = match A with
      | .atom p => d n p | .neg B => .neg (d.apply n B)
      | .conj B C => .conj (d.apply n B) (d.apply n C)
      | .disj B C => .disj (d.apply n B) (d.apply n C)
      | .imp B C => .imp (d.apply (n + 1) B) (d.apply (n + 1) C) := by cases A <;> rfl

section
variable (d : DepthSubstMinus) (n : ℤ) (p : Atom) (A B : FormulaMinus)
@[simp, grind =] theorem apply_atom : d.apply n (.atom p) = d n p := rfl
@[simp, grind =] theorem apply_neg : d.apply n (.neg A) = .neg (d.apply n A) := rfl
@[simp, grind =] theorem apply_conj :
    d.apply n (.conj A B) = .conj (d.apply n A) (d.apply n B) := rfl
@[simp, grind =] theorem apply_disj :
    d.apply n (.disj A B) = .disj (d.apply n A) (d.apply n B) := rfl
@[simp, grind =] theorem apply_imp :
    d.apply n (.imp A B) = .imp (d.apply (n + 1) A) (d.apply (n + 1) B) := rfl
end

/-- Compatibility of `DepthSubstMinus.apply` with `FormulaMinus.toFormula`. -/
@[simp, grind =] theorem toFormula_apply (d : DepthSubstMinus) (n : ℤ) (A : FormulaMinus) :
    (d.apply n A).toFormula = d.toDepthSubst.applyFormula n A.toFormula := by
  induction A generalizing n <;> simp [*]

end DepthSubstMinus

/-! ### Weak Invariance, Strong Invariance, and Shifted Depth Substitutions -/

/-- Weak invariance of $\Gamma \subseteq \mathcal{B}$ under depth substitutions at depth `0`. -/
def IsWeaklyDepthInvariant (Γ : Set Bunch) : Prop :=
  ∀ (d : DepthSubst) {X : Bunch}, X ∈ Γ → d.applyBunch 0 X ∈ Γ
theorem isWeaklyDepthInvariant_def (Γ : Set Bunch) :
    IsWeaklyDepthInvariant Γ ↔ ∀ (d : DepthSubst) {X : Bunch}, X ∈ Γ → d.applyBunch 0 X ∈ Γ :=
  Iff.rfl

/-- Strong invariance of $\Gamma \subseteq \mathcal{B}$ under depth substitutions at all depths. -/
def IsStronglyDepthInvariant (Γ : Set Bunch) : Prop :=
  ∀ (d : DepthSubst) (n : ℤ) {X : Bunch}, X ∈ Γ → d.applyBunch n X ∈ Γ
theorem isStronglyDepthInvariant_def (Γ : Set Bunch) :
    IsStronglyDepthInvariant Γ ↔
      ∀ (d : DepthSubst) (n : ℤ) {X : Bunch}, X ∈ Γ → d.applyBunch n X ∈ Γ := Iff.rfl

/-- Weak invariance of $\Gamma \subseteq \mathcal{L}^-$ under fusion-free depth substitutions. -/
def IsWeaklyDepthInvariantMinus (Γ : Set FormulaMinus) : Prop :=
  ∀ (d : DepthSubstMinus) {A : FormulaMinus}, A ∈ Γ → d.apply 0 A ∈ Γ
theorem isWeaklyDepthInvariantMinus_def (Γ : Set FormulaMinus) :
    IsWeaklyDepthInvariantMinus Γ ↔
      ∀ (d : DepthSubstMinus) {A : FormulaMinus}, A ∈ Γ → d.apply 0 A ∈ Γ := Iff.rfl

/-- Strong invariance of $\Gamma \subseteq \mathcal{L}^-$ under fusion-free depth substitutions. -/
def IsStronglyDepthInvariantMinus (Γ : Set FormulaMinus) : Prop :=
  ∀ (d : DepthSubstMinus) (n : ℤ) {A : FormulaMinus}, A ∈ Γ → d.apply n A ∈ Γ
theorem isStronglyDepthInvariantMinus_def (Γ : Set FormulaMinus) :
    IsStronglyDepthInvariantMinus Γ ↔
      ∀ (d : DepthSubstMinus) (n : ℤ) {A : FormulaMinus}, A ∈ Γ → d.apply n A ∈ Γ := Iff.rfl

/-- Shifted depth substitution $d_x$ defined by $d_x^n(p) = d^{n + x}(p)$. -/
def DepthSubst.shift (d : DepthSubst) (x : ℤ) : DepthSubst := fun n p ↦ d (n + x) p
theorem DepthSubst.shift_def (d : DepthSubst) (x : ℤ) : d.shift x = fun n p ↦ d (n + x) p := rfl
@[simp, grind =] theorem DepthSubst.shift_apply (d : DepthSubst) (x n : ℤ) (p : Atom) :
    d.shift x n p = d (n + x) p := rfl

/-- Shifted fusion-free depth substitution $d_x$ defined by $d_x^n(p) = d^{n + x}(p)$. -/
def DepthSubstMinus.shift (d : DepthSubstMinus) (x : ℤ) : DepthSubstMinus := fun n p ↦ d (n + x) p
theorem DepthSubstMinus.shift_def (d : DepthSubstMinus) (x : ℤ) :
    d.shift x = fun n p ↦ d (n + x) p := rfl
@[simp, grind =] theorem DepthSubstMinus.shift_apply (d : DepthSubstMinus) (x n : ℤ) (p : Atom) :
    d.shift x n p = d (n + x) p := rfl
@[simp, grind =] theorem DepthSubstMinus.toDepthSubst_shift (d : DepthSubstMinus) (x : ℤ) :
    (d.shift x).toDepthSubst = d.toDepthSubst.shift x := rfl

/-- Applying $d_x$ at depth `n` to $A \in \mathcal{L}$ equals applying `d` at depth `n + x`. -/
@[simp, grind =] theorem DepthSubst.applyFormula_shift (d : DepthSubst) (x n : ℤ) (A : Formula) :
    (d.shift x).applyFormula n A = d.applyFormula (n + x) A := by
  induction A generalizing n with
  | atom _ => rfl | neg _ ih => simp [ih] | conj _ _ ihA ihB | disj _ _ ihA ihB => simp [ihA, ihB]
  | imp _ _ ihA ihB => simp only [applyFormula_imp, ihA, ihB, show n + 1 + x = n + x + 1 by omega]
  | fusion _ _ ihA ihB =>
    simp only [applyFormula_fusion, ihA, ihB, show n - 1 + x = n + x - 1 by omega]

/-- Applying $d_x$ at depth `n` to $X \in \mathcal{B}$ equals applying `d` at depth `n + x`. -/
@[simp, grind =] theorem DepthSubst.applyBunch_shift (d : DepthSubst) (x n : ℤ) (X : Bunch) :
    (d.shift x).applyBunch n X = d.applyBunch (n + x) X := by
  induction X generalizing n with
  | atomic _ => simp | comma _ _ ihX ihY => simp [ihX, ihY]
  | semi _ _ ihX ihY => simp only [applyBunch_semi, ihX, ihY, show n - 1 + x = n + x - 1 by omega]

/-- Applying $d_x$ at depth `n` to $A \in \mathcal{L}^-$ equals applying `d` at depth `n + x`. -/
@[simp, grind =] theorem DepthSubstMinus.apply_shift (d : DepthSubstMinus) (x n : ℤ)
    (A : FormulaMinus) : (d.shift x).apply n A = d.apply (n + x) A := by
  apply FormulaMinus.toFormula_injective
  simp

/-- Equivalence of weak and strong depth-substitution invariance on $\mathcal{B}$. -/
theorem isWeaklyDepthInvariant_iff_isStronglyDepthInvariant {Γ : Set Bunch} :
    IsWeaklyDepthInvariant Γ ↔ IsStronglyDepthInvariant Γ :=
  ⟨fun h d n _ hX ↦ by simpa using h (d.shift n) hX, fun h d _ hX ↦ h d 0 hX⟩

/-- Equivalence of weak and strong depth-substitution invariance on $\mathcal{L}^-$. -/
theorem isWeaklyDepthInvariantMinus_iff_isStronglyDepthInvariantMinus {Γ : Set FormulaMinus} :
    IsWeaklyDepthInvariantMinus Γ ↔ IsStronglyDepthInvariantMinus Γ :=
  ⟨fun h d n _ hA ↦ by simpa using h (d.shift n) hA, fun h d _ hA ↦ h d 0 hA⟩

/-! ### Context Action, Context Filling Lemma, and Occurrence-Depth Correspondence -/

namespace DepthSubst

/-- Action of `d : DepthSubst` at depth `n` on a one-hole formula context `C`. -/
def applyFormulaCtx (d : DepthSubst) (n : ℤ) : FormulaCtx → FormulaCtx
  | .hole => .hole | .neg C => .neg (d.applyFormulaCtx n C)
  | .conjLeft C B => .conjLeft (d.applyFormulaCtx n C) (d.applyFormula n B)
  | .conjRight A C => .conjRight (d.applyFormula n A) (d.applyFormulaCtx n C)
  | .disjLeft C B => .disjLeft (d.applyFormulaCtx n C) (d.applyFormula n B)
  | .disjRight A C => .disjRight (d.applyFormula n A) (d.applyFormulaCtx n C)
  | .impLeft C B => .impLeft (d.applyFormulaCtx (n + 1) C) (d.applyFormula (n + 1) B)
  | .impRight A C => .impRight (d.applyFormula (n + 1) A) (d.applyFormulaCtx (n + 1) C)
  | .fusionLeft C B => .fusionLeft (d.applyFormulaCtx (n - 1) C) (d.applyFormula n B)
  | .fusionRight A C => .fusionRight (d.applyFormula (n - 1) A) (d.applyFormulaCtx n C)

theorem applyFormulaCtx_def (d : DepthSubst) (n : ℤ) (C : FormulaCtx) :
    d.applyFormulaCtx n C = match C with
      | .hole => .hole | .neg D => .neg (d.applyFormulaCtx n D)
      | .conjLeft D B => .conjLeft (d.applyFormulaCtx n D) (d.applyFormula n B)
      | .conjRight A D => .conjRight (d.applyFormula n A) (d.applyFormulaCtx n D)
      | .disjLeft D B => .disjLeft (d.applyFormulaCtx n D) (d.applyFormula n B)
      | .disjRight A D => .disjRight (d.applyFormula n A) (d.applyFormulaCtx n D)
      | .impLeft D B => .impLeft (d.applyFormulaCtx (n + 1) D) (d.applyFormula (n + 1) B)
      | .impRight A D => .impRight (d.applyFormula (n + 1) A) (d.applyFormulaCtx (n + 1) D)
      | .fusionLeft D B => .fusionLeft (d.applyFormulaCtx (n - 1) D) (d.applyFormula n B)
      | .fusionRight A D => .fusionRight (d.applyFormula (n - 1) A) (d.applyFormulaCtx n D) := by
  cases C <;> rfl

section
variable (d : DepthSubst) (n : ℤ) (C : FormulaCtx) (A B : Formula)
@[simp, grind =] theorem applyFormulaCtx_hole : d.applyFormulaCtx n .hole = .hole := rfl
@[simp, grind =] theorem applyFormulaCtx_neg :
    d.applyFormulaCtx n (.neg C) = .neg (d.applyFormulaCtx n C) := rfl
@[simp, grind =] theorem applyFormulaCtx_conjLeft :
    d.applyFormulaCtx n (.conjLeft C B) = .conjLeft (d.applyFormulaCtx n C) (d.applyFormula n B) :=
  rfl
@[simp, grind =] theorem applyFormulaCtx_conjRight :
    d.applyFormulaCtx n (.conjRight A C) =
      .conjRight (d.applyFormula n A) (d.applyFormulaCtx n C) := rfl
@[simp, grind =] theorem applyFormulaCtx_disjLeft :
    d.applyFormulaCtx n (.disjLeft C B) = .disjLeft (d.applyFormulaCtx n C) (d.applyFormula n B) :=
  rfl
@[simp, grind =] theorem applyFormulaCtx_disjRight :
    d.applyFormulaCtx n (.disjRight A C) =
      .disjRight (d.applyFormula n A) (d.applyFormulaCtx n C) := rfl
@[simp, grind =] theorem applyFormulaCtx_impLeft :
    d.applyFormulaCtx n (.impLeft C B) =
      .impLeft (d.applyFormulaCtx (n + 1) C) (d.applyFormula (n + 1) B) := rfl
@[simp, grind =] theorem applyFormulaCtx_impRight :
    d.applyFormulaCtx n (.impRight A C) =
      .impRight (d.applyFormula (n + 1) A) (d.applyFormulaCtx (n + 1) C) := rfl
@[simp, grind =] theorem applyFormulaCtx_fusionLeft :
    d.applyFormulaCtx n (.fusionLeft C B) =
      .fusionLeft (d.applyFormulaCtx (n - 1) C) (d.applyFormula n B) := rfl
@[simp, grind =] theorem applyFormulaCtx_fusionRight :
    d.applyFormulaCtx n (.fusionRight A C) =
      .fusionRight (d.applyFormula (n - 1) A) (d.applyFormulaCtx n C) := rfl
@[simp, grind =] theorem holeDepth_applyFormulaCtx :
    (d.applyFormulaCtx n C).holeDepth = C.holeDepth := by induction C generalizing n <;> simp [*]
end

/-- Action of `d : DepthSubst` at depth `n` on a one-hole bunch context `Y`. -/
def applyBunchCtx (d : DepthSubst) (n : ℤ) : BunchCtx → BunchCtx
  | .hole => .hole
  | .commaLeft C Y => .commaLeft (d.applyBunchCtx n C) (d.applyBunch n Y)
  | .commaRight X C => .commaRight (d.applyBunch n X) (d.applyBunchCtx n C)
  | .semiLeft C Y => .semiLeft (d.applyBunchCtx (n - 1) C) (d.applyBunch n Y)
  | .semiRight X C => .semiRight (d.applyBunch (n - 1) X) (d.applyBunchCtx n C)

theorem applyBunchCtx_def (d : DepthSubst) (n : ℤ) (Y : BunchCtx) :
    d.applyBunchCtx n Y = match Y with
      | .hole => .hole
      | .commaLeft C Z => .commaLeft (d.applyBunchCtx n C) (d.applyBunch n Z)
      | .commaRight X C => .commaRight (d.applyBunch n X) (d.applyBunchCtx n C)
      | .semiLeft C Z => .semiLeft (d.applyBunchCtx (n - 1) C) (d.applyBunch n Z)
      | .semiRight X C => .semiRight (d.applyBunch (n - 1) X) (d.applyBunchCtx n C) := by
  cases Y <;> rfl

section
variable (d : DepthSubst) (n : ℤ) (C : BunchCtx) (X Y : Bunch)
@[simp, grind =] theorem applyBunchCtx_hole : d.applyBunchCtx n .hole = .hole := rfl
@[simp, grind =] theorem applyBunchCtx_commaLeft :
    d.applyBunchCtx n (.commaLeft C Y) = .commaLeft (d.applyBunchCtx n C) (d.applyBunch n Y) := rfl
@[simp, grind =] theorem applyBunchCtx_commaRight :
    d.applyBunchCtx n (.commaRight X C) = .commaRight (d.applyBunch n X) (d.applyBunchCtx n C) :=
  rfl
@[simp, grind =] theorem applyBunchCtx_semiLeft :
    d.applyBunchCtx n (.semiLeft C Y) =
      .semiLeft (d.applyBunchCtx (n - 1) C) (d.applyBunch n Y) := rfl
@[simp, grind =] theorem applyBunchCtx_semiRight :
    d.applyBunchCtx n (.semiRight X C) =
      .semiRight (d.applyBunch (n - 1) X) (d.applyBunchCtx n C) := rfl
@[simp, grind =] theorem holeDepth_applyBunchCtx :
    (d.applyBunchCtx n C).holeDepth = C.holeDepth := by induction C generalizing n <;> simp [*]
end

/-- Context lemma for `FormulaCtx`: `d` at depth `n` transforms `C` at `n` and `A` at
`n + C.holeDepth`. -/
theorem applyFormula_fill (d : DepthSubst) (n : ℤ) (C : FormulaCtx) (A : Formula) :
    d.applyFormula n (C.fill A) =
      (d.applyFormulaCtx n C).fill (d.applyFormula (n + C.holeDepth) A) := by
  induction C generalizing n with
  | hole => simp
  | neg _ ih | conjLeft _ _ ih | conjRight _ _ ih | disjLeft _ _ ih | disjRight _ _ ih
  | fusionRight _ _ ih => simp [ih]
  | impLeft C _ ih =>
    simp only [FormulaCtx.fill_impLeft, applyFormula_imp, ih, applyFormulaCtx_impLeft,
      FormulaCtx.holeDepth_impLeft, show n + 1 + C.holeDepth = n + (C.holeDepth + 1) by omega]
  | impRight _ C ih =>
    simp only [FormulaCtx.fill_impRight, applyFormula_imp, ih, applyFormulaCtx_impRight,
      FormulaCtx.holeDepth_impRight, show n + 1 + C.holeDepth = n + (C.holeDepth + 1) by omega]
  | fusionLeft C _ ih =>
    simp only [FormulaCtx.fill_fusionLeft, applyFormula_fusion, ih, applyFormulaCtx_fusionLeft,
      FormulaCtx.holeDepth_fusionLeft, show n - 1 + C.holeDepth = n + (C.holeDepth - 1) by omega]

/-- Context lemma for `BunchCtx`: `d` at depth `n` transforms `Y` at `n` and `X` at
`n + Y.holeDepth`. -/
theorem applyBunch_fill (d : DepthSubst) (n : ℤ) (Y : BunchCtx) (X : Bunch) :
    d.applyBunch n (Y.fill X) = (d.applyBunchCtx n Y).fill (d.applyBunch (n + Y.holeDepth) X) := by
  induction Y generalizing n with
  | hole => simp | commaLeft _ _ ih | commaRight _ _ ih | semiRight _ _ ih => simp [ih]
  | semiLeft C _ ih =>
    simp only [BunchCtx.fill_semiLeft, applyBunch_semi, ih, applyBunchCtx_semiLeft,
      BunchCtx.holeDepth_semiLeft, show n - 1 + C.holeDepth = n + (C.holeDepth - 1) by omega]

/-- Composite context lemma for highlighted `Y.fill (.atomic (C.fill A))` at depth
`n + (Y.holeDepth + C.holeDepth)`. -/
theorem applyBunch_fill_formulaCtx (d : DepthSubst) (n : ℤ) (Y : BunchCtx) (C : FormulaCtx)
    (A : Formula) :
    d.applyBunch n (Y.fill (.atomic (C.fill A))) =
      (d.applyBunchCtx n Y).fill (.atomic ((d.applyFormulaCtx (n + Y.holeDepth) C).fill
        (d.applyFormula (n + (Y.holeDepth + C.holeDepth)) A))) := by
  rw [applyBunch_fill, applyBunch_atomic, applyFormula_fill, add_assoc]


/-- Action of `d : DepthSubst` at depth `n` on a general subexpression context `S : SubexprCtx`. -/
def applySubexprCtx (d : DepthSubst) (n : ℤ) : SubexprCtx → SubexprCtx
  | .bunchHole B => .bunchHole (d.applyBunchCtx n B)
  | .formulaHole B F => .formulaHole (d.applyBunchCtx n B) (d.applyFormulaCtx (n + B.holeDepth) F)
theorem applySubexprCtx_def (d : DepthSubst) (n : ℤ) (S : SubexprCtx) :
    d.applySubexprCtx n S = match S with
      | .bunchHole B => .bunchHole (d.applyBunchCtx n B)
      | .formulaHole B F =>
          .formulaHole (d.applyBunchCtx n B) (d.applyFormulaCtx (n + B.holeDepth) F) := by
  cases S <;> rfl
@[simp, grind =] theorem applySubexprCtx_bunchHole (d : DepthSubst) (n : ℤ) (B : BunchCtx) :
    d.applySubexprCtx n (.bunchHole B) = .bunchHole (d.applyBunchCtx n B) := rfl
@[simp, grind =] theorem applySubexprCtx_formulaHole (d : DepthSubst) (n : ℤ) (B : BunchCtx)
    (F : FormulaCtx) : d.applySubexprCtx n (.formulaHole B F) =
      .formulaHole (d.applyBunchCtx n B) (d.applyFormulaCtx (n + B.holeDepth) F) := rfl
@[simp, grind =] theorem depth_applySubexprCtx (d : DepthSubst) (n : ℤ) (S : SubexprCtx) :
    (d.applySubexprCtx n S).depth = S.depth := by cases S <;> simp

/-- Unified `SubexprCtx` context lemma at depth `n + S.depth`. -/
theorem applyBunch_fillFormula_subexprCtx (d : DepthSubst) (n : ℤ) (S : SubexprCtx) (A : Formula) :
    d.applyBunch n (S.fillFormula A) =
      (d.applySubexprCtx n S).fillFormula (d.applyFormula (n + S.depth) A) := by
  cases S with
  | bunchHole B => simp [applyBunch_fill] | formulaHole B F => simp [applyBunch_fill_formulaCtx]

private lemma occursVar_fill_formulaCtx {C : FormulaCtx} {D : Formula} {q : Atom}
    (h : D.OccursVar q) : (C.fill D).OccursVar q := by induction C <;> simp [*]
private lemma occursVar_fill_bunchCtx {B : BunchCtx} {Z : Bunch} {q : Atom}
    (h : Z.OccursVar q) : (B.fill Z).OccursVar q := by induction B <;> simp [*]

private lemma exists_atom_ctx_step {A : Formula} {P : Atom → ℤ → Prop} (G : FormulaCtx)
    {p : Atom} {c : ℤ} (hp : Formula.OccursAtDepth (.atom p) c A) (hP : P p (c + G.holeDepth)) :
    ∃ p' c', Formula.OccursAtDepth (.atom p') c' (G.fill A) ∧ P p' c' := by
  rcases Formula.occursAtDepth_iff_ctx.1 hp with ⟨F, rfl, rfl⟩
  exact ⟨p, G.holeDepth + F.holeDepth,
    Formula.occursAtDepth_iff_ctx.2 ⟨G.comp F, by simp, by simp⟩, by simpa [add_comm] using hP⟩

/-- Variable-occurrence characterization for `DepthSubst.applyFormula`. -/
theorem occursVar_applyFormula_iff (d : DepthSubst) (n : ℤ) (A : Formula) (q : Atom) :
    (d.applyFormula n A).OccursVar q ↔
      ∃ (p : Atom) (c : ℤ), Formula.OccursAtDepth (.atom p) c A ∧ (d (n + c) p).OccursVar q := by
  refine ⟨?_, fun ⟨p, c, hp, hq⟩ ↦ ?_⟩
  · induction A generalizing n with
    | atom p =>
      exact fun h ↦ ⟨p, 0, Formula.occursAtDepth_iff_ctx.2 ⟨.hole, rfl, rfl⟩, by simpa using h⟩
    | neg _ ih =>
      intro h
      rcases ih n (by simpa using h) with ⟨p, c, hp, hq⟩
      exact exists_atom_ctx_step (.neg .hole) hp (by simpa using hq)
    | conj A B ihA ihB =>
      intro h
      refine ((Formula.occursVar_conj _ _ _).1 h).elim (fun hA ↦ ?_) (fun hB ↦ ?_)
      · rcases ihA n hA with ⟨p, c, hp, hq⟩
        exact exists_atom_ctx_step (.conjLeft .hole B) hp (by simpa using hq)
      · rcases ihB n hB with ⟨p, c, hp, hq⟩
        exact exists_atom_ctx_step (.conjRight A .hole) hp (by simpa using hq)
    | disj A B ihA ihB =>
      intro h
      refine ((Formula.occursVar_disj _ _ _).1 h).elim (fun hA ↦ ?_) (fun hB ↦ ?_)
      · rcases ihA n hA with ⟨p, c, hp, hq⟩
        exact exists_atom_ctx_step (.disjLeft .hole B) hp (by simpa using hq)
      · rcases ihB n hB with ⟨p, c, hp, hq⟩
        exact exists_atom_ctx_step (.disjRight A .hole) hp (by simpa using hq)
    | imp A B ihA ihB =>
      intro h
      refine ((Formula.occursVar_imp _ _ _).1 h).elim (fun hA ↦ ?_) (fun hB ↦ ?_)
      · rcases ihA (n + 1) hA with ⟨p, c, hp, hq⟩
        have hEq : n + (c + (FormulaCtx.impLeft .hole B).holeDepth) = n + 1 + c := by
          rw [FormulaCtx.holeDepth_impLeft, FormulaCtx.holeDepth_hole]
          omega
        exact exists_atom_ctx_step (.impLeft .hole B) hp (by rwa [hEq])
      · rcases ihB (n + 1) hB with ⟨p, c, hp, hq⟩
        have hEq : n + (c + (FormulaCtx.impRight A .hole).holeDepth) = n + 1 + c := by
          rw [FormulaCtx.holeDepth_impRight, FormulaCtx.holeDepth_hole]
          omega
        exact exists_atom_ctx_step (.impRight A .hole) hp (by rwa [hEq])
    | fusion A B ihA ihB =>
      intro h
      refine ((Formula.occursVar_fusion _ _ _).1 h).elim (fun hA ↦ ?_) (fun hB ↦ ?_)
      · rcases ihA (n - 1) hA with ⟨p, c, hp, hq⟩
        have hEq : n + (c + (FormulaCtx.fusionLeft .hole B).holeDepth) = n - 1 + c := by
          rw [FormulaCtx.holeDepth_fusionLeft, FormulaCtx.holeDepth_hole]
          omega
        exact exists_atom_ctx_step (.fusionLeft .hole B) hp (by rwa [hEq])
      · rcases ihB n hB with ⟨p, c, hp, hq⟩
        exact exists_atom_ctx_step (.fusionRight A .hole) hp (by simpa using hq)
  · rcases Formula.occursAtDepth_iff_ctx.1 hp with ⟨C, rfl, rfl⟩
    rw [applyFormula_fill, applyFormula_atom]
    exact occursVar_fill_formulaCtx hq

/-- Variable-occurrence characterization for `DepthSubst.applyBunch`. -/
theorem occursVar_applyBunch_iff (d : DepthSubst) (n : ℤ) (X : Bunch) (q : Atom) :
    (d.applyBunch n X).OccursVar q ↔
      ∃ (p : Atom) (c : ℤ), OccursAtDepth (.atomic (.atom p)) c X ∧ (d (n + c) p).OccursVar q := by
  refine ⟨?_, fun ⟨p, c, hp, hq⟩ ↦ ?_⟩
  · induction X generalizing n with
    | atomic _ => simp [occursVar_applyFormula_iff]
    | comma X₁ X₂ ih₁ ih₂ =>
      intro h
      refine ((Bunch.occursVar_comma _ _ _).1 h).elim (fun h₁ ↦ ?_) (fun h₂ ↦ ?_)
      · rcases ih₁ n h₁ with ⟨p, c, hp, hq⟩
        exact ⟨p, c, by simpa using hp.trans (OccursAtDepth.commaLeft (.root (.comma X₁ X₂))), hq⟩
      · rcases ih₂ n h₂ with ⟨p, c, hp, hq⟩
        exact ⟨p, c, by simpa using hp.trans (OccursAtDepth.commaRight (.root (.comma X₁ X₂))), hq⟩
    | semi X₁ X₂ ih₁ ih₂ =>
      intro h
      refine ((Bunch.occursVar_semi _ _ _).1 h).elim (fun h₁ ↦ ?_) (fun h₂ ↦ ?_)
      · rcases ih₁ (n - 1) h₁ with ⟨p, c, hp, hq⟩
        refine ⟨p, c - 1, ?_, by rwa [show n + (c - 1) = n - 1 + c by omega]⟩
        have h' := hp.trans (OccursAtDepth.semiLeft (.root (.semi X₁ X₂)))
        rwa [show (0 : ℤ) - 1 + c = c - 1 by omega] at h'
      · rcases ih₂ n h₂ with ⟨p, c, hp, hq⟩
        exact ⟨p, c, by simpa using hp.trans (OccursAtDepth.semiRight (.root (.semi X₁ X₂))), hq⟩
  · rcases occursAtDepth_iff_ctx.1 hp with ⟨B, rfl, rfl⟩ | ⟨B, F, A, hEq, rfl, rfl⟩
    · rw [applyBunch_fill, applyBunch_atomic, applyFormula_atom]
      exact occursVar_fill_bunchCtx (by simpa using hq)
    · cases hEq
      rw [applyBunch_fill_formulaCtx, applyFormula_atom]
      exact occursVar_fill_bunchCtx (by simpa using occursVar_fill_formulaCtx hq)

/-- Occurrence-depth correspondence for atomic depth substitutions on `Formula`. -/
theorem occursVar_applyFormula_iff_of_atomic (d : DepthSubst)
    (hd : ∀ (m : ℤ) (p : Atom), ∃ r : Atom, d m p = .atom r) (n : ℤ) (A : Formula) (q : Atom) :
    (d.applyFormula n A).OccursVar q ↔
      ∃ (p : Atom) (c : ℤ), Formula.OccursAtDepth (.atom p) c A ∧ d (n + c) p = .atom q := by
  rw [occursVar_applyFormula_iff]
  refine exists_congr fun p ↦ exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rcases hd (n + c) p with ⟨r, hr⟩
  simp [hr, eq_comm]

/-- Occurrence-depth correspondence for atomic depth substitutions on `Bunch`. -/
theorem occursVar_applyBunch_iff_of_atomic (d : DepthSubst)
    (hd : ∀ (m : ℤ) (p : Atom), ∃ r : Atom, d m p = .atom r) (n : ℤ) (X : Bunch) (q : Atom) :
    (d.applyBunch n X).OccursVar q ↔
      ∃ (p : Atom) (c : ℤ), OccursAtDepth (.atomic (.atom p)) c X ∧ d (n + c) p = .atom q := by
  rw [occursVar_applyBunch_iff]
  refine exists_congr fun p ↦ exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rcases hd (n + c) p with ⟨r, hr⟩
  simp [hr, eq_comm]

end DepthSubst

namespace DepthSubstMinus

/-- Variable-occurrence characterization for `DepthSubstMinus.apply` on $\mathcal{L}^-$. -/
theorem occursVar_apply_iff (d : DepthSubstMinus) (n : ℤ) (A : FormulaMinus) (q : Atom) :
    (d.apply n A).OccursVar q ↔
      ∃ (p : Atom) (c : ℤ),
        FormulaMinus.OccursAtDepth (.atom p) c A ∧ (d (n + c) p).OccursVar q := by
  rw [← FormulaMinus.occursVar_toFormula, toFormula_apply, DepthSubst.occursVar_applyFormula_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ by simp

/-- Occurrence-depth correspondence for atomic fusion-free depth substitutions on
$\mathcal{L}^-$. -/
theorem occursVar_apply_iff_of_atomic (d : DepthSubstMinus)
    (hd : ∀ (m : ℤ) (p : Atom), ∃ r : Atom, d m p = .atom r)
    (n : ℤ) (A : FormulaMinus) (q : Atom) :
    (d.apply n A).OccursVar q ↔
      ∃ (p : Atom) (c : ℤ), FormulaMinus.OccursAtDepth (.atom p) c A ∧ d (n + c) p = .atom q := by
  rw [occursVar_apply_iff]
  refine exists_congr fun p ↦ exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rcases hd (n + c) p with ⟨r, hr⟩
  simp [hr, eq_comm]

end DepthSubstMinus

/-! ### Closure of $\mathbf{hB}$ and $\mathbf{hDR}^-$, and $\mathbf{hDR}$ Counterexample -/

/-- Closure of $\mathbf{hB}$ under fusion-free depth substitutions at every integer depth. -/
theorem HB.apply_depthSubst {A : FormulaMinus} (h : HB A) (d : DepthSubstMinus) (n : ℤ) :
    HB (d.apply n A) := by
  induction h generalizing n with
  | a1 B => exact .a1 (d.apply (n + 1) B) | a2 B _ => exact .a2 (d.apply (n + 1) B) _
  | a3 _ C => exact .a3 _ (d.apply (n + 1) C)
  | a4 B C D =>
    simpa [show n + 1 + 1 = n + 2 by omega] using
      HB.a4 (d.apply (n + 2) B) (d.apply (n + 2) C) (d.apply (n + 2) D)
  | a5 B _ => exact .a5 (d.apply (n + 1) B) _ | a6 _ C => exact .a6 _ (d.apply (n + 1) C)
  | a7 B C D =>
    simpa [show n + 1 + 1 = n + 2 by omega] using
      HB.a7 (d.apply (n + 2) B) (d.apply (n + 2) C) (d.apply (n + 2) D)
  | a8 B C D => exact .a8 (d.apply (n + 1) B) (d.apply (n + 1) C) (d.apply (n + 1) D)
  | a9 B => exact .a9 (d.apply (n + 1) B) | r1 _ _ ih₁ ih₂ => exact .r1 (ih₁ n) (ih₂ n)
  | r2 _ _ ihAB ihA =>
    have hAB := ihAB (n - 1)
    simp only [DepthSubstMinus.apply_imp, show n - 1 + 1 = n by omega] at hAB
    exact .r2 hAB (ihA n)
  | r3 _ ih => exact .r3 (ih n)
  | r4 _ _ ih₁ ih₂ =>
    have h₁ := ih₁ (n + 1)
    have h₂ := ih₂ (n + 1)
    simp only [DepthSubstMinus.apply_imp] at h₁ h₂
    exact .r4 h₁ h₂

/-- Closure of $\mathbf{hDR}^-$ under fusion-free depth substitutions at every integer depth. -/
theorem HDRMinus.apply_depthSubst {A : FormulaMinus} (h : HDRMinus A)
    (d : DepthSubstMinus) (n : ℤ) : HDRMinus (d.apply n A) := by
  induction h generalizing n with
  | ofHB hB => exact (hB.apply_depthSubst d n).toHDRMinus
  | axContrapose B C =>
    simpa [show n + 1 + 1 = n + 2 by omega] using
      HDRMinus.axContrapose (d.apply (n + 2) B) (d.apply (n + 2) C)
  | r1 _ _ ih₁ ih₂ => exact .r1 (ih₁ n) (ih₂ n)
  | r2 _ _ ihAB ihA =>
    have hAB := ihAB (n - 1)
    simp only [DepthSubstMinus.apply_imp, show n - 1 + 1 = n by omega] at hAB
    exact .r2 hAB (ihA n)
  | r3 _ ih => exact .r3 (ih n)
  | r4 _ _ ih₁ ih₂ =>
    have h₁ := ih₁ (n + 1)
    have h₂ := ih₂ (n + 1)
    simp only [DepthSubstMinus.apply_imp] at h₁ h₂
    exact .r4 h₁ h₂
  | r5 _ ih => exact .r5 (ih (n + 1))

/-- Strong depth-substitution invariance of $\mathbf{hDR}^-$. -/
theorem isStronglyDepthInvariantMinus_hdrMinus : IsStronglyDepthInvariantMinus {A | HDRMinus A} :=
  fun d n _ hA ↦ hA.apply_depthSubst d n

/-- Weak depth-substitution invariance of $\mathbf{hDR}^-$. -/
theorem isWeaklyDepthInvariantMinus_hdrMinus : IsWeaklyDepthInvariantMinus {A | HDRMinus A} :=
  isWeaklyDepthInvariantMinus_iff_isStronglyDepthInvariantMinus.2
    isStronglyDepthInvariantMinus_hdrMinus

private lemma t_r2 : ∀ b c : Bool, (!b || c) = true → b = true → c = true := by decide
private lemma t_r3 : ∀ b c : Bool, (!b || !c) = true → (!c || !b) = true := by decide
private lemma t_r4 : ∀ b c d e : Bool,
    (!b || c) = true → (!d || e) = true → (!(!c || d) || (!b || e)) = true := by decide

private lemma HB.evalBool {A : FormulaMinus} (h : HB A) (v : Atom → Bool) :
    A.toFormula.evalBool v = true := by
  induction h with
  | a1 _ | a9 _ => simp
  | a2 B C =>
    simpa using (by decide : ∀ b c : Bool, (!(b && c) || b) = true)
      (B.toFormula.evalBool v) (C.toFormula.evalBool v)
  | a3 B C =>
    simpa using (by decide : ∀ b c : Bool, (!(b && c) || c) = true)
      (B.toFormula.evalBool v) (C.toFormula.evalBool v)
  | a4 B C D =>
    simpa using (by decide : ∀ b c d : Bool,
      (!((!b || c) && (!b || d)) || (!b || (c && d))) = true)
      (B.toFormula.evalBool v) (C.toFormula.evalBool v) (D.toFormula.evalBool v)
  | a5 B C =>
    simpa using (by decide : ∀ b c : Bool, (!b || (b || c)) = true)
      (B.toFormula.evalBool v) (C.toFormula.evalBool v)
  | a6 B C =>
    simpa using (by decide : ∀ b c : Bool, (!c || (b || c)) = true)
      (B.toFormula.evalBool v) (C.toFormula.evalBool v)
  | a7 B C D =>
    simpa using (by decide : ∀ b c d : Bool,
      (!((!b || d) && (!c || d)) || (!(b || c) || d)) = true)
      (B.toFormula.evalBool v) (C.toFormula.evalBool v) (D.toFormula.evalBool v)
  | a8 B C D =>
    simpa using (by decide : ∀ b c d : Bool,
      (!(b && (c || d)) || ((b && c) || (b && d))) = true)
      (B.toFormula.evalBool v) (C.toFormula.evalBool v) (D.toFormula.evalBool v)
  | r1 _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | r2 _ _ ih₁ ih₂ => exact t_r2 _ _ ih₁ ih₂ | r3 _ ih => exact t_r3 _ _ ih
  | r4 _ _ ih₁ ih₂ => exact t_r4 _ _ _ _ ih₁ ih₂

private lemma HDRMinus.evalBool {A : FormulaMinus} (h : HDRMinus A) (v : Atom → Bool) :
    A.toFormula.evalBool v = true := by
  induction h with
  | ofHB hB => exact hB.evalBool v
  | axContrapose B C =>
    simpa using (by decide : ∀ b c : Bool, (!(!b || !c) || (!c || !b)) = true)
      (B.toFormula.evalBool v) (C.toFormula.evalBool v)
  | r1 _ _ ih₁ ih₂ => simp [ih₁, ih₂] | r5 _ ih => simp [ih]
  | r2 _ _ ih₁ ih₂ => exact t_r2 _ _ ih₁ ih₂ | r3 _ ih => exact t_r3 _ _ ih
  | r4 _ _ ih₁ ih₂ => exact t_r4 _ _ _ _ ih₁ ih₂

/-- Classical two-valued Boolean soundness of $\mathbf{hDR}$. -/
theorem HDR.evalBool {A : FormulaMinus} (h : HDR A) (v : Atom → Bool) :
    A.toFormula.evalBool v = true := by
  induction h with
  | ofHDRMinus hM => exact hM.evalBool v | axExcludedMiddle _ => simp
  | axConjTrans B C D =>
    simpa using (by decide : ∀ b c d : Bool,
      (!((!b || c) && (!c || d)) || (!b || d)) = true)
      (B.toFormula.evalBool v) (C.toFormula.evalBool v) (D.toFormula.evalBool v)
  | r1 _ _ ih₁ ih₂ => simp [ih₁, ih₂] | r5 _ ih => simp [ih]
  | r2 _ _ ih₁ ih₂ => exact t_r2 _ _ ih₁ ih₂ | r3 _ ih => exact t_r3 _ _ ih
  | r4 _ _ ih₁ ih₂ => exact t_r4 _ _ _ _ ih₁ ih₂
  | @r8 B C D _ _ ih₁ ih₂ =>
    simpa using (by decide : ∀ b c d : Bool,
      (d || (!b || c)) = true → (d || b) = true → (d || c) = true)
      (B.toFormula.evalBool v) (C.toFormula.evalBool v) (D.toFormula.evalBool v) ih₁ ih₂
  | @r9 B C _ ih =>
    simpa using (by decide : ∀ b c : Bool, (c || b) = true → (c || !(!b || !b)) = true)
      (B.toFormula.evalBool v) (C.toFormula.evalBool v) ih
  | @r10 B C D E F _ _ ih₁ ih₂ =>
    simpa using (by decide : ∀ b c d e f : Bool,
      (f || (!b || c)) = true → (f || (!d || e)) = true → (f || (!(!c || d) || (!b || e))) = true)
      (B.toFormula.evalBool v) (C.toFormula.evalBool v) (D.toFormula.evalBool v)
      (E.toFormula.evalBool v) (F.toFormula.evalBool v) ih₁ ih₂

/-- The logic $\mathbf{hDR}$ is not weakly invariant under fusion-free depth substitutions, as
witnessed by $p_1 \lor \neg(\neg p_1 \to \neg\neg p_1) \in \mathbf{hDR}$. -/
theorem not_isWeaklyDepthInvariantMinus_hdr : ¬ IsWeaklyDepthInvariantMinus {A | HDR A} := by
  intro hInv
  have hThm : HDR (.disj (.atom 1) (.neg (.imp (.neg (.atom 1)) (.neg (.neg (.atom 1)))))) :=
    HDR.r9 (HDR.axExcludedMiddle (.atom 1))
  let d : DepthSubstMinus := fun n _ ↦ if n = 0 then .atom 1 else .atom 2
  have hEval := ((isWeaklyDepthInvariantMinus_def {A | HDR A}).1 hInv d hThm).evalBool
    (fun q ↦ decide (q = 2))
  simp [d] at hEval

/-! ### Section 3: Action on $\mathbf{Bd}$, $\mathbf{Bdr}$, and $\mathbf{B}$ -/

/-- Action of `d : DepthSubst` at depth `n` on a consecution `X ⊢ A`. -/
def DepthSubst.applyConsecution (d : DepthSubst) (n : ℤ) (c : Consecution) : Consecution :=
  ⟨d.applyBunch n c.antecedent, d.applyFormula n c.succedent⟩
theorem DepthSubst.applyConsecution_def (d : DepthSubst) (n : ℤ) (c : Consecution) :
    d.applyConsecution n c = ⟨d.applyBunch n c.antecedent, d.applyFormula n c.succedent⟩ := rfl
@[simp, grind =] theorem DepthSubst.applyConsecution_mk (d : DepthSubst) (n : ℤ) (X : Bunch)
    (A : Formula) : d.applyConsecution n ⟨X, A⟩ = ⟨d.applyBunch n X, d.applyFormula n A⟩ := rfl
@[simp, grind =] theorem DepthSubst.antecedent_applyConsecution (d : DepthSubst) (n : ℤ)
    (c : Consecution) : (d.applyConsecution n c).antecedent = d.applyBunch n c.antecedent := rfl
@[simp, grind =] theorem DepthSubst.succedent_applyConsecution (d : DepthSubst) (n : ℤ)
    (c : Consecution) : (d.applyConsecution n c).succedent = d.applyFormula n c.succedent := rfl
@[simp, grind =] theorem DepthSubst.applyConsecution_shift (d : DepthSubst) (x n : ℤ)
    (c : Consecution) : (d.shift x).applyConsecution n c = d.applyConsecution (n + x) c := by
  cases c
  simp

/-- Integer hole-depth offset `c = Y.holeDepth` for context-eliminating rules (`disjE`, `conjE`,
`fusionE`, `cut`), defaulting to `0` on invalid pseudoderivation steps. -/
noncomputable def BRuleName.ruleStepOffset (r : BRuleName) (premRoots : List Consecution)
    (concl : Consecution) : ℤ := by
  classical
  exact match r with
    | .disjE => if h : IsValidBRuleInstance .disjE premRoots concl then
        (Classical.choose (Classical.choose_spec h)).holeDepth else 0
    | .conjE => if h : IsValidBRuleInstance .conjE premRoots concl then
        (Classical.choose (Classical.choose_spec h)).holeDepth else 0
    | .fusionE => if h : IsValidBRuleInstance .fusionE premRoots concl then
        (Classical.choose (Classical.choose_spec h)).holeDepth else 0
    | .cut => if h : IsValidBRuleInstance .cut premRoots concl then
        (Classical.choose (Classical.choose_spec h)).holeDepth else 0
    | _ => 0

/-- Per-premise target depths assigned at a rule node `r` with conclusion depth `n`. -/
noncomputable def BRuleName.premiseDepths (r : BRuleName) (premRoots : List Consecution)
    (concl : Consecution) (n : ℤ) : List ℤ :=
  match r with
  | .id => [] | .impI => [n + 1] | .impE | .fusionI => [n - 1, n]
  | .disjI1 | .disjI2 | .negE | .eB | .eC | .eW | .eK => [n]
  | .disjE => [n + r.ruleStepOffset premRoots concl, n, n] | .conjI | .negI => [n, n]
  | .conjE | .fusionE | .cut => [n + r.ruleStepOffset premRoots concl, n]

@[simp, grind =] theorem BRuleName.length_premiseDepths_add_one (r : BRuleName)
    (premRoots : List Consecution) (concl : Consecution) (n : ℤ) :
    (r.premiseDepths premRoots concl n).length + 1 = r.arity := by cases r <;> rfl

/-- Total action $d^n(T)$ of `d : DepthSubst` at depth `n` on `T : BPseudoderiv`. -/
noncomputable def DepthSubst.applyPseudoderiv (d : DepthSubst) (n : ℤ)
    (T : BPseudoderiv) : BPseudoderiv :=
  T.fold (β := ℤ → BPseudoderiv) (fun c m ↦ .openLeaf (d.applyConsecution m c))
    (fun c r premises _ xs m ↦
      let ms := r.premiseDepths (premises.map BPseudoderiv.root) c m
      let ps' := List.zipWith (fun f k ↦ f k) xs ms
      if hlen : ps'.length + 1 = r.arity then .ruleStep (d.applyConsecution m c) r ps' hlen
      else .openLeaf (d.applyConsecution m c)) n

theorem DepthSubst.applyPseudoderiv_def (d : DepthSubst) (n : ℤ) (T : BPseudoderiv) :
    d.applyPseudoderiv n T = T.fold (β := ℤ → BPseudoderiv)
      (fun c m ↦ .openLeaf (d.applyConsecution m c))
      (fun c r premises _ xs m ↦
        let ms := r.premiseDepths (premises.map BPseudoderiv.root) c m
        let ps' := List.zipWith (fun f k ↦ f k) xs ms
        if hlen : ps'.length + 1 = r.arity then .ruleStep (d.applyConsecution m c) r ps' hlen
        else .openLeaf (d.applyConsecution m c)) n := rfl

@[simp, grind =] theorem DepthSubst.applyPseudoderiv_openLeaf (d : DepthSubst) (n : ℤ)
    (c : Consecution) : d.applyPseudoderiv n (.openLeaf c) = .openLeaf (d.applyConsecution n c) :=
  rfl

/-- Zipping `premises` with `r.premiseDepths` preserves `r.arity`. -/
theorem BRuleName.length_zipWith_premiseDepths_add_one {α : Type*} (f : BPseudoderiv → ℤ → α)
    (c : Consecution) (r : BRuleName) (premises : List BPseudoderiv)
    (harity : premises.length + 1 = r.arity) (n : ℤ) :
    (List.zipWith f premises (r.premiseDepths (premises.map BPseudoderiv.root) c n)).length + 1 =
      r.arity := by
  have hlen : (r.premiseDepths (premises.map BPseudoderiv.root) c n).length = premises.length := by
    have h₁ := r.length_premiseDepths_add_one (premises.map BPseudoderiv.root) c n
    omega
  rw [List.length_zipWith, hlen, min_self, harity]

@[simp, grind =] theorem DepthSubst.applyPseudoderiv_ruleStep (d : DepthSubst) (n : ℤ)
    (c : Consecution) (r : BRuleName) (premises : List BPseudoderiv)
    (harity : premises.length + 1 = r.arity) :
    d.applyPseudoderiv n (.ruleStep c r premises harity) =
      .ruleStep (d.applyConsecution n c) r
        (List.zipWith (fun S m ↦ d.applyPseudoderiv m S) premises
          (r.premiseDepths (premises.map BPseudoderiv.root) c n))
        (r.length_zipWith_premiseDepths_add_one (fun S m ↦ d.applyPseudoderiv m S)
          c premises harity n) := by
  rw [applyPseudoderiv_def, BPseudoderiv.fold_ruleStep]
  simp only [List.zipWith_map_left, ← applyPseudoderiv_def]
  exact dite_eq_left_of_eq_true (eq_true (r.length_zipWith_premiseDepths_add_one
    (fun S m ↦ d.applyPseudoderiv m S) c premises harity n))

/-- Applying `d.applyPseudoderiv n` transforms the root consecution via `d.applyConsecution n`. -/
@[simp, grind =] theorem DepthSubst.root_applyPseudoderiv (d : DepthSubst) (n : ℤ)
    (T : BPseudoderiv) : (d.applyPseudoderiv n T).root = d.applyConsecution n T.root :=
  BPseudoderiv.induct
    (motive := fun T ↦ (d.applyPseudoderiv n T).root = d.applyConsecution n T.root)
    (fun _ ↦ rfl) (fun _ _ _ _ _ ↦ by simp) T

@[simp, grind =] theorem DepthSubst.hasRuleNode_applyPseudoderiv (d : DepthSubst) (n : ℤ)
    (T : BPseudoderiv) : (d.applyPseudoderiv n T).hasRuleNode ↔ T.hasRuleNode :=
  BPseudoderiv.induct (motive := fun T ↦ (d.applyPseudoderiv n T).hasRuleNode ↔ T.hasRuleNode)
    (fun _ ↦ Iff.rfl) (fun _ _ _ _ _ ↦ by simp) T

private lemma zipWith_append_exact {α β γ : Type*} (f : α → β → γ) :
    ∀ (xs₁ xs₂ : List α) (ys₁ ys₂ : List β), xs₁.length = ys₁.length →
      List.zipWith f (xs₁ ++ xs₂) (ys₁ ++ ys₂) =
        List.zipWith f xs₁ ys₁ ++ List.zipWith f xs₂ ys₂
  | [], _, [], _, _ => rfl
  | x :: xs₁, xs₂, y :: ys₁, ys₂, hlen =>
      congrArg (f x y :: ·) (zipWith_append_exact f xs₁ xs₂ ys₁ ys₂ (Nat.succ.inj hlen))

private lemma exists_flatMap_openLeafList_zipWith (d : DepthSubst) :
    ∀ (ps : List BPseudoderiv) (ms : List ℤ), ps.length = ms.length →
      (∀ S ∈ ps, ∀ m : ℤ, ∃ ns : List ℤ, ns.length = S.openLeafList.length ∧
        (d.applyPseudoderiv m S).openLeafList =
          S.openLeafList.zipWith (fun c k ↦ d.applyConsecution k c) ns) →
      ∃ ns : List ℤ, ns.length = (ps.flatMap BPseudoderiv.openLeafList).length ∧
        (List.zipWith (fun S m ↦ d.applyPseudoderiv m S) ps ms).flatMap
            BPseudoderiv.openLeafList =
          (ps.flatMap BPseudoderiv.openLeafList).zipWith (fun c k ↦ d.applyConsecution k c) ns
  | [], [], _, _ => ⟨[], rfl, rfl⟩
  | S :: ps, m :: ms, hlen, ih => by
      rcases ih S (.head _) m with ⟨ns₁, hlen₁, heq₁⟩
      rcases exists_flatMap_openLeafList_zipWith d ps ms (Nat.succ.inj hlen)
        (fun T hT ↦ ih T (.tail _ hT)) with ⟨ns₂, hlen₂, heq₂⟩
      exact ⟨ns₁ ++ ns₂, by simp [hlen₁, hlen₂], by
        simp only [List.zipWith_cons_cons, List.flatMap_cons, heq₁, heq₂]
        exact (zipWith_append_exact _ S.openLeafList _ ns₁ ns₂ hlen₁.symm).symm⟩

/-- Open-leaf correspondence for `DepthSubst.applyPseudoderiv`: for every `T : BPseudoderiv` and
`n : ℤ`, there exists `ns : List ℤ` of length `T.openLeafList.length` such that
`(d.applyPseudoderiv n T).openLeafList` zips `T.openLeafList` with `ns`. -/
theorem DepthSubst.exists_openLeafList_applyPseudoderiv (d : DepthSubst) (n : ℤ)
    (T : BPseudoderiv) :
    ∃ ns : List ℤ, ns.length = T.openLeafList.length ∧
      (d.applyPseudoderiv n T).openLeafList =
        T.openLeafList.zipWith (fun c m ↦ d.applyConsecution m c) ns := by
  refine BPseudoderiv.induct
    (motive := fun T ↦ ∀ m : ℤ, ∃ ns : List ℤ, ns.length = T.openLeafList.length ∧
      (d.applyPseudoderiv m T).openLeafList =
        T.openLeafList.zipWith (fun c k ↦ d.applyConsecution k c) ns)
    (fun _ m ↦ ⟨[m], rfl, rfl⟩) (fun c r premises harity ih m ↦ ?_) T n
  rw [applyPseudoderiv_ruleStep, BPseudoderiv.openLeafList_ruleStep,
    BPseudoderiv.openLeafList_ruleStep]
  refine exists_flatMap_openLeafList_zipWith d premises
    (r.premiseDepths (premises.map BPseudoderiv.root) c m) ?_ ih
  have h₁ := r.length_premiseDepths_add_one (premises.map BPseudoderiv.root) c m
  omega

/-- Concrete witness (cf. Section 3, Footnote 2) showing that in a `[Cut]` instance where the
replaced bunch equals the cut formula ($X = A$ on $A ; A \vdash B$), two `BunchCtx` witnesses with
distinct hole depths (`-1` and `0`) realize the same `premRoots` and `concl`. -/
theorem exists_multiple_bunchCtx_cut_depths (A B : Formula) :
    ∃ Y₁ Y₂ : BunchCtx,
      Y₁.holeDepth = -1 ∧ Y₂.holeDepth = 0 ∧
      ([⟨.atomic A, A⟩, ⟨Y₁.fill (.atomic A), B⟩] : List Consecution) =
        [⟨.atomic A, A⟩, ⟨.semi (.atomic A) (.atomic A), B⟩] ∧
      (⟨Y₁.fill (.atomic A), B⟩ : Consecution) = ⟨.semi (.atomic A) (.atomic A), B⟩ ∧
      ([⟨.atomic A, A⟩, ⟨Y₂.fill (.atomic A), B⟩] : List Consecution) =
        [⟨.atomic A, A⟩, ⟨.semi (.atomic A) (.atomic A), B⟩] ∧
      (⟨Y₂.fill (.atomic A), B⟩ : Consecution) = ⟨.semi (.atomic A) (.atomic A), B⟩ :=
  ⟨.semiLeft .hole (.atomic A), .semiRight (.atomic A) .hole, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma unpack_ctx_rule {P : Bunch → BunchCtx → Prop} (off : ℤ) (h : ∃ X Y, P X Y)
    (hoff : off = (Classical.choose (Classical.choose_spec h)).holeDepth) :
    ∃ (X : Bunch) (Y : BunchCtx), off = Y.holeDepth ∧ P X Y :=
  ⟨_, _, hoff, Classical.choose_spec (Classical.choose_spec h)⟩

private lemma IsValidBRuleInstance.apply_depthSubst {r : BRuleName}
    {premRoots : List Consecution} {concl : Consecution}
    (h : IsValidBRuleInstance r premRoots concl) (d : DepthSubst) (n : ℤ) :
    IsValidBRuleInstance r
      (List.zipWith (fun c m ↦ d.applyConsecution m c) premRoots
        (r.premiseDepths premRoots concl n))
      (d.applyConsecution n concl) := by
  cases r with
  | id =>
    rcases h with ⟨rfl, A, rfl⟩
    exact ⟨rfl, d.applyFormula n A, rfl⟩
  | impI =>
    rcases h with ⟨_, _, _, rfl, rfl⟩
    exact ⟨_, _, _, by simp [BRuleName.premiseDepths], rfl⟩
  | impE =>
    rcases h with ⟨_, _, A, B, rfl, rfl⟩
    exact ⟨_, _, d.applyFormula n A, d.applyFormula n B,
      by simp [BRuleName.premiseDepths, show n - 1 + 1 = n by omega], rfl⟩
  | disjI1 | disjI2 =>
    rcases h with ⟨_, A, B, rfl, rfl⟩
    exact ⟨_, d.applyFormula n A, d.applyFormula n B, by simp [BRuleName.premiseDepths], rfl⟩
  | disjE =>
    rcases unpack_ctx_rule (BRuleName.ruleStepOffset .disjE premRoots concl) h (by classical
      simp only [BRuleName.ruleStepOffset, dite_eq_left_of_eq_true (eq_true h)]) with
      ⟨X, Y, hc, A, B, C, rfl, rfl⟩
    rw [BRuleName.premiseDepths, hc]
    exact ⟨d.applyBunch (n + Y.holeDepth) X, d.applyBunchCtx n Y,
      d.applyFormula (n + Y.holeDepth) A, d.applyFormula (n + Y.holeDepth) B, d.applyFormula n C,
      by simp [DepthSubst.applyBunch_fill], by simp [DepthSubst.applyBunch_fill]⟩
  | conjI | fusionI =>
    rcases h with ⟨_, _, _, _, rfl, rfl⟩
    exact ⟨_, _, _, _, by simp [BRuleName.premiseDepths], rfl⟩
  | negI =>
    rcases h with ⟨_, _, B, rfl, rfl⟩
    exact ⟨_, _, d.applyFormula n B, by simp [BRuleName.premiseDepths], rfl⟩
  | conjE =>
    rcases unpack_ctx_rule (BRuleName.ruleStepOffset .conjE premRoots concl) h (by classical
      simp only [BRuleName.ruleStepOffset, dite_eq_left_of_eq_true (eq_true h)]) with
      ⟨X, Y, hc, A, B, C, rfl, rfl⟩
    rw [BRuleName.premiseDepths, hc]
    exact ⟨d.applyBunch (n + Y.holeDepth) X, d.applyBunchCtx n Y,
      d.applyFormula (n + Y.holeDepth) A, d.applyFormula (n + Y.holeDepth) B, d.applyFormula n C,
      by simp [DepthSubst.applyBunch_fill], by simp [DepthSubst.applyBunch_fill]⟩
  | fusionE =>
    rcases unpack_ctx_rule (BRuleName.ruleStepOffset .fusionE premRoots concl) h (by classical
      simp only [BRuleName.ruleStepOffset, dite_eq_left_of_eq_true (eq_true h)]) with
      ⟨X, Y, hc, A, B, C, rfl, rfl⟩
    rw [BRuleName.premiseDepths, hc]
    exact ⟨d.applyBunch (n + Y.holeDepth) X, d.applyBunchCtx n Y,
      d.applyFormula (n + Y.holeDepth - 1) A, d.applyFormula (n + Y.holeDepth) B,
      d.applyFormula n C, by simp [DepthSubst.applyBunch_fill],
      by simp [DepthSubst.applyBunch_fill]⟩
  | negE =>
    rcases h with ⟨_, _, rfl, rfl⟩
    exact ⟨_, _, by simp [BRuleName.premiseDepths], rfl⟩
  | cut =>
    rcases unpack_ctx_rule (BRuleName.ruleStepOffset .cut premRoots concl) h (by classical
      simp only [BRuleName.ruleStepOffset, dite_eq_left_of_eq_true (eq_true h)]) with
      ⟨X, Y, hc, A, B, rfl, rfl⟩
    rw [BRuleName.premiseDepths, hc]
    exact ⟨d.applyBunch (n + Y.holeDepth) X, d.applyBunchCtx n Y,
      d.applyFormula (n + Y.holeDepth) A, d.applyFormula n B,
      by simp [DepthSubst.applyBunch_fill], by simp [DepthSubst.applyBunch_fill]⟩
  | eB =>
    rcases h with ⟨W, X, Y, Z, A, rfl, rfl⟩
    exact ⟨d.applyBunchCtx n W, d.applyBunch (n + W.holeDepth) X,
      d.applyBunch (n + W.holeDepth) Y, d.applyBunch (n + W.holeDepth) Z, d.applyFormula n A,
      by simp [BRuleName.premiseDepths, DepthSubst.applyBunch_fill],
      by simp [DepthSubst.applyBunch_fill]⟩
  | eC | eK =>
    rcases h with ⟨W, X, Y, A, rfl, rfl⟩
    exact ⟨d.applyBunchCtx n W, d.applyBunch (n + W.holeDepth) X,
      d.applyBunch (n + W.holeDepth) Y, d.applyFormula n A,
      by simp [BRuleName.premiseDepths, DepthSubst.applyBunch_fill],
      by simp [DepthSubst.applyBunch_fill]⟩
  | eW =>
    rcases h with ⟨W, X, A, rfl, rfl⟩
    exact ⟨d.applyBunchCtx n W, d.applyBunch (n + W.holeDepth) X, d.applyFormula n A,
      by simp [BRuleName.premiseDepths, DepthSubst.applyBunch_fill],
      by simp [DepthSubst.applyBunch_fill]⟩

private lemma map_root_zipWith_applyPseudoderiv (d : DepthSubst) :
    ∀ (ps : List BPseudoderiv) (ms : List ℤ),
      (List.zipWith (fun S m ↦ d.applyPseudoderiv m S) ps ms).map BPseudoderiv.root =
        List.zipWith (fun c m ↦ d.applyConsecution m c) (ps.map BPseudoderiv.root) ms
  | [], _ | _ :: _, [] => rfl
  | S :: ps, m :: ms => by simp [map_root_zipWith_applyPseudoderiv d ps ms]

private lemma mem_zipWith_applyPseudoderiv {d : DepthSubst} :
    ∀ {ps : List BPseudoderiv} {ms : List ℤ} {T' : BPseudoderiv},
      T' ∈ List.zipWith (fun S m ↦ d.applyPseudoderiv m S) ps ms →
      ∃ S ∈ ps, ∃ m : ℤ, T' = d.applyPseudoderiv m S
  | [], _, _, h | _ :: _, [], _, h => nomatch h
  | S :: _, m :: _, _, hmem =>
      (List.mem_cons.1 hmem).elim (fun hEq ↦ ⟨S, .head _, m, hEq⟩) fun htl ↦
        let ⟨S', hS', m', hEq⟩ := mem_zipWith_applyPseudoderiv htl
        ⟨S', .tail _ hS', m', hEq⟩

/-- Rule-validity preservation for `BPseudoderiv.AllRulesValid` under `d.applyPseudoderiv n`. -/
theorem BPseudoderiv.AllRulesValid.apply_depthSubst {T : BPseudoderiv} (h : T.AllRulesValid)
    (d : DepthSubst) (n : ℤ) : (d.applyPseudoderiv n T).AllRulesValid := by
  refine BPseudoderiv.induct
    (motive := fun T ↦ ∀ m : ℤ, T.AllRulesValid → (d.applyPseudoderiv m T).AllRulesValid)
    (fun _ _ _ ↦ BPseudoderiv.allRulesValid_openLeaf _)
    (fun c r premises harity ih m hValid ↦ ?_) T n h
  rw [BPseudoderiv.allRulesValid_ruleStep] at hValid
  rcases hValid with ⟨hRule, hSub⟩
  rw [DepthSubst.applyPseudoderiv_ruleStep, BPseudoderiv.allRulesValid_ruleStep,
    map_root_zipWith_applyPseudoderiv]
  refine ⟨hRule.apply_depthSubst d m, fun T' hT' ↦ ?_⟩
  rcases mem_zipWith_applyPseudoderiv hT' with ⟨S, hS, k, rfl⟩
  exact ih S hS k (hSub S hS)

/-- Every $\mathbf{B}$-derivation `T` maps to a $\mathbf{B}$-derivation `d.applyPseudoderiv n T`. -/
theorem IsBDeriv.applyPseudoderiv {T : BPseudoderiv} (h : IsBDeriv T) (d : DepthSubst) (n : ℤ) :
    IsBDeriv (d.applyPseudoderiv n T) := by
  rw [isBDeriv_def] at h ⊢
  exact ⟨(d.hasRuleNode_applyPseudoderiv n T).2 h.1, h.2.apply_depthSubst d n⟩

/-- Strong depth-substitution invariance of $\mathbf{Bd}$: if `IsBDeriv T` is rooted at `⟨X, A⟩`,
then `d.applyPseudoderiv n T` is a $\mathbf{B}$-derivation rooted at
`⟨d.applyBunch n X, d.applyFormula n A⟩`. -/
theorem IsBDeriv.apply_depthSubst {T : BPseudoderiv} {X : Bunch} {A : Formula}
    (h : IsBDeriv T) (hroot : T.root = ⟨X, A⟩) (d : DepthSubst) (n : ℤ) :
    IsBDeriv (d.applyPseudoderiv n T) ∧
      (d.applyPseudoderiv n T).root = ⟨d.applyBunch n X, d.applyFormula n A⟩ :=
  ⟨h.applyPseudoderiv d n, by simp [hroot]⟩

/-! ### Derivable Rules ($\mathbf{Bdr}$) and Provable Consecutions ($\mathbf{B}$) -/

/-- The rule from $\{p_1 \vdash p_2\}$ to $p_1 ; p_1 \vdash p_2 \circ p_2$ belongs to
$\mathbf{Bdr}$ via $(\circ\mathrm{I})$. -/
theorem bDerivableRule_singleton_semi_fusion :
    BDerivableRule {⟨.atomic (.atom 1), .atom 2⟩}
      ⟨.semi (.atomic (.atom 1)) (.atomic (.atom 1)), .fusion (.atom 2) (.atom 2)⟩ := by
  rw [bDerivableRule_def]
  exact ⟨.ruleStep ⟨.semi (.atomic (.atom 1)) (.atomic (.atom 1)), .fusion (.atom 2) (.atom 2)⟩
    .fusionI [.openLeaf ⟨.atomic (.atom 1), .atom 2⟩,
      .openLeaf ⟨.atomic (.atom 1), .atom 2⟩] rfl,
    isBDeriv_fusionI_openLeaves (.atom 1) (.atom 2) (.atom 1) (.atom 2), rfl,
    fun _ hl ↦ by simpa using hl⟩

/-- Explicit depth substitution witnessing failure of a single shift per premise in
$\mathbf{Bdr}$. -/
def singleShiftCounterexampleSubst : DepthSubst := fun m p ↦
  if m = -1 ∧ p = 1 then .atom 1 else if m = -1 ∧ p = 2 then .atom 2
  else if m = 0 ∧ p = 1 then .atom 3 else if m = 0 ∧ p = 2 then .atom 4 else .atom 5

theorem singleShiftCounterexampleSubst_def :
    singleShiftCounterexampleSubst = fun m p ↦
      if m = -1 ∧ p = 1 then .atom 1 else if m = -1 ∧ p = 2 then .atom 2
      else if m = 0 ∧ p = 1 then .atom 3 else if m = 0 ∧ p = 2 then .atom 4 else .atom 5 := rfl

/-- Under `singleShiftCounterexampleSubst` at depth `0`, no single integer shift `n₁` derives
`d⁰(p₁ ; p₁ ⊢ p₂ ∘ p₂)` from `{d^{n₁}(p₁ ⊢ p₂)}` in $\mathbf{B}$. -/
theorem not_exists_single_shift_bDerivableRule_counterexample :
    ¬ ∃ n₁ : ℤ, BDerivableRule
      {singleShiftCounterexampleSubst.applyConsecution n₁ ⟨.atomic (.atom 1), .atom 2⟩}
      (singleShiftCounterexampleSubst.applyConsecution 0
        ⟨.semi (.atomic (.atom 1)) (.atomic (.atom 1)), .fusion (.atom 2) (.atom 2)⟩) := by
  rintro ⟨n₁, hDer⟩
  rcases (bDerivableRule_def _ _).1 hDer with ⟨T, hT, hRoot, hLeaves⟩
  by_cases hn₀ : n₁ = 0
  · subst hn₀
    have hEval := hT.evalBool_root (v := fun p ↦ decide (p ≠ 2)) fun l hl ↦ by
      have hl' := Finset.mem_singleton.1 (hLeaves l hl)
      subst hl'
      simp [singleShiftCounterexampleSubst]
    rw [hRoot] at hEval
    simp [singleShiftCounterexampleSubst, Bool.le_iff_imp] at hEval
  · have hEval := hT.evalBool_root (v := fun p ↦ decide (p ≠ 4)) fun l hl ↦ by
      have hl' := Finset.mem_singleton.1 (hLeaves l hl)
      subst hl'
      by_cases hn₁ : n₁ = -1
      · subst hn₁
        simp [singleShiftCounterexampleSubst]
      · simp [singleShiftCounterexampleSubst, hn₀, hn₁]
    rw [hRoot] at hEval
    simp [singleShiftCounterexampleSubst, Bool.le_iff_imp] at hEval

/-- Refutation of the single-shift-per-premise reading of depth-substitution invariance on
$\mathbf{Bdr}$. -/
theorem not_forall_exists_single_shift_bDerivableRule :
    ¬ ∀ (c₁ concl : Consecution) (d : DepthSubst) (n : ℤ),
      BDerivableRule {c₁} concl →
        ∃ n₁ : ℤ, BDerivableRule {d.applyConsecution n₁ c₁} (d.applyConsecution n concl) :=
  fun hAll ↦ not_exists_single_shift_bDerivableRule_counterexample
    (hAll _ _ singleShiftCounterexampleSubst 0 bDerivableRule_singleton_semi_fusion)

private lemma exists_mem_zip_of_mem_zipWith {α β γ : Type*} {f : α → β → γ} :
    ∀ {xs : List α} {ys : List β} {z : γ},
      z ∈ List.zipWith f xs ys → ∃ p ∈ xs.zip ys, f p.1 p.2 = z
  | [], _, _, h | _ :: _, [], _, h => nomatch h
  | x :: _, y :: _, _, h =>
      (List.mem_cons.1 h).elim (fun hEq ↦ ⟨(x, y), .head _, hEq.symm⟩) fun htl ↦
        let ⟨p, hp, hfp⟩ := exists_mem_zip_of_mem_zipWith htl
        ⟨p, .tail _ hp, hfp⟩

/-- Finite-shift-family depth-substitution invariance of $\mathbf{Bdr}$. -/
theorem bDerivableRule_depthSubst_finset {Γ : Finset Consecution} {Y : Bunch} {B : Formula}
    (h : BDerivableRule Γ ⟨Y, B⟩) (d : DepthSubst) (n : ℤ) :
    ∃ S : Finset (Consecution × ℤ), (∀ p ∈ S, p.1 ∈ Γ) ∧
      BDerivableRule (S.image fun p ↦ d.applyConsecution p.2 p.1)
        ⟨d.applyBunch n Y, d.applyFormula n B⟩ := by
  rcases (bDerivableRule_def _ _).1 h with ⟨T, hT, hRoot, hLeaves⟩
  rcases d.exists_openLeafList_applyPseudoderiv n T with ⟨ns, _, hList⟩
  refine ⟨(T.openLeafList.zip ns).toFinset,
    fun p hp ↦ hLeaves p.1 (List.of_mem_zip (List.mem_toFinset.1 hp)).1, ?_⟩
  rw [bDerivableRule_def]
  obtain ⟨hT', hRoot'⟩ := hT.apply_depthSubst hRoot d n
  refine ⟨d.applyPseudoderiv n T, hT', hRoot', fun l hl ↦ ?_⟩
  rw [hList] at hl
  rcases exists_mem_zip_of_mem_zipWith hl with ⟨p, hp, hfp⟩
  exact Finset.mem_image.2 ⟨p, List.mem_toFinset.2 hp, hfp⟩

/-- Leaf-indexed depth-substitution invariance of $\mathbf{Bdr}$ along `T.openLeafList = cs`. -/
theorem bDerivableRule_depthSubst_of_openLeafList {T : BPseudoderiv} {Y : Bunch} {B : Formula}
    {cs : List Consecution} (hT : IsBDeriv T) (hroot : T.root = ⟨Y, B⟩)
    (hleaves : T.openLeafList = cs) (d : DepthSubst) (n : ℤ) :
    ∃ ns : List ℤ, ns.length = cs.length ∧
      BDerivableRule ((cs.zipWith (fun c m ↦ d.applyConsecution m c) ns).toFinset)
        ⟨d.applyBunch n Y, d.applyFormula n B⟩ := by
  rcases d.exists_openLeafList_applyPseudoderiv n T with ⟨ns, hlen, hList⟩
  refine ⟨ns, hleaves ▸ hlen, ?_⟩
  rw [bDerivableRule_def]
  obtain ⟨hT', hRoot'⟩ := hT.apply_depthSubst hroot d n
  refine ⟨d.applyPseudoderiv n T, hT', hRoot', fun l hl ↦ ?_⟩
  rw [hList, hleaves] at hl
  exact List.mem_toFinset.2 hl

/-- Strong depth-substitution invariance of tree-based provability `BProvable` in $\mathbf{B}$. -/
theorem BProvable.apply_depthSubst {X : Bunch} {A : Formula} (h : BProvable ⟨X, A⟩)
    (d : DepthSubst) (n : ℤ) : BProvable ⟨d.applyBunch n X, d.applyFormula n A⟩ := by
  rw [bProvable_def] at h ⊢
  rcases bDerivableRule_depthSubst_finset h d n with ⟨S, hS, hDer⟩
  have hEmpty : S = ∅ :=
    Finset.eq_empty_of_forall_notMem fun p hp ↦ Finset.notMem_empty p.1 (hS p hp)
  simpa [hEmpty] using hDer

/-- Consecution-form strong depth-substitution invariance of `BProvable`. -/
theorem BProvable.applyConsecution {c : Consecution} (h : BProvable c)
    (d : DepthSubst) (n : ℤ) : BProvable (d.applyConsecution n c) := by
  cases c
  exact h.apply_depthSubst d n

/-- Strong depth-substitution invariance of inductive provability `BProves` in $\mathbf{B}$. -/
theorem BProves.apply_depthSubst {X : Bunch} {A : Formula} (h : BProves ⟨X, A⟩)
    (d : DepthSubst) (n : ℤ) : BProves ⟨d.applyBunch n X, d.applyFormula n A⟩ := by
  rw [← bProvable_iff_bProves] at h ⊢
  exact h.apply_depthSubst d n

/-- Consecution-form strong depth-substitution invariance of `BProves`. -/
theorem BProves.applyConsecution {c : Consecution} (h : BProves c)
    (d : DepthSubst) (n : ℤ) : BProves (d.applyConsecution n c) := by
  cases c
  exact h.apply_depthSubst d n

/-! ### Concrete Non-Vacuity Witnesses for `IsStronglyDepthInvariant` and `IsWeaklyDepthInvariant`
-/

/-- Nonempty proper set of atomic bunches encoding $\mathbf{B}$-provable conditional consecutions
`A ⊢_B B` as `.atomic (A → B)`. -/
def bProvesImpBunchSet : Set Bunch :=
  {X | ∃ A B : Formula, X = .atomic (.imp A B) ∧ BProves ⟨.atomic A, B⟩}

/-- `bProvesImpBunchSet` is nonempty (containing $p_1 \to p_1$) and proper (excluding $p_1$). -/
theorem mem_and_notMem_bProvesImpBunchSet :
    Bunch.atomic (.imp (.atom 1) (.atom 1)) ∈ bProvesImpBunchSet ∧
      Bunch.atomic (.atom 1) ∉ bProvesImpBunchSet := by
  refine ⟨⟨.atom 1, .atom 1, rfl, .id (.atom 1)⟩, ?_⟩
  rintro ⟨A, B, hEq, _⟩
  nomatch hEq

/-- Concrete witness that `bProvesImpBunchSet` is strongly invariant under depth substitutions. -/
theorem isStronglyDepthInvariant_bProvesImpBunchSet :
    IsStronglyDepthInvariant bProvesImpBunchSet := by
  rintro d n _ ⟨A, B, rfl, hAB⟩
  exact ⟨d.applyFormula (n + 1) A, d.applyFormula (n + 1) B, rfl,
    hAB.apply_depthSubst d (n + 1)⟩

/-- Concrete witness that `bProvesImpBunchSet` is weakly invariant under depth substitutions. -/
theorem isWeaklyDepthInvariant_bProvesImpBunchSet :
    IsWeaklyDepthInvariant bProvesImpBunchSet :=
  isWeaklyDepthInvariant_iff_isStronglyDepthInvariant.2
    isStronglyDepthInvariant_bProvesImpBunchSet

end Papers.arxiv_2409_10418
