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

public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2409_10418.Syntax

/-!
# Hilbert Calculi, Bunched Natural Deduction, and Pseudoderivations

Axiomatic Hilbert presentations $\mathbf{hB}, \mathbf{hDR}^-, \mathbf{hDR}, \mathbf{hR}$ on
$\mathcal{L}^-$, derived rules and theorems of $\mathbf{hR}$, bunched natural deduction systems
$\mathbf{B}$ and $\mathbf{R}$, $\mathbf{B}$-pseudoderivations ($\mathbf{Bpd}$),
$\mathbf{B}$-derivations ($\mathbf{Bd}$), $\mathbf{B}$-derivable rules ($\mathbf{Bdr}$),
equivalence `bProvable_iff_bProves`, and two-valued classical Boolean soundness.

## Main declarations

* `Papers.arxiv_2409_10418.HB`, `Papers.arxiv_2409_10418.HDRMinus`,
  `Papers.arxiv_2409_10418.HDR`, `Papers.arxiv_2409_10418.HR`: axiomatic Hilbert systems
  $\mathbf{hB} \subseteq \mathbf{hDR}^- \subseteq \mathbf{hDR} \subseteq \mathbf{hR}$ on
  $\mathcal{L}^-$.
* `Papers.arxiv_2409_10418.HR.contrapose1`, `Papers.arxiv_2409_10418.HR.permutation`,
  `Papers.arxiv_2409_10418.HR.contrapose2`, `Papers.arxiv_2409_10418.HR.conj_imp_conj_right`,
  `Papers.arxiv_2409_10418.HR.conj_imp_conj_left`,
  `Papers.arxiv_2409_10418.HR.neg_imp_neg_right`,
  `Papers.arxiv_2409_10418.HR.neg_imp_neg_left`, `Papers.arxiv_2409_10418.HR.imp_trans`,
  `Papers.arxiv_2409_10418.HR.doubleNeg_intro`,
  `Papers.arxiv_2409_10418.HR.imp_neg_imp_neg_self`: derived theorems and rules of $\mathbf{hR}$.
* `Papers.arxiv_2409_10418.BProves`, `Papers.arxiv_2409_10418.RProves`,
  `Papers.arxiv_2409_10418.BRuleName`, `Papers.arxiv_2409_10418.BPseudoderiv`,
  `Papers.arxiv_2409_10418.IsValidBRuleInstance`, `Papers.arxiv_2409_10418.IsBDeriv`,
  `Papers.arxiv_2409_10418.BDeriv`, `Papers.arxiv_2409_10418.BDerivableRule`,
  `Papers.arxiv_2409_10418.BProvable`: natural deduction and tree-based proof objects with
  `bProvable_iff_bProves`.
* `Papers.arxiv_2409_10418.Formula.evalBool`, `Papers.arxiv_2409_10418.Bunch.evalBool`,
  `Papers.arxiv_2409_10418.Consecution.evalBool`,
  `Papers.arxiv_2409_10418.IsBDeriv.evalBool_root`: Boolean evaluation and soundness of
  $\mathbf{B}$-derivations.

## Source correspondence

* `main4.tex`, Section 1 (`lines 73–253`): `HB`, `\label{fig:cons}`
  (`BProves`, `BRuleName`, `IsValidBRuleInstance`), `HDRMinus`, `HDR`, `HR`, `\label{R}`
  (`RProves`), `hb_subset_hdrMinus`, `hdrMinus_subset_hdr`, `hdr_subset_hr`,
  `bProves_subset_rProves`.
* `main4.tex`, Section 3 (`lines 406–448`): `BRuleName.arity`,
  `BPseudoderiv`, `IsBDeriv`, `BDeriv`, `not_isBDeriv_openLeaf_disj`,
  `not_arityWF_disjE_two_premises`, `not_isBDeriv_invalid_ruleStep`,
  `not_isBDeriv_disjE_three_premises`, `isBDeriv_fusionI_openLeaves`,
  `openLeaves_fusionI_openLeaves`, `BDerivableRule`, `BProvable`, `bProvable_id`,
  `bProvable_iff_bProves`.
* `main4.tex`, Appendix A (`lines 911–922`):
  `\label{contrapose1}` (`HR.contrapose1`), `\label{permutation}` (`HR.permutation`),
  `\label{contrapose2}` (`HR.contrapose2`), `HR.conj_imp_conj_right`, `HR.conj_imp_conj_left`,
  `HR.neg_imp_neg_right`, `HR.neg_imp_neg_left`, `HR.imp_trans`, `HR.doubleNeg_intro`,
  `HR.imp_neg_imp_neg_self`.

## Formalization notes

In Section 3 (`lines 427–435`), the illustrative diagram writes the 4-ary rule label `(\lor E)` on
a node connected to three consecutions ($A \vdash B$, $C \vdash D$, and $A ; C \vdash B \circ D$).
Since `BRuleName.disjE.arity = 4`, that raw tree violates `RawBPseudoderiv.ArityWF`
(`not_arityWF_disjE_two_premises`), whereas labeling the same 3-consecution skeleton with a 3-ary
rule such as `fusionE` (`not_isBDeriv_invalid_ruleStep`) or supplying three open leaves to `disjE`
(`not_isBDeriv_disjE_three_premises`) yields a well-formed member of
$\mathbf{Bpd} \setminus \mathbf{Bd}$.
-/

@[expose] public section

namespace Papers.arxiv_2409_10418

/-! ### Axiomatic Hilbert Systems $\mathbf{hB}, \mathbf{hDR}^-, \mathbf{hDR}, \mathbf{hR}$ -/

/-- Provability in the basic relevant Hilbert system $\mathbf{hB}$ over $\mathcal{L}^-$. -/
inductive HB : FormulaMinus → Prop
  /-- Axiom A1: $A \to A$. -/ | a1 (A : FormulaMinus) : HB (.imp A A)
  /-- Axiom A2: $(A \land B) \to A$. -/ | a2 (A B : FormulaMinus) : HB (.imp (.conj A B) A)
  /-- Axiom A3: $(A \land B) \to B$. -/ | a3 (A B : FormulaMinus) : HB (.imp (.conj A B) B)
  /-- Axiom A4. -/ | a4 (A B C) : HB (.imp (.conj (.imp A B) (.imp A C)) (.imp A (.conj B C)))
  /-- Axiom A5: $A \to (A \lor B)$. -/ | a5 (A B : FormulaMinus) : HB (.imp A (.disj A B))
  /-- Axiom A6: $B \to (A \lor B)$. -/ | a6 (A B : FormulaMinus) : HB (.imp B (.disj A B))
  /-- Axiom A7. -/ | a7 (A B C) : HB (.imp (.conj (.imp A C) (.imp B C)) (.imp (.disj A B) C))
  /-- Axiom A8. -/ | a8 (A B C) : HB (.imp (.conj A (.disj B C)) (.disj (.conj A B) (.conj A C)))
  /-- Axiom A9: $\neg\neg A \to A$. -/ | a9 (A : FormulaMinus) : HB (.imp (.neg (.neg A)) A)
  /-- Rule R1. -/ | r1 {A B} : HB A → HB B → HB (.conj A B)
  /-- Rule R2. -/ | r2 {A B} : HB (.imp A B) → HB A → HB B
  /-- Rule R3. -/ | r3 {A B} : HB (.imp A (.neg B)) → HB (.imp B (.neg A))
  /-- Rule R4. -/ | r4 {A B C D} : HB (.imp A B) → HB (.imp C D) → HB (.imp (.imp B C) (.imp A D))

/-- Provability in $\mathbf{hDR}^-$ over $\mathcal{L}^-$. -/
inductive HDRMinus : FormulaMinus → Prop
  /-- Inclusion of $\mathbf{hB}$. -/ | ofHB {A} : HB A → HDRMinus A
  /-- Contraposition: $(A \to \neg B) \to (B \to \neg A)$. -/
  | axContrapose (A B) : HDRMinus (.imp (.imp A (.neg B)) (.imp B (.neg A)))
  /-- Rule R1. -/ | r1 {A B} : HDRMinus A → HDRMinus B → HDRMinus (.conj A B)
  /-- Rule R2. -/ | r2 {A B} : HDRMinus (.imp A B) → HDRMinus A → HDRMinus B
  /-- Rule R3. -/ | r3 {A B} : HDRMinus (.imp A (.neg B)) → HDRMinus (.imp B (.neg A))
  /-- Rule R4. -/ | r4 {A B C D} :
      HDRMinus (.imp A B) → HDRMinus (.imp C D) → HDRMinus (.imp (.imp B C) (.imp A D))
  /-- Rule R5. -/ | r5 {A} : HDRMinus A → HDRMinus (.neg (.imp A (.neg A)))

/-- Provability in $\mathbf{hDR}$ over $\mathcal{L}^-$. -/
inductive HDR : FormulaMinus → Prop
  /-- Inclusion of $\mathbf{hDR}^-$. -/ | ofHDRMinus {A} : HDRMinus A → HDR A
  /-- Conjunctive transitivity. -/ | axConjTrans (A B C) :
      HDR (.imp (.conj (.imp A B) (.imp B C)) (.imp A C))
  /-- Excluded middle: $A \lor \neg A$. -/ | axExcludedMiddle (A) : HDR (.disj A (.neg A))
  /-- Rule R1. -/ | r1 {A B} : HDR A → HDR B → HDR (.conj A B)
  /-- Rule R2. -/ | r2 {A B} : HDR (.imp A B) → HDR A → HDR B
  /-- Rule R3. -/ | r3 {A B} : HDR (.imp A (.neg B)) → HDR (.imp B (.neg A))
  /-- Rule R4. -/ | r4 {A B C D} :
      HDR (.imp A B) → HDR (.imp C D) → HDR (.imp (.imp B C) (.imp A D))
  /-- Rule R5. -/ | r5 {A} : HDR A → HDR (.neg (.imp A (.neg A)))
  /-- Rule R8. -/ | r8 {A B C} : HDR (.disj C (.imp A B)) → HDR (.disj C A) → HDR (.disj C B)
  /-- Rule R9. -/ | r9 {A C} : HDR (.disj C A) → HDR (.disj C (.neg (.imp A (.neg A))))
  /-- Rule R10. -/ | r10 {A B C D E} :
      HDR (.disj E (.imp A B)) → HDR (.disj E (.imp C D)) →
        HDR (.disj E (.imp (.imp B C) (.imp A D)))

/-- Provability in $\mathbf{hR}$ over $\mathcal{L}^-$. -/
inductive HR : FormulaMinus → Prop
  /-- Inclusion of $\mathbf{hDR}$. -/ | ofHDR {A} : HDR A → HR A
  /-- Axiom A11 (suffixing). -/ | a11 (A B C) : HR (.imp (.imp A B) (.imp (.imp B C) (.imp A C)))
  /-- Axiom A12 (prefixing). -/ | a12 (A B C) : HR (.imp (.imp A B) (.imp (.imp C A) (.imp C B)))
  /-- Axiom A13 (contraction). -/ | a13 (A B) : HR (.imp (.imp A (.imp A B)) (.imp A B))
  /-- Axiom A14 (assertion). -/ | a14 (A B) : HR (.imp A (.imp (.imp A B) B))
  /-- Rule R1. -/ | r1 {A B} : HR A → HR B → HR (.conj A B)
  /-- Rule R2. -/ | r2 {A B} : HR (.imp A B) → HR A → HR B
  /-- Rule R3. -/ | r3 {A B} : HR (.imp A (.neg B)) → HR (.imp B (.neg A))
  /-- Rule R4. -/ | r4 {A B C D} : HR (.imp A B) → HR (.imp C D) → HR (.imp (.imp B C) (.imp A D))
  /-- Rule R5. -/ | r5 {A} : HR A → HR (.neg (.imp A (.neg A)))
  /-- Rule R8. -/ | r8 {A B C} : HR (.disj C (.imp A B)) → HR (.disj C A) → HR (.disj C B)
  /-- Rule R9. -/ | r9 {A C} : HR (.disj C A) → HR (.disj C (.neg (.imp A (.neg A))))
  /-- Rule R10. -/ | r10 {A B C D E} :
      HR (.disj E (.imp A B)) → HR (.disj E (.imp C D)) →
        HR (.disj E (.imp (.imp B C) (.imp A D)))

/-- Every theorem of $\mathbf{hB}$ is a theorem of $\mathbf{hDR}^-$. -/
theorem HB.toHDRMinus {A : FormulaMinus} (h : HB A) : HDRMinus A := .ofHB h
/-- Containment $\mathbf{hB} \subseteq \mathbf{hDR}^-$. -/
theorem hb_subset_hdrMinus : {A | HB A} ⊆ {A | HDRMinus A} := fun _ h => h.toHDRMinus
/-- Every theorem of $\mathbf{hDR}^-$ is a theorem of $\mathbf{hDR}$. -/
theorem HDRMinus.toHDR {A : FormulaMinus} (h : HDRMinus A) : HDR A := .ofHDRMinus h
/-- Containment $\mathbf{hDR}^- \subseteq \mathbf{hDR}$. -/
theorem hdrMinus_subset_hdr : {A | HDRMinus A} ⊆ {A | HDR A} := fun _ h => h.toHDR
/-- Every theorem of $\mathbf{hDR}$ is a theorem of $\mathbf{hR}$. -/
theorem HDR.toHR {A : FormulaMinus} (h : HDR A) : HR A := .ofHDR h
/-- Containment $\mathbf{hDR} \subseteq \mathbf{hR}$. -/
theorem hdr_subset_hr : {A | HDR A} ⊆ {A | HR A} := fun _ h => h.toHR

/-! ### Derived Rules and Theorems of $\mathbf{hR}$ -/

namespace HR
/-- Axiom A1 in $\mathbf{hR}$. -/
theorem a1 (A : FormulaMinus) : HR (.imp A A) := (HB.a1 A).toHDRMinus.toHDR.toHR
/-- Axiom A2 in $\mathbf{hR}$. -/
theorem a2 (A B : FormulaMinus) : HR (.imp (.conj A B) A) := (HB.a2 A B).toHDRMinus.toHDR.toHR
/-- Axiom A3 in $\mathbf{hR}$. -/
theorem a3 (A B : FormulaMinus) : HR (.imp (.conj A B) B) := (HB.a3 A B).toHDRMinus.toHDR.toHR
/-- Axiom A4 in $\mathbf{hR}$. -/
theorem a4 (A B C : FormulaMinus) :
    HR (.imp (.conj (.imp A B) (.imp A C)) (.imp A (.conj B C))) :=
  (HB.a4 A B C).toHDRMinus.toHDR.toHR
/-- Axiom A9 in $\mathbf{hR}$. -/
theorem a9 (A : FormulaMinus) : HR (.imp (.neg (.neg A)) A) := (HB.a9 A).toHDRMinus.toHDR.toHR
/-- Contraposition axiom schema in $\mathbf{hR}$. -/
theorem axContrapose (A B : FormulaMinus) : HR (.imp (.imp A (.neg B)) (.imp B (.neg A))) :=
  (HDRMinus.axContrapose A B).toHDR.toHR
/-- Double negation introduction $A \to \neg\neg A$ in $\mathbf{hR}$. -/
theorem doubleNeg_intro (A : FormulaMinus) : HR (.imp A (.neg (.neg A))) := r3 (a1 (.neg A))
/-- Transitivity of implication in $\mathbf{hR}$. -/
theorem imp_trans {A B C : FormulaMinus}
    (hAB : HR (.imp A B)) (hBC : HR (.imp B C)) : HR (.imp A C) := r2 (r2 (a11 A B C) hAB) hBC
/-- Contraposition from negated antecedent in $\mathbf{hR}$. -/
theorem contrapose1 {A B : FormulaMinus} (h : HR (.imp (.neg A) B)) : HR (.imp (.neg B) A) :=
  imp_trans (r3 (imp_trans h (doubleNeg_intro B))) (a9 A)
/-- Permutation of antecedents in $\mathbf{hR}$. -/
theorem permutation {A B C : FormulaMinus}
    (h : HR (.imp A (.imp B C))) : HR (.imp B (.imp A C)) := imp_trans (a14 B C) (r4 h (a1 C))
/-- Nested contraposition in $\mathbf{hR}$. -/
theorem contrapose2 {A B C : FormulaMinus}
    (h : HR (.imp A (.imp (.neg B) (.neg C)))) : HR (.imp A (.imp C B)) :=
  imp_trans h (imp_trans (axContrapose (.neg B) C) (r2 (a12 (.neg (.neg B)) B C) (a9 B)))
/-- Right conjunction monotonicity in $\mathbf{hR}$. -/
theorem conj_imp_conj_right {A B : FormulaMinus}
    (h : HR (.imp A B)) (C : FormulaMinus) : HR (.imp (.conj A C) (.conj B C)) :=
  r2 (a4 (.conj A C) B C) (r1 (imp_trans (a2 A C) h) (a3 A C))
/-- Left conjunction monotonicity in $\mathbf{hR}$. -/
theorem conj_imp_conj_left {A B : FormulaMinus}
    (h : HR (.imp A B)) (C : FormulaMinus) : HR (.imp (.conj C A) (.conj C B)) :=
  r2 (a4 (.conj C A) C B) (r1 (a2 C A) (imp_trans (a3 C A) h))
/-- Left monotonicity of $\neg(A \to \neg C)$ in $\mathbf{hR}$. -/
theorem neg_imp_neg_right {A B : FormulaMinus} (h : HR (.imp A B)) (C : FormulaMinus) :
    HR (.imp (.neg (.imp A (.neg C))) (.neg (.imp B (.neg C)))) :=
  r3 (imp_trans (r4 h (a1 (.neg C))) (doubleNeg_intro (.imp A (.neg C))))
/-- Right monotonicity of $\neg(C \to \neg A)$ in $\mathbf{hR}$. -/
theorem neg_imp_neg_left {A B : FormulaMinus} (h : HR (.imp A B)) (C : FormulaMinus) :
    HR (.imp (.neg (.imp C (.neg A))) (.neg (.imp C (.neg B)))) :=
  r3 (imp_trans (r4 (a1 C) (r3 (imp_trans h (doubleNeg_intro B))))
    (doubleNeg_intro (.imp C (.neg A))))
/-- Self-incompatibility implication $A \to \neg(A \to \neg A)$ in $\mathbf{hR}$. -/
theorem imp_neg_imp_neg_self (A : FormulaMinus) : HR (.imp A (.neg (.imp A (.neg A)))) :=
  r2 (a13 A (.neg (.imp A (.neg A))))
    (imp_trans (permutation (a1 (.imp A (.neg A)))) (axContrapose (.imp A (.neg A)) A))
end HR

/-! ### Bunched Natural Deduction Systems $\mathbf{B}$ and $\mathbf{R}$ -/

/-- Inductive provability of consecutions in the bunched natural deduction system $\mathbf{B}$. -/
inductive BProves : Consecution → Prop
  /-- `(id)`. -/ | id (A : Formula) : BProves ⟨.atomic A, A⟩
  /-- `(→I)`. -/ | impI {X A B} : BProves ⟨.semi X (.atomic A), B⟩ → BProves ⟨X, .imp A B⟩
  /-- `(→E)`. -/ | impE {X Y A B} : BProves ⟨X, .imp A B⟩ → BProves ⟨Y, A⟩ → BProves ⟨.semi X Y, B⟩
  /-- `(∨I₁)`. -/ | disjI1 {X A B} : BProves ⟨X, A⟩ → BProves ⟨X, .disj A B⟩
  /-- `(∨I₂)`. -/ | disjI2 {X A B} : BProves ⟨X, B⟩ → BProves ⟨X, .disj A B⟩
  /-- `(∨E)`. -/ | disjE {X : Bunch} {Y : BunchCtx} {A B C : Formula} :
      BProves ⟨X, .disj A B⟩ → BProves ⟨Y.fill (.atomic A), C⟩ →
        BProves ⟨Y.fill (.atomic B), C⟩ → BProves ⟨Y.fill X, C⟩
  /-- `(∧I)`. -/ | conjI {X Y A B} :
      BProves ⟨X, A⟩ → BProves ⟨Y, B⟩ → BProves ⟨.comma X Y, .conj A B⟩
  /-- `(∧E)`. -/ | conjE {X : Bunch} {Y : BunchCtx} {A B C : Formula} :
      BProves ⟨X, .conj A B⟩ → BProves ⟨Y.fill (.comma (.atomic A) (.atomic B)), C⟩ →
        BProves ⟨Y.fill X, C⟩
  /-- `(∘I)`. -/ | fusionI {X Y A B} :
      BProves ⟨X, A⟩ → BProves ⟨Y, B⟩ → BProves ⟨.semi X Y, .fusion A B⟩
  /-- `(∘E)`. -/ | fusionE {X : Bunch} {Y : BunchCtx} {A B C : Formula} :
      BProves ⟨X, .fusion A B⟩ → BProves ⟨Y.fill (.semi (.atomic A) (.atomic B)), C⟩ →
        BProves ⟨Y.fill X, C⟩
  /-- `(¬I)`. -/ | negI {X A B} : BProves ⟨X, B⟩ → BProves ⟨.atomic A, .neg B⟩ → BProves ⟨X, .neg A⟩
  /-- `(¬E)`. -/ | negE {X A} : BProves ⟨X, .neg (.neg A)⟩ → BProves ⟨X, A⟩
  /-- `[Cut]`. -/ | cut {X : Bunch} {Y : BunchCtx} {A B : Formula} :
      BProves ⟨X, A⟩ → BProves ⟨Y.fill (.atomic A), B⟩ → BProves ⟨Y.fill X, B⟩
  /-- `(eB)`. -/ | eB {W : BunchCtx} {X Y Z A} :
      BProves ⟨W.fill (.comma X (.comma Y Z)), A⟩ → BProves ⟨W.fill (.comma (.comma X Y) Z), A⟩
  /-- `(eC)`. -/ | eC {W : BunchCtx} {X Y A} :
      BProves ⟨W.fill (.comma X Y), A⟩ → BProves ⟨W.fill (.comma Y X), A⟩
  /-- `(eW)`. -/ | eW {W : BunchCtx} {X A} :
      BProves ⟨W.fill (.comma X X), A⟩ → BProves ⟨W.fill X, A⟩
  /-- `(eK)`. -/ | eK {W : BunchCtx} {X Y A} :
      BProves ⟨W.fill X, A⟩ → BProves ⟨W.fill (.comma X Y), A⟩

/-- Inductive provability of consecutions in the bunched natural deduction system $\mathbf{R}$,
extending $\mathbf{B}$ with `(¬I₂)`, `(B)`, `(C)`, and `(W)`. -/
inductive RProves : Consecution → Prop
  /-- `(id)`. -/ | id (A : Formula) : RProves ⟨.atomic A, A⟩
  /-- `(→I)`. -/ | impI {X A B} : RProves ⟨.semi X (.atomic A), B⟩ → RProves ⟨X, .imp A B⟩
  /-- `(→E)`. -/ | impE {X Y A B} : RProves ⟨X, .imp A B⟩ → RProves ⟨Y, A⟩ → RProves ⟨.semi X Y, B⟩
  /-- `(∨I₁)`. -/ | disjI1 {X A B} : RProves ⟨X, A⟩ → RProves ⟨X, .disj A B⟩
  /-- `(∨I₂)`. -/ | disjI2 {X A B} : RProves ⟨X, B⟩ → RProves ⟨X, .disj A B⟩
  /-- `(∨E)`. -/ | disjE {X : Bunch} {Y : BunchCtx} {A B C : Formula} :
      RProves ⟨X, .disj A B⟩ → RProves ⟨Y.fill (.atomic A), C⟩ →
        RProves ⟨Y.fill (.atomic B), C⟩ → RProves ⟨Y.fill X, C⟩
  /-- `(∧I)`. -/ | conjI {X Y A B} :
      RProves ⟨X, A⟩ → RProves ⟨Y, B⟩ → RProves ⟨.comma X Y, .conj A B⟩
  /-- `(∧E)`. -/ | conjE {X : Bunch} {Y : BunchCtx} {A B C : Formula} :
      RProves ⟨X, .conj A B⟩ → RProves ⟨Y.fill (.comma (.atomic A) (.atomic B)), C⟩ →
        RProves ⟨Y.fill X, C⟩
  /-- `(∘I)`. -/ | fusionI {X Y A B} :
      RProves ⟨X, A⟩ → RProves ⟨Y, B⟩ → RProves ⟨.semi X Y, .fusion A B⟩
  /-- `(∘E)`. -/ | fusionE {X : Bunch} {Y : BunchCtx} {A B C : Formula} :
      RProves ⟨X, .fusion A B⟩ → RProves ⟨Y.fill (.semi (.atomic A) (.atomic B)), C⟩ →
        RProves ⟨Y.fill X, C⟩
  /-- `(¬I)`. -/ | negI {X A B} : RProves ⟨X, B⟩ → RProves ⟨.atomic A, .neg B⟩ → RProves ⟨X, .neg A⟩
  /-- `(¬I₂)`. -/ | negI2 {X Y A B} :
      RProves ⟨.semi X (.atomic A), .neg B⟩ → RProves ⟨Y, B⟩ → RProves ⟨.semi X Y, .neg A⟩
  /-- `(¬E)`. -/ | negE {X A} : RProves ⟨X, .neg (.neg A)⟩ → RProves ⟨X, A⟩
  /-- `[Cut]`. -/ | cut {X : Bunch} {Y : BunchCtx} {A B : Formula} :
      RProves ⟨X, A⟩ → RProves ⟨Y.fill (.atomic A), B⟩ → RProves ⟨Y.fill X, B⟩
  /-- `(eB)`. -/ | eB {W : BunchCtx} {X Y Z A} :
      RProves ⟨W.fill (.comma X (.comma Y Z)), A⟩ → RProves ⟨W.fill (.comma (.comma X Y) Z), A⟩
  /-- `(eC)`. -/ | eC {W : BunchCtx} {X Y A} :
      RProves ⟨W.fill (.comma X Y), A⟩ → RProves ⟨W.fill (.comma Y X), A⟩
  /-- `(eW)`. -/ | eW {W : BunchCtx} {X A} :
      RProves ⟨W.fill (.comma X X), A⟩ → RProves ⟨W.fill X, A⟩
  /-- `(eK)`. -/ | eK {W : BunchCtx} {X Y A} :
      RProves ⟨W.fill X, A⟩ → RProves ⟨W.fill (.comma X Y), A⟩
  /-- `(B)`. -/ | b {W : BunchCtx} {X Y Z A} :
      RProves ⟨W.fill (.semi X (.semi Y Z)), A⟩ → RProves ⟨W.fill (.semi (.semi X Y) Z), A⟩
  /-- `(C)`. -/ | c {W : BunchCtx} {X Y A} :
      RProves ⟨W.fill (.semi X Y), A⟩ → RProves ⟨W.fill (.semi Y X), A⟩
  /-- `(W)`. -/ | w {W : BunchCtx} {X A} : RProves ⟨W.fill (.semi X X), A⟩ → RProves ⟨W.fill X, A⟩

/-- Every consecution provable in $\mathbf{B}$ is provable in $\mathbf{R}$. -/
theorem BProves.toRProves {c : Consecution} (h : BProves c) : RProves c := by
  induction h with
  | id A => exact .id A | impI _ ih => exact .impI ih | impE _ _ ih₁ ih₂ => exact .impE ih₁ ih₂
  | disjI1 _ ih => exact .disjI1 ih | disjI2 _ ih => exact .disjI2 ih
  | disjE _ _ _ ih₁ ih₂ ih₃ => exact .disjE ih₁ ih₂ ih₃
  | conjI _ _ ih₁ ih₂ => exact .conjI ih₁ ih₂ | conjE _ _ ih₁ ih₂ => exact .conjE ih₁ ih₂
  | fusionI _ _ ih₁ ih₂ => exact .fusionI ih₁ ih₂ | fusionE _ _ ih₁ ih₂ => exact .fusionE ih₁ ih₂
  | negI _ _ ih₁ ih₂ => exact .negI ih₁ ih₂ | negE _ ih => exact .negE ih
  | cut _ _ ih₁ ih₂ => exact .cut ih₁ ih₂ | eB _ ih => exact .eB ih | eC _ ih => exact .eC ih
  | eW _ ih => exact .eW ih | eK _ ih => exact .eK ih

/-- Containment $\mathbf{B} \subseteq \mathbf{R}$ of provable consecutions. -/
theorem bProves_subset_rProves : {c | BProves c} ⊆ {c | RProves c} := fun _ h => h.toRProves

/-! ### Rule Names, Pseudoderivations ($\mathbf{Bpd}$), and Derivations ($\mathbf{Bd}$) -/

/-- Enumeration of the seventeen inference rule names of the bunched natural deduction system
$\mathbf{B}$. -/
inductive BRuleName : Type
  /-- Identity `(id)`. -/ | id
  /-- Implication introduction `(→I)`. -/ | impI
  /-- Implication elimination `(→E)`. -/ | impE
  /-- Left disjunction introduction `(∨I₁)`. -/ | disjI1
  /-- Right disjunction introduction `(∨I₂)`. -/ | disjI2
  /-- Disjunction elimination `(∨E)`. -/ | disjE
  /-- Conjunction introduction `(∧I)`. -/ | conjI
  /-- Conjunction elimination `(∧E)`. -/ | conjE
  /-- Fusion introduction `(∘I)`. -/ | fusionI
  /-- Fusion elimination `(∘E)`. -/ | fusionE
  /-- Negation introduction `(¬I)`. -/ | negI
  /-- Double negation elimination `(¬E)`. -/ | negE
  /-- Cut rule `[Cut]`. -/ | cut
  /-- Extensional associativity `(eB)`. -/ | eB
  /-- Extensional commutativity `(eC)`. -/ | eC
  /-- Extensional contraction `(eW)`. -/ | eW
  /-- Extensional weakening `(eK)`. -/ | eK
  deriving DecidableEq

/-- Total number of consecutions (premises plus conclusion) occurring in a rule of $\mathbf{B}$. -/
@[reducible] def BRuleName.arity : BRuleName → ℕ
  | .id => 1
  | .impI | .disjI1 | .disjI2 | .negE | .eB | .eC | .eW | .eK => 2
  | .impE | .conjI | .conjE | .fusionI | .fusionE | .negI | .cut => 3
  | .disjE => 4

@[grind =] theorem BRuleName.arity_id : BRuleName.id.arity = 1 := rfl
@[grind =] theorem BRuleName.arity_impI : BRuleName.impI.arity = 2 := rfl
@[grind =] theorem BRuleName.arity_impE : BRuleName.impE.arity = 3 := rfl
@[grind =] theorem BRuleName.arity_disjI1 : BRuleName.disjI1.arity = 2 := rfl
@[grind =] theorem BRuleName.arity_disjI2 : BRuleName.disjI2.arity = 2 := rfl
@[grind =] theorem BRuleName.arity_disjE : BRuleName.disjE.arity = 4 := rfl
@[grind =] theorem BRuleName.arity_conjI : BRuleName.conjI.arity = 3 := rfl
@[grind =] theorem BRuleName.arity_conjE : BRuleName.conjE.arity = 3 := rfl
@[grind =] theorem BRuleName.arity_fusionI : BRuleName.fusionI.arity = 3 := rfl
@[grind =] theorem BRuleName.arity_fusionE : BRuleName.fusionE.arity = 3 := rfl
@[grind =] theorem BRuleName.arity_negI : BRuleName.negI.arity = 3 := rfl
@[grind =] theorem BRuleName.arity_negE : BRuleName.negE.arity = 2 := rfl
@[grind =] theorem BRuleName.arity_cut : BRuleName.cut.arity = 3 := rfl
@[grind =] theorem BRuleName.arity_eB : BRuleName.eB.arity = 2 := rfl
@[grind =] theorem BRuleName.arity_eC : BRuleName.eC.arity = 2 := rfl
@[grind =] theorem BRuleName.arity_eW : BRuleName.eW.arity = 2 := rfl
@[grind =] theorem BRuleName.arity_eK : BRuleName.eK.arity = 2 := rfl

/-- Predicate specifying when a rule label `r`, list of premise consecutions `premRoots`, and
conclusion consecution `concl` form a valid instance of rule `r` in $\mathbf{B}$. -/
def IsValidBRuleInstance (r : BRuleName) (premRoots : List Consecution)
    (concl : Consecution) : Prop :=
  match r with
  | .id => premRoots = [] ∧ ∃ A : Formula, concl = ⟨.atomic A, A⟩
  | .impI => ∃ X A B, premRoots = [⟨.semi X (.atomic A), B⟩] ∧ concl = ⟨X, .imp A B⟩
  | .impE => ∃ X Y A B, premRoots = [⟨X, .imp A B⟩, ⟨Y, A⟩] ∧ concl = ⟨.semi X Y, B⟩
  | .disjI1 => ∃ X A B, premRoots = [⟨X, A⟩] ∧ concl = ⟨X, .disj A B⟩
  | .disjI2 => ∃ X A B, premRoots = [⟨X, B⟩] ∧ concl = ⟨X, .disj A B⟩
  | .disjE => ∃ (X : Bunch) (Y : BunchCtx) (A B C : Formula),
      premRoots = [⟨X, .disj A B⟩, ⟨Y.fill (.atomic A), C⟩, ⟨Y.fill (.atomic B), C⟩] ∧
        concl = ⟨Y.fill X, C⟩
  | .conjI => ∃ X Y A B, premRoots = [⟨X, A⟩, ⟨Y, B⟩] ∧ concl = ⟨.comma X Y, .conj A B⟩
  | .conjE => ∃ (X : Bunch) (Y : BunchCtx) (A B C : Formula),
      premRoots = [⟨X, .conj A B⟩, ⟨Y.fill (.comma (.atomic A) (.atomic B)), C⟩] ∧
        concl = ⟨Y.fill X, C⟩
  | .fusionI => ∃ X Y A B, premRoots = [⟨X, A⟩, ⟨Y, B⟩] ∧ concl = ⟨.semi X Y, .fusion A B⟩
  | .fusionE => ∃ (X : Bunch) (Y : BunchCtx) (A B C : Formula),
      premRoots = [⟨X, .fusion A B⟩, ⟨Y.fill (.semi (.atomic A) (.atomic B)), C⟩] ∧
        concl = ⟨Y.fill X, C⟩
  | .negI => ∃ X A B, premRoots = [⟨X, B⟩, ⟨.atomic A, .neg B⟩] ∧ concl = ⟨X, .neg A⟩
  | .negE => ∃ X A, premRoots = [⟨X, .neg (.neg A)⟩] ∧ concl = ⟨X, A⟩
  | .cut => ∃ (X : Bunch) (Y : BunchCtx) (A B : Formula),
      premRoots = [⟨X, A⟩, ⟨Y.fill (.atomic A), B⟩] ∧ concl = ⟨Y.fill X, B⟩
  | .eB => ∃ (W : BunchCtx) (X Y Z : Bunch) (A : Formula),
      premRoots = [⟨W.fill (.comma X (.comma Y Z)), A⟩] ∧
        concl = ⟨W.fill (.comma (.comma X Y) Z), A⟩
  | .eC => ∃ (W : BunchCtx) (X Y : Bunch) (A : Formula),
      premRoots = [⟨W.fill (.comma X Y), A⟩] ∧ concl = ⟨W.fill (.comma Y X), A⟩
  | .eW => ∃ (W : BunchCtx) (X : Bunch) (A : Formula),
      premRoots = [⟨W.fill (.comma X X), A⟩] ∧ concl = ⟨W.fill X, A⟩
  | .eK => ∃ (W : BunchCtx) (X Y : Bunch) (A : Formula),
      premRoots = [⟨W.fill X, A⟩] ∧ concl = ⟨W.fill (.comma X Y), A⟩

/-- Underlying unchecked consecution/rule rose tree for `BPseudoderiv`. -/
inductive RawBPseudoderiv : Type
  /-- Open leaf. -/ | openLeaf (c : Consecution)
  /-- Rule step. -/ | ruleStep (c : Consecution) (r : BRuleName) (premises : List RawBPseudoderiv)

/-- Recursive arity well-formedness of a `RawBPseudoderiv`. -/
def RawBPseudoderiv.ArityWF : RawBPseudoderiv → Prop
  | .openLeaf _ => True | .ruleStep _ r ps => ps.length + 1 = r.arity ∧ arityWFList ps
where
  /-- Conjunction of `ArityWF` across raw subtrees. -/
  arityWFList : List RawBPseudoderiv → Prop | [] => True | T :: Ts => T.ArityWF ∧ arityWFList Ts

/-- Root consecution of a `RawBPseudoderiv`. -/
def RawBPseudoderiv.root : RawBPseudoderiv → Consecution | .openLeaf c | .ruleStep c _ _ => c
/-- Whether a `RawBPseudoderiv` contains at least one rule-labeled node. -/
def RawBPseudoderiv.hasRuleNode : RawBPseudoderiv → Prop
  | .openLeaf _ => False | .ruleStep _ _ _ => True

/-- Ordered list of open consecution leaves of a `RawBPseudoderiv`. -/
def RawBPseudoderiv.openLeafList : RawBPseudoderiv → List Consecution
  | .openLeaf c => [c] | .ruleStep _ _ ps => openLeafListAux ps
where
  /-- Concatenate open leaf lists across raw premise subtrees. -/
  openLeafListAux : List RawBPseudoderiv → List Consecution
    | [] => [] | T :: Ts => T.openLeafList ++ openLeafListAux Ts

/-- Recursive rule validity on `RawBPseudoderiv`. -/
def RawBPseudoderiv.AllRulesValid : RawBPseudoderiv → Prop
  | .openLeaf _ => True
  | .ruleStep c r ps => IsValidBRuleInstance r (ps.map RawBPseudoderiv.root) c ∧ allValidAux ps
where
  /-- Conjunction of `AllRulesValid` across raw premise subtrees. -/
  allValidAux : List RawBPseudoderiv → Prop
    | [] => True | T :: Ts => T.AllRulesValid ∧ allValidAux Ts

/-- A $\mathbf{B}$-pseudoderivation ($\mathbf{Bpd}$): a finite alternating consecution/rule tree
rooted at a consecution in which every rule node `r` connects to `r.arity` consecutions (`premises`
plus `c`). -/
@[ext]
structure BPseudoderiv : Type where
  /-- Underlying consecution/rule rose tree. -/ raw : RawBPseudoderiv
  /-- Proof that every rule node in `raw` respects `BRuleName.arity`. -/ arityWF : raw.ArityWF

namespace BPseudoderiv

/-- Unjustified open consecution leaf in $\mathbf{Bpd}$. -/
def openLeaf (c : Consecution) : BPseudoderiv := ⟨.openLeaf c, trivial⟩

/-- Helper proving `arityWFList` for mapped `BPseudoderiv` lists. -/
theorem arityWFList_map_raw :
    ∀ (ps : List BPseudoderiv), RawBPseudoderiv.ArityWF.arityWFList (ps.map BPseudoderiv.raw)
  | [] => trivial | T :: Ts => ⟨T.arityWF, arityWFList_map_raw Ts⟩

/-- Conclusion consecution `c` connected to rule `r` and `premises` matching `r.arity`. -/
def ruleStep (c : Consecution) (r : BRuleName) (premises : List BPseudoderiv)
    (harity : premises.length + 1 = r.arity) : BPseudoderiv :=
  ⟨.ruleStep c r (premises.map BPseudoderiv.raw),
    ⟨by simpa only [List.length_map] using harity, arityWFList_map_raw premises⟩⟩

/-- Bundle a `List RawBPseudoderiv` together with `arityWFList` into `List BPseudoderiv`. -/
def attachRawList :
    (ps : List RawBPseudoderiv) → RawBPseudoderiv.ArityWF.arityWFList ps → List BPseudoderiv
  | [], _ => [] | T :: Ts, h => ⟨T, h.1⟩ :: attachRawList Ts h.2

private lemma map_raw_attachRawList :
    ∀ (ps : List RawBPseudoderiv) (h : RawBPseudoderiv.ArityWF.arityWFList ps),
      (attachRawList ps h).map BPseudoderiv.raw = ps
  | [], _ => rfl | _ :: Ts, h => congrArg (_ :: ·) (map_raw_attachRawList Ts h.2)

private lemma attachRawList_map_raw :
    ∀ (ps : List BPseudoderiv) (h : RawBPseudoderiv.ArityWF.arityWFList (ps.map BPseudoderiv.raw)),
      attachRawList (ps.map BPseudoderiv.raw) h = ps
  | [], _ => rfl | ⟨_, _⟩ :: Ts, h => congrArg (_ :: ·) (attachRawList_map_raw Ts h.2)

/-- Structural recursion principle on `BPseudoderiv` into any target type `β`. -/
def fold {β : Type*} (onLeaf : Consecution → β)
    (onStep : (c : Consecution) → (r : BRuleName) → (premises : List BPseudoderiv) →
      premises.length + 1 = r.arity → List β → β) (T : BPseudoderiv) : β :=
  go T.raw T.arityWF
where
  /-- Structural traversal on `RawBPseudoderiv`. -/
  go : (R : RawBPseudoderiv) → R.ArityWF → β
    | .openLeaf c, _ => onLeaf c
    | .ruleStep c r ps, h =>
        onStep c r (attachRawList ps h.2)
          (by
            rw [← List.length_map BPseudoderiv.raw, map_raw_attachRawList]
            exact h.1)
          (goList ps h.2)
  /-- Structural traversal across raw premise lists. -/
  goList : (ps : List RawBPseudoderiv) → RawBPseudoderiv.ArityWF.arityWFList ps → List β
    | [], _ => [] | R :: Rs, h => go R h.1 :: goList Rs h.2

private lemma fold_goList_map_raw {β : Type*} (onLeaf : Consecution → β)
    (onStep : (c : Consecution) → (r : BRuleName) → (premises : List BPseudoderiv) →
      premises.length + 1 = r.arity → List β → β) :
    ∀ (ps : List BPseudoderiv) (h : RawBPseudoderiv.ArityWF.arityWFList (ps.map BPseudoderiv.raw)),
      fold.goList onLeaf onStep (ps.map BPseudoderiv.raw) h = ps.map (fold onLeaf onStep)
  | [], _ => rfl | _ :: Ts, h => congrArg (_ :: ·) (fold_goList_map_raw onLeaf onStep Ts h.2)

@[simp, grind =] theorem fold_openLeaf {β : Type*} (onLeaf : Consecution → β)
    (onStep : (c : Consecution) → (r : BRuleName) → (premises : List BPseudoderiv) →
      premises.length + 1 = r.arity → List β → β) (c : Consecution) :
    (openLeaf c).fold onLeaf onStep = onLeaf c := rfl

private lemma congr_onStep {β : Type*}
    (onStep : (c : Consecution) → (r : BRuleName) → (ps : List BPseudoderiv) →
      ps.length + 1 = r.arity → List β → β)
    (c : Consecution) (r : BRuleName) {ps₁ ps₂ : List BPseudoderiv} (hEq : ps₁ = ps₂)
    (h₁ : ps₁.length + 1 = r.arity) (h₂ : ps₂.length + 1 = r.arity) (xs : List β) :
    onStep c r ps₁ h₁ xs = onStep c r ps₂ h₂ xs := by
  subst hEq
  rfl

@[simp, grind =] theorem fold_ruleStep {β : Type*} (onLeaf : Consecution → β)
    (onStep : (c : Consecution) → (r : BRuleName) → (premises : List BPseudoderiv) →
      premises.length + 1 = r.arity → List β → β)
    (c : Consecution) (r : BRuleName) (premises : List BPseudoderiv)
    (harity : premises.length + 1 = r.arity) :
    (ruleStep c r premises harity).fold onLeaf onStep =
      onStep c r premises harity (premises.map (fold onLeaf onStep)) := by
  simp only [fold, ruleStep, fold.go, fold_goList_map_raw]
  exact congr_onStep onStep c r (attachRawList_map_raw premises _) _ harity _

/-- Induction principle for `BPseudoderiv` across all members of `premises`. -/
theorem induct {motive : BPseudoderiv → Prop}
    (hLeaf : ∀ c : Consecution, motive (.openLeaf c))
    (hStep : ∀ (c : Consecution) (r : BRuleName) (premises : List BPseudoderiv)
      (harity : premises.length + 1 = r.arity),
      (∀ S ∈ premises, motive S) → motive (.ruleStep c r premises harity))
    (T : BPseudoderiv) : motive T :=
  go T.raw T.arityWF
where
  go : (R : RawBPseudoderiv) → (h : R.ArityWF) → motive ⟨R, h⟩
    | .openLeaf c, _ => hLeaf c
    | .ruleStep c r ps, h => by
        have hLen : (attachRawList ps h.2).length + 1 = r.arity := by
          rw [← List.length_map BPseudoderiv.raw, map_raw_attachRawList]
          exact h.1
        have hEq : BPseudoderiv.ruleStep c r (attachRawList ps h.2) hLen =
            ⟨.ruleStep c r ps, h⟩ := by
          ext1
          simp [ruleStep, map_raw_attachRawList]
        exact hEq ▸ hStep c r (attachRawList ps h.2) hLen (goList ps h.2)
  goList : (ps : List RawBPseudoderiv) → (h : RawBPseudoderiv.ArityWF.arityWFList ps) →
      ∀ S ∈ attachRawList ps h, motive S
    | [], _, _, hMem => nomatch hMem
    | R :: Rs, h, S, hMem =>
        (List.mem_cons.1 hMem).elim (fun hEq => hEq ▸ go R h.1) (goList Rs h.2 S)

/-- Root consecution of a $\mathbf{B}$-pseudoderivation. -/
def root (T : BPseudoderiv) : Consecution := T.raw.root

@[simp, grind =] theorem root_openLeaf (c : Consecution) : (openLeaf c).root = c := rfl
@[simp, grind =] theorem root_ruleStep (c : Consecution) (r : BRuleName)
    (premises : List BPseudoderiv) (harity : premises.length + 1 = r.arity) :
    (ruleStep c r premises harity).root = c := rfl

/-- Whether a $\mathbf{B}$-pseudoderivation contains at least one rule-labeled node. -/
def hasRuleNode (T : BPseudoderiv) : Prop := T.raw.hasRuleNode

@[simp] theorem not_hasRuleNode_openLeaf (c : Consecution) : ¬ (openLeaf c).hasRuleNode := id
@[simp] theorem hasRuleNode_ruleStep (c : Consecution) (r : BRuleName)
    (premises : List BPseudoderiv) (harity : premises.length + 1 = r.arity) :
    (ruleStep c r premises harity).hasRuleNode := trivial

/-- Ordered list of open consecution leaves of a $\mathbf{B}$-pseudoderivation. -/
def openLeafList (T : BPseudoderiv) : List Consecution := T.raw.openLeafList

private lemma openLeafListAux_map_raw :
    ∀ (ps : List BPseudoderiv),
      RawBPseudoderiv.openLeafList.openLeafListAux (ps.map BPseudoderiv.raw) =
        ps.flatMap openLeafList
  | [] => rfl | T :: Ts => congrArg (T.openLeafList ++ ·) (openLeafListAux_map_raw Ts)

@[simp, grind =] theorem openLeafList_openLeaf (c : Consecution) :
    (openLeaf c).openLeafList = [c] := rfl
@[simp, grind =] theorem openLeafList_ruleStep (c : Consecution) (r : BRuleName)
    (premises : List BPseudoderiv) (harity : premises.length + 1 = r.arity) :
    (ruleStep c r premises harity).openLeafList = premises.flatMap openLeafList :=
  openLeafListAux_map_raw premises

/-- Finite set of open consecution leaves of a $\mathbf{B}$-pseudoderivation. -/
def openLeaves (T : BPseudoderiv) : Finset Consecution := T.openLeafList.toFinset

theorem openLeaves_def (T : BPseudoderiv) : T.openLeaves = T.openLeafList.toFinset := rfl

@[simp, grind =] theorem mem_openLeaves_iff {T : BPseudoderiv} {c : Consecution} :
    c ∈ T.openLeaves ↔ c ∈ T.openLeafList := List.mem_toFinset
@[simp] theorem openLeaves_openLeaf (c : Consecution) : (openLeaf c).openLeaves = {c} := rfl

/-- Recursive validity of every rule-labeled node inside a $\mathbf{B}$-pseudoderivation. -/
def AllRulesValid (T : BPseudoderiv) : Prop := T.raw.AllRulesValid

private lemma allValidAux_map_raw_iff :
    ∀ (ps : List BPseudoderiv),
      RawBPseudoderiv.AllRulesValid.allValidAux (ps.map BPseudoderiv.raw) ↔
        ∀ T ∈ ps, T.AllRulesValid
  | [] => by simp [RawBPseudoderiv.AllRulesValid.allValidAux]
  | T :: Ts => by
      simp [RawBPseudoderiv.AllRulesValid.allValidAux, AllRulesValid, allValidAux_map_raw_iff Ts]

@[simp] theorem allRulesValid_openLeaf (c : Consecution) : (openLeaf c).AllRulesValid := trivial

@[simp, grind =] theorem allRulesValid_ruleStep (c : Consecution) (r : BRuleName)
    (premises : List BPseudoderiv) (harity : premises.length + 1 = r.arity) :
    (ruleStep c r premises harity).AllRulesValid ↔
      IsValidBRuleInstance r (premises.map root) c ∧ ∀ T ∈ premises, T.AllRulesValid := by
  simp only [AllRulesValid, ruleStep, RawBPseudoderiv.AllRulesValid, List.map_map,
    allValidAux_map_raw_iff]
  rfl

end BPseudoderiv

/-- Predicate characterizing $\mathbf{B}$-derivations ($\mathbf{Bd}$): pseudoderivations containing
at least one rule node in which every rule node is a valid instance of its rule. -/
def IsBDeriv (T : BPseudoderiv) : Prop := T.hasRuleNode ∧ T.AllRulesValid

theorem isBDeriv_def (T : BPseudoderiv) :
    IsBDeriv T ↔ T.hasRuleNode ∧ T.AllRulesValid := Iff.rfl

@[simp] theorem not_isBDeriv_openLeaf (c : Consecution) : ¬ IsBDeriv (.openLeaf c) := fun h => h.1

@[simp, grind =] theorem isBDeriv_ruleStep_iff (c : Consecution) (r : BRuleName)
    (premises : List BPseudoderiv) (harity : premises.length + 1 = r.arity) :
    IsBDeriv (.ruleStep c r premises harity) ↔
      IsValidBRuleInstance r (premises.map BPseudoderiv.root) c ∧
        ∀ T ∈ premises, T.AllRulesValid := by simp [IsBDeriv]

/-- Subtype of $\mathbf{B}$-derivations ($\mathbf{Bd}$). -/
abbrev BDeriv : Type := {T : BPseudoderiv // IsBDeriv T}

/-! ### Benchmark Examples on $\mathbf{Bpd}$ and $\mathbf{Bd}$ -/

/-- A single open consecution leaf $A \vdash A \lor B$ belongs to $\mathbf{Bpd}$ but not
$\mathbf{Bd}$ because it contains no rule node. -/
theorem not_isBDeriv_openLeaf_disj (A B : Formula) :
    ¬ IsBDeriv (.openLeaf ⟨.atomic A, .disj A B⟩) := not_isBDeriv_openLeaf _

/-- The literal two-premise `(∨E)` diagram in Section 3 (`lines 429–435`), connecting `disjE` to
only two premises $A \vdash B$ and $C \vdash D$ over $A ; C \vdash B \circ D$, fails
`RawBPseudoderiv.ArityWF` because `BRuleName.disjE.arity = 4 ≠ 3`. -/
theorem not_arityWF_disjE_two_premises (A B C D : Formula) :
    ¬ RawBPseudoderiv.ArityWF (.ruleStep ⟨.semi (.atomic A) (.atomic C), .fusion B D⟩ .disjE
      [.openLeaf ⟨.atomic A, B⟩, .openLeaf ⟨.atomic C, D⟩]) := by
  intro hWF
  have hArity : 3 = 4 := hWF.1
  omega

/-- A pseudoderivation labeled with an arity-valid 3-ary rule (`fusionE`, arity `3`) whose adjacent
consecutions do not form an instance of `fusionE` belongs to $\mathbf{Bpd}$ but fails `IsBDeriv`. -/
theorem not_isBDeriv_invalid_ruleStep (p q : Atom) :
    ¬ IsBDeriv (.ruleStep
      ⟨.semi (.atomic (.atom p)) (.atomic (.atom p)), .fusion (.atom q) (.atom q)⟩ .fusionE
      [.openLeaf ⟨.atomic (.atom p), .atom q⟩, .openLeaf ⟨.atomic (.atom p), .atom q⟩] rfl) := by
  simp [IsValidBRuleInstance]

/-- An arity-valid 3-premise `(∨E)` pseudoderivation whose root is $A ; C \vdash B \circ D$ from
open leaves $A \vdash B$, $C \vdash D$, and $C \vdash D$ belongs to $\mathbf{Bpd}$ but fails
`IsBDeriv`. -/
theorem not_isBDeriv_disjE_three_premises (p q : Atom) :
    ¬ IsBDeriv (.ruleStep
      ⟨.semi (.atomic (.atom p)) (.atomic (.atom p)), .fusion (.atom q) (.atom q)⟩ .disjE
      [.openLeaf ⟨.atomic (.atom p), .atom q⟩, .openLeaf ⟨.atomic (.atom p), .atom q⟩,
        .openLeaf ⟨.atomic (.atom p), .atom q⟩] rfl) := by
  simp [IsValidBRuleInstance]

/-- Replacing the rule label with `fusionI` yields a valid $\mathbf{B}$-derivation rooted at
$A ; C \vdash B \circ D$ from open leaves $A \vdash B$ and $C \vdash D$. -/
theorem isBDeriv_fusionI_openLeaves (A B C D : Formula) :
    IsBDeriv (.ruleStep ⟨.semi (.atomic A) (.atomic C), .fusion B D⟩ .fusionI
      [.openLeaf ⟨.atomic A, B⟩, .openLeaf ⟨.atomic C, D⟩] rfl) := by
  rw [isBDeriv_ruleStep_iff]
  exact ⟨⟨.atomic A, .atomic C, B, D, rfl, rfl⟩, by simp⟩

/-- The open leaves of the `fusionI` derivation of $A ; C \vdash B \circ D$ from $A \vdash B$ and
$C \vdash D$ are precisely $\{A \vdash B, C \vdash D\}$. -/
theorem openLeaves_fusionI_openLeaves (A B C D : Formula) :
    (BPseudoderiv.ruleStep ⟨.semi (.atomic A) (.atomic C), .fusion B D⟩ .fusionI
      [.openLeaf ⟨.atomic A, B⟩, .openLeaf ⟨.atomic C, D⟩] rfl).openLeaves =
      {⟨.atomic A, B⟩, ⟨.atomic C, D⟩} := by
  ext x
  simp

/-! ### Derivable Rules ($\mathbf{Bdr}$) and Tree-Based Provability ($\mathbf{B}$) -/

/-- $\mathbf{B}$-derivable rules ($\mathbf{Bdr}$): a finite premise set $\Gamma$ derives `c` if
there is a $\mathbf{B}$-derivation rooted at `c` whose open leaves all lie in $\Gamma$. -/
def BDerivableRule (Γ : Finset Consecution) (c : Consecution) : Prop :=
  ∃ T : BPseudoderiv, IsBDeriv T ∧ T.root = c ∧ ∀ l ∈ T.openLeafList, l ∈ Γ

theorem bDerivableRule_def (Γ : Finset Consecution) (c : Consecution) :
    BDerivableRule Γ c ↔
      ∃ T : BPseudoderiv, IsBDeriv T ∧ T.root = c ∧ ∀ l ∈ T.openLeafList, l ∈ Γ := Iff.rfl

/-- Tree-based provability in $\mathbf{B}$: `c` is provable if $\langle \emptyset \mid c \rangle
\in \mathbf{Bdr}$. -/
def BProvable (c : Consecution) : Prop := BDerivableRule ∅ c

theorem bProvable_def (c : Consecution) : BProvable c ↔ BDerivableRule ∅ c := Iff.rfl

private lemma bProves_of_unary :
    ∀ {premises : List BPseudoderiv} {c₁ : Consecution},
      (∀ S ∈ premises, BProves S.root) → premises.map BPseudoderiv.root = [c₁] → BProves c₁
  | [S₁], _, hPrem, hMap => (List.cons.inj hMap).1 ▸ hPrem S₁ (.head _)
  | [], _, _, hMap | _ :: _ :: _, _, _, hMap => nomatch hMap

private lemma bProves_of_binary :
    ∀ {premises : List BPseudoderiv} {c₁ c₂ : Consecution},
      (∀ S ∈ premises, BProves S.root) →
      premises.map BPseudoderiv.root = [c₁, c₂] → BProves c₁ ∧ BProves c₂
  | [S₁, S₂], _, _, hPrem, hMap =>
    ⟨(List.cons.inj hMap).1 ▸ hPrem S₁ (.head _),
     (List.cons.inj (List.cons.inj hMap).2).1 ▸ hPrem S₂ (.tail _ (.head _))⟩
  | [], _, _, _, hMap | [_], _, _, _, hMap | _ :: _ :: _ :: _, _, _, _, hMap => nomatch hMap

private lemma bProves_of_ternary :
    ∀ {premises : List BPseudoderiv} {c₁ c₂ c₃ : Consecution},
      (∀ S ∈ premises, BProves S.root) →
      premises.map BPseudoderiv.root = [c₁, c₂, c₃] → BProves c₁ ∧ BProves c₂ ∧ BProves c₃
  | [S₁, S₂, S₃], _, _, _, hPrem, hMap =>
    ⟨(List.cons.inj hMap).1 ▸ hPrem S₁ (.head _),
     (List.cons.inj (List.cons.inj hMap).2).1 ▸ hPrem S₂ (.tail _ (.head _)),
     (List.cons.inj (List.cons.inj (List.cons.inj hMap).2).2).1 ▸
       hPrem S₃ (.tail _ (.tail _ (.head _)))⟩
  | [], _, _, _, _, hMap | [_], _, _, _, _, hMap | [_, _], _, _, _, _, hMap
  | _ :: _ :: _ :: _ :: _, _, _, _, _, hMap => nomatch hMap

private lemma bProves_of_allRulesValid :
    ∀ (T : BPseudoderiv), T.AllRulesValid → (∀ l ∈ T.openLeafList, False) → BProves T.root := by
  refine BPseudoderiv.induct (fun c _ hClosed => False.elim (hClosed c (by simp))) ?_
  intro c r premises harity ih hValid hClosed
  rw [BPseudoderiv.allRulesValid_ruleStep] at hValid
  rcases hValid with ⟨hRule, hSub⟩
  have hP : ∀ S ∈ premises, BProves S.root := fun S hS =>
    ih S hS (hSub S hS) (fun l hl => hClosed l (by
      rw [BPseudoderiv.openLeafList_ruleStep]
      exact List.mem_flatMap.2 ⟨S, hS, hl⟩))
  cases r with
  | id =>
      rcases hRule with ⟨_, A, rfl⟩
      exact .id A
  | impI =>
      rcases hRule with ⟨_, _, _, hm, rfl⟩
      exact .impI (bProves_of_unary hP hm)
  | impE =>
      rcases hRule with ⟨_, _, _, _, hm, rfl⟩
      exact .impE (bProves_of_binary hP hm).1 (bProves_of_binary hP hm).2
  | disjI1 =>
      rcases hRule with ⟨_, _, _, hm, rfl⟩
      exact .disjI1 (bProves_of_unary hP hm)
  | disjI2 =>
      rcases hRule with ⟨_, _, _, hm, rfl⟩
      exact .disjI2 (bProves_of_unary hP hm)
  | disjE =>
      rcases hRule with ⟨_, _, _, _, _, hm, rfl⟩
      have ⟨h₁, h₂, h₃⟩ := bProves_of_ternary hP hm
      exact .disjE h₁ h₂ h₃
  | conjI =>
      rcases hRule with ⟨_, _, _, _, hm, rfl⟩
      have ⟨h₁, h₂⟩ := bProves_of_binary hP hm
      exact .conjI h₁ h₂
  | conjE =>
      rcases hRule with ⟨_, _, _, _, _, hm, rfl⟩
      have ⟨h₁, h₂⟩ := bProves_of_binary hP hm
      exact .conjE h₁ h₂
  | fusionI =>
      rcases hRule with ⟨_, _, _, _, hm, rfl⟩
      have ⟨h₁, h₂⟩ := bProves_of_binary hP hm
      exact .fusionI h₁ h₂
  | fusionE =>
      rcases hRule with ⟨_, _, _, _, _, hm, rfl⟩
      have ⟨h₁, h₂⟩ := bProves_of_binary hP hm
      exact .fusionE h₁ h₂
  | negI =>
      rcases hRule with ⟨_, _, _, hm, rfl⟩
      have ⟨h₁, h₂⟩ := bProves_of_binary hP hm
      exact .negI h₁ h₂
  | negE =>
      rcases hRule with ⟨_, _, hm, rfl⟩
      exact .negE (bProves_of_unary hP hm)
  | cut =>
      rcases hRule with ⟨_, _, _, _, hm, rfl⟩
      have ⟨h₁, h₂⟩ := bProves_of_binary hP hm
      exact .cut h₁ h₂
  | eB =>
      rcases hRule with ⟨_, _, _, _, _, hm, rfl⟩
      exact .eB (bProves_of_unary hP hm)
  | eC =>
      rcases hRule with ⟨_, _, _, _, hm, rfl⟩
      exact .eC (bProves_of_unary hP hm)
  | eW =>
      rcases hRule with ⟨_, _, _, hm, rfl⟩
      exact .eW (bProves_of_unary hP hm)
  | eK =>
      rcases hRule with ⟨_, _, _, _, hm, rfl⟩
      exact .eK (bProves_of_unary hP hm)

private def ClosedBDerivAt (c : Consecution) : Prop :=
  ∃ T : BPseudoderiv, IsBDeriv T ∧ T.root = c ∧ ∀ l ∈ T.openLeafList, False

private lemma ClosedBDerivAt.step1 {c₁ c : Consecution} (r : BRuleName) (hr : 2 = r.arity)
    (h₁ : ClosedBDerivAt c₁) (hInst : IsValidBRuleInstance r [c₁] c) : ClosedBDerivAt c := by
  rcases h₁ with ⟨S₁, ⟨_, hV₁⟩, hR₁, hL₁⟩
  exact ⟨.ruleStep c r [S₁] hr, (isBDeriv_ruleStep_iff c r [S₁] hr).2
    ⟨by simpa [hR₁] using hInst, by simpa using hV₁⟩, rfl, by simpa using hL₁⟩

private lemma ClosedBDerivAt.step2 {c₁ c₂ c : Consecution} (r : BRuleName) (hr : 3 = r.arity)
    (h₁ : ClosedBDerivAt c₁) (h₂ : ClosedBDerivAt c₂)
    (hInst : IsValidBRuleInstance r [c₁, c₂] c) : ClosedBDerivAt c := by
  rcases h₁ with ⟨S₁, ⟨_, hV₁⟩, hR₁, hL₁⟩
  rcases h₂ with ⟨S₂, ⟨_, hV₂⟩, hR₂, hL₂⟩
  refine ⟨.ruleStep c r [S₁, S₂] hr, (isBDeriv_ruleStep_iff c r [S₁, S₂] hr).2
    ⟨by simpa [hR₁, hR₂] using hInst, by simp [hV₁, hV₂]⟩, rfl, fun l hl => ?_⟩
  simp only [BPseudoderiv.openLeafList_ruleStep, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at hl
  exact hl.elim (hL₁ l) (hL₂ l)

private lemma exists_closed_bDeriv_of_bProves {c : Consecution} (h : BProves c) :
    ClosedBDerivAt c := by
  induction h with
  | id A =>
    exact ⟨.ruleStep ⟨.atomic A, A⟩ .id [] rfl,
      (isBDeriv_ruleStep_iff _ .id [] rfl).2 ⟨⟨rfl, A, rfl⟩, by simp⟩, rfl, by simp⟩
  | @impI X A B _ ih => exact ih.step1 .impI rfl ⟨X, A, B, rfl, rfl⟩
  | @impE X Y A B _ _ ih₁ ih₂ => exact ih₁.step2 .impE rfl ih₂ ⟨X, Y, A, B, rfl, rfl⟩
  | @disjI1 X A B _ ih => exact ih.step1 .disjI1 rfl ⟨X, A, B, rfl, rfl⟩
  | @disjI2 X A B _ ih => exact ih.step1 .disjI2 rfl ⟨X, A, B, rfl, rfl⟩
  | @disjE X Y A B C _ _ _ ih₁ ih₂ ih₃ =>
    rcases ih₁ with ⟨S₁, ⟨_, hV₁⟩, hR₁, hL₁⟩
    rcases ih₂ with ⟨S₂, ⟨_, hV₂⟩, hR₂, hL₂⟩
    rcases ih₃ with ⟨S₃, ⟨_, hV₃⟩, hR₃, hL₃⟩
    exact ⟨.ruleStep ⟨Y.fill X, C⟩ .disjE [S₁, S₂, S₃] rfl,
      (isBDeriv_ruleStep_iff _ .disjE [S₁, S₂, S₃] rfl).2
        ⟨⟨X, Y, A, B, C, by simp [hR₁, hR₂, hR₃], rfl⟩, by simp [hV₁, hV₂, hV₃]⟩,
      rfl, fun l hl => by
        simp only [BPseudoderiv.openLeafList_ruleStep, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.mem_append] at hl
        exact hl.elim (hL₁ l) (fun h23 => h23.elim (hL₂ l) (hL₃ l))⟩
  | @conjI X Y A B _ _ ih₁ ih₂ => exact ih₁.step2 .conjI rfl ih₂ ⟨X, Y, A, B, rfl, rfl⟩
  | @conjE X Y A B C _ _ ih₁ ih₂ => exact ih₁.step2 .conjE rfl ih₂ ⟨X, Y, A, B, C, rfl, rfl⟩
  | @fusionI X Y A B _ _ ih₁ ih₂ => exact ih₁.step2 .fusionI rfl ih₂ ⟨X, Y, A, B, rfl, rfl⟩
  | @fusionE X Y A B C _ _ ih₁ ih₂ => exact ih₁.step2 .fusionE rfl ih₂ ⟨X, Y, A, B, C, rfl, rfl⟩
  | @negI X A B _ _ ih₁ ih₂ => exact ih₁.step2 .negI rfl ih₂ ⟨X, A, B, rfl, rfl⟩
  | @negE X A _ ih => exact ih.step1 .negE rfl ⟨X, A, rfl, rfl⟩
  | @cut X Y A B _ _ ih₁ ih₂ => exact ih₁.step2 .cut rfl ih₂ ⟨X, Y, A, B, rfl, rfl⟩
  | @eB W X Y Z A _ ih => exact ih.step1 .eB rfl ⟨W, X, Y, Z, A, rfl, rfl⟩
  | @eC W X Y A _ ih => exact ih.step1 .eC rfl ⟨W, X, Y, A, rfl, rfl⟩
  | @eW W X A _ ih => exact ih.step1 .eW rfl ⟨W, X, A, rfl, rfl⟩
  | @eK W X Y A _ ih => exact ih.step1 .eK rfl ⟨W, X, Y, A, rfl, rfl⟩

/-- Equivalence between closed $\mathbf{B}$-derivations (`BProvable`) and inductive provability
(`BProves`). -/
@[simp, grind =]
theorem bProvable_iff_bProves (c : Consecution) : BProvable c ↔ BProves c :=
  ⟨fun ⟨T, ⟨_, hValid⟩, hRoot, hLeaves⟩ =>
    hRoot ▸ bProves_of_allRulesValid T hValid (fun l hl => by simpa using hLeaves l hl),
   fun h => let ⟨T, hD, hR, hL⟩ := exists_closed_bDeriv_of_bProves h
    ⟨T, hD, hR, fun l hl => False.elim (hL l hl)⟩⟩

/-- Concrete witness that every identity consecution $A \vdash A$ satisfies `BProvable`. -/
theorem bProvable_id (A : Formula) : BProvable ⟨.atomic A, A⟩ :=
  (bProvable_iff_bProves ⟨.atomic A, A⟩).2 (.id A)

/-! ### Classical Two-Valued Boolean Evaluation and Soundness of $\mathbf{Bd}$ -/

/-- Classical two-valued Boolean evaluation of a formula $A \in \mathcal{L}$. -/
def Formula.evalBool (v : Atom → Bool) : Formula → Bool
  | .atom p => v p | .neg A => !A.evalBool v
  | .conj A B | .fusion A B => A.evalBool v && B.evalBool v
  | .disj A B => A.evalBool v || B.evalBool v
  | .imp A B => !A.evalBool v || B.evalBool v

namespace Formula
section
variable (v : Atom → Bool) (p : Atom) (A B : Formula)
@[simp, grind =] theorem evalBool_atom : (atom p).evalBool v = v p := rfl
@[simp, grind =] theorem evalBool_neg : (neg A).evalBool v = !A.evalBool v := rfl
@[simp, grind =] theorem evalBool_conj :
    (conj A B).evalBool v = (A.evalBool v && B.evalBool v) := rfl
@[simp, grind =] theorem evalBool_disj :
    (disj A B).evalBool v = (A.evalBool v || B.evalBool v) := rfl
@[simp, grind =] theorem evalBool_imp :
    (imp A B).evalBool v = (!A.evalBool v || B.evalBool v) := rfl
@[simp, grind =] theorem evalBool_fusion :
    (fusion A B).evalBool v = (A.evalBool v && B.evalBool v) := rfl
end
end Formula

/-- Classical two-valued Boolean evaluation of a bunch $X \in \mathcal{B}$. -/
def Bunch.evalBool (v : Atom → Bool) : Bunch → Bool
  | .atomic A => A.evalBool v | .comma X Y | .semi X Y => X.evalBool v && Y.evalBool v

namespace Bunch
section
variable (v : Atom → Bool) (A : Formula) (X Y : Bunch)
@[simp, grind =] theorem evalBool_atomic : (atomic A).evalBool v = A.evalBool v := rfl
@[simp, grind =] theorem evalBool_comma :
    (comma X Y).evalBool v = (X.evalBool v && Y.evalBool v) := rfl
@[simp, grind =] theorem evalBool_semi :
    (semi X Y).evalBool v = (X.evalBool v && Y.evalBool v) := rfl
end
end Bunch

/-- Classical Boolean satisfaction of a consecution $\Gamma \vdash A$. -/
def Consecution.evalBool (v : Atom → Bool) (c : Consecution) : Prop :=
  c.antecedent.evalBool v ≤ c.succedent.evalBool v
theorem Consecution.evalBool_def (v : Atom → Bool) (c : Consecution) :
    c.evalBool v ↔ c.antecedent.evalBool v ≤ c.succedent.evalBool v := Iff.rfl
@[simp, grind =] theorem Consecution.evalBool_mk (v : Atom → Bool) (X : Bunch) (A : Formula) :
    (Consecution.mk X A).evalBool v ↔ X.evalBool v ≤ A.evalBool v := Iff.rfl

private lemma bool_and_mono_left : ∀ x₁ x₂ y : Bool, x₁ ≤ x₂ → (x₁ && y) ≤ (x₂ && y) := by decide
private lemma bool_and_mono_right : ∀ x y₁ y₂ : Bool, y₁ ≤ y₂ → (x && y₁) ≤ (x && y₂) := by decide
private lemma bool_impI_le : ∀ x a b : Bool, (x && a) ≤ b → x ≤ (!a || b) := by decide
private lemma bool_impE_le :
    ∀ x y a b : Bool, x ≤ (!a || b) → y ≤ a → (x && y) ≤ b := by decide
private lemma bool_disjI1_le : ∀ x a b : Bool, x ≤ a → x ≤ (a || b) := by decide
private lemma bool_disjI2_le : ∀ x a b : Bool, x ≤ b → x ≤ (a || b) := by decide
private lemma bool_disj_split : ∀ x a b : Bool, x ≤ (a || b) → x ≤ a ∨ x ≤ b := by decide
private lemma bool_and_le_and :
    ∀ x y a b : Bool, x ≤ a → y ≤ b → (x && y) ≤ (a && b) := by decide
private lemma bool_negI_le : ∀ x a b : Bool, x ≤ b → a ≤ !b → x ≤ !a := by decide
private lemma bool_and_le_left : ∀ x y : Bool, (x && y) ≤ x := by decide

private lemma BunchCtx.evalBool_mono (v : Atom → Bool) (W : BunchCtx) {X₁ X₂ : Bunch}
    (h : X₁.evalBool v ≤ X₂.evalBool v) : (W.fill X₁).evalBool v ≤ (W.fill X₂).evalBool v := by
  induction W with
  | hole => exact h
  | commaLeft C Y ih | semiLeft C Y ih =>
    simp only [BunchCtx.fill_commaLeft, BunchCtx.fill_semiLeft, Bunch.evalBool_comma,
      Bunch.evalBool_semi]
    exact bool_and_mono_left _ _ _ ih
  | commaRight X C ih | semiRight X C ih =>
    simp only [BunchCtx.fill_commaRight, BunchCtx.fill_semiRight, Bunch.evalBool_comma,
      Bunch.evalBool_semi]
    exact bool_and_mono_right _ _ _ ih

private lemma IsValidBRuleInstance.evalBool {v : Atom → Bool} {r : BRuleName}
    {premRoots : List Consecution} {concl : Consecution}
    (hRule : IsValidBRuleInstance r premRoots concl)
    (hPrems : ∀ p ∈ premRoots, p.evalBool v) : concl.evalBool v := by
  cases r with
  | id =>
    rcases hRule with ⟨_, _, rfl⟩
    exact le_rfl
  | impI =>
    rcases hRule with ⟨X, A, B, rfl, rfl⟩
    have h1 := hPrems _ (.head _)
    simp only [Consecution.evalBool_mk, Bunch.evalBool_semi, Bunch.evalBool_atomic,
      Formula.evalBool_imp] at h1 ⊢
    exact bool_impI_le _ _ _ h1
  | impE =>
    rcases hRule with ⟨X, Y, A, B, rfl, rfl⟩
    have h1 := hPrems _ (.head _)
    have h2 := hPrems _ (.tail _ (.head _))
    simp only [Consecution.evalBool_mk, Formula.evalBool_imp, Bunch.evalBool_semi] at h1 h2 ⊢
    exact bool_impE_le _ _ _ _ h1 h2
  | disjI1 =>
    rcases hRule with ⟨X, A, B, rfl, rfl⟩
    have h1 := hPrems _ (.head _)
    simp only [Consecution.evalBool_mk, Formula.evalBool_disj] at h1 ⊢
    exact bool_disjI1_le _ _ _ h1
  | disjI2 =>
    rcases hRule with ⟨X, A, B, rfl, rfl⟩
    have h1 := hPrems _ (.head _)
    simp only [Consecution.evalBool_mk, Formula.evalBool_disj] at h1 ⊢
    exact bool_disjI2_le _ _ _ h1
  | disjE =>
    rcases hRule with ⟨X, Y, A, B, C, rfl, rfl⟩
    have h1 := hPrems _ (.head _)
    have h2 := hPrems _ (.tail _ (.head _))
    have h3 := hPrems _ (.tail _ (.tail _ (.head _)))
    simp only [Consecution.evalBool_mk, Formula.evalBool_disj] at h1 h2 h3 ⊢
    exact (bool_disj_split _ _ _ h1).elim
      (fun hXA => (Y.evalBool_mono v hXA).trans h2)
      (fun hXB => (Y.evalBool_mono v hXB).trans h3)
  | conjI | fusionI =>
    rcases hRule with ⟨X, Y, A, B, rfl, rfl⟩
    have h1 := hPrems _ (.head _)
    have h2 := hPrems _ (.tail _ (.head _))
    simp only [Consecution.evalBool_mk, Bunch.evalBool_comma, Bunch.evalBool_semi,
      Formula.evalBool_conj, Formula.evalBool_fusion] at h1 h2 ⊢
    exact bool_and_le_and _ _ _ _ h1 h2
  | conjE | fusionE =>
    rcases hRule with ⟨X, Y, A, B, C, rfl, rfl⟩
    exact (Y.evalBool_mono v (by simpa using hPrems _ (.head _))).trans
      (hPrems _ (.tail _ (.head _)))
  | negI =>
    rcases hRule with ⟨X, A, B, rfl, rfl⟩
    have h1 := hPrems _ (.head _)
    have h2 := hPrems _ (.tail _ (.head _))
    simp only [Consecution.evalBool_mk, Bunch.evalBool_atomic, Formula.evalBool_neg] at h1 h2 ⊢
    exact bool_negI_le _ _ _ h1 h2
  | negE =>
    rcases hRule with ⟨_, _, rfl, rfl⟩
    simpa using hPrems _ (.head _)
  | cut =>
    rcases hRule with ⟨X, Y, A, B, rfl, rfl⟩
    exact (Y.evalBool_mono v (by simpa using hPrems _ (.head _))).trans
      (hPrems _ (.tail _ (.head _)))
  | eB =>
    rcases hRule with ⟨W, X, Y, Z, A, rfl, rfl⟩
    exact (W.evalBool_mono v (by simp [Bool.and_assoc])).trans (hPrems _ (.head _))
  | eC =>
    rcases hRule with ⟨W, X, Y, A, rfl, rfl⟩
    exact (W.evalBool_mono v (by simp [Bool.and_comm])).trans (hPrems _ (.head _))
  | eW =>
    rcases hRule with ⟨W, X, A, rfl, rfl⟩
    exact (W.evalBool_mono v (by simp)).trans (hPrems _ (.head _))
  | eK =>
    rcases hRule with ⟨W, X, Y, A, rfl, rfl⟩
    refine (W.evalBool_mono v ?_).trans (hPrems _ (.head _))
    simp only [Bunch.evalBool_comma]
    exact bool_and_le_left _ _

private lemma BPseudoderiv.AllRulesValid.evalBool_root {v : Atom → Bool} :
    ∀ (T : BPseudoderiv),
      T.AllRulesValid → (∀ l ∈ T.openLeafList, l.evalBool v) → T.root.evalBool v := by
  refine BPseudoderiv.induct (fun c _ hLeaves => hLeaves c (by simp)) ?_
  intro c r premises harity ih hValid hLeaves
  rw [BPseudoderiv.allRulesValid_ruleStep] at hValid
  rcases hValid with ⟨hRule, hSub⟩
  refine hRule.evalBool (fun p hp => ?_)
  rcases List.mem_map.1 hp with ⟨S, hS, rfl⟩
  refine ih S hS (hSub S hS) (fun l hl => hLeaves l ?_)
  rw [BPseudoderiv.openLeafList_ruleStep]
  exact List.mem_flatMap.2 ⟨S, hS, hl⟩

/-- Classical Boolean soundness of $\mathbf{B}$-derivations: if `IsBDeriv T` and every open leaf of
`T` is satisfied by a Boolean valuation `v`, then `T.root` is satisfied by `v`. -/
theorem IsBDeriv.evalBool_root {T : BPseudoderiv} {v : Atom → Bool}
    (hT : IsBDeriv T) (hLeaves : ∀ l ∈ T.openLeafList, l.evalBool v) : T.root.evalBool v :=
  BPseudoderiv.AllRulesValid.evalBool_root T hT.2 hLeaves

/-- Classical Boolean soundness of provable consecutions in $\mathbf{B}$. -/
theorem BProves.evalBool {c : Consecution} (h : BProves c) (v : Atom → Bool) : c.evalBool v := by
  rcases (bProvable_iff_bProves c).2 h with ⟨T, hDeriv, rfl, hLeaves⟩
  exact hDeriv.evalBool_root (fun l hl => nomatch hLeaves l hl)

end Papers.arxiv_2409_10418
