module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raz Lotan, Eden Frenkel, Sharon Shoham,
   "Proving Cutoff Bounds for Safety Properties in First-Order Logic", arXiv:2408.10685,
   https://arxiv.org/abs/2408.10685. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10685.Encoding

import Mathlib.Data.Finset.Card

/-!
# Counterexamples at $k = 0$ and the `TreeTermination` Protocol (Example 1)

This module provides two complementary components for Raz Lotan, Eden Frenkel, and Sharon Shoham,
*Proving Cutoff Bounds for Safety Properties in First-Order Logic* (`arXiv:2408.10685`):

1. **Counterexamples at $k = 0$** (`vc_inductive_totality_counterexample_zero`,
   `summary_counterexample_zero`): on a nonempty constant-free relational vocabulary with $k = 0$,
   all seven verification conditions of Figure 1 hold over every nonempty structure, yet both
   inductive totality (Lemma 6, `lem:vc_inductive_totality`) and the cutoff/strong-simulation
   conclusions (Theorem 2, `theo:summary`) fail because deleting an element from a 1-element domain
   yields the empty set, violating the paper's standing nonemptiness requirement (`main.tex:303`).
   This certifies sharpness of the `1 ≤ k` (or `Nonempty L.Constants`) repair in `Encoding.lean`.
2. **Example 1 (`ex1`, `TreeTermination`, `main.tex:389-420, 789-820`)**: full formalization of
   the rooted-tree termination detection protocol, its infinite counterexample trace in
   $T_{\mathrm{fol}}$ (`treeTermination_not_safe_fol`), its high-low update from
   `main.tex:795-808`, verification of all seven verification conditions (`treeTermination_allVCs`),
   the cutoff $k = 2$ via Theorem 2 (`treeTermination_strong_simulation_and_cutoff`), finite-domain
   safety for both Skolemized (`treeTermination_safe_fin`) and universal
   (`treeTermination_universal_safe_fin`) specifications, and separation of $T_{\mathrm{fin}}$ from
   $T_{\mathrm{fol}}$ (`exists_safe_fin_not_safe_fol`, `main.tex:385`). This also serves as a
   non-degenerate intended-domain joint non-vacuity witness for every main theorem in `Cutoff.lean`
   and `Encoding.lean`.
-/

public section

namespace Papers.arxiv_2408_10685

open FirstOrder FirstOrder.Language

/-! ## Part 1: Sharpness Counterexamples at $k = 0$ (`## Formalization Notes`) -/

/-- A nonempty constant-free vocabulary with a single unary relation symbol, used to witness the
$k = 0$ edge case of Lemma 6 (`lem:vc_inductive_totality`) and Theorem 2 (`theo:summary`). -/
abbrev unaryRelLang : FirstOrder.Language.{0, 0} :=
  ⟨fun _ ↦ Empty, fun | 1 => Unit | _ => Empty⟩

instance instFiniteUnaryRelLangSymbols : Finite unaryRelLang.Symbols := by
  refine Finite.of_surjective (fun _ : Unit ↦ (Sum.inr ⟨1, ()⟩ : unaryRelLang.Symbols)) ?_
  rintro (⟨_, f⟩ | ⟨n, r⟩)
  · exact Empty.elim f
  · rcases n with _ | (_ | n)
    · exact Empty.elim r
    · exact ⟨(), rfl⟩
    · exact Empty.elim r

/-- Trivial specification $(\Gamma = \top, \iota = \top, \tau = \top)$ over `unaryRelLang`. -/
def zeroSpec : FOSpec unaryRelLang where
  axiomFormula := ⊤
  initFormula := ⊤
  transFormula := ⊤

/-- Falsum safety specification $\varphi = \bot$ over `unaryRelLang`. -/
def zeroSafety : unaryRelLang.Sentence := ⊥

/-- High-low update with precondition $\theta(z) = \top$ and trivial relation copy over
`unaryRelLang`. -/
def zeroUpdate : HighLowUpdate unaryRelLang where
  precond := ⊤
  relUpdate {n} r :=
    match n, r with
    | 1, () => Relations.formula₁ (L := unaryRelLang) () (Term.var (Sum.inl 0))
    | 0, r => Empty.elim r
    | _ + 2, r => Empty.elim r
  funUpdate {_} f := Empty.elim f

/-- All seven verification conditions of Figure 1 hold at $k = 0$ for `zeroSpec`, `zeroSafety`,
and `zeroUpdate` over every nonempty structure. -/
theorem zeroUpdate_allVCs : AllVCs.{0, 0, 0} zeroSpec zeroSafety 0 zeroUpdate := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [isValid_iff]
    intro M _ I v
    rw [← sumStructure_reduct_eq I]
    have hv : v = fun _ ↦ v () := funext fun _ ↦ rfl
    rw [hv, realize_vcIota_iff]
    intro _
    exact realize_excludeSentence_top _ _
  · rw [isValid_iff]
    intro M _ I v
    rw [← quadStructure_reduct_eq I]
    have hv : v = fun _ ↦ v () := funext fun _ ↦ rfl
    rw [hv, realize_vcTau_iff]
    intro _
    rw [realize_excludeSentence_sup]
    exact Or.inl (realize_excludeSentence_top _ _)
  · rw [isValid_iff]
    intro M _ I v
    rw [← sumStructure_reduct_eq I]
    have hv : v = fun _ ↦ v () := funext fun _ ↦ rfl
    rw [hv, realize_vcSafety_iff]
    intro _
    exact realize_excludeSentence_top _ _
  · rw [isValid_iff]
    intro M _ I v
    rw [← sumStructure_reduct_eq I]
    have hv : v = fun _ ↦ v () := funext fun _ ↦ rfl
    rw [hv, realize_vcProject_iff]
    intro _
    rw [@realize_closureFormula_iff unaryRelLang _ M
      (@LHom.reduct unaryRelLang (unaryRelLang.sum unaryRelLang) LHom.sumInr M I) (v ())]
    intro _ f
    exact Empty.elim f
  · rw [isValid_iff]
    intro M _ I v
    rw [← sumStructure_reduct_eq I]
    have hv : v = fun _ ↦ v () := funext fun _ ↦ rfl
    rw [hv, realize_vcGamma_iff]
    intro _
    exact realize_excludeSentence_top _ _
  · rw [isValidSentence_iff]
    intro M hne I
    rw [realize_vcMuInit_iff]
    intro _
    exact ⟨Classical.arbitrary M, (@Formula.realize_top unaryRelLang M I _ _).2 trivial⟩
  · rw [isValid_iff]
    intro M _ I v
    rw [← sumStructure_reduct_eq I]
    have hv : v = fun _ ↦ v () := funext fun _ ↦ rfl
    rw [hv, realize_vcMuConsec_iff]
    intro _
    exact (@Formula.realize_top unaryRelLang M
      (@LHom.reduct unaryRelLang (unaryRelLang.sum unaryRelLang) LHom.sumInr M I) _ _).2 trivial

@[instance_reducible]
private noncomputable def zeroSingletonStruct : unaryRelLang.Structure ({0} : Set ℕ) where
  funMap {_} f := Empty.elim f
  RelMap {_} _ _ := False

/-- Counterexample refuting the literal $k = 0$ case of Lemma 6 (`lem:vc_inductive_totality`,
`main.tex:761-765`) under all standing hypotheses of the paper (nonempty domains, `main.tex:303`):
VCs (4)–(7) hold for `zeroSpec` and `zeroUpdate` at $k = 0$, yet the 1-element initial state on
$\{0\}$ has no simulating state in $H_\eta \cap (S_{\mathrm{fin}} \times S_{\mathrm{fin}})$. -/
theorem vc_inductive_totality_counterexample_zero :
    TotalityVCs.{0, 0, 0} zeroSpec 0 zeroUpdate ∧
    ¬ (∀ ⦃sh : FOState unaryRelLang ℕ⦄,
        sh ∈ (zeroSpec.finTS ℕ).init → 0 < sh.dom.ncard →
        ∃ sl ∈ (zeroSpec.finTS ℕ).states,
          finSizeReducingRel zeroSpec ℕ zeroUpdate.formula sh sl) := by
  refine ⟨zeroUpdate_allVCs.tot, fun hall ↦ ?_⟩
  let s0 : FOState unaryRelLang ℕ := ⟨{0}, Set.singleton_nonempty 0, zeroSingletonStruct⟩
  have hs0Init : s0 ∈ (zeroSpec.finTS ℕ).init := by
    rw [zeroSpec.mem_finTS_init_iff]
    exact ⟨Set.finite_singleton 0,
      (s0.satisfies_iff _).2 (@Sentence.realize_top unaryRelLang s0.dom s0.interp),
      (s0.satisfies_iff _).2 (@Sentence.realize_top unaryRelLang s0.dom s0.interp)⟩
  have hcard : 0 < s0.dom.ncard := by
    change 0 < ({0} : Set ℕ).ncard
    rw [Set.ncard_singleton]
    omega
  obtain ⟨sl, _, hrel⟩ := hall hs0Init hcard
  rw [finSizeReducingRel_iff, sizeReducingRel_iff, isEtaSubstructure_iff] at hrel
  rcases hrel with ⟨⟨d0, _, _, hdom, _⟩, _, _⟩
  have hd0 : (d0 : ℕ) = 0 := d0.2
  have hempty : sl.dom = ∅ := by
    rw [hdom, hd0]
    exact Set.sdiff_self
  rcases sl.dom_nonempty with ⟨x, hx⟩
  rw [hempty] at hx
  exact hx

/-- Counterexample refuting both conclusions of the literal $k = 0$ case of Theorem 2
(`theo:summary`, `main.tex:779-783`) under all standing hypotheses of the paper: all seven
verification conditions of Figure 1 hold at $k = 0$, yet $H_\eta \cap (S_{\mathrm{fin}} \times
S_{\mathrm{fin}})$ is not a strong size-reducing simulation and $k = 0$ is not a cutoff. -/
theorem summary_counterexample_zero :
    AllVCs.{0, 0, 0} zeroSpec zeroSafety 0 zeroUpdate ∧
    ¬ IsStrongSizeReducingSimulation zeroSpec ℕ (zeroSpec.safetyProp ℕ zeroSafety) 0
        (finSizeReducingRel zeroSpec ℕ zeroUpdate.formula) ∧
    ¬ IsCutoff zeroSpec ℕ (zeroSpec.safetyProp ℕ zeroSafety) 0 := by
  refine ⟨zeroUpdate_allVCs, ?_, ?_⟩
  · intro hsim
    exact vc_inductive_totality_counterexample_zero.2 hsim.totality_init
  · intro hcut
    rw [isCutoff_iff] at hcut
    have hvac : ∀ D : Set ℕ, D.Nonempty → D.Finite → D.ncard ≤ 0 →
        (zeroSpec.domainTS ℕ D).IsSafe (zeroSpec.safetyProp ℕ zeroSafety) := by
      intro D hne hfin hle
      have hpos : 0 < D.ncard := (Set.ncard_pos hfin).2 hne
      omega
    have hsafe := hcut.2 hvac
    let s0 : FOState unaryRelLang ℕ := ⟨{0}, Set.singleton_nonempty 0, zeroSingletonStruct⟩
    have hs0Init : s0 ∈ (zeroSpec.finTS ℕ).init := by
      rw [zeroSpec.mem_finTS_init_iff]
      exact ⟨Set.finite_singleton 0,
        (s0.satisfies_iff _).2 (@Sentence.realize_top unaryRelLang s0.dom s0.interp),
        (s0.satisfies_iff _).2 (@Sentence.realize_top unaryRelLang s0.dom s0.interp)⟩
    have hs0P :=
      (TransitionSystem.isSafe_iff.1 hsafe) s0 (TransitionSystem.reachable_of_init hs0Init)
    rw [zeroSpec.mem_safetyProp_iff] at hs0P
    exact (s0.satisfies_iff _).1 hs0P.2

/-! ## Part 2: Example 1 (`TreeTermination`, `main.tex:389-420, 789-820`) -/

/-- Constant symbols of the `TreeTermination` vocabulary: `root` and the immutable Skolem constant
`n_sk` (`main.tex:391, 792`). -/
inductive TreeConst : Type
  | root
  | nsk
  deriving DecidableEq

/-- Binary relation symbols of `TreeTermination`: the tree partial order `leq` and the message
relation `ack` (`main.tex:391, 396`). -/
inductive TreeBinRel : Type
  | leq
  | ack
  deriving DecidableEq

/-- First-order vocabulary $\Sigma_{\mathrm{tree}} = \{\mathsf{root}, \mathsf{n_{sk}},
\mathsf{termd}, \mathsf{leq}, \mathsf{ack}\}$ of Example 1 (`TreeTermination`,
`main.tex:389-420, 789-808`). -/
abbrev treeLang : FirstOrder.Language.{0, 0} :=
  ⟨fun | 0 => TreeConst | _ + 1 => Empty,
   fun | 1 => Unit | 2 => TreeBinRel | _ => Empty⟩

instance instFiniteTreeLangSymbols : Finite treeLang.Symbols := by
  let enum : Fin 5 → treeLang.Symbols
    | 0 => Sum.inl ⟨0, TreeConst.root⟩
    | 1 => Sum.inl ⟨0, TreeConst.nsk⟩
    | 2 => Sum.inr ⟨1, ()⟩
    | 3 => Sum.inr ⟨2, TreeBinRel.leq⟩
    | 4 => Sum.inr ⟨2, TreeBinRel.ack⟩
  refine Finite.of_surjective enum ?_
  rintro (⟨n, f⟩ | ⟨n, r⟩)
  · rcases n with _ | n
    · cases f with
      | root => exact ⟨0, rfl⟩
      | nsk => exact ⟨1, rfl⟩
    · exact Empty.elim f
  · rcases n with _ | (_ | (_ | n))
    · exact Empty.elim r
    · exact ⟨2, rfl⟩
    · cases r with
      | leq => exact ⟨3, rfl⟩
      | ack => exact ⟨4, rfl⟩
    · exact Empty.elim r

instance instNonemptyTreeLangConstants : Nonempty treeLang.Constants :=
  ⟨TreeConst.root⟩

/-! ### Syntax of `TreeTermination` -/

/-- Constant term $\mathsf{root}$. -/
def rootTerm {α : Type*} : treeLang.Term α :=
  Constants.term (L := treeLang) TreeConst.root

/-- Constant term $\mathsf{n_{sk}}$. -/
def nskTerm {α : Type*} : treeLang.Term α :=
  Constants.term (L := treeLang) TreeConst.nsk

/-- Atomic bounded formula $\mathsf{termd}(t)$. -/
def termdBForm {α : Type*} {n : ℕ} (t : treeLang.Term (α ⊕ Fin n)) :
    treeLang.BoundedFormula α n :=
  Relations.boundedFormula₁ (L := treeLang) () t

/-- Atomic bounded formula $\mathsf{leq}(t_1, t_2)$. -/
def leqBForm {α : Type*} {n : ℕ} (t₁ t₂ : treeLang.Term (α ⊕ Fin n)) :
    treeLang.BoundedFormula α n :=
  Relations.boundedFormula₂ (L := treeLang) TreeBinRel.leq t₁ t₂

/-- Atomic bounded formula $\mathsf{ack}(t_1, t_2)$. -/
def ackBForm {α : Type*} {n : ℕ} (t₁ t₂ : treeLang.Term (α ⊕ Fin n)) :
    treeLang.BoundedFormula α n :=
  Relations.boundedFormula₂ (L := treeLang) TreeBinRel.ack t₁ t₂

/-- Derived formula $\mathsf{child}(y, x)$ asserting that $x$ is an immediate predecessor of $y$
in $\mathsf{leq}$ (`main.tex:399`). -/
def childBForm {α : Type*} {n : ℕ} (y x : treeLang.Term (α ⊕ Fin n)) :
    treeLang.BoundedFormula α n :=
  let xl := x.relabel (Sum.map id Fin.castSucc)
  let yl := y.relabel (Sum.map id Fin.castSucc)
  let w : treeLang.Term (α ⊕ Fin (n + 1)) := &(Fin.last n)
  leqBForm x y ⊓ ∼(Term.bdEqual x y) ⊓
    ∀' ((leqBForm xl w ⊓ leqBForm w yl).imp (Term.bdEqual w xl ⊔ Term.bdEqual w yl))

/-- Background axioms $\Gamma_{\mathrm{tree}}$: `leq` is a partial order with minimum `root`
whose principal downsets are totally ordered (`main.tex:396-399`). -/
def treeAxiom : treeLang.Sentence :=
  Relations.reflexive (L := treeLang) TreeBinRel.leq ⊓
  Relations.antisymmetric (L := treeLang) TreeBinRel.leq ⊓
  Relations.transitive (L := treeLang) TreeBinRel.leq ⊓
  (∀' leqBForm rootTerm (&0)) ⊓
  (∀' ∀' ∀' ((leqBForm (&0) (&2) ⊓ leqBForm (&1) (&2)).imp
    (leqBForm (&0) (&1) ⊔ leqBForm (&1) (&0))))

/-- Initial-state formula $\iota_{\mathrm{tree}}$: no node has terminated and no `ack` has been
sent (`main.tex:391, 411`). -/
def treeInit : treeLang.Sentence :=
  (∀' ∼(termdBForm (&0))) ⊓ (∀' ∀' ∼(ackBForm (&0) (&1)))

/-- Transition relation $\tau_{\mathrm{tree}}$ (`main.tex:391, 403, 813-818`): `leq`, `root`, and
`nsk` are immutable; some node $n$ whose children have all sent it `ack` sets `termd'(n)` and sends
`ack'(n, p)` to its parent $p$ (if any). -/
def treeTrans : (treeLang.sum treeLang).Sentence :=
  let leqPres : (treeLang.sum treeLang).Sentence :=
    ∀' ∀' ((Relations.boundedFormula₂ (L := treeLang.sum treeLang) (Sum.inr TreeBinRel.leq)
        (&0) (&1)).iff
      (Relations.boundedFormula₂ (L := treeLang.sum treeLang) (Sum.inl TreeBinRel.leq)
        (&0) (&1)))
  let rootPres : (treeLang.sum treeLang).Sentence :=
    Term.bdEqual
      (Constants.term (L := treeLang.sum treeLang) (Sum.inr TreeConst.root))
      (Constants.term (L := treeLang.sum treeLang) (Sum.inl TreeConst.root))
  let nskPres : (treeLang.sum treeLang).Sentence :=
    Term.bdEqual
      (Constants.term (L := treeLang.sum treeLang) (Sum.inr TreeConst.nsk))
      (Constants.term (L := treeLang.sum treeLang) (Sum.inl TreeConst.nsk))
  let precond : (treeLang.sum treeLang).BoundedFormula Empty 1 :=
    ∀' ((LHom.sumInl.onBoundedFormula (childBForm (&1) (&0))).imp
      (Relations.boundedFormula₂ (L := treeLang.sum treeLang) (Sum.inl TreeBinRel.ack)
        (&1) (&0)))
  let termdUpd : (treeLang.sum treeLang).BoundedFormula Empty 1 :=
    ∀' ((Relations.boundedFormula₁ (L := treeLang.sum treeLang) (Sum.inr ()) (&1)).iff
      (Relations.boundedFormula₁ (L := treeLang.sum treeLang) (Sum.inl ()) (&1) ⊔
        Term.bdEqual (&1) (&0)))
  let ackUpd : (treeLang.sum treeLang).BoundedFormula Empty 1 :=
    ∀' ∀' ((Relations.boundedFormula₂ (L := treeLang.sum treeLang) (Sum.inr TreeBinRel.ack)
        (&1) (&2)).iff
      (Relations.boundedFormula₂ (L := treeLang.sum treeLang) (Sum.inl TreeBinRel.ack)
          (&1) (&2) ⊔
        (Term.bdEqual (&1) (&0) ⊓
          LHom.sumInl.onBoundedFormula (childBForm (&0) (&2)))))
  leqPres ⊓ rootPres ⊓ nskPres ⊓ (∃' (precond ⊓ termdUpd ⊓ ackUpd))

/-- First-order specification of the `TreeTermination` protocol (Example 1, `ex1`). -/
def treeSpec : FOSpec treeLang where
  axiomFormula := treeAxiom
  initFormula := treeInit
  transFormula := treeTrans

/-- Skolemized safety property $\varphi_{\mathrm{tree}} := \mathsf{termd}(\mathsf{root}) \to
\mathsf{termd}(\mathsf{n_{sk}})$ (`main.tex:791-795`). -/
def treeSafety : treeLang.Sentence :=
  (termdBForm rootTerm).imp (termdBForm nskTerm)

/-- Un-Skolemized universal safety property $\mathsf{termd}(\mathsf{root}) \to \forall x.\
\mathsf{termd}(x)$ (`main.tex:391, 793`). -/
def treeUniversalSafety : treeLang.Sentence :=
  (termdBForm rootTerm).imp (∀' termdBForm (&0))

/-- Update formula $\alpha_{\mathsf{ack}}(x, y, z)$ from `main.tex:800-802` expressing that
acknowledgement messages bypass the deleted node $z$. -/
def treeAckUpdate : treeLang.Formula (Fin 2 ⊕ Unit) :=
  let x : treeLang.Term ((Fin 2 ⊕ Unit) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inl 0))
  let y : treeLang.Term ((Fin 2 ⊕ Unit) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inl 1))
  let z : treeLang.Term ((Fin 2 ⊕ Unit) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inr ()))
  (ackBForm x y ⊓ ∼(Term.bdEqual x z) ⊓ ∼(Term.bdEqual y z)) ⊔
    (ackBForm x z ⊓ childBForm z y) ⊔
    (childBForm x z ⊓ ackBForm z y)

/-- High-low update $\eta(z)$ for `TreeTermination` from `main.tex:795-808`, deleting a node
$z \notin \{\mathsf{root}, \mathsf{n_{sk}}\}$ and bypassing `ack` messages through $z$. -/
def treeUpdate : HighLowUpdate treeLang where
  precond := ∼(Term.equal (Term.var ()) rootTerm) ⊓ ∼(Term.equal (Term.var ()) nskTerm)
  relUpdate {n} r :=
    match n, r with
    | 1, () => Relations.formula₁ (L := treeLang) () (Term.var (Sum.inl 0))
    | 2, TreeBinRel.leq =>
      Relations.formula₂ (L := treeLang) TreeBinRel.leq
        (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1))
    | 2, TreeBinRel.ack => treeAckUpdate
    | 0, r => Empty.elim r
    | _ + 3, r => Empty.elim r
  funUpdate {n} f :=
    match n, f with
    | 0, TreeConst.root => rootTerm
    | 0, TreeConst.nsk => nskTerm
    | _ + 1, f => Empty.elim f

/-! ### Semantic Accessors and Realization Lemmas for `TreeTermination` -/

private def tRoot {M : Type} (I : treeLang.Structure M) : M :=
  @Structure.funMap treeLang M I 0 TreeConst.root finZeroElim

private def tNsk {M : Type} (I : treeLang.Structure M) : M :=
  @Structure.funMap treeLang M I 0 TreeConst.nsk finZeroElim

private def tTermd {M : Type} (I : treeLang.Structure M) (x : M) : Prop :=
  @Structure.RelMap treeLang M I 1 () ![x]

private def tLeq {M : Type} (I : treeLang.Structure M) (x y : M) : Prop :=
  @Structure.RelMap treeLang M I 2 TreeBinRel.leq ![x, y]

private def tAck {M : Type} (I : treeLang.Structure M) (x y : M) : Prop :=
  @Structure.RelMap treeLang M I 2 TreeBinRel.ack ![x, y]

private def tChild {M : Type} (I : treeLang.Structure M) (y x : M) : Prop :=
  tLeq I x y ∧ x ≠ y ∧ ∀ w : M, tLeq I x w ∧ tLeq I w y → w = x ∨ w = y

private def tChildExcl {M : Type} (I : treeLang.Structure M) (d₀ y x : M) : Prop :=
  tLeq I x y ∧ x ≠ y ∧ ∀ w : M, w ≠ d₀ → tLeq I x w ∧ tLeq I w y → w = x ∨ w = y

private theorem fin1_eq {M : Type} (xs : Fin 1 → M) : xs = ![xs 0] :=
  funext fun i ↦ match i with | ⟨0, _⟩ => rfl

private theorem fin2_eq {M : Type} (xs : Fin 2 → M) : xs = ![xs 0, xs 1] :=
  funext fun i ↦ match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private theorem treeStruct_ext {M : Type} {I₁ I₂ : treeLang.Structure M}
    (hr : tRoot I₁ = tRoot I₂) (hn : tNsk I₁ = tNsk I₂)
    (ht : ∀ x, tTermd I₁ x ↔ tTermd I₂ x)
    (hl : ∀ x y, tLeq I₁ x y ↔ tLeq I₂ x y)
    (ha : ∀ x y, tAck I₁ x y ↔ tAck I₂ x y) : I₁ = I₂ := by
  cases I₁ with | mk f₁ r₁ =>
  cases I₂ with | mk f₂ r₂ =>
  congr 1
  · funext n f xs
    rcases n with _ | n
    · have hxs : xs = finZeroElim := funext finZeroElim
      rw [hxs]
      cases f with
      | root => exact hr
      | nsk => exact hn
    · exact Empty.elim f
  · funext n r xs
    rcases n with _ | (_ | (_ | n))
    · exact Empty.elim r
    · cases r
      rw [fin1_eq xs]
      exact propext (ht (xs 0))
    · rw [fin2_eq xs]
      cases r with
      | leq => exact propext (hl (xs 0) (xs 1))
      | ack => exact propext (ha (xs 0) (xs 1))
    · exact Empty.elim r

private theorem realize_rootTerm {M : Type} (I : treeLang.Structure M) {α : Type*} (v : α → M) :
    @Term.realize treeLang M I α v rootTerm = tRoot I := by
  let _ : treeLang.Structure M := I
  simp only [rootTerm, Constants.term, Term.realize_func, tRoot]
  exact congrArg _ (funext finZeroElim)

private theorem realize_nskTerm {M : Type} (I : treeLang.Structure M) {α : Type*} (v : α → M) :
    @Term.realize treeLang M I α v nskTerm = tNsk I := by
  let _ : treeLang.Structure M := I
  simp only [nskTerm, Constants.term, Term.realize_func, tNsk]
  exact congrArg _ (funext finZeroElim)

private theorem realize_childBForm {M : Type} (I : treeLang.Structure M) {α : Type*} {n : ℕ}
    (y x : treeLang.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    @BoundedFormula.Realize treeLang M I α n (childBForm y x) v xs ↔
      tChild I
        (@Term.realize treeLang M I (α ⊕ Fin n) (Sum.elim v xs) y)
        (@Term.realize treeLang M I (α ⊕ Fin n) (Sum.elim v xs) x) := by
  let _ : treeLang.Structure M := I
  simp only [childBForm, leqBForm, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, BoundedFormula.realize_rel₂, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_sup, Term.realize_relabel,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, tChild, tLeq, and_assoc]
  have hcomp : ∀ w : M, (Sum.elim v (Fin.snoc xs w) ∘ Sum.map id Fin.castSucc) = Sum.elim v xs := by
    intro w
    funext a
    cases a with
    | inl _ => rfl
    | inr i => simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr, Fin.snoc_castSucc]
  simp_rw [hcomp]

private theorem snoc1_0 {M : Type} (xs : Fin 0 → M) (a : M) :
    (Fin.snoc (α := fun _ ↦ M) xs a) 0 = a :=
  Fin.snoc_last (α := fun _ ↦ M) a xs

private theorem snoc2_0 {M : Type} (xs : Fin 0 → M) (a b : M) :
    (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs a) b) 0 = a := by
  change (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs a) b) (Fin.castSucc 0) = a
  rw [Fin.snoc_castSucc, snoc1_0]

private theorem snoc2_1 {M : Type} (xs : Fin 0 → M) (a b : M) :
    (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs a) b) 1 = b :=
  Fin.snoc_last (α := fun _ ↦ M) b (Fin.snoc (α := fun _ ↦ M) xs a)

private theorem snoc3_0 {M : Type} (xs : Fin 0 → M) (a b c : M) :
    (Fin.snoc (α := fun _ ↦ M)
      (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs a) b) c) 0 = a := by
  change (Fin.snoc (α := fun _ ↦ M)
    (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs a) b) c) (Fin.castSucc 0) = a
  rw [Fin.snoc_castSucc, snoc2_0]

private theorem snoc3_1 {M : Type} (xs : Fin 0 → M) (a b c : M) :
    (Fin.snoc (α := fun _ ↦ M)
      (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs a) b) c) 1 = b := by
  change (Fin.snoc (α := fun _ ↦ M)
    (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs a) b) c) (Fin.castSucc 1) = b
  rw [Fin.snoc_castSucc, snoc2_1]

private theorem snoc3_2 {M : Type} (xs : Fin 0 → M) (a b c : M) :
    (Fin.snoc (α := fun _ ↦ M)
      (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M) xs a) b) c) 2 = c :=
  Fin.snoc_last (α := fun _ ↦ M) c _

private theorem realize_treeAxiom_iff {M : Type} (I : treeLang.Structure M) :
    @Sentence.Realize treeLang M I treeAxiom ↔
      (∀ x, tLeq I x x) ∧
      (∀ x y, tLeq I x y → tLeq I y x → x = y) ∧
      (∀ x y z, tLeq I x y → tLeq I y z → tLeq I x z) ∧
      (∀ x, tLeq I (tRoot I) x) ∧
      (∀ x y z, tLeq I x z → tLeq I y z → tLeq I x y ∨ tLeq I y x) := by
  let _ : treeLang.Structure M := I
  rw [treeAxiom]
  simp only [Sentence.realize_inf, Relations.realize_reflexive, Relations.realize_antisymmetric,
    Relations.realize_transitive]
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_sup, leqBForm,
    BoundedFormula.realize_rel₂, realize_rootTerm, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, snoc1_0, snoc3_0, snoc3_1, snoc3_2, tLeq]
  constructor
  · rintro ⟨⟨⟨⟨hrefl, hanti⟩, htrans⟩, hmin⟩, htree⟩
    exact ⟨hrefl.refl, fun _ _ ↦ hanti.antisymm _ _, fun _ _ _ ↦ htrans.trans _ _ _, hmin,
      fun x y z h1 h2 ↦ htree x y z ⟨h1, h2⟩⟩
  · rintro ⟨hrefl, hanti, htrans, hmin, htree⟩
    exact ⟨⟨⟨⟨⟨hrefl⟩, ⟨fun _ _ ↦ hanti _ _⟩⟩, ⟨fun _ _ _ ↦ htrans _ _ _⟩⟩, hmin⟩,
      fun x y z ⟨h1, h2⟩ ↦ htree x y z h1 h2⟩

private theorem realize_treeInit_iff {M : Type} (I : treeLang.Structure M) :
    @Sentence.Realize treeLang M I treeInit ↔
      (∀ x, ¬ tTermd I x) ∧ (∀ x y, ¬ tAck I x y) := by
  let _ : treeLang.Structure M := I
  rw [treeInit, Sentence.realize_inf]
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_not, termdBForm, ackBForm, BoundedFormula.realize_rel₁,
    BoundedFormula.realize_rel₂, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    snoc1_0, snoc2_0, snoc2_1, tTermd, tAck]

private theorem realize_treeSafety_iff {M : Type} (I : treeLang.Structure M) :
    @Sentence.Realize treeLang M I treeSafety ↔ (tTermd I (tRoot I) → tTermd I (tNsk I)) := by
  let _ : treeLang.Structure M := I
  rw [treeSafety, Sentence.realize_imp]
  simp only [Sentence.Realize, Formula.Realize, termdBForm, BoundedFormula.realize_rel₁,
    realize_rootTerm, realize_nskTerm, tTermd]

private theorem realize_treeUniversalSafety_iff {M : Type} (I : treeLang.Structure M) :
    @Sentence.Realize treeLang M I treeUniversalSafety ↔
      (tTermd I (tRoot I) → ∀ x, tTermd I x) := by
  let _ : treeLang.Structure M := I
  rw [treeUniversalSafety, Sentence.realize_imp]
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, termdBForm,
    BoundedFormula.realize_rel₁, realize_rootTerm, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, snoc1_0, tTermd]

private theorem realize_treeTrans_iff {M : Type} (I I' : treeLang.Structure M) :
    @Sentence.Realize (treeLang.sum treeLang) M (@Language.sumStructure treeLang treeLang M I I')
      treeTrans ↔
      (∀ x y, tLeq I' x y ↔ tLeq I x y) ∧
      tRoot I' = tRoot I ∧
      tNsk I' = tNsk I ∧
      ∃ n : M,
        (∀ c, tChild I c n → tAck I c n) ∧
        (∀ x, tTermd I' x ↔ tTermd I x ∨ x = n) ∧
        (∀ x y, tAck I' x y ↔ tAck I x y ∨ (x = n ∧ tChild I n y)) := by
  let S : (treeLang.sum treeLang).Structure M := @Language.sumStructure treeLang treeLang M I I'
  let _ : (treeLang.sum treeLang).Structure M := S
  have hExp : @LHom.IsExpansionOn treeLang (treeLang.sum treeLang) LHom.sumInl M I S :=
    @LHom.IsExpansionOn.mk treeLang (treeLang.sum treeLang) LHom.sumInl M I S
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hchild : ∀ {n : ℕ} (y x : treeLang.Term (Empty ⊕ Fin n)) (xs : Fin n → M),
      @BoundedFormula.Realize (treeLang.sum treeLang) M S Empty n
        (LHom.sumInl.onBoundedFormula (childBForm y x)) default xs ↔
      tChild I
        (@Term.realize treeLang M I (Empty ⊕ Fin n) (Sum.elim default xs) y)
        (@Term.realize treeLang M I (Empty ⊕ Fin n) (Sum.elim default xs) x) := by
    intro n y x xs
    rw [@LHom.realize_onBoundedFormula treeLang (treeLang.sum treeLang) M I Empty S LHom.sumInl
      hExp n (childBForm y x) default xs]
    exact realize_childBForm I y x default xs
  rw [treeTrans]
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_iff,
    BoundedFormula.realize_imp, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    hchild, Constants.term, Term.realize, Function.comp_apply, Sum.elim_inr,
    snoc2_0, snoc2_1, snoc3_0, snoc3_1, snoc3_2, tLeq, tAck, tTermd, tRoot, tNsk, and_assoc]
  simp only [Relations.boundedFormula₁, Relations.boundedFormula₂, Relations.boundedFormula,
    BoundedFormula.Realize]
  refine and_congr (forall_congr' fun x ↦ forall_congr' fun y ↦ ?_)
    (and_congr ?_ (and_congr ?_ (exists_congr fun n ↦
      and_congr (forall_congr' fun c ↦ imp_congr Iff.rfl ?_)
        (and_congr (forall_congr' fun x ↦ iff_congr ?_ (or_congr ?_ Iff.rfl))
          (forall_congr' fun x ↦ forall_congr' fun y ↦ iff_congr ?_ (or_congr ?_ Iff.rfl))))))
  · refine iff_congr (iff_of_eq (congrArg _ ?_)) (iff_of_eq (congrArg _ ?_))
    · rw [fin2_eq (fun i ↦ _)]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Term.realize_var, Sum.elim_inr, snoc2_0, snoc2_1]
    · rw [fin2_eq (fun i ↦ _)]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Term.realize_var, Sum.elim_inr, snoc2_0, snoc2_1]
  · exact iff_of_eq (congrArg₂ Eq (congrArg _ (funext finZeroElim))
      (congrArg _ (funext finZeroElim)))
  · exact iff_of_eq (congrArg₂ Eq (congrArg _ (funext finZeroElim))
      (congrArg _ (funext finZeroElim)))
  · refine iff_of_eq (congrArg _ ?_)
    rw [fin2_eq (fun i ↦ _)]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Term.realize_var, Sum.elim_inr, snoc2_0, snoc2_1]
  · refine iff_of_eq (congrArg _ ?_)
    rw [fin1_eq (fun i ↦ _)]; simp only [Matrix.cons_val_zero, Term.realize_var, Sum.elim_inr,
      snoc2_1]
  · refine iff_of_eq (congrArg _ ?_)
    rw [fin1_eq (fun i ↦ _)]; simp only [Matrix.cons_val_zero, Term.realize_var, Sum.elim_inr,
      snoc2_1]
  · refine iff_of_eq (congrArg _ ?_)
    rw [fin2_eq (fun i ↦ _)]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Term.realize_var, Sum.elim_inr, snoc3_1, snoc3_2]
  · refine iff_of_eq (congrArg _ ?_)
    rw [fin2_eq (fun i ↦ _)]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Term.realize_var, Sum.elim_inr, snoc3_1, snoc3_2]

/-- Key tree-order lemma: in any model of $\Gamma_{\mathrm{tree}}$, deleting $d_0$ yields
$\mathsf{child}_{\setminus d_0}(y, x) \iff \mathsf{child}(y, x) \vee (\mathsf{child}(y, d_0) \wedge
\mathsf{child}(d_0, x))$ for all $x, y \neq d_0$. -/
private theorem tChildExcl_iff {M : Type} {I : treeLang.Structure M}
    (hax : @Sentence.Realize treeLang M I treeAxiom) {d₀ y x : M}
    (hx : x ≠ d₀) (hy : y ≠ d₀) :
    tChildExcl I d₀ y x ↔ tChild I y x ∨ (tChild I y d₀ ∧ tChild I d₀ x) := by
  have ⟨_, hanti, htrans, _, htree⟩ := (realize_treeAxiom_iff I).1 hax
  constructor
  · rintro ⟨hxy, hne, hmid⟩
    by_cases hbetween : tLeq I x d₀ ∧ tLeq I d₀ y
    · right
      refine ⟨⟨hbetween.2, hy.symm, fun w ⟨h1, h2⟩ ↦ ?_⟩,
        ⟨hbetween.1, hx, fun w ⟨h1, h2⟩ ↦ ?_⟩⟩
      · by_cases hwd : w = d₀
        · exact Or.inl hwd
        · rcases hmid w hwd ⟨htrans x d₀ w hbetween.1 h1, h2⟩ with rfl | rfl
          · exact absurd (hanti w d₀ hbetween.1 h1) hx
          · exact Or.inr rfl
      · by_cases hwd : w = d₀
        · exact Or.inr hwd
        · rcases hmid w hwd ⟨h1, htrans w d₀ y h2 hbetween.2⟩ with rfl | rfl
          · exact Or.inl rfl
          · exact absurd (hanti d₀ w hbetween.2 h2) hy.symm
    · left
      refine ⟨hxy, hne, fun w ⟨h1, h2⟩ ↦ ?_⟩
      by_cases hwd : w = d₀
      · subst hwd
        exact absurd ⟨h1, h2⟩ hbetween
      · exact hmid w hwd ⟨h1, h2⟩
  · rintro (⟨hxy, hne, hmid⟩ | ⟨⟨hdy, hdyne, hmid2⟩, ⟨hxd, hxdne, hmid1⟩⟩)
    · exact ⟨hxy, hne, fun w _ hw ↦ hmid w hw⟩
    · refine ⟨htrans x d₀ y hxd hdy, fun hxy ↦ hxdne (hanti x d₀ hxd (hxy ▸ hdy)),
        fun w hwd ⟨hxw, hwy⟩ ↦ ?_⟩
      rcases htree w d₀ y hwy hdy with hwd' | hdw'
      · rcases hmid1 w ⟨hxw, hwd'⟩ with rfl | hEq
        · exact Or.inl rfl
        · exact absurd hEq hwd
      · rcases hmid2 w ⟨hdw', hwy⟩ with hEq | rfl
        · exact absurd hEq hwd
        · exact Or.inr rfl

/-- Realization of `treeUpdate.formula` in `(M, Ih ⊎ Il)` at `d₀`. -/
private theorem realize_treeUpdate_iff {M : Type} (Ih Il : treeLang.Structure M) (d₀ : M) :
    @Formula.Realize (treeLang.sum treeLang) M (@Language.sumStructure treeLang treeLang M Ih Il)
      Unit treeUpdate.formula (fun _ ↦ d₀) ↔
      (d₀ ≠ tRoot Ih ∧ d₀ ≠ tNsk Ih) ∧
      (∀ x, tTermd Il x ↔ tTermd Ih x) ∧
      (∀ x y, tLeq Il x y ↔ tLeq Ih x y) ∧
      (∀ x y, tAck Il x y ↔
        (tAck Ih x y ∧ x ≠ d₀ ∧ y ≠ d₀) ∨
        (tAck Ih x d₀ ∧ tChild Ih d₀ y) ∨
        (tChild Ih x d₀ ∧ tAck Ih d₀ y)) ∧
      tRoot Il = tRoot Ih ∧
      tNsk Il = tNsk Ih := by
  rw [treeUpdate.realize_formula_iff Ih Il d₀]
  let _ : treeLang.Structure M := Ih
  have hpre : @Formula.Realize treeLang M Ih Unit treeUpdate.precond (fun _ ↦ d₀) ↔
      d₀ ≠ tRoot Ih ∧ d₀ ≠ tNsk Ih := by
    simp only [treeUpdate, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
      Term.realize_var, realize_rootTerm, realize_nskTerm]
  have hrel :
      (∀ {n : ℕ} (r : treeLang.Relations n) (xs : Fin n → M),
        @Structure.RelMap treeLang M Il n r xs ↔
          @Formula.Realize treeLang M Ih (Fin n ⊕ Unit) (treeUpdate.relUpdate r)
            (Sum.elim xs (fun _ ↦ d₀))) ↔
      (∀ x, tTermd Il x ↔ tTermd Ih x) ∧
      (∀ x y, tLeq Il x y ↔ tLeq Ih x y) ∧
      (∀ x y, tAck Il x y ↔
        (tAck Ih x y ∧ x ≠ d₀ ∧ y ≠ d₀) ∨
        (tAck Ih x d₀ ∧ tChild Ih d₀ y) ∨
        (tChild Ih x d₀ ∧ tAck Ih d₀ y)) := by
    constructor
    · intro h
      refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
      · simpa only [tTermd, treeUpdate, Formula.realize_rel₁, Term.realize_var, Sum.elim_inl,
          Matrix.cons_val_zero] using h (n := 1) () ![x]
      · simpa only [tLeq, treeUpdate, Formula.realize_rel₂, Term.realize_var, Sum.elim_inl,
          Matrix.cons_val_zero, Matrix.cons_val_one] using h (n := 2) TreeBinRel.leq ![x, y]
      · have h2 := h (n := 2) TreeBinRel.ack ![x, y]
        simp only [treeUpdate, treeAckUpdate, Formula.Realize, BoundedFormula.realize_sup,
          BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
          ackBForm, BoundedFormula.realize_rel₂, realize_childBForm Ih, Term.realize_var,
          Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
          and_assoc, or_assoc] at h2
        exact h2
    · rintro ⟨ht, hl, ha⟩ n r xs
      rcases n with _ | (_ | (_ | n))
      · exact Empty.elim r
      · cases r
        rw [fin1_eq xs]
        simpa only [tTermd, treeUpdate, Formula.realize_rel₁, Term.realize_var, Sum.elim_inl,
          Matrix.cons_val_zero] using ht (xs 0)
      · rw [fin2_eq xs]
        cases r with
        | leq =>
          simpa only [tLeq, treeUpdate, Formula.realize_rel₂, Term.realize_var, Sum.elim_inl,
            Matrix.cons_val_zero, Matrix.cons_val_one] using hl (xs 0) (xs 1)
        | ack =>
          have h2 := ha (xs 0) (xs 1)
          simp only [treeUpdate, treeAckUpdate, Formula.Realize, BoundedFormula.realize_sup,
            BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
            ackBForm, BoundedFormula.realize_rel₂, realize_childBForm Ih, Term.realize_var,
            Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, tAck, ne_eq,
            and_assoc, or_assoc] at h2 ⊢
          exact h2
      · exact Empty.elim r
  have hfun :
      (∀ {n : ℕ} (f : treeLang.Functions n) (xs : Fin n → M),
        @Structure.funMap treeLang M Il n f xs =
          @Term.realize treeLang M Ih (Fin n ⊕ Unit) (Sum.elim xs (fun _ ↦ d₀))
            (treeUpdate.funUpdate f)) ↔
      tRoot Il = tRoot Ih ∧ tNsk Il = tNsk Ih := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · simpa only [tRoot, treeUpdate, realize_rootTerm] using
          h (n := 0) TreeConst.root finZeroElim
      · simpa only [tNsk, treeUpdate, realize_nskTerm] using
          h (n := 0) TreeConst.nsk finZeroElim
    · rintro ⟨hr, hn⟩ n f xs
      rcases n with _ | n
      · have hxs : xs = finZeroElim := funext finZeroElim
        rw [hxs]
        cases f with
        | root => simpa only [tRoot, treeUpdate, realize_rootTerm] using hr
        | nsk => simpa only [tNsk, treeUpdate, realize_nskTerm] using hn
      · exact Empty.elim f
  rw [hpre, hrel, hfun, and_assoc, and_assoc, and_assoc, and_assoc]

/-! ### Substructure Restriction to `Set.univ \ {d₀}` and Verification Conditions ($k = 2$) -/

@[instance_reducible]
private def restrictTreeStruct {M : Type} (I : treeLang.Structure M) (d₀ : M)
    (hr : tRoot I ≠ d₀) (hn : tNsk I ≠ d₀) :
    treeLang.Structure ((Set.univ : Set M) \ {d₀} : Set M) where
  funMap {n} f _ :=
    match n, f with
    | 0, TreeConst.root => ⟨tRoot I, trivial, hr⟩
    | 0, TreeConst.nsk => ⟨tNsk I, trivial, hn⟩
    | _ + 1, f => Empty.elim f
  RelMap {n} r xs := @Structure.RelMap treeLang M I n r (Subtype.val ∘ xs)

private theorem restrictTreeStruct_hfun {M : Type} (I : treeLang.Structure M) (d₀ : M)
    (hr : tRoot I ≠ d₀) (hn : tNsk I ≠ d₀) {n : ℕ} (f : treeLang.Functions n)
    (xs : Fin n → ((Set.univ : Set M) \ {d₀} : Set M)) :
    ((@Structure.funMap treeLang ((Set.univ : Set M) \ {d₀} : Set M)
        (restrictTreeStruct I d₀ hr hn) n f xs) : M) =
      @Structure.funMap treeLang M I n f (Subtype.val ∘ xs) := by
  rcases n with _ | n
  · cases f with
    | root => exact congrArg _ (funext finZeroElim)
    | nsk => exact congrArg _ (funext finZeroElim)
  · exact Empty.elim f

private theorem tTermd_restrict {M : Type} (I : treeLang.Structure M) (d₀ : M)
    (hr : tRoot I ≠ d₀) (hn : tNsk I ≠ d₀) (x : ((Set.univ : Set M) \ {d₀} : Set M)) :
    tTermd (restrictTreeStruct I d₀ hr hn) x ↔ tTermd I x :=
  iff_of_eq (congrArg (@Structure.RelMap treeLang M I 1 ()) (fin1_eq (Subtype.val ∘ ![x])))

private theorem tLeq_restrict {M : Type} (I : treeLang.Structure M) (d₀ : M)
    (hr : tRoot I ≠ d₀) (hn : tNsk I ≠ d₀) (x y : ((Set.univ : Set M) \ {d₀} : Set M)) :
    tLeq (restrictTreeStruct I d₀ hr hn) x y ↔ tLeq I x y :=
  iff_of_eq (congrArg (@Structure.RelMap treeLang M I 2 TreeBinRel.leq)
    (fin2_eq (Subtype.val ∘ ![x, y])))

private theorem tAck_restrict {M : Type} (I : treeLang.Structure M) (d₀ : M)
    (hr : tRoot I ≠ d₀) (hn : tNsk I ≠ d₀) (x y : ((Set.univ : Set M) \ {d₀} : Set M)) :
    tAck (restrictTreeStruct I d₀ hr hn) x y ↔ tAck I x y :=
  iff_of_eq (congrArg (@Structure.RelMap treeLang M I 2 TreeBinRel.ack)
    (fin2_eq (Subtype.val ∘ ![x, y])))

private theorem tChild_restrict {M : Type} (I : treeLang.Structure M) (d₀ : M)
    (hr : tRoot I ≠ d₀) (hn : tNsk I ≠ d₀) (y x : ((Set.univ : Set M) \ {d₀} : Set M)) :
    tChild (restrictTreeStruct I d₀ hr hn) y x ↔ tChildExcl I d₀ y x := by
  simp only [tChild, tChildExcl, tLeq_restrict, ne_eq, Subtype.ext_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h w hw hle ↦ ?_, fun h w hle ↦ ?_⟩)
  · exact h ⟨w, trivial, hw⟩ hle
  · exact h w w.2.2 hle

/-- All seven verification conditions of Figure 1 hold for `treeSpec`, `treeSafety`, cutoff
$k = 2$, and the paper's exact high-low update `treeUpdate` (`main.tex:795-818`). -/
theorem treeTermination_allVCs : AllVCs.{0, 0, 0} treeSpec treeSafety 2 treeUpdate := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · -- VC (1): ι-preservation
    rw [isValid_iff]
    intro M _ I v
    rw [← sumStructure_reduct_eq I]
    let Ih := @LHom.reduct treeLang (treeLang.sum treeLang) LHom.sumInl M I
    let Il := @LHom.reduct treeLang (treeLang.sum treeLang) LHom.sumInr M I
    have hv : v = fun _ ↦ v () := funext fun _ ↦ rfl
    rw [hv, realize_vcIota_iff]
    set d₀ := v ()
    rintro ⟨_, hinit, heta⟩
    have ⟨hnt, hna⟩ := (realize_treeInit_iff Ih).1 hinit
    have ⟨⟨hnr, hnn⟩, htd, _, hack, hroot, hnsk⟩ := (realize_treeUpdate_iff Ih Il d₀).1 heta
    have hrl : tRoot Il ≠ d₀ := hroot ▸ hnr.symm
    have hnl : tNsk Il ≠ d₀ := hnsk ▸ hnn.symm
    let IlSub := restrictTreeStruct Il d₀ hrl hnl
    rw [← realize_excludeSentence_univ_sdiff Il d₀ ⟨tRoot Il, trivial, hrl⟩ IlSub
      (restrictTreeStruct_hfun Il d₀ hrl hnl) (fun _ _ ↦ Iff.rfl)]
    change @Sentence.Realize treeLang _ IlSub treeInit
    rw [realize_treeInit_iff]
    refine ⟨fun x hx ↦ hnt x ((htd x).1 ((tTermd_restrict Il d₀ hrl hnl x).1 hx)),
      fun x y hxy ↦ ?_⟩
    rcases (hack x y).1 ((tAck_restrict Il d₀ hrl hnl x y).1 hxy) with
      ⟨h1, _, _⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
    · exact hna x y h1
    · exact hna x d₀ h1
    · exact hna d₀ y h1
  · -- VC (2): τ-preservation
    rw [isValid_iff]
    intro M _ I v
    rw [← quadStructure_reduct_eq I]
    let Ih := @LHom.reduct treeLang (QuadLang treeLang) (inlH treeLang) M I
    let Il := @LHom.reduct treeLang (QuadLang treeLang) (inlL treeLang) M I
    let Ih' := @LHom.reduct treeLang (QuadLang treeLang) (inrH treeLang) M I
    let Il' := @LHom.reduct treeLang (QuadLang treeLang) (inrL treeLang) M I
    have hv : v = fun _ ↦ v () := funext fun _ ↦ rfl
    rw [hv, realize_vcTau_iff]
    set d₀ := v ()
    rintro ⟨hax, _, heta, heta', htr⟩
    have ⟨⟨hnr, hnn⟩, htd, hleq, hack, hroot, hnsk⟩ := (realize_treeUpdate_iff Ih Il d₀).1 heta
    have ⟨⟨hnr', hnn'⟩, htd', hleq', hack', hroot', hnsk'⟩ :=
      (realize_treeUpdate_iff Ih' Il' d₀).1 heta'
    have ⟨hleqT, hrootT, hnskT, n, hpreN, htdT, hackT⟩ := (realize_treeTrans_iff Ih Ih').1 htr
    have hrl : tRoot Il ≠ d₀ := hroot ▸ hnr.symm
    have hnl : tNsk Il ≠ d₀ := hnsk ▸ hnn.symm
    have hrl' : tRoot Il' ≠ d₀ := hroot' ▸ hnr'.symm
    have hnl' : tNsk Il' ≠ d₀ := hnsk' ▸ hnn'.symm
    let IlSub := restrictTreeStruct Il d₀ hrl hnl
    let Il'Sub := restrictTreeStruct Il' d₀ hrl' hnl'
    have hfunSum : ∀ {k : ℕ} (f : (treeLang.sum treeLang).Functions k)
        (xs : Fin k → ((Set.univ : Set M) \ {d₀} : Set M)),
        ((@Structure.funMap (treeLang.sum treeLang) ((Set.univ : Set M) \ {d₀} : Set M)
            (@Language.sumStructure treeLang treeLang _ IlSub Il'Sub) k f xs) : M) =
          @Structure.funMap (treeLang.sum treeLang) M
            (@Language.sumStructure treeLang treeLang M Il Il') k f (Subtype.val ∘ xs) := by
      intro k f xs
      cases f with
      | inl f => exact restrictTreeStruct_hfun Il d₀ hrl hnl f xs
      | inr f => exact restrictTreeStruct_hfun Il' d₀ hrl' hnl' f xs
    have hrelSum : ∀ {k : ℕ} (r : (treeLang.sum treeLang).Relations k)
        (xs : Fin k → ((Set.univ : Set M) \ {d₀} : Set M)),
        @Structure.RelMap (treeLang.sum treeLang) ((Set.univ : Set M) \ {d₀} : Set M)
            (@Language.sumStructure treeLang treeLang _ IlSub Il'Sub) k r xs ↔
          @Structure.RelMap (treeLang.sum treeLang) M
            (@Language.sumStructure treeLang treeLang M Il Il') k r (Subtype.val ∘ xs) := by
      intro k r xs
      cases r <;> exact Iff.rfl
    rw [← realize_excludeSentence_univ_sdiff (L := treeLang.sum treeLang)
      (@Language.sumStructure treeLang treeLang M Il Il') d₀ ⟨tRoot Il, trivial, hrl⟩
      (@Language.sumStructure treeLang treeLang _ IlSub Il'Sub) hfunSum hrelSum]
    rw [@Sentence.realize_sup (treeLang.sum treeLang) _
      (@Language.sumStructure treeLang treeLang _ IlSub Il'Sub)]
    have hchildEq : ∀ a b, tChild Ih' a b ↔ tChild Ih a b := fun a b ↦ by simp only [tChild, hleqT]
    have haxL : @Sentence.Realize treeLang M Il treeAxiom := by
      rw [realize_treeAxiom_iff]
      have ⟨h1, h2, h3, h4, h5⟩ := (realize_treeAxiom_iff Ih).1 hax
      exact ⟨fun x ↦ (hleq x x).2 (h1 x),
        fun x y ha hb ↦ h2 x y ((hleq x y).1 ha) ((hleq y x).1 hb),
        fun x y z ha hb ↦ (hleq x z).2 (h3 x y z ((hleq x y).1 ha) ((hleq y z).1 hb)),
        fun x ↦ (hleq _ x).2 (hroot ▸ h4 x),
        fun x y z ha hb ↦ (h5 x y z ((hleq x z).1 ha) ((hleq y z).1 hb)).imp
          (hleq x y).2 (hleq y x).2⟩
    have hchildL : ∀ a b, tChild Il a b ↔ tChild Ih a b := fun a b ↦ by simp only [tChild, hleq]
    have hchildSub : ∀ a b : ((Set.univ : Set M) \ {d₀} : Set M),
        tChild IlSub a b ↔ tChild Ih a b ∨ (tChild Ih a d₀ ∧ tChild Ih d₀ b) := by
      intro a b
      rw [tChild_restrict, tChildExcl_iff haxL b.2.2 a.2.2, hchildL, hchildL, hchildL]
    by_cases hnd : n = d₀
    · -- Case 1: `n = d₀`, simulated by a stutter (`idSentence`)
      right
      subst hnd
      rw [realize_idSentence_iff IlSub Il'Sub]
      apply treeStruct_ext
      · exact Subtype.ext
          (show tRoot Il = tRoot Il' from hroot.trans (hrootT.symm.trans hroot'.symm))
      · exact Subtype.ext
          (show tNsk Il = tNsk Il' from hnsk.trans (hnskT.symm.trans hnsk'.symm))
      · intro x
        rw [tTermd_restrict, tTermd_restrict, htd' x, htdT x, htd x]
        have hx : (x : M) ≠ d₀ := x.2.2
        simp only [hx, or_false]
      · intro x y
        rw [tLeq_restrict, tLeq_restrict, hleq' x y, hleqT x y, hleq x y]
      · intro x y
        rw [tAck_restrict, tAck_restrict, hack' x y, hack x y]
        have hx : (x : M) ≠ d₀ := x.2.2
        simp only [hackT, hchildEq, hx, false_and, or_false, true_and]
        constructor
        · rintro (h1 | h2 | ⟨hc, h3⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨hc, Or.inl h3⟩)
        · rintro (h1 | h2 | ⟨hc, h3 | h4⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨hc, h3⟩)
          · exact Or.inr (Or.inl ⟨hpreN x hc, h4⟩)
    · -- Case 2: `n ≠ d₀`, simulated by `terminate(n)` in the low state
      left
      change @Sentence.Realize (treeLang.sum treeLang) _
        (@Language.sumStructure treeLang treeLang _ IlSub Il'Sub) treeTrans
      rw [realize_treeTrans_iff IlSub Il'Sub]
      refine ⟨fun x y ↦ ?_, ?_, ?_, ⟨n, trivial, hnd⟩, ?_, ?_, ?_⟩
      · rw [tLeq_restrict, tLeq_restrict, hleq' x y, hleqT x y, hleq x y]
      · exact Subtype.ext
          (show tRoot Il' = tRoot Il from hroot'.trans (hrootT.trans hroot.symm))
      · exact Subtype.ext
          (show tNsk Il' = tNsk Il from hnsk'.trans (hnskT.trans hnsk.symm))
      · intro c hch
        rw [hchildSub] at hch
        rw [tAck_restrict, hack c n]
        rcases hch with h1 | ⟨h1, h2⟩
        · exact Or.inl ⟨hpreN c h1, c.2.2, hnd⟩
        · exact Or.inr (Or.inr ⟨h1, hpreN d₀ h2⟩)
      · intro x
        rw [tTermd_restrict, tTermd_restrict, htd' x, htdT x, htd x, Subtype.ext_iff]
      · intro x y
        rw [tAck_restrict, tAck_restrict, hack' x y, hack x y, hchildSub, Subtype.ext_iff]
        have hdn : d₀ ≠ n := Ne.symm hnd
        have hx : (x : M) ≠ d₀ := x.2.2
        have hy : (y : M) ≠ d₀ := y.2.2
        simp only [hackT, hchildEq, hdn, false_and, or_false]
        constructor
        · rintro (⟨h1 | ⟨rfl, hc⟩, _, _⟩ | ⟨h1 | ⟨rfl, hc⟩, hc2⟩ | ⟨hc1, h2⟩)
          · exact Or.inl (Or.inl ⟨h1, hx, hy⟩)
          · exact Or.inr ⟨rfl, Or.inl hc⟩
          · exact Or.inl (Or.inr (Or.inl ⟨h1, hc2⟩))
          · exact Or.inr ⟨rfl, Or.inr ⟨hc, hc2⟩⟩
          · exact Or.inl (Or.inr (Or.inr ⟨hc1, h2⟩))
        · rintro ((⟨h1, _, _⟩ | ⟨h1, hc2⟩ | ⟨hc1, h2⟩) | ⟨rfl, hc | ⟨hc1, hc2⟩⟩)
          · exact Or.inl ⟨Or.inl h1, hx, hy⟩
          · exact Or.inr (Or.inl ⟨Or.inl h1, hc2⟩)
          · exact Or.inr (Or.inr ⟨hc1, h2⟩)
          · exact Or.inl ⟨Or.inr ⟨rfl, hc⟩, hnd, hy⟩
          · exact Or.inr (Or.inl ⟨Or.inr ⟨rfl, hc1⟩, hc2⟩)
  · -- VC (3): ¬φ-preservation
    rw [isValid_iff]
    intro M _ I v
    rw [← sumStructure_reduct_eq I]
    let Ih := @LHom.reduct treeLang (treeLang.sum treeLang) LHom.sumInl M I
    let Il := @LHom.reduct treeLang (treeLang.sum treeLang) LHom.sumInr M I
    have hv : v = fun _ ↦ v () := funext fun _ ↦ rfl
    rw [hv, realize_vcSafety_iff]
    set d₀ := v ()
    rintro ⟨_, hnotφ, heta⟩
    rw [realize_treeSafety_iff Ih, not_imp] at hnotφ
    have ⟨⟨hnr, hnn⟩, htd, _, _, hroot, hnsk⟩ := (realize_treeUpdate_iff Ih Il d₀).1 heta
    have hrl : tRoot Il ≠ d₀ := hroot ▸ hnr.symm
    have hnl : tNsk Il ≠ d₀ := hnsk ▸ hnn.symm
    let IlSub := restrictTreeStruct Il d₀ hrl hnl
    rw [← realize_excludeSentence_univ_sdiff Il d₀ ⟨tRoot Il, trivial, hrl⟩ IlSub
      (restrictTreeStruct_hfun Il d₀ hrl hnl) (fun _ _ ↦ Iff.rfl)]
    rw [@Sentence.realize_not treeLang _ IlSub, realize_treeSafety_iff]
    intro himp
    have hrtSub : tTermd IlSub (tRoot IlSub) := by
      rw [tTermd_restrict]
      exact (htd _).2 (show tTermd Ih (tRoot Il) from hroot ▸ hnotφ.1)
    have hnskSub : tTermd IlSub (tNsk IlSub) := himp hrtSub
    have hnskH : tTermd Ih (tNsk Il) := (htd _).1 ((tTermd_restrict Il d₀ hrl hnl _).1 hnskSub)
    exact hnotφ.2 (hnsk ▸ hnskH)
  · -- VC (4): projectability
    rw [isValid_iff]
    intro M _ I v
    rw [← sumStructure_reduct_eq I]
    let Ih := @LHom.reduct treeLang (treeLang.sum treeLang) LHom.sumInl M I
    let Il := @LHom.reduct treeLang (treeLang.sum treeLang) LHom.sumInr M I
    have hv : v = fun _ ↦ v () := funext fun _ ↦ rfl
    rw [hv, realize_vcProject_iff]
    set d₀ := v ()
    rintro ⟨_, heta⟩
    have ⟨⟨hnr, hnn⟩, _, _, _, hroot, hnsk⟩ := (realize_treeUpdate_iff Ih Il d₀).1 heta
    rw [@realize_closureFormula_iff treeLang _ M Il d₀]
    intro n f xs _
    rcases n with _ | n
    · have hxs : xs = finZeroElim := funext finZeroElim
      rw [hxs]
      cases f with
      | root =>
        change tRoot Il ≠ d₀
        rw [hroot]
        exact hnr.symm
      | nsk =>
        change tNsk Il ≠ d₀
        rw [hnsk]
        exact hnn.symm
    · exact Empty.elim f
  · -- VC (5): Γ-preservation
    rw [isValid_iff]
    intro M _ I v
    rw [← sumStructure_reduct_eq I]
    let Ih := @LHom.reduct treeLang (treeLang.sum treeLang) LHom.sumInl M I
    let Il := @LHom.reduct treeLang (treeLang.sum treeLang) LHom.sumInr M I
    have hv : v = fun _ ↦ v () := funext fun _ ↦ rfl
    rw [hv, realize_vcGamma_iff]
    set d₀ := v ()
    rintro ⟨hax, heta⟩
    have ⟨⟨hnr, hnn⟩, _, hleq, _, hroot, hnsk⟩ := (realize_treeUpdate_iff Ih Il d₀).1 heta
    have hrl : tRoot Il ≠ d₀ := hroot ▸ hnr.symm
    have hnl : tNsk Il ≠ d₀ := hnsk ▸ hnn.symm
    let IlSub := restrictTreeStruct Il d₀ hrl hnl
    rw [← realize_excludeSentence_univ_sdiff Il d₀ ⟨tRoot Il, trivial, hrl⟩ IlSub
      (restrictTreeStruct_hfun Il d₀ hrl hnl) (fun _ _ ↦ Iff.rfl)]
    change @Sentence.Realize treeLang _ IlSub treeAxiom
    rw [realize_treeAxiom_iff]
    have ⟨h1, h2, h3, h4, h5⟩ := (realize_treeAxiom_iff Ih).1 hax
    refine ⟨fun x ↦ (tLeq_restrict _ _ _ _ _ _).2 ((hleq x x).2 (h1 x)),
      fun x y ha hb ↦ Subtype.ext (h2 x y
        ((hleq x y).1 ((tLeq_restrict _ _ _ _ _ _).1 ha))
        ((hleq y x).1 ((tLeq_restrict _ _ _ _ _ _).1 hb))),
      fun x y z ha hb ↦ (tLeq_restrict _ _ _ _ _ _).2 ((hleq x z).2 (h3 x y z
        ((hleq x y).1 ((tLeq_restrict _ _ _ _ _ _).1 ha))
        ((hleq y z).1 ((tLeq_restrict _ _ _ _ _ _).1 hb)))),
      fun x ↦ (tLeq_restrict _ _ _ _ _ _).2 ((hleq _ x).2 (show tLeq Ih (tRoot Il) x from
        hroot ▸ h4 x)),
      fun x y z ha hb ↦ (h5 x y z
        ((hleq x z).1 ((tLeq_restrict _ _ _ _ _ _).1 ha))
        ((hleq y z).1 ((tLeq_restrict _ _ _ _ _ _).1 hb))).imp
        (fun h ↦ (tLeq_restrict _ _ _ _ _ _).2 ((hleq x y).2 h))
        (fun h ↦ (tLeq_restrict _ _ _ _ _ _).2 ((hleq y x).2 h))⟩
  · -- VC (6): θ-initiation (k = 2)
    rw [isValidSentence_iff]
    intro M _ I
    rw [realize_vcMuInit_iff]
    rintro ⟨_, _, hcard⟩
    rw [Sentence.realize_cardGe] at hcard
    have h3 : ∃ a b c : M, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      have hle : Cardinal.mk (Fin 3) ≤ Cardinal.mk M := by
        simpa only [Cardinal.mk_fin] using hcard
      obtain ⟨f⟩ := (Cardinal.le_def (Fin 3) M).1 hle
      exact ⟨f 0, f 1, f 2, f.injective.ne (by decide), f.injective.ne (by decide),
        f.injective.ne (by decide)⟩
    rcases h3 with ⟨a, b, c, hab, hac, hbc⟩
    have hpre : ∀ x : M, @Formula.Realize treeLang M I Unit treeUpdate.precond (fun _ ↦ x) ↔
        x ≠ tRoot I ∧ x ≠ tNsk I := by
      intro x
      let _ : treeLang.Structure M := I
      simp only [treeUpdate, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
        Term.realize_var, realize_rootTerm, realize_nskTerm]
    by_cases ha : a ≠ tRoot I ∧ a ≠ tNsk I
    · exact ⟨a, (hpre a).2 ha⟩
    · by_cases hb : b ≠ tRoot I ∧ b ≠ tNsk I
      · exact ⟨b, (hpre b).2 hb⟩
      · refine ⟨c, (hpre c).2 ⟨?_, ?_⟩⟩
        · intro hcr
          have har : a ≠ tRoot I := fun h ↦ hac (h.trans hcr.symm)
          have hbr : b ≠ tRoot I := fun h ↦ hbc (h.trans hcr.symm)
          have han : a = tNsk I := by
            by_contra h
            exact ha ⟨har, h⟩
          have hbn : b = tNsk I := by
            by_contra h
            exact hb ⟨hbr, h⟩
          exact hab (han.trans hbn.symm)
        · intro hcn
          have han : a ≠ tNsk I := fun h ↦ hac (h.trans hcn.symm)
          have hbn : b ≠ tNsk I := fun h ↦ hbc (h.trans hcn.symm)
          have har : a = tRoot I := by
            by_contra h
            exact ha ⟨h, han⟩
          have hbr : b = tRoot I := by
            by_contra h
            exact hb ⟨h, hbn⟩
          exact hab (har.trans hbr.symm)
  · -- VC (7): θ-consecution
    rw [isValid_iff]
    intro M _ I v
    rw [← sumStructure_reduct_eq I]
    let Ih := @LHom.reduct treeLang (treeLang.sum treeLang) LHom.sumInl M I
    let Ih' := @LHom.reduct treeLang (treeLang.sum treeLang) LHom.sumInr M I
    have hv : v = fun _ ↦ v () := funext fun _ ↦ rfl
    rw [hv, realize_vcMuConsec_iff]
    set d₀ := v ()
    rintro ⟨_, _, hpre, htr⟩
    have ⟨_, hrootT, hnskT, _⟩ := (realize_treeTrans_iff Ih Ih').1 htr
    simp only [treeUpdate, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
      Term.realize_var, realize_rootTerm, realize_nskTerm] at hpre ⊢
    rw [hrootT, hnskT]
    exact hpre

/-- Example 1 (`TreeTermination`, `main.tex:790`): applying Theorem 2 (`summary`) yields both a
strong size-reducing simulation and cutoff bound $k = 2$. This also provides a non-degenerate
intended-domain joint non-vacuity witness for Theorem 2, Lemma 6, Lemma 4, Lemma 1, and
Theorem 1. -/
theorem treeTermination_strong_simulation_and_cutoff :
    IsStrongSizeReducingSimulation treeSpec ℕ (treeSpec.safetyProp ℕ treeSafety) 2
        (finSizeReducingRel treeSpec ℕ treeUpdate.formula) ∧
      IsCutoff treeSpec ℕ (treeSpec.safetyProp ℕ treeSafety) 2 :=
  summary treeTermination_allVCs (by decide : 1 ≤ 2)

/-- Base case $|D| \le 2$ for `TreeTermination`: every finite domain of size at most $2$ satisfies
the Skolemized safety property. -/
theorem treeTermination_safe_le_two (D : Set ℕ) (hDne : D.Nonempty) (hDfin : D.Finite)
    (hDle : D.ncard ≤ 2) :
    (treeSpec.domainTS ℕ D).IsSafe (treeSpec.safetyProp ℕ treeSafety) := by
  let J : Set (FOState treeLang ℕ) :=
    {s | s.dom = D ∧ s.Satisfies treeAxiom ∧
      (∀ x y : s.dom, tAck s.interp x y → tTermd s.interp x) ∧
      (tTermd s.interp (tRoot s.interp) → ∀ x : s.dom, tTermd s.interp x)}
  apply TransitionSystem.isSafe_of_inductiveInvariant (J := J)
  · rw [TransitionSystem.isInductiveInvariant_iff]
    constructor
    · intro s hs
      rw [treeSpec.mem_domainTS_init_iff] at hs
      have ⟨hnt, hna⟩ := (realize_treeInit_iff s.interp).1 ((s.satisfies_iff _).1 hs.2.2)
      exact ⟨hs.1, hs.2.1, fun x y h ↦ absurd h (hna x y),
        fun h _ ↦ absurd h (hnt _)⟩
    · intro s s' hstep hsJ
      rw [treeSpec.domainTS_step_iff] at hstep
      rcases hstep with ⟨hds, hds', hsAx, hs'Ax, htwo⟩
      rw [FOState.satisfiesTwo_iff] at htwo
      rcases htwo with ⟨hdomEq, htrans⟩
      rcases s with ⟨Ds, hDs, Is⟩
      rcases s' with ⟨Ds', hDs', Is'⟩
      dsimp only at hds hds' hdomEq hsJ hsAx hs'Ax htrans
      subst hdomEq
      subst hds
      have ⟨_, hrootT, _, n, hpreN, htdT, hackT⟩ := (realize_treeTrans_iff Is Is').1 htrans
      have ⟨_, _, _, hmin, _⟩ := (realize_treeAxiom_iff Is).1 ((FOState.satisfies_iff _ _).1 hsAx)
      refine ⟨rfl, hs'Ax, ?_, ?_⟩
      · intro x y hack'
        rw [htdT x]
        rcases (hackT x y).1 hack' with h1 | ⟨rfl, _⟩
        · exact Or.inl (hsJ.2.2.1 x y h1)
        · exact Or.inr rfl
      · intro hrt' x
        rw [hrootT, htdT] at hrt'
        rw [htdT x]
        by_cases hxr : x = tRoot Is
        · subst hxr
          exact hrt'
        · rcases hrt' with hrt | hrn
          · exact Or.inl (hsJ.2.2.2 hrt x)
          · have hchild : tChild Is x (tRoot Is) := by
              refine ⟨hmin x, Ne.symm hxr, fun w _ ↦ ?_⟩
              by_contra hnot
              rw [not_or] at hnot
              let r : Ds := tRoot Is
              have h3 : ({(r : ℕ), (x : ℕ), (w : ℕ)} : Set ℕ) ⊆ Ds := by
                intro u hu
                rcases hu with rfl | rfl | rfl
                · exact r.2
                · exact x.2
                · exact w.2
              have hne1 : (r : ℕ) ≠ (x : ℕ) := fun h ↦ hxr (Subtype.ext h.symm)
              have hne2 : (r : ℕ) ≠ (w : ℕ) := fun h ↦ hnot.1 (Subtype.ext h.symm)
              have hne3 : (x : ℕ) ≠ (w : ℕ) := fun h ↦ hnot.2 (Subtype.ext h.symm)
              have hcard3 : ({(r : ℕ), (x : ℕ), (w : ℕ)} : Set ℕ).ncard = 3 := by
                rw [Set.ncard_insert_of_notMem (by simp [hne1, hne2]),
                  Set.ncard_pair hne3]
              have hle3 : ({(r : ℕ), (x : ℕ), (w : ℕ)} : Set ℕ).ncard ≤ Ds.ncard :=
                Set.ncard_le_ncard h3 hDfin
              omega
            exact Or.inl (hsJ.2.2.1 x n (hpreN x (hrn ▸ hchild)))
  · intro s hsJ
    rw [treeSpec.mem_safetyProp_iff]
    refine ⟨hsJ.2.1, ?_⟩
    rw [FOState.satisfies_iff, realize_treeSafety_iff]
    intro hr
    exact hsJ.2.2.2 hr (tNsk s.interp)

/-- Example 1 (`TreeTermination`, `main.tex:402, 790`): the finite-domain transition system
$T_{\mathrm{fin}}$ satisfies the Skolemized safety property $\varphi_{\mathrm{tree}}$. -/
theorem treeTermination_safe_fin :
    (treeSpec.finTS ℕ).IsSafe (treeSpec.safetyProp ℕ treeSafety) :=
  (isCutoff_iff _ _ _ _).1 treeTermination_strong_simulation_and_cutoff.2
    |>.2 treeTermination_safe_le_two

/-- Replace the immutable Skolem constant `nsk` by `a₀ : D` while keeping all other symbols
identical. -/
@[instance_reducible]
private noncomputable def setNsk {D : Type} (I : treeLang.Structure D) (a₀ : D) :
    treeLang.Structure D where
  funMap {n} f _ :=
    match n, f with
    | 0, TreeConst.root => tRoot I
    | 0, TreeConst.nsk => a₀
    | _ + 1, f => Empty.elim f
  RelMap {n} r xs := @Structure.RelMap treeLang D I n r xs

/-- Example 1 (`TreeTermination`, `main.tex:391, 793`): the finite-domain transition system
$T_{\mathrm{fin}}$ also satisfies the un-Skolemized universal safety property
$\mathsf{termd}(\mathsf{root}) \to \forall x.\ \mathsf{termd}(x)$. -/
theorem treeTermination_universal_safe_fin :
    (treeSpec.finTS ℕ).IsSafe (treeSpec.safetyProp ℕ treeUniversalSafety) := by
  rw [TransitionSystem.isSafe_iff]
  intro s hreach
  have hst := treeSpec.mem_finTS_states_iff.1 ((treeSpec.finTS ℕ).reachable_mem_states hreach)
  rw [treeSpec.mem_safetyProp_iff]
  refine ⟨hst.2, ?_⟩
  rw [FOState.satisfies_iff, realize_treeUniversalSafety_iff]
  intro hrt x
  rw [TransitionSystem.reachable_iff] at hreach
  rcases hreach with ⟨t, tr, htrace, hlast⟩
  rw [TransitionSystem.isTrace_iff] at htrace
  rcases htrace with ⟨hinit, htr⟩
  have hdom_all : ∀ i : Fin (t + 1), (tr i).dom = s.dom := by
    intro i
    have haux : ∀ j : Fin (t + 1), (tr j).dom = (tr 0).dom := by
      intro j
      induction j using Fin.induction with
      | zero => rfl
      | succ k ih => exact (treeSpec.dom_eq_of_finTS_step (htr k)).symm.trans ih
    have hl : s.dom = (tr 0).dom := hlast ▸ haux (Fin.last t)
    exact (haux i).trans hl.symm
  let tr' : Fin (t + 1) → FOState treeLang ℕ :=
    fun i ↦ ⟨(tr i).dom, (tr i).dom_nonempty, setNsk (tr i).interp ((hdom_all i).symm ▸ x)⟩
  have hax_set : ∀ (D : Set ℕ) (I : treeLang.Structure D) (a₀ : D),
      @Sentence.Realize treeLang D (setNsk I a₀) treeAxiom ↔
        @Sentence.Realize treeLang D I treeAxiom := by
    intro D I a₀
    rw [realize_treeAxiom_iff, realize_treeAxiom_iff]
    exact Iff.rfl
  have hinit_set : ∀ (D : Set ℕ) (I : treeLang.Structure D) (a₀ : D),
      @Sentence.Realize treeLang D (setNsk I a₀) treeInit ↔
        @Sentence.Realize treeLang D I treeInit := by
    intro D I a₀
    rw [realize_treeInit_iff, realize_treeInit_iff]
    exact Iff.rfl
  have htrace' : (treeSpec.finTS ℕ).IsTrace t tr' := by
    rw [TransitionSystem.isTrace_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [treeSpec.mem_finTS_init_iff] at hinit ⊢
      refine ⟨hinit.1, ?_, ?_⟩
      · exact (FOState.satisfies_iff _ _).2
          ((hax_set _ _ _).2 ((FOState.satisfies_iff _ _).1 hinit.2.1))
      · exact (FOState.satisfies_iff _ _).2
          ((hinit_set _ _ _).2 ((FOState.satisfies_iff _ _).1 hinit.2.2))
    · have hs := htr i
      rw [treeSpec.finTS_step_iff] at hs ⊢
      rcases hs with ⟨hfin, hax1, hax2, htwo⟩
      rw [FOState.satisfiesTwo_iff] at htwo
      rcases htwo with ⟨hdeq, htrans⟩
      refine ⟨hfin,
        (FOState.satisfies_iff _ _).2 ((hax_set _ _ _).2 ((FOState.satisfies_iff _ _).1 hax1)),
        (FOState.satisfies_iff _ _).2 ((hax_set _ _ _).2 ((FOState.satisfies_iff _ _).1 hax2)),
        ?_⟩
      rw [FOState.satisfiesTwo_iff]
      refine ⟨hdeq, ?_⟩
      have htr1 : ∀ (D : Set ℕ) (I₁ I₂ : treeLang.Structure D) (a₀ : D),
          @Sentence.Realize (treeLang.sum treeLang) D
            (@Language.sumStructure treeLang treeLang D I₁ I₂) treeTrans →
          @Sentence.Realize (treeLang.sum treeLang) D
            (@Language.sumStructure treeLang treeLang D (setNsk I₁ a₀) (setNsk I₂ a₀))
            treeTrans := by
        intro D I₁ I₂ a₀ h
        rw [realize_treeTrans_iff] at h ⊢
        rcases h with ⟨h1, h2, _, n, h4, h5, h6⟩
        exact ⟨h1, h2, rfl, n, h4, h5, h6⟩
      have ha1 := hdom_all i.castSucc
      have ha2 := hdom_all i.succ
      change @Sentence.Realize (treeLang.sum treeLang) (tr i.castSucc).dom
        (@Language.sumStructure treeLang treeLang (tr i.castSucc).dom
          (setNsk (tr i.castSucc).interp (ha1.symm ▸ x))
          (hdeq ▸ setNsk (tr i.succ).interp (ha2.symm ▸ x))) treeTrans
      generalize tr i.castSucc = s1 at hdeq htrans ha1 ⊢
      generalize tr i.succ = s2 at hdeq htrans ha2 ⊢
      rcases s1 with ⟨D1, hD1, I1⟩
      rcases s2 with ⟨D2, hD2, I2⟩
      dsimp only at hdeq htrans ha1 ha2 ⊢
      subst hdeq
      exact htr1 D1 I1 I2 (ha1.symm ▸ x) htrans
  have hsafe' := (TransitionSystem.isSafe_iff.1 treeTermination_safe_fin) (tr' (Fin.last t))
    (TransitionSystem.reachable_iff.2 ⟨t, tr', htrace', rfl⟩)
  rw [treeSpec.mem_safetyProp_iff] at hsafe'
  have himp := (realize_treeSafety_iff _).1 ((FOState.satisfies_iff _ _).1 hsafe'.2)
  have hfin_imp : tTermd s.interp (tRoot s.interp) → tTermd s.interp x := by
    have htr_last : tr' (Fin.last t) = ⟨s.dom, s.dom_nonempty, setNsk s.interp x⟩ := by
      simp only [tr']
      cases hlast
      rfl
    rw [htr_last] at himp
    exact himp
  exact hfin_imp hrt

/-- Infinite counterexample structure on `Set.univ : Set ℕ` (`main.tex:408-411`): `root = 0`,
`nsk = 1`, total order $0 < \cdots < 3 < 2 < 1$ so `0` has no child, and `rootTermd` toggles
whether the root has terminated. -/
@[instance_reducible]
private noncomputable def infTreeStruct (rootTermd : Bool) :
    treeLang.Structure (Set.univ : Set ℕ) where
  funMap {n} f _ :=
    match n, f with
    | 0, TreeConst.root => ⟨0, trivial⟩
    | 0, TreeConst.nsk => ⟨1, trivial⟩
    | _ + 1, f => Empty.elim f
  RelMap {n} r xs :=
    match n, r with
    | 1, () => rootTermd = true ∧ (xs 0 : ℕ) = 0
    | 2, TreeBinRel.leq => (xs 0 : ℕ) = 0 ∨ ((xs 1 : ℕ) ≠ 0 ∧ (xs 1 : ℕ) ≤ (xs 0 : ℕ))
    | 2, TreeBinRel.ack => False
    | 0, r => Empty.elim r
    | _ + 3, r => Empty.elim r

private theorem infTreeStruct_satisfies_axiom (b : Bool) :
    @Sentence.Realize treeLang (Set.univ : Set ℕ) (infTreeStruct b) treeAxiom := by
  rw [realize_treeAxiom_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change (x : ℕ) = 0 ∨ ((x : ℕ) ≠ 0 ∧ (x : ℕ) ≤ (x : ℕ))
    by_cases h : (x : ℕ) = 0
    · exact Or.inl h
    · exact Or.inr ⟨h, le_rfl⟩
  · intro x y hxy hyx
    change (x : ℕ) = 0 ∨ ((y : ℕ) ≠ 0 ∧ (y : ℕ) ≤ (x : ℕ)) at hxy
    change (y : ℕ) = 0 ∨ ((x : ℕ) ≠ 0 ∧ (x : ℕ) ≤ (y : ℕ)) at hyx
    apply Subtype.ext
    omega
  · intro x y z hxy hyz
    change (x : ℕ) = 0 ∨ ((y : ℕ) ≠ 0 ∧ (y : ℕ) ≤ (x : ℕ)) at hxy
    change (y : ℕ) = 0 ∨ ((z : ℕ) ≠ 0 ∧ (z : ℕ) ≤ (y : ℕ)) at hyz
    change (x : ℕ) = 0 ∨ ((z : ℕ) ≠ 0 ∧ (z : ℕ) ≤ (x : ℕ))
    omega
  · intro x
    change (0 : ℕ) = 0 ∨ ((x : ℕ) ≠ 0 ∧ (x : ℕ) ≤ 0)
    exact Or.inl rfl
  · intro x y z _ _
    change ((x : ℕ) = 0 ∨ ((y : ℕ) ≠ 0 ∧ (y : ℕ) ≤ (x : ℕ))) ∨
      ((y : ℕ) = 0 ∨ ((x : ℕ) ≠ 0 ∧ (x : ℕ) ≤ (y : ℕ)))
    omega

/-- Example 1 (`TreeTermination`, `main.tex:407-411`): under the standard first-order semantics
$T_{\mathrm{fol}}$, safety is violated in a single step on an infinite instance where the root
has no immediate successor. -/
theorem treeTermination_not_safe_fol :
    ¬ (treeSpec.folTS ℕ).IsSafe (treeSpec.safetyProp ℕ treeSafety) := by
  intro hsafe
  let s0 : FOState treeLang ℕ := ⟨Set.univ, ⟨0, trivial⟩, infTreeStruct false⟩
  let s1 : FOState treeLang ℕ := ⟨Set.univ, ⟨0, trivial⟩, infTreeStruct true⟩
  have hs0Init : s0 ∈ (treeSpec.folTS ℕ).init := by
    rw [treeSpec.mem_folTS_init_iff]
    refine ⟨(s0.satisfies_iff _).2 (infTreeStruct_satisfies_axiom false), ?_⟩
    rw [FOState.satisfies_iff]
    change @Sentence.Realize treeLang _ (infTreeStruct false) treeInit
    rw [realize_treeInit_iff]
    exact ⟨fun _ h ↦ Bool.false_ne_true h.1, fun _ _ h ↦ h⟩
  have hstep : (treeSpec.folTS ℕ).step s0 s1 := by
    rw [treeSpec.folTS_step_iff]
    refine ⟨(s0.satisfies_iff _).2 (infTreeStruct_satisfies_axiom false),
      (s1.satisfies_iff _).2 (infTreeStruct_satisfies_axiom true),
      (FOState.satisfiesTwo_mk_iff _ _ _ _).2 ?_⟩
    change @Sentence.Realize (treeLang.sum treeLang) _
      (@Language.sumStructure treeLang treeLang _ (infTreeStruct false) (infTreeStruct true))
      treeTrans
    rw [realize_treeTrans_iff]
    refine ⟨fun _ _ ↦ Iff.rfl, rfl, rfl, ⟨0, trivial⟩, ?_, ?_, ?_⟩
    · intro c ⟨_, hne, hmid⟩
      have hc0 : (c : ℕ) ≠ 0 := fun h ↦ hne (Subtype.ext h.symm)
      let w : (Set.univ : Set ℕ) := ⟨(c : ℕ) + 1, trivial⟩
      have h1 : tLeq (infTreeStruct false) ⟨0, trivial⟩ w := Or.inl rfl
      have h2 : tLeq (infTreeStruct false) w c := Or.inr ⟨hc0, Nat.le_succ _⟩
      rcases hmid w ⟨h1, h2⟩ with hw0 | hwc
      · have : (c : ℕ) + 1 = 0 := congrArg Subtype.val hw0
        omega
      · have : (c : ℕ) + 1 = (c : ℕ) := congrArg Subtype.val hwc
        omega
    · intro x
      change (true = true ∧ (x : ℕ) = 0) ↔ (false = true ∧ (x : ℕ) = 0) ∨ x = ⟨0, trivial⟩
      constructor
      · rintro ⟨_, hx0⟩
        exact Or.inr (Subtype.ext hx0)
      · rintro (⟨h, _⟩ | rfl)
        · exact absurd h Bool.false_ne_true
        · exact ⟨rfl, rfl⟩
    · intro x y
      change False ↔ False ∨ (x = ⟨0, trivial⟩ ∧ tChild (infTreeStruct false) ⟨0, trivial⟩ y)
      constructor
      · exact False.elim
      · rintro (h | ⟨_, ⟨hy0, hne, _⟩⟩)
        · exact h
        · change (y : ℕ) = 0 ∨ ((0 : ℕ) ≠ 0 ∧ 0 ≤ (y : ℕ)) at hy0
          rcases hy0 with hy0 | ⟨h0, _⟩
          · exact hne (Subtype.ext hy0)
          · exact h0 rfl
  have hs1Reach : (treeSpec.folTS ℕ).Reachable s1 :=
    TransitionSystem.reachable_step (TransitionSystem.reachable_of_init hs0Init) hstep
  have hs1P := (TransitionSystem.isSafe_iff.1 hsafe) s1 hs1Reach
  rw [treeSpec.mem_safetyProp_iff] at hs1P
  have himp := (realize_treeSafety_iff _).1 ((s1.satisfies_iff _).1 hs1P.2)
  have h1 : tTermd (infTreeStruct true) ⟨1, trivial⟩ := himp ⟨rfl, rfl⟩
  have h10 : (1 : ℕ) = 0 := h1.2
  omega

/-- §3.1 (`main.tex:385`): the converse of `isSafe_finTS_of_isSafe_folTS` fails — there exists a
first-order transition system specification (`treeSpec`) and safety property (`treeSafety`) such
that $T_{\mathrm{fin}} \models P$ while $T_{\mathrm{fol}} \not\models P$. -/
theorem exists_safe_fin_not_safe_fol :
    ∃ (L : FirstOrder.Language.{0, 0}) (spec : FOSpec L) (φ : L.Sentence),
      (spec.finTS ℕ).IsSafe (spec.safetyProp ℕ φ) ∧
      ¬ (spec.folTS ℕ).IsSafe (spec.safetyProp ℕ φ) :=
  ⟨treeLang, treeSpec, treeSafety, treeTermination_safe_fin, treeTermination_not_safe_fol⟩

end Papers.arxiv_2408_10685
