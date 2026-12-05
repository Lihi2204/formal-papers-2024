module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Maneth, Martin Vu, "Attributed
   Tree Transducers for Partial Functions", arXiv:2406.06141, https://arxiv.org/abs/2406.06141.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06141.UniformTranslation

import Mathlib.Data.Fintype.Sum

/-!
# Uniformizers for $att^U$, Compositions of $att^U$, Main Theorems, and Witnesses

This module proves Sections 5 and 6 of Sebastian Maneth and Martin Vu, *Attributed Tree
Transducers for Partial Functions* (`arXiv:2406.06141`), unconditionally under standard Lean
axioms, together with a compiling counterexample showing that the functionality hypothesis omitted
from the literal statement of Theorem 3 (`\label{final result}`, `main.tex:1015-1018`) is
necessary, plus concrete non-degenerate witnesses on circular, nondeterministic, and multi-step
transducers.

## Main definitions

* `ATTU.uniformizer`: explicit deterministic $att^U$ uniformizing any $att^U$ via Theorem 1 and
  closure of regular look-arounds under composition (`main.tex:970-997`).
* `ATTUChain`: finite composition $A_1 \circ \dots \circ A_n$ of $n$ $att^U$s
  (`main.tex:1015-1052`).
* `compATTUClass` ($(ATT^U)^n$), `compDATTUClass` ($(dATT^U)^n$), and `functionalRels`
  ($\mathcal{F}$) (`main.tex:1077-1083`).

## Main results

* `ATTU.exists_dattu_uniformizer` (Theorem 2 / `\label{uniformizer}`, `main.tex:995-997`).
* `ATTUChain.isRegularTreeLang_dom` and `ATTUChain.exists_dattu_chain_uniformizer`: regularity of
  domain and deterministic $n$-composition uniformization for arbitrary $n$-step $att^U$ chains.
* `ATTUChain.exists_equiv_dattu_chain_of_isFunctional` (Theorem 3 / `\label{final result}`,
  `main.tex:1015-1018`, with the functionality hypothesis from `main.tex:1049`).
* `final_result_counterexample_nonfunctional`: disproof of the unconditioned literal statement of
  Theorem 3 (`main.tex:1015-1018`) when functionality is omitted.
* `compATTUClass_inter_functional_eq_compDATTUClass` (Theorem 4, `main.tex:1081-1083`).
* `ATT.exists_equiv_dattu_of_isFunctional` and `ATTU.exists_equiv_dattu_of_isFunctional`
  (Corollary 1, `main.tex:1088-1090`).
-/

public section

namespace Papers.arxiv_2406_06141

universe u

/-! ### Theorem 2: Uniformizers for $att^U$ (`\label{uniformizer}`, `main.tex:970-997`) -/

/-- Constructive deterministic $att^U$ uniformizing an arbitrary $att^U$ `A` by composing `A`'s
look-around with the look-around of the uniformizer of `A.att` (`main.tex:971-993`). -/
noncomputable def ATTU.uniformizer {Γ Δ : RankedAlphabet.{u}} (A : ATTU Γ Δ) : ATTU Γ Δ :=
  let D' := A.att.toDetRoot.uniformizerDetRoot
  { Mid := D'.Mid
    Synth := D'.Synth
    Inh := D'.Inh
    lookAround := A.lookAround.comp D'.lookAround
    att := D'.att }

theorem ATTU.isDeterministic_uniformizer {Γ Δ : RankedAlphabet.{u}} (A : ATTU Γ Δ) :
    A.uniformizer.IsDeterministic := by
  rw [ATTU.isDeterministic_iff]
  dsimp only [ATTU.uniformizer]
  exact ATTU.isDeterministic_iff.mp
    (ATT.isDeterministic_uniformizerDetRoot A.att.hasDeterministicRoot_toDetRoot)

theorem ATTU.isUniformizer_uniformizer {Γ Δ : RankedAlphabet.{u}} (A : ATTU Γ Δ) :
    IsUniformizer A.uniformizer.translation A.translation := by
  let D' := A.att.toDetRoot.uniformizerDetRoot
  have hD' : IsUniformizer D'.translation A.att.translation := by
    rw [← A.att.translation_toDetRoot]
    exact ATT.isUniformizer_uniformizerDetRoot A.att.hasDeterministicRoot_toDetRoot
  have htrans : A.uniformizer.translation = relComp A.lookAround.translation D'.translation := by
    ext ⟨s, g⟩
    simp only [ATTU.mem_translation, ATTU.uniformizer, LookAround.translation_comp, mem_relComp]
    constructor
    · rintro ⟨m₂, ⟨m₁, h1, h2⟩, h3⟩
      exact ⟨m₁, h1, m₂, h2, h3⟩
    · rintro ⟨m₁, h1, m₂, h2, h3⟩
      exact ⟨m₂, ⟨m₁, h1, h2⟩, h3⟩
  have htransA : A.translation = relComp A.lookAround.translation A.att.translation := by
    ext ⟨s, g⟩
    rw [ATTU.mem_translation, mem_relComp]
  rw [htrans, htransA]
  exact isUniformizer_relComp_of_isFunctionalRel A.lookAround.isFunctionalRel_translation hD'

/-- Theorem 2 (`\label{uniformizer}`, `main.tex:995-997`):
For any (possibly circular, nondeterministic) $att^U$ `A`, there exists a deterministic $att^U$ `D`
realizing a uniformizer of $\tau_A$. -/
theorem ATTU.exists_dattu_uniformizer {Γ Δ : RankedAlphabet.{u}} (A : ATTU Γ Δ) :
    ∃ D : ATTU Γ Δ, D.IsDeterministic ∧ IsUniformizer D.translation A.translation :=
  ⟨A.uniformizer, A.isDeterministic_uniformizer, A.isUniformizer_uniformizer⟩

/-! ### Compositions of $n$ $att^U$s, Theorems 3–4, and Corollary 1 (`main.tex:1011-1091`) -/

/-- A composition $C = A_1 \circ \dots \circ A_n$ of $n$ $att^U$s with matching intermediate ranked
alphabets (`main.tex:1015-1052`). -/
inductive ATTUChain : RankedAlphabet.{u} → RankedAlphabet.{u} → ℕ → Type (u + 1) where
  /-- Empty composition ($n = 0$), realizing the identity tree translation on `Γ`. -/
  | nil {Γ : RankedAlphabet.{u}} : ATTUChain Γ Γ 0
  /-- Prepend a transducer `head : ATTU Γ₁ Γ₂` before an $n$-step chain `tail`. -/
  | cons {Γ₁ Γ₂ Γ₃ : RankedAlphabet.{u}} {n : ℕ}
      (head : ATTU Γ₁ Γ₂) (tail : ATTUChain Γ₂ Γ₃ n) : ATTUChain Γ₁ Γ₃ (n + 1)

/-- The tree translation $\tau_C$ realized by a composition `C : ATTUChain Γ Δ n`. -/
def ATTUChain.translation {Γ Δ : RankedAlphabet.{u}} {n : ℕ} :
    ATTUChain Γ Δ n → Set (RankedTree Γ × RankedTree Δ)
  | .nil => { p | p.1 = p.2 }
  | .cons head tail => relComp head.translation tail.translation

@[simp]
theorem ATTUChain.translation_nil {Γ : RankedAlphabet.{u}} :
    (ATTUChain.nil (Γ := Γ)).translation = { p | p.1 = p.2 } := by rfl

@[simp]
theorem ATTUChain.translation_cons {Γ₁ Γ₂ Γ₃ : RankedAlphabet.{u}} {n : ℕ}
    (head : ATTU Γ₁ Γ₂) (tail : ATTUChain Γ₂ Γ₃ n) :
    (ATTUChain.cons head tail).translation = relComp head.translation tail.translation := by rfl

/-- The domain $\mathrm{dom}(C) = \mathrm{dom}(\tau_C)$ of a composition of $att^U$s. -/
def ATTUChain.dom {Γ Δ : RankedAlphabet.{u}} {n : ℕ} (C : ATTUChain Γ Δ n) :
    Set (RankedTree Γ) :=
  relDom C.translation

theorem ATTUChain.mem_dom {Γ Δ : RankedAlphabet.{u}} {n : ℕ} {C : ATTUChain Γ Δ n}
    {s : RankedTree Γ} : s ∈ C.dom ↔ ∃ g, (s, g) ∈ C.translation :=
  mem_relDom

/-- A composition $C = A_1 \circ \dots \circ A_n$ is deterministic (a composition of $n$
$datt^U$s) if every component $A_i$ is deterministic. -/
def ATTUChain.IsDeterministic {Γ Δ : RankedAlphabet.{u}} {n : ℕ} :
    ATTUChain Γ Δ n → Prop
  | .nil => True
  | .cons head tail => head.IsDeterministic ∧ tail.IsDeterministic

@[simp]
theorem ATTUChain.isDeterministic_nil {Γ : RankedAlphabet.{u}} :
    (ATTUChain.nil (Γ := Γ)).IsDeterministic :=
  trivial

theorem ATTUChain.isDeterministic_cons_iff {Γ₁ Γ₂ Γ₃ : RankedAlphabet.{u}} {n : ℕ}
    {head : ATTU Γ₁ Γ₂} {tail : ATTUChain Γ₂ Γ₃ n} :
    (ATTUChain.cons head tail).IsDeterministic ↔
      head.IsDeterministic ∧ tail.IsDeterministic := by rfl

/-- Every composition of deterministic $att^U$s realizes a partial function. -/
theorem ATTUChain.isFunctionalRel_of_isDeterministic {Γ Δ : RankedAlphabet.{u}} {n : ℕ}
    {C : ATTUChain Γ Δ n} (hdet : C.IsDeterministic) :
    IsFunctionalRel C.translation := by
  induction C with
  | nil => exact isFunctionalRel_eq
  | cons head tail ih =>
    rw [ATTUChain.isDeterministic_cons_iff] at hdet
    rw [ATTUChain.translation_cons]
    exact isFunctionalRel_relComp
      (ATTU.isFunctional_iff.mp (head.isFunctionalRel_of_isDeterministic hdet.1)) (ih hdet.2)

private def univDBTA (Γ : RankedAlphabet.{u}) : BottomUpTreeAutomaton Γ PUnit.{u + 1} where
  final := {PUnit.unit}
  transition _ _ := some PUnit.unit

private theorem univDBTA_lang (Γ : RankedAlphabet.{u}) :
    (univDBTA Γ).lang = Set.univ := by
  ext s
  simp only [BottomUpTreeAutomaton.mem_lang, Set.mem_univ, iff_true]
  refine ⟨PUnit.unit, by simp [univDBTA], ?_⟩
  induction s with
  | node σ ch ih =>
    rw [BottomUpTreeAutomaton.eval_node_eq_some_iff]
    exact ⟨fun _ ↦ PUnit.unit, ih, rfl⟩

/-- Domain regularity and $n$-step deterministic uniformization for an arbitrary composition
of $n$ $att^U$s, proved simultaneously by backwards induction (`main.tex:1054-1071`). -/
private theorem ATTUChain.dom_regular_and_uniformizer {Γ Δ : RankedAlphabet.{u}} {n : ℕ}
    (C : ATTUChain Γ Δ n) :
    IsRegularTreeLang C.dom ∧
    ∃ D : ATTUChain Γ Δ n, D.IsDeterministic ∧ IsUniformizer D.translation C.translation := by
  induction C with
  | @nil Γ =>
    refine ⟨?_, ATTUChain.nil, ATTUChain.isDeterministic_nil, ?_⟩
    · rw [isRegularTreeLang_iff]
      refine ⟨PUnit.{u + 1}, inferInstance, inferInstance, univDBTA Γ, ?_⟩
      rw [univDBTA_lang]
      ext s
      simp only [Set.mem_univ, ATTUChain.mem_dom, ATTUChain.translation_nil, Set.mem_ofPred_eq,
        true_iff]
      exact ⟨s, rfl⟩
    · rw [isUniformizer_iff]
      exact ⟨isFunctionalRel_eq, Set.Subset.rfl, rfl⟩
  | @cons Γ₁ Γ₂ Γ₃ m head tail ih =>
    rcases ih with ⟨htailReg, tailD, htailDet, htailUni⟩
    rcases isRegularTreeLang_iff.mp htailReg with ⟨P, _, _, Mtail, hMtail⟩
    let head' : ATTU Γ₁ Γ₂ := head.restrictRange Mtail
    have hhead'Trans :
        head'.translation = { x | x ∈ head.translation ∧ x.2 ∈ tail.dom } := by
      dsimp only [head']
      rw [ATTU.translation_restrictRange, hMtail]
    have hhead'Dom : head'.dom = (ATTUChain.cons head tail).dom := by
      ext s
      simp only [ATTU.mem_dom, ATTUChain.mem_dom, ATTUChain.translation_cons, mem_relComp,
        hhead'Trans, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨mid, hmid, t, ht⟩
        exact ⟨t, mid, hmid, ht⟩
      · rintro ⟨t, mid, hmid, ht⟩
        exact ⟨mid, hmid, t, ht⟩
    have hreg : IsRegularTreeLang (ATTUChain.cons head tail).dom := by
      rw [← hhead'Dom]
      exact head'.isRegularTreeLang_dom
    rcases head'.exists_dattu_uniformizer with ⟨headD, hheadDet, hheadUni⟩
    let D : ATTUChain Γ₁ Γ₃ (m + 1) := ATTUChain.cons headD tailD
    have hDdet : D.IsDeterministic :=
      ATTUChain.isDeterministic_cons_iff.mpr ⟨hheadDet, htailDet⟩
    rcases isUniformizer_iff.mp hheadUni with ⟨_, hheadSub, hheadDom⟩
    rcases isUniformizer_iff.mp htailUni with ⟨_, htailSub, htailDom⟩
    refine ⟨hreg, D, hDdet, ?_⟩
    rw [isUniformizer_iff]
    refine ⟨D.isFunctionalRel_of_isDeterministic hDdet, ?_, ?_⟩
    · intro ⟨s, t⟩ hmem
      simp only [D, ATTUChain.translation_cons, mem_relComp] at hmem ⊢
      rcases hmem with ⟨mid, h1, h2⟩
      have h1' : (s, mid) ∈ head'.translation := hheadSub h1
      rw [hhead'Trans, Set.mem_ofPred_eq] at h1'
      exact ⟨mid, h1'.1, htailSub h2⟩
    · ext s
      rw [mem_relDom, mem_relDom]
      constructor
      · rintro ⟨t, ht⟩
        simp only [D, ATTUChain.translation_cons, mem_relComp] at ht
        rcases ht with ⟨mid, h1, h2⟩
        have h1' : (s, mid) ∈ head'.translation := hheadSub h1
        rw [hhead'Trans, Set.mem_ofPred_eq] at h1'
        exact ⟨t, by rw [ATTUChain.translation_cons, mem_relComp]; exact ⟨mid, h1'.1, htailSub h2⟩⟩
      · intro hs
        have hs' : s ∈ relDom head'.translation := by
          have : s ∈ head'.dom := by rw [hhead'Dom]; exact ATTUChain.mem_dom.mpr hs
          exact mem_relDom.mpr (ATTU.mem_dom.mp this)
        rw [← hheadDom, mem_relDom] at hs'
        rcases hs' with ⟨mid, hmid⟩
        have hmidDom : mid ∈ relDom tail.translation := by
          have h1' : (s, mid) ∈ head'.translation := hheadSub hmid
          rw [hhead'Trans, Set.mem_ofPred_eq] at h1'
          exact mem_relDom.mpr (ATTUChain.mem_dom.mp h1'.2)
        rw [← htailDom, mem_relDom] at hmidDom
        rcases hmidDom with ⟨t, ht⟩
        exact ⟨t, by rw [ATTUChain.translation_cons, mem_relComp]; exact ⟨mid, hmid, ht⟩⟩

/-- The domain of any finite composition of $att^U$s is a regular tree language. -/
theorem ATTUChain.isRegularTreeLang_dom {Γ Δ : RankedAlphabet.{u}} {n : ℕ}
    (C : ATTUChain Γ Δ n) : IsRegularTreeLang C.dom :=
  (C.dom_regular_and_uniformizer).1

/-- General $n$-composition uniformization theorem: for any (not necessarily functional)
composition `C` of $n$ $att^U$s, there exists a composition `D` of $n$ deterministic $att^U$s
realizing a uniformizer of $\tau_C$ (`main.tex:1054-1071`). -/
theorem ATTUChain.exists_dattu_chain_uniformizer {Γ Δ : RankedAlphabet.{u}} {n : ℕ}
    (C : ATTUChain Γ Δ n) :
    ∃ D : ATTUChain Γ Δ n, D.IsDeterministic ∧ IsUniformizer D.translation C.translation :=
  (C.dom_regular_and_uniformizer).2

/-- Theorem 3 (`\label{final result}`, `main.tex:1015-1018`, with the functionality hypothesis from
`main.tex:1049`):
For any functional composition `C` of $n$ $att^U$s, there exists an equivalent composition `D` of
$n$ deterministic $att^U$s. -/
theorem ATTUChain.exists_equiv_dattu_chain_of_isFunctional {Γ Δ : RankedAlphabet.{u}} {n : ℕ}
    (C : ATTUChain Γ Δ n) (hfunc : IsFunctionalRel C.translation) :
    ∃ D : ATTUChain Γ Δ n, D.IsDeterministic ∧ D.translation = C.translation := by
  rcases C.exists_dattu_chain_uniformizer with ⟨D, hdet, huni⟩
  exact ⟨D, hdet, isUniformizer_eq_of_isFunctionalRel huni hfunc⟩

/-- The class $(ATT^U)^n$ of tree translations realizable by a composition of $n$ nondeterministic
$att^U$s (`main.tex:1077-1078`). -/
def compATTUClass (Γ Δ : RankedAlphabet.{u}) (n : ℕ) :
    Set (Set (RankedTree Γ × RankedTree Δ)) :=
  { R | ∃ C : ATTUChain Γ Δ n, C.translation = R }

/-- The class $(dATT^U)^n$ of tree translations realizable by a composition of $n$ deterministic
$att^U$s (`main.tex:1077-1078`). -/
def compDATTUClass (Γ Δ : RankedAlphabet.{u}) (n : ℕ) :
    Set (Set (RankedTree Γ × RankedTree Δ)) :=
  { R | ∃ D : ATTUChain Γ Δ n, D.IsDeterministic ∧ D.translation = R }

/-- The class $\mathcal{F}$ of partial functions on ranked trees (`main.tex:1082`). -/
def functionalRels (Γ Δ : RankedAlphabet.{u}) :
    Set (Set (RankedTree Γ × RankedTree Δ)) :=
  { R | IsFunctionalRel R }

/-- Theorem 4 (`main.tex:1081-1083`):
$(ATT^U)^n \cap \mathcal{F} = (dATT^U)^n$. -/
theorem compATTUClass_inter_functional_eq_compDATTUClass
    (Γ Δ : RankedAlphabet.{u}) (n : ℕ) :
    compATTUClass Γ Δ n ∩ functionalRels Γ Δ = compDATTUClass Γ Δ n := by
  ext R
  simp only [Set.mem_inter_iff, compATTUClass, compDATTUClass, functionalRels, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨C, rfl⟩, hfunc⟩
    exact C.exists_equiv_dattu_chain_of_isFunctional hfunc
  · rintro ⟨D, hdet, rfl⟩
    exact ⟨⟨D, rfl⟩, D.isFunctionalRel_of_isDeterministic hdet⟩

/-- Corollary 1 (`main.tex:1088-1090`), for a functional $att$ without look-around:
every functional $att$ has an equivalent deterministic $att^U$. -/
theorem ATT.exists_equiv_dattu_of_isFunctional {Γ Δ : RankedAlphabet.{u}} {S I : Type u}
    [Finite S] [Finite I] (A : ATT Γ Δ S I) (hfunc : A.IsFunctional) :
    ∃ D : ATTU Γ Δ, D.IsDeterministic ∧ D.translation = A.translation := by
  rcases A.exists_dattu_uniformizer with ⟨D, hdet, huni⟩
  exact ⟨D, hdet, isUniformizer_eq_of_isFunctionalRel huni (ATT.isFunctional_iff.mp hfunc)⟩

/-- Corollary 1 (`main.tex:1088-1090`), for a functional $att^U$ with look-around:
every functional $att^U$ has an equivalent deterministic $att^U$. -/
theorem ATTU.exists_equiv_dattu_of_isFunctional {Γ Δ : RankedAlphabet.{u}}
    (A : ATTU Γ Δ) (hfunc : A.IsFunctional) :
    ∃ D : ATTU Γ Δ, D.IsDeterministic ∧ D.translation = A.translation := by
  rcases A.exists_dattu_uniformizer with ⟨D, hdet, huni⟩
  exact ⟨D, hdet, isUniformizer_eq_of_isFunctionalRel huni (ATTU.isFunctional_iff.mp hfunc)⟩

/-! ### Counterexample to Unconditioned Theorem 3 (`main.tex:1015-1018`) -/

/-- Two-symbol nullary alphabet $\{c_0^0, c_1^0\}$ for witnessing non-functionality. -/
inductive TwoNullSym : Type where
  | c₀ : TwoNullSym
  | c₁ : TwoNullSym
  deriving DecidableEq

instance : Fintype TwoNullSym where
  elems := {.c₀, .c₁}
  complete := fun x ↦ by cases x <;> simp

/-- Ranked alphabet with two distinct nullary symbols $c_0^0, c_1^0$. -/
abbrev twoNullAlphabet : RankedAlphabet.{0} where
  Sym := TwoNullSym
  rank _ := 0

/-- Nondeterministic, non-functional $att$ mapping $c_0$ to both $c_0$ and $c_1$. -/
def nonfuncCounterexampleATT : ATT twoNullAlphabet twoNullAlphabet PUnit PEmpty where
  init := PUnit.unit
  synthRules _ _ := {.node .c₀ Fin.elim0, .node .c₁ Fin.elim0}
  inhRules _ b := PEmpty.elim b
  rootRules b := PEmpty.elim b

/-- One-step `ATTUChain` wrapping `nonfuncCounterexampleATT`. -/
def nonfuncCounterexampleChain : ATTUChain twoNullAlphabet twoNullAlphabet 1 :=
  ATTUChain.cons nonfuncCounterexampleATT.toATTU ATTUChain.nil

/-- Disproof of the literal unconditioned statement of Theorem 3 (`\label{final result}`,
`main.tex:1015-1018`): without assuming that the composition $C$ of $n$ $att^U$s is functional, no
equivalent composition of $n$ deterministic $att^U$s exists (already for $n = 1$). -/
theorem final_result_counterexample_nonfunctional :
    ∃ (Γ Δ : RankedAlphabet.{0}) (n : ℕ) (C : ATTUChain Γ Δ n),
      n = 1 ∧ C.translation.Nonempty ∧
      ¬ ∃ D : ATTUChain Γ Δ n, D.IsDeterministic ∧ D.translation = C.translation := by
  let t₀ : RankedTree twoNullAlphabet := .node .c₀ Fin.elim0
  let t₁ : RankedTree twoNullAlphabet := .node .c₁ Fin.elim0
  have h0 : (t₀, t₀) ∈ nonfuncCounterexampleATT.translation := by
    rw [ATT.mem_translation_iff_exists_derivesN]
    refine ⟨1, ATT.DerivesN.leaf
      (ATT.HasRule.synth (v := []) (σ := TwoNullSym.c₀)
        (ξ := .node TwoNullSym.c₀ Fin.elim0) (by simp [t₀])
        (by simp [nonfuncCounterexampleATT])) ?_⟩
    rw [instRhs_node]
    have hzero : (0 : ℕ) = ∑ _ : Fin 0, 0 := by simp
    rw [hzero]
    exact ATT.DerivesN.node fun i ↦ Fin.elim0 i
  have h1 : (t₀, t₁) ∈ nonfuncCounterexampleATT.translation := by
    rw [ATT.mem_translation_iff_exists_derivesN]
    refine ⟨1, ATT.DerivesN.leaf
      (ATT.HasRule.synth (v := []) (σ := TwoNullSym.c₀)
        (ξ := .node TwoNullSym.c₁ Fin.elim0) (by simp [t₀])
        (by simp [nonfuncCounterexampleATT])) ?_⟩
    rw [instRhs_node]
    have hzero : (0 : ℕ) = ∑ _ : Fin 0, 0 := by simp
    rw [hzero]
    exact ATT.DerivesN.node fun i ↦ Fin.elim0 i
  have hc0 : (t₀, t₀) ∈ nonfuncCounterexampleChain.translation := by
    rw [nonfuncCounterexampleChain, ATTUChain.translation_cons, ATTUChain.translation_nil,
      mem_relComp]
    exact ⟨t₀, by rw [ATT.translation_toATTU]; exact h0, rfl⟩
  have hc1 : (t₀, t₁) ∈ nonfuncCounterexampleChain.translation := by
    rw [nonfuncCounterexampleChain, ATTUChain.translation_cons, ATTUChain.translation_nil,
      mem_relComp]
    exact ⟨t₁, by rw [ATT.translation_toATTU]; exact h1, rfl⟩
  refine ⟨twoNullAlphabet, twoNullAlphabet, 1, nonfuncCounterexampleChain, rfl, ⟨(t₀, t₀), hc0⟩, ?_⟩
  rintro ⟨D, hdet, hEq⟩
  have hfunc := D.isFunctionalRel_of_isDeterministic hdet
  rw [hEq, isFunctionalRel_iff] at hfunc
  have heq : t₀ = t₁ := hfunc t₀ t₀ t₁ hc0 hc1
  have hsym := (RankedTree.node.inj heq).1
  cases hsym

/-! ### Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Input alphabet $\{f^1, e^0\}$ for the circular nondeterministic witness modeled on Example 2
(`\label{running example}`, `main.tex:581-643`). -/
inductive CircInSym : Type where
  | f : CircInSym
  | e : CircInSym
  deriving DecidableEq

instance : Fintype CircInSym where
  elems := {.f, .e}
  complete := fun x ↦ by cases x <;> simp

/-- Ranked input alphabet $\{f^1, e^0\}$. -/
abbrev circInAlphabet : RankedAlphabet.{0} where
  Sym := CircInSym
  rank
    | .f => 1
    | .e => 0

/-- Synthesized attributes $\{a, a'\}$ of the circular witness ATT (`main.tex:582`). -/
inductive CircSynth : Type where
  | a : CircSynth
  | a' : CircSynth
  deriving DecidableEq

instance : Fintype CircSynth where
  elems := {.a, .a'}
  complete := fun x ↦ by cases x <;> simp

/-- A genuinely circular and nondeterministic $att$ with both synthesized and inherited attributes,
modeled directly on Example 2 (`\label{running example}`, `main.tex:581-643`): on $s_1 = f(e)$,
$a(1.1) \Rightarrow b(1.1) \Rightarrow b(1) \Rightarrow a'(1) \Rightarrow a(1.1)$ forms a cycle,
while $a'(1) \Rightarrow c_0$ and $a'(1) \Rightarrow c_1$ yield two distinct outputs. -/
def circularWitnessATT : ATT circInAlphabet twoNullAlphabet CircSynth PUnit where
  init := .a
  synthRules
    | .f, .a => {.leaf (.synth .a ⟨0, by decide⟩)}
    | .f, .a' =>
      {.leaf (.synth .a ⟨0, by decide⟩), .node .c₀ Fin.elim0, .node .c₁ Fin.elim0}
    | .e, .a => {.leaf (.inh PUnit.unit)}
    | .e, .a' => {.node .c₀ Fin.elim0}
  inhRules
    | .f, _, _ => {.leaf (.inh PUnit.unit)}
    | .e, _, j => Fin.elim0 j
  rootRules _ := {.leaf .a'}

/-- Witness confirming that `circularWitnessATT` is genuinely circular (`ATT.IsCircular`),
non-functional (`¬ ATT.IsFunctional`), and admits a deterministic $att^U$ uniformizer via
Theorem 1 (`ATT.exists_dattu_uniformizer`). -/
theorem witness_circular_nondet_uniformizer :
    circularWitnessATT.IsCircular ∧
    ¬ circularWitnessATT.IsFunctional ∧
    ∃ D : ATTU circInAlphabet twoNullAlphabet,
      D.IsDeterministic ∧
      IsUniformizer D.translation circularWitnessATT.translation ∧
      ∃ g, (RankedTree.node (Γ := circInAlphabet) CircInSym.f
        (fun _ ↦ .node (Γ := circInAlphabet) CircInSym.e Fin.elim0), g) ∈ D.translation := by
  let s₁ : RankedTree circInAlphabet := .node .f fun _ ↦ .node .e Fin.elim0
  let o₀ : RankedTree twoNullAlphabet := .node .c₀ Fin.elim0
  let o₁ : RankedTree twoNullAlphabet := .node .c₁ Fin.elim0
  have hl_root : s₁.labelAt [] = some CircInSym.f := by simp [s₁]
  have hl_child : s₁.labelAt [1] = some .e := by
    simp [s₁, RankedTree.labelAt_cons]
  have hst1 : circularWitnessATT.Step s₁ (.leaf (.synth .a [1])) (.leaf (.synth .a [1, 1])) := by
    have hr := ATT.HasRule.synth (A := circularWitnessATT) hl_root
      (a := .a) (ξ := .leaf (.synth .a ⟨0, by decide⟩)) (by simp [circularWitnessATT])
    simpa [instRhs_leaf_synth] using
      ATT.Step.mk (t := .leaf (.synth CircSynth.a [1])) (u := []) (LeafTree.leafAt_leaf_nil _) hr
  have hst2 :
      circularWitnessATT.Step s₁ (.leaf (.synth .a [1, 1])) (.leaf (.inh PUnit.unit [1, 1])) := by
    have hr := ATT.HasRule.synth (A := circularWitnessATT) hl_child
      (a := .a) (ξ := .leaf (.inh PUnit.unit)) (by simp [circularWitnessATT])
    simpa [instRhs_leaf_inh] using
      ATT.Step.mk (t := .leaf (.synth CircSynth.a [1, 1]))
        (u := []) (LeafTree.leafAt_leaf_nil _) hr
  have hst3 : circularWitnessATT.Step s₁
      (.leaf (.inh PUnit.unit [1, 1])) (.leaf (.inh PUnit.unit [1])) := by
    have hr := ATT.HasRule.inh (A := circularWitnessATT) hl_root
      (b := PUnit.unit) (j := ⟨0, by decide⟩) (ξ := .leaf (.inh PUnit.unit))
      (by simp [circularWitnessATT])
    simpa [instRhs_leaf_inh] using
      ATT.Step.mk (t := .leaf (.inh PUnit.unit [1, 1])) (u := []) (LeafTree.leafAt_leaf_nil _) hr
  have hst4 :
      circularWitnessATT.Step s₁ (.leaf (.inh PUnit.unit [1])) (.leaf (.synth .a' [1])) := by
    have hr := ATT.HasRule.root (A := circularWitnessATT) (s := s₁)
      (b := PUnit.unit) (ξ := .leaf .a') (by simp [circularWitnessATT])
    simpa [instRootRhs_leaf] using
      ATT.Step.mk (t := .leaf (.inh PUnit.unit [1])) (u := []) (LeafTree.leafAt_leaf_nil _) hr
  have hst_loop :
      circularWitnessATT.Step s₁ (.leaf (.synth .a' [1])) (.leaf (.synth .a [1, 1])) := by
    have hr := ATT.HasRule.synth (A := circularWitnessATT) hl_root
      (a := .a') (ξ := .leaf (.synth .a ⟨0, by decide⟩)) (by simp [circularWitnessATT])
    simpa [instRhs_leaf_synth] using
      ATT.Step.mk (t := .leaf (.synth CircSynth.a' [1])) (u := []) (LeafTree.leafAt_leaf_nil _) hr
  have hst_o0 : circularWitnessATT.Step s₁ (.leaf (.synth .a' [1])) o₀.toLeafTree := by
    have hr := ATT.HasRule.synth (A := circularWitnessATT) hl_root
      (a := .a') (ξ := .node .c₀ Fin.elim0) (by simp [circularWitnessATT])
    have hstep :=
      ATT.Step.mk (t := .leaf (.synth CircSynth.a' [1])) (u := []) (LeafTree.leafAt_leaf_nil _) hr
    have heq : instRhs (S := CircSynth) (I := PUnit) (k := 1) [1]
        (.node (Γ := twoNullAlphabet) TwoNullSym.c₀ Fin.elim0) = o₀.toLeafTree := by
      simp only [o₀, instRhs_node, RankedTree.toLeafTree_node]
      congr 1; funext i; exact Fin.elim0 i
    simpa [heq] using hstep
  have hst_o1 : circularWitnessATT.Step s₁ (.leaf (.synth .a' [1])) o₁.toLeafTree := by
    have hr := ATT.HasRule.synth (A := circularWitnessATT) hl_root
      (a := .a') (ξ := .node .c₁ Fin.elim0) (by simp [circularWitnessATT])
    have hstep :=
      ATT.Step.mk (t := .leaf (.synth CircSynth.a' [1])) (u := []) (LeafTree.leafAt_leaf_nil _) hr
    have heq : instRhs (S := CircSynth) (I := PUnit) (k := 1) [1]
        (.node (Γ := twoNullAlphabet) TwoNullSym.c₁ Fin.elim0) = o₁.toLeafTree := by
      simp only [o₁, instRhs_node, RankedTree.toLeafTree_node]
      congr 1; funext i; exact Fin.elim0 i
    simpa [heq] using hstep
  have hcirc : circularWitnessATT.IsCircular := by
    rw [ATT.isCircular_iff]
    refine ⟨s₁, .synth .a [1, 1], .leaf (.synth .a [1, 1]), Or.inr ⟨[1], ?_, by simp⟩, ?_, by simp⟩
    · simp [s₁, RankedTree.mem_nodeSet_cons]
    · exact (((Relation.TransGen.single hst2).tail hst3).tail hst4).tail hst_loop
  have hreach_a' : Relation.ReflTransGen (circularWitnessATT.Step s₁)
      (.leaf (.synth .a [1])) (.leaf (.synth .a' [1])) :=
    (((Relation.ReflTransGen.single hst1).tail hst2).tail hst3).tail hst4
  have ho0 : (s₁, o₀) ∈ circularWitnessATT.translation :=
    ATT.mem_translation.mpr (hreach_a'.tail hst_o0)
  have ho1 : (s₁, o₁) ∈ circularWitnessATT.translation :=
    ATT.mem_translation.mpr (hreach_a'.tail hst_o1)
  have hnonfunc : ¬ circularWitnessATT.IsFunctional := by
    intro hfunc
    have heq := (isFunctionalRel_iff.mp (ATT.isFunctional_iff.mp hfunc)) s₁ o₀ o₁ ho0 ho1
    have hsym := (RankedTree.node.inj heq).1
    cases hsym
  rcases circularWitnessATT.exists_dattu_uniformizer with ⟨D, hdet, huni⟩
  refine ⟨hcirc, hnonfunc, D, hdet, huni, ?_⟩
  have hsDom : s₁ ∈ relDom D.translation := by
    rw [(isUniformizer_iff.mp huni).2.2, mem_relDom]
    exact ⟨o₀, ho0⟩
  exact mem_relDom.mp hsDom

/-- Simple deterministic $att$ on `ex1OutAlphabet` doubling every unary $d$ symbol:
$d^k(e) \mapsto d^{2k}(e)$. -/
def doubleDATT : ATT ex1OutAlphabet ex1OutAlphabet PUnit PEmpty where
  init := PUnit.unit
  synthRules
    | .d, _ => {.node .d fun _ ↦ .node .d fun _ ↦ .leaf (.synth PUnit.unit ⟨0, by decide⟩)}
    | .e, _ => {.node .e Fin.elim0}
  inhRules _ b := PEmpty.elim b
  rootRules b := PEmpty.elim b

/-- Double every unary `d` symbol in a tree over `ex1OutAlphabet`. -/
def doubleTree : RankedTree ex1OutAlphabet → RankedTree ex1OutAlphabet
  | .node Ex1OutSym.e _ => .node Ex1OutSym.e Fin.elim0
  | .node Ex1OutSym.d ch =>
    .node Ex1OutSym.d fun _ ↦ .node Ex1OutSym.d fun _ ↦ doubleTree (ch ⟨0, by decide⟩)

/-- Joint non-vacuity witness for Theorem 3 (`ATTUChain.exists_equiv_dattu_chain_of_isFunctional`)
and Corollary 1 on a 2-step functional composition ($n = 2$) built from Example 1 (`example1ATT`)
followed by `doubleDATT`, translating $f(e, e)$ to `doubleTree (ex1Chain 3)` ($d^6(e)$). -/
theorem witness_two_step_functional_chain :
    ∃ (C : ATTUChain ex1InAlphabet ex1OutAlphabet 2),
      IsFunctionalRel C.translation ∧
      ∃ D : ATTUChain ex1InAlphabet ex1OutAlphabet 2,
        D.IsDeterministic ∧
        D.translation = C.translation ∧
        (RankedTree.node (Γ := ex1InAlphabet) Ex1InSym.f
          (fun _ ↦ .node (Γ := ex1InAlphabet) Ex1InSym.e Fin.elim0),
          doubleTree (ex1Chain 3)) ∈ D.translation := by
  let C : ATTUChain ex1InAlphabet ex1OutAlphabet 2 :=
    ATTUChain.cons example1ATT.toATTU (ATTUChain.cons doubleDATT.toATTU ATTUChain.nil)
  have hdetDouble : doubleDATT.IsDeterministic := by
    rw [ATT.isDeterministic_iff]
    refine ⟨fun σ _ ↦ ?_, fun _ b ↦ PEmpty.elim b, fun b ↦ PEmpty.elim b⟩
    cases σ <;> simp [doubleDATT]
  have hfuncC : IsFunctionalRel C.translation := by
    simp only [C, ATTUChain.translation_cons, ATTUChain.translation_nil, ATT.translation_toATTU]
    exact isFunctionalRel_relComp
      (ATT.isFunctional_iff.mp (example1ATT.isFunctionalRel_of_isDeterministic
        example1ATT_isDeterministic))
      (isFunctionalRel_relComp
        (ATT.isFunctional_iff.mp (doubleDATT.isFunctionalRel_of_isDeterministic hdetDouble))
        isFunctionalRel_eq)
  have hdouble : ∀ t : RankedTree ex1OutAlphabet, (t, doubleTree t) ∈ doubleDATT.translation := by
    intro t
    rw [ATT.mem_translation_iff_exists_derivesN]
    suffices ∀ (s : RankedTree ex1OutAlphabet) (v : List ℕ) (sub : RankedTree ex1OutAlphabet),
        s.subtreeAt v = some sub →
        ∃ n, doubleDATT.DerivesN s n (.leaf (.synth PUnit.unit (1 :: v))) (doubleTree sub) by
      exact this t [] t (RankedTree.subtreeAt_nil _)
    intro s v sub hsub
    induction sub generalizing v with
    | node σ ch ih =>
      cases σ with
      | e =>
        have hl : s.labelAt v = some Ex1OutSym.e :=
          (s.labelAt_eq_some_iff_subtreeAt v Ex1OutSym.e).mpr ⟨ch, hsub⟩
        refine ⟨1, ATT.DerivesN.leaf
          (ATT.HasRule.synth hl (ξ := .node Ex1OutSym.e Fin.elim0) (by simp [doubleDATT])) ?_⟩
        rw [instRhs_node]
        have h0 : (0 : ℕ) = ∑ _ : Fin (ex1OutAlphabet.rank Ex1OutSym.e), 0 := by
          change (0 : ℕ) = ∑ _ : Fin 0, 0
          simp
        rw [h0]
        exact ATT.DerivesN.node fun i ↦ Fin.elim0 i
      | d =>
        have hl : s.labelAt v = some Ex1OutSym.d :=
          (s.labelAt_eq_some_iff_subtreeAt v Ex1OutSym.d).mpr ⟨ch, hsub⟩
        have hsubChild : s.subtreeAt (v ++ [1]) = some (ch ⟨0, by decide⟩) :=
          RankedTree.subtreeAt_append_child (i := ⟨0, by decide⟩) hsub
        rcases ih ⟨0, by decide⟩ (v ++ [1]) hsubChild with ⟨m, hm⟩
        refine ⟨m + 1, ATT.DerivesN.leaf (ATT.HasRule.synth hl
          (ξ := .node Ex1OutSym.d fun _ ↦
            .node Ex1OutSym.d fun _ ↦ .leaf (.synth PUnit.unit ⟨0, by decide⟩))
          (by simp [doubleDATT])) ?_⟩
        simp only [instRhs_node, instRhs_leaf_synth, List.cons_append, doubleTree]
        have hsum1 : m = ∑ _ : Fin (ex1OutAlphabet.rank Ex1OutSym.d), m := by
          change m = ∑ _ : Fin 1, m
          simp
        rw [hsum1]
        refine ATT.DerivesN.node fun _ ↦ ?_
        rw [hsum1]
        exact ATT.DerivesN.node fun _ ↦ hm
  rcases C.exists_equiv_dattu_chain_of_isFunctional hfuncC with ⟨D, hdetD, hEq⟩
  refine ⟨C, hfuncC, D, hdetD, hEq, ?_⟩
  rw [hEq]
  simp only [C, ATTUChain.translation_cons, ATTUChain.translation_nil, mem_relComp,
    ATT.translation_toATTU, Set.mem_ofPred_eq]
  exact ⟨ex1Chain 3, example1ATT_f_e_e, doubleTree (ex1Chain 3), hdouble (ex1Chain 3), rfl⟩

end Papers.arxiv_2406_06141
