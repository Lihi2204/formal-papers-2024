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

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation
public import Mathlib.ModelTheory.Substructures

import CslibFrontier.Logics.FirstOrder.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Range
import Mathlib.Logic.Embedding.Basic

/-!
# Preliminaries and First-Order Transition Systems

This module formalizes Section 2 (`sec:prelims`, `main.tex:273-362`) and Section 3.1
(`main.tex:373-388`) of Raz Lotan, Eden Frenkel, and Sharon Shoham, *Proving Cutoff Bounds for
Safety Properties in First-Order Logic* (`arXiv:2408.10685`):

- Abstract transition systems `TransitionSystem`, finite traces, reachability (linked to both
  `Relation.ReflTransGen` and `Cslib.LTS.CanReach`), safety properties, and inductive invariants.
- First-order structures `FOState` on nonempty subsets of an ambient universe `U` (following
  Footnote 1, `main.tex:305-308`), substructures (`FOState.IsSubstructure`), first-order validity
  over nonempty structures (`IsValid`, `IsValidSentence`), and the finite-bound sentence
  `sizeLe` ($\mathrm{size}_{\le k}$, `main.tex:378`).
- First-order specifications `FOSpec` and their induced transition systems `domainTS`
  ($T_{\mathcal{D}}$), `folTS` ($T_{\mathrm{fol}}$), and `finTS` ($T_{\mathrm{fin}}$), together
  with trace inclusion and Footnote 1 universe-independence for finite domains.
-/

public section

namespace Papers.arxiv_2408_10685

open FirstOrder FirstOrder.Language

universe u v w w'

/-! ## Abstract Transition Systems (§2, `main.tex:277-285`) -/

/-- A transition system $T = (S, I, R)$ over an ambient state type `α`, consisting of a set of
states `states`, initial states `init ⊆ states`, and a transition relation `step` on `states`. -/
@[ext]
structure TransitionSystem (α : Type*) where
  /-- The set of valid states $S$. -/
  states : Set α
  /-- The set of initial states $I \subseteq S$. -/
  init : Set α
  /-- The transition relation $R \subseteq S \times S$. -/
  step : α → α → Prop
  /-- Every initial state belongs to `states`. -/
  init_subset : init ⊆ states
  /-- The source of every transition belongs to `states`. -/
  step_left : ∀ ⦃s s'⦄, step s s' → s ∈ states
  /-- The target of every transition belongs to `states`. -/
  step_right : ∀ ⦃s s'⦄, step s s' → s' ∈ states

namespace TransitionSystem

variable {α : Type*}

/-- View a transition system as a unit-labelled `Cslib.LTS`. -/
def toLTS (T : TransitionSystem α) : Cslib.LTS α Unit where
  Tr s _ s' := T.step s s'

/-- A finite trace $(s_i)_{i=0}^t$ of `T`: starts in `T.init` and takes `T.step` at each index. -/
def IsTrace (T : TransitionSystem α) (t : ℕ) (tr : Fin (t + 1) → α) : Prop :=
  tr 0 ∈ T.init ∧ ∀ i : Fin t, T.step (tr i.castSucc) (tr i.succ)

/-- A state `s` is reachable in `T` if there exists a finite trace ending at `s`. -/
def Reachable (T : TransitionSystem α) (s : α) : Prop :=
  ∃ (t : ℕ) (tr : Fin (t + 1) → α), T.IsTrace t tr ∧ tr (Fin.last t) = s

/-- Every initial state is reachable via a length-0 trace. -/
theorem reachable_of_init {T : TransitionSystem α} {s : α} (hs : s ∈ T.init) : T.Reachable s :=
  ⟨0, fun _ ↦ s, ⟨hs, fun i ↦ i.elim0⟩, rfl⟩

/-- Extending a trace by one transition preserves reachability. -/
theorem reachable_step {T : TransitionSystem α} {s s' : α}
    (hs : T.Reachable s) (hstep : T.step s s') : T.Reachable s' := by
  rcases hs with ⟨t, tr, ⟨hinit, htr⟩, hlast⟩
  refine ⟨t + 1, Fin.snoc tr s', ⟨?_, ?_⟩, Fin.snoc_last _ _⟩
  · have h0 : (0 : Fin (t + 2)) = (0 : Fin (t + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc]
    exact hinit
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · have h1 : (Fin.last t).succ = Fin.last (t + 1) := Fin.succ_last t
      rw [h1, Fin.snoc_castSucc, Fin.snoc_last, hlast]
      exact hstep
    · intro j
      rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact htr j

/-- Reachability is closed under the reflexive-transitive closure `R^\star`. -/
theorem reachable_reflTransGen {T : TransitionSystem α} {s s' : α}
    (hs : T.Reachable s) (hstar : Relation.ReflTransGen T.step s s') : T.Reachable s' := by
  induction hstar with
  | refl => exact hs
  | tail _ hstep ih => exact reachable_step ih hstep

/-- Every state appearing on a trace belongs to `T.states`. -/
theorem isTrace_mem_states {T : TransitionSystem α} {t : ℕ} {tr : Fin (t + 1) → α}
    (htr : T.IsTrace t tr) (i : Fin (t + 1)) : tr i ∈ T.states := by
  refine Fin.cases ?_ ?_ i
  · exact T.init_subset htr.1
  · intro j
    exact T.step_right (htr.2 j)

/-- Every reachable state belongs to `T.states`. -/
theorem reachable_mem_states {T : TransitionSystem α} {s : α} (hs : T.Reachable s) :
    s ∈ T.states := by
  rcases hs with ⟨t, tr, htr, rfl⟩
  exact isTrace_mem_states htr (Fin.last t)

/-- A state is reachable iff it is reachable from some initial state via `Relation.ReflTransGen`. -/
theorem reachable_iff_reflTransGen {T : TransitionSystem α} {s : α} :
    T.Reachable s ↔ ∃ s₀ ∈ T.init, Relation.ReflTransGen T.step s₀ s := by
  constructor
  · rintro ⟨t, tr, ⟨hinit, htr⟩, rfl⟩
    refine ⟨tr 0, hinit, ?_⟩
    have haux : ∀ k : Fin (t + 1), Relation.ReflTransGen T.step (tr 0) (tr k) := by
      intro k
      induction k using Fin.induction with
      | zero => exact .refl
      | succ j ih => exact ih.tail (htr j)
    exact haux (Fin.last t)
  · rintro ⟨s₀, hs₀, hstar⟩
    exact reachable_reflTransGen (reachable_of_init hs₀) hstar

/-- Multistep reachability in `T.toLTS` coincides with `Relation.ReflTransGen T.step`. -/
theorem canReach_toLTS_iff {T : TransitionSystem α} {s s' : α} :
    T.toLTS.CanReach s s' ↔ Relation.ReflTransGen T.step s s' := by
  constructor
  · rintro ⟨μs, hmtr⟩
    induction hmtr with
    | refl => exact .refl
    | stepL htr _ ih => exact .head htr ih
  · intro hstar
    induction hstar with
    | refl => exact Cslib.LTS.CanReach.refl T.toLTS _
    | tail _ hstep ih =>
      rcases ih with ⟨μs, hmtr⟩
      exact ⟨μs ++ [()], hmtr.stepR T.toLTS hstep⟩

/-- Reachability in `T` coincides with `Cslib.LTS.CanReach` from `T.init`. -/
theorem reachable_iff_canReach {T : TransitionSystem α} {s : α} :
    T.Reachable s ↔ ∃ s₀ ∈ T.init, T.toLTS.CanReach s₀ s := by
  simp only [reachable_iff_reflTransGen, canReach_toLTS_iff]

/-- Safety satisfaction $T \models P$: every reachable state of `T` lies in `P`. -/
def IsSafe (T : TransitionSystem α) (P : Set α) : Prop :=
  ∀ s, T.Reachable s → s ∈ P

/-- Characterization of `IsSafe`. -/
theorem isSafe_iff {T : TransitionSystem α} {P : Set α} :
    T.IsSafe P ↔ ∀ s, T.Reachable s → s ∈ P :=
  Iff.rfl

/-- Characterization of `IsTrace`. -/
theorem isTrace_iff {T : TransitionSystem α} {t : ℕ} {tr : Fin (t + 1) → α} :
    T.IsTrace t tr ↔ tr 0 ∈ T.init ∧ ∀ i : Fin t, T.step (tr i.castSucc) (tr i.succ) :=
  Iff.rfl

/-- Characterization of `Reachable`. -/
theorem reachable_iff {T : TransitionSystem α} {s : α} :
    T.Reachable s ↔ ∃ (t : ℕ) (tr : Fin (t + 1) → α), T.IsTrace t tr ∧ tr (Fin.last t) = s :=
  Iff.rfl

/-- An inductive invariant $J$ of `T` contains all initial states and is closed under `T.step`. -/
def IsInductiveInvariant (T : TransitionSystem α) (J : Set α) : Prop :=
  T.init ⊆ J ∧ ∀ ⦃s s'⦄, T.step s s' → s ∈ J → s' ∈ J

/-- Characterization of `IsInductiveInvariant`. -/
theorem isInductiveInvariant_iff {T : TransitionSystem α} {J : Set α} :
    T.IsInductiveInvariant J ↔ T.init ⊆ J ∧ ∀ ⦃s s'⦄, T.step s s' → s ∈ J → s' ∈ J :=
  Iff.rfl

/-- §2 (`main.tex:284`): if `J` is an inductive invariant of `T` and `J ⊆ P`, then `T` is safe
for `P`. -/
theorem isSafe_of_inductiveInvariant {T : TransitionSystem α} {J P : Set α}
    (hJ : T.IsInductiveInvariant J) (hJP : J ⊆ P) : T.IsSafe P := by
  intro s hs
  rw [reachable_iff_reflTransGen] at hs
  rcases hs with ⟨s₀, hs₀, hstar⟩
  have hsJ : s ∈ J := by
    induction hstar with
    | refl => exact hJ.1 hs₀
    | tail _ hstep ih => exact hJ.2 hstep ih
  exact hJP hsJ

end TransitionSystem

/-! ## First-Order Structures, Substructures, and Validity (§2, `main.tex:289-321`) -/

/-- A first-order structure $s = (\mathcal{D}, \mathcal{I})$ over vocabulary `L` whose domain
$\mathcal{D}$ is a nonempty subset of the ambient universe `U` (§2 & Footnote 1,
`main.tex:302-310`). -/
@[ext]
structure FOState (L : FirstOrder.Language.{u, v}) (U : Type w) where
  /-- The underlying domain $\mathcal{D} \subseteq U$. -/
  dom : Set U
  /-- First-order domains are nonempty (`main.tex:303`). -/
  dom_nonempty : dom.Nonempty
  /-- Interpretation $\mathcal{I}$ of all function and relation symbols of `L` on `dom`. -/
  interp : L.Structure dom

namespace FOState

variable {L : FirstOrder.Language.{u, v}} {U : Type w}

/-- The domain of an `FOState` is nonempty as a type. -/
instance instNonemptyDom (s : FOState L U) : Nonempty s.dom :=
  s.dom_nonempty.to_subtype

/-- Satisfaction $s \models \varphi$ of a sentence $\varphi$ in `s`. -/
def Satisfies (s : FOState L U) (φ : L.Sentence) : Prop :=
  @Sentence.Realize L s.dom s.interp φ

/-- Characterization of `Satisfies` in terms of `Sentence.Realize`. -/
theorem satisfies_iff (s : FOState L U) (φ : L.Sentence) :
    s.Satisfies φ ↔ @Sentence.Realize L s.dom s.interp φ :=
  Iff.rfl

/-- Satisfaction $s, v \models \alpha$ of a formula $\alpha$ in `s` under assignment `v`. -/
def SatisfiesFormula (s : FOState L U) {α : Type*} (φ : L.Formula α) (v : α → s.dom) : Prop :=
  @Formula.Realize L s.dom s.interp α φ v

/-- Characterization of `SatisfiesFormula` in terms of `Formula.Realize`. -/
theorem satisfiesFormula_iff (s : FOState L U) {α : Type*} (φ : L.Formula α) (v : α → s.dom) :
    s.SatisfiesFormula φ v ↔ @Formula.Realize L s.dom s.interp α φ v :=
  Iff.rfl

/-- Two-state satisfaction $(\mathcal{D}, \mathcal{I} \uplus \mathcal{I}') \models \varphi$
for structures `s` and `s'` sharing the same domain. -/
def SatisfiesTwo (s s' : FOState L U) (φ : (L.sum L).Sentence) : Prop :=
  ∃ h : s.dom = s'.dom,
    @Sentence.Realize (L.sum L) s.dom
      (@Language.sumStructure L L s.dom s.interp (h ▸ s'.interp)) φ

/-- Characterization of `SatisfiesTwo`. -/
theorem satisfiesTwo_iff (s s' : FOState L U) (φ : (L.sum L).Sentence) :
    s.SatisfiesTwo s' φ ↔
      ∃ h : s.dom = s'.dom,
        @Sentence.Realize (L.sum L) s.dom
          (@Language.sumStructure L L s.dom s.interp (h ▸ s'.interp)) φ :=
  Iff.rfl

/-- Characterization of `SatisfiesTwo` when both states have the exact same domain set `D`. -/
theorem satisfiesTwo_mk_iff {D : Set U} (hD : D.Nonempty) (I I' : L.Structure D)
    (φ : (L.sum L).Sentence) :
    (FOState.mk D hD I).SatisfiesTwo (FOState.mk D hD I') φ ↔
      @Sentence.Realize (L.sum L) D (@Language.sumStructure L L D I I') φ := by
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨rfl, h⟩

/-- Two structures on the same domain are equal iff their `L.Structure` interpretations coincide. -/
theorem mk_eq_mk_iff {D : Set U} (hD : D.Nonempty) (I I' : L.Structure D) :
    FOState.mk D hD I = FOState.mk D hD I' ↔ I = I' := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    rfl

/-- `sSub` is a substructure of `s` (§2, `main.tex:312`): `sSub.dom ⊆ s.dom` and all function
and relation interpretations are the restrictions of those in `s`. -/
structure IsSubstructure (sSub s : FOState L U) : Prop where
  /-- Domain inclusion $\mathcal{D}_\times \subseteq \mathcal{D}$. -/
  dom_subset : sSub.dom ⊆ s.dom
  /-- Function restriction $\mathcal{I}_\times(f) = \mathcal{I}(f)|_{\mathcal{D}_\times^m}$. -/
  map_fun : ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → sSub.dom),
    ((@Structure.funMap L sSub.dom sSub.interp n f x : sSub.dom) : U) =
      ((@Structure.funMap L s.dom s.interp n f (Set.inclusion dom_subset ∘ x) : s.dom) : U)
  /-- Relation restriction $\mathcal{I}_\times(r) = \mathcal{I}(r) \cap \mathcal{D}_\times^m$. -/
  map_rel : ∀ {n : ℕ} (r : L.Relations n) (x : Fin n → sSub.dom),
    @Structure.RelMap L sSub.dom sSub.interp n r x ↔
      @Structure.RelMap L s.dom s.interp n r (Set.inclusion dom_subset ∘ x)

/-- The canonical first-order embedding `sSub.dom ↪[L] s.dom` induced by `sSub.IsSubstructure s`. -/
def IsSubstructure.toEmbedding {sSub s : FOState L U} (h : sSub.IsSubstructure s) :
    @Language.Embedding L sSub.dom s.dom sSub.interp s.interp :=
  @Language.Embedding.mk L sSub.dom s.dom sSub.interp s.interp
    ⟨Set.inclusion h.dom_subset, Set.inclusion_injective h.dom_subset⟩
    (fun f x ↦ Subtype.ext (h.map_fun f x))
    (fun r x ↦ (h.map_rel r x).symm)

/-- The canonical `FirstOrder.Language.Substructure` of `s` corresponding to `sSub`. -/
def IsSubstructure.toSubstructure {sSub s : FOState L U} (h : sSub.IsSubstructure s) :
    @Language.Substructure L s.dom s.interp :=
  @Language.Substructure.mk L s.dom s.interp {x : s.dom | (x : U) ∈ sSub.dom} fun {n} f x hx ↦ by
    let x' : Fin n → sSub.dom := fun i ↦ ⟨(x i : U), hx i⟩
    have hcomp : Set.inclusion h.dom_subset ∘ x' = x := by
      funext i
      exact Subtype.ext rfl
    have heq := h.map_fun f x'
    rw [hcomp] at heq
    change ((@Structure.funMap L s.dom s.interp n f x : s.dom) : U) ∈ sSub.dom
    rw [← heq]
    exact (@Structure.funMap L sSub.dom sSub.interp n f x').2

/-- The substructure interpretation on a subset `D' ⊆ s.dom` is unique. -/
theorem IsSubstructure.eq_of_dom_eq {sSub₁ sSub₂ s : FOState L U}
    (h₁ : sSub₁.IsSubstructure s) (h₂ : sSub₂.IsSubstructure s)
    (hdom : sSub₁.dom = sSub₂.dom) : sSub₁ = sSub₂ := by
  rcases sSub₁ with ⟨D₁, hD₁, I₁⟩
  rcases sSub₂ with ⟨D₂, hD₂, I₂⟩
  dsimp only at hdom
  subst hdom
  congr 1
  refine Structure.ext ?_ ?_
  · funext n f x
    exact Subtype.ext ((h₁.map_fun f x).trans (h₂.map_fun f x).symm)
  · funext n r x
    exact propext ((h₁.map_rel r x).trans (h₂.map_rel r x).symm)

/-- Construct the induced substructure on a nonempty subset `D' ⊆ s.dom` that is closed under all
function symbols of `L` in `s`. -/
def substructureOfClosed (s : FOState L U) {D' : Set U} (hsub : D' ⊆ s.dom)
    (hne : D'.Nonempty)
    (hclosed : ∀ {n : ℕ} (f : L.Functions n),
      @ClosedUnder L s.dom s.interp n f {x : s.dom | (x : U) ∈ D'}) : FOState L U where
  dom := D'
  dom_nonempty := hne
  interp :=
    { funMap := fun {n} f x ↦
        ⟨(@Structure.funMap L s.dom s.interp n f (Set.inclusion hsub ∘ x) : U),
          hclosed f (Set.inclusion hsub ∘ x) (fun i ↦ (x i).2)⟩
      RelMap := fun {n} r x ↦
        @Structure.RelMap L s.dom s.interp n r (Set.inclusion hsub ∘ x) }

/-- The domain of `substructureOfClosed` is `D'`. -/
@[simp]
theorem substructureOfClosed_dom (s : FOState L U) {D' : Set U} (hsub : D' ⊆ s.dom)
    (hne : D'.Nonempty)
    (hclosed : ∀ {n : ℕ} (f : L.Functions n),
      @ClosedUnder L s.dom s.interp n f {x : s.dom | (x : U) ∈ D'}) :
    (s.substructureOfClosed hsub hne hclosed).dom = D' := by
  rfl

/-- `substructureOfClosed` is indeed a substructure of `s`. -/
theorem substructureOfClosed_isSubstructure (s : FOState L U) {D' : Set U} (hsub : D' ⊆ s.dom)
    (hne : D'.Nonempty)
    (hclosed : ∀ {n : ℕ} (f : L.Functions n),
      @ClosedUnder L s.dom s.interp n f {x : s.dom | (x : U) ∈ D'}) :
    (s.substructureOfClosed hsub hne hclosed).IsSubstructure s := by
  exact ⟨hsub, fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩

end FOState

/-- First-order validity of a formula $\alpha$ (at universe `w`): $\alpha$ holds in every nonempty
`L`-structure on `M : Type w` under every variable assignment (§2, `main.tex:315`). -/
def IsValid.{u', v', w'', u_var} {L : FirstOrder.Language.{u', v'}} {α : Type u_var}
    (φ : L.Formula α) : Prop :=
  ∀ (M : Type w'') [Nonempty M] [L.Structure M] (v : α → M), φ.Realize v

/-- Characterization of `IsValid`. -/
theorem isValid_iff.{u', v', w'', u_var} {L : FirstOrder.Language.{u', v'}} {α : Type u_var}
    (φ : L.Formula α) :
    IsValid.{u', v', w'', u_var} φ ↔
      ∀ (M : Type w'') [Nonempty M] [L.Structure M] (v : α → M), φ.Realize v :=
  Iff.rfl

/-- First-order validity of a sentence $\varphi$ (at universe `w`): $\varphi$ holds in every
nonempty `L`-structure on `M : Type w`. -/
def IsValidSentence.{u', v', w''} {L : FirstOrder.Language.{u', v'}} (φ : L.Sentence) : Prop :=
  ∀ (M : Type w'') [Nonempty M] [L.Structure M], M ⊨ φ

/-- Characterization of `IsValidSentence`. -/
theorem isValidSentence_iff.{u', v', w''} {L : FirstOrder.Language.{u', v'}} (φ : L.Sentence) :
    IsValidSentence.{u', v', w''} φ ↔ ∀ (M : Type w'') [Nonempty M] [L.Structure M], M ⊨ φ :=
  Iff.rfl

/-- Realization of a left-embedded formula `LHom.sumInl.onFormula φ` in a paired structure
`(M, I₁ ⊎ I₂)` coincides with realization in `I₁`. -/
theorem realize_sumInl_onFormula {L₁ L₂ : FirstOrder.Language.{u, v}} {M : Type w} {α : Type*}
    (I₁ : L₁.Structure M) (I₂ : L₂.Structure M) (φ : L₁.Formula α) (v : α → M) :
    @Formula.Realize (L₁.sum L₂) M (@Language.sumStructure L₁ L₂ M I₁ I₂) α
      (LHom.sumInl.onFormula φ) v ↔ @Formula.Realize L₁ M I₁ α φ v := by
  have hexp : @LHom.IsExpansionOn L₁ (L₁.sum L₂) LHom.sumInl M I₁
      (@Language.sumStructure L₁ L₂ M I₁ I₂) := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  exact @LHom.realize_onFormula L₁ (L₁.sum L₂) M I₁ α (@Language.sumStructure L₁ L₂ M I₁ I₂)
    LHom.sumInl hexp φ v

/-- Realization of a right-embedded formula `LHom.sumInr.onFormula φ` in a paired structure
`(M, I₁ ⊎ I₂)` coincides with realization in `I₂`. -/
theorem realize_sumInr_onFormula {L₁ L₂ : FirstOrder.Language.{u, v}} {M : Type w} {α : Type*}
    (I₁ : L₁.Structure M) (I₂ : L₂.Structure M) (φ : L₂.Formula α) (v : α → M) :
    @Formula.Realize (L₁.sum L₂) M (@Language.sumStructure L₁ L₂ M I₁ I₂) α
      (LHom.sumInr.onFormula φ) v ↔ @Formula.Realize L₂ M I₂ α φ v := by
  have hexp : @LHom.IsExpansionOn L₂ (L₁.sum L₂) LHom.sumInr M I₂
      (@Language.sumStructure L₁ L₂ M I₁ I₂) := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  exact @LHom.realize_onFormula L₂ (L₁.sum L₂) M I₂ α (@Language.sumStructure L₁ L₂ M I₁ I₂)
    LHom.sumInr hexp φ v

/-- Realization of a left-embedded sentence `LHom.sumInl.onSentence φ` in `(M, I₁ ⊎ I₂)`. -/
theorem realize_sumInl_onSentence {L₁ L₂ : FirstOrder.Language.{u, v}} {M : Type w}
    (I₁ : L₁.Structure M) (I₂ : L₂.Structure M) (φ : L₁.Sentence) :
    @Sentence.Realize (L₁.sum L₂) M (@Language.sumStructure L₁ L₂ M I₁ I₂)
      (LHom.sumInl.onSentence φ) ↔ @Sentence.Realize L₁ M I₁ φ :=
  realize_sumInl_onFormula I₁ I₂ φ default

/-- Realization of a right-embedded sentence `LHom.sumInr.onSentence φ` in `(M, I₁ ⊎ I₂)`. -/
theorem realize_sumInr_onSentence {L₁ L₂ : FirstOrder.Language.{u, v}} {M : Type w}
    (I₁ : L₁.Structure M) (I₂ : L₂.Structure M) (φ : L₂.Sentence) :
    @Sentence.Realize (L₁.sum L₂) M (@Language.sumStructure L₁ L₂ M I₁ I₂)
      (LHom.sumInr.onSentence φ) ↔ @Sentence.Realize L₂ M I₂ φ :=
  realize_sumInr_onFormula I₁ I₂ φ default

/-! ## First-Order Transition System Specifications (§2 & §3.1, `main.tex:322-388`) -/

/-- A first-order transition system specification $\mathcal{T} = (\Sigma, \Gamma, \iota, \tau)$
(§2, `main.tex:323`). -/
@[ext]
structure FOSpec (L : FirstOrder.Language.{u, v}) where
  /-- Background theory axiom $\Gamma$ (closed formula over $\Sigma$). -/
  axiomFormula : L.Sentence
  /-- Initial-state specification $\iota$ (closed formula over $\Sigma$). -/
  initFormula : L.Sentence
  /-- Transition-relation specification $\tau$ (closed formula over $\Sigma \uplus \Sigma'$). -/
  transFormula : (L.sum L).Sentence

namespace FOSpec

variable {L : FirstOrder.Language.{u, v}}

/-- The domain-fixed transition system $T_{\mathcal{D}} = (S_{\mathcal{D}}, I_{\mathcal{D}},
R_{\mathcal{D}})$ for a fixed domain `D : Set U` (§2, `main.tex:327-329`). -/
def domainTS (spec : FOSpec L) (U : Type w) (D : Set U) : TransitionSystem (FOState L U) where
  states := {s | s.dom = D ∧ s.Satisfies spec.axiomFormula}
  init := {s | s.dom = D ∧ s.Satisfies spec.axiomFormula ∧ s.Satisfies spec.initFormula}
  step s s' :=
    s.dom = D ∧ s'.dom = D ∧ s.Satisfies spec.axiomFormula ∧ s'.Satisfies spec.axiomFormula ∧
      s.SatisfiesTwo s' spec.transFormula
  init_subset _ h := ⟨h.1, h.2.1⟩
  step_left _ _ h := ⟨h.1, h.2.2.1⟩
  step_right _ _ h := ⟨h.2.1, h.2.2.2.1⟩

/-- The standard first-order semantics $T_{\mathrm{fol}} = (S_{\mathrm{fol}}, I_{\mathrm{fol}},
R_{\mathrm{fol}})$ over all nonempty domains in `U` (§2, `main.tex:331-335`). -/
def folTS (spec : FOSpec L) (U : Type w) : TransitionSystem (FOState L U) where
  states := {s | s.Satisfies spec.axiomFormula}
  init := {s | s.Satisfies spec.axiomFormula ∧ s.Satisfies spec.initFormula}
  step s s' :=
    s.Satisfies spec.axiomFormula ∧ s'.Satisfies spec.axiomFormula ∧
      s.SatisfiesTwo s' spec.transFormula
  init_subset _ h := h.1
  step_left _ _ h := h.1
  step_right _ _ h := h.2.1

/-- The finite-domain semantics $T_{\mathrm{fin}} = (S_{\mathrm{fin}}, I_{\mathrm{fin}},
R_{\mathrm{fin}})$ restricting to finite nonempty domains in `U` (§3.1, `main.tex:375-377`). -/
def finTS (spec : FOSpec L) (U : Type w) : TransitionSystem (FOState L U) where
  states := {s | s.dom.Finite ∧ s.Satisfies spec.axiomFormula}
  init := {s | s.dom.Finite ∧ s.Satisfies spec.axiomFormula ∧ s.Satisfies spec.initFormula}
  step s s' :=
    s.dom.Finite ∧ s.Satisfies spec.axiomFormula ∧ s'.Satisfies spec.axiomFormula ∧
      s.SatisfiesTwo s' spec.transFormula
  init_subset _ h := ⟨h.1, h.2.1⟩
  step_left _ _ h := ⟨h.1, h.2.1⟩
  step_right _ _ h := ⟨h.2.2.2.1 ▸ h.1, h.2.2.1⟩

/-- The safety property $P = \{s \in S_{\mathrm{fol}} \mid s \models \varphi\}$ induced by a
closed safety specification $\varphi$ (§2, `main.tex:337`). -/
def safetyProp (spec : FOSpec L) (U : Type w) (φ : L.Sentence) : Set (FOState L U) :=
  {s | s.Satisfies spec.axiomFormula ∧ s.Satisfies φ}

/-- Membership in `domainTS.states`. -/
theorem mem_domainTS_states_iff {spec : FOSpec L} {U : Type w} {D : Set U} {s : FOState L U} :
    s ∈ (spec.domainTS U D).states ↔ s.dom = D ∧ s.Satisfies spec.axiomFormula :=
  Iff.rfl

/-- Membership in `domainTS.init`. -/
theorem mem_domainTS_init_iff {spec : FOSpec L} {U : Type w} {D : Set U} {s : FOState L U} :
    s ∈ (spec.domainTS U D).init ↔
      s.dom = D ∧ s.Satisfies spec.axiomFormula ∧ s.Satisfies spec.initFormula :=
  Iff.rfl

/-- Characterization of `domainTS.step`. -/
theorem domainTS_step_iff {spec : FOSpec L} {U : Type w} {D : Set U} {s s' : FOState L U} :
    (spec.domainTS U D).step s s' ↔
      s.dom = D ∧ s'.dom = D ∧ s.Satisfies spec.axiomFormula ∧
        s'.Satisfies spec.axiomFormula ∧ s.SatisfiesTwo s' spec.transFormula :=
  Iff.rfl

/-- Membership in `folTS.states`. -/
theorem mem_folTS_states_iff {spec : FOSpec L} {U : Type w} {s : FOState L U} :
    s ∈ (spec.folTS U).states ↔ s.Satisfies spec.axiomFormula :=
  Iff.rfl

/-- Membership in `folTS.init`. -/
theorem mem_folTS_init_iff {spec : FOSpec L} {U : Type w} {s : FOState L U} :
    s ∈ (spec.folTS U).init ↔ s.Satisfies spec.axiomFormula ∧ s.Satisfies spec.initFormula :=
  Iff.rfl

/-- Characterization of `folTS.step`. -/
theorem folTS_step_iff {spec : FOSpec L} {U : Type w} {s s' : FOState L U} :
    (spec.folTS U).step s s' ↔
      s.Satisfies spec.axiomFormula ∧ s'.Satisfies spec.axiomFormula ∧
        s.SatisfiesTwo s' spec.transFormula :=
  Iff.rfl

/-- Membership in `finTS.states`. -/
theorem mem_finTS_states_iff {spec : FOSpec L} {U : Type w} {s : FOState L U} :
    s ∈ (spec.finTS U).states ↔ s.dom.Finite ∧ s.Satisfies spec.axiomFormula :=
  Iff.rfl

/-- Membership in `finTS.init`. -/
theorem mem_finTS_init_iff {spec : FOSpec L} {U : Type w} {s : FOState L U} :
    s ∈ (spec.finTS U).init ↔
      s.dom.Finite ∧ s.Satisfies spec.axiomFormula ∧ s.Satisfies spec.initFormula :=
  Iff.rfl

/-- Characterization of `finTS.step`. -/
theorem finTS_step_iff {spec : FOSpec L} {U : Type w} {s s' : FOState L U} :
    (spec.finTS U).step s s' ↔
      s.dom.Finite ∧ s.Satisfies spec.axiomFormula ∧ s'.Satisfies spec.axiomFormula ∧
        s.SatisfiesTwo s' spec.transFormula :=
  Iff.rfl

/-- Membership in `safetyProp`. -/
theorem mem_safetyProp_iff {spec : FOSpec L} {U : Type w} {φ : L.Sentence} {s : FOState L U} :
    s ∈ spec.safetyProp U φ ↔ s.Satisfies spec.axiomFormula ∧ s.Satisfies φ :=
  Iff.rfl

/-- Every transition in `folTS` preserves the domain (`main.tex:334`). -/
theorem dom_eq_of_folTS_step {spec : FOSpec L} {U : Type w} {s s' : FOState L U}
    (h : (spec.folTS U).step s s') : s.dom = s'.dom :=
  h.2.2.1

/-- Every transition in `finTS` preserves the domain. -/
theorem dom_eq_of_finTS_step {spec : FOSpec L} {U : Type w} {s s' : FOState L U}
    (h : (spec.finTS U).step s s') : s.dom = s'.dom :=
  h.2.2.2.1

/-- Multi-step transitions in `folTS` preserve the domain. -/
theorem dom_eq_of_folTS_reflTransGen {spec : FOSpec L} {U : Type w} {s s' : FOState L U}
    (h : Relation.ReflTransGen (spec.folTS U).step s s') : s.dom = s'.dom := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (dom_eq_of_folTS_step hstep)

/-- Multi-step transitions in `finTS` preserve the domain. -/
theorem dom_eq_of_finTS_reflTransGen {spec : FOSpec L} {U : Type w} {s s' : FOState L U}
    (h : Relation.ReflTransGen (spec.finTS U).step s s') : s.dom = s'.dom := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (dom_eq_of_finTS_step hstep)

/-- Every trace of `folTS` lies entirely inside `domainTS` for the domain of its initial state
(`main.tex:333-334`). -/
theorem isTrace_domainTS_of_folTS {spec : FOSpec L} {U : Type w} {t : ℕ}
    {tr : Fin (t + 1) → FOState L U} (htr : (spec.folTS U).IsTrace t tr) :
    (spec.domainTS U (tr 0).dom).IsTrace t tr := by
  have hdom : ∀ i : Fin (t + 1), (tr i).dom = (tr 0).dom := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih => exact (dom_eq_of_folTS_step (htr.2 j)).symm.trans ih
  refine ⟨⟨rfl, htr.1⟩, fun i ↦ ?_⟩
  have hs := htr.2 i
  exact ⟨hdom i.castSucc, hdom i.succ, hs.1, hs.2.1, hs.2.2⟩

/-- Every trace of `domainTS` is a trace of `folTS`. -/
theorem isTrace_folTS_of_domainTS {spec : FOSpec L} {U : Type w} {D : Set U} {t : ℕ}
    {tr : Fin (t + 1) → FOState L U} (htr : (spec.domainTS U D).IsTrace t tr) :
    (spec.folTS U).IsTrace t tr :=
  ⟨htr.1.2, fun i ↦ let h := htr.2 i; ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- Every trace of `finTS` is a trace of `folTS` (§3.1, `main.tex:385`). -/
theorem isTrace_folTS_of_finTS {spec : FOSpec L} {U : Type w} {t : ℕ}
    {tr : Fin (t + 1) → FOState L U} (htr : (spec.finTS U).IsTrace t tr) :
    (spec.folTS U).IsTrace t tr :=
  ⟨htr.1.2, fun i ↦ let h := htr.2 i; ⟨h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- Every trace of `finTS` is a trace of `domainTS` for the domain of its initial state. -/
theorem isTrace_domainTS_of_finTS {spec : FOSpec L} {U : Type w} {t : ℕ}
    {tr : Fin (t + 1) → FOState L U} (htr : (spec.finTS U).IsTrace t tr) :
    (spec.domainTS U (tr 0).dom).IsTrace t tr :=
  isTrace_domainTS_of_folTS (isTrace_folTS_of_finTS htr)

/-- Every trace of `domainTS` on a finite domain `D` is a trace of `finTS`. -/
theorem isTrace_finTS_of_domainTS {spec : FOSpec L} {U : Type w} {D : Set U}
    (hD : D.Finite) {t : ℕ} {tr : Fin (t + 1) → FOState L U}
    (htr : (spec.domainTS U D).IsTrace t tr) :
    (spec.finTS U).IsTrace t tr := by
  refine ⟨⟨htr.1.1.symm ▸ hD, htr.1.2⟩, fun i ↦ ?_⟩
  have h := htr.2 i
  exact ⟨h.1.symm ▸ hD, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Reachability in `finTS` implies reachability in `folTS`. -/
theorem reachable_folTS_of_finTS {spec : FOSpec L} {U : Type w} {s : FOState L U}
    (hs : (spec.finTS U).Reachable s) : (spec.folTS U).Reachable s := by
  rcases hs with ⟨t, tr, htr, hlast⟩
  exact ⟨t, tr, isTrace_folTS_of_finTS htr, hlast⟩

/-- Reachability in `finTS` is equivalent to finiteness of `s.dom` and reachability in
`domainTS U s.dom`. -/
theorem reachable_finTS_iff_domainTS {spec : FOSpec L} {U : Type w} {s : FOState L U} :
    (spec.finTS U).Reachable s ↔ s.dom.Finite ∧ (spec.domainTS U s.dom).Reachable s := by
  constructor
  · intro hs
    refine ⟨((spec.finTS U).reachable_mem_states hs).1, ?_⟩
    rcases hs with ⟨t, tr, htr, hlast⟩
    have hdom0 : (tr 0).dom = s.dom := by
      have haux : ∀ i : Fin (t + 1), (tr 0).dom = (tr i).dom := by
        intro i
        induction i using Fin.induction with
        | zero => rfl
        | succ j ih => exact ih.trans (dom_eq_of_finTS_step (htr.2 j))
      simpa only [hlast] using haux (Fin.last t)
    exact ⟨t, tr, hdom0 ▸ isTrace_domainTS_of_finTS htr, hlast⟩
  · rintro ⟨hfin, t, tr, htr, hlast⟩
    exact ⟨t, tr, isTrace_finTS_of_domainTS hfin htr, hlast⟩

/-- §3.1 (`main.tex:385`): every safety property satisfied by `T_fol` is also satisfied by
`T_fin`. -/
theorem isSafe_finTS_of_isSafe_folTS {spec : FOSpec L} {U : Type w} {P : Set (FOState L U)}
    (hsafe : (spec.folTS U).IsSafe P) : (spec.finTS U).IsSafe P :=
  fun _ hs ↦ hsafe _ (reachable_folTS_of_finTS hs)

/-- Safety of `T_fin` implies safety of `T_D` for every finite domain `D`. -/
theorem isSafe_domainTS_of_isSafe_finTS {spec : FOSpec L} {U : Type w} {P : Set (FOState L U)}
    {D : Set U} (hD : D.Finite) (hsafe : (spec.finTS U).IsSafe P) :
    (spec.domainTS U D).IsSafe P := by
  intro s ⟨t, tr, htr, hlast⟩
  exact hsafe s ⟨t, tr, isTrace_finTS_of_domainTS hD htr, hlast⟩

/-! ## Size-Bound Sentences and Universe Independence (§3.1 & Footnote 1) -/

/-- The first-order sentence $\mathrm{size}_{\le k} := \exists x_1, \ldots, x_k.\ \forall x.\
\bigvee_{i=1}^k (x = x_i)$ bounding domain cardinality by $k$ (§3.1, `main.tex:378`). -/
def sizeLe (L : FirstOrder.Language.{u, v}) (k : ℕ) : L.Sentence :=
  BoundedFormula.exs
    (∀' ((List.finRange k).map
      (fun i : Fin k ↦
        Term.bdEqual (&(Fin.last k) : L.Term (Empty ⊕ Fin (k + 1))) (&i.castSucc))).foldr
      (· ⊔ ·) ⊥)

/-- Realization of `sizeLe L k` on nonempty structures: a nonempty structure `M` satisfies
`sizeLe L k` iff `M` is finite and `Nat.card M ≤ k`. -/
theorem realize_sizeLe_iff {L : FirstOrder.Language.{u, v}} {M : Type w} [Nonempty M]
    [L.Structure M] (k : ℕ) :
    M ⊨ sizeLe L k ↔ Finite M ∧ Nat.card M ≤ k := by
  classical
  rw [sizeLe, Sentence.Realize, BoundedFormula.realize_exs]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_foldr_sup, List.mem_map,
    List.mem_finRange, true_and, exists_exists_eq_and, BoundedFormula.realize_bdEqual,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨xs, hxs⟩
    have hsurj : Function.Surjective xs := fun a ↦
      let ⟨i, hi⟩ := hxs a
      ⟨i, hi.symm⟩
    have : Finite M := Finite.of_surjective xs hsurj
    refine ⟨inferInstance, ?_⟩
    have hle := Nat.card_le_card_of_surjective xs hsurj
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hle
  · rintro ⟨hfin, hcard⟩
    have : Fintype M := Fintype.ofFinite M
    have hfc : Fintype.card M ≤ k := by simpa only [Nat.card_eq_fintype_card] using hcard
    let m₀ : M := Classical.arbitrary M
    let e : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
    refine ⟨fun i ↦ if hi : (i : ℕ) < Fintype.card M then e.symm ⟨i, hi⟩ else m₀, fun a ↦ ?_⟩
    refine ⟨⟨(e a : ℕ), lt_of_lt_of_le (e a).2 hfc⟩, ?_⟩
    simp only [(e a).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

/-- Realization of $\mathrm{size}_{> k}$ (`Sentence.cardGe L (k + 1)`, `main.tex:753`) on finite
structures: `M ⊨ Sentence.cardGe L (k + 1) ↔ k < Nat.card M`. -/
theorem realize_sizeGt_iff {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M] [Finite M]
    (k : ℕ) : M ⊨ Sentence.cardGe L (k + 1) ↔ k < Nat.card M := by
  rw [Cslib.Logic.FO.realize_cardGe_iff_le_card]
  omega

/-- Direct transition system induced by `spec` on an arbitrary fixed type `M : Type w'`. -/
def typeTS (spec : FOSpec L) (M : Type w') : TransitionSystem (L.Structure M) where
  states := {I | @Sentence.Realize L M I spec.axiomFormula}
  init := {I | @Sentence.Realize L M I spec.axiomFormula ∧
    @Sentence.Realize L M I spec.initFormula}
  step I I' :=
    @Sentence.Realize L M I spec.axiomFormula ∧ @Sentence.Realize L M I' spec.axiomFormula ∧
      @Sentence.Realize (L.sum L) M (@Language.sumStructure L L M I I') spec.transFormula
  init_subset _ h := h.1
  step_left _ _ h := h.1
  step_right _ _ h := h.2.1

/-- Transport a sentence realization along a bijection `e : M ≃ N` using `e.inducedStructure`. -/
private theorem realize_inducedStructure_iff {M : Type w} {N : Type w'}
    (e : M ≃ N) (I : L.Structure M) (φ : L.Sentence) :
    @Sentence.Realize L N (@Equiv.inducedStructure L M N I e) φ ↔
      @Sentence.Realize L M I φ := by
  let _ : L.Structure M := I
  let _ : L.Structure N := e.inducedStructure
  exact (@StrongHomClass.realize_sentence L M N I e.inducedStructure
    (M ≃[L] N) _ _ e.inducedStructureEquiv φ).symm

/-- Transport a two-copy sentence realization along a bijection `e : M ≃ N`. -/
private theorem realize_sum_inducedStructure_iff {M : Type w} {N : Type w'}
    (e : M ≃ N) (I₁ I₂ : L.Structure M) (φ : (L.sum L).Sentence) :
    @Sentence.Realize (L.sum L) N
      (@Language.sumStructure L L N (@Equiv.inducedStructure L M N I₁ e)
        (@Equiv.inducedStructure L M N I₂ e)) φ ↔
      @Sentence.Realize (L.sum L) M (@Language.sumStructure L L M I₁ I₂) φ := by
  have heq :
      @Language.sumStructure L L N (@Equiv.inducedStructure L M N I₁ e)
        (@Equiv.inducedStructure L M N I₂ e) =
      @Equiv.inducedStructure (L.sum L) M N (@Language.sumStructure L L M I₁ I₂) e := by
    refine Structure.ext ?_ ?_
    · funext n f x
      cases f <;> rfl
    · funext n r x
      cases r <;> rfl
  rw [heq]
  exact realize_inducedStructure_iff (L := L.sum L) e (@Language.sumStructure L L M I₁ I₂) φ

private theorem realize_cast_interp {U : Type w} {D : Set U} {s : FOState L U}
    (hdom : s.dom = D) (φ : L.Sentence) :
    @Sentence.Realize L D (hdom ▸ s.interp) φ ↔ s.Satisfies φ := by
  rcases s with ⟨Ds, hDs, Is⟩
  dsimp only at hdom
  subst hdom
  rfl

private theorem realize_sum_cast_interp {U : Type w} {D : Set U} {s s' : FOState L U}
    (hdom : s.dom = D) (hdom' : s'.dom = D) (φ : (L.sum L).Sentence) :
    @Sentence.Realize (L.sum L) D
      (@Language.sumStructure L L D (hdom ▸ s.interp) (hdom' ▸ s'.interp)) φ ↔
      s.SatisfiesTwo s' φ := by
  rcases s with ⟨Ds, hDs, Is⟩
  rcases s' with ⟨Ds', hDs', Is'⟩
  dsimp only at hdom hdom'
  subst hdom
  subst hdom'
  exact (FOState.satisfiesTwo_mk_iff hDs Is Is' φ).symm

/-- Footnote 1 (`main.tex:305-308`) universe-independence: for any infinite ambient universe `U`
(such as `ℕ`), safety of `finTS spec U` is equivalent to safety of `typeTS spec M` across all
finite nonempty types `M : Type w'`. -/
theorem isSafe_finTS_iff_all_finite_types {spec : FOSpec L} {φ : L.Sentence}
    (U : Type w) [Infinite U] :
    (spec.finTS U).IsSafe (spec.safetyProp U φ) ↔
      ∀ (M : Type w') [Finite M] [Nonempty M],
        (spec.typeTS M).IsSafe {I | @Sentence.Realize L M I φ} := by
  constructor
  · intro hsafe M hfin hne I hreach
    have : Fintype M := Fintype.ofFinite M
    let emb : ℕ ↪ U := Infinite.natEmbedding U
    let eM : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
    let f : M ↪ U := eM.toEmbedding.trans (Fin.valEmbedding.trans emb)
    let D : Set U := Set.range f
    have hDne : D.Nonempty := ⟨f (Classical.arbitrary M), ⟨_, rfl⟩⟩
    have hDfin : D.Finite := Set.finite_range f
    let e : M ≃ D := Equiv.ofInjective f f.injective
    rcases hreach with ⟨t, tr, ⟨hinit, htr⟩, hlast⟩
    let tr' : Fin (t + 1) → FOState L U :=
      fun i ↦ ⟨D, hDne, @Equiv.inducedStructure L M D (tr i) e⟩
    have htrace : (spec.finTS U).IsTrace t tr' := by
      refine ⟨⟨hDfin, ?_, ?_⟩, fun i ↦ ?_⟩
      · exact (realize_inducedStructure_iff e (tr 0) spec.axiomFormula).2 hinit.1
      · exact (realize_inducedStructure_iff e (tr 0) spec.initFormula).2 hinit.2
      · have hs := htr i
        refine ⟨hDfin,
          (realize_inducedStructure_iff e _ spec.axiomFormula).2 hs.1,
          (realize_inducedStructure_iff e _ spec.axiomFormula).2 hs.2.1, ?_⟩
        rw [FOState.satisfiesTwo_mk_iff]
        exact (realize_sum_inducedStructure_iff e _ _ spec.transFormula).2 hs.2.2
    have hsafeI := hsafe (tr' (Fin.last t)) ⟨t, tr', htrace, rfl⟩
    have hsat : @Sentence.Realize L D (@Equiv.inducedStructure L M D I e) φ := by
      have h2 := hsafeI.2
      dsimp only [tr'] at h2
      rw [hlast] at h2
      exact h2
    exact (realize_inducedStructure_iff e I φ).1 hsat
  · intro hall s hreach
    have hsStates := (spec.finTS U).reachable_mem_states hreach
    refine ⟨hsStates.2, ?_⟩
    rw [reachable_finTS_iff_domainTS] at hreach
    rcases hreach with ⟨hfin, t, tr, ⟨hinit, htr⟩, hlast⟩
    have : Fintype s.dom := hfin.fintype
    have : Nonempty s.dom := s.dom_nonempty.to_subtype
    let eU : s.dom ≃ ULift.{w'} (Fin (Fintype.card s.dom)) :=
      (Fintype.equivFin s.dom).trans Equiv.ulift.symm
    let M := ULift.{w'} (Fin (Fintype.card s.dom))
    have hdom_all : ∀ i : Fin (t + 1), (tr i).dom = s.dom := by
      intro i
      induction i using Fin.induction with
      | zero => exact hinit.1
      | succ j _ => exact (htr j).2.1
    let trM : Fin (t + 1) → L.Structure M :=
      fun i ↦ @Equiv.inducedStructure L s.dom M (hdom_all i ▸ (tr i).interp) eU
    have htraceM : (spec.typeTS M).IsTrace t trM := by
      refine ⟨⟨?_, ?_⟩, fun i ↦ ?_⟩
      · rw [realize_inducedStructure_iff, realize_cast_interp]
        exact hinit.2.1
      · rw [realize_inducedStructure_iff, realize_cast_interp]
        exact hinit.2.2
      · have hs := htr i
        refine ⟨?_, ?_, ?_⟩
        · rw [realize_inducedStructure_iff, realize_cast_interp]
          exact hs.2.2.1
        · rw [realize_inducedStructure_iff, realize_cast_interp]
          exact hs.2.2.2.1
        · rw [realize_sum_inducedStructure_iff, realize_sum_cast_interp]
          exact hs.2.2.2.2
    have hsafeM : @Sentence.Realize L M (trM (Fin.last t)) φ :=
      hall M (trM (Fin.last t)) ⟨t, trM, htraceM, rfl⟩
    rw [realize_inducedStructure_iff, realize_cast_interp] at hsafeM
    simpa only [hlast] using hsafeM

end FOSpec

end Papers.arxiv_2408_10685
