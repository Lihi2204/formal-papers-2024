module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim K. Weinstein, Tamara Alshammari,
   Kalle G. Timperi, Mehdi Bennis, Steven M. LaValle, "An Internal Model Principle For Robots",
   arXiv:2406.11237 (v1), https://arxiv.org/abs/2406.11237. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.Automata.MooreCongruence

import Mathlib.Tactic.FinCases

/-!
# General Transition System Congruences, Quotient Descent, and Commutation

This module formalizes Section 2 (*Theory for General Deterministic Transition Systems*) of
Weinstein--Alshammari--Timperi--Bennis--LaValle, *An Internal Model Principle For Robots*
(`arXiv:2406.11237v1`), building directly on `TauCeti.DFAO` and
`PaperLib.Computability.Automata.MooreCongruence`:

- **Minimal sufficient refinement existence & uniqueness (`thm:MSRUnique`)**: bridged directly to
  `TauCeti.DFAO.isMinimalSufficientRefinement_msr`,
  `TauCeti.DFAO.isMinimalSufficientRefinement_unique`, and
  `TauCeti.DFAO.existsUnique_isMinimalSufficientRefinement`.
- **Kernel & closed/invariant predicates (`lemma:Ehclosedinv`, `lem:SuffWD`)**:
  `labelKer_closed_and_invariant` proves that $E_h$ is $h$-closed and $h$ is $E_h$-invariant.
  For `lem:SuffWD`, the source paper writes "$E$ is $h$-closed" ($E_h \subseteq E$) where it means
  "$h$ is $E$-invariant" ($E \subseteq E_h$); `quotientLabel_of_invariant` proves the sharp
  repaired statement (and `Papers/arxiv_2406_11237/Examples.lean` exhibits a concrete counterexample
  for the literal $h$-closed wording).
- **Quotient DTS (`lemma:Quotient`)** and **Pullback (`prop:EpimorphPull`)**:
  `quotient_transition_wellDefined` and `pullback_sufficient_iso`.
- **Universality of the free transition system (`cor:Universality`)**: `free_universal_quotientIso`
  constructs an equivalence relation `E` on `List α` such that `(DFAO.free α).quotient E hE` is
  isomorphic to any strongly connected `DFAO α σ Δ`.
- **Eleven-part equivalence-union & image/preimage lemma (`lemma:Union`)**:
  `union_lemma_all` (with individual lemmas `union_refines`, `union_isSufficient`,
  `union_refines_common`, `common_refines_union`, `union_isClosed`, `ker_le_comap`,
  `pushforwardSetoid`, `pushforward_le`, `pushforward_isSufficient`,
  `comap_isSufficient`, `ker_isSufficient`).
- **Commutation of `msr` with epimorphisms (`thm:Commute`)**: `msr_comap_commute` (proved along
  the epimorphism pushforward argument of `lemma:Union`, matching the paper; in
  `MooreCongruence.lean`, `TauCeti.DFAO.msr_comap` also generalizes to arbitrary homomorphisms),
  plus word-level sufficiency (`lemma:Sufhattau`, `isSufficient_evalFrom`).

## Main declarations

- `Papers.arxiv_2406_11237.free_universal_quotientIso`
- `Papers.arxiv_2406_11237.quotientLabel_of_invariant`
- `Papers.arxiv_2406_11237.pushforwardSetoid`
- `Papers.arxiv_2406_11237.union_lemma_all`
- `Papers.arxiv_2406_11237.msr_comap_commute`

## Source correspondence

Corresponds to `MAth.tex`, Section 2 (L257–L584):
- `MAth.tex:298-303` (`thm:MSRUnique`): `msr_existsUnique`
- `MAth.tex:334-337` (`lemma:Ehclosedinv`): `labelKer_closed_and_invariant`
- `MAth.tex:339-344` (`lem:SuffWD`): `quotientLabel_of_invariant` (repaired from $h$-closed to
  $h$-invariant)
- `MAth.tex:346-353` (`lemma:Quotient`): `quotient_transition_wellDefined`
- `MAth.tex:355-361` (`prop:EpimorphPull`): `pullback_sufficient_iso`
- `MAth.tex:405-410` (`cor:Universality`): `free_universal_quotientIso`
- `MAth.tex:436-482` (`lemma:Union`): `pushforwardSetoid`, `union_lemma_all`
- `MAth.tex:536-541` (`thm:Commute`): `msr_comap_commute`
- `MAth.tex:577-581` (`lemma:Sufhattau`): `isSufficient_evalFrom`

## Formalization Notes

- `MAth.tex:339-344` (`lem:SuffWD`): the source assumes "$E$ is $h$-closed" ($E_h \le E$),
  which does not imply $[s]_E = [s']_E \implies h(s) = h(s')$; the sharp hypothesis is
  "$h$ is $E$-invariant" ($E \le E_h$), proved in `quotientLabel_of_invariant` (counterexample in
  `Examples.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2406_11237

open TauCeti

section GeneralTheory

universe u v w x y z

variable {α : Type u} {σ : Type v} {Δ : Type w}

/-- For every equivalence relation `E` on `σ`, a minimal `M`-sufficient refinement exists and is
unique, realized by `M.msr E`. -/
theorem msr_existsUnique (M : DFAO α σ Δ) (E : Setoid σ) :
    ∃! E' : Setoid σ, M.IsMinimalSufficientRefinement E E' :=
  M.existsUnique_isMinimalSufficientRefinement E

/-- `M.outputKer` is both `M.output`-closed and makes `M.output` invariant. -/
theorem labelKer_closed_and_invariant (M : DFAO α σ Δ) :
    M.IsOutputClosed M.outputKer ∧ M.IsOutputInvariant M.outputKer :=
  M.isOutputClosed_and_isOutputInvariant_outputKer

/-- If `E` makes `M.output` invariant (`E ≤ M.outputKer`, repairing the source requirement of
being output-closed), then `M.output` descends to a well-defined map `Quotient E → Δ` sending
`⟦s⟧ ↦ M.output s`. -/
def quotientLabel_of_invariant (M : DFAO α σ Δ) (E : Setoid σ)
    (hInv : M.IsOutputInvariant E) :
    { q : Quotient E → Δ // ∀ s : σ, q (Quotient.mk E s) = M.output s } :=
  ⟨M.quotientOutput E hInv, fun s ↦ M.quotientOutput_mk E hInv s⟩

/-- For any `M`-sufficient equivalence relation `E`, the quotient machine `M.quotient E hE` has
well-defined transition step `step ⟦s⟧ a = ⟦M.step s a⟧`. -/
theorem quotient_transition_wellDefined (M : DFAO α σ Δ) (E : Setoid σ) (hE : M.IsSufficient E) :
    ∀ (s : σ) (a : α),
      (M.quotient E hE).step (Quotient.mk E s) a = Quotient.mk E (M.step s a) :=
  fun s a ↦ M.quotient_step E hE s a

/-- If `f : DFAO.Hom M₀ M₁` is an epimorphism and `E₁` is `M₁`-sufficient, then `E₁.comap f` is
`M₀`-sufficient and `M₀ / E₁.comap f` is transition-isomorphic to `M₁ / E₁`. -/
noncomputable def pullback_sufficient_iso {σ₀ : Type v} {σ₁ : Type x} {Δ₀ : Type w} {Δ₁ : Type y}
    {M₀ : DFAO α σ₀ Δ₀} {M₁ : DFAO α σ₁ Δ₁} (f : DFAO.Hom M₀ M₁) (hf : f.IsEpimorphism)
    (E₁ : Setoid σ₁) (hE₁ : M₁.IsSufficient E₁) :
    { hSuf : M₀.IsSufficient (E₁.comap f) //
      Nonempty (DFAO.Iso (M₀.quotient (E₁.comap f) hSuf) (M₁.quotient E₁ hE₁)) } :=
  ⟨M₀.isSufficient_comap f hE₁, ⟨M₀.quotientComapIso f hf E₁ hE₁⟩⟩

/-- History evaluation homomorphism from `DFAO.free α` to `M` sending a word `w` to
`M.evalFrom s₀ w`. -/
def historyHom (M : DFAO α σ Δ) (s₀ : σ) : DFAO.Hom (DFAO.free α) M where
  toFun w := M.evalFrom s₀ w
  map_step' w a := by simp

/-- Evaluation of `historyHom`. -/
@[simp]
theorem historyHom_apply (M : DFAO α σ Δ) (s₀ : σ) (w : List α) :
    historyHom M s₀ w = M.evalFrom s₀ w := rfl

/-- When `M` is strongly connected, `historyHom M s₀` is an epimorphism for every `s₀ : σ`. -/
theorem historyHom_epimorphism (M : DFAO α σ Δ) (hconn : M.IsStronglyConnected) (s₀ : σ) :
    (historyHom M s₀).IsEpimorphism :=
  fun s ↦ hconn s₀ s

/-- Every strongly connected `DFAO` `M` is transition-isomorphic to a quotient of the free
system `DFAO.free α`. -/
noncomputable def free_universal_quotientIso (M : DFAO α σ Δ)
    (hconn : M.IsStronglyConnected) :
    Σ E : Setoid (List α), Σ' hE : (DFAO.free α).IsSufficient E,
      DFAO.Iso ((DFAO.free α).quotient E hE) M := by
  let f := historyHom M M.start
  have hf : f.IsEpimorphism := historyHom_epimorphism M hconn M.start
  let E : Setoid (List α) := (⊥ : Setoid σ).comap f
  have hE : (DFAO.free α).IsSufficient E := (DFAO.free α).isSufficient_comap f M.isSufficient_bot
  exact ⟨E, hE, ((DFAO.free α).quotientComapIso f hf ⊥ M.isSufficient_bot).trans M.quotientBotIso⟩

/-- Equivalence relation generated by an indexed family of equivalence relations on `σ`. -/
def unionGeneratedSetoid {ι : Sort*} (E : ι → Setoid σ) : Setoid σ :=
  Relation.EqvGen.setoid fun s s' ↦ ∃ i : ι, E i s s'

/-- Membership in `unionGeneratedSetoid E`. -/
@[simp]
theorem unionGeneratedSetoid_iff {ι : Sort*} (E : ι → Setoid σ) {s s' : σ} :
    unionGeneratedSetoid E s s' ↔ Relation.EqvGen (fun a b ↦ ∃ i : ι, E i a b) s s' :=
  Iff.rfl

/-- Pushforward relation `{(h s, h s') | E s s'}` on `σ₁`. -/
def pushforwardRel {σ₀ : Type v} {σ₁ : Type x} (h : σ₀ → σ₁) (E : Setoid σ₀) :
    σ₁ → σ₁ → Prop :=
  fun y₁ y₂ ↦ ∃ x₁ x₂ : σ₀, h x₁ = y₁ ∧ h x₂ = y₂ ∧ E x₁ x₂

/-- Pushforward of an `h`-closed equivalence relation `E` along a surjection `h : σ₀ → σ₁` is
an equivalence relation on `σ₁`. -/
def pushforwardSetoid {σ₀ : Type v} {σ₁ : Type x} (h : σ₀ → σ₁) (hsurj : Function.Surjective h)
    (E : Setoid σ₀) (hclosed : Setoid.ker h ≤ E) : Setoid σ₁ where
  r := pushforwardRel h E
  iseqv :=
    { refl := fun y ↦ by
        obtain ⟨x, rfl⟩ := hsurj y
        exact ⟨x, x, rfl, rfl, E.refl x⟩
      symm := by
        rintro y₁ y₂ ⟨x₁, x₂, rfl, rfl, hrel⟩
        exact ⟨x₂, x₁, rfl, rfl, E.symm hrel⟩
      trans := by
        rintro y₁ y₂ y₃ ⟨x₁, x₂, rfl, hx₂, h12⟩ ⟨x₂', x₃, hx₂', rfl, h23⟩
        have hker : Setoid.ker h x₂ x₂' := hx₂.trans hx₂'.symm
        exact ⟨x₁, x₃, rfl, rfl, E.trans h12 (E.trans (hclosed hker) h23)⟩ }

/-- Characterization of `pushforwardSetoid`. -/
@[simp]
theorem pushforwardSetoid_iff {σ₀ : Type v} {σ₁ : Type x} (h : σ₀ → σ₁)
    (hsurj : Function.Surjective h) (E : Setoid σ₀) (hclosed : Setoid.ker h ≤ E)
    {y₁ y₂ : σ₁} :
    pushforwardSetoid h hsurj E hclosed y₁ y₂ ↔
      ∃ x₁ x₂ : σ₀, h x₁ = y₁ ∧ h x₂ = y₂ ∧ E x₁ x₂ :=
  Iff.rfl

section UnionLemmaParts

variable {σ₀ : Type v} {σ₁ : Type x} {Δ₀ : Type w} {Δ₁ : Type y}

/-- Each `E i` refines `unionGeneratedSetoid E`. -/
theorem union_refines {m : ℕ} (E : Fin m → Setoid σ₀) (i : Fin m) :
    E i ≤ unionGeneratedSetoid E :=
  fun _ _ h ↦ Relation.EqvGen.rel _ _ ⟨i, h⟩

/-- If every `E i` is `M₀`-sufficient, then so is `unionGeneratedSetoid E`. -/
theorem union_isSufficient (M₀ : DFAO α σ₀ Δ₀) {m : ℕ} (E : Fin m → Setoid σ₀)
    (hE : ∀ i : Fin m, M₀.IsSufficient (E i)) :
    M₀.IsSufficient (unionGeneratedSetoid E) :=
  M₀.isSufficient_iSup_eqvGen E hE

/-- If every `E i` refines `E'`, then `unionGeneratedSetoid E` refines `E'`. -/
theorem union_refines_common {m : ℕ} (E : Fin m → Setoid σ₀) (E' : Setoid σ₀)
    (h : ∀ i : Fin m, E i ≤ E') :
    unionGeneratedSetoid E ≤ E' := by
  intro s s' hrel
  induction hrel with
  | rel x y hxy =>
    obtain ⟨i, hi⟩ := hxy
    exact h i hi
  | refl x => exact E'.refl x
  | symm x y _ ih => exact E'.symm ih
  | trans x y z _ _ ih₁ ih₂ => exact E'.trans ih₁ ih₂

/-- If `m > 0` and `E'` refines all `E i`, then `E'` refines `unionGeneratedSetoid E`. -/
theorem common_refines_union {m : ℕ} (hm : 0 < m) (E : Fin m → Setoid σ₀) (E' : Setoid σ₀)
    (h : ∀ i : Fin m, E' ≤ E i) :
    E' ≤ unionGeneratedSetoid E :=
  (h ⟨0, hm⟩).trans (union_refines E ⟨0, hm⟩)

/-- If every `E i` is `f`-closed (`Setoid.ker f ≤ E i`) and `0 < m`, then `unionGeneratedSetoid E`
is `f`-closed. -/
theorem union_isClosed {m : ℕ} (hm : 0 < m) (f : σ₀ → σ₁) (E : Fin m → Setoid σ₀)
    (h : ∀ i : Fin m, Setoid.ker f ≤ E i) :
    Setoid.ker f ≤ unionGeneratedSetoid E :=
  common_refines_union hm E (Setoid.ker f) h

/-- `Setoid.ker f` refines `E₁.comap f`. -/
theorem ker_le_comap (f : σ₀ → σ₁) (E₁ : Setoid σ₁) :
    Setoid.ker f ≤ E₁.comap f := by
  intro x y h
  change f x = f y at h
  change E₁ (f x) (f y)
  rw [h]

/-- If `h` is surjective, `E` is `h`-closed, and `E ≤ E₁.comap h`, then
`pushforwardSetoid h hsurj E hclosed ≤ E₁`. -/
theorem pushforward_le (h : σ₀ → σ₁) (hsurj : Function.Surjective h) (E : Setoid σ₀)
    (hclosed : Setoid.ker h ≤ E) (E₁ : Setoid σ₁) (hle : E ≤ E₁.comap h) :
    pushforwardSetoid h hsurj E hclosed ≤ E₁ := by
  rintro y₁ y₂ ⟨x₁, x₂, rfl, rfl, hrel⟩
  exact hle hrel

/-- If `f : DFAO.Hom M₀ M₁` is an epimorphism and `E` is `M₀`-sufficient and `f`-closed, then
`pushforwardSetoid f hf E hclosed` is `M₁`-sufficient. -/
theorem pushforward_isSufficient {M₀ : DFAO α σ₀ Δ₀} {M₁ : DFAO α σ₁ Δ₁}
    (f : DFAO.Hom M₀ M₁) (hf : f.IsEpimorphism) (E : Setoid σ₀)
    (hSuf : M₀.IsSufficient E) (hclosed : Setoid.ker f ≤ E) :
    M₁.IsSufficient (pushforwardSetoid f hf E hclosed) := by
  rintro y₁ y₂ ⟨x₁, x₂, rfl, rfl, hrel⟩ a
  exact ⟨M₀.step x₁ a, M₀.step x₂ a, f.map_step x₁ a, f.map_step x₂ a, hSuf hrel a⟩

/-- If `f : DFAO.Hom M₀ M₁` is a homomorphism and `E₁` is `M₁`-sufficient, then `E₁.comap f` is
`M₀`-sufficient. -/
theorem comap_isSufficient {M₀ : DFAO α σ₀ Δ₀} {M₁ : DFAO α σ₁ Δ₁}
    (f : DFAO.Hom M₀ M₁) (E₁ : Setoid σ₁) (hE₁ : M₁.IsSufficient E₁) :
    M₀.IsSufficient (E₁.comap f) :=
  M₀.isSufficient_comap f hE₁

/-- If `f : DFAO.Hom M₀ M₁` is a homomorphism, then `Setoid.ker f` is `M₀`-sufficient. -/
theorem ker_isSufficient {M₀ : DFAO α σ₀ Δ₀} {M₁ : DFAO α σ₁ Δ₁} (f : DFAO.Hom M₀ M₁) :
    M₀.IsSufficient (Setoid.ker f) :=
  M₀.isSufficient_ker f

/-- Combined bundle of all equivalence-union, pullback, and pushforward properties for a nonempty
finite family `E : Fin m → Setoid σ₀` (`0 < m`) and a homomorphism `f : DFAO.Hom M₀ M₁`. -/
theorem union_lemma_all {M₀ : DFAO α σ₀ Δ₀} {M₁ : DFAO α σ₁ Δ₁}
    (f : DFAO.Hom M₀ M₁) {m : ℕ} (hm : 0 < m)
    (E : Fin m → Setoid σ₀) (E₀ : Setoid σ₀) (E₁ : Setoid σ₁) :
    (∀ i : Fin m, E i ≤ unionGeneratedSetoid E) ∧
    ((∀ i : Fin m, M₀.IsSufficient (E i)) → M₀.IsSufficient (unionGeneratedSetoid E)) ∧
    ((∀ i : Fin m, E i ≤ E₀) → unionGeneratedSetoid E ≤ E₀) ∧
    ((∀ i : Fin m, E₀ ≤ E i) → E₀ ≤ unionGeneratedSetoid E) ∧
    ((∀ i : Fin m, Setoid.ker f ≤ E i) → Setoid.ker f ≤ unionGeneratedSetoid E) ∧
    (Setoid.ker f ≤ E₁.comap f) ∧
    (∀ (hf : f.IsEpimorphism) (hclosed : Setoid.ker f ≤ E₀),
      (E₀ ≤ E₁.comap f → pushforwardSetoid f hf E₀ hclosed ≤ E₁) ∧
      (M₀.IsSufficient E₀ → M₁.IsSufficient (pushforwardSetoid f hf E₀ hclosed))) ∧
    (M₁.IsSufficient E₁ → M₀.IsSufficient (E₁.comap f)) ∧
    M₀.IsSufficient (Setoid.ker f) := by
  refine ⟨fun i ↦ union_refines E i, fun h ↦ union_isSufficient M₀ E h,
    fun h ↦ union_refines_common E E₀ h, fun h ↦ common_refines_union hm E E₀ h,
    fun h ↦ union_isClosed hm f E h, ker_le_comap f E₁, ?_,
    fun h ↦ comap_isSufficient f E₁ h, ker_isSufficient f⟩
  intro hf hclosed
  exact ⟨fun hle ↦ pushforward_le f hf E₀ hclosed E₁ hle,
    fun hSuf ↦ pushforward_isSufficient f hf E₀ hSuf hclosed⟩

end UnionLemmaParts

/-- Commutation of minimal sufficient refinements with epimorphisms: for any epimorphism
`f : DFAO.Hom M₀ M₁` and equivalence relation `E₁` on `σ₁`,
`M₀.msr (E₁.comap f) = (M₁.msr E₁).comap f`. -/
theorem msr_comap_commute {σ₀ : Type v} {σ₁ : Type x} {Δ₀ : Type w} {Δ₁ : Type y}
    {M₀ : DFAO α σ₀ Δ₀} {M₁ : DFAO α σ₁ Δ₁} (f : DFAO.Hom M₀ M₁) (hf : f.IsEpimorphism)
    (E₁ : Setoid σ₁) :
    M₀.msr (E₁.comap f) = (M₁.msr E₁).comap f := by
  let E₀ : Setoid σ₀ := (M₁.msr E₁).comap f
  have hSuf₀ : M₀.IsSufficient E₀ := comap_isSufficient f (M₁.msr E₁) (M₁.isSufficient_msr E₁)
  have hle₀ : E₀ ≤ E₁.comap f := fun _ _ h ↦ M₁.msr_le E₁ h
  refine (M₀.isMinimalSufficientRefinement_unique (M₀.isMinimalSufficientRefinement_msr _)
    ⟨hSuf₀, hle₀, fun E'₀ hSuf' hle' ↦ ?_⟩)
  let fam : Fin 3 → Setoid σ₀ := fun
    | 0 => E₀
    | 1 => E'₀
    | 2 => Setoid.ker f
  let U : Setoid σ₀ := unionGeneratedSetoid fam
  have hUSuf : M₀.IsSufficient U := by
    refine union_isSufficient M₀ fam fun i ↦ ?_
    fin_cases i
    · exact hSuf₀
    · exact hSuf'
    · exact ker_isSufficient f
  have hUclosed : Setoid.ker f ≤ U := union_refines fam 2
  have hUle : U ≤ E₁.comap f := by
    refine union_refines_common fam (E₁.comap f) fun i ↦ ?_
    fin_cases i
    · exact hle₀
    · exact hle'
    · exact ker_le_comap f E₁
  let E'₁ : Setoid σ₁ := pushforwardSetoid f hf U hUclosed
  have h1Suf : M₁.IsSufficient E'₁ := pushforward_isSufficient f hf U hUSuf hUclosed
  have h1le : E'₁ ≤ E₁ := pushforward_le f hf U hUclosed E₁ hUle
  have h1msr : E'₁ ≤ M₁.msr E₁ := M₁.le_msr_of_isSufficient h1Suf h1le
  intro s s' hs
  have hU : U s s' := union_refines fam 1 hs
  exact h1msr ⟨s, s', rfl, rfl, hU⟩

/-- If `E` is `M`-sufficient, then for every word `w : List α` and states `s, s' : σ`, `E s s'`
implies `E (M.evalFrom s w) (M.evalFrom s' w)`. -/
theorem isSufficient_evalFrom (M : DFAO α σ Δ) {E : Setoid σ} (hE : M.IsSufficient E)
    {s s' : σ} (h : E s s') (w : List α) :
    E (M.evalFrom s w) (M.evalFrom s' w) :=
  hE.evalFrom h w

end GeneralTheory

end Papers.arxiv_2406_11237
