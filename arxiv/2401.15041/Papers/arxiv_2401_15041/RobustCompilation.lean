module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Künnemann, Marco Patrignani, Ethan
   Cecchetti, "Computationally Bounded Robust Compilation and Universally Composable Security",
   arXiv:2401.15041v1, https://arxiv.org/abs/2401.15041, DOI:
   https://doi.org/10.1109/CSF61375.2024.00024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic

/-!
# General Predicate-Robust Compilation, Emulation Sets, and Hyperproperty Preservation

Formalizes the abstract robust-compilation framework of Sections 2.2, 4, and 5 of Künnemann,
Patrignani, and Cecchetti, *Computationally Bounded Robust Compilation and Universally Composable
Security* (`arXiv:2401.15041v1`), including `RHC`, `PRHC`, `PRHP`, `Hyp_{≡,Q}`, `HypCls_{≡,Q}`,
`Emul_{≡,Q,Q'}`, Proposition 1, Lemmas 1, 3, and 4, and Theorem 3 (`thm:predrhc-is-predrhpx`),
valid for any reflexive and transitive relation (preorder) `R` without requiring symmetry.

## Main definitions

* `Papers.arxiv_2401_15041.TraceSemantics`: language linking and trace semantics (`⋈`, `⇝`,
  and `Behav`).
* `Papers.arxiv_2401_15041.RHC`: Definition 4 (`def:rhc`), Robust Hyperproperty-Preserving
  Compilation.
* `Papers.arxiv_2401_15041.PRHC`: Definition 7 (`def:pred-rhc`), Predicate-Robust
  Hyperproperty-Preserving Compilation.
* `Papers.arxiv_2401_15041.PRHP`: Definition 8 (`def:pred-rhpx`), Predicate-Robust
  Hyperproperty Preservation.
* `Papers.arxiv_2401_15041.hypEq`, `Papers.arxiv_2401_15041.hypEqCls`: `Hyp_{≡,Q}(F)` and
  `HypCls_{≡,Q}` (`main.tex:854-860`).
* `Papers.arxiv_2401_15041.emulSet`: emulation set `Emul_{≡,Q,Q'}(P)` (`main.tex:1011-1016`).

## Main results

* `Papers.arxiv_2401_15041.prhc_eq_true_iff_rhc`: Proposition 1 (`main.tex:799-807`),
  `PRHC (=, True, True) ↔ RHC`.
* `Papers.arxiv_2401_15041.rhc_iff_prhp_univ`: `RHC ↔ PRHP Set.univ True True`
  (`main.tex:634-641`).
* `Papers.arxiv_2401_15041.prhc_iff_forall_mem_emulSet`: Lemma 1 (`lem:emul-is-rhc`,
  `main.tex:1023-1025`).
* `Papers.arxiv_2401_15041.prhp_hypEqCls_iff_emulSet_subset`: Lemma 3 (`lem:emul-is-rhp`,
  `main.tex:1051-1058`).
* `Papers.arxiv_2401_15041.mem_emulSet_iff_emulSet_subset`: Lemma 4
  (`lem:emul-in-eq-contain`, `main.tex:1061-1067`), requiring only reflexivity and transitivity.
* `Papers.arxiv_2401_15041.prhc_iff_prhp_hypEqCls`: Theorem 3 (`thm:predrhc-is-predrhpx`,
  `main.tex:866-874`).
* `Papers.arxiv_2401_15041.prhc_subset_iff_prhp_hypEqCls`: non-symmetric behavioral-refinement
  specialization (`main.tex:992-994`).
-/

public section

namespace Papers.arxiv_2401_15041

/-- A language equipped with linking `link : Ctx → Prog → Whole` (`A ⋈ P`) and a robust trace
semantics `sem : Set (Whole × Trace)` (`(W, t) ∈ sem`, i.e., `W ⇝ t`), as in Section 2.2
(`main.tex:468-472`). -/
@[ext]
structure TraceSemantics (Prog Ctx Whole Trace : Type*) where
  /-- Linking a context `A` with a partial program `P` yields a whole program `A ⋈ P`. -/
  link : Ctx → Prog → Whole
  /-- Trace semantics relation `W ⇝ t`: `(W, t) ∈ sem` means whole program `W` can produce `t`. -/
  sem : Set (Whole × Trace)

namespace TraceSemantics

/-- The behavior `Behav(W) = { t | W ⇝ t }` of a whole program `W` (`main.tex:509`). -/
def behav {Prog Ctx Whole Trace : Type*} (L : TraceSemantics Prog Ctx Whole Trace) (W : Whole) :
    Set Trace :=
  { t | (W, t) ∈ L.sem }

/-- Membership in `L.behav W` is equivalent to `(W, t) ∈ L.sem`. -/
@[simp]
theorem mem_behav {Prog Ctx Whole Trace : Type*} (L : TraceSemantics Prog Ctx Whole Trace)
    {W : Whole} {t : Trace} :
    t ∈ L.behav W ↔ (W, t) ∈ L.sem := by rfl

end TraceSemantics

section GeneralRC

variable {SrcProg SrcCtx SrcWhole TrgProg TrgCtx TrgWhole Trace : Type*}

/-- **Definition 4** (`def:rhc`, `main.tex:481-486`): Robust Hyperproperty-Preserving Compiler
(`⊢ ⟦·⟧ : RHC`). Every trace of a compiled program `⟦P⟧` in a target context `A_T` is matched by
the traces of `P` in some source context `A_S`. -/
def RHC (L_S : TraceSemantics SrcProg SrcCtx SrcWhole Trace)
    (L_T : TraceSemantics TrgProg TrgCtx TrgWhole Trace)
    (comp : SrcProg → TrgProg) : Prop :=
  ∀ P A_T, ∃ A_S, ∀ t,
    (L_T.link A_T (comp P), t) ∈ L_T.sem ↔ (L_S.link A_S P, t) ∈ L_S.sem

/-- `RHC` rephrased via equality of program behaviors (`main.tex:804`). -/
theorem rhc_iff_behav_eq (L_S : TraceSemantics SrcProg SrcCtx SrcWhole Trace)
    (L_T : TraceSemantics TrgProg TrgCtx TrgWhole Trace)
    (comp : SrcProg → TrgProg) :
    RHC L_S L_T comp ↔
      ∀ P A_T, ∃ A_S, L_T.behav (L_T.link A_T (comp P)) = L_S.behav (L_S.link A_S P) := by
  simp only [RHC, Set.ext_iff, L_T.mem_behav, L_S.mem_behav]

/-- **Definition 7** (`def:pred-rhc`, `main.tex:781-790`): Predicate-Robust
Hyperproperty-Preserving Compiler (`⊢ ⟦·⟧ : PRHC(≡, Q_T, Q_S)`). -/
def PRHC (L_S : TraceSemantics SrcProg SrcCtx SrcWhole Trace)
    (L_T : TraceSemantics TrgProg TrgCtx TrgWhole Trace)
    (R : Set Trace → Set Trace → Prop)
    (Q_T : TrgWhole → Prop) (Q_S : SrcWhole → Prop)
    (comp : SrcProg → TrgProg) : Prop :=
  ∀ P A_T, Q_T (L_T.link A_T (comp P)) →
    ∃ A_S, Q_S (L_S.link A_S P) ∧
      R (L_T.behav (L_T.link A_T (comp P))) (L_S.behav (L_S.link A_S P))

/-- Semantic characterization of `PRHC`. -/
theorem prhc_iff (L_S : TraceSemantics SrcProg SrcCtx SrcWhole Trace)
    (L_T : TraceSemantics TrgProg TrgCtx TrgWhole Trace)
    (R : Set Trace → Set Trace → Prop)
    (Q_T : TrgWhole → Prop) (Q_S : SrcWhole → Prop)
    (comp : SrcProg → TrgProg) :
    PRHC L_S L_T R Q_T Q_S comp ↔
      ∀ P A_T, Q_T (L_T.link A_T (comp P)) →
        ∃ A_S, Q_S (L_S.link A_S P) ∧
          R (L_T.behav (L_T.link A_T (comp P))) (L_S.behav (L_S.link A_S P)) := by rfl

/-- **Definition 8** (`def:pred-rhpx`, `main.tex:825-833`): Predicate-Robust Hyperproperty
Preservation (`⊢ ⟦·⟧ : PRHP(X, Q_T, Q_S)`). -/
def PRHP (L_S : TraceSemantics SrcProg SrcCtx SrcWhole Trace)
    (L_T : TraceSemantics TrgProg TrgCtx TrgWhole Trace)
    (X : Set (Set (Set Trace)))
    (Q_T : TrgWhole → Prop) (Q_S : SrcWhole → Prop)
    (comp : SrcProg → TrgProg) : Prop :=
  ∀ H ∈ X, ∀ P,
    (∀ A_S, Q_S (L_S.link A_S P) → L_S.behav (L_S.link A_S P) ∈ H) →
    (∀ A_T, Q_T (L_T.link A_T (comp P)) → L_T.behav (L_T.link A_T (comp P)) ∈ H)

/-- Semantic characterization of `PRHP`. -/
theorem prhp_iff (L_S : TraceSemantics SrcProg SrcCtx SrcWhole Trace)
    (L_T : TraceSemantics TrgProg TrgCtx TrgWhole Trace)
    (X : Set (Set (Set Trace)))
    (Q_T : TrgWhole → Prop) (Q_S : SrcWhole → Prop)
    (comp : SrcProg → TrgProg) :
    PRHP L_S L_T X Q_T Q_S comp ↔
      ∀ H ∈ X, ∀ P,
        (∀ A_S, Q_S (L_S.link A_S P) → L_S.behav (L_S.link A_S P) ∈ H) →
        (∀ A_T, Q_T (L_T.link A_T (comp P)) → L_T.behav (L_T.link A_T (comp P)) ∈ H) := by rfl

/-- The hyperproperty `Hyp_{≡,Q}(F)` (`main.tex:854-858`): sets of traces related by `R` to the
behavior of `S ⋈ F` for some source context `S` satisfying `Q_S (S ⋈ F)`. -/
def hypEq (L_S : TraceSemantics SrcProg SrcCtx SrcWhole Trace)
    (R : Set Trace → Set Trace → Prop) (Q_S : SrcWhole → Prop)
    (F : SrcProg) : Set (Set Trace) :=
  { T | ∃ S, Q_S (L_S.link S F) ∧ R T (L_S.behav (L_S.link S F)) }

/-- Membership characterization for `hypEq`. -/
theorem mem_hypEq_iff (L_S : TraceSemantics SrcProg SrcCtx SrcWhole Trace)
    (R : Set Trace → Set Trace → Prop) (Q_S : SrcWhole → Prop)
    {F : SrcProg} {T : Set Trace} :
    T ∈ hypEq L_S R Q_S F ↔ ∃ S, Q_S (L_S.link S F) ∧ R T (L_S.behav (L_S.link S F)) := by rfl

/-- The class of hyperproperties `HypCls_{≡,Q}` (`main.tex:860`): all hyperproperties of the form
`Hyp_{≡,Q}(F)` for some source program `F`. -/
def hypEqCls (L_S : TraceSemantics SrcProg SrcCtx SrcWhole Trace)
    (R : Set Trace → Set Trace → Prop) (Q_S : SrcWhole → Prop) :
    Set (Set (Set Trace)) :=
  { H | ∃ F, H = hypEq L_S R Q_S F }

/-- Membership characterization for `hypEqCls`. -/
theorem mem_hypEqCls_iff (L_S : TraceSemantics SrcProg SrcCtx SrcWhole Trace)
    (R : Set Trace → Set Trace → Prop) (Q_S : SrcWhole → Prop)
    {H : Set (Set Trace)} :
    H ∈ hypEqCls L_S R Q_S ↔ ∃ F, H = hypEq L_S R Q_S F := by rfl

/-- The emulation set `Emul_{≡,Q₁,Q₂}(P)` (`main.tex:1011-1016`): the set of functionalities `F`
in language `L₂` securely emulated by program `P` in language `L₁` up to relation `R` with
whole-program predicates `Q₁` and `Q₂`. -/
def emulSet {Prog₁ Ctx₁ Whole₁ Prog₂ Ctx₂ Whole₂ : Type*}
    (L₁ : TraceSemantics Prog₁ Ctx₁ Whole₁ Trace)
    (L₂ : TraceSemantics Prog₂ Ctx₂ Whole₂ Trace)
    (R : Set Trace → Set Trace → Prop)
    (Q₁ : Whole₁ → Prop) (Q₂ : Whole₂ → Prop)
    (P : Prog₁) : Set Prog₂ :=
  { F | ∀ A, Q₁ (L₁.link A P) →
    ∃ S, Q₂ (L₂.link S F) ∧ R (L₁.behav (L₁.link A P)) (L₂.behav (L₂.link S F)) }

/-- Membership characterization for `emulSet`. -/
theorem mem_emulSet_iff {Prog₁ Ctx₁ Whole₁ Prog₂ Ctx₂ Whole₂ : Type*}
    (L₁ : TraceSemantics Prog₁ Ctx₁ Whole₁ Trace)
    (L₂ : TraceSemantics Prog₂ Ctx₂ Whole₂ Trace)
    (R : Set Trace → Set Trace → Prop)
    (Q₁ : Whole₁ → Prop) (Q₂ : Whole₂ → Prop)
    {P : Prog₁} {F : Prog₂} :
    F ∈ emulSet L₁ L₂ R Q₁ Q₂ P ↔
      ∀ A, Q₁ (L₁.link A P) →
        ∃ S, Q₂ (L₂.link S F) ∧ R (L₁.behav (L₁.link A P)) (L₂.behav (L₂.link S F)) :=
  Iff.rfl

/-- **Proposition 1** (`main.tex:799-807`): `PRHC(=, True, True)` expresses `RHC`. -/
theorem prhc_eq_true_iff_rhc (L_S : TraceSemantics SrcProg SrcCtx SrcWhole Trace)
    (L_T : TraceSemantics TrgProg TrgCtx TrgWhole Trace)
    (comp : SrcProg → TrgProg) :
    PRHC L_S L_T Eq (fun _ ↦ True) (fun _ ↦ True) comp ↔ RHC L_S L_T comp := by
  rw [rhc_iff_behav_eq L_S L_T comp]
  simp only [PRHC, true_implies, true_and]

/-- **Lemma 1** (`lem:emul-is-rhc`, `main.tex:1023-1025`): A compiler satisfies
`PRHC(≡, Q_T, Q_S)` if and only if every source program `P` belongs to the emulation set of
`comp P`. -/
theorem prhc_iff_forall_mem_emulSet (L_S : TraceSemantics SrcProg SrcCtx SrcWhole Trace)
    (L_T : TraceSemantics TrgProg TrgCtx TrgWhole Trace)
    (R : Set Trace → Set Trace → Prop)
    (Q_T : TrgWhole → Prop) (Q_S : SrcWhole → Prop)
    (comp : SrcProg → TrgProg) :
    PRHC L_S L_T R Q_T Q_S comp ↔ ∀ P, P ∈ emulSet L_T L_S R Q_T Q_S (comp P) := by rfl

/-- Key equivalence (`main.tex:1044-1049`): every `Q₁`-admissible context around `P` yields a
behavior in `Hyp_{≡,Q₂}(F)` if and only if `F ∈ Emul_{≡,Q₁,Q₂}(P)`. -/
theorem forall_behav_mem_hypEq_iff_mem_emulSet {Prog₁ Ctx₁ Whole₁ Prog₂ Ctx₂ Whole₂ : Type*}
    (L₁ : TraceSemantics Prog₁ Ctx₁ Whole₁ Trace)
    (L₂ : TraceSemantics Prog₂ Ctx₂ Whole₂ Trace)
    (R : Set Trace → Set Trace → Prop)
    (Q₁ : Whole₁ → Prop) (Q₂ : Whole₂ → Prop)
    (P : Prog₁) (F : Prog₂) :
    (∀ A, Q₁ (L₁.link A P) → L₁.behav (L₁.link A P) ∈ hypEq L₂ R Q₂ F) ↔
      F ∈ emulSet L₁ L₂ R Q₁ Q₂ P :=
  Iff.rfl

/-- **Lemma 3** (`lem:emul-is-rhp`, `main.tex:1051-1058`): A compiler satisfies
`PRHP(HypCls_{≡,Q_S}, Q_T, Q_S)` if and only if compilation preserves emulation sets. -/
theorem prhp_hypEqCls_iff_emulSet_subset (L_S : TraceSemantics SrcProg SrcCtx SrcWhole Trace)
    (L_T : TraceSemantics TrgProg TrgCtx TrgWhole Trace)
    (R : Set Trace → Set Trace → Prop)
    (Q_T : TrgWhole → Prop) (Q_S : SrcWhole → Prop)
    (comp : SrcProg → TrgProg) :
    PRHP L_S L_T (hypEqCls L_S R Q_S) Q_T Q_S comp ↔
      ∀ P, emulSet L_S L_S R Q_S Q_S P ⊆ emulSet L_T L_S R Q_T Q_S (comp P) := by
  constructor
  · intro h P F hF
    rw [← forall_behav_mem_hypEq_iff_mem_emulSet] at hF ⊢
    exact h (hypEq L_S R Q_S F) ⟨F, rfl⟩ P hF
  · intro h H hH P hsrc
    obtain ⟨F, rfl⟩ := hH
    rw [forall_behav_mem_hypEq_iff_mem_emulSet] at hsrc ⊢
    exact h P hsrc

/-- **Lemma 4** (`lem:emul-in-eq-contain`, `main.tex:1061-1067`): For any reflexive and transitive
relation `R` (symmetry is not required), `F ∈ Emul_{≡,Q_T,Q_S}(P_T)` if and only if
`Emul_{≡,Q_S,Q_S}(F) ⊆ Emul_{≡,Q_T,Q_S}(P_T)`. -/
theorem mem_emulSet_iff_emulSet_subset (L_S : TraceSemantics SrcProg SrcCtx SrcWhole Trace)
    (L_T : TraceSemantics TrgProg TrgCtx TrgWhole Trace)
    {R : Set Trace → Set Trace → Prop}
    (hrefl : ∀ T, R T T) (htrans : ∀ ⦃T₁ T₂ T₃⦄, R T₁ T₂ → R T₂ T₃ → R T₁ T₃)
    (Q_T : TrgWhole → Prop) (Q_S : SrcWhole → Prop)
    (F : SrcProg) (P_T : TrgProg) :
    F ∈ emulSet L_T L_S R Q_T Q_S P_T ↔
      emulSet L_S L_S R Q_S Q_S F ⊆ emulSet L_T L_S R Q_T Q_S P_T := by
  constructor
  · intro hmem F' hF' A_T hQT
    obtain ⟨S, hQS, hrel₁⟩ := hmem A_T hQT
    obtain ⟨S', hQS', hrel₂⟩ := hF' S hQS
    exact ⟨S', hQS', htrans hrel₁ hrel₂⟩
  · intro hsub
    have hself : F ∈ emulSet L_S L_S R Q_S Q_S F :=
      fun A_S hQS ↦ ⟨A_S, hQS, hrefl _⟩
    exact hsub hself

/-- **Theorem 3** (`thm:predrhc-is-predrhpx`, `main.tex:866-874`, Figure 1a): For any reflexive
and transitive relation `R` (preorder; symmetry is not required), `PRHC(≡, Q_T, Q_S)` is
equivalent to `PRHP(HypCls_{≡,Q_S}, Q_T, Q_S)`. -/
theorem prhc_iff_prhp_hypEqCls (L_S : TraceSemantics SrcProg SrcCtx SrcWhole Trace)
    (L_T : TraceSemantics TrgProg TrgCtx TrgWhole Trace)
    {R : Set Trace → Set Trace → Prop}
    (hrefl : ∀ T, R T T) (htrans : ∀ ⦃T₁ T₂ T₃⦄, R T₁ T₂ → R T₂ T₃ → R T₁ T₃)
    (Q_T : TrgWhole → Prop) (Q_S : SrcWhole → Prop)
    (comp : SrcProg → TrgProg) :
    PRHC L_S L_T R Q_T Q_S comp ↔
      PRHP L_S L_T (hypEqCls L_S R Q_S) Q_T Q_S comp := by
  rw [prhc_iff_forall_mem_emulSet, prhp_hypEqCls_iff_emulSet_subset]
  exact forall_congr' fun P ↦
    mem_emulSet_iff_emulSet_subset L_S L_T hrefl htrans Q_T Q_S P (comp P)

/-- **Section 3.3 / Section 4** (`main.tex:634-641`, `main.tex:841-842`): `RHC` is equivalent to
robustly preserving all hyperproperties (`PRHP Set.univ True True`). -/
theorem rhc_iff_prhp_univ (L_S : TraceSemantics SrcProg SrcCtx SrcWhole Trace)
    (L_T : TraceSemantics TrgProg TrgCtx TrgWhole Trace)
    (comp : SrcProg → TrgProg) :
    RHC L_S L_T comp ↔ PRHP L_S L_T Set.univ (fun _ ↦ True) (fun _ ↦ True) comp := by
  rw [← prhc_eq_true_iff_rhc]
  constructor
  · intro h H _ P hsrc A_T _
    obtain ⟨A_S, _, heq⟩ := h P A_T trivial
    rw [heq]
    exact hsrc A_S trivial
  · intro h
    rw [prhc_iff_prhp_hypEqCls L_S L_T (fun _ ↦ rfl) (fun _ _ _ h₁ h₂ ↦ h₁.trans h₂)]
    intro H _
    exact h H trivial

/-- **Section 4.1** (`main.tex:992-994`): Instantiating Theorem 3 with behavioral refinement
`(· ⊆ ·)` (a non-symmetric preorder). -/
theorem prhc_subset_iff_prhp_hypEqCls (L_S : TraceSemantics SrcProg SrcCtx SrcWhole Trace)
    (L_T : TraceSemantics TrgProg TrgCtx TrgWhole Trace)
    (Q_T : TrgWhole → Prop) (Q_S : SrcWhole → Prop)
    (comp : SrcProg → TrgProg) :
    PRHC L_S L_T (· ⊆ ·) Q_T Q_S comp ↔
      PRHP L_S L_T (hypEqCls L_S (· ⊆ ·) Q_S) Q_T Q_S comp :=
  prhc_iff_prhp_hypEqCls L_S L_T (fun _ ↦ Set.Subset.rfl)
    (fun _ _ _ h₁ h₂ ↦ h₁.trans h₂) Q_T Q_S comp

/-- Sequential composition of `PRHC` compilers when `R` is transitive (`main.tex:1454`). -/
theorem PRHC.comp {MidProg MidCtx MidWhole : Type*}
    {L₁ : TraceSemantics SrcProg SrcCtx SrcWhole Trace}
    {L₂ : TraceSemantics MidProg MidCtx MidWhole Trace}
    {L₃ : TraceSemantics TrgProg TrgCtx TrgWhole Trace}
    {R : Set Trace → Set Trace → Prop}
    (htrans : ∀ ⦃T₁ T₂ T₃⦄, R T₁ T₂ → R T₂ T₃ → R T₁ T₃)
    {Q₁ : SrcWhole → Prop} {Q₂ : MidWhole → Prop} {Q₃ : TrgWhole → Prop}
    {comp₁ : SrcProg → MidProg} {comp₂ : MidProg → TrgProg}
    (h₁ : PRHC L₁ L₂ R Q₂ Q₁ comp₁) (h₂ : PRHC L₂ L₃ R Q₃ Q₂ comp₂) :
    PRHC L₁ L₃ R Q₃ Q₁ (comp₂ ∘ comp₁) := by
  intro P A₃ hQ₃
  obtain ⟨A₂, hQ₂, hrel₂⟩ := h₂ (comp₁ P) A₃ hQ₃
  obtain ⟨A₁, hQ₁, hrel₁⟩ := h₁ P A₂ hQ₂
  exact ⟨A₁, hQ₁, htrans hrel₂ hrel₁⟩

end GeneralRC

end Papers.arxiv_2401_15041
