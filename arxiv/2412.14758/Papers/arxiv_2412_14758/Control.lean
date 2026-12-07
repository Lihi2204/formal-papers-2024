module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Semantic Foundations of Reductive Reasoning", arXiv:2412.14758,
   https://arxiv.org/abs/2412.14758. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14758.Operational

/-!
# Control Régimes in Reductive Reasoning

Formalization of control régimes in reductive proof-search (Section 5) from Gheorghiu and Pym,
*"Semantic Foundations of Reductive Reasoning"* (`arXiv:2412.14758`,
`main.tex`). All declarations reside inside
`namespace Papers.arxiv_2412_14758`:

1. **Process-algebra control vs reduction-operator composition**: sequential composition (`;`) is
   realized by reduction-operator composition (`listRedOpSeq` / `seqComposition` on non-closing
   first steps, and unconditionally via `strictSeqComposition`), whereas nondeterministic choice
   (`+`) cannot be realized by any `RedOpComposition Goals 2`.
2. **Substructural multiplicative conjunction splitting and backtracking**: multiplicative
   formulas `MultForm`, ordered resource sequents `MultSequent` (`MultProves`, `tensorSplitOp`,
   `multAxOp`, `multSplitAct`, `opLargeStep_multSplitAct_iff_multProves`,
   `ex_multiplicative_split_choice`), and commutative multiset resource sequents with exchange
   `CommMultSequent` (`CommMultProves`, `commTensorSplitOp`, `commMultAxOp`, `commMultSplitAct`,
   `opLargeStep_commMultSplitAct_iff_commMultProves`, `ex_commMultiplicative_split_choice`)
   matching linear logic and BI.
3. **Hodas–Miller input/output resource management**: deterministic ordered residual-context
   threading `IOProves` / `ioRun` (`O = Γ.drop φ.atomCount`, `ioProves_nil_iff_multProves`) and
   commutative multiset input/output resource threading `CommIOProves` / `commIORun`
   (`O = Γ - φ.atoms`, `commIOProves_zero_iff_commMultProves`, `ex_commIOProves_multiplicative`).

## Main declarations

- **Process-algebra control vs reduction-operator composition**:
  `twoOpAct`, `twoOpAct_zero`, `twoOpAct_one`, `listRedOpSeq_eq_some_iff`,
  `opSmallStep_listRedOpSeq_iff_actionStep_seq`, `seqComposition_realizes_seq`,
  `not_actionStep_seq_of_eq_some_nil`, `strictListRedOpSeq`, `strictSeqComposition`,
  `strictSeqComposition_isValid`, `exists_redOpComposition_seq`,
  `not_exists_redOpComposition_choice`.
- **Multiplicative conjunction splitting and choice sensitivity**:
  `MultForm`, `MultForm.atomCount`, `MultForm.atoms`, `MultSequent`, `MultProves`,
  `MultProves.length_eq_atomCount`, `tensorSplitOp`, `multAxOp`, `multSplitAct`, `MultSplitRule`,
  `multSplitCalculus`, `isOpFaithful_multSplitAct`, `isOpAdequate_multSplitAct`,
  `isOpSound_multSplitAct`, `isOpComplete_multSplitAct`, `opLargeStep_multSplitAct_iff_multProves`,
  `ex_multiplicative_split_choice`, `CommMultSequent`, `CommMultProves`,
  `commMultProves_iff_eq_atoms`, `MultProves.toCommMultProves`, `commTensorSplitOp`,
  `commMultAxOp`, `commMultSplitAct`, `CommMultSplitRule`, `commMultSplitCalculus`,
  `opLargeStep_commMultSplitAct_iff_commMultProves`, `ex_commMultiplicative_split_choice`.
- **Hodas–Miller input/output method**:
  `IOProves`, `ioProves_iff_exists_append`, `IOProves.out_eq_drop`, `IOProves.multProves_take`,
  `IOProves.out_unique`, `ioRun`, `ioRun_eq_some_iff`, `ioRun_eq_none_iff`,
  `ioProves_nil_iff_multProves`, `ioRun_eq_some_nil_iff_multProves`, `ex_ioProves_multiplicative`,
  `CommIOProves`, `commIOProves_iff_exists_add`, `commIOProves_iff_eq_atoms_add`,
  `CommIOProves.out_eq_sub`, `CommIOProves.out_unique`, `commIORun`, `commIORun_eq_some_iff`,
  `commIOProves_zero_iff_commMultProves`, `commIORun_eq_some_zero_iff_commMultProves`,
  `ex_commIOProves_multiplicative`.

## Source correspondence

- `main.tex` (Section 5, line 852 expressive
  comparison of sequential composition `;` vs nondeterministic choice `+`):
  `twoOpAct`, `opSmallStep_listRedOpSeq_iff_actionStep_seq`, `seqComposition_realizes_seq`,
  `strictSeqComposition`, `exists_redOpComposition_seq`, `not_exists_redOpComposition_choice`.
- `main.tex` (Example 20, lines 823–834, multiplicative conjunction splitting):
  `MultForm`, `MultSequent`, `MultProves`, `tensorSplitOp`, `multAxOp`, `multSplitAct`,
  `multSplitCalculus`, `opLargeStep_multSplitAct_iff_multProves`, `ex_multiplicative_split_choice`,
  `CommMultSequent`, `CommMultProves`, `commTensorSplitOp`, `commMultAxOp`, `commMultSplitAct`,
  `commMultSplitCalculus`, `opLargeStep_commMultSplitAct_iff_commMultProves`,
  `ex_commMultiplicative_split_choice`.
- `main.tex` (Example 21, lines 858–873, Hodas–Miller input/output method):
  `IOProves`, `ioProves_iff_exists_append`, `IOProves.out_eq_drop`, `IOProves.out_unique`,
  `ioRun`, `ioRun_eq_some_iff`, `ioProves_nil_iff_multProves`, `ex_ioProves_multiplicative`,
  `CommIOProves`, `commIOProves_iff_exists_add`, `CommIOProves.out_eq_sub`,
  `CommIOProves.out_unique`, `commIORun`, `commIORun_eq_some_iff`,
  `commIOProves_zero_iff_commMultProves`, `ex_commIOProves_multiplicative`.

## Formalization Notes

- Section 5 Examples 20–21 are formalized both for commutative multiset contexts with exchange
  (`CommMultProves`, `CommIOProves`, matching linear logic / multiplicative BI) and for ordered
  list contexts without exchange (`MultProves`, `IOProves`).
-/

public section

universe u v

namespace Papers.arxiv_2412_14758

/-! ### Expressive Power of Process-Algebra Control vs Reduction-Operator Composition -/

section ProcessVsComposition

/-- Binary action family indexing two list-valued reduction operators `ρ₀` and `ρ₁` by `Fin 2`. -/
@[expose]
def twoOpAct {Goals : Type u} (ρ₀ ρ₁ : ListRedOp Goals) : Fin 2 → ListRedOp Goals
  | 0 => ρ₀
  | 1 => ρ₁

/-- Definitional expansion of `twoOpAct`. -/
lemma twoOpAct_def {Goals : Type u} (ρ₀ ρ₁ : ListRedOp Goals) (i : Fin 2) :
    twoOpAct ρ₀ ρ₁ i = match i with | 0 => ρ₀ | 1 => ρ₁ := rfl

/-- Evaluation of `twoOpAct ρ₀ ρ₁` at index `0`. -/
@[simp, grind =]
theorem twoOpAct_zero {Goals : Type u} (ρ₀ ρ₁ : ListRedOp Goals) :
    twoOpAct ρ₀ ρ₁ 0 = ρ₀ := rfl

/-- Evaluation of `twoOpAct ρ₀ ρ₁` at index `1`. -/
@[simp, grind =]
theorem twoOpAct_one {Goals : Type u} (ρ₀ ρ₁ : ListRedOp Goals) :
    twoOpAct ρ₀ ρ₁ 1 = ρ₁ := rfl

/-- Characterization of `listRedOpSeq ρ₀ ρ₁ G = some L` via an intermediate subgoal list `gs` and
elementwise second-stage subgoal lists `gss`. -/
theorem listRedOpSeq_eq_some_iff {Goals : Type u} {ρ₀ ρ₁ : ListRedOp Goals} {G : Goals}
    {L : List Goals} :
    listRedOpSeq ρ₀ ρ₁ G = some L ↔
      ∃ (gs : List Goals) (gss : List (List Goals)),
        ρ₀ G = some gs ∧ listMapOption ρ₁ gs = some gss ∧ L = gss.flatten := by
  rw [listRedOpSeq_def]
  cases h0 : ρ₀ G with
  | none => simp
  | some gs =>
    cases h1 : listMapOption ρ₁ gs with
    | none => simp [h1]
    | some gss =>
      simp only [h1, Option.some.injEq]
      constructor
      · intro hL
        exact ⟨gs, gss, rfl, h1, hL.symm⟩
      · rintro ⟨gs', gss', hgs', hgss', rfl⟩
        cases hgs'
        rw [h1] at hgss'
        cases hgss'
        rfl

/-- Sequential bridge on single goals: whenever `ρ₀ G ≠ some []`, a single small-step application
of `listRedOpSeq ρ₀ ρ₁` from `[G]` to `L` coincides with the compound process-algebra step
`ActionStep (twoOpAct ρ₀ ρ₁) (.seq (.atom 0) (.atom 1)) [G] L`. -/
theorem opSmallStep_listRedOpSeq_iff_actionStep_seq {Goals : Type u}
    (ρ₀ ρ₁ : ListRedOp Goals) {G : Goals} (hG : ρ₀ G ≠ some []) (L : List Goals) :
    OpSmallStep (fun _ : Unit ↦ listRedOpSeq ρ₀ ρ₁) [G] L ↔
      ActionStep (twoOpAct ρ₀ ρ₁) (.seq (.atom 0) (.atom 1)) [G] L := by
  rw [opSmallStep_singleton_iff, actionStep_seq_iff]
  constructor
  · rintro ⟨⟨⟩, hseq⟩
    obtain ⟨gs, gss, h0, h1, rfl⟩ := listRedOpSeq_eq_some_iff.mp hseq
    have hgs_ne : gs ≠ [] := fun hnil ↦ hG (hnil ▸ h0)
    have hforall : List.Forall₂ (fun a b ↦ ∃ _ : Unit, ρ₁ a = some b) gs gss :=
      (listMapOption_eq_some_iff.mp h1).imp (fun _ _ h ↦ ⟨(), h⟩)
    refine ⟨gs, ?_, ?_⟩
    · rw [actionStep_atom_iff, twoOpAct_zero, opSmallStep_singleton_iff]
      exact ⟨(), h0⟩
    · rw [actionStep_atom_iff, twoOpAct_one]
      exact (opSmallStep_iff_exists_forall₂ hgs_ne).mpr ⟨gss, rfl, hforall⟩
  · rintro ⟨S', ha₀, ha₁⟩
    rw [actionStep_atom_iff, twoOpAct_zero, opSmallStep_singleton_iff] at ha₀
    rcases ha₀ with ⟨⟨⟩, h0⟩
    rw [actionStep_atom_iff, twoOpAct_one] at ha₁
    obtain ⟨Ls, rfl, hF⟩ := (opSmallStep_iff_exists_forall₂ ha₁.ne_nil).mp ha₁
    have hmap : listMapOption ρ₁ S' = some Ls :=
      listMapOption_eq_some_iff.mpr (hF.imp (fun _ _ ⟨_, h⟩ ↦ h))
    exact ⟨(), listRedOpSeq_eq_some_iff.mpr ⟨S', Ls, h0, hmap, rfl⟩⟩

/-- Binary sequential tactical `seqComposition` realizes the process-algebra sequential pattern
`.seq (.atom 0) (.atom 1)` on `[G]` whenever `ρ₀ G ≠ some []`. -/
theorem seqComposition_realizes_seq {Goals : Type u}
    (ρ₀ ρ₁ : ListRedOp Goals) {G : Goals} (hG : ρ₀ G ≠ some []) (L : List Goals) :
    (∃ ρ, seqComposition Goals (twoOpAct ρ₀ ρ₁) = some ρ ∧
        OpSmallStep (fun _ : Unit ↦ ρ) [G] L) ↔
      ActionStep (twoOpAct ρ₀ ρ₁) (.seq (.atom 0) (.atom 1)) [G] L := by
  rw [seqComposition_def, twoOpAct_zero, twoOpAct_one]
  refine Iff.trans ?_ (opSmallStep_listRedOpSeq_iff_actionStep_seq ρ₀ ρ₁ hG L)
  constructor
  · rintro ⟨ρ, hρ, hstep⟩
    cases hρ
    exact hstep
  · intro hstep
    exact ⟨listRedOpSeq ρ₀ ρ₁, rfl, hstep⟩

/-- Boundary sharpness for `ρ₀ G ≠ some []`: when `ρ₀ G = some []`, `listRedOpSeq ρ₀ ρ₁` reduces
`[G]` to `[]` in one step whereas `.seq (.atom 0) (.atom 1)` has no transition from `[G]` because
the empty intermediate state `[]` admits no small-step transitions. -/
theorem not_actionStep_seq_of_eq_some_nil {Goals : Type u}
    (ρ₀ ρ₁ : ListRedOp Goals) {G : Goals} (hG : ρ₀ G = some []) :
    OpSmallStep (fun _ : Unit ↦ listRedOpSeq ρ₀ ρ₁) [G] [] ∧
      ∀ L : List Goals, ¬ ActionStep (twoOpAct ρ₀ ρ₁) (.seq (.atom 0) (.atom 1)) [G] L := by
  refine ⟨OpSmallStep.single (ρ := ()) ?_, fun L hact ↦ ?_⟩
  · exact listRedOpSeq_eq_some_iff.mpr ⟨[], [], hG, listMapOption_nil ρ₁, rfl⟩
  · rw [actionStep_seq_iff] at hact
    rcases hact with ⟨S', ha₀, ha₁⟩
    rw [actionStep_atom_iff, twoOpAct_zero, opSmallStep_singleton_iff] at ha₀
    rcases ha₀ with ⟨⟨⟩, h0⟩
    rw [hG] at h0
    cases h0
    rw [actionStep_atom_iff, twoOpAct_one, opSmallStep_nil_iff] at ha₁
    exact ha₁

/-- Nonempty-intermediate sequential operator composition matching two-stage small-step process
execution even when `ρ₀ G = some []`. -/
@[expose]
def strictListRedOpSeq {Goals : Type u} (ρ₀ ρ₁ : ListRedOp Goals) : ListRedOp Goals :=
  fun G ↦
    match ρ₀ G with
    | none => none
    | some [] => none
    | some (_ :: _) => listRedOpSeq ρ₀ ρ₁ G

/-- Definitional expansion of `strictListRedOpSeq`. -/
lemma strictListRedOpSeq_def {Goals : Type u} (ρ₀ ρ₁ : ListRedOp Goals) (G : Goals) :
    strictListRedOpSeq ρ₀ ρ₁ G =
      match ρ₀ G with
      | none => none
      | some [] => none
      | some (_ :: _) => listRedOpSeq ρ₀ ρ₁ G := rfl

/-- Binary reduction-operator composition packaging `strictListRedOpSeq`. -/
@[expose]
def strictSeqComposition (Goals : Type u) : RedOpComposition Goals 2 :=
  fun ρs ↦ some (strictListRedOpSeq (ρs 0) (ρs 1))

/-- Definitional expansion of `strictSeqComposition`. -/
lemma strictSeqComposition_def (Goals : Type u) (ρs : Fin 2 → ListRedOp Goals) :
    strictSeqComposition Goals ρs = some (strictListRedOpSeq (ρs 0) (ρs 1)) := rfl

/-- `strictSeqComposition` preserves reduction-operator validity whenever the procedure set `P` is
closed under `procedureCompose`. -/
theorem strictSeqComposition_isValid {Goals : Type u} {Events : Type v}
    {Achieves : Goals → Events → Prop} {P : Set (Procedure Events)}
    (hP : IsClosedUnderCompose P) :
    RedOpComposition.IsValid Achieves P (strictSeqComposition Goals) := by
  rw [RedOpComposition.isValid_iff]
  intro ρs ρ hvalid hcomp
  rw [strictSeqComposition_def, Option.some.injEq] at hcomp
  subst hcomp
  have hseq := listRedOpSeq_isValid hP (hvalid 0) (hvalid 1)
  rw [ListRedOp.isValid_iff] at hseq ⊢
  intro G subgoals hG es hes
  rw [strictListRedOpSeq_def] at hG
  cases h0 : ρs 0 G with
  | none => simp [h0] at hG
  | some gs =>
    cases gs with
    | nil => simp [h0] at hG
    | cons g gs' =>
      simp only [h0] at hG
      exact hseq G subgoals hG es hes

/-- Positive expressive-power theorem for sequential composition (`;`): there exists a valid binary
reduction-operator composition (`strictSeqComposition Goals`) whose single-step operational
behavior matches `ActionStep (twoOpAct ρ₀ ρ₁) (.seq (.atom 0) (.atom 1))` unconditionally for all
`ρ₀`, `ρ₁`, `G`, and `L`. -/
theorem exists_redOpComposition_seq (Goals : Type u) :
    ∃ comp : RedOpComposition Goals 2,
      ∀ (ρ₀ ρ₁ : ListRedOp Goals) (G : Goals) (L : List Goals),
        (∃ ρ, comp (twoOpAct ρ₀ ρ₁) = some ρ ∧ OpSmallStep (fun _ : Unit ↦ ρ) [G] L) ↔
          ActionStep (twoOpAct ρ₀ ρ₁) (.seq (.atom 0) (.atom 1)) [G] L := by
  refine ⟨strictSeqComposition Goals, fun ρ₀ ρ₁ G L ↦ ?_⟩
  rw [strictSeqComposition_def, twoOpAct_zero, twoOpAct_one]
  have hiff :
      (∃ ρ, some (strictListRedOpSeq ρ₀ ρ₁) = some ρ ∧ OpSmallStep (fun _ : Unit ↦ ρ) [G] L) ↔
        OpSmallStep (fun _ : Unit ↦ strictListRedOpSeq ρ₀ ρ₁) [G] L := by
    constructor
    · rintro ⟨ρ, hρ, hs⟩
      cases hρ
      exact hs
    · exact fun hs ↦ ⟨strictListRedOpSeq ρ₀ ρ₁, rfl, hs⟩
  rw [hiff]
  cases h0 : ρ₀ G with
  | none =>
    rw [opSmallStep_singleton_iff, strictListRedOpSeq_def, h0]
    constructor
    · rintro ⟨_, h⟩
      cases h
    · intro hact
      rw [actionStep_seq_iff] at hact
      rcases hact with ⟨S', ha₀, _⟩
      rw [actionStep_atom_iff, twoOpAct_zero, opSmallStep_singleton_iff] at ha₀
      rcases ha₀ with ⟨_, h0'⟩
      rw [h0] at h0'
      cases h0'
  | some gs =>
    cases gs with
    | nil =>
      rw [opSmallStep_singleton_iff, strictListRedOpSeq_def, h0]
      constructor
      · rintro ⟨_, h⟩
        cases h
      · exact fun hact ↦ False.elim ((not_actionStep_seq_of_eq_some_nil ρ₀ ρ₁ h0).2 L hact)
    | cons g gs' =>
      have hne : ρ₀ G ≠ some [] := by
        rw [h0]
        exact Option.some_inj.not.mpr (List.cons_ne_nil g gs')
      have heq : OpSmallStep (fun _ : Unit ↦ strictListRedOpSeq ρ₀ ρ₁) [G] L ↔
          OpSmallStep (fun _ : Unit ↦ listRedOpSeq ρ₀ ρ₁) [G] L := by
        rw [opSmallStep_singleton_iff, opSmallStep_singleton_iff, strictListRedOpSeq_def, h0]
      exact heq.trans (opSmallStep_listRedOpSeq_iff_actionStep_seq ρ₀ ρ₁ hne L)

/-- Impossibility theorem for nondeterministic choice (`+`): because every reduction operator
`ρ : ListRedOp Goals` is a partial function sending a goal `G₀` to at most one subgoal list, no
binary composition `comp : RedOpComposition Goals 2` can realize the process-algebra choice action
`ActionStep (twoOpAct ρ₀ ρ₁) (.choice (.atom 0) (.atom 1))` at `G₀`. -/
theorem not_exists_redOpComposition_choice (Goals : Type u) (G₀ : Goals) :
    ¬ ∃ comp : RedOpComposition Goals 2,
      ∀ (ρ₀ ρ₁ : ListRedOp Goals) (L : List Goals),
        (∃ ρ, comp (twoOpAct ρ₀ ρ₁) = some ρ ∧ OpSmallStep (fun _ : Unit ↦ ρ) [G₀] L) ↔
          ActionStep (twoOpAct ρ₀ ρ₁) (.choice (.atom 0) (.atom 1)) [G₀] L := by
  rintro ⟨comp, hcomp⟩
  let ρ₀ : ListRedOp Goals := fun _ ↦ some []
  let ρ₁ : ListRedOp Goals := fun _ ↦ some [G₀]
  have hact_nil : ActionStep (twoOpAct ρ₀ ρ₁) (.choice (.atom 0) (.atom 1)) [G₀] [] :=
    ActionStep.choiceLeft (ActionStep.atom (OpSmallStep.single (ρ := ()) rfl))
  have hact_singleton : ActionStep (twoOpAct ρ₀ ρ₁) (.choice (.atom 0) (.atom 1)) [G₀] [G₀] :=
    ActionStep.choiceRight (ActionStep.atom (OpSmallStep.single (ρ := ()) rfl))
  obtain ⟨ρa, hca, hsa⟩ := (hcomp ρ₀ ρ₁ []).mpr hact_nil
  obtain ⟨ρb, hcb, hsb⟩ := (hcomp ρ₀ ρ₁ [G₀]).mpr hact_singleton
  have hab : ρa = ρb := Option.some.inj (hca.symm.trans hcb)
  subst hab
  rcases opSmallStep_singleton_iff.mp hsa with ⟨⟨⟩, ha⟩
  rcases opSmallStep_singleton_iff.mp hsb with ⟨⟨⟩, hb⟩
  have heq : ([] : List Goals) = [G₀] := Option.some.inj (ha.symm.trans hb)
  cases heq

end ProcessVsComposition

/-! ### Substructural Multiplicative Conjunction Splitting and Choice Sensitivity -/

section MultiplicativeSplitting

/-- Multiplicative formulas generated by atomic propositions over `α` and multiplicative
conjunction `tensor` ($\varphi_1 \ast \varphi_2$). -/
inductive MultForm (α : Type u) : Type u
  /-- Atomic proposition `a`. -/
  | atom (a : α) : MultForm α
  /-- Multiplicative conjunction $\varphi_1 \ast \varphi_2$. -/
  | tensor (φ₁ φ₂ : MultForm α) : MultForm α
  deriving DecidableEq

/-- `MultForm α` is inhabited whenever `α` is inhabited. -/
instance {α : Type u} [Inhabited α] : Inhabited (MultForm α) := ⟨.atom default⟩

/-- Number of atomic proposition occurrences in a multiplicative formula. -/
@[expose]
def MultForm.atomCount {α : Type u} : MultForm α → ℕ
  | .atom _ => 1
  | .tensor φ₁ φ₂ => φ₁.atomCount + φ₂.atomCount

/-- Evaluation of `MultForm.atomCount` on an atomic formula. -/
@[simp, grind =]
theorem MultForm.atomCount_atom {α : Type u} (a : α) :
    (MultForm.atom a).atomCount = 1 := rfl

/-- Evaluation of `MultForm.atomCount` on a multiplicative conjunction. -/
@[simp, grind =]
theorem MultForm.atomCount_tensor {α : Type u} (φ₁ φ₂ : MultForm α) :
    (φ₁.tensor φ₂).atomCount = φ₁.atomCount + φ₂.atomCount := rfl

/-- Every multiplicative formula contains at least one atomic occurrence. -/
theorem MultForm.atomCount_pos {α : Type u} (φ : MultForm α) : 0 < φ.atomCount := by
  induction φ with
  | atom _ => exact Nat.zero_lt_one
  | tensor _ _ ih₁ ih₂ => exact Nat.add_pos_left ih₁ _

/-- Single-succedent substructural sequent `Γ ⊢ φ` whose antecedent `Γ` is an ordered list of
multiplicative formulas without weakening, contraction, or exchange. -/
@[ext]
structure MultSequent (α : Type u) : Type u where
  /-- Ordered antecedent context `Γ`. -/
  antecedent : List (MultForm α)
  /-- Succedent formula `φ`. -/
  succedent : MultForm α
  deriving DecidableEq

/-- `MultSequent α` is inhabited whenever `α` is inhabited. -/
instance {α : Type u} [Inhabited α] : Inhabited (MultSequent α) := ⟨⟨[], default⟩⟩

/-- Substructural derivability `MultProves Γ φ` for multiplicative conjunction over ordered
antecedent lists. -/
inductive MultProves {α : Type u} : List (MultForm α) → MultForm α → Prop
  /-- Atomic identity rule deriving `[.atom a] ⊢ .atom a`. -/
  | ax (a : α) : MultProves [.atom a] (.atom a)
  /-- Multiplicative conjunction introduction combining `Γ₁ ⊢ φ₁` and `Γ₂ ⊢ φ₂` into
  `(Γ₁ ++ Γ₂) ⊢ φ₁.tensor φ₂`. -/
  | tensorIntro {Γ₁ Γ₂ : List (MultForm α)} {φ₁ φ₂ : MultForm α} :
      MultProves Γ₁ φ₁ → MultProves Γ₂ φ₂ → MultProves (Γ₁ ++ Γ₂) (.tensor φ₁ φ₂)

/-- Inversion of `MultProves` on an atomic succedent `.atom a`. -/
@[simp, grind =]
theorem multProves_atom_iff {α : Type u} {Γ : List (MultForm α)} {a : α} :
    MultProves Γ (.atom a) ↔ Γ = [.atom a] := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact MultProves.ax a

/-- Inversion of `MultProves` on a multiplicative conjunction `.tensor φ₁ φ₂`. -/
@[simp, grind =]
theorem multProves_tensor_iff {α : Type u} {Γ : List (MultForm α)} {φ₁ φ₂ : MultForm α} :
    MultProves Γ (.tensor φ₁ φ₂) ↔
      ∃ Γ₁ Γ₂ : List (MultForm α),
        Γ = Γ₁ ++ Γ₂ ∧ MultProves Γ₁ φ₁ ∧ MultProves Γ₂ φ₂ := by
  constructor
  · intro h
    cases h with
    | tensorIntro h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩
  · rintro ⟨Γ₁, Γ₂, rfl, h₁, h₂⟩
    exact MultProves.tensorIntro h₁ h₂

/-- Exact resource-count invariant: every substructural derivation `MultProves Γ φ` consumes an
antecedent list `Γ` whose length equals `φ.atomCount`. -/
theorem MultProves.length_eq_atomCount {α : Type u} {Γ : List (MultForm α)} {φ : MultForm α}
    (h : MultProves Γ φ) : Γ.length = φ.atomCount := by
  induction h with
  | ax _ => rfl
  | tensorIntro _ _ ih₁ ih₂ =>
    rw [List.length_append, MultForm.atomCount_tensor, ih₁, ih₂]

/-- Context-splitting reduction operator at prefix length `k`: reduces `⟨Γ, φ₁.tensor φ₂⟩` to
`[⟨Γ.take k, φ₁⟩, ⟨Γ.drop k, φ₂⟩]` whenever `k ≤ Γ.length`. -/
@[expose]
def tensorSplitOp {α : Type u} (k : ℕ) : ListRedOp (MultSequent α)
  | ⟨Γ, .tensor φ₁ φ₂⟩ =>
    if k ≤ Γ.length then some [⟨Γ.take k, φ₁⟩, ⟨Γ.drop k, φ₂⟩] else none
  | ⟨_, .atom _⟩ => none

/-- Definitional expansion of `tensorSplitOp`. -/
lemma tensorSplitOp_def {α : Type u} (k : ℕ) (G : MultSequent α) :
    tensorSplitOp k G =
      match G with
      | ⟨Γ, .tensor φ₁ φ₂⟩ =>
        if k ≤ Γ.length then some [⟨Γ.take k, φ₁⟩, ⟨Γ.drop k, φ₂⟩] else none
      | ⟨_, .atom _⟩ => none := rfl

/-- Evaluation of `tensorSplitOp k` on an atomic succedent. -/
@[simp, grind =]
theorem tensorSplitOp_atom {α : Type u} (k : ℕ) (Γ : List (MultForm α)) (a : α) :
    tensorSplitOp k ⟨Γ, .atom a⟩ = none := rfl

/-- Evaluation of `tensorSplitOp k` on a multiplicative conjunction succedent. -/
@[simp, grind =]
theorem tensorSplitOp_tensor {α : Type u} (k : ℕ) (Γ : List (MultForm α))
    (φ₁ φ₂ : MultForm α) :
    tensorSplitOp k ⟨Γ, .tensor φ₁ φ₂⟩ =
      if k ≤ Γ.length then some [⟨Γ.take k, φ₁⟩, ⟨Γ.drop k, φ₂⟩] else none := rfl

/-- Atomic identity reduction operator closing `⟨[.atom a], .atom b⟩` to `[]` iff `a = b`. -/
@[expose]
def multAxOp {α : Type u} [DecidableEq α] : ListRedOp (MultSequent α)
  | ⟨[.atom a], .atom b⟩ => if a = b then some [] else none
  | _ => none

/-- Definitional expansion of `multAxOp`. -/
lemma multAxOp_def {α : Type u} [DecidableEq α] (G : MultSequent α) :
    multAxOp G =
      match G with
      | ⟨[.atom a], .atom b⟩ => if a = b then some [] else none
      | _ => none := rfl

/-- Evaluation of `multAxOp` on `⟨[.atom a], .atom b⟩`. -/
@[simp, grind =]
theorem multAxOp_singleton_atom {α : Type u} [DecidableEq α] (a b : α) :
    multAxOp ⟨[.atom a], .atom b⟩ = if a = b then some [] else none := rfl

/-- Characterization of `multAxOp G = some L`. -/
theorem multAxOp_eq_some_iff {α : Type u} [DecidableEq α] {G : MultSequent α}
    {L : List (MultSequent α)} :
    multAxOp G = some L ↔ ∃ a : α, G = ⟨[.atom a], .atom a⟩ ∧ L = [] := by
  rcases G with ⟨Γ, ψ⟩
  cases ψ with
  | tensor φ₁ φ₂ =>
    have hnone : multAxOp ⟨Γ, .tensor φ₁ φ₂⟩ = none := by
      cases Γ with
      | nil => rfl
      | cons χ Δ => cases χ <;> cases Δ <;> rfl
    rw [hnone]
    simp
  | atom b =>
    cases Γ with
    | nil =>
      change (none : Option (List (MultSequent α))) = some L ↔ _
      simp
    | cons χ Δ =>
      cases χ with
      | tensor ψ₁ ψ₂ =>
        change (none : Option (List (MultSequent α))) = some L ↔ _
        simp
      | atom a =>
        cases Δ with
        | nil =>
          rw [multAxOp_singleton_atom]
          split_ifs with hab
          · subst hab
            simp [eq_comm]
          · constructor
            · intro h
              cases h
            · rintro ⟨c, hG, _⟩
              cases hG
              exact hab rfl
        | cons _ _ =>
          change (none : Option (List (MultSequent α))) = some L ↔ _
          simp

/-- Indexed family of multiplicative reduction operators: `none` applies `multAxOp`, and `some k`
applies the `k`-prefix context split `tensorSplitOp k`. -/
@[expose]
def multSplitAct (α : Type u) [DecidableEq α] : Option ℕ → ListRedOp (MultSequent α)
  | none => multAxOp
  | some k => tensorSplitOp k

/-- Definitional expansion of `multSplitAct`. -/
lemma multSplitAct_def (α : Type u) [DecidableEq α] (a : Option ℕ) :
    multSplitAct α a = match a with | none => multAxOp | some k => tensorSplitOp k := rfl

/-- Evaluation of `multSplitAct α` at `none`. -/
@[simp, grind =]
theorem multSplitAct_none (α : Type u) [DecidableEq α] :
    multSplitAct α none = multAxOp := rfl

/-- Evaluation of `multSplitAct α` at `some k`. -/
@[simp, grind =]
theorem multSplitAct_some (α : Type u) [DecidableEq α] (k : ℕ) :
    multSplitAct α (some k) = tensorSplitOp k := rfl

/-- List-based inference rules for the multiplicative sequent calculus on `MultSequent α`. -/
inductive MultSplitRule {α : Type u} : List (MultSequent α) → MultSequent α → Prop
  /-- Atomic identity rule deriving `⟨[.atom a], .atom a⟩` from `[]`. -/
  | ax (a : α) : MultSplitRule [] ⟨[.atom a], .atom a⟩
  /-- Multiplicative conjunction rule deriving `⟨Γ₁ ++ Γ₂, φ₁.tensor φ₂⟩` from
  `[⟨Γ₁, φ₁⟩, ⟨Γ₂, φ₂⟩]`. -/
  | tensorIntro (Γ₁ Γ₂ : List (MultForm α)) (φ₁ φ₂ : MultForm α) :
      MultSplitRule [⟨Γ₁, φ₁⟩, ⟨Γ₂, φ₂⟩] ⟨Γ₁ ++ Γ₂, .tensor φ₁ φ₂⟩

/-- List-based deductive system on `MultSequent α` generated by `MultSplitRule`. -/
@[expose]
def multSplitCalculus (α : Type u) : ListDeductiveSystem (MultSequent α) :=
  ⟨{ p | MultSplitRule p.1 p.2 }⟩

/-- Definitional expansion of `(multSplitCalculus α).HasRule`. -/
lemma multSplitCalculus_hasRule_def {α : Type u} (P : List (MultSequent α))
    (G : MultSequent α) :
    (multSplitCalculus α).HasRule P G = MultSplitRule P G := rfl

/-- Characterization of `(multSplitCalculus α).HasRule`. -/
@[simp, grind =]
theorem multSplitCalculus_hasRule_iff {α : Type u} {P : List (MultSequent α)}
    {G : MultSequent α} :
    (multSplitCalculus α).HasRule P G ↔ MultSplitRule P G := Iff.rfl

/-- `multSplitCalculus α` is sound with respect to `MultProves`. -/
theorem isSound_multSplitCalculus {α : Type u} :
    (multSplitCalculus α).IsSound (fun G ↦ MultProves G.antecedent G.succedent) := by
  rw [ListDeductiveSystem.isSound_iff]
  intro G hp
  induction hp with
  | step hrule _ ih =>
    rw [multSplitCalculus_hasRule_iff] at hrule
    cases hrule with
    | ax a => exact MultProves.ax a
    | tensorIntro Γ₁ Γ₂ φ₁ φ₂ =>
      exact MultProves.tensorIntro
        (ih ⟨Γ₁, φ₁⟩ List.mem_cons_self)
        (ih ⟨Γ₂, φ₂⟩ (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem provable_multSplitCalculus_of_multProves {α : Type u}
    {Γ : List (MultForm α)} {φ : MultForm α} (hm : MultProves Γ φ) :
    (multSplitCalculus α).Provable ⟨Γ, φ⟩ := by
  induction hm with
  | ax a => exact ListDeductiveSystem.provable_of_nil_rule (.ax a)
  | @tensorIntro Γ₁ Γ₂ φ₁ φ₂ _ _ ih₁ ih₂ =>
    refine .step (.tensorIntro Γ₁ Γ₂ φ₁ φ₂) (fun G' hmem ↦ ?_)
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact ih₁
    · rw [List.mem_singleton.mp hmem']
      exact ih₂

/-- `multSplitCalculus α` is complete with respect to `MultProves`. -/
theorem isComplete_multSplitCalculus {α : Type u} :
    (multSplitCalculus α).IsComplete (fun G ↦ MultProves G.antecedent G.succedent) := by
  rw [ListDeductiveSystem.isComplete_iff]
  intro ⟨Γ, φ⟩ hm
  exact provable_multSplitCalculus_of_multProves hm

/-- `multSplitAct α` is operationally faithful for `multSplitCalculus α`. -/
theorem isOpFaithful_multSplitAct {α : Type u} [DecidableEq α] :
    IsOpFaithful (multSplitAct α) (multSplitCalculus α) := by
  rw [isOpFaithful_iff]
  intro ρ G L' hGL'
  rw [multSplitCalculus_hasRule_iff]
  cases ρ with
  | none =>
    rw [multSplitAct_none, multAxOp_eq_some_iff] at hGL'
    rcases hGL' with ⟨a, rfl, rfl⟩
    exact .ax a
  | some k =>
    rw [multSplitAct_some] at hGL'
    rcases G with ⟨Γ, ψ⟩
    cases ψ with
    | atom a => simp at hGL'
    | tensor φ₁ φ₂ =>
      rw [tensorSplitOp_tensor] at hGL'
      split_ifs at hGL' with hk
      cases hGL'
      have h : MultSplitRule [⟨Γ.take k, φ₁⟩, ⟨Γ.drop k, φ₂⟩]
          ⟨Γ.take k ++ Γ.drop k, .tensor φ₁ φ₂⟩ :=
        .tensorIntro (Γ.take k) (Γ.drop k) φ₁ φ₂
      rwa [List.take_append_drop k Γ] at h

/-- `multSplitAct α` is operationally adequate for `multSplitCalculus α`. -/
theorem isOpAdequate_multSplitAct {α : Type u} [DecidableEq α] :
    IsOpAdequate (multSplitAct α) (multSplitCalculus α) := by
  rw [isOpAdequate_iff]
  intro G L' hrule
  rw [multSplitCalculus_hasRule_iff] at hrule
  cases hrule with
  | ax a =>
    exact ⟨none, by simp⟩
  | tensorIntro Γ₁ Γ₂ φ₁ φ₂ =>
    exact ⟨some Γ₁.length, by simp⟩

/-- Operational soundness of `multSplitAct α` relative to `MultProves`. -/
theorem isOpSound_multSplitAct {α : Type u} [DecidableEq α] :
    IsOpSound (multSplitAct α) (fun G ↦ MultProves G.antecedent G.succedent) :=
  opSound_of_isOpFaithful isSound_multSplitCalculus isOpFaithful_multSplitAct

/-- Operational completeness of `multSplitAct α` relative to `MultProves`. -/
theorem isOpComplete_multSplitAct {α : Type u} [DecidableEq α] :
    IsOpComplete (multSplitAct α) (fun G ↦ MultProves G.antecedent G.succedent) :=
  opComplete_of_isOpAdequate isComplete_multSplitCalculus isOpAdequate_multSplitAct

/-- Operational soundness and completeness equivalence: `[⟨Γ, φ⟩]` reduces to `[]` in
`OpLargeStep (multSplitAct α)` if and only if `MultProves Γ φ`. -/
theorem opLargeStep_multSplitAct_iff_multProves {α : Type u} [DecidableEq α]
    {Γ : List (MultForm α)} {φ : MultForm α} :
    OpLargeStep (multSplitAct α) [⟨Γ, φ⟩] [] ↔ MultProves Γ φ :=
  ⟨isOpSound_multSplitAct ⟨Γ, φ⟩, isOpComplete_multSplitAct ⟨Γ, φ⟩⟩

private theorem opLargeStep_multSplitAct_nil_of_mem {α : Type u} [DecidableEq α]
    {S : List (MultSequent α)} (hred : OpLargeStep (multSplitAct α) S [])
    {G : MultSequent α} (hG : G ∈ S) :
    MultProves G.antecedent G.succedent :=
  isSound_multSplitCalculus G (provable_of_opLargeStep_nil isOpFaithful_multSplitAct hred G hG)

/-- Concrete split-choice sensitivity witness on
`G = ⟨[.atom 0, .atom 1], (.atom 0).tensor (.atom 1)⟩ : MultSequent ℕ`:
choosing split index `1` produces provable subgoals closing to `[]`, whereas choosing split index
`0` or `2` produces dead-end subgoal states that cannot reach `[]` in `OpLargeStep (multSplitAct ℕ)`
and therefore require backtracking. -/
theorem ex_multiplicative_split_choice :
    let G : MultSequent ℕ := ⟨[.atom 0, .atom 1], (MultForm.atom 0).tensor (.atom 1)⟩
    let S₁ : List (MultSequent ℕ) := [⟨[.atom 0], .atom 0⟩, ⟨[.atom 1], .atom 1⟩]
    let S₀ : List (MultSequent ℕ) := [⟨[], .atom 0⟩, ⟨[.atom 0, .atom 1], .atom 1⟩]
    let S₂ : List (MultSequent ℕ) := [⟨[.atom 0, .atom 1], .atom 0⟩, ⟨[], .atom 1⟩]
    tensorSplitOp 1 G = some S₁ ∧
      OpLargeStep (multSplitAct ℕ) S₁ [] ∧
      OpLargeStep (multSplitAct ℕ) [G] [] ∧
      tensorSplitOp 0 G = some S₀ ∧
      ¬ OpLargeStep (multSplitAct ℕ) S₀ [] ∧
      tensorSplitOp 2 G = some S₂ ∧
      ¬ OpLargeStep (multSplitAct ℕ) S₂ [] := by
  intro G S₁ S₀ S₂
  have hclose : OpSmallStep (multSplitAct ℕ) S₁ [] :=
    OpSmallStep.append
      (S₁ := ([⟨[.atom 0], .atom 0⟩] : List (MultSequent ℕ))) (S₁' := [])
      (S₂ := ([⟨[.atom 1], .atom 1⟩] : List (MultSequent ℕ))) (S₂' := [])
      (OpSmallStep.single (ρ := none) (by simp))
      (OpSmallStep.single (ρ := none) (by simp))
  have hS₁ : OpLargeStep (multSplitAct ℕ) S₁ [] := OpLargeStep.single hclose
  have hG : OpLargeStep (multSplitAct ℕ) [G] [] :=
    OpLargeStep.head (OpSmallStep.single (ρ := some 1) (by simp [G, S₁])) hS₁
  refine ⟨by simp [G, S₁], hS₁, hG, by simp [G, S₀], ?_, by simp [G, S₂], ?_⟩
  · intro h0
    have hp : MultProves ([] : List (MultForm ℕ)) (.atom 0) :=
      opLargeStep_multSplitAct_nil_of_mem h0 List.mem_cons_self
    have hlen := hp.length_eq_atomCount
    simp at hlen
  · intro h2
    have hp : MultProves ([] : List (MultForm ℕ)) (.atom 1) :=
      opLargeStep_multSplitAct_nil_of_mem h2 (List.mem_cons_of_mem _ List.mem_cons_self)
    have hlen := hp.length_eq_atomCount
    simp at hlen

end MultiplicativeSplitting

/-! ### Hodas–Miller Input/Output Resource Management -/

section InputOutputMethod

/-- Hodas–Miller input/output proof-search relation `IOProves Γ φ O`: given input context `Γ` and
target formula `φ`, consumes a prefix deriving `φ` and outputs the unconsumed residual context
`O` to be passed to subsequent branches. -/
inductive IOProves {α : Type u} :
    List (MultForm α) → MultForm α → List (MultForm α) → Prop
  /-- Atomic step consuming `.atom a` from the head of `.atom a :: Δ` and outputting slack `Δ`. -/
  | ax (a : α) (Δ : List (MultForm α)) : IOProves (.atom a :: Δ) (.atom a) Δ
  /-- Multiplicative conjunction step sending all of `Γ` into `φ₁` to compute intermediate slack
  `Δ`, then passing `Δ` into `φ₂` to obtain final slack `O`. -/
  | tensorIntro {Γ Δ O : List (MultForm α)} {φ₁ φ₂ : MultForm α} :
      IOProves Γ φ₁ Δ → IOProves Δ φ₂ O → IOProves Γ (.tensor φ₁ φ₂) O

/-- Inversion of `IOProves` on an atomic formula `.atom a`. -/
@[simp, grind =]
theorem ioProves_atom_iff {α : Type u} {Γ O : List (MultForm α)} {a : α} :
    IOProves Γ (.atom a) O ↔ Γ = .atom a :: O := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact IOProves.ax a O

/-- Inversion of `IOProves` on a multiplicative conjunction `.tensor φ₁ φ₂`. -/
@[simp, grind =]
theorem ioProves_tensor_iff {α : Type u} {Γ O : List (MultForm α)} {φ₁ φ₂ : MultForm α} :
    IOProves Γ (.tensor φ₁ φ₂) O ↔
      ∃ Δ : List (MultForm α), IOProves Γ φ₁ Δ ∧ IOProves Δ φ₂ O := by
  constructor
  · intro h
    cases h with
    | tensorIntro h₁ h₂ => exact ⟨_, h₁, h₂⟩
  · rintro ⟨Δ, h₁, h₂⟩
    exact IOProves.tensorIntro h₁ h₂

/-- Exact slack decomposition: `IOProves Γ φ O` holds if and only if `Γ` splits as `Γ₁ ++ O` where
the consumed prefix `Γ₁` derives `φ` in `MultProves`. -/
theorem ioProves_iff_exists_append {α : Type u} {Γ O : List (MultForm α)} {φ : MultForm α} :
    IOProves Γ φ O ↔ ∃ Γ₁ : List (MultForm α), Γ = Γ₁ ++ O ∧ MultProves Γ₁ φ := by
  constructor
  · intro h
    induction h with
    | ax a Δ =>
      exact ⟨[.atom a], rfl, MultProves.ax a⟩
    | tensorIntro _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨Γ₁, rfl, hm₁⟩
      rcases ih₂ with ⟨Γ₂, rfl, hm₂⟩
      exact ⟨Γ₁ ++ Γ₂, (List.append_assoc Γ₁ Γ₂ _).symm, MultProves.tensorIntro hm₁ hm₂⟩
  · rintro ⟨Γ₁, rfl, hm⟩
    induction hm generalizing O with
    | ax a =>
      exact IOProves.ax a O
    | @tensorIntro Δ₁ Δ₂ φ₁ φ₂ _ _ ih₁ ih₂ =>
      rw [List.append_assoc]
      exact IOProves.tensorIntro (ih₁ (O := Δ₂ ++ O)) (ih₂ (O := O))

/-- Explicit residual-slack formula: whenever `IOProves Γ φ O` holds, the output context `O` is
`Γ.drop φ.atomCount`. -/
theorem IOProves.out_eq_drop {α : Type u} {Γ O : List (MultForm α)} {φ : MultForm α}
    (h : IOProves Γ φ O) : O = Γ.drop φ.atomCount := by
  obtain ⟨Γ₁, rfl, hm⟩ := ioProves_iff_exists_append.mp h
  rw [← hm.length_eq_atomCount, List.drop_left]

/-- Consumed-prefix derivation: whenever `IOProves Γ φ O` holds, the prefix `Γ.take φ.atomCount`
derives `φ` in `MultProves`. -/
theorem IOProves.multProves_take {α : Type u} {Γ O : List (MultForm α)} {φ : MultForm α}
    (h : IOProves Γ φ O) : MultProves (Γ.take φ.atomCount) φ := by
  obtain ⟨Γ₁, rfl, hm⟩ := ioProves_iff_exists_append.mp h
  rwa [← hm.length_eq_atomCount, List.take_left]

/-- Deterministic slack uniqueness: the output context `O` of `IOProves Γ φ O` is uniquely
determined by the input context `Γ` and target formula `φ`. -/
theorem IOProves.out_unique {α : Type u} {Γ O₁ O₂ : List (MultForm α)} {φ : MultForm α}
    (h₁ : IOProves Γ φ O₁) (h₂ : IOProves Γ φ O₂) : O₁ = O₂ :=
  h₁.out_eq_drop.trans h₂.out_eq_drop.symm

/-- Executable input/output reduction function computing the unique residual context `some O`
satisfying `IOProves Γ φ O` when one exists, and `none` otherwise. -/
@[expose]
def ioRun {α : Type u} [DecidableEq α] (Γ : List (MultForm α)) :
    MultForm α → Option (List (MultForm α))
  | .atom a =>
    match Γ with
    | .atom b :: Δ => if b = a then some Δ else none
    | _ => none
  | .tensor φ₁ φ₂ => (ioRun Γ φ₁).bind (fun Δ ↦ ioRun Δ φ₂)

/-- Definitional expansion of `ioRun`. -/
lemma ioRun_def {α : Type u} [DecidableEq α] (Γ : List (MultForm α)) (φ : MultForm α) :
    ioRun Γ φ =
      match φ with
      | .atom a =>
        match Γ with
        | .atom b :: Δ => if b = a then some Δ else none
        | _ => none
      | .tensor φ₁ φ₂ => (ioRun Γ φ₁).bind (fun Δ ↦ ioRun Δ φ₂) := by
  cases φ <;> rfl

/-- Evaluation of `ioRun` on `.atom b :: Δ` and `.atom a`. -/
theorem ioRun_atom_cons {α : Type u} [DecidableEq α] (a b : α) (Δ : List (MultForm α)) :
    ioRun (.atom b :: Δ) (.atom a) = if b = a then some Δ else none := rfl

/-- Evaluation of `ioRun` on `[]` and `.atom a`. -/
theorem ioRun_atom_nil {α : Type u} [DecidableEq α] (a : α) :
    ioRun [] (.atom a) = none := rfl

/-- Evaluation of `ioRun` on a multiplicative conjunction `.tensor φ₁ φ₂`. -/
theorem ioRun_tensor {α : Type u} [DecidableEq α] (Γ : List (MultForm α))
    (φ₁ φ₂ : MultForm α) :
    ioRun Γ (.tensor φ₁ φ₂) = (ioRun Γ φ₁).bind (fun Δ ↦ ioRun Δ φ₂) := rfl

/-- Exact correctness of `ioRun`: `ioRun Γ φ = some O` holds if and only if `IOProves Γ φ O`. -/
@[simp, grind =]
theorem ioRun_eq_some_iff {α : Type u} [DecidableEq α] {Γ O : List (MultForm α)}
    {φ : MultForm α} :
    ioRun Γ φ = some O ↔ IOProves Γ φ O := by
  induction φ generalizing Γ O with
  | atom a =>
    rw [ioProves_atom_iff]
    cases Γ with
    | nil =>
      rw [ioRun_atom_nil]
      simp
    | cons ψ Δ =>
      cases ψ with
      | tensor ψ₁ ψ₂ =>
        change (none : Option (List (MultForm α))) = some O ↔ _
        simp
      | atom b =>
        rw [ioRun_atom_cons]
        split_ifs with hba
        · subst hba
          simp [eq_comm]
        · constructor
          · intro h
            cases h
          · intro h
            cases h
            exact hba rfl
  | tensor φ₁ φ₂ ih₁ ih₂ =>
    rw [ioRun_tensor, Option.bind_eq_some_iff, ioProves_tensor_iff]
    constructor
    · rintro ⟨Δ, h₁, h₂⟩
      exact ⟨Δ, ih₁.mp h₁, ih₂.mp h₂⟩
    · rintro ⟨Δ, h₁, h₂⟩
      exact ⟨Δ, ih₁.mpr h₁, ih₂.mpr h₂⟩

/-- Failure characterization for `ioRun`: `ioRun Γ φ = none` iff no output slack `O` satisfies
`IOProves Γ φ O`. -/
theorem ioRun_eq_none_iff {α : Type u} [DecidableEq α] {Γ : List (MultForm α)}
    {φ : MultForm α} :
    ioRun Γ φ = none ↔ ∀ O : List (MultForm α), ¬ IOProves Γ φ O := by
  rw [Option.eq_none_iff_forall_ne_some]
  exact forall_congr' (fun O ↦ not_congr ioRun_eq_some_iff)

/-- Soundness and completeness of Hodas–Miller input/output proof search: `IOProves Γ φ []` (all
input resources consumed with empty residual slack) holds if and only if `MultProves Γ φ`. -/
@[simp, grind =]
theorem ioProves_nil_iff_multProves {α : Type u} {Γ : List (MultForm α)} {φ : MultForm α} :
    IOProves Γ φ [] ↔ MultProves Γ φ := by
  rw [ioProves_iff_exists_append]
  constructor
  · rintro ⟨Γ₁, rfl, hm⟩
    simpa using hm
  · intro hm
    exact ⟨Γ, (List.append_nil Γ).symm, hm⟩

/-- Decision equivalence for `ioRun`: `ioRun Γ φ = some []` holds if and only if `MultProves Γ φ`.
-/
theorem ioRun_eq_some_nil_iff_multProves {α : Type u} [DecidableEq α]
    {Γ : List (MultForm α)} {φ : MultForm α} :
    ioRun Γ φ = some [] ↔ MultProves Γ φ :=
  ioRun_eq_some_iff.trans ioProves_nil_iff_multProves

/-- Concrete Hodas–Miller input/output witness on `[.atom 0, .atom 1]` and
`(.atom 0).tensor (.atom 1)`: without guessing a context split upfront, the first branch consumes
`.atom 0` leaving slack `[.atom 1]`, the second branch consumes `.atom 1` leaving `[]`, and the
swapped context `[.atom 1, .atom 0]` deterministically fails (`ioRun = none`). -/
theorem ex_ioProves_multiplicative :
    let Γ : List (MultForm ℕ) := [.atom 0, .atom 1]
    let φ : MultForm ℕ := (MultForm.atom 0).tensor (.atom 1)
    IOProves Γ (.atom 0) [.atom 1] ∧
      IOProves [.atom 1] (.atom 1) [] ∧
      IOProves Γ φ [] ∧
      ioRun Γ φ = some [] ∧
      ioRun ([.atom 1, .atom 0] : List (MultForm ℕ)) φ = none ∧
      ¬ MultProves ([.atom 1, .atom 0] : List (MultForm ℕ)) φ := by
  intro Γ φ
  have h₁ : IOProves Γ (.atom 0) [.atom 1] := IOProves.ax 0 [.atom 1]
  have h₂ : IOProves [.atom 1] (.atom 1) [] := IOProves.ax 1 []
  have h₁₂ : IOProves Γ φ [] := IOProves.tensorIntro h₁ h₂
  have hrun : ioRun Γ φ = some [] := ioRun_eq_some_iff.mpr h₁₂
  have hfail : ioRun ([.atom 1, .atom 0] : List (MultForm ℕ)) φ = none := rfl
  refine ⟨h₁, h₂, h₁₂, hrun, hfail, fun hm ↦ ?_⟩
  have hs := ioRun_eq_some_nil_iff_multProves.mpr hm
  rw [hfail] at hs
  cases hs

end InputOutputMethod

/-! ### Commutative (Multiset) Multiplicative Conjunction Splitting and I/O Method -/

section CommutativeMultiplicativeSplitting

/-- Multiset of atomic propositions occurring in a multiplicative formula `φ`. -/
@[expose]
def MultForm.atoms {α : Type u} : MultForm α → Multiset (MultForm α)
  | .atom a => {.atom a}
  | .tensor φ₁ φ₂ => φ₁.atoms + φ₂.atoms

/-- Evaluation of `MultForm.atoms` on an atomic formula. -/
@[simp, grind =]
theorem MultForm.atoms_atom {α : Type u} (a : α) :
    (MultForm.atom a).atoms = {.atom a} := rfl

/-- Evaluation of `MultForm.atoms` on a multiplicative conjunction. -/
@[simp, grind =]
theorem MultForm.atoms_tensor {α : Type u} (φ₁ φ₂ : MultForm α) :
    (φ₁.tensor φ₂).atoms = φ₁.atoms + φ₂.atoms := rfl

/-- Cardinality of `φ.atoms` equals `φ.atomCount`. -/
@[simp, grind =]
theorem MultForm.card_atoms {α : Type u} (φ : MultForm α) :
    φ.atoms.card = φ.atomCount := by
  induction φ with
  | atom _ => rfl
  | tensor _ _ ih₁ ih₂ =>
    rw [MultForm.atoms_tensor, Multiset.card_add, ih₁, ih₂, MultForm.atomCount_tensor]

/-- Single-succedent substructural sequent `Γ ⊢ φ` over a commutative multiset context `Γ`
(with exchange, without weakening or contraction), as in linear logic and multiplicative BI. -/
@[ext]
structure CommMultSequent (α : Type u) : Type u where
  /-- Multiset antecedent context `Γ`. -/
  antecedent : Multiset (MultForm α)
  /-- Succedent formula `φ`. -/
  succedent : MultForm α
  deriving DecidableEq

/-- `CommMultSequent α` is inhabited whenever `α` is inhabited. -/
instance {α : Type u} [Inhabited α] : Inhabited (CommMultSequent α) := ⟨⟨0, default⟩⟩

/-- Commutative multiplicative-conjunction derivability `CommMultProves Γ φ` over multiset
antecedent contexts `Γ`. -/
inductive CommMultProves {α : Type u} : Multiset (MultForm α) → MultForm α → Prop
  /-- Atomic identity rule deriving `{.atom a} ⊢ .atom a`. -/
  | ax (a : α) : CommMultProves {.atom a} (.atom a)
  /-- Multiplicative conjunction introduction combining `Γ₁ ⊢ φ₁` and `Γ₂ ⊢ φ₂` into
  `(Γ₁ + Γ₂) ⊢ φ₁.tensor φ₂`. -/
  | tensorIntro {Γ₁ Γ₂ : Multiset (MultForm α)} {φ₁ φ₂ : MultForm α} :
      CommMultProves Γ₁ φ₁ → CommMultProves Γ₂ φ₂ → CommMultProves (Γ₁ + Γ₂) (.tensor φ₁ φ₂)

/-- Inversion of `CommMultProves` on an atomic succedent `.atom a`. -/
@[simp, grind =]
theorem commMultProves_atom_iff {α : Type u} {Γ : Multiset (MultForm α)} {a : α} :
    CommMultProves Γ (.atom a) ↔ Γ = {.atom a} := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact CommMultProves.ax a

/-- Inversion of `CommMultProves` on a multiplicative conjunction `.tensor φ₁ φ₂`. -/
@[simp, grind =]
theorem commMultProves_tensor_iff {α : Type u} {Γ : Multiset (MultForm α)}
    {φ₁ φ₂ : MultForm α} :
    CommMultProves Γ (.tensor φ₁ φ₂) ↔
      ∃ Γ₁ Γ₂ : Multiset (MultForm α),
        Γ = Γ₁ + Γ₂ ∧ CommMultProves Γ₁ φ₁ ∧ CommMultProves Γ₂ φ₂ := by
  constructor
  · intro h
    cases h with
    | tensorIntro h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩
  · rintro ⟨Γ₁, Γ₂, rfl, h₁, h₂⟩
    exact CommMultProves.tensorIntro h₁ h₂

/-- Exact multiset characterization: `CommMultProves Γ φ` holds iff `Γ = φ.atoms`. -/
theorem commMultProves_iff_eq_atoms {α : Type u} {Γ : Multiset (MultForm α)} {φ : MultForm α} :
    CommMultProves Γ φ ↔ Γ = φ.atoms := by
  induction φ generalizing Γ with
  | atom a =>
    simp [commMultProves_atom_iff]
  | tensor φ₁ φ₂ ih₁ ih₂ =>
    rw [commMultProves_tensor_iff, MultForm.atoms_tensor]
    constructor
    · rintro ⟨Γ₁, Γ₂, rfl, h₁, h₂⟩
      rw [ih₁.mp h₁, ih₂.mp h₂]
    · intro h
      exact ⟨φ₁.atoms, φ₂.atoms, h, ih₁.mpr rfl, ih₂.mpr rfl⟩

/-- Exact resource-count invariant: every commutative derivation `CommMultProves Γ φ` uses a
multiset context `Γ` of cardinality `φ.atomCount`. -/
theorem CommMultProves.card_eq_atomCount {α : Type u} {Γ : Multiset (MultForm α)}
    {φ : MultForm α} (h : CommMultProves Γ φ) : Γ.card = φ.atomCount := by
  rw [commMultProves_iff_eq_atoms.mp h, MultForm.card_atoms]

/-- Every ordered derivation `MultProves Γ φ` projects to a commutative derivation
`CommMultProves (Γ : Multiset (MultForm α)) φ`. -/
theorem MultProves.toCommMultProves {α : Type u} {Γ : List (MultForm α)} {φ : MultForm α}
    (h : MultProves Γ φ) : CommMultProves (Γ : Multiset (MultForm α)) φ := by
  induction h with
  | ax a => exact CommMultProves.ax a
  | tensorIntro _ _ ih₁ ih₂ =>
    rw [← Multiset.coe_add]
    exact CommMultProves.tensorIntro ih₁ ih₂

/-- Commutative context-splitting reduction operator choosing submultiset `Γ₁`: reduces
`⟨Γ, φ₁.tensor φ₂⟩` to `[⟨Γ₁, φ₁⟩, ⟨Γ - Γ₁, φ₂⟩]` whenever `Γ₁ ≤ Γ`. -/
@[expose]
def commTensorSplitOp {α : Type u} [DecidableEq α] (Γ₁ : Multiset (MultForm α)) :
    ListRedOp (CommMultSequent α)
  | ⟨Γ, .tensor φ₁ φ₂⟩ => if Γ₁ ≤ Γ then some [⟨Γ₁, φ₁⟩, ⟨Γ - Γ₁, φ₂⟩] else none
  | ⟨_, .atom _⟩ => none

/-- Definitional expansion of `commTensorSplitOp`. -/
lemma commTensorSplitOp_def {α : Type u} [DecidableEq α] (Γ₁ : Multiset (MultForm α))
    (G : CommMultSequent α) :
    commTensorSplitOp Γ₁ G =
      match G with
      | ⟨Γ, .tensor φ₁ φ₂⟩ => if Γ₁ ≤ Γ then some [⟨Γ₁, φ₁⟩, ⟨Γ - Γ₁, φ₂⟩] else none
      | ⟨_, .atom _⟩ => none := rfl

/-- Evaluation of `commTensorSplitOp Γ₁` on an atomic succedent. -/
@[simp, grind =]
theorem commTensorSplitOp_atom {α : Type u} [DecidableEq α] (Γ₁ Γ : Multiset (MultForm α))
    (a : α) :
    commTensorSplitOp Γ₁ ⟨Γ, .atom a⟩ = none := rfl

/-- Evaluation of `commTensorSplitOp Γ₁` on a multiplicative conjunction succedent. -/
@[simp, grind =]
theorem commTensorSplitOp_tensor {α : Type u} [DecidableEq α] (Γ₁ Γ : Multiset (MultForm α))
    (φ₁ φ₂ : MultForm α) :
    commTensorSplitOp Γ₁ ⟨Γ, .tensor φ₁ φ₂⟩ =
      if Γ₁ ≤ Γ then some [⟨Γ₁, φ₁⟩, ⟨Γ - Γ₁, φ₂⟩] else none := rfl

/-- Atomic identity reduction operator closing `⟨{.atom a}, .atom a⟩` to `[]`. -/
@[expose]
def commMultAxOp {α : Type u} [DecidableEq α] : ListRedOp (CommMultSequent α)
  | ⟨Γ, .atom b⟩ => if Γ = {.atom b} then some [] else none
  | ⟨_, .tensor _ _⟩ => none

/-- Definitional expansion of `commMultAxOp`. -/
lemma commMultAxOp_def {α : Type u} [DecidableEq α] (G : CommMultSequent α) :
    commMultAxOp G =
      match G with
      | ⟨Γ, .atom b⟩ => if Γ = {.atom b} then some [] else none
      | ⟨_, .tensor _ _⟩ => none := rfl

/-- Evaluation of `commMultAxOp` on an atomic succedent. -/
@[simp, grind =]
theorem commMultAxOp_atom {α : Type u} [DecidableEq α] (Γ : Multiset (MultForm α)) (b : α) :
    commMultAxOp ⟨Γ, .atom b⟩ = if Γ = {.atom b} then some [] else none := rfl

/-- Evaluation of `commMultAxOp` on a multiplicative conjunction succedent. -/
@[simp, grind =]
theorem commMultAxOp_tensor {α : Type u} [DecidableEq α] (Γ : Multiset (MultForm α))
    (φ₁ φ₂ : MultForm α) :
    commMultAxOp ⟨Γ, .tensor φ₁ φ₂⟩ = none := rfl

/-- Characterization of `commMultAxOp G = some L`. -/
theorem commMultAxOp_eq_some_iff {α : Type u} [DecidableEq α] {G : CommMultSequent α}
    {L : List (CommMultSequent α)} :
    commMultAxOp G = some L ↔ ∃ a : α, G = ⟨{.atom a}, .atom a⟩ ∧ L = [] := by
  rcases G with ⟨Γ, ψ⟩
  cases ψ with
  | tensor φ₁ φ₂ =>
    simp [commMultAxOp_tensor]
  | atom b =>
    rw [commMultAxOp_atom]
    split_ifs with hΓ
    · subst hΓ
      simp [eq_comm]
    · constructor
      · intro h
        cases h
      · rintro ⟨a, hG, _⟩
        cases hG
        exact hΓ rfl

/-- Indexed family of commutative multiplicative reduction operators: `none` applies
`commMultAxOp`, and `some Γ₁` applies the submultiset split `commTensorSplitOp Γ₁`. -/
@[expose]
def commMultSplitAct (α : Type u) [DecidableEq α] :
    Option (Multiset (MultForm α)) → ListRedOp (CommMultSequent α)
  | none => commMultAxOp
  | some Γ₁ => commTensorSplitOp Γ₁

/-- Evaluation of `commMultSplitAct α` at `none`. -/
@[simp, grind =]
theorem commMultSplitAct_none (α : Type u) [DecidableEq α] :
    commMultSplitAct α none = commMultAxOp := rfl

/-- Evaluation of `commMultSplitAct α` at `some Γ₁`. -/
@[simp, grind =]
theorem commMultSplitAct_some (α : Type u) [DecidableEq α] (Γ₁ : Multiset (MultForm α)) :
    commMultSplitAct α (some Γ₁) = commTensorSplitOp Γ₁ := rfl

/-- List-based inference rules for commutative multiplicative conjunction over multisets. -/
inductive CommMultSplitRule {α : Type u} :
    List (CommMultSequent α) → CommMultSequent α → Prop
  /-- Atomic identity rule deriving `⟨{.atom a}, .atom a⟩` from `[]`. -/
  | ax (a : α) : CommMultSplitRule [] ⟨{.atom a}, .atom a⟩
  /-- Multiplicative conjunction rule deriving `⟨Γ₁ + Γ₂, φ₁.tensor φ₂⟩` from
  `[⟨Γ₁, φ₁⟩, ⟨Γ₂, φ₂⟩]`. -/
  | tensorIntro (Γ₁ Γ₂ : Multiset (MultForm α)) (φ₁ φ₂ : MultForm α) :
      CommMultSplitRule [⟨Γ₁, φ₁⟩, ⟨Γ₂, φ₂⟩] ⟨Γ₁ + Γ₂, .tensor φ₁ φ₂⟩

/-- List-based deductive system on `CommMultSequent α` generated by `CommMultSplitRule`. -/
@[expose]
def commMultSplitCalculus (α : Type u) : ListDeductiveSystem (CommMultSequent α) :=
  ⟨{ p | CommMultSplitRule p.1 p.2 }⟩

/-- Characterization of `(commMultSplitCalculus α).HasRule`. -/
@[simp, grind =]
theorem commMultSplitCalculus_hasRule_iff {α : Type u} {P : List (CommMultSequent α)}
    {G : CommMultSequent α} :
    (commMultSplitCalculus α).HasRule P G ↔ CommMultSplitRule P G := Iff.rfl

/-- `commMultSplitCalculus α` is sound with respect to `CommMultProves`. -/
theorem isSound_commMultSplitCalculus {α : Type u} :
    (commMultSplitCalculus α).IsSound (fun G ↦ CommMultProves G.antecedent G.succedent) := by
  rw [ListDeductiveSystem.isSound_iff]
  intro G hp
  induction hp with
  | step hrule _ ih =>
    rw [commMultSplitCalculus_hasRule_iff] at hrule
    cases hrule with
    | ax a => exact CommMultProves.ax a
    | tensorIntro Γ₁ Γ₂ φ₁ φ₂ =>
      exact CommMultProves.tensorIntro
        (ih ⟨Γ₁, φ₁⟩ List.mem_cons_self)
        (ih ⟨Γ₂, φ₂⟩ (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem provable_commMultSplitCalculus_of_commMultProves {α : Type u}
    {Γ : Multiset (MultForm α)} {φ : MultForm α} (hm : CommMultProves Γ φ) :
    (commMultSplitCalculus α).Provable ⟨Γ, φ⟩ := by
  induction hm with
  | ax a => exact ListDeductiveSystem.provable_of_nil_rule (.ax a)
  | @tensorIntro Γ₁ Γ₂ φ₁ φ₂ _ _ ih₁ ih₂ =>
    refine .step (.tensorIntro Γ₁ Γ₂ φ₁ φ₂) (fun G' hmem ↦ ?_)
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact ih₁
    · rw [List.mem_singleton.mp hmem']
      exact ih₂

/-- `commMultSplitCalculus α` is complete with respect to `CommMultProves`. -/
theorem isComplete_commMultSplitCalculus {α : Type u} :
    (commMultSplitCalculus α).IsComplete (fun G ↦ CommMultProves G.antecedent G.succedent) := by
  rw [ListDeductiveSystem.isComplete_iff]
  intro ⟨Γ, φ⟩ hm
  exact provable_commMultSplitCalculus_of_commMultProves hm

/-- `commMultSplitAct α` is operationally faithful for `commMultSplitCalculus α`. -/
theorem isOpFaithful_commMultSplitAct {α : Type u} [DecidableEq α] :
    IsOpFaithful (commMultSplitAct α) (commMultSplitCalculus α) := by
  rw [isOpFaithful_iff]
  intro ρ G L' hGL'
  rw [commMultSplitCalculus_hasRule_iff]
  cases ρ with
  | none =>
    rw [commMultSplitAct_none, commMultAxOp_eq_some_iff] at hGL'
    rcases hGL' with ⟨a, rfl, rfl⟩
    exact .ax a
  | some Γ₁ =>
    rw [commMultSplitAct_some] at hGL'
    rcases G with ⟨Γ, ψ⟩
    cases ψ with
    | atom a => simp at hGL'
    | tensor φ₁ φ₂ =>
      rw [commTensorSplitOp_tensor] at hGL'
      split_ifs at hGL' with hle
      cases hGL'
      have h : CommMultSplitRule [⟨Γ₁, φ₁⟩, ⟨Γ - Γ₁, φ₂⟩]
          ⟨Γ₁ + (Γ - Γ₁), .tensor φ₁ φ₂⟩ :=
        .tensorIntro Γ₁ (Γ - Γ₁) φ₁ φ₂
      rwa [Multiset.add_comm, Multiset.sub_add_cancel hle] at h

/-- `commMultSplitAct α` is operationally adequate for `commMultSplitCalculus α`. -/
theorem isOpAdequate_commMultSplitAct {α : Type u} [DecidableEq α] :
    IsOpAdequate (commMultSplitAct α) (commMultSplitCalculus α) := by
  rw [isOpAdequate_iff]
  intro G L' hrule
  rw [commMultSplitCalculus_hasRule_iff] at hrule
  cases hrule with
  | ax a => exact ⟨none, by simp⟩
  | tensorIntro Γ₁ Γ₂ φ₁ φ₂ =>
    refine ⟨some Γ₁, ?_⟩
    simp only [commMultSplitAct_some, commTensorSplitOp_tensor,
      Multiset.le_add_right, ↓reduceIte]
    rw [Multiset.add_comm Γ₁ Γ₂, Multiset.add_sub_cancel_right]

/-- Operational soundness of `commMultSplitAct α` relative to `CommMultProves`. -/
theorem isOpSound_commMultSplitAct {α : Type u} [DecidableEq α] :
    IsOpSound (commMultSplitAct α) (fun G ↦ CommMultProves G.antecedent G.succedent) :=
  opSound_of_isOpFaithful isSound_commMultSplitCalculus isOpFaithful_commMultSplitAct

/-- Operational completeness of `commMultSplitAct α` relative to `CommMultProves`. -/
theorem isOpComplete_commMultSplitAct {α : Type u} [DecidableEq α] :
    IsOpComplete (commMultSplitAct α) (fun G ↦ CommMultProves G.antecedent G.succedent) :=
  opComplete_of_isOpAdequate isComplete_commMultSplitCalculus isOpAdequate_commMultSplitAct

/-- Operational soundness and completeness equivalence for commutative multiset contexts:
`OpLargeStep (commMultSplitAct α) [⟨Γ, φ⟩] []` holds if and only if `CommMultProves Γ φ`. -/
theorem opLargeStep_commMultSplitAct_iff_commMultProves {α : Type u} [DecidableEq α]
    {Γ : Multiset (MultForm α)} {φ : MultForm α} :
    OpLargeStep (commMultSplitAct α) [⟨Γ, φ⟩] [] ↔ CommMultProves Γ φ :=
  ⟨isOpSound_commMultSplitAct ⟨Γ, φ⟩, isOpComplete_commMultSplitAct ⟨Γ, φ⟩⟩

private theorem opLargeStep_commMultSplitAct_nil_of_mem {α : Type u} [DecidableEq α]
    {S : List (CommMultSequent α)} (hred : OpLargeStep (commMultSplitAct α) S [])
    {G : CommMultSequent α} (hG : G ∈ S) :
    CommMultProves G.antecedent G.succedent :=
  isSound_commMultSplitCalculus G
    (provable_of_opLargeStep_nil isOpFaithful_commMultSplitAct hred G hG)

/-- Concrete commutative split-choice sensitivity witness on the swapped multiset context
`Γ = ↑[.atom 1, .atom 0]` and `φ = (.atom 0).tensor (.atom 1)`: choosing `Γ₁ = {.atom 0}` yields a
valid derivation closing to `[]`, whereas choosing `Γ₁ = {.atom 1}` or `Γ₁ = 0` yields dead-end
subgoals requiring backtracking. -/
theorem ex_commMultiplicative_split_choice :
    let Γ : Multiset (MultForm ℕ) := ↑[MultForm.atom 1, .atom 0]
    let G : CommMultSequent ℕ := ⟨Γ, (MultForm.atom 0).tensor (.atom 1)⟩
    let S₁ : List (CommMultSequent ℕ) := [⟨{.atom 0}, .atom 0⟩, ⟨{.atom 1}, .atom 1⟩]
    let Sbad : List (CommMultSequent ℕ) := [⟨{.atom 1}, .atom 0⟩, ⟨{.atom 0}, .atom 1⟩]
    let S₀ : List (CommMultSequent ℕ) := [⟨0, .atom 0⟩, ⟨Γ, .atom 1⟩]
    commTensorSplitOp ({.atom 0} : Multiset (MultForm ℕ)) G = some S₁ ∧
      OpLargeStep (commMultSplitAct ℕ) S₁ [] ∧
      OpLargeStep (commMultSplitAct ℕ) [G] [] ∧
      commTensorSplitOp ({.atom 1} : Multiset (MultForm ℕ)) G = some Sbad ∧
      ¬ OpLargeStep (commMultSplitAct ℕ) Sbad [] ∧
      commTensorSplitOp (0 : Multiset (MultForm ℕ)) G = some S₀ ∧
      ¬ OpLargeStep (commMultSplitAct ℕ) S₀ [] := by
  intro Γ G S₁ Sbad S₀
  have hle0 : ({.atom 0} : Multiset (MultForm ℕ)) ≤ Γ := by
    change ({.atom 0} : Multiset (MultForm ℕ)) ≤ .atom 1 ::ₘ {.atom 0}
    exact Multiset.le_cons_self _ _
  have hsub0 : Γ - ({.atom 0} : Multiset (MultForm ℕ)) = {.atom 1} := by
    change (MultForm.atom 1 ::ₘ ({.atom 0} : Multiset (MultForm ℕ))) - {.atom 0} = {.atom 1}
    rw [Multiset.sub_singleton, Multiset.erase_cons_tail _ (by decide), Multiset.erase_singleton]
    rfl
  have hsplit1 : commTensorSplitOp ({.atom 0} : Multiset (MultForm ℕ)) G = some S₁ := by
    simp only [G, S₁, commTensorSplitOp_tensor, hle0, ↓reduceIte, hsub0]
  have hle1 : ({.atom 1} : Multiset (MultForm ℕ)) ≤ Γ := by
    change ({.atom 1} : Multiset (MultForm ℕ)) ≤ .atom 1 ::ₘ {.atom 0}
    rw [← Multiset.singleton_add]
    exact Multiset.le_add_right _ _
  have hsub1 : Γ - ({.atom 1} : Multiset (MultForm ℕ)) = {.atom 0} := by
    change (MultForm.atom 1 ::ₘ ({.atom 0} : Multiset (MultForm ℕ))) - {.atom 1} = {.atom 0}
    rw [Multiset.sub_singleton, Multiset.erase_cons_head]
  have hsplitBad : commTensorSplitOp ({.atom 1} : Multiset (MultForm ℕ)) G = some Sbad := by
    simp only [G, Sbad, commTensorSplitOp_tensor, hle1, ↓reduceIte, hsub1]
  have hsplit0 : commTensorSplitOp (0 : Multiset (MultForm ℕ)) G = some S₀ := by
    simp [G, S₀, Multiset.zero_le]
  have hclose : OpSmallStep (commMultSplitAct ℕ) S₁ [] :=
    OpSmallStep.append
      (S₁ := ([⟨{.atom 0}, .atom 0⟩] : List (CommMultSequent ℕ))) (S₁' := [])
      (S₂ := ([⟨{.atom 1}, .atom 1⟩] : List (CommMultSequent ℕ))) (S₂' := [])
      (OpSmallStep.single (ρ := none) (by simp))
      (OpSmallStep.single (ρ := none) (by simp))
  have hS₁ : OpLargeStep (commMultSplitAct ℕ) S₁ [] := OpLargeStep.single hclose
  have hG : OpLargeStep (commMultSplitAct ℕ) [G] [] :=
    OpLargeStep.head
      (OpSmallStep.single (ρ := some ({MultForm.atom 0} : Multiset (MultForm ℕ)))
        (by simpa [commMultSplitAct_some] using hsplit1))
      hS₁
  refine ⟨hsplit1, hS₁, hG, hsplitBad, ?_, hsplit0, ?_⟩
  · intro hbad
    have hp : CommMultProves ({.atom 1} : Multiset (MultForm ℕ)) (.atom 0) :=
      opLargeStep_commMultSplitAct_nil_of_mem hbad List.mem_cons_self
    rw [commMultProves_atom_iff] at hp
    have hmem : MultForm.atom 1 ∈ ({.atom 0} : Multiset (MultForm ℕ)) := by
      rw [← hp]
      exact Multiset.mem_singleton_self _
    simp at hmem
  · intro h0
    have hp : CommMultProves (0 : Multiset (MultForm ℕ)) (.atom 0) :=
      opLargeStep_commMultSplitAct_nil_of_mem h0 List.mem_cons_self
    have hcard := hp.card_eq_atomCount
    simp at hcard

end CommutativeMultiplicativeSplitting

section CommutativeInputOutputMethod

/-- Commutative Hodas–Miller input/output proof-search relation `CommIOProves Γ φ O`: given
input multiset context `Γ` and formula `φ`, consumes a submultiset deriving `φ` and outputs the
residual multiset `O`. -/
inductive CommIOProves {α : Type u} :
    Multiset (MultForm α) → MultForm α → Multiset (MultForm α) → Prop
  /-- Atomic step consuming `.atom a` from `{.atom a} + Δ` and outputting slack `Δ`. -/
  | ax (a : α) (Δ : Multiset (MultForm α)) : CommIOProves ({.atom a} + Δ) (.atom a) Δ
  /-- Multiplicative conjunction step sending all of `Γ` into `φ₁` to obtain intermediate slack
  `Δ`, then passing `Δ` into `φ₂` to obtain final slack `O`. -/
  | tensorIntro {Γ Δ O : Multiset (MultForm α)} {φ₁ φ₂ : MultForm α} :
      CommIOProves Γ φ₁ Δ → CommIOProves Δ φ₂ O → CommIOProves Γ (.tensor φ₁ φ₂) O

/-- Inversion of `CommIOProves` on an atomic formula `.atom a`. -/
@[simp, grind =]
theorem commIOProves_atom_iff {α : Type u} {Γ O : Multiset (MultForm α)} {a : α} :
    CommIOProves Γ (.atom a) O ↔ Γ = {.atom a} + O := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact CommIOProves.ax a O

/-- Inversion of `CommIOProves` on a multiplicative conjunction `.tensor φ₁ φ₂`. -/
@[simp, grind =]
theorem commIOProves_tensor_iff {α : Type u} {Γ O : Multiset (MultForm α)}
    {φ₁ φ₂ : MultForm α} :
    CommIOProves Γ (.tensor φ₁ φ₂) O ↔
      ∃ Δ : Multiset (MultForm α), CommIOProves Γ φ₁ Δ ∧ CommIOProves Δ φ₂ O := by
  constructor
  · intro h
    cases h with
    | tensorIntro h₁ h₂ => exact ⟨_, h₁, h₂⟩
  · rintro ⟨Δ, h₁, h₂⟩
    exact CommIOProves.tensorIntro h₁ h₂

/-- Exact slack decomposition in commutative contexts: `CommIOProves Γ φ O` holds iff `Γ` splits as
`Γ₁ + O` where `CommMultProves Γ₁ φ`. -/
theorem commIOProves_iff_exists_add {α : Type u} {Γ O : Multiset (MultForm α)} {φ : MultForm α} :
    CommIOProves Γ φ O ↔ ∃ Γ₁ : Multiset (MultForm α), Γ = Γ₁ + O ∧ CommMultProves Γ₁ φ := by
  constructor
  · intro h
    induction h with
    | ax a Δ => exact ⟨{.atom a}, rfl, CommMultProves.ax a⟩
    | tensorIntro _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨Γ₁, rfl, hm₁⟩
      rcases ih₂ with ⟨Γ₂, rfl, hm₂⟩
      exact ⟨Γ₁ + Γ₂, (Multiset.add_assoc Γ₁ Γ₂ _).symm, CommMultProves.tensorIntro hm₁ hm₂⟩
  · rintro ⟨Γ₁, rfl, hm⟩
    induction hm generalizing O with
    | ax a => exact CommIOProves.ax a O
    | @tensorIntro Δ₁ Δ₂ φ₁ φ₂ _ _ ih₁ ih₂ =>
      rw [Multiset.add_assoc]
      exact CommIOProves.tensorIntro (ih₁ (O := Δ₂ + O)) (ih₂ (O := O))

/-- Exact atomic-multiset characterization of `CommIOProves`: `CommIOProves Γ φ O` holds iff
`Γ = φ.atoms + O`. -/
theorem commIOProves_iff_eq_atoms_add {α : Type u} {Γ O : Multiset (MultForm α)}
    {φ : MultForm α} :
    CommIOProves Γ φ O ↔ Γ = φ.atoms + O := by
  rw [commIOProves_iff_exists_add]
  constructor
  · rintro ⟨Γ₁, rfl, hm⟩
    rw [commMultProves_iff_eq_atoms.mp hm]
  · intro h
    exact ⟨φ.atoms, h, commMultProves_iff_eq_atoms.mpr rfl⟩

/-- Explicit residual-slack formula: whenever `CommIOProves Γ φ O` holds, `O = Γ - φ.atoms`. -/
theorem CommIOProves.out_eq_sub {α : Type u} [DecidableEq α] {Γ O : Multiset (MultForm α)}
    {φ : MultForm α} (h : CommIOProves Γ φ O) : O = Γ - φ.atoms := by
  have hEq := commIOProves_iff_eq_atoms_add.mp h
  exact Multiset.eq_sub_of_add_eq ((Multiset.add_comm O φ.atoms).trans hEq.symm)

/-- Deterministic slack uniqueness in commutative contexts: `O` is uniquely determined by `Γ` and
`φ`. -/
theorem CommIOProves.out_unique {α : Type u} {Γ O₁ O₂ : Multiset (MultForm α)} {φ : MultForm α}
    (h₁ : CommIOProves Γ φ O₁) (h₂ : CommIOProves Γ φ O₂) : O₁ = O₂ := by
  have e₁ := commIOProves_iff_eq_atoms_add.mp h₁
  have e₂ := commIOProves_iff_eq_atoms_add.mp h₂
  exact Multiset.add_right_inj.mp (e₁.symm.trans e₂)

/-- Executable commutative Hodas–Miller input/output evaluator: consumes a matching atom anywhere
in the multiset `Γ` via `Multiset.erase` and threads the remaining multiset across `.tensor`. -/
@[expose]
def commIORun {α : Type u} [DecidableEq α] (Γ : Multiset (MultForm α)) :
    MultForm α → Option (Multiset (MultForm α))
  | .atom a => if .atom a ∈ Γ then some (Γ.erase (.atom a)) else none
  | .tensor φ₁ φ₂ => (commIORun Γ φ₁).bind (fun Δ ↦ commIORun Δ φ₂)

/-- Definitional expansion of `commIORun`. -/
lemma commIORun_def {α : Type u} [DecidableEq α] (Γ : Multiset (MultForm α)) (φ : MultForm α) :
    commIORun Γ φ =
      match φ with
      | .atom a => if .atom a ∈ Γ then some (Γ.erase (.atom a)) else none
      | .tensor φ₁ φ₂ => (commIORun Γ φ₁).bind (fun Δ ↦ commIORun Δ φ₂) := by
  cases φ <;> rfl

/-- Evaluation of `commIORun` on an atomic formula `.atom a`. -/
@[simp, grind =]
theorem commIORun_atom {α : Type u} [DecidableEq α] (Γ : Multiset (MultForm α)) (a : α) :
    commIORun Γ (.atom a) = if .atom a ∈ Γ then some (Γ.erase (.atom a)) else none := rfl

/-- Evaluation of `commIORun` on a multiplicative conjunction `.tensor φ₁ φ₂`. -/
@[simp, grind =]
theorem commIORun_tensor {α : Type u} [DecidableEq α] (Γ : Multiset (MultForm α))
    (φ₁ φ₂ : MultForm α) :
    commIORun Γ (.tensor φ₁ φ₂) = (commIORun Γ φ₁).bind (fun Δ ↦ commIORun Δ φ₂) := rfl

/-- Exact correctness of `commIORun`: `commIORun Γ φ = some O` holds iff `CommIOProves Γ φ O`. -/
@[simp, grind =]
theorem commIORun_eq_some_iff {α : Type u} [DecidableEq α] {Γ O : Multiset (MultForm α)}
    {φ : MultForm α} :
    commIORun Γ φ = some O ↔ CommIOProves Γ φ O := by
  induction φ generalizing Γ O with
  | atom a =>
    rw [commIORun_atom, commIOProves_atom_iff]
    split_ifs with hmem
    · simp only [Option.some.injEq]
      rw [Multiset.add_comm {.atom a} O]
      constructor
      · intro h
        subst h
        rw [Multiset.add_comm, Multiset.singleton_add]
        exact (Multiset.cons_erase hmem).symm
      · intro h
        exact (Multiset.add_singleton_eq_iff.mp h.symm).2.symm
    · constructor
      · intro h
        cases h
      · intro h
        have hm : MultForm.atom a ∈ Γ := by
          rw [h]
          exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))
        exact False.elim (hmem hm)
  | tensor φ₁ φ₂ ih₁ ih₂ =>
    rw [commIORun_tensor, Option.bind_eq_some_iff, commIOProves_tensor_iff]
    constructor
    · rintro ⟨Δ, h₁, h₂⟩
      exact ⟨Δ, ih₁.mp h₁, ih₂.mp h₂⟩
    · rintro ⟨Δ, h₁, h₂⟩
      exact ⟨Δ, ih₁.mpr h₁, ih₂.mpr h₂⟩

/-- Soundness and completeness of commutative Hodas–Miller input/output proof search:
`CommIOProves Γ φ 0` holds iff `CommMultProves Γ φ`. -/
@[simp, grind =]
theorem commIOProves_zero_iff_commMultProves {α : Type u} {Γ : Multiset (MultForm α)}
    {φ : MultForm α} :
    CommIOProves Γ φ 0 ↔ CommMultProves Γ φ := by
  rw [commIOProves_iff_eq_atoms_add, Multiset.add_zero, commMultProves_iff_eq_atoms]

/-- Decision equivalence for `commIORun`: `commIORun Γ φ = some 0` holds iff
`CommMultProves Γ φ`. -/
theorem commIORun_eq_some_zero_iff_commMultProves {α : Type u} [DecidableEq α]
    {Γ : Multiset (MultForm α)} {φ : MultForm α} :
    commIORun Γ φ = some 0 ↔ CommMultProves Γ φ :=
  commIORun_eq_some_iff.trans commIOProves_zero_iff_commMultProves

/-- Concrete commutative Hodas–Miller witness on the swapped context `↑[.atom 1, .atom 0]` and
`(.atom 0).tensor (.atom 1)`: unlike the ordered fragment (`ex_ioProves_multiplicative`), exchange
allows the first branch to consume `.atom 0` leaving slack `{.atom 1}`, and the second branch to
consume `.atom 1` leaving `0`. -/
theorem ex_commIOProves_multiplicative :
    let Γ : Multiset (MultForm ℕ) := ↑[MultForm.atom 1, .atom 0]
    let φ : MultForm ℕ := (MultForm.atom 0).tensor (.atom 1)
    CommIOProves Γ (.atom 0) {.atom 1} ∧
      CommIOProves {.atom 1} (.atom 1) 0 ∧
      CommIOProves Γ φ 0 ∧
      commIORun Γ φ = some 0 ∧
      CommMultProves Γ φ := by
  intro Γ φ
  have hEq : Γ = ({.atom 0} : Multiset (MultForm ℕ)) + {.atom 1} := by
    change (MultForm.atom 1 ::ₘ ({.atom 0} : Multiset (MultForm ℕ))) = .atom 0 ::ₘ {.atom 1}
    rw [← Multiset.singleton_add, ← Multiset.singleton_add, Multiset.add_comm]
  have h₁ : CommIOProves Γ (.atom 0) {.atom 1} := hEq ▸ CommIOProves.ax 0 {.atom 1}
  have h₂ : CommIOProves {.atom 1} (.atom 1) 0 := by
    simpa only [Multiset.add_zero] using CommIOProves.ax 1 (0 : Multiset (MultForm ℕ))
  have h₁₂ : CommIOProves Γ φ 0 := CommIOProves.tensorIntro h₁ h₂
  have hrun : commIORun Γ φ = some 0 := commIORun_eq_some_iff.mpr h₁₂
  exact ⟨h₁, h₂, h₁₂, hrun, commIOProves_zero_iff_commMultProves.mp h₁₂⟩

end CommutativeInputOutputMethod

end Papers.arxiv_2412_14758
