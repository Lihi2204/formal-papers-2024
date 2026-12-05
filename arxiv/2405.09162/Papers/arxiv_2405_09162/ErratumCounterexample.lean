module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, Tsubasa Takagi, "Complete
   and Terminating Tableau Calculus for Undirected Graph", arXiv:2405.09162 (v1),
   https://arxiv.org/abs/2405.09162v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09162.UrfathersModel

/-!
# Erratum Counterexample for the Literal Printed $[\square_{\mathit{sym}}]$ Rule

Formalization of the Section 3.1 erratum counterexample for $\mathbf{TAB}_{\mathbf{IB}}$ under
standard Lean axioms. When $[\square_{\mathit{sym}}]$ is restricted literally to positive-box
premises $@_i \square \varphi$ (`boxSymPos`, i.e., $@_i \neg \diamondsuit \neg \varphi$) without
the general negated-diamond form $@_i \neg \diamondsuit \psi$ (`boxSym`), the orthoframe-valid
symmetry axiom $p_0 \to \square \diamondsuit p_0$ is unprovable, whereas it is provable in the
repaired calculus `IBStep`.

## Main declarations

- `Papers.arxiv_2405_09162.IBStepLiteral`,
  `Papers.arxiv_2405_09162.IBStepLiteral.children_spec`,
  `Papers.arxiv_2405_09162.instStepMonotoneIBStepLiteral`: literal printed
  $\mathbf{TAB}_{\mathbf{IB}}$ transition relation with `boxSymPos` only, child-state
  monotonicity, and `StepMonotone` instance.
- `Papers.arxiv_2405_09162.IsProvableIBLiteral`: provability predicate for `IBStepLiteral`.
- `Papers.arxiv_2405_09162.symAxiom0`: the symmetric modal axiom
  $p_0 \to \square \diamondsuit p_0$.
- `Papers.arxiv_2405_09162.isOrthoValid_symAxiom0`,
  `Papers.arxiv_2405_09162.not_isValid_symAxiom0`: semantic validity of `symAxiom0` on all
  orthomodels and its failure on general non-symmetric Kripke models.
- `Papers.arxiv_2405_09162.isProvableIB_symAxiom0`: closed-tableau proof of `symAxiom0` in the
  repaired calculus `IBStep` using `boxSym`.
- `Papers.arxiv_2405_09162.not_isProvableIBLiteral_symAxiom0`,
  `Papers.arxiv_2405_09162.not_completeness_IBLiteral`: proof that `symAxiom0` is not provable
  in `IBStepLiteral`, refuting completeness of `IBStepLiteral` for orthomodels.
- `Papers.arxiv_2405_09162.isProvableIBLiteral_fig3Theorem`: closed-tableau proof of the
  Figure 3 formula $\neg @_0 \diamondsuit (0 \land p_0)$ in `IBStepLiteral` without using `boxSym`
  or `boxSymPos`.

## Source correspondence

- `main.tex` (`\label{subsecconstruct}`, lines 328–332, and
  `\label{subseccomp}`, Lemma `lemmodelexistIB`, line 659): `IBStepLiteral`,
  `IBStepLiteral.children_spec`, `IsProvableIBLiteral`, `symAxiom0`, `isOrthoValid_symAxiom0`,
  `Papers.arxiv_2405_09162.not_isValid_symAxiom0`, `isProvableIB_symAxiom0`,
  `not_isProvableIBLiteral_symAxiom0`, `Papers.arxiv_2405_09162.not_completeness_IBLiteral`.
- `main.tex` (`\label{subsecconstruct}`, Example 2 and Figure 3
  `tabirr`, lines 384–402): `Papers.arxiv_2405_09162.isProvableIBLiteral_fig3Theorem`.

## Formalization notes

- In `main.tex` (Section 3.1, lines 328–332, `arXiv:2405.09162v1`),
  the rule $[\square_{\mathit{sym}}]$ is displayed with premise $@_i \square \varphi$ (defined as
  $\neg \diamondsuit \neg \varphi$) and conclusion $@_j \varphi$, whereas the completeness proof
  (Lemma `lemmodelexistIB`, line 659) applies $[\square_{\mathit{sym}}]$ to general negated-diamond
  formulas $@_i \neg \diamondsuit \psi$ to derive $@_j \neg \psi$. Because `symAxiom0` is valid on
  all orthomodels (`isOrthoValid_symAxiom0`) and provable in `IBStep` (`isProvableIB_symAxiom0`),
  `not_isProvableIBLiteral_symAxiom0` shows that the literal printed rule `IBStepLiteral` is
  incomplete without the general `boxSym` form.
-/

public section

namespace Papers.arxiv_2405_09162

universe u v w

section ErratumCounterexample

/-- Literal $\mathbf{TAB}_{\mathbf{IB}}$ calculus where $[\square_{\mathit{sym}}]$ is restricted
to `boxSymPos` ($@_i \square \varphi$) without the general negated-diamond rule `boxSym`
($@_i \neg \diamondsuit \psi$). -/
inductive IBStepLiteral {P : Type u} {N : Type v} (s : BranchState P N) :
    List (BranchState P N) → Prop
  | common {children : List (BranchState P N)} :
      CommonRuleStep s children → IBStepLiteral s children
  | ref {i : N} :
      i ∈ s.introList →
      IBStepLiteral s [s.appendItems [⟨i, .nom i, false⟩]]
  | irest {i : N} :
      i ∈ s.introList →
      IBStepLiteral s [s.appendItems [⟨i, (HybridFormula.nom i).dia.neg, false⟩]]
  | boxSymPos {i j : N} {φ : HybridFormula P N} {b₁ b₂ : Bool} :
      ⟨i, φ.box, b₁⟩ ∈ s.items →
      ⟨j, .dia (.nom i), b₂⟩ ∈ s.items →
      IBStepLiteral s [s.appendItems [⟨j, φ, false⟩]]
  | diaIB {i j : N} {φ : HybridFormula P N} :
      ⟨i, .dia φ, false⟩ ∈ s.items →
      IsQuasiUrfather s i →
      j ∉ s.introList →
      (¬ ∃ j' : N, ⟨i, .dia (.nom j'), true⟩ ∈ s.items ∧ ⟨j', φ, false⟩ ∈ s.items) →
      IBStepLiteral s [s.appendItems [⟨i, .dia (.nom j), true⟩, ⟨j, φ, false⟩] [j]]

/-- Every `IBStepLiteral` produces a nonempty list of child states extending `s`. -/
theorem IBStepLiteral.children_spec {P : Type u} {N : Type v}
    {s : BranchState P N} {children : List (BranchState P N)} (h : IBStepLiteral s children) :
    children ≠ [] ∧ ∀ s' ∈ children,
      s'.rootNom = s.rootNom ∧ s'.rootFormula = s.rootFormula ∧
      s.items <+: s'.items ∧ s.introList <+: s'.introList := by
  cases h with
  | common hc => exact hc.children_spec
  | ref _ => simp
  | irest _ => simp
  | boxSymPos _ _ => simp
  | diaIB _ _ _ _ => simp

/-- `IBStepLiteral` satisfies `StepMonotone`. -/
instance instStepMonotoneIBStepLiteral {P : Type u} {N : Type v} :
    StepMonotone (IBStepLiteral (P := P) (N := N)) :=
  ⟨IBStepLiteral.children_spec⟩

/-- Provability in the literal printed calculus `IBStepLiteral`. -/
def IsProvableIBLiteral {P : Type u} {N : Type v} (φ : HybridFormula P N) : Prop :=
  ∃ (i : N) (T : Tableau P N IBStepLiteral),
    T.rootNom = i ∧ T.rootFormula = φ.neg ∧ T.IsClosed

/-- Symmetric modal formula $p_0 \to \square \diamondsuit p_0$, encoded as
$\neg (p_0 \land \neg \neg \diamondsuit \neg \diamondsuit p_0)$. -/
def symAxiom0 : HybridFormula ℕ ℕ := (HybridFormula.var 0).imp ((HybridFormula.var 0).dia.box)

/-- `symAxiom0` ($p_0 \to \square \diamondsuit p_0$) is valid on all orthomodels. -/
theorem isOrthoValid_symAxiom0 : IsOrthoValid.{0, 0, w} (symAxiom0 : HybridFormula ℕ ℕ) := by
  intro W _ M hortho w
  rw [symAxiom0, HybridModel.satisfies_imp, HybridModel.satisfies_box]
  intro hw v hrv
  exact (HybridModel.satisfies_dia M v _).mpr ⟨w, hortho.2.symm _ _ hrv, hw⟩

/-- `symAxiom0` ($p_0 \to \square \diamondsuit p_0$) is not valid on general (non-symmetric)
Kripke models across any world universe `Type w`. -/
theorem not_isValid_symAxiom0 : ¬ IsValid.{0, 0, w} (symAxiom0 : HybridFormula ℕ ℕ) := by
  let M : HybridModel ℕ ℕ (Fin 2) :=
    { R := {p | p.1 = 0 ∧ p.2 = 1}
      val := fun _ ↦ {x | x = 0}
      nom := fun _ ↦ 0 }
  refine not_isValid_of_finite_countermodel M (w' := 0) ?_
  simp [symAxiom0, HybridModel.satisfies_imp, HybridModel.satisfies_box,
    HybridModel.satisfies_dia, M]

private def symState0 : BranchState ℕ ℕ :=
  BranchState.root 0 symAxiom0.neg

private def symState1 : BranchState ℕ ℕ :=
  symState0.appendItems [⟨0, (HybridFormula.var 0).and (HybridFormula.var 0).dia.box.neg, false⟩]

private def symState2 : BranchState ℕ ℕ :=
  symState1.appendItems [⟨0, .var 0, false⟩, ⟨0, (HybridFormula.var 0).dia.box.neg, false⟩]

private def symState3 : BranchState ℕ ℕ :=
  symState2.appendItems [⟨0, (HybridFormula.var 0).dia.neg.dia, false⟩]

private def symState4 : BranchState ℕ ℕ :=
  symState3.appendItems
    [⟨0, (HybridFormula.nom 1).dia, true⟩, ⟨1, (HybridFormula.var 0).dia.neg, false⟩] [1]

private def symState5 : BranchState ℕ ℕ :=
  symState4.appendItems [⟨0, (HybridFormula.var 0).neg, false⟩]

private theorem symProof_closed :
    ∃ ft : FinTableau ℕ ℕ IBStep (BranchState.root 0 symAxiom0.neg), ft.AllClosed := by
  have h5_cl : IsClosedState symState5 := isClosedState_of_mem
    (by decide : ⟨0, .var 0, false⟩ ∈ symState5.items)
    (by decide : ⟨0, (HybridFormula.var 0).neg, false⟩ ∈ symState5.items)
  have hno_acc3 : ∀ it ∈ symState3.items, it.isAcc = false := by decide
  have hqu3 : IsQuasiUrfather symState3 0 := by
    rw [isQuasiUrfather_def]
    intro j k hne hj hk _
    have hnoGen : ∀ a b, ¬ GenRel symState3 a b := fun a b hab ↦ by
      have hfalse := hno_acc3 _ (genRel_iff.mp hab)
      simp at hfalse
    have hj0 : j = 0 := by
      cases hj with
      | refl => rfl
      | tail _ hstep => exact absurd hstep (hnoGen _ _)
    have hk0 : k = 0 := by
      cases hk with
      | refl => rfl
      | tail _ hstep => exact absurd hstep (hnoGen _ _)
    exact hne (hj0.trans hk0.symm)
  let t5 : FinTableau ℕ ℕ IBStep symState5 := .leaf (Or.inl h5_cl)
  let t4 : FinTableau ℕ ℕ IBStep symState4 :=
    .node ⟨by decide, IBStep.boxSym (i := 1) (j := 0) (ψ := .var 0) (b₁ := false) (b₂ := true)
          (by decide) (by decide),
        fun s' hs' ↦ by
          rw [List.mem_singleton] at hs'; subst hs'
          exact ⟨⟨0, (HybridFormula.var 0).neg, false⟩, by decide, by decide⟩⟩
      fun c ↦ match c with | ⟨0, _⟩ => t5
  let t3 : FinTableau ℕ ℕ IBStep symState3 :=
    .node ⟨by decide, IBStep.diaIB (i := 0) (j := 1) (φ := (HybridFormula.var 0).dia.neg)
          (by decide) hqu3 (by decide) (by
            rintro ⟨j', hj', _⟩
            have hfalse := hno_acc3 _ hj'
            simp at hfalse),
        fun s' hs' ↦ by
          rw [List.mem_singleton] at hs'; subst hs'
          exact ⟨⟨0, (HybridFormula.nom 1).dia, true⟩, by decide, by decide⟩⟩
      fun c ↦ match c with | ⟨0, _⟩ => t4
  let t2 : FinTableau ℕ ℕ IBStep symState2 :=
    .node ⟨by decide, IBStep.common (CommonRuleStep.negNeg (i := 0)
          (φ := (HybridFormula.var 0).dia.neg.dia) (b := false) (by decide)),
        fun s' hs' ↦ by
          rw [List.mem_singleton] at hs'; subst hs'
          exact ⟨⟨0, (HybridFormula.var 0).dia.neg.dia, false⟩, by decide, by decide⟩⟩
      fun c ↦ match c with | ⟨0, _⟩ => t3
  let t1 : FinTableau ℕ ℕ IBStep symState1 :=
    .node ⟨by decide, IBStep.common (CommonRuleStep.andRule (i := 0)
          (φ := .var 0) (ψ := (HybridFormula.var 0).dia.box.neg) (b := false) (by decide)),
        fun s' hs' ↦ by
          rw [List.mem_singleton] at hs'; subst hs'
          exact ⟨⟨0, .var 0, false⟩, by decide, by decide⟩⟩
      fun c ↦ match c with | ⟨0, _⟩ => t2
  let t0 : FinTableau ℕ ℕ IBStep symState0 :=
    .node ⟨by decide, IBStep.common (CommonRuleStep.negNeg (i := 0)
          (φ := (HybridFormula.var 0).and (HybridFormula.var 0).dia.box.neg) (b := false)
          (by decide)),
        fun s' hs' ↦ by
          rw [List.mem_singleton] at hs'; subst hs'
          exact ⟨⟨0, (HybridFormula.var 0).and (HybridFormula.var 0).dia.box.neg, false⟩,
            by decide, by decide⟩⟩
      fun c ↦ match c with | ⟨0, _⟩ => t1
  refine ⟨t0, ?_⟩
  intro ⟨c0, _⟩; match c0 with | 0 => ?_
  intro ⟨c1, _⟩; match c1 with | 0 => ?_
  intro ⟨c2, _⟩; match c2 with | 0 => ?_
  intro ⟨c3, _⟩; match c3 with | 0 => ?_
  intro ⟨c4, _⟩; match c4 with | 0 => ?_
  exact h5_cl

/-- `symAxiom0` is provable in `IBStep` (using `boxSym`). -/
theorem isProvableIB_symAxiom0 : IsProvableIB (symAxiom0 : HybridFormula ℕ ℕ) := by
  obtain ⟨ft, hcl⟩ := symProof_closed
  have hnotocc : ¬ HybridFormula.OccursIn 0 symAxiom0.neg := by
    simp [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def]
  exact ⟨0, ft.toTableau hnotocc, rfl, rfl, ft.toTableau_isClosed hnotocc hcl⟩

private def LitSymAllowed (i₀ : ℕ) (m : ℕ) (it : BranchItem ℕ ℕ) : Prop :=
  it = ⟨i₀, symAxiom0.neg, false⟩ ∨
  it = ⟨i₀, (HybridFormula.var 0).and (HybridFormula.var 0).dia.box.neg, false⟩ ∨
  it = ⟨i₀, .var 0, false⟩ ∨
  it = ⟨i₀, (HybridFormula.var 0).dia.box.neg, false⟩ ∨
  it = ⟨i₀, (HybridFormula.var 0).dia.neg.dia, false⟩ ∨
  it = ⟨i₀, (HybridFormula.nom i₀).dia.neg, false⟩ ∨
  it = ⟨i₀, .nom i₀, false⟩ ∨
  it = ⟨i₀, (HybridFormula.nom m).dia, true⟩ ∨
  it = ⟨m, (HybridFormula.var 0).dia.neg, false⟩ ∨
  it = ⟨m, (HybridFormula.nom m).dia.neg, false⟩ ∨
  it = ⟨m, .nom m, false⟩ ∨
  it = ⟨m, (HybridFormula.nom i₀).neg, false⟩

private def LitSymGood (s : BranchState ℕ ℕ) : Prop :=
  s.rootFormula = symAxiom0.neg ∧
  ((s.introList = [s.rootNom] ∧
      ∀ it ∈ s.items,
        it = ⟨s.rootNom, symAxiom0.neg, false⟩ ∨
        it = ⟨s.rootNom, (HybridFormula.var 0).and (HybridFormula.var 0).dia.box.neg, false⟩ ∨
        it = ⟨s.rootNom, .var 0, false⟩ ∨
        it = ⟨s.rootNom, (HybridFormula.var 0).dia.box.neg, false⟩ ∨
        it = ⟨s.rootNom, (HybridFormula.var 0).dia.neg.dia, false⟩ ∨
        it = ⟨s.rootNom, (HybridFormula.nom s.rootNom).dia.neg, false⟩ ∨
        it = ⟨s.rootNom, .nom s.rootNom, false⟩) ∨
    (∃ m : ℕ, m ≠ s.rootNom ∧ s.introList = [s.rootNom, m] ∧
      ⟨s.rootNom, (HybridFormula.nom m).dia, true⟩ ∈ s.items ∧
      ⟨m, (HybridFormula.var 0).dia.neg, false⟩ ∈ s.items ∧
      ∀ it ∈ s.items, LitSymAllowed s.rootNom m it))

private theorem litSymGood_not_closed {s : BranchState ℕ ℕ} (hg : LitSymGood s) :
    ¬ IsClosedState s := by
  rw [isClosedState_iff, isClosedItems_def]
  rintro ⟨it₁, h₁, it₂, h₂, hnom, hform⟩
  obtain ⟨_, hcase⟩ := hg
  rcases hcase with ⟨_, hall⟩ | ⟨m, hne, _, _, _, hall⟩
  · rcases hall it₁ h₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hall it₂ h₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def]
  · rcases hall it₁ h₁ with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hall it₂ h₂ with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def]

private theorem litSymAllowed_of_base {i₀ m : ℕ} {it : BranchItem ℕ ℕ}
    (h : it = ⟨i₀, symAxiom0.neg, false⟩ ∨
      it = ⟨i₀, (HybridFormula.var 0).and (HybridFormula.var 0).dia.box.neg, false⟩ ∨
      it = ⟨i₀, .var 0, false⟩ ∨
      it = ⟨i₀, (HybridFormula.var 0).dia.box.neg, false⟩ ∨
      it = ⟨i₀, (HybridFormula.var 0).dia.neg.dia, false⟩ ∨
      it = ⟨i₀, (HybridFormula.nom i₀).dia.neg, false⟩ ∨
      it = ⟨i₀, .nom i₀, false⟩) : LitSymAllowed i₀ m it := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))

private theorem litSymGood_step {s : BranchState ℕ ℕ} {children : List (BranchState ℕ ℕ)}
    (hg : LitSymGood s) (hact : ActiveStep IBStepLiteral s children) :
    ∃ c : ℕ, ∃ s' : BranchState ℕ ℕ, children[c]? = some s' ∧ LitSymGood s' := by
  obtain ⟨hrf, hcase⟩ := hg
  cases hstep : hact.2.1 with
  | common hc =>
    rcases hcase with ⟨hintro, hall⟩ | ⟨m, hne, hintro, hm_acc, hm_dia, hall⟩
    · cases hc with
      | negNeg h =>
        refine ⟨0, _, rfl, hrf, Or.inl ⟨by simpa using hintro, fun it hit ↦ ?_⟩⟩
        simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hit
        rcases hit with hit | rfl
        · exact hall it hit
        · rcases hall _ h with heq | heq | heq | heq | heq | heq | heq <;>
            simp_all [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def]
      | andRule h =>
        refine ⟨0, _, rfl, hrf, Or.inl ⟨by simpa using hintro, fun it hit ↦ ?_⟩⟩
        simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hit
        rcases hit with hit | rfl | rfl
        · exact hall it hit
        · rcases hall _ h with heq | heq | heq | heq | heq | heq | heq <;>
            simp_all [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def]
        · rcases hall _ h with heq | heq | heq | heq | heq | heq | heq <;>
            simp_all [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def]
      | negAnd h =>
        rcases hall _ h with heq | heq | heq | heq | heq | heq | heq <;>
          simp_all [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def]
      | negDia h₁ h₂ =>
        rcases hall _ h₂ with heq₂ | heq₂ | heq₂ | heq₂ | heq₂ | heq₂ | heq₂ <;>
          rcases hall _ h₁ with heq₁ | heq₁ | heq₁ | heq₁ | heq₁ | heq₁ | heq₁ <;>
          simp_all [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def]
      | atRule h =>
        rcases hall _ h with heq | heq | heq | heq | heq | heq | heq <;>
          simp_all [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def]
      | negAt h =>
        rcases hall _ h with heq | heq | heq | heq | heq | heq | heq <;>
          simp_all [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def]
      | @idRule i j φ b₂ h₁ h₂ =>
        have hij : i = j := by
          rcases hall _ h₂ with heq | heq | heq | heq | heq | heq | heq <;>
            simp_all [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def]
        subst hij
        refine ⟨0, _, rfl, hrf, Or.inl ⟨by simpa using hintro, fun it hit ↦ ?_⟩⟩
        simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hit
        rcases hit with hit | rfl
        · exact hall it hit
        · exact hall _ h₁
    · cases hc with
      | negNeg h =>
        refine ⟨0, _, rfl, hrf, Or.inr ⟨m, hne, by simpa using hintro,
          List.mem_append_left _ hm_acc, List.mem_append_left _ hm_dia, fun it hit ↦ ?_⟩⟩
        simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hit
        rcases hit with hit | rfl
        · exact hall it hit
        · rcases hall _ h with
            heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq <;>
            simp_all [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def, LitSymAllowed]
      | andRule h =>
        refine ⟨0, _, rfl, hrf, Or.inr ⟨m, hne, by simpa using hintro,
          List.mem_append_left _ hm_acc, List.mem_append_left _ hm_dia, fun it hit ↦ ?_⟩⟩
        simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hit
        rcases hit with hit | rfl | rfl
        · exact hall it hit
        · rcases hall _ h with
            heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq <;>
            simp_all [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def, LitSymAllowed]
        · rcases hall _ h with
            heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq <;>
            simp_all [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def, LitSymAllowed]
      | negAnd h =>
        rcases hall _ h with
          heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq <;>
          simp_all [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def]
      | negDia h₁ h₂ =>
        rcases hall _ h₂ with
          heq₂ | heq₂ | heq₂ | heq₂ | heq₂ | heq₂ | heq₂ | heq₂ | heq₂ | heq₂ | heq₂ | heq₂ <;>
          simp only [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def, BranchItem.mk.injEq,
            HybridFormula.dia.injEq, HybridFormula.nom.injEq, reduceCtorEq, and_false,
            false_and] at heq₂
        rcases heq₂ with ⟨rfl, hj_eq, rfl⟩
        rcases hall _ h₁ with
          heq₁ | heq₁ | heq₁ | heq₁ | heq₁ | heq₁ | heq₁ | heq₁ | heq₁ | heq₁ | heq₁ | heq₁ <;>
          simp only [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def, BranchItem.mk.injEq,
            HybridFormula.neg.injEq, HybridFormula.dia.injEq, reduceCtorEq, hne.symm, and_false,
            false_and, true_and] at heq₁
        rcases heq₁ with ⟨rfl, rfl⟩
        rw [hj_eq]
        refine ⟨0, _, rfl, hrf, Or.inr ⟨m, hne, by simpa using hintro,
          List.mem_append_left _ hm_acc, List.mem_append_left _ hm_dia, fun it hit ↦ ?_⟩⟩
        simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hit
        rcases hit with hit | rfl
        · exact hall it hit
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))
      | atRule h =>
        rcases hall _ h with
          heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq <;>
          simp_all [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def]
      | negAt h =>
        rcases hall _ h with
          heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq <;>
          simp_all [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def]
      | @idRule i j φ b₂ h₁ h₂ =>
        have hij : i = j := by
          rcases hall _ h₂ with
            heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq <;>
            simp_all [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def]
        subst hij
        refine ⟨0, _, rfl, hrf, Or.inr ⟨m, hne, by simpa using hintro,
          List.mem_append_left _ hm_acc, List.mem_append_left _ hm_dia, fun it hit ↦ ?_⟩⟩
        simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hit
        rcases hit with hit | rfl
        · exact hall it hit
        · exact hall _ h₁
  | @ref i hi =>
    rcases hcase with ⟨hintro, hall⟩ | ⟨m, hne, hintro, hm_acc, hm_dia, hall⟩
    · rw [hintro, List.mem_singleton] at hi; subst hi
      refine ⟨0, _, rfl, hrf, Or.inl ⟨by simpa using hintro, fun it hit ↦ ?_⟩⟩
      simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hit
      rcases hit with hit | rfl
      · exact hall it hit
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · refine ⟨0, _, rfl, hrf, Or.inr ⟨m, hne, by simpa using hintro,
        List.mem_append_left _ hm_acc, List.mem_append_left _ hm_dia, fun it hit ↦ ?_⟩⟩
      simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hit
      rcases hit with hit | rfl
      · exact hall it hit
      · rw [hintro, List.mem_cons, List.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
  | @irest i hi =>
    rcases hcase with ⟨hintro, hall⟩ | ⟨m, hne, hintro, hm_acc, hm_dia, hall⟩
    · rw [hintro, List.mem_singleton] at hi; subst hi
      refine ⟨0, _, rfl, hrf, Or.inl ⟨by simpa using hintro, fun it hit ↦ ?_⟩⟩
      simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hit
      rcases hit with hit | rfl
      · exact hall it hit
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · refine ⟨0, _, rfl, hrf, Or.inr ⟨m, hne, by simpa using hintro,
        List.mem_append_left _ hm_acc, List.mem_append_left _ hm_dia, fun it hit ↦ ?_⟩⟩
      simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hit
      rcases hit with hit | rfl
      · exact hall it hit
      · rw [hintro, List.mem_cons, List.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inl rfl)))))))))
  | @boxSymPos i j φ b₁ b₂ h₁ h₂ =>
    rcases hcase with ⟨_, hall⟩ | ⟨m, _, _, _, _, hall⟩
    · rcases hall _ h₁ with heq | heq | heq | heq | heq | heq | heq <;>
        simp_all [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def]
    · rcases hall _ h₁ with
        heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq <;>
        simp_all [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def]
  | @diaIB i j φ h _ hj hno =>
    rcases hcase with ⟨hintro, hall⟩ | ⟨m, _, _, hm_acc, hm_dia, hall⟩
    · rcases hall _ h with heq | heq | heq | heq | heq | heq | heq <;>
        simp only [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def, BranchItem.mk.injEq,
          HybridFormula.dia.injEq, reduceCtorEq, and_false, and_true] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hj_ne : j ≠ s.rootNom := fun heq' ↦ hj (by rw [hintro]; simp [heq'])
      refine ⟨0, _, rfl, hrf, Or.inr ⟨j, hj_ne, by simp [hintro], by simp, by simp,
        fun it hit ↦ ?_⟩⟩
      simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hit
      rcases hit with hit | rfl | rfl
      · exact litSymAllowed_of_base (hall it hit)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    · rcases hall _ h with
        heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq <;>
        simp only [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def, BranchItem.mk.injEq,
          HybridFormula.dia.injEq, Bool.false_eq_true, reduceCtorEq, and_false, and_true] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact absurd ⟨m, hm_acc, hm_dia⟩ hno

/-- `symAxiom0` ($p_0 \to \square \diamondsuit p_0$) is not provable in `IBStepLiteral` (the
literal printed rules without general `boxSym`), showing that the general negated-diamond form
`boxSym` is necessary for completeness. -/
theorem not_isProvableIBLiteral_symAxiom0 :
    ¬ IsProvableIBLiteral (symAxiom0 : HybridFormula ℕ ℕ) := by
  rintro ⟨i₀, T, rfl, hrf, hclosed⟩
  have hintro_root : (BranchState.root T.rootNom T.rootFormula).introList = [T.rootNom] := by
    rw [BranchState.root_introList, hrf]
    have hnil : formulaNominalsList symAxiom0.neg = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun k hk ↦ by
        rw [mem_formulaNominalsList_iff] at hk
        simp [symAxiom0, HybridFormula.imp_def, HybridFormula.box_def] at hk
    rw [hnil]
  have hgood_root : LitSymGood (BranchState.root T.rootNom T.rootFormula) := by
    refine ⟨hrf, Or.inl ⟨hintro_root, fun it hit ↦ ?_⟩⟩
    simp only [BranchState.root_items, List.mem_singleton] at hit
    subst hit
    rw [hrf]
    exact Or.inl rfl
  obtain ⟨Θ, hopen⟩ := T.exists_open_branch_of_invariant LitSymGood hgood_root
    (fun _ hg ↦ litSymGood_not_closed hg)
    (fun _ _ _ _ hg hact ↦ litSymGood_step hg hact)
  exact hopen (hclosed Θ)

/-- The literal printed calculus `IBStepLiteral` is not complete for the class of all
orthoframes across any world universe `Type w`. -/
theorem not_completeness_IBLiteral :
    ¬ ∀ φ : HybridFormula ℕ ℕ, IsOrthoValid.{0, 0, w} φ → IsProvableIBLiteral φ :=
  fun hcomp ↦ not_isProvableIBLiteral_symAxiom0 (hcomp symAxiom0 isOrthoValid_symAxiom0)

private lemma addsNewItem_singleton_lit {s s' : BranchState ℕ ℕ} (it : BranchItem ℕ ℕ)
    (h1 : it ∈ s'.items) (h2 : it ∉ s.items) : AddsNewItem s [s'] := by
  intro t ht; rw [List.mem_singleton] at ht; subst ht; exact ⟨it, h1, h2⟩

private abbrev fig3LitRootFormula : HybridFormula ℕ ℕ :=
  ((HybridFormula.nom 0).and (.var 0)).dia

private abbrev fig3LitTheorem : HybridFormula ℕ ℕ :=
  (HybridFormula.at 0 fig3LitRootFormula).neg

private def fig3LitState0 : BranchState ℕ ℕ := BranchState.root 1 fig3LitTheorem.neg
private def fig3LitState1 : BranchState ℕ ℕ :=
  fig3LitState0.appendItems [⟨1, HybridFormula.at 0 fig3LitRootFormula, false⟩]
private def fig3LitState2 : BranchState ℕ ℕ :=
  fig3LitState1.appendItems [⟨0, fig3LitRootFormula, false⟩]
private def fig3LitState3 : BranchState ℕ ℕ :=
  fig3LitState2.appendItems [⟨0, (HybridFormula.nom 0).dia.neg, false⟩]
private def fig3LitState4 : BranchState ℕ ℕ :=
  fig3LitState3.appendItems
    [⟨0, (HybridFormula.nom 2).dia, true⟩, ⟨2, (HybridFormula.nom 0).and (.var 0), false⟩] [2]
private def fig3LitState5 : BranchState ℕ ℕ :=
  fig3LitState4.appendItems [⟨2, (HybridFormula.nom 2).dia.neg, false⟩]
private def fig3LitState6 : BranchState ℕ ℕ :=
  fig3LitState5.appendItems [⟨2, (HybridFormula.nom 0).neg, false⟩]
private def fig3LitState7 : BranchState ℕ ℕ :=
  fig3LitState6.appendItems [⟨2, HybridFormula.nom 0, false⟩, ⟨2, .var 0, false⟩]

private def fig3LitNode6 : FinTableau ℕ ℕ IBStepLiteral fig3LitState6 :=
  .node ⟨by decide, IBStepLiteral.common (CommonRuleStep.andRule (i := 2)
        (φ := HybridFormula.nom 0) (ψ := .var 0) (b := false) (by decide)),
      addsNewItem_singleton_lit ⟨2, HybridFormula.nom 0, false⟩ (by decide) (by decide)⟩
    fun | ⟨0, _⟩ => .leaf (Or.inl (isClosedState_of_mem
        (by decide : ⟨2, HybridFormula.nom 0, false⟩ ∈ fig3LitState7.items)
        (by decide : ⟨2, (HybridFormula.nom 0).neg, false⟩ ∈ fig3LitState7.items)))

private def fig3LitNode5 : FinTableau ℕ ℕ IBStepLiteral fig3LitState5 :=
  .node ⟨by decide, IBStepLiteral.common (CommonRuleStep.negDia (i := 0) (j := 2)
        (φ := HybridFormula.nom 0) (b₁ := false) (b₂ := true) (by decide) (by decide)),
      addsNewItem_singleton_lit ⟨2, (HybridFormula.nom 0).neg, false⟩ (by decide) (by decide)⟩
    fun | ⟨0, _⟩ => fig3LitNode6

private def fig3LitNode4 : FinTableau ℕ ℕ IBStepLiteral fig3LitState4 :=
  .node ⟨by decide, IBStepLiteral.irest (i := 2) (by decide),
      addsNewItem_singleton_lit ⟨2, (HybridFormula.nom 2).dia.neg, false⟩ (by decide) (by decide)⟩
    fun | ⟨0, _⟩ => fig3LitNode5

private def fig3LitNode3 : FinTableau ℕ ℕ IBStepLiteral fig3LitState3 :=
  .node ⟨by decide, IBStepLiteral.diaIB (i := 0) (j := 2)
        (φ := (HybridFormula.nom 0).and (.var 0)) (by decide) (by decide) (by decide) (by
          rintro ⟨j', hj', _⟩
          have h : ∃ it ∈ fig3LitState3.items, it.isAcc = true := ⟨_, hj', rfl⟩
          revert h; decide),
      addsNewItem_singleton_lit ⟨0, (HybridFormula.nom 2).dia, true⟩ (by decide) (by decide)⟩
    fun | ⟨0, _⟩ => fig3LitNode4

private def fig3LitNode2 : FinTableau ℕ ℕ IBStepLiteral fig3LitState2 :=
  .node ⟨by decide, IBStepLiteral.irest (i := 0) (by decide),
      addsNewItem_singleton_lit ⟨0, (HybridFormula.nom 0).dia.neg, false⟩ (by decide) (by decide)⟩
    fun | ⟨0, _⟩ => fig3LitNode3

private def fig3LitNode1 : FinTableau ℕ ℕ IBStepLiteral fig3LitState1 :=
  .node ⟨by decide, IBStepLiteral.common (CommonRuleStep.atRule (i := 1) (j := 0)
        (φ := fig3LitRootFormula) (b := false) (by decide)),
      addsNewItem_singleton_lit ⟨0, fig3LitRootFormula, false⟩ (by decide) (by decide)⟩
    fun | ⟨0, _⟩ => fig3LitNode2

private def fig3LitTableau : FinTableau ℕ ℕ IBStepLiteral fig3LitState0 :=
  .node ⟨by decide, IBStepLiteral.common (CommonRuleStep.negNeg (i := 1)
        (φ := HybridFormula.at 0 fig3LitRootFormula) (b := false) (by decide)),
      addsNewItem_singleton_lit
        ⟨1, HybridFormula.at 0 fig3LitRootFormula, false⟩ (by decide) (by decide)⟩
    fun | ⟨0, _⟩ => fig3LitNode1

private theorem fig3LitTableau_allClosed : fig3LitTableau.AllClosed := by
  repeat (rintro ⟨c, hc⟩; rcases c with _ | c; swap; exact absurd hc (by simp))
  exact isClosedState_of_mem
    (by decide : ⟨2, HybridFormula.nom 0, false⟩ ∈ fig3LitState7.items)
    (by decide : ⟨2, (HybridFormula.nom 0).neg, false⟩ ∈ fig3LitState7.items)

/-- The Figure 3 formula $\neg @_0 \diamondsuit (0 \land p_0)$ (corresponding to `fig3Theorem`
in `TableauExamplesIB`) is provable in `IBStepLiteral` without using `boxSym` or `boxSymPos`. -/
theorem isProvableIBLiteral_fig3Theorem :
    IsProvableIBLiteral
      ((HybridFormula.at 0 ((HybridFormula.nom 0).and (.var 0)).dia).neg : HybridFormula ℕ ℕ) := by
  have hnotocc : ¬ HybridFormula.OccursIn 1 fig3LitTheorem.neg := by
    simp [fig3LitTheorem, fig3LitRootFormula]
  exact ⟨1, fig3LitTableau.toTableau hnotocc, rfl, rfl,
    fig3LitTableau.toTableau_isClosed hnotocc fig3LitTableau_allClosed⟩

end ErratumCounterexample

end Papers.arxiv_2405_09162
