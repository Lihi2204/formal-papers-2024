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

public import Papers.arxiv_2405_09162.TableauTree

/-!
# Greedy & Finite Tableau Realizations, Provability, and Soundness of `TAB` and `TAB_IB`

Canonical greedy tableau construction (`greedyTableau`), inductive finite tableau trees
(`FinTableau`), provability in $\mathbf{TAB}$ (`IsProvableTAB`) and $\mathbf{TAB}_{\mathbf{IB}}$
(`IsProvableIB`), and soundness of $\mathbf{TAB}$ over all Kripke models (`soundness_K`) and
$\mathbf{TAB}_{\mathbf{IB}}$ over all orthomodels (`soundness_IB`).

## Main declarations

- `Papers.arxiv_2405_09162.greedyTableau`: canonical tableau construction from any step relation
  starting at $@_{i_0} \varphi_0$.
- `Papers.arxiv_2405_09162.FinTableau`, `Papers.arxiv_2405_09162.FinTableau.toTableau`,
  `Papers.arxiv_2405_09162.FinTableau.toTableau_isClosed`: inductive finite tableau trees and
  their closed-tableau embedding.
- `Papers.arxiv_2405_09162.IsProvableTAB`, `Papers.arxiv_2405_09162.IsProvableIB`: tableau
  provability of hybrid formulas in $\mathbf{TAB}$ and $\mathbf{TAB}_{\mathbf{IB}}$.
- `Papers.arxiv_2405_09162.soundness_K`, `Papers.arxiv_2405_09162.soundness_IB`: soundness of
  $\mathbf{TAB}$ and $\mathbf{TAB}_{\mathbf{IB}}$ across all world universes `Type w`.

## Source correspondence

- `main.tex` (`\label{secsyntaxK}`, Definitions `deftableau`,
  `probability`): `greedyTableau`, `FinTableau`, `IsProvableTAB`, `soundness_K`.
- `main.tex` (`\label{subsecconstruct}`, Definition `deftableauIB`):
  `IsProvableIB`, `soundness_IB`.

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2405_09162

universe u v w

section GreedyAndFiniteTableaux

variable {P : Type u} {N : Type v}

/-- Structural greedy node evaluation from any state `s` along child indices `p : List ℕ`. -/
noncomputable def greedyNodeFrom (step : BranchState P N → List (BranchState P N) → Prop)
    (s : BranchState P N) : List ℕ → Option (BranchState P N)
  | [] => some s
  | c :: rest =>
    by
      classical
      exact if h : ∃ children, ActiveStep step s children then
        match (Classical.choose h)[c]? with
        | none => none
        | some s' => greedyNodeFrom step s' rest
      else none

/-- Prefix-closure of `none` for `greedyNodeFrom`. -/
theorem greedyNodeFrom_none_append
    (step : BranchState P N → List (BranchState P N) → Prop)
    (s : BranchState P N) (p : List ℕ) (c : ℕ)
    (hp : greedyNodeFrom step s p = none) :
    greedyNodeFrom step s (p ++ [c]) = none := by
  induction p generalizing s with
  | nil => simp [greedyNodeFrom] at hp
  | cons d rest ih =>
    classical
    simp only [greedyNodeFrom, List.cons_append] at hp ⊢
    split_ifs at hp ⊢ with h
    · cases hget : (Classical.choose h)[d]? with
      | none => rfl
      | some s' =>
        rw [hget] at hp
        exact ih s' hp
    · rfl

/-- Step-transition law for `greedyNodeFrom`. -/
theorem greedyNodeFrom_step
    (step : BranchState P N → List (BranchState P N) → Prop)
    (s₀ : BranchState P N) (p : List ℕ) (s : BranchState P N)
    (hs : greedyNodeFrom step s₀ p = some s) :
    ((∀ c : ℕ, greedyNodeFrom step s₀ (p ++ [c]) = none) ∧
      (IsClosedState s ∨ ¬ ∃ children, step s children ∧ AddsNewItem s children)) ∨
    (∃ children : List (BranchState P N), ActiveStep step s children ∧
      ∀ c : ℕ, greedyNodeFrom step s₀ (p ++ [c]) = children[c]?) := by
  induction p generalizing s₀ with
  | nil =>
    simp only [greedyNodeFrom, Option.some.injEq] at hs
    subst hs
    classical
    by_cases h : ∃ children, ActiveStep step s₀ children
    · right
      refine ⟨Classical.choose h, Classical.choose_spec h, fun c ↦ ?_⟩
      simp only [List.nil_append, greedyNodeFrom, h, ↓reduceDIte]
      cases (Classical.choose h)[c]? <;> rfl
    · left
      refine ⟨fun c ↦ ?_, ?_⟩
      · simp [List.nil_append, greedyNodeFrom, h]
      · by_cases hcl : IsClosedState s₀
        · exact Or.inl hcl
        · exact Or.inr fun ⟨ch, hst, hnew⟩ ↦ h ⟨ch, hcl, hst, hnew⟩
  | cons d rest ih =>
    classical
    simp only [greedyNodeFrom] at hs
    split_ifs at hs with h
    · cases hget : (Classical.choose h)[d]? with
      | none => rw [hget] at hs; cases hs
      | some s' =>
        rw [hget] at hs
        rcases ih s' hs with ⟨hnone, hhalt⟩ | ⟨children, hact, hch⟩
        · left
          refine ⟨fun c ↦ ?_, hhalt⟩
          simp only [List.cons_append, greedyNodeFrom, h, ↓reduceDIte, hget]
          exact hnone c
        · right
          refine ⟨children, hact, fun c ↦ ?_⟩
          simp only [List.cons_append, greedyNodeFrom, h, ↓reduceDIte, hget]
          exact hch c

/-- Canonical greedy tableau constructed from root `@_{i₀} φ₀` for any rule relation `step`. -/
noncomputable def greedyTableau (step : BranchState P N → List (BranchState P N) → Prop)
    (i₀ : N) (φ₀ : HybridFormula P N) (hnotocc : ¬ HybridFormula.OccursIn i₀ φ₀) :
    Tableau P N step where
  rootNom := i₀
  rootFormula := φ₀
  rootNom_not_occursIn := hnotocc
  nodeAt := greedyNodeFrom step (BranchState.root i₀ φ₀)
  nodeAt_nil := rfl
  nodeAt_none_append := greedyNodeFrom_none_append step (BranchState.root i₀ φ₀)
  nodeAt_step := greedyNodeFrom_step step (BranchState.root i₀ φ₀)

/-- Inductive finite tableau tree rooted at an arbitrary branch state `s`. -/
inductive FinTableau (P : Type u) (N : Type v)
    (step : BranchState P N → List (BranchState P N) → Prop) :
    BranchState P N → Type (max u v)
  /-- A terminal leaf state (either closed or admitting no non-redundant `step`). -/
  | leaf {s : BranchState P N}
      (hhalt : IsClosedState s ∨ ¬ ∃ children, step s children ∧ AddsNewItem s children) :
      FinTableau P N step s
  /-- An active internal node expanding `s` into `children`. -/
  | node {s : BranchState P N} {children : List (BranchState P N)}
      (hact : ActiveStep step s children)
      (sub : ∀ c : Fin children.length, FinTableau P N step children[c]) :
      FinTableau P N step s

namespace FinTableau

variable {step : BranchState P N → List (BranchState P N) → Prop}

/-- Address lookup inside a `FinTableau`. -/
def nodeAt {s : BranchState P N} : FinTableau P N step s → List ℕ → Option (BranchState P N)
  | .leaf _, [] => some s
  | .leaf _, _ :: _ => none
  | .node _ _, [] => some s
  | @node _ _ _ _ children _ sub, c :: rest =>
    if hc : c < children.length then (sub ⟨c, hc⟩).nodeAt rest else none

/-- Predicate asserting that every leaf of a `FinTableau` is closed. -/
def AllClosed {s : BranchState P N} : FinTableau P N step s → Prop
  | .leaf _ => IsClosedState s
  | .node _ sub => ∀ c : Fin _, (sub c).AllClosed

/-- Prefix-closure of `none` for `FinTableau.nodeAt`. -/
theorem nodeAt_none_append {s : BranchState P N} (ft : FinTableau P N step s)
    (p : List ℕ) (c : ℕ) (hp : ft.nodeAt p = none) :
    ft.nodeAt (p ++ [c]) = none := by
  induction ft generalizing p with
  | leaf _ =>
    cases p <;> simp [nodeAt] at hp ⊢
  | @node _ _ _ sub ih =>
    cases p with
    | nil => simp [nodeAt] at hp
    | cons d rest =>
      simp only [nodeAt, List.cons_append] at hp ⊢
      split_ifs at hp ⊢ with hd
      · exact ih ⟨d, hd⟩ rest hp
      · rfl

/-- Step-transition law for `FinTableau.nodeAt`. -/
theorem nodeAt_step {s₀ : BranchState P N} (ft : FinTableau P N step s₀)
    (p : List ℕ) (s : BranchState P N) (hs : ft.nodeAt p = some s) :
    ((∀ c : ℕ, ft.nodeAt (p ++ [c]) = none) ∧
      (IsClosedState s ∨ ¬ ∃ children, step s children ∧ AddsNewItem s children)) ∨
    (∃ children : List (BranchState P N), ActiveStep step s children ∧
      ∀ c : ℕ, ft.nodeAt (p ++ [c]) = children[c]?) := by
  induction ft generalizing p with
  | leaf hhalt =>
    cases p with
    | nil =>
      simp only [nodeAt, Option.some.injEq] at hs
      subst hs
      exact Or.inl ⟨fun _ ↦ rfl, hhalt⟩
    | cons _ _ => simp [nodeAt] at hs
  | @node _ children hact sub ih =>
    cases p with
    | nil =>
      simp only [nodeAt, Option.some.injEq] at hs
      subst hs
      refine Or.inr ⟨children, hact, fun c ↦ ?_⟩
      simp only [List.nil_append, nodeAt]
      split_ifs with hc
      · cases sub ⟨c, hc⟩ <;> exact (List.getElem?_eq_getElem hc).symm
      · exact (List.getElem?_eq_none (Nat.not_lt.mp hc)).symm
    | cons d rest =>
      simp only [nodeAt] at hs
      split_ifs at hs with hd
      · rcases ih ⟨d, hd⟩ rest hs with ⟨hnone, hh⟩ | ⟨ch', hact', hch'⟩
        · refine Or.inl ⟨fun c ↦ ?_, hh⟩
          simp [nodeAt, hd, hnone c]
        · refine Or.inr ⟨ch', hact', fun c ↦ ?_⟩
          simp [nodeAt, hd, hch' c]

/-- Embed a `FinTableau` at `BranchState.root i₀ φ₀` into a `Tableau`. -/
def toTableau {i₀ : N} {φ₀ : HybridFormula P N}
    (hnotocc : ¬ HybridFormula.OccursIn i₀ φ₀)
    (ft : FinTableau P N step (BranchState.root i₀ φ₀)) : Tableau P N step where
  rootNom := i₀
  rootFormula := φ₀
  rootNom_not_occursIn := hnotocc
  nodeAt p := ft.nodeAt p
  nodeAt_nil := by cases ft <;> rfl
  nodeAt_none_append := ft.nodeAt_none_append
  nodeAt_step := ft.nodeAt_step

/-- Every branch of `ft.toTableau hnotocc` is closed whenever `ft.AllClosed` holds. -/
theorem toTableau_isClosed [StepMonotone step] {i₀ : N} {φ₀ : HybridFormula P N}
    (hnotocc : ¬ HybridFormula.OccursIn i₀ φ₀)
    (ft : FinTableau P N step (BranchState.root i₀ φ₀)) (hclosed : ft.AllClosed) :
    (ft.toTableau hnotocc).IsClosed := by
  intro Θ
  let T := ft.toTableau hnotocc
  have hex : ∀ {s₀ : BranchState P N} (t : FinTableau P N step s₀), t.AllClosed →
      ∀ p₀ : List ℕ, p₀ ∈ Θ.addrs →
      (∀ r : List ℕ, T.nodeAt (p₀ ++ r) = t.nodeAt r) →
      ∃ q ∈ Θ.addrs, ∃ s : BranchState P N, T.nodeAt q = some s ∧ IsClosedState s := by
    intro s₀ t ht p₀ hp₀ hshift
    induction t generalizing p₀ with
    | @leaf s_leaf _ =>
      refine ⟨p₀, hp₀, s_leaf, ?_, ht⟩
      simpa [nodeAt] using hshift []
    | @node _ children hact sub ih =>
      obtain ⟨hne, _⟩ := StepMonotone.children_spec hact.2.1
      have hc0 : 0 < children.length := List.length_pos_iff.mpr hne
      have his0 : (T.nodeAt (p₀ ++ [0])).isSome := by
        rw [hshift [0]]
        simp only [nodeAt, hc0, ↓reduceDIte]
        cases sub ⟨0, hc0⟩ <;> rfl
      obtain ⟨c', hc'_mem⟩ := Θ.maximal p₀ hp₀ ⟨0, his0⟩
      have his_c' : (T.nodeAt (p₀ ++ [c'])).isSome := Θ.mem_isSome _ hc'_mem
      rw [hshift [c']] at his_c'
      have hc'_lt : c' < children.length := by
        by_contra hge
        simp [nodeAt, hge] at his_c'
      refine ih ⟨c', hc'_lt⟩ (ht ⟨c', hc'_lt⟩) (p₀ ++ [c']) hc'_mem fun r ↦ ?_
      rw [List.append_assoc, hshift ([c'] ++ r)]
      simp [nodeAt, hc'_lt]
  obtain ⟨q, hq, s, hs, ⟨⟨n₁, f₁, b₁⟩, h₁, ⟨n₂, f₂, b₂⟩, h₂, hn, hf⟩⟩ :=
    hex ft hclosed [] Θ.nil_mem (fun _ ↦ rfl)
  dsimp only at hn hf
  subst hn; subst hf
  exact ⟨n₁, f₁, b₁, b₂, ⟨q, hq, s, hs, h₁⟩, ⟨q, hq, s, hs, h₂⟩⟩

end FinTableau

end GreedyAndFiniteTableaux

section ProvabilityAndSoundness

variable {P : Type u} {N : Type v}

/-- Provability of a hybrid formula `φ` in $\mathbf{TAB}$ ($\mathbf{K(@)}$): there exists a fresh
nominal `i` not occurring in `φ` and a closed $\mathbf{TAB}$-tableau with root formula $@_i \neg
\varphi$. -/
def IsProvableTAB (φ : HybridFormula P N) : Prop :=
  ∃ (i : N) (T : Tableau P N KStep), T.rootNom = i ∧ T.rootFormula = φ.neg ∧ T.IsClosed

/-- Definitional expansion of `IsProvableTAB`. -/
lemma isProvableTAB_def (φ : HybridFormula P N) :
    IsProvableTAB φ =
      ∃ (i : N) (T : Tableau P N KStep), T.rootNom = i ∧ T.rootFormula = φ.neg ∧ T.IsClosed := rfl

/-- Provability of a hybrid formula `φ` in $\mathbf{TAB}_{\mathbf{IB}}$ ($\mathbf{IB(@)}$): there
exists a fresh nominal `i` not occurring in `φ` and a closed $\mathbf{TAB}_{\mathbf{IB}}$-tableau
with root formula $@_i \neg \varphi$. -/
def IsProvableIB (φ : HybridFormula P N) : Prop :=
  ∃ (i : N) (T : Tableau P N IBStep), T.rootNom = i ∧ T.rootFormula = φ.neg ∧ T.IsClosed

/-- Definitional expansion of `IsProvableIB`. -/
lemma isProvableIB_def (φ : HybridFormula P N) :
    IsProvableIB φ =
      ∃ (i : N) (T : Tableau P N IBStep), T.rootNom = i ∧ T.rootFormula = φ.neg ∧ T.IsClosed :=
  rfl

/-- A Kripke model `M` satisfies a branch state `s` when every item `@_i ψ` in `s.items` holds at
`M.nom i`. -/
def ModelSatisfiesState {W : Type w} (M : HybridModel P N W) (s : BranchState P N) : Prop :=
  ∀ item ∈ s.items, M.Satisfies (M.nom item.nom) item.formula

/-- Any branch state satisfied by a Kripke model is open. -/
theorem not_isClosedState_of_modelSatisfiesState {W : Type w} {M : HybridModel P N W}
    {s : BranchState P N} (hM : ModelSatisfiesState M s) : ¬ IsClosedState s := by
  rintro ⟨it₁, h₁, it₂, h₂, hnom, hform⟩
  have hs₁ := hM it₁ h₁
  have hs₂ := hM it₂ h₂
  rw [← hnom, hform, HybridModel.satisfies_neg] at hs₂
  exact hs₂ hs₁

private theorem commonRuleStep_preserves_model {W : Type w} {M : HybridModel P N W}
    {s : BranchState P N} {children : List (BranchState P N)}
    (hM : ModelSatisfiesState M s) (hstep : CommonRuleStep s children) :
    ∃ c : ℕ, ∃ s' : BranchState P N, children[c]? = some s' ∧ ModelSatisfiesState M s' := by
  cases hstep with
  | @negNeg i φ b h =>
    refine ⟨0, _, rfl, fun item hitem ↦ ?_⟩
    simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hitem
    rcases hitem with hitem | rfl
    · exact hM item hitem
    · have := hM _ h
      simpa using this
  | @andRule i φ ψ b h =>
    refine ⟨0, _, rfl, fun item hitem ↦ ?_⟩
    simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hitem
    rcases hitem with hitem | rfl | rfl
    · exact hM item hitem
    · exact (HybridModel.satisfies_and M _ φ ψ |>.mp (hM _ h)).1
    · exact (HybridModel.satisfies_and M _ φ ψ |>.mp (hM _ h)).2
  | @negAnd i φ ψ b h =>
    have hn : ¬ M.Satisfies (M.nom i) φ ∨ ¬ M.Satisfies (M.nom i) ψ := by
      have := hM _ h
      rw [HybridModel.satisfies_neg, HybridModel.satisfies_and, not_and_or] at this
      exact this
    rcases hn with hφ | hψ
    · refine ⟨0, _, rfl, fun item hitem ↦ ?_⟩
      simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hitem
      rcases hitem with hitem | rfl
      · exact hM item hitem
      · exact hφ
    · refine ⟨1, _, rfl, fun item hitem ↦ ?_⟩
      simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hitem
      rcases hitem with hitem | rfl
      · exact hM item hitem
      · exact hψ
  | @negDia i j φ b₁ b₂ h₁ h₂ =>
    refine ⟨0, _, rfl, fun item hitem ↦ ?_⟩
    simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hitem
    rcases hitem with hitem | rfl
    · exact hM item hitem
    · have hs₁ := hM _ h₁
      obtain ⟨v, hrv, hv⟩ := HybridModel.satisfies_dia M _ _ |>.mp (hM _ h₂)
      rw [HybridModel.satisfies_nom] at hv; subst hv
      rw [HybridModel.satisfies_neg, HybridModel.satisfies_dia] at hs₁
      exact fun hφ ↦ hs₁ ⟨M.nom j, hrv, hφ⟩
  | @atRule i j φ b h =>
    refine ⟨0, _, rfl, fun item hitem ↦ ?_⟩
    simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hitem
    rcases hitem with hitem | rfl
    · exact hM item hitem
    · exact HybridModel.satisfies_at M _ j φ |>.mp (hM _ h)
  | @negAt i j φ b h =>
    refine ⟨0, _, rfl, fun item hitem ↦ ?_⟩
    simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hitem
    rcases hitem with hitem | rfl
    · exact hM item hitem
    · have hs := hM _ h
      simpa using hs
  | @idRule i j φ b₂ h₁ h₂ =>
    refine ⟨0, _, rfl, fun item hitem ↦ ?_⟩
    simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hitem
    rcases hitem with hitem | rfl
    · exact hM item hitem
    · have hij : M.nom i = M.nom j := HybridModel.satisfies_nom M _ j |>.mp (hM _ h₂)
      simpa [← hij] using hM _ h₁

private theorem dia_step_preserves_model {W : Type w} {M : HybridModel P N W}
    {s : BranchState P N} (hinv : ReachableInv s) (hM : ModelSatisfiesState M s)
    {i j : N} {φ : HybridFormula P N}
    (hdia : ⟨i, .dia φ, false⟩ ∈ s.items) (hj : j ∉ s.introList) :
    ∃ M' : HybridModel P N W, M'.R = M.R ∧
      ModelSatisfiesState M'
        (s.appendItems [⟨i, .dia (.nom j), true⟩, ⟨j, φ, false⟩] [j]) := by
  classical
  obtain ⟨v, hrv, hv⟩ := HybridModel.satisfies_dia M (M.nom i) φ |>.mp (hM _ hdia)
  let M' : HybridModel P N W := { M with nom := Function.update M.nom j v }
  have hi_ne_j : i ≠ j := fun heq ↦ hj (heq ▸ hinv.occurs_mem_introList _ hdia i (Or.inl rfl))
  have hj_not_φ : ¬ HybridFormula.OccursIn j φ := fun hocc ↦
    hj (hinv.occurs_mem_introList _ hdia j (Or.inr hocc))
  refine ⟨M', rfl, fun item hitem ↦ ?_⟩
  simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hitem
  rcases hitem with hitem | rfl | rfl
  · have hkn : item.nom ≠ j := fun heq ↦
      hj (heq ▸ hinv.occurs_mem_introList item hitem item.nom (Or.inl rfl))
    have hkocc : ¬ HybridFormula.OccursIn j item.formula := fun hocc ↦
      hj (hinv.occurs_mem_introList item hitem j (Or.inr hocc))
    have hnom_eq : M'.nom item.nom = M.nom item.nom := Function.update_of_ne hkn _ _
    rw [hnom_eq]
    exact (M.satisfies_updateNom_of_not_occursIn hkocc v (M.nom item.nom)).mpr (hM item hitem)
  · simp only [HybridModel.satisfies_dia, HybridModel.satisfies_nom]
    refine ⟨v, ?_, (Function.update_self j v M.nom).symm⟩
    simpa [M', Function.update_of_ne hi_ne_j] using hrv
  · have hnom_j : M'.nom j = v := Function.update_self j v M.nom
    rw [hnom_j]
    exact (M.satisfies_updateNom_of_not_occursIn hj_not_φ v v).mpr hv

/-- **Soundness of $\mathbf{TAB}$ ($\mathbf{K(@)}$)**: every formula provable in $\mathbf{TAB}$ is
valid on all Kripke models in every world universe `Type w`. -/
theorem soundness_K {φ : HybridFormula P N} (hprov : IsProvableTAB φ) :
    IsValid.{u, v, w} φ := by
  intro W _ M w₀
  by_contra hnot
  obtain ⟨i₀, T, rfl, hrf, hclosed⟩ := hprov
  classical
  have hnotocc_φ : ¬ HybridFormula.OccursIn T.rootNom φ := by
    have := T.rootNom_not_occursIn
    rwa [hrf, HybridFormula.occursIn_neg] at this
  let M₀ : HybridModel P N W := { M with nom := Function.update M.nom T.rootNom w₀ }
  have hroot : ∃ M' : HybridModel P N W,
      ModelSatisfiesState M' (BranchState.root T.rootNom T.rootFormula) := by
    refine ⟨M₀, fun item hitem ↦ ?_⟩
    simp only [BranchState.root_items, List.mem_singleton] at hitem
    subst hitem
    rw [hrf]
    have hnom₀ : M₀.nom T.rootNom = w₀ := Function.update_self T.rootNom w₀ M.nom
    rw [hnom₀, HybridModel.satisfies_neg]
    exact fun hsat ↦ hnot ((M.satisfies_updateNom_of_not_occursIn hnotocc_φ w₀ w₀).mp hsat)
  obtain ⟨Θ, hopen⟩ := T.exists_open_branch_of_invariant
    (fun s ↦ ReachableInv s ∧ ∃ M' : HybridModel P N W, ModelSatisfiesState M' s)
    ⟨ReachableInv.root _ _, hroot⟩
    (fun _ ⟨_, _, hM'⟩ ↦ not_isClosedState_of_modelSatisfiesState hM')
    (fun p s children _ ⟨hinv, M', hM'⟩ hact ↦ by
      cases hst : hact.2.1 with
      | common hc =>
        obtain ⟨c, s', hget, hMs'⟩ := commonRuleStep_preserves_model hM' hc
        exact ⟨c, s', hget, hinv.of_kStep hact.2.1 (List.mem_of_getElem? hget), M', hMs'⟩
      | @negNom i j b h =>
        refine ⟨0, _, rfl, hinv.of_kStep hact.2.1 (List.mem_singleton_self _), M', fun it hit ↦ ?_⟩
        simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hit
        rcases hit with hit | rfl
        · exact hM' it hit
        · rfl
      | dia h hj _ =>
        obtain ⟨M'', _, hM''⟩ := dia_step_preserves_model hinv hM' h hj
        exact ⟨0, _, rfl, hinv.of_kStep hact.2.1 (List.mem_singleton_self _), M'', hM''⟩)
  exact hopen (hclosed Θ)

/-- **Soundness of $\mathbf{TAB}_{\mathbf{IB}}$ ($\mathbf{IB(@)}$)**: every formula provable in
$\mathbf{TAB}_{\mathbf{IB}}$ is valid on all orthomodels in every world universe `Type w`. -/
theorem soundness_IB {φ : HybridFormula P N} (hprov : IsProvableIB φ) :
    IsOrthoValid.{u, v, w} φ := by
  intro W _ M hortho w₀
  by_contra hnot
  obtain ⟨i₀, T, rfl, hrf, hclosed⟩ := hprov
  classical
  have hnotocc_φ : ¬ HybridFormula.OccursIn T.rootNom φ := by
    have := T.rootNom_not_occursIn
    rwa [hrf, HybridFormula.occursIn_neg] at this
  let M₀ : HybridModel P N W := { M with nom := Function.update M.nom T.rootNom w₀ }
  have hortho₀ : IsOrthomodel M₀ := hortho
  have hroot : ∃ M' : HybridModel P N W, IsOrthomodel M' ∧
      ModelSatisfiesState M' (BranchState.root T.rootNom T.rootFormula) := by
    refine ⟨M₀, hortho₀, fun item hitem ↦ ?_⟩
    simp only [BranchState.root_items, List.mem_singleton] at hitem
    subst hitem
    rw [hrf]
    have hnom₀ : M₀.nom T.rootNom = w₀ := Function.update_self T.rootNom w₀ M.nom
    rw [hnom₀, HybridModel.satisfies_neg]
    exact fun hsat ↦ hnot ((M.satisfies_updateNom_of_not_occursIn hnotocc_φ w₀ w₀).mp hsat)
  obtain ⟨Θ, hopen⟩ := T.exists_open_branch_of_invariant
    (fun s ↦ ReachableInv s ∧
      ∃ M' : HybridModel P N W, IsOrthomodel M' ∧ ModelSatisfiesState M' s)
    ⟨ReachableInv.root _ _, hroot⟩
    (fun _ ⟨_, _, _, hM'⟩ ↦ not_isClosedState_of_modelSatisfiesState hM')
    (fun p s children _ ⟨hinv, M', hortho', hM'⟩ hact ↦ by
      cases hact.2.1 with
      | common hc =>
        obtain ⟨c, s', hget, hMs'⟩ := commonRuleStep_preserves_model hM' hc
        exact ⟨c, s', hget, hinv.of_ibStep hact.2.1 (List.mem_of_getElem? hget),
          M', hortho', hMs'⟩
      | ref _ =>
        refine ⟨0, _, rfl, hinv.of_ibStep hact.2.1 (List.mem_singleton_self _),
          M', hortho', fun it hit ↦ ?_⟩
        simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hit
        rcases hit with hit | rfl
        · exact hM' it hit
        · rfl
      | @irest i _ =>
        refine ⟨0, _, rfl, hinv.of_ibStep hact.2.1 (List.mem_singleton_self _),
          M', hortho', fun it hit ↦ ?_⟩
        simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hit
        rcases hit with hit | rfl
        · exact hM' it hit
        · rw [HybridModel.satisfies_neg, HybridModel.satisfies_dia]
          rintro ⟨v, hrv, hv⟩
          rw [HybridModel.satisfies_nom] at hv; subst hv
          exact hortho'.1.irrefl _ hrv
      | @boxSymPos i j ψ b₁ b₂ h₁ h₂ =>
        refine ⟨0, _, rfl, hinv.of_ibStep hact.2.1 (List.mem_singleton_self _),
          M', hortho', fun it hit ↦ ?_⟩
        simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hit
        rcases hit with hit | rfl
        · exact hM' it hit
        · have hbox := HybridModel.satisfies_box M' _ ψ |>.mp (hM' _ h₁)
          obtain ⟨v, hrv, hv⟩ := HybridModel.satisfies_dia M' _ _ |>.mp (hM' _ h₂)
          rw [HybridModel.satisfies_nom] at hv; subst hv
          exact hbox (M'.nom j) (hortho'.2.symm _ _ hrv)
      | @boxSym i j ψ b₁ b₂ h₁ h₂ =>
        refine ⟨0, _, rfl, hinv.of_ibStep hact.2.1 (List.mem_singleton_self _),
          M', hortho', fun it hit ↦ ?_⟩
        simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hit
        rcases hit with hit | rfl
        · exact hM' it hit
        · have hndia := hM' _ h₁
          obtain ⟨v, hrv, hv⟩ := HybridModel.satisfies_dia M' _ _ |>.mp (hM' _ h₂)
          rw [HybridModel.satisfies_nom] at hv; subst hv
          rw [HybridModel.satisfies_neg, HybridModel.satisfies_dia] at hndia
          exact fun hψ ↦ hndia ⟨M'.nom j, hortho'.2.symm _ _ hrv, hψ⟩
      | diaIB h _ hj _ =>
        obtain ⟨M'', hR_eq, hM''⟩ := dia_step_preserves_model hinv hM' h hj
        have hortho'' : IsOrthomodel M'' := by
          rw [isOrthomodel_def, hR_eq]
          exact hortho'
        exact ⟨0, _, rfl, hinv.of_ibStep hact.2.1 (List.mem_singleton_self _),
          M'', hortho'', hM''⟩)
  exact hopen (hclosed Θ)

end ProvabilityAndSoundness

end Papers.arxiv_2405_09162
