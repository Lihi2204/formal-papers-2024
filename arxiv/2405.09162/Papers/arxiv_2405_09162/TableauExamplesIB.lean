module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, Tsubasa Takagi, "Complete
   and Terminating Tableau Calculus for Undirected Graph", arXiv:2405.09162 (v3),
   https://arxiv.org/abs/2405.09162v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09162.TableauExamples

/-!
# Worked $\mathbf{TAB}_{\mathbf{IB}}$ Examples, Branch Models, and Bulldozing

Concrete worked examples for $\mathbf{TAB}_{\mathbf{IB}}$ termination via restriction $(D)$,
closed tableaux via the irreflexivity rule $(I)$, reflexive branch models on identity urfathers,
and bulldozing into irreflexive symmetric orthomodels, verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_09162.fig2Prefix15`, `Papers.arxiv_2405_09162.fig2Prefix15_items_length`,
  `Papers.arxiv_2405_09162.fig2Prefix15_reachable_ib`,
  `Papers.arxiv_2405_09162.fig2Prefix15_reachableInv`,
  `Papers.arxiv_2405_09162.trueFinset_fig2Prefix15_i1`,
  `Papers.arxiv_2405_09162.trueFinset_fig2Prefix15_i3`,
  `Papers.arxiv_2405_09162.isTwin_fig2Prefix15`,
  `Papers.arxiv_2405_09162.not_isQuasiUrfather_fig2Prefix15_i3`,
  `Papers.arxiv_2405_09162.not_diaIB_fig2Prefix15_i3`: 15-item prefix where restriction $(D)$
  blocks expansion at twin nominal `4`.
- `Papers.arxiv_2405_09162.fig3RootFormula`, `Papers.arxiv_2405_09162.fig3Theorem`,
  `Papers.arxiv_2405_09162.fig3Tableau`, `Papers.arxiv_2405_09162.fig3Tableau_allClosed`,
  `Papers.arxiv_2405_09162.isProvableIB_fig3Theorem`,
  `Papers.arxiv_2405_09162.isOrthoValid_fig3Theorem`: closed $\mathbf{TAB}_{\mathbf{IB}}$-tableau
  using $(I)$, provability, and orthomodel validity of $\neg @_0 \diamondsuit (0 \land p_0)$.
- `Papers.arxiv_2405_09162.fig4SatState`, `Papers.arxiv_2405_09162.fig4SatState_reachableInv`,
  `Papers.arxiv_2405_09162.fig4SatState_isOpen`,
  `Papers.arxiv_2405_09162.fig4SatState_isSaturatedIB`,
  `Papers.arxiv_2405_09162.fig4_identityUrfathers`,
  `Papers.arxiv_2405_09162.fig4_isIdentityUrfather_iff`,
  `Papers.arxiv_2405_09162.fig4_natCard_urfatherWorld`,
  `Papers.arxiv_2405_09162.fig4_branchModel_R_edges`,
  `Papers.arxiv_2405_09162.fig5_bulldozeModel_isOrthomodel`,
  `Papers.arxiv_2405_09162.fig4_satisfies_dia_nom2`,
  `Papers.arxiv_2405_09162.fig5_not_satisfies_dia_nom2`: saturated 3-world reflexive branch
  model, its 4-world irreflexive symmetric bulldozed orthomodel, and non-preservation of
  $\diamondsuit i_1$.

## Source correspondence

- `main.tex` (`\label{subsecterm}`, Example 3, lines 494–496):
  `fig2Prefix15`, `fig2Prefix15_reachable_ib`, `trueFinset_fig2Prefix15_i1`,
  `trueFinset_fig2Prefix15_i3`, `isTwin_fig2Prefix15`, `not_isQuasiUrfather_fig2Prefix15_i3`,
  `not_diaIB_fig2Prefix15_i3`.
- `main.tex` (`\label{subsecconstruct}`, Example 2 and Figure 3
  `tabirr`, lines 384–402): `fig3RootFormula`, `fig3Theorem`, `fig3Tableau`,
  `fig3Tableau_allClosed`, `isProvableIB_fig3Theorem`, `isOrthoValid_fig3Theorem`.
- `main.tex` (`\label{subseccomp}`, Example 4 and Figure 4
  `figrefpoint`, lines 669–693; Example 5 and Figure 5 `figbulldoze`, lines 727–753):
  `fig4SatState`, `fig4SatState_isSaturatedIB`, `fig4_identityUrfathers`,
  `fig4_isIdentityUrfather_iff`, `fig4_natCard_urfatherWorld`, `fig4_branchModel_R_edges`,
  `fig5_bulldozeModel_isOrthomodel`, `fig4_satisfies_dia_nom2`, `fig5_not_satisfies_dia_nom2`.

## Formalization notes

None in this module. (See `Papers/arxiv_2405_09162/README.md` (`## Formalization Notes`) for the
$[\square_{\mathit{sym}}]$ rule formulation note in Section 3.1.)
-/

public section

namespace Papers.arxiv_2405_09162

universe w

private lemma addsNewItem_singleton {s s' : BranchState ℕ ℕ} (it : BranchItem ℕ ℕ)
    (h1 : it ∈ s'.items) (h2 : it ∉ s.items) : AddsNewItem s [s'] := by
  intro t ht; rw [List.mem_singleton] at ht; subst ht; exact ⟨it, h1, h2⟩

private def isSubformulaBool (ψ : HybridFormula ℕ ℕ) : HybridFormula ℕ ℕ → Bool
  | .var p => decide (ψ = .var p)
  | .nom i => decide (ψ = .nom i)
  | .neg φ => decide (ψ = .neg φ) || isSubformulaBool ψ φ
  | .and φ₁ φ₂ => decide (ψ = .and φ₁ φ₂) || isSubformulaBool ψ φ₁ || isSubformulaBool ψ φ₂
  | .dia φ => decide (ψ = .dia φ) || isSubformulaBool ψ φ
  | .at i φ => decide (ψ = .at i φ) || isSubformulaBool ψ φ

private theorem isSubformulaBool_eq_true (ψ φ : HybridFormula ℕ ℕ) :
    isSubformulaBool ψ φ = true ↔ HybridFormula.IsSubformula ψ φ := by
  induction φ with
  | var _ | nom _ => simp [isSubformulaBool]
  | neg _ ih | dia _ ih | «at» _ _ ih => simp [isSubformulaBool, ih]
  | and _ _ ih₁ ih₂ => simp [isSubformulaBool, ih₁, ih₂, or_assoc]

private def isQuasiSubformulaBool (φ ψ : HybridFormula ℕ ℕ) : Bool :=
  isSubformulaBool φ ψ || match φ with | .neg χ => isSubformulaBool χ ψ | _ => false

private theorem isQuasiSubformulaBool_eq_true (φ ψ : HybridFormula ℕ ℕ) :
    isQuasiSubformulaBool φ ψ = true ↔ HybridFormula.IsQuasiSubformula φ ψ := by
  rw [HybridFormula.isQuasiSubformula_def]
  cases φ <;> simp [isQuasiSubformulaBool, isSubformulaBool_eq_true]

private theorem trueFinset_of_list (s : BranchState ℕ ℕ) (k : ℕ) (L : List (HybridFormula ℕ ℕ))
    (h1 : ∀ it ∈ s.items, it.nom = k →
      isQuasiSubformulaBool it.formula s.rootFormula = true → it.formula ∈ L)
    (h2 : ∀ φ ∈ L, (∃ fl : Bool, ⟨k, φ, fl⟩ ∈ s.items) ∧
      isQuasiSubformulaBool φ s.rootFormula = true) :
    trueFinset s k = L.toFinset := by
  ext φ
  rw [mem_trueFinset_iff, mem_trueSet_iff, ← isQuasiSubformulaBool_eq_true, List.mem_toFinset]
  exact ⟨fun ⟨⟨fl, hm⟩, hq⟩ ↦ h1 ⟨k, φ, fl⟩ hm rfl hq, h2 φ⟩

section Fig2PrefixTermination

/-- The 15-item prefix state where restriction $(D)$ halts expansion at nominal `4`. -/
def fig2Prefix15 : BranchState ℕ ℕ := fig2State 9

/-- Exact 15-item count of `fig2Prefix15`. -/
theorem fig2Prefix15_items_length : fig2Prefix15.items.length = 15 := by decide

/-- Reachability of `fig2Prefix15` from the root state under `IBStep` (using no `ref` or `irest`
steps). -/
theorem fig2Prefix15_reachable_ib :
    ∀ k : ℕ, k < 9 →
      ∃ children : List (BranchState ℕ ℕ),
        IBStep (fig2State k) children ∧ AddsNewItem (fig2State k) children ∧
          fig2State (k + 1) ∈ children := by
  intro k hk
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · exact ⟨_, IBStep.common (CommonRuleStep.andRule (b := false) (by decide)),
      addsNewItem_singleton ⟨0, (HybridFormula.nom 1).dia.dia, false⟩ (by decide) (by decide),
      List.mem_singleton_self _⟩
  · refine ⟨_, IBStep.diaIB (i := 0) (j := 2) (φ := (HybridFormula.nom 1).dia)
        (by decide) (by decide) (by decide) ?_,
      addsNewItem_singleton ⟨0, (HybridFormula.nom 2).dia, true⟩ (by decide) (by decide),
      List.mem_singleton_self _⟩
    rintro ⟨j', hj', _⟩
    have h : ∃ it ∈ (fig2State 1).items, it.isAcc = true := ⟨_, hj', rfl⟩
    revert h; decide
  · exact ⟨_, IBStep.common (CommonRuleStep.atRule (i := 0) (b := false) (by decide)),
      addsNewItem_singleton ⟨1, (HybridFormula.nom 1).dia.dia.box, false⟩ (by decide) (by decide),
      List.mem_singleton_self _⟩
  · refine ⟨_, IBStep.diaIB (i := 2) (j := 3) (φ := HybridFormula.nom 1)
        (by decide) (by decide) (by decide) ?_,
      addsNewItem_singleton ⟨2, (HybridFormula.nom 3).dia, true⟩ (by decide) (by decide),
      List.mem_singleton_self _⟩
    rintro ⟨j', hj', _⟩
    have h : ∃ it ∈ (fig2State 3).items, it.nom = 2 ∧ it.isAcc = true := ⟨_, hj', rfl, rfl⟩
    revert h; decide
  · exact ⟨_, IBStep.boxSymPos (i := 1) (j := 2) (b₁ := false) (b₂ := false)
        (by decide) (by decide),
      addsNewItem_singleton ⟨2, (HybridFormula.nom 1).dia.dia, false⟩ (by decide) (by decide),
      List.mem_singleton_self _⟩
  · exact ⟨_, IBStep.common (CommonRuleStep.idRule (i := 3) (j := 1) (b₂ := false)
        (by decide) (by decide)),
      addsNewItem_singleton ⟨1, HybridFormula.nom 1, false⟩ (by decide) (by decide),
      List.mem_singleton_self _⟩
  · refine ⟨_, IBStep.diaIB (i := 2) (j := 4) (φ := (HybridFormula.nom 1).dia)
        (by decide) (by decide) (by decide) ?_,
      addsNewItem_singleton ⟨2, (HybridFormula.nom 4).dia, true⟩ (by decide) (by decide),
      List.mem_singleton_self _⟩
    rintro ⟨j', hj', h2⟩
    have hacc : ∀ it ∈ (fig2State 6).items,
        it.nom = 2 → it.isAcc = true → it.formula = (HybridFormula.nom 3).dia := by decide
    have h3 : (HybridFormula.nom j').dia = (HybridFormula.nom 3).dia := hacc _ hj' rfl rfl
    injection h3 with h3'; injection h3' with hj3; subst hj3
    exact absurd h2 (by decide)
  · refine ⟨_, IBStep.diaIB (i := 4) (j := 5) (φ := HybridFormula.nom 1)
        (by decide) (by decide) (by decide) ?_,
      addsNewItem_singleton ⟨4, (HybridFormula.nom 5).dia, true⟩ (by decide) (by decide),
      List.mem_singleton_self _⟩
    rintro ⟨j', hj', _⟩
    have h : ∃ it ∈ (fig2State 7).items, it.nom = 4 ∧ it.isAcc = true := ⟨_, hj', rfl, rfl⟩
    revert h; decide
  · exact ⟨_, IBStep.boxSymPos (i := 1) (j := 4) (b₁ := false) (b₂ := false)
        (by decide) (by decide),
      addsNewItem_singleton ⟨4, (HybridFormula.nom 1).dia.dia, false⟩ (by decide) (by decide),
      List.mem_singleton_self _⟩
  · omega

/-- `fig2Prefix15` satisfies `ReachableInv`. -/
theorem fig2Prefix15_reachableInv : ReachableInv fig2Prefix15 := by
  have h : ∀ k : ℕ, k ≤ 9 → ReachableInv (fig2State k) := by
    intro k hk
    induction k with
    | zero => exact ReachableInv.root 0 fig2RootFormula
    | succ k ih =>
      obtain ⟨ch, hstep, _, hmem⟩ := fig2Prefix15_reachable_ib k (Nat.lt_of_succ_le hk)
      exact (ih (Nat.le_of_succ_le hk)).of_ibStep hstep hmem
  exact h 9 le_rfl

/-- True quasi-subformula set $T^\Theta(2) = \{\diamondsuit 1, \diamondsuit \diamondsuit 1\}$ on
`fig2Prefix15`. -/
theorem trueFinset_fig2Prefix15_i1 :
    trueFinset fig2Prefix15 2 = {(HybridFormula.nom 1).dia, (HybridFormula.nom 1).dia.dia} := by
  simpa using trueFinset_of_list fig2Prefix15 2
    [(HybridFormula.nom 1).dia, (HybridFormula.nom 1).dia.dia] (by decide) (by decide)

/-- True quasi-subformula set $T^\Theta(4) = \{\diamondsuit 1, \diamondsuit \diamondsuit 1\}$ on
`fig2Prefix15`. -/
theorem trueFinset_fig2Prefix15_i3 :
    trueFinset fig2Prefix15 4 = {(HybridFormula.nom 1).dia, (HybridFormula.nom 1).dia.dia} := by
  simpa using trueFinset_of_list fig2Prefix15 4
    [(HybridFormula.nom 1).dia, (HybridFormula.nom 1).dia.dia] (by decide) (by decide)

/-- Nominals `2` ($i_1$) and `4` ($i_3$) are twins on `fig2Prefix15`. -/
theorem isTwin_fig2Prefix15 : IsTwin fig2Prefix15 2 4 :=
  isTwin_iff_trueFinset_eq.mpr
    (trueFinset_fig2Prefix15_i1.trans trueFinset_fig2Prefix15_i3.symm)

/-- Nominal `4` ($i_3$) is not a quasi-urfather on `fig2Prefix15`, blocking `IBStep.diaIB` on
$@_{4} \diamondsuit \diamondsuit 1$. -/
theorem not_isQuasiUrfather_fig2Prefix15_i3 : ¬ IsQuasiUrfather fig2Prefix15 4 := by
  rw [isQuasiUrfather_def]; intro hq
  have h24 : GenRel fig2Prefix15 2 4 := genRel_iff.mpr (by decide)
  exact hq 2 4 (by omega) (Relation.ReflTransGen.single h24) Relation.ReflTransGen.refl
    isTwin_fig2Prefix15

/-- No `IBStep.diaIB` rule can expand $@_4 \diamondsuit \diamondsuit 1$ on `fig2Prefix15`
because nominal `4` fails the quasi-urfather condition $(D)$. -/
theorem not_diaIB_fig2Prefix15_i3 :
    ¬ ∃ j : ℕ,
      ⟨4, (HybridFormula.nom 1).dia.dia, false⟩ ∈ fig2Prefix15.items ∧
      IsQuasiUrfather fig2Prefix15 4 ∧
      j ∉ fig2Prefix15.introList :=
  fun ⟨_, _, hqu, _⟩ ↦ not_isQuasiUrfather_fig2Prefix15_i3 hqu

end Fig2PrefixTermination

section Fig3ClosedTableau

/-- Formula $\diamondsuit (0 \land p_0)$ whose branch closes via $(I)$. -/
def fig3RootFormula : HybridFormula ℕ ℕ := ((HybridFormula.nom 0).and (.var 0)).dia

/-- Formula $\neg @_0 \diamondsuit (0 \land p_0)$ proved valid on orthomodels. -/
def fig3Theorem : HybridFormula ℕ ℕ := (HybridFormula.at 0 fig3RootFormula).neg

private def fig3State0 : BranchState ℕ ℕ := BranchState.root 1 fig3Theorem.neg
private def fig3State1 : BranchState ℕ ℕ :=
  fig3State0.appendItems [⟨1, HybridFormula.at 0 fig3RootFormula, false⟩]
private def fig3State2 : BranchState ℕ ℕ :=
  fig3State1.appendItems [⟨0, fig3RootFormula, false⟩]
private def fig3State3 : BranchState ℕ ℕ :=
  fig3State2.appendItems [⟨0, (HybridFormula.nom 0).dia.neg, false⟩]
private def fig3State4 : BranchState ℕ ℕ :=
  fig3State3.appendItems
    [⟨0, (HybridFormula.nom 2).dia, true⟩, ⟨2, (HybridFormula.nom 0).and (.var 0), false⟩] [2]
private def fig3State5 : BranchState ℕ ℕ :=
  fig3State4.appendItems [⟨2, (HybridFormula.nom 2).dia.neg, false⟩]
private def fig3State6 : BranchState ℕ ℕ :=
  fig3State5.appendItems [⟨2, (HybridFormula.nom 0).neg, false⟩]
private def fig3State7 : BranchState ℕ ℕ :=
  fig3State6.appendItems [⟨2, HybridFormula.nom 0, false⟩, ⟨2, .var 0, false⟩]

private def fig3Node6 : FinTableau ℕ ℕ IBStep fig3State6 :=
  .node ⟨by decide, IBStep.common (CommonRuleStep.andRule (i := 2) (φ := HybridFormula.nom 0)
        (ψ := .var 0) (b := false) (by decide)),
      addsNewItem_singleton ⟨2, HybridFormula.nom 0, false⟩ (by decide) (by decide)⟩
    fun | ⟨0, _⟩ => .leaf (Or.inl (isClosedState_of_mem
        (by decide : ⟨2, HybridFormula.nom 0, false⟩ ∈ fig3State7.items)
        (by decide : ⟨2, (HybridFormula.nom 0).neg, false⟩ ∈ fig3State7.items)))

private def fig3Node5 : FinTableau ℕ ℕ IBStep fig3State5 :=
  .node ⟨by decide, IBStep.common (CommonRuleStep.negDia (i := 0) (j := 2)
        (φ := HybridFormula.nom 0) (b₁ := false) (b₂ := true) (by decide) (by decide)),
      addsNewItem_singleton ⟨2, (HybridFormula.nom 0).neg, false⟩ (by decide) (by decide)⟩
    fun | ⟨0, _⟩ => fig3Node6

private def fig3Node4 : FinTableau ℕ ℕ IBStep fig3State4 :=
  .node ⟨by decide, IBStep.irest (i := 2) (by decide),
      addsNewItem_singleton ⟨2, (HybridFormula.nom 2).dia.neg, false⟩ (by decide) (by decide)⟩
    fun | ⟨0, _⟩ => fig3Node5

private def fig3Node3 : FinTableau ℕ ℕ IBStep fig3State3 :=
  .node ⟨by decide, IBStep.diaIB (i := 0) (j := 2)
        (φ := (HybridFormula.nom 0).and (.var 0)) (by decide) (by decide) (by decide) (by
          rintro ⟨j', hj', _⟩
          have h : ∃ it ∈ fig3State3.items, it.isAcc = true := ⟨_, hj', rfl⟩
          revert h; decide),
      addsNewItem_singleton ⟨0, (HybridFormula.nom 2).dia, true⟩ (by decide) (by decide)⟩
    fun | ⟨0, _⟩ => fig3Node4

private def fig3Node2 : FinTableau ℕ ℕ IBStep fig3State2 :=
  .node ⟨by decide, IBStep.irest (i := 0) (by decide),
      addsNewItem_singleton ⟨0, (HybridFormula.nom 0).dia.neg, false⟩ (by decide) (by decide)⟩
    fun | ⟨0, _⟩ => fig3Node3

private def fig3Node1 : FinTableau ℕ ℕ IBStep fig3State1 :=
  .node ⟨by decide, IBStep.common (CommonRuleStep.atRule (i := 1) (j := 0)
        (φ := fig3RootFormula) (b := false) (by decide)),
      addsNewItem_singleton ⟨0, fig3RootFormula, false⟩ (by decide) (by decide)⟩
    fun | ⟨0, _⟩ => fig3Node2

/-- Explicit closed `FinTableau` proving $\neg @_0 \diamondsuit (0 \land p_0)$ from root nominal
`1`. -/
def fig3Tableau : FinTableau ℕ ℕ IBStep (BranchState.root 1 fig3Theorem.neg) :=
  .node ⟨by decide, IBStep.common (CommonRuleStep.negNeg (i := 1)
        (φ := HybridFormula.at 0 fig3RootFormula) (b := false) (by decide)),
      addsNewItem_singleton ⟨1, HybridFormula.at 0 fig3RootFormula, false⟩ (by decide) (by decide)⟩
    fun | ⟨0, _⟩ => fig3Node1

/-- All leaves of `fig3Tableau` are closed. -/
theorem fig3Tableau_allClosed : fig3Tableau.AllClosed := by
  repeat (rintro ⟨c, hc⟩; rcases c with _ | c; swap; exact absurd hc (by simp))
  exact isClosedState_of_mem
    (by decide : ⟨2, HybridFormula.nom 0, false⟩ ∈ fig3State7.items)
    (by decide : ⟨2, (HybridFormula.nom 0).neg, false⟩ ∈ fig3State7.items)

/-- `fig3Theorem` ($\neg @_0 \diamondsuit (0 \land p_0)$) is provable in
$\mathbf{TAB}_{\mathbf{IB}}$. -/
theorem isProvableIB_fig3Theorem : IsProvableIB fig3Theorem := by
  have hnotocc : ¬ HybridFormula.OccursIn 1 fig3Theorem.neg := by
    simp [fig3Theorem, fig3RootFormula]
  exact ⟨1, fig3Tableau.toTableau hnotocc, rfl, rfl,
    fig3Tableau.toTableau_isClosed hnotocc fig3Tableau_allClosed⟩

/-- `fig3Theorem` ($\neg @_0 \diamondsuit (0 \land p_0)$) is valid on every orthomodel. -/
theorem isOrthoValid_fig3Theorem : IsOrthoValid.{0, 0, w} fig3Theorem :=
  soundness_IB isProvableIB_fig3Theorem

end Fig3ClosedTableau

section Fig4AndFig5Models

private def fig4SatExtra : List (BranchItem ℕ ℕ) :=
  [ ⟨0, HybridFormula.nom 0, false⟩, ⟨0, (HybridFormula.nom 0).dia.neg, false⟩,
    ⟨1, (HybridFormula.nom 1).dia.neg, false⟩, ⟨2, HybridFormula.nom 2, false⟩,
    ⟨2, (HybridFormula.nom 2).dia.neg, false⟩, ⟨3, HybridFormula.nom 3, false⟩,
    ⟨3, (HybridFormula.nom 3).dia.neg, false⟩, ⟨4, HybridFormula.nom 4, false⟩,
    ⟨4, (HybridFormula.nom 4).dia.neg, false⟩, ⟨5, HybridFormula.nom 5, false⟩,
    ⟨5, (HybridFormula.nom 5).dia.neg, false⟩,
    ⟨2, (HybridFormula.nom 1).dia.dia.neg.neg, false⟩,
    ⟨4, (HybridFormula.nom 1).dia.dia.neg.neg, false⟩,
    ⟨2, (HybridFormula.nom 0).neg, false⟩, ⟨2, (HybridFormula.nom 1).neg, false⟩,
    ⟨4, (HybridFormula.nom 1).neg, false⟩, ⟨0, (HybridFormula.nom 2).neg, false⟩,
    ⟨1, (HybridFormula.nom 2).neg, false⟩, ⟨3, (HybridFormula.nom 2).neg, false⟩,
    ⟨4, (HybridFormula.nom 2).neg, false⟩, ⟨1, HybridFormula.nom 3, false⟩,
    ⟨2, (HybridFormula.nom 3).neg, false⟩, ⟨1, (HybridFormula.nom 3).dia.neg, false⟩,
    ⟨2, (HybridFormula.nom 4).neg, false⟩, ⟨1, (HybridFormula.nom 4).neg, false⟩,
    ⟨5, (HybridFormula.nom 4).neg, false⟩, ⟨1, HybridFormula.nom 5, false⟩,
    ⟨4, (HybridFormula.nom 5).neg, false⟩, ⟨1, (HybridFormula.nom 5).dia.neg, false⟩,
    ⟨3, (HybridFormula.nom 1).dia.dia.box, false⟩,
    ⟨5, (HybridFormula.nom 1).dia.dia.box, false⟩,
    ⟨3, (HybridFormula.nom 1).dia.neg, false⟩, ⟨5, (HybridFormula.nom 1).dia.neg, false⟩,
    ⟨5, (HybridFormula.nom 2).neg, false⟩, ⟨5, HybridFormula.nom 3, false⟩,
    ⟨4, (HybridFormula.nom 3).neg, false⟩, ⟨5, (HybridFormula.nom 3).dia.neg, false⟩,
    ⟨3, (HybridFormula.nom 4).neg, false⟩, ⟨3, HybridFormula.nom 5, false⟩,
    ⟨2, (HybridFormula.nom 5).neg, false⟩, ⟨3, (HybridFormula.nom 5).dia.neg, false⟩ ]

/-- Saturated open extension of `fig2Prefix15` with $[I]$, $[\mathit{Ref}]$, $[\mathit{Id}]$, and
$[\square_{\mathit{sym}}]$ consequences added. -/
def fig4SatState : BranchState ℕ ℕ where
  rootNom := 0
  rootFormula := fig2RootFormula
  items := fig2Prefix15.items ++ fig4SatExtra
  introList := fig2Prefix15.introList

/-- `fig4SatState` satisfies `ReachableInv`. -/
theorem fig4SatState_reachableInv : ReachableInv fig4SatState := by
  have h15 := fig2Prefix15_reachableInv
  have hdrop : fig4SatState.items = fig2Prefix15.items ++ fig4SatExtra := rfl
  have hextra_in : ∀ it ∈ fig4SatExtra, ∀ m ∈ it.nominalsList, m ∈ fig4SatState.introList := by
    decide
  have hextra_acc : ∀ it ∈ fig4SatExtra, it.isAcc = false := by decide
  refine
    { root_mem_items := by decide
      introList_prefix := h15.introList_prefix
      occurs_mem_introList := by
        intro item hitem k hk; rw [hdrop, List.mem_append] at hitem
        rcases hitem with hitem | hitem
        · exact h15.occurs_mem_introList item hitem k hk
        · exact hextra_in item hitem k (BranchItem.mem_nominalsList_iff.mpr hk)
      acc_shape := by
        intro item hitem hacc; rw [hdrop, List.mem_append] at hitem
        rcases hitem with hitem | hitem
        · exact h15.acc_shape item hitem hacc
        · rw [hextra_acc item hitem] at hacc; cases hacc
      gen_unique_parent := by
        intro i₁ i₂ j h₁ h₂; simp only [genRel_iff, hdrop, List.mem_append] at h₁ h₂
        rcases h₁ with h₁ | h₁
        · rcases h₂ with h₂ | h₂
          · exact h15.gen_unique_parent i₁ i₂ j h₁ h₂
          · have := hextra_acc _ h₂; cases this
        · have := hextra_acc _ h₁; cases this
      gen_intro_order := by
        intro i j h; simp only [genRel_iff, hdrop, List.mem_append] at h
        rcases h with h | h
        · exact h15.gen_intro_order i j h
        · have := hextra_acc _ h; cases this }

/-- `fig4SatState` is open (contains no complementary pair $@_i \varphi, @_i \neg \varphi$). -/
theorem fig4SatState_isOpen : IsOpenState fig4SatState := by decide

private abbrev fig4L0 : List (HybridFormula ℕ ℕ) :=
  [fig2RootFormula, (HybridFormula.nom 1).dia.dia, .at 1 (HybridFormula.nom 1).dia.dia.box]
private abbrev fig4L1 : List (HybridFormula ℕ ℕ) :=
  [HybridFormula.nom 1, (HybridFormula.nom 1).dia.neg, (HybridFormula.nom 1).dia.dia.box]
private abbrev fig4L2 : List (HybridFormula ℕ ℕ) :=
  [(HybridFormula.nom 1).neg, (HybridFormula.nom 1).dia,
    (HybridFormula.nom 1).dia.dia, (HybridFormula.nom 1).dia.dia.neg.neg]

private theorem fig4_trueFinset_0 : trueFinset fig4SatState 0 = fig4L0.toFinset :=
  trueFinset_of_list fig4SatState 0 _ (by decide) (by decide)
private theorem fig4_trueFinset_1 : trueFinset fig4SatState 1 = fig4L1.toFinset :=
  trueFinset_of_list fig4SatState 1 _ (by decide) (by decide)
private theorem fig4_trueFinset_2 : trueFinset fig4SatState 2 = fig4L2.toFinset :=
  trueFinset_of_list fig4SatState 2 _ (by decide) (by decide)
private theorem fig4_trueFinset_3 : trueFinset fig4SatState 3 = fig4L1.toFinset :=
  trueFinset_of_list fig4SatState 3 _ (by decide) (by decide)
private theorem fig4_trueFinset_4 : trueFinset fig4SatState 4 = fig4L2.toFinset :=
  trueFinset_of_list fig4SatState 4 _ (by decide) (by decide)
private theorem fig4_trueFinset_5 : trueFinset fig4SatState 5 = fig4L1.toFinset :=
  trueFinset_of_list fig4SatState 5 _ (by decide) (by decide)

private theorem fig4_twins :
    ¬ IsTwin fig4SatState 0 1 ∧ ¬ IsTwin fig4SatState 0 2 ∧ ¬ IsTwin fig4SatState 1 2 ∧
    IsTwin fig4SatState 1 3 ∧ IsTwin fig4SatState 1 5 ∧ IsTwin fig4SatState 2 4 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
    isTwin_iff_trueFinset_eq.mpr (fig4_trueFinset_1.trans fig4_trueFinset_3.symm),
    isTwin_iff_trueFinset_eq.mpr (fig4_trueFinset_1.trans fig4_trueFinset_5.symm),
    isTwin_iff_trueFinset_eq.mpr (fig4_trueFinset_2.trans fig4_trueFinset_4.symm)⟩
  · have hm : (HybridFormula.nom 1).dia.dia ∈ trueFinset fig4SatState 0 := by
      rw [fig4_trueFinset_0]; simp
    rw [isTwin_iff_trueFinset_eq.mp h, fig4_trueFinset_1] at hm
    simp [HybridFormula.box_def] at hm
  · have hm : .at 1 (HybridFormula.nom 1).dia.dia.box ∈ trueFinset fig4SatState 0 := by
      rw [fig4_trueFinset_0]; simp
    rw [isTwin_iff_trueFinset_eq.mp h, fig4_trueFinset_2] at hm
    simp at hm
  · have hm : HybridFormula.nom 1 ∈ trueFinset fig4SatState 1 := by rw [fig4_trueFinset_1]; simp
    rw [isTwin_iff_trueFinset_eq.mp h, fig4_trueFinset_2] at hm
    simp at hm

private theorem fig4_genRel_iff (i j : ℕ) :
    GenRel fig4SatState i j ↔
      (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 5) := by
  rw [genRel_iff]
  constructor
  · intro h
    have hacc : ∀ it ∈ fig4SatState.items, it.isAcc = true →
        (it.nom = 0 ∧ it.formula = (HybridFormula.nom 2).dia) ∨
        (it.nom = 2 ∧ it.formula = (HybridFormula.nom 3).dia) ∨
        (it.nom = 2 ∧ it.formula = (HybridFormula.nom 4).dia) ∨
        (it.nom = 4 ∧ it.formula = (HybridFormula.nom 5).dia) := by decide
    rcases hacc _ h rfl with ⟨rfl, hf⟩ | ⟨rfl, hf⟩ | ⟨rfl, hf⟩ | ⟨rfl, hf⟩ <;>
      (injection hf with hf; injection hf with hj; subst hj; simp)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

private theorem fig4_quasiUrfathers :
    IsQuasiUrfather fig4SatState 0 ∧ IsQuasiUrfather fig4SatState 1 ∧
    IsQuasiUrfather fig4SatState 2 ∧ ¬ IsQuasiUrfather fig4SatState 4 ∧
    ¬ IsQuasiUrfather fig4SatState 5 := by
  have hanc0 : ∀ {j}, Relation.ReflTransGen (GenRel fig4SatState) j 0 → j = 0 := fun h ↦ by
    rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨_, _, hs⟩
    · rfl
    · rw [fig4_genRel_iff] at hs; omega
  have hanc1 : ∀ {j}, Relation.ReflTransGen (GenRel fig4SatState) j 1 → j = 1 := fun h ↦ by
    rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨_, _, hs⟩
    · rfl
    · rw [fig4_genRel_iff] at hs; omega
  have hanc2 : ∀ {j}, Relation.ReflTransGen (GenRel fig4SatState) j 2 → j = 0 ∨ j = 2 := fun h ↦ by
    rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨m, hm, hs⟩
    · exact Or.inr rfl
    · rw [fig4_genRel_iff] at hs
      rcases hs with ⟨rfl, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
      · exact Or.inl (hanc0 hm)
      all_goals omega
  have h24 : GenRel fig4SatState 2 4 :=
    (fig4_genRel_iff 2 4).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h45 : GenRel fig4SatState 4 5 :=
    (fig4_genRel_iff 4 5).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isQuasiUrfather_def]; intro j k hne hj hk
    exact absurd ((hanc0 hj).trans (hanc0 hk).symm) hne
  · rw [isQuasiUrfather_def]; intro j k hne hj hk
    exact absurd ((hanc1 hj).trans (hanc1 hk).symm) hne
  · rw [isQuasiUrfather_def]; intro j k hne hj hk
    rcases hanc2 hj with rfl | rfl <;> rcases hanc2 hk with rfl | rfl
    · exact absurd rfl hne
    · exact fig4_twins.2.1
    · exact fun h ↦ fig4_twins.2.1 h.symm
    · exact absurd rfl hne
  · rw [isQuasiUrfather_def]; intro hq
    exact hq 2 4 (by omega) (Relation.ReflTransGen.single h24) Relation.ReflTransGen.refl
      fig4_twins.2.2.2.2.2
  · rw [isQuasiUrfather_def]; intro hq
    exact hq 2 4 (by omega) (Relation.ReflTransGen.head h24 (Relation.ReflTransGen.single h45))
      (Relation.ReflTransGen.single h45) fig4_twins.2.2.2.2.2

/-- `fig4SatState` is saturated under $\mathbf{TAB}_{\mathbf{IB}}$. -/
theorem fig4SatState_isSaturatedIB : IsSaturatedIB fig4SatState := by
  rw [isSaturatedIB_def]
  have h_nn : ∀ it ∈ fig4SatState.items, ∀ φ : HybridFormula ℕ ℕ, it.formula = φ.neg.neg →
      ⟨it.nom, φ, false⟩ ∈ fig4SatState.items := by
    have hc : fig4SatState.items.all (fun it ↦ match it.formula with
        | .neg (.neg φ) => decide (⟨it.nom, φ, false⟩ ∈ fig4SatState.items) | _ => true) = true :=
      by decide
    intro it hit φ hf; have h1 := List.all_eq_true.mp hc it hit; rw [hf] at h1
    exact of_decide_eq_true h1
  have h_and : ∀ it ∈ fig4SatState.items, ∀ φ ψ : HybridFormula ℕ ℕ, it.formula = φ.and ψ →
      ⟨it.nom, φ, false⟩ ∈ fig4SatState.items ∧ ⟨it.nom, ψ, false⟩ ∈ fig4SatState.items := by
    have hc : fig4SatState.items.all (fun it ↦ match it.formula with
        | .and φ ψ => decide (⟨it.nom, φ, false⟩ ∈ fig4SatState.items ∧
            ⟨it.nom, ψ, false⟩ ∈ fig4SatState.items) | _ => true) = true := by decide
    intro it hit φ ψ hf; have h1 := List.all_eq_true.mp hc it hit; rw [hf] at h1
    exact of_decide_eq_true h1
  have h_nand : ∀ it ∈ fig4SatState.items, ∀ φ ψ : HybridFormula ℕ ℕ,
      it.formula = (φ.and ψ).neg →
      ⟨it.nom, φ.neg, false⟩ ∈ fig4SatState.items ∨
        ⟨it.nom, ψ.neg, false⟩ ∈ fig4SatState.items := by
    have hc : fig4SatState.items.all (fun it ↦ match it.formula with
        | .neg (.and φ ψ) => decide (⟨it.nom, φ.neg, false⟩ ∈ fig4SatState.items ∨
            ⟨it.nom, ψ.neg, false⟩ ∈ fig4SatState.items) | _ => true) = true := by decide
    intro it hit φ ψ hf; have h1 := List.all_eq_true.mp hc it hit; rw [hf] at h1
    exact of_decide_eq_true h1
  have h_ndia_ok : ∀ (i j : ℕ) (φ : HybridFormula ℕ ℕ) (b₁ b₂ : Bool),
      ⟨i, φ.dia.neg, b₁⟩ ∈ fig4SatState.items →
      ⟨i, (HybridFormula.nom j).dia, b₂⟩ ∈ fig4SatState.items →
      ⟨j, φ.neg, false⟩ ∈ fig4SatState.items := by
    have hc : fig4SatState.items.all (fun it₁ ↦ fig4SatState.items.all (fun it₂ ↦
        if it₁.nom = it₂.nom then match it₁.formula, it₂.formula with
          | .neg (.dia φ), .dia (.nom j) => decide (⟨j, φ.neg, false⟩ ∈ fig4SatState.items)
          | _, _ => true else true)) = true := by decide
    intro i j φ b₁ b₂ h₁ h₂
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hc _ h₁) _ h₂
    simp only [↓reduceIte] at h1; exact of_decide_eq_true h1
  have h_at_ok : ∀ (i j : ℕ) (φ : HybridFormula ℕ ℕ) (b : Bool),
      ⟨i, HybridFormula.at j φ, b⟩ ∈ fig4SatState.items →
      ⟨j, φ, false⟩ ∈ fig4SatState.items := by
    have hc : fig4SatState.items.all (fun it ↦ match it.formula with
        | .at j φ => decide (⟨j, φ, false⟩ ∈ fig4SatState.items) | _ => true) = true := by decide
    intro i j φ b h; exact of_decide_eq_true (List.all_eq_true.mp hc _ h)
  have h_nat_ok : ∀ (i j : ℕ) (φ : HybridFormula ℕ ℕ) (b : Bool),
      ⟨i, (HybridFormula.at j φ).neg, b⟩ ∈ fig4SatState.items →
      ⟨j, φ.neg, false⟩ ∈ fig4SatState.items := by
    have hc : fig4SatState.items.all (fun it ↦ match it.formula with
        | .neg (.at j φ) => decide (⟨j, φ.neg, false⟩ ∈ fig4SatState.items)
        | _ => true) = true := by decide
    intro i j φ b h; exact of_decide_eq_true (List.all_eq_true.mp hc _ h)
  have h_id_ok : ∀ (i j : ℕ) (φ : HybridFormula ℕ ℕ) (b₂ : Bool),
      ⟨i, φ, false⟩ ∈ fig4SatState.items →
      ⟨i, HybridFormula.nom j, b₂⟩ ∈ fig4SatState.items →
      ⟨j, φ, false⟩ ∈ fig4SatState.items := by
    have hc : fig4SatState.items.all (fun it₁ ↦ fig4SatState.items.all (fun it₂ ↦
        if it₁.isAcc = false ∧ it₁.nom = it₂.nom then match it₂.formula with
          | .nom j => decide (⟨j, it₁.formula, false⟩ ∈ fig4SatState.items)
          | _ => true else true)) = true := by decide
    intro i j φ b₂ h₁ h₂
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hc _ h₁) _ h₂
    simp only [and_self, ↓reduceIte] at h1; exact of_decide_eq_true h1
  have h_sym_ok : ∀ (i j : ℕ) (ψ : HybridFormula ℕ ℕ) (b₁ b₂ : Bool),
      ⟨i, ψ.dia.neg, b₁⟩ ∈ fig4SatState.items →
      ⟨j, (HybridFormula.nom i).dia, b₂⟩ ∈ fig4SatState.items →
      ⟨j, ψ.neg, false⟩ ∈ fig4SatState.items := by
    have hc : fig4SatState.items.all (fun it₁ ↦ fig4SatState.items.all (fun it₂ ↦
        match it₁.formula, it₂.formula with
        | .neg (.dia ψ), .dia (.nom i) =>
          if it₁.nom = i then decide (⟨it₂.nom, ψ.neg, false⟩ ∈ fig4SatState.items) else true
        | _, _ => true)) = true := by decide
    intro i j ψ b₁ b₂ h₁ h₂
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hc _ h₁) _ h₂
    simp only [↓reduceIte] at h1; exact of_decide_eq_true h1
  have h_diaIB_ok : ∀ (i : ℕ) (φ : HybridFormula ℕ ℕ),
      ⟨i, .dia φ, false⟩ ∈ fig4SatState.items → IsQuasiUrfather fig4SatState i →
      ∃ j' : ℕ, ⟨i, (HybridFormula.nom j').dia, true⟩ ∈ fig4SatState.items ∧
        ⟨j', φ, false⟩ ∈ fig4SatState.items := by
    have hc : fig4SatState.items.all (fun it ↦
        if it.isAcc = false then match it.formula with
          | .dia φ => if it.nom ≠ 4 ∧ it.nom ≠ 5 then
              fig4SatState.items.any (fun acc ↦ acc.nom = it.nom && acc.isAcc &&
                match acc.formula with
                | .dia (.nom j') => decide (⟨j', φ, false⟩ ∈ fig4SatState.items) | _ => false)
            else true
          | _ => true else true) = true := by decide
    intro i φ hmem hqur
    have hne : i ≠ 4 ∧ i ≠ 5 :=
      ⟨fun h ↦ fig4_quasiUrfathers.2.2.2.1 (h ▸ hqur),
        fun h ↦ fig4_quasiUrfathers.2.2.2.2 (h ▸ hqur)⟩
    have h1 := List.all_eq_true.mp hc _ hmem
    dsimp only at h1
    rw [ite_eq_left_iff.mpr fun hm ↦ absurd rfl hm,
      ite_eq_left_iff.mpr fun hm ↦ absurd hne hm, List.any_eq_true] at h1
    obtain ⟨acc, hacc_mem, hacc⟩ := h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
    rcases hacc with ⟨⟨rfl, hacc_true⟩, hrest⟩
    cases hform : acc.formula with
    | var _ | nom _ | neg _ | and _ _ | «at» _ _ => rw [hform] at hrest; cases hrest
    | dia inner =>
      cases inner with
      | var _ | neg _ | and _ _ | dia _ | «at» _ _ => rw [hform] at hrest; cases hrest
      | nom j' =>
        rw [hform] at hrest
        have hj' : ⟨j', φ, false⟩ ∈ fig4SatState.items := of_decide_eq_true hrest
        have hacc_eq : acc = ⟨acc.nom, (HybridFormula.nom j').dia, true⟩ := by
          cases acc; simp_all
        exact ⟨j', hacc_eq ▸ hacc_mem, hj'⟩
  refine ⟨⟨fun i φ b h ↦ h_nn _ h φ rfl, fun i φ ψ b h ↦ h_and _ h φ ψ rfl,
    fun i φ ψ b h ↦ h_nand _ h φ ψ rfl, h_ndia_ok, h_at_ok, h_nat_ok, h_id_ok⟩,
    by decide, by decide, h_sym_ok, h_diaIB_ok⟩

private theorem fig4_introList_eq :
    fig4SatState.introList = [0, 1, 1, 1, 2, 3, 4, 5] := by decide

private theorem fig4_mem_introList_iff (k : ℕ) :
    k ∈ fig4SatState.introList ↔ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  rw [fig4_introList_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private theorem fig4_inUrfatherDom_of_mem {k : ℕ} (hk : k ∈ fig4SatState.introList) :
    inUrfatherDom fig4SatState k := by
  rw [inUrfatherDom_iff]; refine ⟨hk, ?_⟩
  rcases (fig4_mem_introList_iff k).mp hk with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, by decide, rfl, fig4_quasiUrfathers.1⟩, ⟨1, by decide, rfl, fig4_quasiUrfathers.2.1⟩,
    ⟨2, by decide, rfl, fig4_quasiUrfathers.2.2.1⟩,
    ⟨1, by decide, fig4_twins.2.2.2.1, fig4_quasiUrfathers.2.1⟩,
    ⟨2, by decide, fig4_twins.2.2.2.2.2, fig4_quasiUrfathers.2.2.1⟩,
    ⟨1, by decide, fig4_twins.2.2.2.2.1, fig4_quasiUrfathers.2.1⟩]

private theorem fig4_identityUrfather_0 : identityUrfather fig4SatState 0 = 0 := by
  obtain ⟨hmem, htwin, _⟩ := inUrfatherDom_spec (fig4_inUrfatherDom_of_mem (by decide : 0 ∈ _))
  rcases (fig4_mem_introList_iff _).mp hmem with h | h | h | h | h | h <;> rw [h] at htwin
  exacts [h, absurd htwin.symm fig4_twins.1, absurd htwin.symm fig4_twins.2.1,
    absurd (htwin.symm.trans fig4_twins.2.2.2.1.symm) fig4_twins.1,
    absurd (htwin.symm.trans fig4_twins.2.2.2.2.2.symm) fig4_twins.2.1,
    absurd (htwin.symm.trans fig4_twins.2.2.2.2.1.symm) fig4_twins.1]

private theorem fig4_identityUrfather_1 : identityUrfather fig4SatState 1 = 1 := by
  have hdom : inUrfatherDom fig4SatState 1 := fig4_inUrfatherDom_of_mem (by decide)
  obtain ⟨_, htwin, _⟩ := inUrfatherDom_spec hdom
  obtain ⟨l₁, l₂, hlist, hbefore⟩ := identityUrfather_earliest hdom
  rw [fig4_introList_eq] at hlist
  cases l₁ with
  | nil => exact absurd (List.cons.inj hlist).1.symm fun heq ↦ fig4_twins.1 (heq ▸ htwin)
  | cons a l₁' =>
    have htail := (List.cons.inj hlist).2
    cases l₁' with
    | nil => exact (List.cons.inj htail).1.symm
    | cons b l₁'' =>
      exact absurd ⟨rfl, fig4_quasiUrfathers.2.1⟩
        (hbefore 1 (List.mem_cons_of_mem a ((List.cons.inj htail).1.symm ▸ List.mem_cons_self)))

private theorem fig4_identityUrfather_2 : identityUrfather fig4SatState 2 = 2 := by
  obtain ⟨hmem, htwin, hqur⟩ := inUrfatherDom_spec (fig4_inUrfatherDom_of_mem (by decide : 2 ∈ _))
  rcases (fig4_mem_introList_iff _).mp hmem with h | h | h | h | h | h <;> rw [h] at htwin hqur
  exacts [absurd htwin fig4_twins.2.1, absurd htwin fig4_twins.2.2.1, h,
    absurd (fig4_twins.2.2.2.1.trans htwin) fig4_twins.2.2.1,
    absurd hqur fig4_quasiUrfathers.2.2.2.1,
    absurd (fig4_twins.2.2.2.2.1.trans htwin) fig4_twins.2.2.1]

/-- Identity urfathers on `fig4SatState`: $v_\Theta(4) = 2$ and $v_\Theta(3) = v_\Theta(5) = 1$. -/
theorem fig4_identityUrfathers :
    identityUrfather fig4SatState 0 = 0 ∧ identityUrfather fig4SatState 1 = 1 ∧
    identityUrfather fig4SatState 2 = 2 ∧ identityUrfather fig4SatState 3 = 1 ∧
    identityUrfather fig4SatState 4 = 2 ∧ identityUrfather fig4SatState 5 = 1 :=
  ⟨fig4_identityUrfather_0, fig4_identityUrfather_1, fig4_identityUrfather_2,
    (identityUrfather_eq_of_isTwin fig4_twins.2.2.2.1.symm).trans fig4_identityUrfather_1,
    (identityUrfather_eq_of_isTwin fig4_twins.2.2.2.2.2.symm).trans fig4_identityUrfather_2,
    (identityUrfather_eq_of_isTwin fig4_twins.2.2.2.2.1.symm).trans fig4_identityUrfather_1⟩

/-- Classification of `IsIdentityUrfather` on `fig4SatState`: exactly `{0, 2, 1}`
($i_0, i_1, i$). -/
theorem fig4_isIdentityUrfather_iff (k : ℕ) :
    IsIdentityUrfather fig4SatState k ↔ k = 0 ∨ k = 1 ∨ k = 2 := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    rcases (fig4_mem_introList_iff m).mp (inUrfatherDom_iff.mp hm).1 with
      rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Or.inl fig4_identityUrfathers.1, Or.inr (Or.inl fig4_identityUrfathers.2.1),
      Or.inr (Or.inr fig4_identityUrfathers.2.2.1),
      Or.inr (Or.inl fig4_identityUrfathers.2.2.2.1),
      Or.inr (Or.inr fig4_identityUrfathers.2.2.2.2.1),
      Or.inr (Or.inl fig4_identityUrfathers.2.2.2.2.2)]
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, fig4_inUrfatherDom_of_mem (by decide), fig4_identityUrfathers.1⟩,
      ⟨1, fig4_inUrfatherDom_of_mem (by decide), fig4_identityUrfathers.2.1⟩,
      ⟨2, fig4_inUrfatherDom_of_mem (by decide), fig4_identityUrfathers.2.2.1⟩]

/-- `fig4SatState` yields a 3-world branch model: `Nat.card (UrfatherWorld fig4SatState) = 3`. -/
theorem fig4_natCard_urfatherWorld : Nat.card (UrfatherWorld fig4SatState) = 3 := by
  let f : UrfatherWorld fig4SatState → Fin 3 := fun u ↦
    if u.1 = 0 then 0 else if u.1 = 1 then 1 else 2
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
    · rcases (fig4_isIdentityUrfather_iff a.1).mp a.2 with ha | ha | ha <;>
        rcases (fig4_isIdentityUrfather_iff b.1).mp b.2 with hb | hb | hb <;>
        simp [f, ha, hb] at hab
      all_goals exact Subtype.ext (ha.trans hb.symm)
    · fin_cases y
      · exact ⟨⟨0, (fig4_isIdentityUrfather_iff 0).mpr (Or.inl rfl)⟩, rfl⟩
      · exact ⟨⟨1, (fig4_isIdentityUrfather_iff 1).mpr (Or.inr (Or.inl rfl))⟩, rfl⟩
      · exact ⟨⟨2, (fig4_isIdentityUrfather_iff 2).mpr (Or.inr (Or.inr rfl))⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Exact accessibility edges of the branch model of `fig4SatState`, including the reflexive loop
at world `2`. -/
theorem fig4_branchModel_R_edges :
    let hinv := fig4SatState_reachableInv
    let w0 : UrfatherWorld fig4SatState := ⟨0, (fig4_isIdentityUrfather_iff 0).mpr (Or.inl rfl)⟩
    let w1 : UrfatherWorld fig4SatState :=
      ⟨1, (fig4_isIdentityUrfather_iff 1).mpr (Or.inr (Or.inl rfl))⟩
    let w2 : UrfatherWorld fig4SatState :=
      ⟨2, (fig4_isIdentityUrfather_iff 2).mpr (Or.inr (Or.inr rfl))⟩
    (w0, w2) ∈ (branchModel hinv).R ∧
    (w2, w2) ∈ (branchModel hinv).R ∧
    (w2, w1) ∈ (branchModel hinv).R := by
  have hedge : ∀ (u v : UrfatherWorld fig4SatState) (i j : ℕ),
      i ∈ fig4SatState.introList → j ∈ fig4SatState.introList →
      ⟨i, (HybridFormula.nom j).dia, true⟩ ∈ fig4SatState.items →
      identityUrfather fig4SatState i = u.1 → identityUrfather fig4SatState j = v.1 →
      (u, v) ∈ (branchModel fig4SatState_reachableInv).R := fun _ _ i j hi hj hacc hu hv ↦
    (mem_branchModel_R_iff _).mpr ⟨i, j, fig4_inUrfatherDom_of_mem hi,
      fig4_inUrfatherDom_of_mem hj, ⟨true, hacc⟩, Or.inl ⟨hu, hv⟩⟩
  exact ⟨hedge _ _ 0 2 (by decide) (by decide) (by decide)
      fig4_identityUrfathers.1 fig4_identityUrfathers.2.2.1,
    hedge _ _ 2 4 (by decide) (by decide) (by decide)
      fig4_identityUrfathers.2.2.1 fig4_identityUrfathers.2.2.2.2.1,
    hedge _ _ 2 3 (by decide) (by decide) (by decide)
      fig4_identityUrfathers.2.2.1 fig4_identityUrfathers.2.2.2.1⟩

/-- Bulldozing the branch model of `fig4SatState` produces an irreflexive symmetric orthomodel. -/
theorem fig5_bulldozeModel_isOrthomodel :
    IsOrthomodel (bulldozeModel (branchModel fig4SatState_reachableInv)) :=
  bulldozeModel_isOrthomodel (branchModel_isSymm fig4SatState_reachableInv)

/-- In the branch model of `fig4SatState` (Figure 4), world `2` ($i_1$) satisfies
$\diamondsuit i_1$. -/
theorem fig4_satisfies_dia_nom2 :
    let M := branchModel fig4SatState_reachableInv
    let w2 : UrfatherWorld fig4SatState :=
      ⟨2, (fig4_isIdentityUrfather_iff 2).mpr (Or.inr (Or.inr rfl))⟩
    M.Satisfies w2 (.dia (.nom 2)) := by
  intro M w2
  rw [HybridModel.satisfies_dia]
  refine ⟨w2, fig4_branchModel_R_edges.2.1, ?_⟩
  rw [HybridModel.satisfies_nom,
    branchModel_nom_of_inUrfatherDom _ (fig4_inUrfatherDom_of_mem (by decide))]
  exact Subtype.ext fig4_identityUrfathers.2.2.1.symm

/-- In the bulldozed model of `fig4SatState`, $(i_1, 0)$ does not satisfy $\diamondsuit i_1$,
showing that bulldozing does not preserve arbitrary non-quasi-subformulas. -/
theorem fig5_not_satisfies_dia_nom2 :
    let M := branchModel fig4SatState_reachableInv
    let w2 : UrfatherWorld fig4SatState :=
      ⟨2, (fig4_isIdentityUrfather_iff 2).mpr (Or.inr (Or.inr rfl))⟩
    let hw2 : (w2, w2) ∈ M.R := fig4_branchModel_R_edges.2.1
    ¬ (bulldozeModel M).Satisfies (BulldozeWorld.refl w2 hw2 false) (.dia (.nom 2)) := by
  intro M w2 hw2 hsat
  rw [HybridModel.satisfies_dia] at hsat
  obtain ⟨v, hrv, hv⟩ := hsat
  rw [HybridModel.satisfies_nom, bulldozeModel_nom] at hv
  have hv_eq : v = BulldozeWorld.refl w2 hw2 false := by
    rw [hv, branchModel_nom_of_inUrfatherDom _ (fig4_inUrfatherDom_of_mem (by decide))]
    have hw2_nom : (⟨identityUrfather fig4SatState 2,
        ⟨2, fig4_inUrfatherDom_of_mem (by decide), rfl⟩⟩ :
        UrfatherWorld fig4SatState) = w2 := Subtype.ext fig4_identityUrfathers.2.2.1
    rw [hw2_nom, toBulldoze_of_mem_refl hw2]
  rw [hv_eq] at hrv
  exact (bulldozeRel_isIrrefl M.R).irrefl _ hrv

end Fig4AndFig5Models

end Papers.arxiv_2405_09162
