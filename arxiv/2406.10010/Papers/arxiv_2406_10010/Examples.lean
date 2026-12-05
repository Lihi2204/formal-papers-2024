module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Schlögl, Roman Kuznets, Giorgio
   Cignarale, "Consistent Update Synthesis via Privatized Beliefs", arXiv:2406.10010 (v1),
   https://arxiv.org/abs/2406.10010v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10010.MainTheorems
public import Papers.arxiv_2406_10010.Privatization
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Concrete Examples and Counterexamples (`arXiv:2406.10010v1`)

Concrete worked examples, counterexamples, and joint non-vacuity witnesses for
Schlögl–Kuznets–Cignarale, *Consistent Update Synthesis via Privatized Beliefs*
(`arXiv:2406.10010v1`), under standard Lean axioms:

1. **Balder–Loki–Thor (`Ex:BLT`, Fig. `fig:LT_a`, Examples L1096–1120)**: initial $\mathcal{K}45$
   model, goal formula and its DBI normal form, concrete 8-world model $\mathcal{M}^U$ isomorphic
   to $(\mathcal{M}, v) \odot (\mathcal{U}_\varphi, 0)$, verification of $\varphi$, Balder's
   ignorance, Balder's higher-order belief about Loki, seriality/consistency, all four group
   bisimilarities and modal equivalences, and cardinality comparison ($8$ reachable vs. $9$
   product-update worlds).
2. **Product update exponential blow-up (`BOOM_1`–`BOOM_3`, L774–775, 801–954, 1025–1028)**:
   exact cardinalities $3, 5, 9$ ($2N - 1$) of iterated product updates vs. constant size $3$ and
   isomorphism under pointed updates.
3. **Independence vs. dependence (L1720–1730)**: an independent disjunction preserved by
   $(\mathcal{U}_\varphi, 0)$ and a dependent negated nested belief falsified by the update.
4. **Literal erratum counterexample (`cor:weakly_privat_via_wacc`, L1995–2000) and non-vacuity**:
   a pointed frame on $\mathbb{Z}$ that satisfies `IsWeaklyPrivatized` and the walk-accessibility
   condition yet fails `IsPrivatized`, plus a joint non-vacuity witness on the Balder–Loki–Thor
   instance.

## Main declarations

- `Papers.arxiv_2406_10010.BLTAgent`, `bltInitRel`, `bltInitVal`, `bltGoal`, `bltGoalNormal`,
  `bltViewBLT`, `BLTUpdatedWorld`, `bltExplicitUpdatedIso`, `blt_groupBisim_lt`,
  `blt_groupBisim_bl_pos1`, `blt_groupBisim_b_pos2`, `blt_groupBisim_bl_pos3`,
  `card_bltPointedUpdateWorld`, `card_bltProdUpdateWorld`.
- `Papers.arxiv_2406_10010.BoomAgent`, `boomInitRel`, `boomInitVal`, `boomPre`,
  `boomActionRel`, `card_boomProd1`, `card_boomProd2`, `card_boomProd3`, `card_boomPointed1`,
  `boomPointed_iso_double`.
- `Papers.arxiv_2406_10010.bltIndepFormula`, `isIndependent_bltIndepFormula`,
  `bltDepFormula`, `not_isIndependent_bltDepFormula`.
- `Papers.arxiv_2406_10010.cor_weakly_privat_via_wacc_literal_counterexample`,
  `joint_nonvacuity_blt`.

## Source correspondence

- `main.tex` (`\label{Ex:BLT}`,
  `\eqref{blt_goal}`, L1068, L1096–1120): `BLTAgent` through `card_bltProdUpdateWorld`.
- `main.tex` (L774–775, `\label{BOOM_1}`–`\label{BOOM_3}`,
  L1025–1028): `BoomAgent` through `boomPointed_iso_double_point`.
- `main.tex` (L1720–1730): `bltIndepFormula` through
  `bltUpdated_not_satisfies_bltDepFormula`.
- `main.tex` (`\label{cor:weakly_privat_via_wacc}`,
  L1995–2000): `counterexRel` through `cor_weakly_privat_via_wacc_literal_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for the literal counterexample to
`\label{cor:weakly_privat_via_wacc}` (L1995–2000).
-/

public section

namespace Papers.arxiv_2406_10010

open MultiModal

section BalderLokiThor

/-- Agents for the Balder–Loki–Thor example: `0 = balder`, `1 = loki`, `2 = thor`. -/
abbrev BLTAgent : Type := Fin 3

/-- Balder (`b = 0`) in `BLTAgent`. -/
abbrev balder : BLTAgent := 0

/-- Loki (`l = 1`) in `BLTAgent`. -/
abbrev loki : BLTAgent := 1

/-- Thor (`t = 2`) in `BLTAgent`. -/
abbrev thor : BLTAgent := 2

/-- Initial accessibility relations on `Bool` for the Balder–Loki–Thor model: every agent
considers both worlds possible from every world. -/
@[expose] def bltInitRel : BLTAgent → SetRel Bool Bool := fun _ ↦ Set.univ

/-- Initial atomic valuation on `Bool` for the Balder–Loki–Thor model: the atom holds at `true`
(`u`) and fails at `false` (`v`). -/
@[expose] def bltInitVal : Unit → Set Bool := fun _ ↦ {true}

/-- Every pair of worlds is related in `bltInitRel` for every agent. -/
@[simp] theorem mem_bltInitRel_iff (i : BLTAgent) (a b : Bool) :
    (a, b) ∈ bltInitRel i ↔ True :=
  Iff.rfl

/-- Valuation membership in `bltInitVal` holds iff the world is `true`. -/
@[simp] theorem mem_bltInitVal_iff (p : Unit) (a : Bool) :
    a ∈ bltInitVal p ↔ a = true :=
  Iff.rfl

/-- The initial Balder–Loki–Thor frame is a $\mathcal{K}45$ frame. -/
theorem isK45Frame_bltInitRel : IsK45Frame bltInitRel :=
  fun _ ↦ ⟨fun _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩

/-- Goal formula $B_b(B_t p \land B_l B_t p \land B_l p)$ for the Balder–Loki–Thor scenario. -/
@[expose] def bltGoal : Formula BLTAgent Unit :=
  Formula.box balder
    ((Formula.box thor (Formula.var ())).and
      ((Formula.box loki (Formula.box thor (Formula.var ()))).and
        (Formula.box loki (Formula.var ()))))

/-- DBI normal form $B_b(B_t p \land B_l(p \land B_t p))$ of `bltGoal`. -/
@[expose] def bltGoalNormal : Formula BLTAgent Unit :=
  Formula.box balder
    ((Formula.box thor (Formula.var ())).and
      (Formula.box loki ((Formula.var ()).and (Formula.box thor (Formula.var ())))))

/-- `bltGoal` is a DBI goal formula. -/
theorem isDBIGoalFormula_bltGoal : IsDBIGoalFormula bltGoal :=
  IsDBIGoalFormula.box balder
    (IsDBIGoalFormula.and
      (IsDBIGoalFormula.box_prop thor (isPropositional_var ()))
      (IsDBIGoalFormula.and
        (IsDBIGoalFormula.box loki (IsDBIGoalFormula.box_prop thor (isPropositional_var ())))
        (IsDBIGoalFormula.box_prop loki (isPropositional_var ()))))

/-- `bltGoalNormal` is in DBI normal form. -/
theorem isDBINormal_bltGoalNormal : IsDBINormal bltGoalNormal := by
  refine IsDBINormal.box balder ?_ ?_
  · refine IsDBINormal.and
      (IsDBINormal.box_prop thor (isPropositional_var ()))
      (IsDBINormal.box_prop_and loki (isPropositional_var ())
        (IsDBINormal.box_prop thor (isPropositional_var ())) ?_) ?_
    · simp [loki, thor]
    · simp [thor, loki]
  · simp [balder, thor, loki]

/-- Subview for $B_t p$ in `bltGoalNormal`. -/
@[expose] def bltLeftView : DBIView BLTAgent Unit (Formula.box thor (Formula.var ())) :=
  DBIView.boxProp (i := thor) (isPropositional_var ())

/-- Subview for inner $B_t p$ under $B_l$ in `bltGoalNormal`. -/
@[expose] def bltRightSubView : DBIView BLTAgent Unit (Formula.box thor (Formula.var ())) :=
  DBIView.boxProp (i := thor) (isPropositional_var ())

/-- Subview for $B_l(p \land B_t p)$ in `bltGoalNormal`. -/
@[expose] def bltRightView :
    DBIView BLTAgent Unit
      (Formula.box loki ((Formula.var ()).and (Formula.box thor (Formula.var ())))) :=
  DBIView.boxAnd (i := loki) (isPropositional_var ()) bltRightSubView

/-- Subview for $B_t p \land B_l(p \land B_t p)$ in `bltGoalNormal`. -/
@[expose] def bltInnerView :
    DBIView BLTAgent Unit
      ((Formula.box thor (Formula.var ())).and
        (Formula.box loki ((Formula.var ()).and (Formula.box thor (Formula.var ()))))) :=
  DBIView.and bltLeftView bltRightView

/-- Constructive `DBIView` witness for `bltGoalNormal`. -/
@[expose] def bltViewBLT : DBIView BLTAgent Unit bltGoalNormal :=
  DBIView.boxSub (i := balder) bltInnerView

/-- On arbitrary Kripke frames, `bltGoal` and `bltGoalNormal` are semantically equivalent. -/
theorem bltGoal_iff_bltGoalNormal {W : Type*} (R : BLTAgent → SetRel W W)
    (V : Unit → Set W) (w : W) :
    bltGoal.KripkeSatisfies R V w ↔ bltGoalNormal.KripkeSatisfies R V w := by
  simp only [bltGoal, bltGoalNormal, Formula.kripkeSatisfies_box, Formula.kripkeSatisfies_and]
  constructor
  · intro h u hbu
    have hu := h u hbu
    exact ⟨hu.1, fun v hlv ↦ ⟨hu.2.2 v hlv, hu.2.1 v hlv⟩⟩
  · intro h u hbu
    have hu := h u hbu
    exact ⟨hu.1, fun v hlv ↦ (hu.2 v hlv).2, fun v hlv ↦ (hu.2 v hlv).1⟩

/-- Semantic equivalence between `bltGoal` and `bltGoalNormal` on $\mathcal{K}45$ frames. -/
theorem bltGoal_iff_bltGoalNormal_of_isK45Frame {W : Type*} {R : BLTAgent → SetRel W W}
    (_hR : IsK45Frame R) (V : Unit → Set W) (w : W) :
    bltGoal.KripkeSatisfies R V w ↔ bltGoalNormal.KripkeSatisfies R V w :=
  bltGoal_iff_bltGoalNormal R V w

/-- Action event `4` in `SynthPos bltViewBLT` (Balder's updated cluster, precondition `⊤`). -/
@[expose] def bltPos4 : SynthPos bltViewBLT :=
  SynthPos.boxSubTop (i := balder) bltInnerView

/-- Action event `3` in `SynthPos bltViewBLT` (`B_t p` under `B_b`, precondition `p`). -/
@[expose] def bltPos3 : SynthPos bltViewBLT :=
  SynthPos.boxSubChild (i := balder) bltInnerView
    (SynthPos.andLeft bltLeftView bltRightView
      (SynthPos.boxPropTop thor (isPropositional_var ())))

/-- Action event `2` in `SynthPos bltViewBLT` (`B_l (p ∧ B_t p)`, precondition `p`). -/
@[expose] def bltPos2 : SynthPos bltViewBLT :=
  SynthPos.boxSubChild (i := balder) bltInnerView
    (SynthPos.andRight bltLeftView bltRightView
      (SynthPos.boxAndTop (i := loki) (isPropositional_var ()) bltRightSubView))

/-- Action event `1` in `SynthPos bltViewBLT` (`B_t p` under `B_l`, precondition `p`). -/
@[expose] def bltPos1 : SynthPos bltViewBLT :=
  SynthPos.boxSubChild (i := balder) bltInnerView
    (SynthPos.andRight bltLeftView bltRightView
      (SynthPos.boxAndChild (i := loki) (isPropositional_var ()) bltRightSubView
        (SynthPos.boxPropTop thor (isPropositional_var ()))))

@[simp] private theorem synthActionPre_bltPos4 :
    synthActionPre (.node bltPos4) = Formula.top := rfl
@[simp] private theorem synthActionPre_bltPos3 :
    synthActionPre (.node bltPos3) = Formula.var () := rfl
@[simp] private theorem synthActionPre_bltPos2 :
    synthActionPre (.node bltPos2) = Formula.var () := rfl
@[simp] private theorem synthActionPre_bltPos1 :
    synthActionPre (.node bltPos1) = Formula.var () := rfl

@[simp] private theorem synthNext_blt_root_balder :
    synthNext bltViewBLT balder .root = .node bltPos4 := by
  simp [bltViewBLT, bltInnerView, bltGoalNormal, bltPos4]
@[simp] private theorem synthNext_blt_root_loki :
    synthNext bltViewBLT loki .root = .sink := by
  simp [bltViewBLT, bltInnerView, bltGoalNormal, loki, balder]
@[simp] private theorem synthNext_blt_root_thor :
    synthNext bltViewBLT thor .root = .sink := by
  simp [bltViewBLT, bltInnerView, bltGoalNormal, thor, balder]

@[simp] private theorem synthNext_blt_pos4_balder :
    synthNext bltViewBLT balder (.node bltPos4) = .node bltPos4 := by
  simp [bltViewBLT, bltInnerView, bltGoalNormal, bltPos4]
@[simp] private theorem synthNext_blt_pos4_loki :
    synthNext bltViewBLT loki (.node bltPos4) = .node bltPos2 := by
  simp [bltViewBLT, bltInnerView, bltLeftView, bltRightView, bltRightSubView,
    bltGoalNormal, bltPos4, bltPos2, balder, loki, thor]
@[simp] private theorem synthNext_blt_pos4_thor :
    synthNext bltViewBLT thor (.node bltPos4) = .node bltPos3 := by
  simp [bltViewBLT, bltInnerView, bltLeftView, bltRightView, bltRightSubView,
    bltGoalNormal, bltPos4, bltPos3, balder, loki, thor]

@[simp] private theorem synthNext_blt_pos3_balder :
    synthNext bltViewBLT balder (.node bltPos3) = .sink := by
  simp [bltViewBLT, bltInnerView, bltLeftView, bltRightView,
    bltGoalNormal, bltPos3, balder, thor]
@[simp] private theorem synthNext_blt_pos3_loki :
    synthNext bltViewBLT loki (.node bltPos3) = .sink := by
  simp [bltViewBLT, bltInnerView, bltLeftView, bltRightView,
    bltGoalNormal, bltPos3, loki, thor]
@[simp] private theorem synthNext_blt_pos3_thor :
    synthNext bltViewBLT thor (.node bltPos3) = .node bltPos3 := by
  simp [bltViewBLT, bltInnerView, bltLeftView, bltRightView,
    bltGoalNormal, bltPos3, thor]

@[simp] private theorem synthNext_blt_pos2_balder :
    synthNext bltViewBLT balder (.node bltPos2) = .sink := by
  simp [bltViewBLT, bltInnerView, bltLeftView, bltRightView, bltRightSubView,
    bltGoalNormal, bltPos2, balder, loki, thor]
@[simp] private theorem synthNext_blt_pos2_loki :
    synthNext bltViewBLT loki (.node bltPos2) = .node bltPos2 := by
  simp [bltViewBLT, bltInnerView, bltLeftView, bltRightView, bltRightSubView,
    bltGoalNormal, bltPos2, loki]
@[simp] private theorem synthNext_blt_pos2_thor :
    synthNext bltViewBLT thor (.node bltPos2) = .node bltPos1 := by
  simp [bltViewBLT, bltInnerView, bltLeftView, bltRightView, bltRightSubView,
    bltGoalNormal, bltPos2, bltPos1, loki, thor]

@[simp] private theorem synthNext_blt_pos1_balder :
    synthNext bltViewBLT balder (.node bltPos1) = .sink := by
  simp [bltViewBLT, bltInnerView, bltLeftView, bltRightView, bltRightSubView,
    bltGoalNormal, bltPos1, balder, thor]
@[simp] private theorem synthNext_blt_pos1_loki :
    synthNext bltViewBLT loki (.node bltPos1) = .sink := by
  simp [bltViewBLT, bltInnerView, bltLeftView, bltRightView, bltRightSubView,
    bltGoalNormal, bltPos1, loki, thor]
@[simp] private theorem synthNext_blt_pos1_thor :
    synthNext bltViewBLT thor (.node bltPos1) = .node bltPos1 := by
  simp [bltViewBLT, bltInnerView, bltLeftView, bltRightView, bltRightSubView,
    bltGoalNormal, bltPos1, thor]

private lemma synthPos_blt_cases (p : SynthPos bltViewBLT) :
    p = bltPos4 ∨ p = bltPos3 ∨ p = bltPos2 ∨ p = bltPos1 := by
  cases p with
  | boxSubTop => exact Or.inl rfl
  | boxSubChild _ p₁ =>
    cases p₁ with
    | andLeft _ _ p₂ =>
      cases p₂
      exact Or.inr (Or.inl rfl)
    | andRight _ _ p₂ =>
      cases p₂ with
      | boxAndTop => exact Or.inr (Or.inr (Or.inl rfl))
      | boxAndChild _ _ p₃ =>
        cases p₃
        exact Or.inr (Or.inr (Or.inr rfl))

private lemma synthEvent_blt_cases (e : SynthEvent bltViewBLT) :
    e = .root ∨ e = .node bltPos4 ∨ e = .node bltPos3 ∨
      e = .node bltPos2 ∨ e = .node bltPos1 ∨ e = .sink := by
  cases e with
  | root => exact Or.inl rfl
  | sink => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | node p =>
    rcases synthPos_blt_cases p with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

/-- Precondition satisfaction at `(false, .root)` in the Balder–Loki–Thor model. -/
theorem bltRootPreSat :
    (synthActionPre (.root : SynthEvent bltViewBLT)).KripkeSatisfies bltInitRel bltInitVal
      false := by
  simp

/-- Reachable world carrier of $(\mathcal{M}, v) \odot (\mathcal{U}_{\varphi}, 0)$ for the
Balder–Loki–Thor update. -/
abbrev BLTPointedWorld : Type :=
  PointedUpdateWorld bltInitRel bltInitVal (synthActionRel bltViewBLT) synthActionPre
    false .root bltRootPreSat

/-- Accessibility relations of $(\mathcal{M}, v) \odot (\mathcal{U}_{\varphi}, 0)$. -/
abbrev bltUpdatedRel : BLTAgent → SetRel BLTPointedWorld BLTPointedWorld :=
  pointedUpdateRel bltInitRel bltInitVal (synthActionRel bltViewBLT) synthActionPre
    false .root bltRootPreSat

/-- Valuation of $(\mathcal{M}, v) \odot (\mathcal{U}_{\varphi}, 0)$. -/
abbrev bltUpdatedVal : Unit → Set BLTPointedWorld :=
  pointedUpdateVal bltInitRel bltInitVal (synthActionRel bltViewBLT) synthActionPre
    false .root bltRootPreSat

/-- Distinguished actual world `(false, .root)` of $(\mathcal{M}, v) \odot (\mathcal{U}_{\varphi},
0)$. -/
abbrev bltUpdatedPoint : BLTPointedWorld :=
  pointedUpdatePoint false SynthEvent.root bltRootPreSat

private lemma bltMemRel {e₁ e₂ : SynthEvent bltViewBLT} {a : BLTAgent}
    (h : synthNext bltViewBLT a e₁ = e₂) :
    (e₁, e₂) ∈ synthActionRel bltViewBLT a :=
  (mem_synthActionRel_iff isDBINormal_bltGoalNormal bltViewBLT a e₁ e₂).mpr h.symm

/-- Reachable world `(true, bltPos4)` in cluster `4`. -/
def bltW4True : BLTPointedWorld :=
  ⟨⟨(true, .node bltPos4), by simp⟩,
    PointedUpdateReachable.step balder PointedUpdateReachable.root trivial
      (bltMemRel synthNext_blt_root_balder)⟩

/-- Reachable world `(false, bltPos4)` in cluster `4`. -/
def bltW4False : BLTPointedWorld :=
  ⟨⟨(false, .node bltPos4), by simp⟩,
    PointedUpdateReachable.step balder PointedUpdateReachable.root trivial
      (bltMemRel synthNext_blt_root_balder)⟩

/-- Reachable world `(true, bltPos3)` in cluster `3`. -/
def bltW3True : BLTPointedWorld :=
  ⟨⟨(true, .node bltPos3), by simp⟩,
    PointedUpdateReachable.step thor bltW4True.2 trivial
      (bltMemRel synthNext_blt_pos4_thor)⟩

/-- Reachable world `(true, bltPos2)` in cluster `2`. -/
def bltW2True : BLTPointedWorld :=
  ⟨⟨(true, .node bltPos2), by simp⟩,
    PointedUpdateReachable.step loki bltW4True.2 trivial
      (bltMemRel synthNext_blt_pos4_loki)⟩

/-- Reachable world `(true, bltPos1)` in cluster `1`. -/
def bltW1True : BLTPointedWorld :=
  ⟨⟨(true, .node bltPos1), by simp⟩,
    PointedUpdateReachable.step thor bltW2True.2 trivial
      (bltMemRel synthNext_blt_pos2_thor)⟩

/-- Reachable world `(true, .sink)` in sink cluster `-1`. -/
def bltWSinkTrue : BLTPointedWorld :=
  ⟨⟨(true, .sink), by simp⟩,
    PointedUpdateReachable.step loki PointedUpdateReachable.root trivial
      (bltMemRel synthNext_blt_root_loki)⟩

/-- Reachable world `(false, .sink)` in sink cluster `-1`. -/
def bltWSinkFalse : BLTPointedWorld :=
  ⟨⟨(false, .sink), by simp⟩,
    PointedUpdateReachable.step loki PointedUpdateReachable.root trivial
      (bltMemRel synthNext_blt_root_loki)⟩

/-- Clusters `0`, `4`, `3`, `2`, `1`, and `-1` (sink) in the explicit 8-world model
$\mathcal{M}^U$. -/
inductive BLTCluster : Type
  /-- Root cluster `0`. -/
  | c0
  /-- Balder's updated cluster `4`. -/
  | c4
  /-- Thor's cluster `3` accessible from `4`. -/
  | c3
  /-- Loki's cluster `2` accessible from `4`. -/
  | c2
  /-- Thor's cluster `1` accessible from `2`. -/
  | c1
  /-- Unchanged sink cluster `-1`. -/
  | sink
  deriving DecidableEq

/-- Explicit 8-world carrier of the concrete updated model $\mathcal{M}^U$. -/
inductive BLTUpdatedWorld : Type
  /-- Actual world in cluster `0` where `p` is false. -/
  | c0False
  /-- World in cluster `4` where `p` is true. -/
  | c4True
  /-- World in cluster `4` where `p` is false. -/
  | c4False
  /-- World in cluster `3` where `p` is true. -/
  | c3True
  /-- World in cluster `2` where `p` is true. -/
  | c2True
  /-- World in cluster `1` where `p` is true. -/
  | c1True
  /-- World in sink cluster `-1` where `p` is true. -/
  | sinkTrue
  /-- World in sink cluster `-1` where `p` is false. -/
  | sinkFalse
  deriving DecidableEq

/-- Cluster assignment of each world in `BLTUpdatedWorld`. -/
@[expose] def bltClusterOf : BLTUpdatedWorld → BLTCluster
  | .c0False => .c0
  | .c4True | .c4False => .c4
  | .c3True => .c3
  | .c2True => .c2
  | .c1True => .c1
  | .sinkTrue | .sinkFalse => .sink

/-- Cluster-level transition target in the concrete updated model $\mathcal{M}^U$. -/
@[expose] def bltClusterNext (a : BLTAgent) (c : BLTCluster) : BLTCluster :=
  if a = balder then
    match c with | .c0 => .c4 | .c4 => .c4 | _ => .sink
  else if a = loki then
    match c with | .c4 => .c2 | .c2 => .c2 | _ => .sink
  else
    match c with | .c4 => .c3 | .c3 => .c3 | .c2 => .c1 | .c1 => .c1 | _ => .sink

/-- Explicit accessibility relations of $\mathcal{M}^U$. -/
@[expose] def bltExplicitUpdatedRel (a : BLTAgent) : SetRel BLTUpdatedWorld BLTUpdatedWorld :=
  { q | bltClusterOf q.2 = bltClusterNext a (bltClusterOf q.1) }

/-- Explicit atomic valuation of $\mathcal{M}^U$. -/
@[expose] def bltExplicitUpdatedVal : Unit → Set BLTUpdatedWorld :=
  fun _ ↦ { w | w = .c4True ∨ w = .c3True ∨ w = .c2True ∨ w = .c1True ∨ w = .sinkTrue }

/-- Map from explicit worlds in `BLTUpdatedWorld` to reachable worlds in `BLTPointedWorld`. -/
def bltUpdatedToPointed : BLTUpdatedWorld → BLTPointedWorld
  | .c0False => bltUpdatedPoint
  | .c4True => bltW4True
  | .c4False => bltW4False
  | .c3True => bltW3True
  | .c2True => bltW2True
  | .c1True => bltW1True
  | .sinkTrue => bltWSinkTrue
  | .sinkFalse => bltWSinkFalse

/-- Inverse map from reachable worlds in `BLTPointedWorld` to `BLTUpdatedWorld`. -/
def bltPointedToUpdated (x : BLTPointedWorld) : BLTUpdatedWorld :=
  match x.1.1.1, x.1.1.2 with
  | false, .root => .c0False
  | true, .root => .c0False
  | true, .node (.boxSubTop _) => .c4True
  | false, .node (.boxSubTop _) => .c4False
  | true, .node (.boxSubChild _ (.andLeft _ _ _)) => .c3True
  | false, .node (.boxSubChild _ (.andLeft _ _ _)) => .c3True
  | true, .node (.boxSubChild _ (.andRight _ _ (.boxAndTop _ _))) => .c2True
  | false, .node (.boxSubChild _ (.andRight _ _ (.boxAndTop _ _))) => .c2True
  | true, .node (.boxSubChild _ (.andRight _ _ (.boxAndChild _ _ _))) => .c1True
  | false, .node (.boxSubChild _ (.andRight _ _ (.boxAndChild _ _ _))) => .c1True
  | true, .sink => .sinkTrue
  | false, .sink => .sinkFalse

private def bltEventCluster : SynthEvent bltViewBLT → BLTCluster
  | .root => .c0
  | .node (.boxSubTop _) => .c4
  | .node (.boxSubChild _ (.andLeft _ _ _)) => .c3
  | .node (.boxSubChild _ (.andRight _ _ (.boxAndTop _ _))) => .c2
  | .node (.boxSubChild _ (.andRight _ _ (.boxAndChild _ _ _))) => .c1
  | .sink => .sink

private lemma bltEventCluster_inj {e₁ e₂ : SynthEvent bltViewBLT}
    (h : bltEventCluster e₁ = bltEventCluster e₂) : e₁ = e₂ := by
  rcases synthEvent_blt_cases e₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases synthEvent_blt_cases e₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | cases h

private lemma bltEventCluster_toPointed (w : BLTUpdatedWorld) :
    bltEventCluster (bltUpdatedToPointed w).1.1.2 = bltClusterOf w := by
  cases w <;> rfl

private lemma bltAgent_cases (a : BLTAgent) : a = balder ∨ a = loki ∨ a = thor := by
  rcases a with ⟨_ | _ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma bltEventCluster_synthNext (a : BLTAgent) (e : SynthEvent bltViewBLT) :
    bltEventCluster (synthNext bltViewBLT a e) = bltClusterNext a (bltEventCluster e) := by
  rcases bltAgent_cases a with rfl | rfl | rfl <;>
    rcases synthEvent_blt_cases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
    [ (rw [synthNext_blt_root_balder]; rfl);
      (rw [synthNext_blt_pos4_balder]; rfl);
      (rw [synthNext_blt_pos3_balder]; rfl);
      (rw [synthNext_blt_pos2_balder]; rfl);
      (rw [synthNext_blt_pos1_balder]; rfl);
      (rw [synthActionRel_sink_eq_sink]; rfl);
      (rw [synthNext_blt_root_loki]; rfl);
      (rw [synthNext_blt_pos4_loki]; rfl);
      (rw [synthNext_blt_pos3_loki]; rfl);
      (rw [synthNext_blt_pos2_loki]; rfl);
      (rw [synthNext_blt_pos1_loki]; rfl);
      (rw [synthActionRel_sink_eq_sink]; rfl);
      (rw [synthNext_blt_root_thor]; rfl);
      (rw [synthNext_blt_pos4_thor]; rfl);
      (rw [synthNext_blt_pos3_thor]; rfl);
      (rw [synthNext_blt_pos2_thor]; rfl);
      (rw [synthNext_blt_pos1_thor]; rfl);
      (rw [synthActionRel_sink_eq_sink]; rfl) ]

/-- The unreachable pair `(true, .root)` does not belong to `PointedUpdateWorld`. -/
theorem not_reachable_true_root :
    ¬ PointedUpdateReachable bltInitRel bltInitVal (synthActionRel bltViewBLT) synthActionPre
        false .root bltRootPreSat ⟨(true, .root), by simp⟩ := by
  intro hr
  cases hr with
  | step i _ _ hq => exact not_mem_synthActionRel_root bltViewBLT _ i hq

private lemma bltPointed_eq_root_false {x : BLTPointedWorld} (h : x.1.1.2 = .root) :
    x.1.1.1 = false := by
  rcases x with ⟨⟨⟨b, e⟩, hsat⟩, hx⟩
  change e = .root at h
  subst h
  cases b
  · rfl
  · exact False.elim (not_reachable_true_root hx)

/-- Explicit pointed `KripkeIso` between the concrete 8-world model $\mathcal{M}^U$ and
$(\mathcal{M}, v) \odot (\mathcal{U}_\varphi, 0)$. -/
def bltExplicitUpdatedIso :
    KripkeIso bltExplicitUpdatedRel bltExplicitUpdatedVal bltUpdatedRel bltUpdatedVal where
  toEquiv :=
    { toFun := bltUpdatedToPointed
      invFun := bltPointedToUpdated
      left_inv := fun w ↦ by cases w <;> rfl
      right_inv := fun x ↦ by
        rcases x with ⟨⟨⟨b, e⟩, hsat⟩, hx⟩
        rcases synthEvent_blt_cases e with rfl | rfl | rfl | rfl | rfl | rfl
        · have hb : b = false :=
            bltPointed_eq_root_false (x := ⟨⟨(b, .root), hsat⟩, hx⟩) rfl
          subst hb; exact Subtype.ext (Subtype.ext rfl)
        · cases b <;> exact Subtype.ext (Subtype.ext rfl)
        · cases b
          · exact False.elim (by simp at hsat)
          · exact Subtype.ext (Subtype.ext rfl)
        · cases b
          · exact False.elim (by simp at hsat)
          · exact Subtype.ext (Subtype.ext rfl)
        · cases b
          · exact False.elim (by simp at hsat)
          · exact Subtype.ext (Subtype.ext rfl)
        · cases b <;> exact Subtype.ext (Subtype.ext rfl) }
  map_rel' := fun a w₁ w₂ ↦ by
    simp only [bltUpdatedRel, mem_pointedUpdateRel_iff, mem_bltInitRel_iff, true_and,
      mem_synthActionRel_iff isDBINormal_bltGoalNormal bltViewBLT,
      bltExplicitUpdatedRel, Set.mem_ofPred_eq]
    change (bltUpdatedToPointed w₂).1.1.2 =
      synthNext bltViewBLT a (bltUpdatedToPointed w₁).1.1.2 ↔
      bltClusterOf w₂ = bltClusterNext a (bltClusterOf w₁)
    constructor
    · intro h
      have hc := congrArg bltEventCluster h
      rwa [bltEventCluster_toPointed, bltEventCluster_synthNext, bltEventCluster_toPointed] at hc
    · intro h
      apply bltEventCluster_inj
      rwa [bltEventCluster_toPointed, bltEventCluster_synthNext, bltEventCluster_toPointed]
  map_val' := fun p w ↦ by
    cases p
    change bltUpdatedToPointed w ∈ bltUpdatedVal () ↔ w ∈ bltExplicitUpdatedVal ()
    rw [mem_pointedUpdateVal_iff]
    cases w <;>
      simp [bltExplicitUpdatedVal, bltUpdatedToPointed, bltUpdatedPoint,
        bltW4True, bltW4False, bltW3True, bltW2True, bltW1True, bltWSinkTrue, bltWSinkFalse]

/-- Pointedness of `bltExplicitUpdatedIso`: `.c0False` maps to `bltUpdatedPoint`. -/
theorem bltExplicitUpdatedIso_point :
    bltExplicitUpdatedIso.toEquiv .c0False = bltUpdatedPoint := by
  rfl

/-- $(\mathcal{M}, v) \odot (\mathcal{U}_{\varphi}, 0)$ satisfies `bltGoalNormal`. -/
theorem bltUpdated_satisfies_bltGoalNormal :
    bltGoalNormal.KripkeSatisfies bltUpdatedRel bltUpdatedVal bltUpdatedPoint :=
  pointedUpdate_synth_satisfies isDBINormal_bltGoalNormal bltViewBLT false bltRootPreSat

/-- $(\mathcal{M}, v) \odot (\mathcal{U}_{\varphi}, 0)$ satisfies `bltGoal`. -/
theorem bltUpdated_satisfies_bltGoal :
    bltGoal.KripkeSatisfies bltUpdatedRel bltUpdatedVal bltUpdatedPoint :=
  (bltGoal_iff_bltGoalNormal bltUpdatedRel bltUpdatedVal bltUpdatedPoint).mpr
    bltUpdated_satisfies_bltGoalNormal

/-- Balder remains ignorant of `p` after the update: `¬ B_b p ∧ ¬ B_b ¬p`. -/
theorem bltUpdated_balder_ignorant :
    ¬ (Formula.box balder (Formula.var ())).KripkeSatisfies bltUpdatedRel bltUpdatedVal
        bltUpdatedPoint ∧
      ¬ (Formula.box balder (Formula.var ()).neg).KripkeSatisfies bltUpdatedRel bltUpdatedVal
        bltUpdatedPoint := by
  have hrelF : (bltUpdatedPoint, bltW4False) ∈ bltUpdatedRel balder :=
    ⟨trivial, bltMemRel synthNext_blt_root_balder⟩
  have hrelT : (bltUpdatedPoint, bltW4True) ∈ bltUpdatedRel balder :=
    ⟨trivial, bltMemRel synthNext_blt_root_balder⟩
  refine ⟨fun hp ↦ ?_, fun hnp ↦ ?_⟩
  · have h : bltW4False ∈ bltUpdatedVal () := hp bltW4False hrelF
    rw [mem_pointedUpdateVal_iff] at h
    simp [bltW4False] at h
  · have h : bltW4True ∉ bltUpdatedVal () := hnp bltW4True hrelT
    exact h (mem_pointedUpdateVal_iff.mpr (by simp [bltW4True]))

/-- Every reachable world in $(\mathcal{M}, v) \odot (\mathcal{U}_{\varphi}, 0)$ is serial for
every agent. -/
theorem bltUpdated_serial (x : BLTPointedWorld) (a : BLTAgent) :
    ∃ y : BLTPointedWorld, (x, y) ∈ bltUpdatedRel a := by
  have htrue : (synthActionPre (synthNext bltViewBLT a x.1.1.2)).KripkeSatisfies
      bltInitRel bltInitVal true := by
    rcases synthEvent_blt_cases (synthNext bltViewBLT a x.1.1.2) with
      h | h | h | h | h | h <;> simp [h]
  have hstep := synthNext_mem_synthActionRel bltViewBLT a x.1.1.2
  refine ⟨⟨⟨(true, synthNext bltViewBLT a x.1.1.2), htrue⟩,
    PointedUpdateReachable.step a x.2 trivial hstep⟩, trivial, hstep⟩

/-- Every reachable world satisfies `¬ B_a ⊥` and `¬ B_a B_c ⊥`. -/
theorem bltUpdated_consistent (x : BLTPointedWorld) (a c : BLTAgent) :
    ¬ (Formula.box a .bot).KripkeSatisfies bltUpdatedRel bltUpdatedVal x ∧
      ¬ (Formula.box a (.box c .bot)).KripkeSatisfies bltUpdatedRel bltUpdatedVal x := by
  obtain ⟨y, hxy⟩ := bltUpdated_serial x a
  obtain ⟨z, hyz⟩ := bltUpdated_serial y c
  refine ⟨fun h ↦ h y hxy, fun h ↦ h y hxy z hyz⟩

/-- Balder believes Loki believes Balder has not changed his beliefs:
$B_b B_l (\neg B_b p \land \neg B_b \neg p)$. -/
theorem bltUpdated_satisfies_bb_bl_ignorant :
    (Formula.box balder
      (Formula.box loki
        ((Formula.box balder (Formula.var ())).neg.and
          (Formula.box balder (Formula.var ()).neg).neg))).KripkeSatisfies
      bltUpdatedRel bltUpdatedVal bltUpdatedPoint := by
  intro w₁ hw₁ w₂ hw₂
  have hw₁_e : w₁.1.1.2 = .node bltPos4 := by
    have hq := (mem_pointedUpdateRel_iff.mp hw₁).2
    have h := (mem_synthActionRel_iff isDBINormal_bltGoalNormal bltViewBLT balder _ _).mp hq
    simpa [bltUpdatedPoint] using h
  have hw₂_e : w₂.1.1.2 = .node bltPos2 := by
    have hq := (mem_pointedUpdateRel_iff.mp hw₂).2
    have hnext := (mem_synthActionRel_iff isDBINormal_bltGoalNormal bltViewBLT loki _ _).mp hq
    rw [hw₁_e, synthNext_blt_pos4_loki] at hnext
    exact hnext
  have hstep_sink : (w₂.1.1.2, .sink) ∈ synthActionRel bltViewBLT balder := by
    rw [hw₂_e]
    exact bltMemRel synthNext_blt_pos2_balder
  refine ⟨fun hbp ↦ ?_, fun hbnp ↦ ?_⟩
  · have h : bltWSinkFalse ∈ bltUpdatedVal () := hbp bltWSinkFalse ⟨trivial, hstep_sink⟩
    rw [mem_pointedUpdateVal_iff] at h
    simp [bltWSinkFalse] at h
  · have h : bltWSinkTrue ∉ bltUpdatedVal () := hbnp bltWSinkTrue ⟨trivial, hstep_sink⟩
    exact h (mem_pointedUpdateVal_iff.mpr (by simp [bltWSinkTrue]))

private def bltSinkBisimRel : SetRel Bool BLTPointedWorld :=
  { q | q.2 = (if q.1 then bltWSinkTrue else bltWSinkFalse) }

private lemma bltSink_isBisimulationBetween :
    IsBisimulationBetween bltInitRel bltInitVal bltUpdatedRel bltUpdatedVal bltSinkBisimRel := by
  rintro b x (rfl : x = if b then bltWSinkTrue else bltWSinkFalse)
  refine ⟨fun p ↦ by
      rw [mem_pointedUpdateVal_iff]
      cases b <;> simp [bltWSinkTrue, bltWSinkFalse],
    fun i b' _ ↦ ⟨if b' then bltWSinkTrue else bltWSinkFalse, ?_, rfl⟩,
    fun i y' hy' ↦ ⟨y'.1.1.1, trivial, ?_⟩⟩
  · refine ⟨trivial, ?_⟩
    cases b <;> cases b' <;> simp [bltWSinkTrue, bltWSinkFalse]
  · have hy'_snd : y'.1.1.2 = .sink := by
      have hq := (mem_pointedUpdateRel_iff.mp hy').2
      cases b <;>
        exact (mem_synthActionRel_sink_left_iff bltViewBLT y'.1.1.2 i).mp hq
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · cases y'.1.1.1 <;> rfl
    · cases y'.1.1.1 <;> exact hy'_snd

private lemma bltInit_bisimilar_sink (b : Bool) :
    BisimilarBetween bltInitRel bltInitVal b bltUpdatedRel bltUpdatedVal
      (if b then bltWSinkTrue else bltWSinkFalse) :=
  ⟨bltSinkBisimRel, bltSink_isBisimulationBetween, rfl⟩

private lemma blt_groupBisimilarBetween_of_synthNext_eq_sink {G : Set BLTAgent}
    {x : BLTPointedWorld} (hsink : ∀ i ∈ G, synthNext bltViewBLT i x.1.1.2 = .sink) :
    GroupBisimilarBetween G bltInitRel bltInitVal false bltUpdatedRel bltUpdatedVal x := by
  intro i hi
  have hns : (x.1.1.2, .sink) ∈ synthActionRel bltViewBLT i := by
    rw [← hsink i hi]
    exact synthNext_mem_synthActionRel bltViewBLT i x.1.1.2
  refine ⟨fun b' _ ↦ ⟨if b' then bltWSinkTrue else bltWSinkFalse, ⟨trivial, ?_⟩,
      bltInit_bisimilar_sink b'⟩,
    fun y' hy' ↦ ⟨y'.1.1.1, trivial, ?_⟩⟩
  · cases b' <;> simpa [bltWSinkTrue, bltWSinkFalse] using hns
  · have hy'_snd : y'.1.1.2 = .sink := by
      have hq := (mem_pointedUpdateRel_iff.mp hy').2
      rw [← hsink i hi]
      exact (mem_synthActionRel_iff isDBINormal_bltGoalNormal bltViewBLT i _ _).mp hq
    have hbis := bltInit_bisimilar_sink y'.1.1.1
    have heq : (if y'.1.1.1 then bltWSinkTrue else bltWSinkFalse) = y' := by
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · cases y'.1.1.1 <;> rfl
      · cases y'.1.1.1 <;> exact hy'_snd.symm
    rwa [heq] at hbis

/-- Group bisimilarity between `(bltInit, false)` and `(bltInit ⊙ U, (false, 0))` for `{loki,
thor}`. -/
theorem blt_groupBisim_lt :
    GroupBisimilarBetween ({loki, thor} : Set BLTAgent)
      bltInitRel bltInitVal false bltUpdatedRel bltUpdatedVal bltUpdatedPoint := by
  refine blt_groupBisimilarBetween_of_synthNext_eq_sink fun i hi ↦ ?_
  rcases hi with rfl | rfl <;> simp

/-- Group bisimilarity between `(bltInit, false)` and `(bltInit ⊙ U, (true, 1))` for `{balder,
loki}`. -/
theorem blt_groupBisim_bl_pos1 :
    GroupBisimilarBetween ({balder, loki} : Set BLTAgent)
      bltInitRel bltInitVal false bltUpdatedRel bltUpdatedVal bltW1True := by
  refine blt_groupBisimilarBetween_of_synthNext_eq_sink fun i hi ↦ ?_
  rcases hi with rfl | rfl <;> simp [bltW1True]

/-- Group bisimilarity between `(bltInit, false)` and `(bltInit ⊙ U, (true, 2))` for
`{balder}`. -/
theorem blt_groupBisim_b_pos2 :
    GroupBisimilarBetween ({balder} : Set BLTAgent)
      bltInitRel bltInitVal false bltUpdatedRel bltUpdatedVal bltW2True := by
  refine blt_groupBisimilarBetween_of_synthNext_eq_sink fun i hi ↦ ?_
  rcases Set.mem_singleton_iff.mp hi with rfl
  simp [bltW2True]

/-- Group bisimilarity between `(bltInit, false)` and `(bltInit ⊙ U, (true, 3))` for `{balder,
loki}`. -/
theorem blt_groupBisim_bl_pos3 :
    GroupBisimilarBetween ({balder, loki} : Set BLTAgent)
      bltInitRel bltInitVal false bltUpdatedRel bltUpdatedVal bltW3True := by
  refine blt_groupBisimilarBetween_of_synthNext_eq_sink fun i hi ↦ ?_
  rcases hi with rfl | rfl <;> simp [bltW3True]

/-- All four $G$-modal equivalences hold between $(\mathcal{M}, v)$ and
$\mathcal{M} \odot \mathcal{U}_\varphi$. -/
theorem blt_groupModalEquivs :
    Formula.GroupModalEquiv ({loki, thor} : Set BLTAgent)
        bltInitRel bltInitVal false bltUpdatedRel bltUpdatedVal bltUpdatedPoint ∧
      Formula.GroupModalEquiv ({balder, loki} : Set BLTAgent)
        bltInitRel bltInitVal false bltUpdatedRel bltUpdatedVal bltW1True ∧
      Formula.GroupModalEquiv ({balder} : Set BLTAgent)
        bltInitRel bltInitVal false bltUpdatedRel bltUpdatedVal bltW2True ∧
      Formula.GroupModalEquiv ({balder, loki} : Set BLTAgent)
        bltInitRel bltInitVal false bltUpdatedRel bltUpdatedVal bltW3True :=
  ⟨bisme_group blt_groupBisim_lt, bisme_group blt_groupBisim_bl_pos1,
   bisme_group blt_groupBisim_b_pos2, bisme_group blt_groupBisim_bl_pos3⟩

private def bltUpdatedToFin8 : BLTUpdatedWorld → Fin 8
  | .c0False => 0
  | .c4True => 1
  | .c4False => 2
  | .c3True => 3
  | .c2True => 4
  | .c1True => 5
  | .sinkTrue => 6
  | .sinkFalse => 7

private def fin8ToBLTUpdated : Fin 8 → BLTUpdatedWorld
  | ⟨0, _⟩ => .c0False
  | ⟨1, _⟩ => .c4True
  | ⟨2, _⟩ => .c4False
  | ⟨3, _⟩ => .c3True
  | ⟨4, _⟩ => .c2True
  | ⟨5, _⟩ => .c1True
  | ⟨6, _⟩ => .sinkTrue
  | ⟨7, _⟩ => .sinkFalse

private def bltUpdatedWorldEquivFin8 : BLTUpdatedWorld ≃ Fin 8 where
  toFun := bltUpdatedToFin8
  invFun := fin8ToBLTUpdated
  left_inv w := by cases w <;> rfl
  right_inv k := by
    rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hn⟩ <;> first | rfl | omega

/-- The pointed update $(\mathcal{M}, v) \odot (\mathcal{U}_{\varphi}, 0)$ has exactly $8$
worlds. -/
theorem card_bltPointedUpdateWorld : Nat.card BLTPointedWorld = 8 := by
  have h := Nat.card_congr (bltExplicitUpdatedIso.toEquiv.symm.trans bltUpdatedWorldEquivFin8)
  simpa [Nat.card_fin] using h

/-- Unpruned product-update world carrier $\mathcal{M} \otimes \mathcal{U}_\varphi$ for the
Balder–Loki–Thor model. -/
abbrev BLTProdWorld : Type :=
  ProdUpdateWorld bltInitRel bltInitVal (synthActionPre (v := bltViewBLT))

private def bltProdToFin9 (x : BLTProdWorld) : Fin 9 :=
  match x.1.1, x.1.2 with
  | false, .root => 0
  | true, .root => 1
  | true, .node (.boxSubTop _) => 2
  | false, .node (.boxSubTop _) => 3
  | true, .node (.boxSubChild _ (.andLeft _ _ _)) => 4
  | false, .node (.boxSubChild _ (.andLeft _ _ _)) => 4
  | true, .node (.boxSubChild _ (.andRight _ _ (.boxAndTop _ _))) => 5
  | false, .node (.boxSubChild _ (.andRight _ _ (.boxAndTop _ _))) => 5
  | true, .node (.boxSubChild _ (.andRight _ _ (.boxAndChild _ _ _))) => 6
  | false, .node (.boxSubChild _ (.andRight _ _ (.boxAndChild _ _ _))) => 6
  | true, .sink => 7
  | false, .sink => 8

private def fin9ToBLTProd : Fin 9 → BLTProdWorld
  | ⟨0, _⟩ => ⟨(false, .root), by simp⟩
  | ⟨1, _⟩ => ⟨(true, .root), by simp⟩
  | ⟨2, _⟩ => ⟨(true, .node bltPos4), by simp⟩
  | ⟨3, _⟩ => ⟨(false, .node bltPos4), by simp⟩
  | ⟨4, _⟩ => ⟨(true, .node bltPos3), by simp⟩
  | ⟨5, _⟩ => ⟨(true, .node bltPos2), by simp⟩
  | ⟨6, _⟩ => ⟨(true, .node bltPos1), by simp⟩
  | ⟨7, _⟩ => ⟨(true, .sink), by simp⟩
  | ⟨8, _⟩ => ⟨(false, .sink), by simp⟩

private def bltProdWorldEquivFin9 : BLTProdWorld ≃ Fin 9 where
  toFun := bltProdToFin9
  invFun := fin9ToBLTProd
  left_inv x := by
    rcases x with ⟨⟨b, e⟩, hsat⟩
    rcases synthEvent_blt_cases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases b <;> first | exact Subtype.ext rfl | exact False.elim (by simp at hsat)
  right_inv k := by
    rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | n, hn⟩ <;> first | rfl | omega

/-- The product update $\mathcal{M} \otimes \mathcal{U}_\varphi$ has exactly $9$ worlds, one more
than `BLTPointedWorld` due to the unreachable pair `(true, .root)`. -/
theorem card_bltProdUpdateWorld : Nat.card BLTProdWorld = 9 := by
  simpa [Nat.card_fin] using Nat.card_congr bltProdWorldEquivFin9

end BalderLokiThor

section ProductUpdateBlowup

/-- Two-agent index type (`0 = a`, `1 = b`) for the product-update exponential blow-up example. -/
abbrev BoomAgent : Type := Fin 2

/-- Agent `a = 0` in `BoomAgent`. -/
abbrev boomA : BoomAgent := 0

/-- Agent `b = 1` in `BoomAgent`. -/
abbrev boomB : BoomAgent := 1

/-- Initial universal accessibility relations on `Bool` for the blow-up example. -/
@[expose] def boomInitRel : BoomAgent → SetRel Bool Bool := fun _ ↦ Set.univ

/-- Initial atomic valuation on `Bool` for the blow-up example: `p` holds at `true`. -/
@[expose] def boomInitVal : Unit → Set Bool := fun _ ↦ {true}

/-- Precondition map for the private announcement action model $\mathcal{U}$ (`true` has
precondition `p`; `false` has precondition `⊤`). -/
@[expose] def boomPre : Bool → Formula BoomAgent Unit :=
  fun e ↦ if e then Formula.var () else Formula.top

/-- Accessibility relations $Q_a, Q_b$ of $\mathcal{U}$: $Q_a$ is the diagonal and $Q_b$ points
every event to `false`. -/
@[expose] def boomActionRel : BoomAgent → SetRel Bool Bool :=
  fun i ↦ { q | if i = 0 then q.1 = q.2 else q.2 = false }

/-- Every pair of worlds is related in `boomInitRel` for both agents. -/
@[simp] theorem mem_boomInitRel_iff (i : BoomAgent) (x y : Bool) :
    (x, y) ∈ boomInitRel i ↔ True :=
  Iff.rfl

/-- Valuation membership in `boomInitVal` holds iff the world is `true`. -/
@[simp] theorem mem_boomInitVal_iff (p : Unit) (x : Bool) :
    x ∈ boomInitVal p ↔ x = true :=
  Iff.rfl

/-- Precondition of the announcement event `true` is the atom `p`. -/
@[simp] theorem boomPre_true : boomPre true = Formula.var () := rfl

/-- Precondition of the trivial event `false` is `⊤`. -/
@[simp] theorem boomPre_false : boomPre false = Formula.top := rfl

/-- Agent `a` distinguishes `true` and `false` in `boomActionRel`. -/
@[simp] theorem mem_boomActionRel_zero_iff (x y : Bool) :
    (x, y) ∈ boomActionRel boomA ↔ x = y := by
  simp [boomActionRel, boomA]

/-- Agent `b` considers only `false` accessible in `boomActionRel`. -/
@[simp] theorem mem_boomActionRel_one_iff (x y : Bool) :
    (x, y) ∈ boomActionRel boomB ↔ y = false := by
  simp [boomActionRel, boomB]

/-- General decomposition of a product update with `boomPre`:
`ProdUpdateWorld R V boomPre ≃ W ⊕ { w : W // w ∈ V () }`, showing that a model of $N$ worlds
and $k$ $p$-worlds updates to $N + k$ worlds. -/
def prodUpdateBoomEquiv {W : Type*} (R : BoomAgent → SetRel W W) (V : Unit → Set W) :
    ProdUpdateWorld R V boomPre ≃ W ⊕ { w : W // w ∈ V () } where
  toFun x :=
    match h : x.1.2 with
    | false => Sum.inl x.1.1
    | true => Sum.inr ⟨x.1.1, by simpa [h, boomPre] using x.2⟩
  invFun
    | Sum.inl w => ⟨(w, false), by simp [boomPre]⟩
    | Sum.inr w => ⟨(w.1, true), by simp [boomPre, w.2]⟩
  left_inv x := by
    rcases x with ⟨⟨w, e⟩, hw⟩
    cases e <;> rfl
  right_inv s := by
    cases s with
    | inl w => rfl
    | inr w => rfl

/-- Decomposition of the $p$-worlds after updating with `boomPre`: every $p$-world splits into
two $p$-worlds. -/
def prodUpdateBoomTrueEquiv {W : Type*} (R : BoomAgent → SetRel W W) (V : Unit → Set W) :
    { x : ProdUpdateWorld R V boomPre // x ∈ prodUpdateVal R V boomPre () } ≃
      { w : W // w ∈ V () } ⊕ { w : W // w ∈ V () } where
  toFun x :=
    match h : x.1.1.2 with
    | false => Sum.inl ⟨x.1.1.1, x.2⟩
    | true => Sum.inr ⟨x.1.1.1, x.2⟩
  invFun
    | Sum.inl w => ⟨⟨(w.1, false), by simp [boomPre]⟩, w.2⟩
    | Sum.inr w => ⟨⟨(w.1, true), by simp [boomPre, w.2]⟩, w.2⟩
  left_inv x := by
    rcases x with ⟨⟨⟨w, e⟩, hw⟩, hx⟩
    cases e <;> rfl
  right_inv s := by
    cases s with
    | inl w => rfl
    | inr w => rfl

/-- First product update $\mathcal{M} \otimes \mathcal{U}$. -/
abbrev BoomProd1 : Type := ProdUpdateWorld boomInitRel boomInitVal boomPre

/-- Accessibility relations of $\mathcal{M} \otimes \mathcal{U}$. -/
abbrev boomProd1Rel : BoomAgent → SetRel BoomProd1 BoomProd1 :=
  prodUpdateRel boomInitRel boomInitVal boomActionRel boomPre

/-- Valuation of $\mathcal{M} \otimes \mathcal{U}$. -/
abbrev boomProd1Val : Unit → Set BoomProd1 :=
  prodUpdateVal boomInitRel boomInitVal boomPre

/-- Second product update $(\mathcal{M} \otimes \mathcal{U}) \otimes \mathcal{U}$. -/
abbrev BoomProd2 : Type := ProdUpdateWorld boomProd1Rel boomProd1Val boomPre

/-- Accessibility relations of $(\mathcal{M} \otimes \mathcal{U}) \otimes \mathcal{U}$. -/
abbrev boomProd2Rel : BoomAgent → SetRel BoomProd2 BoomProd2 :=
  prodUpdateRel boomProd1Rel boomProd1Val boomActionRel boomPre

/-- Valuation of $(\mathcal{M} \otimes \mathcal{U}) \otimes \mathcal{U}$. -/
abbrev boomProd2Val : Unit → Set BoomProd2 :=
  prodUpdateVal boomProd1Rel boomProd1Val boomPre

/-- Third product update $((\mathcal{M} \otimes \mathcal{U}) \otimes \mathcal{U}) \otimes
\mathcal{U}$. -/
abbrev BoomProd3 : Type := ProdUpdateWorld boomProd2Rel boomProd2Val boomPre

private def sumFinEquiv (m n : ℕ) : Fin m ⊕ Fin n ≃ Fin (m + n) where
  toFun
    | Sum.inl i => Fin.castAdd n i
    | Sum.inr j => Fin.natAdd m j
  invFun k :=
    if h : k.1 < m then Sum.inl ⟨k.1, h⟩
    else Sum.inr ⟨k.1 - m, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.2]
    | inr j => simp
  right_inv k := by
    by_cases h : k.1 < m
    · simp [h]
    · simp [h, Fin.ext_iff]; omega

private def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun k := k == 1
  left_inv b := by cases b <;> rfl
  right_inv k := by
    rcases k with ⟨_ | _ | n, hn⟩
    · rfl
    · rfl
    · omega

private def boomInitTrueEquivFin1 : { b : Bool // b ∈ boomInitVal () } ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨true, rfl⟩
  left_inv x := by
    rcases x with ⟨b, hb⟩
    cases b
    · simp at hb
    · rfl
  right_inv k := by
    rcases k with ⟨_ | n, hn⟩
    · rfl
    · omega

private def boomProd1TrueEquivFin2 : { x : BoomProd1 // x ∈ boomProd1Val () } ≃ Fin 2 :=
  (prodUpdateBoomTrueEquiv boomInitRel boomInitVal).trans
    ((Equiv.sumCongr boomInitTrueEquivFin1 boomInitTrueEquivFin1).trans (sumFinEquiv 1 1))

private def boomProd1EquivFin3 : BoomProd1 ≃ Fin 3 :=
  (prodUpdateBoomEquiv boomInitRel boomInitVal).trans
    ((Equiv.sumCongr boolEquivFin2 boomInitTrueEquivFin1).trans (sumFinEquiv 2 1))

private def boomProd2TrueEquivFin4 : { x : BoomProd2 // x ∈ boomProd2Val () } ≃ Fin 4 :=
  (prodUpdateBoomTrueEquiv boomProd1Rel boomProd1Val).trans
    ((Equiv.sumCongr boomProd1TrueEquivFin2 boomProd1TrueEquivFin2).trans (sumFinEquiv 2 2))

private def boomProd2EquivFin5 : BoomProd2 ≃ Fin 5 :=
  (prodUpdateBoomEquiv boomProd1Rel boomProd1Val).trans
    ((Equiv.sumCongr boomProd1EquivFin3 boomProd1TrueEquivFin2).trans (sumFinEquiv 3 2))

private def boomProd3EquivFin9 : BoomProd3 ≃ Fin 9 :=
  (prodUpdateBoomEquiv boomProd2Rel boomProd2Val).trans
    ((Equiv.sumCongr boomProd2EquivFin5 boomProd2TrueEquivFin4).trans (sumFinEquiv 5 4))

/-- Cardinality of the first product update $\mathcal{M} \otimes \mathcal{U}$ is $3$. -/
theorem card_boomProd1 : Nat.card BoomProd1 = 3 := by
  simpa [Nat.card_fin] using Nat.card_congr boomProd1EquivFin3

/-- Cardinality of the second product update $(\mathcal{M} \otimes \mathcal{U}) \otimes
\mathcal{U}$ is $5$ ($2 \cdot 3 - 1$). -/
theorem card_boomProd2 : Nat.card BoomProd2 = 5 := by
  simpa [Nat.card_fin] using Nat.card_congr boomProd2EquivFin5

/-- Cardinality of the third product update $((\mathcal{M} \otimes \mathcal{U}) \otimes
\mathcal{U}) \otimes \mathcal{U}$ is $9$ ($2 \cdot 5 - 1$). -/
theorem card_boomProd3 : Nat.card BoomProd3 = 9 := by
  simpa [Nat.card_fin] using Nat.card_congr boomProd3EquivFin9

/-- Precondition satisfaction at `(true, true)` in the blow-up model. -/
theorem boomPre_true_sat :
    (boomPre true).KripkeSatisfies boomInitRel boomInitVal true := by
  simp

/-- Pointed update world type $\mathcal{M} \odot \mathcal{U}$ for the blow-up example. -/
abbrev BoomPointed1 : Type :=
  PointedUpdateWorld boomInitRel boomInitVal boomActionRel boomPre true true boomPre_true_sat

/-- Accessibility relations of $\mathcal{M} \odot \mathcal{U}$ for the blow-up example. -/
abbrev boomPointed1Rel : BoomAgent → SetRel BoomPointed1 BoomPointed1 :=
  pointedUpdateRel boomInitRel boomInitVal boomActionRel boomPre true true boomPre_true_sat

/-- Valuation of $\mathcal{M} \odot \mathcal{U}$ for the blow-up example. -/
abbrev boomPointed1Val : Unit → Set BoomPointed1 :=
  pointedUpdateVal boomInitRel boomInitVal boomActionRel boomPre true true boomPre_true_sat

/-- Distinguished world `(true, true)` of $\mathcal{M} \odot \mathcal{U}$. -/
abbrev boomPointed1Pt : BoomPointed1 :=
  pointedUpdatePoint true true boomPre_true_sat

private lemma boomProd1_all_reachable (x : BoomProd1) :
    PointedUpdateReachable boomInitRel boomInitVal boomActionRel boomPre true true
      boomPre_true_sat x := by
  rcases x with ⟨⟨w, e⟩, hw⟩
  cases e
  · exact PointedUpdateReachable.step boomB PointedUpdateReachable.root trivial
      ((mem_boomActionRel_one_iff true false).mpr rfl)
  · cases w
    · exact False.elim (by simp [boomPre] at hw)
    · exact PointedUpdateReachable.root

/-- Equivalence between `BoomPointed1` and `BoomProd1` (every world in $\mathcal{M} \otimes
\mathcal{U}$ is reachable from `(true, true)`). -/
def boomPointed1EquivProd1 : BoomPointed1 ≃ BoomProd1 where
  toFun x := x.1
  invFun x := ⟨x, boomProd1_all_reachable x⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Cardinality of the pointed update $\mathcal{M} \odot \mathcal{U}$ is $3$. -/
theorem card_boomPointed1 : Nat.card BoomPointed1 = 3 := by
  rw [Nat.card_congr boomPointed1EquivProd1, card_boomProd1]

/-- Pointed `KripkeIso` between $\mathcal{M} \odot \mathcal{U}$ and
$\mathcal{M} \otimes \mathcal{U}$. -/
def boomPointed_iso_prod :
    KripkeIso boomPointed1Rel boomPointed1Val boomProd1Rel boomProd1Val where
  toEquiv := boomPointed1EquivProd1
  map_rel' _ _ _ := Iff.rfl
  map_val' _ _ := Iff.rfl

/-- Precondition satisfaction at `boomPointed1Pt` for the second pointed update. -/
theorem boomPre_true_sat₂ :
    (boomPre true).KripkeSatisfies boomPointed1Rel boomPointed1Val boomPointed1Pt := by
  simp [boomPointed1Val, boomPointed1Pt]

/-- Second pointed update $(\mathcal{M} \odot \mathcal{U}) \odot \mathcal{U}$. -/
abbrev BoomPointed2 : Type :=
  PointedUpdateWorld boomPointed1Rel boomPointed1Val boomActionRel boomPre
    boomPointed1Pt true boomPre_true_sat₂

/-- Accessibility relations of $(\mathcal{M} \odot \mathcal{U}) \odot \mathcal{U}$. -/
abbrev boomPointed2Rel : BoomAgent → SetRel BoomPointed2 BoomPointed2 :=
  pointedUpdateRel boomPointed1Rel boomPointed1Val boomActionRel boomPre
    boomPointed1Pt true boomPre_true_sat₂

/-- Valuation of $(\mathcal{M} \odot \mathcal{U}) \odot \mathcal{U}$. -/
abbrev boomPointed2Val : Unit → Set BoomPointed2 :=
  pointedUpdateVal boomPointed1Rel boomPointed1Val boomActionRel boomPre
    boomPointed1Pt true boomPre_true_sat₂

/-- Distinguished world `((true, true), true)` of $(\mathcal{M} \odot \mathcal{U}) \odot
\mathcal{U}$. -/
abbrev boomPointed2Pt : BoomPointed2 :=
  pointedUpdatePoint boomPointed1Pt true boomPre_true_sat₂

private lemma boomPointed2_reachable_double {x : BoomProd1}
    (hx : PointedUpdateReachable boomInitRel boomInitVal boomActionRel boomPre true true
      boomPre_true_sat x) :
    ∃ hz : (boomPre x.1.2).KripkeSatisfies boomPointed1Rel boomPointed1Val ⟨x, hx⟩,
      PointedUpdateReachable boomPointed1Rel boomPointed1Val boomActionRel boomPre
        boomPointed1Pt true boomPre_true_sat₂ ⟨(⟨x, hx⟩, x.1.2), hz⟩ := by
  induction hx with
  | root => exact ⟨boomPre_true_sat₂, PointedUpdateReachable.root⟩
  | @step x₁ x₂ i hx₁ hR hQ ih =>
    obtain ⟨hz₁, hr₁⟩ := ih
    have hsat : (boomPre x₂.1.2).KripkeSatisfies boomPointed1Rel boomPointed1Val
        ⟨x₂, PointedUpdateReachable.step i hx₁ hR hQ⟩ := by
      cases he : x₂.1.2
      · exact Formula.kripkeSatisfies_top.mpr trivial
      · have h := x₂.2
        simp only [boomPre, he, ↓reduceIte, Formula.kripkeSatisfies_var] at h ⊢
        exact h
    exact ⟨hsat, PointedUpdateReachable.step i hr₁ ⟨hR, hQ⟩ hQ⟩

private lemma boomActionRel_det (i : BoomAgent) {e₁ e₂ e₃ : Bool}
    (h₁ : (e₁, e₂) ∈ boomActionRel i) (h₂ : (e₁, e₃) ∈ boomActionRel i) : e₂ = e₃ := by
  rcases i with ⟨_ | _ | n, hn⟩
  · change (e₁, e₂) ∈ boomActionRel boomA at h₁
    change (e₁, e₃) ∈ boomActionRel boomA at h₂
    rw [mem_boomActionRel_zero_iff] at h₁ h₂
    exact h₁.symm.trans h₂
  · change (e₁, e₂) ∈ boomActionRel boomB at h₁
    change (e₁, e₃) ∈ boomActionRel boomB at h₂
    rw [mem_boomActionRel_one_iff] at h₁ h₂
    exact h₁.trans h₂.symm
  · omega

private lemma boomPointed2_snd_eq {y : ProdUpdateWorld boomPointed1Rel boomPointed1Val boomPre}
    (hy : PointedUpdateReachable boomPointed1Rel boomPointed1Val boomActionRel boomPre
      boomPointed1Pt true boomPre_true_sat₂ y) :
    y.1.2 = y.1.1.1.1.2 := by
  induction hy with
  | root => rfl
  | @step y₁ y₂ i _ hR hQ ih =>
    obtain ⟨_, hQ₁⟩ := mem_pointedUpdateRel_iff.mp hR
    exact boomActionRel_det i (ih ▸ hQ) hQ₁

/-- Pointed `KripkeIso` between $\mathcal{M} \odot \mathcal{U}$ and
$(\mathcal{M} \odot \mathcal{U}) \odot \mathcal{U}$. -/
def boomPointed_iso_double :
    KripkeIso boomPointed1Rel boomPointed1Val boomPointed2Rel boomPointed2Val where
  toEquiv :=
    { toFun := fun z ↦
        let hz := boomPointed2_reachable_double z.2
        ⟨⟨(z, z.1.1.2), hz.1⟩, hz.2⟩
      invFun := fun y ↦ y.1.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by
        have hy := boomPointed2_snd_eq y.2
        exact Subtype.ext (Subtype.ext (Prod.ext rfl hy.symm)) }
  map_rel' := fun i z z' ↦ by
    simp only [mem_pointedUpdateRel_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (mem_pointedUpdateRel_iff.mp h).2⟩⟩
  map_val' := fun _ _ ↦ Iff.rfl

/-- Pointedness of `boomPointed_iso_double`. -/
theorem boomPointed_iso_double_point :
    boomPointed_iso_double.toEquiv boomPointed1Pt = boomPointed2Pt :=
  Subtype.ext (Subtype.ext (Prod.ext rfl rfl))

end ProductUpdateBlowup

section IndependenceExample

/-- Independent formula $\theta = \neg B_b B_b p \lor B_t B_l p$ for the Balder–Loki–Thor
scenario. -/
@[expose] def bltIndepFormula : Formula BLTAgent Unit :=
  ((Formula.box balder (Formula.box balder (Formula.var ()))).neg).or
    (Formula.box thor (Formula.box loki (Formula.var ())))

/-- Dependent formula $\eta = \neg B_b B_t p$ for the Balder–Loki–Thor scenario. -/
@[expose] def bltDepFormula : Formula BLTAgent Unit :=
  (Formula.box balder (Formula.box thor (Formula.var ()))).neg

/-- $\theta = \neg B_b B_b p \lor B_t B_l p$ is independent of `bltGoalNormal`. -/
theorem isIndependent_bltIndepFormula : IsIndependent bltViewBLT bltIndepFormula := by
  rw [isIndependent_iff, bltIndepFormula, Formula.or_def]
  simp only [hasTopShape_neg_iff, hasTopShape_and_iff]
  rw [hasTopShape_box_iff isDBINormal_bltGoalNormal,
    hasTopShape_box_iff isDBINormal_bltGoalNormal,
    hasTopShape_box_iff isDBINormal_bltGoalNormal,
    hasTopShape_box_iff isDBINormal_bltGoalNormal]
  simp [balder, loki, thor]

/-- $\theta$ holds at `(bltInit, false)`. -/
theorem bltInit_satisfies_bltIndepFormula :
    bltIndepFormula.KripkeSatisfies bltInitRel bltInitVal false := by
  rw [bltIndepFormula, Formula.kripkeSatisfies_or, Formula.kripkeSatisfies_neg]
  refine Or.inl fun h ↦ ?_
  have hff := h false trivial false trivial
  simp at hff

/-- $\theta$ remains true in $(\mathcal{M}, v) \odot (\mathcal{U}_{\varphi}, 0)$. -/
theorem bltUpdated_satisfies_bltIndepFormula :
    bltIndepFormula.KripkeSatisfies bltUpdatedRel bltUpdatedVal bltUpdatedPoint :=
  (update_synth_minimality isDBINormal_bltGoalNormal bltViewBLT bltRootPreSat
    isIndependent_bltIndepFormula).mp bltInit_satisfies_bltIndepFormula

/-- $\eta = \neg B_b B_t p$ is not independent of `bltGoalNormal`. -/
theorem not_isIndependent_bltDepFormula : ¬ IsIndependent bltViewBLT bltDepFormula := by
  intro hind
  rw [isIndependent_iff, bltDepFormula, hasTopShape_neg_iff,
    hasTopShape_box_iff isDBINormal_bltGoalNormal,
    hasTopShape_box_iff isDBINormal_bltGoalNormal,
    hasTopShape_var_iff] at hind
  have hpre : synthActionPre (.node bltPos3) = Formula.top := by
    simpa [balder, thor] using hind.2.2
  cases hpre

/-- $\eta = \neg B_b B_t p$ holds at `(bltInit, false)`. -/
theorem bltInit_satisfies_bltDepFormula :
    bltDepFormula.KripkeSatisfies bltInitRel bltInitVal false := by
  intro h
  have hff := h false trivial false trivial
  simp at hff

/-- $\eta = \neg B_b B_t p$ becomes false in $(\mathcal{M}, v) \odot (\mathcal{U}_{\varphi}, 0)$.
-/
theorem bltUpdated_not_satisfies_bltDepFormula :
    ¬ bltDepFormula.KripkeSatisfies bltUpdatedRel bltUpdatedVal bltUpdatedPoint := by
  intro hnot
  have hbt : (Formula.box balder (Formula.box thor (Formula.var ()))).KripkeSatisfies
      bltUpdatedRel bltUpdatedVal bltUpdatedPoint := by
    intro w hw
    exact ((bltUpdated_satisfies_bltGoalNormal w hw).1)
  exact hnot hbt

end IndependenceExample

section ErratumCounterexampleAndNonVacuity

/-- Empty accessibility relations on `ℤ` for two agents, witnessing that weak privatization does
not imply full privatization when path-accessible clusters may be empty. -/
@[expose] def counterexRel : Fin 2 → SetRel ℤ ℤ := fun _ ↦ ∅

/-- DBI-normal formula $B_0 p$ for the weak-privatization vs. privatization counterexample. -/
@[expose] def counterexFormula : Formula (Fin 2) Unit := Formula.box (0 : Fin 2) (Formula.var ())

/-- `counterexFormula` is DBI normal. -/
theorem isDBINormal_counterexFormula : IsDBINormal counterexFormula :=
  IsDBINormal.box_prop 0 (isPropositional_var ())

/-- `DBIView` witness for `counterexFormula`. -/
@[expose] def counterexView : DBIView (Fin 2) Unit counterexFormula :=
  DBIView.boxProp (i := 0) (isPropositional_var ())

private lemma counterex_cluster_cons (w : ℤ) (i : Fin 2) (s : List (Fin 2)) :
    cluster counterexRel w (i :: s) = ∅ := by
  ext u
  simp [counterexRel]

/-- `(counterexRel, 0)` is weakly privatized w.r.t. `counterexView`. -/
theorem counterex_isWeaklyPrivatized :
    IsWeaklyPrivatized counterexRel (0 : ℤ) counterexView := by
  intro σ _ s _ hne
  cases hσseq : agSeq σ with
  | nil =>
    cases s with
    | nil => exact False.elim (hne hσseq.symm)
    | cons j tl =>
      rw [counterex_cluster_cons]
      exact disjoint_bot_right
  | cons i tl =>
    rw [counterex_cluster_cons]
    exact disjoint_bot_left

/-- `(counterexRel, 0)` satisfies the walk-accessibility singleton condition on every member of
every root-path cluster. -/
theorem counterex_walkAcc_cond :
    ∀ σ ∈ rootPaths counterexView, ∀ s ∈ cluster counterexRel (0 : ℤ) (agSeq σ),
      (agSeq '' walkAcc s counterexRel (0 : ℤ)).encard = 1 :=
  (isWeaklyPrivatized_iff_walkAcc isDBINormal_counterexFormula counterexView).mp
    counterex_isWeaklyPrivatized

/-- `(counterexRel, 0)` is not privatized w.r.t. `counterexView`, because the root-path cluster
for agent `0` is empty. -/
theorem counterex_not_isPrivatized :
    ¬ IsPrivatized counterexRel (0 : ℤ) counterexView := by
  intro hpriv
  let σ : List (TreeEdge (ModalTreeNode counterexView) (Fin 2)) :=
    [⟨.root, .node (.boxPropTop 0 (isPropositional_var ())), 0⟩]
  have hσ : σ ∈ rootPaths counterexView :=
    IsTreePath.cons (ModalTreeEdge.boxProp 0 (isPropositional_var ())) (IsTreePath.nil _)
  have hne := (hpriv σ hσ).1
  change (cluster counterexRel (0 : ℤ) [0]).Nonempty at hne
  rw [counterex_cluster_cons] at hne
  exact Set.not_nonempty_empty hne

/-- Combined counterexample on the nontrivial infinite frame `ℤ` with two agents `Fin 2` showing
that `IsWeaklyPrivatized` and the walk-accessibility singleton condition hold while `IsPrivatized`
fails. -/
theorem cor_weakly_privat_via_wacc_literal_counterexample :
    ∃ (I : Type) (W : Type) (_ : Nontrivial I) (_ : Nontrivial W)
      (R : I → SetRel W W) (w : W) (φ : Formula I Unit) (v : DBIView I Unit φ),
      IsDBINormal φ ∧
        IsWeaklyPrivatized R w v ∧
        (∀ σ ∈ rootPaths v, ∀ s ∈ cluster R w (agSeq σ),
          (agSeq '' walkAcc s R w).encard = 1) ∧
        ¬ IsPrivatized R w v :=
  ⟨Fin 2, ℤ, inferInstance, inferInstance, counterexRel, 0, counterexFormula, counterexView,
    isDBINormal_counterexFormula, counterex_isWeaklyPrivatized, counterex_walkAcc_cond,
    counterex_not_isPrivatized⟩

private lemma bltUpdated_cluster_nonempty (w : BLTPointedWorld) :
    ∀ s : List BLTAgent, (cluster bltUpdatedRel w s).Nonempty
  | [] => ⟨w, Set.mem_singleton w⟩
  | a :: tl => by
    obtain ⟨y, hwy⟩ := bltUpdated_serial w a
    obtain ⟨z, hyz⟩ := bltUpdated_cluster_nonempty y tl
    exact ⟨z, ⟨y, hwy, hyz⟩⟩

/-- $(\mathcal{M}, v) \odot (\mathcal{U}_\varphi, 0)$ in the Balder–Loki–Thor scenario is fully
privatized w.r.t. `bltViewBLT`. -/
theorem bltUpdated_isPrivatized :
    IsPrivatized bltUpdatedRel bltUpdatedPoint bltViewBLT :=
  (isPrivatized_iff_nonempty_and_weaklyPrivatized bltViewBLT).mpr
    ⟨fun σ _ ↦ bltUpdated_cluster_nonempty bltUpdatedPoint (agSeq σ),
     synth_pointedUpdate_isWeaklyPrivatized_of isDBINormal_bltGoalNormal bltViewBLT bltRootPreSat⟩

/-- Joint non-vacuity witness tying together `IsK45Frame`, `IsDBINormal`, update synthesis
satisfaction, `IsIdempotentAction`, `IsPrivatized`, and `IsWeaklyPrivatized` on the
Balder–Loki–Thor model. -/
theorem joint_nonvacuity_blt :
    ∃ (I : Type) (W : Type) (_ : Nontrivial I) (_ : Nontrivial W)
      (R : I → SetRel W W) (V : Unit → Set W) (w : W)
      (φ : Formula I Unit) (v : DBIView I Unit φ),
      IsK45Frame R ∧
        IsDBINormal φ ∧
        IsIdempotentAction (synthActionRel v) synthActionPre .root ∧
        IsPrivatized (synthActionRel v) .root v ∧
        ∃ hw : (synthActionPre (.root : SynthEvent v)).KripkeSatisfies R V w,
          φ.KripkeSatisfies
            (pointedUpdateRel R V (synthActionRel v) synthActionPre w .root hw)
            (pointedUpdateVal R V (synthActionRel v) synthActionPre w .root hw)
            (pointedUpdatePoint w SynthEvent.root hw) ∧
          IsWeaklyPrivatized
            (pointedUpdateRel R V (synthActionRel v) synthActionPre w .root hw)
            (pointedUpdatePoint w SynthEvent.root hw) v ∧
          IsPrivatized
            (pointedUpdateRel R V (synthActionRel v) synthActionPre w .root hw)
            (pointedUpdatePoint w SynthEvent.root hw) v :=
  ⟨BLTAgent, Bool, inferInstance, inferInstance, bltInitRel, bltInitVal, false,
    bltGoalNormal, bltViewBLT,
    isK45Frame_bltInitRel,
    isDBINormal_bltGoalNormal,
    synth_action_idempotent isDBINormal_bltGoalNormal bltViewBLT,
    synth_action_isPrivatized isDBINormal_bltGoalNormal bltViewBLT,
    bltRootPreSat,
    bltUpdated_satisfies_bltGoalNormal,
    synth_pointedUpdate_isWeaklyPrivatized_of isDBINormal_bltGoalNormal bltViewBLT bltRootPreSat,
    bltUpdated_isPrivatized⟩

end ErratumCounterexampleAndNonVacuity

end Papers.arxiv_2406_10010
