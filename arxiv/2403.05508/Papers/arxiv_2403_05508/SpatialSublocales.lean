module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mbekezeli Nxumalo, "On maximal nowhere
   dense sublocales", arXiv:2403.05508, https://arxiv.org/abs/2403.05508. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Frame.ExtremallyDisconnected
public import PaperLib.Order.Frame.Nucleus
public import PaperLib.Order.Frame.Point
public import PaperLib.Order.Frame.Regular
public import Mathlib.Order.Atoms
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Completely Regular Frames, $T_D$-Spaces, and Spatial Induced Sublocales

This module develops, under standard Lean axioms, the point-free separation and spatial-sublocale
foundations for Mbekezeli Nxumalo, *"On maximal nowhere dense sublocales"*,
`arXiv:2403.05508v1`:

1. **Completely below relation and completely regular frames**:
   - `CompletelyBelow` ($a \prec\!\!\prec b$), parameterized by strictly interpolating
     `Order.RatherBelow` chains indexed by $\mathbb{Q} \cap [0, 1]$, with order, lattice, and
     midpoint-interpolation laws (`CompletelyBelow.ratherBelow`, `CompletelyBelow.le`,
     `bot_completelyBelow`, `completelyBelow_top`, `CompletelyBelow.mono`,
     `CompletelyBelow.sup_left`, `CompletelyBelow.inf_right`, `CompletelyBelow.exists_between`).
   - `IsCompletelyRegularFrame`, `IsCompletelyRegularFrame.toIsRegularFrame`, maximality of
     meet-prime points in regular frames (`infPrime_isCoatom_of_isRegularFrame`,
     `sup_infPrime_eq_top_iff_not_le`), and the topological equivalence
     `isCompletelyRegularFrame_opens_iff_completelyRegularSpace`
     (`instIsCompletelyRegularFrameOpens`), together with
     `literalCompletelyBelow_sSup_top_eq_bot_opens_real`.
2. **$T_D$-spaces (`TDSpace`)**:
   - `TDSpace`, requiring every singleton $\{x\}$ to be locally closed (`coborder {x}` open), the
     implications `T1Space.toTDSpace` and `TDSpace.toT0Space`, subspace inheritance
     `instTDSpaceSubtype`, and concrete witnesses (`sierpinskiTopology`, `tdSpace_sierpinski_bool`,
     `not_t1Space_sierpinski_bool`, `not_tdSpace_indiscrete_bool`).
3. **Spatial induced nuclei and sublocales $\widetilde{A}$ on `TopologicalSpace.Opens X`**:
   - `inducedNucleus`, `inducedSublocale`, and `spacePointElement`
     ($\widetilde{x} = X \setminus \overline{\{x\}}$).
   - Unconditional laws on arbitrary topological spaces (`inducedSublocale_empty`,
     `inducedSublocale_univ`, `inducedSublocale_mono`, `inducedSublocale_union`,
     `inducedSublocale_inter_le`, `inducedSublocale_of_isOpen`, `inducedSublocale_of_isClosed`,
     `inducedNucleus_bot`, `closure_inducedSublocale`, `isDense_inducedSublocale_iff`,
     `isNowhereDense_iff_inducedSublocale`, `biSup_inducedSublocale_singleton`,
     `inducedSublocale_inter_of_isOpen_right`, `inducedSublocale_inter_of_isClosed_right`,
     `isCompl_inducedSublocale_of_isLocallyClosed`, `sInf_inducedSublocale_closed_inf`).
   - `TDSpace` reflection, supplement, and binary-intersection theorems
     (`spacePointElement_mem_inducedSublocale_iff`, `inducedSublocale_le_inducedSublocale_iff`,
     `inducedSublocale_injective`, `inducedSublocale_eq_bot_iff`, `inducedSublocale_compl`,
     `inducedSublocale_inter_of_isCompl`, `inter_eq_empty_iff_inducedSublocale_inf_eq_bot`), plus
     the indiscrete counterexample `inducedSublocale_inter_ne_inf_indiscrete_bool`.

## Main declarations

- `Papers.«arxiv-2403.05508».CompletelyBelow`,
  `Papers.«arxiv-2403.05508».IsCompletelyRegularFrame`,
  `Papers.«arxiv-2403.05508».IsCompletelyRegularFrame.toIsRegularFrame`,
  `Papers.«arxiv-2403.05508».infPrime_isCoatom_of_isRegularFrame`,
  `Papers.«arxiv-2403.05508».sup_infPrime_eq_top_iff_not_le`,
  `Papers.«arxiv-2403.05508».instIsCompletelyRegularFrameOpens`,
  `Papers.«arxiv-2403.05508».isCompletelyRegularFrame_opens_iff_completelyRegularSpace`.
- `Papers.«arxiv-2403.05508».TDSpace`, `Papers.«arxiv-2403.05508».T1Space.toTDSpace`,
  `Papers.«arxiv-2403.05508».TDSpace.toT0Space`,
  `Papers.«arxiv-2403.05508».tdSpace_sierpinski_bool`,
  `Papers.«arxiv-2403.05508».not_t1Space_sierpinski_bool`,
  `Papers.«arxiv-2403.05508».not_tdSpace_indiscrete_bool`.
- `Papers.«arxiv-2403.05508».inducedNucleus`, `Papers.«arxiv-2403.05508».inducedSublocale`,
  `Papers.«arxiv-2403.05508».spacePointElement`,
  `Papers.«arxiv-2403.05508».closure_inducedSublocale`,
  `Papers.«arxiv-2403.05508».isNowhereDense_iff_inducedSublocale`,
  `Papers.«arxiv-2403.05508».sInf_inducedSublocale_closed_inf`,
  `Papers.«arxiv-2403.05508».inducedSublocale_le_inducedSublocale_iff`,
  `Papers.«arxiv-2403.05508».inducedSublocale_compl`,
  `Papers.«arxiv-2403.05508».inducedSublocale_inter_of_isCompl`,
  `Papers.«arxiv-2403.05508».inducedSublocale_inter_ne_inf_indiscrete_bool`.

## Source correspondence

- `main.tex` (`arXiv:2403.05508v1`):
  - Section 1.1 (`\label{subsect11}`, line 148) and Section 4 (line 500): `CompletelyBelow`,
    `IsCompletelyRegularFrame`, `IsCompletelyRegularFrame.toIsRegularFrame`,
    `infPrime_isCoatom_of_isRegularFrame`, `sup_infPrime_eq_top_iff_not_le`,
    `instIsCompletelyRegularFrameOpens`,
    `isCompletelyRegularFrame_opens_iff_completelyRegularSpace`.
  - Section 1.2 (`\label{subsect12}`, line 166) and Section 2 (lines 259, 279, 292–293, 301):
    `TDSpace`, `inducedNucleus`, `inducedSublocale`, `inducedSublocale_union`,
    `inducedSublocale_inter_le`, `inducedSublocale_of_isOpen`, `inducedSublocale_of_isClosed`,
    `closure_inducedSublocale`, `isNowhereDense_iff_inducedSublocale`,
    `inducedSublocale_le_inducedSublocale_iff`.
  - Lemma 2.7 (`\label{binaryintersection}`, lines 261–267) and Lemma 2.8 (`\label{N1}`,
    lines 273–280): `inducedSublocale_inter_of_isOpen_right`,
    `inducedSublocale_inter_of_isClosed_right`, `inducedSublocale_inter_of_isCompl`,
    `inter_eq_empty_iff_inducedSublocale_inf_eq_bot`.
  - Section 4 (lines 492, 498, 502, and Lemma 4.2 `\label{lemmainacc}`, lines 504–515):
    `spacePointElement`, `inducedNucleus_bot`, `biSup_inducedSublocale_singleton`,
    `inducedSublocale_compl`, `sInf_inducedSublocale_closed_inf`.

## Formalization notes

1. In Section 1.1 (`\label{subsect11}`, line 148), the preliminary recall of $a \prec\!\!\prec b$
   contains a typographical slip writing "$a = 0$, $b = 1$" in place of "$x_0 = a$, $x_1 = b$".
   `CompletelyBelow` formalizes the standard endpoint conditions $x_0 = a$ and $x_1 = b$, while
   `literalCompletelyBelow_sSup_top_eq_bot_opens_real` records that the literal wording forces
   $\bigvee \{x \in \mathfrak{O}\mathbb{R} : x \prec\!\!\prec 1\} = \emptyset \neq \mathbb{R}$.
2. In Lemma 2.7 (`\label{binaryintersection}`, lines 261–267), the proof rewrites
   $\widetilde{X \setminus B} = \mathfrak{O}X \setminus \widetilde{B}$ for an arbitrary
   topological space $X$ and subset $B \subseteq X$ with $\widetilde{B}$ complemented in
   $\mathfrak{O}X$. While this holds unconditionally when $B$ is open or closed
   (`inducedSublocale_inter_of_isOpen_right`, `inducedSublocale_inter_of_isClosed_right`), for an
   arbitrary subset $B$ with $\widetilde{B}$ complemented the identity requires $X$ to be a
   $T_D$-space (`inducedSublocale_inter_of_isCompl`), as witnessed on $(\mathrm{Bool}, \top)$ by
   `inducedSublocale_inter_ne_inf_indiscrete_bool`. All downstream uses in the paper already
   assume $X$ is a $T_D$-space (or Tychonoff).
-/

@[expose] public section

namespace Papers.arxiv_2403_05508

/-! ### Completely below relation and completely regular frames -/

section CompletelyBelow

variable {L : Type*} [Order.Frame L]

/-- The point-free completely-below relation $a \prec\!\!\prec b$ on a frame `L`: there exists a
family `x` indexed by $\mathbb{Q} \cap [0, 1]$ with $x_0 = a$, $x_1 = b$, and
`Order.RatherBelow (x i) (x j)` whenever `i < j`. -/
def CompletelyBelow (a b : L) : Prop :=
  ∃ x : {q : ℚ // q ∈ Set.Icc (0 : ℚ) 1} → L,
    x ⟨0, by norm_num⟩ = a ∧ x ⟨1, by norm_num⟩ = b ∧
      ∀ i j : {q : ℚ // q ∈ Set.Icc (0 : ℚ) 1}, i < j → Order.RatherBelow (x i) (x j)

/-- Unfolding equation for `CompletelyBelow`. -/
theorem completelyBelow_def (a b : L) :
    CompletelyBelow a b =
      (∃ x : {q : ℚ // q ∈ Set.Icc (0 : ℚ) 1} → L,
        x ⟨0, by norm_num⟩ = a ∧ x ⟨1, by norm_num⟩ = b ∧
          ∀ i j : {q : ℚ // q ∈ Set.Icc (0 : ℚ) 1}, i < j → Order.RatherBelow (x i) (x j)) := rfl

@[grind =]
theorem completelyBelow_iff {a b : L} :
    CompletelyBelow a b ↔
      ∃ x : {q : ℚ // q ∈ Set.Icc (0 : ℚ) 1} → L,
        x ⟨0, by norm_num⟩ = a ∧ x ⟨1, by norm_num⟩ = b ∧
          ∀ i j : {q : ℚ // q ∈ Set.Icc (0 : ℚ) 1}, i < j → Order.RatherBelow (x i) (x j) :=
  Iff.rfl

/-- Every completely-below pair satisfies `Order.RatherBelow`. -/
theorem CompletelyBelow.ratherBelow {a b : L} (h : CompletelyBelow a b) :
    Order.RatherBelow a b := by
  obtain ⟨x, rfl, rfl, hx⟩ := h
  exact hx ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ (Subtype.mk_lt_mk.mpr zero_lt_one)

/-- If `a` is completely below `b`, then `aᶜᶜ ≤ b`. -/
theorem CompletelyBelow.le_compl_compl {a b : L} (h : CompletelyBelow a b) : aᶜᶜ ≤ b :=
  h.ratherBelow.le_compl_compl

/-- If `a` is completely below `b`, then `a ≤ b`. -/
theorem CompletelyBelow.le {a b : L} (h : CompletelyBelow a b) : a ≤ b :=
  h.ratherBelow.le

/-- The bottom element `⊥` is completely below every element of a frame. -/
@[simp]
theorem bot_completelyBelow (a : L) : CompletelyBelow ⊥ a := by
  refine ⟨fun i ↦ if (i : ℚ) = 1 then a else ⊥, by norm_num, by norm_num, fun i j hij ↦ ?_⟩
  have hi : (i : ℚ) ≠ 1 := ne_of_lt (lt_of_lt_of_le (Subtype.mk_lt_mk.mp hij) j.2.2)
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]
  exact Order.bot_ratherBelow _

/-- Every element of a frame is completely below the top element `⊤`. -/
@[simp]
theorem completelyBelow_top (a : L) : CompletelyBelow a ⊤ := by
  refine ⟨fun i ↦ if (i : ℚ) = 0 then a else ⊤, by norm_num, by norm_num, fun i j hij ↦ ?_⟩
  have hj : (j : ℚ) ≠ 0 := ne_of_gt (lt_of_le_of_lt i.2.1 (Subtype.mk_lt_mk.mp hij))
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false hj)]
  exact Order.ratherBelow_top _

/-- `CompletelyBelow` is antitone in its first argument and monotone in its second argument. -/
theorem CompletelyBelow.mono {a' a b b' : L} (ha : a' ≤ a) (hab : CompletelyBelow a b)
    (hb : b ≤ b') : CompletelyBelow a' b' := by
  obtain ⟨x, rfl, rfl, hx⟩ := hab
  let y : {q : ℚ // q ∈ Set.Icc (0 : ℚ) 1} → L :=
    fun i ↦ if (i : ℚ) = 0 then a' else if (i : ℚ) = 1 then b' else x i
  refine ⟨y, by simp [y], by norm_num [y], fun i j hij ↦ ?_⟩
  have hi₁ : (i : ℚ) ≠ 1 := ne_of_lt (lt_of_lt_of_le (Subtype.mk_lt_mk.mp hij) j.2.2)
  have hj₀ : (j : ℚ) ≠ 0 := ne_of_gt (lt_of_le_of_lt i.2.1 (Subtype.mk_lt_mk.mp hij))
  have hyi : y i ≤ x i := by
    dsimp only [y]
    rcases eq_or_ne (i : ℚ) 0 with h₀ | h₀
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h₀)]
      exact (Subtype.ext h₀ : i = ⟨0, by norm_num⟩) ▸ ha
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h₀), ite_eq_right_of_eq_false _ _ (eq_false hi₁)]
  have hxj : x j ≤ y j := by
    dsimp only [y]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hj₀)]
    rcases eq_or_ne (j : ℚ) 1 with h₁ | h₁
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h₁)]
      exact (Subtype.ext h₁ : j = ⟨1, by norm_num⟩) ▸ hb
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h₁)]
  exact (hx i j hij).mono hyi hxj

/-- Binary joins on the left preserve `CompletelyBelow`. -/
theorem CompletelyBelow.sup_left {a₁ a₂ b : L} (h₁ : CompletelyBelow a₁ b)
    (h₂ : CompletelyBelow a₂ b) : CompletelyBelow (a₁ ⊔ a₂) b := by
  obtain ⟨x, rfl, hx₁, hx⟩ := h₁
  obtain ⟨y, rfl, hy₁, hy⟩ := h₂
  refine ⟨fun i ↦ x i ⊔ y i, rfl, ?_, fun i j hij ↦ ?_⟩
  · dsimp only; rw [hx₁, hy₁, sup_idem]
  · exact ((hx i j hij).mono le_rfl le_sup_left).sup_left ((hy i j hij).mono le_rfl le_sup_right)

/-- Binary meets on the right preserve `CompletelyBelow`. -/
theorem CompletelyBelow.inf_right {a b₁ b₂ : L} (h₁ : CompletelyBelow a b₁)
    (h₂ : CompletelyBelow a b₂) : CompletelyBelow a (b₁ ⊓ b₂) := by
  obtain ⟨x, hx₀, rfl, hx⟩ := h₁
  obtain ⟨y, hy₀, rfl, hy⟩ := h₂
  refine ⟨fun i ↦ x i ⊓ y i, ?_, rfl, fun i j hij ↦ ?_⟩
  · dsimp only; rw [hx₀, hy₀, inf_idem]
  · exact ((hx i j hij).mono inf_le_left le_rfl).inf_right ((hy i j hij).mono inf_le_right le_rfl)

/-- Rational midpoint interpolation: if `CompletelyBelow a b`, there exists `c : L` with
`CompletelyBelow a c` and `CompletelyBelow c b`. -/
theorem CompletelyBelow.exists_between {a b : L} (h : CompletelyBelow a b) :
    ∃ c : L, CompletelyBelow a c ∧ CompletelyBelow c b := by
  obtain ⟨x, rfl, rfl, hx⟩ := h
  let mid : {q : ℚ // q ∈ Set.Icc (0 : ℚ) 1} := ⟨1 / 2, by norm_num⟩
  let leftMap (i : {q : ℚ // q ∈ Set.Icc (0 : ℚ) 1}) : {q : ℚ // q ∈ Set.Icc (0 : ℚ) 1} :=
    ⟨i.1 / 2, ⟨by linarith [i.2.1], by linarith [i.2.2]⟩⟩
  let rightMap (i : {q : ℚ // q ∈ Set.Icc (0 : ℚ) 1}) : {q : ℚ // q ∈ Set.Icc (0 : ℚ) 1} :=
    ⟨(1 + i.1) / 2, ⟨by linarith [i.2.1], by linarith [i.2.2]⟩⟩
  refine ⟨x mid,
    ⟨fun i ↦ x (leftMap i), congrArg x (Subtype.ext (by norm_num [leftMap])),
      congrArg x (Subtype.ext (by norm_num [leftMap, mid])), fun i j hij ↦
      hx _ _ (Subtype.mk_lt_mk.mpr (by linarith [Subtype.mk_lt_mk.mp hij]))⟩,
    ⟨fun i ↦ x (rightMap i), congrArg x (Subtype.ext (by norm_num [rightMap, mid])),
      congrArg x (Subtype.ext (by norm_num [rightMap])), fun i j hij ↦
      hx _ _ (Subtype.mk_lt_mk.mpr (by linarith [Subtype.mk_lt_mk.mp hij]))⟩⟩

end CompletelyBelow

/-- A frame `L` is *completely regular* if every element `a : L` equals the supremum of all elements
completely below `a`. -/
class IsCompletelyRegularFrame (L : Type*) [Order.Frame L] : Prop where
  /-- Every element equals the join of the elements completely below it. -/
  eq_sSup_completelyBelow : ∀ a : L, a = sSup {x : L | CompletelyBelow x a}

section CompletelyRegularFrame

variable {L : Type*} [Order.Frame L]

/-- Unfolding characterization of `IsCompletelyRegularFrame`. -/
@[grind =]
theorem isCompletelyRegularFrame_iff :
    IsCompletelyRegularFrame L ↔ ∀ a : L, a = sSup {x : L | CompletelyBelow x a} :=
  ⟨fun h ↦ h.eq_sSup_completelyBelow, fun h ↦ ⟨h⟩⟩

/-- Every complete Boolean algebra is a completely regular frame. -/
instance instIsCompletelyRegularFrameOfCompleteBooleanAlgebra {B : Type*}
    [CompleteBooleanAlgebra B] : IsCompletelyRegularFrame B where
  eq_sSup_completelyBelow a :=
    le_antisymm
      (le_sSup ⟨fun _ ↦ a, rfl, rfl, fun _ _ _ ↦ Order.ratherBelow_iff.mpr compl_sup_eq_top⟩)
      (sSup_le fun _ hx ↦ hx.le)

/-- Every completely regular frame is regular (`Order.IsRegularFrame`). -/
instance IsCompletelyRegularFrame.toIsRegularFrame [IsCompletelyRegularFrame L] :
    Order.IsRegularFrame L where
  eq_sSup_ratherBelow a :=
    le_antisymm
      ((IsCompletelyRegularFrame.eq_sSup_completelyBelow a).trans_le
        (sSup_le_sSup fun _ hx ↦ hx.ratherBelow))
      (sSup_le fun _ hx ↦ hx.le)

/-- In a regular frame, every meet-prime element (localic point) is maximal (`IsCoatom`). -/
theorem infPrime_isCoatom_of_isRegularFrame [Order.IsRegularFrame L] {p : L} (hp : InfPrime p) :
    IsCoatom p := by
  refine ⟨hp.ne_top, fun b hpb ↦ ?_⟩
  have hex : ∃ x : L, Order.RatherBelow x b ∧ ¬ x ≤ p := by
    by_contra! hall
    exact hpb.not_ge ((Order.IsRegularFrame.eq_sSup_ratherBelow b).trans_le (sSup_le hall))
  obtain ⟨x, hxb, hxp⟩ := hex
  have hxc : xᶜ ≤ p := (hp.inf_le.mp (inf_compl_eq_bot.trans_le bot_le)).resolve_left hxp
  exact top_unique ((Order.ratherBelow_iff.mp hxb).symm.le.trans
    ((sup_le_sup_right hxc b).trans_eq (sup_eq_right.mpr hpb.le)))

/-- In a regular frame, a meet-prime element `p` satisfies `a ⊔ p = ⊤` if and only if `¬ a ≤ p`. -/
theorem sup_infPrime_eq_top_iff_not_le [Order.IsRegularFrame L] {p : L} (hp : InfPrime p) {a : L} :
    a ⊔ p = ⊤ ↔ ¬ a ≤ p where
  mp htop hap := hp.ne_top ((sup_eq_right.mpr hap).symm.trans htop)
  mpr hap :=
    (infPrime_isCoatom_of_isRegularFrame hp).2 (a ⊔ p)
      (lt_of_le_of_ne le_sup_right fun h ↦ hap (le_sup_left.trans_eq h.symm))

end CompletelyRegularFrame

/-! ### Topological bridge for completely regular frames -/

section CompletelyRegularOpens

/-- For any completely regular topological space `X`, the open-set frame `TopologicalSpace.Opens X`
is a completely regular frame. -/
instance instIsCompletelyRegularFrameOpens {X : Type*} [TopologicalSpace X]
    [CompletelyRegularSpace X] : IsCompletelyRegularFrame (TopologicalSpace.Opens X) where
  eq_sSup_completelyBelow U := by
    refine le_antisymm (fun x hxU ↦ ?_) (sSup_le fun _ hV ↦ hV.le)
    obtain ⟨f, hf, hfx, hfU⟩ :=
      CompletelyRegularSpace.completely_regular_isOpen x U U.isOpen hxU
    let g : X → ℝ := fun y ↦ (f y : ℝ)
    have hg : Continuous g := continuous_subtype_val.comp hf
    have hgx : g x = 0 := congrArg Subtype.val hfx
    let r (i : {q : ℚ // q ∈ Set.Icc (0 : ℚ) 1}) : ℝ := 1 / 4 + (i.1 : ℝ) / 2
    let W (i : {q : ℚ // q ∈ Set.Icc (0 : ℚ) 1}) : TopologicalSpace.Opens X :=
      if (i : ℚ) = 1 then U else ⟨g ⁻¹' Set.Iio (r i), isOpen_Iio.preimage hg⟩
    let i₀ : {q : ℚ // q ∈ Set.Icc (0 : ℚ) 1} := ⟨0, by norm_num⟩
    have hxW₀ : x ∈ W i₀ := by
      have hi₀_ne : (i₀ : ℚ) ≠ 1 := by norm_num [i₀]
      have hW₀ : W i₀ = ⟨g ⁻¹' Set.Iio (r i₀), isOpen_Iio.preimage hg⟩ := by
        dsimp only [W]
        exact ite_eq_right_of_eq_false _ _ (eq_false hi₀_ne)
      rw [hW₀]
      change g x < r i₀
      rw [hgx]
      norm_num [r, i₀]
    refine TopologicalSpace.Opens.mem_sSup.mpr ⟨W i₀, ⟨W, rfl, by norm_num [W], fun i j hij ↦ ?_⟩,
      hxW₀⟩
    have hi : (i : ℚ) ≠ 1 := ne_of_lt (lt_of_lt_of_le (Subtype.mk_lt_mk.mp hij) j.2.2)
    have hWi : W i = ⟨g ⁻¹' Set.Iio (r i), isOpen_Iio.preimage hg⟩ := by
      dsimp only [W]
      exact ite_eq_right_of_eq_false _ _ (eq_false hi)
    have hcl : closure (g ⁻¹' Set.Iio (r i)) ⊆ g ⁻¹' Set.Iic (r i) :=
      closure_minimal (fun _ hy ↦ le_of_lt hy) (isClosed_Iic.preimage hg)
    rw [TopologicalSpace.Opens.ratherBelow_iff, hWi]
    dsimp only [W]
    split_ifs with hj
    · intro y hy
      have hgy : g y ≤ r i := hcl hy
      have hij_r : (i.1 : ℝ) < 1 := by
        have hij_q : (i.1 : ℚ) < 1 := by linarith [Subtype.mk_lt_mk.mp hij, hj]
        exact_mod_cast hij_q
      have hri : r i < 1 := by dsimp [r]; linarith
      by_contra hyU
      have hg1 : g y = 1 := congrArg Subtype.val (hfU hyU)
      linarith
    · change closure (g ⁻¹' Set.Iio (r i)) ⊆ g ⁻¹' Set.Iio (r j)
      refine hcl.trans fun y hy ↦ lt_of_le_of_lt hy ?_
      have hij_r : (i.1 : ℝ) < j.1 := by exact_mod_cast Subtype.mk_lt_mk.mp hij
      dsimp [r]
      linarith

/-- For any topological space `X`, the open-set frame `TopologicalSpace.Opens X` satisfies
`IsCompletelyRegularFrame` if and only if `X` satisfies `CompletelyRegularSpace`. -/
theorem isCompletelyRegularFrame_opens_iff_completelyRegularSpace {X : Type*}
    [TopologicalSpace X] :
    IsCompletelyRegularFrame (TopologicalSpace.Opens X) ↔ CompletelyRegularSpace X where
  mp hcr := by
    rw [completelyRegularSpace_iff_isOpen]
    intro x K hK hxK
    let U : TopologicalSpace.Opens X := ⟨K, hK⟩
    have hxU : x ∈ sSup {V : TopologicalSpace.Opens X | CompletelyBelow V U} := by
      rwa [← hcr.eq_sSup_completelyBelow U]
    obtain ⟨V, ⟨W, rfl, hW₁, hW⟩, hxW₀⟩ := TopologicalSpace.Opens.mem_sSup.mp hxU
    let S (y : X) : Set ℝ :=
      insert (1 : ℝ) {(q.1 : ℝ) | (q : {q : ℚ // q ∈ Set.Icc (0 : ℚ) 1}) (_ : y ∈ W q)}
    have hne : ∀ y : X, (S y).Nonempty := fun y ↦ ⟨1, Set.mem_insert 1 _⟩
    have hlb : ∀ y : X, ∀ t ∈ S y, 0 ≤ t := by
      intro y t ht
      rcases ht with rfl | ⟨q, -, rfl⟩
      · exact zero_le_one
      · exact_mod_cast q.2.1
    have hbdd : ∀ y : X, BddBelow (S y) := fun y ↦ ⟨0, hlb y⟩
    let f (y : X) : ℝ := sInf (S y)
    have hf_nonneg : ∀ y : X, 0 ≤ f y := fun y ↦ le_csInf (hne y) (hlb y)
    have hf_le_one : ∀ y : X, f y ≤ 1 := fun y ↦ csInf_le (hbdd y) (Set.mem_insert 1 _)
    have hf_cont : Continuous f := by
      rw [continuous_iff_continuousAt]
      intro x₀
      refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · by_cases ha0 : a < 0
        · exact Filter.Eventually.of_forall fun y ↦ lt_of_lt_of_le ha0 (hf_nonneg y)
        · push Not at ha0
          obtain ⟨q₁, haq₁, hq₁f⟩ := exists_rat_btwn ha
          obtain ⟨q₂, hq₁₂, hq₂f⟩ := exists_rat_btwn hq₁f
          have hfx₀_le : f x₀ ≤ 1 := hf_le_one x₀
          have hq₁₂' : q₁ < q₂ := Rat.cast_lt.mp hq₁₂
          have hq₁_nn : (0 : ℚ) ≤ q₁ := Rat.cast_nonneg.mp (ha0.trans haq₁.le)
          have hq₂_le1 : q₂ ≤ 1 := by
            have hr : (q₂ : ℝ) ≤ (1 : ℚ) := by simpa using (hq₂f.trans_le hfx₀_le).le
            exact Rat.cast_le.mp hr
          let i₁ : {q : ℚ // q ∈ Set.Icc (0 : ℚ) 1} := ⟨q₁, ⟨hq₁_nn, hq₁₂'.le.trans hq₂_le1⟩⟩
          let i₂ : {q : ℚ // q ∈ Set.Icc (0 : ℚ) 1} := ⟨q₂, ⟨hq₁_nn.trans hq₁₂'.le, hq₂_le1⟩⟩
          have hx₀_not_cl : x₀ ∉ closure ((W i₁ : TopologicalSpace.Opens X) : Set X) := by
            intro hxcl
            have hxW₂ : x₀ ∈ W i₂ :=
              (TopologicalSpace.Opens.ratherBelow_iff.mp (hW i₁ i₂ (Subtype.mk_lt_mk.mpr hq₁₂')))
                hxcl
            have hle : f x₀ ≤ (q₂ : ℝ) := csInf_le (hbdd x₀) (Or.inr ⟨i₂, hxW₂, rfl⟩)
            linarith
          refine Filter.mem_of_superset
            (isClosed_closure.isOpen_compl.mem_nhds hx₀_not_cl) fun y hy ↦ ?_
          have hq₁_le : (q₁ : ℝ) ≤ f y := by
            refine le_csInf (hne y) ?_
            rintro t (rfl | ⟨q, hyq, rfl⟩)
            · exact_mod_cast i₁.2.2
            · have hi₁q : i₁ < q := by
                by_contra! hqi₁
                rcases eq_or_lt_of_le hqi₁ with rfl | hlt
                · exact hy (subset_closure hyq)
                · exact hy (subset_closure
                    ((TopologicalSpace.Opens.ratherBelow_iff.mp (hW q i₁ hlt))
                      (subset_closure hyq)))
              exact_mod_cast (Subtype.mk_lt_mk.mp hi₁q).le
          exact lt_of_lt_of_le haq₁ hq₁_le
      · by_cases hb1 : 1 < b
        · exact Filter.Eventually.of_forall fun y ↦ lt_of_le_of_lt (hf_le_one y) hb1
        · push Not at hb1
          obtain ⟨t, htS, htb⟩ := exists_lt_of_csInf_lt (hne x₀) hb
          rcases htS with rfl | ⟨q, hx₀q, rfl⟩
          · linarith
          · refine Filter.mem_of_superset ((W q).isOpen.mem_nhds hx₀q) fun y hy ↦
              lt_of_le_of_lt (csInf_le (hbdd y) (Or.inr ⟨q, hy, rfl⟩)) htb
    refine ⟨fun y ↦ ⟨f y, ⟨hf_nonneg y, hf_le_one y⟩⟩,
      hf_cont.subtype_mk (fun y ↦ ⟨hf_nonneg y, hf_le_one y⟩), ?_, fun y hyK ↦ ?_⟩
    · apply Subtype.ext
      change f x = 0
      refine le_antisymm ?_ (hf_nonneg x)
      have hmem : ((0 : ℚ) : ℝ) ∈ S x := Or.inr ⟨⟨0, by norm_num⟩, hxW₀, rfl⟩
      simpa using csInf_le (hbdd x) hmem
    · apply Subtype.ext
      change f y = 1
      refine le_antisymm (hf_le_one y) (le_csInf (hne y) ?_)
      rintro t (rfl | ⟨q, hyq, rfl⟩)
      · exact le_rfl
      · exfalso
        have hq1 : q ≤ ⟨1, by norm_num⟩ := q.2.2
        rcases eq_or_lt_of_le hq1 with rfl | hlt
        · rw [hW₁] at hyq; exact hyK hyq
        · have hsub := TopologicalSpace.Opens.ratherBelow_iff.mp (hW q ⟨1, by norm_num⟩ hlt)
          rw [hW₁] at hsub
          exact hyK (hsub (subset_closure hyq))
  mpr _ := inferInstance

/-- Under the literal typographical condition $a = \bot \wedge b = \top$ in place of
$x_0 = a \wedge x_1 = b$, the join at $\top$ in `TopologicalSpace.Opens ℝ` collapses to `⊥`. -/
theorem literalCompletelyBelow_sSup_top_eq_bot_opens_real :
    sSup {a : TopologicalSpace.Opens ℝ |
      ∃ x : {q : ℚ // q ∈ Set.Icc (0 : ℚ) 1} → TopologicalSpace.Opens ℝ,
        a = ⊥ ∧ (⊤ : TopologicalSpace.Opens ℝ) = ⊤ ∧
          ∀ i j : {q : ℚ // q ∈ Set.Icc (0 : ℚ) 1}, i < j → Order.RatherBelow (x i) (x j)} = ⊥ :=
  le_bot_iff.mp (sSup_le fun _ ⟨_, ha, _, _⟩ ↦ ha.le)

/-- On `TopologicalSpace.Opens ℝ` (which satisfies `IsCompletelyRegularFrame`), `⊥ ≠ ⊤`, so the
literal endpoint condition $a = \bot \wedge b = \top$ fails to recover `⊤` as a join. -/
theorem literalCompletelyBelow_sSup_top_ne_top_opens_real :
    sSup {a : TopologicalSpace.Opens ℝ |
      ∃ x : {q : ℚ // q ∈ Set.Icc (0 : ℚ) 1} → TopologicalSpace.Opens ℝ,
        a = ⊥ ∧ (⊤ : TopologicalSpace.Opens ℝ) = ⊤ ∧
          ∀ i j : {q : ℚ // q ∈ Set.Icc (0 : ℚ) 1}, i < j → Order.RatherBelow (x i) (x j)} ≠ ⊤ := by
  rw [literalCompletelyBelow_sSup_top_eq_bot_opens_real]
  exact bot_ne_top

end CompletelyRegularOpens

/-! ### $T_D$-spaces (`TDSpace`) -/

/-- A topological space `X` is a *$T_D$-space* if every singleton `{x}` is locally closed
(equivalently, `coborder {x}` is open, or `closure {x} \ {x}` is closed, for all `x : X`). -/
class TDSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every singleton subset of `X` is locally closed. -/
  isLocallyClosed_singleton : ∀ x : X, IsLocallyClosed ({x} : Set X)

section TDSpace

variable {X : Type*} [TopologicalSpace X]

/-- Unfolding characterization of `TDSpace`. -/
@[grind =]
theorem tdSpace_iff : TDSpace X ↔ ∀ x : X, IsLocallyClosed ({x} : Set X) :=
  ⟨fun h ↦ h.isLocallyClosed_singleton, fun h ↦ ⟨h⟩⟩

/-- In a `TDSpace`, the coborder `(closure {x} \ {x})ᶜ` of every singleton is open. -/
theorem TDSpace.isOpen_coborder_singleton [TDSpace X] (x : X) :
    IsOpen (coborder ({x} : Set X)) :=
  (TDSpace.isLocallyClosed_singleton x).isOpen_coborder

/-- Characterization of `TDSpace` by openness of `coborder {x}` for all `x : X`. -/
theorem tdSpace_iff_forall_isOpen_coborder_singleton :
    TDSpace X ↔ ∀ x : X, IsOpen (coborder ({x} : Set X)) := by
  simp_rw [tdSpace_iff, isLocallyClosed_iff_isOpen_coborder]

/-- In a `TDSpace`, every punctured point-closure `closure {x} \ {x}` is closed. -/
theorem TDSpace.isClosed_closure_diff_singleton [TDSpace X] (x : X) :
    IsClosed (closure ({x} : Set X) \ {x}) :=
  isOpen_compl_iff.mp (TDSpace.isOpen_coborder_singleton x)

/-- Every `T₁` topological space is a `TDSpace` (hence so are all `T₂`, `T₃`, and Tychonoff
spaces). -/
instance T1Space.toTDSpace [T1Space X] : TDSpace X where
  isLocallyClosed_singleton x :=
    ⟨Set.univ, {x}, isOpen_univ, isClosed_singleton, (Set.univ_inter _).symm⟩

/-- Every `TDSpace` is a `T₀` topological space. -/
instance TDSpace.toT0Space [TDSpace X] : T0Space X :=
  (t0Space_iff_inseparable X).mpr fun x y hxy ↦ by
    have hx_cob : x ∈ coborder ({y} : Set X) :=
      (hxy.mem_open_iff (TDSpace.isOpen_coborder_singleton y)).mpr
        (subset_coborder (Set.mem_singleton y))
    have hx_cl : x ∈ closure ({y} : Set X) :=
      specializes_iff_mem_closure.mp hxy.symm.specializes
    have hx_mem : x ∈ ({y} : Set X) := by
      rw [← coborder_inter_closure (s := ({y} : Set X))]
      exact ⟨hx_cob, hx_cl⟩
    exact Set.mem_singleton_iff.mp hx_mem

/-- Every subspace of a `TDSpace` is a `TDSpace`. -/
instance instTDSpaceSubtype [TDSpace X] {p : X → Prop} : TDSpace (Subtype p) where
  isLocallyClosed_singleton x := by
    have hpre : (Subtype.val : Subtype p → X) ⁻¹' {(x : X)} = {x} := by
      ext y; exact Subtype.ext_iff.symm
    rw [← hpre]
    exact (TDSpace.isLocallyClosed_singleton (x : X)).preimage continuous_subtype_val

end TDSpace

section TDSpaceWitnesses

/-- The Sierpiński topology on `Bool`, generated by the single open singleton `{true}`. -/
@[instance_reducible]
def sierpinskiTopology : TopologicalSpace Bool :=
  TopologicalSpace.generateFrom {{true}}

/-- Unfolding equation for `sierpinskiTopology`. -/
theorem sierpinskiTopology_def :
    sierpinskiTopology = TopologicalSpace.generateFrom {{true}} := rfl

private lemma eq_univ_of_false_mem_sierpinski {s : Set Bool}
    (hs : @IsOpen Bool sierpinskiTopology s) (hf : false ∈ s) : s = Set.univ := by
  induction hs with
  | basic t ht =>
    rw [Set.mem_singleton_iff] at ht
    subst ht
    exact absurd (Set.mem_singleton_iff.mp hf) Bool.false_ne_true
  | univ => rfl
  | inter _ _ _ _ ihu ihv => rw [ihu hf.1, ihv hf.2, Set.univ_inter]
  | sUnion _ _ ih =>
    obtain ⟨t, htS, hft⟩ := hf
    exact Set.eq_univ_of_forall fun b ↦ Set.mem_sUnion.mpr ⟨t, htS, ih t htS hft ▸ Set.mem_univ b⟩

/-- `Bool` equipped with `sierpinskiTopology` is a `TDSpace`. -/
theorem tdSpace_sierpinski_bool : @TDSpace Bool sierpinskiTopology := by
  let _ : TopologicalSpace Bool := sierpinskiTopology
  refine ⟨fun b ↦ ?_⟩
  have htrue_open : IsOpen ({true} : Set Bool) :=
    TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_singleton _)
  cases b
  · have hfalse_eq : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext x; cases x <;> simp
    rw [hfalse_eq]
    exact ⟨Set.univ, ({true} : Set Bool)ᶜ, isOpen_univ, htrue_open.isClosed_compl,
      (Set.univ_inter _).symm⟩
  · exact ⟨{true}, Set.univ, htrue_open, isClosed_univ, (Set.inter_univ _).symm⟩

/-- `Bool` equipped with `sierpinskiTopology` is not a `T₁` space, witnessing that `TDSpace` is
strictly weaker than `T1Space`. -/
theorem not_t1Space_sierpinski_bool : ¬ @T1Space Bool sierpinskiTopology := by
  let _ : TopologicalSpace Bool := sierpinskiTopology
  intro hT1
  have hopen : IsOpen (({true} : Set Bool)ᶜ) := (@isClosed_singleton Bool _ hT1 true).isOpen_compl
  have huniv : ({true} : Set Bool)ᶜ = Set.univ :=
    eq_univ_of_false_mem_sierpinski hopen (by simp)
  have hmem : true ∈ (({true} : Set Bool)ᶜ : Set Bool) := huniv ▸ Set.mem_univ true
  exact hmem (Set.mem_singleton true)

/-- `Bool` equipped with the indiscrete topology `⊤` is not a `TDSpace`. -/
theorem not_tdSpace_indiscrete_bool : ¬ @TDSpace Bool ⊤ := by
  let _ : TopologicalSpace Bool := ⊤
  intro hTD
  have _ : @T0Space Bool ⊤ := @TDSpace.toT0Space Bool ⊤ hTD
  have hinsep : @Inseparable Bool ⊤ false true := by
    rw [inseparable_iff_forall_isOpen]
    intro U hU
    rcases TopologicalSpace.isOpen_top_iff U |>.mp hU with rfl | rfl <;> simp
  exact Bool.false_ne_true hinsep.eq

end TDSpaceWitnesses

/-! ### Induced nuclei, induced sublocales, and spatial points -/

private lemma toNucleus_sup {L : Type*} [Order.Frame L] (S T : Sublocale L) :
    (S ⊔ T).toNucleus = S.toNucleus ⊓ T.toNucleus :=
  OrderDual.toDual.injective (nucleusIsoSublocale.symm.map_sup S T)

private lemma toNucleus_iSup {L : Type*} [Order.Frame L] {ι : Sort*} (f : ι → Sublocale L) :
    (⨆ i, f i).toNucleus = ⨅ i, (f i).toNucleus :=
  OrderDual.toDual.injective (nucleusIsoSublocale.symm.map_iSup f)

section InducedSublocaleGeneral

variable {X : Type*} [TopologicalSpace X]

/-- The nucleus on `TopologicalSpace.Opens X` induced by a subset `A : Set X`, sending each open
set `U` to `interior (Aᶜ ∪ U)`. -/
def inducedNucleus (A : Set X) : Nucleus (TopologicalSpace.Opens X) where
  toFun U := ⟨interior (Aᶜ ∪ (U : Set X)), isOpen_interior⟩
  map_inf' U V := by
    ext x
    change x ∈ interior (Aᶜ ∪ ((U : Set X) ∩ (V : Set X))) ↔
      x ∈ interior (Aᶜ ∪ (U : Set X)) ∩ interior (Aᶜ ∪ (V : Set X))
    rw [Set.union_inter_distrib_left, interior_inter]
  idempotent' U :=
    interior_mono (Set.union_subset Set.subset_union_left interior_subset)
  le_apply' U := interior_maximal Set.subset_union_right U.isOpen

/-- Underlying function formula for `inducedNucleus`. -/
theorem inducedNucleus_def (A : Set X) :
    ⇑(inducedNucleus A) = fun U ↦ ⟨interior (Aᶜ ∪ (U : Set X)), isOpen_interior⟩ := rfl

@[simp, grind =]
theorem inducedNucleus_apply (A : Set X) (U : TopologicalSpace.Opens X) :
    inducedNucleus A U = ⟨interior (Aᶜ ∪ (U : Set X)), isOpen_interior⟩ := rfl

@[simp]
theorem coe_inducedNucleus_apply (A : Set X) (U : TopologicalSpace.Opens X) :
    ((inducedNucleus A U : TopologicalSpace.Opens X) : Set X) = interior (Aᶜ ∪ (U : Set X)) := rfl

/-- `inducedNucleus` reverses subset inclusion on `Set X`. -/
theorem inducedNucleus_anti : Antitone (inducedNucleus (X := X)) :=
  fun _ _ hAB U ↦
    interior_mono (Set.union_subset_union_left (U : Set X) (Set.compl_subset_compl.mpr hAB))

/-- The sublocale $\widetilde{A}$ (also denoted $S_A$) of `TopologicalSpace.Opens X` induced by a
subset `A : Set X`, defined as `(inducedNucleus A).toSublocale`. -/
def inducedSublocale (A : Set X) : Sublocale (TopologicalSpace.Opens X) :=
  (inducedNucleus A).toSublocale

/-- Unfolding equation for `inducedSublocale`. -/
theorem inducedSublocale_def (A : Set X) :
    inducedSublocale A = (inducedNucleus A).toSublocale := rfl

@[simp, grind =]
theorem toNucleus_inducedSublocale (A : Set X) :
    (inducedSublocale A).toNucleus = inducedNucleus A :=
  (inducedNucleus A).toNucleus_toSublocale

@[simp, grind =]
theorem mem_inducedSublocale_iff {A : Set X} {U : TopologicalSpace.Opens X} :
    U ∈ inducedSublocale A ↔ inducedNucleus A U = U :=
  (inducedNucleus A).mem_range

/-- Set-level characterization of membership in `inducedSublocale A`. -/
theorem mem_inducedSublocale_iff_interior {A : Set X} {U : TopologicalSpace.Opens X} :
    U ∈ inducedSublocale A ↔ interior (Aᶜ ∪ (U : Set X)) = (U : Set X) := by
  rw [mem_inducedSublocale_iff, ← SetLike.coe_set_eq, coe_inducedNucleus_apply]

/-- Carrier formula for `inducedSublocale A`. -/
theorem coe_inducedSublocale (A : Set X) :
    (inducedSublocale A : Set (TopologicalSpace.Opens X)) = Set.range (inducedNucleus A) := rfl

/-- The meet-prime open set $\widetilde{x} = X \setminus \overline{\{x\}}$ in
`TopologicalSpace.Opens X` associated to a point `x : X`. -/
def spacePointElement (x : X) : TopologicalSpace.Opens X :=
  ⟨(closure ({x} : Set X))ᶜ, isClosed_closure.isOpen_compl⟩

/-- Unfolding equation for `spacePointElement`. -/
theorem spacePointElement_def (x : X) :
    spacePointElement x = ⟨(closure ({x} : Set X))ᶜ, isClosed_closure.isOpen_compl⟩ := rfl

@[simp, grind =]
theorem coe_spacePointElement (x : X) :
    ((spacePointElement x : TopologicalSpace.Opens X) : Set X) = (closure ({x} : Set X))ᶜ := rfl

/-- The carrier of `spacePointElement x` also equals `interior ({x}ᶜ)`. -/
theorem coe_spacePointElement_eq_interior_compl (x : X) :
    ((spacePointElement x : TopologicalSpace.Opens X) : Set X) = interior ({x} : Set X)ᶜ := by
  rw [coe_spacePointElement, interior_compl]

@[simp, grind =]
theorem mem_spacePointElement_iff {x y : X} :
    y ∈ spacePointElement x ↔ y ∉ closure ({x} : Set X) := Iff.rfl

/-- No point `x : X` belongs to its own `spacePointElement x`. -/
theorem notMem_spacePointElement_self (x : X) : x ∉ spacePointElement x :=
  fun hx ↦ hx (subset_closure (Set.mem_singleton x))

/-- An open set `U` lies below `spacePointElement x` if and only if `x ∉ U`. -/
@[simp, grind =]
theorem le_spacePointElement_iff {U : TopologicalSpace.Opens X} {x : X} :
    U ≤ spacePointElement x ↔ x ∉ U where
  mp h hxU := notMem_spacePointElement_self x (h hxU)
  mpr hxU := by
    change (U : Set X) ⊆ (spacePointElement x : Set X)
    rw [coe_spacePointElement_eq_interior_compl]
    exact interior_maximal (fun _ hy hxy ↦ hxU (hxy ▸ hy)) U.isOpen

/-- `spacePointElement x` coincides with the meet-prime kernel element of
`Locale.localePointOfSpacePoint X x`. -/
theorem spacePointElement_eq_primeElement (x : X) :
    spacePointElement x = (Locale.localePointOfSpacePoint X x).primeElement := by
  refine le_antisymm ?_ (sSup_le fun _ hU ↦ le_spacePointElement_iff.mpr hU)
  rw [Locale.PT.le_primeElement_iff]
  exact notMem_spacePointElement_self x

/-- For every `x : X`, `spacePointElement x` is meet-prime (`InfPrime`) in
`TopologicalSpace.Opens X`. -/
theorem infPrime_spacePointElement (x : X) : InfPrime (spacePointElement x) := by
  rw [spacePointElement_eq_primeElement]
  exact (Locale.localePointOfSpacePoint X x).primeElement_infPrime

/-- Value of `inducedNucleus {x}` on an open set `U` containing `x`. -/
theorem inducedNucleus_singleton_apply_of_mem {x : X} {U : TopologicalSpace.Opens X}
    (hx : x ∈ U) : inducedNucleus ({x} : Set X) U = ⊤ := by
  ext y
  change y ∈ interior (({x} : Set X)ᶜ ∪ (U : Set X)) ↔ True
  have huniv : ({x} : Set X)ᶜ ∪ (U : Set X) = Set.univ := by
    ext z
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Classical.or_iff_not_imp_left.mpr fun hzx ↦ (not_not.mp hzx) ▸ hx
  rw [huniv, interior_univ]
  simp

/-- Value of `inducedNucleus {x}` on an open set `U` not containing `x`. -/
theorem inducedNucleus_singleton_apply_of_notMem {x : X} {U : TopologicalSpace.Opens X}
    (hx : x ∉ U) : inducedNucleus ({x} : Set X) U = spacePointElement x := by
  ext y
  change y ∈ interior (({x} : Set X)ᶜ ∪ (U : Set X)) ↔ y ∈ (spacePointElement x : Set X)
  have heq : ({x} : Set X)ᶜ ∪ (U : Set X) = ({x} : Set X)ᶜ :=
    Set.union_eq_left.mpr fun _ hy hxy ↦ hx (hxy ▸ hy)
  rw [heq, coe_spacePointElement_eq_interior_compl]

/-- Formula for `inducedNucleus {x} U` as `if x ∈ U then ⊤ else spacePointElement x`. -/
theorem inducedNucleus_singleton_apply (x : X) (U : TopologicalSpace.Opens X)
    [Decidable (x ∈ U)] :
    inducedNucleus ({x} : Set X) U = if x ∈ U then ⊤ else spacePointElement x := by
  split_ifs with hx
  · exact inducedNucleus_singleton_apply_of_mem hx
  · exact inducedNucleus_singleton_apply_of_notMem hx

/-- The carrier of the singleton-induced sublocale `inducedSublocale {x}` is
`{⊤, spacePointElement x}`. -/
theorem coe_inducedSublocale_singleton (x : X) :
    (inducedSublocale ({x} : Set X) : Set (TopologicalSpace.Opens X)) =
      {⊤, spacePointElement x} := by
  classical
  ext U
  simp only [SetLike.mem_coe, inducedSublocale_def, Nucleus.mem_toSublocale,
    inducedNucleus_singleton_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨V, rfl⟩
    split_ifs <;> simp
  · rintro (rfl | rfl)
    · exact ⟨⊤, by simp⟩
    · exact ⟨⊥, by simp⟩

/-- For every `x : X`, `inducedSublocale {x}` equals
`Sublocale.codenseSublocale (spacePointElement x)`. -/
theorem inducedSublocale_singleton (x : X) :
    inducedSublocale ({x} : Set X) = Sublocale.codenseSublocale (spacePointElement x) := by
  apply SetLike.coe_injective
  rw [coe_inducedSublocale_singleton,
    Sublocale.coe_codenseSublocale_of_infPrime (infPrime_spacePointElement x)]

/-- Whenever `x ∈ A`, `spacePointElement x` belongs to `inducedSublocale A`. -/
theorem spacePointElement_mem_inducedSublocale {A : Set X} {x : X} (hx : x ∈ A) :
    spacePointElement x ∈ inducedSublocale A := by
  rw [mem_inducedSublocale_iff]
  refine le_antisymm ?_ (inducedNucleus A).le_apply
  change interior (Aᶜ ∪ (closure ({x} : Set X))ᶜ) ⊆ (spacePointElement x : Set X)
  rw [coe_spacePointElement_eq_interior_compl]
  refine interior_mono (Set.union_subset ?_ (Set.compl_subset_compl.mpr subset_closure))
  exact fun _ hz hzx ↦ hz (hzx ▸ hx)

/-- `inducedNucleus ∅` is the top nucleus `⊤`. -/
@[simp, grind =]
theorem inducedNucleus_empty : inducedNucleus (∅ : Set X) = ⊤ := by
  ext U x; simp

/-- The empty subset induces the least (void) sublocale `⊥`. -/
@[simp, grind =]
theorem inducedSublocale_empty : inducedSublocale (∅ : Set X) = ⊥ := by
  rw [inducedSublocale_def, inducedNucleus_empty]
  exact nucleusIsoSublocale.map_bot

/-- `inducedNucleus Set.univ` is the identity nucleus `⊥`. -/
@[simp, grind =]
theorem inducedNucleus_univ : inducedNucleus (Set.univ : Set X) = ⊥ := by
  ext U x
  change x ∈ interior ((Set.univ : Set X)ᶜ ∪ (U : Set X)) ↔ x ∈ U
  rw [Set.compl_univ, Set.empty_union, U.isOpen.interior_eq]
  rfl

/-- The whole space `Set.univ` induces the top sublocale `⊤`. -/
@[simp, grind =]
theorem inducedSublocale_univ : inducedSublocale (Set.univ : Set X) = ⊤ := by
  rw [inducedSublocale_def, inducedNucleus_univ]
  exact nucleusIsoSublocale.map_top

/-- `inducedSublocale` is monotone with respect to subset inclusion. -/
theorem inducedSublocale_mono : Monotone (inducedSublocale (X := X)) :=
  fun _ _ hAB ↦ Nucleus.toSublocale_le_toSublocale.mpr (inducedNucleus_anti hAB)

/-- `inducedNucleus` sends binary unions of subsets to binary meets of nuclei. -/
theorem inducedNucleus_union (A B : Set X) :
    inducedNucleus (A ∪ B) = inducedNucleus A ⊓ inducedNucleus B := by
  ext U x
  change x ∈ interior ((A ∪ B)ᶜ ∪ (U : Set X)) ↔
    x ∈ interior (Aᶜ ∪ (U : Set X)) ∩ interior (Bᶜ ∪ (U : Set X))
  rw [Set.compl_union, Set.inter_union_distrib_right, interior_inter]

/-- `inducedSublocale` sends binary unions of subsets to binary joins of sublocales:
$\widetilde{A \cup B} = \widetilde{A} \vee \widetilde{B}$. -/
theorem inducedSublocale_union (A B : Set X) :
    inducedSublocale (A ∪ B) = inducedSublocale A ⊔ inducedSublocale B := by
  rw [inducedSublocale_def, inducedNucleus_union]
  exact (nucleusIsoSublocale (X := TopologicalSpace.Opens X)).map_sup
    (OrderDual.toDual (inducedNucleus A)) (OrderDual.toDual (inducedNucleus B))

/-- Inclusion $\widetilde{A \cap B} \le \widetilde{A} \sqcap \widetilde{B}$ for arbitrary subsets
`A, B : Set X`. -/
theorem inducedSublocale_inter_le (A B : Set X) :
    inducedSublocale (A ∩ B) ≤ inducedSublocale A ⊓ inducedSublocale B :=
  le_inf (inducedSublocale_mono Set.inter_subset_left)
    (inducedSublocale_mono Set.inter_subset_right)

/-- Every induced sublocale `inducedSublocale A` equals the join of the singleton sublocales
`inducedSublocale {x}` over `x ∈ A`. -/
theorem biSup_inducedSublocale_singleton (A : Set X) :
    (⨆ x ∈ A, inducedSublocale ({x} : Set X)) = inducedSublocale A := by
  refine le_antisymm
    (iSup₂_le fun x hx ↦ inducedSublocale_mono (Set.singleton_subset_iff.mpr hx)) ?_
  rw [← Sublocale.toNucleus_le_toNucleus, toNucleus_inducedSublocale]
  have hmap : (⨆ x ∈ A, inducedSublocale ({x} : Set X)).toNucleus =
      ⨅ x ∈ A, inducedNucleus ({x} : Set X) := by
    rw [toNucleus_iSup]
    refine iInf_congr fun x ↦ ?_
    rw [toNucleus_iSup]
    exact iInf_congr fun _ ↦ toNucleus_inducedSublocale {x}
  rw [hmap]
  intro V
  let O : TopologicalSpace.Opens X := (⨅ x ∈ A, inducedNucleus ({x} : Set X)) V
  change O ≤ inducedNucleus A V
  refine interior_maximal (fun w hw ↦ ?_) O.isOpen
  by_cases hwA : w ∈ A
  · right
    by_contra hwV
    have hOw : O ≤ inducedNucleus ({w} : Set X) V :=
      (iInf₂_le (f := fun (x : X) (_ : x ∈ A) ↦ inducedNucleus ({x} : Set X)) w hwA) V
    rw [inducedNucleus_singleton_apply_of_notMem hwV] at hOw
    exact notMem_spacePointElement_self w (hOw hw)
  · exact Or.inl hwA

/-- For an open subset `U : Set X`, `inducedNucleus U` agrees with `Nucleus.openNucleus ⟨U, hU⟩`. -/
theorem inducedNucleus_of_isOpen {U : Set X} (hU : IsOpen U) :
    inducedNucleus U = Nucleus.openNucleus ⟨U, hU⟩ := by
  ext V : 1
  apply TopologicalSpace.Opens.ext
  rw [Nucleus.openNucleus_apply, TopologicalSpace.Opens.coe_himp, BooleanAlgebra.himp_eq,
    Set.union_comm]
  rfl

/-- An open subset `U : Set X` induces the canonical open sublocale
`Sublocale.openSublocale ⟨U, hU⟩`. -/
theorem inducedSublocale_of_isOpen {U : Set X} (hU : IsOpen U) :
    inducedSublocale U = Sublocale.openSublocale ⟨U, hU⟩ := by
  rw [inducedSublocale_def, Sublocale.openSublocale_def, inducedNucleus_of_isOpen hU]

/-- For a closed subset `F : Set X`, `inducedNucleus F` agrees with
`Nucleus.closedNucleus ⟨Fᶜ, hF.isOpen_compl⟩`. -/
theorem inducedNucleus_of_isClosed {F : Set X} (hF : IsClosed F) :
    inducedNucleus F = Nucleus.closedNucleus ⟨Fᶜ, hF.isOpen_compl⟩ := by
  ext V x
  rw [Nucleus.closedNucleus_apply]
  change x ∈ interior (Fᶜ ∪ (V : Set X)) ↔ x ∈ Fᶜ ∪ (V : Set X)
  rw [(hF.isOpen_compl.union V.isOpen).interior_eq]

/-- A closed subset `F : Set X` induces the canonical closed sublocale
`Sublocale.closedSublocale ⟨Fᶜ, hF.isOpen_compl⟩`. -/
theorem inducedSublocale_of_isClosed {F : Set X} (hF : IsClosed F) :
    inducedSublocale F = Sublocale.closedSublocale ⟨Fᶜ, hF.isOpen_compl⟩ := by
  rw [inducedSublocale_def, Sublocale.closedSublocale_def, inducedNucleus_of_isClosed hF]

/-- Bottom-element formula $0_{\widetilde{A}} = X \setminus \overline{A}$: evaluating
`inducedNucleus A` at `⊥` yields `(closure A)ᶜ`. -/
@[grind =]
theorem inducedNucleus_bot (A : Set X) :
    inducedNucleus A ⊥ = ⟨(closure A)ᶜ, isClosed_closure.isOpen_compl⟩ := by
  ext x
  change x ∈ interior (Aᶜ ∪ ∅) ↔ x ∈ (closure A)ᶜ
  rw [Set.union_empty, interior_compl]

/-- The localic closure of `inducedSublocale A` coincides with `inducedSublocale (closure A)` on
every topological space `X`. -/
@[simp, grind =]
theorem closure_inducedSublocale (A : Set X) :
    (inducedSublocale A).closure = inducedSublocale (closure A) := by
  rw [Sublocale.closure_eq_closedSublocale_toNucleus_bot, toNucleus_inducedSublocale,
    inducedNucleus_bot, inducedSublocale_of_isClosed isClosed_closure]

/-- `inducedSublocale A` is dense in `TopologicalSpace.Opens X` if and only if `A` is topologically
dense in `X`. -/
theorem isDense_inducedSublocale_iff (A : Set X) :
    (inducedSublocale A).IsDense ↔ Dense A := by
  rw [← Sublocale.isDense_toNucleus_iff, toNucleus_inducedSublocale, Nucleus.isDense_iff,
    inducedNucleus_bot, ← SetLike.coe_set_eq, TopologicalSpace.Opens.coe_bot]
  change (closure A)ᶜ = ∅ ↔ Dense A
  rw [Set.compl_empty_iff, dense_iff_closure_eq]

private lemma compl_himp_self_eq_compl_compl {H : Type*} [HeytingAlgebra H] (a : H) :
    aᶜ ⇨ a = aᶜᶜ := by
  refine le_antisymm ?_ compl_le_himp
  rw [show aᶜᶜ = aᶜ ⇨ ⊥ from (himp_bot aᶜ).symm, le_himp_iff]
  calc (aᶜ ⇨ a) ⊓ aᶜ
    _ = ((aᶜ ⇨ a) ⊓ aᶜ) ⊓ aᶜ := by rw [inf_assoc, inf_idem]
    _ ≤ a ⊓ aᶜ := inf_le_inf_right aᶜ himp_inf_le
    _ = ⊥ := inf_compl_eq_bot

private lemma inf_booleanization_eq_bot_iff_compl_toNucleus_bot {L : Type*} [Order.Frame L]
    (S : Sublocale L) :
    S ⊓ Sublocale.booleanization = ⊥ ↔ (S.toNucleus ⊥)ᶜ = ⊥ where
  mp h := by
    let a : L := S.toNucleus ⊥
    have haS : a ∈ S := by
      change S.toNucleus ⊥ ∈ S
      rw [← Sublocale.coe_bot_carrier]
      exact (⊥ : S).2
    have hccS : aᶜᶜ ∈ S := compl_himp_self_eq_compl_compl a ▸ S.himp_mem haS
    have hccB : aᶜᶜ ∈ (Sublocale.booleanization : Sublocale L) :=
      Sublocale.mem_booleanization_iff.mpr (compl_compl_compl (aᶜ))
    have hmem : aᶜᶜ ∈ (⊥ : Sublocale L) := h ▸ Sublocale.mem_inf.mpr ⟨hccS, hccB⟩
    have htop : aᶜᶜ = ⊤ := Sublocale.mem_bot_iff.mp hmem
    calc aᶜ
      _ = aᶜᶜᶜ := (compl_compl_compl a).symm
      _ = ⊤ᶜ := by rw [htop]
      _ = ⊥ := compl_top
  mpr h := by
    refine le_bot_iff.mp fun u hu ↦ ?_
    rcases Sublocale.mem_inf.mp hu with ⟨huS, huB⟩
    have hau : S.toNucleus ⊥ ≤ u := by
      have hu_range : u ∈ Set.range S.toNucleus := by
        rw [Sublocale.range_toNucleus]; exact huS
      exact (S.toNucleus.monotone bot_le).trans_eq (Nucleus.mem_range.mp hu_range)
    have huc : uᶜ = ⊥ := le_bot_iff.mp ((compl_anti hau).trans_eq h)
    have hutop : u = ⊤ := by
      rw [← Sublocale.mem_booleanization_iff.mp huB, huc, compl_bot]
    exact Sublocale.mem_bot_iff.mpr hutop

/-- A subset `A : Set X` is nowhere dense in `X` if and only if `inducedSublocale A` misses the
Booleanization (`inducedSublocale A ⊓ Sublocale.booleanization = ⊥`). -/
theorem isNowhereDense_iff_inducedSublocale (A : Set X) :
    IsNowhereDense A ↔ inducedSublocale A ⊓ Sublocale.booleanization = ⊥ := by
  rw [inf_booleanization_eq_bot_iff_compl_toNucleus_bot, toNucleus_inducedSublocale,
    inducedNucleus_bot, ← SetLike.coe_set_eq, TopologicalSpace.Opens.coe_compl_eq_interior_compl,
    TopologicalSpace.Opens.coe_bot]
  change IsNowhereDense A ↔ interior ((closure A)ᶜ)ᶜ = ∅
  rw [compl_compl]
  rfl

private lemma inducedSublocale_inter_of_disjoint_compl_right (A B : Set X)
    (hdisj : inducedSublocale (Bᶜ) ⊓ inducedSublocale B = ⊥) :
    inducedSublocale (A ∩ B) = inducedSublocale A ⊓ inducedSublocale B := by
  classical
  refine le_antisymm (inducedSublocale_inter_le A B) ?_
  have hsub : A ⊆ (A ∩ B) ∪ Bᶜ := fun x hx ↦
    if hxB : x ∈ B then Or.inl ⟨hx, hxB⟩ else Or.inr hxB
  have hle : inducedSublocale A ≤ inducedSublocale (A ∩ B) ⊔ inducedSublocale (Bᶜ) :=
    (inducedSublocale_mono hsub).trans_eq (inducedSublocale_union (A ∩ B) (Bᶜ))
  calc inducedSublocale A ⊓ inducedSublocale B
    _ ≤ (inducedSublocale (A ∩ B) ⊔ inducedSublocale (Bᶜ)) ⊓ inducedSublocale B :=
      inf_le_inf_right _ hle
    _ = (inducedSublocale (A ∩ B) ⊓ inducedSublocale B) ⊔
          (inducedSublocale (Bᶜ) ⊓ inducedSublocale B) :=
      inf_sup_right _ _ _
    _ = inducedSublocale (A ∩ B) ⊓ inducedSublocale B := by rw [hdisj, sup_bot_eq]
    _ ≤ inducedSublocale (A ∩ B) := inf_le_left

/-- On any topological space `X`, `inducedSublocale` preserves binary intersections when the right
factor `U` is open. -/
theorem inducedSublocale_inter_of_isOpen_right (A : Set X) {U : Set X} (hU : IsOpen U) :
    inducedSublocale (A ∩ U) = inducedSublocale A ⊓ inducedSublocale U := by
  refine inducedSublocale_inter_of_disjoint_compl_right A U ?_
  have hUc : inducedSublocale (Uᶜ) = Sublocale.closedSublocale ⟨U, hU⟩ := by
    simpa [compl_compl] using inducedSublocale_of_isClosed hU.isClosed_compl
  rw [hUc, inducedSublocale_of_isOpen hU, Sublocale.closedSublocale_inf_openSublocale]

/-- On any topological space `X`, `inducedSublocale` preserves binary intersections when the left
factor `U` is open. -/
theorem inducedSublocale_inter_of_isOpen_left {U : Set X} (hU : IsOpen U) (A : Set X) :
    inducedSublocale (U ∩ A) = inducedSublocale U ⊓ inducedSublocale A := by
  rw [Set.inter_comm U A, inducedSublocale_inter_of_isOpen_right A hU, inf_comm]

/-- On any topological space `X`, `inducedSublocale` preserves binary intersections when the right
factor `F` is closed. -/
theorem inducedSublocale_inter_of_isClosed_right (A : Set X) {F : Set X} (hF : IsClosed F) :
    inducedSublocale (A ∩ F) = inducedSublocale A ⊓ inducedSublocale F := by
  refine inducedSublocale_inter_of_disjoint_compl_right A F ?_
  rw [inducedSublocale_of_isOpen hF.isOpen_compl, inducedSublocale_of_isClosed hF, inf_comm,
    Sublocale.closedSublocale_inf_openSublocale]

/-- On any topological space `X`, `inducedSublocale` preserves binary intersections when the left
factor `F` is closed. -/
theorem inducedSublocale_inter_of_isClosed_left {F : Set X} (hF : IsClosed F) (A : Set X) :
    inducedSublocale (F ∩ A) = inducedSublocale F ⊓ inducedSublocale A := by
  rw [Set.inter_comm F A, inducedSublocale_inter_of_isClosed_right A hF, inf_comm]

/-- Every locally closed subset `B : Set X` induces a complemented sublocale in
`Sublocale (TopologicalSpace.Opens X)`. -/
theorem isCompl_inducedSublocale_of_isLocallyClosed {B : Set X} (hB : IsLocallyClosed B) :
    IsCompl (inducedSublocale B) (￢inducedSublocale B) := by
  obtain ⟨U, F, hU, hF, rfl⟩ := hB
  rw [inducedSublocale_inter_of_isClosed_right U hF]
  let Uo : TopologicalSpace.Opens X := ⟨U, hU⟩
  let Fo : TopologicalSpace.Opens X := ⟨Fᶜ, hF.isOpen_compl⟩
  have hU_compl : IsCompl (inducedSublocale U) (Sublocale.closedSublocale Uo) := by
    rw [inducedSublocale_of_isOpen hU]
    exact (Sublocale.isCompl_closedSublocale_openSublocale Uo).symm
  have hF_compl : IsCompl (inducedSublocale F) (Sublocale.openSublocale Fo) := by
    rw [inducedSublocale_of_isClosed hF]
    exact Sublocale.isCompl_closedSublocale_openSublocale Fo
  have hinf : IsCompl (inducedSublocale U ⊓ inducedSublocale F)
      (Sublocale.closedSublocale Uo ⊔ Sublocale.openSublocale Fo) := by
    refine IsCompl.of_eq ?_ ?_
    · rw [inf_sup_left, inf_right_comm (inducedSublocale U), hU_compl.inf_eq_bot, bot_inf_eq,
        bot_sup_eq, inf_assoc, hF_compl.inf_eq_bot, inf_bot_eq]
    · rw [sup_inf_right, ← sup_assoc, hU_compl.sup_eq_top, top_sup_eq, top_inf_eq,
        sup_left_comm, hF_compl.sup_eq_top, sup_top_eq]
  rwa [hinf.hnot_eq]

/-- For any topological space `X`, closed subset `F : Set X`, and subset `A : Set X`, the infimum
$\bigwedge(\widetilde{F} \cap \widetilde{A})$ in `TopologicalSpace.Opens X` equals
`interior (Aᶜ ∪ Fᶜ)`. -/
theorem sInf_inducedSublocale_closed_inf {F : Set X} (hF : IsClosed F) (A : Set X) :
    sInf ((inducedSublocale F ⊓ inducedSublocale A : Sublocale (TopologicalSpace.Opens X)) :
      Set (TopologicalSpace.Opens X)) = ⟨interior (Aᶜ ∪ Fᶜ), isOpen_interior⟩ := by
  let W₀ : TopologicalSpace.Opens X := ⟨Fᶜ, hF.isOpen_compl⟩
  change sInf _ = inducedNucleus A W₀
  refine le_antisymm (sInf_le ?_) (le_sInf fun V hV ↦ ?_)
  · rw [SetLike.mem_coe, Sublocale.mem_inf, inducedSublocale_of_isClosed hF,
      Sublocale.mem_closedSublocale_iff, mem_inducedSublocale_iff]
    exact ⟨(inducedNucleus A).le_apply, (inducedNucleus A).idempotent W₀⟩
  · rw [SetLike.mem_coe, Sublocale.mem_inf, inducedSublocale_of_isClosed hF,
      Sublocale.mem_closedSublocale_iff, mem_inducedSublocale_iff] at hV
    exact ((inducedNucleus A).monotone hV.1).trans_eq hV.2

/-- Bottom-element version of `sInf_inducedSublocale_closed_inf`: for closed `F : Set X` and
arbitrary `A : Set X`, `(inducedSublocale F ⊓ inducedSublocale A).toNucleus ⊥` equals
`⟨interior (Aᶜ ∪ Fᶜ), isOpen_interior⟩`. -/
theorem toNucleus_bot_inducedSublocale_closed_inf {F : Set X} (hF : IsClosed F) (A : Set X) :
    (inducedSublocale F ⊓ inducedSublocale A).toNucleus ⊥ =
      ⟨interior (Aᶜ ∪ Fᶜ), isOpen_interior⟩ := by
  rw [Sublocale.toNucleus_bot_eq_sInf, sInf_inducedSublocale_closed_inf hF A]

end InducedSublocaleGeneral

/-! ### Order reflection, supplements, and binary intersections on $T_D$-spaces -/

section InducedSublocaleTDSpace

variable {X : Type*} [TopologicalSpace X] [TDSpace X]

private lemma mem_inducedNucleus_spacePointElement_of_notMem {A : Set X} {x : X} (hx : x ∉ A) :
    x ∈ inducedNucleus A (spacePointElement x) := by
  have hsub : coborder ({x} : Set X) ⊆ Aᶜ ∪ (spacePointElement x : Set X) := by
    rw [coborder_eq_union_closure_compl]
    exact Set.union_subset ((Set.singleton_subset_iff.mpr hx).trans Set.subset_union_left)
      Set.subset_union_right
  exact interior_maximal hsub (TDSpace.isOpen_coborder_singleton x)
    (subset_coborder (Set.mem_singleton x))

/-- In a `TDSpace`, `spacePointElement x` belongs to `inducedSublocale A` if and only if `x ∈ A`. -/
@[grind =]
theorem spacePointElement_mem_inducedSublocale_iff {A : Set X} {x : X} :
    spacePointElement x ∈ inducedSublocale A ↔ x ∈ A where
  mp hmem := by
    by_contra hx
    have hx_in : x ∈ inducedNucleus A (spacePointElement x) :=
      mem_inducedNucleus_spacePointElement_of_notMem hx
    rw [mem_inducedSublocale_iff.mp hmem] at hx_in
    exact notMem_spacePointElement_self x hx_in
  mpr := spacePointElement_mem_inducedSublocale

/-- Order reflection for induced sublocales on a `TDSpace`:
$\widetilde{A} \le \widetilde{B} \iff A \subseteq B$. -/
@[simp, grind =]
theorem inducedSublocale_le_inducedSublocale_iff {A B : Set X} :
    inducedSublocale A ≤ inducedSublocale B ↔ A ⊆ B where
  mp h _ hxA :=
    spacePointElement_mem_inducedSublocale_iff.mp (h (spacePointElement_mem_inducedSublocale hxA))
  mpr h := inducedSublocale_mono h

/-- On a `TDSpace`, `inducedSublocale` is injective (`Set X ↪o Sublocale (Opens X)`). -/
theorem inducedSublocale_injective : Function.Injective (inducedSublocale (X := X)) :=
  fun _ _ h ↦ Set.Subset.antisymm
    (inducedSublocale_le_inducedSublocale_iff.mp h.le)
    (inducedSublocale_le_inducedSublocale_iff.mp h.ge)

/-- On a `TDSpace`, `inducedSublocale A = ⊥` holds if and only if `A = ∅`. -/
@[simp, grind =]
theorem inducedSublocale_eq_bot_iff {A : Set X} :
    inducedSublocale A = ⊥ ↔ A = ∅ := by
  rw [← inducedSublocale_empty, inducedSublocale_injective.eq_iff]

/-- On a `TDSpace`, `inducedSublocale A = ⊤` holds if and only if `A = Set.univ`. -/
@[simp, grind =]
theorem inducedSublocale_eq_top_iff {A : Set X} :
    inducedSublocale A = ⊤ ↔ A = Set.univ := by
  rw [← inducedSublocale_univ, inducedSublocale_injective.eq_iff]

/-- Supplement theorem on a `TDSpace`: for every subset `A : Set X`, the sublocale induced by `Aᶜ`
coincides with the coframe supplement `￢(inducedSublocale A)`. -/
@[simp, grind =]
theorem inducedSublocale_compl (A : Set X) :
    inducedSublocale (Aᶜ) = ￢inducedSublocale A := by
  refine le_antisymm ?_ ?_
  · rw [← biSup_inducedSublocale_singleton (Aᶜ)]
    refine iSup₂_le fun y hy ↦ ?_
    have hsup : inducedSublocale A ⊔ ￢inducedSublocale A = ⊤ :=
      sup_hnot_self (inducedSublocale A)
    have hinf_bot : inducedNucleus A ⊓ (￢inducedSublocale A).toNucleus = ⊥ := by
      have hmap := congrArg Sublocale.toNucleus hsup
      have htop : (⊤ : Sublocale (TopologicalSpace.Opens X)).toNucleus = ⊥ :=
        OrderDual.toDual.injective nucleusIsoSublocale.symm.map_top
      rw [toNucleus_sup, toNucleus_inducedSublocale, htop] at hmap
      exact hmap
    have heval : inducedNucleus A (spacePointElement y) ⊓
        (￢inducedSublocale A).toNucleus (spacePointElement y) = spacePointElement y :=
      congrFun (congrArg DFunLike.coe hinf_bot) (spacePointElement y)
    have hnot_le : ¬ inducedNucleus A (spacePointElement y) ≤ spacePointElement y :=
      fun hle ↦ notMem_spacePointElement_self y
        (hle (mem_inducedNucleus_spacePointElement_of_notMem hy))
    have hT_le : (￢inducedSublocale A).toNucleus (spacePointElement y) ≤ spacePointElement y :=
      ((infPrime_spacePointElement y).inf_le.mp heval.le).resolve_left hnot_le
    have hy_mem : spacePointElement y ∈ ￢inducedSublocale A := by
      have hr : spacePointElement y ∈ Set.range (￢inducedSublocale A).toNucleus :=
        Nucleus.mem_range.mpr (le_antisymm hT_le Nucleus.le_apply)
      rwa [Sublocale.range_toNucleus] at hr
    intro U hU
    rw [← SetLike.mem_coe, coe_inducedSublocale_singleton] at hU
    rcases hU with rfl | rfl
    · exact Sublocale.top_mem
    · exact hy_mem
  · refine hnot_le_iff_codisjoint_right.mpr ?_
    rw [codisjoint_iff, ← inducedSublocale_union, Set.union_compl_self, inducedSublocale_univ]

/-- On a `TDSpace`, the join of singleton sublocales `inducedSublocale {x}` over `x ∈ Aᶜ` equals
the supplement `￢(inducedSublocale A)`. -/
theorem biSup_inducedSublocale_singleton_compl (A : Set X) :
    (⨆ x ∈ Aᶜ, inducedSublocale ({x} : Set X)) = ￢inducedSublocale A := by
  rw [biSup_inducedSublocale_singleton, inducedSublocale_compl]

/-- On a `TDSpace`, `inducedSublocale` preserves binary intersections `A ∩ B` whenever
`inducedSublocale B` is complemented in `Sublocale (TopologicalSpace.Opens X)`. -/
theorem inducedSublocale_inter_of_isCompl (A : Set X) {B : Set X}
    (hB : IsCompl (inducedSublocale B) (￢inducedSublocale B)) :
    inducedSublocale (A ∩ B) = inducedSublocale A ⊓ inducedSublocale B := by
  refine inducedSublocale_inter_of_disjoint_compl_right A B ?_
  rw [inducedSublocale_compl]
  exact hB.symm.inf_eq_bot

/-- Left-hand variant of `inducedSublocale_inter_of_isCompl`. -/
theorem inducedSublocale_inter_of_isCompl_left {B : Set X}
    (hB : IsCompl (inducedSublocale B) (￢inducedSublocale B)) (A : Set X) :
    inducedSublocale (B ∩ A) = inducedSublocale B ⊓ inducedSublocale A := by
  rw [Set.inter_comm B A, inducedSublocale_inter_of_isCompl A hB, inf_comm]

/-- On a `TDSpace`, for any `N : Set X` whose induced sublocale is complemented, `N ∩ A = ∅` holds
if and only if `inducedSublocale N ⊓ inducedSublocale A = ⊥`. -/
theorem inter_eq_empty_iff_inducedSublocale_inf_eq_bot {N : Set X}
    (hN : IsCompl (inducedSublocale N) (￢inducedSublocale N)) (A : Set X) :
    N ∩ A = ∅ ↔ inducedSublocale N ⊓ inducedSublocale A = ⊥ := by
  rw [← inducedSublocale_inter_of_isCompl_left hN A, inducedSublocale_eq_bot_iff]

end InducedSublocaleTDSpace

/-! ### Counterexample to binary intersection without `[TDSpace X]` -/

section IndiscreteCounterexample

private lemma inducedSublocale_singleton_indiscrete_bool (b : Bool) :
    @inducedSublocale Bool ⊤ ({b} : Set Bool) = ⊤ := by
  let _ : TopologicalSpace Bool := ⊤
  have hnuc : inducedNucleus ({b} : Set Bool) = ⊥ := by
    ext U x
    rcases TopologicalSpace.isOpen_top_iff (U : Set Bool) |>.mp U.isOpen with hU | hU
    · change x ∈ @interior Bool ⊤ (({b} : Set Bool)ᶜ ∪ (U : Set Bool)) ↔ x ∈ (U : Set Bool)
      rw [hU, Set.union_empty]
      have hemp : @interior Bool ⊤ (({b} : Set Bool)ᶜ) = ∅ := by
        rcases TopologicalSpace.isOpen_top_iff (@interior Bool ⊤ (({b} : Set Bool)ᶜ)) |>.mp
          (@isOpen_interior Bool ⊤ _) with hint | hint
        · exact hint
        · exfalso
          have hb_in : b ∈ @interior Bool ⊤ (({b} : Set Bool)ᶜ) := hint ▸ Set.mem_univ b
          exact (@interior_subset Bool ⊤ (({b} : Set Bool)ᶜ) b hb_in) (Set.mem_singleton b)
      rw [hemp]
    · change x ∈ @interior Bool ⊤ (({b} : Set Bool)ᶜ ∪ (U : Set Bool)) ↔ x ∈ (U : Set Bool)
      rw [hU, Set.union_univ, @interior_univ Bool ⊤]
  rw [inducedSublocale_def, hnuc]
  exact nucleusIsoSublocale.map_top

/-- On the indiscrete two-point space `(Bool, ⊤)`, `inducedSublocale {true}` equals `⊤`. -/
theorem inducedSublocale_singleton_true_indiscrete_bool :
    @inducedSublocale Bool ⊤ ({true} : Set Bool) = ⊤ :=
  inducedSublocale_singleton_indiscrete_bool true

/-- On the indiscrete two-point space `(Bool, ⊤)`, `inducedSublocale {false}` equals `⊤`. -/
theorem inducedSublocale_singleton_false_indiscrete_bool :
    @inducedSublocale Bool ⊤ ({false} : Set Bool) = ⊤ :=
  inducedSublocale_singleton_indiscrete_bool false

/-- On `(Bool, ⊤)`, `inducedSublocale {true}` is complemented in
`Sublocale (@TopologicalSpace.Opens Bool ⊤)`. -/
theorem isCompl_inducedSublocale_singleton_true_indiscrete_bool :
    IsCompl (@inducedSublocale Bool ⊤ ({true} : Set Bool))
      (￢@inducedSublocale Bool ⊤ ({true} : Set Bool)) := by
  let _ : TopologicalSpace Bool := ⊤
  rw [inducedSublocale_singleton_true_indiscrete_bool, hnot_top]
  exact isCompl_top_bot

/-- Counterexample showing that `[TDSpace X]` cannot be omitted from
`inducedSublocale_inter_of_isCompl`: on `(Bool, ⊤)`, `inducedSublocale {true}` is complemented,
yet `inducedSublocale ({false} ∩ {true}) ≠ inducedSublocale {false} ⊓ inducedSublocale {true}`. -/
theorem inducedSublocale_inter_ne_inf_indiscrete_bool :
    @inducedSublocale Bool ⊤ (({false} : Set Bool) ∩ {true}) ≠
      @inducedSublocale Bool ⊤ ({false} : Set Bool) ⊓
        @inducedSublocale Bool ⊤ ({true} : Set Bool) := by
  let _ : TopologicalSpace Bool := ⊤
  have hinter : ({false} : Set Bool) ∩ {true} = ∅ := by ext x; cases x <;> simp
  rw [hinter, inducedSublocale_empty, inducedSublocale_singleton_false_indiscrete_bool,
    inducedSublocale_singleton_true_indiscrete_bool, top_inf_eq]
  exact bot_ne_top

end IndiscreteCounterexample

end Papers.arxiv_2403_05508
