module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianni Bosi, Asier Estevan, Magali Zuanon,
   "Partial representations of orderings", arXiv:2401.13383, https://arxiv.org/abs/2401.13383,
   DOI: https://doi.org/10.1142/S0218488518500228. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.Extension.LinearExtension
public import PaperLib.Order.Extension.PreferenceContinuity
public import PaperLib.Order.Extension.RichterPeleg
public import PaperLib.Order.Interval.Semiorder
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.PFun
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Core Definitions and Preliminary API for Partial Representations of Orderings

This module formalizes the foundational definitions, contour sets, partial-function operations, and
characterization remarks of Bosi, Estevan, and Zuanon, *Partial representations of orderings*
(`arXiv:2401.13383`, `main.tex` Sections 2, 3, and 4.1), built on
canonical `Mathlib` (`PFun`, `Topology.scott`, `UpperSemicontinuous`, `LowerSemicontinuous`,
`IncompRel`, `ENat.card`) and `PaperLib` (`PaperLib.Order.Interval.Semiorder`,
`PaperLib.Order.Extension.PreferenceContinuity`, `PaperLib.Order.Extension.RichterPeleg`,
`PaperLib.Order.Extension.LinearExtension`) carriers.

## Main declarations

- `Papers.arxiv_2401_13383.relNeg`, `Papers.arxiv_2401_13383.relDual`,
  `Papers.arxiv_2401_13383.relCodual`: negation $R^c$, dual $R^t$, and codual $R^a = (R^t)^c$ of
  a binary relation.
- `Papers.arxiv_2401_13383.IsStrictAntichain`, `Papers.arxiv_2401_13383.preorderWidth`,
  `Papers.arxiv_2401_13383.IsNearComplete`: strict-part antichains, `ℕ∞`-valued width
  $w(X, \precsim)$, and near-completeness $w(X, \precsim) < \infty$.
- `Papers.arxiv_2401_13383.lowerStrictSet`, `Papers.arxiv_2401_13383.upperStrictSet`,
  `Papers.arxiv_2401_13383.downContourSet`, `Papers.arxiv_2401_13383.upContourSet`,
  `Papers.arxiv_2401_13383.IsRegularPreorder`, `Papers.arxiv_2401_13383.IsRepresentableTotal`:
  the contour sets $l(x)$, $r(x)$, $d(x)$, $i(x)$, topological regularity of preorders (bridged to
  `Order.IsContinuousPreferenceRel`), and numerical representability of total preorders.
- `Papers.arxiv_2401_13383.mkPFun`, `Papers.arxiv_2401_13383.IsContinuousPFun`,
  `Papers.arxiv_2401_13383.IsUpperSemicontinuousPFun`,
  `Papers.arxiv_2401_13383.IsLowerSemicontinuousPFun`, `Papers.arxiv_2401_13383.addPFun`,
  `Papers.arxiv_2401_13383.smulPFun`: domain-subtype constructor, subspace continuity, upper and
  lower semicontinuity, and intersection-domain arithmetic on `PFun`.
- `Papers.arxiv_2401_13383.IsPartialMultiUtilityRep`,
  `Papers.arxiv_2401_13383.IsPartialRichterPelegRep`,
  `Papers.arxiv_2401_13383.IsContinuousPartialMultiUtilityRep`,
  `Papers.arxiv_2401_13383.IsContinuousPartialRichterPelegRep`,
  `Papers.arxiv_2401_13383.IsUpperSemicontinuousPartialMultiUtilityRep`,
  `Papers.arxiv_2401_13383.IsLowerSemicontinuousPartialMultiUtilityRep`,
  `Papers.arxiv_2401_13383.IsUpperSemicontinuousPartialRichterPelegRep`,
  `Papers.arxiv_2401_13383.IsLowerSemicontinuousPartialRichterPelegRep`: partial, continuous,
  and semicontinuous (Richter–Peleg) multi-utility representations, together with strict-part,
  indifference, incomparability, total-lift, and isolated-point characterizations.
- `Papers.arxiv_2401_13383.IsPosetLabeling`, `Papers.arxiv_2401_13383.IsBijectiveLabeling`,
  `Papers.arxiv_2401_13383.randomStructure`: finite-poset labelings into `Fin (Fintype.card X)`
  and the random structure of linear-extension labelings.
- `Papers.arxiv_2401_13383.IsPartialSSRep`, `Papers.arxiv_2401_13383.IsPartialRPSSRep`,
  `Papers.arxiv_2401_13383.IsContinuousPartialSSRep`,
  `Papers.arxiv_2401_13383.IsContinuousPartialRPSSRep`: partial and continuous partial
  (Richter–Peleg) Scott–Suppes representations of semiorders.

## Source correspondence

- `main.tex` L196–213: `relNeg`, `relDual`, `relCodual`, `relCodual_eq_relNeg_relDual`.
- `main.tex` L227–250: `IsStrictAntichain`, `preorderWidth`, `IsNearComplete`, `lowerStrictSet`,
  `upperStrictSet`, `downContourSet`, `upContourSet`.
- `main.tex` L252–290:
  `IsRegularPreorder`, `IsRepresentableTotal`, `scottSuppes_implies_isRegularSemiorder`.
- `main.tex` L303–310:
  `mkPFun`, `IsContinuousPFun`, `IsUpperSemicontinuousPFun`, `IsLowerSemicontinuousPFun`,
  `addPFun`, `smulPFun`.
- `main.tex` L316–358:
  `IsPartialMultiUtilityRep`, `IsPartialRichterPelegRep`,
  `IsPartialMultiUtilityRep.strictPart_iff`, `IsPartialMultiUtilityRep.antisymmRel_iff_of_ne`,
  `IsPartialMultiUtilityRep.incompRel_iff`,
  `IsPartialMultiUtilityRep.isRelIsolated_of_forall_notMem_dom`,
  `isPartialMultiUtilityRep_lift_iff`, `isPartialRichterPelegRep_lift_iff`,
  `IsUpperSemicontinuousPartialMultiUtilityRep`, `IsLowerSemicontinuousPartialMultiUtilityRep`,
  `IsUpperSemicontinuousPartialRichterPelegRep`, `IsLowerSemicontinuousPartialRichterPelegRep`.
- `main.tex` L416–428: `IsPosetLabeling`,
  `IsBijectiveLabeling`, `randomStructure`.
- `main.tex` L1430–1447: `IsPartialSSRep`, `IsPartialRPSSRep`, `IsContinuousPartialSSRep`,
  `IsContinuousPartialRPSSRep`, `IsContinuousPartialRPSSRep.isContinuousPartialSSRep`.

## Formalization Notes

None in the definitions of this module; in Definition `\label{partialrep}` (`main.tex` L316–319)
and the ensuing Remark `(ii)` (`main.tex` L327), the two-way characterizations of weak preference
and symmetric indifference are stated on distinct pairs $x \neq y$ alongside reflexivity so that
isolated points outside $\bigcup_{u \in \mathcal{U}} \mathrm{dom}(u)$ behave consistently with
Remark `\label{remark123}`(3), Proposition `\label{Pmurprpmu}`, Example `\label{ex3}`, and
Remark `\label{remarkexample}`, while coinciding with the all-pairs formula whenever the domains
cover $X$ (`isPartialMultiUtilityRep_iff_forall_of_cover`).
-/

public section

namespace Papers.arxiv_2401_13383

open Order Set

section BinaryRelationsAndContours

variable {X : Type*}

/-- Negation $R^c(x, y) :\Longleftrightarrow \neg R(x, y)$ of a binary relation $R$ on $X$. -/
def relNeg (R : X → X → Prop) (x y : X) : Prop :=
  ¬ R x y

lemma relNeg_def (R : X → X → Prop) (x y : X) : relNeg R x y = ¬ R x y := by rfl

@[simp, grind =] lemma relNeg_iff {R : X → X → Prop} {x y : X} : relNeg R x y ↔ ¬ R x y := Iff.rfl

/-- Dual (converse) $R^t(x, y) :\Longleftrightarrow R(y, x)$ of a binary relation $R$ on $X$. -/
def relDual (R : X → X → Prop) : X → X → Prop :=
  flip R

lemma relDual_def (R : X → X → Prop) : relDual R = flip R := by rfl

@[simp, grind =] lemma relDual_iff {R : X → X → Prop} {x y : X} : relDual R x y ↔ R y x := Iff.rfl

/-- Codual $R^a := (R^t)^c$, given by $R^a(x, y) \Longleftrightarrow \neg R(y, x)$. -/
def relCodual (R : X → X → Prop) : X → X → Prop :=
  relNeg (relDual R)

lemma relCodual_def (R : X → X → Prop) : relCodual R = relNeg (relDual R) := by rfl

@[simp, grind =]
lemma relCodual_iff {R : X → X → Prop} {x y : X} : relCodual R x y ↔ ¬ R y x := Iff.rfl

/-- Double negation restores a binary relation $R$. -/
@[simp] lemma relNeg_relNeg (R : X → X → Prop) : relNeg (relNeg R) = R := by
  ext x y; exact not_not

/-- Double dual restores a binary relation $R$. -/
@[simp] lemma relDual_relDual (R : X → X → Prop) : relDual (relDual R) = R := by rfl

/-- The codual coincides with the dual of the negation: $(R^t)^c = (R^c)^t$. -/
lemma relCodual_eq_relDual_relNeg (R : X → X → Prop) :
    relCodual R = relDual (relNeg R) := by rfl

/-- A subset $Y \subseteq X$ is an antichain for $R$ if the strict part of $R$ is empty on $Y$. -/
def IsStrictAntichain (R : X → X → Prop) (Y : Set X) : Prop :=
  ∀ ⦃x : X⦄, x ∈ Y → ∀ ⦃y : X⦄, y ∈ Y → ¬ StrictPart R x y

lemma isStrictAntichain_def (R : X → X → Prop) (Y : Set X) :
    IsStrictAntichain R Y = ∀ ⦃x : X⦄, x ∈ Y → ∀ ⦃y : X⦄, y ∈ Y → ¬ StrictPart R x y := by rfl

@[simp, grind =] lemma isStrictAntichain_iff {R : X → X → Prop} {Y : Set X} :
    IsStrictAntichain R Y ↔ ∀ ⦃x : X⦄, x ∈ Y → ∀ ⦃y : X⦄, y ∈ Y → ¬ StrictPart R x y := Iff.rfl

/-- On an antisymmetric relation (e.g., a partial order), `IsStrictAntichain` coincides with
`IsAntichain`. -/
lemma isStrictAntichain_iff_isAntichain_of_antisymm {R : X → X → Prop} [Std.Antisymm R]
    {Y : Set X} : IsStrictAntichain R Y ↔ IsAntichain R Y := by
  refine ⟨fun h x hx y hy hne hxy ↦
      h hx hy (strictPart_iff.mpr ⟨hxy, fun hyx ↦ hne (Std.Antisymm.antisymm x y hxy hyx)⟩),
    fun h x hx y hy hlt ↦ ?_⟩
  rcases strictPart_iff.mp hlt with ⟨hxy, hnyx⟩
  exact h hx hy (fun heq ↦ hnyx (heq ▸ hxy)) hxy

/-- On a partial order, `IsStrictAntichain (· ≤ ·) Y` coincides with Mathlib's `IsAntichain`. -/
lemma isStrictAntichain_le_iff_isAntichain [PartialOrder X] {Y : Set X} :
    IsStrictAntichain (· ≤ · : X → X → Prop) Y ↔ IsAntichain (· ≤ ·) Y :=
  isStrictAntichain_iff_isAntichain_of_antisymm

/-- The width $w(X, R) \in \mathbb{N}_\infty$ of $(X, R)$, defined as the supremum of `Y.encard`
over all strict-part antichains $Y \subseteq X$. -/
noncomputable def preorderWidth (R : X → X → Prop) : ℕ∞ :=
  ⨆ (Y : Set X) (_ : IsStrictAntichain R Y), Y.encard

lemma preorderWidth_def (R : X → X → Prop) :
    preorderWidth R = ⨆ (Y : Set X) (_ : IsStrictAntichain R Y), Y.encard := by rfl

/-- Every strict-part antichain has `Set.encard` bounded above by `preorderWidth R`. -/
lemma encard_le_preorderWidth {R : X → X → Prop} {Y : Set X} (hY : IsStrictAntichain R Y) :
    Y.encard ≤ preorderWidth R :=
  le_iSup₂_of_le Y hY le_rfl

/-- Bridge from `preorderWidth R = n` on an antisymmetric relation to `Order.HasPreorderWidth R n`.
-/
lemma hasPreorderWidth_of_preorderWidth_eq {R : X → X → Prop} [Std.Antisymm R] {n : ℕ}
    (hw : preorderWidth R = n) (hex : ∃ s : Set X, s.Finite ∧ IsStrictAntichain R s ∧ s.ncard = n) :
    HasPreorderWidth R n := by
  rw [hasPreorderWidth_iff]
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · have hle : s.encard ≤ n := hw ▸ encard_le_preorderWidth
      (isStrictAntichain_iff_isAntichain_of_antisymm.mpr hs)
    have hfin : s.Finite := Set.finite_of_encard_le_coe hle
    exact ⟨hfin, by simpa [Set.ncard_def, ENat.toNat_natCast] using
      (ENat.toNat_le_of_le_natCast hle)⟩
  · rcases hex with ⟨s, hs_fin, hs_anti, hs_card⟩
    exact ⟨s, hs_fin, isStrictAntichain_iff_isAntichain_of_antisymm.mp hs_anti, hs_card⟩

/-- A binary relation $R$ on $X$ is near-complete if its width $w(X, R)$ is finite. -/
def IsNearComplete (R : X → X → Prop) : Prop :=
  preorderWidth R < ⊤

lemma isNearComplete_def (R : X → X → Prop) : IsNearComplete R = (preorderWidth R < ⊤) := by rfl

@[simp, grind =]
lemma isNearComplete_iff {R : X → X → Prop} : IsNearComplete R ↔ preorderWidth R < ⊤ := Iff.rfl

/-- Bridge from `HasPreorderWidth R n` to `IsNearCompletePreorder R` and `IsNearComplete R`. -/
lemma isNearComplete_of_hasPreorderWidth {R : X → X → Prop} [Std.Antisymm R] {n : ℕ}
    (hn : HasPreorderWidth R n) : IsNearCompletePreorder R ∧ IsNearComplete R := by
  refine ⟨isNearCompletePreorder_iff.mpr ⟨n, hn⟩, ?_⟩
  rw [isNearComplete_iff, preorderWidth_def]
  have hle : (⨆ (Y : Set X) (_ : IsStrictAntichain R Y), Y.encard) ≤ (n : ℕ∞) := by
    refine iSup₂_le fun Y hY ↦ ?_
    obtain ⟨hfin, hcard⟩ := (hasPreorderWidth_iff.mp hn).1 Y
      (isStrictAntichain_iff_isAntichain_of_antisymm.mp hY)
    rw [hfin.encard_eq_coe_toFinset_card]
    have hnc : Y.ncard = hfin.toFinset.card := by
      rw [Set.ncard_eq_toFinset_card Y hfin]
    exact_mod_cast hnc ▸ hcard
  exact lt_of_le_of_lt hle (ENat.natCast_lt_top n)

/-- Strict lower section $l(x) = \{y \in X \mid y \prec_R x\}$. -/
def lowerStrictSet (R : X → X → Prop) (x : X) : Set X :=
  strictUpperContourSet R x

lemma lowerStrictSet_def (R : X → X → Prop) (x : X) :
    lowerStrictSet R x = strictUpperContourSet R x := by rfl

@[simp, grind =] lemma mem_lowerStrictSet_iff {R : X → X → Prop} {x y : X} :
    y ∈ lowerStrictSet R x ↔ StrictPart R y x := Iff.rfl

/-- Strict upper section $r(x) = \{z \in X \mid x \prec_R z\}$. -/
def upperStrictSet (R : X → X → Prop) (x : X) : Set X :=
  strictLowerContourSet R x

lemma upperStrictSet_def (R : X → X → Prop) (x : X) :
    upperStrictSet R x = strictLowerContourSet R x := by rfl

@[simp, grind =] lemma mem_upperStrictSet_iff {R : X → X → Prop} {x z : X} :
    z ∈ upperStrictSet R x ↔ StrictPart R x z := Iff.rfl

/-- Weak lower contour set $d(x) = \{y \in X \mid y \precsim_R x\}$. -/
def downContourSet (R : X → X → Prop) (x : X) : Set X :=
  upperContourSet R x

lemma downContourSet_def (R : X → X → Prop) (x : X) :
    downContourSet R x = upperContourSet R x := by rfl

@[simp, grind =] lemma mem_downContourSet_iff {R : X → X → Prop} {x y : X} :
    y ∈ downContourSet R x ↔ R y x := Iff.rfl

/-- Weak upper contour set $i(x) = \{z \in X \mid x \precsim_R z\}$. -/
def upContourSet (R : X → X → Prop) (x : X) : Set X :=
  lowerContourSet R x

lemma upContourSet_def (R : X → X → Prop) (x : X) :
    upContourSet R x = lowerContourSet R x := by rfl

@[simp, grind =] lemma mem_upContourSet_iff {R : X → X → Prop} {x z : X} :
    z ∈ upContourSet R x ↔ R x z := Iff.rfl

/-- A preorder $R$ on a topological space $X$ is topologically regular if $i(x)$ and $d(x)$ are
closed for every $x \in X$, coinciding with `Order.IsContinuousPreferenceRel R`. -/
def IsRegularPreorder [TopologicalSpace X] (R : X → X → Prop) : Prop :=
  IsContinuousPreferenceRel R

lemma isRegularPreorder_def [TopologicalSpace X] (R : X → X → Prop) :
    IsRegularPreorder R = IsContinuousPreferenceRel R := by rfl

@[simp, grind =] lemma isRegularPreorder_iff_isContinuousPreferenceRel [TopologicalSpace X]
    {R : X → X → Prop} : IsRegularPreorder R ↔ IsContinuousPreferenceRel R := Iff.rfl

lemma isRegularPreorder_iff [TopologicalSpace X] {R : X → X → Prop} :
    IsRegularPreorder R ↔
      ∀ x : X, IsClosed (upContourSet R x) ∧ IsClosed (downContourSet R x) := by
  rw [isRegularPreorder_iff_isContinuousPreferenceRel, isContinuousPreferenceRel_iff]
  exact forall_congr' fun _ ↦ and_comm

/-- A total preorder $R$ on $X$ is numerically representable if there exists $u : X \to \mathbb{R}$
such that `Order.RepresentsTotalPreorder R u` ($R(x, y) \iff u(x) \le u(y)$ for all $x, y \in X$).
-/
def IsRepresentableTotal (R : X → X → Prop) : Prop :=
  IsPreferenceRel R ∧ ∃ u : X → ℝ, RepresentsTotalPreorder R u

lemma isRepresentableTotal_def (R : X → X → Prop) :
    IsRepresentableTotal R =
      (IsPreferenceRel R ∧ ∃ u : X → ℝ, RepresentsTotalPreorder R u) := by rfl

@[simp, grind =] lemma isRepresentableTotal_iff {R : X → X → Prop} :
    IsRepresentableTotal R ↔ IsPreferenceRel R ∧ ∃ u : X → ℝ, RepresentsTotalPreorder R u :=
  Iff.rfl

/-- `IsRepresentableTotal R` holds iff `∃ u : X → ℝ, RepresentsTotalPreorder R u`. -/
lemma isRepresentableTotal_iff_exists_representsTotalPreorder {R : X → X → Prop} :
    IsRepresentableTotal R ↔ ∃ u : X → ℝ, RepresentsTotalPreorder R u :=
  ⟨And.right, fun ⟨u, hu⟩ ↦
    ⟨⟨hu.stdTotal.total, fun _ _ _ ↦ hu.isPreorder.trans _ _ _⟩, u, hu⟩⟩

/-- Sequential regularity is a necessary condition for Scott–Suppes representability. -/
theorem scottSuppes_implies_isRegularSemiorder {R : X → X → Prop}
    (hSS : ∃ u : X → ℝ, IsScottSuppesRep R u) : IsRegularSemiorder R := by
  rcases hSS with ⟨u, hu⟩
  exact hu.isRegularSemiorder

end BinaryRelationsAndContours

section PartialFunctions

variable {X Y : Type*}

/-- Construct a partial function `X →. Y` from a domain `D : Set X` and a function `D → Y`. -/
@[expose] def mkPFun (D : Set X) (f : D → Y) : X →. Y :=
  fun x ↦ ⟨x ∈ D, fun hx ↦ f ⟨x, hx⟩⟩

lemma mkPFun_def (D : Set X) (f : D → Y) :
    mkPFun D f = fun x ↦ ⟨x ∈ D, fun hx ↦ f ⟨x, hx⟩⟩ := rfl

@[simp, grind =] lemma dom_mkPFun (D : Set X) (f : D → Y) : (mkPFun D f).Dom = D := rfl

@[simp, grind =] lemma fn_mkPFun (D : Set X) (f : D → Y) (x : X) (hx : x ∈ (mkPFun D f).Dom) :
    (mkPFun D f).fn x hx = f ⟨x, hx⟩ := rfl

@[simp, grind =] lemma asSubtype_mkPFun (D : Set X) (f : D → Y) (x : (mkPFun D f).Dom) :
    (mkPFun D f).asSubtype x = f ⟨x.1, x.2⟩ := rfl

@[simp, grind =] lemma asSubtype_lift (f : X → Y) (x : (PFun.lift f).Dom) :
    (PFun.lift f).asSubtype x = f x.1 := rfl

/-- A partial function `f : X →. Y` between topological spaces is continuous if its restriction
`f.asSubtype : f.Dom → Y` is continuous with respect to the subspace topology on `f.Dom`. -/
def IsContinuousPFun [TopologicalSpace X] [TopologicalSpace Y] (f : X →. Y) : Prop :=
  Continuous f.asSubtype

lemma isContinuousPFun_def [TopologicalSpace X] [TopologicalSpace Y] (f : X →. Y) :
    IsContinuousPFun f = Continuous f.asSubtype := by rfl

@[simp, grind =] lemma isContinuousPFun_iff [TopologicalSpace X] [TopologicalSpace Y] {f : X →. Y} :
    IsContinuousPFun f ↔ Continuous f.asSubtype := Iff.rfl

@[grind =] lemma isContinuousPFun_mkPFun_iff [TopologicalSpace X] [TopologicalSpace Y]
    {D : Set X} {f : D → Y} :
    IsContinuousPFun (mkPFun D f) ↔ Continuous f := Iff.rfl

/-- Lifting a total map `f : X → Y` yields a continuous partial function iff `f` is continuous. -/
@[grind =]
lemma isContinuousPFun_lift_iff [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} :
    IsContinuousPFun (PFun.lift f) ↔ Continuous f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.comp continuous_subtype_val⟩
  have heq : f = (PFun.lift f).asSubtype ∘ fun x ↦ ⟨x, Set.mem_univ x⟩ := by rfl
  rw [heq]
  exact hf.comp (continuous_id.subtype_mk fun _ ↦ Set.mem_univ _)

/-- Pointwise sum `v + f` of two real partial functions, defined on `v.Dom ∩ f.Dom`. -/
@[expose] def addPFun (v f : X →. ℝ) : X →. ℝ :=
  mkPFun (v.Dom ∩ f.Dom) fun x ↦ v.asSubtype ⟨x.1, x.2.1⟩ + f.asSubtype ⟨x.1, x.2.2⟩

lemma addPFun_def (v f : X →. ℝ) :
    addPFun v f =
      mkPFun (v.Dom ∩ f.Dom) fun x ↦ v.asSubtype ⟨x.1, x.2.1⟩ + f.asSubtype ⟨x.1, x.2.2⟩ := rfl

@[simp, grind =] lemma dom_addPFun (v f : X →. ℝ) : (addPFun v f).Dom = v.Dom ∩ f.Dom := rfl

@[simp, grind =] lemma asSubtype_addPFun (v f : X →. ℝ) (x : (addPFun v f).Dom) :
    (addPFun v f).asSubtype x = v.asSubtype ⟨x.1, x.2.1⟩ + f.asSubtype ⟨x.1, x.2.2⟩ := rfl

/-- Scalar multiple `c • f` of a real partial function `f`, preserving `f.Dom`. -/
@[expose] def smulPFun (c : ℝ) (f : X →. ℝ) : X →. ℝ :=
  mkPFun f.Dom fun x ↦ c * f.asSubtype x

lemma smulPFun_def (c : ℝ) (f : X →. ℝ) :
    smulPFun c f = mkPFun f.Dom fun x ↦ c * f.asSubtype x := rfl

@[simp, grind =] lemma dom_smulPFun (c : ℝ) (f : X →. ℝ) : (smulPFun c f).Dom = f.Dom := rfl

@[simp, grind =] lemma asSubtype_smulPFun (c : ℝ) (f : X →. ℝ) (x : (smulPFun c f).Dom) :
    (smulPFun c f).asSubtype x = c * f.asSubtype x := rfl

/-- Continuity of `smulPFun c f` from continuity of `f`. -/
lemma IsContinuousPFun.smul [TopologicalSpace X] {f : X →. ℝ} (hf : IsContinuousPFun f) (c : ℝ) :
    IsContinuousPFun (smulPFun c f) :=
  continuous_const.mul (isContinuousPFun_iff.mp hf)

/-- Continuity of `addPFun v f` from continuity of `v` and `f`. -/
lemma IsContinuousPFun.add [TopologicalSpace X] {v f : X →. ℝ}
    (hv : IsContinuousPFun v) (hf : IsContinuousPFun f) :
    IsContinuousPFun (addPFun v f) := by
  rw [isContinuousPFun_iff]
  have hv' : Continuous (fun x : ↥(v.Dom ∩ f.Dom) ↦ v.asSubtype ⟨x.1, x.2.1⟩) :=
    (isContinuousPFun_iff.mp hv).comp (continuous_subtype_val.subtype_mk fun x ↦ x.2.1)
  have hf' : Continuous (fun x : ↥(v.Dom ∩ f.Dom) ↦ f.asSubtype ⟨x.1, x.2.2⟩) :=
    (isContinuousPFun_iff.mp hf).comp (continuous_subtype_val.subtype_mk fun x ↦ x.2.2)
  exact hv'.add hf'

/-- A partial function `f : X →. Y` into a preordered space is upper semicontinuous if its
restriction `f.asSubtype : f.Dom → Y` is upper semicontinuous with respect to the subspace topology
on `f.Dom`. -/
def IsUpperSemicontinuousPFun [TopologicalSpace X] [Preorder Y] (f : X →. Y) : Prop :=
  UpperSemicontinuous f.asSubtype

lemma isUpperSemicontinuousPFun_def [TopologicalSpace X] [Preorder Y] (f : X →. Y) :
    IsUpperSemicontinuousPFun f = UpperSemicontinuous f.asSubtype := by rfl

@[simp, grind =] lemma isUpperSemicontinuousPFun_iff [TopologicalSpace X] [Preorder Y]
    {f : X →. Y} :
    IsUpperSemicontinuousPFun f ↔ UpperSemicontinuous f.asSubtype := Iff.rfl

@[grind =] lemma isUpperSemicontinuousPFun_mkPFun_iff [TopologicalSpace X] [Preorder Y]
    {D : Set X} {f : D → Y} :
    IsUpperSemicontinuousPFun (mkPFun D f) ↔ UpperSemicontinuous f := Iff.rfl

/-- Lifting a total map `f : X → Y` yields an upper semicontinuous partial function iff `f` is
upper semicontinuous. -/
@[grind =]
lemma isUpperSemicontinuousPFun_lift_iff [TopologicalSpace X] [Preorder Y] {f : X → Y} :
    IsUpperSemicontinuousPFun (PFun.lift f) ↔ UpperSemicontinuous f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.comp continuous_subtype_val⟩
  have heq : f = (PFun.lift f).asSubtype ∘ fun x ↦ ⟨x, Set.mem_univ x⟩ := by rfl
  rw [heq]
  exact hf.comp (continuous_id.subtype_mk fun _ ↦ Set.mem_univ _)

/-- Every continuous partial function into a linearly ordered space with the order topology is upper
semicontinuous. -/
lemma IsContinuousPFun.isUpperSemicontinuousPFun [TopologicalSpace X] [LinearOrder Y]
    [TopologicalSpace Y] [OrderTopology Y] {f : X →. Y} (hf : IsContinuousPFun f) :
    IsUpperSemicontinuousPFun f :=
  (isContinuousPFun_iff.mp hf).upperSemicontinuous

/-- Scaling an upper semicontinuous real partial function by a nonnegative scalar preserves upper
semicontinuity. -/
lemma IsUpperSemicontinuousPFun.smul [TopologicalSpace X] {f : X →. ℝ}
    (hf : IsUpperSemicontinuousPFun f) {c : ℝ} (hc : 0 ≤ c) :
    IsUpperSemicontinuousPFun (smulPFun c f) :=
  (continuous_const.mul continuous_id).comp_upperSemicontinuous
    (isUpperSemicontinuousPFun_iff.mp hf) (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc)

/-- Sum `addPFun v f` of upper semicontinuous real partial functions is upper semicontinuous. -/
lemma IsUpperSemicontinuousPFun.add [TopologicalSpace X] {v f : X →. ℝ}
    (hv : IsUpperSemicontinuousPFun v) (hf : IsUpperSemicontinuousPFun f) :
    IsUpperSemicontinuousPFun (addPFun v f) := by
  rw [isUpperSemicontinuousPFun_iff]
  have hv' : UpperSemicontinuous (fun x : ↥(v.Dom ∩ f.Dom) ↦ v.asSubtype ⟨x.1, x.2.1⟩) :=
    (isUpperSemicontinuousPFun_iff.mp hv).comp (continuous_subtype_val.subtype_mk fun x ↦ x.2.1)
  have hf' : UpperSemicontinuous (fun x : ↥(v.Dom ∩ f.Dom) ↦ f.asSubtype ⟨x.1, x.2.2⟩) :=
    (isUpperSemicontinuousPFun_iff.mp hf).comp (continuous_subtype_val.subtype_mk fun x ↦ x.2.2)
  exact hv'.add hf'

/-- A partial function `f : X →. Y` into a preordered space is lower semicontinuous if its
restriction `f.asSubtype : f.Dom → Y` is lower semicontinuous with respect to the subspace topology
on `f.Dom`. -/
def IsLowerSemicontinuousPFun [TopologicalSpace X] [Preorder Y] (f : X →. Y) : Prop :=
  LowerSemicontinuous f.asSubtype

lemma isLowerSemicontinuousPFun_def [TopologicalSpace X] [Preorder Y] (f : X →. Y) :
    IsLowerSemicontinuousPFun f = LowerSemicontinuous f.asSubtype := by rfl

@[simp, grind =] lemma isLowerSemicontinuousPFun_iff [TopologicalSpace X] [Preorder Y]
    {f : X →. Y} :
    IsLowerSemicontinuousPFun f ↔ LowerSemicontinuous f.asSubtype := Iff.rfl

@[grind =] lemma isLowerSemicontinuousPFun_mkPFun_iff [TopologicalSpace X] [Preorder Y]
    {D : Set X} {f : D → Y} :
    IsLowerSemicontinuousPFun (mkPFun D f) ↔ LowerSemicontinuous f := Iff.rfl

/-- Lifting a total map `f : X → Y` yields a lower semicontinuous partial function iff `f` is
lower semicontinuous. -/
@[grind =]
lemma isLowerSemicontinuousPFun_lift_iff [TopologicalSpace X] [Preorder Y] {f : X → Y} :
    IsLowerSemicontinuousPFun (PFun.lift f) ↔ LowerSemicontinuous f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.comp continuous_subtype_val⟩
  have heq : f = (PFun.lift f).asSubtype ∘ fun x ↦ ⟨x, Set.mem_univ x⟩ := by rfl
  rw [heq]
  exact hf.comp (continuous_id.subtype_mk fun _ ↦ Set.mem_univ _)

/-- Every continuous partial function into a linearly ordered space with the order topology is lower
semicontinuous. -/
lemma IsContinuousPFun.isLowerSemicontinuousPFun [TopologicalSpace X] [LinearOrder Y]
    [TopologicalSpace Y] [OrderTopology Y] {f : X →. Y} (hf : IsContinuousPFun f) :
    IsLowerSemicontinuousPFun f :=
  (isContinuousPFun_iff.mp hf).lowerSemicontinuous

/-- Scaling a lower semicontinuous real partial function by a nonnegative scalar preserves lower
semicontinuity. -/
lemma IsLowerSemicontinuousPFun.smul [TopologicalSpace X] {f : X →. ℝ}
    (hf : IsLowerSemicontinuousPFun f) {c : ℝ} (hc : 0 ≤ c) :
    IsLowerSemicontinuousPFun (smulPFun c f) :=
  (continuous_const.mul continuous_id).comp_lowerSemicontinuous
    (isLowerSemicontinuousPFun_iff.mp hf) (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc)

/-- Sum `addPFun v f` of lower semicontinuous real partial functions is lower semicontinuous. -/
lemma IsLowerSemicontinuousPFun.add [TopologicalSpace X] {v f : X →. ℝ}
    (hv : IsLowerSemicontinuousPFun v) (hf : IsLowerSemicontinuousPFun f) :
    IsLowerSemicontinuousPFun (addPFun v f) := by
  rw [isLowerSemicontinuousPFun_iff]
  have hv' : LowerSemicontinuous (fun x : ↥(v.Dom ∩ f.Dom) ↦ v.asSubtype ⟨x.1, x.2.1⟩) :=
    (isLowerSemicontinuousPFun_iff.mp hv).comp (continuous_subtype_val.subtype_mk fun x ↦ x.2.1)
  have hf' : LowerSemicontinuous (fun x : ↥(v.Dom ∩ f.Dom) ↦ f.asSubtype ⟨x.1, x.2.2⟩) :=
    (isLowerSemicontinuousPFun_iff.mp hf).comp (continuous_subtype_val.subtype_mk fun x ↦ x.2.2)
  exact hv'.add hf'

end PartialFunctions

section PartialMultiUtility

variable {X : Type*}

/-- Partial weak comparison `u(x) ≤ u(y)` witnessing that `u` is defined at both `x` and `y`. -/
def PFunLeAt (u : X →. ℝ) (x y : X) : Prop :=
  ∃ (hx : x ∈ u.Dom) (hy : y ∈ u.Dom), u.asSubtype ⟨x, hx⟩ ≤ u.asSubtype ⟨y, hy⟩

lemma pFunLeAt_def (u : X →. ℝ) (x y : X) :
    PFunLeAt u x y =
      ∃ (hx : x ∈ u.Dom) (hy : y ∈ u.Dom), u.asSubtype ⟨x, hx⟩ ≤ u.asSubtype ⟨y, hy⟩ := by rfl

@[simp, grind =] lemma pFunLeAt_iff {u : X →. ℝ} {x y : X} :
    PFunLeAt u x y ↔
      ∃ (hx : x ∈ u.Dom) (hy : y ∈ u.Dom), u.asSubtype ⟨x, hx⟩ ≤ u.asSubtype ⟨y, hy⟩ := Iff.rfl

/-- Partial strict comparison `u(x) < u(y)` witnessing that `u` is defined at both `x` and `y`. -/
def PFunLtAt (u : X →. ℝ) (x y : X) : Prop :=
  ∃ (hx : x ∈ u.Dom) (hy : y ∈ u.Dom), u.asSubtype ⟨x, hx⟩ < u.asSubtype ⟨y, hy⟩

lemma pFunLtAt_def (u : X →. ℝ) (x y : X) :
    PFunLtAt u x y =
      ∃ (hx : x ∈ u.Dom) (hy : y ∈ u.Dom), u.asSubtype ⟨x, hx⟩ < u.asSubtype ⟨y, hy⟩ := by rfl

@[simp, grind =] lemma pFunLtAt_iff {u : X →. ℝ} {x y : X} :
    PFunLtAt u x y ↔
      ∃ (hx : x ∈ u.Dom) (hy : y ∈ u.Dom), u.asSubtype ⟨x, hx⟩ < u.asSubtype ⟨y, hy⟩ := Iff.rfl

/-- Partial equality `u(x) = u(y)` witnessing that `u` is defined at both `x` and `y`. -/
def PFunEqAt (u : X →. ℝ) (x y : X) : Prop :=
  ∃ (hx : x ∈ u.Dom) (hy : y ∈ u.Dom), u.asSubtype ⟨x, hx⟩ = u.asSubtype ⟨y, hy⟩

lemma pFunEqAt_def (u : X →. ℝ) (x y : X) :
    PFunEqAt u x y =
      ∃ (hx : x ∈ u.Dom) (hy : y ∈ u.Dom), u.asSubtype ⟨x, hx⟩ = u.asSubtype ⟨y, hy⟩ := by rfl

@[simp, grind =] lemma pFunEqAt_iff {u : X →. ℝ} {x y : X} :
    PFunEqAt u x y ↔
      ∃ (hx : x ∈ u.Dom) (hy : y ∈ u.Dom), u.asSubtype ⟨x, hx⟩ = u.asSubtype ⟨y, hy⟩ := Iff.rfl

/-- A family `U` of real partial functions on `X` is a partial multi-utility representation of a
reflexive binary relation `R` if for all distinct `x ≠ y`, `R x y` holds iff at least one `u ∈ U` is
defined on `(x, y)` with `u(x) ≤ u(y)` and every `v ∈ U` defined on `(x, y)` satisfies
`v(x) ≤ v(y)`. -/
def IsPartialMultiUtilityRep (R : X → X → Prop) (U : Set (X →. ℝ)) : Prop :=
  Std.Refl R ∧
    ∀ ⦃x y : X⦄, x ≠ y →
      (R x y ↔
        (∃ u ∈ U, PFunLeAt u x y) ∧
          (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
            v.asSubtype ⟨x, hx⟩ ≤ v.asSubtype ⟨y, hy⟩))

lemma isPartialMultiUtilityRep_def (R : X → X → Prop) (U : Set (X →. ℝ)) :
    IsPartialMultiUtilityRep R U =
      (Std.Refl R ∧
        ∀ ⦃x y : X⦄, x ≠ y →
          (R x y ↔
            (∃ u ∈ U, PFunLeAt u x y) ∧
              (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
                v.asSubtype ⟨x, hx⟩ ≤ v.asSubtype ⟨y, hy⟩))) := by rfl

@[simp, grind =] lemma isPartialMultiUtilityRep_iff {R : X → X → Prop} {U : Set (X →. ℝ)} :
    IsPartialMultiUtilityRep R U ↔
      Std.Refl R ∧
        ∀ ⦃x y : X⦄, x ≠ y →
          (R x y ↔
            (∃ u ∈ U, PFunLeAt u x y) ∧
              (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
                v.asSubtype ⟨x, hx⟩ ≤ v.asSubtype ⟨y, hy⟩)) := Iff.rfl

/-- All-pairs characterization of `IsPartialMultiUtilityRep` via `x = y ∨ (...)`. -/
lemma IsPartialMultiUtilityRep.rel_iff {R : X → X → Prop} {U : Set (X →. ℝ)}
    (hU : IsPartialMultiUtilityRep R U) {x y : X} :
    R x y ↔
      x = y ∨
        ((∃ u ∈ U, PFunLeAt u x y) ∧
          (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
            v.asSubtype ⟨x, hx⟩ ≤ v.asSubtype ⟨y, hy⟩)) := by
  by_cases hxy : x = y
  · subst hxy
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hU.1.refl x⟩
  · rw [hU.2 hxy]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hxy⟩

/-- Whenever every point of `X` belongs to the domain of some `u ∈ U`, `IsPartialMultiUtilityRep`
coincides with the uniform all-pairs formula without an explicit `x ≠ y` guard. -/
theorem isPartialMultiUtilityRep_iff_forall_of_cover {R : X → X → Prop} {U : Set (X →. ℝ)}
    (hcov : ∀ x : X, ∃ u ∈ U, x ∈ u.Dom) :
    IsPartialMultiUtilityRep R U ↔
      ∀ x y : X,
        R x y ↔
          (∃ u ∈ U, PFunLeAt u x y) ∧
            (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
              v.asSubtype ⟨x, hx⟩ ≤ v.asSubtype ⟨y, hy⟩) := by
  refine ⟨fun hU x y ↦ ?_, fun h ↦ ⟨⟨fun x ↦ ?_⟩, fun x y _ ↦ h x y⟩⟩
  · by_cases hxy : x = y
    · subst hxy
      rcases hcov x with ⟨u, huU, hxu⟩
      exact ⟨fun _ ↦ ⟨⟨u, huU, hxu, hxu, le_rfl⟩, fun _ _ _ _ ↦ le_rfl⟩, fun _ ↦ hU.1.refl x⟩
    · exact hU.2 hxy
  · rcases hcov x with ⟨u, huU, hxu⟩
    exact (h x x).mpr ⟨⟨u, huU, hxu, hxu, le_rfl⟩, fun _ _ _ _ ↦ le_rfl⟩

/-- Strict-part characterization under a partial multi-utility representation: `x ≺ y` iff some
`u ∈ U` satisfies `u(x) < u(y)` and every `v ∈ U` defined on both satisfies `v(x) ≤ v(y)`. -/
theorem IsPartialMultiUtilityRep.strictPart_iff {R : X → X → Prop} {U : Set (X →. ℝ)}
    (hU : IsPartialMultiUtilityRep R U) {x y : X} :
    StrictPart R x y ↔
      (∃ u ∈ U, PFunLtAt u x y) ∧
        (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
          v.asSubtype ⟨x, hx⟩ ≤ v.asSubtype ⟨y, hy⟩) := by
  by_cases hxy : x = y
  · subst hxy
    refine ⟨fun h ↦ False.elim (strictPart_irrefl R x h), fun ⟨⟨u, _, hx, _, hlt⟩, _⟩ ↦ ?_⟩
    exact False.elim (lt_irrefl _ hlt)
  · rw [Order.strictPart_iff, hU.2 hxy, hU.2 (Ne.symm hxy)]
    refine ⟨fun ⟨⟨⟨u₀, hu₀, hx₀, hy₀, hle₀⟩, hall⟩, hnyx⟩ ↦ ⟨?_, hall⟩,
      fun ⟨⟨u, hu, hx, hy, hlt⟩, hall⟩ ↦
        ⟨⟨⟨u, hu, hx, hy, hlt.le⟩, hall⟩, fun ⟨_, hallyx⟩ ↦ hlt.not_ge (hallyx u hu hy hx)⟩⟩
    by_contra hno
    push Not at hno
    refine hnyx ⟨⟨u₀, hu₀, hy₀, hx₀, ?_⟩, fun v hv hyv hxv ↦ ?_⟩
    · exact not_lt.mp fun hlt ↦ hno u₀ hu₀ ⟨hx₀, hy₀, hlt⟩
    · exact not_lt.mp fun hlt ↦ hno v hv ⟨hxv, hyv, hlt⟩

/-- Indifference characterization on distinct pairs under a partial multi-utility representation. -/
theorem IsPartialMultiUtilityRep.antisymmRel_iff_of_ne {R : X → X → Prop} {U : Set (X →. ℝ)}
    (hU : IsPartialMultiUtilityRep R U) {x y : X} (hxy : x ≠ y) :
    AntisymmRel R x y ↔
      (∃ u ∈ U, PFunEqAt u x y) ∧
        (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
          v.asSubtype ⟨x, hx⟩ = v.asSubtype ⟨y, hy⟩) := by
  rw [AntisymmRel, hU.2 hxy, hU.2 hxy.symm]
  refine ⟨fun ⟨⟨⟨u, hu, hx, hy, hle⟩, hall₁⟩, ⟨_, hall₂⟩⟩ ↦
    ⟨⟨u, hu, hx, hy, le_antisymm hle (hall₂ u hu hy hx)⟩,
      fun v hv hxv hyv ↦ le_antisymm (hall₁ v hv hxv hyv) (hall₂ v hv hyv hxv)⟩,
    fun ⟨⟨u, hu, hx, hy, heq⟩, hall⟩ ↦
      ⟨⟨⟨u, hu, hx, hy, heq.le⟩, fun v hv hxv hyv ↦ (hall v hv hxv hyv).le⟩,
        ⟨⟨u, hu, hy, hx, heq.ge⟩, fun v hv hyv hxv ↦ (hall v hv hxv hyv).ge⟩⟩⟩

/-- Incomparability characterization under a partial multi-utility representation: `x ⋈ y` iff
`x ≠ y` and either some `u, v ∈ U` disagree strictly on `(x, y)` or no `v ∈ U` is defined on both
`x` and `y`. -/
theorem IsPartialMultiUtilityRep.incompRel_iff {R : X → X → Prop} {U : Set (X →. ℝ)}
    (hU : IsPartialMultiUtilityRep R U) {x y : X} :
    IncompRel R x y ↔
      x ≠ y ∧
        ((∃ u ∈ U, ∃ v ∈ U, PFunLtAt u x y ∧ PFunLtAt v y x) ∨
          ¬ ∃ v ∈ U, x ∈ v.Dom ∧ y ∈ v.Dom) := by
  have := hU.1
  by_cases hxy : x = y
  · subst hxy
    exact ⟨fun h ↦ False.elim (h.ne rfl), fun ⟨hne, _⟩ ↦ False.elim (hne rfl)⟩
  · rw [IncompRel, hU.2 hxy, hU.2 (Ne.symm hxy)]
    simp only [ne_eq, hxy, not_false_eq_true, true_and]
    by_cases hex : ∃ v ∈ U, x ∈ v.Dom ∧ y ∈ v.Dom
    · simp only [hex, not_true_eq_false, or_false]
      rcases hex with ⟨w, hwU, hxw, hyw⟩
      refine ⟨fun ⟨hn₁, hn₂⟩ ↦ ?_, fun ⟨u, huU, v, hvU, ⟨hxu, hyu, hltu⟩, ⟨hyv, hxv, hltv⟩⟩ ↦ ?_⟩
      · have hex₁ : ∃ v ∈ U, PFunLtAt v y x := by
          by_contra hall
          push Not at hall
          have hall' : ∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
              v.asSubtype ⟨x, hx⟩ ≤ v.asSubtype ⟨y, hy⟩ :=
            fun v hv hx hy ↦ not_lt.mp fun hlt ↦ hall v hv ⟨hy, hx, hlt⟩
          exact hn₁ ⟨⟨w, hwU, hxw, hyw, hall' w hwU hxw hyw⟩, hall'⟩
        have hex₂ : ∃ u ∈ U, PFunLtAt u x y := by
          by_contra hall
          push Not at hall
          have hall' : ∀ v ∈ U, ∀ (hy : y ∈ v.Dom) (hx : x ∈ v.Dom),
              v.asSubtype ⟨y, hy⟩ ≤ v.asSubtype ⟨x, hx⟩ :=
            fun v hv hy hx ↦ not_lt.mp fun hlt ↦ hall v hv ⟨hx, hy, hlt⟩
          exact hn₂ ⟨⟨w, hwU, hyw, hxw, hall' w hwU hyw hxw⟩, hall'⟩
        rcases hex₂ with ⟨u, huU, hu⟩
        rcases hex₁ with ⟨v, hvU, hv⟩
        exact ⟨u, huU, v, hvU, hu, hv⟩
      · exact ⟨fun ⟨_, hall⟩ ↦ hltv.not_ge (hall v hvU hxv hyv),
          fun ⟨_, hall⟩ ↦ hltu.not_ge (hall u huU hyu hxu)⟩
    · simp only [hex, not_false_eq_true, or_true, iff_true]
      exact ⟨fun ⟨⟨u, huU, hxu, hyu, _⟩, _⟩ ↦ hex ⟨u, huU, hxu, hyu⟩,
        fun ⟨⟨u, huU, hyu, hxu, _⟩, _⟩ ↦ hex ⟨u, huU, hxu, hyu⟩⟩

/-- Any point `x` outside the domain of every `u ∈ U` in a partial multi-utility representation is
an isolated point of `R`. -/
theorem IsPartialMultiUtilityRep.isRelIsolated_of_forall_notMem_dom {R : X → X → Prop}
    {U : Set (X →. ℝ)} (hU : IsPartialMultiUtilityRep R U) {x : X}
    (hx : ∀ u ∈ U, x ∉ u.Dom) : IsRelIsolated R x := by
  rw [isRelIsolated_iff]
  intro y hyx
  rw [hU.incompRel_iff]
  exact ⟨hyx.symm, Or.inr fun ⟨v, hvU, hxv, _⟩ ↦ hx v hvU hxv⟩

/-- A family `U` of real partial functions is a partial Richter–Peleg multi-utility representation
of `R` if it is a partial multi-utility representation and every strict comparison `x ≺ y` is
witnessed and preserved strictly (`v(x) < v(y)`) by all `v ∈ U` defined on both `x` and `y`. -/
def IsPartialRichterPelegRep (R : X → X → Prop) (U : Set (X →. ℝ)) : Prop :=
  IsPartialMultiUtilityRep R U ∧
    ∀ ⦃x y : X⦄, StrictPart R x y →
      (∃ u ∈ U, PFunLtAt u x y) ∧
        (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
          v.asSubtype ⟨x, hx⟩ < v.asSubtype ⟨y, hy⟩)

lemma isPartialRichterPelegRep_def (R : X → X → Prop) (U : Set (X →. ℝ)) :
    IsPartialRichterPelegRep R U =
      (IsPartialMultiUtilityRep R U ∧
        ∀ ⦃x y : X⦄, StrictPart R x y →
          (∃ u ∈ U, PFunLtAt u x y) ∧
            (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
              v.asSubtype ⟨x, hx⟩ < v.asSubtype ⟨y, hy⟩)) := by rfl

@[simp, grind =] lemma isPartialRichterPelegRep_iff {R : X → X → Prop} {U : Set (X →. ℝ)} :
    IsPartialRichterPelegRep R U ↔
      IsPartialMultiUtilityRep R U ∧
        ∀ ⦃x y : X⦄, StrictPart R x y →
          (∃ u ∈ U, PFunLtAt u x y) ∧
            (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
              v.asSubtype ⟨x, hx⟩ < v.asSubtype ⟨y, hy⟩) := Iff.rfl

/-- Strict-part biconditional under a partial Richter–Peleg multi-utility representation. -/
theorem IsPartialRichterPelegRep.strictPart_iff {R : X → X → Prop} {U : Set (X →. ℝ)}
    (hRP : IsPartialRichterPelegRep R U) {x y : X} :
    StrictPart R x y ↔
      (∃ u ∈ U, PFunLtAt u x y) ∧
        (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
          v.asSubtype ⟨x, hx⟩ < v.asSubtype ⟨y, hy⟩) :=
  ⟨fun h ↦ hRP.2 h, fun ⟨hex, hall⟩ ↦
    hRP.1.strictPart_iff.mpr ⟨hex, fun v hv hx hy ↦ (hall v hv hx hy).le⟩⟩

/-- A nonempty family of total functions `U₀` is a multi-utility representation of `R` iff its
partial-function lift `PFun.lift '' U₀` is a partial multi-utility representation of `R`. -/
theorem isPartialMultiUtilityRep_lift_iff {R : X → X → Prop} {U₀ : Set (X → ℝ)}
    (hU₀ : U₀.Nonempty) :
    IsPartialMultiUtilityRep R (PFun.lift '' U₀) ↔ IsMultiUtility R U₀ := by
  rcases hU₀ with ⟨u₀, hu₀⟩
  refine ⟨fun hP ↦ IsMultiUtility.of_forall_iff fun x y ↦ ?_,
    fun hM ↦ ⟨⟨fun x ↦ hM.isPreorder.refl x⟩, fun x y _ ↦ ?_⟩⟩
  · by_cases hxy : x = y
    · subst hxy
      exact ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ hP.1.refl x⟩
    · rw [hP.2 hxy]
      refine ⟨fun ⟨_, hall⟩ u hu ↦ hall (PFun.lift u) ⟨u, hu, rfl⟩ trivial trivial, fun hall ↦
        ⟨⟨PFun.lift u₀, ⟨u₀, hu₀, rfl⟩, trivial, trivial, hall u₀ hu₀⟩, ?_⟩⟩
      rintro _ ⟨v, hv, rfl⟩ _ _
      exact hall v hv
  · rw [hM.rel_iff_forall_le]
    refine ⟨fun hall ↦ ⟨⟨PFun.lift u₀, ⟨u₀, hu₀, rfl⟩, trivial, trivial, hall u₀ hu₀⟩, ?_⟩,
      fun ⟨_, hall⟩ u hu ↦ hall (PFun.lift u) ⟨u, hu, rfl⟩ trivial trivial⟩
    rintro _ ⟨v, hv, rfl⟩ _ _
    exact hall v hv

/-- A nonempty family of total functions `U₀` is a Richter–Peleg multi-utility representation of `R`
iff its lift `PFun.lift '' U₀` is a partial Richter–Peleg multi-utility representation of `R`. -/
theorem isPartialRichterPelegRep_lift_iff {R : X → X → Prop} {U₀ : Set (X → ℝ)}
    (hU₀ : U₀.Nonempty) :
    IsPartialRichterPelegRep R (PFun.lift '' U₀) ↔ IsRichterPelegMultiUtility R U₀ := by
  rcases hU₀ with ⟨u₀, hu₀⟩
  rw [isPartialRichterPelegRep_iff, isRichterPelegMultiUtility_iff,
    isPartialMultiUtilityRep_lift_iff ⟨u₀, hu₀⟩]
  refine and_congr_right fun hM ↦ ⟨fun hRP u hu ↦ isRichterPelegUtility_iff.mpr
    ⟨hM.isIsotonic hu,
      fun x y hxy ↦ (hRP (strictPart_iff.mpr hxy)).2 (PFun.lift u) ⟨u, hu, rfl⟩ trivial trivial⟩,
    fun hRP x y hxy ↦
      ⟨⟨PFun.lift u₀, ⟨u₀, hu₀, rfl⟩, trivial, trivial, (hRP u₀ hu₀).lt_of_strict hxy⟩, ?_⟩⟩
  rintro _ ⟨v, hv, rfl⟩ _ _
  exact (hRP v hv).lt_of_strict hxy

/-- Continuous partial multi-utility representation on a topological space `X`. -/
def IsContinuousPartialMultiUtilityRep [TopologicalSpace X] (R : X → X → Prop)
    (U : Set (X →. ℝ)) : Prop :=
  IsPartialMultiUtilityRep R U ∧ ∀ u ∈ U, IsContinuousPFun u

lemma isContinuousPartialMultiUtilityRep_def [TopologicalSpace X] (R : X → X → Prop)
    (U : Set (X →. ℝ)) :
    IsContinuousPartialMultiUtilityRep R U =
      (IsPartialMultiUtilityRep R U ∧ ∀ u ∈ U, IsContinuousPFun u) := by rfl

@[simp, grind =]
lemma isContinuousPartialMultiUtilityRep_iff [TopologicalSpace X] {R : X → X → Prop}
    {U : Set (X →. ℝ)} :
    IsContinuousPartialMultiUtilityRep R U ↔
      IsPartialMultiUtilityRep R U ∧ ∀ u ∈ U, IsContinuousPFun u := Iff.rfl

/-- Continuous partial Richter–Peleg multi-utility representation on a topological space `X`. -/
def IsContinuousPartialRichterPelegRep [TopologicalSpace X] (R : X → X → Prop)
    (U : Set (X →. ℝ)) : Prop :=
  IsPartialRichterPelegRep R U ∧ ∀ u ∈ U, IsContinuousPFun u

lemma isContinuousPartialRichterPelegRep_def [TopologicalSpace X] (R : X → X → Prop)
    (U : Set (X →. ℝ)) :
    IsContinuousPartialRichterPelegRep R U =
      (IsPartialRichterPelegRep R U ∧ ∀ u ∈ U, IsContinuousPFun u) := by rfl

@[simp, grind =]
lemma isContinuousPartialRichterPelegRep_iff [TopologicalSpace X] {R : X → X → Prop}
    {U : Set (X →. ℝ)} :
    IsContinuousPartialRichterPelegRep R U ↔
      IsPartialRichterPelegRep R U ∧ ∀ u ∈ U, IsContinuousPFun u := Iff.rfl

/-- Upper semicontinuous partial multi-utility representation on a topological space `X`. -/
def IsUpperSemicontinuousPartialMultiUtilityRep [TopologicalSpace X] (R : X → X → Prop)
    (U : Set (X →. ℝ)) : Prop :=
  IsPartialMultiUtilityRep R U ∧ ∀ u ∈ U, IsUpperSemicontinuousPFun u

lemma isUpperSemicontinuousPartialMultiUtilityRep_def [TopologicalSpace X] (R : X → X → Prop)
    (U : Set (X →. ℝ)) :
    IsUpperSemicontinuousPartialMultiUtilityRep R U =
      (IsPartialMultiUtilityRep R U ∧ ∀ u ∈ U, IsUpperSemicontinuousPFun u) := by rfl

@[simp, grind =]
lemma isUpperSemicontinuousPartialMultiUtilityRep_iff [TopologicalSpace X] {R : X → X → Prop}
    {U : Set (X →. ℝ)} :
    IsUpperSemicontinuousPartialMultiUtilityRep R U ↔
      IsPartialMultiUtilityRep R U ∧ ∀ u ∈ U, IsUpperSemicontinuousPFun u := Iff.rfl

/-- Lower semicontinuous partial multi-utility representation on a topological space `X`. -/
def IsLowerSemicontinuousPartialMultiUtilityRep [TopologicalSpace X] (R : X → X → Prop)
    (U : Set (X →. ℝ)) : Prop :=
  IsPartialMultiUtilityRep R U ∧ ∀ u ∈ U, IsLowerSemicontinuousPFun u

lemma isLowerSemicontinuousPartialMultiUtilityRep_def [TopologicalSpace X] (R : X → X → Prop)
    (U : Set (X →. ℝ)) :
    IsLowerSemicontinuousPartialMultiUtilityRep R U =
      (IsPartialMultiUtilityRep R U ∧ ∀ u ∈ U, IsLowerSemicontinuousPFun u) := by rfl

@[simp, grind =]
lemma isLowerSemicontinuousPartialMultiUtilityRep_iff [TopologicalSpace X] {R : X → X → Prop}
    {U : Set (X →. ℝ)} :
    IsLowerSemicontinuousPartialMultiUtilityRep R U ↔
      IsPartialMultiUtilityRep R U ∧ ∀ u ∈ U, IsLowerSemicontinuousPFun u := Iff.rfl

/-- Upper semicontinuous partial Richter–Peleg multi-utility representation on `X`. -/
def IsUpperSemicontinuousPartialRichterPelegRep [TopologicalSpace X] (R : X → X → Prop)
    (U : Set (X →. ℝ)) : Prop :=
  IsPartialRichterPelegRep R U ∧ ∀ u ∈ U, IsUpperSemicontinuousPFun u

lemma isUpperSemicontinuousPartialRichterPelegRep_def [TopologicalSpace X] (R : X → X → Prop)
    (U : Set (X →. ℝ)) :
    IsUpperSemicontinuousPartialRichterPelegRep R U =
      (IsPartialRichterPelegRep R U ∧ ∀ u ∈ U, IsUpperSemicontinuousPFun u) := by rfl

@[simp, grind =]
lemma isUpperSemicontinuousPartialRichterPelegRep_iff [TopologicalSpace X] {R : X → X → Prop}
    {U : Set (X →. ℝ)} :
    IsUpperSemicontinuousPartialRichterPelegRep R U ↔
      IsPartialRichterPelegRep R U ∧ ∀ u ∈ U, IsUpperSemicontinuousPFun u := Iff.rfl

/-- Lower semicontinuous partial Richter–Peleg multi-utility representation on `X`. -/
def IsLowerSemicontinuousPartialRichterPelegRep [TopologicalSpace X] (R : X → X → Prop)
    (U : Set (X →. ℝ)) : Prop :=
  IsPartialRichterPelegRep R U ∧ ∀ u ∈ U, IsLowerSemicontinuousPFun u

lemma isLowerSemicontinuousPartialRichterPelegRep_def [TopologicalSpace X] (R : X → X → Prop)
    (U : Set (X →. ℝ)) :
    IsLowerSemicontinuousPartialRichterPelegRep R U =
      (IsPartialRichterPelegRep R U ∧ ∀ u ∈ U, IsLowerSemicontinuousPFun u) := by rfl

@[simp, grind =]
lemma isLowerSemicontinuousPartialRichterPelegRep_iff [TopologicalSpace X] {R : X → X → Prop}
    {U : Set (X →. ℝ)} :
    IsLowerSemicontinuousPartialRichterPelegRep R U ↔
      IsPartialRichterPelegRep R U ∧ ∀ u ∈ U, IsLowerSemicontinuousPFun u := Iff.rfl

/-- Every continuous partial multi-utility representation is upper semicontinuous. -/
lemma IsContinuousPartialMultiUtilityRep.isUpperSemicontinuous [TopologicalSpace X]
    {R : X → X → Prop} {U : Set (X →. ℝ)}
    (h : IsContinuousPartialMultiUtilityRep R U) :
    IsUpperSemicontinuousPartialMultiUtilityRep R U :=
  ⟨h.1, fun u hu ↦ (h.2 u hu).isUpperSemicontinuousPFun⟩

/-- Every continuous partial multi-utility representation is lower semicontinuous. -/
lemma IsContinuousPartialMultiUtilityRep.isLowerSemicontinuous [TopologicalSpace X]
    {R : X → X → Prop} {U : Set (X →. ℝ)}
    (h : IsContinuousPartialMultiUtilityRep R U) :
    IsLowerSemicontinuousPartialMultiUtilityRep R U :=
  ⟨h.1, fun u hu ↦ (h.2 u hu).isLowerSemicontinuousPFun⟩

/-- Every continuous partial Richter–Peleg representation is upper semicontinuous. -/
lemma IsContinuousPartialRichterPelegRep.isUpperSemicontinuous [TopologicalSpace X]
    {R : X → X → Prop} {U : Set (X →. ℝ)}
    (h : IsContinuousPartialRichterPelegRep R U) :
    IsUpperSemicontinuousPartialRichterPelegRep R U :=
  ⟨h.1, fun u hu ↦ (h.2 u hu).isUpperSemicontinuousPFun⟩

/-- Every continuous partial Richter–Peleg representation is lower semicontinuous. -/
lemma IsContinuousPartialRichterPelegRep.isLowerSemicontinuous [TopologicalSpace X]
    {R : X → X → Prop} {U : Set (X →. ℝ)}
    (h : IsContinuousPartialRichterPelegRep R U) :
    IsLowerSemicontinuousPartialRichterPelegRep R U :=
  ⟨h.1, fun u hu ↦ (h.2 u hu).isLowerSemicontinuousPFun⟩

end PartialMultiUtility

section FinitePosetsAndPartialSS

/-- A labeling of a finite partially ordered set `X` into `Fin (Fintype.card X)` strictly preserves
the strict partial order (`x < y → u x < u y`). -/
def IsPosetLabeling {X : Type*} [PartialOrder X] [Fintype X]
    (u : X → Fin (Fintype.card X)) : Prop :=
  StrictMono u

lemma isPosetLabeling_def {X : Type*} [PartialOrder X] [Fintype X]
    (u : X → Fin (Fintype.card X)) : IsPosetLabeling u = StrictMono u := by rfl

@[simp, grind =] lemma isPosetLabeling_iff {X : Type*} [PartialOrder X] [Fintype X]
    {u : X → Fin (Fintype.card X)} :
    IsPosetLabeling u ↔ ∀ ⦃x y : X⦄, x < y → u x < u y := Iff.rfl

/-- A bijective labeling of a finite poset `X` is a bijection `X → Fin (Fintype.card X)` strictly
preserving `<` (i.e., the inverse of a linear extension `Fin (Fintype.card X) ≃ X`). -/
def IsBijectiveLabeling {X : Type*} [PartialOrder X] [Fintype X]
    (u : X → Fin (Fintype.card X)) : Prop :=
  Function.Bijective u ∧ IsPosetLabeling u

lemma isBijectiveLabeling_def {X : Type*} [PartialOrder X] [Fintype X]
    (u : X → Fin (Fintype.card X)) :
    IsBijectiveLabeling u = (Function.Bijective u ∧ IsPosetLabeling u) := by rfl

@[simp, grind =] lemma isBijectiveLabeling_iff {X : Type*} [PartialOrder X] [Fintype X]
    {u : X → Fin (Fintype.card X)} :
    IsBijectiveLabeling u ↔ Function.Bijective u ∧ IsPosetLabeling u := Iff.rfl

/-- The random structure of a finite poset `X`, consisting of all bijective linear-extension
labelings `u : X → Fin (Fintype.card X)`. -/
def randomStructure (X : Type*) [PartialOrder X] [Fintype X] :
    Set (X → Fin (Fintype.card X)) :=
  {u | IsBijectiveLabeling u}

lemma randomStructure_def (X : Type*) [PartialOrder X] [Fintype X] :
    randomStructure X = {u | IsBijectiveLabeling u} := by rfl

@[simp, grind =] lemma mem_randomStructure_iff {X : Type*} [PartialOrder X] [Fintype X]
    {u : X → Fin (Fintype.card X)} :
    u ∈ randomStructure X ↔ IsBijectiveLabeling u := Iff.rfl

/-- Partial Scott–Suppes representation of a binary relation `R` on `X` by a family `U` of real
partial functions with unit threshold `1`. -/
def IsPartialSSRep {X : Type*} (R : X → X → Prop) (U : Set (X →. ℝ)) : Prop :=
  (∀ x y : X, R x y ↔
    (∃ u ∈ U, ∃ (hx : x ∈ u.Dom) (hy : y ∈ u.Dom), u.asSubtype ⟨x, hx⟩ ≤ u.asSubtype ⟨y, hy⟩ + 1) ∧
    (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom), v.asSubtype ⟨x, hx⟩ ≤ v.asSubtype ⟨y, hy⟩ + 1)) ∧
  (∀ x y : X, StrictPart R x y ↔
    (∃ u ∈ U, ∃ (hx : x ∈ u.Dom) (hy : y ∈ u.Dom), u.asSubtype ⟨x, hx⟩ + 1 < u.asSubtype ⟨y, hy⟩) ∧
    (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom), v.asSubtype ⟨x, hx⟩ ≤ v.asSubtype ⟨y, hy⟩ + 1))

lemma isPartialSSRep_def {X : Type*} (R : X → X → Prop) (U : Set (X →. ℝ)) :
    IsPartialSSRep R U =
      ((∀ x y : X, R x y ↔
        (∃ u ∈ U, ∃ (hx : x ∈ u.Dom) (hy : y ∈ u.Dom),
          u.asSubtype ⟨x, hx⟩ ≤ u.asSubtype ⟨y, hy⟩ + 1) ∧
        (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
          v.asSubtype ⟨x, hx⟩ ≤ v.asSubtype ⟨y, hy⟩ + 1)) ∧
      (∀ x y : X, StrictPart R x y ↔
        (∃ u ∈ U, ∃ (hx : x ∈ u.Dom) (hy : y ∈ u.Dom),
          u.asSubtype ⟨x, hx⟩ + 1 < u.asSubtype ⟨y, hy⟩) ∧
        (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
          v.asSubtype ⟨x, hx⟩ ≤ v.asSubtype ⟨y, hy⟩ + 1))) := by rfl

@[simp, grind =] lemma isPartialSSRep_iff {X : Type*} {R : X → X → Prop} {U : Set (X →. ℝ)} :
    IsPartialSSRep R U ↔
      (∀ x y : X, R x y ↔
        (∃ u ∈ U, ∃ (hx : x ∈ u.Dom) (hy : y ∈ u.Dom),
          u.asSubtype ⟨x, hx⟩ ≤ u.asSubtype ⟨y, hy⟩ + 1) ∧
        (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
          v.asSubtype ⟨x, hx⟩ ≤ v.asSubtype ⟨y, hy⟩ + 1)) ∧
      (∀ x y : X, StrictPart R x y ↔
        (∃ u ∈ U, ∃ (hx : x ∈ u.Dom) (hy : y ∈ u.Dom),
          u.asSubtype ⟨x, hx⟩ + 1 < u.asSubtype ⟨y, hy⟩) ∧
        (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
          v.asSubtype ⟨x, hx⟩ ≤ v.asSubtype ⟨y, hy⟩ + 1)) := Iff.rfl

/-- Partial Richter–Peleg Scott–Suppes (RPSS) representation of a binary relation `R` on `X` by a
family `U` of real partial functions with unit threshold `1`. -/
def IsPartialRPSSRep {X : Type*} (R : X → X → Prop) (U : Set (X →. ℝ)) : Prop :=
  (∀ x y : X, R x y ↔
    (∃ u ∈ U, ∃ (hx : x ∈ u.Dom) (hy : y ∈ u.Dom), u.asSubtype ⟨x, hx⟩ ≤ u.asSubtype ⟨y, hy⟩ + 1) ∧
    (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom), v.asSubtype ⟨x, hx⟩ ≤ v.asSubtype ⟨y, hy⟩ + 1)) ∧
  (∀ x y : X, StrictPart R x y ↔
    (∃ u ∈ U, ∃ (hx : x ∈ u.Dom) (hy : y ∈ u.Dom), u.asSubtype ⟨x, hx⟩ + 1 < u.asSubtype ⟨y, hy⟩) ∧
    (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom), v.asSubtype ⟨x, hx⟩ + 1 < v.asSubtype ⟨y, hy⟩))

lemma isPartialRPSSRep_def {X : Type*} (R : X → X → Prop) (U : Set (X →. ℝ)) :
    IsPartialRPSSRep R U =
      ((∀ x y : X, R x y ↔
        (∃ u ∈ U, ∃ (hx : x ∈ u.Dom) (hy : y ∈ u.Dom),
          u.asSubtype ⟨x, hx⟩ ≤ u.asSubtype ⟨y, hy⟩ + 1) ∧
        (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
          v.asSubtype ⟨x, hx⟩ ≤ v.asSubtype ⟨y, hy⟩ + 1)) ∧
      (∀ x y : X, StrictPart R x y ↔
        (∃ u ∈ U, ∃ (hx : x ∈ u.Dom) (hy : y ∈ u.Dom),
          u.asSubtype ⟨x, hx⟩ + 1 < u.asSubtype ⟨y, hy⟩) ∧
        (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
          v.asSubtype ⟨x, hx⟩ + 1 < v.asSubtype ⟨y, hy⟩))) := by rfl

@[simp, grind =] lemma isPartialRPSSRep_iff {X : Type*} {R : X → X → Prop} {U : Set (X →. ℝ)} :
    IsPartialRPSSRep R U ↔
      (∀ x y : X, R x y ↔
        (∃ u ∈ U, ∃ (hx : x ∈ u.Dom) (hy : y ∈ u.Dom),
          u.asSubtype ⟨x, hx⟩ ≤ u.asSubtype ⟨y, hy⟩ + 1) ∧
        (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
          v.asSubtype ⟨x, hx⟩ ≤ v.asSubtype ⟨y, hy⟩ + 1)) ∧
      (∀ x y : X, StrictPart R x y ↔
        (∃ u ∈ U, ∃ (hx : x ∈ u.Dom) (hy : y ∈ u.Dom),
          u.asSubtype ⟨x, hx⟩ + 1 < u.asSubtype ⟨y, hy⟩) ∧
        (∀ v ∈ U, ∀ (hx : x ∈ v.Dom) (hy : y ∈ v.Dom),
          v.asSubtype ⟨x, hx⟩ + 1 < v.asSubtype ⟨y, hy⟩)) := Iff.rfl

/-- Every partial RPSS-representation of a binary relation is also a partial SS-representation. -/
theorem IsPartialRPSSRep.isPartialSSRep {X : Type*} {R : X → X → Prop}
    {U : Set (X →. ℝ)} (hRP : IsPartialRPSSRep R U) : IsPartialSSRep R U := by
  refine ⟨hRP.1, fun x y ↦ ⟨fun hxy ↦ ?_, fun ⟨⟨u, huU, hx, hy, hlt⟩, hall⟩ ↦ ?_⟩⟩
  · rcases (hRP.2 x y).mp hxy with ⟨hex, hall⟩
    exact ⟨hex, fun v hv hx hy ↦ by linarith [hall v hv hx hy]⟩
  · refine Order.strictPart_iff.mpr ⟨(hRP.1 x y).mpr ⟨⟨u, huU, hx, hy, by linarith⟩, hall⟩, ?_⟩
    intro hyx
    have hle := ((hRP.1 y x).mp hyx).2 u huU hy hx
    linarith

/-- Continuous partial Scott–Suppes representation on a topological space `X`. -/
def IsContinuousPartialSSRep {X : Type*} [TopologicalSpace X] (R : X → X → Prop)
    (U : Set (X →. ℝ)) : Prop :=
  IsPartialSSRep R U ∧ ∀ u ∈ U, IsContinuousPFun u

lemma isContinuousPartialSSRep_def {X : Type*} [TopologicalSpace X] (R : X → X → Prop)
    (U : Set (X →. ℝ)) :
    IsContinuousPartialSSRep R U = (IsPartialSSRep R U ∧ ∀ u ∈ U, IsContinuousPFun u) := by rfl

@[simp, grind =]
lemma isContinuousPartialSSRep_iff {X : Type*} [TopologicalSpace X] {R : X → X → Prop}
    {U : Set (X →. ℝ)} :
    IsContinuousPartialSSRep R U ↔ IsPartialSSRep R U ∧ ∀ u ∈ U, IsContinuousPFun u := Iff.rfl

/-- Continuous partial Richter–Peleg Scott–Suppes representation on a topological space `X`. -/
def IsContinuousPartialRPSSRep {X : Type*} [TopologicalSpace X] (R : X → X → Prop)
    (U : Set (X →. ℝ)) : Prop :=
  IsPartialRPSSRep R U ∧ ∀ u ∈ U, IsContinuousPFun u

lemma isContinuousPartialRPSSRep_def {X : Type*} [TopologicalSpace X] (R : X → X → Prop)
    (U : Set (X →. ℝ)) :
    IsContinuousPartialRPSSRep R U = (IsPartialRPSSRep R U ∧ ∀ u ∈ U, IsContinuousPFun u) := by rfl

@[simp, grind =]
lemma isContinuousPartialRPSSRep_iff {X : Type*} [TopologicalSpace X] {R : X → X → Prop}
    {U : Set (X →. ℝ)} :
    IsContinuousPartialRPSSRep R U ↔ IsPartialRPSSRep R U ∧ ∀ u ∈ U, IsContinuousPFun u := Iff.rfl

/-- Every continuous partial RPSS-representation is a continuous partial SS-representation. -/
theorem IsContinuousPartialRPSSRep.isContinuousPartialSSRep {X : Type*} [TopologicalSpace X]
    {R : X → X → Prop} {U : Set (X →. ℝ)} (hRP : IsContinuousPartialRPSSRep R U) :
    IsContinuousPartialSSRep R U :=
  ⟨hRP.1.isPartialSSRep, hRP.2⟩

end FinitePosetsAndPartialSS

end Papers.arxiv_2401_13383
