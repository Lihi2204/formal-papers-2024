module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ghrist, Julian Gould, Miguel Lopez,
   "Lattice-Valued Bottleneck Duality", arXiv:2410.00315, https://arxiv.org/abs/2410.00315.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.PartialOrder.SeriesParallel.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Logic.Relation
public import Mathlib.Order.Antichain
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
import PaperLib.Order.UpperLower.Antichain
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Staged Assembly Poset, Survival Function Lattice, and Organizational Poset

Application carriers and concrete organizational poset computations for
*Lattice-Valued Bottleneck Duality* (`arXiv:2410.00315` by Robert Ghrist, Julian Gould, and
Miguel Lopez), developed under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_00315.AssemblyItem`, `Papers.arxiv_2410_00315.AssemblyStepRel`,
  `Papers.arxiv_2410_00315.assemblyPartialOrder`: staged $N$-step assembly poset ordered by the
  reflexive transitive closure of adjacent-stage availability.
* `Papers.arxiv_2410_00315.SurvivalFunction`: antitone, left-continuous survival functions
  `ℝ≥0 → [0, 1]` with `f 0 = 1` and `f t → 0` as `t → ∞`, equipped with pointwise
  `DistribLattice` structure and the infinite rational family `rationalSurvival`.
* `Papers.arxiv_2410_00315.OrgRole`, `Papers.arxiv_2410_00315.Competency`,
  `Papers.arxiv_2410_00315.orgCompetency`: the 9-role organizational poset and 9-competency
  table, exact classification of its 5 maximal chains, witness `¬ Order.IsNFree OrgRole`, and
  direct verification that both chain-union-of-intersections and antichain-intersection-of-unions
  equal `{Competency.EM}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.00315`):
* Section 4.2.1: `AssemblyItem`, `AssemblyStepRel`,
  `assemblyPartialOrder`, `SurvivalFunction`, `SurvivalFunction.instDistribLattice`,
  `rationalSurvival`.
* Section 4.2.2: `OrgRole`, `Competency`,
  `orgCompetency`, `orgChain₁`–`orgChain₅`, `isMaxChain_orgRole_iff`, `iInter_orgChain₁`–`₅`,
  `iUnion_maxChain_orgCompetency`, `not_isNFree_orgRole`, `iInter_maxAntichain_orgCompetency`,
  `orgCompetency_chain_eq_antichain`.

## Formalization Notes

* `not_isNFree_orgRole` establishes that the 9-role organizational poset of
  `\label{ex:competencies}` contains an induced 4-element $N$-poset (`{QA, SD, PM, CTO}`), so its
  duality equality does not follow from universal `\label{thm:LVD}` on arbitrary weight
  functions, though it holds directly for the specific competency table `orgCompetency`
  (`orgCompetency_chain_eq_antichain`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_00315

open PaperLib
open scoped NNReal Topology

/-! ### Staged assembly poset -/

/-- An item `(n, x)` in an `N`-stage assembly process, pairing a stage index `n : Fin N`
with a stage-`n` resource option `x : S n`. -/
abbrev AssemblyItem {N : ℕ} (S : Fin N → Type*) : Type _ := Σ n : Fin N, S n

/-- Adjacent-stage availability relation `x ⪯ y` on `AssemblyItem S`: `y` belongs to the stage
immediately following `x`, and `avail` permits choosing `y.2` after `x.2`. -/
def AssemblyStepRel {N : ℕ} {S : Fin N → Type*}
    (avail : ∀ (m n : Fin N), m.1 + 1 = n.1 → S m → S n → Prop)
    (x y : AssemblyItem S) : Prop :=
  ∃ h : x.1.1 + 1 = y.1.1, avail x.1 y.1 h x.2 y.2

lemma assemblyStepRel_def {N : ℕ} {S : Fin N → Type*}
    (avail : ∀ (m n : Fin N), m.1 + 1 = n.1 → S m → S n → Prop) :
    AssemblyStepRel avail = fun x y ↦ ∃ h : x.1.1 + 1 = y.1.1, avail x.1 y.1 h x.2 y.2 := by
  rfl

@[simp] theorem assemblyStepRel_iff {N : ℕ} {S : Fin N → Type*}
    {avail : ∀ (m n : Fin N), m.1 + 1 = n.1 → S m → S n → Prop}
    {x y : AssemblyItem S} :
    AssemblyStepRel avail x y ↔ ∃ h : x.1.1 + 1 = y.1.1, avail x.1 y.1 h x.2 y.2 := by
  rfl

/-- Every nonempty chain of adjacent-stage steps strictly increases the stage index. -/
theorem stage_lt_of_transGen {N : ℕ} {S : Fin N → Type*}
    {avail : ∀ (m n : Fin N), m.1 + 1 = n.1 → S m → S n → Prop}
    {x y : AssemblyItem S} (h : Relation.TransGen (AssemblyStepRel avail) x y) :
    x.1.1 < y.1.1 := by
  induction h with
  | single hstep => obtain ⟨h, _⟩ := hstep; omega
  | tail _ hstep ih => obtain ⟨h, _⟩ := hstep; omega

/-- The reflexive transitive closure of `AssemblyStepRel avail` is weakly monotone in stage. -/
theorem stage_le_of_reflTransGen {N : ℕ} {S : Fin N → Type*}
    {avail : ∀ (m n : Fin N), m.1 + 1 = n.1 → S m → S n → Prop}
    {x y : AssemblyItem S} (h : Relation.ReflTransGen (AssemblyStepRel avail) x y) :
    x.1 ≤ y.1 := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with rfl | ht
  · exact le_rfl
  · exact Fin.le_def.mpr (le_of_lt (stage_lt_of_transGen ht))

/-- Items in the same stage are comparable under `ReflTransGen (AssemblyStepRel avail)` only if
they are equal. -/
theorem eq_of_reflTransGen_of_stage_eq {N : ℕ} {S : Fin N → Type*}
    {avail : ∀ (m n : Fin N), m.1 + 1 = n.1 → S m → S n → Prop}
    {x y : AssemblyItem S} (h : Relation.ReflTransGen (AssemblyStepRel avail) x y)
    (hstage : x.1 = y.1) : x = y := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with rfl | ht
  · rfl
  · exfalso
    have hlt := stage_lt_of_transGen ht
    omega

/-- The partial order on staged assembly items `AssemblyItem S` defined by the reflexive transitive
closure of the adjacent-stage availability relation `AssemblyStepRel avail`. -/
@[instance_reducible]
def assemblyPartialOrder {N : ℕ} {S : Fin N → Type*}
    (avail : ∀ (m n : Fin N), m.1 + 1 = n.1 → S m → S n → Prop) :
    PartialOrder (AssemblyItem S) where
  le := Relation.ReflTransGen (AssemblyStepRel avail)
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm x y hxy hyx := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hxy with rfl | htxy
    · rfl
    · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hyx with rfl | htyx
      · rfl
      · exfalso
        have h1 := stage_lt_of_transGen htxy
        have h2 := stage_lt_of_transGen htyx
        omega

lemma assemblyPartialOrder_le_iff {N : ℕ} {S : Fin N → Type*}
    (avail : ∀ (m n : Fin N), m.1 + 1 = n.1 → S m → S n → Prop)
    (x y : AssemblyItem S) :
    @LE.le _ (assemblyPartialOrder avail).toLE x y ↔
      Relation.ReflTransGen (AssemblyStepRel avail) x y := by
  rfl

/-! ### Distributive lattice of survival functions -/

/-- A survival function `f : ℝ≥0 → [0, 1]` that is weakly monotone decreasing, left-continuous on
`ℝ≥0`, takes value `1` at `0`, and tends to `0` as `t → ∞`. -/
structure SurvivalFunction where
  /-- Underlying `[0, 1]`-valued survival probability function on `ℝ≥0`. -/
  toFun : ℝ≥0 → Set.Icc (0 : ℝ) 1
  /-- Weak monotonicity decreasing in time. -/
  antitone : Antitone toFun
  /-- Left-continuity at every nonnegative time `t`. -/
  left_continuous :
    ∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 ↦ (toFun s : ℝ)) (Set.Iio t) t
  /-- Initial survival probability `f(0) = 1`. -/
  map_zero : toFun 0 = ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  /-- Eventual failure `lim_{t → ∞} f(t) = 0`. -/
  tendsto_atTop : Filter.Tendsto (fun t : ℝ≥0 ↦ (toFun t : ℝ)) Filter.atTop (𝓝 0)

namespace SurvivalFunction

instance instFunLike : FunLike SurvivalFunction ℝ≥0 (Set.Icc (0 : ℝ) 1) where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem coe_mk (toFun : ℝ≥0 → Set.Icc (0 : ℝ) 1) (hant hlc h0 hlim) :
    ((⟨toFun, hant, hlc, h0, hlim⟩ : SurvivalFunction) : ℝ≥0 → Set.Icc (0 : ℝ) 1) = toFun := by
  rfl

@[simp] theorem toFun_eq_coe (f : SurvivalFunction) : f.toFun = f := by rfl

@[ext] theorem ext {f g : SurvivalFunction} (h : ∀ t : ℝ≥0, f t = g t) : f = g :=
  DFunLike.ext f g h

@[simp] theorem apply_zero (f : SurvivalFunction) :
    f 0 = ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ :=
  f.map_zero

theorem coe_apply_zero (f : SurvivalFunction) : (f 0 : ℝ) = 1 :=
  congrArg Subtype.val f.map_zero

/-- Every survival function value is nonnegative. -/
theorem apply_nonneg (f : SurvivalFunction) (t : ℝ≥0) : 0 ≤ (f t : ℝ) :=
  (f t).2.1

/-- Every survival function value is at most `1`. -/
theorem apply_le_one (f : SurvivalFunction) (t : ℝ≥0) : (f t : ℝ) ≤ 1 :=
  (f t).2.2

/-- The real-valued coercion of a survival function is antitone. -/
theorem coe_antitone (f : SurvivalFunction) : Antitone (fun t : ℝ≥0 ↦ (f t : ℝ)) :=
  fun _ _ h ↦ f.antitone h

/-- Pointwise distributive lattice structure on survival functions with `f ≤ g` iff
`∀ t, f t ≤ g t`, join `(f ⊔ g) t = max (f t) (g t)`, and meet `(f ⊓ g) t = min (f t) (g t)`. -/
instance instDistribLattice : DistribLattice SurvivalFunction where
  le f g := ∀ t : ℝ≥0, f t ≤ g t
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ t := (h₁ t).trans (h₂ t)
  le_antisymm _ _ h₁ h₂ := ext fun t ↦ le_antisymm (h₁ t) (h₂ t)
  sup f g :=
    { toFun := fun t ↦ max (f t) (g t)
      antitone := fun _ _ h ↦ max_le_max (f.antitone h) (g.antitone h)
      left_continuous := fun t ↦ by
        exact ContinuousWithinAt.sup (f.left_continuous t) (g.left_continuous t)
      map_zero := by simp
      tendsto_atTop := by
        simpa [sup_idem] using f.tendsto_atTop.sup_nhds g.tendsto_atTop }
  le_sup_left _ _ _ := le_max_left _ _
  le_sup_right _ _ _ := le_max_right _ _
  sup_le _ _ _ hf hg t := max_le (hf t) (hg t)
  inf f g :=
    { toFun := fun t ↦ min (f t) (g t)
      antitone := fun _ _ h ↦ min_le_min (f.antitone h) (g.antitone h)
      left_continuous := fun t ↦ by
        exact ContinuousWithinAt.inf (f.left_continuous t) (g.left_continuous t)
      map_zero := by simp
      tendsto_atTop := by
        simpa [inf_idem] using f.tendsto_atTop.inf_nhds g.tendsto_atTop }
  inf_le_left _ _ _ := min_le_left _ _
  inf_le_right _ _ _ := min_le_right _ _
  le_inf _ _ _ hf hg t := le_min (hf t) (hg t)
  le_sup_inf f g h t := le_sup_inf (x := f t) (y := g t) (z := h t)

@[simp] theorem le_iff {f g : SurvivalFunction} : f ≤ g ↔ ∀ t : ℝ≥0, f t ≤ g t := by
  rfl

theorem coe_le_iff {f g : SurvivalFunction} : f ≤ g ↔ ∀ t : ℝ≥0, (f t : ℝ) ≤ (g t : ℝ) := by
  rfl

@[simp] theorem sup_apply (f g : SurvivalFunction) (t : ℝ≥0) : (f ⊔ g) t = max (f t) (g t) := by
  rfl

@[simp] theorem inf_apply (f g : SurvivalFunction) (t : ℝ≥0) : (f ⊓ g) t = min (f t) (g t) := by
  rfl

theorem coe_sup_apply (f g : SurvivalFunction) (t : ℝ≥0) :
    ((f ⊔ g) t : ℝ) = max (f t : ℝ) (g t : ℝ) := by
  rfl

theorem coe_inf_apply (f g : SurvivalFunction) (t : ℝ≥0) :
    ((f ⊓ g) t : ℝ) = min (f t : ℝ) (g t : ℝ) := by
  rfl

end SurvivalFunction

/-- Explicit rational survival function `t ↦ 1 / (1 + r * t)` for a positive rate `r : ℝ≥0`. -/
noncomputable def rationalSurvival {r : ℝ≥0} (hr : 0 < r) : SurvivalFunction where
  toFun t :=
    ⟨1 / (1 + (r : ℝ) * (t : ℝ)), by
      constructor
      · positivity
      · exact div_le_one_of_le₀ (by linarith [mul_nonneg r.coe_nonneg t.coe_nonneg])
          (by positivity)⟩
  antitone s t hst := by
    change 1 / (1 + (r : ℝ) * (t : ℝ)) ≤ 1 / (1 + (r : ℝ) * (s : ℝ))
    exact one_div_le_one_div_of_le (by positivity)
      (by linarith [mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hst) r.coe_nonneg])
  left_continuous t := by
    have hcont : Continuous (fun s : ℝ≥0 ↦ 1 / (1 + (r : ℝ) * (s : ℝ))) :=
      continuous_const.div
        (continuous_const.add (continuous_const.mul NNReal.continuous_coe))
        (fun s ↦ ne_of_gt (by positivity))
    exact hcont.continuousAt.continuousWithinAt
  map_zero := by
    ext
    simp
  tendsto_atTop := by
    have hr' : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
    have h1 : Filter.Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) Filter.atTop Filter.atTop :=
      NNReal.tendsto_coe_atTop.mpr Filter.tendsto_id
    have h2 : Filter.Tendsto (fun t : ℝ≥0 ↦ (r : ℝ) * (t : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hr' h1
    have h3 : Filter.Tendsto (fun t : ℝ≥0 ↦ 1 + (r : ℝ) * (t : ℝ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop 1 h2
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h3

lemma rationalSurvival_def {r : ℝ≥0} (hr : 0 < r) (t : ℝ≥0) :
    (rationalSurvival hr t : ℝ) = 1 / (1 + (r : ℝ) * (t : ℝ)) := by
  rfl

@[simp] theorem coe_rationalSurvival_apply {r : ℝ≥0} (hr : 0 < r) (t : ℝ≥0) :
    (rationalSurvival hr t : ℝ) = 1 / (1 + (r : ℝ) * (t : ℝ)) := by
  rfl

/-- Distinct positive rates yield distinct rational survival functions. -/
theorem rationalSurvival_injective {r₁ r₂ : ℝ≥0} (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (heq : rationalSurvival h₁ = rationalSurvival h₂) : r₁ = r₂ := by
  have hval : (rationalSurvival h₁ 1 : ℝ) = (rationalSurvival h₂ 1 : ℝ) :=
    congrArg (fun f : SurvivalFunction ↦ (f 1 : ℝ)) heq
  simp only [coe_rationalSurvival_apply, NNReal.coe_one, mul_one, one_div, inv_inj] at hval
  exact NNReal.coe_injective (by linarith)

/-- Larger decay rates yield strictly less reliable rational survival functions. -/
theorem rationalSurvival_lt_of_lt {r₁ r₂ : ℝ≥0} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hlt : r₁ < r₂) :
    rationalSurvival h₂ < rationalSurvival h₁ := by
  refine lt_of_le_of_ne ?_ ?_
  · intro t
    change 1 / (1 + (r₂ : ℝ) * (t : ℝ)) ≤ 1 / (1 + (r₁ : ℝ) * (t : ℝ))
    exact one_div_le_one_div_of_le (by positivity)
      (by linarith [mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_of_lt hlt)) t.coe_nonneg])
  · intro heq
    exact ne_of_lt hlt (rationalSurvival_injective h₂ h₁ heq).symm

instance instNontrivialSurvivalFunction : Nontrivial SurvivalFunction :=
  ⟨⟨rationalSurvival (one_pos : (0 : ℝ≥0) < 1), rationalSurvival (two_pos : (0 : ℝ≥0) < 2),
    fun h ↦ by
      have h12 : (1 : ℝ≥0) = 2 := rationalSurvival_injective one_pos two_pos h
      norm_num at h12⟩⟩

/-! ### Organizational poset and competency table -/

/-- The nine job roles in the software-company organizational poset. -/
inductive OrgRole : Type
  | CEO | CTO | COO | PM | SD | JD | HR | QA | MS
  deriving DecidableEq, Repr

namespace OrgRole

instance instFintype : Fintype OrgRole where
  elems := {.CEO, .CTO, .COO, .PM, .SD, .JD, .HR, .QA, .MS}
  complete x := by cases x <;> decide

instance instNonempty : Nonempty OrgRole := ⟨.CEO⟩

@[simp] theorem card_eq : Fintype.card OrgRole = 9 := by rfl

/-- Boolean indicator for the nine direct-report cover edges of the organizational Hasse
diagram (`x` reports directly to `y`). -/
def directReportBool : OrgRole → OrgRole → Bool
  | .JD, .SD => true
  | .SD, .CTO => true
  | .SD, .PM => true
  | .HR, .COO => true
  | .QA, .PM => true
  | .MS, .PM => true
  | .CTO, .CEO => true
  | .COO, .CEO => true
  | .PM, .CEO => true
  | _, _ => false

/-- Direct-report cover relation in the organizational Hasse diagram (`x` reports directly
to `y`). -/
abbrev directReport (x y : OrgRole) : Prop :=
  directReportBool x y = true

lemma directReport_def (x y : OrgRole) :
    directReport x y = (directReportBool x y = true) := by rfl

instance instDecidableRelDirectReport : DecidableRel directReport := fun x y ↦
  inferInstanceAs (Decidable (directReportBool x y = true))

/-- Boolean decision procedure for the reports-to partial order on `OrgRole`. -/
def leBool : OrgRole → OrgRole → Bool
  | .CEO, .CEO => true
  | .CTO, .CTO | .CTO, .CEO => true
  | .COO, .COO | .COO, .CEO => true
  | .PM, .PM | .PM, .CEO => true
  | .SD, .SD | .SD, .CTO | .SD, .PM | .SD, .CEO => true
  | .HR, .HR | .HR, .COO | .HR, .CEO => true
  | .JD, .JD | .JD, .SD | .JD, .CTO | .JD, .PM | .JD, .CEO => true
  | .QA, .QA | .QA, .PM | .QA, .CEO => true
  | .MS, .MS | .MS, .PM | .MS, .CEO => true
  | _, _ => false

instance instPartialOrder : PartialOrder OrgRole where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

instance instDecidableLE : DecidableLE OrgRole := fun x y ↦
  inferInstanceAs (Decidable (leBool x y = true))

lemma le_def (x y : OrgRole) : (x ≤ y) = (leBool x y = true) := by rfl

@[simp] theorem le_CEO (x : OrgRole) : x ≤ .CEO := by
  cases x <;> rfl

/-- The partial order on `OrgRole` coincides with the reflexive transitive closure of the nine
direct-report edges in the Hasse diagram. -/
theorem le_iff_reflTransGen_directReport {x y : OrgRole} :
    x ≤ y ↔ Relation.ReflTransGen directReport x y := by
  constructor
  · intro h
    cases x <;> cases y
    all_goals first
      | exact Relation.ReflTransGen.refl
      | exact Relation.ReflTransGen.single rfl
      | exact Relation.ReflTransGen.head (b := .CTO) rfl (Relation.ReflTransGen.single rfl)
      | exact Relation.ReflTransGen.head (b := .SD) rfl
          (Relation.ReflTransGen.head (b := .CTO) rfl (Relation.ReflTransGen.single rfl))
      | exact Relation.ReflTransGen.head (b := .SD) rfl (Relation.ReflTransGen.single rfl)
      | exact Relation.ReflTransGen.head (b := .COO) rfl (Relation.ReflTransGen.single rfl)
      | exact Relation.ReflTransGen.head (b := .PM) rfl (Relation.ReflTransGen.single rfl)
      | exact absurd h (by decide)
  · intro h
    induction h with
    | refl => exact le_rfl
    | @tail b c _ hstep ih =>
      refine ih.trans ?_
      cases b <;> cases c <;> first | exact le_rfl | decide | exact absurd hstep (by decide)

end OrgRole

/-- The nine organizational competencies: strategic planning (`SP`), technical leadership (`TL`),
project planning (`PP`), advanced coding (`AC`), basic coding (`BC`), testing (`T`), employee
management (`EM`), marketing (`M`), and financial management (`FM`). -/
inductive Competency : Type
  | SP | TL | PP | AC | BC | T | EM | M | FM
  deriving DecidableEq, Repr

namespace Competency

instance instFintype : Fintype Competency where
  elems := {.SP, .TL, .PP, .AC, .BC, .T, .EM, .M, .FM}
  complete c := by cases c <;> decide

@[simp] theorem card_eq : Fintype.card Competency = 9 := by rfl

end Competency

/-- Finite set of competencies required by each role in the organizational competency table. -/
def orgCompetencyFinset : OrgRole → Finset Competency
  | .CEO => {.SP, .TL, .EM, .M, .FM}
  | .CTO => {.TL, .AC, .FM}
  | .COO => {.SP, .PP, .EM, .M, .FM}
  | .PM  => {.PP, .AC, .BC}
  | .SD  => {.TL, .PP, .AC, .BC}
  | .JD  => {.BC}
  | .QA  => {.BC, .T}
  | .HR  => {.EM}
  | .MS  => {.M}

lemma orgCompetencyFinset_def :
    orgCompetencyFinset = fun
      | .CEO => {.SP, .TL, .EM, .M, .FM}
      | .CTO => {.TL, .AC, .FM}
      | .COO => {.SP, .PP, .EM, .M, .FM}
      | .PM  => {.PP, .AC, .BC}
      | .SD  => {.TL, .PP, .AC, .BC}
      | .JD  => {.BC}
      | .QA  => {.BC, .T}
      | .HR  => {.EM}
      | .MS  => {.M} := by rfl

@[simp] theorem orgCompetencyFinset_CEO : orgCompetencyFinset .CEO = {.SP, .TL, .EM, .M, .FM} := by
  rfl
@[simp] theorem orgCompetencyFinset_CTO : orgCompetencyFinset .CTO = {.TL, .AC, .FM} := by rfl
@[simp] theorem orgCompetencyFinset_COO : orgCompetencyFinset .COO = {.SP, .PP, .EM, .M, .FM} := by
  rfl
@[simp] theorem orgCompetencyFinset_PM : orgCompetencyFinset .PM = {.PP, .AC, .BC} := by rfl
@[simp] theorem orgCompetencyFinset_SD : orgCompetencyFinset .SD = {.TL, .PP, .AC, .BC} := by rfl
@[simp] theorem orgCompetencyFinset_JD : orgCompetencyFinset .JD = {.BC} := by rfl
@[simp] theorem orgCompetencyFinset_QA : orgCompetencyFinset .QA = {.BC, .T} := by rfl
@[simp] theorem orgCompetencyFinset_HR : orgCompetencyFinset .HR = {.EM} := by rfl
@[simp] theorem orgCompetencyFinset_MS : orgCompetencyFinset .MS = {.M} := by rfl

/-- Set of competencies required by role `r : OrgRole`. -/
def orgCompetency (r : OrgRole) : Set Competency :=
  (orgCompetencyFinset r : Set Competency)

lemma orgCompetency_def (r : OrgRole) :
    orgCompetency r = (orgCompetencyFinset r : Set Competency) := by rfl

@[simp] theorem mem_orgCompetency_iff {r : OrgRole} {c : Competency} :
    c ∈ orgCompetency r ↔ c ∈ orgCompetencyFinset r := by rfl

/-! ### Maximal chains of `OrgRole` and chain competency intersections -/

/-- First maximal chain `{JD, SD, CTO, CEO}` of `OrgRole`. -/
def orgChain₁ : Finset OrgRole := {.JD, .SD, .CTO, .CEO}

/-- Second maximal chain `{JD, SD, PM, CEO}` of `OrgRole`. -/
def orgChain₂ : Finset OrgRole := {.JD, .SD, .PM, .CEO}

/-- Third maximal chain `{QA, PM, CEO}` of `OrgRole`. -/
def orgChain₃ : Finset OrgRole := {.QA, .PM, .CEO}

/-- Fourth maximal chain `{HR, COO, CEO}` of `OrgRole`. -/
def orgChain₄ : Finset OrgRole := {.HR, .COO, .CEO}

/-- Fifth maximal chain `{MS, PM, CEO}` of `OrgRole`. -/
def orgChain₅ : Finset OrgRole := {.MS, .PM, .CEO}

private lemma orgChain₁_def : orgChain₁ = {.JD, .SD, .CTO, .CEO} := by rfl
private lemma orgChain₂_def : orgChain₂ = {.JD, .SD, .PM, .CEO} := by rfl
private lemma orgChain₃_def : orgChain₃ = {.QA, .PM, .CEO} := by rfl
private lemma orgChain₄_def : orgChain₄ = {.HR, .COO, .CEO} := by rfl
private lemma orgChain₅_def : orgChain₅ = {.MS, .PM, .CEO} := by rfl

/-- The five maximal chains `orgChain₁` through `orgChain₅` are pairwise distinct. -/
theorem orgChains_nodup :
    ([orgChain₁, orgChain₂, orgChain₃, orgChain₄, orgChain₅] : List (Finset OrgRole)).Nodup := by
  decide

private theorem isMaxChain_of_finset_orgRole {s : Finset OrgRole}
    (hchain : ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x)
    (hmax : ∀ z : OrgRole, (∀ x ∈ s, x ≤ z ∨ z ≤ x) → z ∈ s) :
    IsMaxChain (· ≤ ·) (s : Set OrgRole) := by
  refine ⟨fun x hx y hy _ ↦ hchain x hx y hy, fun t ht hst ↦ ?_⟩
  refine Set.Subset.antisymm hst ?_
  intro z hz
  refine hmax z fun x hx ↦ ?_
  by_cases hxz : x = z
  · exact Or.inl (hxz ▸ le_rfl)
  · exact ht (hst hx) hz hxz

theorem isMaxChain_orgChain₁ : IsMaxChain (· ≤ ·) (orgChain₁ : Set OrgRole) :=
  isMaxChain_of_finset_orgRole (by decide) (by decide)

theorem isMaxChain_orgChain₂ : IsMaxChain (· ≤ ·) (orgChain₂ : Set OrgRole) :=
  isMaxChain_of_finset_orgRole (by decide) (by decide)

theorem isMaxChain_orgChain₃ : IsMaxChain (· ≤ ·) (orgChain₃ : Set OrgRole) :=
  isMaxChain_of_finset_orgRole (by decide) (by decide)

theorem isMaxChain_orgChain₄ : IsMaxChain (· ≤ ·) (orgChain₄ : Set OrgRole) :=
  isMaxChain_of_finset_orgRole (by decide) (by decide)

theorem isMaxChain_orgChain₅ : IsMaxChain (· ≤ ·) (orgChain₅ : Set OrgRole) :=
  isMaxChain_of_finset_orgRole (by decide) (by decide)

private theorem mem_of_isMaxChain_of_forall_comparable {s : Set OrgRole}
    (hs : IsMaxChain (· ≤ ·) s) {z : OrgRole} (hcomp : ∀ x ∈ s, x ≤ z ∨ z ≤ x) :
    z ∈ s := by
  have hins : IsChain (· ≤ ·) (insert z s) := by
    intro a ha b hb hab
    rcases Set.mem_insert_iff.mp ha with rfl | has <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hbs
    · exact absurd rfl hab
    · exact (hcomp b hbs).symm
    · exact hcomp a has
    · exact hs.1 has hbs hab
  have heq : s = insert z s := hs.2 hins (Set.subset_insert z s)
  exact heq.symm ▸ Set.mem_insert z s

private theorem eq_of_isMaxChain_subset {s : Set OrgRole} {t : Finset OrgRole}
    (hs : IsMaxChain (· ≤ ·) s) (ht : IsMaxChain (· ≤ ·) (t : Set OrgRole))
    (hsub : s ⊆ (t : Set OrgRole)) : s = (t : Set OrgRole) :=
  hs.2 ht.1 hsub

/-- Exact classification of all maximal chains in `OrgRole`: there are precisely the five chains
`orgChain₁` through `orgChain₅`. -/
theorem isMaxChain_orgRole_iff {s : Set OrgRole} :
    IsMaxChain (· ≤ ·) s ↔
      s = (orgChain₁ : Set OrgRole) ∨ s = (orgChain₂ : Set OrgRole) ∨
        s = (orgChain₃ : Set OrgRole) ∨ s = (orgChain₄ : Set OrgRole) ∨
        s = (orgChain₅ : Set OrgRole) := by
  constructor
  · intro hs
    have hcomp : ∀ a ∈ s, ∀ b ∈ s, a ≤ b ∨ b ≤ a := fun a ha b hb ↦ by
      by_cases hab : a = b
      · exact Or.inl (hab ▸ le_rfl)
      · exact hs.1 ha hb hab
    by_cases hCOO : OrgRole.COO ∈ s
    · right; right; right; left
      refine eq_of_isMaxChain_subset hs isMaxChain_orgChain₄ fun x hx ↦ ?_
      have hxC := hcomp x hx .COO hCOO
      cases x <;> first | exact Finset.mem_coe.mpr (by decide) | exact absurd hxC (by decide)
    · have hHR : OrgRole.HR ∉ s := by
        intro hHR
        apply hCOO
        refine mem_of_isMaxChain_of_forall_comparable hs fun x hx ↦ ?_
        have hxH := hcomp x hx .HR hHR
        cases x <;> first | decide | exact absurd hxH (by decide)
      by_cases hCTO : OrgRole.CTO ∈ s
      · left
        refine eq_of_isMaxChain_subset hs isMaxChain_orgChain₁ fun x hx ↦ ?_
        have hxT := hcomp x hx .CTO hCTO
        cases x <;> first | exact Finset.mem_coe.mpr (by decide) | exact absurd hxT (by decide)
      · have hPM : OrgRole.PM ∈ s := by
          refine mem_of_isMaxChain_of_forall_comparable hs fun x hx ↦ ?_
          cases x with
          | COO => exact absurd hx hCOO
          | HR => exact absurd hx hHR
          | CTO => exact absurd hx hCTO
          | CEO | PM | SD | JD | QA | MS => decide
        by_cases hSD : OrgRole.SD ∈ s
        · right; left
          refine eq_of_isMaxChain_subset hs isMaxChain_orgChain₂ fun x hx ↦ ?_
          have hxS := hcomp x hx .SD hSD
          cases x with
          | CTO => exact absurd hx hCTO
          | _ => first | exact Finset.mem_coe.mpr (by decide) | exact absurd hxS (by decide)
        · have hJD : OrgRole.JD ∉ s := by
            intro hJD
            apply hSD
            refine mem_of_isMaxChain_of_forall_comparable hs fun x hx ↦ ?_
            have hxJ := hcomp x hx .JD hJD
            cases x <;> first | decide | exact absurd hxJ (by decide)
          by_cases hQA : OrgRole.QA ∈ s
          · right; right; left
            refine eq_of_isMaxChain_subset hs isMaxChain_orgChain₃ fun x hx ↦ ?_
            have hxQ := hcomp x hx .QA hQA
            cases x with
            | COO => exact absurd hx hCOO
            | HR => exact absurd hx hHR
            | CTO => exact absurd hx hCTO
            | SD => exact absurd hx hSD
            | JD => exact absurd hx hJD
            | _ => first | exact Finset.mem_coe.mpr (by decide) | exact absurd hxQ (by decide)
          · right; right; right; right
            refine eq_of_isMaxChain_subset hs isMaxChain_orgChain₅ fun x hx ↦ ?_
            cases x with
            | COO => exact absurd hx hCOO
            | HR => exact absurd hx hHR
            | CTO => exact absurd hx hCTO
            | SD => exact absurd hx hSD
            | JD => exact absurd hx hJD
            | QA => exact absurd hx hQA
            | CEO | PM | MS => exact Finset.mem_coe.mpr (by decide)
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact isMaxChain_orgChain₁
    · exact isMaxChain_orgChain₂
    · exact isMaxChain_orgChain₃
    · exact isMaxChain_orgChain₄
    · exact isMaxChain_orgChain₅

theorem iInter_orgChain₁ : (⋂ x ∈ (orgChain₁ : Set OrgRole), orgCompetency x) = ∅ := by
  ext c; simp only [Set.mem_iInter, Finset.mem_coe, mem_orgCompetency_iff, Set.mem_empty_iff_false,
    iff_false]
  cases c <;> decide

theorem iInter_orgChain₂ : (⋂ x ∈ (orgChain₂ : Set OrgRole), orgCompetency x) = ∅ := by
  ext c; simp only [Set.mem_iInter, Finset.mem_coe, mem_orgCompetency_iff, Set.mem_empty_iff_false,
    iff_false]
  cases c <;> decide

theorem iInter_orgChain₃ : (⋂ x ∈ (orgChain₃ : Set OrgRole), orgCompetency x) = ∅ := by
  ext c; simp only [Set.mem_iInter, Finset.mem_coe, mem_orgCompetency_iff, Set.mem_empty_iff_false,
    iff_false]
  cases c <;> decide

theorem iInter_orgChain₄ :
    (⋂ x ∈ (orgChain₄ : Set OrgRole), orgCompetency x) = {Competency.EM} := by
  ext c; simp only [Set.mem_iInter, Finset.mem_coe, mem_orgCompetency_iff, Set.mem_singleton_iff]
  cases c <;> decide

theorem iInter_orgChain₅ : (⋂ x ∈ (orgChain₅ : Set OrgRole), orgCompetency x) = ∅ := by
  ext c; simp only [Set.mem_iInter, Finset.mem_coe, mem_orgCompetency_iff, Set.mem_empty_iff_false,
    iff_false]
  cases c <;> decide

/-- The union over all maximal chains of `OrgRole` of their competency intersections is `{EM}`. -/
theorem iUnion_maxChain_orgCompetency :
    (⋃ (κ : Set OrgRole) (_ : IsMaxChain (· ≤ ·) κ), ⋂ x ∈ κ, orgCompetency x) =
      {Competency.EM} := by
  ext c
  simp only [Set.mem_iUnion, exists_prop, isMaxChain_orgRole_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨κ, rfl | rfl | rfl | rfl | rfl, hc⟩
    · rw [iInter_orgChain₁] at hc; exact False.elim hc
    · rw [iInter_orgChain₂] at hc; exact False.elim hc
    · rw [iInter_orgChain₃] at hc; exact False.elim hc
    · rw [iInter_orgChain₄] at hc; exact hc
    · rw [iInter_orgChain₅] at hc; exact False.elim hc
  · rintro rfl
    refine ⟨(orgChain₄ : Set OrgRole), Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
    rw [iInter_orgChain₄]
    rfl

/-! ### Non-N-freeness of `OrgRole` and maximal antichain competency intersection -/

private def orgNMap (x : Order.NPoset) : OrgRole :=
  match x.val with
  | ⟨0, _⟩ => .QA
  | ⟨1, _⟩ => .SD
  | ⟨2, _⟩ => .PM
  | ⟨3, _⟩ => .CTO

/-- Explicit order embedding of the four-element N-poset into `OrgRole` via
`0 ↦ QA`, `1 ↦ SD`, `2 ↦ PM`, `3 ↦ CTO`. -/
def orgNEmbedding : Order.NPoset ↪o OrgRole where
  toFun := orgNMap
  inj' a b := by
    have h : ∀ x y : Fin 4, orgNMap (Order.NPoset.of x) = orgNMap (Order.NPoset.of y) → x = y := by
      decide
    intro hab
    cases a with | of x => cases b with | of y =>
      exact congrArg Order.NPoset.of (h x y hab)
  map_rel_iff' {a b} := by
    have h : ∀ x y : Fin 4,
        orgNMap (Order.NPoset.of x) ≤ orgNMap (Order.NPoset.of y) ↔
          Order.NPoset.of x ≤ Order.NPoset.of y := by
      intro x y
      rw [Order.NPoset.le_iff]
      revert x y
      decide
    cases a with | of x => cases b with | of y => exact h x y

@[simp] theorem orgNEmbedding_zero : orgNEmbedding (Order.NPoset.of 0) = .QA := by rfl
@[simp] theorem orgNEmbedding_one : orgNEmbedding (Order.NPoset.of 1) = .SD := by rfl
@[simp] theorem orgNEmbedding_two : orgNEmbedding (Order.NPoset.of 2) = .PM := by rfl
@[simp] theorem orgNEmbedding_three : orgNEmbedding (Order.NPoset.of 3) = .CTO := by rfl

/-- The organizational poset `OrgRole` is not N-free, witnessed by `{QA, SD, PM, CTO}`. -/
theorem not_isNFree_orgRole : ¬ Order.IsNFree OrgRole := by
  rw [Order.isNFree_iff]
  exact not_isEmpty_iff.mpr ⟨orgNEmbedding⟩

/-- First witness maximal antichain `{CEO}` of `OrgRole`. -/
def orgAntichain₁ : Finset OrgRole := {.CEO}

/-- Second witness maximal antichain `{JD, QA, MS, HR}` of `OrgRole`. -/
def orgAntichain₂ : Finset OrgRole := {.JD, .QA, .MS, .HR}

/-- Third witness maximal antichain `{CTO, PM, HR}` of `OrgRole`. -/
def orgAntichain₃ : Finset OrgRole := {.CTO, .PM, .HR}

private lemma orgAntichain₁_def : orgAntichain₁ = {.CEO} := by rfl
private lemma orgAntichain₂_def : orgAntichain₂ = {.JD, .QA, .MS, .HR} := by rfl
private lemma orgAntichain₃_def : orgAntichain₃ = {.CTO, .PM, .HR} := by rfl

private theorem isMaxAntichain_of_finset_orgRole {A : Finset OrgRole}
    (hanti : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x ≤ y)
    (hcov : ∀ z : OrgRole, ∃ x ∈ A, x ≤ z ∨ z ≤ x) :
    IsMaxAntichain (· ≤ ·) (A : Set OrgRole) := by
  rw [isMaxAntichain_iff_upperClosure_union_lowerClosure]
  refine ⟨fun x hx y hy hxy ↦ hanti x hx y hy hxy, Set.eq_univ_iff_forall.mpr fun z ↦ ?_⟩
  obtain ⟨x, hx, hxz | hzx⟩ := hcov z
  · exact Or.inl ⟨x, hx, hxz⟩
  · exact Or.inr ⟨x, hx, hzx⟩

theorem isMaxAntichain_orgAntichain₁ : IsMaxAntichain (· ≤ ·) (orgAntichain₁ : Set OrgRole) :=
  isMaxAntichain_of_finset_orgRole (by decide) (by decide)

theorem isMaxAntichain_orgAntichain₂ : IsMaxAntichain (· ≤ ·) (orgAntichain₂ : Set OrgRole) :=
  isMaxAntichain_of_finset_orgRole (by decide) (by decide)

theorem isMaxAntichain_orgAntichain₃ : IsMaxAntichain (· ≤ ·) (orgAntichain₃ : Set OrgRole) :=
  isMaxAntichain_of_finset_orgRole (by decide) (by decide)

/-- Every maximal antichain of `OrgRole` contains a role comparable to `HR`, and every such role
(`HR`, `COO`, `CEO`) possesses the employee-management competency `EM`. -/
theorem em_mem_iUnion_orgCompetency_of_isMaxAntichain {A : Set OrgRole}
    (hA : IsMaxAntichain (· ≤ ·) A) :
    Competency.EM ∈ ⋃ x ∈ A, orgCompetency x := by
  have hcov := (isMaxAntichain_iff_upperClosure_union_lowerClosure.mp hA).2
  have hmem : OrgRole.HR ∈ (upperClosure A : Set OrgRole) ∪ (lowerClosure A : Set OrgRole) :=
    hcov ▸ Set.mem_univ _
  have hcomp : ∃ x ∈ A, x ≤ OrgRole.HR ∨ OrgRole.HR ≤ x := by
    rcases hmem with ⟨x, hxA, hxle⟩ | ⟨x, hxA, hlex⟩
    · exact ⟨x, hxA, Or.inl hxle⟩
    · exact ⟨x, hxA, Or.inr hlex⟩
  obtain ⟨x, hxA, hxHR⟩ := hcomp
  refine Set.mem_biUnion hxA ?_
  rw [mem_orgCompetency_iff]
  cases x <;> first | decide | exact absurd hxHR (by decide)

/-- The intersection over all maximal antichains of `OrgRole` of their combined competency sets
is `{EM}`. -/
theorem iInter_maxAntichain_orgCompetency :
    (⋂ (A : Set OrgRole) (_ : IsMaxAntichain (· ≤ ·) A), ⋃ x ∈ A, orgCompetency x) =
      {Competency.EM} := by
  ext c
  simp only [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro hc
    have h₁ := hc (orgAntichain₁ : Set OrgRole) isMaxAntichain_orgAntichain₁
    have h₂ := hc (orgAntichain₂ : Set OrgRole) isMaxAntichain_orgAntichain₂
    have h₃ := hc (orgAntichain₃ : Set OrgRole) isMaxAntichain_orgAntichain₃
    simp only [Set.mem_iUnion, Finset.mem_coe, mem_orgCompetency_iff, exists_prop] at h₁ h₂ h₃
    cases c <;> first
      | rfl
      | (obtain ⟨x, hxA, hxc⟩ := h₁; revert x hxA hxc; decide)
      | (obtain ⟨x, hxA, hxc⟩ := h₂; revert x hxA hxc; decide)
      | (obtain ⟨x, hxA, hxc⟩ := h₃; revert x hxA hxc; decide)
  · rintro rfl A hA
    exact em_mem_iUnion_orgCompetency_of_isMaxAntichain hA

/-- Finset-indexed form of the maximal antichain competency intersection on `OrgRole`. -/
theorem iInter_maxAntichain_finset_orgCompetency :
    (⋂ (A : Finset OrgRole) (_ : IsMaxAntichain (· ≤ ·) (A : Set OrgRole)),
        ⋃ x ∈ A, orgCompetency x) = {Competency.EM} := by
  ext c
  simp only [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro hc
    have h₁ := hc orgAntichain₁ isMaxAntichain_orgAntichain₁
    have h₂ := hc orgAntichain₂ isMaxAntichain_orgAntichain₂
    have h₃ := hc orgAntichain₃ isMaxAntichain_orgAntichain₃
    simp only [Set.mem_iUnion, mem_orgCompetency_iff, exists_prop] at h₁ h₂ h₃
    cases c <;> first
      | rfl
      | (obtain ⟨x, hxA, hxc⟩ := h₁; revert x hxA hxc; decide)
      | (obtain ⟨x, hxA, hxc⟩ := h₂; revert x hxA hxc; decide)
      | (obtain ⟨x, hxA, hxc⟩ := h₃; revert x hxA hxc; decide)
  · rintro rfl A hA
    simpa [Finset.mem_coe] using em_mem_iUnion_orgCompetency_of_isMaxAntichain hA

/-- Complete organizational competency duality identity: even though `OrgRole` is not N-free,
the chain-union of competency intersections equals `{EM}`, matching the antichain-intersection
of competency unions. -/
theorem orgCompetency_chain_eq_antichain :
    (⋃ (κ : Set OrgRole) (_ : IsMaxChain (· ≤ ·) κ), ⋂ x ∈ κ, orgCompetency x) =
      (⋂ (A : Set OrgRole) (_ : IsMaxAntichain (· ≤ ·) A), ⋃ x ∈ A, orgCompetency x) := by
  rw [iUnion_maxChain_orgCompetency, iInter_maxAntichain_orgCompetency]

end Papers.arxiv_2410_00315
