module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Evetts, Maarten Lathouwers, "Twisted
   conjugacy growth series of virtually abelian groups", arXiv:2410.18753,
   https://arxiv.org/abs/2410.18753, DOI: https://doi.org/10.1112/blms.70165. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FixedSubgroup.Lang
public import PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitar
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.Schreier
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.GroupTheory.Finiteness

/-!
# Weighted Growth, Presentations, and Twisted-Conjugacy Core for Virtually Abelian Groups

This module formalizes the foundational definitions and structural lemmas from Sections 2.1, 2.3,
and the algebraic core of Section 4 of Evetts and Lathouwers, *Twisted conjugacy growth series of
virtually abelian groups* (`arXiv:2410.18753`), entirely under standard Lean axioms.

## Main declarations

- **Section 2.1 (Weighted growth and twisted conjugacy growth)**: `wordEval`, `wordWeight`,
  `elemWeight`, `subsetWeight`, `classWeight`, `standardGrowth`, `twistedConjGrowth`,
  `relativeGrowth`, `standardGrowthSeries`, `twistedConjGrowthSeries`, `relativeGrowthSeries`,
  geodesic existence (`exists_geodesic`), ball finiteness (`finite_ball`,
  `finite_twistedConjBall`), and spherical-to-ball summation identities.
- **Section 2.3 (Fully characteristic free abelian subgroup and presentations)**:
  `IsFullyCharacteristic`, `exists_fullyCharacteristic_freeAbelian_finiteIndex`,
  `GenTransSymbol`, `NormalFormWord`, `SubgroupTransversal`, `VirtuallyAbelianPresentation`,
  `Realizes`, `Describes`, computable normal-form operations (`conjMatrix`, `transMul`,
  `endoMatrix`, `endoTrans`, `mulNormalForm`, `invNormalForm`, `evalSymbolList`, `applyEndo`),
  and existence of a finite presentation (`exists_presentation`).
- **Section 4 (Algebraic core for twisted conjugacy classes)**: `twistedSubgroup`,
  `twistedConjSet`, `twistedConj_eq_iUnion_twistedConjSet`,
  `twistedConjSet_coset_eq_twistedSubgroup_coset`, `mem_twistedConjSet_coset_iff`, and
  `twistedConjSet_eq_of_mem_twistedConjSet_subgroup`.
-/

public section

namespace Papers.arxiv_2410_18753

/-! ### Section 2.1: Weighted Growth and Twisted Conjugacy Growth -/

section WeightedGrowth

variable {G : Type*}

/-- Evaluate a word over a finite subset `S : Finset G` in a monoid `G`. -/
def wordEval [Monoid G] {S : Finset G} (w : List S) : G := (w.map Subtype.val).prod
/-- Unfolding identity for `wordEval`. -/
theorem wordEval_def [Monoid G] {S : Finset G} :
    (wordEval (G := G) (S := S)) = fun w ↦ (w.map Subtype.val).prod := by rfl
/-- Evaluation of the empty word is `1`. -/
@[simp, grind =]
theorem wordEval_nil [Monoid G] {S : Finset G} : wordEval ([] : List S) = 1 := by rfl
/-- Evaluation of a cons word multiplies the head by the tail evaluation. -/
@[simp, grind =]
theorem wordEval_cons [Monoid G] {S : Finset G} (s : S) (w : List S) :
    wordEval (s :: w) = s.1 * wordEval w := by simp [wordEval]
/-- Evaluation of a concatenated word is the product of evaluations. -/
@[simp, grind =]
theorem wordEval_append [Monoid G] {S : Finset G} (w₁ w₂ : List S) :
    wordEval (w₁ ++ w₂) = wordEval w₁ * wordEval w₂ := by simp [wordEval]
/-- Evaluation of a singleton word is the generator itself. -/
theorem wordEval_singleton [Monoid G] {S : Finset G} (s : S) : wordEval [s] = s.1 := by
  simp [wordEval]

/-- Total weight of a word over `S` with respect to a positive weight function `ω : S → ℕ+`. -/
def wordWeight {S : Finset G} (ω : S → ℕ+) (w : List S) : ℕ :=
  (w.map fun s ↦ (ω s : ℕ)).sum
/-- Unfolding identity for `wordWeight`. -/
theorem wordWeight_def {S : Finset G} (ω : S → ℕ+) :
    wordWeight ω = fun w ↦ (w.map fun s ↦ (ω s : ℕ)).sum := by rfl
/-- The empty word has weight `0`. -/
@[simp, grind =]
theorem wordWeight_nil {S : Finset G} (ω : S → ℕ+) : wordWeight ω ([] : List S) = 0 := by rfl
/-- Weight of a cons word adds the head weight to the tail weight. -/
@[simp, grind =]
theorem wordWeight_cons {S : Finset G} (ω : S → ℕ+) (s : S) (w : List S) :
    wordWeight ω (s :: w) = (ω s : ℕ) + wordWeight ω w := by simp [wordWeight]
/-- Weight of a concatenated word is the sum of weights. -/
@[simp, grind =]
theorem wordWeight_append {S : Finset G} (ω : S → ℕ+) (w₁ w₂ : List S) :
    wordWeight ω (w₁ ++ w₂) = wordWeight ω w₁ + wordWeight ω w₂ := by simp [wordWeight]
/-- Weight of a singleton word is the generator's weight. -/
theorem wordWeight_singleton {S : Finset G} (ω : S → ℕ+) (s : S) :
    wordWeight ω [s] = (ω s : ℕ) := by simp [wordWeight]

/-- Because every generator has positive weight, word length is bounded by word weight. -/
theorem length_le_wordWeight {S : Finset G} (ω : S → ℕ+) (w : List S) :
    w.length ≤ wordWeight ω w := by
  induction w with
  | nil => simp
  | cons s _ ih =>
    simp only [List.length_cons, wordWeight_cons]; have hs : 1 ≤ (ω s : ℕ) := (ω s).pos; omega

/-- A word has weight `0` if and only if it is empty. -/
@[simp, grind =]
theorem wordWeight_eq_zero_iff {S : Finset G} (ω : S → ℕ+) (w : List S) :
    wordWeight ω w = 0 ↔ w = [] :=
  ⟨fun hw ↦ List.eq_nil_of_length_eq_zero
      (Nat.eq_zero_of_le_zero (hw ▸ length_le_wordWeight ω w)),
   fun h ↦ by subst h; rfl⟩

/-- Weighted word length `ω_S(g)` of an element `g : G` with respect to `(S, ω)`. -/
noncomputable def elemWeight [Monoid G] (S : Finset G) (ω : S → ℕ+) (g : G) : ℕ :=
  sInf {n : ℕ | ∃ w : List S, wordEval w = g ∧ wordWeight ω w = n}

/-- The element weight equals the infimum of weights of representing words. -/
theorem elemWeight_eq_sInf [Monoid G] (S : Finset G) (ω : S → ℕ+) (g : G) :
    elemWeight S ω g = sInf {n : ℕ | ∃ w : List S, wordEval w = g ∧ wordWeight ω w = n} := by
  rfl

/-- The identity element has weight `0`. -/
@[simp, grind =]
theorem elemWeight_one [Monoid G] (S : Finset G) (ω : S → ℕ+) : elemWeight S ω 1 = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨[], wordEval_nil, wordWeight_nil ω⟩)

/-- The element weight is bounded above by the weight of any representing word. -/
theorem elemWeight_le_wordWeight [Monoid G] {S : Finset G} (ω : S → ℕ+)
    {w : List S} {g : G} (hw : wordEval w = g) : elemWeight S ω g ≤ wordWeight ω w :=
  Nat.sInf_le ⟨w, hw, rfl⟩

/-- If `S` generates `G` as a monoid, every element is the evaluation of a word over `S`. -/
theorem exists_wordEval_eq [Monoid G] {S : Finset G}
    (hS : Submonoid.closure (S : Set G) = ⊤) (g : G) : ∃ w : List S, wordEval w = g :=
  Submonoid.closure_induction (motive := fun x _ ↦ ∃ w : List S, wordEval w = x)
    (fun x hx ↦ ⟨[⟨x, hx⟩], wordEval_singleton _⟩) ⟨[], wordEval_nil⟩
    (fun _ _ _ _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ⟨w₁ ++ w₂, by rw [wordEval_append, hw₁, hw₂]⟩)
    (hS.symm ▸ Submonoid.mem_top g)

/-- Every element of a monoid generated by `S` admits a geodesic representative. -/
theorem exists_geodesic [Monoid G] {S : Finset G} (ω : S → ℕ+)
    (hS : Submonoid.closure (S : Set G) = ⊤) (g : G) :
    ∃ w : List S, wordEval w = g ∧ wordWeight ω w = elemWeight S ω g := by
  obtain ⟨w₀, hw₀⟩ := exists_wordEval_eq hS g
  exact Nat.sInf_mem (s := {n : ℕ | ∃ w : List S, wordEval w = g ∧ wordWeight ω w = n})
    ⟨wordWeight ω w₀, w₀, hw₀, rfl⟩

/-- An element has weight `0` if and only if it is the identity. -/
theorem elemWeight_eq_zero_iff [Monoid G] {S : Finset G} (ω : S → ℕ+)
    (hS : Submonoid.closure (S : Set G) = ⊤) (g : G) : elemWeight S ω g = 0 ↔ g = 1 := by
  refine ⟨fun hg ↦ ?_, fun h ↦ h ▸ elemWeight_one S ω⟩
  obtain ⟨w, hwg, hww⟩ := exists_geodesic ω hS g
  rw [hg, wordWeight_eq_zero_iff] at hww; rw [← hwg, hww, wordEval_nil]

/-- Triangle inequality for the weighted element length. -/
theorem elemWeight_mul_le [Monoid G] {S : Finset G} (ω : S → ℕ+)
    (hS : Submonoid.closure (S : Set G) = ⊤) (g h : G) :
    elemWeight S ω (g * h) ≤ elemWeight S ω g + elemWeight S ω h := by
  obtain ⟨w₁, hw₁, hl₁⟩ := exists_geodesic ω hS g
  obtain ⟨w₂, hw₂, hl₂⟩ := exists_geodesic ω hS h
  calc elemWeight S ω (g * h) ≤ wordWeight ω (w₁ ++ w₂) :=
        elemWeight_le_wordWeight ω (by rw [wordEval_append, hw₁, hw₂])
    _ = elemWeight S ω g + elemWeight S ω h := by rw [wordWeight_append, hl₁, hl₂]

/-- Characterization of the weighted ball `{g | elemWeight S ω g ≤ r}` via representing words. -/
theorem elemWeight_le_iff [Monoid G] {S : Finset G} (ω : S → ℕ+)
    (hS : Submonoid.closure (S : Set G) = ⊤) (g : G) (r : ℕ) :
    elemWeight S ω g ≤ r ↔ ∃ w : List S, wordEval w = g ∧ wordWeight ω w ≤ r :=
  ⟨fun hr ↦ let ⟨w, hwg, hww⟩ := exists_geodesic ω hS g; ⟨w, hwg, hww.le.trans hr⟩,
   fun ⟨_, hwg, hwr⟩ ↦ (elemWeight_le_wordWeight ω hwg).trans hwr⟩

/-- Every weighted ball `{g : G | elemWeight S ω g ≤ r}` is finite. -/
theorem finite_ball [Monoid G] {S : Finset G} (ω : S → ℕ+)
    (hS : Submonoid.closure (S : Set G) = ⊤) (r : ℕ) :
    {g : G | elemWeight S ω g ≤ r}.Finite := by
  have hwordsFin : {w : List S | w.length ≤ r}.Finite := by
    have hEq : {w : List S | w.length ≤ r} = ⋃ k ∈ Set.Iic r, {w : List S | w.length = k} := by
      ext w; simp
    rw [hEq]
    exact (Set.finite_Iic r).biUnion fun k _ ↦
      (Set.finite_range (List.ofFn : (Fin k → S) → List S)).subset fun w hw ↦ by
        subst hw; exact ⟨w.get, List.ofFn_get w⟩
  refine (hwordsFin.image (wordEval (G := G) (S := S))).subset fun g hg ↦ ?_
  obtain ⟨w, hwg, hwr⟩ := (elemWeight_le_iff ω hS g r).mp hg
  exact ⟨w, (length_le_wordWeight ω w).trans hwr, hwg⟩

/-- Weight `ω_S(U)` of a subset `U ⊆ G`. -/
noncomputable def subsetWeight [Monoid G] (S : Finset G) (ω : S → ℕ+) (U : Set G) : ℕ :=
  sInf (elemWeight S ω '' U)

/-- Unfolding identity for `subsetWeight`. -/
theorem subsetWeight_eq_sInf [Monoid G] (S : Finset G) (ω : S → ℕ+) (U : Set G) :
    subsetWeight S ω U = sInf (elemWeight S ω '' U) := by rfl

/-- The weight of a subset is at most the weight of any of its elements. -/
theorem subsetWeight_le_elemWeight [Monoid G] {S : Finset G} (ω : S → ℕ+)
    {U : Set G} {u : G} (hu : u ∈ U) : subsetWeight S ω U ≤ elemWeight S ω u :=
  Nat.sInf_le ⟨u, hu, rfl⟩

/-- Every nonempty subset contains an element realizing its weight. -/
theorem exists_mem_eq_subsetWeight [Monoid G] (S : Finset G) (ω : S → ℕ+)
    {U : Set G} (hU : U.Nonempty) : ∃ u ∈ U, elemWeight S ω u = subsetWeight S ω U :=
  Nat.sInf_mem (hU.image (elemWeight S ω))

/-- Characterization of `subsetWeight S ω U ≤ r` for nonempty subsets `U`. -/
theorem subsetWeight_le_iff [Monoid G] (S : Finset G) (ω : S → ℕ+)
    {U : Set G} (hU : U.Nonempty) (r : ℕ) :
    subsetWeight S ω U ≤ r ↔ ∃ u ∈ U, elemWeight S ω u ≤ r :=
  ⟨fun hr ↦ let ⟨u, hu, hwu⟩ := exists_mem_eq_subsetWeight S ω hU; ⟨u, hu, hwu.le.trans hr⟩,
   fun ⟨_, hu, hru⟩ ↦ (subsetWeight_le_elemWeight ω hu).trans hru⟩

/-- Weight of a `φ`-twisted conjugacy class `[g]_φ`. -/
noncomputable def classWeight [Group G] (S : Finset G) (ω : S → ℕ+) (φ : G →* G)
    (c : MonoidHom.TwistedConjClasses φ) : ℕ :=
  subsetWeight S ω {g : G | MonoidHom.TwistedConjClasses.mk φ g = c}

/-- Unfolding identity for `classWeight`. -/
theorem classWeight_apply [Group G] (S : Finset G) (ω : S → ℕ+) (φ : G →* G)
    (c : MonoidHom.TwistedConjClasses φ) :
    classWeight S ω φ c = subsetWeight S ω {g : G | MonoidHom.TwistedConjClasses.mk φ g = c} := by
  rfl

/-- The weight of a twisted conjugacy class is at most the weight of any representative. -/
theorem classWeight_le_elemWeight [Group G] (S : Finset G) (ω : S → ℕ+) (φ : G →* G) (g : G) :
    classWeight S ω φ (MonoidHom.TwistedConjClasses.mk φ g) ≤ elemWeight S ω g :=
  subsetWeight_le_elemWeight ω rfl

/-- Every twisted conjugacy class contains a representative realizing its weight. -/
theorem exists_rep_eq_classWeight [Group G] (S : Finset G) (ω : S → ℕ+) (φ : G →* G)
    (c : MonoidHom.TwistedConjClasses φ) :
    ∃ g : G, MonoidHom.TwistedConjClasses.mk φ g = c ∧
      elemWeight S ω g = classWeight S ω φ c := by
  obtain ⟨g₀, hg₀⟩ := MonoidHom.TwistedConjClasses.mk_surjective φ c
  exact exists_mem_eq_subsetWeight S ω (U := {g | MonoidHom.TwistedConjClasses.mk φ g = c})
    ⟨g₀, hg₀⟩

/-- Characterization of `classWeight S ω φ c ≤ r` via representatives. -/
theorem classWeight_le_iff [Group G] (S : Finset G) (ω : S → ℕ+) (φ : G →* G)
    (c : MonoidHom.TwistedConjClasses φ) (r : ℕ) :
    classWeight S ω φ c ≤ r ↔
      ∃ g : G, MonoidHom.TwistedConjClasses.mk φ g = c ∧ elemWeight S ω g ≤ r := by
  obtain ⟨g₀, hg₀⟩ := MonoidHom.TwistedConjClasses.mk_surjective φ c
  exact subsetWeight_le_iff S ω (U := {g | MonoidHom.TwistedConjClasses.mk φ g = c}) ⟨g₀, hg₀⟩ r

/-- Every weighted ball of `φ`-twisted conjugacy classes is finite. -/
theorem finite_twistedConjBall [Group G] {S : Finset G} (ω : S → ℕ+)
    (hS : Submonoid.closure (S : Set G) = ⊤) (φ : G →* G) (r : ℕ) :
    {c : MonoidHom.TwistedConjClasses φ | classWeight S ω φ c ≤ r}.Finite :=
  ((finite_ball ω hS r).image (MonoidHom.TwistedConjClasses.mk φ)).subset fun c hc ↦
    let ⟨g, hgc, hgr⟩ := (classWeight_le_iff S ω φ c r).mp hc; ⟨g, hgr, hgc⟩

/-- Weighted standard growth function `β_{G, ω_S}(r)`. -/
noncomputable def standardGrowth [Monoid G] (S : Finset G) (ω : S → ℕ+) (r : ℕ) : ℕ :=
  Set.ncard {g : G | elemWeight S ω g ≤ r}

/-- Unfolding identity for `standardGrowth`. -/
theorem standardGrowth_apply [Monoid G] (S : Finset G) (ω : S → ℕ+) (r : ℕ) :
    standardGrowth S ω r = Set.ncard {g : G | elemWeight S ω g ≤ r} := by rfl

/-- Weighted `φ`-twisted conjugacy growth function `c^φ_{G, ω_S}(r)`. -/
noncomputable def twistedConjGrowth [Group G] (S : Finset G) (ω : S → ℕ+) (φ : G →* G)
    (r : ℕ) : ℕ :=
  Set.ncard {c : MonoidHom.TwistedConjClasses φ | classWeight S ω φ c ≤ r}

/-- Unfolding identity for `twistedConjGrowth`. -/
theorem twistedConjGrowth_apply [Group G] (S : Finset G) (ω : S → ℕ+) (φ : G →* G) (r : ℕ) :
    twistedConjGrowth S ω φ r =
      Set.ncard {c : MonoidHom.TwistedConjClasses φ | classWeight S ω φ c ≤ r} := by rfl

/-- Weighted relative growth function `β_{U ⊂ G, ω_S}(r)`. -/
noncomputable def relativeGrowth [Monoid G] (S : Finset G) (ω : S → ℕ+) (U : Set G)
    (r : ℕ) : ℕ :=
  Set.ncard {g : G | g ∈ U ∧ elemWeight S ω g ≤ r}

/-- Unfolding identity for `relativeGrowth`. -/
theorem relativeGrowth_apply [Monoid G] (S : Finset G) (ω : S → ℕ+) (U : Set G) (r : ℕ) :
    relativeGrowth S ω U r = Set.ncard {g : G | g ∈ U ∧ elemWeight S ω g ≤ r} := by rfl

/-- Weighted standard growth series `B_{G, ω_S}(z) ∈ ℤ⟦z⟧`. -/
noncomputable def standardGrowthSeries [Monoid G] (S : Finset G) (ω : S → ℕ+) :
    PowerSeries ℤ :=
  PowerSeries.mk fun r ↦ (standardGrowth S ω r : ℤ)

/-- Coefficient of `z^r` in `standardGrowthSeries`. -/
@[simp, grind =]
theorem coeff_standardGrowthSeries [Monoid G] (S : Finset G) (ω : S → ℕ+) (r : ℕ) :
    PowerSeries.coeff r (standardGrowthSeries S ω) = (standardGrowth S ω r : ℤ) := by
  simp [standardGrowthSeries]

/-- Weighted `φ`-twisted conjugacy growth series `C^φ_{G, ω_S}(z) ∈ ℤ⟦z⟧`. -/
noncomputable def twistedConjGrowthSeries [Group G] (S : Finset G) (ω : S → ℕ+) (φ : G →* G) :
    PowerSeries ℤ :=
  PowerSeries.mk fun r ↦ (twistedConjGrowth S ω φ r : ℤ)

/-- Coefficient of `z^r` in `twistedConjGrowthSeries`. -/
@[simp, grind =]
theorem coeff_twistedConjGrowthSeries [Group G] (S : Finset G) (ω : S → ℕ+) (φ : G →* G)
    (r : ℕ) :
    PowerSeries.coeff r (twistedConjGrowthSeries S ω φ) = (twistedConjGrowth S ω φ r : ℤ) := by
  simp [twistedConjGrowthSeries]

/-- Weighted relative growth series `B_{U ⊂ G, ω_S}(z) ∈ ℤ⟦z⟧`. -/
noncomputable def relativeGrowthSeries [Monoid G] (S : Finset G) (ω : S → ℕ+) (U : Set G) :
    PowerSeries ℤ :=
  PowerSeries.mk fun r ↦ (relativeGrowth S ω U r : ℤ)

/-- Coefficient of `z^r` in `relativeGrowthSeries`. -/
@[simp, grind =]
theorem coeff_relativeGrowthSeries [Monoid G] (S : Finset G) (ω : S → ℕ+) (U : Set G)
    (r : ℕ) :
    PowerSeries.coeff r (relativeGrowthSeries S ω U) = (relativeGrowth S ω U r : ℤ) := by
  simp [relativeGrowthSeries]

/-- Spherical-to-ball summation identity for an arbitrary weighted set with finite balls. -/
theorem ncard_ball_eq_sum_sphere {α : Type*} (wt : α → ℕ) (U : Set α) (r : ℕ)
    (hfin : {a ∈ U | wt a ≤ r}.Finite) :
    Set.ncard {a ∈ U | wt a ≤ r} = ∑ k ∈ Finset.range (r + 1), Set.ncard {a ∈ U | wt a = k} := by
  induction r with
  | zero => simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.le_zero]
  | succ m ih =>
    have hsplit : {a ∈ U | wt a ≤ m + 1} = {a ∈ U | wt a ≤ m} ∪ {a ∈ U | wt a = m + 1} := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_union]
      refine ⟨fun ⟨ha, hle⟩ ↦ (Nat.lt_or_eq_of_le hle).imp
        (fun h ↦ ⟨ha, Nat.lt_succ_iff.mp h⟩) (fun h ↦ ⟨ha, h⟩),
        fun h ↦ h.elim (fun ⟨ha, hle⟩ ↦ ⟨ha, Nat.le_succ_of_le hle⟩)
          (fun ⟨ha, he⟩ ↦ ⟨ha, he.le⟩)⟩
    have hdisj : Disjoint {a ∈ U | wt a ≤ m} {a ∈ U | wt a = m + 1} :=
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by have := h₁.2; have := h₂.2; omega
    have hfin₁ : {a ∈ U | wt a ≤ m}.Finite :=
      hfin.subset fun _ ha ↦ ⟨ha.1, Nat.le_succ_of_le ha.2⟩
    have hfin₂ : {a ∈ U | wt a = m + 1}.Finite := hfin.subset fun _ ha ↦ ⟨ha.1, ha.2.le⟩
    rw [hsplit, Set.ncard_union_eq hdisj hfin₁ hfin₂, ih hfin₁, ← Finset.sum_range_succ]

/-- Counting a weighted set via a weight-preserving bijection from unique representatives. -/
theorem ncard_ball_eq_sum_rep_sphere {α β : Type*} (wt : α → ℕ) (wt' : β → ℕ)
    (U : Set α) (L : Set β) (f : β → α) (hf : Set.BijOn f L U)
    (hwt : ∀ x ∈ L, wt' x = wt (f x)) (r : ℕ) (hfin : {a ∈ U | wt a ≤ r}.Finite) :
    Set.ncard {a ∈ U | wt a ≤ r} = ∑ k ∈ Finset.range (r + 1), Set.ncard {x ∈ L | wt' x = k} := by
  rw [ncard_ball_eq_sum_sphere wt U r hfin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbij : Set.BijOn f {x ∈ L | wt' x = k} {a ∈ U | wt a = k} :=
    ⟨fun x hx ↦ ⟨hf.mapsTo hx.1, by rw [← hwt x hx.1, hx.2]⟩, hf.injOn.mono fun _ hx ↦ hx.1,
      fun a ha ↦ let ⟨x, hxL, hfx⟩ := hf.surjOn ha.1
        ⟨x, ⟨hxL, (hwt x hxL).trans (hfx.symm ▸ ha.2)⟩, hfx⟩⟩
  refine (Set.ncard_congr (fun x _ ↦ f x) (fun _ hx ↦ hbij.mapsTo hx)
    (fun _ _ hx hy hxy ↦ hbij.injOn hx hy hxy) fun _ ha ↦
      let ⟨x, hx, hfx⟩ := hbij.surjOn ha; ⟨x, hx, hfx⟩).symm

/-- Relative growth equals the cumulative sum of spherical counts of unique geodesics. -/
theorem relativeGrowth_eq_sum_sphere [Monoid G] {S : Finset G} (ω : S → ℕ+)
    (hS : Submonoid.closure (S : Set G) = ⊤) (U : Set G) (L : Set (List S))
    (hbij : Set.BijOn (wordEval (G := G) (S := S)) L U)
    (hgeo : ∀ w ∈ L, wordWeight ω w = elemWeight S ω (wordEval w)) (r : ℕ) :
    relativeGrowth S ω U r = ∑ k ∈ Finset.range (r + 1), Set.ncard {w ∈ L | wordWeight ω w = k} :=
  ncard_ball_eq_sum_rep_sphere (elemWeight S ω) (wordWeight ω) U L wordEval hbij hgeo r
    ((finite_ball ω hS r).subset fun _ hg ↦ hg.2)

/-- Twisted conjugacy growth equals the cumulative sum of spherical counts of unique
minimal-weight representatives. -/
theorem twistedConjGrowth_eq_sum_sphere [Group G] {S : Finset G} (ω : S → ℕ+)
    (hS : Submonoid.closure (S : Set G) = ⊤) (φ : G →* G) (L : Set (List S))
    (hbij : Set.BijOn (fun w ↦ MonoidHom.TwistedConjClasses.mk φ (wordEval w)) L Set.univ)
    (hgeo : ∀ w ∈ L,
      wordWeight ω w = classWeight S ω φ (MonoidHom.TwistedConjClasses.mk φ (wordEval w)))
    (r : ℕ) :
    twistedConjGrowth S ω φ r =
      ∑ k ∈ Finset.range (r + 1), Set.ncard {w ∈ L | wordWeight ω w = k} := by
  have hEq : {c : MonoidHom.TwistedConjClasses φ | classWeight S ω φ c ≤ r} =
      {c ∈ (Set.univ : Set (MonoidHom.TwistedConjClasses φ)) | classWeight S ω φ c ≤ r} := by
    ext c; simp
  rw [twistedConjGrowth_apply, hEq]
  exact ncard_ball_eq_sum_rep_sphere (classWeight S ω φ) (wordWeight ω) Set.univ L
    (fun w ↦ MonoidHom.TwistedConjClasses.mk φ (wordEval w)) hbij hgeo r
    (by simpa [hEq] using finite_twistedConjBall ω hS φ r)

end WeightedGrowth

/-! ### Section 2.3: Fully Characteristic Free Abelian Finite-Index Subgroup -/

section FullyCharacteristic

/-- A subgroup `N ≤ G` is *fully characteristic* if it is invariant under every endomorphism
`φ : G →* G`. -/
def IsFullyCharacteristic {G : Type*} [Group G] (N : Subgroup G) : Prop :=
  ∀ φ : G →* G, N.map φ ≤ N

/-- Characterization of `IsFullyCharacteristic`. -/
@[simp, grind =]
theorem isFullyCharacteristic_iff {G : Type*} [Group G] (N : Subgroup G) :
    IsFullyCharacteristic N ↔ ∀ φ : G →* G, N.map φ ≤ N := Iff.rfl

/-- Applying any endomorphism of `G` preserves membership in a fully characteristic subgroup. -/
theorem IsFullyCharacteristic.map_mem {G : Type*} [Group G] {N : Subgroup G}
    (hfc : IsFullyCharacteristic N) (φ : G →* G) {x : G} (hx : x ∈ N) : φ x ∈ N :=
  hfc φ ⟨x, hx, rfl⟩

/-- Every fully characteristic subgroup is normal. -/
theorem IsFullyCharacteristic.normal {G : Type*} [Group G] {N : Subgroup G}
    (hfc : IsFullyCharacteristic N) : N.Normal :=
  ⟨fun _ hn g ↦ hfc.map_mem (MulAut.conj g).toMonoidHom hn⟩

/-- Transitivity of `Subgroup.FiniteIndex` along `K ≤ H ≤ G`. -/
private theorem finiteIndex_of_le_finiteIndex {G : Type*} [Group G] {K H : Subgroup G}
    (_hKH : K ≤ H) [H.FiniteIndex] [(K.subgroupOf H).FiniteIndex] : K.FiniteIndex := by
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite (H ⧸ K.subgroupOf H) := Subgroup.finite_quotient_of_finiteIndex
  let f : (G ⧸ H) × (H ⧸ K.subgroupOf H) → G ⧸ K := fun p ↦
    (Quotient.out p.1 * ((Quotient.out (s := QuotientGroup.leftRel (K.subgroupOf H)) p.2 :
      H) : G) : G ⧸ K)
  have hsurj : Function.Surjective f := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    let q₁ : G ⧸ H := (g : G ⧸ H)
    let a : H := ⟨(Quotient.out q₁)⁻¹ * g, QuotientGroup.eq.mp (Quotient.out_eq q₁)⟩
    let q₂ : H ⧸ K.subgroupOf H := (a : H ⧸ K.subgroupOf H)
    have hkK : (Quotient.out (s := QuotientGroup.leftRel (K.subgroupOf H)) q₂)⁻¹ * a ∈
        K.subgroupOf H :=
      QuotientGroup.eq.mp (Quotient.out_eq (s := QuotientGroup.leftRel (K.subgroupOf H)) q₂)
    refine ⟨(q₁, q₂), ?_⟩
    dsimp [f]; rw [QuotientGroup.eq]
    have heq : (Quotient.out q₁ *
        ((Quotient.out (s := QuotientGroup.leftRel (K.subgroupOf H)) q₂ : H) : G))⁻¹ * g =
        ((Quotient.out (s := QuotientGroup.leftRel (K.subgroupOf H)) q₂)⁻¹ * a : H).1 := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, a]; group
    rw [heq]; exact hkK
  have : Finite (G ⧸ K) := Finite.of_surjective f hsurj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- A subgroup of a torsion-free subgroup is torsion-free. -/
private theorem isMulTorsionFree_of_le {G : Type*} [Group G] {K H : Subgroup G}
    (hKH : K ≤ H) [hH : IsMulTorsionFree H] : IsMulTorsionFree K :=
  ⟨fun {n} hn {x y} hcomm hpow ↦ Subtype.ext <| by
    have hcomm' : Commute (⟨x.1, hKH x.2⟩ : H) ⟨y.1, hKH y.2⟩ :=
      Subtype.ext (congrArg (Subtype.val : K → G) hcomm.eq)
    have hpow' : (⟨x.1, hKH x.2⟩ : H) ^ n = (⟨y.1, hKH y.2⟩ : H) ^ n :=
      Subtype.ext (by simpa using congrArg (Subtype.val : K → G) hpow)
    exact congrArg (Subtype.val : H → G) (hH.eq_of_pow_eq_pow_of_commute hn hcomm' hpow')⟩

/-- A subgroup of a commutative subgroup is commutative. -/
private theorem isMulCommutative_of_le {G : Type*} [Group G] {K H : Subgroup G}
    (hKH : K ≤ H) [hH : IsMulCommutative H] : IsMulCommutative K :=
  ⟨⟨fun x y ↦ Subtype.ext <| by
    simpa using congrArg (Subtype.val : H → G) (hH.is_comm.comm ⟨x.1, hKH x.2⟩ ⟨y.1, hKH y.2⟩)⟩⟩

/-- Every finitely generated commutative torsion-free group is isomorphic to `ℤ^n`. -/
private theorem exists_mulEquiv_fin_int_of_fg_torsionFree {A : Type*} [Group A]
    [hcomm : IsMulCommutative A] [Group.FG A] [IsMulTorsionFree A] :
    ∃ n : ℕ, Nonempty (A ≃* Multiplicative (Fin n → ℤ)) := by
  let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := hcomm.is_comm.comm }
  have hfgAdd : AddGroup.FG (Additive A) :=
    AddGroup.fg_iff_mul_fg.mpr (inferInstance : Group.FG A)
  have : Module.Finite ℤ (Additive A) := Module.Finite.iff_addGroup_fg.mpr hfgAdd
  have : Module.IsTorsionFree ℤ (Additive A) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r x hrx
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      have hzpow : (Additive.toMul x) ^ r = 1 := by
        simpa [toMul_zsmul] using congrArg Additive.toMul hrx
      have hposPow : ∀ m : ℕ, m ≠ 0 → (Additive.toMul x) ^ m = 1 → x = 0 := fun m hm hpow ↦
        Additive.toMul.injective <| by
          simpa using IsMulTorsionFree.eq_of_pow_eq_pow_of_commute (a := Additive.toMul x) (b := 1)
            hm (Commute.one_right _) (by simpa using hpow)
      by_cases hpos : 0 < r
      · exact hposPow r.toNat (by omega)
          (by rw [← zpow_natCast, Int.toNat_of_nonneg hpos.le]; exact hzpow)
      · exact hposPow (-r).toNat (by omega)
          (by rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_eq_one]
              exact hzpow)
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Additive A)
  let eAdd : Additive A ≃+ (Fin n → ℤ) := b.equivFun.toAddEquiv
  exact ⟨n, ⟨{
    toFun := fun a ↦ Multiplicative.ofAdd (eAdd (Additive.ofMul a))
    invFun := fun v ↦ Additive.toMul (eAdd.symm (Multiplicative.toAdd v))
    left_inv := fun _ ↦ by simp
    right_inv := fun _ ↦ by simp
    map_mul' := fun _ _ ↦ by simp [ofAdd_add] }⟩⟩

/-- Every finitely generated virtually abelian group has a fully characteristic normal
finite-index subgroup isomorphic to `ℤ^n`, with `1 ≤ n` when `G` is infinite
and `n = 0` when `G` is finite. -/
theorem exists_fullyCharacteristic_freeAbelian_finiteIndex {G : Type*} [Group G] [Group.FG G]
    (hva : Group.IsVirtuallyAbelian G) :
    ∃ (n : ℕ) (N : Subgroup G),
      N.Normal ∧ IsFullyCharacteristic N ∧ N.FiniteIndex ∧
      Nonempty (N ≃* Multiplicative (Fin n → ℤ)) ∧
      (Infinite G → 1 ≤ n) ∧ (Finite G → n = 0) := by
  obtain ⟨A, hAcomm, hAfi⟩ := hva
  have : A.FiniteIndex := hAfi; have : Group.FG A := Subgroup.fg_of_index_ne_zero A
  let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := hAcomm.is_comm.comm }
  obtain ⟨K, hKfi, hKtf⟩ := TauCeti.CommGroup.exists_finiteIndex_isMulTorsionFree A
  have : K.FiniteIndex := hKfi
  let B : Subgroup G := K.map A.subtype
  have hBA : B ≤ A := Subgroup.map_subtype_le K
  have : (B.subgroupOf A).FiniteIndex := by
    have hBsub : B.subgroupOf A = K := by ext a; simp [B, Subgroup.mem_subgroupOf]
    rwa [hBsub]
  have : B.FiniteIndex := finiteIndex_of_le_finiteIndex hBA
  have : IsMulCommutative B := isMulCommutative_of_le hBA
  have : IsMulTorsionFree B := ⟨fun {n} hn {x y} hcomm hxy ↦ Subtype.ext <| by
    obtain ⟨a₁, ha₁, h1⟩ := x.2; obtain ⟨a₂, ha₂, h2⟩ := y.2
    have hcomm' : Commute (⟨a₁, ha₁⟩ : K) ⟨a₂, ha₂⟩ :=
      Subtype.ext (Subtype.ext (by simpa [← h1, ← h2] using congrArg Subtype.val hcomm))
    have hpow' : (⟨a₁, ha₁⟩ : K) ^ n = (⟨a₂, ha₂⟩ : K) ^ n :=
      Subtype.ext (Subtype.ext (by simpa [← h1, ← h2] using congrArg Subtype.val hxy))
    simpa [← h1, ← h2] using
      congrArg (fun z : K ↦ (z.1 : G)) (hKtf.eq_of_pow_eq_pow_of_commute hn hcomm' hpow')⟩
  let N₀ : Subgroup G := B.normalCore
  have : N₀.Normal := Subgroup.normalCore_normal B
  have : N₀.FiniteIndex := by
    change B.normalCore.FiniteIndex; rw [Subgroup.normalCore_eq_ker]
    have : Finite (G ⧸ B) := Subgroup.finite_quotient_of_finiteIndex
    exact Subgroup.finiteIndex_ker (MulAction.toPermHom G (G ⧸ B))
  have : Group.FG N₀ := Subgroup.fg_of_index_ne_zero N₀
  have hN₀leB : N₀ ≤ B := Subgroup.normalCore_le B
  have : IsMulCommutative N₀ := isMulCommutative_of_le hN₀leB
  have : IsMulTorsionFree N₀ := isMulTorsionFree_of_le hN₀leB
  let D : ℕ := N₀.index
  have hDne : D ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  let N : Subgroup G := Subgroup.closure {y : G | ∃ g : G, g ^ D = y}
  have hfc : IsFullyCharacteristic N := fun φ ↦ by
    rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩; exact Subgroup.subset_closure ⟨φ g, (map_pow φ g D).symm⟩
  have hNleN₀ : N ≤ N₀ := by
    rw [Subgroup.closure_le]; rintro _ ⟨g, rfl⟩
    have : Finite (G ⧸ N₀) := Subgroup.finite_quotient_of_finiteIndex
    let _ : Fintype (G ⧸ N₀) := Fintype.ofFinite (G ⧸ N₀)
    have hq : (QuotientGroup.mk g : G ⧸ N₀) ^ D = 1 := by
      rw [show D = Fintype.card (G ⧸ N₀) from Nat.card_eq_fintype_card]; exact pow_card_eq_one
    have h1 : ((1 : G) : G ⧸ N₀) = ((g ^ D : G) : G ⧸ N₀) := by
      simpa [QuotientGroup.mk_pow] using hq.symm
    simpa using QuotientGroup.eq.mp h1
  obtain ⟨m, ⟨eN₀⟩⟩ := exists_mulEquiv_fin_int_of_fg_torsionFree (A := N₀)
  let _ : CommGroup N₀ :=
    { (inferInstance : Group N₀) with mul_comm := IsMulCommutative.is_comm.comm }
  let eN₀Add : Additive N₀ ≃+ (Fin m → ℤ) :=
    { toFun := fun x ↦ Multiplicative.toAdd (eN₀ (Additive.toMul x))
      invFun := fun v ↦ Additive.ofMul (eN₀.symm (Multiplicative.ofAdd v))
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp
      map_add' := fun _ _ ↦ by simp [map_mul] }
  let Nsub : Subgroup N₀ := N.subgroupOf N₀
  let Nadd : AddSubgroup (Fin m → ℤ) := Nsub.toAddSubgroup.map eN₀Add.toAddMonoidHom
  have hnsmul_le : (nsmulAddMonoidHom (α := Fin m → ℤ) D).range ≤ Nadd := by
    rintro _ ⟨v, rfl⟩
    refine ⟨D • eN₀Add.symm v, ?_, by simp [map_nsmul]⟩
    exact Subgroup.subset_closure ⟨(eN₀.symm (Multiplicative.ofAdd v)).1, rfl⟩
  have : (nsmulAddMonoidHom (α := Fin m → ℤ) D).range.FiniteIndex :=
    ⟨by rw [AddSubgroup.index_range_nsmul]; exact pow_ne_zero _ hDne⟩
  have : Nadd.FiniteIndex := AddSubgroup.finiteIndex_of_le hnsmul_le
  have : Nsub.FiniteIndex := by
    have : Finite ((Fin m → ℤ) ⧸ Nadd) := AddSubgroup.finite_quotient_of_finiteIndex
    let f : ((Fin m → ℤ) ⧸ Nadd) → N₀ ⧸ Nsub :=
      fun q ↦ QuotientGroup.mk (s := Nsub) (Additive.toMul (eN₀Add.symm q.out))
    have hsurj : Function.Surjective f := fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      let q' : (Fin m → ℤ) ⧸ Nadd := (eN₀Add (Additive.ofMul x) : (Fin m → ℤ) ⧸ Nadd)
      refine ⟨q', ?_⟩; dsimp [f]; rw [QuotientGroup.eq]
      obtain ⟨y, hy, hyEq⟩ := QuotientAddGroup.eq.mp (Quotient.out_eq q')
      change eN₀Add y = -q'.out + eN₀Add (Additive.ofMul x) at hyEq
      have hy' : Additive.ofMul ((Additive.toMul (eN₀Add.symm q'.out))⁻¹ * x) = y :=
        eN₀Add.injective (by rw [hyEq]; simp [map_add, map_neg])
      rwa [← hy'] at hy
    have : Finite (N₀ ⧸ Nsub) := Finite.of_surjective f hsurj
    exact Subgroup.finiteIndex_of_finite_quotient
  have hNfi : N.FiniteIndex := finiteIndex_of_le_finiteIndex hNleN₀
  have : Group.FG N := Subgroup.fg_of_index_ne_zero N
  have : IsMulCommutative N := isMulCommutative_of_le hNleN₀
  have : IsMulTorsionFree N := isMulTorsionFree_of_le hNleN₀
  obtain ⟨n, ⟨eN⟩⟩ := exists_mulEquiv_fin_int_of_fg_torsionFree (A := N)
  refine ⟨n, N, hfc.normal, hfc, hNfi, ⟨eN⟩, ?_, ?_⟩
  · intro _; by_contra hlt; have hn0 : n = 0 := by omega
    subst hn0
    have : Finite N := Finite.of_equiv (Multiplicative (Fin 0 → ℤ)) eN.symm.toEquiv
    have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
    have : Finite G := Finite.of_surjective (fun p : (G ⧸ N) × N ↦ p.1.out * p.2.1) fun g ↦
      ⟨((g : G ⧸ N), ⟨(g : G ⧸ N).out⁻¹ * g, QuotientGroup.eq.mp (Quotient.out_eq _)⟩),
        by dsimp; group⟩
    exact not_finite G
  · intro _
    have : Finite (Fin n → ℤ) := Finite.of_equiv N (eN.toEquiv.trans Multiplicative.toAdd)
    by_contra hn0
    have : Infinite (Fin n → ℤ) := Infinite.of_injective (fun z : ℤ ↦ fun _ : Fin n ↦ z)
      fun _ _ hab ↦ congrFun hab ⟨0, Nat.pos_of_ne_zero hn0⟩
    exact not_finite (Fin n → ℤ)

end FullyCharacteristic

/-! ### Section 2.3: Subgroup-Transversal Normal Form and Group Presentations -/

section Presentation

/-- Alphabet `B^{±1} ∪ T` of basis generators, their inverses, and transversal elements. -/
inductive GenTransSymbol (n D : ℕ) : Type
  | basisPos (i : Fin n)
  | basisNeg (i : Fin n)
  | trans (j : Fin D)
  deriving DecidableEq

/-- Equivalence between `GenTransSymbol n D` and `Fin n ⊕ Fin n ⊕ Fin D`. -/
def GenTransSymbol.equivSum (n D : ℕ) : GenTransSymbol n D ≃ (Fin n ⊕ Fin n ⊕ Fin D) where
  toFun
    | .basisPos i => Sum.inl i
    | .basisNeg i => Sum.inr (Sum.inl i)
    | .trans j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl i => .basisPos i
    | Sum.inr (Sum.inl i) => .basisNeg i
    | Sum.inr (Sum.inr j) => .trans j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | (i | j) <;> rfl

/-- Computable `Fintype` instance on `GenTransSymbol n D`. -/
instance GenTransSymbol.instFintype (n D : ℕ) : Fintype (GenTransSymbol n D) :=
  Fintype.ofEquiv _ (GenTransSymbol.equivSum n D).symm

/-- A subgroup-transversal normal form word `e_1^{a_1} ⋯ e_n^{a_n} t_j`. -/
structure NormalFormWord (n D : ℕ) : Type where
  /-- Coordinate vector `(a_1, …, a_n) ∈ ℤ^n` in the chosen basis of `ℤ^n`. -/
  coords : Fin n → ℤ
  /-- Transversal index `j ∈ Fin D`. -/
  transIdx : Fin D

/-- Extensionality for `NormalFormWord`. -/
@[ext]
theorem NormalFormWord.ext {n D : ℕ} {u v : NormalFormWord n D}
    (hc : u.coords = v.coords) (ht : u.transIdx = v.transIdx) : u = v := by
  cases u; cases v; cases hc; cases ht; rfl

/-- Decidable equality on `NormalFormWord n D`. -/
instance NormalFormWord.instDecidableEq (n D : ℕ) : DecidableEq (NormalFormWord n D) :=
  fun u v ↦ decidable_of_iff (u.coords = v.coords ∧ u.transIdx = v.transIdx)
    ⟨fun ⟨hc, ht⟩ ↦ NormalFormWord.ext hc ht, fun h ↦ by cases h; exact ⟨rfl, rfl⟩⟩

/-- Convert a `NormalFormWord` into the corresponding word in
`({e_1}^* ∪ {e_1⁻¹}^*) ⋯ ({e_n}^* ∪ {e_n⁻¹}^*) T`. -/
def NormalFormWord.toSymbolList {n D : ℕ} (w : NormalFormWord n D) :
    List (GenTransSymbol n D) :=
  ((List.finRange n).flatMap fun i ↦
    if 0 ≤ w.coords i then List.replicate (w.coords i).toNat (.basisPos i)
    else List.replicate (-w.coords i).toNat (.basisNeg i)) ++ [.trans w.transIdx]

/-- A fully characteristic finite-index free abelian normal subgroup `N ≃* ℤ^n` together with a
right transversal `t : Fin D → G` satisfying `t 0 = 1`. -/
structure SubgroupTransversal (G : Type*) [Group G] (n D : ℕ) where
  /-- Positivity of the subgroup index `D`. -/
  indexPos : 0 < D
  /-- The finite-index normal free abelian subgroup `N ≤ G`. -/
  subgroup : Subgroup G
  /-- Normality of `N` in `G`. -/
  normal : subgroup.Normal
  /-- Full characteristicity of `N` in `G`. -/
  fullyCharacteristic : IsFullyCharacteristic subgroup
  /-- Chosen `ℤ`-basis isomorphism `N ≃* Multiplicative (Fin n → ℤ)`. -/
  basisEquiv : subgroup ≃* Multiplicative (Fin n → ℤ)
  /-- Right coset transversal `T = {t_0, …, t_{D-1}}` for `N` in `G`. -/
  trans : Fin D → G
  /-- The identity element represents the identity coset: `t_0 = 1_G`. -/
  trans_zero : trans ⟨0, indexPos⟩ = 1
  /-- Unique subgroup-transversal decomposition `g = x_g * t_g`. -/
  unique_decomp : ∀ g : G, ∃! p : (Fin n → ℤ) × Fin D,
    g = (basisEquiv.symm (Multiplicative.ofAdd p.1) : G) * trans p.2

namespace SubgroupTransversal

variable {G : Type*} [Group G] {n D : ℕ} (st : SubgroupTransversal G n D)

/-- The identity transversal index `0 : Fin D`. -/
def idTrans : Fin D := ⟨0, st.indexPos⟩
/-- The subgroup `st.subgroup` is commutative. -/
instance instIsMulCommutative : IsMulCommutative st.subgroup :=
  ⟨⟨fun _ _ ↦ st.basisEquiv.injective (by simp [map_mul, mul_comm])⟩⟩

/-- Evaluate a coordinate vector `v : Fin n → ℤ` as an element of `st.subgroup ≤ G`. -/
def evalCoords (v : Fin n → ℤ) : G := (st.basisEquiv.symm (Multiplicative.ofAdd v) : G)
/-- Applied unfolding identity for `SubgroupTransversal.evalCoords`. -/
theorem evalCoords_apply (v : Fin n → ℤ) :
    st.evalCoords v = (st.basisEquiv.symm (Multiplicative.ofAdd v) : G) := by rfl
/-- Every `evalCoords v` lies in `st.subgroup`. -/
@[simp]
theorem evalCoords_mem (v : Fin n → ℤ) : st.evalCoords v ∈ st.subgroup :=
  (st.basisEquiv.symm (Multiplicative.ofAdd v)).2
/-- `evalCoords 0 = 1`. -/
@[simp, grind =]
theorem evalCoords_zero : st.evalCoords 0 = 1 := by simp [evalCoords]
/-- `evalCoords` converts vector addition into group multiplication. -/
@[simp, grind =]
theorem evalCoords_add (u v : Fin n → ℤ) :
    st.evalCoords (u + v) = st.evalCoords u * st.evalCoords v := by
  simp [evalCoords, ofAdd_add, map_mul]
/-- `evalCoords` converts negation into group inversion. -/
@[simp, grind =]
theorem evalCoords_neg (v : Fin n → ℤ) :
    st.evalCoords (-v) = (st.evalCoords v)⁻¹ := by simp [evalCoords, ofAdd_neg, map_inv]
/-- `evalCoords` converts integer scalar multiplication into integer powers. -/
theorem evalCoords_zsmul (k : ℤ) (v : Fin n → ℤ) :
    st.evalCoords (k • v) = (st.evalCoords v) ^ k := by
  rw [evalCoords, ofAdd_zsmul, map_zpow, Subgroup.coe_zpow]; rfl
/-- `evalCoords` converts natural scalar multiplication into natural powers. -/
theorem evalCoords_nsmul (k : ℕ) (v : Fin n → ℤ) :
    st.evalCoords (k • v) = (st.evalCoords v) ^ k := by
  rw [evalCoords, ofAdd_nsmul, map_pow, Subgroup.coe_pow]; rfl
/-- `evalCoords` is injective. -/
theorem evalCoords_injective : Function.Injective st.evalCoords := fun _ _ huv ↦
  Multiplicative.ofAdd.injective (st.basisEquiv.symm.injective (Subtype.ext huv))
/-- Every element of `st.subgroup` is `evalCoords v` for some `v`. -/
theorem exists_evalCoords_eq {x : G} (hx : x ∈ st.subgroup) :
    ∃ v : Fin n → ℤ, st.evalCoords v = x :=
  ⟨Multiplicative.toAdd (st.basisEquiv ⟨x, hx⟩), by simp [evalCoords]⟩

/-- Evaluate a `NormalFormWord` in `G`. -/
def evalNF (w : NormalFormWord n D) : G := st.evalCoords w.coords * st.trans w.transIdx
/-- Applied unfolding identity for `SubgroupTransversal.evalNF`. -/
theorem evalNF_apply (w : NormalFormWord n D) :
    st.evalNF w = st.evalCoords w.coords * st.trans w.transIdx := by rfl
/-- `evalNF` is injective. -/
theorem evalNF_injective : Function.Injective st.evalNF := fun u v huv ↦ by
  have hp := (st.unique_decomp (st.evalNF u)).unique (y₁ := (u.coords, u.transIdx))
    (y₂ := (v.coords, v.transIdx)) rfl huv
  exact NormalFormWord.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

/-- Evaluate a symbol from `B^{±1} ∪ T` in `G`. -/
def evalSymbol : GenTransSymbol n D → G
  | .basisPos i => st.evalCoords (Pi.single i 1)
  | .basisNeg i => st.evalCoords (Pi.single i (-1))
  | .trans j => st.trans j
/-- Evaluation of `.basisPos i`. -/
@[simp, grind =]
theorem evalSymbol_basisPos (i : Fin n) :
    st.evalSymbol (.basisPos i) = st.evalCoords (Pi.single i 1) := by rfl
/-- Evaluation of `.basisNeg i`. -/
@[simp, grind =]
theorem evalSymbol_basisNeg (i : Fin n) :
    st.evalSymbol (.basisNeg i) = st.evalCoords (Pi.single i (-1)) := by rfl
/-- Evaluation of `.trans j`. -/
@[simp, grind =]
theorem evalSymbol_trans (j : Fin D) : st.evalSymbol (.trans j) = st.trans j := by rfl

/-- Evaluate a word in `(B^{±1} ∪ T)^*` in `G`. -/
def evalSymbolList (w : List (GenTransSymbol n D)) : G := (w.map st.evalSymbol).prod
/-- `evalSymbolList [] = 1`. -/
@[simp, grind =]
theorem evalSymbolList_nil : st.evalSymbolList [] = 1 := by rfl
/-- `evalSymbolList (s :: w) = st.evalSymbol s * st.evalSymbolList w`. -/
@[simp, grind =]
theorem evalSymbolList_cons (s : GenTransSymbol n D) (w : List (GenTransSymbol n D)) :
    st.evalSymbolList (s :: w) = st.evalSymbol s * st.evalSymbolList w := by simp [evalSymbolList]
/-- `evalSymbolList (w₁ ++ w₂) = st.evalSymbolList w₁ * st.evalSymbolList w₂`. -/
@[simp, grind =]
theorem evalSymbolList_append (w₁ w₂ : List (GenTransSymbol n D)) :
    st.evalSymbolList (w₁ ++ w₂) = st.evalSymbolList w₁ * st.evalSymbolList w₂ := by
  simp [evalSymbolList]

/-- Evaluating `w.toSymbolList` in `G` recovers `st.evalNF w`. -/
theorem evalSymbolList_toSymbolList (w : NormalFormWord n D) :
    st.evalSymbolList w.toSymbolList = st.evalNF w := by
  rw [NormalFormWord.toSymbolList, evalSymbolList_append,
    show st.evalSymbolList [.trans w.transIdx] = st.trans w.transIdx by simp [evalSymbolList],
    evalNF_apply]
  congr 1
  have hpiece : ∀ i : Fin n,
      st.evalSymbolList (if 0 ≤ w.coords i then
          List.replicate (w.coords i).toNat (.basisPos i)
        else List.replicate (-w.coords i).toNat (.basisNeg i)) =
        st.evalCoords (Pi.single i (w.coords i)) := fun i ↦ by
    split_ifs with hi
    · rw [evalSymbolList, List.map_replicate, List.prod_replicate, evalSymbol_basisPos,
        ← evalCoords_nsmul]
      congr 1; ext k; by_cases hk : k = i
      · subst hk; simp [Int.toNat_of_nonneg hi]
      · simp [Pi.single_eq_of_ne hk]
    · rw [evalSymbolList, List.map_replicate, List.prod_replicate, evalSymbol_basisNeg,
        ← evalCoords_nsmul]
      congr 1; ext k; by_cases hk : k = i
      · subst hk; have := Int.toNat_of_nonneg (a := -w.coords k) (by omega)
        simp only [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_neg, mul_one]; omega
      · simp [Pi.single_eq_of_ne hk]
  have hflat : ∀ l : List (Fin n),
      st.evalSymbolList (l.flatMap fun i ↦
        if 0 ≤ w.coords i then List.replicate (w.coords i).toNat (.basisPos i)
        else List.replicate (-w.coords i).toNat (.basisNeg i)) =
        st.evalCoords (l.map fun i ↦ Pi.single i (w.coords i)).sum := fun l ↦ by
    induction l with
    | nil => simp
    | cons i _ ih =>
      rw [List.flatMap_cons, evalSymbolList_append, hpiece, ih, List.map_cons, List.sum_cons,
        evalCoords_add]
  rw [hflat]; congr 1
  rw [show ((List.finRange n).map fun i ↦ Pi.single i (w.coords i)).sum =
      ∑ i : Fin n, Pi.single i (w.coords i) by
    rw [Finset.sum_eq_multiset_sum]; simp [Finset.univ, Fintype.elems, List.finRange]]
  ext k; simp [Finset.sum_apply, Pi.single_apply]

/-- The unique normal form of an element `g : G`. -/
noncomputable def normalForm (g : G) : NormalFormWord n D :=
  ⟨(st.unique_decomp g).choose.1, (st.unique_decomp g).choose.2⟩

/-- Coordinate part `x_g ∈ ℤ^n` in `g = x_g * t_g`. -/
noncomputable def coords (g : G) : Fin n → ℤ := (st.normalForm g).coords

/-- Unfolding identity for `SubgroupTransversal.coords`. -/
theorem coords_apply (g : G) : st.coords g = (st.normalForm g).coords := by rfl

/-- Transversal index of `g` in `g = x_g * t_g`. -/
noncomputable def transIdx (g : G) : Fin D := (st.normalForm g).transIdx

/-- Unfolding identity for `SubgroupTransversal.transIdx`. -/
theorem transIdx_apply (g : G) : st.transIdx g = (st.normalForm g).transIdx := by rfl

/-- Transversal representative `t_g ∈ T` in `g = x_g * t_g`. -/
noncomputable def transRep (g : G) : G := st.trans (st.transIdx g)

/-- Unfolding identity for `SubgroupTransversal.transRep`. -/
theorem transRep_apply (g : G) : st.transRep g = st.trans (st.transIdx g) := by rfl

/-- Every `g : G` equals the evaluation of its normal form: `g = x_g * t_g`. -/
@[simp]
theorem evalNF_normalForm (g : G) : st.evalNF (st.normalForm g) = g :=
  ((st.unique_decomp g).choose_spec.1).symm

/-- Explicit decomposition identity `st.evalCoords (st.coords g) * st.transRep g = g`. -/
theorem evalCoords_mul_transRep (g : G) :
    st.evalCoords (st.coords g) * st.transRep g = g := st.evalNF_normalForm g

/-- Taking the normal form of `st.evalNF w` recovers `w`. -/
@[simp]
theorem normalForm_evalNF (w : NormalFormWord n D) : st.normalForm (st.evalNF w) = w :=
  st.evalNF_injective (st.evalNF_normalForm (st.evalNF w))

/-- `st.normalForm g = w` if and only if `g = st.evalNF w`. -/
theorem normalForm_eq_iff (g : G) (w : NormalFormWord n D) :
    st.normalForm g = w ↔ g = st.evalNF w :=
  ⟨fun h ↦ by rw [← st.evalNF_normalForm g, h], fun h ↦ by rw [h, st.normalForm_evalNF]⟩

/-- Two elements have the same transversal index iff they lie in the same `st.subgroup`-coset. -/
theorem transIdx_eq_iff (g₁ g₂ : G) :
    st.transIdx g₁ = st.transIdx g₂ ↔ g₁ * g₂⁻¹ ∈ st.subgroup := by
  constructor
  · intro h
    have h1 := st.evalCoords_mul_transRep g₁; have h2 := st.evalCoords_mul_transRep g₂
    have ht : st.transRep g₁ = st.transRep g₂ := congrArg st.trans h
    have hcalc : g₁ * g₂⁻¹ =
        st.evalCoords (st.coords g₁) * (st.evalCoords (st.coords g₂))⁻¹ := by
      calc g₁ * g₂⁻¹ = (st.evalCoords (st.coords g₁) * st.transRep g₁) *
            (st.evalCoords (st.coords g₂) * st.transRep g₂)⁻¹ := by rw [h1, h2]
        _ = st.evalCoords (st.coords g₁) * (st.evalCoords (st.coords g₂))⁻¹ := by rw [ht]; group
    rw [hcalc]
    exact st.subgroup.mul_mem (st.evalCoords_mem _) (st.subgroup.inv_mem (st.evalCoords_mem _))
  · intro hmem
    obtain ⟨v, hv⟩ := st.exists_evalCoords_eq hmem
    have hg1 : g₁ = st.evalNF ⟨v + st.coords g₂, st.transIdx g₂⟩ := by
      rw [evalNF_apply]; dsimp only
      rw [evalCoords_add, hv, mul_assoc, ← transRep_apply, st.evalCoords_mul_transRep g₂]; group
    have hnf : st.normalForm g₁ = ⟨v + st.coords g₂, st.transIdx g₂⟩ :=
      (st.normalForm_eq_iff g₁ _).mpr hg1
    simpa [transIdx] using congrArg NormalFormWord.transIdx hnf

/-- Multiplying on the left by an element of `st.subgroup` preserves `transIdx`. -/
theorem transIdx_mul_left_of_mem {x : G} (hx : x ∈ st.subgroup) (g : G) :
    st.transIdx (x * g) = st.transIdx g := by
  rw [st.transIdx_eq_iff]; simpa [mul_assoc] using hx

/-- The transversal index of `1` is `0`. -/
@[simp]
theorem transIdx_one : st.transIdx 1 = st.idTrans := by
  have hnf : st.normalForm 1 = ⟨0, st.idTrans⟩ := (st.normalForm_eq_iff 1 _).mpr (by
    rw [evalNF_apply]; dsimp only; rw [evalCoords_zero, one_mul, idTrans, st.trans_zero])
  exact congrArg NormalFormWord.transIdx hnf

/-- The transversal representative of `t_j` is `t_j`. -/
@[simp]
theorem transIdx_trans (j : Fin D) : st.transIdx (st.trans j) = j := by
  have hnf : st.normalForm (st.trans j) = ⟨0, j⟩ := (st.normalForm_eq_iff (st.trans j) _).mpr (by
    rw [evalNF_apply]; dsimp only; rw [evalCoords_zero, one_mul])
  exact congrArg NormalFormWord.transIdx hnf

/-- `st.transIdx h = st.transIdx u` iff `st.transRep h ∈ u · st.subgroup`. -/
theorem transIdx_eq_iff_transRep_mem_coset (h u : G) :
    st.transIdx h = st.transIdx u ↔ ∃ z ∈ st.subgroup, st.transRep h = u * z := by
  rw [st.transIdx_eq_iff]
  constructor
  · intro hmem
    have htu : st.transRep h * u⁻¹ ∈ st.subgroup := by
      have hh : st.transRep h = (st.evalCoords (st.coords h))⁻¹ * h := by
        have := st.evalCoords_mul_transRep h
        calc st.transRep h = (st.evalCoords (st.coords h))⁻¹ *
              (st.evalCoords (st.coords h) * st.transRep h) := by group
          _ = (st.evalCoords (st.coords h))⁻¹ * h := by rw [this]
      rw [hh, mul_assoc]
      exact st.subgroup.mul_mem (st.subgroup.inv_mem (st.evalCoords_mem _)) hmem
    refine ⟨u⁻¹ * st.transRep h, ?_, by group⟩
    simpa [mul_assoc] using st.normal.conj_mem' _ htu u
  · rintro ⟨z, hz, htz⟩
    rw [show h = st.evalCoords (st.coords h) * (u * z) by rw [← htz, st.evalCoords_mul_transRep],
      mul_assoc]
    exact st.subgroup.mul_mem (st.evalCoords_mem _) (st.normal.conj_mem _ hz u)

/-- Every `SubgroupTransversal` gives a finite-index subgroup. -/
theorem finiteIndex : st.subgroup.FiniteIndex := by
  have hsurj : Function.Surjective (fun j : Fin D ↦ (st.trans j : G ⧸ st.subgroup)) := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨st.transIdx g, QuotientGroup.eq.mpr ?_⟩
    have hg := st.evalCoords_mul_transRep g
    change (st.transRep g)⁻¹ * g ∈ st.subgroup
    rw [show (st.transRep g)⁻¹ * g =
        (st.transRep g)⁻¹ * st.evalCoords (st.coords g) * st.transRep g by
      calc (st.transRep g)⁻¹ * g = (st.transRep g)⁻¹ *
            (st.evalCoords (st.coords g) * st.transRep g) := by rw [hg]
        _ = _ := by group]
    exact st.normal.conj_mem' _ (st.evalCoords_mem _) (st.transRep g)
  have : Finite (G ⧸ st.subgroup) := Finite.of_surjective _ hsurj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Any monoid endomorphism `ψ : G →* G` whose action on basis vectors matches the columns of
`M` satisfies `st.evalCoords (M.mulVec v) = ψ (st.evalCoords v)`. -/
theorem evalCoords_mulVec_eq (ψ : G →* G) (M : Matrix (Fin n) (Fin n) ℤ)
    (hcol : ∀ i : Fin n, st.evalCoords (fun k ↦ M k i) = ψ (st.evalCoords (Pi.single i 1)))
    (v : Fin n → ℤ) : st.evalCoords (M.mulVec v) = ψ (st.evalCoords v) := by
  have hlin : ∀ (s : Finset (Fin n)),
      st.evalCoords (fun k ↦ ∑ i ∈ s, M k i * v i) =
        ψ (st.evalCoords (∑ i ∈ s, v i • Pi.single i (1 : ℤ))) := fun s ↦ by
    classical
    refine Finset.induction_on s ?_ fun i s' hi ih ↦ ?_
    · have h0 : (fun _ : Fin n ↦ (0 : ℤ)) = 0 := rfl
      simp [h0]
    · have h1 : (fun k ↦ ∑ a ∈ insert i s', M k a * v a) =
          v i • (fun k ↦ M k i) + (fun k ↦ ∑ a ∈ s', M k a * v a) := by
        ext k; simp [Finset.sum_insert hi, mul_comm]
      rw [h1, st.evalCoords_add, st.evalCoords_zsmul, ih, hcol, Finset.sum_insert hi,
        st.evalCoords_add, st.evalCoords_zsmul, map_mul, map_zpow]
  have hv : ∑ i : Fin n, v i • Pi.single i (1 : ℤ) = v := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hmv : M.mulVec v = fun k ↦ ∑ i : Fin n, M k i * v i := by
    ext k; simp [Matrix.mulVec, dotProduct]
  rw [hmv, hlin Finset.univ, hv]

end SubgroupTransversal

/-- Finite computable input describing a virtually abelian group `G`, an endomorphism `φ`, a
finite generating set `S`, and a weight function `ω`. -/
structure VirtuallyAbelianPresentation : Type where
  /-- Rank `n` of the fully characteristic finite-index subgroup `ℤ^n`. -/
  rank : ℕ
  /-- Index `D = [G : ℤ^n]`. -/
  index : ℕ
  /-- Positivity `0 < D` so `0 : Fin D` indexes the identity coset representative `1_G`. -/
  indexPos : 0 < index
  /-- Multiplication table `f : (B^{±1} ∪ T) × (B^{±1} ∪ T) → NormalFormWord`. -/
  mulTable : GenTransSymbol rank index → GenTransSymbol rank index → NormalFormWord rank index
  /-- Endomorphism table `φ : (B^{±1} ∪ T) → NormalFormWord`. -/
  endoTable : GenTransSymbol rank index → NormalFormWord rank index
  /-- Number of generators in `S`. -/
  numGens : ℕ
  /-- Generators of `S` represented as words over `B^{±1} ∪ T`. -/
  genWords : Fin numGens → List (GenTransSymbol rank index)
  /-- Positive weights on the generators of `S`. -/
  genWeights : Fin numGens → ℕ+

namespace VirtuallyAbelianPresentation

variable (P : VirtuallyAbelianPresentation)

/-- The identity transversal index `0 : Fin P.index`. -/
def idTrans : Fin P.index := ⟨0, P.indexPos⟩
/-- The identity normal form word `(0, 0)`. -/
def oneNF : NormalFormWord P.rank P.index := ⟨0, P.idTrans⟩
/-- Computable `n × n` integer matrix of conjugation `τ_{t_j}` on `ℤ^n`, read from `mulTable`. -/
def conjMatrix (j : Fin P.index) : Matrix (Fin P.rank) (Fin P.rank) ℤ :=
  Matrix.of fun k i ↦ (P.mulTable (.trans j) (.basisPos i)).coords k
/-- Entry formula for `conjMatrix`. -/
@[simp, grind =]
theorem conjMatrix_apply (j : Fin P.index) (k i : Fin P.rank) :
    P.conjMatrix j k i = (P.mulTable (.trans j) (.basisPos i)).coords k := by rfl
/-- Computable normal form of `t_{j₁} * t_{j₂}`, read from `mulTable`. -/
def transMul (j₁ j₂ : Fin P.index) : NormalFormWord P.rank P.index :=
  P.mulTable (.trans j₁) (.trans j₂)
/-- Unfolding identity for `transMul`. -/
theorem transMul_apply (j₁ j₂ : Fin P.index) :
    P.transMul j₁ j₂ = P.mulTable (.trans j₁) (.trans j₂) := by rfl
/-- Computable `n × n` integer matrix of `φ|_{ℤ^n}`, read from `endoTable`. -/
def endoMatrix : Matrix (Fin P.rank) (Fin P.rank) ℤ :=
  Matrix.of fun k i ↦ (P.endoTable (.basisPos i)).coords k
/-- Entry formula for `endoMatrix`. -/
@[simp, grind =]
theorem endoMatrix_apply (k i : Fin P.rank) :
    P.endoMatrix k i = (P.endoTable (.basisPos i)).coords k := by rfl
/-- Computable normal form of `φ(t_j)`, read from `endoTable`. -/
def endoTrans (j : Fin P.index) : NormalFormWord P.rank P.index := P.endoTable (.trans j)
/-- Unfolding identity for `endoTrans`. -/
theorem endoTrans_apply (j : Fin P.index) : P.endoTrans j = P.endoTable (.trans j) := by rfl
/-- Computable product of two normal form words in `P`. -/
def mulNormalForm (u v : NormalFormWord P.rank P.index) : NormalFormWord P.rank P.index :=
  let prodT := P.transMul u.transIdx v.transIdx
  ⟨u.coords + (P.conjMatrix u.transIdx).mulVec v.coords + prodT.coords, prodT.transIdx⟩
/-- Unfolding identity for `mulNormalForm`. -/
theorem mulNormalForm_apply (u v : NormalFormWord P.rank P.index) :
    P.mulNormalForm u v =
      ⟨u.coords + (P.conjMatrix u.transIdx).mulVec v.coords +
          (P.transMul u.transIdx v.transIdx).coords,
        (P.transMul u.transIdx v.transIdx).transIdx⟩ := by rfl
/-- Computable inverse transversal index: the unique `k` with `(t_j * t_k)` in `ℤ^n`. -/
def invTransIdx (j : Fin P.index) : Fin P.index :=
  ((List.finRange P.index).find? fun k ↦ (P.transMul j k).transIdx == P.idTrans).getD P.idTrans
/-- Computable inverse of a normal form word in `P`. -/
def invNormalForm (u : NormalFormWord P.rank P.index) : NormalFormWord P.rank P.index :=
  let k := P.invTransIdx u.transIdx
  ⟨(P.conjMatrix k).mulVec (-((P.transMul u.transIdx k).coords + u.coords)), k⟩
/-- Unfolding identity for `invNormalForm`. -/
theorem invNormalForm_apply (u : NormalFormWord P.rank P.index) :
    P.invNormalForm u =
      ⟨(P.conjMatrix (P.invTransIdx u.transIdx)).mulVec
          (-((P.transMul u.transIdx (P.invTransIdx u.transIdx)).coords + u.coords)),
        P.invTransIdx u.transIdx⟩ := by rfl
/-- Computable normal form of a single symbol in `B^{±1} ∪ T`. -/
def evalSymbol : GenTransSymbol P.rank P.index → NormalFormWord P.rank P.index
  | .basisPos i => ⟨Pi.single i 1, P.idTrans⟩
  | .basisNeg i => ⟨Pi.single i (-1), P.idTrans⟩
  | .trans j => ⟨0, j⟩
/-- Computable normal form of a word in `(B^{±1} ∪ T)^*`. -/
def evalSymbolList (w : List (GenTransSymbol P.rank P.index)) :
    NormalFormWord P.rank P.index :=
  w.foldl (fun acc s ↦ P.mulNormalForm acc (P.evalSymbol s)) P.oneNF
/-- Computable action of the endomorphism `φ` on a normal form word. -/
def applyEndo (u : NormalFormWord P.rank P.index) : NormalFormWord P.rank P.index :=
  let et := P.endoTrans u.transIdx
  ⟨P.endoMatrix.mulVec u.coords + et.coords, et.transIdx⟩
/-- Unfolding identity for `applyEndo`. -/
theorem applyEndo_apply (u : NormalFormWord P.rank P.index) :
    P.applyEndo u =
      ⟨P.endoMatrix.mulVec u.coords + (P.endoTrans u.transIdx).coords,
        (P.endoTrans u.transIdx).transIdx⟩ := by rfl

end VirtuallyAbelianPresentation

/-- A faithful realization connecting a finite presentation `P` to `(G, φ, S, ω)`. -/
structure Realizes (P : VirtuallyAbelianPresentation) (G : Type*) [Group G]
    (φ : G →* G) (S : Finset G) (ω : S → ℕ+) where
  /-- The underlying subgroup-transversal decomposition of `G`. -/
  decomp : SubgroupTransversal G P.rank P.index
  /-- Agreement of `P.mulTable` with multiplication in `G`. -/
  mulTable_eq : ∀ a b : GenTransSymbol P.rank P.index,
    decomp.evalNF (P.mulTable a b) = decomp.evalSymbol a * decomp.evalSymbol b
  /-- Agreement of `P.endoTable` with the endomorphism `φ`. -/
  endoTable_eq : ∀ a : GenTransSymbol P.rank P.index,
    decomp.evalNF (P.endoTable a) = φ (decomp.evalSymbol a)
  /-- Every generator word evaluates into `S`. -/
  genWords_mem : ∀ i : Fin P.numGens, decomp.evalSymbolList (P.genWords i) ∈ S
  /-- Every element of `S` is realized by some generator word. -/
  genWords_surj : ∀ s : S, ∃ i : Fin P.numGens, decomp.evalSymbolList (P.genWords i) = s.1
  /-- Agreement of `P.genWeights` with the weight function `ω`. -/
  genWeights_eq : ∀ i : Fin P.numGens,
    P.genWeights i = ω ⟨decomp.evalSymbolList (P.genWords i), genWords_mem i⟩

/-- Proposition asserting that `P` faithfully describes `(G, φ, S, ω)`. -/
def Describes (P : VirtuallyAbelianPresentation) (G : Type*) [Group G]
    (φ : G →* G) (S : Finset G) (ω : S → ℕ+) : Prop :=
  Nonempty (Realizes P G φ S ω)

/-- Characterization of `Describes`. -/
@[simp, grind =]
theorem describes_iff (P : VirtuallyAbelianPresentation) (G : Type*) [Group G]
    (φ : G →* G) (S : Finset G) (ω : S → ℕ+) :
    Describes P G φ S ω ↔ Nonempty (Realizes P G φ S ω) := Iff.rfl

namespace Realizes

variable {P : VirtuallyAbelianPresentation} {G : Type*} [Group G]
  {φ : G →* G} {S : Finset G} {ω : S → ℕ+}

/-- Correctness of `P.transMul`. -/
theorem evalNF_transMul (R : Realizes P G φ S ω) (j₁ j₂ : Fin P.index) :
    R.decomp.evalNF (P.transMul j₁ j₂) = R.decomp.trans j₁ * R.decomp.trans j₂ :=
  R.mulTable_eq (.trans j₁) (.trans j₂)

/-- Correctness of `P.endoTrans`. -/
theorem evalNF_endoTrans (R : Realizes P G φ S ω) (j : Fin P.index) :
    R.decomp.evalNF (P.endoTrans j) = φ (R.decomp.trans j) :=
  R.endoTable_eq (.trans j)

/-- Correctness of `P.conjMatrix j`: multiplying by `conjMatrix j` computes `τ_{t_j}` on `ℤ^n`. -/
theorem evalCoords_conjMatrix (R : Realizes P G φ S ω) (j : Fin P.index) (v : Fin P.rank → ℤ) :
    R.decomp.evalCoords ((P.conjMatrix j).mulVec v) =
      R.decomp.trans j * R.decomp.evalCoords v * (R.decomp.trans j)⁻¹ := by
  refine R.decomp.evalCoords_mulVec_eq (MulAut.conj (R.decomp.trans j)).toMonoidHom
    (P.conjMatrix j) (fun i ↦ ?_) v
  have hmul := R.mulTable_eq (.trans j) (.basisPos i)
  simp only [SubgroupTransversal.evalSymbol_trans,
    SubgroupTransversal.evalSymbol_basisPos] at hmul
  obtain ⟨c, hc⟩ := R.decomp.exists_evalCoords_eq
    (R.decomp.normal.conj_mem _ (R.decomp.evalCoords_mem (Pi.single i 1)) (R.decomp.trans j))
  have hnf : R.decomp.evalNF (P.mulTable (.trans j) (.basisPos i)) = R.decomp.evalNF ⟨c, j⟩ := by
    rw [hmul, SubgroupTransversal.evalNF_apply]; dsimp only; rw [hc]; group
  have hcoords : (P.mulTable (.trans j) (.basisPos i)).coords = c :=
    congrArg NormalFormWord.coords (R.decomp.evalNF_injective hnf)
  simpa [VirtuallyAbelianPresentation.conjMatrix_apply, hcoords, MulAut.conj_apply] using hc

/-- Correctness of `P.endoMatrix`: multiplying by `endoMatrix` computes `φ|_{ℤ^n}`. -/
theorem evalCoords_endoMatrix (R : Realizes P G φ S ω) (v : Fin P.rank → ℤ) :
    R.decomp.evalCoords (P.endoMatrix.mulVec v) = φ (R.decomp.evalCoords v) := by
  refine R.decomp.evalCoords_mulVec_eq φ P.endoMatrix (fun i ↦ ?_) v
  have he := R.endoTable_eq (.basisPos i)
  simp only [SubgroupTransversal.evalSymbol_basisPos] at he
  obtain ⟨c, hc⟩ := R.decomp.exists_evalCoords_eq
    (R.decomp.fullyCharacteristic.map_mem φ (R.decomp.evalCoords_mem (Pi.single i 1)))
  have hnf : R.decomp.evalNF (P.endoTable (.basisPos i)) =
      R.decomp.evalNF ⟨c, R.decomp.idTrans⟩ := by
    rw [he, SubgroupTransversal.evalNF_apply]; dsimp only
    rw [hc, SubgroupTransversal.idTrans, R.decomp.trans_zero, mul_one]
  have hcoords : (P.endoTable (.basisPos i)).coords = c :=
    congrArg NormalFormWord.coords (R.decomp.evalNF_injective hnf)
  simpa [VirtuallyAbelianPresentation.endoMatrix_apply, hcoords] using hc

/-- Correctness of `P.mulNormalForm`. -/
theorem evalNF_mulNormalForm (R : Realizes P G φ S ω) (u v : NormalFormWord P.rank P.index) :
    R.decomp.evalNF (P.mulNormalForm u v) = R.decomp.evalNF u * R.decomp.evalNF v := by
  rw [VirtuallyAbelianPresentation.mulNormalForm_apply, SubgroupTransversal.evalNF_apply]
  dsimp only
  rw [R.decomp.evalCoords_add, R.decomp.evalCoords_add, R.evalCoords_conjMatrix,
    mul_assoc, mul_assoc, ← SubgroupTransversal.evalNF_apply, R.evalNF_transMul,
    SubgroupTransversal.evalNF_apply, SubgroupTransversal.evalNF_apply]
  group

/-- The transversal inverse index satisfies `(t_j * t_{invTransIdx j}).transIdx = 0`. -/
theorem transIdx_transMul_invTransIdx (R : Realizes P G φ S ω) (j : Fin P.index) :
    (P.transMul j (P.invTransIdx j)).transIdx = P.idTrans := by
  have hex : ∃ k ∈ List.finRange P.index,
      ((P.transMul j k).transIdx == P.idTrans) = true := by
    let g := (R.decomp.trans j)⁻¹
    let k := R.decomp.transIdx g
    refine ⟨k, List.mem_finRange k, beq_iff_eq.mpr ?_⟩
    have hmul : R.decomp.trans j * R.decomp.trans k ∈ R.decomp.subgroup := by
      have hk := R.decomp.evalCoords_mul_transRep g
      have htk : R.decomp.trans k = (R.decomp.evalCoords (R.decomp.coords g))⁻¹ * g := by
        calc R.decomp.trans k = (R.decomp.evalCoords (R.decomp.coords g))⁻¹ *
              (R.decomp.evalCoords (R.decomp.coords g) * R.decomp.trans k) := by group
          _ = (R.decomp.evalCoords (R.decomp.coords g))⁻¹ * g := by
              rw [show R.decomp.trans k = R.decomp.transRep g from rfl, hk]
      rw [htk]
      simpa [mul_assoc, g] using R.decomp.normal.conj_mem _
        (R.decomp.subgroup.inv_mem (R.decomp.evalCoords_mem _)) (R.decomp.trans j)
    obtain ⟨c, hc⟩ := R.decomp.exists_evalCoords_eq hmul
    have hnf : R.decomp.evalNF (P.transMul j k) = R.decomp.evalNF ⟨c, P.idTrans⟩ := by
      rw [R.evalNF_transMul, SubgroupTransversal.evalNF_apply]; dsimp only
      rw [hc, VirtuallyAbelianPresentation.idTrans, R.decomp.trans_zero, mul_one]
    exact congrArg NormalFormWord.transIdx (R.decomp.evalNF_injective hnf)
  obtain ⟨k, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hpred := List.find?_some hfind
  rw [VirtuallyAbelianPresentation.invTransIdx, hfind, Option.getD_some]
  exact beq_iff_eq.mp hpred

/-- Correctness of `P.invNormalForm`. -/
theorem evalNF_invNormalForm (R : Realizes P G φ S ω) (u : NormalFormWord P.rank P.index) :
    R.decomp.evalNF (P.invNormalForm u) = (R.decomp.evalNF u)⁻¹ := by
  let k := P.invTransIdx u.transIdx
  let c := (P.transMul u.transIdx k).coords
  have htk_id : (P.transMul u.transIdx k).transIdx = P.idTrans :=
    R.transIdx_transMul_invTransIdx u.transIdx
  have hprod : R.decomp.trans u.transIdx * R.decomp.trans k = R.decomp.evalCoords c := by
    rw [← R.evalNF_transMul, SubgroupTransversal.evalNF_apply, htk_id,
      VirtuallyAbelianPresentation.idTrans, R.decomp.trans_zero, mul_one]
  have hinv_t : (R.decomp.trans u.transIdx)⁻¹ = R.decomp.trans k * (R.decomp.evalCoords c)⁻¹ := by
    rw [← hprod]; group
  rw [VirtuallyAbelianPresentation.invNormalForm_apply, SubgroupTransversal.evalNF_apply]
  dsimp only
  rw [show (P.transMul u.transIdx k).coords + u.coords = u.coords + c from add_comm _ _,
    R.evalCoords_conjMatrix, R.decomp.evalCoords_neg, R.decomp.evalCoords_add,
    SubgroupTransversal.evalNF_apply]
  conv_rhs => rw [mul_inv_rev, hinv_t]
  dsimp only [k]; group

/-- Correctness of `P.evalSymbol`. -/
theorem evalNF_evalSymbol (R : Realizes P G φ S ω) (s : GenTransSymbol P.rank P.index) :
    R.decomp.evalNF (P.evalSymbol s) = R.decomp.evalSymbol s := by
  cases s <;>
    simp [VirtuallyAbelianPresentation.evalSymbol, SubgroupTransversal.evalNF_apply,
      VirtuallyAbelianPresentation.idTrans, R.decomp.trans_zero]

/-- Correctness of `P.evalSymbolList`. -/
theorem evalNF_evalSymbolList (R : Realizes P G φ S ω)
    (w : List (GenTransSymbol P.rank P.index)) :
    R.decomp.evalNF (P.evalSymbolList w) = R.decomp.evalSymbolList w := by
  have hfold : ∀ (l : List (GenTransSymbol P.rank P.index))
      (acc : NormalFormWord P.rank P.index),
      R.decomp.evalNF (l.foldl (fun a s ↦ P.mulNormalForm a (P.evalSymbol s)) acc) =
        R.decomp.evalNF acc * R.decomp.evalSymbolList l := fun l ↦ by
    induction l with
    | nil => intro acc; simp
    | cons s l ih =>
      intro acc
      rw [List.foldl_cons, ih, R.evalNF_mulNormalForm, R.evalNF_evalSymbol,
        SubgroupTransversal.evalSymbolList_cons, mul_assoc]
  rw [VirtuallyAbelianPresentation.evalSymbolList, hfold]
  have hone : R.decomp.evalNF P.oneNF = 1 := by
    simp [VirtuallyAbelianPresentation.oneNF, SubgroupTransversal.evalNF_apply,
      VirtuallyAbelianPresentation.idTrans, R.decomp.trans_zero]
  rw [hone, one_mul]

/-- Correctness of `P.applyEndo`. -/
theorem evalNF_applyEndo (R : Realizes P G φ S ω) (u : NormalFormWord P.rank P.index) :
    R.decomp.evalNF (P.applyEndo u) = φ (R.decomp.evalNF u) := by
  rw [VirtuallyAbelianPresentation.applyEndo_apply, SubgroupTransversal.evalNF_apply]
  dsimp only
  rw [R.decomp.evalCoords_add, mul_assoc, ← SubgroupTransversal.evalNF_apply,
    R.evalNF_endoTrans, R.evalCoords_endoMatrix, SubgroupTransversal.evalNF_apply, map_mul]

end Realizes

/-- Build a `SubgroupTransversal` from any normal finite-index fully characteristic free abelian
subgroup `N ≃* ℤ^n`. -/
private noncomputable def mkSubgroupTransversal {G : Type*} [Group G] {n : ℕ}
    (N : Subgroup G) (hN : N.Normal) (hfc : IsFullyCharacteristic N)
    (hfi : N.FiniteIndex) (e : N ≃* Multiplicative (Fin n → ℤ)) :
    Σ D : ℕ, SubgroupTransversal G n D := by
  classical
  have : N.FiniteIndex := hfi; have : N.Normal := hN
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  let eQ : G ⧸ N ≃ Fin (Nat.card (G ⧸ N)) := Finite.equivFin (G ⧸ N)
  let D : ℕ := Nat.card (G ⧸ N)
  have hDpos : 0 < D := Nat.card_pos
  let eQ' : G ⧸ N ≃ Fin D := eQ.trans (Equiv.swap ⟨0, hDpos⟩ (eQ 1))
  have heQ'1 : eQ' (1 : G ⧸ N) = ⟨0, hDpos⟩ := by simp [eQ']
  let rawTrans : Fin D → G := fun j ↦ if j = ⟨0, hDpos⟩ then 1 else (eQ'.symm j).out
  have hmk_raw : ∀ j : Fin D, QuotientGroup.mk (s := N) (rawTrans j) = eQ'.symm j := fun j ↦ by
    dsimp only [rawTrans]; split_ifs with hj
    · subst hj; exact (eQ'.symm_apply_eq.mpr heQ'1.symm).symm
    · exact Quotient.out_eq (eQ'.symm j)
  refine ⟨D, {
    indexPos := hDpos, subgroup := N, normal := hN, fullyCharacteristic := hfc,
    basisEquiv := e, trans := rawTrans, trans_zero := by simp [rawTrans],
    unique_decomp := fun g ↦ ?_ }⟩
  let j := eQ' (QuotientGroup.mk g)
  have hcoset : g * (rawTrans j)⁻¹ ∈ N := by
    have hq : QuotientGroup.mk (s := N) (rawTrans j) = QuotientGroup.mk (s := N) g := by
      rw [hmk_raw]; simp [j]
    simpa [mul_assoc] using hN.conj_mem _ (QuotientGroup.eq.mp hq) (rawTrans j)
  let v : Fin n → ℤ := Multiplicative.toAdd (e ⟨g * (rawTrans j)⁻¹, hcoset⟩)
  refine ⟨(v, j), ?_, ?_⟩
  · change g = (e.symm (Multiplicative.ofAdd v) : G) * rawTrans j
    have hv : (e.symm (Multiplicative.ofAdd v) : G) = g * (rawTrans j)⁻¹ := by simp [v]
    rw [hv]; group
  · rintro ⟨v', j'⟩ hg'; dsimp only at hg'
    have hq' : QuotientGroup.mk (s := N) (rawTrans j') = QuotientGroup.mk (s := N) g := by
      rw [QuotientGroup.eq]
      have hmem : (rawTrans j')⁻¹ * g =
          (rawTrans j')⁻¹ * (e.symm (Multiplicative.ofAdd v') : G) * rawTrans j' := by
        rw [hg']; group
      rw [hmem]; exact hN.conj_mem' _ (e.symm (Multiplicative.ofAdd v')).2 (rawTrans j')
    have hj : j' = j := eQ'.symm.injective (by rw [← hmk_raw j', hq']; simp [j])
    subst hj
    have hv' : (e.symm (Multiplicative.ofAdd v') : G) =
        (e.symm (Multiplicative.ofAdd v) : G) := by
      have hv : (e.symm (Multiplicative.ofAdd v) : G) = g * (rawTrans j)⁻¹ := by simp [v]
      rw [hv, hg']; group
    exact Prod.ext (Multiplicative.ofAdd.injective (e.symm.injective (Subtype.ext hv'))) rfl

/-- Every finitely generated virtually abelian group `G` with an endomorphism `φ` and finite
weighted subset `(S, ω)` admits a finite presentation `P` satisfying `Describes P G φ S ω`
(with `1 ≤ P.rank` when `G` is infinite and `P.rank = 0` when `G` is finite). -/
theorem exists_presentation {G : Type*} [Group G] [Group.FG G]
    (hva : Group.IsVirtuallyAbelian G) (φ : G →* G) (S : Finset G) (ω : S → ℕ+) :
    ∃ P : VirtuallyAbelianPresentation,
      Describes P G φ S ω ∧ (Infinite G → 1 ≤ P.rank) ∧ (Finite G → P.rank = 0) := by
  classical
  obtain ⟨n, N, hN, hfc, hfi, ⟨e⟩, hinf, hfin⟩ :=
    exists_fullyCharacteristic_freeAbelian_finiteIndex hva
  obtain ⟨D, st⟩ := mkSubgroupTransversal N hN hfc hfi e
  let eS : S ≃ Fin S.card := S.equivFin
  let P : VirtuallyAbelianPresentation := {
    rank := n, index := D, indexPos := st.indexPos,
    mulTable := fun a b ↦ st.normalForm (st.evalSymbol a * st.evalSymbol b),
    endoTable := fun a ↦ st.normalForm (φ (st.evalSymbol a)),
    numGens := S.card,
    genWords := fun i ↦ (st.normalForm (eS.symm i).1).toSymbolList,
    genWeights := fun i ↦ ω (eS.symm i) }
  refine ⟨P, ⟨{
    decomp := st
    mulTable_eq := fun _ _ ↦ st.evalNF_normalForm _
    endoTable_eq := fun _ ↦ st.evalNF_normalForm _
    genWords_mem := fun i ↦ by
      dsimp [P]; rw [st.evalSymbolList_toSymbolList, st.evalNF_normalForm]; exact (eS.symm i).2
    genWords_surj := fun s ↦ ⟨eS s, by
      dsimp [P]; rw [st.evalSymbolList_toSymbolList, st.evalNF_normalForm, eS.symm_apply_apply]⟩
    genWeights_eq := fun i ↦ by
      dsimp [P]; congr 1
      apply Subtype.ext; dsimp only
      exact ((st.evalSymbolList_toSymbolList _).trans (st.evalNF_normalForm _)).symm }⟩,
    hinf, hfin⟩

end Presentation

/-! ### Section 4: Algebraic Core for Twisted Conjugacy Classes -/

section TwistedConjugacyCore

variable {G : Type*} [Group G]

/-- The subgroup `H(g) = {x * (g * φ(x) * g⁻¹)⁻¹ | x ∈ N} ≤ N`. -/
def twistedSubgroup (N : Subgroup G) (hN : N.Normal) (hfc : IsFullyCharacteristic N)
    [IsMulCommutative N] (φ : G →* G) (g : G) : Subgroup G :=
  let f : N →* N := {
    toFun := fun x ↦
      ⟨x.1 * (g * φ x.1 * g⁻¹)⁻¹,
        N.mul_mem x.2 (N.inv_mem (hN.conj_mem _ (hfc.map_mem φ x.2) g))⟩
    map_one' := Subtype.ext (by simp)
    map_mul' := fun x y ↦ Subtype.ext <| by
      have hx : g * φ x.1 * g⁻¹ ∈ N := hN.conj_mem _ (hfc.map_mem φ x.2) g
      have hy : g * φ y.1 * g⁻¹ ∈ N := hN.conj_mem _ (hfc.map_mem φ y.2) g
      have hc1 : (g * φ x.1 * g⁻¹)⁻¹ * y.1 = y.1 * (g * φ x.1 * g⁻¹)⁻¹ :=
        congrArg Subtype.val
          (IsMulCommutative.is_comm.comm (⟨(g * φ x.1 * g⁻¹)⁻¹, N.inv_mem hx⟩ : N) y)
      have hc2 : (g * φ y.1 * g⁻¹)⁻¹ * (g * φ x.1 * g⁻¹)⁻¹ =
          (g * φ x.1 * g⁻¹)⁻¹ * (g * φ y.1 * g⁻¹)⁻¹ :=
        congrArg Subtype.val (IsMulCommutative.is_comm.comm
          (⟨(g * φ y.1 * g⁻¹)⁻¹, N.inv_mem hy⟩ : N) ⟨(g * φ x.1 * g⁻¹)⁻¹, N.inv_mem hx⟩)
      simp only [Subgroup.coe_mul, map_mul]
      calc x.1 * y.1 * (g * (φ x.1 * φ y.1) * g⁻¹)⁻¹
          = x.1 * y.1 * ((g * φ x.1 * g⁻¹) * (g * φ y.1 * g⁻¹))⁻¹ := by congr 1; group
        _ = x.1 * (y.1 * (g * φ x.1 * g⁻¹)⁻¹) * (g * φ y.1 * g⁻¹)⁻¹ := by
              rw [mul_inv_rev, hc2]; group
        _ = x.1 * (g * φ x.1 * g⁻¹)⁻¹ * (y.1 * (g * φ y.1 * g⁻¹)⁻¹) := by rw [← hc1]; group }
  f.range.map N.subtype

/-- Membership characterization for `twistedSubgroup`. -/
theorem mem_twistedSubgroup_iff (N : Subgroup G) (hN : N.Normal)
    (hfc : IsFullyCharacteristic N) [IsMulCommutative N] (φ : G →* G) (g h : G) :
    h ∈ twistedSubgroup N hN hfc φ g ↔ ∃ x ∈ N, x * (g * φ x * g⁻¹)⁻¹ = h :=
  ⟨fun ⟨_, ⟨x, hx⟩, hval⟩ ↦ ⟨x.1, x.2, by rw [← hval, ← hx]; rfl⟩,
   fun ⟨x, hx, hval⟩ ↦ ⟨⟨x * (g * φ x * g⁻¹)⁻¹,
     N.mul_mem hx (N.inv_mem (hN.conj_mem _ (hfc.map_mem φ hx) g))⟩, ⟨⟨x, hx⟩, rfl⟩, hval⟩⟩

/-- `H(g) ≤ N`. -/
theorem twistedSubgroup_le (N : Subgroup G) (hN : N.Normal) (hfc : IsFullyCharacteristic N)
    [IsMulCommutative N] (φ : G →* G) (g : G) : twistedSubgroup N hN hfc φ g ≤ N := fun h hh ↦
  let ⟨_, hx, hval⟩ := (mem_twistedSubgroup_iff N hN hfc φ g h).mp hh
  hval ▸ N.mul_mem hx (N.inv_mem (hN.conj_mem _ (hfc.map_mem φ hx) g))

/-- `H(g)` depends only on the coset `N g`: `H(x * g) = H(g)` for `x ∈ N`. -/
theorem twistedSubgroup_mul_left_of_mem (N : Subgroup G) (hN : N.Normal)
    (hfc : IsFullyCharacteristic N) [IsMulCommutative N] (φ : G →* G)
    {x : G} (hx : x ∈ N) (g : G) :
    twistedSubgroup N hN hfc φ (x * g) = twistedSubgroup N hN hfc φ g := by
  ext h; simp only [mem_twistedSubgroup_iff]
  have hconj : ∀ y ∈ N, (x * g) * φ y * (x * g)⁻¹ = g * φ y * g⁻¹ := fun y hy ↦ by
    have hgy : g * φ y * g⁻¹ ∈ N := hN.conj_mem _ (hfc.map_mem φ hy) g
    have hc : x * (g * φ y * g⁻¹) = (g * φ y * g⁻¹) * x :=
      congrArg Subtype.val (IsMulCommutative.is_comm.comm ⟨x, hx⟩ ⟨_, hgy⟩)
    calc (x * g) * φ y * (x * g)⁻¹ = x * (g * φ y * g⁻¹) * x⁻¹ := by group
      _ = g * φ y * g⁻¹ := by rw [hc]; group
  constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, by rw [hconj y hy]⟩

/-- If `g₁` and `g₂` lie in the same `N`-coset (`g₁ * g₂⁻¹ ∈ N`), then `H(g₁) = H(g₂)`. -/
theorem twistedSubgroup_eq_of_mul_inv_mem (N : Subgroup G) (hN : N.Normal)
    (hfc : IsFullyCharacteristic N) [IsMulCommutative N] (φ : G →* G)
    {g₁ g₂ : G} (h : g₁ * g₂⁻¹ ∈ N) :
    twistedSubgroup N hN hfc φ g₁ = twistedSubgroup N hN hfc φ g₂ := by
  rw [show g₁ = (g₁ * g₂⁻¹) * g₂ by group]
  exact twistedSubgroup_mul_left_of_mem N hN hfc φ h g₂

/-- The set `${}^{B, \varphi} A = \{b a \varphi(b)^{-1} : a \in A, b \in B\}` of twisted
conjugates of `A` by `B`. -/
def twistedConjSet (φ : G →* G) (B A : Set G) : Set G :=
  {y : G | ∃ a ∈ A, ∃ b ∈ B, MonoidHom.twistedConj φ b a = y}

/-- Membership characterization for `twistedConjSet`. -/
@[simp, grind =]
theorem mem_twistedConjSet_iff (φ : G →* G) (B A : Set G) (y : G) :
    y ∈ twistedConjSet φ B A ↔ ∃ a ∈ A, ∃ b ∈ B, b * a * (φ b)⁻¹ = y := by
  simp [twistedConjSet, MonoidHom.twistedConj_def]

/-- Membership characterization for `twistedConjSet φ B {a}`. -/
theorem mem_twistedConjSet_singleton_iff (φ : G →* G) (B : Set G) (a y : G) :
    y ∈ twistedConjSet φ B {a} ↔ ∃ b ∈ B, b * a * (φ b)⁻¹ = y := by
  simp [mem_twistedConjSet_iff]

/-- Decomposition of a `φ`-twisted conjugacy class over right transversal cosets:
`[g]_φ = ⋃_{j : Fin D} {}^{N t_j, φ} {g}`. -/
theorem twistedConj_eq_iUnion_twistedConjSet {n D : ℕ} (st : SubgroupTransversal G n D)
    (φ : G →* G) (g : G) :
    {h : G | MonoidHom.IsTwistedConj φ g h} =
      ⋃ j : Fin D, twistedConjSet φ {y : G | ∃ x ∈ st.subgroup, y = x * st.trans j} {g} := by
  ext h
  simp only [Set.mem_ofPred_eq, MonoidHom.isTwistedConj_iff, MonoidHom.twistedConj_def,
    Set.mem_iUnion, mem_twistedConjSet_singleton_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨st.transIdx c, c, ⟨st.evalCoords (st.coords c), st.evalCoords_mem _,
      (st.evalCoords_mul_transRep c).symm⟩, hc⟩,
    fun ⟨_, c, _, hc⟩ ↦ ⟨c, hc⟩⟩

/-- Each transversal coset twisted-conjugacy piece is a right coset of `H(t g φ(t)⁻¹)`:
`${}^{N t, \varphi} \{g\} = H(t g \varphi(t)^{-1}) \cdot t g \varphi(t)^{-1}`. -/
theorem twistedConjSet_coset_eq_twistedSubgroup_coset (N : Subgroup G) (hN : N.Normal)
    (hfc : IsFullyCharacteristic N) [IsMulCommutative N] (φ : G →* G) (t g : G) :
    twistedConjSet φ {y : G | ∃ x ∈ N, y = x * t} {g} =
      {y : G | ∃ h ∈ twistedSubgroup N hN hfc φ (t * g * (φ t)⁻¹),
        y = h * (t * g * (φ t)⁻¹)} := by
  ext y; simp only [mem_twistedConjSet_singleton_iff, Set.mem_ofPred_eq, mem_twistedSubgroup_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [map_mul, mul_inv_rev]; group⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x * t, ⟨x, hx, rfl⟩, by rw [map_mul, mul_inv_rev]; group⟩

/-- Characterization of `h ∈ {}^{N t_j, φ} {g}` in terms of normal-form components
`t_h` and `x_h`. -/
theorem mem_twistedConjSet_coset_iff {n D : ℕ} (st : SubgroupTransversal G n D)
    (φ : G →* G) (j : Fin D) (g h : G) :
    h ∈ twistedConjSet φ {y : G | ∃ x ∈ st.subgroup, y = x * st.trans j} {g} ↔
      st.transIdx h =
        st.transIdx (st.trans j * st.transRep g * (φ (st.trans j))⁻¹) ∧
      ∃ z ∈ twistedSubgroup st.subgroup st.normal st.fullyCharacteristic φ
          (st.trans j * st.transRep g * (φ (st.trans j))⁻¹),
        st.evalCoords (st.coords h) =
          z * (st.trans j * st.evalCoords (st.coords g) * (st.trans j)⁻¹) *
            st.evalCoords (st.coords (st.trans j * st.transRep g * (φ (st.trans j))⁻¹)) := by
  let t := st.trans j; let u := t * st.transRep g * (φ t)⁻¹
  let c := t * st.evalCoords (st.coords g) * t⁻¹
  change h ∈ twistedConjSet φ {y : G | ∃ x ∈ st.subgroup, y = x * t} {g} ↔
    st.transIdx h = st.transIdx u ∧
    ∃ z ∈ twistedSubgroup st.subgroup st.normal st.fullyCharacteristic φ u,
      st.evalCoords (st.coords h) = z * c * st.evalCoords (st.coords u)
  have hcN : c ∈ st.subgroup := st.normal.conj_mem _ (st.evalCoords_mem _) t
  have htg : t * g * (φ t)⁻¹ = c * u := by
    have hg := st.evalCoords_mul_transRep g; conv_lhs => rw [← hg]
    dsimp [c, u]; group
  have hH : twistedSubgroup st.subgroup st.normal st.fullyCharacteristic φ (t * g * (φ t)⁻¹) =
      twistedSubgroup st.subgroup st.normal st.fullyCharacteristic φ u := by
    rw [htg]
    exact twistedSubgroup_mul_left_of_mem st.subgroup st.normal st.fullyCharacteristic φ hcN u
  rw [twistedConjSet_coset_eq_twistedSubgroup_coset st.subgroup st.normal st.fullyCharacteristic,
    Set.mem_ofPred_eq, hH, htg]
  constructor
  · rintro ⟨z, hz, hh⟩
    have hzN : z ∈ st.subgroup :=
      twistedSubgroup_le st.subgroup st.normal st.fullyCharacteristic φ u hz
    have hcu : z * (c * u) = (z * c * st.evalCoords (st.coords u)) * st.transRep u := by
      conv_lhs => rw [← st.evalCoords_mul_transRep u]
      group
    obtain ⟨v, hv⟩ := st.exists_evalCoords_eq
      (st.subgroup.mul_mem (st.subgroup.mul_mem hzN hcN) (st.evalCoords_mem _))
    have heq := st.evalNF_injective (show st.evalNF (st.normalForm h) =
      st.evalNF ⟨v, st.transIdx u⟩ by
        rw [st.evalNF_normalForm, hh, hcu, SubgroupTransversal.evalNF_apply]; dsimp only
        rw [hv]; rfl)
    have hti : st.transIdx h = st.transIdx u := by
      simpa [SubgroupTransversal.transIdx_apply] using congrArg NormalFormWord.transIdx heq
    exact ⟨hti, z, hz, by
      rw [SubgroupTransversal.coords_apply, congrArg NormalFormWord.coords heq, hv]⟩
  · rintro ⟨ht, z, hz, hx⟩
    refine ⟨z, hz, ?_⟩
    have htr : st.transRep h = st.transRep u := congrArg st.trans ht
    calc h = st.evalCoords (st.coords h) * st.transRep h := (st.evalCoords_mul_transRep h).symm
      _ = (z * c * st.evalCoords (st.coords u)) * st.transRep u := by rw [hx, htr]
      _ = z * (c * (st.evalCoords (st.coords u) * st.transRep u)) := by group
      _ = z * (c * u) := by rw [st.evalCoords_mul_transRep u]

/-- If `h ∈ {}^{N, φ} {g}`, then `${}^{N t, \varphi} \{g\} = {}^{N t, \varphi} \{h\}`
for every `t : G`. -/
theorem twistedConjSet_eq_of_mem_twistedConjSet_subgroup (N : Subgroup G) (hN : N.Normal)
    (φ : G →* G) {g h : G} (hh : h ∈ twistedConjSet φ (N : Set G) {g}) (t : G) :
    twistedConjSet φ {y : G | ∃ x ∈ N, y = x * t} {g} =
      twistedConjSet φ {y : G | ∃ x ∈ N, y = x * t} {h} := by
  obtain ⟨z₀, hz₀, rfl⟩ := (mem_twistedConjSet_singleton_iff φ (N : Set G) g h).mp hh
  have htz : t * z₀ * t⁻¹ ∈ N := hN.conj_mem z₀ hz₀ t
  ext y; simp only [mem_twistedConjSet_singleton_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    let w : G := x * (t * z₀ * t⁻¹)⁻¹ * t
    refine ⟨w, ⟨x * (t * z₀ * t⁻¹)⁻¹, N.mul_mem hx (N.inv_mem htz), rfl⟩, ?_⟩
    have hw : w * z₀ = x * t := by dsimp [w]; group
    have hφ : φ w * φ z₀ = φ (x * t) := by rw [← map_mul, hw]
    calc w * (z₀ * g * (φ z₀)⁻¹) * (φ w)⁻¹
        = (w * z₀) * g * (φ w * φ z₀)⁻¹ := by rw [mul_inv_rev]; group
      _ = x * t * g * (φ (x * t))⁻¹ := by rw [hw, hφ]
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    let w : G := x * (t * z₀ * t⁻¹) * t
    refine ⟨w, ⟨x * (t * z₀ * t⁻¹), N.mul_mem hx htz, rfl⟩, ?_⟩
    have hw : w = x * t * z₀ := by dsimp [w]; group
    rw [hw, map_mul, mul_inv_rev]; group

end TwistedConjugacyCore

end Papers.arxiv_2410_18753
