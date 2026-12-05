module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fouilhoux, Lucas Létocart, Yue Zhang,
   "A generic Branch-and-Cut algorithm for bi-objective binary linear programs",
   arXiv:2410.08722 (v1), https://arxiv.org/abs/2410.08722v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4, no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08722.Defs

/-!
# Bound Sets, Local Nadir Points, Fathoming Rules, and Branching (`arXiv:2410.08722`, Section 2.1)

Formalization of Sections 2.1.1–2.1.3 of Fouilhoux, Létocart, and Zhang (2024), covering:

- **Algorithm 1 (`\label{algo:update_incumbent}`, `updateIncumbent`)**: dominance-filtered global
  upper bound set $\mathcal{U}$ and equivalent-solution dictionary $\mathcal{S}$, with exact
  invariants, preservation of globally efficient solutions, and strict monotonic growth of covered
  feasible objective vectors whenever $\mathcal{U}$ changes.
- **Local nadir points (`interiorLocalNadirPoints`, `sentinelLocalNadirPoints`)**: interior
  consecutive-pair local nadir points $(u''_1, u'_2)$ and sentinel-completed local nadir points
  $\mathcal{N}_M(\mathcal{U})$, proving the global coverage theorem that every $y^* \in
  \mathcal{Y}_N$ satisfies $y^* \le u$ for some $u \in \mathcal{N}_M(\mathcal{U})$.
- **Subproblem nodes (`SubNode`), three fathoming rules, and Algorithm 2
  (`\label{algo:dominance_test}`, `explicitDominanceTest`)**: fathoming by infeasibility,
  integrity, and dominance, together with the exact halfspace characterization of $u \in
  \mathcal{L} + \mathbb{R}^2_{\ge 0}$ along sorted piecewise-linear lower convex boundaries.
- **Algorithm 3 (`\label{algo:pareto_branching}`, `branchSubNode`)**: priority Extended Pareto
  Branching (`EPB`) on $\mathcal{N}_M(\mathcal{U})$ with fallback to next-free-variable binary
  branching, proving complete preservation of $\mathcal{X}_E$ across children.
-/

@[expose] public section

namespace Papers.arxiv_2410_08722

open scoped Matrix Pointwise

/-! ### 1. Algorithm 1: Global Upper Bound Set and Solution Dictionary Maintenance -/

/-- Bundled incumbent state $(\mathcal{U}, \mathcal{S})$ maintaining the finite global upper bound
set `points` ($\mathcal{U}$) and the dictionary `solDict` ($\mathcal{S}$) mapping each criteria
point to its discovered binary feasible solutions (`sections/BOBB.tex:L25–48`). -/
structure IncumbentState (n : ℕ) where
  /-- Current non-dominated feasible criteria points $\mathcal{U}$. -/
  points : Finset (Fin 2 → ℝ)
  /-- Dictionary $\mathcal{S}$ associating equivalent binary solutions with each criteria point. -/
  solDict : (Fin 2 → ℝ) → Finset (Fin n → ℝ)

/-- Empty initial incumbent state $(\emptyset, \emptyset)$ (`sections/BOBB.tex:L151, L157`). -/
def IncumbentState.empty (n : ℕ) : IncumbentState n where
  points := ∅
  solDict := fun _ ↦ ∅

/-- `points` field of `IncumbentState.empty`. -/
@[simp]
theorem IncumbentState.empty_points (n : ℕ) : (IncumbentState.empty n).points = ∅ :=
  rfl

/-- `solDict` field of `IncumbentState.empty`. -/
@[simp]
theorem IncumbentState.empty_solDict (n : ℕ) (y : Fin 2 → ℝ) :
    (IncumbentState.empty n).solDict y = ∅ :=
  rfl

/-- Union $\mathcal{S}(\mathcal{U}) = \bigcup_{y \in \mathcal{U}} \mathcal{S}(y)$ of all binary
solutions stored for points in the current upper bound set (`sections/BOBB.tex:L25, L197`). -/
noncomputable def IncumbentState.allSolutions {n : ℕ} (st : IncumbentState n) :
    Finset (Fin n → ℝ) :=
  st.points.biUnion st.solDict

/-- Membership in `st.allSolutions`. -/
@[simp]
theorem IncumbentState.mem_allSolutions_iff {n : ℕ} {st : IncumbentState n} {x : Fin n → ℝ} :
    x ∈ st.allSolutions ↔ ∃ y ∈ st.points, x ∈ st.solDict y :=
  Finset.mem_biUnion

/-- Structural invariant for `IncumbentState`: `points` is a valid upper bound set of `P`, every
`y ∈ points` has a nonempty fiber of binary feasible preimages in `solDict y`, and `solDict y = ∅`
outside `points`. -/
def IsWellFormedIncumbent {m n : ℕ} (P : BOBLP m n) (st : IncumbentState n) : Prop :=
  IsValidUpperBoundSet P (st.points : Set (Fin 2 → ℝ)) ∧
    (∀ y ∈ st.points,
      (st.solDict y).Nonempty ∧ ∀ x ∈ st.solDict y, x ∈ P.feasibleSet ∧ P.obj x = y) ∧
    (∀ y, y ∉ st.points → st.solDict y = ∅)

/-- The initial empty incumbent state is well-formed. -/
theorem isWellFormedIncumbent_empty {m n : ℕ} (P : BOBLP m n) :
    IsWellFormedIncumbent P (IncumbentState.empty n) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [IncumbentState.empty] using isValidUpperBoundSet_empty P
  · intro y hy
    simp [IncumbentState.empty] at hy
  · intro _ _
    rfl

/-- **Algorithm 1 (`\label{algo:update_incumbent}`, Update upper bound set)**: updates
$(\mathcal{U}, \mathcal{S})$ with a newly found criteria point `y` and its discovered feasible
binary solutions `newSols` (`sections/BOBB.tex:L27–48`):
- if $y \in \mathcal{U}$, merges `newSols` into $\mathcal{S}(y)$ without changing $\mathcal{U}$,
- else if $\exists y' \in \mathcal{U},\; y' < y$, discards $y$,
- else removes all $y' \in \mathcal{U}$ dominated by $y$ ($y < y'$), inserts $y$, and records
  `newSols` at $y$. -/
noncomputable def updateIncumbent {n : ℕ} (st : IncumbentState n) (y : Fin 2 → ℝ)
    (newSols : Finset (Fin n → ℝ)) : IncumbentState n := by
  classical
  exact
    if y ∈ st.points then
      { points := st.points
        solDict := fun z ↦ if z = y then st.solDict y ∪ newSols else st.solDict z }
    else if ∃ y' ∈ st.points, y' < y then
      st
    else
      let kept := st.points.filter (fun y' ↦ ¬ y < y')
      { points := insert y kept
        solDict := fun z ↦
          if z = y then newSols
          else if z ∈ kept then st.solDict z
          else ∅ }

/-- Updating `IncumbentState.empty n` with `(y, newSols)` sets `points = {y}` and `solDict y =
newSols`. -/
@[simp]
theorem updateIncumbent_empty (n : ℕ) (y : Fin 2 → ℝ) (newSols : Finset (Fin n → ℝ)) :
    (updateIncumbent (IncumbentState.empty n) y newSols).points = {y} ∧
      (updateIncumbent (IncumbentState.empty n) y newSols).solDict y = newSols := by
  classical
  simp [updateIncumbent, IncumbentState.empty]

/-- Algorithm 1 preserves `IsWellFormedIncumbent` whenever `newSols` is a nonempty set of binary
feasible solutions with objective value `y`. -/
theorem updateIncumbent_wellFormed {m n : ℕ} {P : BOBLP m n} {st : IncumbentState n}
    (hst : IsWellFormedIncumbent P st) {y : Fin 2 → ℝ} {newSols : Finset (Fin n → ℝ)}
    (hne_sols : newSols.Nonempty) (hsols : ∀ x ∈ newSols, x ∈ P.feasibleSet ∧ P.obj x = y) :
    IsWellFormedIncumbent P (updateIncumbent st y newSols) := by
  classical
  have ⟨x₀, hx₀⟩ := hne_sols
  have hy_img : y ∈ P.imageSet := ⟨x₀, (hsols x₀ hx₀).1, (hsols x₀ hx₀).2⟩
  unfold updateIncumbent
  split_ifs with hy_mem hdom
  · refine ⟨hst.1, ?_, ?_⟩
    · intro z hz
      by_cases hzy : z = y
      · subst hzy
        simp only [↓reduceIte]
        refine ⟨(hst.2.1 z hz).1.mono Finset.subset_union_left, fun x hx ↦ ?_⟩
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact (hst.2.1 z hz).2 x hx1
        · exact hsols x hx2
      · simp only [hzy, ↓reduceIte]
        exact hst.2.1 z hz
    · intro z hz
      have hzy : z ≠ y := fun h ↦ hz (h ▸ hy_mem)
      simp only [hzy, ↓reduceIte]
      exact hst.2.2 z hz
  · exact hst
  · push Not at hdom
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hzk
      · exact hy_img
      · exact hst.1.1 (Finset.mem_filter.mp hzk).1
    · intro u₁ hu₁ u₂ hu₂ hlt
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu₁) with rfl | hk₁
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu₂) with rfl | hk₂
        · exact lt_irrefl _ hlt
        · exact (Finset.mem_filter.mp hk₂).2 hlt
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu₂) with rfl | hk₂
        · exact hdom u₁ (Finset.mem_filter.mp hk₁).1 hlt
        · exact hst.1.2 u₁ (Finset.mem_filter.mp hk₁).1 u₂ (Finset.mem_filter.mp hk₂).1 hlt
    · intro z hz
      by_cases hzy : z = y
      · subst hzy
        simp only [↓reduceIte]
        exact ⟨hne_sols, hsols⟩
      · have hzk : z ∈ st.points.filter (fun y' ↦ ¬ y < y') := by
          rcases Finset.mem_insert.mp hz with heq | hk
          · exact False.elim (hzy heq)
          · exact hk
        change (if z = y then newSols
          else if z ∈ st.points.filter (fun y' ↦ ¬ y < y') then st.solDict z else ∅).Nonempty ∧
          ∀ x ∈ (if z = y then newSols
            else if z ∈ st.points.filter (fun y' ↦ ¬ y < y') then st.solDict z else ∅),
            x ∈ P.feasibleSet ∧ P.obj x = z
        simp only [hzy, ↓reduceIte, hzk]
        exact hst.2.1 z (Finset.mem_filter.mp hzk).1
    · intro z hz
      have hzy : z ≠ y := fun h ↦ by
        subst h
        exact hz (Finset.mem_insert_self z _)
      have hzk : z ∉ st.points.filter (fun y' ↦ ¬ y < y') :=
        fun hk ↦ hz (Finset.mem_insert_of_mem hk)
      change (if z = y then newSols
        else if z ∈ st.points.filter (fun y' ↦ ¬ y < y') then st.solDict z else ∅) = ∅
      simp only [hzy, ↓reduceIte, hzk]

/-- Every point previously in `st.points`, as well as the newly processed point `y`, is weakly
dominated by some point in `(updateIncumbent st y newSols).points`. -/
theorem exists_le_of_updateIncumbent {n : ℕ} (st : IncumbentState n) (y : Fin 2 → ℝ)
    (newSols : Finset (Fin n → ℝ)) :
    (∃ u ∈ (updateIncumbent st y newSols).points, u ≤ y) ∧
      ∀ z ∈ st.points, ∃ u ∈ (updateIncumbent st y newSols).points, u ≤ z := by
  classical
  unfold updateIncumbent
  split_ifs with hy_mem hdom
  · exact ⟨⟨y, hy_mem, le_rfl⟩, fun z hz ↦ ⟨z, hz, le_rfl⟩⟩
  · obtain ⟨y', hy', hlt⟩ := hdom
    exact ⟨⟨y', hy', hlt.le⟩, fun z hz ↦ ⟨z, hz, le_rfl⟩⟩
  · refine ⟨⟨y, Finset.mem_insert_self y _, le_rfl⟩, fun z hz ↦ ?_⟩
    by_cases hyz : y < z
    · exact ⟨y, Finset.mem_insert_self y _, hyz.le⟩
    · exact ⟨z, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz, hyz⟩), le_rfl⟩

/-- Algorithm 1 never discards any globally efficient solution `xStar ∈ P.efficientSet` already
stored in `st.allSolutions`, and records `newSols` whenever `y = P.obj xStar`. -/
theorem efficient_mem_updateIncumbent {m n : ℕ} {P : BOBLP m n} {st : IncumbentState n}
    (hst : IsWellFormedIncumbent P st) {y : Fin 2 → ℝ} {newSols : Finset (Fin n → ℝ)}
    (hy_feas : y ∈ P.imageSet) {xStar : Fin n → ℝ} (hxStar : xStar ∈ P.efficientSet) :
    (xStar ∈ st.allSolutions → xStar ∈ (updateIncumbent st y newSols).allSolutions) ∧
      (P.obj xStar = y → xStar ∈ newSols →
        xStar ∈ (updateIncumbent st y newSols).allSolutions) := by
  classical
  have hyStar_nd : P.obj xStar ∈ P.nondominatedSet :=
    (P.mem_efficientSet_iff_mem_nondominatedSet hxStar.1).mp hxStar
  constructor
  · intro hmem
    obtain ⟨z, hz_pts, hx_dict⟩ := IncumbentState.mem_allSolutions_iff.mp hmem
    have hz_eq : z = P.obj xStar := ((hst.2.1 z hz_pts).2 xStar hx_dict).2.symm
    subst hz_eq
    unfold updateIncumbent
    split_ifs with hy_mem hdom
    · refine IncumbentState.mem_allSolutions_iff.mpr ⟨P.obj xStar, hz_pts, ?_⟩
      by_cases heq : P.obj xStar = y
      · subst heq
        simp only [↓reduceIte]
        exact Finset.mem_union_left _ hx_dict
      · change xStar ∈ if P.obj xStar = y then st.solDict y ∪ newSols else st.solDict (P.obj xStar)
        simp only [heq, ↓reduceIte]
        exact hx_dict
    · exact hmem
    · have hnot_lt : ¬ y < P.obj xStar := hyStar_nd.2 y hy_feas
      have hkept : P.obj xStar ∈ st.points.filter (fun y' ↦ ¬ y < y') :=
        Finset.mem_filter.mpr ⟨hz_pts, hnot_lt⟩
      have hne : P.obj xStar ≠ y := fun h ↦ hy_mem (h ▸ hz_pts)
      refine IncumbentState.mem_allSolutions_iff.mpr
        ⟨P.obj xStar, Finset.mem_insert_of_mem hkept, ?_⟩
      change xStar ∈
        if P.obj xStar = y then newSols
        else if P.obj xStar ∈ st.points.filter (fun y' ↦ ¬ y < y') then
          st.solDict (P.obj xStar)
        else ∅
      simp only [hne, ↓reduceIte, hkept]
      exact hx_dict
  · intro hy_eq hx_new
    subst hy_eq
    unfold updateIncumbent
    split_ifs with hy_mem hdom
    · refine IncumbentState.mem_allSolutions_iff.mpr ⟨P.obj xStar, hy_mem, ?_⟩
      change xStar ∈ if P.obj xStar = P.obj xStar then
        st.solDict (P.obj xStar) ∪ newSols else st.solDict (P.obj xStar)
      simp only [↓reduceIte]
      exact Finset.mem_union_right _ hx_new
    · exfalso
      obtain ⟨y', hy', hlt⟩ := hdom
      exact hyStar_nd.2 y' (hst.1.1 hy') hlt
    · refine IncumbentState.mem_allSolutions_iff.mpr
        ⟨P.obj xStar, Finset.mem_insert_self _ _, ?_⟩
      change xStar ∈
        if P.obj xStar = P.obj xStar then newSols
        else if P.obj xStar ∈ st.points.filter (fun y' ↦ ¬ P.obj xStar < y') then
          st.solDict (P.obj xStar)
        else ∅
      simp only [↓reduceIte]
      exact hx_new

/-- Finite set of feasible criteria vectors in $\mathcal{Y}$ weakly dominated by `st.points`. -/
noncomputable def coveredImageFinset {m n : ℕ} (P : BOBLP m n) (st : IncumbentState n) :
    Finset (Fin 2 → ℝ) := by
  classical
  exact P.imageFinset.filter (fun z ↦ ∃ u ∈ st.points, u ≤ z)

/-- Membership characterization for `coveredImageFinset`. -/
@[simp]
theorem mem_coveredImageFinset_iff {m n : ℕ} {P : BOBLP m n} {st : IncumbentState n}
    {z : Fin 2 → ℝ} :
    z ∈ coveredImageFinset P st ↔ z ∈ P.imageFinset ∧ ∃ u ∈ st.points, u ≤ z := by
  classical
  simp [coveredImageFinset]

/-- `coveredImageFinset` grows monotonically under `updateIncumbent`, and strictly increases in
cardinality whenever `(updateIncumbent st y newSols).points ≠ st.points` for `y ∈ P.imageSet`. -/
theorem coveredImageFinset_mono_and_strict {m n : ℕ} (P : BOBLP m n) (st : IncumbentState n)
    {y : Fin 2 → ℝ} (hy : y ∈ P.imageSet) (newSols : Finset (Fin n → ℝ)) :
    coveredImageFinset P st ⊆ coveredImageFinset P (updateIncumbent st y newSols) ∧
      ((updateIncumbent st y newSols).points ≠ st.points →
        (coveredImageFinset P st).card <
          (coveredImageFinset P (updateIncumbent st y newSols)).card) := by
  classical
  have ⟨hy_cov, hold_cov⟩ := exists_le_of_updateIncumbent st y newSols
  have hsub : coveredImageFinset P st ⊆ coveredImageFinset P (updateIncumbent st y newSols) := by
    intro z hz
    obtain ⟨hz_im, u, hu, huz⟩ := Finset.mem_filter.mp hz
    obtain ⟨u', hu', hu'u⟩ := hold_cov u hu
    exact Finset.mem_filter.mpr ⟨hz_im, u', hu', hu'u.trans huz⟩
  refine ⟨hsub, fun hne ↦ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩)⟩
  intro heq_set
  unfold updateIncumbent at hne
  split_ifs at hne with hy_mem hdom
  · exact hne rfl
  · exact hne rfl
  · have hy_in_new : y ∈ coveredImageFinset P (updateIncumbent st y newSols) :=
      Finset.mem_filter.mpr ⟨P.mem_imageFinset_iff.mpr hy, hy_cov⟩
    rw [← heq_set] at hy_in_new
    obtain ⟨_, u, hu, huy⟩ := Finset.mem_filter.mp hy_in_new
    rcases eq_or_lt_of_le huy with rfl | hlt
    · exact hy_mem hu
    · exact hdom ⟨u, hu, hlt⟩

/-! ### 2. Local Nadir Points $\mathcal{N}(\mathcal{U})$ and Global Nadir Coverage -/

/-- Any mutually non-dominated finite set `U : Finset (Fin 2 → ℝ)` equals its own
`paretoFrontSet`. -/
theorem subset_paretoFrontSet_of_antichain {U : Finset (Fin 2 → ℝ)}
    (hanti : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ¬ u₁ < u₂) :
    (U : Set (Fin 2 → ℝ)) ⊆ Multiobjective.paretoFrontSet (U : Set (Fin 2 → ℝ)) :=
  fun u hu ↦ ⟨hu, fun u' hu' ↦ hanti u' hu' u hu⟩

/-- Canonical left-to-right sorted enumeration of a mutually non-dominated finite set
`U : Finset (Fin 2 → ℝ)` in objective space (`sections/BOBB.tex:L18`). -/
noncomputable def sortedUpperEnum (U : Finset (Fin 2 → ℝ))
    (hanti : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ¬ u₁ < u₂) : Fin U.card → Fin 2 → ℝ := by
  have hfin : (U : Set (Fin 2 → ℝ)).Finite := U.finite_toSet
  have hcard : (U : Set (Fin 2 → ℝ)).ncard = U.card := Set.ncard_coe_finset U
  exact
    (Classical.choose
      (Multiobjective.exists_strictMono_enum_of_subset_paretoFrontSet hfin
        (subset_paretoFrontSet_of_antichain hanti))) ∘ Fin.cast hcard.symm

/-- Specification of `sortedUpperEnum`: its range is `U`, strictly increasing in coordinate `0`,
and strictly decreasing in coordinate `1`. -/
theorem sortedUpperEnum_spec {U : Finset (Fin 2 → ℝ)}
    (hanti : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ¬ u₁ < u₂) :
    Set.range (sortedUpperEnum U hanti) = (U : Set (Fin 2 → ℝ)) ∧
      StrictMono (fun k ↦ sortedUpperEnum U hanti k 0) ∧
      StrictAnti (fun k ↦ sortedUpperEnum U hanti k 1) := by
  have hfin : (U : Set (Fin 2 → ℝ)).Finite := U.finite_toSet
  have hcard : (U : Set (Fin 2 → ℝ)).ncard = U.card := Set.ncard_coe_finset U
  have hspec := Classical.choose_spec
    (Multiobjective.exists_strictMono_enum_of_subset_paretoFrontSet hfin
      (subset_paretoFrontSet_of_antichain hanti))
  refine ⟨?_, ?_, ?_⟩
  · ext y
    have hmem_iff := Set.ext_iff.mp hspec.1 y
    rw [← hmem_iff]
    simp only [sortedUpperEnum, Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨Fin.cast hcard.symm k, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨Fin.cast hcard j, by simp⟩
  · intro a b hab
    exact hspec.2.1 (show Fin.cast hcard.symm a < Fin.cast hcard.symm b from hab)
  · intro a b hab
    exact hspec.2.2 (show Fin.cast hcard.symm a < Fin.cast hcard.symm b from hab)

/-- Interior consecutive-pair local nadir points $(u''_1, u'_2)$ for consecutive points $u', u''$
of a sorted list (`sections/BOBB.tex:L18`). -/
def interiorNadirOfList : List (Fin 2 → ℝ) → List (Fin 2 → ℝ)
  | [] => []
  | [_] => []
  | u₁ :: u₂ :: rest => ![u₂ 0, u₁ 1] :: interiorNadirOfList (u₂ :: rest)

/-- `interiorNadirOfList` on the empty list. -/
@[simp]
theorem interiorNadirOfList_nil : interiorNadirOfList [] = [] :=
  rfl

/-- `interiorNadirOfList` on a singleton list. -/
@[simp]
theorem interiorNadirOfList_singleton (u : Fin 2 → ℝ) : interiorNadirOfList [u] = [] :=
  rfl

/-- Interior local nadir points of a mutually non-dominated set `U` (`sections/BOBB.tex:L18`). -/
noncomputable def interiorLocalNadirPoints (U : Finset (Fin 2 → ℝ))
    (hanti : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ¬ u₁ < u₂) : List (Fin 2 → ℝ) :=
  interiorNadirOfList (List.ofFn (sortedUpperEnum U hanti))

/-- Definitional equality for `interiorLocalNadirPoints`. -/
theorem interiorLocalNadirPoints_def (U : Finset (Fin 2 → ℝ))
    (hanti : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ¬ u₁ < u₂) :
    interiorLocalNadirPoints U hanti =
      interiorNadirOfList (List.ofFn (sortedUpperEnum U hanti)) :=
  rfl

/-- Sentinel-completed local nadir points $\mathcal{N}_M(\mathcal{U})$ (`\cite{ehrgott2007bound,
gadegaard2019bi, forget2022warm}`) relative to an objective upper bound $M \in \mathbb{R}^2$,
augmenting consecutive pairs with the left boundary $(u^{(1)}_1, M_2)$ and right boundary
$(M_1, u^{(k)}_2)$ (or $[M]$ when $\mathcal{U} = \emptyset$). -/
noncomputable def sentinelLocalNadirPoints (M : Fin 2 → ℝ) (U : Finset (Fin 2 → ℝ))
    (hanti : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ¬ u₁ < u₂) : List (Fin 2 → ℝ) :=
  let e := sortedUpperEnum U hanti
  if h0 : U.card = 0 then
    [M]
  else
    have hpos : 0 < U.card := Nat.pos_of_ne_zero h0
    let leftPt : Fin 2 → ℝ := ![e ⟨0, hpos⟩ 0, M 1]
    let rightPt : Fin 2 → ℝ := ![M 0, e ⟨U.card - 1, Nat.sub_lt hpos Nat.one_pos⟩ 1]
    let mids : List (Fin 2 → ℝ) :=
      (List.range (U.card - 1)).pmap
        (fun i hi ↦
          ![e ⟨i + 1, by omega⟩ 0, e ⟨i, by omega⟩ 1])
        (fun _ hi ↦ List.mem_range.mp hi)
    leftPt :: (mids ++ [rightPt])

/-- Length formula $|\mathcal{N}_M(\mathcal{U})| = |\mathcal{U}| + 1 \ge 1$. -/
theorem length_sentinelLocalNadirPoints (M : Fin 2 → ℝ) (U : Finset (Fin 2 → ℝ))
    (hanti : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ¬ u₁ < u₂) :
    (sentinelLocalNadirPoints M U hanti).length = U.card + 1 := by
  unfold sentinelLocalNadirPoints
  split_ifs with h0
  · simp [h0]
  · simp only [List.length_cons, List.length_append, List.length_pmap, List.length_range,
      List.length_nil]
    omega

/-- Nonemptiness of `sentinelLocalNadirPoints M U hanti`. -/
theorem sentinelLocalNadirPoints_ne_nil (M : Fin 2 → ℝ) (U : Finset (Fin 2 → ℝ))
    (hanti : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ¬ u₁ < u₂) :
    sentinelLocalNadirPoints M U hanti ≠ [] := by
  intro hnil
  have hlen := length_sentinelLocalNadirPoints M U hanti
  rw [hnil, List.length_nil] at hlen
  omega

/-- Canonical computable strict global upper bound $M_k = \sum_{j=1}^n |C_{k, j}| + 1$ for all
relaxed (and hence all binary) solutions of `P`. -/
noncomputable def BOBLP.strictGlobalUpper {m n : ℕ} (P : BOBLP m n) : Fin 2 → ℝ :=
  fun k ↦ (∑ j : Fin n, |P.C k j|) + 1

/-- Every relaxed solution $x \in \widetilde{\mathcal{X}}$ strictly satisfies $z_k(x) <
M_k$ for $M = P.\mathrm{strictGlobalUpper}$. -/
theorem BOBLP.obj_lt_strictGlobalUpper {m n : ℕ} (P : BOBLP m n) {x : Fin n → ℝ}
    (hx : x ∈ P.relaxedSet) (k : Fin 2) :
    P.obj x k < P.strictGlobalUpper k := by
  have hunit := hx.1
  have hsum : ∑ j : Fin n, P.C k j * x j ≤ ∑ j : Fin n, |P.C k j| := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hxj0 : 0 ≤ x j := (hunit j).1
    have hxj1 : x j ≤ 1 := (hunit j).2
    have habs : |x j| ≤ 1 := abs_le.mpr ⟨by linarith, hxj1⟩
    calc
      P.C k j * x j ≤ |P.C k j * x j| := le_abs_self _
      _ = |P.C k j| * |x j| := abs_mul _ _
      _ ≤ |P.C k j| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ = |P.C k j| := mul_one _
  simp only [BOBLP.obj_apply, Matrix.mulVec, dotProduct, BOBLP.strictGlobalUpper]
  linarith

/-- Weak global upper bound $z(x) \le P.\mathrm{strictGlobalUpper}$ on $\mathcal{Y}$. -/
theorem BOBLP.le_strictGlobalUpper_of_mem_imageSet {m n : ℕ} (P : BOBLP m n) {y : Fin 2 → ℝ}
    (hy : y ∈ P.imageSet) :
    y ≤ P.strictGlobalUpper := by
  obtain ⟨x, hx, rfl⟩ := hy
  intro k
  exact (P.obj_lt_strictGlobalUpper (P.feasibleSet_subset_relaxedSet hx) k).le

/-- **General Nadir Coverage Lemma**: for any mutually non-dominated `U : Finset (Fin 2 → ℝ)`, any
bound `M : Fin 2 → ℝ`, and any point `y : Fin 2 → ℝ` satisfying `y ≤ M` and `∀ u ∈ U, ¬ u < y`
(not strictly dominated by `U`, even if `y ∈ U`), there exists a local nadir point
`uNad ∈ sentinelLocalNadirPoints M U hanti` such that `y ≤ uNad`. -/
theorem exists_mem_sentinelLocalNadirPoints_ge_of_forall_not_lt
    {U : Finset (Fin 2 → ℝ)} (hanti : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ¬ u₁ < u₂)
    {M y : Fin 2 → ℝ} (hyM : y ≤ M) (hnot_lt : ∀ u ∈ U, ¬ u < y) :
    ∃ uNad ∈ sentinelLocalNadirPoints M U hanti, y ≤ uNad := by
  unfold sentinelLocalNadirPoints
  split_ifs with h0
  · exact ⟨M, List.mem_singleton.mpr rfl, hyM⟩
  · have hpos : 0 < U.card := Nat.pos_of_ne_zero h0
    let e := sortedUpperEnum U hanti
    obtain ⟨he_range, _, _⟩ := sortedUpperEnum_spec hanti
    have he_in_U (k : Fin U.card) : e k ∈ U := by
      have hkU : e k ∈ (U : Set (Fin 2 → ℝ)) := he_range ▸ ⟨k, rfl⟩
      exact Finset.mem_coe.mp hkU
    by_cases hleft : y 0 ≤ e ⟨0, hpos⟩ 0
    · refine ⟨![e ⟨0, hpos⟩ 0, M 1], List.mem_cons_self, ?_⟩
      intro c
      fin_cases c
      · exact hleft
      · exact hyM 1
    · push Not at hleft
      let S : Finset (Fin U.card) := Finset.univ.filter (fun k : Fin U.card ↦ e k 0 < y 0)
      have hS_ne : S.Nonempty := ⟨⟨0, hpos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleft⟩⟩
      let iMax : Fin U.card := S.max' hS_ne
      have hiMax_lt0 : e iMax 0 < y 0 := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
      have hiMax_snd : y 1 < e iMax 1 := by
        by_contra hge
        push Not at hge
        have hlt_pareto : e iMax < y := by
          rw [Pi.lt_def]
          refine ⟨?_, 0, hiMax_lt0⟩
          intro c
          fin_cases c
          · exact hiMax_lt0.le
          · exact hge
        exact hnot_lt (e iMax) (he_in_U iMax) hlt_pareto
      by_cases hlast : iMax.1 + 1 < U.card
      · have hy0_le : y 0 ≤ e ⟨iMax.1 + 1, hlast⟩ 0 := by
          by_contra hgt
          push Not at hgt
          have hmem : (⟨iMax.1 + 1, hlast⟩ : Fin U.card) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
          have hle_max : (⟨iMax.1 + 1, hlast⟩ : Fin U.card) ≤ iMax :=
            Finset.le_max' S _ hmem
          have hval : iMax.1 + 1 ≤ iMax.1 := hle_max
          omega
        let midPt : Fin 2 → ℝ := ![e ⟨iMax.1 + 1, hlast⟩ 0, e ⟨iMax.1, iMax.2⟩ 1]
        have hmem_mids :
            midPt ∈
              (List.range (U.card - 1)).pmap
                (fun i hi ↦ ![e ⟨i + 1, by omega⟩ 0, e ⟨i, by omega⟩ 1])
                (fun _ hi ↦ List.mem_range.mp hi) := by
          rw [List.mem_pmap]
          exact ⟨iMax.1, List.mem_range.mpr (by omega), rfl⟩
        refine ⟨midPt, List.mem_cons_of_mem _ (List.mem_append_left _ hmem_mids), ?_⟩
        intro c
        fin_cases c
        · exact hy0_le
        · exact hiMax_snd.le
      · have hi_eq : iMax = ⟨U.card - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
          apply Fin.ext
          dsimp
          omega
        let rightPt : Fin 2 → ℝ := ![M 0, e ⟨U.card - 1, Nat.sub_lt hpos Nat.one_pos⟩ 1]
        refine ⟨rightPt,
          List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)), ?_⟩
        intro c
        fin_cases c
        · exact hyM 0
        · simp only [rightPt, ← hi_eq]
          exact hiMax_snd.le

/-- **Fundamental Nadir Coverage Theorem**: for any valid upper bound set `U` of `P`, any global
upper bound `M` on `P.imageSet`, and any globally non-dominated point `yStar ∈ P.nondominatedSet`
(including points `yStar ∈ U`), there exists a local nadir point
`u ∈ sentinelLocalNadirPoints M U hU.2` such that `yStar ≤ u`. -/
theorem exists_mem_sentinelLocalNadirPoints_ge {m n : ℕ} {P : BOBLP m n}
    {U : Finset (Fin 2 → ℝ)} (hU : IsValidUpperBoundSet P (U : Set (Fin 2 → ℝ)))
    {M : Fin 2 → ℝ} (hM : ∀ y ∈ P.imageSet, y ≤ M)
    {yStar : Fin 2 → ℝ} (hyStar : yStar ∈ P.nondominatedSet) :
    ∃ u ∈ sentinelLocalNadirPoints M U hU.2, yStar ≤ u :=
  exists_mem_sentinelLocalNadirPoints_ge_of_forall_not_lt
    (fun u₁ hu₁ u₂ hu₂ ↦ hU.2 u₁ hu₁ u₂ hu₂) (hM yStar hyStar.1)
    (fun u hu ↦ hyStar.2 u (hU.1 hu))

/-! ### 3. Subproblem Nodes, Three Fathoming Rules, and Algorithm 2 -/

/-- A linear inequality cut $\alpha \cdot x \le \beta$ in solution space $\mathbb{R}^n$
(`sections/BOBC.tex:L11`). -/
@[ext]
structure LinearCut (n : ℕ) where
  /-- Normal vector $\alpha \in \mathbb{R}^n$. -/
  coeffs : Fin n → ℝ
  /-- Right-hand side scalar $\beta \in \mathbb{R}$. -/
  rhs : ℝ

/-- Satisfaction predicate $\alpha \cdot x \le \beta$ for a `LinearCut`. -/
def LinearCut.Holds {n : ℕ} (c : LinearCut n) (x : Fin n → ℝ) : Prop :=
  c.coeffs ⬝ᵥ x ≤ c.rhs

/-- Definitional characterization of `LinearCut.Holds`. -/
@[simp]
theorem LinearCut.holds_iff {n : ℕ} (c : LinearCut n) (x : Fin n → ℝ) :
    c.Holds x ↔ c.coeffs ⬝ᵥ x ≤ c.rhs :=
  Iff.rfl

/-- Node $\eta$ of the Bi-Objective Branch-and-Bound / Branch-and-Cut tree
(`sections/BOBB.tex:L100–132`, `sections/BOBC.tex:L271`). -/
structure SubNode (n : ℕ) where
  /-- Partial binary variable assignments (`some false` for $x_j = 0$, `some true` for $x_j = 1$,
  `none` for free). -/
  fixedVars : Fin n → Option Bool
  /-- Optional Pareto branching upper bound $z_1(x) \le u_1,\; z_2(x) \le u_2$. -/
  paretoBound : Option (Fin 2 → ℝ)
  /-- Local pool of valid solution-space cutting planes added to $\eta$. -/
  cuts : List (LinearCut n)
  /-- Local nadir points recorded at `predecessor(η)` (`sections/BOBB.tex:L108`). -/
  predNadir : List (Fin 2 → ℝ)

/-- Root node of the B&B / B&C search tree (`sections/BOBB.tex:L154`): no fixed variables, no
Pareto bound, empty cut pool, and empty predecessor nadir list. -/
def SubNode.root (n : ℕ) : SubNode n where
  fixedVars := fun _ ↦ none
  paretoBound := none
  cuts := []
  predNadir := []

/-- Consistency of a point `x : Fin n → ℝ` with `η.fixedVars`. -/
def RespectsFixing {n : ℕ} (fixedVars : Fin n → Option Bool) (x : Fin n → ℝ) : Prop :=
  ∀ j : Fin n,
    match fixedVars j with
    | none => True
    | some false => x j = 0
    | some true => x j = 1

/-- Consistency of a point `x : Fin n → ℝ` with an optional Pareto upper bound `z(x) ≤ u`. -/
def RespectsParetoBound {m n : ℕ} (P : BOBLP m n) (pb : Option (Fin 2 → ℝ))
    (x : Fin n → ℝ) : Prop :=
  match pb with
  | none => True
  | some u => P.obj x ≤ u

/-- Satisfaction of all cutting planes stored in `cuts`. -/
def RespectsCuts {n : ℕ} (cuts : List (LinearCut n)) (x : Fin n → ℝ) : Prop :=
  ∀ c ∈ cuts, c.Holds x

/-- Binary feasible set $\mathcal{X}(\eta)$ of subproblem node $\eta$
(`sections/BOBB.tex:L100`). -/
def BOBLP.nodeFeasibleSet {m n : ℕ} (P : BOBLP m n) (η : SubNode n) : Set (Fin n → ℝ) :=
  {x ∈ P.feasibleSet |
    RespectsFixing η.fixedVars x ∧ RespectsParetoBound P η.paretoBound x ∧ RespectsCuts η.cuts x}

/-- Continuous relaxation feasible set $\widetilde{\mathcal{X}}(\eta)$ (`BOLP(η)`) of subproblem
node $\eta$ (`sections/BOBB.tex:L143, L164`). -/
def BOBLP.nodeRelaxedSet {m n : ℕ} (P : BOBLP m n) (η : SubNode n) : Set (Fin n → ℝ) :=
  {x ∈ P.relaxedSet |
    RespectsFixing η.fixedVars x ∧ RespectsParetoBound P η.paretoBound x ∧ RespectsCuts η.cuts x}

/-- Relaxed criteria-space image $\widetilde{\mathcal{Y}}(\eta) = z(\widetilde{\mathcal{X}}(\eta))$
at node $\eta$. -/
def BOBLP.nodeRelaxedImageSet {m n : ℕ} (P : BOBLP m n) (η : SubNode n) : Set (Fin 2 → ℝ) :=
  P.obj '' P.nodeRelaxedSet η

/-- Definitional equality for `BOBLP.nodeRelaxedImageSet`. -/
theorem BOBLP.nodeRelaxedImageSet_def {m n : ℕ} (P : BOBLP m n) (η : SubNode n) :
    P.nodeRelaxedImageSet η = P.obj '' P.nodeRelaxedSet η :=
  rfl

/-- Binary criteria-space image $\mathcal{Y}(\eta) = z(\mathcal{X}(\eta))$ at node $\eta$. -/
def BOBLP.nodeImageSet {m n : ℕ} (P : BOBLP m n) (η : SubNode n) : Set (Fin 2 → ℝ) :=
  P.obj '' P.nodeFeasibleSet η

/-- Definitional equality for `BOBLP.nodeImageSet`. -/
theorem BOBLP.nodeImageSet_def {m n : ℕ} (P : BOBLP m n) (η : SubNode n) :
    P.nodeImageSet η = P.obj '' P.nodeFeasibleSet η :=
  rfl

/-- Inclusion $\mathcal{X}(\eta) \subseteq \widetilde{\mathcal{X}}(\eta)$ at every node $\eta$. -/
theorem BOBLP.nodeFeasibleSet_subset_nodeRelaxedSet {m n : ℕ} (P : BOBLP m n) (η : SubNode n) :
    P.nodeFeasibleSet η ⊆ P.nodeRelaxedSet η :=
  fun _ hx ↦ ⟨P.feasibleSet_subset_relaxedSet hx.1, hx.2⟩

/-- At `SubNode.root n`, $\mathcal{X}(\eta_{\mathrm{root}}) = \mathcal{X}$ and
$\widetilde{\mathcal{X}}(\eta_{\mathrm{root}}) = \widetilde{\mathcal{X}}$. -/
@[simp]
theorem BOBLP.nodeSets_root {m n : ℕ} (P : BOBLP m n) :
    P.nodeFeasibleSet (SubNode.root n) = P.feasibleSet ∧
      P.nodeRelaxedSet (SubNode.root n) = P.relaxedSet := by
  constructor
  · ext x
    simp [BOBLP.nodeFeasibleSet, SubNode.root, RespectsFixing, RespectsParetoBound, RespectsCuts]
  · ext x
    simp [BOBLP.nodeRelaxedSet, SubNode.root, RespectsFixing, RespectsParetoBound, RespectsCuts]

/-- Convexity of the node relaxation $\widetilde{\mathcal{X}}(\eta)$. -/
theorem BOBLP.convex_nodeRelaxedSet {m n : ℕ} (P : BOBLP m n) (η : SubNode n) :
    Convex ℝ (P.nodeRelaxedSet η) := by
  intro x hx y hy a b ha hb hab
  refine ⟨P.convex_relaxedSet hx.1 hy.1 ha hb hab, ?_, ?_, ?_⟩
  · intro j
    have hxj := hx.2.1 j
    have hyj := hy.2.1 j
    cases hfv : η.fixedVars j with
    | none => trivial
    | some val =>
      rw [hfv] at hxj hyj
      cases val
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxj, hyj, mul_zero, add_zero]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxj, hyj, mul_one, hab]
  · cases hpb : η.paretoBound with
    | none => trivial
    | some u =>
      have hxu : P.obj x ≤ u := by simpa [RespectsParetoBound, hpb] using hx.2.2.1
      have hyu : P.obj y ≤ u := by simpa [RespectsParetoBound, hpb] using hy.2.2.1
      change P.objLinearMap (a • x + b • y) ≤ u
      rw [map_add, map_smul, map_smul]
      intro k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, BOBLP.objLinearMap_apply]
      calc
        a * P.obj x k + b * P.obj y k ≤ a * u k + b * u k :=
          add_le_add (mul_le_mul_of_nonneg_left (hxu k) ha)
            (mul_le_mul_of_nonneg_left (hyu k) hb)
        _ = u k := by
          rw [← add_mul, hab, one_mul]
  · intro c hc
    have hxc : c.coeffs ⬝ᵥ x ≤ c.rhs := hx.2.2.2 c hc
    have hyc : c.coeffs ⬝ᵥ y ≤ c.rhs := hy.2.2.2 c hc
    change c.coeffs ⬝ᵥ (a • x + b • y) ≤ c.rhs
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc
      a * (c.coeffs ⬝ᵥ x) + b * (c.coeffs ⬝ᵥ y) ≤ a * c.rhs + b * c.rhs :=
        add_le_add (mul_le_mul_of_nonneg_left hxc ha) (mul_le_mul_of_nonneg_left hyc hb)
      _ = c.rhs := by
        rw [← add_mul, hab, one_mul]

/-- Compactness of the node relaxation $\widetilde{\mathcal{X}}(\eta)$. -/
theorem BOBLP.isCompact_nodeRelaxedSet {m n : ℕ} (P : BOBLP m n) (η : SubNode n) :
    IsCompact (P.nodeRelaxedSet η) := by
  have hclosed_fix : IsClosed {x : Fin n → ℝ | RespectsFixing η.fixedVars x} := by
    have heq :
        {x : Fin n → ℝ | RespectsFixing η.fixedVars x} =
          ⋂ j : Fin n,
            {x : Fin n → ℝ |
              match η.fixedVars j with
              | none => True
              | some false => x j = 0
              | some true => x j = 1} := by
      ext x
      simp [RespectsFixing]
    rw [heq]
    refine isClosed_iInter fun j ↦ ?_
    cases η.fixedVars j with
    | none => exact isClosed_univ
    | some val =>
      cases val
      · exact isClosed_eq (continuous_apply j) continuous_const
      · exact isClosed_eq (continuous_apply j) continuous_const
  have hclosed_pb : IsClosed {x : Fin n → ℝ | RespectsParetoBound P η.paretoBound x} := by
    cases η.paretoBound with
    | none => exact isClosed_univ
    | some u =>
      have heq :
          {x : Fin n → ℝ | P.obj x ≤ u} =
            ⋂ k : Fin 2, {x : Fin n → ℝ | P.obj x k ≤ u k} := by
        ext x
        simp [Pi.le_def]
      change IsClosed {x : Fin n → ℝ | P.obj x ≤ u}
      rw [heq]
      exact isClosed_iInter fun k ↦
        isClosed_le ((continuous_apply k).comp P.continuous_obj) continuous_const
  have hclosed_cuts : IsClosed {x : Fin n → ℝ | RespectsCuts η.cuts x} := by
    have haux : ∀ l : List (LinearCut n), IsClosed {x : Fin n → ℝ | RespectsCuts l x} := by
      intro l
      induction l with
      | nil =>
        have huniv : {x : Fin n → ℝ | RespectsCuts [] x} = Set.univ := by
          ext x
          simp [RespectsCuts]
        rw [huniv]
        exact isClosed_univ
      | cons c tl ih =>
        have hcons :
            {x : Fin n → ℝ | RespectsCuts (c :: tl) x} =
              {x : Fin n → ℝ | c.coeffs ⬝ᵥ x ≤ c.rhs} ∩
                {x : Fin n → ℝ | RespectsCuts tl x} := by
          ext x
          simp [RespectsCuts, LinearCut.Holds]
        rw [hcons]
        have hcont : Continuous (fun x : Fin n → ℝ ↦ c.coeffs ⬝ᵥ x) := by
          simp only [dotProduct]
          fun_prop
        exact (isClosed_le hcont continuous_const).inter ih
    exact haux η.cuts
  have hclosed_extra :
      IsClosed
        {x : Fin n → ℝ |
          RespectsFixing η.fixedVars x ∧
            RespectsParetoBound P η.paretoBound x ∧
            RespectsCuts η.cuts x} :=
    hclosed_fix.inter (hclosed_pb.inter hclosed_cuts)
  exact P.isCompact_relaxedSet.inter_right hclosed_extra

/-- **Fathoming Rule 1 (Fathoming by infeasibility, `sections/BOBB.tex:L58, L166`)**: if the
continuous relaxation $\widetilde{\mathcal{X}}(\eta)$ is empty, then node $\eta$ contains no binary
feasible solutions ($\mathcal{X}(\eta) = \emptyset$). -/
theorem fathom_by_infeasibility_sound {m n : ℕ} (P : BOBLP m n) (η : SubNode n)
    (hempty : P.nodeRelaxedSet η = ∅) :
    P.nodeFeasibleSet η = ∅ :=
  Set.eq_empty_of_subset (P.nodeFeasibleSet_subset_nodeRelaxedSet η) hempty

/-- **Fathoming Rule 2 (Fathoming by integrity, `sections/BOBB.tex:L60, L175`)**:
1. (*Criteria-space soundness*): if $L = \{y_0\}$ is a valid singleton lower bound set for
   $\mathcal{Y}(\eta)$, then every point of $\mathcal{Y}(\eta)$ satisfies $y_0 \le y$.
2. (*Complete solution-space soundness*): if $y_0 \in \mathcal{Y}$ (`P.imageSet`) and every binary
   feasible solution $x \in \mathcal{X}(\eta)$ achieving $z(x) = y_0$ belongs to
   `st.allSolutions` ($\mathcal{S}(\mathcal{U})$), then every globally efficient solution
   $x \in \mathcal{X}(\eta) \cap \mathcal{X}_E$ already belongs to `st.allSolutions`. -/
theorem fathom_by_integrity_sound {m n : ℕ} {P : BOBLP m n} {η : SubNode n} {y₀ : Fin 2 → ℝ}
    (hL : IsValidLowerBoundSet (P.nodeImageSet η) {y₀}) (hy₀_feas : y₀ ∈ P.imageSet)
    {st : IncumbentState n}
    (hfull : ∀ x ∈ P.nodeFeasibleSet η, P.obj x = y₀ → x ∈ st.allSolutions) :
    (∀ y ∈ P.nodeImageSet η, y₀ ≤ y) ∧
      (∀ x ∈ P.nodeFeasibleSet η, x ∈ P.efficientSet → x ∈ st.allSolutions) := by
  have hdom_all : ∀ y ∈ P.nodeImageSet η, y₀ ≤ y := by
    intro y hy
    obtain ⟨s, hs, hsy⟩ := mem_upperImage_iff.mp (hL hy)
    rw [Set.mem_singleton_iff.mp hs] at hsy
    exact hsy
  refine ⟨hdom_all, fun x hx_node hx_eff ↦ ?_⟩
  have hle : y₀ ≤ P.obj x := hdom_all (P.obj x) ⟨x, hx_node, rfl⟩
  have heq : P.obj x = y₀ := by
    by_contra hne
    have hlt : y₀ < P.obj x := lt_of_le_of_ne hle (Ne.symm hne)
    obtain ⟨x₀, hx₀, rfl⟩ := hy₀_feas
    exact hx_eff.2 x₀ hx₀ hlt
  exact hfull x hx_node heq

/-- Specialization of Fathoming Rule 2 when the node relaxation $\widetilde{\mathcal{X}}(\eta)$
collapses to a single binary point $\{x_0\}$ (`sections/BOBB.tex:L60`: *"when the BOLP subproblem
has a unique extreme point which is integer"*): after updating `st` with `(P.obj x₀, {x₀})`,
pruning $\eta$ loses zero globally efficient solutions. -/
theorem fathom_by_unique_binary_point_sound {m n : ℕ} {P : BOBLP m n} {η : SubNode n}
    {x₀ : Fin n → ℝ} (hrel : P.nodeRelaxedSet η = {x₀}) (hbin : Optimization.IsBinaryVec x₀)
    {st : IncumbentState n} (hst : IsWellFormedIncumbent P st) :
    ∀ x ∈ P.nodeFeasibleSet η, x ∈ P.efficientSet →
      x ∈ (updateIncumbent st (P.obj x₀) {x₀}).allSolutions := by
  intro x hx_node hx_eff
  have hx_eq : x = x₀ := by
    have hx_rel : x ∈ P.nodeRelaxedSet η := P.nodeFeasibleSet_subset_nodeRelaxedSet η hx_node
    rw [hrel, Set.mem_singleton_iff] at hx_rel
    exact hx_rel
  subst hx_eq
  have hx_feas : x ∈ P.feasibleSet := ⟨hbin, hx_node.1.2⟩
  exact
    (efficient_mem_updateIncumbent hst ⟨x, hx_feas, rfl⟩ hx_eff).2 rfl
      (Finset.mem_singleton_self x)

/-- Dominance fathoming condition (`\cite{forget2022warm}`, `sections/BOBB.tex:L62`): every local
nadir point $u \in \mathcal{N}_M(\mathcal{U})$ lies outside
$\mathcal{L} + \mathbb{R}^2_{\ge 0}$. -/
def IsDominatedByUpperSet (nadirs : List (Fin 2 → ℝ)) (L : Set (Fin 2 → ℝ)) : Prop :=
  ∀ u ∈ nadirs, u ∉ upperImage L

/-- **Fathoming Rule 3 (Fathoming by dominance, `sections/BOBB.tex:L62, L178`)**: if `L` is a valid
lower bound set for $\mathcal{Y}(\eta)$ and every sentinel-completed local nadir point
$u \in \mathcal{N}_M(\mathcal{U})$ satisfies $u \notin L + \mathbb{R}^2_{\ge 0}$, then every binary
feasible point $x \in \mathcal{X}(\eta)$ is strictly dominated by some $u \in \mathcal{U}$, and in
particular $\mathcal{X}(\eta) \cap \mathcal{X}_E = \emptyset$. -/
theorem fathom_by_dominance_sound {m n : ℕ} {P : BOBLP m n} {η : SubNode n}
    {L : Set (Fin 2 → ℝ)} (hL : IsValidLowerBoundSet (P.nodeImageSet η) L)
    {U : Finset (Fin 2 → ℝ)} (hU : IsValidUpperBoundSet P (U : Set (Fin 2 → ℝ)))
    {M : Fin 2 → ℝ} (hM : ∀ y ∈ P.imageSet, y ≤ M)
    (hdom : IsDominatedByUpperSet (sentinelLocalNadirPoints M U hU.2) L) :
    (∀ x ∈ P.nodeFeasibleSet η, ∃ u ∈ U, u < P.obj x) ∧
      (∀ x ∈ P.nodeFeasibleSet η, x ∉ P.efficientSet) := by
  have hstrict : ∀ x ∈ P.nodeFeasibleSet η, ∃ u ∈ U, u < P.obj x := by
    intro x hx_node
    by_contra hnot
    push Not at hnot
    have hy_im : P.obj x ∈ P.imageSet := ⟨x, hx_node.1, rfl⟩
    obtain ⟨uNad, huNad, hle⟩ :=
      exists_mem_sentinelLocalNadirPoints_ge_of_forall_not_lt
        (fun u₁ hu₁ u₂ hu₂ ↦ hU.2 u₁ hu₁ u₂ hu₂) (hM (P.obj x) hy_im) hnot
    have hy_up : P.obj x ∈ upperImage L := hL ⟨x, hx_node, rfl⟩
    exact hdom uNad huNad (mem_upperImage_of_le hy_up hle)
  refine ⟨hstrict, fun x hx_node hx_eff ↦ ?_⟩
  obtain ⟨u, hu, hlt⟩ := hstrict x hx_node
  obtain ⟨x', hx', rfl⟩ := hU.1 hu
  exact hx_eff.2 x' hx' hlt

/-- Supporting-halfspace test checking whether a point $u \in \mathbb{R}^2$ belongs to the upper
image $\mathrm{lowerBoundarySet}(e) + \mathbb{R}^2_{\ge 0}$ of a sorted piecewise-linear chain
`e : Fin r → Fin 2 → ℝ` (`sections/BOBB.tex:L66–83`, repaired Algorithm 2 inner test):
checks left vertical ray $e_0(0) \le u_0$, bottom horizontal ray $e_{r-1}(1) \le u_1$, and every
segment chord-normal inequality $\lambda_j \cdot e_j \le \lambda_j \cdot u$. -/
noncomputable def inLowerBoundaryUpperImage {r : ℕ} (e : Fin r → Fin 2 → ℝ)
    (u : Fin 2 → ℝ) : Bool := by
  classical
  exact
    if hr : 0 < r then
      decide
        (e ⟨0, hr⟩ 0 ≤ u 0 ∧
          e ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ 1 ≤ u 1 ∧
          ∀ (j : ℕ) (hj : j + 1 < r),
            Multiobjective.chordNormal (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) ⬝ᵥ e ⟨j, by omega⟩ ≤
              Multiobjective.chordNormal (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) ⬝ᵥ u)
    else
      false

/-- Explicit Boolean characterization of `inLowerBoundaryUpperImage e u = true` for `0 < r`. -/
theorem inLowerBoundaryUpperImage_eq_true_def {r : ℕ} (hr : 0 < r) (e : Fin r → Fin 2 → ℝ)
    (u : Fin 2 → ℝ) :
    inLowerBoundaryUpperImage e u = true ↔
      (e ⟨0, hr⟩ 0 ≤ u 0 ∧
        e ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ 1 ≤ u 1 ∧
        ∀ (j : ℕ) (hj : j + 1 < r),
          Multiobjective.chordNormal (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) ⬝ᵥ e ⟨j, by omega⟩ ≤
            Multiobjective.chordNormal (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) ⬝ᵥ u) := by
  classical
  simp [inLowerBoundaryUpperImage, hr]

/-- Explicit Boolean characterization of `inLowerBoundaryUpperImage e u = false` for `0 < r`. -/
theorem inLowerBoundaryUpperImage_eq_false_def {r : ℕ} (hr : 0 < r) (e : Fin r → Fin 2 → ℝ)
    (u : Fin 2 → ℝ) :
    inLowerBoundaryUpperImage e u = false ↔
      ¬ (e ⟨0, hr⟩ 0 ≤ u 0 ∧
          e ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ 1 ≤ u 1 ∧
          ∀ (j : ℕ) (hj : j + 1 < r),
            Multiobjective.chordNormal (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) ⬝ᵥ e ⟨j, by omega⟩ ≤
              Multiobjective.chordNormal (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) ⬝ᵥ u) := by
  classical
  simp [inLowerBoundaryUpperImage, hr]

/-- **Algorithm 2 (`\label{algo:dominance_test}`, Fully explicit dominance test)**: returns `true`
iff no local nadir point in `nadirs` lies in the upper image of `lowerBoundarySet e`. -/
noncomputable def explicitDominanceTest {r : ℕ} (e : Fin r → Fin 2 → ℝ)
    (nadirs : List (Fin 2 → ℝ)) : Bool :=
  nadirs.all (fun u ↦ !inLowerBoundaryUpperImage e u)

/-- Exactness of `inLowerBoundaryUpperImage` on any sorted extreme supported frontier
`e : Fin r → Fin 2 → ℝ`: `inLowerBoundaryUpperImage e u = true` iff
`u ∈ upperImage (Multiobjective.lowerBoundarySet e)`. -/
theorem inLowerBoundaryUpperImage_eq_true_iff {Y : Set (Fin 2 → ℝ)} {r : ℕ} (hr : 0 < r)
    {e : Fin r → Fin 2 → ℝ}
    (he_range : Set.range e = Multiobjective.extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0)) (he_anti : StrictAnti (fun k ↦ e k 1))
    (hHull :
      Y ⊆
        convexHull ℝ (Multiobjective.extremeSupportedNondominatedSet Y) +
          {d : Fin 2 → ℝ | 0 ≤ d})
    (u : Fin 2 → ℝ) :
    inLowerBoundaryUpperImage e u = true ↔
      u ∈ upperImage (Multiobjective.lowerBoundarySet e) := by
  classical
  simp only [inLowerBoundaryUpperImage, hr, ↓reduceDIte, decide_eq_true_eq]
  constructor
  · rintro ⟨hu0, hu1, hsegs⟩
    by_cases hr1 : r = 1
    · subst hr1
      refine mem_upperImage_iff.mpr ⟨e 0, Multiobjective.mem_lowerBoundarySet_self e 0, ?_⟩
      intro c
      fin_cases c
      · exact hu0
      · simpa using hu1
    · have hr2 : 2 ≤ r := by omega
      by_cases hright : e ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ 0 ≤ u 0
      · refine mem_upperImage_iff.mpr
          ⟨e ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩,
            Multiobjective.mem_lowerBoundarySet_self e _, ?_⟩
        intro c
        fin_cases c
        · exact hright
        · exact hu1
      · push Not at hright
        let S : Finset (Fin r) := Finset.univ.filter (fun k : Fin r ↦ e k 0 ≤ u 0)
        have hS_ne : S.Nonempty := ⟨⟨0, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩⟩
        let k₀ : Fin r := S.max' hS_ne
        have hk₀_le : e k₀ 0 ≤ u 0 := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
        have hk₀_lt_last : k₀.1 + 1 < r := by
          by_contra hge
          have hk_eq : k₀ = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := by
            apply Fin.ext
            dsimp
            omega
          rw [hk_eq] at hk₀_le
          linarith
        have hu0_le_next : u 0 ≤ e ⟨k₀.1 + 1, hk₀_lt_last⟩ 0 := by
          by_contra hgt
          push Not at hgt
          have hmem : (⟨k₀.1 + 1, hk₀_lt_last⟩ : Fin r) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
          have hle_max : (⟨k₀.1 + 1, hk₀_lt_last⟩ : Fin r) ≤ k₀ := Finset.le_max' S _ hmem
          have hval : k₀.1 + 1 ≤ k₀.1 := hle_max
          omega
        let j0 : Fin r := ⟨k₀.1, k₀.2⟩
        let j1 : Fin r := ⟨k₀.1 + 1, hk₀_lt_last⟩
        have hj01 : e j0 0 < e j1 0 := he_mono (show j0 < j1 from Nat.lt_succ_self k₀.1)
        let t : ℝ := (u 0 - e j0 0) / (e j1 0 - e j0 0)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hk₀_le) (sub_pos.mpr hj01).le
        have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hj01)).mpr (by linarith)
        let w : Fin 2 → ℝ := (1 - t) • e j0 + t • e j1
        have hw_seg : w ∈ segment ℝ (e j0) (e j1) := by
          rw [segment_eq_image]
          exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have hw_mem : w ∈ Multiobjective.lowerBoundarySet e :=
          (Multiobjective.mem_lowerBoundarySet_iff_of_two_le hr2).mpr
            ⟨k₀.1, hk₀_lt_last, hw_seg⟩
        have hw0 : w 0 = u 0 := by
          simp only [w, t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [(sub_pos.mpr hj01).ne']
          ring
        have hseg_ineq := hsegs k₀.1 hk₀_lt_last
        have hw_dot :
            Multiobjective.chordNormal (e j0) (e j1) ⬝ᵥ w =
              Multiobjective.chordNormal (e j0) (e j1) ⬝ᵥ e j0 := by
          simp only [w, dotProduct, Fin.sum_univ_two, Multiobjective.chordNormal_zero,
            Multiobjective.chordNormal_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        have hw1 : w 1 ≤ u 1 := by
          rw [← hw_dot] at hseg_ineq
          simp only [dotProduct, Fin.sum_univ_two, Multiobjective.chordNormal_zero,
            Multiobjective.chordNormal_one] at hseg_ineq
          rw [hw0] at hseg_ineq
          have hpos_dx : 0 < e j1 0 - e j0 0 := sub_pos.mpr hj01
          nlinarith
        refine mem_upperImage_iff.mpr ⟨w, hw_mem, ?_⟩
        intro c
        fin_cases c
        · exact hw0.le
        · exact hw1
  · intro hup
    obtain ⟨w, hw_mem, hwu⟩ := mem_upperImage_iff.mp hup
    have hw_hull : w ∈ convexHull ℝ (Set.range e) :=
      Multiobjective.lowerBoundarySet_subset_convexHull e hw_mem
    obtain ⟨α, hα₀, hα₁, hw_eq⟩ := Multiobjective.mem_convexHull_range_iff_exists_fin.mp hw_hull
    have hw0_ge : e ⟨0, hr⟩ 0 ≤ w 0 := by
      rw [← hw_eq]
      calc
        e ⟨0, hr⟩ 0 = ∑ k : Fin r, α k * e ⟨0, hr⟩ 0 := by rw [← Finset.sum_mul, hα₁, one_mul]
        _ ≤ ∑ k : Fin r, α k * e k 0 :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (he_mono.monotone (Nat.zero_le k.1)) (hα₀ k)
        _ = (∑ k : Fin r, α k • e k) 0 := by simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hw1_ge : e ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ 1 ≤ w 1 := by
      rw [← hw_eq]
      calc
        e ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ 1 =
            ∑ k : Fin r, α k * e ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ 1 := by
          rw [← Finset.sum_mul, hα₁, one_mul]
        _ ≤ ∑ k : Fin r, α k * e k 1 :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (he_anti.antitone (Nat.le_pred_of_lt k.2)) (hα₀ k)
        _ = (∑ k : Fin r, α k • e k) 1 := by simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨hw0_ge.trans (hwu 0), hw1_ge.trans (hwu 1), fun j hj ↦ ?_⟩
    have hr2 : 2 ≤ r := by omega
    obtain ⟨_, hmin⟩ :=
      Multiobjective.isMinOn_chordNormal_convexHull_add_nonneg hr2 he_range he_mono hHull hj
        (left_mem_segment ℝ (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩))
    have hu_in_add :
        u ∈ convexHull ℝ (Set.range e) + {d : Fin 2 → ℝ | 0 ≤ d} :=
      ⟨w, hw_hull, u - w, sub_nonneg.mpr hwu, add_sub_cancel w u⟩
    simpa [dotProduct] using hmin hu_in_add

/-- **Algorithm 2 Exactness**: `explicitDominanceTest e nadirs`
returns `true` if and only if `IsDominatedByUpperSet nadirs (Multiobjective.lowerBoundarySet e)`
holds. -/
theorem explicitDominanceTest_eq_true_iff {Y : Set (Fin 2 → ℝ)} {r : ℕ} (hr : 0 < r)
    {e : Fin r → Fin 2 → ℝ}
    (he_range : Set.range e = Multiobjective.extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0)) (he_anti : StrictAnti (fun k ↦ e k 1))
    (hHull :
      Y ⊆
        convexHull ℝ (Multiobjective.extremeSupportedNondominatedSet Y) +
          {d : Fin 2 → ℝ | 0 ≤ d})
    (nadirs : List (Fin 2 → ℝ)) :
    explicitDominanceTest e nadirs = true ↔
      IsDominatedByUpperSet nadirs (Multiobjective.lowerBoundarySet e) := by
  simp only [explicitDominanceTest, List.all_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, inLowerBoundaryUpperImage_eq_true_iff hr he_range he_mono he_anti hHull,
    IsDominatedByUpperSet]

/-! ### 4. Algorithm 3: Variable Branching and Extended Pareto Branching -/

/-- Finite set of free (unassigned) variable indices at node $\eta$. -/
def freeVarsFinset {n : ℕ} (η : SubNode n) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n ↦ η.fixedVars j = none)

/-- Membership in `freeVarsFinset η`. -/
@[simp]
theorem mem_freeVarsFinset_iff {n : ℕ} {η : SubNode n} {j : Fin n} :
    j ∈ freeVarsFinset η ↔ η.fixedVars j = none := by
  simp [freeVarsFinset]

/-- When `freeVarsFinset η = ∅` (all binary variables fixed), `P.nodeRelaxedSet η` contains at
most one point (`Set.Subsingleton`) and every point in `P.nodeRelaxedSet η` is binary. -/
theorem subsingleton_and_binary_of_freeVarsFinset_eq_empty {m n : ℕ} (P : BOBLP m n)
    {η : SubNode n} (hempty : freeVarsFinset η = ∅) :
    (P.nodeRelaxedSet η).Subsingleton ∧
      ∀ x ∈ P.nodeRelaxedSet η, Optimization.IsBinaryVec x := by
  have hall_fixed : ∀ j : Fin n, η.fixedVars j ≠ none := by
    intro j hj
    have hmem : j ∈ freeVarsFinset η := mem_freeVarsFinset_iff.mpr hj
    rw [hempty] at hmem
    exact Finset.notMem_empty j hmem
  refine ⟨fun x hx y hy ↦ ?_, fun x hx j ↦ ?_⟩
  · ext j
    have hxj := hx.2.1 j
    have hyj := hy.2.1 j
    cases hfv : η.fixedVars j with
    | none => exact False.elim (hall_fixed j hfv)
    | some val =>
      rw [hfv] at hxj hyj
      cases val
      · exact hxj.trans hyj.symm
      · exact hxj.trans hyj.symm
  · have hxj := hx.2.1 j
    cases hfv : η.fixedVars j with
    | none => exact False.elim (hall_fixed j hfv)
    | some val =>
      rw [hfv] at hxj
      cases val
      · rw [hxj]
        exact Optimization.isBinary_zero
      · rw [hxj]
        exact Optimization.isBinary_one

/-- Next free variable index (`choose_a_free_var`, `sections/BOBB.tex:L88, L122`). -/
def nextFreeVar {n : ℕ} (η : SubNode n) (hne : (freeVarsFinset η).Nonempty) : Fin n :=
  (freeVarsFinset η).min' hne

/-- `nextFreeVar η hne` is indeed unassigned in `η`. -/
theorem fixedVars_nextFreeVar {n : ℕ} (η : SubNode n) (hne : (freeVarsFinset η).Nonempty) :
    η.fixedVars (nextFreeVar η hne) = none :=
  mem_freeVarsFinset_iff.mp ((freeVarsFinset η).min'_mem hne)

/-- Child node obtained by fixing variable `j` to `val : Bool` (`false` $\mapsto 0$,
`true` $\mapsto 1$) and recording `nadirs` as predecessor local nadir points
(`sections/BOBB.tex:L123–124`). -/
def fixVarChild {n : ℕ} (η : SubNode n) (j : Fin n) (val : Bool)
    (nadirs : List (Fin 2 → ℝ)) : SubNode n where
  fixedVars := Function.update η.fixedVars j (some val)
  paretoBound := η.paretoBound
  cuts := η.cuts
  predNadir := nadirs

/-- Fixing an unassigned variable `j` strictly decreases `(freeVarsFinset ·).card` by `1`. -/
theorem card_freeVarsFinset_fixVarChild {n : ℕ} {η : SubNode n} {j : Fin n}
    (hj : j ∈ freeVarsFinset η) (val : Bool) (nadirs : List (Fin 2 → ℝ)) :
    (freeVarsFinset (fixVarChild η j val nadirs)).card + 1 = (freeVarsFinset η).card := by
  have heq : freeVarsFinset (fixVarChild η j val nadirs) = (freeVarsFinset η).erase j := by
    ext k
    simp only [mem_freeVarsFinset_iff, fixVarChild, Finset.mem_erase, Function.update_apply]
    by_cases hkj : k = j
    · subst hkj
      simp
    · simp [hkj]
  rw [heq]
  exact Finset.card_erase_add_one hj

/-- Disjoint binary partition of $\mathcal{X}(\eta)$ under variable branching on `j`
(`sections/BOBB.tex:L122–126, L201`). -/
theorem nodeFeasibleSet_fixVarChild_partition {m n : ℕ} (P : BOBLP m n) {η : SubNode n}
    (j : Fin n) (hj : η.fixedVars j = none) (nadirs : List (Fin 2 → ℝ)) :
    P.nodeFeasibleSet η =
        P.nodeFeasibleSet (fixVarChild η j false nadirs) ∪
          P.nodeFeasibleSet (fixVarChild η j true nadirs) ∧
      Disjoint
        (P.nodeFeasibleSet (fixVarChild η j false nadirs))
        (P.nodeFeasibleSet (fixVarChild η j true nadirs)) := by
  refine ⟨?_, Set.disjoint_left.mpr fun x hx0 hx1 ↦ ?_⟩
  · apply Set.Subset.antisymm
    · intro x hx
      rcases hx.1.1 j with h0 | h1
      · left
        refine ⟨hx.1, fun k ↦ ?_, hx.2.2.1, hx.2.2.2⟩
        by_cases hkj : k = j
        · subst hkj
          simpa [fixVarChild] using h0
        · simpa [fixVarChild, hkj] using hx.2.1 k
      · right
        refine ⟨hx.1, fun k ↦ ?_, hx.2.2.1, hx.2.2.2⟩
        by_cases hkj : k = j
        · subst hkj
          simpa [fixVarChild] using h1
        · simpa [fixVarChild, hkj] using hx.2.1 k
    · rintro x (hx0 | hx1)
      · refine ⟨hx0.1, fun k ↦ ?_, hx0.2.2.1, hx0.2.2.2⟩
        by_cases hkj : k = j
        · subst hkj
          simp [hj]
        · simpa [fixVarChild, hkj] using hx0.2.1 k
      · refine ⟨hx1.1, fun k ↦ ?_, hx1.2.2.1, hx1.2.2.2⟩
        by_cases hkj : k = j
        · subst hkj
          simp [hj]
        · simpa [fixVarChild, hkj] using hx1.2.1 k
  · have hx0j : x j = 0 := by simpa [fixVarChild] using hx0.2.1 j
    have hx1j : x j = 1 := by simpa [fixVarChild] using hx1.2.1 j
    linarith

/-- Conjoining a new Pareto upper bound `u` onto an existing optional Pareto bound via
componentwise infimum (`u₀ ⊓ u`), representing $\eta \cup \{z_1(x) \le u_1, z_2(x) \le u_2\}$
(`sections/BOBB.tex:L117`). -/
def mergeParetoBound (pb : Option (Fin 2 → ℝ)) (u : Fin 2 → ℝ) : Option (Fin 2 → ℝ) :=
  match pb with
  | none => some u
  | some u₀ => some (u₀ ⊓ u)

/-- Exact satisfaction characterization for `mergeParetoBound`. -/
theorem respectsParetoBound_merge_iff {m n : ℕ} (P : BOBLP m n) (pb : Option (Fin 2 → ℝ))
    (u : Fin 2 → ℝ) (x : Fin n → ℝ) :
    RespectsParetoBound P (mergeParetoBound pb u) x ↔
      RespectsParetoBound P pb x ∧ P.obj x ≤ u := by
  cases pb with
  | none => simp [mergeParetoBound, RespectsParetoBound]
  | some u₀ => simp [mergeParetoBound, RespectsParetoBound, le_inf_iff]

/-- Extended Pareto Branching child node for local nadir point `u`
(`sections/BOBB.tex:L116–118`). -/
def epbChild {n : ℕ} (η : SubNode n) (u : Fin 2 → ℝ) (nadirs : List (Fin 2 → ℝ)) : SubNode n where
  fixedVars := η.fixedVars
  paretoBound := mergeParetoBound η.paretoBound u
  cuts := η.cuts
  predNadir := nadirs

/-- Extended Pareto Branching leaves `freeVarsFinset` unchanged while setting
`predNadir := nadirs`. -/
@[simp]
theorem freeVarsFinset_epbChild {n : ℕ} (η : SubNode n) (u : Fin 2 → ℝ)
    (nadirs : List (Fin 2 → ℝ)) :
    freeVarsFinset (epbChild η u nadirs) = freeVarsFinset η :=
  rfl

/-- **Algorithm 3 (`\label{algo:pareto_branching}`, Branching)**: applies Extended Pareto Branching
on `nadirs` with priority if no $u \in \mathrm{nadirs}$ belonged to `η.predNadir` (and `nadirs` is
nonempty), and otherwise branches on `nextFreeVar η` (`sections/BOBB.tex:L98–132`). -/
noncomputable def branchSubNode {n : ℕ} (η : SubNode n) (hne_free : (freeVarsFinset η).Nonempty)
    (nadirs : List (Fin 2 → ℝ)) : List (SubNode n) := by
  classical
  exact
    if nadirs ≠ [] ∧ ∀ u ∈ nadirs, u ∉ η.predNadir then
      nadirs.map (fun u ↦ epbChild η u nadirs)
    else
      let j := nextFreeVar η hne_free
      [fixVarChild η j false nadirs, fixVarChild η j true nadirs]

/-- Definitional branching case-split for `branchSubNode`. -/
theorem branchSubNode_def {n : ℕ} (η : SubNode n) (hne_free : (freeVarsFinset η).Nonempty)
    (nadirs : List (Fin 2 → ℝ)) [Decidable (nadirs ≠ [] ∧ ∀ u ∈ nadirs, u ∉ η.predNadir)] :
    branchSubNode η hne_free nadirs =
      if nadirs ≠ [] ∧ ∀ u ∈ nadirs, u ∉ η.predNadir then
        nadirs.map (fun u ↦ epbChild η u nadirs)
      else
        [fixVarChild η (nextFreeVar η hne_free) false nadirs,
          fixVarChild η (nextFreeVar η hne_free) true nadirs] := by
  unfold branchSubNode
  convert rfl

/-- Every child $\eta'$ generated by `branchSubNode` is a genuine restriction of $\eta$:
$\mathcal{X}(\eta') \subseteq \mathcal{X}(\eta)$ and $\widetilde{\mathcal{X}}(\eta') \subseteq
\widetilde{\mathcal{X}}(\eta)$. -/
theorem branchSubNode_subset_parent {m n : ℕ} (P : BOBLP m n) {η : SubNode n}
    (hne_free : (freeVarsFinset η).Nonempty) (nadirs : List (Fin 2 → ℝ))
    {child : SubNode n} (hchild : child ∈ branchSubNode η hne_free nadirs) :
    P.nodeFeasibleSet child ⊆ P.nodeFeasibleSet η ∧
      P.nodeRelaxedSet child ⊆ P.nodeRelaxedSet η := by
  classical
  unfold branchSubNode at hchild
  split_ifs at hchild with hepb
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hchild
    refine ⟨fun x hx ↦ ⟨hx.1, hx.2.1, ?_, hx.2.2.2⟩, fun x hx ↦ ⟨hx.1, hx.2.1, ?_, hx.2.2.2⟩⟩
    · exact ((respectsParetoBound_merge_iff P η.paretoBound u x).mp hx.2.2.1).1
    · exact ((respectsParetoBound_merge_iff P η.paretoBound u x).mp hx.2.2.1).1
  · have hj : η.fixedVars (nextFreeVar η hne_free) = none := fixedVars_nextFreeVar η hne_free
    have hfix_sub : ∀ (b : Bool) (x : Fin n → ℝ),
        RespectsFixing (fixVarChild η (nextFreeVar η hne_free) b nadirs).fixedVars x →
          RespectsFixing η.fixedVars x := by
      intro b x hrf k
      by_cases hkj : k = nextFreeVar η hne_free
      · subst hkj
        simp [hj]
      · have hk := hrf k
        simpa [fixVarChild, Function.update_apply, hkj] using hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hchild
    rcases hchild with rfl | rfl
    · exact ⟨fun x hx ↦ ⟨hx.1, hfix_sub false x hx.2.1, hx.2.2.1, hx.2.2.2⟩,
        fun x hx ↦ ⟨hx.1, hfix_sub false x hx.2.1, hx.2.2.1, hx.2.2.2⟩⟩
    · exact ⟨fun x hx ↦ ⟨hx.1, hfix_sub true x hx.2.1, hx.2.2.1, hx.2.2.2⟩,
        fun x hx ↦ ⟨hx.1, hfix_sub true x hx.2.1, hx.2.2.1, hx.2.2.2⟩⟩

/-- **Algorithm 3 Completeness**: for sentinel-completed local
nadir points `nadirs = sentinelLocalNadirPoints M U hU.2`, `branchSubNode` never eliminates any
globally efficient solution $x^* \in \mathcal{X}(\eta) \cap \mathcal{X}_E$: there always exists a
child $\eta' \in \mathrm{branchSubNode}\,\eta\,\dots$ containing $x^*$. -/
theorem branchSubNode_preserves_efficient {m n : ℕ} {P : BOBLP m n} {η : SubNode n}
    (hne_free : (freeVarsFinset η).Nonempty)
    {U : Finset (Fin 2 → ℝ)} (hU : IsValidUpperBoundSet P (U : Set (Fin 2 → ℝ)))
    {M : Fin 2 → ℝ} (hM : ∀ y ∈ P.imageSet, y ≤ M)
    {xStar : Fin n → ℝ} (hx_node : xStar ∈ P.nodeFeasibleSet η)
    (hx_eff : xStar ∈ P.efficientSet) :
    ∃ child ∈ branchSubNode η hne_free (sentinelLocalNadirPoints M U hU.2),
      xStar ∈ P.nodeFeasibleSet child := by
  classical
  let nadirs := sentinelLocalNadirPoints M U hU.2
  change ∃ child ∈ branchSubNode η hne_free nadirs, xStar ∈ P.nodeFeasibleSet child
  unfold branchSubNode
  split_ifs with hepb
  · have hyStar_nd : P.obj xStar ∈ P.nondominatedSet :=
      (P.mem_efficientSet_iff_mem_nondominatedSet hx_node.1).mp hx_eff
    obtain ⟨u, hu_mem, hle_u⟩ := exists_mem_sentinelLocalNadirPoints_ge hU hM hyStar_nd
    refine ⟨epbChild η u nadirs, List.mem_map_of_mem hu_mem, ?_⟩
    refine ⟨hx_node.1, hx_node.2.1, ?_, hx_node.2.2.2⟩
    exact (respectsParetoBound_merge_iff P η.paretoBound u xStar).mpr ⟨hx_node.2.2.1, hle_u⟩
  · let j := nextFreeVar η hne_free
    have hj : η.fixedVars j = none := fixedVars_nextFreeVar η hne_free
    have hpart := (nodeFeasibleSet_fixVarChild_partition P j hj nadirs).1
    rw [hpart] at hx_node
    rcases hx_node with hx0 | hx1
    · exact ⟨fixVarChild η j false nadirs, List.mem_cons_self, hx0⟩
    · exact ⟨fixVarChild η j true nadirs, List.mem_cons_of_mem _ List.mem_cons_self, hx1⟩

/-- Anti-cycling guarantee for Algorithm 3: if a child $\eta'$ was created by EPB with local nadir
list `nadirs` (`nadirs ≠ []`) and the incumbent set has not changed (`nadirs' = nadirs`), then
$\eta'$ cannot apply EPB again and **must** branch on a free variable, strictly decreasing
`(freeVarsFinset ·).card`. -/
theorem branchSubNode_no_consecutive_epb {n : ℕ} {η : SubNode n} {nadirs : List (Fin 2 → ℝ)}
    (hne_nad : nadirs ≠ []) (hpred : η.predNadir = nadirs)
    (hne_free : (freeVarsFinset η).Nonempty) :
    branchSubNode η hne_free nadirs =
      [fixVarChild η (nextFreeVar η hne_free) false nadirs,
        fixVarChild η (nextFreeVar η hne_free) true nadirs] := by
  classical
  unfold branchSubNode
  have hfalse : ¬ (nadirs ≠ [] ∧ ∀ u ∈ nadirs, u ∉ η.predNadir) := by
    rintro ⟨_, hall⟩
    cases nadirs with
    | nil => exact hne_nad rfl
    | cons u₀ rest =>
      rw [hpred] at hall
      exact hall u₀ List.mem_cons_self List.mem_cons_self
  simp only [hfalse, ↓reduceIte]

end Papers.arxiv_2410_08722
