module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoshi Sugiura, "English version of
   "Screen-line counter location problem with O/D cut selection approach"", arXiv:2407.20472,
   https://arxiv.org/abs/2407.20472, DOI: https://doi.org/10.2208/jscejj.23-00244. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Optimization.IntegerProgramming.DifferenceConstraints
public import Papers.arxiv_2407_20472.NetworkCuts

/-!
# Path-Based and Non-Linear Cut-Selection Formulations of the Screen-Line Counter Location Problem

This module formalizes the path-based screen-line counter location formulations (`SCLP1` and
`SCLP2`) and the non-linear cut-selection formulations (`NCSP1` and `NCSP2`) from Satoshi
Sugiura's paper on the screen-line counter location problem with O/D cut selection, in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Sensor support sets and binary link indicators**:
   the active link set `supportArcs` of a link vector, its indicator `arcIndicator`, binarity,
   and mutual inverse identities on binary vectors.
2. **Path-based formulations `SCLP1` and `SCLP2`**:
   feasibility, objective, optimality, and optimal value for `SCLP1` (minimum-cardinality sensor
   allocation hitting all simple paths between every O/D pair), equivalence with `(s, t)`-cut
   separation across all O/D pairs, existence of an optimal solution when O/D endpoints are
   distinct, repaired budget-constrained `SCLP2` with existence of an optimal solution, and
   collapse of the literal `SCLP2` transcription to zero objective value.
3. **Non-linear cut-selection formulations `NCSP1` and `NCSP2`**:
   step indicator `stepFn`, cut-arc indicator `cutArcIndicator`, cut-selection product
   `cutSelectedProd`, equivalence of `NCSP1` with `SCLP1`, and equivalence of `NCSP2` with
   repaired `SCLP2` together with observed O/D pair counting and existence of optimal solutions.

## Main declarations

- `Papers.arxiv_2407_20472.supportArcs`, `Papers.arxiv_2407_20472.arcIndicator`,
  `Papers.arxiv_2407_20472.card_supportArcs_eq_sum`,
  `Papers.arxiv_2407_20472.isBinaryVec_arcIndicator`,
  `Papers.arxiv_2407_20472.supportArcs_arcIndicator`,
  `Papers.arxiv_2407_20472.arcIndicator_supportArcs`
- `Papers.arxiv_2407_20472.IsSCLP1Feasible`, `Papers.arxiv_2407_20472.sclp1Obj`,
  `Papers.arxiv_2407_20472.IsSCLP1Optimal`, `Papers.arxiv_2407_20472.sclp1MinValue`,
  `Papers.arxiv_2407_20472.isSCLP1Feasible_iff_forall_isSTCut`,
  `Papers.arxiv_2407_20472.exists_isSCLP1Optimal`
- `Papers.arxiv_2407_20472.IsSCLP2Feasible`, `Papers.arxiv_2407_20472.sclp2Obj`,
  `Papers.arxiv_2407_20472.IsSCLP2Optimal`, `Papers.arxiv_2407_20472.sclp2MaxValue`,
  `Papers.arxiv_2407_20472.exists_isSCLP2Optimal`,
  `Papers.arxiv_2407_20472.IsLiteralSCLP2Feasible`,
  `Papers.arxiv_2407_20472.literalSCLP2_obj_eq_zero`
- `Papers.arxiv_2407_20472.stepFn`, `Papers.arxiv_2407_20472.cutArcIndicator`,
  `Papers.arxiv_2407_20472.cutSelectedProd`, `Papers.arxiv_2407_20472.IsNCSP1Feasible`,
  `Papers.arxiv_2407_20472.ncsp1Obj`, `Papers.arxiv_2407_20472.IsNCSP1Optimal`,
  `Papers.arxiv_2407_20472.ncsp1MinValue`,
  `Papers.arxiv_2407_20472.isNCSP1Feasible_iff_isSCLP1Feasible`,
  `Papers.arxiv_2407_20472.isNCSP1Optimal_iff_isSCLP1Optimal`,
  `Papers.arxiv_2407_20472.ncsp1MinValue_eq_sclp1MinValue`,
  `Papers.arxiv_2407_20472.IsNCSP2Feasible`, `Papers.arxiv_2407_20472.ncsp2Obj`,
  `Papers.arxiv_2407_20472.IsNCSP2Optimal`, `Papers.arxiv_2407_20472.ncsp2MaxValue`,
  `Papers.arxiv_2407_20472.ncsp2Obj_eq_card_observed`,
  `Papers.arxiv_2407_20472.exists_isNCSP2Optimal`,
  `Papers.arxiv_2407_20472.ncsp2MaxValue_eq_sclp2MaxValue`

## Source correspondence

- `tslp_csp_eng.tex`:
  - Path-based formulations `SCLP1` and `SCLP2`: `IsSCLP1Feasible`, `sclp1Obj`,
    `IsSCLP1Optimal`, `sclp1MinValue`, `isSCLP1Feasible_iff_forall_isSTCut`,
    `exists_isSCLP1Optimal`, `IsSCLP2Feasible`, `sclp2Obj`, `IsSCLP2Optimal`,
    `sclp2MaxValue`, `exists_isSCLP2Optimal`, `IsLiteralSCLP2Feasible`,
    `literalSCLP2_obj_eq_zero`.
  - Non-linear integer programming formulations `NCSP1` and `NCSP2`: `stepFn`,
    `cutArcIndicator`, `cutSelectedProd`, `IsNCSP1Feasible`, `ncsp1Obj`, `IsNCSP1Optimal`,
    `ncsp1MinValue`, `isNCSP1Feasible_iff_isSCLP1Feasible`,
    `isNCSP1Optimal_iff_isSCLP1Optimal`, `ncsp1MinValue_eq_sclp1MinValue`,
    `IsNCSP2Feasible`, `ncsp2Obj`, `IsNCSP2Optimal`, `ncsp2MaxValue`,
    `ncsp2Obj_eq_card_observed`, `exists_isNCSP2Optimal`, `ncsp2MaxValue_eq_sclp2MaxValue`.

## Formalization Notes

- In `tslp_csp_eng.tex`, the path-based maximum-coverage
  formulation (`SCLP2`) defines $\alpha_w = 1$ when O/D pair $w$ is *not* observable while
  maximizing $\sum_{w \in W} \alpha_w$, retains the all-paths coverage constraint
  $\sum_{e \in E} \Xi_{wk}^e x_e \geq 1$ rather than $\geq \alpha_w$, and omits the link
  budget constraint $\sum_{e \in E} x_e \leq K$. Under those literal constraints, every O/D pair
  is forced to be observable and the objective $\sum_{w \in W} \alpha_w$ vanishes identically
  (`literalSCLP2_obj_eq_zero`). Both the literal transcription (`IsLiteralSCLP2Feasible`) and
  the repaired formulation (`IsSCLP2Feasible`, `IsSCLP2Optimal`, `sclp2MaxValue`) are formalized.
-/

@[expose] public section

namespace Papers.arxiv_2407_20472

/-! ### Section 1: Sensor Support Sets and Binary Link Indicators -/

section SupportAndIndicators

/-- The finite set of directed links where sensor variable `x` equals `1`. -/
noncomputable def supportArcs {V : Type*} [Fintype V] (G : Digraph V) (x : Arc G → ℝ) :
    Finset (Arc G) := by
  classical exact Finset.univ.filter fun e ↦ x e = 1

/-- Definitional unfolding of `supportArcs`. -/
lemma supportArcs_def {V : Type*} [Fintype V] (G : Digraph V) (x : Arc G → ℝ) :
    supportArcs G x = by classical exact Finset.univ.filter fun e ↦ x e = 1 := rfl

/-- Membership characterization for `supportArcs`. -/
@[simp, grind =] theorem mem_supportArcs_iff {V : Type*} [Fintype V] (G : Digraph V)
    (x : Arc G → ℝ) (e : Arc G) : e ∈ supportArcs G x ↔ x e = 1 := by
  classical simp [supportArcs]

/-- For a binary link vector `x`, the cardinality of `supportArcs G x` equals the sum of `x`. -/
theorem card_supportArcs_eq_sum {V : Type*} [Fintype V] (G : Digraph V) {x : Arc G → ℝ}
    (hx : Optimization.IsBinaryVec x) :
    ((supportArcs G x).card : ℝ) = by classical exact ∑ e : Arc G, x e := by
  classical
  have h1 : (supportArcs G x).card = (Finset.univ.filter fun e : Arc G ↦ x e = 1).card := by
    congr 1
  rw [h1, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases (Optimization.isBinary_iff (x e)).1 ((Optimization.isBinaryVec_iff).1 hx e) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The binary indicator vector of a finite set `S` of directed links. -/
noncomputable def arcIndicator {V : Type*} (G : Digraph V) (S : Finset (Arc G))
    (e : Arc G) : ℝ := by
  classical exact if e ∈ S then 1 else 0

/-- Definitional unfolding of `arcIndicator`. -/
lemma arcIndicator_def {V : Type*} (G : Digraph V) (S : Finset (Arc G)) (e : Arc G) :
    arcIndicator G S e = by classical exact if e ∈ S then 1 else 0 := rfl

/-- On links in `S`, `arcIndicator G S` takes the value `1`. -/
@[simp, grind =] theorem arcIndicator_of_mem {V : Type*} (G : Digraph V)
    {S : Finset (Arc G)} {e : Arc G} (he : e ∈ S) : arcIndicator G S e = 1 := by
  classical simp [arcIndicator, he]

/-- On links outside `S`, `arcIndicator G S` takes the value `0`. -/
@[simp, grind =] theorem arcIndicator_of_notMem {V : Type*} (G : Digraph V)
    {S : Finset (Arc G)} {e : Arc G} (he : e ∉ S) : arcIndicator G S e = 0 := by
  classical simp [arcIndicator, he]

/-- Every link indicator vector `arcIndicator G S` is binary. -/
theorem isBinaryVec_arcIndicator {V : Type*} (G : Digraph V) (S : Finset (Arc G)) :
    Optimization.IsBinaryVec (arcIndicator G S) := by
  rw [Optimization.isBinaryVec_iff]
  intro e
  rw [Optimization.isBinary_iff]
  by_cases he : e ∈ S
  · exact Or.inr (arcIndicator_of_mem G he)
  · exact Or.inl (arcIndicator_of_notMem G he)

/-- Taking `supportArcs` of `arcIndicator G S` recovers `S`. -/
theorem supportArcs_arcIndicator {V : Type*} [Fintype V] (G : Digraph V)
    (S : Finset (Arc G)) : supportArcs G (arcIndicator G S) = S := by
  ext e
  rw [mem_supportArcs_iff]
  by_cases he : e ∈ S
  · simp [he]
  · simp [he]

/-- Taking `arcIndicator` of `supportArcs G x` recovers any binary vector `x`. -/
theorem arcIndicator_supportArcs {V : Type*} [Fintype V] (G : Digraph V)
    {x : Arc G → ℝ} (hx : Optimization.IsBinaryVec x) :
    arcIndicator G (supportArcs G x) = x := by
  ext e
  by_cases he : e ∈ supportArcs G x
  · rw [arcIndicator_of_mem G he, (mem_supportArcs_iff G x e).1 he]
  · rw [arcIndicator_of_notMem G he]
    have hne : x e ≠ 1 := fun h1 ↦ he ((mem_supportArcs_iff G x e).2 h1)
    have hb := (Optimization.isBinary_iff (x e)).1 ((Optimization.isBinaryVec_iff).1 hx e)
    exact (hb.resolve_right hne).symm

end SupportAndIndicators

/-! ### Section 2: Path-Based Formulations SCLP1 and SCLP2 -/

section PathBasedSCLP

private lemma sum_linkPathIncidence_mul_eq_card {V : Type*} [Fintype V] (G : Digraph V)
    {s t : V} (P : TauCeti.SimplePath G.AdjHom s t) {x : Arc G → ℝ}
    (hx : Optimization.IsBinaryVec x) :
    (by classical exact ∑ e : Arc G, linkPathIncidence P e * x e) =
      by classical exact (((pathArcs P).filter fun e ↦ x e = 1).card : ℝ) := by
  classical
  have hfilter : ((pathArcs P).filter fun e : Arc G ↦ x e = 1).card =
      (Finset.univ.filter fun e : Arc G ↦ e ∈ pathArcs P ∧ x e = 1).card := by
    congr 1
    ext e
    simp
  rw [hfilter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hep : e ∈ pathArcs P
  · rw [linkPathIncidence_of_mem hep, one_mul]
    rcases (Optimization.isBinary_iff (x e)).1 ((Optimization.isBinaryVec_iff).1 hx e) with
      h0 | h1
    · simp [hep, h0]
    · simp [hep, h1]
  · rw [linkPathIncidence_of_notMem hep, zero_mul]
    simp [hep]

private lemma sum_linkPathIncidence_mul_nonneg {V : Type*} [Fintype V] (G : Digraph V)
    {s t : V} (P : TauCeti.SimplePath G.AdjHom s t) {x : Arc G → ℝ}
    (hx : Optimization.IsBinaryVec x) :
    (0 : ℝ) ≤ by classical exact ∑ e : Arc G, linkPathIncidence P e * x e := by
  rw [sum_linkPathIncidence_mul_eq_card G P hx]
  exact Nat.cast_nonneg _

private lemma one_le_sum_linkPathIncidence_mul_iff {V : Type*} [Fintype V] (G : Digraph V)
    {s t : V} (P : TauCeti.SimplePath G.AdjHom s t) {x : Arc G → ℝ}
    (hx : Optimization.IsBinaryVec x) :
    ((1 : ℝ) ≤ by classical exact ∑ e : Arc G, linkPathIncidence P e * x e) ↔
      ∃ e ∈ pathArcs P, e ∈ supportArcs G x := by
  rw [sum_linkPathIncidence_mul_eq_card G P hx]
  norm_cast
  rw [Nat.succ_le_iff, Finset.card_pos]
  classical
  simp only [Finset.Nonempty, Finset.mem_filter, mem_supportArcs_iff]

/-- Feasibility predicate for the path-based minimum-sensor problem `SCLP1`: `x` is binary and
places at least one sensor on every simple directed path for every O/D pair `w ∈ W`. -/
def IsSCLP1Feasible {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (x : Arc G → ℝ) : Prop := by
  classical
  exact Optimization.IsBinaryVec x ∧
    ∀ w ∈ W, ∀ P ∈ simplePaths G w.1 w.2, (1 : ℝ) ≤ ∑ e : Arc G, linkPathIncidence P e * x e

/-- Definitional unfolding of `IsSCLP1Feasible`. -/
lemma isSCLP1Feasible_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (x : Arc G → ℝ) :
    IsSCLP1Feasible G W x = by
      classical
      exact Optimization.IsBinaryVec x ∧
        ∀ w ∈ W, ∀ P ∈ simplePaths G w.1 w.2,
          (1 : ℝ) ≤ ∑ e : Arc G, linkPathIncidence P e * x e :=
  rfl

/-- Characterization of `IsSCLP1Feasible`. -/
@[simp, grind =] theorem isSCLP1Feasible_iff {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (x : Arc G → ℝ) :
    IsSCLP1Feasible G W x ↔
      Optimization.IsBinaryVec x ∧
        ∀ w ∈ W, ∀ P ∈ simplePaths G w.1 w.2,
          (1 : ℝ) ≤ by classical exact ∑ e : Arc G, linkPathIncidence P e * x e := by
  classical rfl

/-- Objective function of `SCLP1`: total number of links equipped with sensors. -/
noncomputable def sclp1Obj {V : Type*} [Fintype V] (G : Digraph V) (x : Arc G → ℝ) : ℝ := by
  classical exact ∑ e : Arc G, x e

/-- Definitional unfolding of `sclp1Obj`. -/
lemma sclp1Obj_def {V : Type*} [Fintype V] (G : Digraph V) (x : Arc G → ℝ) :
    sclp1Obj G x = by classical exact ∑ e : Arc G, x e := rfl

/-- For a binary link vector `x`, the cardinality of `supportArcs G x` equals `sclp1Obj G x`. -/
theorem card_supportArcs_eq_sclp1Obj {V : Type*} [Fintype V] (G : Digraph V) {x : Arc G → ℝ}
    (hx : Optimization.IsBinaryVec x) :
    ((supportArcs G x).card : ℝ) = sclp1Obj G x :=
  card_supportArcs_eq_sum G hx

/-- Optimality predicate for `SCLP1`. -/
def IsSCLP1Optimal {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (x : Arc G → ℝ) : Prop :=
  IsSCLP1Feasible G W x ∧ ∀ x', IsSCLP1Feasible G W x' → sclp1Obj G x ≤ sclp1Obj G x'

/-- Definitional unfolding of `IsSCLP1Optimal`. -/
lemma isSCLP1Optimal_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (x : Arc G → ℝ) :
    IsSCLP1Optimal G W x =
      (IsSCLP1Feasible G W x ∧ ∀ x', IsSCLP1Feasible G W x' → sclp1Obj G x ≤ sclp1Obj G x') :=
  rfl

/-- Characterization of `IsSCLP1Optimal`. -/
@[simp, grind =] theorem isSCLP1Optimal_iff {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (x : Arc G → ℝ) :
    IsSCLP1Optimal G W x ↔
      IsSCLP1Feasible G W x ∧ ∀ x', IsSCLP1Feasible G W x' → sclp1Obj G x ≤ sclp1Obj G x' :=
  Iff.rfl

/-- Optimal objective value of `SCLP1` over all feasible sensor allocations. -/
noncomputable def sclp1MinValue {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) : ℝ :=
  sInf (sclp1Obj G '' {x | IsSCLP1Feasible G W x})

/-- Definitional unfolding of `sclp1MinValue`. -/
lemma sclp1MinValue_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V)) :
    sclp1MinValue G W = sInf (sclp1Obj G '' {x | IsSCLP1Feasible G W x}) := rfl

/-- A binary link vector `x` is `SCLP1`-feasible if and only if its active link set
`supportArcs G x` is a directed `(s, t)`-cut for every O/D pair `(s, t) ∈ W`. -/
theorem isSCLP1Feasible_iff_forall_isSTCut {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (x : Arc G → ℝ) :
    IsSCLP1Feasible G W x ↔
      Optimization.IsBinaryVec x ∧
        ∀ w ∈ W, IsSTCut G w.1 w.2 (supportArcs G x : Set (Arc G)) := by
  rw [isSCLP1Feasible_iff]
  refine and_congr_right fun hx ↦ forall₂_congr fun w _ ↦ ?_
  rw [isSTCut_iff_forall_mem_simplePaths_intersects]
  refine forall₂_congr fun P _ ↦ ?_
  simpa only [SetLike.mem_coe] using one_le_sum_linkPathIncidence_mul_iff G P hx

private lemma isSTCut_univ {V : Type*} (G : Digraph V) {s t : V} (hst : s ≠ t) :
    IsSTCut G s t (Set.univ : Set (Arc G)) := by
  rw [isSTCut_iff]
  intro h
  rcases h.cases_head with rfl | ⟨u, hadj, _⟩
  · exact hst rfl
  · rw [deleteArcs_adj] at hadj
    exact hadj.2 (Set.mem_univ _)

/-- Whenever every O/D pair in `W` has distinct origin and destination, `SCLP1` admits an optimal
binary solution attaining `sclp1MinValue G W`. -/
theorem exists_isSCLP1Optimal {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (hW : ∀ w ∈ W, w.1 ≠ w.2) :
    ∃ x, IsSCLP1Optimal G W x ∧ sclp1Obj G x = sclp1MinValue G W := by
  classical
  let S : Set ℝ := sclp1Obj G '' {x | IsSCLP1Feasible G W x}
  have h1Feas : IsSCLP1Feasible G W (1 : Arc G → ℝ) := by
    rw [isSCLP1Feasible_iff_forall_isSTCut]
    refine ⟨Optimization.isBinaryVec_one, fun w hw ↦ ?_⟩
    have hsupp : supportArcs G (1 : Arc G → ℝ) = Finset.univ := by
      ext e
      simp [mem_supportArcs_iff]
    rw [hsupp, Finset.coe_univ]
    exact isSTCut_univ G (hW w hw)
  have hS_ne : S.Nonempty := ⟨sclp1Obj G 1, 1, h1Feas, rfl⟩
  have hsub : {x : Arc G → ℝ | IsSCLP1Feasible G W x} ⊆ Set.range (arcIndicator G) := by
    intro x hx
    change IsSCLP1Feasible G W x at hx
    rw [isSCLP1Feasible_iff] at hx
    exact ⟨supportArcs G x, arcIndicator_supportArcs G hx.1⟩
  have hS_fin : S.Finite := (Set.finite_range (arcIndicator G)).subset hsub |>.image (sclp1Obj G)
  obtain ⟨x, hxFeas, hxMin⟩ := hS_ne.csInf_mem hS_fin
  change x ∈ {x | IsSCLP1Feasible G W x} at hxFeas
  refine ⟨x, ⟨hxFeas, fun x' hx' ↦ ?_⟩, hxMin⟩
  rw [hxMin]
  change sInf S ≤ sclp1Obj G x'
  exact csInf_le hS_fin.bddBelow ⟨x', hx', rfl⟩

/-- Feasibility predicate for repaired budget-constrained `SCLP2`: `x` is binary with total
count at most `K`, `α w` is binary for `w ∈ W`, and `α w ≤ ∑ e, linkPathIncidence P e * x e` on
every simple path `P` of `w`. -/
def IsSCLP2Feasible {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V)) (K : ℝ)
    (x : Arc G → ℝ) (α : V × V → ℝ) : Prop := by
  classical
  exact Optimization.IsBinaryVec x ∧
    (∀ w ∈ W, Optimization.IsBinary (α w)) ∧
    (∀ w ∈ W, ∀ P ∈ simplePaths G w.1 w.2, α w ≤ ∑ e : Arc G, linkPathIncidence P e * x e) ∧
    ∑ e : Arc G, x e ≤ K

/-- Definitional unfolding of `IsSCLP2Feasible`. -/
lemma isSCLP2Feasible_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V)) (K : ℝ)
    (x : Arc G → ℝ) (α : V × V → ℝ) :
    IsSCLP2Feasible G W K x α = by
      classical
      exact Optimization.IsBinaryVec x ∧
        (∀ w ∈ W, Optimization.IsBinary (α w)) ∧
        (∀ w ∈ W, ∀ P ∈ simplePaths G w.1 w.2,
          α w ≤ ∑ e : Arc G, linkPathIncidence P e * x e) ∧
        ∑ e : Arc G, x e ≤ K :=
  rfl

/-- Characterization of `IsSCLP2Feasible`. -/
@[simp, grind =] theorem isSCLP2Feasible_iff {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (K : ℝ) (x : Arc G → ℝ) (α : V × V → ℝ) :
    IsSCLP2Feasible G W K x α ↔
      Optimization.IsBinaryVec x ∧
        (∀ w ∈ W, Optimization.IsBinary (α w)) ∧
        (∀ w ∈ W, ∀ P ∈ simplePaths G w.1 w.2,
          α w ≤ by classical exact ∑ e : Arc G, linkPathIncidence P e * x e) ∧
        (by classical exact ∑ e : Arc G, x e) ≤ K := by
  classical rfl

/-- Objective function of `SCLP2`: total number of covered O/D pairs `∑ w ∈ W, α w`. -/
def sclp2Obj {V : Type*} (W : Finset (V × V)) (α : V × V → ℝ) : ℝ := ∑ w ∈ W, α w

/-- Definitional unfolding of `sclp2Obj`. -/
lemma sclp2Obj_def {V : Type*} (W : Finset (V × V)) (α : V × V → ℝ) :
    sclp2Obj W α = ∑ w ∈ W, α w := rfl

/-- Optimality predicate for repaired `SCLP2`. -/
def IsSCLP2Optimal {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V)) (K : ℝ)
    (x : Arc G → ℝ) (α : V × V → ℝ) : Prop :=
  IsSCLP2Feasible G W K x α ∧
    ∀ x' α', IsSCLP2Feasible G W K x' α' → sclp2Obj W α' ≤ sclp2Obj W α

/-- Definitional unfolding of `IsSCLP2Optimal`. -/
lemma isSCLP2Optimal_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V)) (K : ℝ)
    (x : Arc G → ℝ) (α : V × V → ℝ) :
    IsSCLP2Optimal G W K x α =
      (IsSCLP2Feasible G W K x α ∧
        ∀ x' α', IsSCLP2Feasible G W K x' α' → sclp2Obj W α' ≤ sclp2Obj W α) :=
  rfl

/-- Characterization of `IsSCLP2Optimal`. -/
@[simp, grind =] theorem isSCLP2Optimal_iff {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (K : ℝ) (x : Arc G → ℝ) (α : V × V → ℝ) :
    IsSCLP2Optimal G W K x α ↔
      IsSCLP2Feasible G W K x α ∧
        ∀ x' α', IsSCLP2Feasible G W K x' α' → sclp2Obj W α' ≤ sclp2Obj W α :=
  Iff.rfl

/-- Optimal objective value of repaired `SCLP2` under link budget `K`. -/
noncomputable def sclp2MaxValue {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (K : ℝ) : ℝ :=
  sSup {v | ∃ x α, IsSCLP2Feasible G W K x α ∧ sclp2Obj W α = v}

/-- Definitional unfolding of `sclp2MaxValue`. -/
lemma sclp2MaxValue_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V)) (K : ℝ) :
    sclp2MaxValue G W K = sSup {v | ∃ x α, IsSCLP2Feasible G W K x α ∧ sclp2Obj W α = v} :=
  rfl

private lemma zero_isSCLP2Feasible {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) {K : ℝ} (hK : 0 ≤ K) :
    IsSCLP2Feasible G W K (0 : Arc G → ℝ) (0 : V × V → ℝ) := by
  rw [isSCLP2Feasible_iff]
  refine ⟨Optimization.isBinaryVec_zero, fun _ _ ↦ Optimization.isBinary_zero,
    fun w _ P _ ↦ ?_, ?_⟩
  · simp
  · simp [hK]

private lemma sclp2Obj_eq_card_filter {V : Type*} {W : Finset (V × V)} {α : V × V → ℝ}
    (hα : ∀ w ∈ W, Optimization.IsBinary (α w)) :
    sclp2Obj W α = by classical exact ((W.filter fun w ↦ α w = 1).card : ℝ) := by
  classical
  rw [sclp2Obj_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rcases (Optimization.isBinary_iff (α w)).1 (hα w hw) with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma finite_sclp2Obj_image {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (K : ℝ) :
    {v | ∃ x α, IsSCLP2Feasible G W K x α ∧ sclp2Obj W α = v}.Finite := by
  classical
  let B : Finset ℝ := W.powerset.image fun T : Finset (V × V) ↦ (T.card : ℝ)
  refine B.finite_toSet.subset ?_
  rintro v ⟨x, α, hxα, rfl⟩
  rw [isSCLP2Feasible_iff] at hxα
  rw [sclp2Obj_eq_card_filter hxα.2.1]
  exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_powerset.2
    (Finset.filter_subset _ _)))

/-- For any nonnegative link budget `0 ≤ K`, repaired `SCLP2` admits an optimal binary solution
attaining `sclp2MaxValue G W K`. -/
theorem exists_isSCLP2Optimal {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ x α, IsSCLP2Optimal G W K x α ∧ sclp2Obj W α = sclp2MaxValue G W K := by
  let S : Set ℝ := {v | ∃ x α, IsSCLP2Feasible G W K x α ∧ sclp2Obj W α = v}
  have hS_ne : S.Nonempty := ⟨sclp2Obj W 0, 0, 0, zero_isSCLP2Feasible G W hK, rfl⟩
  have hS_fin : S.Finite := finite_sclp2Obj_image G W K
  obtain ⟨x, α, hxα, hval⟩ := hS_ne.csSup_mem hS_fin
  refine ⟨x, α, ⟨hxα, fun x' α' hxα' ↦ ?_⟩, hval⟩
  rw [hval]
  change sclp2Obj W α' ≤ sSup S
  exact le_csSup hS_fin.bddAbove ⟨x', α', hxα', rfl⟩

/-- Literal transcription of `SCLP2` from the source text, where `α w = 1` when `w` has an
unobserved simple path and `0` otherwise, while every simple path of every `w ∈ W` is still
required to contain at least one sensor. -/
def IsLiteralSCLP2Feasible {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (x : Arc G → ℝ) (α : V × V → ℝ) : Prop := by
  classical
  exact Optimization.IsBinaryVec x ∧
    (∀ w ∈ W, α w =
      if ∃ P ∈ simplePaths G w.1 w.2, (∑ e : Arc G, linkPathIncidence P e * x e) = (0 : ℝ)
      then 1 else 0) ∧
    ∀ w ∈ W, ∀ P ∈ simplePaths G w.1 w.2,
      (1 : ℝ) ≤ ∑ e : Arc G, linkPathIncidence P e * x e

/-- Definitional unfolding of `IsLiteralSCLP2Feasible`. -/
lemma isLiteralSCLP2Feasible_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (x : Arc G → ℝ) (α : V × V → ℝ) :
    IsLiteralSCLP2Feasible G W x α = by
      classical
      exact Optimization.IsBinaryVec x ∧
        (∀ w ∈ W, α w =
          if ∃ P ∈ simplePaths G w.1 w.2, (∑ e : Arc G, linkPathIncidence P e * x e) = (0 : ℝ)
          then 1 else 0) ∧
        ∀ w ∈ W, ∀ P ∈ simplePaths G w.1 w.2,
          (1 : ℝ) ≤ ∑ e : Arc G, linkPathIncidence P e * x e :=
  rfl

/-- Characterization of `IsLiteralSCLP2Feasible`. -/
@[simp, grind =] theorem isLiteralSCLP2Feasible_iff {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (x : Arc G → ℝ) (α : V × V → ℝ) :
    IsLiteralSCLP2Feasible G W x α ↔
      Optimization.IsBinaryVec x ∧
        (∀ w ∈ W, α w =
          if ∃ P ∈ simplePaths G w.1 w.2,
            (by classical exact ∑ e : Arc G, linkPathIncidence P e * x e) = (0 : ℝ)
          then 1 else 0) ∧
        ∀ w ∈ W, ∀ P ∈ simplePaths G w.1 w.2,
          (1 : ℝ) ≤ by classical exact ∑ e : Arc G, linkPathIncidence P e * x e := by
  classical rfl

/-- Under the literal `SCLP2` constraints, every O/D pair `w ∈ W` has all its simple paths
covered, so `α w = 0` for all `w ∈ W` and the objective `sclp2Obj W α` is identically `0`. -/
theorem literalSCLP2_obj_eq_zero {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    {x : Arc G → ℝ} {α : V × V → ℝ} (h : IsLiteralSCLP2Feasible G W x α) :
    sclp2Obj W α = 0 := by
  rw [isLiteralSCLP2Feasible_iff] at h
  rw [sclp2Obj_def]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  rw [h.2.1 w hw]
  split_ifs with hex
  · obtain ⟨P, hP, h0⟩ := hex
    have h1 := h.2.2 w hw P hP
    linarith
  · rfl

end PathBasedSCLP

/-! ### Section 3: Non-Linear Cut Selection Problems NCSP1 and NCSP2 -/

section NonlinearCutSelection

/-- Unit step indicator function `δ(z)`, equal to `1` for `0 < z` and `0` for `z ≤ 0`. -/
noncomputable def stepFn (z : ℝ) : ℝ := if 0 < z then 1 else 0

/-- Definitional unfolding of `stepFn`. -/
lemma stepFn_def (z : ℝ) : stepFn z = if 0 < z then 1 else 0 := rfl

/-- On positive inputs, `stepFn` takes the value `1`. -/
@[simp, grind =] theorem stepFn_of_pos {z : ℝ} (hz : 0 < z) : stepFn z = 1 := by
  simp [stepFn, hz]

/-- On nonpositive inputs, `stepFn` takes the value `0`. -/
@[simp, grind =] theorem stepFn_of_nonpos {z : ℝ} (hz : z ≤ 0) : stepFn z = 0 := by
  simp [stepFn, hz]

private lemma isBinary_stepFn (z : ℝ) : Optimization.IsBinary (stepFn z) := by
  rw [Optimization.isBinary_iff]
  rcases le_or_gt z 0 with hz | hz
  · exact Or.inl (stepFn_of_nonpos hz)
  · exact Or.inr (stepFn_of_pos hz)

/-- Cut–link incidence indicator `σ_e(c)`, equal to `1` if `e ∈ c` and `0` otherwise. -/
noncomputable def cutArcIndicator {V : Type*} {G : Digraph V} (c : Finset (Arc G))
    (e : Arc G) : ℝ := by
  classical exact if e ∈ c then 1 else 0

/-- Definitional unfolding of `cutArcIndicator`. -/
lemma cutArcIndicator_def {V : Type*} {G : Digraph V} (c : Finset (Arc G)) (e : Arc G) :
    cutArcIndicator c e = by classical exact if e ∈ c then 1 else 0 := rfl

/-- On links belonging to cut `c`, `cutArcIndicator c` equals `1`. -/
@[simp, grind =] theorem cutArcIndicator_of_mem {V : Type*} {G : Digraph V}
    {c : Finset (Arc G)} {e : Arc G} (he : e ∈ c) : cutArcIndicator c e = 1 := by
  classical simp [cutArcIndicator, he]

/-- On links outside cut `c`, `cutArcIndicator c` equals `0`. -/
@[simp, grind =] theorem cutArcIndicator_of_notMem {V : Type*} {G : Digraph V}
    {c : Finset (Arc G)} {e : Arc G} (he : e ∉ c) : cutArcIndicator c e = 0 := by
  classical simp [cutArcIndicator, he]

/-- Product of cut–link incidences and sensor variables across all links in cut `c`. -/
noncomputable def cutSelectedProd {V : Type*} (G : Digraph V) (c : Finset (Arc G))
    (x : Arc G → ℝ) : ℝ :=
  ∏ e ∈ c, cutArcIndicator c e * x e

/-- Definitional unfolding of `cutSelectedProd`. -/
lemma cutSelectedProd_def {V : Type*} (G : Digraph V) (c : Finset (Arc G)) (x : Arc G → ℝ) :
    cutSelectedProd G c x = ∏ e ∈ c, cutArcIndicator c e * x e := rfl

/-- Over links `e ∈ c`, `cutArcIndicator c e = 1`, so `cutSelectedProd G c x = ∏ e ∈ c, x e`. -/
theorem cutSelectedProd_eq_prod {V : Type*} (G : Digraph V) (c : Finset (Arc G))
    (x : Arc G → ℝ) : cutSelectedProd G c x = ∏ e ∈ c, x e := by
  rw [cutSelectedProd_def]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  rw [cutArcIndicator_of_mem he, one_mul]

/-- For a binary link vector `x`, `cutSelectedProd G c x` is binary. -/
theorem isBinary_cutSelectedProd {V : Type*} (G : Digraph V) (c : Finset (Arc G))
    {x : Arc G → ℝ} (hx : Optimization.IsBinaryVec x) :
    Optimization.IsBinary (cutSelectedProd G c x) := by
  classical
  rw [cutSelectedProd_eq_prod]
  induction c using Finset.induction_on with
  | empty => simp
  | insert e s he ih =>
    rw [Finset.prod_insert he]
    exact Optimization.IsBinary.mul ((Optimization.isBinaryVec_iff).1 hx e) ih

/-- For a binary link vector `x`, `cutSelectedProd G c x = 1` if and only if sensors are placed on
every link of `c`. -/
theorem cutSelectedProd_eq_one_iff {V : Type*} (G : Digraph V) (c : Finset (Arc G))
    {x : Arc G → ℝ} (hx : Optimization.IsBinaryVec x) :
    cutSelectedProd G c x = 1 ↔ ∀ e ∈ c, x e = 1 := by
  rw [cutSelectedProd_eq_prod]
  constructor
  · intro h e he
    by_contra hne
    have h0 : x e = 0 :=
      ((Optimization.isBinary_iff (x e)).1 ((Optimization.isBinaryVec_iff).1 hx e)).resolve_right
        hne
    have hprod : ∏ a ∈ c, x a = 0 := Finset.prod_eq_zero he h0
    linarith
  · intro h
    exact Finset.prod_eq_one h

/-- For a binary link vector `x`, `cutSelectedProd G c x = 0` if and only if at least one link in
`c` has no sensor (`x e = 0`). -/
theorem cutSelectedProd_eq_zero_iff {V : Type*} (G : Digraph V) (c : Finset (Arc G))
    {x : Arc G → ℝ} (hx : Optimization.IsBinaryVec x) :
    cutSelectedProd G c x = 0 ↔ ∃ e ∈ c, x e = 0 := by
  have hb := (Optimization.isBinary_iff (cutSelectedProd G c x)).1 (isBinary_cutSelectedProd G c hx)
  have hne1 : cutSelectedProd G c x = 0 ↔ ¬ (cutSelectedProd G c x = 1) :=
    ⟨fun h0 h1 ↦ by linarith, fun hne ↦ hb.resolve_right hne⟩
  rw [hne1, not_congr (cutSelectedProd_eq_one_iff G c hx)]
  push Not
  refine exists_congr fun e ↦ and_congr_right fun _ ↦ ?_
  have hxe := (Optimization.isBinary_iff (x e)).1 ((Optimization.isBinaryVec_iff).1 hx e)
  exact ⟨fun hne ↦ hxe.resolve_right hne, fun h0 h1 ↦ by linarith⟩

private lemma cutSelectedProd_eq_one_iff_subset {V : Type*} [Fintype V] (G : Digraph V)
    (c : Finset (Arc G)) {x : Arc G → ℝ} (hx : Optimization.IsBinaryVec x) :
    cutSelectedProd G c x = 1 ↔ (c : Set (Arc G)) ⊆ (supportArcs G x : Set (Arc G)) := by
  rw [cutSelectedProd_eq_one_iff G c hx]
  simp only [Set.subset_def, Finset.mem_coe, mem_supportArcs_iff]

private lemma one_le_sum_cutSelectedProd_iff_isSTCut {V : Type*} [Fintype V] (G : Digraph V)
    (w : V × V) {x : Arc G → ℝ} (hx : Optimization.IsBinaryVec x) :
    (1 ≤ ∑ c ∈ stCuts G w.1 w.2, cutSelectedProd G c x) ↔
      IsSTCut G w.1 w.2 (supportArcs G x : Set (Arc G)) := by
  constructor
  · intro hsum
    by_contra hnot
    have hall0 : ∀ c ∈ stCuts G w.1 w.2, cutSelectedProd G c x = 0 := by
      intro c hc
      by_contra hne0
      have h1 : cutSelectedProd G c x = 1 :=
        (isBinary_cutSelectedProd G c hx).eq_one_of_ne_zero hne0
      have hsub : (c : Set (Arc G)) ⊆ (supportArcs G x : Set (Arc G)) :=
        (cutSelectedProd_eq_one_iff_subset G c hx).1 h1
      exact hnot (((mem_stCuts_iff G w.1 w.2 c).1 hc).mono hsub)
    have hzero : ∑ c ∈ stCuts G w.1 w.2, cutSelectedProd G c x = 0 :=
      Finset.sum_eq_zero hall0
    linarith
  · intro hcut
    have hmem : supportArcs G x ∈ stCuts G w.1 w.2 :=
      (mem_stCuts_iff G w.1 w.2 (supportArcs G x)).2 hcut
    have h1 : cutSelectedProd G (supportArcs G x) x = 1 :=
      (cutSelectedProd_eq_one_iff G (supportArcs G x) hx).2
        fun e he ↦ (mem_supportArcs_iff G x e).1 he
    calc
      (1 : ℝ) = cutSelectedProd G (supportArcs G x) x := h1.symm
      _ ≤ ∑ c ∈ stCuts G w.1 w.2, cutSelectedProd G c x :=
        Finset.single_le_sum (fun c _ ↦ (isBinary_cutSelectedProd G c hx).nonneg) hmem

private lemma pos_sum_cutSelectedProd_iff_isSTCut {V : Type*} [Fintype V] (G : Digraph V)
    (w : V × V) {x : Arc G → ℝ} (hx : Optimization.IsBinaryVec x) :
    (0 < ∑ c ∈ stCuts G w.1 w.2, cutSelectedProd G c x) ↔
      IsSTCut G w.1 w.2 (supportArcs G x : Set (Arc G)) := by
  constructor
  · intro hpos
    by_contra hnot
    have hall0 : ∀ c ∈ stCuts G w.1 w.2, cutSelectedProd G c x = 0 := by
      intro c hc
      by_contra hne0
      have h1 : cutSelectedProd G c x = 1 :=
        (isBinary_cutSelectedProd G c hx).eq_one_of_ne_zero hne0
      exact hnot (((mem_stCuts_iff G w.1 w.2 c).1 hc).mono
        ((cutSelectedProd_eq_one_iff_subset G c hx).1 h1))
    have hzero : ∑ c ∈ stCuts G w.1 w.2, cutSelectedProd G c x = 0 :=
      Finset.sum_eq_zero hall0
    linarith
  · intro hcut
    have h1 := (one_le_sum_cutSelectedProd_iff_isSTCut G w hx).2 hcut
    linarith

/-- Feasibility predicate for `NCSP1`: `x` is binary and for every O/D pair `w ∈ W`, at least
one `(w.1, w.2)`-cut has all its links selected by `x`. -/
def IsNCSP1Feasible {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (x : Arc G → ℝ) : Prop :=
  Optimization.IsBinaryVec x ∧ ∀ w ∈ W, 1 ≤ ∑ c ∈ stCuts G w.1 w.2, cutSelectedProd G c x

/-- Definitional unfolding of `IsNCSP1Feasible`. -/
lemma isNCSP1Feasible_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (x : Arc G → ℝ) :
    IsNCSP1Feasible G W x =
      (Optimization.IsBinaryVec x ∧ ∀ w ∈ W, 1 ≤ ∑ c ∈ stCuts G w.1 w.2, cutSelectedProd G c x) :=
  rfl

/-- Characterization of `IsNCSP1Feasible`. -/
@[simp, grind =] theorem isNCSP1Feasible_iff {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (x : Arc G → ℝ) :
    IsNCSP1Feasible G W x ↔
      Optimization.IsBinaryVec x ∧ ∀ w ∈ W, 1 ≤ ∑ c ∈ stCuts G w.1 w.2, cutSelectedProd G c x :=
  Iff.rfl

/-- Objective function of `NCSP1`: total number of links equipped with sensors. -/
noncomputable def ncsp1Obj {V : Type*} [Fintype V] (G : Digraph V) (x : Arc G → ℝ) : ℝ := by
  classical exact ∑ e : Arc G, x e

/-- Definitional unfolding of `ncsp1Obj`. -/
lemma ncsp1Obj_def {V : Type*} [Fintype V] (G : Digraph V) (x : Arc G → ℝ) :
    ncsp1Obj G x = by classical exact ∑ e : Arc G, x e := rfl

private lemma ncsp1Obj_eq_sclp1Obj {V : Type*} [Fintype V] (G : Digraph V) (x : Arc G → ℝ) :
    ncsp1Obj G x = sclp1Obj G x := by
  rw [ncsp1Obj_def, sclp1Obj_def]

/-- Optimality predicate for `NCSP1`. -/
def IsNCSP1Optimal {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (x : Arc G → ℝ) : Prop :=
  IsNCSP1Feasible G W x ∧ ∀ x', IsNCSP1Feasible G W x' → ncsp1Obj G x ≤ ncsp1Obj G x'

/-- Definitional unfolding of `IsNCSP1Optimal`. -/
lemma isNCSP1Optimal_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (x : Arc G → ℝ) :
    IsNCSP1Optimal G W x =
      (IsNCSP1Feasible G W x ∧ ∀ x', IsNCSP1Feasible G W x' → ncsp1Obj G x ≤ ncsp1Obj G x') :=
  rfl

/-- Characterization of `IsNCSP1Optimal`. -/
@[simp, grind =] theorem isNCSP1Optimal_iff {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (x : Arc G → ℝ) :
    IsNCSP1Optimal G W x ↔
      IsNCSP1Feasible G W x ∧ ∀ x', IsNCSP1Feasible G W x' → ncsp1Obj G x ≤ ncsp1Obj G x' :=
  Iff.rfl

/-- Optimal objective value of `NCSP1` over all feasible sensor allocations. -/
noncomputable def ncsp1MinValue {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) : ℝ :=
  sInf (ncsp1Obj G '' {x | IsNCSP1Feasible G W x})

/-- Definitional unfolding of `ncsp1MinValue`. -/
lemma ncsp1MinValue_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V)) :
    ncsp1MinValue G W = sInf (ncsp1Obj G '' {x | IsNCSP1Feasible G W x}) := rfl

/-- `NCSP1` and `SCLP1` have identical feasible sensor vectors. -/
theorem isNCSP1Feasible_iff_isSCLP1Feasible {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (x : Arc G → ℝ) :
    IsNCSP1Feasible G W x ↔ IsSCLP1Feasible G W x := by
  rw [isNCSP1Feasible_iff, isSCLP1Feasible_iff_forall_isSTCut]
  refine and_congr_right fun hx ↦ forall₂_congr fun w _ ↦ ?_
  exact one_le_sum_cutSelectedProd_iff_isSTCut G w hx

/-- `NCSP1` and `SCLP1` have identical optimal sensor vectors. -/
theorem isNCSP1Optimal_iff_isSCLP1Optimal {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (x : Arc G → ℝ) :
    IsNCSP1Optimal G W x ↔ IsSCLP1Optimal G W x := by
  simp only [isNCSP1Optimal_iff, isSCLP1Optimal_iff, isNCSP1Feasible_iff_isSCLP1Feasible,
    ncsp1Obj_eq_sclp1Obj]

/-- The optimal value of `NCSP1` equals the optimal value of `SCLP1`. -/
theorem ncsp1MinValue_eq_sclp1MinValue {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) :
    ncsp1MinValue G W = sclp1MinValue G W := by
  rw [ncsp1MinValue_def, sclp1MinValue_def]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, isNCSP1Feasible_iff_isSCLP1Feasible,
    ncsp1Obj_eq_sclp1Obj]

/-- Feasibility predicate for `NCSP2`: `x` is binary and uses at most `K` sensors. -/
def IsNCSP2Feasible {V : Type*} [Fintype V] (G : Digraph V) (K : ℝ) (x : Arc G → ℝ) : Prop := by
  classical exact Optimization.IsBinaryVec x ∧ ∑ e : Arc G, x e ≤ K

/-- Definitional unfolding of `IsNCSP2Feasible`. -/
lemma isNCSP2Feasible_def {V : Type*} [Fintype V] (G : Digraph V) (K : ℝ) (x : Arc G → ℝ) :
    IsNCSP2Feasible G K x = by
      classical exact Optimization.IsBinaryVec x ∧ ∑ e : Arc G, x e ≤ K :=
  rfl

/-- Characterization of `IsNCSP2Feasible`. -/
@[simp, grind =] theorem isNCSP2Feasible_iff {V : Type*} [Fintype V] (G : Digraph V) (K : ℝ)
    (x : Arc G → ℝ) :
    IsNCSP2Feasible G K x ↔
      Optimization.IsBinaryVec x ∧ (by classical exact ∑ e : Arc G, x e) ≤ K := by
  classical rfl

/-- Objective function of `NCSP2`: number of O/D pairs `w ∈ W` for which at least one
`(w.1, w.2)`-cut has all its links selected by `x`. -/
noncomputable def ncsp2Obj {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (x : Arc G → ℝ) : ℝ :=
  ∑ w ∈ W, stepFn (∑ c ∈ stCuts G w.1 w.2, cutSelectedProd G c x)

/-- Definitional unfolding of `ncsp2Obj`. -/
lemma ncsp2Obj_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (x : Arc G → ℝ) :
    ncsp2Obj G W x = ∑ w ∈ W, stepFn (∑ c ∈ stCuts G w.1 w.2, cutSelectedProd G c x) :=
  rfl

/-- Optimality predicate for `NCSP2`. -/
def IsNCSP2Optimal {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V)) (K : ℝ)
    (x : Arc G → ℝ) : Prop :=
  IsNCSP2Feasible G K x ∧ ∀ x', IsNCSP2Feasible G K x' → ncsp2Obj G W x' ≤ ncsp2Obj G W x

/-- Definitional unfolding of `IsNCSP2Optimal`. -/
lemma isNCSP2Optimal_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V)) (K : ℝ)
    (x : Arc G → ℝ) :
    IsNCSP2Optimal G W K x =
      (IsNCSP2Feasible G K x ∧ ∀ x', IsNCSP2Feasible G K x' → ncsp2Obj G W x' ≤ ncsp2Obj G W x) :=
  rfl

/-- Characterization of `IsNCSP2Optimal`. -/
@[simp, grind =] theorem isNCSP2Optimal_iff {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (K : ℝ) (x : Arc G → ℝ) :
    IsNCSP2Optimal G W K x ↔
      IsNCSP2Feasible G K x ∧ ∀ x', IsNCSP2Feasible G K x' → ncsp2Obj G W x' ≤ ncsp2Obj G W x :=
  Iff.rfl

/-- Optimal objective value of `NCSP2` under link budget `K`. -/
noncomputable def ncsp2MaxValue {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (K : ℝ) : ℝ :=
  sSup {v | ∃ x, IsNCSP2Feasible G K x ∧ ncsp2Obj G W x = v}

/-- Definitional unfolding of `ncsp2MaxValue`. -/
lemma ncsp2MaxValue_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V)) (K : ℝ) :
    ncsp2MaxValue G W K = sSup {v | ∃ x, IsNCSP2Feasible G K x ∧ ncsp2Obj G W x = v} :=
  rfl

/-- For any binary link vector `x`, `ncsp2Obj G W x` equals the number of O/D pairs `w ∈ W`
separated by `supportArcs G x`. -/
theorem ncsp2Obj_eq_card_observed {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    {x : Arc G → ℝ} (hx : Optimization.IsBinaryVec x) :
    ncsp2Obj G W x =
      by classical exact
        ((W.filter fun w ↦ IsSTCut G w.1 w.2 (supportArcs G x : Set (Arc G))).card : ℝ) := by
  classical
  rw [ncsp2Obj_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hcut : IsSTCut G w.1 w.2 (supportArcs G x : Set (Arc G))
  · have hpos : 0 < ∑ c ∈ stCuts G w.1 w.2, cutSelectedProd G c x :=
      (pos_sum_cutSelectedProd_iff_isSTCut G w hx).2 hcut
    rw [stepFn_of_pos hpos]
    (split_ifs; norm_num)
  · have hle : ∑ c ∈ stCuts G w.1 w.2, cutSelectedProd G c x ≤ 0 :=
      not_lt.1 (fun hpos ↦ hcut ((pos_sum_cutSelectedProd_iff_isSTCut G w hx).1 hpos))
    rw [stepFn_of_nonpos hle]
    (split_ifs; norm_num)

private lemma zero_isNCSP2Feasible {V : Type*} [Fintype V] (G : Digraph V) {K : ℝ}
    (hK : 0 ≤ K) : IsNCSP2Feasible G K (0 : Arc G → ℝ) := by
  rw [isNCSP2Feasible_iff]
  refine ⟨Optimization.isBinaryVec_zero, ?_⟩
  simp [hK]

private lemma finite_ncsp2Obj_image {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (K : ℝ) :
    {v | ∃ x, IsNCSP2Feasible G K x ∧ ncsp2Obj G W x = v}.Finite := by
  classical
  let B : Finset ℝ := W.powerset.image fun T : Finset (V × V) ↦ (T.card : ℝ)
  refine B.finite_toSet.subset ?_
  rintro v ⟨x, hx, rfl⟩
  rw [isNCSP2Feasible_iff] at hx
  rw [ncsp2Obj_eq_card_observed G W hx.1]
  exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_powerset.2
    (Finset.filter_subset _ _)))

/-- For any nonnegative link budget `0 ≤ K`, `NCSP2` admits an optimal binary solution attaining
`ncsp2MaxValue G W K`. -/
theorem exists_isNCSP2Optimal {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ x, IsNCSP2Optimal G W K x ∧ ncsp2Obj G W x = ncsp2MaxValue G W K := by
  let S : Set ℝ := {v | ∃ x, IsNCSP2Feasible G K x ∧ ncsp2Obj G W x = v}
  have hS_ne : S.Nonempty := ⟨ncsp2Obj G W 0, 0, zero_isNCSP2Feasible G hK, rfl⟩
  have hS_fin : S.Finite := finite_ncsp2Obj_image G W K
  obtain ⟨x, hx, hval⟩ := hS_ne.csSup_mem hS_fin
  refine ⟨x, ⟨hx, fun x' hx' ↦ ?_⟩, hval⟩
  rw [hval]
  change ncsp2Obj G W x' ≤ sSup S
  exact le_csSup hS_fin.bddAbove ⟨x', hx', rfl⟩

/-- For any nonnegative link budget `0 ≤ K`, the non-linear cut-selection formulation `NCSP2`
attains the exact same maximum objective value as the repaired path-based formulation `SCLP2`. -/
theorem ncsp2MaxValue_eq_sclp2MaxValue {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) {K : ℝ} (hK : 0 ≤ K) :
    ncsp2MaxValue G W K = sclp2MaxValue G W K := by
  let S_N : Set ℝ := {v | ∃ x, IsNCSP2Feasible G K x ∧ ncsp2Obj G W x = v}
  let S_S : Set ℝ := {v | ∃ x α, IsSCLP2Feasible G W K x α ∧ sclp2Obj W α = v}
  have hSN_ne : S_N.Nonempty := ⟨ncsp2Obj G W 0, 0, zero_isNCSP2Feasible G hK, rfl⟩
  have hSS_ne : S_S.Nonempty := ⟨sclp2Obj W 0, 0, 0, zero_isSCLP2Feasible G W hK, rfl⟩
  have hSN_fin : S_N.Finite := finite_ncsp2Obj_image G W K
  have hSS_fin : S_S.Finite := finite_sclp2Obj_image G W K
  have hsub : S_N ⊆ S_S := by
    rintro v ⟨x, hx, rfl⟩
    rw [isNCSP2Feasible_iff] at hx
    let α : V × V → ℝ := fun w ↦ stepFn (∑ c ∈ stCuts G w.1 w.2, cutSelectedProd G c x)
    refine ⟨x, α, ?_, rfl⟩
    rw [isSCLP2Feasible_iff]
    refine ⟨hx.1, fun w _ ↦ isBinary_stepFn _, fun w _ P hP ↦ ?_, hx.2⟩
    rcases (Optimization.isBinary_iff (α w)).1 (isBinary_stepFn _) with h0 | h1
    · rw [h0]
      exact sum_linkPathIncidence_mul_nonneg G P hx.1
    · rw [h1]
      have hpos : 0 < ∑ c ∈ stCuts G w.1 w.2, cutSelectedProd G c x := by
        by_contra hle
        rw [not_lt] at hle
        have hα0 : α w = 0 := stepFn_of_nonpos hle
        linarith
      have hcut : IsSTCut G w.1 w.2 (supportArcs G x : Set (Arc G)) :=
        (pos_sum_cutSelectedProd_iff_isSTCut G w hx.1).1 hpos
      obtain ⟨e, heP, hex⟩ :=
        (isSTCut_iff_forall_mem_simplePaths_intersects G w.1 w.2
          (supportArcs G x : Set (Arc G))).1 hcut P hP
      exact (one_le_sum_linkPathIncidence_mul_iff G P hx.1).2 ⟨e, heP, hex⟩
  have hle1 : ncsp2MaxValue G W K ≤ sclp2MaxValue G W K :=
    csSup_le_csSup hSS_fin.bddAbove hSN_ne hsub
  have hle2 : sclp2MaxValue G W K ≤ ncsp2MaxValue G W K := by
    rw [sclp2MaxValue_def, ncsp2MaxValue_def]
    refine csSup_le hSS_ne ?_
    rintro v ⟨x, α, hxα, rfl⟩
    rw [isSCLP2Feasible_iff] at hxα
    have hxN : IsNCSP2Feasible G K x := (isNCSP2Feasible_iff G K x).2 ⟨hxα.1, hxα.2.2.2⟩
    have hv_le : sclp2Obj W α ≤ ncsp2Obj G W x := by
      rw [sclp2Obj_def, ncsp2Obj_def]
      refine Finset.sum_le_sum fun w hw ↦ ?_
      rcases (Optimization.isBinary_iff (α w)).1 (hxα.2.1 w hw) with h0 | h1
      · rw [h0]
        exact (isBinary_stepFn _).nonneg
      · rw [h1]
        have hcut : IsSTCut G w.1 w.2 (supportArcs G x : Set (Arc G)) := by
          rw [isSTCut_iff_forall_mem_simplePaths_intersects]
          intro P hP
          have h1P : (1 : ℝ) ≤ by classical exact ∑ e : Arc G, linkPathIncidence P e * x e := by
            have := hxα.2.2.1 w hw P hP
            rwa [h1] at this
          simpa only [SetLike.mem_coe] using
            (one_le_sum_linkPathIncidence_mul_iff G P hxα.1).1 h1P
        have hpos : 0 < ∑ c ∈ stCuts G w.1 w.2, cutSelectedProd G c x :=
          (pos_sum_cutSelectedProd_iff_isSTCut G w hxα.1).2 hcut
        rw [stepFn_of_pos hpos]
    exact hv_le.trans (le_csSup hSN_fin.bddAbove ⟨x, hxN, rfl⟩)
  exact le_antisymm hle1 hle2

end NonlinearCutSelection

/-! ### Section 4: Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

private def diamondDigraph : Digraph (Fin 3) where
  Adj u v := u.val < v.val

private instance : DecidableRel diamondDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.val < v.val))

private def diamondArc01 : Arc diamondDigraph := ⟨(0, 1), by decide⟩

private def diamondArc02 : Arc diamondDigraph := ⟨(0, 2), by decide⟩

private def diamondArc12 : Arc diamondDigraph := ⟨(1, 2), by decide⟩

private lemma diamondArc02_ne_01 : diamondArc02 ≠ diamondArc01 := by
  intro h
  have : (diamondArc02.1 : Fin 3 × Fin 3) = diamondArc01.1 := congrArg Subtype.val h
  exact absurd this (by decide)

private lemma diamondArc02_ne_12 : diamondArc02 ≠ diamondArc12 := by
  intro h
  have : (diamondArc02.1 : Fin 3 × Fin 3) = diamondArc12.1 := congrArg Subtype.val h
  exact absurd this (by decide)

private lemma diamond_cut_card_ge_two {x : Arc diamondDigraph → ℝ}
    (hcut : IsSTCut diamondDigraph 0 2 (supportArcs diamondDigraph x : Set (Arc diamondDigraph))) :
    2 ≤ (supportArcs diamondDigraph x).card := by
  have he02 : diamondArc02 ∈ supportArcs diamondDigraph x := by
    by_contra hnot
    exact hcut (Relation.ReflTransGen.single ⟨show diamondDigraph.Adj 0 2 by decide, hnot⟩)
  have he01_or_12 :
      diamondArc01 ∈ supportArcs diamondDigraph x ∨
        diamondArc12 ∈ supportArcs diamondDigraph x := by
    by_contra hnot
    rw [not_or] at hnot
    exact hcut (Relation.ReflTransGen.head
      ⟨show diamondDigraph.Adj 0 1 by decide, hnot.1⟩
      (Relation.ReflTransGen.single ⟨show diamondDigraph.Adj 1 2 by decide, hnot.2⟩))
  rcases he01_or_12 with he01 | he12
  · have hsub : ({diamondArc02, diamondArc01} : Finset (Arc diamondDigraph)) ⊆
        supportArcs diamondDigraph x := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    simpa [Finset.card_pair diamondArc02_ne_01] using Finset.card_le_card hsub
  · have hsub : ({diamondArc02, diamondArc12} : Finset (Arc diamondDigraph)) ⊆
        supportArcs diamondDigraph x := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    simpa [Finset.card_pair diamondArc02_ne_12] using Finset.card_le_card hsub

private lemma diamond_outArcs_zero_eq :
    ({diamondArc01, diamondArc02} : Finset (Arc diamondDigraph)) =
      outArcs diamondDigraph 0 := by
  ext e
  rw [mem_outArcs_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl) <;> rfl
  · intro h0
    rcases e with ⟨⟨u, v⟩, hadj⟩
    change u = 0 at h0
    subst h0
    have hv : v.val = 1 ∨ v.val = 2 := by
      have hlt : (0 : ℕ) < v.val := hadj
      omega
    rcases hv with hv1 | hv2
    · exact Or.inl (Subtype.ext (Prod.ext rfl (Fin.ext hv1)))
    · exact Or.inr (Subtype.ext (Prod.ext rfl (Fin.ext hv2)))

private theorem sclp1_and_ncsp1_witness_diamondDigraph :
    let W : Finset (Fin 3 × Fin 3) := {(0, 2)}
    let xOpt : Arc diamondDigraph → ℝ :=
      arcIndicator diamondDigraph {diamondArc01, diamondArc02}
    IsSCLP1Optimal diamondDigraph W xOpt ∧
      IsNCSP1Optimal diamondDigraph W xOpt ∧
      sclp1MinValue diamondDigraph W = 2 ∧
      ncsp1MinValue diamondDigraph W = 2 := by
  intro W xOpt
  have hxBin : Optimization.IsBinaryVec xOpt := isBinaryVec_arcIndicator _ _
  have hsupp : supportArcs diamondDigraph xOpt = {diamondArc01, diamondArc02} :=
    supportArcs_arcIndicator diamondDigraph _
  have hcut : IsSTCut diamondDigraph 0 2
      (supportArcs diamondDigraph xOpt : Set (Arc diamondDigraph)) := by
    rw [hsupp, diamond_outArcs_zero_eq]
    exact outArcs_isSTCut diamondDigraph (by decide)
  have hFeas : IsSCLP1Feasible diamondDigraph W xOpt := by
    rw [isSCLP1Feasible_iff_forall_isSTCut]
    refine ⟨hxBin, fun w hw ↦ ?_⟩
    simp only [W, Finset.mem_singleton] at hw
    rw [hw]
    exact hcut
  have hObj : sclp1Obj diamondDigraph xOpt = 2 := by
    rw [← card_supportArcs_eq_sclp1Obj diamondDigraph hxBin, hsupp,
      Finset.card_pair diamondArc02_ne_01.symm]
    norm_num
  have hOpt : IsSCLP1Optimal diamondDigraph W xOpt := by
    refine ⟨hFeas, fun x' hx' ↦ ?_⟩
    rw [isSCLP1Feasible_iff_forall_isSTCut] at hx'
    have hcut' := hx'.2 (0, 2) (Finset.mem_singleton.2 rfl)
    have hcard' : (2 : ℝ) ≤ ((supportArcs diamondDigraph x').card : ℝ) := by
      exact_mod_cast diamond_cut_card_ge_two hcut'
    rw [card_supportArcs_eq_sclp1Obj diamondDigraph hx'.1] at hcard'
    linarith
  obtain ⟨xMin, hxMinOpt, hxMinVal⟩ :=
    exists_isSCLP1Optimal diamondDigraph W fun w hw ↦ by
      simp only [W, Finset.mem_singleton] at hw
      rw [hw]
      decide
  have hMin : sclp1MinValue diamondDigraph W = 2 := by
    have hle1 : sclp1Obj diamondDigraph xOpt ≤ sclp1Obj diamondDigraph xMin :=
      hOpt.2 xMin hxMinOpt.1
    have hle2 : sclp1Obj diamondDigraph xMin ≤ sclp1Obj diamondDigraph xOpt :=
      hxMinOpt.2 xOpt hFeas
    linarith
  refine ⟨hOpt, (isNCSP1Optimal_iff_isSCLP1Optimal diamondDigraph W xOpt).2 hOpt, hMin, ?_⟩
  rw [ncsp1MinValue_eq_sclp1MinValue, hMin]

private theorem sclp2_ncsp2_and_literal_witness_diamondDigraph :
    let W : Finset (Fin 3 × Fin 3) := {(0, 2)}
    let xOpt : Arc diamondDigraph → ℝ :=
      arcIndicator diamondDigraph {diamondArc01, diamondArc02}
    sclp2MaxValue diamondDigraph W 1 = 0 ∧
      ncsp2MaxValue diamondDigraph W 1 = 0 ∧
      sclp2MaxValue diamondDigraph W 2 = 1 ∧
      ncsp2MaxValue diamondDigraph W 2 = 1 ∧
      (IsLiteralSCLP2Feasible diamondDigraph W xOpt 0 ∧ sclp2Obj W 0 = 0) := by
  intro W xOpt
  have hxBin : Optimization.IsBinaryVec xOpt := isBinaryVec_arcIndicator _ _
  have hsupp : supportArcs diamondDigraph xOpt = {diamondArc01, diamondArc02} :=
    supportArcs_arcIndicator diamondDigraph _
  have hcut : IsSTCut diamondDigraph 0 2
      (supportArcs diamondDigraph xOpt : Set (Arc diamondDigraph)) := by
    rw [hsupp, diamond_outArcs_zero_eq]
    exact outArcs_isSTCut diamondDigraph (by decide)
  have hObj : sclp1Obj diamondDigraph xOpt = 2 := by
    rw [← card_supportArcs_eq_sclp1Obj diamondDigraph hxBin, hsupp,
      Finset.card_pair diamondArc02_ne_01.symm]
    norm_num
  obtain ⟨x1, hx1Opt, hx1Val⟩ := exists_isNCSP2Optimal diamondDigraph W (K := 1) (by norm_num)
  have hmax1 : ncsp2MaxValue diamondDigraph W 1 = 0 := by
    have hx1Feas := (isNCSP2Feasible_iff diamondDigraph 1 x1).1 hx1Opt.1
    rcases hx1Feas with ⟨hx1Bin, hx1Budget⟩
    rw [← sclp1Obj_def] at hx1Budget
    have hnotcut : ¬ IsSTCut diamondDigraph 0 2
        (supportArcs diamondDigraph x1 : Set (Arc diamondDigraph)) := by
      intro hcut1
      have hcard1 : (2 : ℝ) ≤ ((supportArcs diamondDigraph x1).card : ℝ) := by
        exact_mod_cast diamond_cut_card_ge_two hcut1
      rw [card_supportArcs_eq_sclp1Obj diamondDigraph hx1Bin] at hcard1
      linarith
    rw [← hx1Val, ncsp2Obj_eq_card_observed diamondDigraph W hx1Bin]
    classical
    have hfilt : (W.filter fun w ↦
        IsSTCut diamondDigraph w.1 w.2 (supportArcs diamondDigraph x1 : Set (Arc diamondDigraph))) =
        ∅ := by
      ext w
      simp only [W, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and]
      rintro rfl
      exact hnotcut
    rw [hfilt]
    simp
  obtain ⟨x2, hx2Opt, hx2Val⟩ := exists_isNCSP2Optimal diamondDigraph W (K := 2) (by norm_num)
  have hxOpt2 : IsNCSP2Feasible diamondDigraph 2 xOpt := by
    rw [isNCSP2Feasible_iff, ← sclp1Obj_def]
    exact ⟨hxBin, by linarith⟩
  have hmax2 : ncsp2MaxValue diamondDigraph W 2 = 1 := by
    have hge : 1 ≤ ncsp2Obj diamondDigraph W x2 := by
      have hle := hx2Opt.2 xOpt hxOpt2
      rw [ncsp2Obj_eq_card_observed diamondDigraph W hxBin] at hle
      classical
      have hfilt : (W.filter fun w ↦
          IsSTCut diamondDigraph w.1 w.2
            (supportArcs diamondDigraph xOpt : Set (Arc diamondDigraph))) = W := by
        ext w
        simp only [W, Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl
        exact hcut
      rw [hfilt] at hle
      simpa [W] using hle
    have hle : ncsp2Obj diamondDigraph W x2 ≤ 1 := by
      rw [ncsp2Obj_eq_card_observed diamondDigraph W hx2Opt.1.1]
      classical
      have hcard : (W.filter fun w ↦
          IsSTCut diamondDigraph w.1 w.2
            (supportArcs diamondDigraph x2 : Set (Arc diamondDigraph))).card ≤ W.card :=
        Finset.card_filter_le _ _
      have hcardR : ((W.filter fun w ↦
          IsSTCut diamondDigraph w.1 w.2
            (supportArcs diamondDigraph x2 : Set (Arc diamondDigraph))).card : ℝ) ≤
          (W.card : ℝ) := by
        exact_mod_cast hcard
      simpa [W] using hcardR
    linarith
  have hLit : IsLiteralSCLP2Feasible diamondDigraph W xOpt 0 := by
    have hSCLP1 : IsSCLP1Feasible diamondDigraph W xOpt := by
      rw [isSCLP1Feasible_iff_forall_isSTCut]
      refine ⟨hxBin, fun w hw ↦ ?_⟩
      simp only [W, Finset.mem_singleton] at hw
      rw [hw]
      exact hcut
    rw [isSCLP1Feasible_iff] at hSCLP1
    rw [isLiteralSCLP2Feasible_iff]
    refine ⟨hxBin, fun w hw ↦ ?_, hSCLP1.2⟩
    split_ifs with hex
    · obtain ⟨P, hP, h0⟩ := hex
      have h1 := hSCLP1.2 w hw P hP
      linarith
    · rfl
  refine ⟨?_, hmax1, ?_, hmax2, hLit, literalSCLP2_obj_eq_zero diamondDigraph W hLit⟩
  · rw [← ncsp2MaxValue_eq_sclp2MaxValue diamondDigraph W (by norm_num), hmax1]
  · rw [← ncsp2MaxValue_eq_sclp2MaxValue diamondDigraph W (by norm_num), hmax2]

end Witnesses

end Papers.arxiv_2407_20472
