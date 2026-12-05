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

public import Papers.arxiv_2407_20472.MWCPCore
public import Papers.arxiv_2407_20472.NetworkCuts

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Cut Selection Problem Formulations (CSP0, CSP1, and CSP2)

This module formalizes the cut-link incidence matrix $\Psi$, the bipartite cut-link graph, and
the three mixed-integer / binary optimization formulations (CSP0, CSP1, and CSP2) from Satoshi
Sugiura's paper on the screen-line counter location problem with O/D cut selection, in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Cut-link incidence matrix $\Psi$ and bipartite cut graph**:
   enumerated O/D cut nodes `CutNode`, cardinality decomposition `card_cutNode_eq_sum`,
   cut-link incidence matrix `cutIncidenceMatrix`, bipartite adjacency `cspAdj`, and per-O/D
   cut fibres `odCutNodes`.
2. **General Cut Selection Problem (CSP0)**:
   binary and MILP feasibility (`IsCSP0BinaryFeasible`, `IsCSP0MILPFeasible`), objective `csp0Obj`,
   optimality predicates, optimal values `csp0BinaryMaxValue` and `csp0MILPMaxValue`, canonical
   right-variable rounding (`csp0_milp_eq_binary`), and MILP-to-binary exactness
   (`csp0MILPMaxValue_eq_csp0BinaryMaxValue`).
3. **Minimum-Link / Minimum-Cost Cut Selection Problem (CSP1)**:
   binary and MILP feasibility (`IsCSP1BinaryFeasible`, `IsCSP1MILPFeasible`), objective `csp1Obj`,
   optimality predicates, optimal values `csp1BinaryMinValue` and `csp1MILPMinValue`, canonical
   right-variable rounding (`csp1_milp_le_binary`), strict-positivity integrality of link
   variables (`IsCSP1MILPOptimal.isBinaryVec_of_pos`), O/D cut-covering equivalence
   (`exists_isCSP1BinaryFeasible_iff_forall_isSTCut`), and optimal attainment
   (`exists_isCSP1Optimal`, `csp1MILPMinValue_eq_csp1BinaryMinValue`).
4. **Budget-Constrained Max-Coverage Cut Selection Problem (CSP2)**:
   binary and MILP feasibility (`IsCSP2BinaryFeasible`, `IsCSP2MILPFeasible`), objective `csp2Obj`,
   optimality predicates, optimal values `csp2BinaryMaxValue` and `csp2MILPMaxValue`, MILP-to-binary
   exactness (`csp2MILPMaxValue_eq_csp2BinaryMaxValue`), and unit-weight O/D coverage
   characterization (`csp2_unit_le_card_observed`,
   `exists_isCSP2BinaryFeasible_unit_eq_card_observed`).

## Main declarations

- `Papers.arxiv_2407_20472.CutNode`, `Papers.arxiv_2407_20472.card_cutNode_eq_sum`,
  `Papers.arxiv_2407_20472.cutIncidenceMatrix`, `Papers.arxiv_2407_20472.cspAdj`,
  `Papers.arxiv_2407_20472.cutIncidenceMatrix_eq_one_iff_cspAdj`,
  `Papers.arxiv_2407_20472.odCutNodes`
- `Papers.arxiv_2407_20472.IsCSP0BinaryFeasible`,
  `Papers.arxiv_2407_20472.IsCSP0MILPFeasible`, `Papers.arxiv_2407_20472.csp0Obj`,
  `Papers.arxiv_2407_20472.IsCSP0BinaryOptimal`,
  `Papers.arxiv_2407_20472.IsCSP0MILPOptimal`,
  `Papers.arxiv_2407_20472.csp0BinaryMaxValue`,
  `Papers.arxiv_2407_20472.csp0MILPMaxValue`,
  `Papers.arxiv_2407_20472.csp0_milp_eq_binary`,
  `Papers.arxiv_2407_20472.csp0MILPMaxValue_eq_csp0BinaryMaxValue`
- `Papers.arxiv_2407_20472.IsCSP1BinaryFeasible`,
  `Papers.arxiv_2407_20472.IsCSP1MILPFeasible`, `Papers.arxiv_2407_20472.csp1Obj`,
  `Papers.arxiv_2407_20472.IsCSP1BinaryOptimal`,
  `Papers.arxiv_2407_20472.IsCSP1MILPOptimal`,
  `Papers.arxiv_2407_20472.csp1BinaryMinValue`,
  `Papers.arxiv_2407_20472.csp1MILPMinValue`,
  `Papers.arxiv_2407_20472.csp1_milp_le_binary`,
  `Papers.arxiv_2407_20472.IsCSP1MILPOptimal.isBinaryVec_of_pos`,
  `Papers.arxiv_2407_20472.exists_isCSP1BinaryFeasible_iff_forall_isSTCut`,
  `Papers.arxiv_2407_20472.exists_isCSP1Optimal`
- `Papers.arxiv_2407_20472.IsCSP2BinaryFeasible`,
  `Papers.arxiv_2407_20472.IsCSP2MILPFeasible`, `Papers.arxiv_2407_20472.csp2Obj`,
  `Papers.arxiv_2407_20472.IsCSP2BinaryOptimal`,
  `Papers.arxiv_2407_20472.IsCSP2MILPOptimal`,
  `Papers.arxiv_2407_20472.csp2BinaryMaxValue`,
  `Papers.arxiv_2407_20472.csp2MILPMaxValue`,
  `Papers.arxiv_2407_20472.csp2MILPMaxValue_eq_csp2BinaryMaxValue`,
  `Papers.arxiv_2407_20472.csp2_unit_le_card_observed`,
  `Papers.arxiv_2407_20472.exists_isCSP2BinaryFeasible_unit_eq_card_observed`

## Source correspondence

- `tslp_csp_eng.tex`:
  - Cut-link incidence matrix $\Psi$ and bipartite cut graph: `CutNode`,
    `card_cutNode_eq_sum`, `cutIncidenceMatrix`, `cspAdj`, `odCutNodes`.
  - General Cut Selection Problem (CSP0): `IsCSP0BinaryFeasible`, `IsCSP0MILPFeasible`,
    `csp0Obj`, `csp0_milp_eq_binary`, `csp0MILPMaxValue_eq_csp0BinaryMaxValue`.
  - Minimum-link / minimum-cost Cut Selection Problem (CSP1): `IsCSP1BinaryFeasible`,
    `IsCSP1MILPFeasible`, `csp1Obj`, `csp1_milp_le_binary`,
    `IsCSP1MILPOptimal.isBinaryVec_of_pos`,
    `exists_isCSP1BinaryFeasible_iff_forall_isSTCut`, `exists_isCSP1Optimal`.
  - Budget-constrained max-coverage Cut Selection Problem (CSP2): `IsCSP2BinaryFeasible`,
    `IsCSP2MILPFeasible`, `csp2Obj`, `csp2MILPMaxValue_eq_csp2BinaryMaxValue`,
    `csp2_unit_le_card_observed`, `exists_isCSP2BinaryFeasible_unit_eq_card_observed`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_20472

/-! ### Section 1: Cut-Link Incidence Matrix and Bipartite Cut Graph -/

section IncidenceAndBipartiteGraph

/-- Left-hand node set $N^L$ of the bipartite cut-link graph: pairs `(w, c)` where `w` is an O/D
pair in `W` and `c` is an `(w.1, w.2)`-cut in `G`. -/
abbrev CutNode {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V)) : Type _ :=
  Σ w : W, {c : Finset (Arc G) // c ∈ stCuts G w.1.1 w.1.2}

/-- The total number of cut nodes equals the sum of `(s, t)`-cut counts over all O/D pairs in
`W`. -/
theorem card_cutNode_eq_sum {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V)) :
    Fintype.card (CutNode G W) = ∑ w ∈ W, (stCuts G w.1 w.2).card := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe]
  exact Finset.sum_coe_sort W (fun w ↦ (stCuts G w.1 w.2).card)

/-- The cut-link incidence matrix $\Psi$ whose `(l, r)` entry is `1` when directed link `r`
belongs to cut `l`, and `0` otherwise. -/
noncomputable def cutIncidenceMatrix {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) : Matrix (CutNode G W) (Arc G) ℝ := by
  classical exact Matrix.of fun l r ↦ if r ∈ l.2.1 then 1 else 0

/-- Definitional unfolding of `cutIncidenceMatrix`. -/
lemma cutIncidenceMatrix_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V)) :
    cutIncidenceMatrix G W = by
      classical exact Matrix.of fun l r ↦ if r ∈ l.2.1 then 1 else 0 :=
  rfl

/-- Entry evaluation of `cutIncidenceMatrix` at a link `r` belonging to cut `l`. -/
@[simp, grind =]
theorem cutIncidenceMatrix_apply_of_mem {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) {l : CutNode G W} {r : Arc G} (hr : r ∈ l.2.1) :
    cutIncidenceMatrix G W l r = 1 := by
  classical simp [cutIncidenceMatrix, hr]

/-- Entry evaluation of `cutIncidenceMatrix` at a link `r` not belonging to cut `l`. -/
@[simp, grind =]
theorem cutIncidenceMatrix_apply_of_notMem {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) {l : CutNode G W} {r : Arc G} (hr : r ∉ l.2.1) :
    cutIncidenceMatrix G W l r = 0 := by
  classical simp [cutIncidenceMatrix, hr]

/-- Bipartite adjacency relation between cut nodes `l : CutNode G W` and directed links
`r : Arc G`: `l` and `r` are adjacent iff `r` belongs to cut `l`. -/
def cspAdj {V : Type*} [Fintype V] {G : Digraph V} {W : Finset (V × V)}
    (l : CutNode G W) (r : Arc G) : Prop :=
  r ∈ l.2.1

/-- Definitional unfolding of `cspAdj`. -/
lemma cspAdj_def {V : Type*} [Fintype V] {G : Digraph V} {W : Finset (V × V)}
    (l : CutNode G W) (r : Arc G) :
    cspAdj l r = (r ∈ l.2.1) :=
  rfl

/-- Characterization of `cspAdj`. -/
@[simp, grind =]
theorem cspAdj_iff {V : Type*} [Fintype V] {G : Digraph V} {W : Finset (V × V)}
    (l : CutNode G W) (r : Arc G) :
    cspAdj l r ↔ r ∈ l.2.1 :=
  Iff.rfl

/-- Entry `cutIncidenceMatrix G W l r` equals `1` iff `cspAdj l r` holds. -/
theorem cutIncidenceMatrix_eq_one_iff_cspAdj {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (l : CutNode G W) (r : Arc G) :
    cutIncidenceMatrix G W l r = 1 ↔ cspAdj l r := by
  classical
  by_cases hr : r ∈ l.2.1
  · simp [hr]
  · simp [hr]

/-- The finite set of cut nodes in `CutNode G W` corresponding to a given O/D pair `w : W`. -/
noncomputable def odCutNodes {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (w : W) : Finset (CutNode G W) := by
  classical exact Finset.univ.filter fun l ↦ l.1 = w

/-- Definitional unfolding of `odCutNodes`. -/
lemma odCutNodes_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V)) (w : W) :
    odCutNodes G W w = by classical exact Finset.univ.filter fun l ↦ l.1 = w :=
  rfl

/-- Membership characterization for `odCutNodes`. -/
@[simp, grind =]
theorem mem_odCutNodes_iff {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (w : W) (l : CutNode G W) :
    l ∈ odCutNodes G W w ↔ l.1 = w := by
  classical simp [odCutNodes]

/-- For an O/D pair `w` with distinct endpoints `w.1.1 ≠ w.1.2`, `odCutNodes G W w` is
nonempty. -/
theorem odCutNodes_nonempty_of_ne {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) {w : W} (hne : w.1.1 ≠ w.1.2) :
    (odCutNodes G W w).Nonempty := by
  obtain ⟨c, hc⟩ := stCuts_nonempty G hne
  exact ⟨⟨w, c, hc⟩, (mem_odCutNodes_iff G W w _).2 rfl⟩

/-- Cut-node fibres `odCutNodes G W w` over distinct O/D pairs are pairwise disjoint. -/
theorem pairwise_disjoint_odCutNodes {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) :
    Pairwise fun w₁ w₂ : W ↦ Disjoint (odCutNodes G W w₁) (odCutNodes G W w₂) := by
  intro w₁ w₂ hne
  rw [Finset.disjoint_left]
  intro l h₁ h₂
  rw [mem_odCutNodes_iff] at h₁ h₂
  exact hne (h₁.symm.trans h₂)

/-- The disjoint union of `odCutNodes G W w` over all `w : W` covers `Finset.univ`. -/
theorem biUnion_odCutNodes {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    (W : Finset (V × V)) :
    (Finset.univ : Finset W).biUnion (odCutNodes G W) = Finset.univ := by
  ext l
  simp

/-- Summing a function over `CutNode G W` decomposes into an outer sum over `w : W` and an inner
sum over `odCutNodes G W w`. -/
theorem sum_cutNode_eq_sum_odCutNodes {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (f : CutNode G W → ℝ) :
    ∑ l : CutNode G W, f l = ∑ w : W, ∑ l ∈ odCutNodes G W w, f l := by
  classical
  let g : W → ℝ := fun w ↦ ∑ c : {c : Finset (Arc G) // c ∈ stCuts G w.1.1 w.1.2}, f ⟨w, c⟩
  change ∑ l : CutNode G W, f l = ∑ w : W, ∑ l ∈ odCutNodes G W w, f l
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [odCutNodes_def, Finset.sum_filter, Fintype.sum_sigma]
  have hcongr : (∑ w' : W, ∑ c : {c : Finset (Arc G) // c ∈ stCuts G w'.1.1 w'.1.2},
      if (⟨w', c⟩ : CutNode G W).1 = w then f ⟨w', c⟩ else 0) =
      ∑ w' : W, (if w' = w then g w' else 0) := by
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    by_cases hw : w' = w
    · subst hw
      simp [g]
    · simp [hw]
  rw [hcongr, Finset.sum_ite_eq' Finset.univ w g]
  simp [g]

end IncidenceAndBipartiteGraph

/-! ### Section 2: General Cut Selection Problem (CSP0) -/

section CSP0

/-- Binary feasibility for CSP0: `(y, x)` is binary-feasible for the bipartite MWCP on `cspAdj`
and selects at most one cut per O/D pair `w : W`. -/
def IsCSP0BinaryFeasible {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (y : CutNode G W → ℝ) (x : Arc G → ℝ) : Prop :=
  IsMWCPBinaryFeasible (cspAdj (G := G) (W := W)) y x ∧
    ∀ w : W, ∑ l ∈ odCutNodes G W w, y l ≤ 1

/-- Definitional unfolding of `IsCSP0BinaryFeasible`. -/
lemma isCSP0BinaryFeasible_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP0BinaryFeasible G W y x =
      (IsMWCPBinaryFeasible (cspAdj (G := G) (W := W)) y x ∧
        ∀ w : W, ∑ l ∈ odCutNodes G W w, y l ≤ 1) :=
  rfl

/-- Characterization of `IsCSP0BinaryFeasible`. -/
@[simp, grind =]
theorem isCSP0BinaryFeasible_iff {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP0BinaryFeasible G W y x ↔
      IsMWCPBinaryFeasible (cspAdj (G := G) (W := W)) y x ∧
        ∀ w : W, ∑ l ∈ odCutNodes G W w, y l ≤ 1 :=
  Iff.rfl

/-- MILP feasibility for CSP0: `y` is binary, `x` is relaxed to `[0, 1]`, `y l ≤ x r` holds
for every link `r` in cut `l`, and at most one cut is selected per O/D pair `w : W`. -/
def IsCSP0MILPFeasible {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (y : CutNode G W → ℝ) (x : Arc G → ℝ) : Prop :=
  Optimization.IsBinaryVec y ∧ Optimization.IsUnitIntervalVec x ∧
    (∀ l r, cspAdj l r → y l ≤ x r) ∧ ∀ w : W, ∑ l ∈ odCutNodes G W w, y l ≤ 1

/-- Definitional unfolding of `IsCSP0MILPFeasible`. -/
lemma isCSP0MILPFeasible_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP0MILPFeasible G W y x =
      (Optimization.IsBinaryVec y ∧ Optimization.IsUnitIntervalVec x ∧
        (∀ l r, cspAdj l r → y l ≤ x r) ∧ ∀ w : W, ∑ l ∈ odCutNodes G W w, y l ≤ 1) :=
  rfl

/-- Characterization of `IsCSP0MILPFeasible`. -/
@[simp, grind =]
theorem isCSP0MILPFeasible_iff {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP0MILPFeasible G W y x ↔
      Optimization.IsBinaryVec y ∧ Optimization.IsUnitIntervalVec x ∧
        (∀ l r, cspAdj l r → y l ≤ x r) ∧ ∀ w : W, ∑ l ∈ odCutNodes G W w, y l ≤ 1 :=
  Iff.rfl

/-- Objective functional $\sum_l u_l y_l - \sum_r t_r x_r$ of CSP0. -/
noncomputable def csp0Obj {V : Type*} [Fintype V] {G : Digraph V} {W : Finset (V × V)}
    (u : CutNode G W → ℝ) (t : Arc G → ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) : ℝ := by
  classical exact mwcpObj u t y x

/-- Definitional unfolding of `csp0Obj`. -/
lemma csp0Obj_def {V : Type*} [Fintype V] {G : Digraph V} {W : Finset (V × V)}
    (u : CutNode G W → ℝ) (t : Arc G → ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    csp0Obj u t y x = by classical exact mwcpObj u t y x :=
  rfl

/-- Evaluation of `csp0Obj`. -/
@[simp, grind =]
theorem csp0Obj_apply {V : Type*} [Fintype V] {G : Digraph V} {W : Finset (V × V)}
    (u : CutNode G W → ℝ) (t : Arc G → ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    csp0Obj u t y x = by
      classical exact ∑ l : CutNode G W, u l * y l - ∑ r : Arc G, t r * x r := by
  classical rfl

/-- Binary optimality for CSP0. -/
def IsCSP0BinaryOptimal {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (u : CutNode G W → ℝ) (t : Arc G → ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) : Prop :=
  IsCSP0BinaryFeasible G W y x ∧
    ∀ y' x', IsCSP0BinaryFeasible G W y' x' → csp0Obj u t y' x' ≤ csp0Obj u t y x

/-- Definitional unfolding of `IsCSP0BinaryOptimal`. -/
lemma isCSP0BinaryOptimal_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (u : CutNode G W → ℝ) (t : Arc G → ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP0BinaryOptimal G W u t y x =
      (IsCSP0BinaryFeasible G W y x ∧
        ∀ y' x', IsCSP0BinaryFeasible G W y' x' → csp0Obj u t y' x' ≤ csp0Obj u t y x) :=
  rfl

/-- Characterization of `IsCSP0BinaryOptimal`. -/
@[simp, grind =]
theorem isCSP0BinaryOptimal_iff {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (u : CutNode G W → ℝ) (t : Arc G → ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP0BinaryOptimal G W u t y x ↔
      IsCSP0BinaryFeasible G W y x ∧
        ∀ y' x', IsCSP0BinaryFeasible G W y' x' → csp0Obj u t y' x' ≤ csp0Obj u t y x :=
  Iff.rfl

/-- MILP optimality for CSP0. -/
def IsCSP0MILPOptimal {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (u : CutNode G W → ℝ) (t : Arc G → ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) : Prop :=
  IsCSP0MILPFeasible G W y x ∧
    ∀ y' x', IsCSP0MILPFeasible G W y' x' → csp0Obj u t y' x' ≤ csp0Obj u t y x

/-- Definitional unfolding of `IsCSP0MILPOptimal`. -/
lemma isCSP0MILPOptimal_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (u : CutNode G W → ℝ) (t : Arc G → ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP0MILPOptimal G W u t y x =
      (IsCSP0MILPFeasible G W y x ∧
        ∀ y' x', IsCSP0MILPFeasible G W y' x' → csp0Obj u t y' x' ≤ csp0Obj u t y x) :=
  rfl

/-- Characterization of `IsCSP0MILPOptimal`. -/
@[simp, grind =]
theorem isCSP0MILPOptimal_iff {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (u : CutNode G W → ℝ) (t : Arc G → ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP0MILPOptimal G W u t y x ↔
      IsCSP0MILPFeasible G W y x ∧
        ∀ y' x', IsCSP0MILPFeasible G W y' x' → csp0Obj u t y' x' ≤ csp0Obj u t y x :=
  Iff.rfl

/-- Optimal binary objective value of CSP0. -/
noncomputable def csp0BinaryMaxValue {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (u : CutNode G W → ℝ) (t : Arc G → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ y x, IsCSP0BinaryFeasible G W y x ∧ csp0Obj u t y x = v}

/-- Definitional unfolding of `csp0BinaryMaxValue`. -/
lemma csp0BinaryMaxValue_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (u : CutNode G W → ℝ) (t : Arc G → ℝ) :
    csp0BinaryMaxValue G W u t =
      sSup {v : ℝ | ∃ y x, IsCSP0BinaryFeasible G W y x ∧ csp0Obj u t y x = v} :=
  rfl

/-- Optimal MILP objective value of CSP0. -/
noncomputable def csp0MILPMaxValue {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (u : CutNode G W → ℝ) (t : Arc G → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ y x, IsCSP0MILPFeasible G W y x ∧ csp0Obj u t y x = v}

/-- Definitional unfolding of `csp0MILPMaxValue`. -/
lemma csp0MILPMaxValue_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (u : CutNode G W → ℝ) (t : Arc G → ℝ) :
    csp0MILPMaxValue G W u t =
      sSup {v : ℝ | ∃ y x, IsCSP0MILPFeasible G W y x ∧ csp0Obj u t y x = v} :=
  rfl

/-- Every binary-feasible solution of CSP0 is MILP-feasible. -/
theorem IsCSP0BinaryFeasible.isCSP0MILPFeasible {V : Type*} [Fintype V] {G : Digraph V}
    {W : Finset (V × V)} {y : CutNode G W → ℝ} {x : Arc G → ℝ}
    (h : IsCSP0BinaryFeasible G W y x) :
    IsCSP0MILPFeasible G W y x :=
  ⟨h.1.1, h.1.2.1.isUnitIntervalVec, h.1.2.2, h.2⟩

/-- The zero vector `(0, 0)` is binary-feasible for CSP0. -/
theorem isCSP0BinaryFeasible_zero {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V)) :
    IsCSP0BinaryFeasible G W 0 0 :=
  ⟨isMWCPBinaryFeasible_zero _, fun w ↦ by simp⟩

/-- For any binary `y` selecting at most one cut per O/D pair, pairing `y` with
`canonicalRight cspAdj y` yields a binary-feasible solution of CSP0. -/
theorem isCSP0BinaryFeasible_canonicalRight {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) {y : CutNode G W → ℝ} (hy : Optimization.IsBinaryVec y)
    (hw : ∀ w : W, ∑ l ∈ odCutNodes G W w, y l ≤ 1) :
    IsCSP0BinaryFeasible G W y (canonicalRight cspAdj y) :=
  ⟨isMWCPBinaryFeasible_canonicalRight cspAdj hy, hw⟩

/-- When link costs `t` are nonnegative, replacing `x` in any MILP-feasible CSP0 solution `(y, x)`
by `canonicalRight cspAdj y` yields a binary-feasible solution with at least as large objective
value. -/
theorem csp0_milp_eq_binary {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (u : CutNode G W → ℝ) {t : Arc G → ℝ} (ht : ∀ r, 0 ≤ t r)
    {y : CutNode G W → ℝ} {x : Arc G → ℝ} (h : IsCSP0MILPFeasible G W y x) :
    IsCSP0BinaryFeasible G W y (canonicalRight cspAdj y) ∧
      csp0Obj u t y x ≤ csp0Obj u t y (canonicalRight cspAdj y) := by
  classical
  rcases h with ⟨hy, hx, hadj, hw⟩
  exact ⟨isCSP0BinaryFeasible_canonicalRight G W hy hw,
    mwcpObj_le_canonicalRight u ht hy (fun r ↦ (hx r).1) hadj⟩

private lemma bddAbove_csp0MILP {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (u : CutNode G W → ℝ) (t : Arc G → ℝ) :
    BddAbove {v : ℝ | ∃ y x, IsCSP0MILPFeasible G W y x ∧ csp0Obj u t y x = v} := by
  classical
  refine ⟨∑ l : CutNode G W, max (u l) 0 + ∑ r : Arc G, max (-t r) 0, ?_⟩
  rintro _ ⟨y, x, ⟨hy, hx, _, _⟩, rfl⟩
  rw [csp0Obj_apply, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine add_le_add (Finset.sum_le_sum fun l _ ↦ ?_) (Finset.sum_le_sum fun r _ ↦ ?_)
  · rcases le_total 0 (u l) with hu | hu
    · calc
        u l * y l ≤ u l * 1 := mul_le_mul_of_nonneg_left (hy l).le_one hu
        _ = max (u l) 0 := by simp [hu]
    · calc
        u l * y l ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu (hy l).nonneg
        _ = max (u l) 0 := by simp [hu]
  · rw [← neg_mul]
    rcases le_total 0 (-t r) with ht | ht
    · calc
        (-t r) * x r ≤ (-t r) * 1 := mul_le_mul_of_nonneg_left (hx r).2 ht
        _ = max (-t r) 0 := by simp [ht]
    · calc
        (-t r) * x r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht (hx r).1
        _ = max (-t r) 0 := by simp [ht]

/-- When link costs `t` are nonnegative, the MILP relaxation of CSP0 has the exact same optimal
value as the binary formulation of CSP0. -/
theorem csp0MILPMaxValue_eq_csp0BinaryMaxValue {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (u : CutNode G W → ℝ) {t : Arc G → ℝ} (ht : ∀ r, 0 ≤ t r) :
    csp0MILPMaxValue G W u t = csp0BinaryMaxValue G W u t := by
  rw [csp0MILPMaxValue_def, csp0BinaryMaxValue_def]
  set S_bin : Set ℝ := {v : ℝ | ∃ y x, IsCSP0BinaryFeasible G W y x ∧ csp0Obj u t y x = v}
  set S_milp : Set ℝ := {v : ℝ | ∃ y x, IsCSP0MILPFeasible G W y x ∧ csp0Obj u t y x = v}
  have hSub : S_bin ⊆ S_milp := fun _ ⟨y, x, h, hv⟩ ↦ ⟨y, x, h.isCSP0MILPFeasible, hv⟩
  have hNE_bin : S_bin.Nonempty := ⟨csp0Obj u t 0 0, 0, 0, isCSP0BinaryFeasible_zero G W, rfl⟩
  have hNE_milp : S_milp.Nonempty := hNE_bin.mono hSub
  have hBdd_milp : BddAbove S_milp := bddAbove_csp0MILP G W u t
  have hBdd_bin : BddAbove S_bin := hBdd_milp.mono hSub
  refine le_antisymm ?_ (csSup_le_csSup hBdd_milp hNE_bin hSub)
  refine csSup_le hNE_milp ?_
  rintro _ ⟨y, x, hmilp, rfl⟩
  obtain ⟨hbin, hle⟩ := csp0_milp_eq_binary G W u ht hmilp
  exact hle.trans (le_csSup hBdd_bin ⟨y, canonicalRight cspAdj y, hbin, rfl⟩)

end CSP0

/-! ### Section 3: Minimum-Link / Minimum-Cost Cut Selection Problem (CSP1) -/

section CSP1

/-- Binary feasibility for CSP1: `(y, x)` is binary-feasible for the bipartite MWCP on `cspAdj`
and selects exactly one cut per O/D pair `w : W`. -/
def IsCSP1BinaryFeasible {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (y : CutNode G W → ℝ) (x : Arc G → ℝ) : Prop :=
  IsMWCPBinaryFeasible (cspAdj (G := G) (W := W)) y x ∧
    ∀ w : W, ∑ l ∈ odCutNodes G W w, y l = 1

/-- Definitional unfolding of `IsCSP1BinaryFeasible`. -/
lemma isCSP1BinaryFeasible_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP1BinaryFeasible G W y x =
      (IsMWCPBinaryFeasible (cspAdj (G := G) (W := W)) y x ∧
        ∀ w : W, ∑ l ∈ odCutNodes G W w, y l = 1) :=
  rfl

/-- Characterization of `IsCSP1BinaryFeasible`. -/
@[simp, grind =]
theorem isCSP1BinaryFeasible_iff {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP1BinaryFeasible G W y x ↔
      IsMWCPBinaryFeasible (cspAdj (G := G) (W := W)) y x ∧
        ∀ w : W, ∑ l ∈ odCutNodes G W w, y l = 1 :=
  Iff.rfl

/-- MILP feasibility for CSP1: `y` is binary, `x` is relaxed to `[0, 1]`, `y l ≤ x r` holds
for every link `r` in cut `l`, and exactly one cut is selected per O/D pair `w : W`. -/
def IsCSP1MILPFeasible {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (y : CutNode G W → ℝ) (x : Arc G → ℝ) : Prop :=
  Optimization.IsBinaryVec y ∧ Optimization.IsUnitIntervalVec x ∧
    (∀ l r, cspAdj l r → y l ≤ x r) ∧ ∀ w : W, ∑ l ∈ odCutNodes G W w, y l = 1

/-- Definitional unfolding of `IsCSP1MILPFeasible`. -/
lemma isCSP1MILPFeasible_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP1MILPFeasible G W y x =
      (Optimization.IsBinaryVec y ∧ Optimization.IsUnitIntervalVec x ∧
        (∀ l r, cspAdj l r → y l ≤ x r) ∧ ∀ w : W, ∑ l ∈ odCutNodes G W w, y l = 1) :=
  rfl

/-- Characterization of `IsCSP1MILPFeasible`. -/
@[simp, grind =]
theorem isCSP1MILPFeasible_iff {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP1MILPFeasible G W y x ↔
      Optimization.IsBinaryVec y ∧ Optimization.IsUnitIntervalVec x ∧
        (∀ l r, cspAdj l r → y l ≤ x r) ∧ ∀ w : W, ∑ l ∈ odCutNodes G W w, y l = 1 :=
  Iff.rfl

/-- Objective functional $\sum_r t_r x_r$ of CSP1. -/
noncomputable def csp1Obj {V : Type*} [Fintype V] {G : Digraph V} (t : Arc G → ℝ)
    (x : Arc G → ℝ) : ℝ := by
  classical exact ∑ r : Arc G, t r * x r

/-- Definitional unfolding of `csp1Obj`. -/
lemma csp1Obj_def {V : Type*} [Fintype V] {G : Digraph V} (t : Arc G → ℝ) (x : Arc G → ℝ) :
    csp1Obj t x = by classical exact ∑ r : Arc G, t r * x r :=
  rfl

/-- Evaluation of `csp1Obj`. -/
@[simp, grind =]
theorem csp1Obj_apply {V : Type*} [Fintype V] {G : Digraph V} (t : Arc G → ℝ) (x : Arc G → ℝ) :
    csp1Obj t x = by classical exact ∑ r : Arc G, t r * x r := by
  classical rfl

/-- Binary optimality for CSP1. -/
def IsCSP1BinaryOptimal {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (t : Arc G → ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) : Prop :=
  IsCSP1BinaryFeasible G W y x ∧
    ∀ y' x', IsCSP1BinaryFeasible G W y' x' → csp1Obj t x ≤ csp1Obj t x'

/-- Definitional unfolding of `IsCSP1BinaryOptimal`. -/
lemma isCSP1BinaryOptimal_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (t : Arc G → ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP1BinaryOptimal G W t y x =
      (IsCSP1BinaryFeasible G W y x ∧
        ∀ y' x', IsCSP1BinaryFeasible G W y' x' → csp1Obj t x ≤ csp1Obj t x') :=
  rfl

/-- Characterization of `IsCSP1BinaryOptimal`. -/
@[simp, grind =]
theorem isCSP1BinaryOptimal_iff {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (t : Arc G → ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP1BinaryOptimal G W t y x ↔
      IsCSP1BinaryFeasible G W y x ∧
        ∀ y' x', IsCSP1BinaryFeasible G W y' x' → csp1Obj t x ≤ csp1Obj t x' :=
  Iff.rfl

/-- MILP optimality for CSP1. -/
def IsCSP1MILPOptimal {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (t : Arc G → ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) : Prop :=
  IsCSP1MILPFeasible G W y x ∧
    ∀ y' x', IsCSP1MILPFeasible G W y' x' → csp1Obj t x ≤ csp1Obj t x'

/-- Definitional unfolding of `IsCSP1MILPOptimal`. -/
lemma isCSP1MILPOptimal_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (t : Arc G → ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP1MILPOptimal G W t y x =
      (IsCSP1MILPFeasible G W y x ∧
        ∀ y' x', IsCSP1MILPFeasible G W y' x' → csp1Obj t x ≤ csp1Obj t x') :=
  rfl

/-- Characterization of `IsCSP1MILPOptimal`. -/
@[simp, grind =]
theorem isCSP1MILPOptimal_iff {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (t : Arc G → ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP1MILPOptimal G W t y x ↔
      IsCSP1MILPFeasible G W y x ∧
        ∀ y' x', IsCSP1MILPFeasible G W y' x' → csp1Obj t x ≤ csp1Obj t x' :=
  Iff.rfl

/-- Optimal binary objective value of CSP1. -/
noncomputable def csp1BinaryMinValue {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (t : Arc G → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ y x, IsCSP1BinaryFeasible G W y x ∧ csp1Obj t x = v}

/-- Definitional unfolding of `csp1BinaryMinValue`. -/
lemma csp1BinaryMinValue_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (t : Arc G → ℝ) :
    csp1BinaryMinValue G W t =
      sInf {v : ℝ | ∃ y x, IsCSP1BinaryFeasible G W y x ∧ csp1Obj t x = v} :=
  rfl

/-- Optimal MILP objective value of CSP1. -/
noncomputable def csp1MILPMinValue {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (t : Arc G → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ y x, IsCSP1MILPFeasible G W y x ∧ csp1Obj t x = v}

/-- Definitional unfolding of `csp1MILPMinValue`. -/
lemma csp1MILPMinValue_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (t : Arc G → ℝ) :
    csp1MILPMinValue G W t =
      sInf {v : ℝ | ∃ y x, IsCSP1MILPFeasible G W y x ∧ csp1Obj t x = v} :=
  rfl

/-- Every binary-feasible solution of CSP1 is MILP-feasible. -/
theorem IsCSP1BinaryFeasible.isCSP1MILPFeasible {V : Type*} [Fintype V] {G : Digraph V}
    {W : Finset (V × V)} {y : CutNode G W → ℝ} {x : Arc G → ℝ}
    (h : IsCSP1BinaryFeasible G W y x) :
    IsCSP1MILPFeasible G W y x :=
  ⟨h.1.1, h.1.2.1.isUnitIntervalVec, h.1.2.2, h.2⟩

/-- For any binary `y` selecting exactly one cut per O/D pair, pairing `y` with
`canonicalRight cspAdj y` yields a binary-feasible solution of CSP1. -/
theorem isCSP1BinaryFeasible_canonicalRight {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) {y : CutNode G W → ℝ} (hy : Optimization.IsBinaryVec y)
    (hw : ∀ w : W, ∑ l ∈ odCutNodes G W w, y l = 1) :
    IsCSP1BinaryFeasible G W y (canonicalRight cspAdj y) :=
  ⟨isMWCPBinaryFeasible_canonicalRight cspAdj hy, hw⟩

/-- When link costs `t` are nonnegative, replacing `x` in any MILP-feasible CSP1 solution `(y, x)`
by `canonicalRight cspAdj y` yields a binary-feasible solution with at most as large objective
value. -/
theorem csp1_milp_le_binary {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    {t : Arc G → ℝ} (ht : ∀ r, 0 ≤ t r) {y : CutNode G W → ℝ} {x : Arc G → ℝ}
    (h : IsCSP1MILPFeasible G W y x) :
    IsCSP1BinaryFeasible G W y (canonicalRight cspAdj y) ∧
      csp1Obj t (canonicalRight cspAdj y) ≤ csp1Obj t x := by
  classical
  rcases h with ⟨hy, hx, hadj, hw⟩
  refine ⟨isCSP1BinaryFeasible_canonicalRight G W hy hw, ?_⟩
  rw [csp1Obj_apply, csp1Obj_apply]
  exact Finset.sum_le_sum fun r _ ↦
    mul_le_mul_of_nonneg_left (le_canonicalRight_of_isBinary hy (fun r ↦ (hx r).1) hadj r) (ht r)

/-- When all link costs `t r` are strictly positive, every MILP-optimal solution `(y, x)` of CSP1
automatically has binary link variables `x` and is binary-optimal for CSP1. -/
theorem IsCSP1MILPOptimal.isBinaryVec_of_pos {V : Type*} [Fintype V] {G : Digraph V}
    {W : Finset (V × V)} {t : Arc G → ℝ} (ht : ∀ r, 0 < t r)
    {y : CutNode G W → ℝ} {x : Arc G → ℝ} (hopt : IsCSP1MILPOptimal G W t y x) :
    Optimization.IsBinaryVec x ∧ IsCSP1BinaryOptimal G W t y x := by
  classical
  rcases hopt with ⟨hmilp, hmin⟩
  obtain ⟨hbin', hle⟩ := csp1_milp_le_binary G W (fun r ↦ (ht r).le) hmilp
  have hge : csp1Obj t x ≤ csp1Obj t (canonicalRight cspAdj y) :=
    hmin y (canonicalRight cspAdj y) hbin'.isCSP1MILPFeasible
  have heq_sum : ∑ r : Arc G, (t r * x r - t r * canonicalRight cspAdj y r) = 0 := by
    rw [Finset.sum_sub_distrib]
    rw [csp1Obj_apply, csp1Obj_apply] at hge hle
    exact sub_eq_zero.mpr (le_antisymm hge hle)
  have hnonneg : ∀ r ∈ (Finset.univ : Finset (Arc G)),
      0 ≤ t r * x r - t r * canonicalRight cspAdj y r := by
    intro r _
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (le_canonicalRight_of_isBinary hmilp.1 (fun r ↦ (hmilp.2.1 r).1) hmilp.2.2.1 r)
      (ht r).le)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp heq_sum
  have hx_eq : x = canonicalRight cspAdj y := by
    ext r
    have hr0 : t r * (x r - canonicalRight cspAdj y r) = 0 := by
      simpa [mul_sub] using hterm r (Finset.mem_univ r)
    rcases mul_eq_zero.mp hr0 with htr | hdiff
    · exact absurd htr (ht r).ne'
    · exact sub_eq_zero.mp hdiff
  subst hx_eq
  exact ⟨isBinaryVec_canonicalRight cspAdj y,
    ⟨hbin', fun y' x' h' ↦ hmin y' x' h'.isCSP1MILPFeasible⟩⟩

/-- A binary link vector `x : Arc G → ℝ` admits a cut-selection vector `y` making `(y, x)`
binary-feasible for CSP1 if and only if the selected link set `{e : Arc G | x e = 1}` is an
`(s, t)`-cut for every O/D pair `(s, t) ∈ W`. -/
theorem exists_isCSP1BinaryFeasible_iff_forall_isSTCut {V : Type*} [Fintype V]
    (G : Digraph V) (W : Finset (V × V)) {x : Arc G → ℝ} (hx : Optimization.IsBinaryVec x) :
    (∃ y : CutNode G W → ℝ, IsCSP1BinaryFeasible G W y x) ↔
      ∀ w ∈ W, IsSTCut G w.1 w.2 {e : Arc G | x e = 1} := by
  classical
  constructor
  · rintro ⟨y, ⟨hy, _, hadj⟩, hw⟩ w hwW
    have hsum : ∑ l ∈ odCutNodes G W ⟨w, hwW⟩, y l = 1 := hw ⟨w, hwW⟩
    have hex : ∃ l ∈ odCutNodes G W ⟨w, hwW⟩, y l ≠ 0 := by
      by_contra hnone
      push Not at hnone
      rw [Finset.sum_eq_zero hnone] at hsum
      exact zero_ne_one hsum
    obtain ⟨⟨⟨w', hw'⟩, c, hc⟩, hl_mem, hl_ne⟩ := hex
    have hw_eq : w' = w := Subtype.ext_iff.mp ((mem_odCutNodes_iff G W ⟨w, hwW⟩ _).1 hl_mem)
    subst hw_eq
    have hyl1 : y ⟨⟨w', hw'⟩, c, hc⟩ = 1 := (hy _).eq_one_of_ne_zero hl_ne
    have hsub : (c : Set (Arc G)) ⊆ {e : Arc G | x e = 1} := by
      intro e he
      have hle : y ⟨⟨w', hw'⟩, c, hc⟩ ≤ x e := hadj _ e ((cspAdj_iff _ e).2 he)
      rw [hyl1] at hle
      exact le_antisymm (hx e).le_one hle
    exact IsSTCut.mono hsub ((mem_stCuts_iff G w'.1 w'.2 c).1 hc)
  · intro hcut
    let S : Finset (Arc G) := Finset.univ.filter fun e ↦ x e = 1
    have hS_eq : (S : Set (Arc G)) = {e : Arc G | x e = 1} := by
      ext e
      simp [S]
    have hS_cut : ∀ w : W, S ∈ stCuts G w.1.1 w.1.2 := by
      intro w
      rw [mem_stCuts_iff, hS_eq]
      exact hcut w.1 w.2
    let chosen : W → CutNode G W := fun w ↦ ⟨w, S, hS_cut w⟩
    refine ⟨fun l ↦ if l = chosen l.1 then 1 else 0, ⟨?_, hx, ?_⟩, ?_⟩
    · intro l
      exact Optimization.isBinary_ite _
    · intro l r hlr
      dsimp only
      split_ifs with hl
      · have hrS : r ∈ S := by
          have hr1 : r ∈ l.2.1 := (cspAdj_iff l r).1 hlr
          rw [hl] at hr1
          exact hr1
        have hxr : x r = 1 := by
          simpa [S] using hrS
        rw [hxr]
      · exact (hx r).nonneg
    · intro w
      have hcongr : ∑ l ∈ odCutNodes G W w, (if l = chosen l.1 then (1 : ℝ) else 0) =
          ∑ l ∈ odCutNodes G W w, (if chosen w = l then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [(mem_odCutNodes_iff G W w l).1 hl]
        exact if_congr eq_comm rfl rfl
      rw [hcongr]
      exact Finset.sum_ite_eq_of_mem (odCutNodes G W w) (chosen w) (fun _ ↦ (1 : ℝ))
        ((mem_odCutNodes_iff G W w (chosen w)).2 rfl)

/-- When every O/D pair in `W` has distinct origin and destination (`w.1 ≠ w.2`), CSP1 admits a
binary-optimal solution `(y, x)` attaining `csp1BinaryMinValue G W t`. -/
theorem exists_isCSP1Optimal {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (hdistinct : ∀ w ∈ W, w.1 ≠ w.2) (t : Arc G → ℝ) :
    ∃ y : CutNode G W → ℝ, ∃ x : Arc G → ℝ,
      IsCSP1BinaryOptimal G W t y x ∧ csp1Obj t x = csp1BinaryMinValue G W t := by
  classical
  have h1_feas : ∃ y₀ : CutNode G W → ℝ, IsCSP1BinaryFeasible G W y₀ 1 := by
    rw [exists_isCSP1BinaryFeasible_iff_forall_isSTCut G W Optimization.isBinaryVec_one]
    intro w hw
    have hsub : (outArcs G w.1 : Set (Arc G)) ⊆ {e : Arc G | (1 : Arc G → ℝ) e = 1} := by
      intro e _
      simp
    exact IsSTCut.mono hsub (outArcs_isSTCut G (hdistinct w hw))
  obtain ⟨y₀, hy₀⟩ := h1_feas
  let F : Set ((CutNode G W → ℝ) × (Arc G → ℝ)) := {p | IsCSP1BinaryFeasible G W p.1 p.2}
  let φ : (CutNode G W → Bool) × (Arc G → Bool) → (CutNode G W → ℝ) × (Arc G → ℝ) :=
    fun b ↦ (fun l ↦ if b.1 l then 1 else 0, fun r ↦ if b.2 r then 1 else 0)
  have hF_sub : F ⊆ Set.range φ := by
    rintro ⟨y, x⟩ hfeas
    rcases hfeas with ⟨⟨hy, hx, _⟩, _⟩
    refine ⟨(fun l ↦ decide (y l = 1), fun r ↦ decide (x r = 1)), Prod.ext ?_ ?_⟩
    · ext l
      rcases hy l with h0 | h1
      · change y l = 0 at h0
        simp [φ, h0]
      · change y l = 1 at h1
        simp [φ, h1]
    · ext r
      rcases hx r with h0 | h1
      · change x r = 0 at h0
        simp [φ, h0]
      · change x r = 1 at h1
        simp [φ, h1]
  have hF_fin : F.Finite := (Set.finite_range φ).subset hF_sub
  have hF_ne : hF_fin.toFinset.Nonempty := ⟨(y₀, 1), hF_fin.mem_toFinset.mpr hy₀⟩
  obtain ⟨⟨yStar, xStar⟩, hp_mem, hp_min⟩ :=
    Finset.exists_min_image hF_fin.toFinset (fun p ↦ csp1Obj t p.2) hF_ne
  rw [hF_fin.mem_toFinset] at hp_mem
  have hopt : IsCSP1BinaryOptimal G W t yStar xStar :=
    ⟨hp_mem, fun y' x' h' ↦ hp_min (y', x') (hF_fin.mem_toFinset.mpr h')⟩
  refine ⟨yStar, xStar, hopt, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨csp1Obj t xStar, yStar, xStar, hopt.1, rfl⟩ ?_
    rintro _ ⟨y', x', h', rfl⟩
    exact hopt.2 y' x' h'
  · exact csInf_le ⟨csp1Obj t xStar, by rintro _ ⟨y', x', h', rfl⟩; exact hopt.2 y' x' h'⟩
      ⟨yStar, xStar, hopt.1, rfl⟩

/-- When `w.1 ≠ w.2` for all `w ∈ W` and link costs `t` are nonnegative, the MILP relaxation of
CSP1 attains the exact same minimum objective value as the binary formulation of CSP1. -/
theorem csp1MILPMinValue_eq_csp1BinaryMinValue {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (hdistinct : ∀ w ∈ W, w.1 ≠ w.2)
    {t : Arc G → ℝ} (ht : ∀ r, 0 ≤ t r) :
    csp1MILPMinValue G W t = csp1BinaryMinValue G W t := by
  obtain ⟨yStar, xStar, hopt, hval⟩ := exists_isCSP1Optimal G W hdistinct t
  rw [← hval, csp1MILPMinValue_def]
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨csp1Obj t xStar, by
      rintro _ ⟨y', x', hmilp, rfl⟩
      obtain ⟨hbin, hle⟩ := csp1_milp_le_binary G W ht hmilp
      exact (hopt.2 y' (canonicalRight cspAdj y') hbin).trans hle⟩
      ⟨yStar, xStar, hopt.1.isCSP1MILPFeasible, rfl⟩
  · refine le_csInf ⟨csp1Obj t xStar, yStar, xStar, hopt.1.isCSP1MILPFeasible, rfl⟩ ?_
    rintro _ ⟨y', x', hmilp, rfl⟩
    obtain ⟨hbin, hle⟩ := csp1_milp_le_binary G W ht hmilp
    exact (hopt.2 y' (canonicalRight cspAdj y') hbin).trans hle

end CSP1

/-! ### Section 4: Budget-Constrained Max-Coverage Cut Selection Problem (CSP2) -/

section CSP2

/-- Binary feasibility for CSP2: `(y, x)` is binary-feasible for the bipartite MWCP on `cspAdj`,
selects at most one cut per O/D pair `w : W`, and installs counters on at most `K` links. -/
def IsCSP2BinaryFeasible {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (K : ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) : Prop := by
  classical
  exact IsMWCPBinaryFeasible (cspAdj (G := G) (W := W)) y x ∧
    (∀ w : W, ∑ l ∈ odCutNodes G W w, y l ≤ 1) ∧ ∑ r : Arc G, x r ≤ K

/-- Definitional unfolding of `IsCSP2BinaryFeasible`. -/
lemma isCSP2BinaryFeasible_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (K : ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP2BinaryFeasible G W K y x = by
      classical
      exact IsMWCPBinaryFeasible (cspAdj (G := G) (W := W)) y x ∧
        (∀ w : W, ∑ l ∈ odCutNodes G W w, y l ≤ 1) ∧ ∑ r : Arc G, x r ≤ K :=
  rfl

/-- Characterization of `IsCSP2BinaryFeasible`. -/
@[simp, grind =]
theorem isCSP2BinaryFeasible_iff {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (K : ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP2BinaryFeasible G W K y x ↔
      IsMWCPBinaryFeasible (cspAdj (G := G) (W := W)) y x ∧
        (∀ w : W, ∑ l ∈ odCutNodes G W w, y l ≤ 1) ∧
        (by classical exact ∑ r : Arc G, x r) ≤ K := by
  classical rfl

/-- MILP feasibility for CSP2: `y` is binary, `x` is relaxed to `[0, 1]`, `y l ≤ x r` holds
for every link `r` in cut `l`, at most one cut is selected per O/D pair `w : W`, and the total
link weight satisfies `∑ r, x r ≤ K`. -/
def IsCSP2MILPFeasible {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (K : ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) : Prop := by
  classical
  exact Optimization.IsBinaryVec y ∧ Optimization.IsUnitIntervalVec x ∧
    (∀ l r, cspAdj l r → y l ≤ x r) ∧
    (∀ w : W, ∑ l ∈ odCutNodes G W w, y l ≤ 1) ∧ ∑ r : Arc G, x r ≤ K

/-- Definitional unfolding of `IsCSP2MILPFeasible`. -/
lemma isCSP2MILPFeasible_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (K : ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP2MILPFeasible G W K y x = by
      classical
      exact Optimization.IsBinaryVec y ∧ Optimization.IsUnitIntervalVec x ∧
        (∀ l r, cspAdj l r → y l ≤ x r) ∧
        (∀ w : W, ∑ l ∈ odCutNodes G W w, y l ≤ 1) ∧ ∑ r : Arc G, x r ≤ K :=
  rfl

/-- Characterization of `IsCSP2MILPFeasible`. -/
@[simp, grind =]
theorem isCSP2MILPFeasible_iff {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (K : ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP2MILPFeasible G W K y x ↔
      Optimization.IsBinaryVec y ∧ Optimization.IsUnitIntervalVec x ∧
        (∀ l r, cspAdj l r → y l ≤ x r) ∧
        (∀ w : W, ∑ l ∈ odCutNodes G W w, y l ≤ 1) ∧
        (by classical exact ∑ r : Arc G, x r) ≤ K := by
  classical rfl

/-- Objective functional $\sum_l u_l y_l$ of CSP2. -/
noncomputable def csp2Obj {V : Type*} [Fintype V] {G : Digraph V} {W : Finset (V × V)}
    (u : CutNode G W → ℝ) (y : CutNode G W → ℝ) : ℝ :=
  ∑ l : CutNode G W, u l * y l

/-- Definitional unfolding of `csp2Obj`. -/
lemma csp2Obj_def {V : Type*} [Fintype V] {G : Digraph V} {W : Finset (V × V)}
    (u : CutNode G W → ℝ) (y : CutNode G W → ℝ) :
    csp2Obj u y = ∑ l : CutNode G W, u l * y l :=
  rfl

/-- Evaluation of `csp2Obj`. -/
@[simp, grind =]
theorem csp2Obj_apply {V : Type*} [Fintype V] {G : Digraph V} {W : Finset (V × V)}
    (u : CutNode G W → ℝ) (y : CutNode G W → ℝ) :
    csp2Obj u y = ∑ l : CutNode G W, u l * y l :=
  rfl

/-- Binary optimality for CSP2. -/
def IsCSP2BinaryOptimal {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (K : ℝ) (u : CutNode G W → ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) : Prop :=
  IsCSP2BinaryFeasible G W K y x ∧
    ∀ y' x', IsCSP2BinaryFeasible G W K y' x' → csp2Obj u y' ≤ csp2Obj u y

/-- Definitional unfolding of `IsCSP2BinaryOptimal`. -/
lemma isCSP2BinaryOptimal_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (K : ℝ) (u : CutNode G W → ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP2BinaryOptimal G W K u y x =
      (IsCSP2BinaryFeasible G W K y x ∧
        ∀ y' x', IsCSP2BinaryFeasible G W K y' x' → csp2Obj u y' ≤ csp2Obj u y) :=
  rfl

/-- Characterization of `IsCSP2BinaryOptimal`. -/
@[simp, grind =]
theorem isCSP2BinaryOptimal_iff {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (K : ℝ) (u : CutNode G W → ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP2BinaryOptimal G W K u y x ↔
      IsCSP2BinaryFeasible G W K y x ∧
        ∀ y' x', IsCSP2BinaryFeasible G W K y' x' → csp2Obj u y' ≤ csp2Obj u y :=
  Iff.rfl

/-- MILP optimality for CSP2. -/
def IsCSP2MILPOptimal {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (K : ℝ) (u : CutNode G W → ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) : Prop :=
  IsCSP2MILPFeasible G W K y x ∧
    ∀ y' x', IsCSP2MILPFeasible G W K y' x' → csp2Obj u y' ≤ csp2Obj u y

/-- Definitional unfolding of `IsCSP2MILPOptimal`. -/
lemma isCSP2MILPOptimal_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (K : ℝ) (u : CutNode G W → ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP2MILPOptimal G W K u y x =
      (IsCSP2MILPFeasible G W K y x ∧
        ∀ y' x', IsCSP2MILPFeasible G W K y' x' → csp2Obj u y' ≤ csp2Obj u y) :=
  rfl

/-- Characterization of `IsCSP2MILPOptimal`. -/
@[simp, grind =]
theorem isCSP2MILPOptimal_iff {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (K : ℝ) (u : CutNode G W → ℝ) (y : CutNode G W → ℝ) (x : Arc G → ℝ) :
    IsCSP2MILPOptimal G W K u y x ↔
      IsCSP2MILPFeasible G W K y x ∧
        ∀ y' x', IsCSP2MILPFeasible G W K y' x' → csp2Obj u y' ≤ csp2Obj u y :=
  Iff.rfl

/-- Optimal binary objective value of CSP2. -/
noncomputable def csp2BinaryMaxValue {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (K : ℝ) (u : CutNode G W → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ y x, IsCSP2BinaryFeasible G W K y x ∧ csp2Obj u y = v}

/-- Definitional unfolding of `csp2BinaryMaxValue`. -/
lemma csp2BinaryMaxValue_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (K : ℝ) (u : CutNode G W → ℝ) :
    csp2BinaryMaxValue G W K u =
      sSup {v : ℝ | ∃ y x, IsCSP2BinaryFeasible G W K y x ∧ csp2Obj u y = v} :=
  rfl

/-- Optimal MILP objective value of CSP2. -/
noncomputable def csp2MILPMaxValue {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (K : ℝ) (u : CutNode G W → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ y x, IsCSP2MILPFeasible G W K y x ∧ csp2Obj u y = v}

/-- Definitional unfolding of `csp2MILPMaxValue`. -/
lemma csp2MILPMaxValue_def {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    (K : ℝ) (u : CutNode G W → ℝ) :
    csp2MILPMaxValue G W K u =
      sSup {v : ℝ | ∃ y x, IsCSP2MILPFeasible G W K y x ∧ csp2Obj u y = v} :=
  rfl

/-- Every binary-feasible solution of CSP2 is MILP-feasible. -/
theorem IsCSP2BinaryFeasible.isCSP2MILPFeasible {V : Type*} [Fintype V] {G : Digraph V}
    {W : Finset (V × V)} {K : ℝ} {y : CutNode G W → ℝ} {x : Arc G → ℝ}
    (h : IsCSP2BinaryFeasible G W K y x) :
    IsCSP2MILPFeasible G W K y x := by
  classical
  rw [isCSP2BinaryFeasible_iff] at h
  rw [isCSP2MILPFeasible_iff]
  exact ⟨h.1.1, h.1.2.1.isUnitIntervalVec, h.1.2.2, h.2.1, h.2.2⟩

/-- Replacing `x` by `canonicalRight cspAdj y` in any MILP-feasible CSP2 solution `(y, x)`
preserves the budget constraint and yields a binary-feasible solution of CSP2 with the exact same
`y` vector. -/
theorem IsCSP2MILPFeasible.canonicalRight {V : Type*} [Fintype V] {G : Digraph V}
    {W : Finset (V × V)} {K : ℝ} {y : CutNode G W → ℝ} {x : Arc G → ℝ}
    (h : IsCSP2MILPFeasible G W K y x) :
    IsCSP2BinaryFeasible G W K y (canonicalRight cspAdj y) := by
  classical
  rw [isCSP2MILPFeasible_iff] at h
  rw [isCSP2BinaryFeasible_iff]
  rcases h with ⟨hy, hx, hadj, hw, hK⟩
  refine ⟨isMWCPBinaryFeasible_canonicalRight cspAdj hy, hw, ?_⟩
  exact (Finset.sum_le_sum fun r _ ↦
    le_canonicalRight_of_isBinary hy (fun r ↦ (hx r).1) hadj r).trans hK

/-- The MILP relaxation of CSP2 has the exact same optimal objective value as the binary
formulation of CSP2. -/
theorem csp2MILPMaxValue_eq_csp2BinaryMaxValue {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (K : ℝ) (u : CutNode G W → ℝ) :
    csp2MILPMaxValue G W K u = csp2BinaryMaxValue G W K u := by
  rw [csp2MILPMaxValue_def, csp2BinaryMaxValue_def]
  congr 1
  ext v
  constructor
  · rintro ⟨y, x, hmilp, rfl⟩
    exact ⟨y, canonicalRight cspAdj y, hmilp.canonicalRight, rfl⟩
  · rintro ⟨y, x, hbin, rfl⟩
    exact ⟨y, x, hbin.isCSP2MILPFeasible, rfl⟩

/-- When the budget `K` is nonnegative, CSP2 admits a binary-optimal solution attaining both
`csp2BinaryMaxValue` and `csp2MILPMaxValue`. -/
theorem exists_isCSP2Optimal {V : Type*} [Fintype V] (G : Digraph V) (W : Finset (V × V))
    {K : ℝ} (hK : 0 ≤ K) (u : CutNode G W → ℝ) :
    ∃ y : CutNode G W → ℝ, ∃ x : Arc G → ℝ,
      IsCSP2BinaryOptimal G W K u y x ∧ IsCSP2MILPOptimal G W K u y x ∧
        csp2Obj u y = csp2BinaryMaxValue G W K u := by
  classical
  have h0 : IsCSP2BinaryFeasible G W K 0 0 := by
    rw [isCSP2BinaryFeasible_iff]
    exact ⟨isMWCPBinaryFeasible_zero _, fun w ↦ by simp, by simpa using hK⟩
  let F : Set ((CutNode G W → ℝ) × (Arc G → ℝ)) := {p | IsCSP2BinaryFeasible G W K p.1 p.2}
  let φ : (CutNode G W → Bool) × (Arc G → Bool) → (CutNode G W → ℝ) × (Arc G → ℝ) :=
    fun b ↦ (fun l ↦ if b.1 l then 1 else 0, fun r ↦ if b.2 r then 1 else 0)
  have hF_sub : F ⊆ Set.range φ := by
    rintro ⟨y, x⟩ hfeas
    rw [Set.mem_ofPred_eq, isCSP2BinaryFeasible_iff] at hfeas
    rcases hfeas with ⟨⟨hy, hx, _⟩, _, _⟩
    refine ⟨(fun l ↦ decide (y l = 1), fun r ↦ decide (x r = 1)), Prod.ext ?_ ?_⟩
    · ext l
      rcases hy l with h0' | h1'
      · change y l = 0 at h0'
        simp [φ, h0']
      · change y l = 1 at h1'
        simp [φ, h1']
    · ext r
      rcases hx r with h0' | h1'
      · change x r = 0 at h0'
        simp [φ, h0']
      · change x r = 1 at h1'
        simp [φ, h1']
  have hF_fin : F.Finite := (Set.finite_range φ).subset hF_sub
  have hF_ne : hF_fin.toFinset.Nonempty := ⟨(0, 0), hF_fin.mem_toFinset.mpr h0⟩
  obtain ⟨⟨yStar, xStar⟩, hp_mem, hp_max⟩ :=
    Finset.exists_max_image hF_fin.toFinset (fun p ↦ csp2Obj u p.1) hF_ne
  rw [hF_fin.mem_toFinset] at hp_mem
  have hbin_opt : IsCSP2BinaryOptimal G W K u yStar xStar :=
    ⟨hp_mem, fun y' x' h' ↦ hp_max (y', x') (hF_fin.mem_toFinset.mpr h')⟩
  have hmilp_opt : IsCSP2MILPOptimal G W K u yStar xStar :=
    ⟨hp_mem.isCSP2MILPFeasible, fun y' x' h' ↦ hbin_opt.2 y' (canonicalRight cspAdj y')
      h'.canonicalRight⟩
  refine ⟨yStar, xStar, hbin_opt, hmilp_opt, le_antisymm ?_ ?_⟩
  · exact le_csSup ⟨csp2Obj u yStar, by rintro _ ⟨y', x', h', rfl⟩; exact hbin_opt.2 y' x' h'⟩
      ⟨yStar, xStar, hp_mem, rfl⟩
  · refine csSup_le ⟨csp2Obj u yStar, yStar, xStar, hp_mem, rfl⟩ ?_
    rintro _ ⟨y', x', h', rfl⟩
    exact hbin_opt.2 y' x' h'

/-- For any binary-feasible CSP2 solution `(y, x)`, the unit-weight objective
`csp2Obj (fun _ ↦ 1) y` is at most the number of O/D pairs in `W` separated by the selected
link set `{e : Arc G | x e = 1}`. -/
theorem csp2_unit_le_card_observed {V : Type*} [Fintype V] (G : Digraph V)
    (W : Finset (V × V)) (K : ℝ) {y : CutNode G W → ℝ} {x : Arc G → ℝ}
    (h : IsCSP2BinaryFeasible G W K y x) :
    csp2Obj (fun _ ↦ 1) y ≤
      by classical
        exact ((W.filter fun w ↦ IsSTCut G w.1 w.2 {e : Arc G | x e = 1}).card : ℝ) := by
  classical
  rw [isCSP2BinaryFeasible_iff] at h
  rcases h with ⟨⟨hy, hx, hadj⟩, hw, _⟩
  let W_obs : Finset (V × V) := W.filter fun w ↦ IsSTCut G w.1 w.2 {e : Arc G | x e = 1}
  have hobj : csp2Obj (fun _ ↦ 1) y = ∑ w : W, ∑ l ∈ odCutNodes G W w, y l := by
    rw [csp2Obj_apply]
    simp only [one_mul]
    exact sum_cutNode_eq_sum_odCutNodes G W y
  have hfibre : ∀ w : W,
      ∑ l ∈ odCutNodes G W w, y l ≤ if w.1 ∈ W_obs then (1 : ℝ) else 0 := by
    intro w
    by_cases hobs : w.1 ∈ W_obs
    · simp only [hobs, ↓reduceIte]
      exact hw w
    · simp only [hobs, ↓reduceIte]
      have hcut_not : ¬ IsSTCut G w.1.1 w.1.2 {e : Arc G | x e = 1} := by
        simpa [W_obs, w.2] using hobs
      have hy0 : ∀ l ∈ odCutNodes G W w, y l = 0 := by
        intro l hl
        by_contra hne
        have hyl1 : y l = 1 := (hy l).eq_one_of_ne_zero hne
        have hsub : (l.2.1 : Set (Arc G)) ⊆ {e : Arc G | x e = 1} := by
          intro e he
          have hle : y l ≤ x e := hadj l e ((cspAdj_iff l e).2 he)
          rw [hyl1] at hle
          exact le_antisymm (hx e).le_one hle
        have hl_cut : IsSTCut G w.1.1 w.1.2 (l.2.1 : Set (Arc G)) := by
          have hl1 : l.1 = w := (mem_odCutNodes_iff G W w l).1 hl
          have hc : l.2.1 ∈ stCuts G w.1.1 w.1.2 := hl1 ▸ l.2.2
          exact (mem_stCuts_iff G w.1.1 w.1.2 l.2.1).1 hc
        exact hcut_not (IsSTCut.mono hsub hl_cut)
      rw [Finset.sum_eq_zero hy0]
  calc
    csp2Obj (fun _ ↦ 1) y = ∑ w : W, ∑ l ∈ odCutNodes G W w, y l := hobj
    _ ≤ ∑ w : W, (if w.1 ∈ W_obs then (1 : ℝ) else 0) :=
      Finset.sum_le_sum fun w _ ↦ hfibre w
    _ = ∑ w ∈ W, (if w ∈ W_obs then (1 : ℝ) else 0) :=
      Finset.sum_coe_sort W (fun w ↦ if w ∈ W_obs then (1 : ℝ) else 0)
    _ = ∑ w ∈ W_obs, (1 : ℝ) := by
      rw [← Finset.sum_filter]
      congr 1
      ext w
      simp [W_obs]
    _ = (W_obs.card : ℝ) := by simp

/-- For any binary link vector `x : Arc G → ℝ` respecting the budget `∑ e, x e ≤ K`, there exists
a cut-selection vector `y` such that `(y, x)` is binary-feasible for CSP2 and achieves unit-weight
objective equal to the number of O/D pairs in `W` separated by `{e : Arc G | x e = 1}`. -/
theorem exists_isCSP2BinaryFeasible_unit_eq_card_observed {V : Type*} [Fintype V]
    (G : Digraph V) (W : Finset (V × V)) (K : ℝ) {x : Arc G → ℝ}
    (hx : Optimization.IsBinaryVec x)
    (hbudget : (by classical exact ∑ e : Arc G, x e) ≤ K) :
    ∃ y : CutNode G W → ℝ, IsCSP2BinaryFeasible G W K y x ∧
      csp2Obj (fun _ ↦ 1) y =
        by classical
          exact ((W.filter fun w ↦ IsSTCut G w.1 w.2 {e : Arc G | x e = 1}).card : ℝ) := by
  classical
  let S : Finset (Arc G) := Finset.univ.filter fun e ↦ x e = 1
  have hS_eq : (S : Set (Arc G)) = {e : Arc G | x e = 1} := by
    ext e
    simp [S]
  let W_obs : Finset (V × V) := W.filter fun w ↦ IsSTCut G w.1 w.2 {e : Arc G | x e = 1}
  let y : CutNode G W → ℝ := fun l ↦
    if hobs : IsSTCut G l.1.1.1 l.1.1.2 {e : Arc G | x e = 1} then
      if l = ⟨l.1, S, (mem_stCuts_iff G l.1.1.1 l.1.1.2 S).2 (hS_eq ▸ hobs)⟩ then 1 else 0
    else 0
  have hy_bin : Optimization.IsBinaryVec y := by
    intro l
    dsimp [y]
    split_ifs
    · exact Optimization.isBinary_one
    · exact Optimization.isBinary_zero
    · exact Optimization.isBinary_zero
  have hadj : ∀ l r, cspAdj l r → y l ≤ x r := by
    intro l r hlr
    dsimp [y]
    split_ifs with hobs hl
    · have hrS : r ∈ S := by
        have hr1 : r ∈ l.2.1 := (cspAdj_iff l r).1 hlr
        rw [hl] at hr1
        exact hr1
      have hxr : x r = 1 := by
        simpa [S] using hrS
      rw [hxr]
    · exact (hx r).nonneg
    · exact (hx r).nonneg
  have hfibre : ∀ w : W,
      ∑ l ∈ odCutNodes G W w, y l = if w.1 ∈ W_obs then (1 : ℝ) else 0 := by
    intro w
    by_cases hobs : IsSTCut G w.1.1 w.1.2 {e : Arc G | x e = 1}
    · have hw_mem : w.1 ∈ W_obs := Finset.mem_filter.2 ⟨w.2, hobs⟩
      simp only [hw_mem, ↓reduceIte]
      let cStar : CutNode G W := ⟨w, S, (mem_stCuts_iff G w.1.1 w.1.2 S).2 (hS_eq ▸ hobs)⟩
      have hcongr : ∑ l ∈ odCutNodes G W w, y l =
          ∑ l ∈ odCutNodes G W w, (if cStar = l then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rcases l with ⟨w', c, hc⟩
        have hlw : w' = w := (mem_odCutNodes_iff G W w ⟨w', c, hc⟩).1 hl
        subst hlw
        dsimp only [y]
        rw [dite_eq_left hobs]
        exact if_congr eq_comm rfl rfl
      rw [hcongr]
      exact Finset.sum_ite_eq_of_mem (odCutNodes G W w) cStar (fun _ ↦ (1 : ℝ))
        ((mem_odCutNodes_iff G W w cStar).2 rfl)
    · have hw_nmem : w.1 ∉ W_obs := fun hm ↦ hobs (Finset.mem_filter.1 hm).2
      simp only [hw_nmem, ↓reduceIte]
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rcases l with ⟨w', c, hc⟩
      have hlw : w' = w := (mem_odCutNodes_iff G W w ⟨w', c, hc⟩).1 hl
      subst hlw
      dsimp only [y]
      exact dite_eq_right hobs
  refine ⟨y, ?_, ?_⟩
  · rw [isCSP2BinaryFeasible_iff]
    refine ⟨⟨hy_bin, hx, hadj⟩, fun w ↦ ?_, hbudget⟩
    rw [hfibre w]
    split_ifs <;> norm_num
  · rw [csp2Obj_apply]
    simp only [one_mul]
    rw [sum_cutNode_eq_sum_odCutNodes]
    calc
      ∑ w : W, ∑ l ∈ odCutNodes G W w, y l
          = ∑ w : W, (if w.1 ∈ W_obs then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun w _ ↦ hfibre w
      _ = ∑ w ∈ W, (if w ∈ W_obs then (1 : ℝ) else 0) :=
        Finset.sum_coe_sort W (fun w ↦ if w ∈ W_obs then (1 : ℝ) else 0)
      _ = ∑ w ∈ W_obs, (1 : ℝ) := by
        rw [← Finset.sum_filter]
        congr 1
        ext w
        simp [W_obs]
      _ = (W_obs.card : ℝ) := by simp

end CSP2

/-! ### Section 5: Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

private lemma csp1Obj_one_eq_card_filter {V : Type*} [Fintype V] (G : Digraph V)
    (S : Finset (Arc G)) (p : Arc G → Prop) [DecidablePred p] (hp : ∀ e, p e ↔ e ∈ S) :
    csp1Obj (1 : Arc G → ℝ) (fun e ↦ if p e then 1 else 0) = (S.card : ℝ) := by
  classical
  rw [csp1Obj_apply]
  have hcongr : (∑ r : Arc G, (1 : Arc G → ℝ) r * (if p r then (1 : ℝ) else 0)) =
      ∑ r : Arc G, (if r ∈ S then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [hp r]
  rw [hcongr]
  simp

private def diamondDigraph : Digraph (Fin 3) where
  Adj u v := u.val < v.val

private instance : DecidableRel diamondDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.val < v.val))

private lemma two_le_card_of_isSTCut_diamondDigraph {c : Finset (Arc diamondDigraph)}
    (hc : IsSTCut diamondDigraph 0 2 (c : Set (Arc diamondDigraph))) :
    2 ≤ c.card := by
  let e02 : Arc diamondDigraph := ⟨(0, 2), by decide⟩
  let e01 : Arc diamondDigraph := ⟨(0, 1), by decide⟩
  let e12 : Arc diamondDigraph := ⟨(1, 2), by decide⟩
  have he02 : e02 ∈ c := by
    by_contra hnot
    exact hc (Relation.ReflTransGen.single ⟨e02.2, hnot⟩)
  have he01_or_e12 : e01 ∈ c ∨ e12 ∈ c := by
    by_contra hnot
    push Not at hnot
    exact hc ((Relation.ReflTransGen.single ⟨e01.2, hnot.1⟩).trans
      (Relation.ReflTransGen.single ⟨e12.2, hnot.2⟩))
  rcases he01_or_e12 with he01 | he12
  · have hne : e02 ≠ e01 := by decide
    have hsub : ({e02, e01} : Finset (Arc diamondDigraph)) ⊆ c := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he1
      · exact he02
      · rw [Finset.mem_singleton.mp he1]
        exact he01
    simpa [Finset.card_pair hne] using Finset.card_le_card hsub
  · have hne : e02 ≠ e12 := by decide
    have hsub : ({e02, e12} : Finset (Arc diamondDigraph)) ⊆ c := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he1
      · exact he02
      · rw [Finset.mem_singleton.mp he1]
        exact he12
    simpa [Finset.card_pair hne] using Finset.card_le_card hsub

private theorem csp1_witness_diamondDigraph :
    let W : Finset (Fin 3 × Fin 3) := {(0, 2)}
    0 < Fintype.card (CutNode diamondDigraph W) ∧
      csp1BinaryMinValue diamondDigraph W 1 = 2 ∧
      csp1MILPMinValue diamondDigraph W 1 = 2 := by
  classical
  intro W
  have hdistinct : ∀ w ∈ W, w.1 ≠ w.2 := by
    intro w hw
    rw [Finset.mem_singleton.mp hw]
    decide
  have hpos_card : 0 < Fintype.card (CutNode diamondDigraph W) := by
    rw [card_cutNode_eq_sum, Finset.sum_singleton]
    exact Finset.card_pos.mpr (stCuts_nonempty diamondDigraph (by decide))
  have hbin_eq : csp1BinaryMinValue diamondDigraph W 1 = 2 := by
    let c0 : Finset (Arc diamondDigraph) := outArcs diamondDigraph 0
    have hc0_cut : IsSTCut diamondDigraph 0 2 (c0 : Set (Arc diamondDigraph)) :=
      outArcs_isSTCut diamondDigraph (by decide)
    have hc0_card : c0.card = 2 := by
      dsimp [c0]
      rw [card_outArcs_eq_outDegree, diamondDigraph.outDegree_eq_card_filter 0]
      decide
    let x0 : Arc diamondDigraph → ℝ := fun e ↦ if e ∈ c0 then 1 else 0
    have hx0_bin : Optimization.IsBinaryVec x0 := fun e ↦ Optimization.isBinary_ite _
    have hx0_cut : ∀ w ∈ W, IsSTCut diamondDigraph w.1 w.2 {e | x0 e = 1} := by
      intro w hw
      rw [Finset.mem_singleton.mp hw]
      have hset : {e : Arc diamondDigraph | x0 e = 1} = (c0 : Set (Arc diamondDigraph)) := by
        ext e
        simp [x0]
      rw [hset]
      exact hc0_cut
    obtain ⟨y0, hy0⟩ :=
      (exists_isCSP1BinaryFeasible_iff_forall_isSTCut diamondDigraph W hx0_bin).2 hx0_cut
    have hx0_obj : csp1Obj (1 : Arc diamondDigraph → ℝ) x0 = 2 := by
      change csp1Obj (1 : Arc diamondDigraph → ℝ) (fun e ↦ if e ∈ c0 then 1 else 0) = 2
      rw [csp1Obj_one_eq_card_filter diamondDigraph c0 (fun e ↦ e ∈ c0) (fun _ ↦ Iff.rfl)]
      exact_mod_cast hc0_card
    have hlb : ∀ v ∈ {v : ℝ | ∃ y x, IsCSP1BinaryFeasible diamondDigraph W y x ∧
        csp1Obj (1 : Arc diamondDigraph → ℝ) x = v}, (2 : ℝ) ≤ v := by
      rintro _ ⟨y, x, hbin, rfl⟩
      have hcut02 : IsSTCut diamondDigraph 0 2 {e : Arc diamondDigraph | x e = 1} :=
        (exists_isCSP1BinaryFeasible_iff_forall_isSTCut diamondDigraph W hbin.1.2.1).1
          ⟨y, hbin⟩ (0, 2) (Finset.mem_singleton_self _)
      let S : Finset (Arc diamondDigraph) := Finset.univ.filter fun e ↦ x e = 1
      have hS_set : (S : Set (Arc diamondDigraph)) = {e : Arc diamondDigraph | x e = 1} := by
        ext e
        simp [S]
      have h2le : 2 ≤ S.card := two_le_card_of_isSTCut_diamondDigraph (hS_set ▸ hcut02)
      have hx_eq : x = fun e ↦ if e ∈ S then 1 else 0 := by
        ext r
        rcases hbin.1.2.1 r with h0 | h1
        · simp [S, h0]
        · simp [S, h1]
      have hsum_eq : csp1Obj (1 : Arc diamondDigraph → ℝ) x = (S.card : ℝ) := by
        rw [hx_eq, csp1Obj_one_eq_card_filter diamondDigraph S (fun e ↦ e ∈ S) (fun _ ↦ Iff.rfl)]
      rw [hsum_eq]
      exact_mod_cast h2le
    refine le_antisymm ?_ (le_csInf ⟨2, y0, x0, hy0, hx0_obj⟩ hlb)
    exact csInf_le ⟨2, hlb⟩ ⟨y0, x0, hy0, hx0_obj⟩
  refine ⟨hpos_card, hbin_eq, ?_⟩
  have hmilp := csp1MILPMinValue_eq_csp1BinaryMinValue diamondDigraph W hdistinct
    (fun _ ↦ zero_le_one)
  exact hmilp.trans hbin_eq

end Witnesses

end Papers.arxiv_2407_20472


