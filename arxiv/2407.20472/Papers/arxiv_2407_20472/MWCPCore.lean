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

import Mathlib.Tactic.Linarith

/-!
# Bipartite Maximum Weighted Closure Problem and Total Unimodularity

Formalization of the bipartite Maximum Weighted Closure Problem (MWCP), its linear programming
relaxation, total unimodularity of the bipartite closure constraint matrix, extreme-point
integrality, integer-hull exactness, attainment of binary optima over the LP relaxation, and
canonical right-variable rounding when right-variable objective weights are nonnegative.

## Main declarations

- **Objective and feasibility**: `Papers.arxiv_2407_20472.mwcpObj`,
  `Papers.arxiv_2407_20472.IsMWCPBinaryFeasible`,
  `Papers.arxiv_2407_20472.IsMWCPLPFeasible`,
  `Papers.arxiv_2407_20472.IsMWCPBinaryFeasible.isMWCPLPFeasible`,
  `Papers.arxiv_2407_20472.IsMWCPLPFeasible_zero`.
- **Polyhedral total unimodularity and integrality**:
  `Papers.arxiv_2407_20472.mwcpConstraintMatrix`,
  `Papers.arxiv_2407_20472.mwcpConstraintMatrix_isTotallyUnimodular`,
  `Papers.arxiv_2407_20472.mwcpLPPolytope`,
  `Papers.arxiv_2407_20472.sumElim_mem_mwcpLPPolytope_iff`,
  `Papers.arxiv_2407_20472.sumElim_mem_mwcpLPPolytope_inter_intPoints_iff`,
  `Papers.arxiv_2407_20472.extremePoints_mwcpLPPolytope_subset_binary`,
  `Papers.arxiv_2407_20472.integerHull_mwcpLPPolytope_eq`.
- **LP integral attainment and canonical right-variable rounding**:
  `Papers.arxiv_2407_20472.exists_binary_isMaxOn_mwcpLPPolytope`,
  `Papers.arxiv_2407_20472.canonicalRight`,
  `Papers.arxiv_2407_20472.isBinaryVec_canonicalRight`,
  `Papers.arxiv_2407_20472.le_canonicalRight_of_isBinary`,
  `Papers.arxiv_2407_20472.adj_le_canonicalRight_of_isBinary`,
  `Papers.arxiv_2407_20472.mwcpObj_le_canonicalRight`.

## Formalization Notes

The monotonicity and objective-improvement properties of canonical right-variable rounding
(`le_canonicalRight_of_isBinary` and `mwcpObj_le_canonicalRight`) require coordinatewise
nonnegativity `∀ r, 0 ≤ x r` on the dominated right-hand vector `x` (satisfied automatically in
the LP and binary formulations where `0 ≤ x r ≤ 1`), since `canonicalRight adj y r = 0` when no
adjacent left variable equals `1`.
-/

@[expose] public section

namespace Papers.arxiv_2407_20472

/-! ### Objective and feasibility predicates -/

section ObjectiveAndFeasibility

/-- Objective functional $\sum_{l \in L} u_l y_l - \sum_{r \in R} t_r x_r$ of the bipartite
Maximum Weighted Closure Problem. -/
def mwcpObj {L R : Type*} [Fintype L] [Fintype R] (u : L → ℝ) (t : R → ℝ)
    (y : L → ℝ) (x : R → ℝ) : ℝ :=
  ∑ l : L, u l * y l - ∑ r : R, t r * x r

/-- Definitional unfolding of `mwcpObj`. -/
lemma mwcpObj_def {L R : Type*} [Fintype L] [Fintype R] (u : L → ℝ) (t : R → ℝ)
    (y : L → ℝ) (x : R → ℝ) :
    mwcpObj u t y x = ∑ l : L, u l * y l - ∑ r : R, t r * x r :=
  rfl

/-- Binary feasibility for the bipartite MWCP: `y` and `x` are `{0, 1}`-valued and satisfy
`y l ≤ x r` along every bipartite arc `adj l r`. -/
def IsMWCPBinaryFeasible {L R : Type*} (adj : L → R → Prop) (y : L → ℝ) (x : R → ℝ) : Prop :=
  Optimization.IsBinaryVec y ∧ Optimization.IsBinaryVec x ∧ ∀ l r, adj l r → y l ≤ x r

/-- Definitional unfolding of `IsMWCPBinaryFeasible`. -/
lemma isMWCPBinaryFeasible_def {L R : Type*} (adj : L → R → Prop) (y : L → ℝ) (x : R → ℝ) :
    IsMWCPBinaryFeasible adj y x =
      (Optimization.IsBinaryVec y ∧ Optimization.IsBinaryVec x ∧ ∀ l r, adj l r → y l ≤ x r) :=
  rfl

/-- Characterization of `IsMWCPBinaryFeasible`. -/
@[simp, grind =]
theorem isMWCPBinaryFeasible_iff {L R : Type*} {adj : L → R → Prop} {y : L → ℝ} {x : R → ℝ} :
    IsMWCPBinaryFeasible adj y x ↔
      Optimization.IsBinaryVec y ∧ Optimization.IsBinaryVec x ∧ ∀ l r, adj l r → y l ≤ x r :=
  Iff.rfl

/-- Linear-programming relaxation feasibility for the bipartite MWCP: `y` and `x` lie in `[0, 1]`
coordinatewise and satisfy `y l ≤ x r` along every bipartite arc `adj l r`. -/
def IsMWCPLPFeasible {L R : Type*} (adj : L → R → Prop) (y : L → ℝ) (x : R → ℝ) : Prop :=
  Optimization.IsUnitIntervalVec y ∧ Optimization.IsUnitIntervalVec x ∧
    ∀ l r, adj l r → y l ≤ x r

/-- Definitional unfolding of `IsMWCPLPFeasible`. -/
lemma isMWCPLPFeasible_def {L R : Type*} (adj : L → R → Prop) (y : L → ℝ) (x : R → ℝ) :
    IsMWCPLPFeasible adj y x =
      (Optimization.IsUnitIntervalVec y ∧ Optimization.IsUnitIntervalVec x ∧
        ∀ l r, adj l r → y l ≤ x r) :=
  rfl

/-- Characterization of `IsMWCPLPFeasible`. -/
@[simp, grind =]
theorem isMWCPLPFeasible_iff {L R : Type*} {adj : L → R → Prop} {y : L → ℝ} {x : R → ℝ} :
    IsMWCPLPFeasible adj y x ↔
      Optimization.IsUnitIntervalVec y ∧ Optimization.IsUnitIntervalVec x ∧
        ∀ l r, adj l r → y l ≤ x r :=
  Iff.rfl

/-- Every binary-feasible MWCP solution is feasible for the LP relaxation. -/
theorem IsMWCPBinaryFeasible.isMWCPLPFeasible {L R : Type*} {adj : L → R → Prop}
    {y : L → ℝ} {x : R → ℝ} (h : IsMWCPBinaryFeasible adj y x) :
    IsMWCPLPFeasible adj y x :=
  ⟨h.1.isUnitIntervalVec, h.2.1.isUnitIntervalVec, h.2.2⟩

/-- The zero vector `(0, 0)` is binary-feasible for any bipartite adjacency relation `adj`. -/
theorem isMWCPBinaryFeasible_zero {L R : Type*} (adj : L → R → Prop) :
    IsMWCPBinaryFeasible adj 0 0 :=
  ⟨Optimization.isBinaryVec_zero, Optimization.isBinaryVec_zero, fun _ _ _ ↦ le_rfl⟩

/-- The zero vector `(0, 0)` is LP-feasible for any bipartite adjacency relation `adj`. -/
theorem IsMWCPLPFeasible_zero {L R : Type*} (adj : L → R → Prop) :
    IsMWCPLPFeasible adj 0 0 :=
  (isMWCPBinaryFeasible_zero adj).isMWCPLPFeasible

end ObjectiveAndFeasibility

/-! ### Total unimodularity, extreme-point integrality, and integer-hull exactness -/

section TotalUnimodularityAndPolytope

/-- Arc-incidence constraint matrix of the bipartite MWCP over `ℤ`, with one row
`e_{inl l} - e_{inr r}` for each adjacent pair `(l, r)`. -/
def mwcpConstraintMatrix {L R : Type*} [DecidableEq L] [DecidableEq R] (adj : L → R → Prop) :
    Matrix {p : L × R // adj p.1 p.2} (L ⊕ R) ℤ :=
  Matrix.of fun a z ↦
    Pi.single (M := fun _ ↦ ℤ) (Sum.inl a.1.1) 1 z -
      Pi.single (M := fun _ ↦ ℤ) (Sum.inr a.1.2) 1 z

/-- Definitional unfolding of `mwcpConstraintMatrix`. -/
lemma mwcpConstraintMatrix_def {L R : Type*} [DecidableEq L] [DecidableEq R]
    (adj : L → R → Prop) :
    mwcpConstraintMatrix adj =
      Matrix.of fun a z ↦
        Pi.single (M := fun _ ↦ ℤ) (Sum.inl a.1.1) 1 z -
          Pi.single (M := fun _ ↦ ℤ) (Sum.inr a.1.2) 1 z :=
  rfl

/-- The bipartite MWCP arc-incidence constraint matrix `mwcpConstraintMatrix adj` is totally
unimodular. -/
theorem mwcpConstraintMatrix_isTotallyUnimodular {L R : Type*} [DecidableEq L] [DecidableEq R]
    (adj : L → R → Prop) :
    (mwcpConstraintMatrix adj).IsTotallyUnimodular :=
  Matrix.isTotallyUnimodular_of_single_sub_single
    (fun a : {p : L × R // adj p.1 p.2} ↦ Sum.inl a.1.1)
    (fun a : {p : L × R // adj p.1 p.2} ↦ Sum.inr a.1.2)

/-- LP relaxation polytope of the bipartite MWCP in `L ⊕ R → ℝ`, realized as a directed
difference-box polyhedron with `[0, 1]` coordinate bounds and `z (inl l) - z (inr r) ≤ 0`. -/
def mwcpLPPolytope {L R : Type*} (adj : L → R → Prop) : Set (L ⊕ R → ℝ) :=
  Matrix.differenceBoxPolyhedron
    (fun a : {p : L × R // adj p.1 p.2} ↦ Sum.inl a.1.1)
    (fun a : {p : L × R // adj p.1 p.2} ↦ Sum.inr a.1.2) 0 0 1

/-- Definitional unfolding of `mwcpLPPolytope`. -/
lemma mwcpLPPolytope_def {L R : Type*} (adj : L → R → Prop) :
    mwcpLPPolytope adj =
      Matrix.differenceBoxPolyhedron
        (fun a : {p : L × R // adj p.1 p.2} ↦ Sum.inl a.1.1)
        (fun a : {p : L × R // adj p.1 p.2} ↦ Sum.inr a.1.2) 0 0 1 :=
  rfl

private lemma mem_mwcpLPPolytope_iff {L R : Type*} {adj : L → R → Prop} {z : L ⊕ R → ℝ} :
    z ∈ mwcpLPPolytope adj ↔ IsMWCPLPFeasible adj (z ∘ Sum.inl) (z ∘ Sum.inr) := by
  rw [mwcpLPPolytope_def, Matrix.mem_differenceBoxPolyhedron_iff, isMWCPLPFeasible_iff]
  simp only [Pi.zero_apply, Pi.one_apply, Function.comp_apply, sub_nonpos, Sum.forall,
    Subtype.forall, Prod.forall, Optimization.isUnitIntervalVec_iff]
  tauto

/-- Membership of `Sum.elim y x` in `mwcpLPPolytope adj` is equivalent to
`IsMWCPLPFeasible adj y x`. -/
theorem sumElim_mem_mwcpLPPolytope_iff {L R : Type*} (adj : L → R → Prop) (y : L → ℝ) (x : R → ℝ) :
    Sum.elim y x ∈ mwcpLPPolytope adj ↔ IsMWCPLPFeasible adj y x :=
  mem_mwcpLPPolytope_iff

private lemma mem_mwcpLPPolytope_inter_intPoints_iff {L R : Type*} {adj : L → R → Prop}
    {z : L ⊕ R → ℝ} :
    z ∈ mwcpLPPolytope adj ∩ intPoints (L ⊕ R) ↔
      IsMWCPBinaryFeasible adj (z ∘ Sum.inl) (z ∘ Sum.inr) := by
  rw [Set.mem_inter_iff, mem_mwcpLPPolytope_iff, mem_intPoints_iff, isMWCPLPFeasible_iff,
    isMWCPBinaryFeasible_iff]
  constructor
  · rintro ⟨⟨hy, hx, hadj⟩, hz⟩
    refine ⟨fun l ↦ ?_, fun r ↦ ?_, hadj⟩
    · obtain ⟨k, hk⟩ := hz (Sum.inl l)
      obtain ⟨h0, h1⟩ := hy l
      change 0 ≤ z (Sum.inl l) at h0
      change z (Sum.inl l) ≤ 1 at h1
      have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast hk ▸ h0
      have hk1 : k ≤ (1 : ℤ) := by exact_mod_cast hk ▸ h1
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> [left; right] <;> simp [← hk]
    · obtain ⟨k, hk⟩ := hz (Sum.inr r)
      obtain ⟨h0, h1⟩ := hx r
      change 0 ≤ z (Sum.inr r) at h0
      change z (Sum.inr r) ≤ 1 at h1
      have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast hk ▸ h0
      have hk1 : k ≤ (1 : ℤ) := by exact_mod_cast hk ▸ h1
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> [left; right] <;> simp [← hk]
  · rintro ⟨hy, hx, hadj⟩
    refine ⟨⟨hy.isUnitIntervalVec, hx.isUnitIntervalVec, hadj⟩, fun i ↦ ?_⟩
    cases i with
    | inl l =>
      rcases hy l with h0 | h1
      · change z (Sum.inl l) = 0 at h0
        exact ⟨0, by simp [h0]⟩
      · change z (Sum.inl l) = 1 at h1
        exact ⟨1, by simp [h1]⟩
    | inr r =>
      rcases hx r with h0 | h1
      · change z (Sum.inr r) = 0 at h0
        exact ⟨0, by simp [h0]⟩
      · change z (Sum.inr r) = 1 at h1
        exact ⟨1, by simp [h1]⟩

/-- Integer points of `mwcpLPPolytope adj` correspond to binary-feasible MWCP solutions. -/
theorem sumElim_mem_mwcpLPPolytope_inter_intPoints_iff {L R : Type*} (adj : L → R → Prop)
    (y : L → ℝ) (x : R → ℝ) :
    Sum.elim y x ∈ mwcpLPPolytope adj ∩ intPoints (L ⊕ R) ↔ IsMWCPBinaryFeasible adj y x :=
  mem_mwcpLPPolytope_inter_intPoints_iff

private lemma mwcpLPPolytope_eq_intCast {L R : Type*} (adj : L → R → Prop) :
    mwcpLPPolytope adj =
      Matrix.differenceBoxPolyhedron
        (fun a : {p : L × R // adj p.1 p.2} ↦ Sum.inl a.1.1)
        (fun a : {p : L × R // adj p.1 p.2} ↦ Sum.inr a.1.2)
        (fun _ ↦ ((0 : ℤ) : ℝ)) (fun _ ↦ ((0 : ℤ) : ℝ)) (fun _ ↦ ((1 : ℤ) : ℝ)) := by
  simp only [mwcpLPPolytope_def, Int.cast_zero, Int.cast_one]
  rfl

/-- Every extreme point of `mwcpLPPolytope adj` yields a binary-feasible MWCP solution. -/
theorem extremePoints_mwcpLPPolytope_subset_binary {L R : Type*} [Finite L] [Finite R]
    (adj : L → R → Prop) {z : L ⊕ R → ℝ}
    (hz : z ∈ Set.extremePoints ℝ (mwcpLPPolytope adj)) :
    IsMWCPBinaryFeasible adj (z ∘ Sum.inl) (z ∘ Sum.inr) := by
  have hz_mem : z ∈ mwcpLPPolytope adj := hz.1
  have hz_int : z ∈ intPoints (L ⊕ R) := by
    rw [mwcpLPPolytope_eq_intCast] at hz
    exact Matrix.extremePoints_differenceBoxPolyhedron_subset_intPoints _ _ 0 0 1 hz
  exact mem_mwcpLPPolytope_inter_intPoints_iff.mp ⟨hz_mem, hz_int⟩

/-- For finite vertex sets `L` and `R`, the integer hull of `mwcpLPPolytope adj` coincides with
`mwcpLPPolytope adj` itself. -/
theorem integerHull_mwcpLPPolytope_eq {L R : Type*} [Finite L] [Finite R] (adj : L → R → Prop) :
    integerHull (mwcpLPPolytope adj) = mwcpLPPolytope adj := by
  rw [mwcpLPPolytope_eq_intCast]
  exact Matrix.integerHull_differenceBoxPolyhedron_eq _ _ 0 0 1

end TotalUnimodularityAndPolytope

/-! ### Integral optimal attainment and canonical right-variable rounding -/

section OptimalAttainmentAndRounding

/-- For finite `L` and `R`, the LP relaxation of the bipartite MWCP attains its maximum at a
binary-feasible solution `(y, x)`. -/
theorem exists_binary_isMaxOn_mwcpLPPolytope {L R : Type*} [Fintype L] [Fintype R]
    (adj : L → R → Prop) (u : L → ℝ) (t : R → ℝ) :
    ∃ y : L → ℝ, ∃ x : R → ℝ,
      IsMWCPBinaryFeasible adj y x ∧
        ∀ y' x', IsMWCPLPFeasible adj y' x' → mwcpObj u t y' x' ≤ mwcpObj u t y x := by
  classical
  let S : Set (L ⊕ R → ℝ) := mwcpLPPolytope adj ∩ intPoints (L ⊕ R)
  let φ : (L ⊕ R → Bool) → (L ⊕ R → ℝ) := fun b i ↦ if b i then 1 else 0
  have hS_sub_range : S ⊆ Set.range φ := by
    intro z hz
    have hbin := mem_mwcpLPPolytope_inter_intPoints_iff.mp hz
    refine ⟨fun i ↦ decide (z i = 1), funext fun i ↦ ?_⟩
    cases i with
    | inl l =>
      rcases hbin.1 l with h0 | h1
      · change z (Sum.inl l) = 0 at h0
        simp [φ, h0]
      · change z (Sum.inl l) = 1 at h1
        simp [φ, h1]
    | inr r =>
      rcases hbin.2.1 r with h0 | h1
      · change z (Sum.inr r) = 0 at h0
        simp [φ, h0]
      · change z (Sum.inr r) = 1 at h1
        simp [φ, h1]
  have hS_fin : S.Finite := (Set.finite_range φ).subset hS_sub_range
  have h0_mem : (0 : L ⊕ R → ℝ) ∈ S := by
    refine ⟨?_, zero_mem_intPoints⟩
    have h0_elim : (0 : L ⊕ R → ℝ) = Sum.elim (0 : L → ℝ) (0 : R → ℝ) := by
      ext i
      cases i <;> rfl
    rw [h0_elim, sumElim_mem_mwcpLPPolytope_iff]
    exact IsMWCPLPFeasible_zero adj
  have hS_ne : hS_fin.toFinset.Nonempty := ⟨0, hS_fin.mem_toFinset.mpr h0_mem⟩
  let f : (L ⊕ R → ℝ) → ℝ := fun z ↦ mwcpObj u t (z ∘ Sum.inl) (z ∘ Sum.inr)
  obtain ⟨zStar, hzStar_mem, hzStar_max⟩ := Finset.exists_max_image hS_fin.toFinset f hS_ne
  rw [hS_fin.mem_toFinset] at hzStar_mem
  have hzStar_max' : ∀ z ∈ S, f z ≤ f zStar :=
    fun z hz ↦ hzStar_max z (hS_fin.mem_toFinset.mpr hz)
  let H : Set (L ⊕ R → ℝ) := {z | f z ≤ f zStar}
  have hf_lin : ∀ (z₁ z₂ : L ⊕ R → ℝ) (a b : ℝ),
      f (a • z₁ + b • z₂) = a * f z₁ + b * f z₂ := by
    intro z₁ z₂ a b
    simp only [f, mwcpObj_def, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hL : ∀ l : L, u l * (a * z₁ (Sum.inl l) + b * z₂ (Sum.inl l)) =
        a * (u l * z₁ (Sum.inl l)) + b * (u l * z₂ (Sum.inl l)) := fun l ↦ by ring
    have hR : ∀ r : R, t r * (a * z₁ (Sum.inr r) + b * z₂ (Sum.inr r)) =
        a * (t r * z₁ (Sum.inr r)) + b * (t r * z₂ (Sum.inr r)) := fun r ↦ by ring
    simp_rw [hL, hR, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hH_conv : Convex ℝ H := by
    rintro z₁ hz₁ z₂ hz₂ a b ha hb hab
    change f (a • z₁ + b • z₂) ≤ f zStar
    change f z₁ ≤ f zStar at hz₁
    change f z₂ ≤ f zStar at hz₂
    rw [hf_lin]
    calc
      a * f z₁ + b * f z₂ ≤ a * f zStar + b * f zStar :=
        add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hz₂ hb)
      _ = (a + b) * f zStar := (add_mul a b (f zStar)).symm
      _ = f zStar := by rw [hab, one_mul]
  have hpoly_sub_H : mwcpLPPolytope adj ⊆ H := by
    rw [← integerHull_mwcpLPPolytope_eq adj, integerHull_def]
    exact convexHull_min hzStar_max' hH_conv
  refine ⟨zStar ∘ Sum.inl, zStar ∘ Sum.inr,
    mem_mwcpLPPolytope_inter_intPoints_iff.mp hzStar_mem, fun y' x' hyx' ↦ ?_⟩
  have hmem : Sum.elim y' x' ∈ H :=
    hpoly_sub_H ((sumElim_mem_mwcpLPPolytope_iff adj y' x').mpr hyx')
  exact hmem

/-- Canonical right-variable assignment induced by `y : L → ℝ`: sets `r` to `1` if some adjacent
`l` has `y l = 1`, and `0` otherwise. -/
noncomputable def canonicalRight {L R : Type*} (adj : L → R → Prop) (y : L → ℝ) (r : R) : ℝ :=
  by classical exact if ∃ l : L, adj l r ∧ y l = 1 then 1 else 0

/-- Definitional unfolding of `canonicalRight`. -/
lemma canonicalRight_def {L R : Type*} (adj : L → R → Prop) (y : L → ℝ) (r : R) :
    canonicalRight adj y r = by classical exact if ∃ l : L, adj l r ∧ y l = 1 then 1 else 0 :=
  rfl

/-- Characterization of when `canonicalRight adj y r = 1`. -/
@[simp, grind =]
theorem canonicalRight_eq_one_iff {L R : Type*} {adj : L → R → Prop} {y : L → ℝ} {r : R} :
    canonicalRight adj y r = 1 ↔ ∃ l : L, adj l r ∧ y l = 1 := by
  classical
  unfold canonicalRight
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- Characterization of when `canonicalRight adj y r = 0`. -/
@[simp, grind =]
theorem canonicalRight_eq_zero_iff {L R : Type*} {adj : L → R → Prop} {y : L → ℝ} {r : R} :
    canonicalRight adj y r = 0 ↔ ∀ l : L, adj l r → y l ≠ 1 := by
  classical
  unfold canonicalRight
  split_ifs with h
  · refine iff_of_false one_ne_zero ?_
    push Not
    exact h
  · refine iff_of_true rfl ?_
    push Not at h
    exact h

/-- `canonicalRight adj y` is always a `{0, 1}`-valued vector. -/
theorem isBinaryVec_canonicalRight {L R : Type*} (adj : L → R → Prop) (y : L → ℝ) :
    Optimization.IsBinaryVec (canonicalRight adj y) := by
  intro r
  rcases eq_or_ne (canonicalRight adj y r) 1 with h1 | h1
  · exact Or.inr h1
  · refine Or.inl (canonicalRight_eq_zero_iff.mpr fun l hadj hy ↦ h1 ?_)
    exact canonicalRight_eq_one_iff.mpr ⟨l, hadj, hy⟩

/-- For any binary `y` and coordinatewise nonnegative `x` satisfying `y l ≤ x r` along every arc
`adj l r`, the canonical right-variable vector satisfies `canonicalRight adj y r ≤ x r`. -/
theorem le_canonicalRight_of_isBinary {L R : Type*} {adj : L → R → Prop} {y : L → ℝ} {x : R → ℝ}
    (hy : Optimization.IsBinaryVec y) (hx : ∀ r, 0 ≤ x r) (hadj : ∀ l r, adj l r → y l ≤ x r) :
    ∀ r, canonicalRight adj y r ≤ x r := by
  intro r
  rcases isBinaryVec_canonicalRight adj y r with h0 | h1
  · rw [h0]
    exact hx r
  · rw [h1]
    obtain ⟨l, hlr, hyl⟩ := canonicalRight_eq_one_iff.mp h1
    rcases hy l with hyl0 | hyl1
    · linarith
    · simpa [hyl1] using hadj l r hlr

/-- For any binary `y`, `canonicalRight adj y` satisfies every arc inequality `y l ≤ x r`. -/
theorem adj_le_canonicalRight_of_isBinary {L R : Type*} {adj : L → R → Prop} {y : L → ℝ}
    (hy : Optimization.IsBinaryVec y) :
    ∀ l r, adj l r → y l ≤ canonicalRight adj y r := by
  intro l r hlr
  rcases hy l with h0 | h1
  · rw [h0]
    exact (isBinaryVec_canonicalRight adj y r).nonneg
  · rw [h1, canonicalRight_eq_one_iff.mpr ⟨l, hlr, h1⟩]

/-- For any binary `y`, `(y, canonicalRight adj y)` is binary-feasible for MWCP. -/
theorem isMWCPBinaryFeasible_canonicalRight {L R : Type*} (adj : L → R → Prop)
    {y : L → ℝ} (hy : Optimization.IsBinaryVec y) :
    IsMWCPBinaryFeasible adj y (canonicalRight adj y) :=
  ⟨hy, isBinaryVec_canonicalRight adj y, adj_le_canonicalRight_of_isBinary hy⟩

/-- When right-variable costs `t` are nonnegative, replacing any nonnegative `x` satisfying
`adj l r → y l ≤ x r` (for binary `y`) by `canonicalRight adj y` never decreases `mwcpObj`. -/
theorem mwcpObj_le_canonicalRight {L R : Type*} [Fintype L] [Fintype R] {adj : L → R → Prop}
    (u : L → ℝ) {t : R → ℝ} (ht : ∀ r, 0 ≤ t r) {y : L → ℝ} {x : R → ℝ}
    (hy : Optimization.IsBinaryVec y) (hx : ∀ r, 0 ≤ x r) (hadj : ∀ l r, adj l r → y l ≤ x r) :
    mwcpObj u t y x ≤ mwcpObj u t y (canonicalRight adj y) := by
  rw [mwcpObj_def, mwcpObj_def]
  refine sub_le_sub_left (Finset.sum_le_sum fun r _ ↦ ?_) _
  exact mul_le_mul_of_nonneg_left (le_canonicalRight_of_isBinary hy hx hadj r) (ht r)

/-- Non-vacuity witness on `Unit × Unit`: for unit benefit `u = 3`, unit cost `t = 1`, and the
single arc `adj () ()`, `(1, 1)` is binary-feasible with strictly positive objective `2`, while
`canonicalRight adj 1 = 1` and every LP-feasible pair has objective at most `2`. -/
theorem exists_nontrivial_mwcp_witness :
    ∃ (adj : Unit → Unit → Prop) (u : Unit → ℝ) (t : Unit → ℝ) (y : Unit → ℝ) (x : Unit → ℝ),
      IsMWCPBinaryFeasible adj y x ∧ canonicalRight adj y = x ∧ 0 < mwcpObj u t y x ∧
        ∀ y' x', IsMWCPLPFeasible adj y' x' → mwcpObj u t y' x' ≤ mwcpObj u t y x := by
  refine ⟨fun _ _ ↦ True, fun _ ↦ 3, fun _ ↦ 1, 1, 1, ?_, ?_, ?_, ?_⟩
  · exact ⟨Optimization.isBinaryVec_one, Optimization.isBinaryVec_one, fun _ _ _ ↦ le_rfl⟩
  · ext r
    exact canonicalRight_eq_one_iff.mpr ⟨(), trivial, rfl⟩
  · simp [mwcpObj_def]
  · intro y' x' ⟨hy', hx', hadj'⟩
    simp only [mwcpObj_def, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      Pi.one_apply, mul_one]
    have h0 : (0 : ℝ) ≤ y' () := (hy' ()).1
    have h1 : y' () ≤ 1 := (hy' ()).2
    have hle : y' () ≤ x' () := hadj' () () trivial
    linarith

end OptimalAttainmentAndRounding

end Papers.arxiv_2407_20472
