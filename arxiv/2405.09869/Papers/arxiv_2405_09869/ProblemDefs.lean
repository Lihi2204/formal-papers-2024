module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, Kwan Deok Bae, Do Sang
   Kim, "Optimality conditions at infinity for nonsmooth minimax programming", arXiv:2405.09869,
   https://arxiv.org/abs/2405.09869. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.VariationalAnalysis.InfinityCalculus

import Mathlib.Tactic.Linarith

/-!
# Section 2.2, Section 3, and Section 4 Problem Definitions for `arXiv:2405.09869`

Formalizes the coordinate-projected normal cone at infinity (`def31`), convex/conic set-family
combinations, inequality and feasible sets (`feasible-set`), the constraint qualification at
infinity (`constraint-qualification`), and vector-optimization Pareto value/solution concepts
(`Section 4`) together with canonical bridges to `PaperLib.Optimization.Multiobjective`.

## Main declarations

- `Papers.arxiv_2405_09869.coordProj`,
  `Papers.arxiv_2405_09869.normalConeAtInfinityProj`,
  `Papers.arxiv_2405_09869.normalConeAtInfinityProj_univ_eq`,
  `Papers.arxiv_2405_09869.zero_mem_normalConeAtInfinityProj_of_not_isBounded_image`.
- `Papers.arxiv_2405_09869.coFamily`, `Papers.arxiv_2405_09869.posFamily`,
  `Papers.arxiv_2405_09869.ineqSet`, `Papers.arxiv_2405_09869.feasibleSet`,
  `Papers.arxiv_2405_09869.SatisfiesCQAtInfinity`.
- `Papers.arxiv_2405_09869.nonnegOrthant`, `Papers.arxiv_2405_09869.weakParetoVal`,
  `Papers.arxiv_2405_09869.paretoVal`, `Papers.arxiv_2405_09869.weakParetoSol`,
  `Papers.arxiv_2405_09869.paretoSol`, and bridges to
  `Multiobjective.IsWeaklyEfficient` / `Multiobjective.IsEfficient`.

## Source correspondence

- `main.tex:209-217`: `coordProj`, `normalConeAtInfinityProj`,
  `normalConeAtInfinityProj_univ_eq`.
- `main.tex:189, 360, 377-392, 410, 419`: `coFamily`, `posFamily`, `ineqSet`, `feasibleSet`,
  `SatisfiesCQAtInfinity`.
- `main.tex:485-513`: `nonnegOrthant`, `weakParetoVal`, `paretoVal`, `weakParetoSol`,
  `paretoSol`, `paretoVal_subset_weakParetoVal`, `paretoSol_subset_weakParetoSol`,
  `weakParetoSol_iff_isWeaklyEfficient`, `paretoSol_iff_isEfficient`.

## Formalization Notes

None in this module (the `def21` singular subdifferential discrepancy is recorded in `Defs.lean`).
-/

public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2405_09869

/-! ### Section 2.2: Projected Normal Cone at Infinity (`def31`) -/

section ProjectedNormalConeAtInfinity

/-- Coordinate projection `π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ {i // i ∈ I}`
(`main.tex:209`). -/
@[expose] noncomputable def coordProj {n : ℕ} (I : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ {i : Fin n // i ∈ I} :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ x i.1
      map_add' := fun x y ↦ by ext i; rfl
      map_smul' := fun c x ↦ by ext i; rfl }
    1
    (fun x ↦ by
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg x)
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      change ∑ i : {j : Fin n // j ∈ I}, (x i.1) ^ 2 ≤ ∑ j : Fin n, (x j) ^ 2
      have hsub : ∑ i : {j : Fin n // j ∈ I}, (x i.1) ^ 2 = ∑ j ∈ I, (x j) ^ 2 := by
        simpa using Finset.sum_coe_sort I (fun j ↦ (x j) ^ 2)
      rw [hsub]
      exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _)

/-- Coordinate evaluation of `coordProj`. -/
@[simp]
theorem coordProj_apply {n : ℕ} (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (i : {j : Fin n // j ∈ I}) :
    coordProj I x i = x i.1 :=
  rfl

/-- `coordProj` is 1-Lipschitz. -/
theorem norm_coordProj_le {n : ℕ} (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖coordProj I x‖ ≤ ‖x‖ :=
  ((coordProj I).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg x) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

/-- When `I = Finset.univ`, `‖coordProj Finset.univ x‖ = ‖x‖`. -/
@[simp]
theorem norm_coordProj_univ {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖coordProj Finset.univ x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [coordProj_apply, Real.norm_eq_abs, sq_abs]
  simp

/-- **Projected normal cone to `Ω` at infinity** with respect to coordinate index set `I`
(`def31`, `main.tex:211-217`): `N_Ω(∞_I) = Limsup_{π(x) →^Ω ∞} N̂_Ω(x)`. -/
@[expose] def normalConeAtInfinityProj {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (I : Finset (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∃ (x w : ℕ → EuclideanSpace ℝ (Fin n)), (∀ k, x k ∈ Ω) ∧
    Tendsto (fun k ↦ ‖coordProj I (x k)‖) atTop atTop ∧
    (∀ k, w k ∈ VariationalAnalysis.innerFrechetNormalCone Ω (x k)) ∧
    Tendsto w atTop (𝓝 v)}

/-- Definitional unfolding of `normalConeAtInfinityProj`. -/
theorem normalConeAtInfinityProj_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (I : Finset (Fin n)) :
    normalConeAtInfinityProj Ω I =
      {v | ∃ (x w : ℕ → EuclideanSpace ℝ (Fin n)), (∀ k, x k ∈ Ω) ∧
        Tendsto (fun k ↦ ‖coordProj I (x k)‖) atTop atTop ∧
        (∀ k, w k ∈ VariationalAnalysis.innerFrechetNormalCone Ω (x k)) ∧
        Tendsto w atTop (𝓝 v)} :=
  rfl

/-- Membership characterization for `normalConeAtInfinityProj`. -/
@[simp]
theorem mem_normalConeAtInfinityProj_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {I : Finset (Fin n)} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ normalConeAtInfinityProj Ω I ↔
      ∃ (x w : ℕ → EuclideanSpace ℝ (Fin n)), (∀ k, x k ∈ Ω) ∧
        Tendsto (fun k ↦ ‖coordProj I (x k)‖) atTop atTop ∧
        (∀ k, w k ∈ VariationalAnalysis.innerFrechetNormalCone Ω (x k)) ∧
        Tendsto w atTop (𝓝 v) :=
  Iff.rfl

/-- For `I = Finset.univ`, `normalConeAtInfinityProj Ω Finset.univ` coincides with
`VariationalAnalysis.normalConeAtInfinity Ω` (`main.tex:216`). -/
theorem normalConeAtInfinityProj_univ_eq {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    normalConeAtInfinityProj Ω Finset.univ = VariationalAnalysis.normalConeAtInfinity Ω := by
  ext v
  simp [VariationalAnalysis.mem_normalConeAtInfinity_iff]

/-- Positive homogeneity of `normalConeAtInfinityProj`. -/
theorem smul_mem_normalConeAtInfinityProj {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {I : Finset (Fin n)} {v : EuclideanSpace ℝ (Fin n)} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ normalConeAtInfinityProj Ω I) :
    c • v ∈ normalConeAtInfinityProj Ω I := by
  obtain ⟨x, w, hx, hx_inf, hw, hw_lim⟩ := hv
  exact ⟨x, fun k ↦ c • w k, hx, hx_inf,
    fun k ↦ VariationalAnalysis.smul_mem_innerFrechetNormalCone hc (hw k),
    (tendsto_const_nhds (x := c)).smul hw_lim⟩

/-- `0` lies in `normalConeAtInfinityProj Ω I` whenever `coordProj I '' Ω` is unbounded. -/
theorem zero_mem_normalConeAtInfinityProj_of_not_isBounded_image {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Finset (Fin n)}
    (hΩ : ¬ Bornology.IsBounded (coordProj I '' Ω)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ normalConeAtInfinityProj Ω I := by
  have hex : ∀ k : ℕ, ∃ x ∈ Ω, (k : ℝ) + 1 ≤ ‖coordProj I x‖ := by
    intro k
    by_contra h
    push Not at h
    apply hΩ
    refine isBounded_iff_forall_norm_le.2 ⟨(k : ℝ) + 1, ?_⟩
    rintro _ ⟨x, hxΩ, rfl⟩
    exact (h x hxΩ).le
  choose x hxΩ hx_norm using hex
  exact ⟨x, fun _ ↦ 0, hxΩ,
    tendsto_atTop_mono hx_norm (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
    fun k ↦ VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.2 (hxΩ k), tendsto_const_nhds⟩

end ProjectedNormalConeAtInfinity

/-! ### Section 3 Definitions: Set-Family Combinations, Feasible Set, and `(CQ)` -/

section MinimaxDefs

/-- Convex combination of a finite family of sets `{∑ i, λ_i v_i | λ_i ≥ 0, ∑ λ_i = 1, v_i ∈ S_i}`
(`main.tex:189, 360, 459`). -/
@[expose] def coFamily {ι H : Type*} [Fintype ι] [AddCommMonoid H] [Module ℝ H] (S : ι → Set H) :
    Set H :=
  {u | ∃ (lam : ι → ℝ) (v : ι → H), (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
    (∀ i, v i ∈ S i) ∧ u = ∑ i, lam i • v i}

/-- Definitional unfolding of `coFamily`. -/
theorem coFamily_def {ι H : Type*} [Fintype ι] [AddCommMonoid H] [Module ℝ H] (S : ι → Set H) :
    coFamily S = {u | ∃ (lam : ι → ℝ) (v : ι → H), (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
      (∀ i, v i ∈ S i) ∧ u = ∑ i, lam i • v i} :=
  rfl

/-- Membership characterization for `coFamily`. -/
@[simp]
theorem mem_coFamily_iff {ι H : Type*} [Fintype ι] [AddCommMonoid H] [Module ℝ H]
    {S : ι → Set H} {u : H} :
    u ∈ coFamily S ↔ ∃ (lam : ι → ℝ) (v : ι → H), (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
      (∀ i, v i ∈ S i) ∧ u = ∑ i, lam i • v i :=
  Iff.rfl

/-- Every element of `coFamily S` lies in `convexHull ℝ (⋃ i, S i)`. -/
theorem coFamily_subset_convexHull {ι H : Type*} [Fintype ι] [AddCommGroup H] [Module ℝ H]
    (S : ι → Set H) :
    coFamily S ⊆ convexHull ℝ (⋃ i, S i) := by
  rintro _ ⟨lam, v, hnn, hsum, hv, rfl⟩
  exact (convex_convexHull ℝ (⋃ i, S i)).sum_mem (fun i _ ↦ hnn i) hsum
    fun i _ ↦ subset_convexHull ℝ (⋃ i, S i) (Set.mem_iUnion.2 ⟨i, hv i⟩)

/-- Conic (nonnegative) combination of a finite family of sets `{∑ j, β_j v_j | β_j ≥ 0, v_j ∈ S_j}`
(`main.tex:419`). -/
@[expose] def posFamily {κ H : Type*} [Fintype κ] [AddCommMonoid H] [Module ℝ H] (S : κ → Set H) :
    Set H :=
  {u | ∃ (beta : κ → ℝ) (v : κ → H), (∀ j, 0 ≤ beta j) ∧ (∀ j, v j ∈ S j) ∧
    u = ∑ j, beta j • v j}

/-- Definitional unfolding of `posFamily`. -/
theorem posFamily_def {κ H : Type*} [Fintype κ] [AddCommMonoid H] [Module ℝ H] (S : κ → Set H) :
    posFamily S = {u | ∃ (beta : κ → ℝ) (v : κ → H), (∀ j, 0 ≤ beta j) ∧ (∀ j, v j ∈ S j) ∧
      u = ∑ j, beta j • v j} :=
  rfl

/-- Membership characterization for `posFamily`. -/
@[simp]
theorem mem_posFamily_iff {κ H : Type*} [Fintype κ] [AddCommMonoid H] [Module ℝ H]
    {S : κ → Set H} {u : H} :
    u ∈ posFamily S ↔ ∃ (beta : κ → ℝ) (v : κ → H), (∀ j, 0 ≤ beta j) ∧ (∀ j, v j ∈ S j) ∧
      u = ∑ j, beta j • v j :=
  Iff.rfl

/-- `0 ∈ posFamily S` whenever every `S j` is nonempty. -/
theorem zero_mem_posFamily {κ H : Type*} [Fintype κ] [AddCommMonoid H] [Module ℝ H]
    {S : κ → Set H} (hne : ∀ j, (S j).Nonempty) :
    (0 : H) ∈ posFamily S := by
  choose v hv using hne
  exact ⟨fun _ ↦ 0, v, fun _ ↦ le_rfl, hv, by simp⟩

/-- Inequality constraint set `C = {x | ∀ j, g_j(x) ≤ 0}` (`main.tex:410`). -/
@[expose] def ineqSet {H : Type*} {p : ℕ} (g : Fin p → H → ℝ) : Set H :=
  {x | ∀ j, g j x ≤ 0}

/-- Definitional unfolding of `ineqSet`. -/
theorem ineqSet_def {H : Type*} {p : ℕ} (g : Fin p → H → ℝ) :
    ineqSet g = {x | ∀ j, g j x ≤ 0} :=
  rfl

/-- Membership characterization for `ineqSet`. -/
@[simp]
theorem mem_ineqSet_iff {H : Type*} {p : ℕ} {g : Fin p → H → ℝ} {x : H} :
    x ∈ ineqSet g ↔ ∀ j, g j x ≤ 0 :=
  Iff.rfl

/-- `ineqSet g` is closed when every `g j` is lower semicontinuous. -/
theorem isClosed_ineqSet {H : Type*} [TopologicalSpace H] {p : ℕ} {g : Fin p → H → ℝ}
    (hg : ∀ j, LowerSemicontinuous (g j)) :
    IsClosed (ineqSet g) := by
  have heq : ineqSet g = ⋂ j : Fin p, {x | g j x ≤ 0} := by ext x; simp
  rw [heq]
  exact isClosed_iInter fun j ↦ (hg j).isClosed_preimage 0

/-- Feasible set `F = {x ∈ Ω | ∀ j, g_j(x) ≤ 0}` (`feasible-set`, `main.tex:379`). -/
@[expose] def feasibleSet {H : Type*} {p : ℕ} (Ω : Set H) (g : Fin p → H → ℝ) : Set H :=
  {x ∈ Ω | ∀ j, g j x ≤ 0}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def {H : Type*} {p : ℕ} (Ω : Set H) (g : Fin p → H → ℝ) :
    feasibleSet Ω g = {x ∈ Ω | ∀ j, g j x ≤ 0} :=
  rfl

/-- Membership characterization for `feasibleSet`. -/
@[simp]
theorem mem_feasibleSet_iff {H : Type*} {p : ℕ} {Ω : Set H} {g : Fin p → H → ℝ} {x : H} :
    x ∈ feasibleSet Ω g ↔ x ∈ Ω ∧ ∀ j, g j x ≤ 0 :=
  Iff.rfl

/-- `feasibleSet Ω g = Ω ∩ ineqSet g` (`main.tex:412`). -/
theorem feasibleSet_eq_inter {H : Type*} {p : ℕ} (Ω : Set H) (g : Fin p → H → ℝ) :
    feasibleSet Ω g = Ω ∩ ineqSet g :=
  rfl

/-- `feasibleSet Ω g` is closed when `Ω` is closed and every `g j` is lower semicontinuous. -/
theorem isClosed_feasibleSet {H : Type*} [TopologicalSpace H] {p : ℕ} {Ω : Set H}
    (hΩ : IsClosed Ω) {g : Fin p → H → ℝ} (hg : ∀ j, LowerSemicontinuous (g j)) :
    IsClosed (feasibleSet Ω g) :=
  hΩ.inter (isClosed_ineqSet hg)

/-- **Constraint qualification at infinity (CQ)** (`constraint-qualification`, `main.tex:387-390`):
there do not exist `β_j ≥ 0` with `∑ j, β_j > 0`, `v_j ∈ ∂ g_j(∞)`, and `w ∈ N_Ω(∞)`
such that `∑ j, β_j • v_j + w = 0`. -/
@[expose] def SatisfiesCQAtInfinity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p : ℕ} (Ω : Set H) (g : Fin p → H → ℝ) : Prop :=
  ¬ ∃ (beta : Fin p → ℝ) (v : Fin p → H) (w : H),
    (∀ j, 0 ≤ beta j) ∧ 0 < ∑ j, beta j ∧
    (∀ j, v j ∈ VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ (g j z : EReal))) ∧
    w ∈ VariationalAnalysis.normalConeAtInfinity Ω ∧
    ∑ j, beta j • v j + w = 0

/-- Definitional unfolding of `SatisfiesCQAtInfinity`. -/
theorem satisfiesCQAtInfinity_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p : ℕ} (Ω : Set H) (g : Fin p → H → ℝ) :
    SatisfiesCQAtInfinity Ω g =
      (¬ ∃ (beta : Fin p → ℝ) (v : Fin p → H) (w : H),
        (∀ j, 0 ≤ beta j) ∧ 0 < ∑ j, beta j ∧
        (∀ j, v j ∈ VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ (g j z : EReal))) ∧
        w ∈ VariationalAnalysis.normalConeAtInfinity Ω ∧
        ∑ j, beta j • v j + w = 0) :=
  rfl

/-- Logical characterization of `SatisfiesCQAtInfinity`. -/
theorem satisfiesCQAtInfinity_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p : ℕ} {Ω : Set H} {g : Fin p → H → ℝ} :
    SatisfiesCQAtInfinity Ω g ↔
      ∀ (beta : Fin p → ℝ) (v : Fin p → H) (w : H),
        (∀ j, 0 ≤ beta j) →
        (∀ j, v j ∈ VariationalAnalysis.limitingSubdiffAtInfinity (fun z ↦ (g j z : EReal))) →
        w ∈ VariationalAnalysis.normalConeAtInfinity Ω →
        ∑ j, beta j • v j + w = 0 → ∀ j, beta j = 0 := by
  rw [satisfiesCQAtInfinity_def]
  constructor
  · intro hcq beta v w hnn hv hw hsum j
    by_contra hj
    apply hcq
    have hj_pos : 0 < beta j := lt_of_le_of_ne (hnn j) (Ne.symm hj)
    have hsum_pos : 0 < ∑ k, beta k :=
      lt_of_lt_of_le hj_pos (Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ j))
    exact ⟨beta, v, w, hnn, hsum_pos, hv, hw, hsum⟩
  · rintro h ⟨beta, v, w, hnn, hpos, hv, hw, hsum⟩
    have hzero := h beta v w hnn hv hw hsum
    simp [hzero] at hpos

end MinimaxDefs

/-! ### Section 4 Definitions: Pareto Value/Solution Sets and Multiobjective Bridges -/

section VectorOptimizationDefs

/-- The nonnegative orthant `ℝ^m_+ = {y : Fin m → ℝ | ∀ i, 0 ≤ y i}` (`main.tex:488`). -/
@[expose] def nonnegOrthant (m : ℕ) : Set (Fin m → ℝ) :=
  {y | ∀ i, 0 ≤ y i}

/-- Definitional unfolding of `nonnegOrthant`. -/
theorem nonnegOrthant_def (m : ℕ) : nonnegOrthant m = {y : Fin m → ℝ | ∀ i, 0 ≤ y i} := rfl

/-- Membership characterization for `nonnegOrthant`. -/
@[simp]
theorem mem_nonnegOrthant_iff {m : ℕ} {y : Fin m → ℝ} : y ∈ nonnegOrthant m ↔ ∀ i, 0 ≤ y i :=
  Iff.rfl

/-- Exact interior of the nonnegative orthant: `int ℝ^m_+ = {y | ∀ i, 0 < y i}`. -/
@[simp]
theorem interior_nonnegOrthant_eq (m : ℕ) :
    interior (nonnegOrthant m) = {y : Fin m → ℝ | ∀ i, 0 < y i} := by
  have heq : nonnegOrthant m = Set.pi Set.univ fun _ : Fin m ↦ Set.Ici (0 : ℝ) := by
    ext y; simp [nonnegOrthant, Pi.le_def]
  rw [heq, interior_pi_set Set.finite_univ]
  ext y
  simp

/-- **Weak Pareto values** `val^w(VP)` (`main.tex:493-497`): `y ∈ cl f(F)` such that
`f(F) ∩ (y - int ℝ^m_+) = ∅`. -/
@[expose] def weakParetoVal {H : Type*} {m : ℕ} (F : Set H)
    (f : Fin m → H → ℝ) : Set (Fin m → ℝ) :=
  {y | y ∈ closure ((fun x i ↦ f i x) '' F) ∧
    Disjoint ((fun x i ↦ f i x) '' F) ((fun d ↦ y - d) '' interior (nonnegOrthant m))}

/-- Definitional unfolding of `weakParetoVal`. -/
theorem weakParetoVal_def {H : Type*} {m : ℕ} (F : Set H)
    (f : Fin m → H → ℝ) :
    weakParetoVal F f =
      {y | y ∈ closure ((fun x i ↦ f i x) '' F) ∧
        Disjoint ((fun x i ↦ f i x) '' F) ((fun d ↦ y - d) '' interior (nonnegOrthant m))} :=
  rfl

/-- Coordinatewise characterization of `weakParetoVal`. -/
@[simp]
theorem mem_weakParetoVal_iff {H : Type*} {m : ℕ} {F : Set H}
    {f : Fin m → H → ℝ} {y : Fin m → ℝ} :
    y ∈ weakParetoVal F f ↔
      y ∈ closure ((fun x i ↦ f i x) '' F) ∧ ∀ x ∈ F, ∃ i, y i ≤ f i x := by
  rw [weakParetoVal_def]
  dsimp only [mem_ofPred_eq]
  refine and_congr_right' ?_
  rw [Set.disjoint_left, interior_nonnegOrthant_eq]
  constructor
  · intro h x hx
    by_contra hall
    push Not at hall
    apply h ⟨x, hx, rfl⟩
    refine ⟨y - fun i ↦ f i x, fun i ↦ sub_pos.2 (hall i), ?_⟩
    ext i; simp
  · rintro h _ ⟨x, hx, rfl⟩ ⟨d, hd, hdeq⟩
    obtain ⟨i, hi⟩ := h x hx
    have hdi : y i - d i = f i x := congrFun hdeq i
    have hdi_pos : 0 < d i := hd i
    linarith

/-- **Pareto values** `val(VP)` (`main.tex:498-502`): `y ∈ cl f(F)` such that
`f(F) ∩ (y - (ℝ^m_+ \ {0})) = ∅`. -/
@[expose] def paretoVal {H : Type*} {m : ℕ} (F : Set H)
    (f : Fin m → H → ℝ) : Set (Fin m → ℝ) :=
  {y | y ∈ closure ((fun x i ↦ f i x) '' F) ∧
    Disjoint ((fun x i ↦ f i x) '' F) ((fun d ↦ y - d) '' (nonnegOrthant m \ {0}))}

/-- Definitional unfolding of `paretoVal`. -/
theorem paretoVal_def {H : Type*} {m : ℕ} (F : Set H) (f : Fin m → H → ℝ) :
    paretoVal F f =
      {y | y ∈ closure ((fun x i ↦ f i x) '' F) ∧
        Disjoint ((fun x i ↦ f i x) '' F) ((fun d ↦ y - d) '' (nonnegOrthant m \ {0}))} :=
  rfl

/-- Coordinatewise characterization of `paretoVal`. -/
@[simp]
theorem mem_paretoVal_iff {H : Type*} {m : ℕ} {F : Set H}
    {f : Fin m → H → ℝ} {y : Fin m → ℝ} :
    y ∈ paretoVal F f ↔
      y ∈ closure ((fun x i ↦ f i x) '' F) ∧
      ∀ x ∈ F, (∀ i, f i x ≤ y i) → (fun i ↦ f i x) = y := by
  rw [paretoVal_def]
  dsimp only [mem_ofPred_eq]
  refine and_congr_right' ?_
  rw [Set.disjoint_left]
  constructor
  · intro h x hx hle
    by_contra hne
    apply h ⟨x, hx, rfl⟩
    refine ⟨y - fun i ↦ f i x, ⟨fun i ↦ sub_nonneg.2 (hle i), ?_⟩, ?_⟩
    · rw [mem_singleton_iff, sub_eq_zero]
      exact fun heq ↦ hne heq.symm
    · ext i; simp
  · rintro h _ ⟨x, hx, rfl⟩ ⟨d, ⟨hd_nn, hd_ne⟩, hdeq⟩
    have hle : ∀ i, f i x ≤ y i := fun i ↦ by
      have hi : y i - d i = f i x := congrFun hdeq i
      have h0 : 0 ≤ d i := hd_nn i
      linarith
    have heq := h x hx hle
    apply hd_ne
    rw [mem_singleton_iff]
    ext i
    have hi : y i - d i = f i x := congrFun hdeq i
    have hfi : f i x = y i := congrFun heq i
    simp only [Pi.zero_apply]
    linarith

/-- **Weak Pareto solutions** `sol^w(VP)` (`main.tex:504`). -/
@[expose] def weakParetoSol {H : Type*} {m : ℕ} (F : Set H)
    (f : Fin m → H → ℝ) : Set H :=
  {x ∈ F | (fun i ↦ f i x) ∈ weakParetoVal F f}

/-- Definitional unfolding of `weakParetoSol`. -/
theorem weakParetoSol_def {H : Type*} {m : ℕ} (F : Set H)
    (f : Fin m → H → ℝ) :
    weakParetoSol F f = {x ∈ F | (fun i ↦ f i x) ∈ weakParetoVal F f} :=
  rfl

/-- Membership characterization for `weakParetoSol`. -/
@[simp]
theorem mem_weakParetoSol_iff {H : Type*} {m : ℕ} {F : Set H}
    {f : Fin m → H → ℝ} {xBar : H} :
    xBar ∈ weakParetoSol F f ↔ xBar ∈ F ∧ ∀ x ∈ F, ∃ i, f i xBar ≤ f i x := by
  rw [weakParetoSol_def]
  dsimp only [mem_ofPred_eq]
  rw [mem_weakParetoVal_iff]
  refine ⟨fun ⟨hxF, _, h⟩ ↦ ⟨hxF, h⟩, fun ⟨hxF, h⟩ ↦
    ⟨hxF, subset_closure ⟨xBar, hxF, rfl⟩, h⟩⟩

/-- **Pareto solutions** `sol(VP)` (`main.tex:504`). -/
@[expose] def paretoSol {H : Type*} {m : ℕ} (F : Set H)
    (f : Fin m → H → ℝ) : Set H :=
  {x ∈ F | (fun i ↦ f i x) ∈ paretoVal F f}

/-- Definitional unfolding of `paretoSol`. -/
theorem paretoSol_def {H : Type*} {m : ℕ} (F : Set H) (f : Fin m → H → ℝ) :
    paretoSol F f = {x ∈ F | (fun i ↦ f i x) ∈ paretoVal F f} :=
  rfl

/-- Membership characterization for `paretoSol`. -/
@[simp]
theorem mem_paretoSol_iff {H : Type*} {m : ℕ} {F : Set H}
    {f : Fin m → H → ℝ} {xBar : H} :
    xBar ∈ paretoSol F f ↔
      xBar ∈ F ∧ ∀ x ∈ F, (∀ i, f i x ≤ f i xBar) → (fun i ↦ f i x) = fun i ↦ f i xBar := by
  rw [paretoSol_def]
  dsimp only [mem_ofPred_eq]
  rw [mem_paretoVal_iff]
  refine ⟨fun ⟨hxF, _, h⟩ ↦ ⟨hxF, h⟩, fun ⟨hxF, h⟩ ↦
    ⟨hxF, subset_closure ⟨xBar, hxF, rfl⟩, h⟩⟩

/-- Remark (`main.tex:508-513`): `val(VP) ⊆ val^w(VP)` when `m ≥ 1`. -/
theorem paretoVal_subset_weakParetoVal {H : Type*} {m : ℕ} [NeZero m]
    (F : Set H) (f : Fin m → H → ℝ) :
    paretoVal F f ⊆ weakParetoVal F f := by
  intro y hy
  rw [mem_paretoVal_iff] at hy
  rw [mem_weakParetoVal_iff]
  refine ⟨hy.1, fun x hx ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have heq := hy.2 x hx fun i ↦ (hlt i).le
  have h0 : f 0 x = y 0 := congrFun heq 0
  linarith [hlt 0]

/-- Remark (`main.tex:508-513`): `sol(VP) ⊆ sol^w(VP)` when `m ≥ 1`. -/
theorem paretoSol_subset_weakParetoSol {H : Type*} {m : ℕ} [NeZero m]
    (F : Set H) (f : Fin m → H → ℝ) :
    paretoSol F f ⊆ weakParetoSol F f := fun _ ⟨hxF, hy⟩ ↦
  ⟨hxF, paretoVal_subset_weakParetoVal F f hy⟩

/-- Canonical bridge to `Multiobjective.IsWeaklyEfficient`:
`xBar ∈ weakParetoSol F f ↔ Multiobjective.IsWeaklyEfficient F (fun x i ↦ f i x) xBar`. -/
theorem weakParetoSol_iff_isWeaklyEfficient {H : Type*} {m : ℕ}
    {F : Set H} {f : Fin m → H → ℝ} {xBar : H} :
    xBar ∈ weakParetoSol F f ↔ Multiobjective.IsWeaklyEfficient F (fun x i ↦ f i x) xBar := by
  rw [mem_weakParetoSol_iff, Multiobjective.isWeaklyEfficient_iff_exists_le]

/-- Canonical bridge to `Multiobjective.IsEfficient`:
`xBar ∈ paretoSol F f ↔ Multiobjective.IsEfficient F (fun x i ↦ f i x) xBar`. -/
theorem paretoSol_iff_isEfficient {H : Type*} {m : ℕ}
    {F : Set H} {f : Fin m → H → ℝ} {xBar : H} :
    xBar ∈ paretoSol F f ↔ Multiobjective.IsEfficient F (fun x i ↦ f i x) xBar := by
  rw [mem_paretoSol_iff, Multiobjective.isEfficient_iff_eq_of_le]
  rfl

end VectorOptimizationDefs

end Papers.arxiv_2405_09869
