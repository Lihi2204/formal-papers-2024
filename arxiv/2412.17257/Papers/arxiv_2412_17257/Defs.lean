module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Lin, Daniel Zhuoyu Long, Viet Anh
   Nguyen, Jin Qi, "Asymptotically Optimal Distributionally Robust Solutions through Forecasting
   and Operations Decentralization", arXiv:2412.17257, https://arxiv.org/abs/2412.17257.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17257.RiskMeasures

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Two-Stage Distributionally Robust Optimization Definitions (`arXiv:2412.17257`, Sections 2–4)

This module formalizes the two-stage risk-averse distributionally robust optimization model, the
truncated linear decision rule (TLDR) approximation, the expectation LP `V₀`, Assumption 3, and the
regularity properties of the second-stage cost `g(x, d)` (compactness, attainment, linear lower
bound, convexity, measurability via LP strong duality, and `L²` integrability), all proved under
standard Lean axioms.

## Main declarations

* `firstStageSet`, `secondStageFeasible`: first- and second-stage feasibility polyhedra.
* `HasNoZeroCol`, `HasUniqueNonzeroPerCol`: column conditions on `H` and Assumption 3(i).
* `secondStageCost`, `exists_secondStageOpt`, `secondStageCost_linear_lower_bound`,
  `convexOn_secondStageCost`, `measurable_secondStageCost`, `memLp_secondStageCost`: the
  second-stage optimal cost function `g(x, d)` and its regularity properties.
* `tldrPolicy`, `tldrFeasible`, `tldrCost`, `tldrBarFeasible`, `tldrBarVal`, `IsTldrBarMin`:
  truncated linear decision rules and the upper-bound problem `V̄`.
* `droObj`, `droOpt`, `lowerLevelObj`, `IsLowerLevelMin`, `expectationLPFeasible`,
  `expectationLPVal`, `IsExpectationLPMin`, `exists_expectationLPMin`, `expectationMechanism`,
  `ModelParamAssumption`, `expectationLPVal_eq_lowerLevel_dirac`: two-stage DRO and expectation LP
  formulations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2412_17257

variable {K Nx Ny Nd : ℕ}

private theorem continuous_finset_sum_fun {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_const_mul_fun {α : Type*} [TopologicalSpace α]
    (c : ℝ) {f : α → ℝ} (hf : Continuous f) : Continuous (fun a ↦ c * f a) := by
  have h : Continuous ((fun _ : α ↦ c) * f) := continuous_const.mul hf
  simpa only [Pi.mul_def] using h

private theorem continuous_mulVec_coord {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    Continuous (fun v : Fin n → ℝ ↦ (M *ᵥ v) i) := by
  simpa only [Matrix.mulVec, dotProduct] using
    continuous_finset_sum_fun Finset.univ (f := fun j (v : Fin n → ℝ) ↦ M i j * v j)
      fun j _ ↦ continuous_const_mul_fun (M i j) (continuous_apply j)

/-! ### First- and second-stage feasibility sets and column conditions on `H` -/

/-- First-stage feasible set `X(b) = {x ∈ ℝ₊^{Nx} | Gx ≤ b}`. -/
def firstStageSet (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ) : Set (Fin Nx → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ k, (G *ᵥ x) k ≤ b k}

theorem firstStageSet_def (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ) :
    firstStageSet G b = {x | (∀ i, 0 ≤ x i) ∧ ∀ k, (G *ᵥ x) k ≤ b k} := rfl

@[simp, grind =]
theorem mem_firstStageSet_iff {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ} {x : Fin Nx → ℝ} :
    x ∈ firstStageSet G b ↔ (∀ i, 0 ≤ x i) ∧ ∀ k, (G *ᵥ x) k ≤ b k := Iff.rfl

theorem zero_mem_firstStageSet (G : Matrix (Fin K) (Fin Nx) ℝ) {b : Fin K → ℝ}
    (hb : ∀ k, 0 ≤ b k) : (0 : Fin Nx → ℝ) ∈ firstStageSet G b :=
  ⟨fun _ ↦ le_rfl, fun k ↦ by simpa only [Matrix.mulVec_zero, Pi.zero_apply] using hb k⟩

theorem smul_mem_firstStageSet {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {x : Fin Nx → ℝ} (hx : x ∈ firstStageSet G b) {t : ℝ} (ht : 0 ≤ t) :
    t • x ∈ firstStageSet G (t • b) := by
  rw [mem_firstStageSet_iff] at hx ⊢
  refine ⟨fun i ↦ mul_nonneg ht (hx.1 i), fun k ↦ ?_⟩
  rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hx.2 k) ht

theorem convex_firstStageSet (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ) :
    Convex ℝ (firstStageSet G b) := by
  intro x hx y hy a b' ha hb' hab
  rw [mem_firstStageSet_iff] at hx hy ⊢
  refine ⟨fun i ↦ by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb' (hy.1 i)),
    fun k ↦ ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  calc a * (G *ᵥ x) k + b' * (G *ᵥ y) k
      ≤ a * b k + b' * b k :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 k) ha)
          (mul_le_mul_of_nonneg_left (hy.2 k) hb')
    _ = b k := by rw [← add_mul, hab, one_mul]

theorem isClosed_firstStageSet (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ) :
    IsClosed (firstStageSet G b) := by
  have hset : firstStageSet G b =
      (⋂ i : Fin Nx, {x : Fin Nx → ℝ | 0 ≤ x i}) ∩
        ⋂ k : Fin K, {x : Fin Nx → ℝ | (G *ᵥ x) k ≤ b k} := by
    ext x; simp [firstStageSet_def]
  rw [hset]
  exact IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
    (isClosed_iInter fun k ↦ isClosed_le (continuous_mulVec_coord G k) continuous_const)

/-- Second-stage feasible set `{y ∈ ℝ₊^{Ny} | Ay ≤ x, Hy ≤ d}`. -/
def secondStageFeasible (A : Matrix (Fin Nx) (Fin Ny) ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ)
    (x : Fin Nx → ℝ) (d : DemandVec Nd) : Set (Fin Ny → ℝ) :=
  {y | (∀ j, 0 ≤ y j) ∧ (∀ i, (A *ᵥ y) i ≤ x i) ∧ ∀ k, (H *ᵥ y) k ≤ d k}

theorem secondStageFeasible_def (A : Matrix (Fin Nx) (Fin Ny) ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ)
    (x : Fin Nx → ℝ) (d : DemandVec Nd) :
    secondStageFeasible A H x d =
      {y | (∀ j, 0 ≤ y j) ∧ (∀ i, (A *ᵥ y) i ≤ x i) ∧ ∀ k, (H *ᵥ y) k ≤ d k} := rfl

@[simp, grind =]
theorem mem_secondStageFeasible_iff {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {x : Fin Nx → ℝ} {d : DemandVec Nd} {y : Fin Ny → ℝ} :
    y ∈ secondStageFeasible A H x d ↔
      (∀ j, 0 ≤ y j) ∧ (∀ i, (A *ᵥ y) i ≤ x i) ∧ ∀ k, (H *ᵥ y) k ≤ d k := Iff.rfl

theorem zero_mem_secondStageFeasible (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    (H : Matrix (Fin Nd) (Fin Ny) ℝ) {x : Fin Nx → ℝ} (hx : ∀ i, 0 ≤ x i)
    {d : DemandVec Nd} (hd : d ∈ nonnegDemandSet Nd) :
    (0 : Fin Ny → ℝ) ∈ secondStageFeasible A H x d :=
  ⟨fun _ ↦ le_rfl, fun i ↦ by simpa only [Matrix.mulVec_zero, Pi.zero_apply] using hx i,
    fun k ↦ by
      simpa only [Matrix.mulVec_zero, Pi.zero_apply] using (mem_nonnegDemandSet_iff.mp hd) k⟩

theorem isClosed_secondStageFeasible (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    (H : Matrix (Fin Nd) (Fin Ny) ℝ) (x : Fin Nx → ℝ) (d : DemandVec Nd) :
    IsClosed (secondStageFeasible A H x d) := by
  have hset : secondStageFeasible A H x d =
      (⋂ j : Fin Ny, {y : Fin Ny → ℝ | 0 ≤ y j}) ∩
        ((⋂ i : Fin Nx, {y : Fin Ny → ℝ | (A *ᵥ y) i ≤ x i}) ∩
          ⋂ k : Fin Nd, {y : Fin Ny → ℝ | (H *ᵥ y) k ≤ d k}) := by
    ext y; simp [secondStageFeasible_def]
  rw [hset]
  exact IsClosed.inter (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j))
    (IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le (continuous_mulVec_coord A i)
      continuous_const) (isClosed_iInter fun k ↦
      isClosed_le (continuous_mulVec_coord H k) continuous_const))

/-- Every column of `H` contains at least one nonzero entry. -/
def HasNoZeroCol (H : Matrix (Fin Nd) (Fin Ny) ℝ) : Prop := ∀ j, ∃ i, H i j ≠ 0

theorem hasNoZeroCol_def (H : Matrix (Fin Nd) (Fin Ny) ℝ) :
    HasNoZeroCol H = (∀ j, ∃ i, H i j ≠ 0) := rfl

@[simp, grind =]
theorem hasNoZeroCol_iff {H : Matrix (Fin Nd) (Fin Ny) ℝ} :
    HasNoZeroCol H ↔ ∀ j, ∃ i, H i j ≠ 0 := Iff.rfl

/-- Assumption 3(i): every column of `H` contains a unique nonzero entry. -/
def HasUniqueNonzeroPerCol (H : Matrix (Fin Nd) (Fin Ny) ℝ) : Prop := ∀ j, ∃! i, H i j ≠ 0

theorem hasUniqueNonzeroPerCol_def (H : Matrix (Fin Nd) (Fin Ny) ℝ) :
    HasUniqueNonzeroPerCol H = (∀ j, ∃! i, H i j ≠ 0) := rfl

@[simp, grind =]
theorem hasUniqueNonzeroPerCol_iff {H : Matrix (Fin Nd) (Fin Ny) ℝ} :
    HasUniqueNonzeroPerCol H ↔ ∀ j, ∃! i, H i j ≠ 0 := Iff.rfl

namespace HasUniqueNonzeroPerCol

theorem hasNoZeroCol {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : HasUniqueNonzeroPerCol H) :
    HasNoZeroCol H := fun j ↦ let ⟨i, hi, _⟩ := hH j; ⟨i, hi⟩

/-- The unique row index at which column `j` of `H` is nonzero. -/
noncomputable def colIdx {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : HasUniqueNonzeroPerCol H)
    (j : Fin Ny) : Fin Nd := (hH j).choose

theorem colIdx_spec {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : HasUniqueNonzeroPerCol H)
    (j : Fin Ny) : H (hH.colIdx j) j ≠ 0 ∧ ∀ i, H i j ≠ 0 → i = hH.colIdx j :=
  (hH j).choose_spec

theorem colIdx_ne_zero {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : HasUniqueNonzeroPerCol H)
    (j : Fin Ny) : H (hH.colIdx j) j ≠ 0 := (hH.colIdx_spec j).1

theorem eq_colIdx_of_ne_zero {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : HasUniqueNonzeroPerCol H)
    {i : Fin Nd} {j : Fin Ny} (hi : H i j ≠ 0) : i = hH.colIdx j :=
  (hH.colIdx_spec j).2 i hi

theorem apply_ne_colIdx {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : HasUniqueNonzeroPerCol H)
    {i : Fin Nd} {j : Fin Ny} (hi : i ≠ hH.colIdx j) : H i j = 0 :=
  by_contra fun hne ↦ hi (hH.eq_colIdx_of_ne_zero hne)

theorem colVal_pos {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : HasUniqueNonzeroPerCol H)
    (hH_nonneg : ∀ i j, 0 ≤ H i j) (j : Fin Ny) : 0 < H (hH.colIdx j) j :=
  lt_of_le_of_ne (hH_nonneg _ j) (hH.colIdx_ne_zero j).symm

theorem coord_le_of_mulVec_le {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : HasUniqueNonzeroPerCol H)
    (hH_nonneg : ∀ i j, 0 ≤ H i j) {y : Fin Ny → ℝ} {d : Fin Nd → ℝ} (hy : ∀ j, 0 ≤ y j)
    (hHy : ∀ k, (H *ᵥ y) k ≤ d k) (j : Fin Ny) :
    y j ≤ d (hH.colIdx j) / H (hH.colIdx j) j := by
  have hpos := hH.colVal_pos hH_nonneg j
  have hterm : H (hH.colIdx j) j * y j ≤ (H *ᵥ y) (hH.colIdx j) := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hH_nonneg (hH.colIdx j) j') (hy j'))
      (Finset.mem_univ j)
  exact (le_div_iff₀' hpos).mpr (hterm.trans (hHy (hH.colIdx j)))

end HasUniqueNonzeroPerCol

private theorem mul_coord_le_of_mulVec_le {H : Matrix (Fin Nd) (Fin Ny) ℝ}
    (hH : ∀ k j, 0 ≤ H k j) {y : Fin Ny → ℝ} (hy : ∀ j, 0 ≤ y j)
    {k : Fin Nd} {d_k : ℝ} (hHy : (H *ᵥ y) k ≤ d_k) (j : Fin Ny) :
    H k j * y j ≤ d_k := by
  have hterm : H k j * y j ≤ (H *ᵥ y) k := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hH k j') (hy j')) (Finset.mem_univ j)
  exact hterm.trans hHy

theorem isCompact_secondStageFeasible (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k j, 0 ≤ H k j) (hHcol : HasNoZeroCol H)
    (x : Fin Nx → ℝ) (d : DemandVec Nd) : IsCompact (secondStageFeasible A H x d) := by
  let row : Fin Ny → Fin Nd := fun j ↦ (hHcol j).choose
  have hrow_pos : ∀ j, 0 < H (row j) j := fun j ↦
    lt_of_le_of_ne (hH (row j) j) (hHcol j).choose_spec.symm
  let box : Set (Fin Ny → ℝ) := Set.pi Set.univ fun j ↦ Set.Icc 0 (d (row j) / H (row j) j)
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset
    (isClosed_secondStageFeasible A H x d) fun y hy ↦ ?_
  rw [mem_secondStageFeasible_iff] at hy
  intro j _
  exact ⟨hy.1 j, (le_div_iff₀' (hrow_pos j)).mpr
    (mul_coord_le_of_mulVec_le hH hy.1 (hy.2.2 (row j)) j)⟩

theorem secondStageFeasible_nonempty_iff (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k j, 0 ≤ H k j)
    {x : Fin Nx → ℝ} (hx : ∀ i, 0 ≤ x i) {d : DemandVec Nd} :
    (secondStageFeasible A H x d).Nonempty ↔ d ∈ nonnegDemandSet Nd := by
  refine ⟨fun ⟨y, hy⟩ ↦ mem_nonnegDemandSet_iff.mpr fun k ↦ ?_,
    fun hd ↦ ⟨0, zero_mem_secondStageFeasible A H hx hd⟩⟩
  rw [mem_secondStageFeasible_iff] at hy
  have hHy : 0 ≤ (H *ᵥ y) k := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hH k j) (hy.1 j)
  exact hHy.trans (hy.2.2 k)

theorem exists_bound_of_mulVec_le_identity {H : Matrix (Fin Nd) (Fin Ny) ℝ}
    (hH : ∀ k j, 0 ≤ H k j) (hHcol : HasNoZeroCol H) :
    ∃ B ≥ 0, ∀ U : Matrix (Fin Ny) (Fin Nd) ℝ,
      (∀ j k, 0 ≤ U j k) →
      (∀ k k', (H * U) k k' ≤ (1 : Matrix (Fin Nd) (Fin Nd) ℝ) k k') →
      ∀ j, ‖WithLp.toLp 2 (U j)‖ ≤ B := by
  classical
  let row : Fin Ny → Fin Nd := fun j ↦ (hHcol j).choose
  have hrow_pos : ∀ j, 0 < H (row j) j := fun j ↦
    lt_of_le_of_ne (hH (row j) j) (hHcol j).choose_spec.symm
  let B : ℝ := ∑ j : Fin Ny, (H (row j) j)⁻¹
  refine ⟨B, Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (hrow_pos j).le, fun U hU hHU j ↦ ?_⟩
  have hU_entry : ∀ k, U j k ≤ if k = row j then (H (row j) j)⁻¹ else 0 := fun k ↦ by
    have hterm : H (row j) j * U j k ≤ (H * U) (row j) k := by
      rw [Matrix.mul_apply]
      exact Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hH (row j) j') (hU j' k))
        (Finset.mem_univ j)
    have hle := hterm.trans (hHU (row j) k)
    split_ifs with hk
    · subst hk; simp only [Matrix.one_apply_eq] at hle
      rw [← one_div]; exact (le_div_iff₀' (hrow_pos j)).mpr hle
    · simp only [Matrix.one_apply_ne (Ne.symm hk)] at hle
      exact nonpos_of_mul_nonpos_right hle (hrow_pos j)
  have hU_sq : ∑ k : Fin Nd, ‖U j k‖ ^ 2 ≤ (H (row j) j)⁻¹ ^ 2 := by
    have hle_each : ∀ k : Fin Nd,
        ‖U j k‖ ^ 2 ≤ (if k = row j then (H (row j) j)⁻¹ else 0) ^ 2 := fun k ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hU j k)]
      refine sq_le_sq' ?_ (hU_entry k)
      have hite : 0 ≤ if k = row j then (H (row j) j)⁻¹ else 0 := by
        split_ifs
        · exact inv_nonneg.mpr (hrow_pos j).le
        · exact le_rfl
      linarith [hU j k]
    calc ∑ k : Fin Nd, ‖U j k‖ ^ 2
        ≤ ∑ k : Fin Nd, (if k = row j then (H (row j) j)⁻¹ else 0) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hle_each k
      _ = ∑ k : Fin Nd, (if k = row j then (H (row j) j)⁻¹ ^ 2 else 0) :=
          Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
      _ = (H (row j) j)⁻¹ ^ 2 := by simp
  have hnorm_le : ‖WithLp.toLp 2 (U j)‖ ≤ (H (row j) j)⁻¹ := by
    rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (U j)))]
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (inv_nonneg.mpr (hrow_pos j).le))
    rw [EuclideanSpace.norm_sq_eq]; exact hU_sq
  have hterm_le : (H (row j) j)⁻¹ ≤ B :=
    Finset.single_le_sum (fun j' _ ↦ inv_nonneg.mpr (hrow_pos j').le) (Finset.mem_univ j)
  exact hnorm_le.trans hterm_le

/-! ### Second-stage optimal cost `g(x, d)` (Eq. 1) and its regularity -/

/-- Eq. (1): optimal second-stage cost `g(x, d) = inf {-p^T y | y ∈ secondStageFeasible}`. -/
noncomputable def secondStageCost (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    (H : Matrix (Fin Nd) (Fin Ny) ℝ) (x : Fin Nx → ℝ) (d : DemandVec Nd) : ℝ :=
  sInf ((fun y ↦ -(p ⬝ᵥ y)) '' secondStageFeasible A H x d)

theorem secondStageCost_def (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    (H : Matrix (Fin Nd) (Fin Ny) ℝ) (x : Fin Nx → ℝ) (d : DemandVec Nd) :
    secondStageCost p A H x d =
      sInf ((fun y ↦ -(p ⬝ᵥ y)) '' secondStageFeasible A H x d) := rfl

theorem secondStageCost_eq_of_off_nonneg (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k j, 0 ≤ H k j) (x : Fin Nx → ℝ)
    {d : DemandVec Nd} (hd : d ∉ nonnegDemandSet Nd) : secondStageCost p A H x d = 0 := by
  rw [secondStageCost_def]
  have hempty : secondStageFeasible A H x d = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    rw [mem_secondStageFeasible_iff] at hy
    apply hd
    rw [mem_nonnegDemandSet_iff]
    intro k
    have hHy : 0 ≤ (H *ᵥ y) k := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hH k j) (hy.1 j)
    exact hHy.trans (hy.2.2 k)
  rw [hempty, Set.image_empty, Real.sInf_empty]

theorem secondStageCost_nonpos (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    (H : Matrix (Fin Nd) (Fin Ny) ℝ) {x : Fin Nx → ℝ} (hx : ∀ i, 0 ≤ x i)
    {d : DemandVec Nd} (hd : d ∈ nonnegDemandSet Nd) : secondStageCost p A H x d ≤ 0 := by
  rw [secondStageCost_def]
  set S : Set ℝ := (fun y ↦ -(p ⬝ᵥ y)) '' secondStageFeasible A H x d
  by_cases hbdd : BddBelow S
  · exact csInf_le hbdd ⟨0, zero_mem_secondStageFeasible A H hx hd, by simp⟩
  · rw [Real.sInf_of_not_bddBelow hbdd]

private theorem bddBelow_secondStageImage {p : Fin Ny → ℝ} (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k j, 0 ≤ H k j) (hHcol : HasNoZeroCol H)
    (hp : ∀ j, 0 ≤ p j) (x : Fin Nx → ℝ) (d : DemandVec Nd) :
    BddBelow ((fun y ↦ -(p ⬝ᵥ y)) '' secondStageFeasible A H x d) := by
  let row : Fin Ny → Fin Nd := fun j ↦ (hHcol j).choose
  have hrow_pos : ∀ j, 0 < H (row j) j := fun j ↦
    lt_of_le_of_ne (hH (row j) j) (hHcol j).choose_spec.symm
  refine ⟨-(∑ j : Fin Ny, p j * (d (row j) / H (row j) j)), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_secondStageFeasible_iff] at hy
  rw [neg_le_neg_iff, dotProduct]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hp j)
  exact (le_div_iff₀' (hrow_pos j)).mpr (mul_coord_le_of_mulVec_le hH hy.1 (hy.2.2 (row j)) j)

theorem secondStageCost_le_neg_dotProduct {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k j, 0 ≤ H k j) (hHcol : HasNoZeroCol H)
    (hp : ∀ j, 0 ≤ p j) {x : Fin Nx → ℝ} {d : DemandVec Nd} {y : Fin Ny → ℝ}
    (hy : y ∈ secondStageFeasible A H x d) : secondStageCost p A H x d ≤ -(p ⬝ᵥ y) := by
  rw [secondStageCost_def]
  exact csInf_le (bddBelow_secondStageImage A hH hHcol hp x d) ⟨y, hy, rfl⟩

theorem exists_secondStageOpt {p : Fin Ny → ℝ} (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k j, 0 ≤ H k j) (hHcol : HasNoZeroCol H)
    (hp : ∀ j, 0 ≤ p j) {x : Fin Nx → ℝ} (hx : ∀ i, 0 ≤ x i) {d : DemandVec Nd}
    (hd : d ∈ nonnegDemandSet Nd) :
    ∃ y ∈ secondStageFeasible A H x d, -(p ⬝ᵥ y) = secondStageCost p A H x d := by
  have hcpt := isCompact_secondStageFeasible A hH hHcol x d
  have hne : (secondStageFeasible A H x d).Nonempty := ⟨0, zero_mem_secondStageFeasible A H hx hd⟩
  have hcont : Continuous (fun y : Fin Ny → ℝ ↦ -(p ⬝ᵥ y)) := by
    have hdot : Continuous (fun y : Fin Ny → ℝ ↦ p ⬝ᵥ y) := by
      simpa only [dotProduct] using
        continuous_finset_sum_fun Finset.univ (f := fun j (y : Fin Ny → ℝ) ↦ p j * y j)
          fun j _ ↦ continuous_const_mul_fun (p j) (continuous_apply j)
    exact hdot.neg
  obtain ⟨y, hy_mem, hy_min⟩ := hcpt.exists_isMinOn hne hcont.continuousOn
  refine ⟨y, hy_mem, ?_⟩
  rw [secondStageCost_def]
  exact le_antisymm
    (le_csInf (hne.image _) (by rintro _ ⟨y', hy', rfl⟩; exact hy_min hy'))
    (csInf_le (bddBelow_secondStageImage A hH hHcol hp x d) ⟨y, hy_mem, rfl⟩)

theorem secondStageCost_linear_lower_bound (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k j, 0 ≤ H k j) (hHcol : HasNoZeroCol H)
    (hp : ∀ j, 0 ≤ p j) :
    ∃ C ≥ 0, ∀ x : Fin Nx → ℝ, (∀ i, 0 ≤ x i) →
      ∀ d ∈ nonnegDemandSet Nd, -(C * ‖d‖) ≤ secondStageCost p A H x d := by
  let row : Fin Ny → Fin Nd := fun j ↦ (hHcol j).choose
  have hrow_pos : ∀ j, 0 < H (row j) j := fun j ↦
    lt_of_le_of_ne (hH (row j) j) (hHcol j).choose_spec.symm
  let C : ℝ := ∑ j : Fin Ny, p j / H (row j) j
  refine ⟨C, Finset.sum_nonneg fun j _ ↦ div_nonneg (hp j) (hrow_pos j).le, fun x hx d hd ↦ ?_⟩
  obtain ⟨y, hy, hy_eq⟩ := exists_secondStageOpt A hH hHcol hp hx hd
  rw [← hy_eq, neg_le_neg_iff]
  rw [mem_secondStageFeasible_iff] at hy
  have hsum : p ⬝ᵥ y ≤ ∑ j : Fin Ny, (p j / H (row j) j) * ‖d‖ := by
    rw [dotProduct]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hyj : y j ≤ d (row j) / H (row j) j :=
      (le_div_iff₀' (hrow_pos j)).mpr (mul_coord_le_of_mulVec_le hH hy.1 (hy.2.2 (row j)) j)
    have hd_norm : d (row j) ≤ ‖d‖ :=
      (le_abs_self (d (row j))).trans (PiLp.norm_apply_le d (row j))
    calc p j * y j ≤ p j * (‖d‖ / H (row j) j) :=
          mul_le_mul_of_nonneg_left (hyj.trans (div_le_div_of_nonneg_right hd_norm
            (hrow_pos j).le)) (hp j)
      _ = (p j / H (row j) j) * ‖d‖ := by ring
  simpa only [C, Finset.sum_mul] using hsum

theorem convex_nonnegDemandSet (Nd : ℕ) : Convex ℝ (nonnegDemandSet Nd) := by
  intro d₁ hd₁ d₂ hd₂ a b ha hb _
  rw [mem_nonnegDemandSet_iff] at hd₁ hd₂ ⊢
  intro i
  simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    add_nonneg (mul_nonneg ha (hd₁ i)) (mul_nonneg hb (hd₂ i))

theorem convexOn_secondStageCost (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k j, 0 ≤ H k j) (hHcol : HasNoZeroCol H)
    (hp : ∀ j, 0 ≤ p j) {x : Fin Nx → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ConvexOn ℝ (nonnegDemandSet Nd) (secondStageCost p A H x) := by
  refine ⟨convex_nonnegDemandSet Nd, fun d₁ hd₁ d₂ hd₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨y₁, hy₁, hy₁_eq⟩ := exists_secondStageOpt A hH hHcol hp hx hd₁
  obtain ⟨y₂, hy₂, hy₂_eq⟩ := exists_secondStageOpt A hH hHcol hp hx hd₂
  rw [mem_secondStageFeasible_iff] at hy₁ hy₂
  let y : Fin Ny → ℝ := a • y₁ + b • y₂
  have hy_feas : y ∈ secondStageFeasible A H x (a • d₁ + b • d₂) := by
    rw [mem_secondStageFeasible_iff]
    refine ⟨fun j ↦ by
        simpa only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          add_nonneg (mul_nonneg ha (hy₁.1 j)) (mul_nonneg hb (hy₂.1 j)),
      fun i ↦ ?_, fun k ↦ ?_⟩
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      calc a * (A *ᵥ y₁) i + b * (A *ᵥ y₂) i
          ≤ a * x i + b * x i := add_le_add (mul_le_mul_of_nonneg_left (hy₁.2.1 i) ha)
            (mul_le_mul_of_nonneg_left (hy₂.2.1 i) hb)
        _ = x i := by rw [← add_mul, hab, one_mul]
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        add_le_add (mul_le_mul_of_nonneg_left (hy₁.2.2 k) ha)
          (mul_le_mul_of_nonneg_left (hy₂.2.2 k) hb)
  have hle := secondStageCost_le_neg_dotProduct hH hHcol hp hy_feas
  have hlin : -(p ⬝ᵥ y) = a • secondStageCost p A H x d₁ + b • secondStageCost p A H x d₂ := by
    dsimp only [y]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← hy₁_eq, ← hy₂_eq]
    simp only [smul_eq_mul]; ring
  exact hle.trans_eq hlin

theorem measurable_secondStageCost (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k j, 0 ≤ H k j) (hHcol : HasNoZeroCol H)
    (hp : ∀ j, 0 ≤ p j) {x : Fin Nx → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Measurable (secondStageCost p A H x) := by
  let M : Matrix (Fin Nx ⊕ Fin Nd) (Fin Ny) ℝ :=
    Matrix.of fun r j ↦ match r with | .inl i => -A i j | .inr k => -H k j
  let DualSet : Type := {uw : Fin Nx ⊕ Fin Nd → ℝ // LinearProgramming.IsIneqDualFeasible M (-p) uw}
  let row : Fin Ny → Fin Nd := fun j ↦ (hHcol j).choose
  have hrow_pos : ∀ j, 0 < H (row j) j := fun j ↦
    lt_of_le_of_ne (hH (row j) j) (hHcol j).choose_spec.symm
  let w₀ : Fin Nd → ℝ := fun k ↦ ∑ j : Fin Ny, if 0 < H k j then p j / H k j else 0
  have hw₀_nonneg : ∀ k, 0 ≤ w₀ k := fun k ↦ Finset.sum_nonneg fun j _ ↦ by
    split_ifs with hpos
    · exact div_nonneg (hp j) hpos.le
    · exact le_rfl
  let uw₀ : Fin Nx ⊕ Fin Nd → ℝ := Sum.elim 0 w₀
  have huw₀_feas : LinearProgramming.IsIneqDualFeasible M (-p) uw₀ := by
    rw [LinearProgramming.isIneqDualFeasible_iff]
    refine ⟨fun j ↦ ?_, Sum.rec (fun _ ↦ le_rfl) hw₀_nonneg⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [Matrix.transpose_apply, M, Matrix.of_apply, uw₀, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib,
      Pi.neg_apply, neg_le_neg_iff]
    have hsingle : p j / H (row j) j ≤ w₀ (row j) := by
      have hite : (if 0 < H (row j) j then p j / H (row j) j else 0) ≤
          ∑ j' : Fin Ny, (if 0 < H (row j) j' then p j' / H (row j) j' else 0) :=
        Finset.single_le_sum (f := fun j' ↦ if 0 < H (row j) j' then p j' / H (row j) j' else 0)
          (fun j' _ ↦ by
            split_ifs with hpos
            · exact div_nonneg (hp j') hpos.le
            · exact le_rfl)
          (Finset.mem_univ j)
      simpa only [hrow_pos j, ↓reduceIte] using hite
    have hterm : p j ≤ H (row j) j * w₀ (row j) := by
      calc p j = H (row j) j * (p j / H (row j) j) := by field_simp [(hrow_pos j).ne']
        _ ≤ H (row j) j * w₀ (row j) := mul_le_mul_of_nonneg_left hsingle (hrow_pos j).le
    exact hterm.trans (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hH k j) (hw₀_nonneg k))
      (Finset.mem_univ (row j)))
  let φ : DualSet → DemandVec Nd → ℝ := fun uw d ↦
    -(∑ i : Fin Nx, x i * uw.1 (.inl i) + ∑ k : Fin Nd, max 0 (d k) * uw.1 (.inr k))
  have hφ_cont : ∀ uw : DualSet, Continuous (φ uw) := fun uw ↦
    (Continuous.add continuous_const (continuous_finset_sum_fun Finset.univ fun k _ ↦
      (continuous_const.max (EuclideanSpace.proj k).continuous).mul continuous_const)).neg
  have hφ_bdd : ∀ d : DemandVec Nd, BddAbove (Set.range fun uw : DualSet ↦ φ uw d) := fun d ↦ by
    refine ⟨0, Set.forall_mem_range.mpr fun uw ↦ ?_⟩
    have huw := (LinearProgramming.isIneqDualFeasible_iff.mp uw.2).2
    exact neg_nonpos.mpr (add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) (huw (.inl i)))
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (le_max_left 0 _) (huw (.inr k))))
  let dualSup : DemandVec Nd → ℝ := fun d ↦ ⨆ uw : DualSet, φ uw d
  have hmeas_sup : Measurable dualSup :=
    (lowerSemicontinuous_ciSup hφ_bdd fun uw ↦ (hφ_cont uw).lowerSemicontinuous).measurable
  have h_eq : secondStageCost p A H x = Set.indicator (nonnegDemandSet Nd) dualSup := by
    ext d
    by_cases hd : d ∈ nonnegDemandSet Nd
    · rw [Set.indicator_of_mem hd, secondStageCost_def]
      let rhs : Fin Nx ⊕ Fin Nd → ℝ := Sum.elim (-x) (fun k ↦ -(d k))
      have hfeas_iff : ∀ y : Fin Ny → ℝ,
          LinearProgramming.IsIneqPrimalFeasible M rhs y ↔ y ∈ secondStageFeasible A H x d := by
        intro y
        rw [LinearProgramming.isIneqPrimalFeasible_iff, mem_secondStageFeasible_iff, Sum.forall]
        refine ⟨fun ⟨⟨hx', hd'⟩, hy0⟩ ↦ ⟨hy0, fun i ↦ ?_, fun k ↦ ?_⟩,
          fun ⟨hy0, hAx, hHd⟩ ↦ ⟨⟨fun i ↦ ?_, fun k ↦ ?_⟩, hy0⟩⟩
        · simpa only [rhs, Sum.elim_inl, M, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
            Finset.sum_neg_distrib, Pi.neg_apply, neg_le_neg_iff] using hx' i
        · simpa only [rhs, Sum.elim_inr, M, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
            Finset.sum_neg_distrib, neg_le_neg_iff] using hd' k
        · simpa only [rhs, Sum.elim_inl, M, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
            Finset.sum_neg_distrib, Pi.neg_apply, neg_le_neg_iff] using hAx i
        · simpa only [rhs, Sum.elim_inr, M, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
            Finset.sum_neg_distrib, neg_le_neg_iff] using hHd k
      have hduality := LinearProgramming.sInf_ineqPrimalObj_eq_sSup_ineqDualObj_of_feasible
        ⟨0, (hfeas_iff 0).mpr (zero_mem_secondStageFeasible A H hx hd)⟩ ⟨uw₀, huw₀_feas⟩
      have hprimal_eq : ((fun y ↦ -(p ⬝ᵥ y)) '' secondStageFeasible A H x d) =
          (((-p) ⬝ᵥ ·) '' {y : Fin Ny → ℝ | LinearProgramming.IsIneqPrimalFeasible M rhs y}) := by
        ext r; simp only [Set.mem_image, hfeas_iff, neg_dotProduct, Set.mem_ofPred_eq]
      have hdual_eq : ((rhs ⬝ᵥ ·) '' {uw : Fin Nx ⊕ Fin Nd → ℝ |
          LinearProgramming.IsIneqDualFeasible M (-p) uw}) =
          Set.range (fun uw : DualSet ↦ φ uw d) := by
        have hdot_phi : ∀ uw : Fin Nx ⊕ Fin Nd → ℝ, rhs ⬝ᵥ uw =
            -(∑ i : Fin Nx, x i * uw (.inl i) + ∑ k : Fin Nd, max 0 (d k) * uw (.inr k)) := by
          intro uw
          have hd_nonneg := mem_nonnegDemandSet_iff.mp hd
          simp only [rhs, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul,
            Finset.sum_neg_distrib, Pi.neg_apply]
          have hmax : ∑ k : Fin Nd, max 0 (d k) * uw (.inr k) = ∑ k : Fin Nd, d k * uw (.inr k) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [max_eq_right (hd_nonneg k)]
          rw [hmax]; ring
        ext r
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
        exact ⟨fun ⟨uw, huw, hEq⟩ ↦ ⟨⟨uw, huw⟩, (hdot_phi uw).symm.trans hEq⟩,
          fun ⟨⟨uw, huw⟩, hEq⟩ ↦ ⟨uw, huw, (hdot_phi uw).trans hEq⟩⟩
      rw [hprimal_eq, hduality, hdual_eq]; rfl
    · rw [Set.indicator_of_notMem hd, secondStageCost_eq_of_off_nonneg p A hH x hd]
  rw [h_eq]; exact hmeas_sup.indicator (measurableSet_nonnegDemandSet Nd)

theorem memLp_secondStageCost (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k j, 0 ≤ H k j) (hHcol : HasNoZeroCol H)
    (hp : ∀ j, 0 ≤ p j) {x : Fin Nx → ℝ} (hx : ∀ i, 0 ≤ x i)
    {P : Measure (DemandVec Nd)} (hP : IsFiniteSecondMomentProb P)
    (hP_supp : P (nonnegDemandSet Nd)ᶜ = 0) :
    MemLp (secondStageCost p A H x) 2 P := by
  have hmeas := measurable_secondStageCost p A hH hHcol hp hx
  obtain ⟨C, _, hC⟩ := secondStageCost_linear_lower_bound p A hH hHcol hp
  have hae : ∀ᵐ d ∂P, d ∈ nonnegDemandSet Nd := ae_iff.mpr hP_supp
  refine hP.memLp_id.of_le_mul (c := C) hmeas.aestronglyMeasurable ?_
  filter_upwards [hae] with d hd
  have hlo : -(C * ‖d‖) ≤ secondStageCost p A H x d := hC x hx d hd
  have hhi : secondStageCost p A H x d ≤ 0 := secondStageCost_nonpos p A H hx hd
  rw [Real.norm_eq_abs, abs_of_nonpos hhi]
  simpa only [id_eq] using neg_le.mp hlo

/-! ### Truncated linear decision rules (TLDR) and regularity -/

/-- Truncated linear decision rule (TLDR) `y(d) = min(v, Ud)`. -/
def tldrPolicy (v : Fin Ny → ℝ) (U : Matrix (Fin Ny) (Fin Nd) ℝ)
    (d : DemandVec Nd) : Fin Ny → ℝ :=
  fun j ↦ min (v j) ((U *ᵥ d) j)

theorem tldrPolicy_def (v : Fin Ny → ℝ) (U : Matrix (Fin Ny) (Fin Nd) ℝ) (d : DemandVec Nd) :
    tldrPolicy v U d = fun j ↦ min (v j) ((U *ᵥ d) j) := rfl

@[simp, grind =]
theorem tldrPolicy_apply (v : Fin Ny → ℝ) (U : Matrix (Fin Ny) (Fin Nd) ℝ)
    (d : DemandVec Nd) (j : Fin Ny) : tldrPolicy v U d j = min (v j) ((U *ᵥ d) j) := rfl

theorem tldrPolicy_nonneg {v : Fin Ny → ℝ} (hv : ∀ j, 0 ≤ v j)
    {U : Matrix (Fin Ny) (Fin Nd) ℝ} (hU : ∀ j k, 0 ≤ U j k) {d : DemandVec Nd}
    (hd : d ∈ nonnegDemandSet Nd) (j : Fin Ny) : 0 ≤ tldrPolicy v U d j := by
  rw [tldrPolicy_apply]
  refine le_min (hv j) ?_
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hU j k) ((mem_nonnegDemandSet_iff.mp hd) k)

theorem tldrPolicy_le_threshold (v : Fin Ny → ℝ) (U : Matrix (Fin Ny) (Fin Nd) ℝ)
    (d : DemandVec Nd) (j : Fin Ny) : tldrPolicy v U d j ≤ v j := min_le_left _ _

theorem tldrPolicy_le_mulVec (v : Fin Ny → ℝ) (U : Matrix (Fin Ny) (Fin Nd) ℝ)
    (d : DemandVec Nd) (j : Fin Ny) : tldrPolicy v U d j ≤ (U *ᵥ d) j := min_le_right _ _

/-- Feasibility predicate for TLDR parameters `(v, U)` under first-stage decision `x`. -/
def tldrFeasible (A : Matrix (Fin Nx) (Fin Ny) ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ)
    (x : Fin Nx → ℝ) (v : Fin Ny → ℝ) (U : Matrix (Fin Ny) (Fin Nd) ℝ) : Prop :=
  (∀ j, 0 ≤ v j) ∧ (∀ j k, 0 ≤ U j k) ∧ (∀ i, (A *ᵥ v) i ≤ x i) ∧
    ∀ k k', (H * U) k k' ≤ (1 : Matrix (Fin Nd) (Fin Nd) ℝ) k k'

theorem tldrFeasible_def (A : Matrix (Fin Nx) (Fin Ny) ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ)
    (x : Fin Nx → ℝ) (v : Fin Ny → ℝ) (U : Matrix (Fin Ny) (Fin Nd) ℝ) :
    tldrFeasible A H x v U = ((∀ j, 0 ≤ v j) ∧ (∀ j k, 0 ≤ U j k) ∧ (∀ i, (A *ᵥ v) i ≤ x i) ∧
      ∀ k k', (H * U) k k' ≤ (1 : Matrix (Fin Nd) (Fin Nd) ℝ) k k') := rfl

@[simp, grind =]
theorem tldrFeasible_iff {A : Matrix (Fin Nx) (Fin Ny) ℝ} {H : Matrix (Fin Nd) (Fin Ny) ℝ}
    {x : Fin Nx → ℝ} {v : Fin Ny → ℝ} {U : Matrix (Fin Ny) (Fin Nd) ℝ} :
    tldrFeasible A H x v U ↔ (∀ j, 0 ≤ v j) ∧ (∀ j k, 0 ≤ U j k) ∧ (∀ i, (A *ᵥ v) i ≤ x i) ∧
      ∀ k k', (H * U) k k' ≤ (1 : Matrix (Fin Nd) (Fin Nd) ℝ) k k' := Iff.rfl

namespace tldrFeasible
variable {A : Matrix (Fin Nx) (Fin Ny) ℝ} {H : Matrix (Fin Nd) (Fin Ny) ℝ}
  {x : Fin Nx → ℝ} {v : Fin Ny → ℝ} {U : Matrix (Fin Ny) (Fin Nd) ℝ}

theorem v_nonneg (h : tldrFeasible A H x v U) (j : Fin Ny) : 0 ≤ v j := h.1 j
theorem U_nonneg (h : tldrFeasible A H x v U) (j : Fin Ny) (k : Fin Nd) : 0 ≤ U j k := h.2.1 j k
theorem mulVec_v_le (h : tldrFeasible A H x v U) (i : Fin Nx) : (A *ᵥ v) i ≤ x i := h.2.2.1 i
theorem H_mul_U_le (h : tldrFeasible A H x v U) (k k' : Fin Nd) :
    (H * U) k k' ≤ (1 : Matrix (Fin Nd) (Fin Nd) ℝ) k k' := h.2.2.2 k k'

end tldrFeasible

theorem zero_tldrFeasible (A : Matrix (Fin Nx) (Fin Ny) ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ)
    {x : Fin Nx → ℝ} (hx : ∀ i, 0 ≤ x i) : tldrFeasible A H x 0 0 := by
  rw [tldrFeasible_iff]
  refine ⟨fun _ ↦ le_rfl, fun _ _ ↦ le_rfl,
    fun i ↦ by simpa only [Matrix.mulVec_zero, Pi.zero_apply] using hx i, fun k k' ↦ ?_⟩
  simp only [Matrix.mul_zero, Matrix.zero_apply]
  by_cases hkk : k = k'
  · subst hkk; simp
  · simp [Matrix.one_apply_ne hkk]

theorem tldrPolicy_mem_secondStageFeasible {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k j, 0 ≤ H k j)
    {x : Fin Nx → ℝ} {v : Fin Ny → ℝ} {U : Matrix (Fin Ny) (Fin Nd) ℝ}
    (htldr : tldrFeasible A H x v U) {d : DemandVec Nd} (hd : d ∈ nonnegDemandSet Nd) :
    tldrPolicy v U d ∈ secondStageFeasible A H x d := by
  rw [mem_secondStageFeasible_iff]
  refine ⟨tldrPolicy_nonneg htldr.v_nonneg htldr.U_nonneg hd, fun i ↦ ?_, fun k ↦ ?_⟩
  · have hAy : (A *ᵥ tldrPolicy v U d) i ≤ (A *ᵥ v) i := by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (tldrPolicy_le_threshold v U d j) (hA i j)
    exact hAy.trans (htldr.mulVec_v_le i)
  · have hHy : (H *ᵥ tldrPolicy v U d) k ≤ (H *ᵥ (U *ᵥ d)) k := by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (tldrPolicy_le_mulVec v U d j) (hH k j)
    have hHUd : (H *ᵥ (U *ᵥ d)) k ≤ d k := by
      rw [Matrix.mulVec_mulVec]
      have hd_nonneg := mem_nonnegDemandSet_iff.mp hd
      have hmul : ((H * U) *ᵥ d) k ≤ ((1 : Matrix (Fin Nd) (Fin Nd) ℝ) *ᵥ d) k := by
        rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
        exact Finset.sum_le_sum fun k' _ ↦
          mul_le_mul_of_nonneg_right (htldr.H_mul_U_le k k') (hd_nonneg k')
      simpa only [Matrix.one_mulVec] using hmul
    exact hHy.trans hHUd

theorem continuous_neg_dotProduct_tldrPolicy (p : Fin Ny → ℝ) (v : Fin Ny → ℝ)
    (U : Matrix (Fin Ny) (Fin Nd) ℝ) :
    Continuous (fun d : DemandVec Nd ↦ -(p ⬝ᵥ tldrPolicy v U d)) := by
  have hmul : ∀ j : Fin Ny, Continuous (fun d : DemandVec Nd ↦ (U *ᵥ d) j) := fun j ↦ by
    simpa only [Matrix.mulVec, dotProduct] using
      continuous_finset_sum_fun Finset.univ (f := fun k (d : DemandVec Nd) ↦ U j k * d k)
        fun k _ ↦ continuous_const_mul_fun (U j k) (EuclideanSpace.proj k).continuous
  have htldr : ∀ j : Fin Ny, Continuous (fun d : DemandVec Nd ↦ tldrPolicy v U d j) := fun j ↦
    continuous_const.min (hmul j)
  have hdot : Continuous (fun d : DemandVec Nd ↦ p ⬝ᵥ tldrPolicy v U d) := by
    simpa only [dotProduct] using
      continuous_finset_sum_fun Finset.univ
        (f := fun j (d : DemandVec Nd) ↦ p j * tldrPolicy v U d j)
        fun j _ ↦ continuous_const_mul_fun (p j) (htldr j)
  exact hdot.neg

theorem measurable_neg_dotProduct_tldrPolicy (p : Fin Ny → ℝ) (v : Fin Ny → ℝ)
    (U : Matrix (Fin Ny) (Fin Nd) ℝ) :
    Measurable (fun d : DemandVec Nd ↦ -(p ⬝ᵥ tldrPolicy v U d)) :=
  (continuous_neg_dotProduct_tldrPolicy p v U).measurable

theorem memLp_neg_dotProduct_tldrPolicy (p : Fin Ny → ℝ) (v : Fin Ny → ℝ)
    (U : Matrix (Fin Ny) (Fin Nd) ℝ) {P : Measure (DemandVec Nd)}
    (hP : IsFiniteSecondMomentProb P) :
    MemLp (fun d : DemandVec Nd ↦ -(p ⬝ᵥ tldrPolicy v U d)) 2 P := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let C₁ : ℝ := ∑ j : Fin Ny, |p j| * |v j|
  let C₂ : ℝ := ∑ j : Fin Ny, |p j| * ∑ k : Fin Nd, |U j k|
  have hmeas := measurable_neg_dotProduct_tldrPolicy p v U
  have hdom_lp : MemLp (fun d : DemandVec Nd ↦ C₁ + C₂ * ‖d‖) 2 P :=
    (memLp_const C₁).add ((hP.memLp_id.norm).const_mul C₂)
  refine hdom_lp.mono' hmeas.aestronglyMeasurable (.of_forall fun d ↦ ?_)
  rw [Real.norm_eq_abs, abs_neg, dotProduct]
  calc |∑ j : Fin Ny, p j * tldrPolicy v U d j|
      ≤ ∑ j : Fin Ny, |p j * tldrPolicy v U d j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin Ny, |p j| * |min (v j) ((U *ᵥ d) j)| := by simp only [abs_mul, tldrPolicy_apply]
    _ ≤ ∑ j : Fin Ny, |p j| * (|v j| + |(U *ᵥ d) j|) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rcases le_total (v j) ((U *ᵥ d) j) with h | h
        · rw [min_eq_left h]; exact le_add_of_nonneg_right (abs_nonneg _)
        · rw [min_eq_right h]; exact le_add_of_nonneg_left (abs_nonneg _)
    _ ≤ ∑ j : Fin Ny, |p j| * (|v j| + (∑ k : Fin Nd, |U j k|) * ‖d‖) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine add_le_add le_rfl ?_
        rw [Matrix.mulVec, dotProduct]
        calc |∑ k : Fin Nd, U j k * d k|
            ≤ ∑ k : Fin Nd, |U j k * d k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin Nd, |U j k| * ‖d‖ := Finset.sum_le_sum fun k _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le d k) (abs_nonneg _)
          _ = (∑ k : Fin Nd, |U j k|) * ‖d‖ := by rw [Finset.sum_mul]
    _ = C₁ + C₂ * ‖d‖ := by
        simp only [C₁, C₂, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]

theorem memLp_neg_dotProduct_tldrPolicy_of_nonneg (p : Fin Ny → ℝ) {v : Fin Ny → ℝ}
    (hv : ∀ j, 0 ≤ v j) {U : Matrix (Fin Ny) (Fin Nd) ℝ} (hU : ∀ j k, 0 ≤ U j k)
    {P : Measure (DemandVec Nd)} [IsProbabilityMeasure P]
    (hP_supp : P (nonnegDemandSet Nd)ᶜ = 0) :
    MemLp (fun d : DemandVec Nd ↦ -(p ⬝ᵥ tldrPolicy v U d)) 2 P := by
  let M : ℝ := ∑ j : Fin Ny, |p j| * v j
  have hae : ∀ᵐ d ∂P, d ∈ nonnegDemandSet Nd := ae_iff.mpr hP_supp
  refine MemLp.of_bound (measurable_neg_dotProduct_tldrPolicy p v U).aestronglyMeasurable M ?_
  filter_upwards [hae] with d hd
  rw [Real.norm_eq_abs, abs_neg, dotProduct]
  calc |∑ j : Fin Ny, p j * tldrPolicy v U d j|
      ≤ ∑ j : Fin Ny, |p j * tldrPolicy v U d j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin Ny, |p j| * tldrPolicy v U d j := Finset.sum_congr rfl fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (tldrPolicy_nonneg hv hU hd j)]
    _ ≤ M := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (tldrPolicy_le_threshold v U d j) (abs_nonneg _)

/-! ### DRO objective, OPT, lower-level problem, expectation LP, and Assumption 3 -/

/-- Eq. (2): distributionally robust two-stage objective `Obj(x, b, θ)`. -/
noncomputable def droObj (c : Fin Nx → ℝ) (p : Fin Ny → ℝ)
    (A : Matrix (Fin Nx) (Fin Ny) ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ)
    (ρ : RiskFamily Nd) (amb : Set (Measure (DemandVec Nd))) (x : Fin Nx → ℝ) : ℝ :=
  c ⬝ᵥ x + sSup ((fun P ↦ ρ P (secondStageCost p A H x)) '' amb)

theorem droObj_def (c : Fin Nx → ℝ) (p : Fin Ny → ℝ)
    (A : Matrix (Fin Nx) (Fin Ny) ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ)
    (ρ : RiskFamily Nd) (amb : Set (Measure (DemandVec Nd))) (x : Fin Nx → ℝ) :
    droObj c p A H ρ amb x =
      c ⬝ᵥ x + sSup ((fun P ↦ ρ P (secondStageCost p A H x)) '' amb) := rfl

theorem bddAbove_droObj_riskSet (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k j, 0 ≤ H k j) (hHcol : HasNoZeroCol H)
    (hp : ∀ j, 0 ≤ p j) {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {amb : Set (Measure (DemandVec Nd))}
    (hamb : ∀ P ∈ amb, IsFiniteSecondMomentProb P ∧ P (nonnegDemandSet Nd)ᶜ = 0)
    {x : Fin Nx → ℝ} (hx : ∀ i, 0 ≤ x i) :
    BddAbove ((fun P ↦ ρ P (secondStageCost p A H x)) '' amb) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨P, hP_mem, rfl⟩
  obtain ⟨hP, hP_supp⟩ := hamb P hP_mem
  have hae : ∀ᵐ d ∂P, d ∈ nonnegDemandSet Nd := ae_iff.mpr hP_supp
  have hle : secondStageCost p A H x ≤ᵐ[P] 0 := by
    filter_upwards [hae] with d hd; exact secondStageCost_nonpos p A H hx hd
  exact (rho_mono_ae hρ hP (measurable_secondStageCost p A hH hHcol hp hx)
    (memLp_secondStageCost p A hH hHcol hp hx hP hP_supp) measurable_zero MemLp.zero hle).trans_eq
    (rho_zero hρ hP)

theorem droObj_le_of_upper (c : Fin Nx → ℝ) (p : Fin Ny → ℝ)
    (A : Matrix (Fin Nx) (Fin Ny) ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ)
    (ρ : RiskFamily Nd) {amb : Set (Measure (DemandVec Nd))} (hamb : amb.Nonempty)
    (x : Fin Nx → ℝ) {B : ℝ} (hB : ∀ P ∈ amb, ρ P (secondStageCost p A H x) ≤ B) :
    droObj c p A H ρ amb x ≤ c ⬝ᵥ x + B := by
  rw [droObj_def]
  refine add_le_add le_rfl (csSup_le (hamb.image _) ?_)
  rintro _ ⟨P, hP, rfl⟩; exact hB P hP

theorem le_droObj_of_mem (c : Fin Nx → ℝ) (p : Fin Ny → ℝ)
    (A : Matrix (Fin Nx) (Fin Ny) ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ)
    (ρ : RiskFamily Nd) {amb : Set (Measure (DemandVec Nd))} {x : Fin Nx → ℝ}
    (hbdd : BddAbove ((fun P ↦ ρ P (secondStageCost p A H x)) '' amb))
    {P : Measure (DemandVec Nd)} (hP : P ∈ amb) :
    c ⬝ᵥ x + ρ P (secondStageCost p A H x) ≤ droObj c p A H ρ amb x := by
  rw [droObj_def]
  exact add_le_add le_rfl (le_csSup hbdd ⟨P, hP, rfl⟩)

/-- Eq. (3): optimal value of the two-stage DRO problem `OPT(b, θ)`. -/
noncomputable def droOpt (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (c : Fin Nx → ℝ) (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    (H : Matrix (Fin Nd) (Fin Ny) ℝ) (ρ : RiskFamily Nd)
    (amb : Set (Measure (DemandVec Nd))) : ℝ :=
  sInf ((droObj c p A H ρ amb) '' firstStageSet G b)

theorem droOpt_def (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (c : Fin Nx → ℝ) (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    (H : Matrix (Fin Nd) (Fin Ny) ℝ) (ρ : RiskFamily Nd)
    (amb : Set (Measure (DemandVec Nd))) :
    droOpt G b c p A H ρ amb = sInf ((droObj c p A H ρ amb) '' firstStageSet G b) := rfl

theorem droOpt_le_droObj {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    (c : Fin Nx → ℝ) (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    (H : Matrix (Fin Nd) (Fin Ny) ℝ) (ρ : RiskFamily Nd) (amb : Set (Measure (DemandVec Nd)))
    (hbdd : BddBelow ((droObj c p A H ρ amb) '' firstStageSet G b))
    {x : Fin Nx → ℝ} (hx : x ∈ firstStageSet G b) :
    droOpt G b c p A H ρ amb ≤ droObj c p A H ρ amb x := by
  rw [droOpt_def]; exact csInf_le hbdd ⟨x, hx, rfl⟩

theorem le_droOpt_of_forall {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    (c : Fin Nx → ℝ) (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    (H : Matrix (Fin Nd) (Fin Ny) ℝ) (ρ : RiskFamily Nd) (amb : Set (Measure (DemandVec Nd)))
    (hX : (firstStageSet G b).Nonempty) {B : ℝ}
    (hB : ∀ x ∈ firstStageSet G b, B ≤ droObj c p A H ρ amb x) :
    B ≤ droOpt G b c p A H ρ amb := by
  rw [droOpt_def]
  refine le_csInf (hX.image _) ?_
  rintro _ ⟨x, hx, rfl⟩; exact hB x hx

/-- Lower-level objective `c^T x + ρ_P(g(x, d))` for a communicated distribution `P`. -/
noncomputable def lowerLevelObj (c : Fin Nx → ℝ) (p : Fin Ny → ℝ)
    (A : Matrix (Fin Nx) (Fin Ny) ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ)
    (ρ : RiskFamily Nd) (P : Measure (DemandVec Nd)) (x : Fin Nx → ℝ) : ℝ :=
  c ⬝ᵥ x + ρ P (secondStageCost p A H x)

theorem lowerLevelObj_def (c : Fin Nx → ℝ) (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    (H : Matrix (Fin Nd) (Fin Ny) ℝ) (ρ : RiskFamily Nd) (P : Measure (DemandVec Nd))
    (x : Fin Nx → ℝ) : lowerLevelObj c p A H ρ P x = c ⬝ᵥ x + ρ P (secondStageCost p A H x) := rfl

/-- Optimality predicate for the lower-level problem `argmin_{x ∈ X(b)} lowerLevelObj`. -/
def IsLowerLevelMin (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ) (c : Fin Nx → ℝ)
    (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ)
    (ρ : RiskFamily Nd) (P : Measure (DemandVec Nd)) (x : Fin Nx → ℝ) : Prop :=
  x ∈ firstStageSet G b ∧
    ∀ x' ∈ firstStageSet G b, lowerLevelObj c p A H ρ P x ≤ lowerLevelObj c p A H ρ P x'

theorem isLowerLevelMin_def (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ) (c : Fin Nx → ℝ)
    (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ)
    (ρ : RiskFamily Nd) (P : Measure (DemandVec Nd)) (x : Fin Nx → ℝ) :
    IsLowerLevelMin G b c p A H ρ P x = (x ∈ firstStageSet G b ∧
      ∀ x' ∈ firstStageSet G b,
        lowerLevelObj c p A H ρ P x ≤ lowerLevelObj c p A H ρ P x') := rfl

@[simp, grind =]
theorem isLowerLevelMin_iff {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ} {c : Fin Nx → ℝ}
    {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ} {H : Matrix (Fin Nd) (Fin Ny) ℝ}
    {ρ : RiskFamily Nd} {P : Measure (DemandVec Nd)} {x : Fin Nx → ℝ} :
    IsLowerLevelMin G b c p A H ρ P x ↔ x ∈ firstStageSet G b ∧
      ∀ x' ∈ firstStageSet G b,
        lowerLevelObj c p A H ρ P x ≤ lowerLevelObj c p A H ρ P x' := Iff.rfl

namespace IsLowerLevelMin
variable {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ} {c : Fin Nx → ℝ} {p : Fin Ny → ℝ}
  {A : Matrix (Fin Nx) (Fin Ny) ℝ} {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd}
  {P : Measure (DemandVec Nd)} {x : Fin Nx → ℝ}

theorem mem_firstStageSet (hx : IsLowerLevelMin G b c p A H ρ P x) :
    x ∈ firstStageSet G b := hx.1

theorem le_obj (hx : IsLowerLevelMin G b c p A H ρ P x) {x' : Fin Nx → ℝ}
    (hx' : x' ∈ firstStageSet G b) :
    lowerLevelObj c p A H ρ P x ≤ lowerLevelObj c p A H ρ P x' := hx.2 x' hx'

end IsLowerLevelMin

/-- Feasible set for the expectation linear program `V₀(b, θ)` (Eq. 11). -/
def expectationLPFeasible (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (A : Matrix (Fin Nx) (Fin Ny) ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ)
    (mu : DemandVec Nd) : Set ((Fin Nx → ℝ) × (Fin Ny → ℝ)) :=
  {xy | xy.1 ∈ firstStageSet G b ∧ (∀ j, 0 ≤ xy.2 j) ∧
    (∀ i, (A *ᵥ xy.2) i ≤ xy.1 i) ∧ ∀ k, (H *ᵥ xy.2) k ≤ mu k}

theorem expectationLPFeasible_def (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (A : Matrix (Fin Nx) (Fin Ny) ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ) (mu : DemandVec Nd) :
    expectationLPFeasible G b A H mu =
      {xy | xy.1 ∈ firstStageSet G b ∧ (∀ j, 0 ≤ xy.2 j) ∧
        (∀ i, (A *ᵥ xy.2) i ≤ xy.1 i) ∧ ∀ k, (H *ᵥ xy.2) k ≤ mu k} := rfl

@[simp, grind =]
theorem mem_expectationLPFeasible_iff {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {A : Matrix (Fin Nx) (Fin Ny) ℝ} {H : Matrix (Fin Nd) (Fin Ny) ℝ} {mu : DemandVec Nd}
    {xy : (Fin Nx → ℝ) × (Fin Ny → ℝ)} :
    xy ∈ expectationLPFeasible G b A H mu ↔
      xy.1 ∈ firstStageSet G b ∧ (∀ j, 0 ≤ xy.2 j) ∧
        (∀ i, (A *ᵥ xy.2) i ≤ xy.1 i) ∧ ∀ k, (H *ᵥ xy.2) k ≤ mu k := Iff.rfl

theorem mem_expectationLPFeasible_iff_secondStage {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {A : Matrix (Fin Nx) (Fin Ny) ℝ} {H : Matrix (Fin Nd) (Fin Ny) ℝ} {mu : DemandVec Nd}
    {xy : (Fin Nx → ℝ) × (Fin Ny → ℝ)} :
    xy ∈ expectationLPFeasible G b A H mu ↔
      xy.1 ∈ firstStageSet G b ∧ xy.2 ∈ secondStageFeasible A H xy.1 mu := Iff.rfl

/-- Eq. (11): optimal value `V₀(b, θ)` of the expectation LP. -/
noncomputable def expectationLPVal (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (c : Fin Nx → ℝ) (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    (H : Matrix (Fin Nd) (Fin Ny) ℝ) (mu : DemandVec Nd) : ℝ :=
  sInf ((fun xy : (Fin Nx → ℝ) × (Fin Ny → ℝ) ↦ c ⬝ᵥ xy.1 - p ⬝ᵥ xy.2) ''
    expectationLPFeasible G b A H mu)

theorem expectationLPVal_def (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ) (c : Fin Nx → ℝ)
    (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ)
    (mu : DemandVec Nd) :
    expectationLPVal G b c p A H mu =
      sInf ((fun xy : (Fin Nx → ℝ) × (Fin Ny → ℝ) ↦ c ⬝ᵥ xy.1 - p ⬝ᵥ xy.2) ''
        expectationLPFeasible G b A H mu) := rfl

/-- Optimality predicate for the expectation LP `V₀(b, θ)`. -/
def IsExpectationLPMin (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ) (c : Fin Nx → ℝ)
    (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ)
    (mu : DemandVec Nd) (xy : (Fin Nx → ℝ) × (Fin Ny → ℝ)) : Prop :=
  xy ∈ expectationLPFeasible G b A H mu ∧
    ∀ xy' ∈ expectationLPFeasible G b A H mu,
      c ⬝ᵥ xy.1 - p ⬝ᵥ xy.2 ≤ c ⬝ᵥ xy'.1 - p ⬝ᵥ xy'.2

theorem isExpectationLPMin_def (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ) (c : Fin Nx → ℝ)
    (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ)
    (mu : DemandVec Nd) (xy : (Fin Nx → ℝ) × (Fin Ny → ℝ)) :
    IsExpectationLPMin G b c p A H mu xy = (xy ∈ expectationLPFeasible G b A H mu ∧
      ∀ xy' ∈ expectationLPFeasible G b A H mu,
        c ⬝ᵥ xy.1 - p ⬝ᵥ xy.2 ≤ c ⬝ᵥ xy'.1 - p ⬝ᵥ xy'.2) := rfl

@[simp, grind =]
theorem isExpectationLPMin_iff {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ} {c : Fin Nx → ℝ}
    {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ} {H : Matrix (Fin Nd) (Fin Ny) ℝ}
    {mu : DemandVec Nd} {xy : (Fin Nx → ℝ) × (Fin Ny → ℝ)} :
    IsExpectationLPMin G b c p A H mu xy ↔ xy ∈ expectationLPFeasible G b A H mu ∧
      ∀ xy' ∈ expectationLPFeasible G b A H mu,
        c ⬝ᵥ xy.1 - p ⬝ᵥ xy.2 ≤ c ⬝ᵥ xy'.1 - p ⬝ᵥ xy'.2 := Iff.rfl

namespace IsExpectationLPMin
variable {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ} {c : Fin Nx → ℝ} {p : Fin Ny → ℝ}
  {A : Matrix (Fin Nx) (Fin Ny) ℝ} {H : Matrix (Fin Nd) (Fin Ny) ℝ} {mu : DemandVec Nd}
  {xy : (Fin Nx → ℝ) × (Fin Ny → ℝ)}

theorem mem_feasible (hxy : IsExpectationLPMin G b c p A H mu xy) :
    xy ∈ expectationLPFeasible G b A H mu := hxy.1

theorem le_obj (hxy : IsExpectationLPMin G b c p A H mu xy)
    {xy' : (Fin Nx → ℝ) × (Fin Ny → ℝ)} (hxy' : xy' ∈ expectationLPFeasible G b A H mu) :
    c ⬝ᵥ xy.1 - p ⬝ᵥ xy.2 ≤ c ⬝ᵥ xy'.1 - p ⬝ᵥ xy'.2 := hxy.2 xy' hxy'

theorem obj_eq_val (hxy : IsExpectationLPMin G b c p A H mu xy) :
    c ⬝ᵥ xy.1 - p ⬝ᵥ xy.2 = expectationLPVal G b c p A H mu := by
  rw [expectationLPVal_def]
  exact (show IsLeast ((fun xy' : (Fin Nx → ℝ) × (Fin Ny → ℝ) ↦ c ⬝ᵥ xy'.1 - p ⬝ᵥ xy'.2) ''
      expectationLPFeasible G b A H mu) (c ⬝ᵥ xy.1 - p ⬝ᵥ xy.2) from
    ⟨⟨xy, hxy.mem_feasible, rfl⟩, by
      rintro _ ⟨xy', hxy', rfl⟩; exact hxy.le_obj hxy'⟩).csInf_eq.symm

end IsExpectationLPMin

theorem expectationLPVal_le {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ} {c : Fin Nx → ℝ}
    {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ} {H : Matrix (Fin Nd) (Fin Ny) ℝ}
    {mu : DemandVec Nd}
    (hbdd : BddBelow ((fun xy : (Fin Nx → ℝ) × (Fin Ny → ℝ) ↦ c ⬝ᵥ xy.1 - p ⬝ᵥ xy.2) ''
      expectationLPFeasible G b A H mu))
    {xy : (Fin Nx → ℝ) × (Fin Ny → ℝ)} (hxy : xy ∈ expectationLPFeasible G b A H mu) :
    expectationLPVal G b c p A H mu ≤ c ⬝ᵥ xy.1 - p ⬝ᵥ xy.2 := by
  rw [expectationLPVal_def]; exact csInf_le hbdd ⟨xy, hxy, rfl⟩

theorem exists_expectationLPMin {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {mu : DemandVec Nd}
    (hX : (firstStageSet G b).Nonempty) (hH : ∀ k j, 0 ≤ H k j) (hHcol : HasNoZeroCol H)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j) (hmu : mu ∈ nonnegDemandSet Nd) :
    ∃ xy, IsExpectationLPMin G b c p A H mu xy := by
  let M : Matrix (Fin K ⊕ Fin Nx ⊕ Fin Nd) (Fin Nx ⊕ Fin Ny) ℝ := Matrix.of fun r col ↦
    match r, col with
    | .inl k, .inl i => -G k i
    | .inl _, .inr _ => 0
    | .inr (.inl i'), .inl i => if i' = i then (1 : ℝ) else 0
    | .inr (.inl i'), .inr j => -A i' j
    | .inr (.inr m), .inl _ => 0
    | .inr (.inr m), .inr j => -H m j
  let rhs : Fin K ⊕ Fin Nx ⊕ Fin Nd → ℝ := Sum.elim (-b) (Sum.elim 0 (fun m ↦ -(mu m)))
  let obj : Fin Nx ⊕ Fin Ny → ℝ := Sum.elim c (-p)
  have hfeas_iff : ∀ z : Fin Nx ⊕ Fin Ny → ℝ,
      LinearProgramming.IsIneqPrimalFeasible M rhs z ↔
        (z ∘ Sum.inl, z ∘ Sum.inr) ∈ expectationLPFeasible G b A H mu := by
    intro z
    rw [LinearProgramming.isIneqPrimalFeasible_iff, mem_expectationLPFeasible_iff,
      mem_firstStageSet_iff]
    constructor
    · rintro ⟨hz_rhs, hz0⟩
      refine ⟨⟨fun i ↦ hz0 (.inl i), fun k ↦ ?_⟩, fun j ↦ hz0 (.inr j), fun i ↦ ?_, fun m ↦ ?_⟩
      · have hk := hz_rhs (.inl k)
        simp only [M, rhs, Sum.elim_inl, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Fintype.sum_sum_type, neg_mul, zero_mul, Finset.sum_const_zero, add_zero,
          Finset.sum_neg_distrib, Pi.neg_apply, neg_le_neg_iff] at hk
        simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
        exact hk
      · have hi := hz_rhs (.inr (.inl i))
        simp only [M, rhs, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, Matrix.mulVec, dotProduct,
          Matrix.of_apply, Fintype.sum_sum_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg] at hi
        exact sub_nonneg.mp hi
      · have hm := hz_rhs (.inr (.inr m))
        simp only [M, rhs, Sum.elim_inr, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add, neg_mul,
          Finset.sum_neg_distrib, neg_le_neg_iff] at hm
        simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
        exact hm
    · rintro ⟨⟨hx0, hGx⟩, hy0, hAy, hHmu⟩
      refine ⟨?_, Sum.rec hx0 hy0⟩
      rintro (k | i | m)
      · have hk := hGx k
        simp only [Matrix.mulVec, dotProduct, Function.comp_apply] at hk
        simp only [M, rhs, Sum.elim_inl, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Fintype.sum_sum_type, neg_mul, zero_mul, Finset.sum_const_zero, add_zero,
          Finset.sum_neg_distrib, Pi.neg_apply, neg_le_neg_iff]
        exact hk
      · simp only [M, rhs, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, Matrix.mulVec, dotProduct,
          Matrix.of_apply, Fintype.sum_sum_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, neg_mul, Finset.sum_neg_distrib]
        exact sub_nonneg.mpr (hAy i)
      · have hm := hHmu m
        simp only [Matrix.mulVec, dotProduct, Function.comp_apply] at hm
        simp only [M, rhs, Sum.elim_inr, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add, neg_mul,
          Finset.sum_neg_distrib, neg_le_neg_iff]
        exact hm
  have hobj_eq : ∀ z : Fin Nx ⊕ Fin Ny → ℝ,
      obj ⬝ᵥ z = c ⬝ᵥ (z ∘ Sum.inl) - p ⬝ᵥ (z ∘ Sum.inr) := fun z ↦ by
    simp [obj, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]
  obtain ⟨x₀, hx₀⟩ := hX
  have hP : ∃ z, LinearProgramming.IsIneqPrimalFeasible M rhs z := ⟨Sum.elim x₀ 0,
    (hfeas_iff _).mpr (mem_expectationLPFeasible_iff_secondStage.mpr
      ⟨hx₀, zero_mem_secondStageFeasible A H (mem_firstStageSet_iff.mp hx₀).1 hmu⟩)⟩
  let row : Fin Ny → Fin Nd := fun j ↦ (hHcol j).choose
  have hrow_pos : ∀ j, 0 < H (row j) j := fun j ↦
    lt_of_le_of_ne (hH (row j) j) (hHcol j).choose_spec.symm
  have hbdd : BddBelow ((obj ⬝ᵥ ·) '' {z | LinearProgramming.IsIneqPrimalFeasible M rhs z}) := by
    refine ⟨-(∑ j : Fin Ny, p j * (mu (row j) / H (row j) j)), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz_feas := mem_expectationLPFeasible_iff.mp ((hfeas_iff z).mp hz)
    dsimp only; rw [hobj_eq]
    have hcx : 0 ≤ c ⬝ᵥ (z ∘ Sum.inl) := by
      rw [dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) ((mem_firstStageSet_iff.mp hz_feas.1).1 i)
    have hpy : p ⬝ᵥ (z ∘ Sum.inr) ≤ ∑ j : Fin Ny, p j * (mu (row j) / H (row j) j) := by
      rw [dotProduct]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hp j)
      exact (le_div_iff₀' (hrow_pos j)).mpr
        (mul_coord_le_of_mulVec_le hH hz_feas.2.1 (hz_feas.2.2.2 (row j)) j)
    linarith
  obtain ⟨z, _, hz_opt, _, _⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hP hbdd
  refine ⟨(z ∘ Sum.inl, z ∘ Sum.inr), (hfeas_iff z).mp hz_opt.isIneqPrimalFeasible, ?_⟩
  intro xy' hxy'
  have hle := hz_opt.le_dotProduct ((hfeas_iff (Sum.elim xy'.1 xy'.2)).mpr hxy')
  rw [hobj_eq, hobj_eq] at hle
  simpa only [Function.comp_def, Sum.elim_inl, Sum.elim_inr] using hle

theorem exists_expectationLPMin_of_nonneg {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {mu : DemandVec Nd}
    (hb : ∀ k, 0 ≤ b k) (hH : ∀ k j, 0 ≤ H k j) (hHcol : HasNoZeroCol H)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j) (hmu : mu ∈ nonnegDemandSet Nd) :
    ∃ xy, IsExpectationLPMin G b c p A H mu xy :=
  exists_expectationLPMin A ⟨0, zero_mem_firstStageSet G hb⟩ hH hHcol hc hp hmu

/-- Worst-case risk cost `C(x, y, b, θ)` generated by a TLDR policy `(v, U)`. -/
noncomputable def tldrCost (c : Fin Nx → ℝ) (p : Fin Ny → ℝ)
    (ρ : RiskFamily Nd) (amb : Set (Measure (DemandVec Nd)))
    (v : Fin Ny → ℝ) (U : Matrix (Fin Ny) (Fin Nd) ℝ) (x : Fin Nx → ℝ) : ℝ :=
  c ⬝ᵥ x + sSup ((fun P ↦ ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy v U d))) '' amb)

theorem tldrCost_def (c : Fin Nx → ℝ) (p : Fin Ny → ℝ) (ρ : RiskFamily Nd)
    (amb : Set (Measure (DemandVec Nd))) (v : Fin Ny → ℝ) (U : Matrix (Fin Ny) (Fin Nd) ℝ)
    (x : Fin Nx → ℝ) :
    tldrCost c p ρ amb v U x =
      c ⬝ᵥ x + sSup ((fun P ↦ ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy v U d))) '' amb) := rfl

theorem droObj_le_tldrCost (c : Fin Nx → ℝ) {p : Fin Ny → ℝ}
    {A : Matrix (Fin Nx) (Fin Ny) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k j, 0 ≤ H k j) (hHcol : HasNoZeroCol H)
    (hp : ∀ j, 0 ≤ p j) {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {amb : Set (Measure (DemandVec Nd))} (hamb_ne : amb.Nonempty)
    (hamb : ∀ P ∈ amb, IsFiniteSecondMomentProb P ∧ P (nonnegDemandSet Nd)ᶜ = 0)
    {v : Fin Ny → ℝ} {U : Matrix (Fin Ny) (Fin Nd) ℝ} {x : Fin Nx → ℝ}
    (hx : ∀ i, 0 ≤ x i) (htldr : tldrFeasible A H x v U)
    (hbdd : BddAbove ((fun P ↦ ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy v U d))) '' amb)) :
    droObj c p A H ρ amb x ≤ tldrCost c p ρ amb v U x := by
  rw [droObj_def, tldrCost_def]
  refine add_le_add le_rfl (csSup_le (hamb_ne.image _) ?_)
  rintro _ ⟨P, hP_mem, rfl⟩
  obtain ⟨hP, hP_supp⟩ := hamb P hP_mem
  have hae : ∀ᵐ d ∂P, d ∈ nonnegDemandSet Nd := ae_iff.mpr hP_supp
  have hle : secondStageCost p A H x ≤ᵐ[P] fun d ↦ -(p ⬝ᵥ tldrPolicy v U d) := by
    filter_upwards [hae] with d hd
    exact secondStageCost_le_neg_dotProduct hH hHcol hp
      (tldrPolicy_mem_secondStageFeasible hA hH htldr hd)
  have hρ_le : ρ P (secondStageCost p A H x) ≤ ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy v U d)) :=
    rho_mono_ae hρ hP (measurable_secondStageCost p A hH hHcol hp hx)
      (memLp_secondStageCost p A hH hHcol hp hx hP hP_supp)
      (measurable_neg_dotProduct_tldrPolicy p v U) (memLp_neg_dotProduct_tldrPolicy p v U hP) hle
  exact hρ_le.trans (le_csSup hbdd ⟨P, hP_mem, rfl⟩)

/-- Feasible TLDR parameter pairs `(v, U)` for the upper-bound problem `V̄` (Eq. 13). -/
def tldrBarFeasible (A : Matrix (Fin Nx) (Fin Ny) ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ)
    (x : Fin Nx → ℝ) : Set ((Fin Ny → ℝ) × Matrix (Fin Ny) (Fin Nd) ℝ) :=
  {vU | tldrFeasible A H x vU.1 vU.2}

theorem tldrBarFeasible_def (A : Matrix (Fin Nx) (Fin Ny) ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ)
    (x : Fin Nx → ℝ) : tldrBarFeasible A H x = {vU | tldrFeasible A H x vU.1 vU.2} := rfl

@[simp, grind =]
theorem mem_tldrBarFeasible_iff {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {x : Fin Nx → ℝ}
    {vU : (Fin Ny → ℝ) × Matrix (Fin Ny) (Fin Nd) ℝ} :
    vU ∈ tldrBarFeasible A H x ↔ tldrFeasible A H x vU.1 vU.2 := Iff.rfl

theorem zero_mem_tldrBarFeasible (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    (H : Matrix (Fin Nd) (Fin Ny) ℝ) {x : Fin Nx → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ((0 : Fin Ny → ℝ), (0 : Matrix (Fin Ny) (Fin Nd) ℝ)) ∈ tldrBarFeasible A H x :=
  zero_tldrFeasible A H hx

/-- Eq. (13): optimal value `V̄` of the TLDR optimization under `x` and `P`. -/
noncomputable def tldrBarVal (c : Fin Nx → ℝ) (p : Fin Ny → ℝ)
    (A : Matrix (Fin Nx) (Fin Ny) ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ)
    (ρ : RiskFamily Nd) (P : Measure (DemandVec Nd)) (x : Fin Nx → ℝ) : ℝ :=
  sInf ((fun vU : (Fin Ny → ℝ) × Matrix (Fin Ny) (Fin Nd) ℝ ↦
    c ⬝ᵥ x + ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy vU.1 vU.2 d))) '' tldrBarFeasible A H x)

theorem tldrBarVal_def (c : Fin Nx → ℝ) (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    (H : Matrix (Fin Nd) (Fin Ny) ℝ) (ρ : RiskFamily Nd) (P : Measure (DemandVec Nd))
    (x : Fin Nx → ℝ) :
    tldrBarVal c p A H ρ P x =
      sInf ((fun vU : (Fin Ny → ℝ) × Matrix (Fin Ny) (Fin Nd) ℝ ↦
        c ⬝ᵥ x + ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy vU.1 vU.2 d))) '' tldrBarFeasible A H x) := rfl

theorem tldrBarVal_le {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} {P : Measure (DemandVec Nd)}
    {x : Fin Nx → ℝ} (hbdd : BddBelow ((fun vU : (Fin Ny → ℝ) × Matrix (Fin Ny) (Fin Nd) ℝ ↦
      c ⬝ᵥ x + ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy vU.1 vU.2 d))) '' tldrBarFeasible A H x))
    {vU : (Fin Ny → ℝ) × Matrix (Fin Ny) (Fin Nd) ℝ} (hvU : vU ∈ tldrBarFeasible A H x) :
    tldrBarVal c p A H ρ P x ≤ c ⬝ᵥ x + ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy vU.1 vU.2 d)) := by
  rw [tldrBarVal_def]; exact csInf_le hbdd ⟨vU, hvU, rfl⟩

/-- Optimality predicate for a TLDR parameter pair `(v, U)` in Eq. (13) (`V̄`). -/
def IsTldrBarMin (c : Fin Nx → ℝ) (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    (H : Matrix (Fin Nd) (Fin Ny) ℝ) (ρ : RiskFamily Nd) (P : Measure (DemandVec Nd))
    (x : Fin Nx → ℝ) (vU : (Fin Ny → ℝ) × Matrix (Fin Ny) (Fin Nd) ℝ) : Prop :=
  vU ∈ tldrBarFeasible A H x ∧
    ∀ vU' ∈ tldrBarFeasible A H x,
      c ⬝ᵥ x + ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy vU.1 vU.2 d)) ≤
        c ⬝ᵥ x + ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy vU'.1 vU'.2 d))

theorem isTldrBarMin_def (c : Fin Nx → ℝ) (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    (H : Matrix (Fin Nd) (Fin Ny) ℝ) (ρ : RiskFamily Nd) (P : Measure (DemandVec Nd))
    (x : Fin Nx → ℝ) (vU : (Fin Ny → ℝ) × Matrix (Fin Ny) (Fin Nd) ℝ) :
    IsTldrBarMin c p A H ρ P x vU = (vU ∈ tldrBarFeasible A H x ∧
      ∀ vU' ∈ tldrBarFeasible A H x,
        c ⬝ᵥ x + ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy vU.1 vU.2 d)) ≤
          c ⬝ᵥ x + ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy vU'.1 vU'.2 d))) := rfl

@[simp, grind =]
theorem isTldrBarMin_iff {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} {P : Measure (DemandVec Nd)}
    {x : Fin Nx → ℝ} {vU : (Fin Ny → ℝ) × Matrix (Fin Ny) (Fin Nd) ℝ} :
    IsTldrBarMin c p A H ρ P x vU ↔ vU ∈ tldrBarFeasible A H x ∧
      ∀ vU' ∈ tldrBarFeasible A H x,
        c ⬝ᵥ x + ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy vU.1 vU.2 d)) ≤
          c ⬝ᵥ x + ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy vU'.1 vU'.2 d)) := Iff.rfl

namespace IsTldrBarMin
variable {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
  {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} {P : Measure (DemandVec Nd)}
  {x : Fin Nx → ℝ} {vU : (Fin Ny → ℝ) × Matrix (Fin Ny) (Fin Nd) ℝ}

theorem mem_feasible (h : IsTldrBarMin c p A H ρ P x vU) :
    vU ∈ tldrBarFeasible A H x := h.1

theorem le_obj (h : IsTldrBarMin c p A H ρ P x vU)
    {vU' : (Fin Ny → ℝ) × Matrix (Fin Ny) (Fin Nd) ℝ} (hvU' : vU' ∈ tldrBarFeasible A H x) :
    c ⬝ᵥ x + ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy vU.1 vU.2 d)) ≤
      c ⬝ᵥ x + ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy vU'.1 vU'.2 d)) := h.2 vU' hvU'

theorem obj_eq_val (h : IsTldrBarMin c p A H ρ P x vU) :
    c ⬝ᵥ x + ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy vU.1 vU.2 d)) = tldrBarVal c p A H ρ P x := by
  rw [tldrBarVal_def]
  exact (show IsLeast ((fun vU' : (Fin Ny → ℝ) × Matrix (Fin Ny) (Fin Nd) ℝ ↦
      c ⬝ᵥ x + ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy vU'.1 vU'.2 d))) '' tldrBarFeasible A H x)
      (c ⬝ᵥ x + ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy vU.1 vU.2 d))) from
    ⟨⟨vU, h.mem_feasible, rfl⟩, by
      rintro _ ⟨vU', hvU', rfl⟩; exact h.le_obj hvU'⟩).csInf_eq.symm

end IsTldrBarMin

/-- The expectation mechanism `M₀(θ) = δ_μ` concentrating unit mass at `mu`. -/
noncomputable def expectationMechanism (mu : DemandVec Nd) : Measure (DemandVec Nd) :=
  Measure.dirac mu

theorem expectationMechanism_def (mu : DemandVec Nd) :
    expectationMechanism mu = Measure.dirac mu := rfl

/-- Assumption 3: each column of `H` has a unique nonzero entry, and the expectation LP
value `V₀(b, θ)` at the base parameters is strictly negative. -/
structure ModelParamAssumption (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (c : Fin Nx → ℝ) (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    (H : Matrix (Fin Nd) (Fin Ny) ℝ) (mu : DemandVec Nd) : Prop where
  uniqueNonzeroPerCol : HasUniqueNonzeroPerCol H
  expectationLPVal_neg : expectationLPVal G b c p A H mu < 0

theorem modelParamAssumption_iff (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (c : Fin Nx → ℝ) (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    (H : Matrix (Fin Nd) (Fin Ny) ℝ) (mu : DemandVec Nd) :
    ModelParamAssumption G b c p A H mu ↔
      HasUniqueNonzeroPerCol H ∧ expectationLPVal G b c p A H mu < 0 :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

theorem modelParamAssumption_def (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (c : Fin Nx → ℝ) (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    (H : Matrix (Fin Nd) (Fin Ny) ℝ) (mu : DemandVec Nd) :
    ModelParamAssumption G b c p A H mu =
      (HasUniqueNonzeroPerCol H ∧ expectationLPVal G b c p A H mu < 0) :=
  propext (modelParamAssumption_iff G b c p A H mu)

theorem expectationLPVal_eq_lowerLevel_dirac (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (c : Fin Nx → ℝ) {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hH : ∀ k j, 0 ≤ H k j) (hHcol : HasNoZeroCol H)
    (hp : ∀ j, 0 ≤ p j) {mu : DemandVec Nd} (hmu : mu ∈ nonnegDemandSet Nd) :
    expectationLPVal G b c p A H mu =
      sInf ((lowerLevelObj c p A H ρ (Measure.dirac mu)) '' firstStageSet G b) := by
  rw [expectationLPVal_def]
  set S₁ : Set ℝ :=
    (fun xy : (Fin Nx → ℝ) × (Fin Ny → ℝ) ↦ c ⬝ᵥ xy.1 - p ⬝ᵥ xy.2) ''
      expectationLPFeasible G b A H mu
  set S₂ : Set ℝ := (lowerLevelObj c p A H ρ (Measure.dirac mu)) '' firstStageSet G b
  have hlower_eq : ∀ x ∈ firstStageSet G b,
      lowerLevelObj c p A H ρ (Measure.dirac mu) x = c ⬝ᵥ x + secondStageCost p A H x mu :=
    fun x hx ↦ by
      rw [lowerLevelObj_def, rho_dirac hρ mu (measurable_secondStageCost p A hH hHcol hp
        (mem_firstStageSet_iff.mp hx).1)]
  rcases Set.eq_empty_or_nonempty (firstStageSet G b) with hX_empty | hX_ne
  · have hF_empty : expectationLPFeasible G b A H mu = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro xy hxy
      have hmem : xy.1 ∈ firstStageSet G b := hxy.1
      rw [hX_empty] at hmem; exact hmem
    simp only [S₁, S₂, hF_empty, hX_empty, Set.image_empty, Real.sInf_empty]
  · have hS₂_ne : S₂.Nonempty := hX_ne.image _
    have hS₁_ne : S₁.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hX_ne
      exact ⟨c ⬝ᵥ x₀ - p ⬝ᵥ 0, ⟨(x₀, 0), mem_expectationLPFeasible_iff_secondStage.mpr
        ⟨hx₀, zero_mem_secondStageFeasible A H (mem_firstStageSet_iff.mp hx₀).1 hmu⟩, rfl⟩⟩
    have hS₂_sub : S₂ ⊆ S₁ := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hy_eq⟩ :=
        exists_secondStageOpt A hH hHcol hp (mem_firstStageSet_iff.mp hx).1 hmu
      refine ⟨(x, y), ⟨hx, hy.1, hy.2.1, hy.2.2⟩, ?_⟩
      rw [hlower_eq x hx, ← hy_eq]; ring
    have hS₁_ge : ∀ r ∈ S₁, ∃ s ∈ S₂, s ≤ r := by
      rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
      refine ⟨lowerLevelObj c p A H ρ (Measure.dirac mu) x, ⟨x, hxy.1, rfl⟩, ?_⟩
      rw [hlower_eq x hxy.1]
      have hle := secondStageCost_le_neg_dotProduct hH hHcol hp
        ((mem_expectationLPFeasible_iff_secondStage.mp hxy).2)
      linarith
    have hbdd_iff : BddBelow S₁ ↔ BddBelow S₂ := by
      refine ⟨fun h ↦ h.mono hS₂_sub, fun ⟨B, hB⟩ ↦ ⟨B, fun r hr ↦ ?_⟩⟩
      obtain ⟨s, hs, hsr⟩ := hS₁_ge r hr
      exact (hB hs).trans hsr
    by_cases hbdd : BddBelow S₁
    · have hbdd₂ := hbdd_iff.mp hbdd
      refine le_antisymm (le_csInf hS₂_ne fun s hs ↦ csInf_le hbdd (hS₂_sub hs))
        (le_csInf hS₁_ne fun r hr ↦ ?_)
      obtain ⟨s, hs, hsr⟩ := hS₁_ge r hr
      exact (csInf_le hbdd₂ hs).trans hsr
    · rw [Real.sInf_of_not_bddBelow hbdd, Real.sInf_of_not_bddBelow (mt hbdd_iff.mpr hbdd)]

end Papers.arxiv_2412_17257
