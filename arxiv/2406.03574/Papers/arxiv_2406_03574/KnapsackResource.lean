module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Young-San Lin, Maoyuan
   Song, "A Simple Learning-Augmented Algorithm for Online Packing with Concave Objectives",
   arXiv:2406.03574 (v1), https://arxiv.org/abs/2406.03574. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03574.Switching
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Fractional Knapsack and Online Resource Management Benefit

This module formalizes Sections 3.1.1 and 3.1.2 (Equations (3)–(4) and Corollaries 6–7) from
Grigorescu, Lin, and Song (`arXiv:2406.03574v1`) under standard Lean axioms.

## Source correspondence

* Section 3.1.1, Equation (3) (`\label{equation:knapsack}`, `arXiv_applications.tex:34–48`) and
  Corollary 6 (`arXiv_applications.tex:46–48`): `KnapsackInstance`,
  `KnapsackInstance.toPackingProblem`, `KnapsackInstance.isFeasible_toPackingProblem_iff`,
  `knapsack_switchingSol_horizon_eq_of_prefix_eq`, `cor_online_knapsack`.
* Section 3.1.2, Equation (4) (`\label{equation:max-benefit}`, `arXiv_applications.tex:59–88`) and
  Corollary 7 (`arXiv_applications.tex:86–88`): `ResourceManagementInstance`,
  `ResourceManagementInstance.toPackingProblem`,
  `ResourceManagementInstance.isFeasible_toPackingProblem_iff`,
  `resourceManagement_switchingSol_horizon_eq_of_job_prefix_eq`,
  `cor_online_resource_management` (note: line 67 of `arXiv_applications.tex` prints
  `\forall i \in [m]` for the per-job constraint quantifier `\forall j \in [n]`, logged in
  `README.md#formalization-notes`).
* Concrete non-vacuity and heterogeneous-alternative witness:
  `benchmarkKnapsack`, `benchmarkResourceManagement`,
  `benchmarkKnapsack_and_resourceManagement_nonvacuous`.
-/

public section

namespace Papers.arxiv_2406_03574

open Matrix Finset

/-! ### Section 3.1.1: Online Knapsack (`equation:knapsack`) -/

namespace KnapsackInstance

variable {n : ℕ}

/-- Constraint matrix of online fractional knapsack: row `0` has entry $w_j / v_j$ for item
$j$. -/
noncomputable def constraintMatrix (K : KnapsackInstance n) : Matrix (Fin 1) (Fin n) ℝ :=
  fun _ j => K.w j / K.v j

/-- Capacity vector of online fractional knapsack: $C$ on row `0`. -/
def capacityVec (K : KnapsackInstance n) : Fin 1 → ℝ :=
  fun _ => K.C

theorem constraintMatrix_nonneg (K : KnapsackInstance n) (i : Fin 1) (j : Fin n) :
    0 ≤ K.constraintMatrix i j :=
  div_nonneg (K.w_nonneg j) (le_of_lt (K.v_pos j))

theorem capacityVec_pos (K : KnapsackInstance n) (_ : Fin 1) : 0 < K.capacityVec 0 :=
  K.C_pos

private theorem capacityVec_pos' (K : KnapsackInstance n) (i : Fin 1) : 0 < K.capacityVec i :=
  K.capacityVec_pos i

/-- Canonical embedding of an online knapsack instance `K` as a single-constraint
`PackingProblem 1 n`. -/
noncomputable def toPackingProblem (K : KnapsackInstance n) : PackingProblem 1 n :=
  packingLPProblem K.constraintMatrix K.capacityVec K.constraintMatrix_nonneg K.capacityVec_pos'

@[simp]
theorem toPackingProblem_A (K : KnapsackInstance n) :
    K.toPackingProblem.A = K.constraintMatrix := by
  unfold toPackingProblem
  exact packingLPProblem_A _ _ _ _

@[simp]
theorem toPackingProblem_b (K : KnapsackInstance n) :
    K.toPackingProblem.b = K.capacityVec := by
  unfold toPackingProblem
  exact packingLPProblem_b _ _ _ _

@[simp]
theorem toPackingProblem_f (K : KnapsackInstance n) :
    K.toPackingProblem.f = linearPackingObj n := by
  unfold toPackingProblem
  exact packingLPProblem_f _ _ _ _

theorem mulVec_constraintMatrix_zero (K : KnapsackInstance n) (x : Fin n → ℝ) :
    (K.constraintMatrix *ᵥ x) 0 = ∑ j : Fin n, K.w j * x j / K.v j := by
  change (∑ j : Fin n, (K.w j / K.v j) * x j) = ∑ j : Fin n, K.w j * x j / K.v j
  exact sum_congr rfl fun j _ => div_mul_eq_mul_div (K.w j) (K.v j) (x j)

/-- Exact characterization of $V$-feasibility for `K.toPackingProblem`. -/
theorem isVFeasible_toPackingProblem_iff (K : KnapsackInstance n) (V : ℝ) (x : Fin n → ℝ) :
    K.toPackingProblem.IsVFeasible V x ↔
      0 ≤ x ∧ (∑ j : Fin n, K.w j * x j / K.v j) ≤ V * K.C := by
  rw [PackingProblem.isVFeasible_iff, toPackingProblem_A, toPackingProblem_b]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h i => ?_⟩
  · simpa [mulVec_constraintMatrix_zero, capacityVec] using h 0
  · fin_cases i
    simpa [mulVec_constraintMatrix_zero, capacityVec] using h

/-- Exact characterization of feasibility for `K.toPackingProblem`, matching Equation (3):
$x \in \mathbb{R}_{\ge 0}^n$ and $\sum_{j=1}^n \frac{w_j x_j}{v_j} \le C$. -/
theorem isFeasible_toPackingProblem_iff (K : KnapsackInstance n) (x : Fin n → ℝ) :
    K.toPackingProblem.IsFeasible x ↔
      0 ≤ x ∧ (∑ j : Fin n, K.w j * x j / K.v j) ≤ K.C := by
  rw [PackingProblem.isFeasible_def, K.isVFeasible_toPackingProblem_iff 1 x, one_mul]

theorem hasPositiveColEntry_of_w_pos (K : KnapsackInstance n) (hw : ∀ j, 0 < K.w j) :
    HasPositiveColEntry K.constraintMatrix := by
  rw [hasPositiveColEntry_def]
  intro j
  exact ⟨0, div_pos (hw j) (K.v_pos j)⟩

end KnapsackInstance

/-- Horizon-agnostic causality of the switching algorithm on online knapsack: if two knapsack
instances with identical capacity `C` agree on item values `v` and weights `w` for the first
`k + 1` items `0, ..., k`, and `xO₁ k = xO₂ k` and `x'₁, x'₂` agree on `0, ..., k`, then round-`k`
decisions coincide regardless of future items or total horizon `n₁, n₂`. -/
theorem knapsack_switchingSol_horizon_eq_of_prefix_eq {n₁ n₂ : ℕ}
    {K₁ : KnapsackInstance n₁} {K₂ : KnapsackInstance n₂}
    {xO₁ : Fin n₁ → ℝ} {xO₂ : Fin n₂ → ℝ} {x'₁ : Fin n₁ → ℝ} {x'₂ : Fin n₂ → ℝ}
    {k : ℕ} (hk₁ : k < n₁) (hk₂ : k < n₂) (hC : K₁.C = K₂.C)
    (hvw : ∀ t : ℕ, (ht₁ : t < n₁) → (ht₂ : t < n₂) → t ≤ k →
      K₁.v ⟨t, ht₁⟩ = K₂.v ⟨t, ht₂⟩ ∧ K₁.w ⟨t, ht₁⟩ = K₂.w ⟨t, ht₂⟩)
    (hxO : xO₁ ⟨k, hk₁⟩ = xO₂ ⟨k, hk₂⟩) (hx' : VectorPrefixEq x'₁ x'₂ k) :
    K₁.toPackingProblem.switchingSol 1 xO₁ x'₁ ⟨k, hk₁⟩ =
      K₂.toPackingProblem.switchingSol 1 xO₂ x'₂ ⟨k, hk₂⟩ := by
  have hb : K₁.toPackingProblem.b = K₂.toPackingProblem.b := by
    ext i
    simp [KnapsackInstance.capacityVec, hC]
  have hA : MatrixPrefixEq K₁.toPackingProblem.A K₂.toPackingProblem.A k := by
    rw [matrixPrefixEq_iff]
    intro i t ht₁ ht₂ htk
    have ⟨hv, hw⟩ := hvw t ht₁ ht₂ htk
    simp [KnapsackInstance.constraintMatrix, hv, hw]
  exact PackingProblem.switchingSol_horizon_eq_of_prefix_eq hk₁ hk₂ hb hxO hA hx'

/-- Corollary 6 (`arXiv_applications.tex:46–48`): given any $\alpha$-competitive ($1$-feasible)
online knapsack subroutine `xO` and advice $x' \ge 0$, `K.toPackingProblem.switchingSol 1 xO x'`
is $(2, 1)$-consistent, $2\alpha$-robust, and $(3/2)$-feasible. -/
theorem cor_online_knapsack {n : ℕ} (K : KnapsackInstance n) {α : ℝ}
    {xO x' : Fin n → ℝ} (hxO : K.toPackingProblem.IsCompetitiveFeasible α 1 xO) (hx' : 0 ≤ x') :
    K.toPackingProblem.IsConsistentRobustFeasible 2 1 (2 * α) (3 / 2) x'
      (K.toPackingProblem.switchingSol 1 xO x') := by
  have h := K.toPackingProblem.switchingSol_isConsistentRobustFeasible hxO hx'
  convert h using 2
  ring

/-! ### Section 3.1.2: Online Resource Management Benefit (`equation:max-benefit`) -/

namespace ResourceManagementInstance

variable {m n : ℕ}

/-- Constraint matrix of the online resource management benefit packing LP, with `m + n` rows (via
`finSumFinEquiv`) and `∑ j, R.r j` columns (via `finSigmaFinEquiv` preserving lexicographical job
order): row `Sum.inl i` has coefficient $a^k_{ij} / w_j$, and row `Sum.inr j` has coefficient
$1 / w_j$ on alternatives of job $j$ and $0$ otherwise. -/
noncomputable def constraintMatrix (R : ResourceManagementInstance m n) :
    Matrix (Fin (m + n)) (Fin (∑ j : Fin n, R.r j)) ℝ :=
  fun row col =>
    let jk := finSigmaFinEquiv.symm col
    match finSumFinEquiv.symm row with
    | Sum.inl i => R.a i jk.1 jk.2 / R.w jk.1
    | Sum.inr j => if jk.1 = j then 1 / R.w jk.1 else 0

/-- Capacity vector of the online resource management benefit packing LP: $c_i$ for resource
constraints `Sum.inl i` and $1$ for per-job constraints `Sum.inr j`. -/
def capacityVec (R : ResourceManagementInstance m n) : Fin (m + n) → ℝ :=
  fun row =>
    match finSumFinEquiv.symm row with
    | Sum.inl i => R.c i
    | Sum.inr _ => 1

theorem constraintMatrix_nonneg (R : ResourceManagementInstance m n)
    (row : Fin (m + n)) (col : Fin (∑ j : Fin n, R.r j)) :
    0 ≤ R.constraintMatrix row col := by
  dsimp [constraintMatrix]
  cases finSumFinEquiv.symm row with
  | inl i =>
    exact div_nonneg (R.a_nonneg i _ _) (le_of_lt (R.w_pos _))
  | inr j =>
    dsimp only
    split_ifs
    · exact div_nonneg zero_le_one (le_of_lt (R.w_pos _))
    · exact le_refl 0

theorem capacityVec_pos (R : ResourceManagementInstance m n) (row : Fin (m + n)) :
    0 < R.capacityVec row := by
  dsimp [capacityVec]
  cases finSumFinEquiv.symm row with
  | inl i => exact R.c_pos i
  | inr _ => exact zero_lt_one

/-- Canonical embedding of an online resource management benefit instance `R` as a
`PackingProblem (m + n) (∑ j, R.r j)`. -/
noncomputable def toPackingProblem (R : ResourceManagementInstance m n) :
    PackingProblem (m + n) (∑ j : Fin n, R.r j) :=
  packingLPProblem R.constraintMatrix R.capacityVec R.constraintMatrix_nonneg R.capacityVec_pos

@[simp]
theorem toPackingProblem_A (R : ResourceManagementInstance m n) :
    R.toPackingProblem.A = R.constraintMatrix := by
  unfold toPackingProblem
  exact packingLPProblem_A _ _ _ _

@[simp]
theorem toPackingProblem_b (R : ResourceManagementInstance m n) :
    R.toPackingProblem.b = R.capacityVec := by
  unfold toPackingProblem
  exact packingLPProblem_b _ _ _ _

@[simp]
theorem toPackingProblem_f (R : ResourceManagementInstance m n) :
    R.toPackingProblem.f = linearPackingObj (∑ j : Fin n, R.r j) := by
  unfold toPackingProblem
  exact packingLPProblem_f _ _ _ _

theorem toPackingProblem_f_sigma (R : ResourceManagementInstance m n)
    (x : Fin (∑ j : Fin n, R.r j) → ℝ) :
    R.toPackingProblem.f x = ∑ j : Fin n, ∑ k : Fin (R.r j), x (finSigmaFinEquiv ⟨j, k⟩) := by
  rw [toPackingProblem_f, linearPackingObj_apply, ← Equiv.sum_comp finSigmaFinEquiv,
    Fintype.sum_sigma]

theorem mulVec_constraintMatrix_inl (R : ResourceManagementInstance m n)
    (x : Fin (∑ j : Fin n, R.r j) → ℝ) (i : Fin m) :
    (R.constraintMatrix *ᵥ x) (finSumFinEquiv (Sum.inl i)) =
      ∑ j : Fin n, ∑ k : Fin (R.r j),
        R.a i j k * x (finSigmaFinEquiv ⟨j, k⟩) / R.w j := by
  change (∑ col : Fin (∑ j : Fin n, R.r j),
    R.constraintMatrix (finSumFinEquiv (Sum.inl i)) col * x col) = _
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  have h1 : finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)) =
      (Sum.inl i : Fin m ⊕ Fin n) := Equiv.symm_apply_apply _ _
  have h2 : finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨j, k⟩) = ⟨j, k⟩ :=
    Equiv.symm_apply_apply _ _
  dsimp only [constraintMatrix]
  rw [h1, h2]
  dsimp only
  exact div_mul_eq_mul_div (R.a i j k) (R.w j) (x (finSigmaFinEquiv ⟨j, k⟩))

theorem mulVec_constraintMatrix_inr (R : ResourceManagementInstance m n)
    (x : Fin (∑ j : Fin n, R.r j) → ℝ) (j : Fin n) :
    (R.constraintMatrix *ᵥ x) (finSumFinEquiv (Sum.inr j)) =
      ∑ k : Fin (R.r j), x (finSigmaFinEquiv ⟨j, k⟩) / R.w j := by
  change (∑ col : Fin (∑ j' : Fin n, R.r j'),
    R.constraintMatrix (finSumFinEquiv (Sum.inr j)) col * x col) = _
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  have hinner : ∀ j' : Fin n,
      (∑ k : Fin (R.r j'),
        R.constraintMatrix (finSumFinEquiv (Sum.inr j)) (finSigmaFinEquiv ⟨j', k⟩) *
          x (finSigmaFinEquiv ⟨j', k⟩)) =
      if j' = j then ∑ k : Fin (R.r j'), x (finSigmaFinEquiv ⟨j', k⟩) / R.w j' else 0 := by
    intro j'
    simp only [constraintMatrix, Equiv.symm_apply_apply]
    split_ifs with hj
    · refine sum_congr rfl fun k _ => ?_
      rw [one_div_mul_eq_div]
    · simp
  simp_rw [hinner]
  rw [sum_ite_eq']
  simp

/-- Exact characterization of $V$-feasibility for `R.toPackingProblem`. -/
theorem isVFeasible_toPackingProblem_iff (R : ResourceManagementInstance m n)
    (V : ℝ) (x : Fin (∑ j : Fin n, R.r j) → ℝ) :
    R.toPackingProblem.IsVFeasible V x ↔
      0 ≤ x ∧
        (∀ i : Fin m,
          (∑ j : Fin n, ∑ k : Fin (R.r j),
            R.a i j k * x (finSigmaFinEquiv ⟨j, k⟩) / R.w j) ≤ V * R.c i) ∧
        (∀ j : Fin n, (∑ k : Fin (R.r j), x (finSigmaFinEquiv ⟨j, k⟩) / R.w j) ≤ V) := by
  rw [PackingProblem.isVFeasible_iff, toPackingProblem_A, toPackingProblem_b]
  refine and_congr_right fun _ => ⟨fun h => ⟨fun i => ?_, fun j => ?_⟩, ?_⟩
  · have hi := h (finSumFinEquiv (Sum.inl i))
    rw [mulVec_constraintMatrix_inl] at hi
    simpa [capacityVec] using hi
  · have hj := h (finSumFinEquiv (Sum.inr j))
    rw [mulVec_constraintMatrix_inr] at hj
    simpa [capacityVec] using hj
  · rintro ⟨hres, hjob⟩ row
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective row
    cases s with
    | inl i =>
      rw [mulVec_constraintMatrix_inl]
      simpa [capacityVec] using hres i
    | inr j =>
      rw [mulVec_constraintMatrix_inr]
      simpa [capacityVec] using hjob j

/-- Exact characterization of feasibility for `R.toPackingProblem`, matching Equation (4) (with
the per-job constraint quantified over all $j \in [n]$). -/
theorem isFeasible_toPackingProblem_iff (R : ResourceManagementInstance m n)
    (x : Fin (∑ j : Fin n, R.r j) → ℝ) :
    R.toPackingProblem.IsFeasible x ↔
      0 ≤ x ∧
        (∀ i : Fin m,
          (∑ j : Fin n, ∑ k : Fin (R.r j),
            R.a i j k * x (finSigmaFinEquiv ⟨j, k⟩) / R.w j) ≤ R.c i) ∧
        (∀ j : Fin n, (∑ k : Fin (R.r j), x (finSigmaFinEquiv ⟨j, k⟩) / R.w j) ≤ 1) := by
  rw [PackingProblem.isFeasible_def, R.isVFeasible_toPackingProblem_iff 1 x]
  simp only [one_mul]

theorem hasPositiveColEntry_constraintMatrix (R : ResourceManagementInstance m n) :
    HasPositiveColEntry R.constraintMatrix := by
  rw [hasPositiveColEntry_def]
  intro col
  refine ⟨finSumFinEquiv (Sum.inr (finSigmaFinEquiv.symm col).1), ?_⟩
  simp [constraintMatrix, R.w_pos]

end ResourceManagementInstance

private theorem finSigmaFinEquiv_lt_of_fst_lt {n : ℕ} (r : Fin n → ℕ)
    {j₁ j₂ : Fin n} (hjj : j₁.val < j₂.val) (k₁ : Fin (r j₁)) (k₂ : Fin (r j₂)) :
    (finSigmaFinEquiv ⟨j₁, k₁⟩ : ℕ) < (finSigmaFinEquiv ⟨j₂, k₂⟩ : ℕ) := by
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  have hk₁ : k₁.val < r j₁ := k₁.isLt
  let f : Fin j₂ → ℕ := fun i => r (Fin.castLE j₂.isLt.le i)
  let t₀ : Fin j₂ := ⟨j₁.val, hjj⟩
  let emb : Fin j₁ ↪ Fin j₂ :=
    ⟨fun a => ⟨a.val, Nat.lt_trans a.isLt hjj⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  have hmap : (∑ i : Fin j₁, r (Fin.castLE j₁.isLt.le i)) =
      ∑ i ∈ (univ : Finset (Fin j₁)).map emb, f i := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun a _ => congrArg r (Fin.ext rfl)
  have hsub : (univ : Finset (Fin j₁)).map emb ⊆ univ.erase t₀ := by
    intro x hx
    rcases mem_map.mp hx with ⟨a, _, rfl⟩
    exact mem_erase.mpr ⟨Fin.ne_of_val_ne (Nat.ne_of_lt a.isLt), mem_univ _⟩
  have hsum_le : ∑ i ∈ (univ : Finset (Fin j₁)).map emb, f i ≤ ∑ i ∈ univ.erase t₀, f i :=
    Finset.sum_le_sum_of_subset hsub
  have hsplit := Finset.add_sum_erase univ f (mem_univ t₀)
  have hft₀ : f t₀ = r j₁ := rfl
  calc
    (∑ i : Fin j₁, r (Fin.castLE j₁.isLt.le i)) + k₁.val
      < (∑ i : Fin j₁, r (Fin.castLE j₁.isLt.le i)) + r j₁ := Nat.add_lt_add_left hk₁ _
    _ = (∑ i ∈ (univ : Finset (Fin j₁)).map emb, f i) + f t₀ := congrArg₂ (· + ·) hmap hft₀.symm
    _ ≤ (∑ i ∈ univ.erase t₀, f i) + f t₀ := Nat.add_le_add_right hsum_le (f t₀)
    _ = ∑ i : Fin j₂, f i := by rw [add_comm, hsplit]
    _ ≤ (∑ i : Fin j₂, f i) + k₂.val := Nat.le_add_right _ _

private theorem finSigmaFinEquiv_symm_prefix_eq {n₁ n₂ : ℕ}
    {r₁ : Fin n₁ → ℕ} {r₂ : Fin n₂ → ℕ} {J : ℕ} (hJ₁ : J < n₁) (hJ₂ : J < n₂)
    (hr : ∀ t (ht₁ : t < n₁) (ht₂ : t < n₂), t ≤ J → r₁ ⟨t, ht₁⟩ = r₂ ⟨t, ht₂⟩)
    {k : ℕ} (hk₁ : k < r₁ ⟨J, hJ₁⟩)
    (p₁ : (j : Fin n₁) × Fin (r₁ j))
    (hp₁ : (finSigmaFinEquiv p₁ : ℕ) ≤ (finSigmaFinEquiv ⟨⟨J, hJ₁⟩, ⟨k, hk₁⟩⟩ : ℕ)) :
    p₁.1.val ≤ J ∧
      ∃ p₂ : (j : Fin n₂) × Fin (r₂ j),
        p₂.1.val = p₁.1.val ∧ p₂.2.val = p₁.2.val ∧
        (finSigmaFinEquiv p₂ : ℕ) = (finSigmaFinEquiv p₁ : ℕ) := by
  have hj_le : p₁.1.val ≤ J := by
    by_contra hlt
    have hgt : J < p₁.1.val := Nat.lt_of_not_ge hlt
    have hlt_eq := finSigmaFinEquiv_lt_of_fst_lt r₁ (j₁ := ⟨J, hJ₁⟩) (j₂ := p₁.1)
      hgt ⟨k, hk₁⟩ p₁.2
    exact Nat.not_le_of_gt hlt_eq hp₁
  have hj_lt₂ : p₁.1.val < n₂ := Nat.lt_of_le_of_lt hj_le hJ₂
  have hrp : r₁ p₁.1 = r₂ ⟨p₁.1.val, hj_lt₂⟩ := by
    have h := hr p₁.1.val p₁.1.isLt hj_lt₂ hj_le
    simpa only [Fin.eta] using h
  let p₂ : (j : Fin n₂) × Fin (r₂ j) := ⟨⟨p₁.1.val, hj_lt₂⟩, ⟨p₁.2.val, hrp ▸ p₁.2.isLt⟩⟩
  refine ⟨hj_le, p₂, rfl, rfl, ?_⟩
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  have hsum : (∑ i : Fin p₂.1, r₂ (Fin.castLE p₂.1.isLt.le i)) =
      ∑ i : Fin p₁.1, r₁ (Fin.castLE p₁.1.isLt.le i) := by
    refine sum_bij (fun i _ => ⟨i.val, i.isLt⟩) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · exact fun _ _ _ _ h => Fin.ext (Fin.mk.inj h)
    · exact fun b _ => ⟨⟨b.val, b.isLt⟩, mem_univ _, Fin.ext rfl⟩
    · intro i _
      have hi_le : i.val ≤ J := (Nat.lt_of_lt_of_le i.isLt hj_le).le
      exact (hr i.val (Nat.lt_trans i.isLt p₁.1.isLt) (Nat.lt_trans i.isLt hj_lt₂) hi_le).symm
  exact congrArg (· + p₁.2.val) hsum

private theorem prefixLoad_rm_eq_of_job_prefix {m n₁ n₂ : ℕ}
    {R₁ : ResourceManagementInstance m n₁} {R₂ : ResourceManagementInstance m n₂}
    {J : ℕ} (hJ₁ : J < n₁) (hJ₂ : J < n₂)
    (hr : ∀ t (ht₁ : t < n₁) (ht₂ : t < n₂), t ≤ J → R₁.r ⟨t, ht₁⟩ = R₂.r ⟨t, ht₂⟩)
    {k : ℕ} (hk₁ : k < R₁.r ⟨J, hJ₁⟩) (hk₂ : k < R₂.r ⟨J, hJ₂⟩)
    {x'₁ : Fin (∑ j, R₁.r j) → ℝ} {x'₂ : Fin (∑ j, R₂.r j) → ℝ}
    (hx' : VectorPrefixEq x'₁ x'₂ (finSigmaFinEquiv ⟨⟨J, hJ₁⟩, ⟨k, hk₁⟩⟩).val)
    {row₁ : Fin (m + n₁)} {row₂ : Fin (m + n₂)}
    (hrow : ∀ c₁ : Fin (∑ j, R₁.r j), ∀ c₂ : Fin (∑ j, R₂.r j),
      (finSigmaFinEquiv.symm c₁).1.val ≤ J →
      (finSigmaFinEquiv.symm c₂).1.val = (finSigmaFinEquiv.symm c₁).1.val →
      (finSigmaFinEquiv.symm c₂).2.val = (finSigmaFinEquiv.symm c₁).2.val →
      R₁.constraintMatrix row₁ c₁ = R₂.constraintMatrix row₂ c₂) :
    let col₁ : Fin (∑ j, R₁.r j) := finSigmaFinEquiv ⟨⟨J, hJ₁⟩, ⟨k, hk₁⟩⟩
    let col₂ : Fin (∑ j, R₂.r j) := finSigmaFinEquiv ⟨⟨J, hJ₂⟩, ⟨k, hk₂⟩⟩
    prefixLoad R₁.constraintMatrix x'₁ col₁ row₁ =
      prefixLoad R₂.constraintMatrix x'₂ col₂ row₂ := by
  dsimp only
  let pJ₁ : (j : Fin n₁) × Fin (R₁.r j) := ⟨⟨J, hJ₁⟩, ⟨k, hk₁⟩⟩
  let pJ₂ : (j : Fin n₂) × Fin (R₂.r j) := ⟨⟨J, hJ₂⟩, ⟨k, hk₂⟩⟩
  let col₁ : Fin (∑ j, R₁.r j) := finSigmaFinEquiv pJ₁
  let col₂ : Fin (∑ j, R₂.r j) := finSigmaFinEquiv pJ₂
  have hcol_eq : (col₁ : ℕ) = (col₂ : ℕ) := by
    have ⟨_, q₂, hq1, hq2, hqeq⟩ :=
      finSigmaFinEquiv_symm_prefix_eq hJ₁ hJ₂ hr hk₁ pJ₁ (le_refl _)
    have hqp : q₂ = pJ₂ := by
      rcases q₂ with ⟨j₂, k₂⟩
      have hj : j₂ = ⟨J, hJ₂⟩ := Fin.ext hq1
      subst hj
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hq2))
    rw [← hqeq, hqp]
  rw [prefixLoad_apply, prefixLoad_apply]
  refine sum_bij (fun c₁ hc₁ =>
      ⟨c₁.val, Nat.lt_of_le_of_lt
        (le_trans (mem_filter.mp hc₁).2 (le_of_eq hcol_eq)) col₂.isLt⟩) ?_ ?_ ?_ ?_
  · intro c₁ hc₁
    have hle₁ : c₁.val ≤ (col₁ : ℕ) := (mem_filter.mp hc₁).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact hle₁.trans_eq hcol_eq
  · intro _ _ _ _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro c₂ hc₂
    have hle₂ : c₂.val ≤ (col₂ : ℕ) := (mem_filter.mp hc₂).2
    have hle₁ : c₂.val ≤ (col₁ : ℕ) := hle₂.trans_eq hcol_eq.symm
    have hlt₁ : c₂.val < ∑ j, R₁.r j := Nat.lt_of_le_of_lt hle₁ col₁.isLt
    exact ⟨⟨c₂.val, hlt₁⟩, mem_filter.mpr ⟨mem_univ _, hle₁⟩, Fin.ext rfl⟩
  · intro c₁ hc₁
    have hc₁_le :
        (finSigmaFinEquiv (finSigmaFinEquiv.symm c₁) : ℕ) ≤ (finSigmaFinEquiv pJ₁ : ℕ) := by
      rw [Equiv.apply_symm_apply]
      exact (mem_filter.mp hc₁).2
    have ⟨hj_le, p₂, hp2j, hp2k, hp2eq⟩ :=
      finSigmaFinEquiv_symm_prefix_eq hJ₁ hJ₂ hr hk₁ (finSigmaFinEquiv.symm c₁) hc₁_le
    let c₂ : Fin (∑ j, R₂.r j) :=
      ⟨c₁.val, Nat.lt_of_le_of_lt
        (le_trans (mem_filter.mp hc₁).2 (le_of_eq hcol_eq)) col₂.isLt⟩
    have hc2_eq : finSigmaFinEquiv.symm c₂ = p₂ := by
      apply finSigmaFinEquiv.injective
      apply Fin.ext
      rw [Equiv.apply_symm_apply] at hp2eq ⊢
      exact hp2eq.symm
    have hmat := hrow c₁ c₂ hj_le (by rw [hc2_eq]; exact hp2j) (by rw [hc2_eq]; exact hp2k)
    have hx'_eq : x'₁ c₁ = x'₂ c₂ := by
      have hlt₂ : c₁.val < ∑ j, R₂.r j := c₂.isLt
      have hx := hx'.apply c₁.val c₁.isLt hlt₂ (mem_filter.mp hc₁).2
      simpa [c₂, Fin.eta] using hx
    rw [hmat, hx'_eq]

private theorem w_eq_of_val_eq {m n₁ n₂ : ℕ}
    {R₁ : ResourceManagementInstance m n₁} {R₂ : ResourceManagementInstance m n₂} {J : ℕ}
    (hw : ∀ t (ht₁ : t < n₁) (ht₂ : t < n₂), t ≤ J → R₁.w ⟨t, ht₁⟩ = R₂.w ⟨t, ht₂⟩)
    (j₁ : Fin n₁) (j₂ : Fin n₂) (hj : j₁.val ≤ J) (h1 : j₂.val = j₁.val) :
    R₁.w j₁ = R₂.w j₂ := by
  rcases j₁ with ⟨jv, hjv⟩
  rcases j₂ with ⟨j₂v, hj₂v⟩
  dsimp only at h1
  subst h1
  exact hw j₂v hjv hj₂v hj

private theorem a_eq_of_val_eq {m n₁ n₂ : ℕ}
    {R₁ : ResourceManagementInstance m n₁} {R₂ : ResourceManagementInstance m n₂} {J : ℕ}
    (ha : ∀ i t (ht₁ : t < n₁) (ht₂ : t < n₂), t ≤ J →
      ∀ (k₁ : Fin (R₁.r ⟨t, ht₁⟩)) (k₂ : Fin (R₂.r ⟨t, ht₂⟩)),
        k₁.val = k₂.val → R₁.a i ⟨t, ht₁⟩ k₁ = R₂.a i ⟨t, ht₂⟩ k₂)
    (i : Fin m) (j₁ : Fin n₁) (j₂ : Fin n₂) (hj : j₁.val ≤ J) (h1 : j₂.val = j₁.val)
    (k₁ : Fin (R₁.r j₁)) (k₂ : Fin (R₂.r j₂)) (h2 : k₂.val = k₁.val) :
    R₁.a i j₁ k₁ = R₂.a i j₂ k₂ := by
  rcases j₁ with ⟨jv, hjv⟩
  rcases j₂ with ⟨j₂v, hj₂v⟩
  dsimp only at h1
  subst h1
  exact ha i j₂v hjv hj₂v hj k₁ k₂ h2.symm

/-- Job-level horizon-agnostic causality of `switchingSol 1` on `ResourceManagementInstance`:
when two instances share resource capacities `c` and agree on jobs `0, ..., J` (including their
alternative counts `r`, benefits `w`, and resource requirements `a`), and when `xO₁, xO₂` and
`x'₁, x'₂` agree on the columns of jobs `0, ..., J`, the switching decisions on every alternative
of job `J` coincide regardless of future jobs `> J` or total horizons `n₁, n₂`. -/
theorem resourceManagement_switchingSol_horizon_eq_of_job_prefix_eq {m n₁ n₂ : ℕ}
    {R₁ : ResourceManagementInstance m n₁} {R₂ : ResourceManagementInstance m n₂}
    {xO₁ : Fin (∑ j, R₁.r j) → ℝ} {xO₂ : Fin (∑ j, R₂.r j) → ℝ}
    {x'₁ : Fin (∑ j, R₁.r j) → ℝ} {x'₂ : Fin (∑ j, R₂.r j) → ℝ}
    {J : ℕ} (hJ₁ : J < n₁) (hJ₂ : J < n₂) (hc : R₁.c = R₂.c)
    (hr : ∀ t (ht₁ : t < n₁) (ht₂ : t < n₂), t ≤ J → R₁.r ⟨t, ht₁⟩ = R₂.r ⟨t, ht₂⟩)
    (hw : ∀ t (ht₁ : t < n₁) (ht₂ : t < n₂), t ≤ J → R₁.w ⟨t, ht₁⟩ = R₂.w ⟨t, ht₂⟩)
    (ha : ∀ i t (ht₁ : t < n₁) (ht₂ : t < n₂), t ≤ J →
      ∀ (k₁ : Fin (R₁.r ⟨t, ht₁⟩)) (k₂ : Fin (R₂.r ⟨t, ht₂⟩)),
        k₁.val = k₂.val → R₁.a i ⟨t, ht₁⟩ k₁ = R₂.a i ⟨t, ht₂⟩ k₂)
    {k : ℕ} (hk₁ : k < R₁.r ⟨J, hJ₁⟩) (hk₂ : k < R₂.r ⟨J, hJ₂⟩)
    (hxO : xO₁ (finSigmaFinEquiv ⟨⟨J, hJ₁⟩, ⟨k, hk₁⟩⟩) =
      xO₂ (finSigmaFinEquiv ⟨⟨J, hJ₂⟩, ⟨k, hk₂⟩⟩))
    (hx' : VectorPrefixEq x'₁ x'₂ (finSigmaFinEquiv ⟨⟨J, hJ₁⟩, ⟨k, hk₁⟩⟩).val) :
    let col₁ : Fin (∑ j, R₁.r j) := finSigmaFinEquiv ⟨⟨J, hJ₁⟩, ⟨k, hk₁⟩⟩
    let col₂ : Fin (∑ j, R₂.r j) := finSigmaFinEquiv ⟨⟨J, hJ₂⟩, ⟨k, hk₂⟩⟩
    R₁.toPackingProblem.switchingSol 1 xO₁ x'₁ col₁ =
      R₂.toPackingProblem.switchingSol 1 xO₂ x'₂ col₂ := by
  classical
  dsimp only
  let col₁ : Fin (∑ j, R₁.r j) := finSigmaFinEquiv ⟨⟨J, hJ₁⟩, ⟨k, hk₁⟩⟩
  let col₂ : Fin (∑ j, R₂.r j) := finSigmaFinEquiv ⟨⟨J, hJ₂⟩, ⟨k, hk₂⟩⟩
  have hcol_eq : (col₁ : ℕ) = (col₂ : ℕ) := by
    have ⟨_, q₂, hq1, hq2, hqeq⟩ :=
      finSigmaFinEquiv_symm_prefix_eq hJ₁ hJ₂ hr hk₁ ⟨⟨J, hJ₁⟩, ⟨k, hk₁⟩⟩ (le_refl _)
    have hqp : q₂ = ⟨⟨J, hJ₂⟩, ⟨k, hk₂⟩⟩ := by
      rcases q₂ with ⟨j₂, k₂⟩
      have hj : j₂ = ⟨J, hJ₂⟩ := Fin.ext hq1
      subst hj
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hq2))
    rw [← hqeq, hqp]
  have hx'k : x'₁ col₁ = x'₂ col₂ := by
    have hlt₂ : col₁.val < ∑ j, R₂.r j := by rw [hcol_eq]; exact col₂.isLt
    have h := hx'.apply col₁.val col₁.isLt hlt₂ (le_refl _)
    have hcol2_mk : (⟨col₁.val, hlt₂⟩ : Fin (∑ j, R₂.r j)) = col₂ := Fin.ext hcol_eq
    rwa [Fin.eta, hcol2_mk] at h
  have hrow_inl : ∀ i : Fin m,
      prefixLoad R₁.constraintMatrix x'₁ col₁ (finSumFinEquiv (Sum.inl i)) =
        prefixLoad R₂.constraintMatrix x'₂ col₂ (finSumFinEquiv (Sum.inl i)) := by
    intro i
    refine prefixLoad_rm_eq_of_job_prefix hJ₁ hJ₂ hr hk₁ hk₂ hx' fun c₁ c₂ hj h1 h2 => ?_
    simp only [ResourceManagementInstance.constraintMatrix, Equiv.symm_apply_apply]
    have hw_eq := w_eq_of_val_eq hw _ _ hj h1
    have ha_eq := a_eq_of_val_eq ha i _ _ hj h1 _ _ h2
    rw [ha_eq, hw_eq]
  have hrow_inr_le : ∀ j₁ : Fin n₁, ∀ j₂ : Fin n₂, j₁.val = j₂.val → j₁.val ≤ J →
      prefixLoad R₁.constraintMatrix x'₁ col₁ (finSumFinEquiv (Sum.inr j₁)) =
        prefixLoad R₂.constraintMatrix x'₂ col₂ (finSumFinEquiv (Sum.inr j₂)) := by
    intro j₁ j₂ hj_eq _
    refine prefixLoad_rm_eq_of_job_prefix hJ₁ hJ₂ hr hk₁ hk₂ hx' fun c₁ c₂ hc1 h1 _ => ?_
    simp only [ResourceManagementInstance.constraintMatrix, Equiv.symm_apply_apply]
    have hjeq : ((finSigmaFinEquiv.symm c₁).1 = j₁) ↔ ((finSigmaFinEquiv.symm c₂).1 = j₂) := by
      simp [Fin.ext_iff, h1, hj_eq]
    have hw_eq := w_eq_of_val_eq hw _ _ hc1 h1
    simp only [hjeq, hw_eq]
  have hrow_inr_gt : ∀ {n : ℕ} (R : ResourceManagementInstance m n)
      {J0 : ℕ} (hJ0 : J0 < n) {k0 : ℕ} (hk0 : k0 < R.r ⟨J0, hJ0⟩)
      (x' : Fin (∑ j, R.r j) → ℝ) (j : Fin n), J0 < j.val →
      prefixLoad R.constraintMatrix x' (finSigmaFinEquiv ⟨⟨J0, hJ0⟩, ⟨k0, hk0⟩⟩)
        (finSumFinEquiv (Sum.inr j)) = 0 := by
    intro n R J0 hJ0 k0 hk0 x' j hj
    rw [prefixLoad_apply]
    refine sum_eq_zero fun c hc => ?_
    have hc_le : (finSigmaFinEquiv (finSigmaFinEquiv.symm c) : ℕ) ≤
        (finSigmaFinEquiv ⟨⟨J0, hJ0⟩, ⟨k0, hk0⟩⟩ : ℕ) := by
      rw [Equiv.apply_symm_apply]
      exact (mem_filter.mp hc).2
    have hfst : (finSigmaFinEquiv.symm c).1.val ≤ J0 := by
      by_contra hlt
      have hgt := finSigmaFinEquiv_lt_of_fst_lt R.r (j₁ := ⟨J0, hJ0⟩)
        (j₂ := (finSigmaFinEquiv.symm c).1) (Nat.lt_of_not_ge hlt) ⟨k0, hk0⟩
        (finSigmaFinEquiv.symm c).2
      exact Nat.not_le_of_gt hgt hc_le
    have hne : (finSigmaFinEquiv.symm c).1 ≠ j := fun h => by omega
    simp [ResourceManagementInstance.constraintMatrix, hne]
  have hpref : R₁.toPackingProblem.IsPrefixFeasible 1 x'₁ col₁ ↔
      R₂.toPackingProblem.IsPrefixFeasible 1 x'₂ col₂ := by
    simp only [PackingProblem.isPrefixFeasible_iff, ResourceManagementInstance.toPackingProblem_A,
      ResourceManagementInstance.toPackingProblem_b, one_mul]
    constructor
    · intro h row₂
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective row₂
      cases s with
      | inl i =>
        have hi := h (finSumFinEquiv (Sum.inl i))
        rw [hrow_inl i] at hi
        dsimp only [ResourceManagementInstance.capacityVec] at hi ⊢
        rw [Equiv.symm_apply_apply] at hi ⊢
        dsimp only at hi ⊢
        rwa [← hc]
      | inr j₂ =>
        dsimp only [ResourceManagementInstance.capacityVec]
        rw [Equiv.symm_apply_apply]
        by_cases hj₂ : j₂.val ≤ J
        · have hj₁ : j₂.val < n₁ := Nat.lt_of_le_of_lt hj₂ hJ₁
          have h1 := h (finSumFinEquiv (Sum.inr ⟨j₂.val, hj₁⟩))
          rw [hrow_inr_le ⟨j₂.val, hj₁⟩ j₂ rfl hj₂] at h1
          dsimp only [ResourceManagementInstance.capacityVec] at h1
          rw [Equiv.symm_apply_apply] at h1
          exact h1
        · rw [hrow_inr_gt R₂ hJ₂ hk₂ x'₂ j₂ (Nat.lt_of_not_ge hj₂)]
          exact zero_le_one
    · intro h row₁
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective row₁
      cases s with
      | inl i =>
        have hi := h (finSumFinEquiv (Sum.inl i))
        rw [← hrow_inl i] at hi
        dsimp only [ResourceManagementInstance.capacityVec] at hi ⊢
        rw [Equiv.symm_apply_apply] at hi ⊢
        dsimp only at hi ⊢
        rwa [hc]
      | inr j₁ =>
        dsimp only [ResourceManagementInstance.capacityVec]
        rw [Equiv.symm_apply_apply]
        by_cases hj₁ : j₁.val ≤ J
        · have hj₂ : j₁.val < n₂ := Nat.lt_of_le_of_lt hj₁ hJ₂
          have h2 := h (finSumFinEquiv (Sum.inr ⟨j₁.val, hj₂⟩))
          rw [← hrow_inr_le j₁ ⟨j₁.val, hj₂⟩ rfl hj₁] at h2
          dsimp only [ResourceManagementInstance.capacityVec] at h2
          rw [Equiv.symm_apply_apply] at h2
          exact h2
        · rw [hrow_inr_gt R₁ hJ₁ hk₁ x'₁ j₁ (Nat.lt_of_not_ge hj₁)]
          exact zero_le_one
  simp only [PackingProblem.switchingSol_apply]
  change @ite ℝ (R₁.toPackingProblem.IsPrefixFeasible 1 x'₁ col₁) _ _ _ =
    @ite ℝ (R₂.toPackingProblem.IsPrefixFeasible 1 x'₂ col₂) _ _ _
  by_cases h1 : R₁.toPackingProblem.IsPrefixFeasible 1 x'₁ col₁
  · have h2 : R₂.toPackingProblem.IsPrefixFeasible 1 x'₂ col₂ := hpref.mp h1
    simp only [h1, h2, ↓reduceIte]
    rw [hxO, hx'k]
  · have h2 : ¬ R₂.toPackingProblem.IsPrefixFeasible 1 x'₂ col₂ := fun h => h1 (hpref.mpr h)
    simp only [h1, h2, ↓reduceIte, hxO]

/-- Corollary 7 (`arXiv_applications.tex:86–88`): given any $\alpha$-competitive ($1$-feasible)
online resource management subroutine `xO` and advice $x' \ge 0$,
`R.toPackingProblem.switchingSol 1 xO x'` is $(2, 1)$-consistent, $2\alpha$-robust, and
$(3/2)$-feasible. -/
theorem cor_online_resource_management {m n : ℕ} (R : ResourceManagementInstance m n) {α : ℝ}
    {xO x' : Fin (∑ j : Fin n, R.r j) → ℝ}
    (hxO : R.toPackingProblem.IsCompetitiveFeasible α 1 xO) (hx' : 0 ≤ x') :
    R.toPackingProblem.IsConsistentRobustFeasible 2 1 (2 * α) (3 / 2) x'
      (R.toPackingProblem.switchingSol 1 xO x') := by
  have h := R.toPackingProblem.switchingSol_isConsistentRobustFeasible hxO hx'
  convert h using 2
  ring

/-! ### Non-Vacuity Witnesses (Including Heterogeneous Alternative Counts) -/

/-- Concrete $2$-item online fractional knapsack benchmark ($v = (2, 3)$, $w = (1, 2)$, $C = 2$). -/
def benchmarkKnapsack : KnapsackInstance 2 where
  v := fun j => if j = 0 then 2 else 3
  w := fun j => if j = 0 then 1 else 2
  C := 2
  v_pos := by intro j; fin_cases j <;> norm_num
  w_nonneg := by intro j; fin_cases j <;> norm_num
  C_pos := by norm_num

/-- Concrete $1$-competitive $1$-feasible solution `(4, 0)` for `benchmarkKnapsack`. -/
def benchmarkKnapsackOnlineSol : Fin 2 → ℝ :=
  fun j => if j = 0 then 4 else 0

/-- Concrete advice `(0, 3)` for `benchmarkKnapsack`. -/
def benchmarkKnapsackAdvice : Fin 2 → ℝ :=
  fun j => if j = 0 then 0 else 3

/-- Concrete $2$-resource, $2$-job online resource management benchmark with heterogeneous
alternative counts `r = [2, 3]` ($5$ variables total). -/
def benchmarkResourceManagement : ResourceManagementInstance 2 2 where
  r := fun j => if j = 0 then 2 else 3
  c := fun _ => 4
  w := fun j => if j = 0 then 2 else 3
  a := fun i j k => if i = 0 ∧ j = 0 ∧ k.val = 0 then 1 else 2
  c_pos := by intro _; norm_num
  w_pos := by intro j; fin_cases j <;> norm_num
  a_nonneg := by
    intro i j k
    by_cases h : i = 0 ∧ j = 0 ∧ k.val = 0 <;> simp only [h, ↓reduceIte] <;> norm_num

/-- Concrete $1$-competitive $1$-feasible online solution for `benchmarkResourceManagement`:
allocates $2$ units to `(0, 0)` and $3$ units to `(1, 0)` for total benefit $5$. -/
noncomputable def benchmarkRMOnlineSol :
    Fin (∑ j : Fin 2, benchmarkResourceManagement.r j) → ℝ :=
  fun col =>
    let jk := finSigmaFinEquiv.symm col
    if jk.1 = 0 ∧ jk.2.val = 0 then 2
    else if jk.1 = 1 ∧ jk.2.val = 0 then 3
    else 0

private theorem benchmarkRMOnlineSol_apply (j : Fin 2)
    (k : Fin (benchmarkResourceManagement.r j)) :
    benchmarkRMOnlineSol (finSigmaFinEquiv ⟨j, k⟩) =
      if j = 0 ∧ k.val = 0 then 2 else if j = 1 ∧ k.val = 0 then 3 else 0 := by
  dsimp [benchmarkRMOnlineSol]
  rw [Equiv.symm_apply_apply]

private theorem benchmarkRM_c (i : Fin 2) : benchmarkResourceManagement.c i = 4 := rfl
private theorem benchmarkRM_w0 : benchmarkResourceManagement.w 0 = 2 := rfl
private theorem benchmarkRM_w1 : benchmarkResourceManagement.w 1 = 3 := rfl
private theorem benchmarkRM_a (i j : Fin 2) (k : Fin (benchmarkResourceManagement.r j)) :
    benchmarkResourceManagement.a i j k =
      if i = 0 ∧ j = 0 ∧ k.val = 0 then 1 else 2 := rfl

/-- Concrete non-negative advice for `benchmarkResourceManagement`. -/
noncomputable def benchmarkRMAdvice :
    Fin (∑ j : Fin 2, benchmarkResourceManagement.r j) → ℝ :=
  fun col =>
    let jk := finSigmaFinEquiv.symm col
    if jk.1 = 0 ∧ jk.2.val = 1 then 2
    else if jk.1 = 1 ∧ jk.2.val = 1 then 1
    else 0

/-- Joint non-trivial non-vacuity witness for `KnapsackInstance` and heterogeneous
`ResourceManagementInstance` (`r = [2, 3]`), establishing `1`-competitiveness,
`(2, 1)`-consistency, `2`-robustness, and `(3/2)`-feasibility. -/
theorem benchmarkKnapsack_and_resourceManagement_nonvacuous :
    benchmarkKnapsack.toPackingProblem.IsCompetitiveFeasible 1 1 benchmarkKnapsackOnlineSol ∧
    benchmarkKnapsack.toPackingProblem.IsConsistentRobustFeasible 2 1 2 (3 / 2)
      benchmarkKnapsackAdvice
      (benchmarkKnapsack.toPackingProblem.switchingSol 1
        benchmarkKnapsackOnlineSol benchmarkKnapsackAdvice) ∧
    benchmarkResourceManagement.toPackingProblem.IsCompetitiveFeasible 1 1 benchmarkRMOnlineSol ∧
    benchmarkResourceManagement.toPackingProblem.IsConsistentRobustFeasible 2 1 2 (3 / 2)
      benchmarkRMAdvice
      (benchmarkResourceManagement.toPackingProblem.switchingSol 1
        benchmarkRMOnlineSol benchmarkRMAdvice) := by
  have hK_feas : benchmarkKnapsack.toPackingProblem.IsVFeasible 1 benchmarkKnapsackOnlineSol := by
    rw [← PackingProblem.isFeasible_def, benchmarkKnapsack.isFeasible_toPackingProblem_iff]
    refine ⟨fun j => by fin_cases j <;> norm_num [benchmarkKnapsackOnlineSol], ?_⟩
    simp [Fin.sum_univ_two, benchmarkKnapsack, benchmarkKnapsackOnlineSol]
    norm_num
  have hK_bound : ∀ x, benchmarkKnapsack.toPackingProblem.IsFeasible x →
      benchmarkKnapsack.toPackingProblem.f x ≤ 4 := by
    intro x hx
    rw [benchmarkKnapsack.isFeasible_toPackingProblem_iff] at hx
    rcases hx with ⟨hx0, hcap⟩
    have hx_0 : 0 ≤ x 0 := hx0 0
    have hx_1 : 0 ≤ x 1 := hx0 1
    simp only [Fin.sum_univ_two, benchmarkKnapsack, ↓reduceIte, Fin.isValue,
      one_ne_zero] at hcap
    have hobj : benchmarkKnapsack.toPackingProblem.f x = x 0 + x 1 := by
      simp [linearPackingObj_apply, Fin.sum_univ_two]
    linarith
  have hK_opt : benchmarkKnapsack.toPackingProblem.opt ≤ 4 :=
    benchmarkKnapsack.toPackingProblem.opt_le hK_bound
  have hK_f : benchmarkKnapsack.toPackingProblem.f benchmarkKnapsackOnlineSol = 4 := by
    simp [linearPackingObj_apply, benchmarkKnapsackOnlineSol]
  have hK_comp : benchmarkKnapsack.toPackingProblem.IsCompetitiveFeasible 1 1
      benchmarkKnapsackOnlineSol := by
    refine PackingProblem.IsCompetitiveFeasible.mk' zero_lt_one zero_le_one hK_feas ?_
      fun x hx => ?_
    · rw [div_one, hK_f]; exact hK_opt
    · rw [div_one, hK_f]; exact hK_bound x hx
  have hK_adv : 0 ≤ benchmarkKnapsackAdvice := fun j => by
    fin_cases j <;> norm_num [benchmarkKnapsackAdvice]
  have hK_sw := cor_online_knapsack benchmarkKnapsack hK_comp hK_adv
  have hK_sw' : benchmarkKnapsack.toPackingProblem.IsConsistentRobustFeasible 2 1 2 (3 / 2)
      benchmarkKnapsackAdvice
      (benchmarkKnapsack.toPackingProblem.switchingSol 1
        benchmarkKnapsackOnlineSol benchmarkKnapsackAdvice) := by
    convert hK_sw using 2; norm_num
  have hRM_feas : benchmarkResourceManagement.toPackingProblem.IsVFeasible 1
      benchmarkRMOnlineSol := by
    rw [← PackingProblem.isFeasible_def,
      benchmarkResourceManagement.isFeasible_toPackingProblem_iff]
    refine ⟨fun col => ?_, fun i => ?_, fun j => ?_⟩
    · dsimp [benchmarkRMOnlineSol]
      split_ifs <;> norm_num
    · rw [Fin.sum_univ_two]
      simp_rw [benchmarkRMOnlineSol_apply, benchmarkRM_a, benchmarkRM_c]
      fin_cases i
      · change (∑ k : Fin 2, ((if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 0 ∧ k.val = 0 then (1 : ℝ)
            else 2) * (if (0 : Fin 2) = 0 ∧ k.val = 0 then 2
            else if (0 : Fin 2) = 1 ∧ k.val = 0 then 3 else 0)) /
            benchmarkResourceManagement.w 0) +
          (∑ k : Fin 3, ((if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 0 ∧ k.val = 0 then (1 : ℝ)
            else 2) * (if (1 : Fin 2) = 0 ∧ k.val = 0 then 2
            else if (1 : Fin 2) = 1 ∧ k.val = 0 then 3 else 0)) /
            benchmarkResourceManagement.w 1) ≤ 4
        rw [Fin.sum_univ_two, Fin.sum_univ_three, benchmarkRM_w0, benchmarkRM_w1]
        norm_num
      · change (∑ k : Fin 2, ((if (1 : Fin 2) = 0 ∧ (0 : Fin 2) = 0 ∧ k.val = 0 then (1 : ℝ)
            else 2) * (if (0 : Fin 2) = 0 ∧ k.val = 0 then 2
            else if (0 : Fin 2) = 1 ∧ k.val = 0 then 3 else 0)) /
            benchmarkResourceManagement.w 0) +
          (∑ k : Fin 3, ((if (1 : Fin 2) = 0 ∧ (1 : Fin 2) = 0 ∧ k.val = 0 then (1 : ℝ)
            else 2) * (if (1 : Fin 2) = 0 ∧ k.val = 0 then 2
            else if (1 : Fin 2) = 1 ∧ k.val = 0 then 3 else 0)) /
            benchmarkResourceManagement.w 1) ≤ 4
        rw [Fin.sum_univ_two, Fin.sum_univ_three, benchmarkRM_w0, benchmarkRM_w1]
        norm_num
    · fin_cases j
      · simp_rw [benchmarkRMOnlineSol_apply]
        change (∑ k : Fin 2, (if (0 : Fin 2) = 0 ∧ k.val = 0 then (2 : ℝ)
          else if (0 : Fin 2) = 1 ∧ k.val = 0 then 3 else 0) /
          benchmarkResourceManagement.w 0) ≤ 1
        rw [Fin.sum_univ_two, benchmarkRM_w0]
        simp
      · simp_rw [benchmarkRMOnlineSol_apply]
        change (∑ k : Fin 3, (if (1 : Fin 2) = 0 ∧ k.val = 0 then (2 : ℝ)
          else if (1 : Fin 2) = 1 ∧ k.val = 0 then 3 else 0) /
          benchmarkResourceManagement.w 1) ≤ 1
        rw [Fin.sum_univ_three, benchmarkRM_w1]
        simp
  have hRM_bound : ∀ x, benchmarkResourceManagement.toPackingProblem.IsFeasible x →
      benchmarkResourceManagement.toPackingProblem.f x ≤ 5 := by
    intro x hx
    rw [benchmarkResourceManagement.isFeasible_toPackingProblem_iff] at hx
    rcases hx with ⟨hx0, _, hjob⟩
    have hj0 := hjob 0
    have hj1 := hjob 1
    simp only [benchmarkResourceManagement, ↓reduceIte, Fin.isValue, one_ne_zero] at hj0 hj1
    rw [benchmarkResourceManagement.toPackingProblem_f_sigma, Fin.sum_univ_two]
    have h0 : ∑ k : Fin (benchmarkResourceManagement.r 0),
        x (finSigmaFinEquiv ⟨0, k⟩) ≤ 2 := by
      change ∑ k : Fin 2, x (finSigmaFinEquiv ⟨0, k⟩) ≤ 2
      have hj0' : ∑ k : Fin 2, x (finSigmaFinEquiv ⟨0, k⟩) / 2 ≤ 1 := hj0
      rw [Fin.sum_univ_two] at hj0' ⊢
      linarith
    have h1 : ∑ k : Fin (benchmarkResourceManagement.r 1),
        x (finSigmaFinEquiv ⟨1, k⟩) ≤ 3 := by
      change ∑ k : Fin 3, x (finSigmaFinEquiv ⟨1, k⟩) ≤ 3
      have hj1' : ∑ k : Fin 3, x (finSigmaFinEquiv ⟨1, k⟩) / 3 ≤ 1 := hj1
      rw [Fin.sum_univ_three] at hj1' ⊢
      linarith
    linarith
  have hRM_opt : benchmarkResourceManagement.toPackingProblem.opt ≤ 5 :=
    benchmarkResourceManagement.toPackingProblem.opt_le hRM_bound
  have hRM_f : benchmarkResourceManagement.toPackingProblem.f benchmarkRMOnlineSol = 5 := by
    rw [benchmarkResourceManagement.toPackingProblem_f_sigma, Fin.sum_univ_two]
    simp_rw [benchmarkRMOnlineSol_apply]
    change (∑ k : Fin 2, if (0 : Fin 2) = 0 ∧ k.val = 0 then (2 : ℝ)
        else if (0 : Fin 2) = 1 ∧ k.val = 0 then 3 else 0) +
      (∑ k : Fin 3, if (1 : Fin 2) = 0 ∧ k.val = 0 then (2 : ℝ)
        else if (1 : Fin 2) = 1 ∧ k.val = 0 then 3 else 0) = 5
    rw [Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num
  have hRM_comp : benchmarkResourceManagement.toPackingProblem.IsCompetitiveFeasible 1 1
      benchmarkRMOnlineSol := by
    refine PackingProblem.IsCompetitiveFeasible.mk' zero_lt_one zero_le_one hRM_feas ?_
      fun x hx => ?_
    · rw [div_one, hRM_f]; exact hRM_opt
    · rw [div_one, hRM_f]; exact hRM_bound x hx
  have hRM_adv : 0 ≤ benchmarkRMAdvice := fun col => by
    dsimp [benchmarkRMAdvice]
    split_ifs <;> norm_num
  have hRM_sw := cor_online_resource_management benchmarkResourceManagement hRM_comp hRM_adv
  have hRM_sw' : benchmarkResourceManagement.toPackingProblem.IsConsistentRobustFeasible 2 1 2
      (3 / 2) benchmarkRMAdvice
      (benchmarkResourceManagement.toPackingProblem.switchingSol 1
        benchmarkRMOnlineSol benchmarkRMAdvice) := by
    convert hRM_sw using 2; norm_num
  exact ⟨hK_comp, hK_sw', hRM_comp, hRM_sw'⟩

end Papers.arxiv_2406_03574
