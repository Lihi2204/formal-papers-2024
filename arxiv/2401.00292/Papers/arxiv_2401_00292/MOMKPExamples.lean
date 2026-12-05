module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Filcek, Janusz Miroforidis, "A
   general framework for providing interval representations of Pareto optimal outcomes for
   large-scale bi- and tri-criteria MIP problems", arXiv:2401.00292,
   https://arxiv.org/abs/2401.00292. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00292.SurrogateAndChute

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Multi-Objective 0-1 Knapsack Formulation, Finite Solver, and Concrete Witnesses

This module formalizes Section 5 of Filcek and Miroforidis
(`arXiv:2401.00292`), instantiating the general framework on the Multi-Objective Multidimensional
0-1 Knapsack Problem (`MOMKP`, `\eqref{eq6.1}`) with zero unproved callbacks:

- **`MOMKPInstance` and embedding into `MOMIPProblem`**: `MOMKPInstance`,
  `MOMKPInstance.toMOMIP`, `MOMKPInstance.feasibleSet`, `MOMKPInstance.mem_feasibleSet_toMOMIP_iff`,
  `MOMKPInstance.toMOMIP_feasibleSet_finite`, and objective bounds
  `MOMKPInstance.f_nonneg_of_feasible` / `MOMKPInstance.f_le_sum_c_of_feasible`.
- **MOMKP surrogate relaxation and computable finite solver**: `MOMKPInstance.surrogateSet`,
  `MOMKPInstance.toMOMIP_feasibleSet_subset_surrogateSet`, `MOMKPInstance.solveOnFinset`, and
  `MOMKPInstance.solveMOMKP` over `{0, 1}^n` with proved `IsMinOn` optimality.
- **Concrete bi- and tri-criteria witnesses (Section 5.3–5.5)**:
  - `gammaNonmono_chute1_strict_worsening`: a bounded 0-1 bi-criteria MOMKP where increasing
    `\gamma` from `2` to `3` strictly worsens `U_0` (`19` to `22`) and `G_{P_{sub}, 0}`
    (Section 5.5).
  - `chute2_strictly_tighter_than_chute1`: a bounded 0-1 bi-criteria MOMKP where `Chute2` yields a
    strictly tighter upper bound (`12 < 14`) and smaller suboptimality gap than `Chute1`.
  - `triCriteria_chute_witness`: a bounded 0-1 tri-criteria (`k = 3`) MOMKP instantiating `Chute`
    with nonempty lower and upper shells and verified interval containment.
- **Concrete `README.md#formalization-notes` MOMKP counterexamples**:
  - `erratum1_momkp_raw_probe_zero`: bounded 0-1 tri-criteria MOMKP exhibiting `\lambda'_1 = 0` in
    raw `FindUpperShell` (Section 4.1 line 6 vs strict positivity claim).
  - `erratum2_momkp_raw_upperBound_gt_yStar`: bounded 0-1 bi-criteria MOMKP exhibiting
    `U_0 = 20 > 11 = y*_0` in raw `FindUpperShell` (Section 4.1 line 13 vs `U_{\bar{l}} < y^*`).

## Source correspondence

- `\label{MOMKP}`, `\label{eq6.1}`: `MOMKPInstance`, `MOMKPInstance.toMOMIP`,
  `MOMKPInstance.mem_feasibleSet_toMOMIP_iff`, `MOMKPInstance.toMOMIP_feasibleSet_finite`.
- `\label{exp_setting}`, `\label{discussion}`:
  `MOMKPInstance.solveMOMKP`, `gammaNonmono_chute1_strict_worsening`,
  `chute2_strictly_tighter_than_chute1`, `triCriteria_chute_witness`.
- `README.md#formalization-notes` counterexamples: `erratum1_momkp_raw_probe_zero`,
  `erratum2_momkp_raw_upperBound_gt_yStar`.

## Formalization Notes

See `README.md#formalization-notes` for the two Section 4.1 `FindUpperShell` discrepancies witnessed
here on bounded
0-1 MOMKP instances (`erratum1_momkp_raw_probe_zero`, `erratum2_momkp_raw_upperBound_gt_yStar`).
-/

@[expose] public section

namespace Papers.arxiv_2401_00292

open Multiobjective

/-! ### MOMKP (`\eqref{eq6.1}`) and embedding into `MOMIPProblem` -/

/-- A Multi-Objective Multidimensional 0-1 Knapsack Problem (`MOMKP`, `\eqref{eq6.1}`) with `n`
binary items, `m` knapsack constraints `∑_j a_{p, j} x_j ≤ b_p`, and `k` linear objectives
`∑_j c_{l, j} x_j`. -/
@[ext]
structure MOMKPInstance where
  /-- Number of binary decision variables `x_j ∈ {0, 1}`. -/
  n : ℕ
  /-- Number of knapsack constraints. -/
  m : ℕ
  /-- Number of objective functions. -/
  k : ℕ
  /-- Objective profit coefficients `c_{l, j}`. -/
  c : Fin k → Fin n → ℝ
  /-- Constraint weight coefficients `a_{p, j}`. -/
  a : Fin m → Fin n → ℝ
  /-- Knapsack capacities `b_p`. -/
  b : Fin m → ℝ

namespace MOMKPInstance

/-- Standing nonnegativity and dimension assumptions for MOMKP (`k ≥ 2`, `m ≥ 1`, `n ≥ 1`,
`c_{l, j} ≥ 0`, `a_{p, j} ≥ 0`). -/
def IsStandard (K : MOMKPInstance) : Prop :=
  0 < K.n ∧ 1 ≤ K.m ∧ 2 ≤ K.k ∧ (∀ l j, 0 ≤ K.c l j) ∧ ∀ p j, 0 ≤ K.a p j

/-- Definitional equality for `MOMKPInstance.IsStandard`. -/
theorem isStandard_def (K : MOMKPInstance) :
    K.IsStandard =
      (0 < K.n ∧ 1 ≤ K.m ∧ 2 ≤ K.k ∧ (∀ l j, 0 ≤ K.c l j) ∧ ∀ p j, 0 ≤ K.a p j) := rfl

/-- Logical characterization of `MOMKPInstance.IsStandard`. -/
@[simp, grind =]
theorem isStandard_iff {K : MOMKPInstance} :
    K.IsStandard ↔
      0 < K.n ∧ 1 ≤ K.m ∧ 2 ≤ K.k ∧ (∀ l j, 0 ≤ K.c l j) ∧ ∀ p j, 0 ≤ K.a p j := Iff.rfl

/-- Cast a vector `Fin n → ℝ` into `Fin (0 + n) → ℝ` (`MOMIPProblem` with `n₁ = 0, n₂ = n`). -/
def embedVec {n : ℕ} (x : Fin n → ℝ) : Fin (0 + n) → ℝ :=
  fun i ↦ x (i.cast (Nat.zero_add n))

/-- Project a vector `Fin (0 + n) → ℝ` onto `Fin n → ℝ`. -/
def projVec {n : ℕ} (x : Fin (0 + n) → ℝ) : Fin n → ℝ :=
  fun j ↦ x (j.cast (Nat.zero_add n).symm)

@[simp]
theorem projVec_embedVec {n : ℕ} (x : Fin n → ℝ) : projVec (embedVec x) = x := by
  ext j
  rfl

@[simp]
theorem embedVec_projVec {n : ℕ} (x : Fin (0 + n) → ℝ) : embedVec (projVec x) = x := by
  ext i
  rfl

/-- The binary lattice `{0, 1}^n` inside `Fin n → ℝ`. -/
def binaryPoints (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ j : Fin n, x j = 0 ∨ x j = 1}

/-- Definitional equality for `MOMKPInstance.binaryPoints`. -/
theorem binaryPoints_def (n : ℕ) :
    binaryPoints n = {x : Fin n → ℝ | ∀ j : Fin n, x j = 0 ∨ x j = 1} := rfl

/-- Membership characterization for `MOMKPInstance.binaryPoints`. -/
@[simp, grind =]
theorem mem_binaryPoints_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ binaryPoints n ↔ ∀ j : Fin n, x j = 0 ∨ x j = 1 := Iff.rfl

/-- Feasible set `X₀` of an `MOMKPInstance` (`x ∈ {0, 1}^n` and `∑_j a_{p, j} x_j ≤ b_p`). -/
def feasibleSet (K : MOMKPInstance) : Set (Fin (0 + K.n) → ℝ) :=
  {x | projVec x ∈ binaryPoints K.n ∧
    ∀ p : Fin K.m, ∑ j : Fin K.n, K.a p j * projVec x j ≤ K.b p}

/-- Definitional equality for `MOMKPInstance.feasibleSet`. -/
theorem feasibleSet_def (K : MOMKPInstance) :
    K.feasibleSet =
      {x | projVec x ∈ binaryPoints K.n ∧
        ∀ p : Fin K.m, ∑ j : Fin K.n, K.a p j * projVec x j ≤ K.b p} := rfl

/-- Membership characterization for `MOMKPInstance.feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {K : MOMKPInstance} {x : Fin (0 + K.n) → ℝ} :
    x ∈ K.feasibleSet ↔
      projVec x ∈ binaryPoints K.n ∧
        ∀ p : Fin K.m, ∑ j : Fin K.n, K.a p j * projVec x j ≤ K.b p := Iff.rfl

/-- Constraint map `g_p(x)` for `K.toMOMIP`: `m` knapsack constraints followed by `x_j ≤ 1` and
`-x_j ≤ 0`. -/
def toMOMIP_g (K : MOMKPInstance) (p : Fin (K.m + 2 * K.n)) (x : Fin (0 + K.n) → ℝ) : ℝ :=
  if h₁ : p.val < K.m then
    ∑ j : Fin K.n, K.a ⟨p.val, h₁⟩ j * projVec x j
  else if h₂ : p.val < K.m + K.n then
    projVec x ⟨p.val - K.m, by omega⟩
  else
    -projVec x ⟨p.val - (K.m + K.n), by omega⟩

/-- Right-hand side `b_p` for `K.toMOMIP`. -/
def toMOMIP_b (K : MOMKPInstance) (p : Fin (K.m + 2 * K.n)) : ℝ :=
  if h₁ : p.val < K.m then K.b ⟨p.val, h₁⟩
  else if _h₂ : p.val < K.m + K.n then 1
  else 0

/-- Objective map `f_l(x)` for `K.toMOMIP`. -/
def toMOMIP_f (K : MOMKPInstance) (l : Fin K.k) (x : Fin (0 + K.n) → ℝ) : ℝ :=
  ∑ j : Fin K.n, K.c l j * projVec x j

/-- Embed an `MOMKPInstance` into `MOMIPProblem` with `n₁ = 0`, `n₂ = K.n`, and `K.m + 2 * K.n`
constraints (the `m` knapsack constraints plus `0 ≤ x_j ≤ 1`). -/
@[reducible]
def toMOMIP (K : MOMKPInstance) : MOMIPProblem where
  n₁ := 0
  n₂ := K.n
  m := K.m + 2 * K.n
  k := K.k
  g := K.toMOMIP_g
  b := K.toMOMIP_b
  f := K.toMOMIP_f

@[simp] theorem toMOMIP_n₁ (K : MOMKPInstance) : K.toMOMIP.n₁ = 0 := rfl
@[simp] theorem toMOMIP_n₂ (K : MOMKPInstance) : K.toMOMIP.n₂ = K.n := rfl
@[simp] theorem toMOMIP_m (K : MOMKPInstance) : K.toMOMIP.m = K.m + 2 * K.n := rfl
@[simp] theorem toMOMIP_k (K : MOMKPInstance) : K.toMOMIP.k = K.k := rfl
@[simp] theorem toMOMIP_f_eq (K : MOMKPInstance) (l : Fin K.k) (x : Fin (0 + K.n) → ℝ) :
    K.toMOMIP.f l x = ∑ j : Fin K.n, K.c l j * projVec x j := rfl

/-- Exact equivalence between `K.toMOMIP.feasibleSet` and `K.feasibleSet`. -/
theorem mem_feasibleSet_toMOMIP_iff {K : MOMKPInstance} {x : Fin (0 + K.n) → ℝ} :
    x ∈ K.toMOMIP.feasibleSet ↔ x ∈ K.feasibleSet := by
  rw [MOMIPProblem.mem_feasibleSet_iff, mem_feasibleSet_iff]
  constructor
  · rintro ⟨hx_dom, hxg⟩
    refine ⟨fun j ↦ ?_, fun p ↦ ?_⟩
    · have hj_dom := (MOMIPProblem.mem_domain_iff.mp hx_dom) (j.cast (Nat.zero_add K.n).symm)
        (by simp)
      obtain ⟨z, hz⟩ := hj_dom
      have hz_eq : projVec x j = (z : ℝ) := hz.symm
      have hle1 : projVec x j ≤ 1 := by
        have hp := hxg ⟨K.m + j.val, by simp; omega⟩
        simp only [toMOMIP_g, toMOMIP_b, show ¬ (K.m + j.val < K.m) by omega,
          ↓reduceDIte, show K.m + j.val < K.m + K.n by omega] at hp
        simpa [show K.m + j.val - K.m = j.val by omega] using hp
      have hge0 : 0 ≤ projVec x j := by
        have hp := hxg ⟨K.m + K.n + j.val, by simp; omega⟩
        simp only [toMOMIP_g, toMOMIP_b, show ¬ (K.m + K.n + j.val < K.m) by omega,
          ↓reduceDIte, show ¬ (K.m + K.n + j.val < K.m + K.n) by omega] at hp
        have hneg : -projVec x j ≤ 0 := by
          simpa [show K.m + K.n + j.val - (K.m + K.n) = j.val by omega] using hp
        linarith
      rw [hz_eq] at hle1 hge0
      have hz_ge : (0 : ℤ) ≤ z := Int.cast_nonneg_iff.mp hge0
      have hz_le : z ≤ (1 : ℤ) := by exact_mod_cast hle1
      have hz01 : z = 0 ∨ z = 1 := by omega
      rcases hz01 with rfl | rfl <;> simp [hz_eq]
    · have hp := hxg ⟨p.val, by simp; omega⟩
      simpa [toMOMIP_g, toMOMIP_b, p.isLt] using hp
  · rintro ⟨hx_bin, hx_knap⟩
    refine ⟨MOMIPProblem.mem_domain_iff.mpr fun i _ ↦ ?_, fun p ↦ ?_⟩
    · rcases hx_bin (i.cast (Nat.zero_add K.n)) with h0 | h1
      · exact ⟨0, by simpa [projVec] using h0.symm⟩
      · exact ⟨1, by simpa [projVec] using h1.symm⟩
    · dsimp only [toMOMIP, toMOMIP_g, toMOMIP_b]
      split_ifs with h₁ h₂
      · exact hx_knap ⟨p.val, h₁⟩
      · rcases hx_bin ⟨p.val - K.m, by omega⟩ with h0 | h1 <;> linarith
      · have hp_lt : p.val < K.m + 2 * K.n := p.isLt
        rcases hx_bin ⟨p.val - (K.m + K.n), by omega⟩ with h0 | h1 <;> linarith

/-- The feasible set `K.toMOMIP.feasibleSet` equals `K.feasibleSet`. -/
theorem toMOMIP_feasibleSet_eq (K : MOMKPInstance) :
    K.toMOMIP.feasibleSet = K.feasibleSet :=
  Set.ext fun _ ↦ K.mem_feasibleSet_toMOMIP_iff

/-- Under `K.IsStandard`, `K.toMOMIP` is well-formed in the sense of Section 2. -/
theorem isWellFormed_toMOMIP {K : MOMKPInstance} (hK : K.IsStandard) :
    K.toMOMIP.IsWellFormed := by
  refine ⟨hK.1, ?_, hK.2.2.1⟩
  have hm := hK.2.1
  change 1 ≤ K.m + 2 * K.n
  omega

/-- Finite set of all binary vectors `{0, 1}^n` in `Fin (0 + n) → ℝ`. -/
noncomputable def binaryFinset (n : ℕ) : Finset (Fin (0 + n) → ℝ) :=
  let _ := Classical.decEq (Fin (0 + n) → ℝ)
  (Finset.univ : Finset (Fin n → Bool)).image (fun b ↦ embedVec (fun j ↦ if b j then 1 else 0))

/-- Membership in `binaryFinset n` is equivalent to `projVec x ∈ binaryPoints n`. -/
@[simp, grind =]
theorem mem_binaryFinset_iff {n : ℕ} {x : Fin (0 + n) → ℝ} :
    x ∈ binaryFinset n ↔ projVec x ∈ binaryPoints n := by
  classical
  simp only [binaryFinset, Finset.mem_image, Finset.mem_univ, true_and, mem_binaryPoints_iff]
  constructor
  · rintro ⟨b, rfl⟩ j
    cases b j <;> simp [projVec, embedVec]
  · intro hx
    refine ⟨fun j ↦ decide (projVec x j = 1), ?_⟩
    ext i
    rcases hx (i.cast (Nat.zero_add n)) with h0 | h1
    · have h0' : x i = 0 := h0
      simp [embedVec, projVec, h0']
    · have h1' : x i = 1 := h1
      simp [embedVec, projVec, h1']

/-- Every MOMKP feasible set is finite (contained in `{0, 1}^n`). -/
theorem toMOMIP_feasibleSet_finite (K : MOMKPInstance) :
    K.toMOMIP.feasibleSet.Finite := by
  rw [toMOMIP_feasibleSet_eq]
  refine (binaryFinset K.n).finite_toSet.subset fun x hx ↦ ?_
  rw [Finset.mem_coe, mem_binaryFinset_iff]
  exact hx.1

/-- Nonnegativity of every MOMKP objective `f_l(x)` on `{0, 1}^n` when `c_{l, j} ≥ 0`. -/
theorem f_nonneg_of_binary {K : MOMKPInstance} (hc : ∀ l j, 0 ≤ K.c l j)
    {x : Fin (0 + K.n) → ℝ} (hx : projVec x ∈ binaryPoints K.n) (l : Fin K.k) :
    0 ≤ K.toMOMIP.f l x := by
  rw [toMOMIP_f_eq]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc l j) ?_
  rcases hx j with h0 | h1 <;> linarith

/-- Upper bound `f_l(x) ≤ ∑_j c_{l, j}` on `{0, 1}^n` when `c_{l, j} ≥ 0`. -/
theorem f_le_sum_c_of_binary {K : MOMKPInstance} (hc : ∀ l j, 0 ≤ K.c l j)
    {x : Fin (0 + K.n) → ℝ} (hx : projVec x ∈ binaryPoints K.n) (l : Fin K.k) :
    K.toMOMIP.f l x ≤ ∑ j : Fin K.n, K.c l j := by
  rw [toMOMIP_f_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rcases hx j with h0 | h1
  · simp [h0, hc l j]
  · simp [h1]

/-! ### MOMKP surrogate relaxation and zero-callback finite solver -/

/-- MOMKP surrogate relaxation `X'_0(\mu)` (keeping `x_j ∈ {0, 1}` exact while aggregating the
`m` knapsack constraints with multipliers `\mu : Fin K.m → ℝ`). -/
def surrogateSet (K : MOMKPInstance) (μ : Fin K.m → ℝ) : Set (Fin (0 + K.n) → ℝ) :=
  {x | projVec x ∈ binaryPoints K.n ∧
    ∑ p : Fin K.m, μ p * (∑ j : Fin K.n, K.a p j * projVec x j) ≤
      ∑ p : Fin K.m, μ p * K.b p}

/-- Definitional equality for `MOMKPInstance.surrogateSet`. -/
theorem surrogateSet_def (K : MOMKPInstance) (μ : Fin K.m → ℝ) :
    K.surrogateSet μ =
      {x | projVec x ∈ binaryPoints K.n ∧
        ∑ p : Fin K.m, μ p * (∑ j : Fin K.n, K.a p j * projVec x j) ≤
          ∑ p : Fin K.m, μ p * K.b p} := rfl

/-- Membership characterization for `MOMKPInstance.surrogateSet`. -/
@[simp, grind =]
theorem mem_surrogateSet_iff {K : MOMKPInstance} {μ : Fin K.m → ℝ} {x : Fin (0 + K.n) → ℝ} :
    x ∈ K.surrogateSet μ ↔
      projVec x ∈ binaryPoints K.n ∧
        ∑ p : Fin K.m, μ p * (∑ j : Fin K.n, K.a p j * projVec x j) ≤
          ∑ p : Fin K.m, μ p * K.b p := Iff.rfl

/-- Containment `K.toMOMIP.feasibleSet ⊆ K.surrogateSet μ` whenever `∀ p, 0 ≤ μ p`. -/
theorem toMOMIP_feasibleSet_subset_surrogateSet (K : MOMKPInstance) {μ : Fin K.m → ℝ}
    (hμ : ∀ p, 0 ≤ μ p) : K.toMOMIP.feasibleSet ⊆ K.surrogateSet μ := by
  intro x hx
  have hx' : x ∈ K.feasibleSet := K.mem_feasibleSet_toMOMIP_iff.mp hx
  rw [mem_feasibleSet_iff] at hx'
  exact ⟨hx'.1, Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hx'.2 p) (hμ p)⟩

/-- Finite `Finset` realization of `K.surrogateSet μ`. -/
noncomputable def surrogateFinset (K : MOMKPInstance) (μ : Fin K.m → ℝ) :
    Finset (Fin (0 + K.n) → ℝ) :=
  let _ := Classical.decPred fun x : Fin (0 + K.n) → ℝ ↦
    ∑ p : Fin K.m, μ p * (∑ j : Fin K.n, K.a p j * projVec x j) ≤ ∑ p : Fin K.m, μ p * K.b p
  (binaryFinset K.n).filter fun x ↦
    ∑ p : Fin K.m, μ p * (∑ j : Fin K.n, K.a p j * projVec x j) ≤ ∑ p : Fin K.m, μ p * K.b p

/-- Coercion of `K.surrogateFinset μ` equals `K.surrogateSet μ`. -/
@[simp, grind =]
theorem coe_surrogateFinset (K : MOMKPInstance) (μ : Fin K.m → ℝ) :
    (K.surrogateFinset μ : Set (Fin (0 + K.n) → ℝ)) = K.surrogateSet μ := by
  classical
  ext x
  simp only [Finset.mem_coe, surrogateFinset, Finset.mem_filter, mem_binaryFinset_iff,
    mem_surrogateSet_iff]

/-- Exact finite-set minimizer for `K.toMOMIP.augChebObj lam yStar ρ` over any nonempty finset
`S ⊆ {0, 1}^n` (avoiding any solver-existence callbacks). -/
noncomputable def solveOnFinset (K : MOMKPInstance) (S : Finset (Fin (0 + K.n) → ℝ))
    (hS : S.Nonempty) (lam yStar : Fin K.k → ℝ) (ρ : ℝ) : Fin (0 + K.n) → ℝ :=
  (Finset.exists_min_image S (K.toMOMIP.augChebObj lam yStar ρ) hS).choose

/-- The point returned by `solveOnFinset` belongs to `S`. -/
theorem solveOnFinset_mem (K : MOMKPInstance) (S : Finset (Fin (0 + K.n) → ℝ))
    (hS : S.Nonempty) (lam yStar : Fin K.k → ℝ) (ρ : ℝ) :
    K.solveOnFinset S hS lam yStar ρ ∈ S :=
  (Finset.exists_min_image S (K.toMOMIP.augChebObj lam yStar ρ) hS).choose_spec.1

/-- The point returned by `solveOnFinset` minimizes `K.toMOMIP.augChebObj lam yStar ρ` on `S`. -/
theorem solveOnFinset_isMinOn (K : MOMKPInstance) (S : Finset (Fin (0 + K.n) → ℝ))
    (hS : S.Nonempty) (lam yStar : Fin K.k → ℝ) (ρ : ℝ) :
    IsMinOn (K.toMOMIP.augChebObj lam yStar ρ) (S : Set (Fin (0 + K.n) → ℝ))
      (K.solveOnFinset S hS lam yStar ρ) :=
  (Finset.exists_min_image S (K.toMOMIP.augChebObj lam yStar ρ) hS).choose_spec.2

/-- If `x₀ ∈ S` is the unique strict minimizer of `K.toMOMIP.augChebObj lam yStar ρ` on `S`,
then `solveOnFinset` returns `x₀`. -/
theorem solveOnFinset_eq_of_strictMin {K : MOMKPInstance} {S : Finset (Fin (0 + K.n) → ℝ)}
    {hS : S.Nonempty} {lam yStar : Fin K.k → ℝ} {ρ : ℝ} {x₀ : Fin (0 + K.n) → ℝ}
    (hx₀ : x₀ ∈ S)
    (hstrict : ∀ x ∈ S, x ≠ x₀ →
      K.toMOMIP.augChebObj lam yStar ρ x₀ < K.toMOMIP.augChebObj lam yStar ρ x) :
    K.solveOnFinset S hS lam yStar ρ = x₀ := by
  by_contra hne
  have hmem := K.solveOnFinset_mem S hS lam yStar ρ
  have hmin := K.solveOnFinset_isMinOn S hS lam yStar ρ
  exact not_lt_of_ge (hmin hx₀) (hstrict _ hmem hne)

/-- Exact finite-domain surrogate solver `ChebRLX(X'_0(\mu), \lambda')` for MOMKP instances when
`0 ≤ b_p` (guaranteeing `0 ∈ X'_0(\mu)`). -/
noncomputable def solveMOMKP (K : MOMKPInstance) (μ : Fin K.m → ℝ)
    (hμ : ∀ p, 0 ≤ μ p) (hb : ∀ p, 0 ≤ K.b p)
    (yStar : Fin K.k → ℝ) (ρ : ℝ) (lam : Fin K.k → ℝ) : Fin (0 + K.n) → ℝ :=
  K.solveOnFinset (K.surrogateFinset μ)
    ⟨0, by
      rw [← Finset.mem_coe, K.coe_surrogateFinset, mem_surrogateSet_iff]
      refine ⟨fun j ↦ Or.inl rfl, ?_⟩
      simp only [projVec, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hμ p) (hb p)⟩
    lam yStar ρ

/-- `solveMOMKP` belongs to `K.surrogateSet μ`. -/
theorem solveMOMKP_mem (K : MOMKPInstance) (μ : Fin K.m → ℝ)
    (hμ : ∀ p, 0 ≤ μ p) (hb : ∀ p, 0 ≤ K.b p)
    (yStar : Fin K.k → ℝ) (ρ : ℝ) (lam : Fin K.k → ℝ) :
    K.solveMOMKP μ hμ hb yStar ρ lam ∈ K.surrogateSet μ := by
  rw [← K.coe_surrogateFinset, Finset.mem_coe]
  exact K.solveOnFinset_mem _ _ lam yStar ρ

/-- `solveMOMKP` minimizes `K.toMOMIP.augChebObj lam yStar ρ` over `K.surrogateSet μ`. -/
theorem solveMOMKP_isMinOn (K : MOMKPInstance) (μ : Fin K.m → ℝ)
    (hμ : ∀ p, 0 ≤ μ p) (hb : ∀ p, 0 ≤ K.b p)
    (yStar : Fin K.k → ℝ) (ρ : ℝ) (lam : Fin K.k → ℝ) :
    IsMinOn (K.toMOMIP.augChebObj lam yStar ρ) (K.surrogateSet μ)
      (K.solveMOMKP μ hμ hb yStar ρ lam) := by
  rw [← K.coe_surrogateFinset]
  exact K.solveOnFinset_isMinOn _ _ lam yStar ρ

/-- Unique strict minimizer criterion for `solveMOMKP` over `K.surrogateSet μ`. -/
theorem solveMOMKP_eq_of_strictMin (K : MOMKPInstance) (μ : Fin K.m → ℝ)
    (hμ : ∀ p, 0 ≤ μ p) (hb : ∀ p, 0 ≤ K.b p)
    (yStar : Fin K.k → ℝ) (ρ : ℝ) (lam : Fin K.k → ℝ)
    {x₀ : Fin (0 + K.n) → ℝ} (hx₀ : x₀ ∈ K.surrogateSet μ)
    (hstrict : ∀ x ∈ K.surrogateSet μ, x ≠ x₀ →
      K.toMOMIP.augChebObj lam yStar ρ x₀ < K.toMOMIP.augChebObj lam yStar ρ x) :
    K.solveMOMKP μ hμ hb yStar ρ lam = x₀ :=
  K.solveOnFinset_eq_of_strictMin
    (by rw [← Finset.mem_coe, K.coe_surrogateFinset]; exact hx₀)
    fun x hx hne ↦ hstrict x (by rwa [← Finset.mem_coe, K.coe_surrogateFinset] at hx) hne

end MOMKPInstance

/-! ### Concrete bounded 0-1 MOMKP witnesses -/

/-- Helper building `Fin 2` vectors cleanly. -/
def vec2 (a b : ℝ) : Fin 2 → ℝ := fun i ↦ if i.val = 0 then a else b

/-- Helper building `Fin 3` vectors cleanly. -/
def vec3 (a b c : ℝ) : Fin 3 → ℝ :=
  fun i ↦ if i.val = 0 then a else if i.val = 1 then b else c

/-- Helper building `Fin 4` vectors cleanly. -/
def vec4 (a b c d : ℝ) : Fin 4 → ℝ :=
  fun i ↦ if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

/-- Standard basis binary vector `e_idx ∈ {0, 1}^4`. -/
def e4 (idx : Fin 4) : Fin (0 + 4) → ℝ :=
  MOMKPInstance.embedVec (fun j ↦ if j = idx then 1 else 0)

/-- Standard basis binary vector `e_idx ∈ {0, 1}^3`. -/
def e3 (idx : Fin 3) : Fin (0 + 3) → ℝ :=
  MOMKPInstance.embedVec (fun j ↦ if j = idx then 1 else 0)

@[simp] private lemma projVec_e4 (idx j : Fin 4) :
    MOMKPInstance.projVec (e4 idx) j = if j = idx then 1 else 0 := rfl

@[simp] private lemma projVec_e3 (idx j : Fin 3) :
    MOMKPInstance.projVec (e3 idx) j = if j = idx then 1 else 0 := rfl

private lemma e4_mem_binaryPoints (idx : Fin 4) :
    MOMKPInstance.projVec (e4 idx) ∈ MOMKPInstance.binaryPoints 4 :=
  fun j ↦ by by_cases h : j = idx <;> simp [h]

private lemma e3_mem_binaryPoints (idx : Fin 3) :
    MOMKPInstance.projVec (e3 idx) ∈ MOMKPInstance.binaryPoints 3 :=
  fun j ↦ by by_cases h : j = idx <;> simp [h]

private lemma projVec_zero {n : ℕ} (j : Fin n) :
    MOMKPInstance.projVec (0 : Fin (0 + n) → ℝ) j = 0 := rfl

private lemma fin4_eq_of_vals {x : Fin (0 + 4) → ℝ} (c0 c1 c2 c3 : ℝ)
    (h0 : x 0 = c0) (h1 : x 1 = c1) (h2 : x 2 = c2) (h3 : x 3 = c3)
    {y : Fin (0 + 4) → ℝ} (y0 : y 0 = c0) (y1 : y 1 = c1) (y2 : y 2 = c2) (y3 : y 3 = c3) :
    x = y := by
  ext i; fin_cases i <;>
    first | exact h0.trans y0.symm | exact h1.trans y1.symm |
      exact h2.trans y2.symm | exact h3.trans y3.symm

private lemma fin3_eq_of_vals {x : Fin (0 + 3) → ℝ} (c0 c1 c2 : ℝ)
    (h0 : x 0 = c0) (h1 : x 1 = c1) (h2 : x 2 = c2)
    {y : Fin (0 + 3) → ℝ} (y0 : y 0 = c0) (y1 : y 1 = c1) (y2 : y 2 = c2) : x = y := by
  ext i; fin_cases i <;>
    first | exact h0.trans y0.symm | exact h1.trans y1.symm | exact h2.trans y2.symm

private lemma binaryPoints4_cases {x : Fin (0 + 4) → ℝ}
    (hx : MOMKPInstance.projVec x ∈ MOMKPInstance.binaryPoints 4) :
    (x 0 = 0 ∨ x 0 = 1) ∧ (x 1 = 0 ∨ x 1 = 1) ∧
      (x 2 = 0 ∨ x 2 = 1) ∧ (x 3 = 0 ∨ x 3 = 1) :=
  ⟨hx 0, hx 1, hx 2, hx 3⟩

private lemma binaryPoints3_cases {x : Fin (0 + 3) → ℝ}
    (hx : MOMKPInstance.projVec x ∈ MOMKPInstance.binaryPoints 3) :
    (x 0 = 0 ∨ x 0 = 1) ∧ (x 1 = 0 ∨ x 1 = 1) ∧ (x 2 = 0 ∨ x 2 = 1) :=
  ⟨hx 0, hx 1, hx 2⟩

private lemma augChebObj_two_apply {n₁ n₂ m : ℕ}
    {g : Fin m → (Fin (n₁ + n₂) → ℝ) → ℝ} {b : Fin m → ℝ}
    {f : Fin 2 → (Fin (n₁ + n₂) → ℝ) → ℝ}
    (lam yStar : Fin 2 → ℝ) (ρ : ℝ) (x : Fin (n₁ + n₂) → ℝ) :
    ({ n₁ := n₁, n₂ := n₂, m := m, k := 2, g := g, b := b, f := f } :
        MOMIPProblem).augChebObj lam yStar ρ x =
      max (lam 0 * (yStar 0 - f 0 x)) (lam 1 * (yStar 1 - f 1 x)) +
        ρ * ((yStar 0 - f 0 x) + (yStar 1 - f 1 x)) := by
  let P : MOMIPProblem := { n₁ := n₁, n₂ := n₂, m := m, k := 2, g := g, b := b, f := f }
  let w : Fin 2 → ℝ := fun l ↦ lam l * (yStar l - f l x)
  change P.augChebObj lam yStar ρ x = _
  rw [MOMIPProblem.augChebObj_apply (Nat.zero_lt_succ 1 : 0 < P.k), Fin.sum_univ_two]
  have hsup : Finset.univ.sup' (@Finset.univ_nonempty (Fin 2) _ ⟨⟨0, by decide⟩⟩) w =
      max (w 0) (w 1) :=
    le_antisymm
      (Finset.sup'_le _ _ fun l _ ↦ by
        fin_cases l
        · exact le_max_left _ _
        · exact le_max_right _ _)
      (max_le (Finset.le_sup' w (Finset.mem_univ (0 : Fin 2)))
        (Finset.le_sup' w (Finset.mem_univ (1 : Fin 2))))
  exact congrArg (· + ρ * ((yStar 0 - f 0 x) + (yStar 1 - f 1 x))) hsup

private lemma augChebObj_three_apply {n₁ n₂ m : ℕ}
    {g : Fin m → (Fin (n₁ + n₂) → ℝ) → ℝ} {b : Fin m → ℝ}
    {f : Fin 3 → (Fin (n₁ + n₂) → ℝ) → ℝ}
    (lam yStar : Fin 3 → ℝ) (ρ : ℝ) (x : Fin (n₁ + n₂) → ℝ) :
    ({ n₁ := n₁, n₂ := n₂, m := m, k := 3, g := g, b := b, f := f } :
        MOMIPProblem).augChebObj lam yStar ρ x =
      max (lam 0 * (yStar 0 - f 0 x))
          (max (lam 1 * (yStar 1 - f 1 x)) (lam 2 * (yStar 2 - f 2 x))) +
        ρ * ((yStar 0 - f 0 x) + (yStar 1 - f 1 x) + (yStar 2 - f 2 x)) := by
  let P : MOMIPProblem := { n₁ := n₁, n₂ := n₂, m := m, k := 3, g := g, b := b, f := f }
  let w : Fin 3 → ℝ := fun l ↦ lam l * (yStar l - f l x)
  change P.augChebObj lam yStar ρ x = _
  rw [MOMIPProblem.augChebObj_apply (Nat.zero_lt_succ 2 : 0 < P.k), Fin.sum_univ_three]
  have hsup : Finset.univ.sup' (@Finset.univ_nonempty (Fin 3) _ ⟨⟨0, by decide⟩⟩) w =
      max (w 0) (max (w 1) (w 2)) :=
    le_antisymm
      (Finset.sup'_le _ _ fun l _ ↦ by
        fin_cases l
        · exact le_max_left _ _
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _))
      (max_le (Finset.le_sup' w (Finset.mem_univ (0 : Fin 3)))
        (max_le (Finset.le_sup' w (Finset.mem_univ (1 : Fin 3)))
          (Finset.le_sup' w (Finset.mem_univ (2 : Fin 3)))))
  exact congrArg (· + ρ * ((yStar 0 - f 0 x) + (yStar 1 - f 1 x) + (yStar 2 - f 2 x))) hsup

private lemma lowerBoundVec_singleton_two {n₁ n₂ m : ℕ}
    {g : Fin m → (Fin (n₁ + n₂) → ℝ) → ℝ} {b : Fin m → ℝ}
    {f : Fin 2 → (Fin (n₁ + n₂) → ℝ) → ℝ}
    {x₀ : Fin (n₁ + n₂) → ℝ} (lam yStar : Fin 2 → ℝ) (ρ : ℝ)
    (lBarOpt : Fin 2 → Option ℝ) (l : Fin 2)
    (hlBar : lBarOpt l = some 0) (hs_val : ℝ)
    (hs : ({ n₁ := n₁, n₂ := n₂, m := m, k := 2, g := g, b := b, f := f } :
        MOMIPProblem).augChebObj lam yStar ρ x₀ = hs_val)
    (hval : ℝ)
    (heq : yStar l - hs_val / (lam l + ρ) +
      (ρ / (lam l + ρ)) * ∑ _j ∈ Finset.univ.erase l, (0 : ℝ) = hval)
    (hnonneg : 0 ≤ hval) :
    ({ n₁ := n₁, n₂ := n₂, m := m, k := 2, g := g, b := b, f := f } :
        MOMIPProblem).lowerBoundVec {x₀} lam yStar ρ yStar lBarOpt l = hval := by
  let P : MOMIPProblem := { n₁ := n₁, n₂ := n₂, m := m, k := 2, g := g, b := b, f := f }
  have hsome := @MOMIPProblem.lowerBoundCoord_some P {x₀} (Finset.singleton_nonempty x₀)
    lam yStar ρ yStar lBarOpt l 0 hlBar
  change P.lowerBoundVec {x₀} lam yStar ρ yStar lBarOpt l = hval
  rw [MOMIPProblem.lowerBoundVec_apply, hsome, Finset.sup'_singleton,
    MOMIPProblem.lowerBoundTerm_def, show P.augChebObj lam yStar ρ x₀ = hs_val from hs]
  simp only [sub_self]
  rw [heq]; exact max_eq_left hnonneg

private lemma probe_half_step_34 :
    let lam : Fin 2 → ℝ := vec2 (1 / 2) (1 / 2)
    MOMIPProblem.probeStep (MOMIPProblem.initProbeWeights lam 0 ((1 - lam 0) / 2)) 0
      ((1 - lam 0) / 2) = vec2 (3 / 4) (1 / 4) ∧
      MOMIPProblem.initProbeWeights lam 0 ((1 - lam 0) / 2) 0 < 1 ∧
      MOMIPProblem.probeGuard true 2 0 ((1 - lam 0) / 2)
        (MOMIPProblem.initProbeWeights lam 0 ((1 - lam 0) / 2)) ∧
      MOMIPProblem.probeGuard false 2 0 ((1 - lam 0) / 2)
        (MOMIPProblem.initProbeWeights lam 0 ((1 - lam 0) / 2)) := by
  intro lam
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext l; fin_cases l <;>
      simp [MOMIPProblem.probeStep_apply, MOMIPProblem.initProbeWeights_def, lam, vec2] <;> norm_num
  · simp [MOMIPProblem.initProbeWeights_def, lam, vec2]; norm_num
  · refine MOMIPProblem.probeGuard_true.mpr fun l hl ↦ by
      fin_cases l
      · exact (hl rfl).elim
      · simp [MOMIPProblem.initProbeWeights_def, lam, vec2]; norm_num
  · refine MOMIPProblem.probeGuard_false.mpr fun l hl ↦ by
      fin_cases l
      · exact (hl rfl).elim
      · simp [MOMIPProblem.initProbeWeights_def, lam, vec2]; norm_num

private lemma isUpperBoundSource_two_zero {n₁ n₂ m : ℕ}
    {g : Fin m → (Fin (n₁ + n₂) → ℝ) → ℝ} {b : Fin m → ℝ}
    {f : Fin 2 → (Fin (n₁ + n₂) → ℝ) → ℝ}
    {L : Fin 2 → ℝ} {x : Fin (n₁ + n₂) → ℝ}
    (h0 : L 0 ≤ f 0 x) (h1 : f 1 x ≤ L 1) :
    ({ n₁ := n₁, n₂ := n₂, m := m, k := 2, g := g, b := b, f := f } :
      MOMIPProblem).IsUpperBoundSource L x 0 :=
  MOMIPProblem.isUpperBoundSource_iff.mpr ⟨h0, fun l hl ↦ by
    fin_cases l
    · exact (hl rfl).elim
    · exact h1⟩

private lemma one_step_upperShell_eval (strictGuard capUpper : Bool) {n₁ n₂ m : ℕ}
    {g : Fin m → (Fin (n₁ + n₂) → ℝ) → ℝ} {b : Fin m → ℝ}
    {f : Fin 2 → (Fin (n₁ + n₂) → ℝ) → ℝ}
    (yStar L : Fin 2 → ℝ) (solve : (Fin 2 → ℝ) → Fin (n₁ + n₂) → ℝ)
    (x₀ : Fin (n₁ + n₂) → ℝ) (val : ℝ)
    (hsolve : solve (vec2 (3 / 4) (1 / 4)) = x₀)
    (h0 : L 0 ≤ f 0 x₀) (h1 : f 1 x₀ ≤ L 1) (hf0 : f 0 x₀ = val) :
    let lam : Fin 2 → ℝ := vec2 (1 / 2) (1 / 2)
    (MOMIPProblem.findUpperShellLoop strictGuard capUpper
        ({ n₁ := n₁, n₂ := n₂, m := m, k := 2, g := g, b := b, f := f } : MOMIPProblem)
        yStar L 0 ((1 - lam 0) / 2) solve ∅
        (MOMIPProblem.initProbeWeights lam 0 ((1 - lam 0) / 2))
        (Nat.floor (2 : ℝ) + 1)).2 =
      cond capUpper (min (yStar 0) val) val := by
  intro lam
  have hfl : Nat.floor (2 : ℝ) + 1 = 3 := by rw [Nat.floor_ofNat]
  obtain ⟨hprobe, hlt, hok_t, hok_f⟩ := probe_half_step_34
  have hsub : MOMIPProblem.probeGuard strictGuard 2 0 ((1 - lam 0) / 2)
      (MOMIPProblem.initProbeWeights lam 0 ((1 - lam 0) / 2)) := by
    cases strictGuard
    · exact hok_f
    · exact hok_t
  have hsrc := isUpperBoundSource_two_zero (g := g) (b := b) (f := f) h0 h1
  rw [hfl, MOMIPProblem.findUpperShellLoop_succ]
  dsimp only
  rw [ite_eq_left hlt, ite_eq_left hsub, hprobe, hsolve, ite_eq_left hsrc]
  exact congrArg (fun t ↦ cond capUpper (min (yStar 0) t) t) hf0

private lemma augCheb2_le_of_vals {n₁ n₂ m : ℕ}
    {g : Fin m → (Fin (n₁ + n₂) → ℝ) → ℝ} {b : Fin m → ℝ}
    {f : Fin 2 → (Fin (n₁ + n₂) → ℝ) → ℝ}
    {lam yStar : Fin 2 → ℝ} {ρ : ℝ} {x y : Fin (n₁ + n₂) → ℝ} {fx0 fx1 fy0 fy1 : ℝ}
    (hx0 : f 0 x = fx0) (hx1 : f 1 x = fx1) (hy0 : f 0 y = fy0) (hy1 : f 1 y = fy1)
    (hle : max (lam 0 * (yStar 0 - fx0)) (lam 1 * (yStar 1 - fx1)) +
        ρ * ((yStar 0 - fx0) + (yStar 1 - fx1)) ≤
      max (lam 0 * (yStar 0 - fy0)) (lam 1 * (yStar 1 - fy1)) +
        ρ * ((yStar 0 - fy0) + (yStar 1 - fy1))) :
    ({ n₁ := n₁, n₂ := n₂, m := m, k := 2, g := g, b := b, f := f } :
        MOMIPProblem).augChebObj lam yStar ρ x ≤
      ({ n₁ := n₁, n₂ := n₂, m := m, k := 2, g := g, b := b, f := f } :
        MOMIPProblem).augChebObj lam yStar ρ y := by
  rw [augChebObj_two_apply, augChebObj_two_apply, hx0, hx1, hy0, hy1]; exact hle

private lemma augCheb2_lt_of_vals {n₁ n₂ m : ℕ}
    {g : Fin m → (Fin (n₁ + n₂) → ℝ) → ℝ} {b : Fin m → ℝ}
    {f : Fin 2 → (Fin (n₁ + n₂) → ℝ) → ℝ}
    {lam yStar : Fin 2 → ℝ} {ρ : ℝ} {x y : Fin (n₁ + n₂) → ℝ} {fx0 fx1 fy0 fy1 : ℝ}
    (hx0 : f 0 x = fx0) (hx1 : f 1 x = fx1) (hy0 : f 0 y = fy0) (hy1 : f 1 y = fy1)
    (hlt : max (lam 0 * (yStar 0 - fx0)) (lam 1 * (yStar 1 - fx1)) +
        ρ * ((yStar 0 - fx0) + (yStar 1 - fx1)) <
      max (lam 0 * (yStar 0 - fy0)) (lam 1 * (yStar 1 - fy1)) +
        ρ * ((yStar 0 - fy0) + (yStar 1 - fy1))) :
    ({ n₁ := n₁, n₂ := n₂, m := m, k := 2, g := g, b := b, f := f } :
        MOMIPProblem).augChebObj lam yStar ρ x <
      ({ n₁ := n₁, n₂ := n₂, m := m, k := 2, g := g, b := b, f := f } :
        MOMIPProblem).augChebObj lam yStar ρ y := by
  rw [augChebObj_two_apply, augChebObj_two_apply, hx0, hx1, hy0, hy1]; exact hlt

private lemma augCheb3_le_of_vals {n₁ n₂ m : ℕ}
    {g : Fin m → (Fin (n₁ + n₂) → ℝ) → ℝ} {b : Fin m → ℝ}
    {f : Fin 3 → (Fin (n₁ + n₂) → ℝ) → ℝ}
    {lam yStar : Fin 3 → ℝ} {ρ : ℝ} {x y : Fin (n₁ + n₂) → ℝ} {fx0 fx1 fx2 fy0 fy1 fy2 : ℝ}
    (hx0 : f 0 x = fx0) (hx1 : f 1 x = fx1) (hx2 : f 2 x = fx2)
    (hy0 : f 0 y = fy0) (hy1 : f 1 y = fy1) (hy2 : f 2 y = fy2)
    (hle : max (lam 0 * (yStar 0 - fx0))
          (max (lam 1 * (yStar 1 - fx1)) (lam 2 * (yStar 2 - fx2))) +
        ρ * ((yStar 0 - fx0) + (yStar 1 - fx1) + (yStar 2 - fx2)) ≤
      max (lam 0 * (yStar 0 - fy0))
          (max (lam 1 * (yStar 1 - fy1)) (lam 2 * (yStar 2 - fy2))) +
        ρ * ((yStar 0 - fy0) + (yStar 1 - fy1) + (yStar 2 - fy2))) :
    ({ n₁ := n₁, n₂ := n₂, m := m, k := 3, g := g, b := b, f := f } :
        MOMIPProblem).augChebObj lam yStar ρ x ≤
      ({ n₁ := n₁, n₂ := n₂, m := m, k := 3, g := g, b := b, f := f } :
        MOMIPProblem).augChebObj lam yStar ρ y := by
  rw [augChebObj_three_apply, augChebObj_three_apply, hx0, hx1, hx2, hy0, hy1, hy2]; exact hle

private lemma eq_e4_of_vals {x : Fin (0 + 4) → ℝ} (idx : Fin 4)
    (h0 : x 0 = if (0 : Fin 4) = idx then 1 else 0)
    (h1 : x 1 = if (1 : Fin 4) = idx then 1 else 0)
    (h2 : x 2 = if (2 : Fin 4) = idx then 1 else 0)
    (h3 : x 3 = if (3 : Fin 4) = idx then 1 else 0) : x = e4 idx := by
  ext i; fin_cases i <;> assumption

private lemma eq_e3_of_vals {x : Fin (0 + 3) → ℝ} (idx : Fin 3)
    (h0 : x 0 = if (0 : Fin 3) = idx then 1 else 0)
    (h1 : x 1 = if (1 : Fin 3) = idx then 1 else 0)
    (h2 : x 2 = if (2 : Fin 3) = idx then 1 else 0) : x = e3 idx := by
  ext i; fin_cases i <;> assumption

private lemma binary3_le2_cases {x : Fin (0 + 3) → ℝ}
    (hx : MOMKPInstance.projVec x ∈ MOMKPInstance.binaryPoints 3)
    {c0 c1 c2 bound : ℝ} (hle : c0 * x 0 + c1 * x 1 + c2 * x 2 ≤ bound)
    (h01 : c0 + c1 > bound) (h02 : c0 + c2 > bound) (h12 : c1 + c2 > bound)
    (hc : 0 ≤ c0 ∧ 0 ≤ c1 ∧ 0 ≤ c2) :
    x = 0 ∨ x = e3 0 ∨ x = e3 1 ∨ x = e3 2 := by
  rcases binaryPoints3_cases hx with ⟨hb0, hb1, hb2⟩
  rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2
  · exact Or.inl (fin3_eq_of_vals 0 0 0 h0 h1 h2 rfl rfl rfl)
  · exact Or.inr (Or.inr (Or.inr
      (eq_e3_of_vals 2 (by simpa using h0) (by simpa using h1) (by simpa using h2))))
  · exact Or.inr (Or.inr (Or.inl
      (eq_e3_of_vals 1 (by simpa using h0) (by simpa using h1) (by simpa using h2))))
  · rw [h0, h1, h2] at hle; linarith
  · exact Or.inr (Or.inl
      (eq_e3_of_vals 0 (by simpa using h0) (by simpa using h1) (by simpa using h2)))
  all_goals (rw [h0, h1, h2] at hle; linarith)

/-! #### Witness 1: Non-monotonicity of `U_l` and `G_{P_{sub}, l}` in `\gamma` (Section 5.5) -/

/-- Objective profit matrix `c` for `gammaNonmonoMOMKP`. -/
def gammaNonmono_c (l : Fin 2) (j : Fin 4) : ℝ :=
  if l.val = 0 then vec4 16 19 22 15 j else vec4 16 4 2 17 j

/-- Constraint weight matrix `a` for `gammaNonmonoMOMKP`. -/
def gammaNonmono_a (p : Fin 2) (j : Fin 4) : ℝ :=
  if p.val = 0 then vec4 2 1 1 2 j else vec4 0 2 2 0 j

/-- Knapsack capacities `b` for `gammaNonmonoMOMKP`. -/
def gammaNonmono_b : Fin 2 → ℝ := vec2 2 1

/-- Concrete 4-item, 2-constraint, 2-objective 0-1 MOMKP witnessing non-monotonicity of `U_0`
and `G_{P_{sub}, 0}` in `\gamma` (`\gamma = 2` vs `\gamma = 3`). -/
@[reducible]
def gammaNonmonoMOMKP : MOMKPInstance where
  n := 4
  m := 2
  k := 2
  c := gammaNonmono_c
  a := gammaNonmono_a
  b := gammaNonmono_b

theorem gammaNonmonoMOMKP_isStandard : gammaNonmonoMOMKP.IsStandard := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro l j; fin_cases l <;> fin_cases j <;> simp [gammaNonmono_c, vec4]
  · intro p j; fin_cases p <;> fin_cases j <;> simp [gammaNonmono_a, vec4]

private lemma binary4_surr_cases {x : Fin (0 + 4) → ℝ}
    (hx : MOMKPInstance.projVec x ∈ MOMKPInstance.binaryPoints 4)
    (c0 c1 c2 c3 bound : ℝ) (hle : c0 * x 0 + c1 * x 1 + c2 * x 2 + c3 * x 3 ≤ bound)
    (h01 : c0 + c1 > bound) (h02 : c0 + c2 > bound) (h03 : c0 + c3 > bound)
    (h12 : c1 + c2 > bound) (h13 : c1 + c3 > bound) (h23 : c2 + c3 > bound)
    (h0c : 0 ≤ c0 ∧ 0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3) :
    x = 0 ∨ x = e4 0 ∨ x = e4 1 ∨ x = e4 2 ∨ x = e4 3 := by
  rcases binaryPoints4_cases hx with ⟨hb0, hb1, hb2, hb3⟩
  rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1 <;>
    rcases hb2 with h2 | h2 <;> rcases hb3 with h3 | h3
  · exact Or.inl (fin4_eq_of_vals 0 0 0 0 h0 h1 h2 h3 rfl rfl rfl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (eq_e4_of_vals 3
      (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (eq_e4_of_vals 2
      (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)))))
  · rw [h0, h1, h2, h3] at hle; linarith
  · exact Or.inr (Or.inr (Or.inl (eq_e4_of_vals 1
      (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3))))
  · rw [h0, h1, h2, h3] at hle; linarith
  · rw [h0, h1, h2, h3] at hle; linarith
  · rw [h0, h1, h2, h3] at hle; linarith
  · exact Or.inr (Or.inl (eq_e4_of_vals 0
      (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)))
  all_goals (rw [h0, h1, h2, h3] at hle; linarith)

private lemma gammaNonmono_surr_cases {x : Fin (0 + 4) → ℝ}
    (hx : x ∈ gammaNonmonoMOMKP.surrogateSet (fun _ ↦ 1)) :
    x = 0 ∨ x = e4 0 ∨ x = e4 1 ∨ x = e4 2 ∨ x = e4 3 := by
  rcases hx with ⟨hbin, hsum⟩
  change ∑ p : Fin 2, (1 : ℝ) * ∑ j : Fin 4, gammaNonmono_a p j * MOMKPInstance.projVec x j ≤
    ∑ p : Fin 2, (1 : ℝ) * gammaNonmono_b p at hsum
  simp only [one_mul, Fin.sum_univ_two, Fin.sum_univ_four, gammaNonmono_a, gammaNonmono_b,
    vec4, vec2, Fin.val_zero, Fin.val_one, Fin.val_two, MOMKPInstance.projVec] at hsum
  norm_num at hsum
  exact binary4_surr_cases hbin 2 3 3 2 3 (by linarith) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma gammaNonmono_feas_cases {x : Fin (0 + 4) → ℝ}
    (hx : x ∈ gammaNonmonoMOMKP.toMOMIP.feasibleSet) :
    x = 0 ∨ x = e4 0 ∨ x = e4 3 := by
  have hsub := gammaNonmonoMOMKP.toMOMIP_feasibleSet_subset_surrogateSet (fun _ ↦ zero_le_one) hx
  rcases gammaNonmono_surr_cases hsub with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · rw [gammaNonmonoMOMKP.mem_feasibleSet_toMOMIP_iff, MOMKPInstance.mem_feasibleSet_iff] at hx
    have hc := hx.2 1
    change ∑ j : Fin 4, gammaNonmono_a 1 j * MOMKPInstance.projVec (e4 1) j ≤ gammaNonmono_b 1 at hc
    exfalso; simp [gammaNonmono_a, gammaNonmono_b, vec4, vec2] at hc
  · rw [gammaNonmonoMOMKP.mem_feasibleSet_toMOMIP_iff, MOMKPInstance.mem_feasibleSet_iff] at hx
    have hc := hx.2 1
    change ∑ j : Fin 4, gammaNonmono_a 1 j * MOMKPInstance.projVec (e4 2) j ≤ gammaNonmono_b 1 at hc
    exfalso; simp [gammaNonmono_a, gammaNonmono_b, vec4, vec2] at hc
  · exact Or.inr (Or.inr rfl)

private lemma gammaNonmono_f_vals :
    gammaNonmonoMOMKP.toMOMIP.f (0 : Fin 2) 0 = 0 ∧
    gammaNonmonoMOMKP.toMOMIP.f (1 : Fin 2) 0 = 0 ∧
    gammaNonmonoMOMKP.toMOMIP.f (0 : Fin 2) (e4 0) = 16 ∧
    gammaNonmonoMOMKP.toMOMIP.f (1 : Fin 2) (e4 0) = 16 ∧
    gammaNonmonoMOMKP.toMOMIP.f (0 : Fin 2) (e4 1) = 19 ∧
    gammaNonmonoMOMKP.toMOMIP.f (1 : Fin 2) (e4 1) = 4 ∧
    gammaNonmonoMOMKP.toMOMIP.f (0 : Fin 2) (e4 2) = 22 ∧
    gammaNonmonoMOMKP.toMOMIP.f (1 : Fin 2) (e4 2) = 2 ∧
    gammaNonmonoMOMKP.toMOMIP.f (0 : Fin 2) (e4 3) = 15 ∧
    gammaNonmonoMOMKP.toMOMIP.f (1 : Fin 2) (e4 3) = 17 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [MOMKPInstance.toMOMIP_f, gammaNonmono_c, vec4, projVec_zero]

private lemma augCheb2_lt_5 {m : ℕ} (g : Fin m → (Fin (0 + 4) → ℝ) → ℝ)
    (b : Fin m → ℝ) {f : Fin 2 → (Fin (0 + 4) → ℝ) → ℝ} {lam yStar : Fin 2 → ℝ} {ρ : ℝ}
    (idx : Fin 4) {vx0 vx1 v00 v01 v10 v11 v20 v21 v30 v31 : ℝ}
    (hvals : f 0 0 = 0 ∧ f 1 0 = 0 ∧ f 0 (e4 0) = v00 ∧ f 1 (e4 0) = v01 ∧
      f 0 (e4 1) = v10 ∧ f 1 (e4 1) = v11 ∧ f 0 (e4 2) = v20 ∧ f 1 (e4 2) = v21 ∧
      f 0 (e4 3) = v30 ∧ f 1 (e4 3) = v31)
    (hfx0 : f 0 (e4 idx) = vx0) (hfx1 : f 1 (e4 idx) = vx1)
    (hltz : max (lam 0 * (yStar 0 - vx0)) (lam 1 * (yStar 1 - vx1)) +
        ρ * ((yStar 0 - vx0) + (yStar 1 - vx1)) <
      max (lam 0 * (yStar 0 - 0)) (lam 1 * (yStar 1 - 0)) + ρ * ((yStar 0 - 0) + (yStar 1 - 0)))
    (h0 : idx = 0 ∨ max (lam 0 * (yStar 0 - vx0)) (lam 1 * (yStar 1 - vx1)) +
        ρ * ((yStar 0 - vx0) + (yStar 1 - vx1)) <
      max (lam 0 * (yStar 0 - v00)) (lam 1 * (yStar 1 - v01)) +
        ρ * ((yStar 0 - v00) + (yStar 1 - v01)))
    (h1 : idx = 1 ∨ max (lam 0 * (yStar 0 - vx0)) (lam 1 * (yStar 1 - vx1)) +
        ρ * ((yStar 0 - vx0) + (yStar 1 - vx1)) <
      max (lam 0 * (yStar 0 - v10)) (lam 1 * (yStar 1 - v11)) +
        ρ * ((yStar 0 - v10) + (yStar 1 - v11)))
    (h2 : idx = 2 ∨ max (lam 0 * (yStar 0 - vx0)) (lam 1 * (yStar 1 - vx1)) +
        ρ * ((yStar 0 - vx0) + (yStar 1 - vx1)) <
      max (lam 0 * (yStar 0 - v20)) (lam 1 * (yStar 1 - v21)) +
        ρ * ((yStar 0 - v20) + (yStar 1 - v21)))
    (h3 : idx = 3 ∨ max (lam 0 * (yStar 0 - vx0)) (lam 1 * (yStar 1 - vx1)) +
        ρ * ((yStar 0 - vx0) + (yStar 1 - vx1)) <
      max (lam 0 * (yStar 0 - v30)) (lam 1 * (yStar 1 - v31)) +
        ρ * ((yStar 0 - v30) + (yStar 1 - v31)))
    {x : Fin (0 + 4) → ℝ} (hx : x = 0 ∨ x = e4 0 ∨ x = e4 1 ∨ x = e4 2 ∨ x = e4 3)
    (hne : x ≠ e4 idx) :
    ({ n₁ := 0, n₂ := 4, m := m, k := 2, g := g, b := b, f := f } : MOMIPProblem).augChebObj
        lam yStar ρ (e4 idx) <
      ({ n₁ := 0, n₂ := 4, m := m, k := 2, g := g, b := b, f := f } : MOMIPProblem).augChebObj
        lam yStar ρ x := by
  rcases hvals with ⟨hf00, hf01, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact augCheb2_lt_of_vals hfx0 hfx1 hf00 hf01 hltz
  · exact h0.elim (fun h ↦ (hne (congrArg e4 h.symm)).elim)
      (augCheb2_lt_of_vals hfx0 hfx1 hf0 hf1)
  · exact h1.elim (fun h ↦ (hne (congrArg e4 h.symm)).elim)
      (augCheb2_lt_of_vals hfx0 hfx1 hf2 hf3)
  · exact h2.elim (fun h ↦ (hne (congrArg e4 h.symm)).elim)
      (augCheb2_lt_of_vals hfx0 hfx1 hf4 hf5)
  · exact h3.elim (fun h ↦ (hne (congrArg e4 h.symm)).elim)
      (augCheb2_lt_of_vals hfx0 hfx1 hf6 hf7)

private lemma gammaNonmono_solve_idx (idx : Fin 4) (lam yStar : Fin 2 → ℝ) (ρ : ℝ)
    (hy : yStar = vec2 24 24) (hρ : ρ = 1 / 1000)
    (hlam : (idx = 0 ∧ lam = vec2 (2 / 3) (1 / 3)) ∨
      (idx = 1 ∧ lam = vec2 (3 / 4) (1 / 4)) ∨ (idx = 2 ∧ lam = vec2 (5 / 6) (1 / 6))) :
    gammaNonmonoMOMKP.solveMOMKP (fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (fun p ↦ by fin_cases p <;> simp [gammaNonmono_b, vec2]) yStar ρ lam = e4 idx := by
  subst hy hρ
  have hf := gammaNonmono_f_vals
  refine gammaNonmonoMOMKP.solveMOMKP_eq_of_strictMin (fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (fun p ↦ by fin_cases p <;> simp [gammaNonmono_b, vec2]) (vec2 24 24) (1 / 1000) lam
      ⟨e4_mem_binaryPoints idx, ?_⟩ fun x hx hne ↦ ?_
  · change ∑ p : Fin 2, (1 : ℝ) * ∑ j : Fin 4, gammaNonmono_a p j *
        MOMKPInstance.projVec (e4 idx) j ≤ ∑ p : Fin 2, 1 * gammaNonmono_b p
    fin_cases idx <;> simp [gammaNonmono_a, gammaNonmono_b, vec4, vec2] <;> norm_num
  · rcases hlam with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine augCheb2_lt_5 gammaNonmonoMOMKP.toMOMIP.g gammaNonmonoMOMKP.toMOMIP.b 0 hf
        hf.2.2.1 hf.2.2.2.1 ?_ (Or.inl rfl) (Or.inr ?_) (Or.inr ?_) (Or.inr ?_)
        (gammaNonmono_surr_cases hx) hne <;> (simp [vec2]; norm_num)
    · refine augCheb2_lt_5 gammaNonmonoMOMKP.toMOMIP.g gammaNonmonoMOMKP.toMOMIP.b 1 hf
        hf.2.2.2.2.1 hf.2.2.2.2.2.1 ?_ (Or.inr ?_) (Or.inl rfl) (Or.inr ?_) (Or.inr ?_)
        (gammaNonmono_surr_cases hx) hne <;> (simp [vec2]; norm_num)
    · refine augCheb2_lt_5 gammaNonmonoMOMKP.toMOMIP.g gammaNonmonoMOMKP.toMOMIP.b 2 hf
        hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.1 ?_ (Or.inr ?_) (Or.inr ?_) (Or.inl rfl) (Or.inr ?_)
        (gammaNonmono_surr_cases hx) hne <;> (simp [vec2]; norm_num)

/-- **Section 5.5 non-monotonicity of `U_0` and `G_{P_{sub}, 0}` in `\gamma`**: on the bounded
0-1 MOMKP `gammaNonmonoMOMKP` with `y* = (24, 24)`, `\rho = 1/1000`, `\lambda = (1/2, 1/2)`,
incumbent `e_0` (optimal for `(\ref{eq2.2})`), and `\mu = (1, 1)` (`Chute1`), increasing
`\gamma` from `2` to `3` increases `U_0` from `19` to `22` and strictly increases
`G_{P_{sub}, 0}`. -/
theorem gammaNonmono_chute1_strict_worsening :
    let lam : Fin 2 → ℝ := vec2 (1 / 2) (1 / 2)
    let yStar : Fin 2 → ℝ := vec2 24 24
    let ρ : ℝ := 1 / 1000
    let lBarOpt : Fin 2 → Option ℝ := fun _ ↦ some 0
    let solve := gammaNonmonoMOMKP.solveMOMKP (fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (fun p ↦ by fin_cases p <;> simp [gammaNonmono_b, vec2]) yStar ρ
    let res2 := gammaNonmonoMOMKP.toMOMIP.chute1 lam yStar ρ yStar lBarOpt (e4 0) 2 (fun _ ↦ solve)
    let res3 := gammaNonmonoMOMKP.toMOMIP.chute1 lam yStar ρ yStar lBarOpt (e4 0) 3 (fun _ ↦ solve)
    let L : Fin 2 → ℝ :=
      gammaNonmonoMOMKP.toMOMIP.lowerBoundVec {e4 0} lam yStar ρ yStar lBarOpt
    let U2 : Fin 2 → ℝ := fun l ↦
      (gammaNonmonoMOMKP.toMOMIP.findUpperShell lam yStar L 2 solve l).2
    let U3 : Fin 2 → ℝ := fun l ↦
      (gammaNonmonoMOMKP.toMOMIP.findUpperShell lam yStar L 3 solve l).2
    gammaNonmonoMOMKP.toMOMIP.IsParetoOptimal (e4 0) ∧
      gammaNonmonoMOMKP.toMOMIP.IsParetoOptimal (e4 3) ∧
      U2 0 = 19 ∧ U3 0 = 22 ∧
      MOMIPProblem.paretoSuboptGap L U2 0 < MOMIPProblem.paretoSuboptGap L U3 0 ∧
      gammaNonmonoMOMKP.toMOMIP.IsLowerShell res2.1 ∧
      gammaNonmonoMOMKP.toMOMIP.IsUpperShell res2.2.1 ∧
      (∀ l, gammaNonmonoMOMKP.toMOMIP.outcome (e4 0) l ∈ res2.2.2 l) ∧
      (∀ l, gammaNonmonoMOMKP.toMOMIP.outcome (e4 0) l ∈ res3.2.2 l) := by
  intro lam yStar ρ lBarOpt solve res2 res3 L U2 U3
  have hf := gammaNonmono_f_vals
  have hfeas0 : e4 0 ∈ gammaNonmonoMOMKP.toMOMIP.feasibleSet := by
    rw [gammaNonmonoMOMKP.mem_feasibleSet_toMOMIP_iff, MOMKPInstance.mem_feasibleSet_iff]
    refine ⟨e4_mem_binaryPoints 0, fun p ↦ ?_⟩
    fin_cases p <;> simp [gammaNonmono_a, gammaNonmono_b, vec4, vec2]
  have hfeas3 : e4 3 ∈ gammaNonmonoMOMKP.toMOMIP.feasibleSet := by
    rw [gammaNonmonoMOMKP.mem_feasibleSet_toMOMIP_iff, MOMKPInstance.mem_feasibleSet_iff]
    refine ⟨e4_mem_binaryPoints 3, fun p ↦ ?_⟩
    fin_cases p <;> simp [gammaNonmono_a, gammaNonmono_b, vec4, vec2]
  have hpo0 : gammaNonmonoMOMKP.toMOMIP.IsParetoOptimal (e4 0) :=
    MOMIPProblem.isParetoOptimal_iff.mpr ⟨hfeas0, fun x hx hle ↦ by
      rcases gammaNonmono_feas_cases hx with rfl | rfl | rfl
      · have h0 := hle 0; linarith [hf.1, hf.2.2.1]
      · rfl
      · have h0 := hle 0; linarith [hf.2.2.1, hf.2.2.2.2.2.2.2.2.1]⟩
  have hpo3 : gammaNonmonoMOMKP.toMOMIP.IsParetoOptimal (e4 3) :=
    MOMIPProblem.isParetoOptimal_iff.mpr ⟨hfeas3, fun x hx hle ↦ by
      rcases gammaNonmono_feas_cases hx with rfl | rfl | rfl
      · have h1 := hle 1; linarith [hf.2.1, hf.2.2.2.2.2.2.2.2.2]
      · have h1 := hle 1; linarith [hf.2.2.2.1, hf.2.2.2.2.2.2.2.2.2]
      · rfl⟩
  have he0_min : IsMinOn (gammaNonmonoMOMKP.toMOMIP.augChebObj lam yStar ρ)
      gammaNonmonoMOMKP.toMOMIP.feasibleSet (e4 0) := fun x hx ↦ by
    rcases gammaNonmono_feas_cases hx with rfl | rfl | rfl
    · exact augCheb2_le_of_vals hf.2.2.1 hf.2.2.2.1 hf.1 hf.2.1
        (by simp [lam, yStar, ρ, vec2]; norm_num)
    · exact le_rfl
    · exact augCheb2_le_of_vals hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.2.2.2.2.1
        hf.2.2.2.2.2.2.2.2.2 (by simp [lam, yStar, ρ, vec2]; norm_num)
  have hs_e0 : gammaNonmonoMOMKP.toMOMIP.augChebObj lam yStar ρ (e4 0) = 4.016 := by
    rw [augChebObj_two_apply]
    change max (lam 0 * (yStar 0 - gammaNonmonoMOMKP.toMOMIP.f 0 (e4 0)))
        (lam 1 * (yStar 1 - gammaNonmonoMOMKP.toMOMIP.f 1 (e4 0))) +
      ρ * ((yStar 0 - gammaNonmonoMOMKP.toMOMIP.f 0 (e4 0)) +
        (yStar 1 - gammaNonmonoMOMKP.toMOMIP.f 1 (e4 0))) = 4.016
    rw [hf.2.2.1, hf.2.2.2.1]; simp only [lam, yStar, ρ, vec2]; norm_num
  have hL0 : L 0 = 24 - (4.016 : ℝ) / 0.501 :=
    lowerBoundVec_singleton_two lam yStar ρ lBarOpt 0 rfl 4.016 hs_e0 _
      (by simp [lam, yStar, ρ, vec2]; norm_num) (by norm_num)
  have hL1 : L 1 = 24 - (4.016 : ℝ) / 0.501 :=
    lowerBoundVec_singleton_two lam yStar ρ lBarOpt 1 rfl 4.016 hs_e0 _
      (by simp [lam, yStar, ρ, vec2]; norm_num) (by norm_num)
  have hL_bounds : 15.9 < L 0 ∧ L 0 < 16 ∧ 15.9 < L 1 ∧ L 1 < 16 := by
    rw [hL0, hL1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  have hsolve_e1 := gammaNonmono_solve_idx 1 _ yStar ρ rfl rfl (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hsolve_e0 := gammaNonmono_solve_idx 0 _ yStar ρ rfl rfl (Or.inl ⟨rfl, rfl⟩)
  have hsolve_e2 := gammaNonmono_solve_idx 2 _ yStar ρ rfl rfl (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hU2 : U2 0 = 19 := by
    dsimp only [U2]; rw [MOMIPProblem.findUpperShell_def,
      one_step_upperShell_eval true true yStar L solve (e4 1) 19 hsolve_e1
        (by linarith [hf.2.2.2.2.1, hL_bounds.2.1])
        (by linarith [hf.2.2.2.2.2.1, hL_bounds.2.2.1]) hf.2.2.2.2.1]
    simp only [Bool.cond_true, yStar, vec2]; norm_num
  have hU3 : U3 0 = 22 := by
    have hfl : Nat.floor (3 : ℝ) + 1 = 4 := by rw [Nat.floor_ofNat]
    have hprobe_23 :
        MOMIPProblem.probeStep (MOMIPProblem.initProbeWeights lam 0 ((1 - lam 0) / 3)) 0
          ((1 - lam 0) / 3) = vec2 (2 / 3) (1 / 3) := by
      ext l; fin_cases l <;>
        simp [MOMIPProblem.probeStep_apply, MOMIPProblem.initProbeWeights_def,
          lam, vec2] <;> norm_num
    have hlt1 : MOMIPProblem.initProbeWeights lam 0 ((1 - lam 0) / 3) 0 < 1 := by
      simp [MOMIPProblem.initProbeWeights_def, lam, vec2]; norm_num
    have hok1 : MOMIPProblem.probeGuard true 2 0 ((1 - lam 0) / 3)
        (MOMIPProblem.initProbeWeights lam 0 ((1 - lam 0) / 3)) :=
      MOMIPProblem.probeGuard_true.mpr fun l hl ↦ by
        fin_cases l
        · exact (hl rfl).elim
        · simp [MOMIPProblem.initProbeWeights_def, lam, vec2]; norm_num
    have hnsrc : ¬ gammaNonmonoMOMKP.toMOMIP.IsUpperBoundSource L (e4 0) (0 : Fin 2) := by
      intro h; have := h.2 (1 : Fin 2) (by decide)
      change gammaNonmonoMOMKP.toMOMIP.f 1 (e4 0) ≤ L 1 at this
      linarith [hf.2.2.2.1, hL_bounds.2.2.2]
    have hprobe_56 : MOMIPProblem.probeStep (Function.update (vec2 (2 / 3) (1 / 3)) 0
        ((vec2 (2 / 3) (1 / 3)) 0 + (1 - lam 0) / 3)) 0 ((1 - lam 0) / 3) =
        vec2 (5 / 6) (1 / 6) := by
      ext l; fin_cases l <;> simp [MOMIPProblem.probeStep_apply, lam, vec2] <;> norm_num
    have hlt2 : Function.update (vec2 (2 / 3) (1 / 3)) 0
        ((vec2 (2 / 3) (1 / 3)) 0 + (1 - lam 0) / 3) 0 < 1 := by simp [lam, vec2]; norm_num
    have hok2 : MOMIPProblem.probeGuard true 2 0 ((1 - lam 0) / 3)
        (Function.update (vec2 (2 / 3) (1 / 3)) 0
          ((vec2 (2 / 3) (1 / 3)) 0 + (1 - lam 0) / 3)) :=
      MOMIPProblem.probeGuard_true.mpr fun l hl ↦ by
        fin_cases l
        · exact (hl rfl).elim
        · simp [lam, vec2]; norm_num
    have hsrc2 : gammaNonmonoMOMKP.toMOMIP.IsUpperBoundSource L (e4 2) (0 : Fin 2) :=
      isUpperBoundSource_two_zero (by linarith [hf.2.2.2.2.2.2.1, hL_bounds.2.1])
        (by linarith [hf.2.2.2.2.2.2.2.1, hL_bounds.2.2.1])
    dsimp only [U3]
    rw [MOMIPProblem.findUpperShell_def, hfl, MOMIPProblem.findUpperShellLoop_succ]
    dsimp only
    rw [ite_eq_left hlt1, ite_eq_left hok1, hprobe_23,
      show solve (vec2 (2 / 3) (1 / 3)) = e4 0 from hsolve_e0,
      ite_eq_right hnsrc, MOMIPProblem.findUpperShellLoop_succ]
    dsimp only
    rw [ite_eq_left hlt2, ite_eq_left hok2, hprobe_56,
      show solve (vec2 (5 / 6) (1 / 6)) = e4 2 from hsolve_e2,
      ite_eq_left hsrc2]
    change min (yStar 0) (gammaNonmonoMOMKP.toMOMIP.f 0 (e4 2)) = 22
    rw [hf.2.2.2.2.2.2.1]; simp only [yStar, vec2]; norm_num
  have hgap : MOMIPProblem.paretoSuboptGap L U2 0 < MOMIPProblem.paretoSuboptGap L U3 0 := by
    rw [MOMIPProblem.paretoSuboptGap_def, MOMIPProblem.paretoSuboptGap_def, hU2, hU3]
    have hdiv : ((19 : ℝ) - L 0) / 19 < (22 - L 0) / 22 := by
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith [hL_bounds.1]
    exact mul_lt_mul_of_pos_left hdiv (by norm_num)
  have hlam_pos : ∀ l, 0 < lam l := fun l ↦ by fin_cases l <;> simp [lam, vec2]
  have hlam_lt : ∀ l, lam l < 1 := fun l ↦ by fin_cases l <;> simp [lam, vec2] <;> norm_num
  have hprobe2 : ∃ lBar : Fin 2, lam lBar + (1 - lam lBar) / 2 < 1 ∧
      ∀ l : Fin 2, l ≠ lBar → 0 < lam l - ((1 - lam lBar) / 2) / ((2 : ℝ) - 1) :=
    ⟨0, by simp [lam, vec2]; norm_num, fun l hl ↦ by
      fin_cases l
      · exact (hl rfl).elim
      · simp [lam, vec2]; norm_num⟩
  have hsub := gammaNonmonoMOMKP.toMOMIP_feasibleSet_subset_surrogateSet (fun _ ↦ zero_le_one)
  have hmem : ∀ w : Fin 2 → ℝ, (∀ l, 0 < w l) →
      solve w ∈ gammaNonmonoMOMKP.surrogateSet (fun _ ↦ 1) :=
    fun w _ ↦ gammaNonmonoMOMKP.solveMOMKP_mem _ _ _ yStar ρ w
  have hmin : ∀ w : Fin 2 → ℝ, (∀ l, 0 < w l) →
      IsMinOn (gammaNonmonoMOMKP.toMOMIP.augChebObj w yStar ρ)
        (gammaNonmonoMOMKP.surrogateSet (fun _ ↦ 1)) (solve w) :=
    fun w _ ↦ gammaNonmonoMOMKP.solveMOMKP_isMinOn _ _ _ yStar ρ w
  have hprior : ∀ l : Fin 2, gammaNonmonoMOMKP.toMOMIP.f l (e4 0) ≤ yStar l := fun l ↦ by
    fin_cases l <;> simp [MOMKPInstance.toMOMIP_f, gammaNonmono_c, vec4, vec2, yStar] <;> norm_num
  have hlBar : ∀ (l : Fin 2) (lb : ℝ),
      lBarOpt l = some lb → lb ≤ gammaNonmonoMOMKP.toMOMIP.f l (e4 0) := fun l lb h ↦ by
    have : lb = 0 := by simpa [lBarOpt] using h.symm
    subst this; fin_cases l <;>
      simp [MOMKPInstance.toMOMIP_f, gammaNonmono_c, vec4]
  refine ⟨hpo0, hpo3, hU2, hU3, hgap, ?_, ?_, ?_, ?_⟩
  · exact MOMIPProblem.chute_isLowerShell lam yStar ρ yStar lBarOpt hfeas0 2 solve
  · exact MOMIPProblem.chute_isUpperShell (by decide : 0 < gammaNonmonoMOMKP.toMOMIP.k)
      hsub (by norm_num) (by norm_num) lBarOpt (e4 0) hlam_pos hlam_lt hprobe2 solve hmem hmin
  · exact MOMIPProblem.outcome_mem_chute_intervalRepr (by decide : 0 < gammaNonmonoMOMKP.toMOMIP.k)
      hsub (by norm_num) (by norm_num) hfeas0 hlam_pos hlam_lt solve hmem hmin hfeas0 he0_min
      hprior hlBar hprior
  · exact MOMIPProblem.outcome_mem_chute_intervalRepr (by decide : 0 < gammaNonmonoMOMKP.toMOMIP.k)
      hsub (by norm_num) (by norm_num) hfeas0 hlam_pos hlam_lt solve hmem hmin hfeas0 he0_min
      hprior hlBar hprior

/-! #### Witness 2: Strict tightening of `Chute2` over `Chute1` (Section 5.4) -/

/-- Objective profit matrix `c` for `chute2TighterMOMKP`. -/
def chute2Tighter_c (l : Fin 2) (j : Fin 4) : ℝ :=
  if l.val = 0 then vec4 10 5 14 12 j else vec4 5 10 3 4 j

/-- Constraint weight matrix `a` for `chute2TighterMOMKP`. -/
def chute2Tighter_a (p : Fin 2) (j : Fin 4) : ℝ :=
  if p.val = 0 then vec4 2 2 3 2 j else vec4 2 2 0 4 j

/-- Knapsack capacities `b` for `chute2TighterMOMKP`. -/
def chute2Tighter_b : Fin 2 → ℝ := vec2 2 2

/-- Concrete 4-item, 2-constraint, 2-objective 0-1 MOMKP witnessing strict tightening of `U_0`
and `G_{P_{sub}, 0}` under `Chute2` (`\tilde{\mu} = (1, 0)`) compared to `Chute1` (`\mu = (1, 1)`).
-/
@[reducible]
def chute2TighterMOMKP : MOMKPInstance where
  n := 4
  m := 2
  k := 2
  c := chute2Tighter_c
  a := chute2Tighter_a
  b := chute2Tighter_b

private lemma chute2Tighter_surr1_cases {x : Fin (0 + 4) → ℝ}
    (hx : x ∈ chute2TighterMOMKP.surrogateSet (fun _ ↦ 1)) :
    x = 0 ∨ x = e4 0 ∨ x = e4 1 ∨ x = e4 2 := by
  rcases hx with ⟨hbin, hsum⟩
  change ∑ p : Fin 2, (1 : ℝ) * ∑ j : Fin 4, chute2Tighter_a p j * MOMKPInstance.projVec x j ≤
    ∑ p : Fin 2, (1 : ℝ) * chute2Tighter_b p at hsum
  simp only [one_mul, Fin.sum_univ_two, Fin.sum_univ_four, chute2Tighter_a, chute2Tighter_b,
    vec4, vec2, Fin.val_zero, Fin.val_one, Fin.val_two, MOMKPInstance.projVec] at hsum
  norm_num at hsum
  rcases binary4_surr_cases hbin 4 4 3 6 4 (by linarith) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) with
    rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exfalso; simp [e4, MOMKPInstance.embedVec] at hsum; norm_num at hsum

private lemma chute2Tighter_surr2_cases {x : Fin (0 + 4) → ℝ}
    (hx : x ∈ chute2TighterMOMKP.surrogateSet (vec2 1 0)) :
    x = 0 ∨ x = e4 0 ∨ x = e4 1 ∨ x = e4 2 ∨ x = e4 3 := by
  rcases hx with ⟨hbin, hsum⟩
  change ∑ p : Fin 2, vec2 1 0 p * ∑ j : Fin 4,
      chute2Tighter_a p j * MOMKPInstance.projVec x j ≤
    ∑ p : Fin 2, vec2 1 0 p * chute2Tighter_b p at hsum
  simp only [Fin.sum_univ_two, Fin.sum_univ_four, chute2Tighter_a, chute2Tighter_b, vec4, vec2,
    Fin.val_zero, Fin.val_one, Fin.val_two, MOMKPInstance.projVec] at hsum
  norm_num at hsum
  exact binary4_surr_cases hbin 2 2 3 2 2 (by linarith) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma chute2Tighter_f_vals :
    chute2TighterMOMKP.toMOMIP.f (0 : Fin 2) 0 = 0 ∧
    chute2TighterMOMKP.toMOMIP.f (1 : Fin 2) 0 = 0 ∧
    chute2TighterMOMKP.toMOMIP.f (0 : Fin 2) (e4 0) = 10 ∧
    chute2TighterMOMKP.toMOMIP.f (1 : Fin 2) (e4 0) = 5 ∧
    chute2TighterMOMKP.toMOMIP.f (0 : Fin 2) (e4 1) = 5 ∧
    chute2TighterMOMKP.toMOMIP.f (1 : Fin 2) (e4 1) = 10 ∧
    chute2TighterMOMKP.toMOMIP.f (0 : Fin 2) (e4 2) = 14 ∧
    chute2TighterMOMKP.toMOMIP.f (1 : Fin 2) (e4 2) = 3 ∧
    chute2TighterMOMKP.toMOMIP.f (0 : Fin 2) (e4 3) = 12 ∧
    chute2TighterMOMKP.toMOMIP.f (1 : Fin 2) (e4 3) = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [MOMKPInstance.toMOMIP_f, chute2Tighter_c, vec4, projVec_zero]

/-- **Section 5.4 strict tightening of `Chute2` over `Chute1`**: on `chute2TighterMOMKP` with
`y* = (16, 16)`, `\rho = 1/1000`, `\lambda = (1/2, 1/2)`, `\gamma = 2`, and incumbent `e_0`,
`Chute1` yields `U_0 = 14`, whereas `Chute2` with valid multipliers `\tilde{\mu} = (1, 0)` yields
`U_0 = 12 < 14` and strictly reduces `G_{P_{sub}, 0}`. -/
theorem chute2_strictly_tighter_than_chute1 :
    let lam : Fin 2 → ℝ := vec2 (1 / 2) (1 / 2)
    let yStar : Fin 2 → ℝ := vec2 16 16
    let ρ : ℝ := 1 / 1000
    let lBarOpt : Fin 2 → Option ℝ := fun _ ↦ some 0
    let μ2 : Fin 2 → ℝ := vec2 1 0
    let solve1 := chute2TighterMOMKP.solveMOMKP (fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (fun p ↦ by fin_cases p <;> simp [chute2Tighter_b, vec2]) yStar ρ
    let solve2 := chute2TighterMOMKP.solveMOMKP μ2
      (fun p ↦ by fin_cases p <;> simp [μ2, vec2])
      (fun p ↦ by fin_cases p <;> simp [chute2Tighter_b, vec2]) yStar ρ
    let L : Fin 2 → ℝ :=
      chute2TighterMOMKP.toMOMIP.lowerBoundVec {e4 0} lam yStar ρ yStar lBarOpt
    let U1 : Fin 2 → ℝ := fun l ↦
      (chute2TighterMOMKP.toMOMIP.findUpperShell lam yStar L 2 solve1 l).2
    let U2 : Fin 2 → ℝ := fun l ↦
      (chute2TighterMOMKP.toMOMIP.findUpperShell lam yStar L 2 solve2 l).2
    MOMIPProblem.IsValidSurrogateMultipliers μ2 ∧
      U1 0 = 14 ∧ U2 0 = 12 ∧
      MOMIPProblem.paretoSuboptGap L U2 0 < MOMIPProblem.paretoSuboptGap L U1 0 := by
  intro lam yStar ρ lBarOpt μ2 solve1 solve2 L U1 U2
  have hf := chute2Tighter_f_vals
  have hμ2 : MOMIPProblem.IsValidSurrogateMultipliers μ2 := by
    refine ⟨fun p ↦ by fin_cases p <;> simp [μ2, vec2], fun h ↦ ?_⟩
    have h0 := congrFun h 0; simp [μ2, vec2] at h0
  have hs_e0 : chute2TighterMOMKP.toMOMIP.augChebObj lam yStar ρ (e4 0) = 5.517 := by
    rw [augChebObj_two_apply]
    change max (lam 0 * (yStar 0 - chute2TighterMOMKP.toMOMIP.f 0 (e4 0)))
        (lam 1 * (yStar 1 - chute2TighterMOMKP.toMOMIP.f 1 (e4 0))) +
      ρ * ((yStar 0 - chute2TighterMOMKP.toMOMIP.f 0 (e4 0)) +
        (yStar 1 - chute2TighterMOMKP.toMOMIP.f 1 (e4 0))) = 5.517
    rw [hf.2.2.1, hf.2.2.2.1]; simp only [lam, yStar, ρ, vec2]; norm_num
  have hL0 : L 0 = 16 - (5.517 : ℝ) / 0.501 :=
    lowerBoundVec_singleton_two lam yStar ρ lBarOpt 0 rfl 5.517 hs_e0 _
      (by simp [lam, yStar, ρ, vec2]; norm_num) (by norm_num)
  have hL1 : L 1 = 16 - (5.517 : ℝ) / 0.501 :=
    lowerBoundVec_singleton_two lam yStar ρ lBarOpt 1 rfl 5.517 hs_e0 _
      (by simp [lam, yStar, ρ, vec2]; norm_num) (by norm_num)
  have hL_bounds : 4.9 < L 0 ∧ L 0 < 5 ∧ 4.9 < L 1 ∧ L 1 < 5 := by
    rw [hL0, hL1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  have hsurr1 : e4 2 ∈ chute2TighterMOMKP.surrogateSet (fun _ ↦ 1) := by
    refine ⟨e4_mem_binaryPoints 2, ?_⟩
    change ∑ p : Fin 2, (1 : ℝ) * ∑ j : Fin 4, chute2Tighter_a p j *
        MOMKPInstance.projVec (e4 2) j ≤ ∑ p : Fin 2, 1 * chute2Tighter_b p
    simp [chute2Tighter_a, chute2Tighter_b, vec4, vec2]; norm_num
  have hsurr2 : e4 3 ∈ chute2TighterMOMKP.surrogateSet μ2 := by
    refine ⟨e4_mem_binaryPoints 3, ?_⟩
    change ∑ p : Fin 2, μ2 p * ∑ j : Fin 4, chute2Tighter_a p j *
        MOMKPInstance.projVec (e4 3) j ≤ ∑ p : Fin 2, μ2 p * chute2Tighter_b p
    simp [chute2Tighter_a, chute2Tighter_b, μ2, vec4, vec2]
  have hsolve1 : solve1 (vec2 (3 / 4) (1 / 4)) = e4 2 := by
    refine chute2TighterMOMKP.solveMOMKP_eq_of_strictMin _ _ _ _ _ _ hsurr1 fun x hx hne ↦ ?_
    rcases chute2Tighter_surr1_cases hx with rfl | rfl | rfl | rfl
    · exact augCheb2_lt_of_vals hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.1 hf.1 hf.2.1
        (by simp [yStar, ρ, vec2]; norm_num)
    · exact augCheb2_lt_of_vals hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.1 hf.2.2.1 hf.2.2.2.1
        (by simp [yStar, ρ, vec2]; norm_num)
    · exact augCheb2_lt_of_vals hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.1 hf.2.2.2.2.1
        hf.2.2.2.2.2.1 (by simp [yStar, ρ, vec2]; norm_num)
    · exact (hne rfl).elim
  have hsolve2 : solve2 (vec2 (3 / 4) (1 / 4)) = e4 3 := by
    refine chute2TighterMOMKP.solveMOMKP_eq_of_strictMin _ _ _ _ _ _ hsurr2 fun x hx hne ↦ ?_
    refine augCheb2_lt_5 chute2TighterMOMKP.toMOMIP.g chute2TighterMOMKP.toMOMIP.b
      (lam := vec2 (3 / 4) (1 / 4)) 3 hf hf.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2 ?_
      (Or.inr ?_) (Or.inr ?_) (Or.inr ?_) (Or.inl rfl)
      (chute2Tighter_surr2_cases hx) hne <;> (simp [yStar, ρ, vec2]; norm_num)
  have hU1 : U1 0 = 14 := by
    dsimp only [U1]; rw [MOMIPProblem.findUpperShell_def,
      one_step_upperShell_eval true true yStar L solve1 (e4 2) 14 hsolve1
        (by linarith [hf.2.2.2.2.2.2.1, hL_bounds.2.1])
        (by linarith [hf.2.2.2.2.2.2.2.1, hL_bounds.2.2.1]) hf.2.2.2.2.2.2.1]
    simp only [Bool.cond_true, yStar, vec2]; norm_num
  have hU2 : U2 0 = 12 := by
    dsimp only [U2]; rw [MOMIPProblem.findUpperShell_def,
      one_step_upperShell_eval true true yStar L solve2 (e4 3) 12 hsolve2
        (by linarith [hf.2.2.2.2.2.2.2.2.1, hL_bounds.2.1])
        (by linarith [hf.2.2.2.2.2.2.2.2.2, hL_bounds.2.2.1]) hf.2.2.2.2.2.2.2.2.1]
    simp only [Bool.cond_true, yStar, vec2]; norm_num
  have hgap : MOMIPProblem.paretoSuboptGap L U2 0 < MOMIPProblem.paretoSuboptGap L U1 0 := by
    rw [MOMIPProblem.paretoSuboptGap_def, MOMIPProblem.paretoSuboptGap_def, hU1, hU2]
    have hdiv : ((12 : ℝ) - L 0) / 12 < (14 - L 0) / 14 := by
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith [hL_bounds.1]
    exact mul_lt_mul_of_pos_left hdiv (by norm_num)
  exact ⟨hμ2, hU1, hU2, hgap⟩

/-! #### Witness 3: Tri-criteria (`k = 3`) MOMKP instantiation of `Chute` -/

/-- Objective profit matrix `c` for `triCriteriaMOMKP`. -/
def triCriteria_c (l : Fin 3) (j : Fin 3) : ℝ :=
  if l.val = 0 then vec3 10 2 2 j else if l.val = 1 then vec3 2 10 2 j else vec3 2 2 10 j

/-- Constraint weight matrix `a` for `triCriteriaMOMKP`. -/
def triCriteria_a (p : Fin 2) (j : Fin 3) : ℝ :=
  if p.val = 0 then vec3 2 2 3 j else vec3 2 2 1 j

/-- Knapsack capacities `b` for `triCriteriaMOMKP`. -/
def triCriteria_b : Fin 2 → ℝ := vec2 2 2

/-- A concrete 3-item, 2-constraint, 3-objective (`k = 3`) 0-1 MOMKP witnessing `Chute`
soundness (`IsLowerShell`, `IsUpperShell`, and `\eqref{eq_bounds}` interval containment) on a
non-degenerate tri-criteria instance. -/
@[reducible]
def triCriteriaMOMKP : MOMKPInstance where
  n := 3
  m := 2
  k := 3
  c := triCriteria_c
  a := triCriteria_a
  b := triCriteria_b

private lemma triCriteria_isStandard : triCriteriaMOMKP.IsStandard := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro l j; fin_cases l <;> fin_cases j <;> simp [triCriteria_c, vec3]
  · intro p j; fin_cases p <;> fin_cases j <;> simp [triCriteria_a, vec3]

private lemma triCriteria_f_vals :
    triCriteriaMOMKP.toMOMIP.f (0 : Fin 3) 0 = 0 ∧
    triCriteriaMOMKP.toMOMIP.f (1 : Fin 3) 0 = 0 ∧
    triCriteriaMOMKP.toMOMIP.f (2 : Fin 3) 0 = 0 ∧
    triCriteriaMOMKP.toMOMIP.f (0 : Fin 3) (e3 0) = 10 ∧
    triCriteriaMOMKP.toMOMIP.f (1 : Fin 3) (e3 0) = 2 ∧
    triCriteriaMOMKP.toMOMIP.f (2 : Fin 3) (e3 0) = 2 ∧
    triCriteriaMOMKP.toMOMIP.f (0 : Fin 3) (e3 1) = 2 ∧
    triCriteriaMOMKP.toMOMIP.f (1 : Fin 3) (e3 1) = 10 ∧
    triCriteriaMOMKP.toMOMIP.f (2 : Fin 3) (e3 1) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [MOMKPInstance.toMOMIP_f, triCriteria_c, vec3, projVec_zero]

/-- Soundness verification for `Chute` on the tri-criteria 0-1 MOMKP `triCriteriaMOMKP` with
`\lambda = (1/3, 1/3, 1/3)`, `\gamma = 3`, `y* = (12, 12, 12)`, `\rho = 1/1000`, and
incumbent `e_0`. -/
theorem triCriteria_chute_witness :
    let lam : Fin 3 → ℝ := vec3 (1 / 3) (1 / 3) (1 / 3)
    let yStar : Fin 3 → ℝ := vec3 12 12 12
    let ρ : ℝ := 1 / 1000
    let lBarOpt : Fin 3 → Option ℝ := fun _ ↦ some 0
    let solve := triCriteriaMOMKP.solveMOMKP (fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (fun p ↦ by fin_cases p <;> simp [triCriteria_b, vec2]) yStar ρ
    let res := triCriteriaMOMKP.toMOMIP.chute1 lam yStar ρ yStar lBarOpt (e3 0) 3 (fun _ ↦ solve)
    triCriteriaMOMKP.IsStandard ∧ triCriteriaMOMKP.toMOMIP.IsParetoOptimal (e3 0) ∧
      triCriteriaMOMKP.toMOMIP.IsLowerShell res.1 ∧
      triCriteriaMOMKP.toMOMIP.IsUpperShell res.2.1 ∧
      ∀ l : Fin 3, triCriteriaMOMKP.toMOMIP.outcome (e3 0) l ∈ res.2.2 l := by
  intro lam yStar ρ lBarOpt solve res
  have hf := triCriteria_f_vals
  have hfeas0 : e3 0 ∈ triCriteriaMOMKP.toMOMIP.feasibleSet := by
    rw [triCriteriaMOMKP.mem_feasibleSet_toMOMIP_iff, MOMKPInstance.mem_feasibleSet_iff]
    refine ⟨e3_mem_binaryPoints 0, fun p ↦ ?_⟩
    fin_cases p <;> simp [triCriteria_a, triCriteria_b, vec3, vec2]
  have hfeas_cases : ∀ x ∈ triCriteriaMOMKP.toMOMIP.feasibleSet, x = 0 ∨ x = e3 0 ∨ x = e3 1 := by
    intro x hx
    rw [triCriteriaMOMKP.mem_feasibleSet_toMOMIP_iff, MOMKPInstance.mem_feasibleSet_iff] at hx
    have hc0 := hx.2 0
    change ∑ j : Fin 3, triCriteria_a 0 j * MOMKPInstance.projVec x j ≤ triCriteria_b 0 at hc0
    simp only [Fin.sum_univ_three, triCriteria_a, triCriteria_b, vec3, vec2,
      Fin.val_zero, Fin.val_one, Fin.val_two, MOMKPInstance.projVec] at hc0
    norm_num at hc0
    have hle : 2 * x 0 + 2 * x 1 + 3 * x 2 ≤ 2 := by linarith
    rcases binary3_le2_cases hx.1 hle (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exfalso; simp [e3, MOMKPInstance.embedVec] at hle; norm_num at hle
  have hmin0 : IsMinOn (triCriteriaMOMKP.toMOMIP.augChebObj lam yStar ρ)
      triCriteriaMOMKP.toMOMIP.feasibleSet (e3 0) := fun x hx ↦ by
    rcases hfeas_cases x hx with rfl | rfl | rfl
    · exact augCheb3_le_of_vals hf.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.1 hf.1 hf.2.1 hf.2.2.1
        (by simp [lam, yStar, ρ, vec3]; norm_num)
    · exact le_rfl
    · exact augCheb3_le_of_vals hf.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.1
        hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2
        (by simp [lam, yStar, ρ, vec3]; norm_num)
  have hpo0 : triCriteriaMOMKP.toMOMIP.IsParetoOptimal (e3 0) :=
    MOMIPProblem.isParetoOptimal_of_isMinOn_augChebObj
      (by decide : 0 < triCriteriaMOMKP.toMOMIP.k)
      (fun l ↦ by fin_cases l <;> simp [lam, vec3]) (by norm_num) hfeas0 hmin0
  have hlam_pos : ∀ l : Fin 3, 0 < lam l := fun l ↦ by fin_cases l <;> simp [lam, vec3]
  have hlam_lt : ∀ l : Fin 3, lam l < 1 := fun l ↦ by fin_cases l <;> simp [lam, vec3] <;> norm_num
  have hprobe : ∃ lBar : Fin 3, lam lBar + (1 - lam lBar) / 3 < 1 ∧
      ∀ l : Fin 3, l ≠ lBar → 0 < lam l - ((1 - lam lBar) / 3) / ((3 : ℝ) - 1) := by
    refine ⟨0, by simp [lam, vec3]; norm_num, fun l hl ↦ ?_⟩
    fin_cases l
    · exact (hl rfl).elim
    · simp [lam, vec3]; norm_num
    · simp [lam, vec3]; norm_num
  have hsub := triCriteriaMOMKP.toMOMIP_feasibleSet_subset_surrogateSet (fun _ ↦ zero_le_one)
  have hmem : ∀ w : Fin 3 → ℝ, (∀ l, 0 < w l) →
      solve w ∈ triCriteriaMOMKP.surrogateSet (fun _ ↦ 1) :=
    fun w _ ↦ triCriteriaMOMKP.solveMOMKP_mem _ _ _ yStar ρ w
  have hmin : ∀ w : Fin 3 → ℝ, (∀ l, 0 < w l) →
      IsMinOn (triCriteriaMOMKP.toMOMIP.augChebObj w yStar ρ)
        (triCriteriaMOMKP.surrogateSet (fun _ ↦ 1)) (solve w) :=
    fun w _ ↦ triCriteriaMOMKP.solveMOMKP_isMinOn _ _ _ yStar ρ w
  have hprior : ∀ l : Fin 3, triCriteriaMOMKP.toMOMIP.f l (e3 0) ≤ yStar l := fun l ↦ by
    fin_cases l <;> simp [MOMKPInstance.toMOMIP_f, triCriteria_c, vec3, yStar] <;> norm_num
  have hlBar : ∀ (l : Fin 3) (lb : ℝ),
      lBarOpt l = some lb → lb ≤ triCriteriaMOMKP.toMOMIP.f l (e3 0) := fun l lb h ↦ by
    have : lb = 0 := by simpa [lBarOpt] using h.symm
    subst this; fin_cases l <;> simp [MOMKPInstance.toMOMIP_f, triCriteria_c, vec3]
  refine ⟨triCriteria_isStandard, hpo0, ?_, ?_, ?_⟩
  · exact MOMIPProblem.chute_isLowerShell lam yStar ρ yStar lBarOpt hfeas0 3 solve
  · exact MOMIPProblem.chute_isUpperShell (by decide : 0 < triCriteriaMOMKP.toMOMIP.k)
      hsub (by norm_num) (by norm_num) lBarOpt (e3 0) hlam_pos hlam_lt hprobe solve hmem hmin
  · exact MOMIPProblem.outcome_mem_chute_intervalRepr (by decide : 0 < triCriteriaMOMKP.toMOMIP.k)
      hsub (by norm_num) (by norm_num) hfeas0 hlam_pos hlam_lt solve hmem hmin hfeas0 hmin0
      hprior hlBar hprior

/-! #### Concrete MOMKP counterexamples for `README.md#formalization-notes` -/

/-- **Erratum 1 concrete MOMKP counterexample**: on a standard 3-criteria 0-1 MOMKP with
`\lambda = (1/2, 1/8, 3/8) > 0` (`\sum \lambda_l = 1`) and `\gamma = 2`, raw `FindUpperShell`
(`\label{FindUpperShell_l}`, line 6 `< 0` break) probes `w = (3/4, 0, 1/4)` with `w_1 = 0`,
refuting the strict positivity claim `\lambda'_l > 0` (Section 4.1). -/
theorem erratum1_momkp_raw_probe_zero :
    let lam : Fin 3 → ℝ := vec3 (1 / 2) (1 / 8) (3 / 8)
    let yStar : Fin 3 → ℝ := vec3 12 12 12
    let ρ : ℝ := 1 / 1000
    let L : Fin 3 → ℝ := vec3 0 0 0
    let solve := triCriteriaMOMKP.solveMOMKP (fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (fun p ↦ by fin_cases p <;> simp [triCriteria_b, vec2]) yStar ρ
    let δ := (1 - lam 0) / 2
    triCriteriaMOMKP.IsStandard ∧
      (∀ l, 0 < lam l) ∧ ∑ l : Fin 3, lam l = 1 ∧
      ∃ w : Fin 3 → ℝ,
        MOMIPProblem.ProbedWeights false triCriteriaMOMKP.toMOMIP L (0 : Fin 3) δ solve
          (MOMIPProblem.initProbeWeights lam (0 : Fin 3) δ) w (Nat.floor (2 : ℝ) + 1) ∧
        w 1 = 0 := by
  intro lam yStar ρ L solve δ
  have hlam_pos : ∀ l : Fin 3, 0 < lam l := fun l ↦ by fin_cases l <;> simp [lam, vec3]
  have hlam_sum : ∑ l : Fin 3, lam l = 1 := by simp [Fin.sum_univ_three, lam, vec3]; norm_num
  have habs := MOMIPProblem.exists_raw_probe_not_pos triCriteriaMOMKP.toMOMIP rfl L solve
  have hlam_eq : (fun l : Fin 3 ↦
      if l.val = 0 then (1 : ℝ) / 2 else if l.val = 1 then 1 / 8 else 3 / 8) = lam := by
    ext l; fin_cases l <;> simp [lam, vec3]
  dsimp only at habs; rw [hlam_eq] at habs
  exact ⟨triCriteria_isStandard, hlam_pos, hlam_sum, habs⟩

/-- Objective profit matrix `c` for `erratum2MOMKP`. -/
def erratum2_c (l : Fin 2) (j : Fin 3) : ℝ :=
  if l.val = 0 then vec3 10 2 20 j else vec3 0 10 1 j

/-- Constraint weight matrix `a` for `erratum2MOMKP`. -/
def erratum2_a (p : Fin 2) (j : Fin 3) : ℝ :=
  if p.val = 0 then vec3 1 1 2 j else vec3 1 1 0 j

/-- Knapsack capacities `b` for `erratum2MOMKP`. -/
def erratum2_b : Fin 2 → ℝ := vec2 1 2

/-- Concrete 3-item, 2-constraint, 2-objective 0-1 MOMKP witnessing Erratum 2: an infeasible
surrogate minimizer `e_2 = (0, 0, 1) ∈ X'_0(1, 1) \setminus X_0` satisfies Lemma 1 with
`f_0(e_2) = 20 > 11 = y*_0`. -/
@[reducible]
def erratum2MOMKP : MOMKPInstance where
  n := 3
  m := 2
  k := 2
  c := erratum2_c
  a := erratum2_a
  b := erratum2_b

private lemma erratum2_surr_cases {x : Fin (0 + 3) → ℝ}
    (hx : x ∈ erratum2MOMKP.surrogateSet (fun _ ↦ 1)) :
    x = 0 ∨ x = e3 0 ∨ x = e3 1 ∨ x = e3 2 := by
  rcases hx with ⟨hbin, hsum⟩
  change ∑ p : Fin 2, 1 * ∑ j : Fin 3, erratum2_a p j * MOMKPInstance.projVec x j ≤
    ∑ p : Fin 2, 1 * erratum2_b p at hsum
  simp only [one_mul, Fin.sum_univ_two, Fin.sum_univ_three, erratum2_a, erratum2_b,
    vec3, vec2, Fin.val_zero, Fin.val_one, Fin.val_two, MOMKPInstance.projVec] at hsum
  norm_num at hsum
  have hle : 2 * x 0 + 2 * x 1 + 2 * x 2 ≤ 3 := by linarith
  exact binary3_le2_cases hbin hle (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma erratum2_feas_cases {x : Fin (0 + 3) → ℝ}
    (hx : x ∈ erratum2MOMKP.toMOMIP.feasibleSet) :
    x = 0 ∨ x = e3 0 ∨ x = e3 1 := by
  have hsub := erratum2MOMKP.toMOMIP_feasibleSet_subset_surrogateSet (fun _ ↦ zero_le_one) hx
  rcases erratum2_surr_cases hsub with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exfalso; rw [erratum2MOMKP.mem_feasibleSet_toMOMIP_iff, MOMKPInstance.mem_feasibleSet_iff] at hx
    have hc := hx.2 0
    change ∑ j : Fin 3, erratum2_a 0 j * MOMKPInstance.projVec (e3 2) j ≤ erratum2_b 0 at hc
    simp [erratum2_a, erratum2_b, vec3, vec2] at hc

private lemma erratum2_f_vals :
    erratum2MOMKP.toMOMIP.f (0 : Fin 2) 0 = 0 ∧
    erratum2MOMKP.toMOMIP.f (1 : Fin 2) 0 = 0 ∧
    erratum2MOMKP.toMOMIP.f (0 : Fin 2) (e3 0) = 10 ∧
    erratum2MOMKP.toMOMIP.f (1 : Fin 2) (e3 0) = 0 ∧
    erratum2MOMKP.toMOMIP.f (0 : Fin 2) (e3 1) = 2 ∧
    erratum2MOMKP.toMOMIP.f (1 : Fin 2) (e3 1) = 10 ∧
    erratum2MOMKP.toMOMIP.f (0 : Fin 2) (e3 2) = 20 ∧
    erratum2MOMKP.toMOMIP.f (1 : Fin 2) (e3 2) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [MOMKPInstance.toMOMIP_f, erratum2_c, vec3, projVec_zero]

/-- **Erratum 2 concrete MOMKP counterexample**: on the standard bounded 0-1 MOMKP `erratum2MOMKP`
with `y* = (11, 11) > \hat{y} = (10, 10)`, `\rho = 1/1000`, `\lambda = (1/2, 1/2)`, `\gamma = 2`,
and optimal incumbent `e_1`, raw `FindUpperShell` (`\label{FindUpperShell_l}`, line 13
`U_{\bar{l}} := f_{\bar{l}}(x)`) returns `U_0 = 20 > 11 = y*_0`, whereas repaired
`findUpperShell` returns `U_0 = 11 ≤ y*_0`. -/
theorem erratum2_momkp_raw_upperBound_gt_yStar :
    let lam : Fin 2 → ℝ := vec2 (1 / 2) (1 / 2)
    let yStar : Fin 2 → ℝ := vec2 11 11
    let ρ : ℝ := 1 / 1000
    let lBarOpt : Fin 2 → Option ℝ := fun _ ↦ some 0
    let solve := erratum2MOMKP.solveMOMKP (fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (fun p ↦ by fin_cases p <;> simp [erratum2_b, vec2]) yStar ρ
    let L : Fin 2 → ℝ :=
      erratum2MOMKP.toMOMIP.lowerBoundVec {e3 1} lam yStar ρ yStar lBarOpt
    erratum2MOMKP.IsStandard ∧
      (∀ x ∈ erratum2MOMKP.toMOMIP.feasibleSet, ∀ l, erratum2MOMKP.toMOMIP.f l x < yStar l) ∧
      IsMinOn (erratum2MOMKP.toMOMIP.augChebObj lam yStar ρ)
        erratum2MOMKP.toMOMIP.feasibleSet (e3 1) ∧
      (erratum2MOMKP.toMOMIP.findUpperShellRaw lam yStar L 2 solve (0 : Fin 2)).2 = 20 ∧
      yStar 0 < (erratum2MOMKP.toMOMIP.findUpperShellRaw lam yStar L 2 solve (0 : Fin 2)).2 ∧
      (erratum2MOMKP.toMOMIP.findUpperShell lam yStar L 2 solve (0 : Fin 2)).2 = 11 := by
  intro lam yStar ρ lBarOpt solve L
  have hf := erratum2_f_vals
  have hstd : erratum2MOMKP.IsStandard := by
    refine ⟨by decide, by decide, by decide, ?_, ?_⟩
    · intro l j; fin_cases l <;> fin_cases j <;> simp [erratum2_c, vec3]
    · intro p j; fin_cases p <;> fin_cases j <;> simp [erratum2_a, vec3]
  have hy_dom : ∀ x ∈ erratum2MOMKP.toMOMIP.feasibleSet, ∀ l,
      erratum2MOMKP.toMOMIP.f l x < yStar l := fun x hx l ↦ by
    rcases erratum2_feas_cases hx with rfl | rfl | rfl <;> fin_cases l <;>
      simp [MOMKPInstance.toMOMIP_f, erratum2_c, vec3, projVec_zero, yStar, vec2] <;> norm_num
  have he1_min : IsMinOn (erratum2MOMKP.toMOMIP.augChebObj lam yStar ρ)
      erratum2MOMKP.toMOMIP.feasibleSet (e3 1) := fun x hx ↦ by
    rcases erratum2_feas_cases hx with rfl | rfl | rfl
    · exact augCheb2_le_of_vals hf.2.2.2.2.1 hf.2.2.2.2.2.1 hf.1 hf.2.1
        (by simp [lam, yStar, ρ, vec2]; norm_num)
    · exact augCheb2_le_of_vals hf.2.2.2.2.1 hf.2.2.2.2.2.1 hf.2.2.1 hf.2.2.2.1
        (by simp [lam, yStar, ρ, vec2]; norm_num)
    · exact le_rfl
  have hs_e1 : erratum2MOMKP.toMOMIP.augChebObj lam yStar ρ (e3 1) = 4.51 := by
    rw [augChebObj_two_apply]
    change max (lam 0 * (yStar 0 - erratum2MOMKP.toMOMIP.f 0 (e3 1)))
        (lam 1 * (yStar 1 - erratum2MOMKP.toMOMIP.f 1 (e3 1))) +
      ρ * ((yStar 0 - erratum2MOMKP.toMOMIP.f 0 (e3 1)) +
        (yStar 1 - erratum2MOMKP.toMOMIP.f 1 (e3 1))) = 4.51
    rw [hf.2.2.2.2.1, hf.2.2.2.2.2.1]; simp only [lam, yStar, ρ, vec2]; norm_num
  have hL0 : L 0 = 11 - (4.51 : ℝ) / 0.501 := lowerBoundVec_singleton_two lam yStar ρ lBarOpt 0
    rfl 4.51 hs_e1 _ (by simp [lam, yStar, ρ, vec2]; norm_num) (by norm_num)
  have hL1 : L 1 = 11 - (4.51 : ℝ) / 0.501 := lowerBoundVec_singleton_two lam yStar ρ lBarOpt 1
    rfl 4.51 hs_e1 _ (by simp [lam, yStar, ρ, vec2]; norm_num) (by norm_num)
  have hL_bounds : 1.9 < L 0 ∧ L 0 < 2 ∧ 1.9 < L 1 ∧ L 1 < 2 := by
    rw [hL0, hL1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  have hsurr : e3 2 ∈ erratum2MOMKP.surrogateSet (fun _ ↦ 1) := by
    refine ⟨e3_mem_binaryPoints 2, ?_⟩
    change ∑ p : Fin 2, (1 : ℝ) * ∑ j : Fin 3, erratum2_a p j *
        MOMKPInstance.projVec (e3 2) j ≤ ∑ p : Fin 2, 1 * erratum2_b p
    simp [erratum2_a, erratum2_b, vec3, vec2, Fin.sum_univ_two]
  have hsolve_e2 : solve (vec2 (3 / 4) (1 / 4)) = e3 2 := by
    refine erratum2MOMKP.solveMOMKP_eq_of_strictMin _ _ _ _ _ _ hsurr fun x hx hne ↦ ?_
    rcases erratum2_surr_cases hx with rfl | rfl | rfl | rfl
    · exact augCheb2_lt_of_vals hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2 hf.1 hf.2.1
        (by simp [yStar, ρ, vec2]; norm_num)
    · exact augCheb2_lt_of_vals hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2 hf.2.2.1 hf.2.2.2.1
        (by simp [yStar, ρ, vec2]; norm_num)
    · exact augCheb2_lt_of_vals hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2 hf.2.2.2.2.1
        hf.2.2.2.2.2.1 (by simp [yStar, ρ, vec2]; norm_num)
    · exact (hne rfl).elim
  have hraw : (erratum2MOMKP.toMOMIP.findUpperShellRaw lam yStar L 2 solve (0 : Fin 2)).2 = 20 := by
    rw [MOMIPProblem.findUpperShellRaw_def, one_step_upperShell_eval false false yStar L solve
      (e3 2) 20 hsolve_e2 (by linarith [hf.2.2.2.2.2.2.1, hL_bounds.2.1])
      (by linarith [hf.2.2.2.2.2.2.2, hL_bounds.2.2.1]) hf.2.2.2.2.2.2.1]; rfl
  have hrep : (erratum2MOMKP.toMOMIP.findUpperShell lam yStar L 2 solve (0 : Fin 2)).2 = 11 := by
    rw [MOMIPProblem.findUpperShell_def, one_step_upperShell_eval true true yStar L solve
      (e3 2) 20 hsolve_e2 (by linarith [hf.2.2.2.2.2.2.1, hL_bounds.2.1])
      (by linarith [hf.2.2.2.2.2.2.2, hL_bounds.2.2.1]) hf.2.2.2.2.2.2.1]
    simp only [Bool.cond_true, yStar, vec2]; norm_num
  refine ⟨hstd, hy_dom, he1_min, hraw, ?_, hrep⟩
  rw [hraw]; simp only [yStar, vec2]; norm_num

end Papers.arxiv_2401_00292
