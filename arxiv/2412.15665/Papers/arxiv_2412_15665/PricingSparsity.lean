module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Wagner, Frauke Liers, "Quantum
   Subroutines in Branch-Price-and-Cut for Vehicle Routing", arXiv:2412.15665,
   https://arxiv.org/abs/2412.15665, DOI: https://doi.org/10.1109/TQE.2026.3688001. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15665.Cvrp
public import Papers.arxiv_2412_15665.PricingModel
public import Papers.arxiv_2412_15665.Qubo

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variable Count, Quadratic Monomial Count, and Density of the CPCTSP Pricing QUBO

This module constructs the explicit upper-triangular QUBO matrix for the CPCTSP pricing model
(`eq:qubo_costfunction_cpctsp`) and proves the variable count, quadratic monomial count, and
density bounds (`eq:nvar_improved`, `eq:nquad_improved`, `eq:dens_improved`, `main.tex:664-687`)
of Friedrich Wagner and Frauke Liers, *Quantum Subroutines in Branch-Price-and-Cut for Vehicle
Routing* (`arXiv:2412.15665`).

## Main definitions

* `cpctspNumVars`: total binary variable count `(n + 1) m + n + M` (`main.tex:664`).
* `cpctspPackVars` and `cpctspQuboMatrix`: explicit upper-triangular QUBO matrix realizing
  `cpctspCost` up to the constant offset `P · (m + d̃_min²)`.

## Main results

* `quboEval_cpctspQuboMatrix`: exact QUBO matrix representation of `C^CPCTSP`.
* `cpctsp_numVars_le`: `#Var(C^CPCTSP) ≤ n² + 2n + ⌈log₂ K⌉` (`eq:nvar_improved`).
* `cpctsp_numQuad_le` and `cpctsp_numQuad_le_cubic`: exact quadratic monomial count bound and
  `#Quad(C^CPCTSP) ≤ 3n³ + O(n²)` when `M = O(n)` (`eq:nquad_improved`).
* `cpctsp_density_le` and `cpctsp_density_le_inv_n`: sharp `O(m⁻¹)` density bound, yielding
  `ρ(C^CPCTSP) ∈ O(n⁻¹)` whenever `m = Ω(n)` (`eq:dens_improved`).
* `cpctsp_density_counterexample_m_eq_one`: when `m = 1` (`d_i = K`), the actual QUBO density is
  at least `2/5` for all `n ≥ 2`, showing that `m = Ω(n)` is necessary for `ρ ∈ O(n⁻¹)`.
-/

public section

namespace Papers.arxiv_2412_15665

/-! ### Elementary single-entry matrix combinators for upper-triangular QUBO assembly -/

private def pairMatrix {N : ℕ} (a b : Fin N) (c : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = a ∧ j = b then c else 0

private theorem quboEval_pairMatrix {N : ℕ} (a b : Fin N) (c : ℝ) (z : Fin N → Bool) :
    quboEval (pairMatrix a b c) z = c * bitVal (z a) * bitVal (z b) := by
  rw [quboEval_eq_sum]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [pairMatrix]
    · intro j _ hjb; simp [pairMatrix, hjb]
    · intro h; exact (h (Finset.mem_univ b)).elim
  · intro i _ hia
    exact Finset.sum_eq_zero fun j _ ↦ by simp [pairMatrix, hia]
  · intro h; exact (h (Finset.mem_univ a)).elim

private theorem quboEval_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin N) (Fin N) ℝ) (z : Fin N → Bool) :
    quboEval (∑ t ∈ s, M t) z = ∑ t ∈ s, quboEval (M t) z := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    rw [quboEval_eq_sum]
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, quboEval_add, ih, Finset.sum_insert ha]

private theorem isUpperTriangular_pairMatrix {N : ℕ} {a b : Fin N} (hab : a ≤ b) (c : ℝ) :
    IsUpperTriangular (pairMatrix a b c) := by
  rw [isUpperTriangular_iff]
  intro i j hji
  simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
  rintro rfl rfl
  exact (not_lt_of_ge hab hji).elim

private theorem isUpperTriangular_add {N : ℕ} {Q₁ Q₂ : Matrix (Fin N) (Fin N) ℝ}
    (h1 : IsUpperTriangular Q₁) (h2 : IsUpperTriangular Q₂) :
    IsUpperTriangular (Q₁ + Q₂) := by
  rw [isUpperTriangular_iff] at h1 h2 ⊢
  intro i j hji
  simp [h1 i j hji, h2 i j hji]

private theorem isUpperTriangular_smul {N : ℕ} (c : ℝ) {Q : Matrix (Fin N) (Fin N) ℝ}
    (h : IsUpperTriangular Q) : IsUpperTriangular (c • Q) := by
  rw [isUpperTriangular_iff] at h ⊢
  intro i j hji
  simp [h i j hji]

private theorem isUpperTriangular_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin N) (Fin N) ℝ) (h : ∀ t ∈ s, IsUpperTriangular (M t)) :
    IsUpperTriangular (∑ t ∈ s, M t) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, isUpperTriangular_iff]
    intro _ _ _; simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isUpperTriangular_add (h a (Finset.mem_insert_self a s))
      (ih fun t ht ↦ h t (Finset.mem_insert_of_mem ht))

private theorem sq_sum_weighted_bits {K : ℕ} (d : ℝ) (c : Fin K → ℝ) (z : Fin K → Bool) :
    (d + ∑ r : Fin K, c r * bitVal (z r)) ^ 2 =
      d ^ 2 +
      (∑ r : Fin K, (2 * d * c r + c r ^ 2) * bitVal (z r)) +
      ∑ r : Fin K, ∑ s ∈ Finset.univ.filter (fun s : Fin K ↦ r < s),
        (2 * c r * c s) * bitVal (z r) * bitVal (z s) := by
  have hsq : (∑ r : Fin K, c r * bitVal (z r)) ^ 2 =
      (∑ r : Fin K, c r ^ 2 * bitVal (z r)) +
      ∑ r : Fin K, ∑ s ∈ Finset.univ.filter (fun s : Fin K ↦ r < s),
        2 * c r * c s * bitVal (z r) * bitVal (z s) := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hsplit : ∀ r : Fin K,
        ∑ s : Fin K, c r * bitVal (z r) * (c s * bitVal (z s)) =
          (∑ s ∈ Finset.univ.filter (fun s : Fin K ↦ r < s),
            c r * bitVal (z r) * (c s * bitVal (z s))) +
          (∑ s ∈ Finset.univ.filter (fun s : Fin K ↦ s < r),
            c r * bitVal (z r) * (c s * bitVal (z s))) +
          c r ^ 2 * bitVal (z r) := by
      intro r
      have hdisj1 : Disjoint (Finset.univ.filter (fun s : Fin K ↦ r < s))
          (Finset.univ.filter (fun s : Fin K ↦ s < r)) := by
        rw [Finset.disjoint_filter]; intro s _ h1 h2; exact lt_asymm h1 h2
      have hdisj2 : Disjoint
          (Finset.univ.filter (fun s : Fin K ↦ r < s) ∪
            Finset.univ.filter (fun s : Fin K ↦ s < r)) {r} := by
        rw [Finset.disjoint_singleton_right]; simp
      have hunion : (Finset.univ.filter (fun s : Fin K ↦ r < s) ∪
          Finset.univ.filter (fun s : Fin K ↦ s < r)) ∪ {r} = Finset.univ := by
        ext s
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, iff_true]
        rcases lt_trichotomy r s with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h.symm
        · exact Or.inl (Or.inr h)
      conv_lhs => rw [← hunion]
      rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
      congr 1
      calc
        c r * bitVal (z r) * (c r * bitVal (z r)) = c r ^ 2 * (bitVal (z r) * bitVal (z r)) := by
          ring
        _ = c r ^ 2 * bitVal (z r) := by rw [bitVal_mul_self]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap :
        ∑ r : Fin K, ∑ s ∈ Finset.univ.filter (fun s : Fin K ↦ s < r),
          c r * bitVal (z r) * (c s * bitVal (z s)) =
        ∑ r : Fin K, ∑ s ∈ Finset.univ.filter (fun s : Fin K ↦ r < s),
          c r * bitVal (z r) * (c s * bitVal (z s)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> ring
    rw [hswap]
    have hcomb :
        (∑ r : Fin K, ∑ s ∈ Finset.univ.filter (fun s : Fin K ↦ r < s),
          c r * bitVal (z r) * (c s * bitVal (z s))) +
        (∑ r : Fin K, ∑ s ∈ Finset.univ.filter (fun s : Fin K ↦ r < s),
          c r * bitVal (z r) * (c s * bitVal (z s))) =
        ∑ r : Fin K, ∑ s ∈ Finset.univ.filter (fun s : Fin K ↦ r < s),
          2 * c r * c s * bitVal (z r) * bitVal (z s) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    linarith
  have hlin : ∑ r : Fin K, (2 * d * c r + c r ^ 2) * bitVal (z r) =
      2 * d * (∑ r : Fin K, c r * bitVal (z r)) + ∑ r : Fin K, c r ^ 2 * bitVal (z r) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hexp : (d + ∑ r : Fin K, c r * bitVal (z r)) ^ 2 =
      d ^ 2 + 2 * d * (∑ r : Fin K, c r * bitVal (z r)) +
        (∑ r : Fin K, c r * bitVal (z r)) ^ 2 := by ring
  linarith

/-! ### CPCTSP variable count and explicit upper-triangular QUBO matrix (`eq:nvar_improved`) -/

/-- Total number of binary variables `(n + 1) m + n + M` in the CPCTSP QUBO model
(`main.tex:664`). -/
def cpctspNumVars (n m B : ℕ) : ℕ :=
  (n + 1) * m + n + capNumBits B

/-- Variable count upper bound (`eq:nvar_improved`, `main.tex:667`):
`#Var(C^CPCTSP) ≤ n² + 2n + ⌈log₂ K⌉` whenever `m ≤ n` and `1 ≤ d̃_min ≤ K̃ ≤ K`. -/
theorem cpctsp_numVars_le {n m dMin Ktilde K : ℕ} (hm : m ≤ n) (hd : 0 < dMin)
    (hdle : dMin ≤ Ktilde) (hle : Ktilde ≤ K) :
    cpctspNumVars n m (Ktilde - dMin) ≤ n ^ 2 + 2 * n + Nat.clog 2 K := by
  unfold cpctspNumVars
  have h1 : (n + 1) * m ≤ (n + 1) * n := Nat.mul_le_mul_left (n + 1) hm
  have h2 : (n + 1) * n + n = n ^ 2 + 2 * n := by ring
  have h3 : capNumBits (Ktilde - dMin) ≤ Nat.clog 2 K := capNumBits_le_clog hd hdle hle
  omega

/-- Canonical index `0, 1, …, n` for vertices in `V⁰ = Option (Fin n)`. -/
def optIdx {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some v => v.val + 1

private theorem optIdx_lt {n : ℕ} (u : Option (Fin n)) : optIdx u < n + 1 := by
  cases u with
  | none => simp [optIdx]
  | some v => simp [optIdx, v.isLt]

private theorem optIdx_injective {n : ℕ} {u v : Option (Fin n)} (h : optIdx u = optIdx v) :
    u = v := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some b => simp only [optIdx] at h; omega
  | some a =>
    cases v with
    | none => simp only [optIdx] at h; omega
    | some b =>
      simp only [optIdx] at h
      congr 1; ext; omega

/-- Decoding `0, 1, …, n` back into `Option (Fin n)`. -/
def ofOptIdx (n : ℕ) (k : ℕ) (hk : k < n + 1) : Option (Fin n) :=
  if h0 : k = 0 then none else some ⟨k - 1, by omega⟩

private theorem ofOptIdx_optIdx {n : ℕ} (u : Option (Fin n)) :
    ofOptIdx n (optIdx u) (optIdx_lt u) = u := by
  cases u <;> simp [optIdx, ofOptIdx]

/-- Variable index of `x_{u, j}` inside `Fin (cpctspNumVars n m B)`. -/
def idxX (n m B : ℕ) (u : Option (Fin n)) (j : Fin m) : Fin (cpctspNumVars n m B) :=
  ⟨j.val * (n + 1) + optIdx u, by
    unfold cpctspNumVars
    have h1 : optIdx u < n + 1 := optIdx_lt u
    have h2 : (j.val + 1) * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) j.isLt
    have h3 : m * (n + 1) = (n + 1) * m := Nat.mul_comm _ _
    nlinarith⟩

/-- Variable index of `y_v` inside `Fin (cpctspNumVars n m B)`. -/
def idxY (n m B : ℕ) (v : Fin n) : Fin (cpctspNumVars n m B) :=
  ⟨(n + 1) * m + v.val, by unfold cpctspNumVars; omega⟩

/-- Variable index of `w_k` inside `Fin (cpctspNumVars n m B)`. -/
def idxW (n m B : ℕ) (k : Fin (capNumBits B)) : Fin (cpctspNumVars n m B) :=
  ⟨(n + 1) * m + n + k.val, by unfold cpctspNumVars; omega⟩

/-- Combined index for the `(y, w)` block of length `n + capNumBits B`. -/
def idxYW (n m B : ℕ) (r : Fin (n + capNumBits B)) : Fin (cpctspNumVars n m B) :=
  ⟨(n + 1) * m + r.val, by unfold cpctspNumVars; omega⟩

/-- Pack `(x, y, w)` into a single binary vector of length `cpctspNumVars n m B`. -/
def cpctspPackVars {n m B : ℕ} (x : Option (Fin n) → Fin m → Bool) (y : Fin n → Bool)
    (w : Fin (capNumBits B) → Bool) (a : Fin (cpctspNumVars n m B)) : Bool :=
  if h1 : a.val < (n + 1) * m then
    x (ofOptIdx n (a.val % (n + 1)) (Nat.mod_lt _ (Nat.succ_pos n)))
      ⟨a.val / (n + 1), by
        have hlt : a.val < m * (n + 1) := by rwa [Nat.mul_comm] at h1
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hlt)⟩
  else if h2 : a.val < (n + 1) * m + n then
    y ⟨a.val - (n + 1) * m, by omega⟩
  else
    w ⟨a.val - ((n + 1) * m + n), by
      have ha : a.val < (n + 1) * m + n + capNumBits B := a.isLt
      omega⟩

private theorem cpctspPackVars_idxX {n m B : ℕ} (x : Option (Fin n) → Fin m → Bool)
    (y : Fin n → Bool) (w : Fin (capNumBits B) → Bool) (u : Option (Fin n)) (j : Fin m) :
    cpctspPackVars x y w (idxX n m B u j) = x u j := by
  unfold cpctspPackVars idxX
  have h1 : j.val * (n + 1) + optIdx u < (n + 1) * m := by
    have hu : optIdx u < n + 1 := optIdx_lt u
    have h2 : (j.val + 1) * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) j.isLt
    nlinarith
  simp only [h1, dite_true]
  have hmod : (j.val * (n + 1) + optIdx u) % (n + 1) = optIdx u := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (optIdx_lt u)]
  have hdiv : (j.val * (n + 1) + optIdx u) / (n + 1) = j.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos n), Nat.div_eq_of_lt (optIdx_lt u),
      zero_add]
  congr 1
  · simp only [hmod, ofOptIdx_optIdx]
  · ext; exact hdiv

private theorem cpctspPackVars_idxY {n m B : ℕ} (x : Option (Fin n) → Fin m → Bool)
    (y : Fin n → Bool) (w : Fin (capNumBits B) → Bool) (v : Fin n) :
    cpctspPackVars x y w (idxY n m B v) = y v := by
  unfold cpctspPackVars idxY
  have h1 : ¬ ((n + 1) * m + v.val < (n + 1) * m) := by omega
  have h2 : (n + 1) * m + v.val < (n + 1) * m + n := by omega
  simp [h1, h2]

private theorem cpctspPackVars_idxW {n m B : ℕ} (x : Option (Fin n) → Fin m → Bool)
    (y : Fin n → Bool) (w : Fin (capNumBits B) → Bool) (k : Fin (capNumBits B)) :
    cpctspPackVars x y w (idxW n m B k) = w k := by
  unfold cpctspPackVars idxW
  have h1 : ¬ ((n + 1) * m + n + k.val < (n + 1) * m) := by omega
  have h2 : ¬ ((n + 1) * m + n + k.val < (n + 1) * m + n) := by omega
  simp [h1, h2]

/-- Travel-cost QUBO matrix component for `C^CPCTSP_1` (`eq:qubo_cpctsp_len`–`last`). -/
private noncomputable def cpctspLenMatrix {n : ℕ} (inst : CvrpInstance n) (m B : ℕ)
    (π : Fin n → ℝ) : Matrix (Fin (cpctspNumVars n m B)) (Fin (cpctspNumVars n m B)) ℝ :=
  (∑ j : Fin (m - 1), ∑ u : Option (Fin n), ∑ v : Option (Fin n),
    pairMatrix (idxX n m B u ⟨j.val, by omega⟩) (idxX n m B v ⟨j.val + 1, by omega⟩)
      (modDist inst π u v)) +
  (if hm : 0 < m then
    (∑ v : Fin n, pairMatrix (idxX n m B (some v) ⟨0, hm⟩) (idxX n m B (some v) ⟨0, hm⟩)
      (modDist inst π none (some v))) +
    (∑ v : Fin n, pairMatrix (idxX n m B (some v) ⟨m - 1, by omega⟩)
      (idxX n m B (some v) ⟨m - 1, by omega⟩) (modDist inst π (some v) none))
  else 0)

/-- Time-step penalty QUBO matrix component for `eq:qubo_cpctsp_time` (offset by `-m`). -/
private def cpctspTimeMatrix (n m B : ℕ) :
    Matrix (Fin (cpctspNumVars n m B)) (Fin (cpctspNumVars n m B)) ℝ :=
  ∑ j : Fin m,
    ((∑ u : Option (Fin n), pairMatrix (idxX n m B u j) (idxX n m B u j) (-1)) +
     ∑ u : Option (Fin n), ∑ v ∈ Finset.univ.filter (fun v : Option (Fin n) ↦ optIdx u < optIdx v),
       pairMatrix (idxX n m B u j) (idxX n m B v j) 2)

/-- Node-visit penalty QUBO matrix component for `eq:qubo_cpctsp_node`. -/
private def cpctspNodeMatrix (n m B : ℕ) :
    Matrix (Fin (cpctspNumVars n m B)) (Fin (cpctspNumVars n m B)) ℝ :=
  ∑ v : Fin n,
    (pairMatrix (idxY n m B v) (idxY n m B v) 1 +
     (∑ j : Fin m, pairMatrix (idxX n m B (some v) j) (idxX n m B (some v) j) 1) +
     (∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ j < k),
       pairMatrix (idxX n m B (some v) j) (idxX n m B (some v) k) 2) +
     ∑ j : Fin m, pairMatrix (idxX n m B (some v) j) (idxY n m B v) (-2))

/-- Signed linear coefficient of variable `r` in the capacity expression
`d̃_min + capEncode B w - ∑ d̃_v y_v`. -/
private def capCoeff {n : ℕ} (dScaled : Fin n → ℕ) (B : ℕ) (r : Fin (n + capNumBits B)) : ℝ :=
  if hr : r.val < n then -(dScaled ⟨r.val, hr⟩ : ℝ)
  else (capWeight B ⟨r.val - n, by omega⟩ : ℝ)

/-- Capacity penalty QUBO matrix component for `eq:qubo_cpctsp_cap` (offset by `-d̃_min²`). -/
private def cpctspCapMatrix {n : ℕ} (dScaled : Fin n → ℕ) (dMin B m : ℕ) :
    Matrix (Fin (cpctspNumVars n m B)) (Fin (cpctspNumVars n m B)) ℝ :=
  (∑ r : Fin (n + capNumBits B),
    pairMatrix (idxYW n m B r) (idxYW n m B r)
      (2 * (dMin : ℝ) * capCoeff dScaled B r + capCoeff dScaled B r ^ 2)) +
  ∑ r : Fin (n + capNumBits B),
    ∑ s ∈ Finset.univ.filter (fun s : Fin (n + capNumBits B) ↦ r < s),
      pairMatrix (idxYW n m B r) (idxYW n m B s)
        (2 * capCoeff dScaled B r * capCoeff dScaled B s)

/-- Explicit upper-triangular QUBO matrix of size `cpctspNumVars n m B` realizing `cpctspCost` up
to the constant offset `P · (m + d̃_min²)` (`eq:qubo_costfunction_cpctsp`). -/
noncomputable def cpctspQuboMatrix {n : ℕ} (inst : CvrpInstance n) (dScaled : Fin n → ℕ)
    (dMin B m : ℕ) (π : Fin n → ℝ) (P : ℝ) :
    Matrix (Fin (cpctspNumVars n m B)) (Fin (cpctspNumVars n m B)) ℝ :=
  cpctspLenMatrix inst m B π +
    P • (cpctspTimeMatrix n m B + cpctspNodeMatrix n m B + cpctspCapMatrix dScaled dMin B m)

theorem cpctspQuboMatrix_isUpperTriangular {n : ℕ} (inst : CvrpInstance n) (dScaled : Fin n → ℕ)
    (dMin B m : ℕ) (π : Fin n → ℝ) (P : ℝ) :
    IsUpperTriangular (cpctspQuboMatrix inst dScaled dMin B m π P) := by
  unfold cpctspQuboMatrix
  refine isUpperTriangular_add ?_ (isUpperTriangular_smul P
    (isUpperTriangular_add (isUpperTriangular_add ?_ ?_) ?_))
  · unfold cpctspLenMatrix
    refine isUpperTriangular_add ?_ ?_
    · refine isUpperTriangular_sum _ _ fun j _ ↦ isUpperTriangular_sum _ _ fun u _ ↦
        isUpperTriangular_sum _ _ fun v _ ↦ isUpperTriangular_pairMatrix ?_ _
      change (idxX n m B u ⟨j.val, by omega⟩).val ≤ (idxX n m B v ⟨j.val + 1, by omega⟩).val
      simp only [idxX]
      have hu : optIdx u < n + 1 := optIdx_lt u
      nlinarith
    · split_ifs with hm
      · exact isUpperTriangular_add
          (isUpperTriangular_sum _ _ fun _ _ ↦ isUpperTriangular_pairMatrix le_rfl _)
          (isUpperTriangular_sum _ _ fun _ _ ↦ isUpperTriangular_pairMatrix le_rfl _)
      · rw [isUpperTriangular_iff]; intro _ _ _; simp
  · unfold cpctspTimeMatrix
    refine isUpperTriangular_sum _ _ fun j _ ↦ isUpperTriangular_add
      (isUpperTriangular_sum _ _ fun _ _ ↦ isUpperTriangular_pairMatrix le_rfl _)
      (isUpperTriangular_sum _ _ fun u _ ↦ isUpperTriangular_sum _ _ fun v hv ↦
        isUpperTriangular_pairMatrix ?_ _)
    have hlt : optIdx u < optIdx v := (Finset.mem_filter.mp hv).2
    change (idxX n m B u j).val ≤ (idxX n m B v j).val
    simp only [idxX]; omega
  · unfold cpctspNodeMatrix
    refine isUpperTriangular_sum _ _ fun v _ ↦ isUpperTriangular_add (isUpperTriangular_add
      (isUpperTriangular_add (isUpperTriangular_pairMatrix le_rfl _)
        (isUpperTriangular_sum _ _ fun _ _ ↦ isUpperTriangular_pairMatrix le_rfl _))
      (isUpperTriangular_sum _ _ fun j _ ↦ isUpperTriangular_sum _ _ fun k hk ↦
        isUpperTriangular_pairMatrix ?_ _))
      (isUpperTriangular_sum _ _ fun j _ ↦ isUpperTriangular_pairMatrix ?_ _)
    · have hjk : j.val < k.val := (Finset.mem_filter.mp hk).2
      change (idxX n m B (some v) j).val ≤ (idxX n m B (some v) k).val
      simp only [idxX]; nlinarith
    · change (idxX n m B (some v) j).val ≤ (idxY n m B v).val
      simp only [idxX, idxY]
      have h1 : optIdx (some v) < n + 1 := optIdx_lt (some v)
      have h2 : (j.val + 1) * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) j.isLt
      nlinarith
  · unfold cpctspCapMatrix
    refine isUpperTriangular_add
      (isUpperTriangular_sum _ _ fun _ _ ↦ isUpperTriangular_pairMatrix le_rfl _)
      (isUpperTriangular_sum _ _ fun r _ ↦ isUpperTriangular_sum _ _ fun s hs ↦
        isUpperTriangular_pairMatrix ?_ _)
    have hrs : r.val < s.val := (Finset.mem_filter.mp hs).2
    change (idxYW n m B r).val ≤ (idxYW n m B s).val
    simp only [idxYW]; omega

/-- Exact QUBO matrix representation of `cpctspCost` up to the constant `P · (m + d̃_min²)`. -/
theorem quboEval_cpctspQuboMatrix {n : ℕ} (inst : CvrpInstance n) (dScaled : Fin n → ℕ)
    (dMin B m : ℕ) (π : Fin n → ℝ) (P : ℝ)
    (x : Option (Fin n) → Fin m → Bool) (y : Fin n → Bool) (w : Fin (capNumBits B) → Bool) :
    quboEval (cpctspQuboMatrix inst dScaled dMin B m π P) (cpctspPackVars x y w) +
        P * ((m : ℝ) + (dMin : ℝ) ^ 2) =
      cpctspCost inst dScaled dMin B m π P x y w := by
  let z := cpctspPackVars x y w
  have hlen : quboEval (cpctspLenMatrix inst m B π) z = cpctspC1 inst m π x := by
    unfold cpctspLenMatrix
    rw [quboEval_add, cpctspC1_eq]
    congr 1
    · simp_rw [quboEval_sum, quboEval_pairMatrix, z, cpctspPackVars_idxX]
    · split_ifs with hm
      · rw [quboEval_add]
        simp_rw [quboEval_sum, quboEval_pairMatrix, z, cpctspPackVars_idxX, mul_assoc,
          bitVal_mul_self]
      · rw [quboEval_eq_sum]; simp
  have htime : quboEval (cpctspTimeMatrix n m B) z + (m : ℝ) =
      ∑ j : Fin m, (1 - ∑ u : Option (Fin n), bitVal (x u j)) ^ 2 := by
    unfold cpctspTimeMatrix
    simp_rw [quboEval_sum, quboEval_add, quboEval_sum, quboEval_pairMatrix, z, cpctspPackVars_idxX]
    have hm_sum : (m : ℝ) = ∑ _j : Fin m, (1 : ℝ) := by simp
    rw [hm_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let f : Fin (n + 1) → Bool := fun a ↦ x (ofOptIdx n a.val a.isLt) j
    have hsq := sq_sum_weighted_bits (1 : ℝ) (fun _ : Fin (n + 1) ↦ (-1 : ℝ)) f
    have hsum_f : ∑ r : Fin (n + 1), (-1 : ℝ) * bitVal (f r) =
        -∑ u : Option (Fin n), bitVal (x u j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun r _ ↦ ofOptIdx n r.val r.isLt)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ by
          ext
          by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
            simp [ofOptIdx, ha, hb] at h ⊢
          omega)
        (fun u _ ↦ ⟨⟨optIdx u, optIdx_lt u⟩, Finset.mem_univ _, ofOptIdx_optIdx u⟩)
        (fun r _ ↦ by simp [f])
    have hlin_f : ∑ r : Fin (n + 1), (2 * (1 : ℝ) * (-1) + (-1) ^ 2) * bitVal (f r) =
        ∑ u : Option (Fin n), (-1 : ℝ) * bitVal (x u j) * bitVal (x u j) := by
      refine Finset.sum_bij (fun r _ ↦ ofOptIdx n r.val r.isLt)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ by
          ext
          by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
            simp [ofOptIdx, ha, hb] at h ⊢
          omega)
        (fun u _ ↦ ⟨⟨optIdx u, optIdx_lt u⟩, Finset.mem_univ _, ofOptIdx_optIdx u⟩)
        (fun r _ ↦ by simp [f]; ring)
    have hpair_f :
        ∑ r : Fin (n + 1), ∑ s ∈ Finset.univ.filter (fun s : Fin (n + 1) ↦ r < s),
          (2 * (-1 : ℝ) * (-1)) * bitVal (f r) * bitVal (f s) =
        ∑ u : Option (Fin n),
          ∑ v ∈ Finset.univ.filter (fun v : Option (Fin n) ↦ optIdx u < optIdx v),
            2 * bitVal (x u j) * bitVal (x v j) := by
      refine Finset.sum_bij (fun r _ ↦ ofOptIdx n r.val r.isLt)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ by
          ext
          by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
            simp [ofOptIdx, ha, hb] at h ⊢
          omega)
        (fun u _ ↦ ⟨⟨optIdx u, optIdx_lt u⟩, Finset.mem_univ _, ofOptIdx_optIdx u⟩)
        (fun r _ ↦ ?_)
      refine Finset.sum_bij (fun s _ ↦ ofOptIdx n s.val s.isLt)
        (fun s hs ↦ by
          have hrs : r.val < s.val := (Finset.mem_filter.mp hs).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hr : optIdx (ofOptIdx n r.val r.isLt) = r.val := by
            by_cases h0 : r.val = 0 <;> simp [ofOptIdx, optIdx, h0]; omega
          have hs' : optIdx (ofOptIdx n s.val s.isLt) = s.val := by
            by_cases h0 : s.val = 0 <;> simp [ofOptIdx, optIdx, h0]; omega
          rw [hr, hs']; exact hrs)
        (fun a _ b _ h ↦ by
          ext
          by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
            simp [ofOptIdx, ha, hb] at h ⊢
          omega)
        (fun v hv ↦ by
          have huv : optIdx (ofOptIdx n r.val r.isLt) < optIdx v := (Finset.mem_filter.mp hv).2
          have hr : optIdx (ofOptIdx n r.val r.isLt) = r.val := by
            by_cases h0 : r.val = 0 <;> simp [ofOptIdx, optIdx, h0]; omega
          refine ⟨⟨optIdx v, optIdx_lt v⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            ofOptIdx_optIdx v⟩
          change r.val < optIdx v; omega)
        (fun s _ ↦ by simp [f])
    rw [hsum_f, hlin_f, hpair_f] at hsq
    linarith
  have hnode : quboEval (cpctspNodeMatrix n m B) z =
      ∑ v : Fin n, (bitVal (y v) - ∑ j : Fin m, bitVal (x (some v) j)) ^ 2 := by
    unfold cpctspNodeMatrix
    simp_rw [quboEval_sum, quboEval_add, quboEval_sum, quboEval_pairMatrix, z, cpctspPackVars_idxX,
      cpctspPackVars_idxY]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hsq := sq_sum_weighted_bits (0 : ℝ) (fun _ : Fin m ↦ (1 : ℝ)) (fun j ↦ x (some v) j)
    simp only [zero_add, zero_pow two_ne_zero, mul_zero, zero_mul, one_pow, one_mul] at hsq
    have hsum1 : ∑ j : Fin m, (1 : ℝ) * bitVal (x (some v) j) * bitVal (x (some v) j) =
        ∑ j : Fin m, bitVal (x (some v) j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [one_mul, bitVal_mul_self]
    have hsum2 : ∑ j : Fin m, (-2 : ℝ) * bitVal (x (some v) j) * bitVal (y v) =
        -2 * bitVal (y v) * ∑ j : Fin m, bitVal (x (some v) j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hy2 : 1 * bitVal (y v) * bitVal (y v) = bitVal (y v) ^ 2 := by
      rw [one_mul, sq]
    rw [hy2, hsum1, hsum2]
    have hexp : (bitVal (y v) - ∑ j : Fin m, bitVal (x (some v) j)) ^ 2 =
        bitVal (y v) ^ 2 - 2 * bitVal (y v) * (∑ j : Fin m, bitVal (x (some v) j)) +
          (∑ j : Fin m, bitVal (x (some v) j)) ^ 2 := by ring
    have hpair : ∑ r : Fin m, ∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ r < s),
          2 * (1 : ℝ) * 1 * bitVal (x (some v) r) * bitVal (x (some v) s) =
        ∑ r : Fin m, ∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ r < s),
          2 * bitVal (x (some v) r) * bitVal (x (some v) s) := by
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hpair] at hsq
    linarith
  have hcap : quboEval (cpctspCapMatrix dScaled dMin B m) z + (dMin : ℝ) ^ 2 =
      ((dMin : ℝ) + (capEncode B w : ℝ) - ∑ v : Fin n, (dScaled v : ℝ) * bitVal (y v)) ^ 2 := by
    unfold cpctspCapMatrix
    rw [quboEval_add]
    simp_rw [quboEval_sum, quboEval_pairMatrix]
    let f : Fin (n + capNumBits B) → Bool := fun r ↦ z (idxYW n m B r)
    have hsq := sq_sum_weighted_bits (dMin : ℝ) (capCoeff dScaled B) f
    have hlin : ∑ r : Fin (n + capNumBits B), capCoeff dScaled B r * bitVal (f r) =
        (capEncode B w : ℝ) - ∑ v : Fin n, (dScaled v : ℝ) * bitVal (y v) := by
      rw [Fin.sum_univ_add]
      have hleft : ∑ v : Fin n,
          capCoeff dScaled B (Fin.castAdd (capNumBits B) v) *
            bitVal (f (Fin.castAdd (capNumBits B) v)) =
          -∑ v : Fin n, (dScaled v : ℝ) * bitVal (y v) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have heq : idxYW n m B (Fin.castAdd (capNumBits B) v) = idxY n m B v := by
          ext; simp [idxYW, idxY]
        simp only [f, heq, z, cpctspPackVars_idxY, capCoeff, Fin.val_castAdd, v.isLt, dite_true,
          Fin.eta, neg_mul]
      have hright : ∑ k : Fin (capNumBits B),
          capCoeff dScaled B (Fin.natAdd n k) * bitVal (f (Fin.natAdd n k)) =
          (capEncode B w : ℝ) := by
        rw [capEncode_eq_sum, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have heq : idxYW n m B (Fin.natAdd n k) = idxW n m B k := by
          ext; simp [idxYW, idxW, add_assoc]
        have hnot : ¬ ((Fin.natAdd n k).val < n) := by simp
        have hsub : (⟨(Fin.natAdd n k).val - n, by omega⟩ : Fin (capNumBits B)) = k := by
          ext; simp
        simp only [f, heq, z, cpctspPackVars_idxW, capCoeff, hnot, dite_false, hsub,
          bitVal_eq_natCast, Nat.cast_mul]
      rw [hleft, hright]
      ring
    have hdiag :
        ∑ r : Fin (n + capNumBits B),
          (2 * (dMin : ℝ) * capCoeff dScaled B r + capCoeff dScaled B r ^ 2) *
            bitVal (z (idxYW n m B r)) * bitVal (z (idxYW n m B r)) =
        ∑ r : Fin (n + capNumBits B),
          (2 * (dMin : ℝ) * capCoeff dScaled B r + capCoeff dScaled B r ^ 2) * bitVal (f r) := by
      refine Finset.sum_congr rfl fun r _ ↦ by rw [mul_assoc, bitVal_mul_self]
    rw [hdiag]
    rw [hlin] at hsq
    have harg : (dMin : ℝ) + ((capEncode B w : ℝ) - ∑ v : Fin n, (dScaled v : ℝ) * bitVal (y v)) =
        (dMin : ℝ) + (capEncode B w : ℝ) - ∑ v : Fin n, (dScaled v : ℝ) * bitVal (y v) := by ring
    rw [harg] at hsq
    linarith
  unfold cpctspQuboMatrix
  rw [quboEval_add, quboEval_smul, quboEval_add, quboEval_add, cpctspCost_eq, cpctspC2_eq]
  rw [← hlen, ← htime, ← hnode, ← hcap]
  ring

/-! ### Quadratic monomial count and density bounds (`eq:nquad_improved`, `eq:dens_improved`) -/

private theorem mat_sum_apply {N : ℕ} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    (∑ t ∈ s, M t) i j = ∑ t ∈ s, M t i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Matrix.add_apply, ih]

private theorem two_dvd_mul_pred (k : ℕ) : 2 ∣ k * (k - 1) := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · refine ⟨m * (k - 1), ?_⟩
    rw [hm]; ring
  · refine ⟨k * m, ?_⟩
    have hsub : k - 1 = 2 * m := by omega
    rw [hsub]; ring

private theorem pairMatrix_ne_zero_imp {N : ℕ} {a b i j : Fin N} {c : ℝ}
    (h : pairMatrix a b c i j ≠ 0) : i = a ∧ j = b := by
  unfold pairMatrix at h
  simp only [Matrix.of_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
  exact h.1

private theorem sum_matrix_ne_zero_imp {N : ℕ} {ι : Type*} {s : Finset ι}
    {M : ι → Matrix (Fin N) (Fin N) ℝ} {i j : Fin N}
    (h : (∑ t ∈ s, M t) i j ≠ 0) : ∃ t ∈ s, M t i j ≠ 0 := by
  rw [mat_sum_apply] at h
  exact Finset.exists_ne_zero_of_sum_ne_zero h

/-- Exact structural upper bound on the number of nonzero strictly upper-triangular entries of
`cpctspQuboMatrix` (`eq:nquad_improved`, `main.tex:673-676`). -/
theorem cpctsp_numQuad_le {n : ℕ} (inst : CvrpInstance n) (dScaled : Fin n → ℕ)
    (dMin B m : ℕ) (π : Fin n → ℝ) (P : ℝ) :
    quboNumQuad (cpctspQuboMatrix inst dScaled dMin B m π P) ≤
      (m - 1) * (n + 1) ^ 2 + m * (n + 1).choose 2 + n * (m.choose 2 + m) +
        (n + capNumBits B).choose 2 := by
  classical
  let N := cpctspNumVars n m B
  let Slen : Finset (Fin N × Fin N) :=
    (Finset.univ : Finset (Fin (m - 1) × Option (Fin n) × Option (Fin n))).image
      fun t ↦ (idxX n m B t.2.1 ⟨t.1.val, by omega⟩, idxX n m B t.2.2 ⟨t.1.val + 1, by omega⟩)
  let Stime : Finset (Fin N × Fin N) :=
    (Finset.univ : Finset (Fin m)).biUnion fun j ↦
      ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun p ↦ p.1 < p.2)).image
        fun p ↦ (idxX n m B (ofOptIdx n p.1.val p.1.isLt) j,
          idxX n m B (ofOptIdx n p.2.val p.2.isLt) j)
  let Snode1 : Finset (Fin N × Fin N) :=
    (Finset.univ : Finset (Fin n)).biUnion fun v ↦
      ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2)).image
        fun p ↦ (idxX n m B (some v) p.1, idxX n m B (some v) p.2)
  let Snode2 : Finset (Fin N × Fin N) :=
    (Finset.univ : Finset (Fin n × Fin m)).image fun p ↦ (idxX n m B (some p.1) p.2, idxY n m B p.1)
  let Scap : Finset (Fin N × Fin N) :=
    ((Finset.univ : Finset (Fin (n + capNumBits B) × Fin (n + capNumBits B))).filter
      (fun p ↦ p.1 < p.2)).image fun p ↦ (idxYW n m B p.1, idxYW n m B p.2)
  let S := Slen ∪ Stime ∪ Snode1 ∪ Snode2 ∪ Scap
  have hmem : ∀ a b : Fin N, a < b →
      cpctspQuboMatrix inst dScaled dMin B m π P a b ≠ 0 → (a, b) ∈ S := by
    intro a b hab hne
    have hne_ab : a ≠ b := ne_of_lt hab
    unfold cpctspQuboMatrix at hne
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hne
    by_cases h1 : cpctspLenMatrix inst m B π a b ≠ 0
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ ?_)))
      unfold cpctspLenMatrix at h1
      rw [Matrix.add_apply] at h1
      have hdiag0 : (if hm : 0 < m then
          (∑ v : Fin n, pairMatrix (idxX n m B (some v) ⟨0, hm⟩) (idxX n m B (some v) ⟨0, hm⟩)
            (modDist inst π none (some v))) +
          (∑ v : Fin n, pairMatrix (idxX n m B (some v) ⟨m - 1, by omega⟩)
            (idxX n m B (some v) ⟨m - 1, by omega⟩) (modDist inst π (some v) none))
          else 0) a b = 0 := by
        split_ifs with hm
        · rw [Matrix.add_apply, mat_sum_apply, mat_sum_apply]
          rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
          · intro v _; simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
            intro ha hb; exact (hne_ab (ha.trans hb.symm)).elim
          · intro v _; simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
            intro ha hb; exact (hne_ab (ha.trans hb.symm)).elim
        · simp
      rw [hdiag0, add_zero] at h1
      rcases sum_matrix_ne_zero_imp h1 with ⟨j, _, hj⟩
      rcases sum_matrix_ne_zero_imp hj with ⟨u, _, hu⟩
      rcases sum_matrix_ne_zero_imp hu with ⟨v, _, hv⟩
      rcases pairMatrix_ne_zero_imp hv with ⟨rfl, rfl⟩
      exact Finset.mem_image.mpr ⟨(j, u, v), Finset.mem_univ _, rfl⟩
    · have hrest : cpctspTimeMatrix n m B a b + cpctspNodeMatrix n m B a b +
          cpctspCapMatrix dScaled dMin B m a b ≠ 0 := by
        intro hz
        apply hne
        have h1z : cpctspLenMatrix inst m B π a b = 0 := Classical.not_not.mp h1
        rw [h1z, hz, mul_zero, add_zero]
      by_cases h2 : cpctspTimeMatrix n m B a b ≠ 0
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ ?_)))
        unfold cpctspTimeMatrix at h2
        rcases sum_matrix_ne_zero_imp h2 with ⟨j, _, hj⟩
        rw [Matrix.add_apply] at hj
        have hdiag0 : (∑ u : Option (Fin n),
            pairMatrix (idxX n m B u j) (idxX n m B u j) (-1)) a b = 0 := by
          rw [mat_sum_apply]
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
          intro ha hb; exact (hne_ab (ha.trans hb.symm)).elim
        rw [hdiag0, zero_add] at hj
        rcases sum_matrix_ne_zero_imp hj with ⟨u, _, hu⟩
        rcases sum_matrix_ne_zero_imp hu with ⟨v, hv, hpair⟩
        rcases pairMatrix_ne_zero_imp hpair with ⟨rfl, rfl⟩
        have huv : optIdx u < optIdx v := (Finset.mem_filter.mp hv).2
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ?_⟩
        refine ⟨(⟨optIdx u, optIdx_lt u⟩, ⟨optIdx v, optIdx_lt v⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, ?_⟩
        simp [ofOptIdx_optIdx]
      · by_cases h3 : cpctspNodeMatrix n m B a b ≠ 0
        · unfold cpctspNodeMatrix at h3
          rcases sum_matrix_ne_zero_imp h3 with ⟨v, _, hv⟩
          simp only [Matrix.add_apply] at hv
          have hd1 : pairMatrix (idxY n m B v) (idxY n m B v) 1 a b = 0 := by
            simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
            intro ha hb; exact (hne_ab (ha.trans hb.symm)).elim
          have hd2 : (∑ j : Fin m,
              pairMatrix (idxX n m B (some v) j) (idxX n m B (some v) j) 1) a b = 0 := by
            rw [mat_sum_apply]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
            intro ha hb; exact (hne_ab (ha.trans hb.symm)).elim
          rw [hd1, hd2, add_zero, zero_add] at hv
          by_cases h3a : (∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ j < k),
              pairMatrix (idxX n m B (some v) j) (idxX n m B (some v) k) 2) a b ≠ 0
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
            rcases sum_matrix_ne_zero_imp h3a with ⟨j, _, hj⟩
            rcases sum_matrix_ne_zero_imp hj with ⟨k, hk, hpair⟩
            rcases pairMatrix_ne_zero_imp hpair with ⟨rfl, rfl⟩
            have hjk : j < k := (Finset.mem_filter.mp hk).2
            exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v,
              Finset.mem_image.mpr ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩⟩
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            have h3b : (∑ j : Fin m,
                pairMatrix (idxX n m B (some v) j) (idxY n m B v) (-2)) a b ≠ 0 := by
              intro hz; apply hv; rw [Classical.not_not.mp h3a, hz, add_zero]
            rcases sum_matrix_ne_zero_imp h3b with ⟨j, _, hpair⟩
            rcases pairMatrix_ne_zero_imp hpair with ⟨rfl, rfl⟩
            exact Finset.mem_image.mpr ⟨(v, j), Finset.mem_univ _, rfl⟩
        · refine Finset.mem_union_right _ ?_
          have h4 : cpctspCapMatrix dScaled dMin B m a b ≠ 0 := by
            intro hz; apply hrest
            rw [Classical.not_not.mp h2, Classical.not_not.mp h3, hz, add_zero, add_zero]
          unfold cpctspCapMatrix at h4
          rw [Matrix.add_apply] at h4
          have hd0 : (∑ r : Fin (n + capNumBits B), pairMatrix (idxYW n m B r) (idxYW n m B r)
              (2 * (dMin : ℝ) * capCoeff dScaled B r + capCoeff dScaled B r ^ 2)) a b = 0 := by
            rw [mat_sum_apply]
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
            intro ha hb; exact (hne_ab (ha.trans hb.symm)).elim
          rw [hd0, zero_add] at h4
          rcases sum_matrix_ne_zero_imp h4 with ⟨r, _, hr⟩
          rcases sum_matrix_ne_zero_imp hr with ⟨s, hs, hpair⟩
          rcases pairMatrix_ne_zero_imp hpair with ⟨rfl, rfl⟩
          have hrs : r < s := (Finset.mem_filter.mp hs).2
          exact Finset.mem_image.mpr ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs⟩, rfl⟩
  have hbound := quboNumQuad_le_card (cpctspQuboMatrix inst dScaled dMin B m π P) S hmem
  have hlen_card : Slen.card ≤ (m - 1) * (n + 1) ^ 2 := by
    calc
      Slen.card ≤ (Finset.univ : Finset (Fin (m - 1) × Option (Fin n) × Option (Fin n))).card :=
        Finset.card_image_le
      _ = (m - 1) * (n + 1) ^ 2 := by
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
        ring
  have htime_card : Stime.card ≤ m * (n + 1).choose 2 := by
    calc
      Stime.card ≤ ∑ _j : Fin m,
          (((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
            (fun p ↦ p.1 < p.2)).image _).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin m,
          ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun p ↦ p.1 < p.2)).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = m * (n + 1).choose 2 := by simp [card_strictUpperPairs]
  have hnode1_card : Snode1.card ≤ n * m.choose 2 := by
    calc
      Snode1.card ≤ ∑ _v : Fin n,
          (((Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2)).image _).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _v : Fin n,
          ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2)).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = n * m.choose 2 := by simp [card_strictUpperPairs]
  have hnode2_card : Snode2.card ≤ n * m := by
    calc
      Snode2.card ≤ (Finset.univ : Finset (Fin n × Fin m)).card := Finset.card_image_le
      _ = n * m := by simp
  have hcap_card : Scap.card ≤ (n + capNumBits B).choose 2 := by
    calc
      Scap.card ≤ ((Finset.univ : Finset (Fin (n + capNumBits B) × Fin (n + capNumBits B))).filter
          (fun p ↦ p.1 < p.2)).card := Finset.card_image_le
      _ = (n + capNumBits B).choose 2 := card_strictUpperPairs _
  have hScard : S.card ≤ Slen.card + Stime.card + Snode1.card + Snode2.card + Scap.card := by
    calc
      S.card ≤ (Slen ∪ Stime ∪ Snode1 ∪ Snode2).card + Scap.card := Finset.card_union_le _ _
      _ ≤ (Slen ∪ Stime ∪ Snode1).card + Snode2.card + Scap.card := by
        linarith [Finset.card_union_le (Slen ∪ Stime ∪ Snode1) Snode2]
      _ ≤ (Slen ∪ Stime).card + Snode1.card + Snode2.card + Scap.card := by
        linarith [Finset.card_union_le (Slen ∪ Stime) Snode1]
      _ ≤ Slen.card + Stime.card + Snode1.card + Snode2.card + Scap.card := by
        linarith [Finset.card_union_le Slen Stime]
  have hdist : n * m.choose 2 + n * m = n * (m.choose 2 + m) := by ring
  omega

/-- Cubic upper bound `#Quad(C^CPCTSP) ≤ 3n³ + O(n²)` when `m ≤ n` and `M ≤ c · n`
(`eq:nquad_improved`, `main.tex:673`). -/
theorem cpctsp_numQuad_le_cubic {n : ℕ} (inst : CvrpInstance n) (dScaled : Fin n → ℕ)
    (dMin B m c : ℕ) (π : Fin n → ℝ) (P : ℝ)
    (hm : m ≤ n) (hM : capNumBits B ≤ c * n) :
    quboNumQuad (cpctspQuboMatrix inst dScaled dMin B m π P) ≤
      3 * n ^ 3 + ((c + 1) ^ 2 + 5) * n ^ 2 := by
  have h := cpctsp_numQuad_le inst dScaled dMin B m π P
  have hchoose : ∀ k : ℕ, k.choose 2 ≤ k ^ 2 := fun k ↦ by
    rw [Nat.choose_two_right]
    have h1 : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
    have h2 : k * (k - 1) / 2 ≤ k * (k - 1) := Nat.div_le_self _ 2
    nlinarith
  have h1 : (m - 1) * (n + 1) ^ 2 ≤ n ^ 3 + 2 * n ^ 2 + n := by
    have hml : m - 1 ≤ n := le_trans (Nat.sub_le m 1) hm
    have hmul := Nat.mul_le_mul_right ((n + 1) ^ 2) hml
    nlinarith
  have h2 : m * (n + 1).choose 2 ≤ n ^ 3 + n ^ 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have hdiv : (n + 1) * n / 2 ≤ (n + 1) * n := Nat.div_le_self _ 2
    have hmul := Nat.mul_le_mul hm hdiv
    nlinarith
  have h3 : n * (m.choose 2 + m) ≤ n ^ 3 + n ^ 2 := by
    have hcm : m.choose 2 ≤ m ^ 2 := hchoose m
    have hml : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hm 2
    nlinarith
  have h4 : (n + capNumBits B).choose 2 ≤ (c + 1) ^ 2 * n ^ 2 := by
    have hsum : n + capNumBits B ≤ (c + 1) * n := by nlinarith
    have hle := hchoose (n + capNumBits B)
    have hsq : (n + capNumBits B) ^ 2 ≤ ((c + 1) * n) ^ 2 := Nat.pow_le_pow_left hsum 2
    nlinarith
  have hn_le_sq : n ≤ n ^ 2 := by nlinarith
  nlinarith

/-- Sharp `O(m⁻¹)` density upper bound for the CPCTSP QUBO matrix (`eq:dens_improved`):
whenever `1 ≤ m ≤ n` and `M ≤ c · n`, `ρ(C^CPCTSP) ≤ (6 + 2(c + 1)² + 8) / m`. -/
theorem cpctsp_density_le {n : ℕ} (inst : CvrpInstance n) (dScaled : Fin n → ℕ)
    (dMin B m c : ℕ) (π : Fin n → ℝ) (P : ℝ)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hM : capNumBits B ≤ c * n) :
    quboDensity (cpctspQuboMatrix inst dScaled dMin B m π P) ≤
      ((2 * (c + 1) ^ 2 + 16 : ℕ) : ℝ) / (m : ℝ) := by
  have hn1 : 1 ≤ n := le_trans hm1 hmn
  have hN_ge : n * m + 1 ≤ cpctspNumVars n m B := by
    unfold cpctspNumVars; nlinarith
  have hchoose_ge : (n * m) ^ 2 ≤ 2 * (cpctspNumVars n m B).choose 2 := by
    rw [Nat.choose_two_right]
    have hsub : n * m ≤ cpctspNumVars n m B - 1 := by omega
    have hmul : n * m * (n * m) ≤ cpctspNumVars n m B * (cpctspNumVars n m B - 1) :=
      Nat.mul_le_mul (by omega) hsub
    have h2 : 2 * (cpctspNumVars n m B * (cpctspNumVars n m B - 1) / 2) =
        cpctspNumVars n m B * (cpctspNumVars n m B - 1) :=
      Nat.mul_div_cancel' (two_dvd_mul_pred _)
    nlinarith
  have hnum : quboNumQuad (cpctspQuboMatrix inst dScaled dMin B m π P) ≤
      ((c + 1) ^ 2 + 8) * n ^ 2 * m := by
    have h := cpctsp_numQuad_le inst dScaled dMin B m π P
    have h1 : (m - 1) * (n + 1) ^ 2 ≤ 4 * n ^ 2 * m := by
      have hml : m - 1 ≤ m := Nat.sub_le m 1
      have hsq : (n + 1) ^ 2 ≤ 4 * n ^ 2 := by nlinarith
      nlinarith
    have h2 : m * (n + 1).choose 2 ≤ 2 * n ^ 2 * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have hdiv : (n + 1) * n / 2 ≤ (n + 1) * n := Nat.div_le_self _ 2
      have hle : (n + 1) * n ≤ 2 * n ^ 2 := by nlinarith
      nlinarith
    have h3 : n * (m.choose 2 + m) ≤ 2 * n ^ 2 * m := by
      rw [Nat.choose_two_right]
      have hdiv : m * (m - 1) / 2 ≤ m * (m - 1) := Nat.div_le_self _ 2
      have hle : m * (m - 1) ≤ n * m := Nat.mul_le_mul hmn (Nat.sub_le m 1)
      have hmle : n * m ≤ n ^ 2 * m := by nlinarith
      nlinarith
    have h4 : (n + capNumBits B).choose 2 ≤ (c + 1) ^ 2 * n ^ 2 * m := by
      have hsum : n + capNumBits B ≤ (c + 1) * n := by nlinarith
      rw [Nat.choose_two_right]
      have hdiv : (n + capNumBits B) * (n + capNumBits B - 1) / 2 ≤
          (n + capNumBits B) ^ 2 := by
        have h1' : (n + capNumBits B) * (n + capNumBits B - 1) ≤
            (n + capNumBits B) * (n + capNumBits B) :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
        have h2' := Nat.div_le_self ((n + capNumBits B) * (n + capNumBits B - 1)) 2
        nlinarith
      have hsq : (n + capNumBits B) ^ 2 ≤ ((c + 1) * n) ^ 2 := Nat.pow_le_pow_left hsum 2
      have hmul1 : ((c + 1) * n) ^ 2 ≤ (c + 1) ^ 2 * n ^ 2 * m := by nlinarith
      nlinarith
    nlinarith
  rw [quboDensity_eq]
  have hnm_pos : 0 < (n * m) ^ 2 := by positivity
  have hchoose_pos_nat : 0 < (cpctspNumVars n m B).choose 2 := by linarith [hchoose_ge, hnm_pos]
  have hchoose_pos : (0 : ℝ) < ((cpctspNumVars n m B).choose 2 : ℝ) :=
    Nat.cast_pos.mpr hchoose_pos_nat
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hchoose_pos hm_pos]
  have hnum_r : (quboNumQuad (cpctspQuboMatrix inst dScaled dMin B m π P) : ℝ) ≤
      (((c + 1) ^ 2 + 8 : ℕ) : ℝ) * (n : ℝ) ^ 2 * (m : ℝ) := by exact_mod_cast hnum
  have hch_r : ((n : ℝ) * (m : ℝ)) ^ 2 ≤ 2 * ((cpctspNumVars n m B).choose 2 : ℝ) := by
    exact_mod_cast hchoose_ge
  have h2eq : ((2 * (c + 1) ^ 2 + 16 : ℕ) : ℝ) = 2 * (((c + 1) ^ 2 + 8 : ℕ) : ℝ) := by
    push_cast; ring
  rw [h2eq]
  nlinarith

/-- Corollary (`eq:dens_improved`, `main.tex:679`): when `m ≥ α · n` (`0 < α`) and `M ≤ c · n`,
`ρ(C^CPCTSP) ≤ ((2(c + 1)² + 16) / α) · n⁻¹`, i.e., `ρ(C^CPCTSP) ∈ O(n⁻¹)`. -/
theorem cpctsp_density_le_inv_n {n : ℕ} (inst : CvrpInstance n) (dScaled : Fin n → ℕ)
    (dMin B m c : ℕ) (π : Fin n → ℝ) (P α : ℝ)
    (hα : 0 < α) (hm1 : 1 ≤ m) (hmn : m ≤ n) (hmlo : α * (n : ℝ) ≤ (m : ℝ))
    (hM : capNumBits B ≤ c * n) :
    quboDensity (cpctspQuboMatrix inst dScaled dMin B m π P) ≤
      (((2 * (c + 1) ^ 2 + 16 : ℕ) : ℝ) / α) / (n : ℝ) := by
  have h1 := cpctsp_density_le inst dScaled dMin B m c π P hm1 hmn hM
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : ((2 * (c + 1) ^ 2 + 16 : ℕ) : ℝ) / (m : ℝ) ≤
      (((2 * (c + 1) ^ 2 + 16 : ℕ) : ℝ) / α) / (n : ℝ) := by
    rw [div_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hα hn_pos) hmlo
  exact le_trans h1 hle

/-- **Density sharpness counterexample for `m = 1`** (`eq:dens_improved`, `main.tex:677-681`):
when `m = 1` (each customer has demand `d_i = K = 1`, so `B = 0`, `M = 0`) and `P > 0`, the actual
upper-triangular QUBO matrix `cpctspQuboMatrix` has at least `n²` nonzero strictly upper-triangular
entries out of `(2n + 1).choose 2 = n(2n + 1)` off-diagonal pairs, so `ρ(C^CPCTSP) ≥ 2/5` for
every `n ≥ 2` (showing that `m = Ω(n)` is required for `ρ(C^CPCTSP) ∈ O(n⁻¹)`). -/
theorem cpctsp_density_counterexample_m_eq_one {n : ℕ} (hn : 2 ≤ n) (inst : CvrpInstance n)
    (π : Fin n → ℝ) {P : ℝ} (hP : 0 < P) :
    (2 : ℝ) / 5 ≤ quboDensity (cpctspQuboMatrix inst (fun _ ↦ 1) 1 0 1 π P) := by
  classical
  have hM0 : capNumBits 0 = 0 := capNumBits_zero
  let Q := cpctspQuboMatrix inst (fun _ ↦ 1) 1 0 1 π P
  let N := cpctspNumVars n 1 0
  have hN : N = 2 * n + 1 := by unfold N cpctspNumVars; rw [hM0]; omega
  let S1 : Finset (Fin N × Fin N) :=
    ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun p ↦ p.1 < p.2)).image
      fun p ↦ (idxX n 1 0 (ofOptIdx n p.1.val p.1.isLt) ⟨0, zero_lt_one⟩,
        idxX n 1 0 (ofOptIdx n p.2.val p.2.isLt) ⟨0, zero_lt_one⟩)
  let S2 : Finset (Fin N × Fin N) :=
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)).image
      fun p ↦ (idxY n 1 0 p.1, idxY n 1 0 p.2)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨q1, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨q2, _, heq⟩
    have hval := congr_arg (fun r : Fin N × Fin N ↦ r.1.val) heq
    simp only [idxX, idxY] at hval
    have hlt := optIdx_lt (ofOptIdx n q1.1.val q1.1.isLt)
    omega
  have hS1_mem : ∀ p ∈ S1, p.1 < p.2 ∧ Q p.1 p.2 ≠ 0 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨a, b⟩, hab, rfl⟩
    have hlt_ab : a.val < b.val := (Finset.mem_filter.mp hab).2
    let u := ofOptIdx n a.val a.isLt
    let v := ofOptIdx n b.val b.isLt
    have hua : optIdx u = a.val := by
      dsimp only [u]; by_cases h0 : a.val = 0 <;> simp [ofOptIdx, optIdx, h0]; omega
    have hvb : optIdx v = b.val := by
      dsimp only [v]; by_cases h0 : b.val = 0 <;> simp [ofOptIdx, optIdx, h0]; omega
    have hlt_uv : optIdx u < optIdx v := by omega
    have hlt_idx : idxX n 1 0 u ⟨0, zero_lt_one⟩ < idxX n 1 0 v ⟨0, zero_lt_one⟩ := by
      change (idxX n 1 0 u ⟨0, zero_lt_one⟩).val < (idxX n 1 0 v ⟨0, zero_lt_one⟩).val
      simp [idxX, hlt_uv]
    have hne_idx : idxX n 1 0 u ⟨0, zero_lt_one⟩ ≠ idxX n 1 0 v ⟨0, zero_lt_one⟩ :=
      ne_of_lt hlt_idx
    refine ⟨hlt_idx, ?_⟩
    have hlen0 : cpctspLenMatrix inst 1 0 π (idxX n 1 0 u ⟨0, zero_lt_one⟩)
        (idxX n 1 0 v ⟨0, zero_lt_one⟩) = 0 := by
      unfold cpctspLenMatrix
      rw [Matrix.add_apply, mat_sum_apply]
      have h0 : ∑ j : Fin (1 - 1), (∑ u' : Option (Fin n), ∑ v' : Option (Fin n),
          pairMatrix (idxX n 1 0 u' ⟨j.val, by omega⟩) (idxX n 1 0 v' ⟨j.val + 1, by omega⟩)
            (modDist inst π u' v'))
          (idxX n 1 0 u ⟨0, zero_lt_one⟩) (idxX n 1 0 v ⟨0, zero_lt_one⟩) = 0 := by
        exact Finset.sum_eq_zero fun j _ ↦ (by have := j.isLt; omega : False).elim
      rw [h0, zero_add]
      simp only [zero_lt_one, dite_true, Matrix.add_apply, mat_sum_apply]
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro w _; simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
        intro h1 h2; exact (hne_idx (h1.trans h2.symm)).elim
      · intro w _; simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
        intro h1 h2; exact (hne_idx (h1.trans h2.symm)).elim
    have hnode0 : cpctspNodeMatrix n 1 0 (idxX n 1 0 u ⟨0, zero_lt_one⟩)
        (idxX n 1 0 v ⟨0, zero_lt_one⟩) = 0 := by
      unfold cpctspNodeMatrix
      rw [mat_sum_apply]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      simp only [Matrix.add_apply, mat_sum_apply, Fin.sum_univ_one]
      have h1 : pairMatrix (idxY n 1 0 w) (idxY n 1 0 w) 1 (idxX n 1 0 u ⟨0, zero_lt_one⟩)
          (idxX n 1 0 v ⟨0, zero_lt_one⟩) = 0 := by
        simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
        intro ha hb; exact (hne_idx (ha.trans hb.symm)).elim
      have h2 : pairMatrix (idxX n 1 0 (some w) 0) (idxX n 1 0 (some w) 0) 1
          (idxX n 1 0 u ⟨0, zero_lt_one⟩) (idxX n 1 0 v ⟨0, zero_lt_one⟩) = 0 := by
        simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
        intro ha hb; exact (hne_idx (ha.trans hb.symm)).elim
      have h3 : (∑ k ∈ Finset.univ.filter (fun k : Fin 1 ↦ (0 : Fin 1) < k),
          pairMatrix (idxX n 1 0 (some w) 0) (idxX n 1 0 (some w) k) 2
            (idxX n 1 0 u ⟨0, zero_lt_one⟩) (idxX n 1 0 v ⟨0, zero_lt_one⟩)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hlt := (Finset.mem_filter.mp hk).2
        exact (not_lt_of_ge (Nat.le_of_lt_succ k.isLt) hlt).elim
      have h4 : pairMatrix (idxX n 1 0 (some w) 0) (idxY n 1 0 w) (-2)
          (idxX n 1 0 u ⟨0, zero_lt_one⟩) (idxX n 1 0 v ⟨0, zero_lt_one⟩) = 0 := by
        simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
        intro _ hb
        have hval := congr_arg Fin.val hb
        simp only [idxX, idxY] at hval
        have := optIdx_lt v
        omega
      rw [h1, h2, h3, h4]; ring
    have hcap0 : cpctspCapMatrix (fun _ : Fin n ↦ 1) 1 0 1 (idxX n 1 0 u ⟨0, zero_lt_one⟩)
        (idxX n 1 0 v ⟨0, zero_lt_one⟩) = 0 := by
      unfold cpctspCapMatrix
      rw [Matrix.add_apply, mat_sum_apply, mat_sum_apply]
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro r _; rw [mat_sum_apply]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
        intro ha _
        have hval := congr_arg Fin.val ha
        simp only [idxX, idxYW] at hval
        have := optIdx_lt u
        omega
      · intro r _
        simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
        intro ha _
        have hval := congr_arg Fin.val ha
        simp only [idxX, idxYW] at hval
        have := optIdx_lt u
        omega
    have htime2 : cpctspTimeMatrix n 1 0 (idxX n 1 0 u ⟨0, zero_lt_one⟩)
        (idxX n 1 0 v ⟨0, zero_lt_one⟩) = 2 := by
      unfold cpctspTimeMatrix
      rw [mat_sum_apply, Fin.sum_univ_one, Matrix.add_apply, mat_sum_apply, mat_sum_apply]
      have hd0 : ∑ w : Option (Fin n),
          pairMatrix (idxX n 1 0 w 0) (idxX n 1 0 w 0) (-1)
            (idxX n 1 0 u ⟨0, zero_lt_one⟩) (idxX n 1 0 v ⟨0, zero_lt_one⟩) = 0 := by
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
        intro ha hb; exact (hne_idx (ha.trans hb.symm)).elim
      rw [hd0, zero_add]
      rw [Finset.sum_eq_single u]
      · rw [mat_sum_apply, Finset.sum_eq_single v]
        · simp [pairMatrix]
        · intro w _ hwv
          simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
          intro _ hb
          have hval := congr_arg Fin.val hb
          simp only [idxX, Fin.val_zero, zero_mul, zero_add] at hval
          exact (hwv (optIdx_injective hval.symm)).elim
        · intro hv
          exact (hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt_uv⟩)).elim
      · intro w _ hwu
        rw [mat_sum_apply]
        refine Finset.sum_eq_zero fun w' _ ↦ ?_
        simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
        intro ha _
        have hval := congr_arg Fin.val ha
        simp only [idxX, Fin.val_zero, zero_mul, zero_add] at hval
        exact (hwu (optIdx_injective hval.symm)).elim
      · intro hu; exact (hu (Finset.mem_univ u)).elim
    change Q (idxX n 1 0 u ⟨0, zero_lt_one⟩) (idxX n 1 0 v ⟨0, zero_lt_one⟩) ≠ 0
    unfold Q cpctspQuboMatrix
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hlen0, htime2, hnode0, hcap0]
    linarith
  have hS2_mem : ∀ p ∈ S2, p.1 < p.2 ∧ Q p.1 p.2 ≠ 0 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨u, v⟩, huv, rfl⟩
    have hlt_uv : u < v := (Finset.mem_filter.mp huv).2
    have hlt_idx : idxY n 1 0 u < idxY n 1 0 v := by
      change (idxY n 1 0 u).val < (idxY n 1 0 v).val
      simp only [idxY]; omega
    have hne_idx : idxY n 1 0 u ≠ idxY n 1 0 v := ne_of_lt hlt_idx
    refine ⟨hlt_idx, ?_⟩
    have hlen0 : cpctspLenMatrix inst 1 0 π (idxY n 1 0 u) (idxY n 1 0 v) = 0 := by
      unfold cpctspLenMatrix
      rw [Matrix.add_apply, mat_sum_apply]
      have h0 : ∑ j : Fin (1 - 1), (∑ u' : Option (Fin n), ∑ v' : Option (Fin n),
          pairMatrix (idxX n 1 0 u' ⟨j.val, by omega⟩) (idxX n 1 0 v' ⟨j.val + 1, by omega⟩)
            (modDist inst π u' v')) (idxY n 1 0 u) (idxY n 1 0 v) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ (by have := j.isLt; omega : False).elim
      rw [h0, zero_add]
      simp only [zero_lt_one, dite_true, Matrix.add_apply, mat_sum_apply]
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro w _; simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
        intro ha _; have hval := congr_arg Fin.val ha; simp only [idxX, idxY] at hval
        have := optIdx_lt (some w); omega
      · intro w _; simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
        intro ha _; have hval := congr_arg Fin.val ha; simp only [idxX, idxY] at hval
        have := optIdx_lt (some w); omega
    have htime0 : cpctspTimeMatrix n 1 0 (idxY n 1 0 u) (idxY n 1 0 v) = 0 := by
      unfold cpctspTimeMatrix
      rw [mat_sum_apply, Fin.sum_univ_one, Matrix.add_apply, mat_sum_apply, mat_sum_apply]
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro w _; rw [mat_sum_apply]; refine Finset.sum_eq_zero fun w' _ ↦ ?_
        simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
        intro ha _; have hval := congr_arg Fin.val ha; simp only [idxX, idxY] at hval
        have := optIdx_lt w; omega
      · intro w _; simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
        intro ha _; have hval := congr_arg Fin.val ha; simp only [idxX, idxY] at hval
        have := optIdx_lt w; omega
    have hnode0 : cpctspNodeMatrix n 1 0 (idxY n 1 0 u) (idxY n 1 0 v) = 0 := by
      unfold cpctspNodeMatrix
      rw [mat_sum_apply]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      simp only [Matrix.add_apply, mat_sum_apply, Fin.sum_univ_one]
      have h1 : pairMatrix (idxY n 1 0 w) (idxY n 1 0 w) 1 (idxY n 1 0 u) (idxY n 1 0 v) = 0 := by
        simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
        intro ha hb; exact (hne_idx (ha.trans hb.symm)).elim
      have h2 : pairMatrix (idxX n 1 0 (some w) 0) (idxX n 1 0 (some w) 0) 1
          (idxY n 1 0 u) (idxY n 1 0 v) = 0 := by
        simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
        intro ha _; have hval := congr_arg Fin.val ha; simp only [idxX, idxY] at hval
        have := optIdx_lt (some w); omega
      have h3 : (∑ k ∈ Finset.univ.filter (fun k : Fin 1 ↦ (0 : Fin 1) < k),
          pairMatrix (idxX n 1 0 (some w) 0) (idxX n 1 0 (some w) k) 2
            (idxY n 1 0 u) (idxY n 1 0 v)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hlt := (Finset.mem_filter.mp hk).2
        exact (not_lt_of_ge (Nat.le_of_lt_succ k.isLt) hlt).elim
      have h4 : pairMatrix (idxX n 1 0 (some w) 0) (idxY n 1 0 w) (-2)
          (idxY n 1 0 u) (idxY n 1 0 v) = 0 := by
        simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
        intro ha _; have hval := congr_arg Fin.val ha; simp only [idxX, idxY] at hval
        have := optIdx_lt (some w); omega
      rw [h1, h2, h3, h4]; ring
    have hcap2 : cpctspCapMatrix (fun _ : Fin n ↦ 1) 1 0 1 (idxY n 1 0 u) (idxY n 1 0 v) = 2 := by
      unfold cpctspCapMatrix
      rw [Matrix.add_apply, mat_sum_apply, mat_sum_apply]
      have hd0 : ∑ r : Fin (n + capNumBits 0),
          pairMatrix (idxYW n 1 0 r) (idxYW n 1 0 r)
            (2 * ((1 : ℕ) : ℝ) * capCoeff (fun _ : Fin n ↦ 1) 0 r +
              capCoeff (fun _ : Fin n ↦ 1) 0 r ^ 2)
            (idxY n 1 0 u) (idxY n 1 0 v) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
        intro ha hb; exact (hne_idx (ha.trans hb.symm)).elim
      rw [hd0, zero_add]
      let ru : Fin (n + capNumBits 0) := Fin.castAdd (capNumBits 0) u
      let rv : Fin (n + capNumBits 0) := Fin.castAdd (capNumBits 0) v
      have hru_eq : idxYW n 1 0 ru = idxY n 1 0 u := by ext; simp [idxYW, idxY, ru]
      have hrv_eq : idxYW n 1 0 rv = idxY n 1 0 v := by ext; simp [idxYW, idxY, rv]
      rw [Finset.sum_eq_single ru]
      · rw [mat_sum_apply, Finset.sum_eq_single rv]
        · simp [pairMatrix, hru_eq, hrv_eq, capCoeff, ru, rv]
        · intro s _ hsv
          simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
          intro _ hb
          have hval := congr_arg Fin.val hb
          simp only [idxYW, idxY] at hval
          exfalso; apply hsv; ext; simp [rv]; omega
        · intro hrv
          exact (hrv (Finset.mem_filter.mpr ⟨Finset.mem_univ rv, hlt_uv⟩)).elim
      · intro r _ hru
        rw [mat_sum_apply]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        simp only [pairMatrix, Matrix.of_apply, ite_eq_right_iff, and_imp]
        intro ha _
        have hval := congr_arg Fin.val ha
        simp only [idxYW, idxY] at hval
        exfalso; apply hru; ext; simp [ru]; omega
      · intro h; exact (h (Finset.mem_univ ru)).elim
    change Q (idxY n 1 0 u) (idxY n 1 0 v) ≠ 0
    unfold Q cpctspQuboMatrix
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hlen0, htime0, hnode0, hcap2]
    linarith
  have hS1_card : S1.card = (n + 1).choose 2 := by
    rw [Finset.card_image_of_injective, card_strictUpperPairs]
    intro p₁ p₂ heq
    have h1 := congr_arg (fun r : Fin N × Fin N ↦ r.1.val) heq
    have h2 := congr_arg (fun r : Fin N × Fin N ↦ r.2.val) heq
    simp only [idxX, zero_mul, zero_add] at h1 h2
    have ho : ∀ a : Fin (n + 1), optIdx (ofOptIdx n a.val a.isLt) = a.val := fun a ↦ by
      by_cases h0 : a.val = 0 <;> simp [ofOptIdx, optIdx, h0]; omega
    rw [ho, ho] at h1
    rw [ho, ho] at h2
    ext <;> assumption
  have hS2_card : S2.card = n.choose 2 := by
    rw [Finset.card_image_of_injective, card_strictUpperPairs]
    intro p₁ p₂ heq
    have h1 := congr_arg (fun r : Fin N × Fin N ↦ r.1.val) heq
    have h2 := congr_arg (fun r : Fin N × Fin N ↦ r.2.val) heq
    simp only [idxY] at h1 h2
    ext <;> omega
  have hquad_ge : n ^ 2 ≤ quboNumQuad Q := by
    have hle : (S1 ∪ S2).card ≤ quboNumQuad Q :=
      card_le_quboNumQuad Q (S1 ∪ S2) fun p hp ↦ by
        rcases Finset.mem_union.mp hp with hp1 | hp2
        · exact hS1_mem p hp1
        · exact hS2_mem p hp2
    rw [Finset.card_union_of_disjoint hdisj, hS1_card, hS2_card] at hle
    have hsum : (n + 1).choose 2 + n.choose 2 = n ^ 2 := by
      rw [Nat.choose_two_right, Nat.choose_two_right, Nat.add_sub_cancel]
      have h1' : 2 * ((n + 1) * n / 2) = (n + 1) * n := by
        simpa [Nat.add_sub_cancel] using Nat.mul_div_cancel' (two_dvd_mul_pred (n + 1))
      have h2' : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
        Nat.mul_div_cancel' (two_dvd_mul_pred n)
      have hsub1 : n * (n - 1) + n = n * n := by
        cases n with | zero => simp | succ k => simp; ring
      nlinarith
    omega
  have hN_choose : N.choose 2 = n * (2 * n + 1) := by
    rw [hN, Nat.choose_two_right, Nat.add_sub_cancel]
    have hmul : (2 * n + 1) * (2 * n) = 2 * (n * (2 * n + 1)) := by ring
    rw [hmul, Nat.mul_div_right _ zero_lt_two]
  change (2 : ℝ) / 5 ≤ quboDensity Q
  rw [quboDensity_eq]
  change (2 : ℝ) / 5 ≤ (quboNumQuad Q : ℝ) / ((N.choose 2 : ℕ) : ℝ)
  rw [hN_choose]
  have hden_pos : (0 : ℝ) < ((n * (2 * n + 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by nlinarith)
  rw [div_le_div_iff₀ (by norm_num) hden_pos]
  have hq_r : ((n ^ 2 : ℕ) : ℝ) ≤ (quboNumQuad Q : ℝ) := by exact_mod_cast hquad_ge
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast at hq_r ⊢
  nlinarith

end Papers.arxiv_2412_15665
