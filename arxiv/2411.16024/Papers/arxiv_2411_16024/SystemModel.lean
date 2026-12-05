/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Sun, Iñaki Esnaola, H. Vincent Poor,
   "Stealth Attacks Against Moving Target Defense for Smart Grid", arXiv:2411.16024 (v1),
   https://arxiv.org/abs/2411.16024. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.ElectricalNetwork.BlockResistance
public import PaperLib.Combinatorics.ElectricalNetwork.ConductanceBridge
public import PaperLib.Combinatorics.ElectricalNetwork.IncidenceRank
public import PaperLib.Combinatorics.ElectricalNetwork.Kemeny
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.Combinatorics.ElectricalNetwork.OneSum
public import PaperLib.Combinatorics.ElectricalNetwork.Platonic
public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basis

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# DC State Estimation, Linearized Jacobian Structure, and MTD Stealth Attacks

Formalization of Section II and Appendices A–B of Ke Sun, Iñaki Esnaola, and H. Vincent Poor,
*"Stealth Attacks Against Moving Target Defense for Smart Grid"* (`arXiv:2411.16024v1`):

- **Network topology and matrices**: undirected multigraph `gridMultigraph` on `n + 1` buses
  (with bus `0` as the reference node) and `l` branches, branch–bus incidence matrix `A`
  (Eq. (6)), diagonal branch admittance matrix `D` (Eq. (7)), and unreduced Jacobian matrix
  (Eq. (8)).
- **Lemma 1 (`lemma:rank`)**: `rank_unreducedJacobian` proves that for any connected network
  with nonzero branch admittances, the unreduced `(n + 1 + 2l) × (n + 1)` Jacobian matrix has
  rank `n`.
- **Reference-bus reduction and Lemma 2 (`lemma:N1`)**: `systemJacobian` (Eq. (10)), block
  equivalence `systemJacobian_eq_reduced_blocks` and `slackReduced_busSusceptance_eq` (Eq. (11)),
  full column rank `rank_systemJacobian`, branch unit Jacobians `branchUnitJacobian` (Eq. (13)),
  and the branchwise decomposition `systemJacobian_eq_sum_branchUnitJacobian`.
- **WLS estimation, BDD, and Theorem 1 (`Theorem:Liu`, `Def:S`)**: WLS gain `wlsGain` (Eq. (4)),
  residual `wlsResidual` (Eq. (5)), `IsStealthAttack`, and `stealthAttack_of_mem_range` /
  `stealthAttack_of_systemJacobian`.
- **Moving Target Defense (`Def:SMTD`)**: MTD admittance matrix `mtdAdmittanceMatrix` (Eq. (16)),
  post-MTD Jacobian `mtdJacobian` (Eq. (17)), and `IsMtdStealthAttack`.
-/

@[expose] public section

open ElectricalNetwork Finset Matrix
open scoped Graph

namespace Papers.arxiv_2411_16024

/-! ### 1. Network Incidence, Admittance, and Unreduced Jacobian (Lemma 1) -/

section NetworkAndRank

variable {n l : ℕ}

/-- Undirected multigraph of the `(n + 1)`-bus, `l`-branch power grid. -/
abbrev gridMultigraph (fromBus toBus : Fin l → Fin (n + 1)) : Graph (Fin (n + 1)) (Fin l) :=
  toMultigraph fromBus toBus

lemma toMultigraph_swap_eq (fromBus toBus : Fin l → Fin (n + 1)) :
    toMultigraph toBus fromBus = toMultigraph fromBus toBus := by
  ext v
  · simp
  · simp [or_comm, and_comm]

/-- Branch–bus incidence matrix `A ∈ ℝ^{l × (n + 1)}` (Eq. (6)): `A_{k, i} = 1` if branch `k`
starts at bus `i` (`fromBus k = i`), `-1` if `k` ends at `i` (`toBus k = i`), and `0` otherwise. -/
def branchIncidenceMatrix (fromBus toBus : Fin l → Fin (n + 1)) :
    Matrix (Fin l) (Fin (n + 1)) ℝ :=
  (directedIncidenceMatrix toBus fromBus)ᵀ

theorem branchIncidenceMatrix_def (fromBus toBus : Fin l → Fin (n + 1)) :
    branchIncidenceMatrix fromBus toBus = (directedIncidenceMatrix toBus fromBus)ᵀ := rfl

@[simp, grind =]
theorem branchIncidenceMatrix_apply (fromBus toBus : Fin l → Fin (n + 1))
    (k : Fin l) (i : Fin (n + 1)) :
    branchIncidenceMatrix fromBus toBus k i =
      (if fromBus k = i then (1 : ℝ) else 0) - (if toBus k = i then 1 else 0) := by
  simp only [branchIncidenceMatrix, transpose_apply, directedIncidenceMatrix_apply]
  simp only [eq_comm]

/-- Diagonal branch admittance matrix `D ∈ ℝ^{l × l}` with `D_{k,k} = b k` (Eq. (7)). -/
def admittanceMatrix (b : Fin l → ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.diagonal b

theorem admittanceMatrix_def (b : Fin l → ℝ) :
    admittanceMatrix b = Matrix.diagonal b := rfl

@[simp, grind =]
theorem admittanceMatrix_apply (b : Fin l → ℝ) (i j : Fin l) :
    admittanceMatrix b i j = if i = j then b i else 0 := rfl

/-- Stack three matrices vertically over a disjoint sum row index `α₁ ⊕ α₂ ⊕ α₃`. -/
def stackThree {α₁ α₂ α₃ col : Type*}
    (M₁ : Matrix α₁ col ℝ) (M₂ : Matrix α₂ col ℝ) (M₃ : Matrix α₃ col ℝ) :
    Matrix (α₁ ⊕ α₂ ⊕ α₃) col ℝ :=
  Matrix.of fun r c ↦ match r with
    | Sum.inl i => M₁ i c
    | Sum.inr (Sum.inl i) => M₂ i c
    | Sum.inr (Sum.inr i) => M₃ i c

@[simp, grind =]
theorem stackThree_apply_inl {α₁ α₂ α₃ col : Type*}
    (M₁ : Matrix α₁ col ℝ) (M₂ : Matrix α₂ col ℝ) (M₃ : Matrix α₃ col ℝ)
    (i : α₁) (c : col) :
    stackThree M₁ M₂ M₃ (Sum.inl i) c = M₁ i c := rfl

@[simp, grind =]
theorem stackThree_apply_inr_inl {α₁ α₂ α₃ col : Type*}
    (M₁ : Matrix α₁ col ℝ) (M₂ : Matrix α₂ col ℝ) (M₃ : Matrix α₃ col ℝ)
    (i : α₂) (c : col) :
    stackThree M₁ M₂ M₃ (Sum.inr (Sum.inl i)) c = M₂ i c := rfl

@[simp, grind =]
theorem stackThree_apply_inr_inr {α₁ α₂ α₃ col : Type*}
    (M₁ : Matrix α₁ col ℝ) (M₂ : Matrix α₂ col ℝ) (M₃ : Matrix α₃ col ℝ)
    (i : α₃) (c : col) :
    stackThree M₁ M₂ M₃ (Sum.inr (Sum.inr i)) c = M₃ i c := rfl

theorem stackThree_mul {α₁ α₂ α₃ mid col : Type*} [Fintype mid]
    (M₁ : Matrix α₁ mid ℝ) (M₂ : Matrix α₂ mid ℝ) (M₃ : Matrix α₃ mid ℝ)
    (N : Matrix mid col ℝ) :
    stackThree M₁ M₂ M₃ * N = stackThree (M₁ * N) (M₂ * N) (M₃ * N) := by
  ext (i | i | i) j <;> simp [Matrix.mul_apply]

/-- Canonical equivalence between the three measurement blocks `(p, f, -f)` and flat 0-based
indices in `Fin (n + 1 + l + l)`. -/
def measurementIndexEquiv (n l : ℕ) : Fin (n + 1) ⊕ Fin l ⊕ Fin l ≃ Fin (n + 1 + l + l) :=
  (Equiv.sumAssoc (Fin (n + 1)) (Fin l) (Fin l)).symm.trans
    ((finSumFinEquiv.sumCongr (Equiv.refl (Fin l))).trans finSumFinEquiv)

@[simp]
theorem measurementIndexEquiv_inl (i : Fin (n + 1)) :
    (measurementIndexEquiv n l (Sum.inl i)).1 = i.1 := by
  simp [measurementIndexEquiv]

@[simp]
theorem measurementIndexEquiv_inr_inl (k : Fin l) :
    (measurementIndexEquiv n l (Sum.inr (Sum.inl k))).1 = n + 1 + k.1 := by
  simp [measurementIndexEquiv]

@[simp]
theorem measurementIndexEquiv_inr_inr (k : Fin l) :
    (measurementIndexEquiv n l (Sum.inr (Sum.inr k))).1 = n + 1 + l + k.1 := by
  simp [measurementIndexEquiv, Nat.add_assoc]

/-- Unreduced measurement Jacobian `[Aᵀ D A; D A; -D A]` before removing the reference bus column
(Eq. (8)). -/
def unreducedJacobian (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ) :
    Matrix (Fin (n + 1) ⊕ Fin l ⊕ Fin l) (Fin (n + 1)) ℝ :=
  let A := branchIncidenceMatrix fromBus toBus
  let D := admittanceMatrix b
  stackThree (Aᵀ * D * A) (D * A) (-(D * A))

theorem unreducedJacobian_def (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ) :
    unreducedJacobian fromBus toBus b =
      let A := branchIncidenceMatrix fromBus toBus
      let D := admittanceMatrix b
      stackThree (Aᵀ * D * A) (D * A) (-(D * A)) := rfl

@[simp, grind =]
theorem unreducedJacobian_apply_inl (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ)
    (i j : Fin (n + 1)) :
    unreducedJacobian fromBus toBus b (Sum.inl i) j =
      ((branchIncidenceMatrix fromBus toBus)ᵀ * admittanceMatrix b *
        branchIncidenceMatrix fromBus toBus) i j := rfl

@[simp, grind =]
theorem unreducedJacobian_apply_inr_inl (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ)
    (k : Fin l) (j : Fin (n + 1)) :
    unreducedJacobian fromBus toBus b (Sum.inr (Sum.inl k)) j =
      (admittanceMatrix b * branchIncidenceMatrix fromBus toBus) k j := rfl

@[simp, grind =]
theorem unreducedJacobian_apply_inr_inr (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ)
    (k : Fin l) (j : Fin (n + 1)) :
    unreducedJacobian fromBus toBus b (Sum.inr (Sum.inr k)) j =
      -(admittanceMatrix b * branchIncidenceMatrix fromBus toBus) k j := rfl

theorem unreducedJacobian_eq_mul (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ) :
    unreducedJacobian fromBus toBus b =
      stackThree (branchIncidenceMatrix fromBus toBus)ᵀ (1 : Matrix (Fin l) (Fin l) ℝ) (-1) *
        (admittanceMatrix b * branchIncidenceMatrix fromBus toBus) := by
  rw [unreducedJacobian_def, stackThree_mul]
  simp [Matrix.mul_assoc]

/-- **Lemma 1 (`lemma:rank`)**: For any connected `(n + 1)`-bus grid with nonzero branch admittances
`b k ≠ 0`, the unreduced measurement Jacobian `[Aᵀ D A; D A; -D A]` has rank `n`. -/
theorem rank_unreducedJacobian (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ)
    (hconn : (gridMultigraph fromBus toBus).Connected) (hb : ∀ k : Fin l, b k ≠ 0) :
    (unreducedJacobian fromBus toBus b).rank = n := by
  let A := branchIncidenceMatrix fromBus toBus
  let D := admittanceMatrix b
  have hconn' : (toMultigraph toBus fromBus).Connected := by
    rwa [toMultigraph_swap_eq]
  have hrkDA : (D * A).rank = n := by
    simpa [A, D, branchIncidenceMatrix, admittanceMatrix] using
      rank_diagonal_mul_directedIncidenceMatrix_transpose hconn' hb
  have hle₁ : (unreducedJacobian fromBus toBus b).rank ≤ (D * A).rank := by
    rw [unreducedJacobian_eq_mul]
    exact Matrix.rank_mul_le_right _ _
  let sel : Matrix (Fin l) (Fin (n + 1) ⊕ Fin l ⊕ Fin l) ℝ :=
    Matrix.of fun k r ↦ match r with
      | Sum.inr (Sum.inl j) => if k = j then (1 : ℝ) else 0
      | _ => 0
  have hDAeq : D * A = sel * unreducedJacobian fromBus toBus b := by
    ext k j
    dsimp [D, A, sel, unreducedJacobian_def]
    simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have hle₂ : (D * A).rank ≤ (unreducedJacobian fromBus toBus b).rank := by
    rw [hDAeq]
    exact Matrix.rank_mul_le_right _ _
  rw [le_antisymm hle₁ hle₂, hrkDA]

/-- Flat `Fin (n + 1 + l + l)`-row version of Lemma 1 (`lemma:rank`). -/
theorem rank_unreducedJacobian_flat (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ)
    (hconn : (gridMultigraph fromBus toBus).Connected) (hb : ∀ k : Fin l, b k ≠ 0) :
    ((unreducedJacobian fromBus toBus b).submatrix
      (measurementIndexEquiv n l).symm id).rank = n := by
  change ((unreducedJacobian fromBus toBus b).submatrix
    (measurementIndexEquiv n l).symm (Equiv.refl (Fin (n + 1)))).rank = n
  rw [Matrix.rank_submatrix, rank_unreducedJacobian fromBus toBus b hconn hb]

end NetworkAndRank

/-! ### 2. Reference-Bus Reduction and Single-Branch Sum (Lemma 2) -/

section ReducedJacobianAndLemma2

variable {n l : ℕ}

/-- Reference-bus-deleted branch incidence matrix `A_{\cdot, \{2, \dots, n+1\}} ∈ ℝ^{l × n}`
obtained by dropping column `0` (bus `1` in 1-based indexing) of `A` (Eq. (11)). -/
def reducedBranchIncidence (fromBus toBus : Fin l → Fin (n + 1)) : Matrix (Fin l) (Fin n) ℝ :=
  (branchIncidenceMatrix fromBus toBus).submatrix id Fin.succ

theorem reducedBranchIncidence_def (fromBus toBus : Fin l → Fin (n + 1)) :
    reducedBranchIncidence fromBus toBus =
      (branchIncidenceMatrix fromBus toBus).submatrix id Fin.succ := rfl

@[simp, grind =]
theorem reducedBranchIncidence_apply (fromBus toBus : Fin l → Fin (n + 1))
    (k : Fin l) (j : Fin n) :
    reducedBranchIncidence fromBus toBus k j =
      (if fromBus k = j.succ then (1 : ℝ) else 0) - (if toBus k = j.succ then 1 else 0) :=
  branchIncidenceMatrix_apply fromBus toBus k j.succ

/-- System Jacobian matrix `H ∈ ℝ^{((n+1) ⊕ l ⊕ l) × n}` obtained by removing column `0`
(the reference bus) from `unreducedJacobian` (Eq. (10)). -/
def systemJacobian (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ) :
    Matrix (Fin (n + 1) ⊕ Fin l ⊕ Fin l) (Fin n) ℝ :=
  (unreducedJacobian fromBus toBus b).submatrix id Fin.succ

theorem systemJacobian_def (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ) :
    systemJacobian fromBus toBus b =
      (unreducedJacobian fromBus toBus b).submatrix id Fin.succ := rfl

@[simp, grind =]
theorem systemJacobian_apply (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ)
    (r : Fin (n + 1) ⊕ Fin l ⊕ Fin l) (j : Fin n) :
    systemJacobian fromBus toBus b r j = unreducedJacobian fromBus toBus b r j.succ := rfl

/-- Reduced-block characterization of `systemJacobian` (Eqs. (10)–(11)):
`H = [Aᵀ D A_{red}; D A_{red}; -D A_{red}]`. -/
theorem systemJacobian_eq_reduced_blocks (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ) :
    systemJacobian fromBus toBus b =
      stackThree
        ((branchIncidenceMatrix fromBus toBus)ᵀ * admittanceMatrix b *
          reducedBranchIncidence fromBus toBus)
        (admittanceMatrix b * reducedBranchIncidence fromBus toBus)
        (-(admittanceMatrix b * reducedBranchIncidence fromBus toBus)) := by
  ext (i | k | k) j <;>
    simp [reducedBranchIncidence_def, Matrix.mul_apply]

/-- Dropping the redundant reference-bus injection row `p₁` from the top block of `systemJacobian`
produces the symmetric `n × n` block `A_{red}ᵀ D A_{red}` of Eq. (11), which coincides under
`Fin.succ` with `ElectricalNetwork.slackReducedMatrix (busSusceptanceMatrix toBus fromBus b) 0`. -/
theorem slackReduced_busSusceptance_eq (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ) :
    ((reducedBranchIncidence fromBus toBus)ᵀ * admittanceMatrix b *
        reducedBranchIncidence fromBus toBus) =
      (slackReducedMatrix (busSusceptanceMatrix toBus fromBus b) 0).submatrix
        (fun j : Fin n ↦ ⟨j.succ, Fin.succ_ne_zero j⟩)
        (fun j : Fin n ↦ ⟨j.succ, Fin.succ_ne_zero j⟩) := by
  ext i j
  rw [submatrix_apply, slackReducedMatrix_apply, busSusceptanceMatrix_eq_incidence_mul,
    Matrix.mul_apply]
  simp only [Matrix.mul_apply, transpose_apply, reducedBranchIncidence_apply,
    admittanceMatrix_apply, directedIncidenceMatrix_apply, Matrix.diagonal_apply]
  simp only [eq_comm]

/-- Zero-padding `c : Fin n → ℝ` by `0` at bus `0` equates `systemJacobian *ᵥ c` with
`unreducedJacobian *ᵥ Fin.cons 0 c`. -/
theorem systemJacobian_mulVec_eq_cons (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ)
    (c : Fin n → ℝ) :
    systemJacobian fromBus toBus b *ᵥ c =
      unreducedJacobian fromBus toBus b *ᵥ Fin.cons 0 c := by
  ext r
  simp only [mulVec, dotProduct, systemJacobian_apply, Fin.sum_univ_succ, Fin.cons_zero,
    mul_zero, zero_add, Fin.cons_succ]

/-- On a connected network with nonzero branch admittances, `systemJacobian` has trivial kernel. -/
theorem mulVec_systemJacobian_eq_zero (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ)
    (hconn : (gridMultigraph fromBus toBus).Connected) (hb : ∀ k : Fin l, b k ≠ 0)
    {c : Fin n → ℝ} (hc : systemJacobian fromBus toBus b *ᵥ c = 0) : c = 0 := by
  have hflow : (admittanceMatrix b * branchIncidenceMatrix fromBus toBus) *ᵥ Fin.cons 0 c = 0 := by
    ext k
    have hk := congrFun hc (Sum.inr (Sum.inl k))
    rw [systemJacobian_mulVec_eq_cons] at hk
    simpa [unreducedJacobian_def, mulVec, dotProduct, Matrix.mul_apply] using hk
  have hinc : (directedIncidenceMatrix toBus fromBus)ᵀ *ᵥ Fin.cons 0 c = 0 := by
    ext k
    have hk := congrFun hflow k
    rw [← Matrix.mulVec_mulVec, admittanceMatrix_def, mulVec_diagonal] at hk
    exact (mul_eq_zero.mp hk).resolve_left (hb k)
  have hconn' : (toMultigraph toBus fromBus).Connected := by
    rwa [toMultigraph_swap_eq]
  rw [directedIncidenceMatrix_transpose_mulVec_eq_zero_iff_const hconn'] at hinc
  ext j
  have hj := hinc j.succ 0
  simpa using hj

/-- On a connected network with nonzero branch admittances, `systemJacobian` has full column rank
`n`. -/
theorem rank_systemJacobian (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ)
    (hconn : (gridMultigraph fromBus toBus).Connected) (hb : ∀ k : Fin l, b k ≠ 0) :
    (systemJacobian fromBus toBus b).rank = n := by
  have hker : LinearMap.ker (Matrix.toLin' (systemJacobian fromBus toBus b)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    exact mulVec_systemJacobian_eq_zero fromBus toBus b hconn hb hc
  have hrk := LinearMap.finrank_range_add_finrank_ker
    (Matrix.toLin' (systemJacobian fromBus toBus b))
  rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hrk
  exact hrk

/-- Single-branch unit Jacobian `H_i ∈ ℝ^{((n+1) ⊕ l ⊕ l) × (n + 1)}` for branch `i` (Eq. (13)),
having `+1` and `-1` at the rows/columns corresponding to `fromBus i`, `toBus i`, flow `i`, and
reverse flow `-i`. -/
def branchUnitJacobian (fromBus toBus : Fin l → Fin (n + 1)) (i : Fin l) :
    Matrix (Fin (n + 1) ⊕ Fin l ⊕ Fin l) (Fin (n + 1)) ℝ :=
  let u := fromBus i
  let v := toBus i
  Matrix.single (Sum.inl u) u 1 - Matrix.single (Sum.inl u) v 1 -
    Matrix.single (Sum.inl v) u 1 + Matrix.single (Sum.inl v) v 1 +
    Matrix.single (Sum.inr (Sum.inl i)) u 1 - Matrix.single (Sum.inr (Sum.inl i)) v 1 -
    Matrix.single (Sum.inr (Sum.inr i)) u 1 + Matrix.single (Sum.inr (Sum.inr i)) v 1

theorem branchUnitJacobian_def (fromBus toBus : Fin l → Fin (n + 1)) (i : Fin l) :
    branchUnitJacobian fromBus toBus i =
      Matrix.single (Sum.inl (fromBus i)) (fromBus i) 1 -
        Matrix.single (Sum.inl (fromBus i)) (toBus i) 1 -
        Matrix.single (Sum.inl (toBus i)) (fromBus i) 1 +
        Matrix.single (Sum.inl (toBus i)) (toBus i) 1 +
        Matrix.single (Sum.inr (Sum.inl i)) (fromBus i) 1 -
        Matrix.single (Sum.inr (Sum.inl i)) (toBus i) 1 -
        Matrix.single (Sum.inr (Sum.inr i)) (fromBus i) 1 +
        Matrix.single (Sum.inr (Sum.inr i)) (toBus i) 1 := rfl

@[simp, grind =]
theorem branchUnitJacobian_apply_inj (fromBus toBus : Fin l → Fin (n + 1))
    (i : Fin l) (r j : Fin (n + 1)) :
    branchUnitJacobian fromBus toBus i (Sum.inl r) j =
      ((if fromBus i = r then (1 : ℝ) else 0) - (if toBus i = r then 1 else 0)) *
        ((if fromBus i = j then (1 : ℝ) else 0) - (if toBus i = j then 1 else 0)) := by
  by_cases hrf : fromBus i = r <;> by_cases hrt : toBus i = r <;>
    by_cases hjf : fromBus i = j <;> by_cases hjt : toBus i = j <;>
    simp_all [branchUnitJacobian_def]

@[simp, grind =]
theorem branchUnitJacobian_apply_flowPos (fromBus toBus : Fin l → Fin (n + 1))
    (i k : Fin l) (j : Fin (n + 1)) :
    branchUnitJacobian fromBus toBus i (Sum.inr (Sum.inl k)) j =
      (if i = k then (1 : ℝ) else 0) *
        ((if fromBus i = j then (1 : ℝ) else 0) - (if toBus i = j then 1 else 0)) := by
  by_cases hik : i = k <;> by_cases hjf : fromBus i = j <;> by_cases hjt : toBus i = j <;>
    simp [branchUnitJacobian_def, Matrix.single_apply, hik, hjf, hjt]

@[simp, grind =]
theorem branchUnitJacobian_apply_flowNeg (fromBus toBus : Fin l → Fin (n + 1))
    (i k : Fin l) (j : Fin (n + 1)) :
    branchUnitJacobian fromBus toBus i (Sum.inr (Sum.inr k)) j =
      -(if i = k then (1 : ℝ) else 0) *
        ((if fromBus i = j then (1 : ℝ) else 0) - (if toBus i = j then 1 else 0)) := by
  by_cases hik : i = k <;> by_cases hjf : fromBus i = j <;> by_cases hjt : toBus i = j <;>
    simp_all [branchUnitJacobian_def]

/-- **Lemma 2 (`lemma:N1`)**: The system Jacobian `H` decomposes as the branchwise
admittance-weighted sum `H = [∑_{i=1}^l b_i H_i]_{\cdot, \{2, \dots, n+1\}}`. -/
theorem systemJacobian_eq_sum_branchUnitJacobian (fromBus toBus : Fin l → Fin (n + 1))
    (b : Fin l → ℝ) :
    systemJacobian fromBus toBus b =
      (∑ i : Fin l, b i • branchUnitJacobian fromBus toBus i).submatrix id Fin.succ := by
  ext r j
  rcases r with u | k | k
  · rw [systemJacobian_apply, unreducedJacobian_apply_inl]
    simp only [Matrix.mul_apply, transpose_apply, admittanceMatrix_apply,
      branchIncidenceMatrix_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Matrix.sum_apply, Matrix.submatrix_apply, id_eq, Matrix.smul_apply, smul_eq_mul,
      branchUnitJacobian_apply_inj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    ring
  · rw [systemJacobian_apply, unreducedJacobian_apply_inr_inl]
    simp [Matrix.mul_apply, Matrix.sum_apply]
  · rw [systemJacobian_apply, unreducedJacobian_apply_inr_inr]
    simp [Matrix.mul_apply, Matrix.sum_apply]

end ReducedJacobianAndLemma2

/-! ### 3. WLS Estimation, Stealth Attacks (Definition 1 & Theorem 1), and MTD (Definition 2) -/

section WlsAndStealthAttacks

variable {Row : Type*} [Fintype Row] {n : ℕ}

/-- Weighted least squares (WLS) estimator gain matrix `K = (Hᵀ W H)⁻¹ Hᵀ W` (Eq. (4)). -/
noncomputable def wlsGain (H : Matrix Row (Fin n) ℝ) (W : Matrix Row Row ℝ) :
    Matrix (Fin n) Row ℝ :=
  (Hᵀ * W * H)⁻¹ * Hᵀ * W

theorem wlsGain_def (H : Matrix Row (Fin n) ℝ) (W : Matrix Row Row ℝ) :
    wlsGain H W = (Hᵀ * W * H)⁻¹ * Hᵀ * W := rfl

/-- Left-inverse identity `K * H = 1` whenever `Hᵀ W H` is nonsingular. -/
theorem wlsGain_mul_self {H : Matrix Row (Fin n) ℝ} {W : Matrix Row Row ℝ}
    (hdet : IsUnit (Hᵀ * W * H).det) :
    wlsGain H W * H = 1 := by
  rw [wlsGain_def, Matrix.mul_assoc ((Hᵀ * W * H)⁻¹ * Hᵀ) W H,
    Matrix.mul_assoc ((Hᵀ * W * H)⁻¹) Hᵀ (W * H), ← Matrix.mul_assoc Hᵀ W H]
  exact Matrix.nonsing_inv_mul (Hᵀ * W * H) hdet

/-- Squared `ℓ₂` norm `∑ i, v i ^ 2` of a measurement residual vector. -/
def l2NormSq (v : Row → ℝ) : ℝ :=
  ∑ i : Row, v i ^ 2

theorem l2NormSq_def (v : Row → ℝ) : l2NormSq v = ∑ i : Row, v i ^ 2 := rfl

/-- Equivalence between `l2NormSq v` and the squared norm in `EuclideanSpace ℝ Row`. -/
theorem l2NormSq_eq_euclid_norm_sq (v : Row → ℝ) :
    l2NormSq v = ‖(WithLp.equiv 2 (Row → ℝ)).symm v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [l2NormSq_def]

/-- WLS state estimation residual `r(y) = ‖y - H K y‖₂²` (Eq. (5)). -/
noncomputable def wlsResidual (H : Matrix Row (Fin n) ℝ) (W : Matrix Row Row ℝ) (y : Row → ℝ) : ℝ :=
  l2NormSq (y - H *ᵥ (wlsGain H W *ᵥ y))

theorem wlsResidual_def (H : Matrix Row (Fin n) ℝ) (W : Matrix Row Row ℝ) (y : Row → ℝ) :
    wlsResidual H W y = l2NormSq (y - H *ᵥ (wlsGain H W *ᵥ y)) := rfl

/-- **Definition 1 (`Def:S`)**: An attack vector `a : Row → ℝ` is a *stealth attack* under Jacobian
`H` and weight matrix `W` on measurement vector `y` iff `K y ≠ K (y + a)` (state corruption) and
`r(y) = r(y + a)` (bypassing bad-data detection). -/
def IsStealthAttack (H : Matrix Row (Fin n) ℝ) (W : Matrix Row Row ℝ) (y a : Row → ℝ) : Prop :=
  wlsGain H W *ᵥ y ≠ wlsGain H W *ᵥ (y + a) ∧ wlsResidual H W y = wlsResidual H W (y + a)

theorem isStealthAttack_def (H : Matrix Row (Fin n) ℝ) (W : Matrix Row Row ℝ) (y a : Row → ℝ) :
    IsStealthAttack H W y a ↔
      wlsGain H W *ᵥ y ≠ wlsGain H W *ᵥ (y + a) ∧ wlsResidual H W y = wlsResidual H W (y + a) :=
  Iff.rfl

/-- **Theorem 1 (`Theorem:Liu`, Liu–Ning–Reiter 2011)**: For any nonzero state-injection vector
`c ∈ ℝ^n \ {0}`, the attack `a = H *ᵥ c` leaves the WLS residual unchanged (`r(y + a) = r(y)`)
and is a stealth attack for every measurement vector `y`. -/
theorem stealthAttack_of_mem_range {H : Matrix Row (Fin n) ℝ} {W : Matrix Row Row ℝ}
    (hdet : IsUnit (Hᵀ * W * H).det) {c : Fin n → ℝ} (hc : c ≠ 0) (y : Row → ℝ) :
    wlsResidual H W (y + H *ᵥ c) = wlsResidual H W y ∧ IsStealthAttack H W y (H *ᵥ c) := by
  have hKc : wlsGain H W *ᵥ (H *ᵥ c) = c := by
    rw [Matrix.mulVec_mulVec, wlsGain_mul_self hdet, Matrix.one_mulVec]
  have hKadd : wlsGain H W *ᵥ (y + H *ᵥ c) = wlsGain H W *ᵥ y + c := by
    rw [Matrix.mulVec_add, hKc]
  have hstate : wlsGain H W *ᵥ y ≠ wlsGain H W *ᵥ (y + H *ᵥ c) := by
    rw [hKadd]
    intro h
    have h0 : wlsGain H W *ᵥ y + 0 = wlsGain H W *ᵥ y + c := by simpa using h
    exact hc (add_left_cancel h0).symm
  have hdiff : (y + H *ᵥ c) - H *ᵥ (wlsGain H W *ᵥ (y + H *ᵥ c)) =
      y - H *ᵥ (wlsGain H W *ᵥ y) := by
    rw [hKadd, Matrix.mulVec_add]
    abel
  have hres : wlsResidual H W (y + H *ᵥ c) = wlsResidual H W y := by
    rw [wlsResidual_def, wlsResidual_def, hdiff]
  exact ⟨hres, hstate, hres.symm⟩

/-- On a connected `(n + 1)`-bus grid with nonzero branch admittances `b k ≠ 0` and positive
diagonal WLS weights `w i > 0`, the weighted normal matrix `Hᵀ * diagonal w * H` of
`H = systemJacobian fromBus toBus b` is nonsingular (`IsUnit (Hᵀ * diagonal w * H).det`). -/
theorem isUnit_det_normal_systemJacobian {l : ℕ}
    (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ)
    (hconn : (gridMultigraph fromBus toBus).Connected) (hb : ∀ k : Fin l, b k ≠ 0)
    (w : Fin (n + 1) ⊕ Fin l ⊕ Fin l → ℝ) (hw : ∀ i, 0 < w i) :
    IsUnit ((systemJacobian fromBus toBus b)ᵀ * Matrix.diagonal w *
      systemJacobian fromBus toBus b).det :=
  isUnit_det_transpose_mul_diagonal_mul
    (fun _ hc ↦ mulVec_systemJacobian_eq_zero fromBus toBus b hconn hb hc) hw

/-- Concrete specialization of Theorem 1 (`Theorem:Liu`) to the physical grid Jacobian
`H = systemJacobian fromBus toBus b` with positive diagonal weights `Matrix.diagonal w`. -/
theorem stealthAttack_of_systemJacobian {l : ℕ}
    (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ)
    (hconn : (gridMultigraph fromBus toBus).Connected) (hb : ∀ k : Fin l, b k ≠ 0)
    (w : Fin (n + 1) ⊕ Fin l ⊕ Fin l → ℝ) (hw : ∀ i, 0 < w i)
    {c : Fin n → ℝ} (hc : c ≠ 0) (y : Fin (n + 1) ⊕ Fin l ⊕ Fin l → ℝ) :
    IsStealthAttack (systemJacobian fromBus toBus b) (Matrix.diagonal w) y
      (systemJacobian fromBus toBus b *ᵥ c) :=
  (stealthAttack_of_mem_range
    (isUnit_det_normal_systemJacobian fromBus toBus b hconn hb w hw) hc y).2

end WlsAndStealthAttacks

/-! ### 4. Moving Target Defense (MTD) Admittance, Jacobian, and Stealth Attacks (Definition 2) -/

section MtdModel

variable {n l : ℕ}

/-- Post-MTD branch admittance function: `b' i = b i + Δb i` if branch `i` belongs to the
FACTS-protected set `protectedBranches`, and `b' i = b i` otherwise (Eq. (16)). -/
def mtdAdmittance (b : Fin l → ℝ) (protectedBranches : Finset (Fin l)) (Δb : Fin l → ℝ)
    (i : Fin l) : ℝ :=
  if i ∈ protectedBranches then b i + Δb i else b i

@[simp, grind =]
theorem mtdAdmittance_of_mem (b : Fin l → ℝ) {protectedBranches : Finset (Fin l)}
    (Δb : Fin l → ℝ) {i : Fin l} (hi : i ∈ protectedBranches) :
    mtdAdmittance b protectedBranches Δb i = b i + Δb i := by
  simp [mtdAdmittance, hi]

@[simp, grind =]
theorem mtdAdmittance_of_not_mem (b : Fin l → ℝ) {protectedBranches : Finset (Fin l)}
    (Δb : Fin l → ℝ) {i : Fin l} (hi : i ∉ protectedBranches) :
    mtdAdmittance b protectedBranches Δb i = b i := by
  simp [mtdAdmittance, hi]

theorem mtdAdmittance_eq_add_ite (b : Fin l → ℝ) (protectedBranches : Finset (Fin l))
    (Δb : Fin l → ℝ) (i : Fin l) :
    mtdAdmittance b protectedBranches Δb i =
      b i + (if i ∈ protectedBranches then Δb i else 0) := by
  by_cases hi : i ∈ protectedBranches <;> simp [mtdAdmittance, hi]

/-- Diagonal post-MTD branch admittance matrix `D' ∈ ℝ^{l × l}` (Eq. (16)). -/
def mtdAdmittanceMatrix (b : Fin l → ℝ) (protectedBranches : Finset (Fin l))
    (Δb : Fin l → ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  admittanceMatrix (mtdAdmittance b protectedBranches Δb)

theorem mtdAdmittanceMatrix_def (b : Fin l → ℝ) (protectedBranches : Finset (Fin l))
    (Δb : Fin l → ℝ) :
    mtdAdmittanceMatrix b protectedBranches Δb =
      admittanceMatrix (mtdAdmittance b protectedBranches Δb) := rfl

@[simp, grind =]
theorem mtdAdmittanceMatrix_apply_mem (b : Fin l → ℝ) {protectedBranches : Finset (Fin l)}
    (Δb : Fin l → ℝ) {i : Fin l} (hi : i ∈ protectedBranches) :
    mtdAdmittanceMatrix b protectedBranches Δb i i = b i + Δb i := by
  simp [mtdAdmittanceMatrix_def, hi]

@[simp, grind =]
theorem mtdAdmittanceMatrix_apply_not_mem (b : Fin l → ℝ) {protectedBranches : Finset (Fin l)}
    (Δb : Fin l → ℝ) {i : Fin l} (hi : i ∉ protectedBranches) :
    mtdAdmittanceMatrix b protectedBranches Δb i i = b i := by
  simp [mtdAdmittanceMatrix_def, hi]

/-- Post-MTD system Jacobian matrix `H'` formed with `D'` (Eq. (17)). -/
def mtdJacobian (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ)
    (protectedBranches : Finset (Fin l)) (Δb : Fin l → ℝ) :
    Matrix (Fin (n + 1) ⊕ Fin l ⊕ Fin l) (Fin n) ℝ :=
  systemJacobian fromBus toBus (mtdAdmittance b protectedBranches Δb)

theorem mtdJacobian_def (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ)
    (protectedBranches : Finset (Fin l)) (Δb : Fin l → ℝ) :
    mtdJacobian fromBus toBus b protectedBranches Δb =
      systemJacobian fromBus toBus (mtdAdmittance b protectedBranches Δb) := rfl

/-- Additive decomposition `H' = H + ∑_{i ∈ E_MTD} Δb_i [H_i]_{\cdot, \{2, \dots, n+1\}}`
used in Appendices C and E. -/
theorem mtdJacobian_eq_add_sum (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ)
    (protectedBranches : Finset (Fin l)) (Δb : Fin l → ℝ) :
    mtdJacobian fromBus toBus b protectedBranches Δb =
      systemJacobian fromBus toBus b +
        ∑ i ∈ protectedBranches,
          Δb i • (branchUnitJacobian fromBus toBus i).submatrix id Fin.succ := by
  rw [mtdJacobian_def, systemJacobian_eq_sum_branchUnitJacobian,
    systemJacobian_eq_sum_branchUnitJacobian]
  ext r j
  simp [mtdAdmittance_eq_add_ite, add_smul, Finset.sum_add_distrib, Finset.sum_ite_mem,
    Matrix.submatrix_apply, Matrix.sum_apply]

/-- Single-branch specialization `H' = H + Δb_k [H_k]_{\cdot, \{2, \dots, n+1\}}` for
`E_MTD = {e_k}` (Eq. (25) / Appendix C). -/
theorem mtdJacobian_singleton_eq_add (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ)
    (k : Fin l) (Δb : Fin l → ℝ) :
    mtdJacobian fromBus toBus b {k} Δb =
      systemJacobian fromBus toBus b +
        Δb k • (branchUnitJacobian fromBus toBus k).submatrix id Fin.succ := by
  rw [mtdJacobian_eq_add_sum, Finset.sum_singleton]

/-- **Definition 2 (`Def:SMTD`)**: An attack vector `a` is an *MTD-resilient stealth attack* under
post-MTD Jacobian `H'` and weight matrix `W` on measurement vector `y` iff it is a stealth attack
under `H'` (`K' y ≠ K' (y + a)` and `r'(y) = r'(y + a)`). -/
def IsMtdStealthAttack {Row : Type*} [Fintype Row]
    (H' : Matrix Row (Fin n) ℝ) (W : Matrix Row Row ℝ) (y a : Row → ℝ) : Prop :=
  IsStealthAttack H' W y a

theorem isMtdStealthAttack_def {Row : Type*} [Fintype Row]
    (H' : Matrix Row (Fin n) ℝ) (W : Matrix Row Row ℝ) (y a : Row → ℝ) :
    IsMtdStealthAttack H' W y a ↔
      wlsGain H' W *ᵥ y ≠ wlsGain H' W *ᵥ (y + a) ∧
        wlsResidual H' W y = wlsResidual H' W (y + a) :=
  Iff.rfl

/-- Post-MTD normal-matrix nonsingularity whenever `gridMultigraph` is connected, post-MTD
admittances are nonzero (`mtdAdmittance b protectedBranches Δb k ≠ 0`), and weights `w i > 0`. -/
theorem isUnit_det_normal_mtdJacobian
    (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ)
    (protectedBranches : Finset (Fin l)) (Δb : Fin l → ℝ)
    (hconn : (gridMultigraph fromBus toBus).Connected)
    (hb' : ∀ k : Fin l, mtdAdmittance b protectedBranches Δb k ≠ 0)
    (w : Fin (n + 1) ⊕ Fin l ⊕ Fin l → ℝ) (hw : ∀ i, 0 < w i) :
    IsUnit ((mtdJacobian fromBus toBus b protectedBranches Δb)ᵀ * Matrix.diagonal w *
      mtdJacobian fromBus toBus b protectedBranches Δb).det :=
  isUnit_det_normal_systemJacobian fromBus toBus
    (mtdAdmittance b protectedBranches Δb) hconn hb' w hw

end MtdModel

end Papers.arxiv_2411_16024
