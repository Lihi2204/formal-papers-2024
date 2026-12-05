module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Sid-Ali, Ioannis Lambadaris, Yiqiang
   Q. Zhao, Gennady Shaikhet, Amirhossein Asgharnia, "Exponentially Weighted Algorithm for
   Online Network Resource Allocation with Long-Term Constraints", arXiv:2405.02373,
   https://arxiv.org/abs/2405.02373. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Online Resource Reservation Network Model

This module formalizes the multi-server resource reservation model, cost functions, offline
job-transfer optimization problem, online time-averaged constraint, hindsight static benchmark,
and static regret from Sid-Ali, Lambadaris, Zhao, Shaikhet, and Asgharnia,
"Exponentially Weighted Algorithm for Online Network Resource Allocation with Long-Term
Constraints" (`arXiv:2405.02373`).

## Main declarations

- `ServerReservation` and `NetworkReservation`: discrete per-server and product network
  reservation spaces with `Fintype`, `DecidableEq`, nonemptiness, and cardinality formulas.
- `NetworkCostModel` and `NetworkCostModel.IsNonneg`: reservation, violation, and link transfer
  cost functions and their nonnegativity predicate.
- `IsFeasibleTransfer`, `transferCost`, `violationCost`, `transferObjective`,
  `optimalTransferCost`, and `exists_isMinOn_transferObjective`: the offline job-transfer
  minimization problem and existence of an optimal transfer matrix under continuous costs.
- `reservationCost` and `combinedCost`: per-slot reservation cost and combined optimal
  violation-plus-transfer cost.
- `SatisfiesTimeAvgConstraint`, `hindsightFeasibleSet`, `strictHindsightFeasibleSet`,
  `optimalStaticCost`, and `staticRegret`: general finite-action online constraint, hindsight
  feasible sets, static benchmark cost, and static regret.

## Source correspondence

Formalizes Section "Online resource reservation in communication networks" of `arXiv:2405.02373`:
- Reservation spaces `ServerReservation` and `NetworkReservation`.
- Reservation, violation, and transfer cost functions and offline job-transfer minimization.
- Long-term time-averaged constraint, hindsight feasible sets, static benchmark, and regret.
-/

@[expose] public section

namespace Papers.arxiv_2405_02373

/-! ### Server and network reservation spaces -/

/-- Set of valid discrete resource reservation levels `{1, ..., m}` at a single server with
available capacity `m`. -/
def ServerReservation (m : ℕ) : Type :=
  {k : ℕ // 1 ≤ k ∧ k ≤ m}

/-- Equivalence between `ServerReservation m` and the finite integer interval
`Finset.Icc 1 m`. -/
def ServerReservation.equivIcc (m : ℕ) : ServerReservation m ≃ Finset.Icc 1 m where
  toFun k := ⟨k.1, Finset.mem_Icc.2 k.2⟩
  invFun k := ⟨k.1, Finset.mem_Icc.1 k.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (m : ℕ) : Fintype (ServerReservation m) :=
  Fintype.ofEquiv (Finset.Icc 1 m) (ServerReservation.equivIcc m).symm

instance (m : ℕ) : DecidableEq (ServerReservation m) :=
  inferInstanceAs (DecidableEq {k : ℕ // 1 ≤ k ∧ k ≤ m})

/-- Extensionality for `ServerReservation`. -/
@[ext]
theorem ServerReservation.ext {m : ℕ} {a b : ServerReservation m} (h : a.1 = b.1) : a = b :=
  Subtype.ext h

/-- Lower bound `1 ≤ k` for any single-server reservation `k`. -/
theorem ServerReservation.one_le {m : ℕ} (k : ServerReservation m) : 1 ≤ k.1 :=
  k.2.1

/-- Upper bound `k ≤ m` for any single-server reservation `k`. -/
theorem ServerReservation.le {m : ℕ} (k : ServerReservation m) : k.1 ≤ m :=
  k.2.2

/-- A single server with capacity `m ≥ 1` has at least one valid reservation. -/
theorem nonempty_serverReservation {m : ℕ} (hm : 1 ≤ m) : Nonempty (ServerReservation m) :=
  ⟨⟨1, le_rfl, hm⟩⟩

/-- The cardinality of `ServerReservation m` equals `m`. -/
@[simp]
theorem card_serverReservation (m : ℕ) : Fintype.card (ServerReservation m) = m := by
  rw [Fintype.card_congr (ServerReservation.equivIcc m), Fintype.card_coe, Nat.card_Icc]
  omega

/-- Product space of resource reservations across an `N`-server network with per-server
capacities `m`. -/
def NetworkReservation {N : ℕ} (m : Fin N → ℕ) : Type :=
  ∀ n : Fin N, ServerReservation (m n)

instance {N : ℕ} (m : Fin N → ℕ) : Fintype (NetworkReservation m) :=
  Pi.instFintype

instance {N : ℕ} (m : Fin N → ℕ) : DecidableEq (NetworkReservation m) :=
  inferInstanceAs (DecidableEq (∀ n : Fin N, ServerReservation (m n)))

/-- Extensionality for `NetworkReservation`. -/
@[ext]
theorem NetworkReservation.ext {N : ℕ} {m : Fin N → ℕ} {A B : NetworkReservation m}
    (h : ∀ n, A n = B n) : A = B :=
  funext h

/-- Underlying vector of natural-number reservation levels in `Fin N → ℕ`. -/
def NetworkReservation.toNat {N : ℕ} {m : Fin N → ℕ} (A : NetworkReservation m) : Fin N → ℕ :=
  fun n ↦ (A n).1

/-- Coordinate evaluation of `NetworkReservation.toNat`. -/
@[simp]
theorem NetworkReservation.toNat_apply {N : ℕ} {m : Fin N → ℕ} (A : NetworkReservation m)
    (n : Fin N) : A.toNat n = (A n).1 :=
  rfl

/-- Each coordinate of `NetworkReservation.toNat` is at least `1`. -/
theorem NetworkReservation.one_le_toNat {N : ℕ} {m : Fin N → ℕ} (A : NetworkReservation m)
    (n : Fin N) : 1 ≤ A.toNat n :=
  (A n).one_le

/-- Each coordinate of `NetworkReservation.toNat` is bounded above by `m n`. -/
theorem NetworkReservation.toNat_le {N : ℕ} {m : Fin N → ℕ} (A : NetworkReservation m)
    (n : Fin N) : A.toNat n ≤ m n :=
  (A n).le

/-- A network reservation space is nonempty whenever every server has capacity at least `1`. -/
theorem nonempty_networkReservation {N : ℕ} {m : Fin N → ℕ} (hm : ∀ n, 1 ≤ m n) :
    Nonempty (NetworkReservation m) :=
  ⟨fun n ↦ ⟨1, le_rfl, hm n⟩⟩

/-- The cardinality of `NetworkReservation m` equals the product `∏ n, m n`. -/
@[simp]
theorem card_networkReservation {N : ℕ} (m : Fin N → ℕ) :
    Fintype.card (NetworkReservation m) = ∏ n : Fin N, m n := by
  change Fintype.card (∀ n : Fin N, ServerReservation (m n)) = ∏ n : Fin N, m n
  rw [Fintype.card_pi]
  simp [card_serverReservation]

/-! ### Cost functions and offline job-transfer minimization -/

/-- Cost functions for an `N`-server network: per-server reservation costs `fR`, per-server
violation costs `fV`, and directed link transfer costs `fT`. -/
@[ext]
structure NetworkCostModel (N : ℕ) where
  /-- Per-server reservation cost function `f^R_n`. -/
  fR : Fin N → ℝ → ℝ
  /-- Per-server unmet-demand violation cost function `f^V_n`. -/
  fV : Fin N → ℝ → ℝ
  /-- Directed job-transfer cost function `f^T_{n,m}` from server `n` to server `m`. -/
  fT : Fin N → Fin N → ℝ → ℝ

/-- Nonnegativity predicate for all reservation, violation, and transfer cost functions in a
`NetworkCostModel`. -/
def NetworkCostModel.IsNonneg {N : ℕ} (M : NetworkCostModel N) : Prop :=
  (∀ n x, 0 ≤ M.fR n x) ∧ (∀ n x, 0 ≤ M.fV n x) ∧ (∀ n m x, 0 ≤ M.fT n m x)

/-- Unfolding characterization of `NetworkCostModel.IsNonneg`. -/
theorem NetworkCostModel.isNonneg_def {N : ℕ} (M : NetworkCostModel N) :
    M.IsNonneg ↔ (∀ n x, 0 ≤ M.fR n x) ∧ (∀ n x, 0 ≤ M.fV n x) ∧ (∀ n m x, 0 ≤ M.fT n m x) :=
  Iff.rfl

/-- Constructor for `NetworkCostModel.IsNonneg`. -/
theorem NetworkCostModel.IsNonneg.mk {N : ℕ} {M : NetworkCostModel N}
    (hR : ∀ n x, 0 ≤ M.fR n x) (hV : ∀ n x, 0 ≤ M.fV n x) (hT : ∀ n m x, 0 ≤ M.fT n m x) :
    M.IsNonneg :=
  ⟨hR, hV, hT⟩

/-- Nonnegativity of reservation cost functions under `NetworkCostModel.IsNonneg`. -/
theorem NetworkCostModel.IsNonneg.fR_nonneg {N : ℕ} {M : NetworkCostModel N}
    (hM : M.IsNonneg) (n : Fin N) (x : ℝ) : 0 ≤ M.fR n x :=
  hM.1 n x

/-- Nonnegativity of violation cost functions under `NetworkCostModel.IsNonneg`. -/
theorem NetworkCostModel.IsNonneg.fV_nonneg {N : ℕ} {M : NetworkCostModel N}
    (hM : M.IsNonneg) (n : Fin N) (x : ℝ) : 0 ≤ M.fV n x :=
  hM.2.1 n x

/-- Nonnegativity of transfer cost functions under `NetworkCostModel.IsNonneg`. -/
theorem NetworkCostModel.IsNonneg.fT_nonneg {N : ℕ} {M : NetworkCostModel N}
    (hM : M.IsNonneg) (n m : Fin N) (x : ℝ) : 0 ≤ M.fT n m x :=
  hM.2.2 n m x

/-- Feasibility of a job-transfer matrix `δ` given reservation vector `A` and request vector `B`:
self-transfers vanish, and for `n ≠ m`, `δ n m` lies between `0` and
`min (max 0 (B n - A n)) (max 0 (A m - B m))`. -/
def IsFeasibleTransfer {N : ℕ} (A B : Fin N → ℕ) (δ : Fin N → Fin N → ℝ) : Prop :=
  (∀ n, δ n n = 0) ∧
    ∀ n m, n ≠ m →
      0 ≤ δ n m ∧ δ n m ≤ min (max 0 ((B n : ℝ) - A n)) (max 0 ((A m : ℝ) - B m))

/-- Unfolding characterization of `IsFeasibleTransfer`. -/
theorem isFeasibleTransfer_def {N : ℕ} (A B : Fin N → ℕ) (δ : Fin N → Fin N → ℝ) :
    IsFeasibleTransfer A B δ ↔
      (∀ n, δ n n = 0) ∧
        ∀ n m, n ≠ m →
          0 ≤ δ n m ∧ δ n m ≤ min (max 0 ((B n : ℝ) - A n)) (max 0 ((A m : ℝ) - B m)) :=
  Iff.rfl

/-- Diagonal entries of a feasible transfer matrix vanish. -/
theorem IsFeasibleTransfer.diag {N : ℕ} {A B : Fin N → ℕ} {δ : Fin N → Fin N → ℝ}
    (h : IsFeasibleTransfer A B δ) (n : Fin N) : δ n n = 0 :=
  h.1 n

/-- Every entry of a feasible transfer matrix is nonnegative. -/
theorem IsFeasibleTransfer.nonneg {N : ℕ} {A B : Fin N → ℕ} {δ : Fin N → Fin N → ℝ}
    (h : IsFeasibleTransfer A B δ) (n m : Fin N) : 0 ≤ δ n m := by
  by_cases hnm : n = m
  · subst hnm
    simp [h.diag n]
  · exact (h.2 n m hnm).1

/-- Off-diagonal upper bound for a feasible transfer matrix. -/
theorem IsFeasibleTransfer.le_min {N : ℕ} {A B : Fin N → ℕ} {δ : Fin N → Fin N → ℝ}
    (h : IsFeasibleTransfer A B δ) {n m : Fin N} (hnm : n ≠ m) :
    δ n m ≤ min (max 0 ((B n : ℝ) - A n)) (max 0 ((A m : ℝ) - B m)) :=
  (h.2 n m hnm).2

/-- The zero transfer matrix is always feasible. -/
@[simp]
theorem isFeasibleTransfer_zero {N : ℕ} (A B : Fin N → ℕ) : IsFeasibleTransfer A B 0 := by
  refine ⟨fun _ ↦ rfl, fun n m _ ↦ ⟨le_rfl, ?_⟩⟩
  exact le_min (le_max_left _ _) (le_max_left _ _)

/-- Total job-transfer cost `∑ n, ∑ m ≠ n, fT n m (δ n m)` associated with transfer matrix `δ`. -/
def transferCost {N : ℕ} (M : NetworkCostModel N) (δ : Fin N → Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n, M.fT n m (δ n m)

/-- Unfolding characterization of `transferCost`. -/
theorem transferCost_def {N : ℕ} (M : NetworkCostModel N) (δ : Fin N → Fin N → ℝ) :
    transferCost M δ = ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n, M.fT n m (δ n m) :=
  rfl

/-- Nonnegativity of `transferCost` under nonnegative cost functions. -/
theorem transferCost_nonneg {N : ℕ} (M : NetworkCostModel N) (hM : M.IsNonneg)
    (δ : Fin N → Fin N → ℝ) : 0 ≤ transferCost M δ :=
  Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun m _ ↦ hM.fT_nonneg n m (δ n m)

/-- If all link transfer cost functions vanish at zero, then `transferCost M 0 = 0`. -/
theorem transferCost_zero_eq_zero {N : ℕ} (M : NetworkCostModel N)
    (hT0 : ∀ n m, M.fT n m 0 = 0) : transferCost M 0 = 0 := by
  simp [transferCost, hT0]

/-- Total violation cost `∑ n, fV n (B n - A n - ∑ m ≠ n, δ n m)` for reservation `A`,
request `B`, and transfer matrix `δ`. -/
def violationCost {N : ℕ} (M : NetworkCostModel N) (A B : Fin N → ℕ)
    (δ : Fin N → Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, M.fV n ((B n : ℝ) - (A n : ℝ) - ∑ m ∈ Finset.univ.erase n, δ n m)

/-- Unfolding characterization of `violationCost`. -/
theorem violationCost_def {N : ℕ} (M : NetworkCostModel N) (A B : Fin N → ℕ)
    (δ : Fin N → Fin N → ℝ) :
    violationCost M A B δ =
      ∑ n : Fin N, M.fV n ((B n : ℝ) - (A n : ℝ) - ∑ m ∈ Finset.univ.erase n, δ n m) :=
  rfl

/-- Evaluation of `violationCost` at zero transfer. -/
@[simp]
theorem violationCost_zero {N : ℕ} (M : NetworkCostModel N) (A B : Fin N → ℕ) :
    violationCost M A B 0 = ∑ n : Fin N, M.fV n ((B n : ℝ) - (A n : ℝ)) := by
  simp [violationCost]

/-- Nonnegativity of `violationCost` under nonnegative cost functions. -/
theorem violationCost_nonneg {N : ℕ} (M : NetworkCostModel N) (hM : M.IsNonneg)
    (A B : Fin N → ℕ) (δ : Fin N → Fin N → ℝ) : 0 ≤ violationCost M A B δ :=
  Finset.sum_nonneg fun n _ ↦ hM.fV_nonneg n _

/-- Objective function of the offline job-transfer minimization problem: sum of transfer cost and
violation cost. -/
def transferObjective {N : ℕ} (M : NetworkCostModel N) (A B : Fin N → ℕ)
    (δ : Fin N → Fin N → ℝ) : ℝ :=
  transferCost M δ + violationCost M A B δ

/-- Unfolding characterization of `transferObjective`. -/
theorem transferObjective_def {N : ℕ} (M : NetworkCostModel N) (A B : Fin N → ℕ)
    (δ : Fin N → Fin N → ℝ) :
    transferObjective M A B δ = transferCost M δ + violationCost M A B δ :=
  rfl

/-- Nonnegativity of `transferObjective` under nonnegative cost functions. -/
theorem transferObjective_nonneg {N : ℕ} (M : NetworkCostModel N) (hM : M.IsNonneg)
    (A B : Fin N → ℕ) (δ : Fin N → Fin N → ℝ) : 0 ≤ transferObjective M A B δ :=
  add_nonneg (transferCost_nonneg M hM δ) (violationCost_nonneg M hM A B δ)

/-- Single-sum form of `transferObjective` matching the offline transfer minimization objective. -/
theorem transferObjective_eq_sum {N : ℕ} (M : NetworkCostModel N) (A B : Fin N → ℕ)
    (δ : Fin N → Fin N → ℝ) :
    transferObjective M A B δ =
      ∑ n : Fin N, ((∑ m ∈ Finset.univ.erase n, M.fT n m (δ n m)) +
        M.fV n ((B n : ℝ) - (A n : ℝ) - ∑ m ∈ Finset.univ.erase n, δ n m)) := by
  rw [transferObjective, transferCost, violationCost, ← Finset.sum_add_distrib]

/-- Optimal value of the offline job-transfer minimization problem given reservation `A` and
request `B`. -/
noncomputable def optimalTransferCost {N : ℕ} (M : NetworkCostModel N)
    (A B : Fin N → ℕ) : ℝ :=
  sInf {y : ℝ | ∃ δ, IsFeasibleTransfer A B δ ∧ y = transferObjective M A B δ}

/-- Unfolding characterization of `optimalTransferCost`. -/
theorem optimalTransferCost_def {N : ℕ} (M : NetworkCostModel N) (A B : Fin N → ℕ) :
    optimalTransferCost M A B =
      sInf {y : ℝ | ∃ δ, IsFeasibleTransfer A B δ ∧ y = transferObjective M A B δ} :=
  rfl

/-- Nonnegativity of `optimalTransferCost` under nonnegative cost functions. -/
theorem optimalTransferCost_nonneg {N : ℕ} (M : NetworkCostModel N) (hM : M.IsNonneg)
    (A B : Fin N → ℕ) : 0 ≤ optimalTransferCost M A B := by
  refine le_csInf ⟨transferObjective M A B 0, 0, isFeasibleTransfer_zero A B, rfl⟩ ?_
  rintro y ⟨δ, _, rfl⟩
  exact transferObjective_nonneg M hM A B δ

/-- Any feasible transfer matrix upper-bounds `optimalTransferCost` when costs are nonnegative. -/
theorem optimalTransferCost_le {N : ℕ} (M : NetworkCostModel N) (hM : M.IsNonneg)
    {A B : Fin N → ℕ} {δ : Fin N → Fin N → ℝ} (hδ : IsFeasibleTransfer A B δ) :
    optimalTransferCost M A B ≤ transferObjective M A B δ := by
  refine csInf_le ⟨0, ?_⟩ ⟨δ, hδ, rfl⟩
  rintro y ⟨δ', _, rfl⟩
  exact transferObjective_nonneg M hM A B δ'

private def transferUpperBound {N : ℕ} (A B : Fin N → ℕ) (n m : Fin N) : ℝ :=
  if n = m then 0 else min (max 0 ((B n : ℝ) - A n)) (max 0 ((A m : ℝ) - B m))

private theorem feasibleTransfer_eq_pi {N : ℕ} (A B : Fin N → ℕ) :
    {δ : Fin N → Fin N → ℝ | IsFeasibleTransfer A B δ} =
      Set.univ.pi fun n ↦ Set.univ.pi fun m ↦ Set.Icc 0 (transferUpperBound A B n m) := by
  ext δ
  simp only [Set.mem_ofPred_eq, isFeasibleTransfer_def, Set.mem_univ_pi, Set.mem_Icc,
    transferUpperBound]
  constructor
  · rintro ⟨hdiag, hoff⟩ n m
    by_cases hnm : n = m
    · subst hnm
      simp [hdiag n]
    · simp only [hnm, ↓reduceIte]
      exact hoff n m hnm
  · intro h
    refine ⟨fun n ↦ ?_, fun n m hnm ↦ ?_⟩
    · have hn := h n n
      simp only [↓reduceIte] at hn
      exact le_antisymm hn.2 hn.1
    · have hnm' := h n m
      simp only [hnm, ↓reduceIte] at hnm'
      exact hnm'

private theorem isCompact_feasibleTransfer {N : ℕ} (A B : Fin N → ℕ) :
    IsCompact {δ : Fin N → Fin N → ℝ | IsFeasibleTransfer A B δ} := by
  rw [feasibleTransfer_eq_pi]
  exact isCompact_univ_pi fun n ↦ isCompact_univ_pi fun m ↦ isCompact_Icc

private theorem continuous_transferObjective {N : ℕ} (M : NetworkCostModel N)
    (hV : ∀ n, Continuous (M.fV n)) (hT : ∀ n m, Continuous (M.fT n m))
    (A B : Fin N → ℕ) :
    Continuous (transferObjective M A B) := by
  have hcoord : ∀ n m : Fin N, Continuous fun δ : Fin N → Fin N → ℝ ↦ δ n m :=
    fun n m ↦ (continuous_apply m).comp (continuous_apply n)
  have hT_cont : Continuous (transferCost M) :=
    continuous_finsetSum _ fun n _ ↦
      continuous_finsetSum _ fun m _ ↦ (hT n m).comp (hcoord n m)
  have hV_cont : Continuous (violationCost M A B) :=
    continuous_finsetSum _ fun n _ ↦
      (hV n).comp (continuous_const.sub (continuous_finsetSum _ fun m _ ↦ hcoord n m))
  exact hT_cont.add hV_cont

/-- When violation and transfer cost functions are continuous, the offline job-transfer
minimization problem attains its minimum on the feasible transfer set. -/
theorem exists_isMinOn_transferObjective {N : ℕ} (M : NetworkCostModel N)
    (hV : ∀ n, Continuous (M.fV n)) (hT : ∀ n m, Continuous (M.fT n m))
    (A B : Fin N → ℕ) :
    ∃ δ, IsFeasibleTransfer A B δ ∧
      IsMinOn (transferObjective M A B) {δ' | IsFeasibleTransfer A B δ'} δ :=
  (isCompact_feasibleTransfer A B).exists_isMinOn
    ⟨0, isFeasibleTransfer_zero A B⟩
    (continuous_transferObjective M hV hT A B).continuousOn

/-- If `δ` minimizes `transferObjective M A B` over feasible transfers, then `optimalTransferCost`
equals `transferObjective M A B δ`. -/
theorem optimalTransferCost_eq_of_isMinOn {N : ℕ} (M : NetworkCostModel N)
    {A B : Fin N → ℕ} {δ : Fin N → Fin N → ℝ} (hδ : IsFeasibleTransfer A B δ)
    (hmin : IsMinOn (transferObjective M A B) {δ' | IsFeasibleTransfer A B δ'} δ) :
    optimalTransferCost M A B = transferObjective M A B δ := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨transferObjective M A B δ, ?_⟩ ⟨δ, hδ, rfl⟩
    rintro y ⟨δ', hδ', rfl⟩
    exact hmin hδ'
  · refine le_csInf ⟨transferObjective M A B δ, δ, hδ, rfl⟩ ?_
    rintro y ⟨δ', hδ', rfl⟩
    exact hmin hδ'

/-- When violation and transfer cost functions are continuous, there exists a feasible transfer
matrix attaining `optimalTransferCost M A B`. -/
theorem exists_optimalTransferCost_eq {N : ℕ} (M : NetworkCostModel N)
    (hV : ∀ n, Continuous (M.fV n)) (hT : ∀ n m, Continuous (M.fT n m))
    (A B : Fin N → ℕ) :
    ∃ δ, IsFeasibleTransfer A B δ ∧
      optimalTransferCost M A B = transferObjective M A B δ := by
  obtain ⟨δ, hδ, hmin⟩ := exists_isMinOn_transferObjective M hV hT A B
  exact ⟨δ, hδ, optimalTransferCost_eq_of_isMinOn M hδ hmin⟩

/-! ### Reservation cost and combined violation-plus-transfer cost -/

/-- Per-slot reservation cost `C(A) = ∑ n, fR n (A n)` for reservation vector `A`. -/
def reservationCost {N : ℕ} (M : NetworkCostModel N) (A : Fin N → ℕ) : ℝ :=
  ∑ n : Fin N, M.fR n (A n)

/-- Unfolding characterization of `reservationCost`. -/
theorem reservationCost_def {N : ℕ} (M : NetworkCostModel N) (A : Fin N → ℕ) :
    reservationCost M A = ∑ n : Fin N, M.fR n (A n) :=
  rfl

/-- Nonnegativity of `reservationCost` under nonnegative cost functions. -/
theorem reservationCost_nonneg {N : ℕ} (M : NetworkCostModel N) (hM : M.IsNonneg)
    (A : Fin N → ℕ) : 0 ≤ reservationCost M A :=
  Finset.sum_nonneg fun n _ ↦ hM.fR_nonneg n (A n)

/-- Combined violation and transfer cost `C_0(A, B)` given by the optimal value of the offline
job-transfer minimization problem. -/
noncomputable def combinedCost {N : ℕ} (M : NetworkCostModel N) (A B : Fin N → ℕ) : ℝ :=
  optimalTransferCost M A B

/-- Unfolding characterization of `combinedCost`. -/
theorem combinedCost_def {N : ℕ} (M : NetworkCostModel N) (A B : Fin N → ℕ) :
    combinedCost M A B = optimalTransferCost M A B :=
  rfl

/-- Nonnegativity of `combinedCost` under nonnegative cost functions. -/
theorem combinedCost_nonneg {N : ℕ} (M : NetworkCostModel N) (hM : M.IsNonneg)
    (A B : Fin N → ℕ) : 0 ≤ combinedCost M A B :=
  optimalTransferCost_nonneg M hM A B

/-- Upper bound on `combinedCost` obtained by choosing zero job transfers. -/
theorem combinedCost_le_zero_transfer {N : ℕ} (M : NetworkCostModel N) (hM : M.IsNonneg)
    (A B : Fin N → ℕ) : combinedCost M A B ≤ transferObjective M A B 0 :=
  optimalTransferCost_le M hM (isFeasibleTransfer_zero A B)

/-- When link transfer costs vanish at zero, `combinedCost M A B` is bounded above by the
zero-transfer violation cost. -/
theorem combinedCost_le_violationCost_zero {N : ℕ} (M : NetworkCostModel N) (hM : M.IsNonneg)
    (hT0 : ∀ n m, M.fT n m 0 = 0) (A B : Fin N → ℕ) :
    combinedCost M A B ≤ violationCost M A B 0 := by
  have h := combinedCost_le_zero_transfer M hM A B
  rwa [transferObjective, transferCost_zero_eq_zero M hT0, zero_add] at h

/-! ### General online constraint, hindsight feasible sets, and static regret -/

/-- Long-term time-averaged constraint `(1 / T) * ∑ t < T, C₀ (seqA t) (B t) ≤ v` over horizon
`T`. -/
def SatisfiesTimeAvgConstraint {A : Type*} (C₀ : A → A → ℝ) (seqA B : ℕ → A)
    (v : ℝ) (T : ℕ) : Prop :=
  (∑ t ∈ Finset.range T, C₀ (seqA t) (B t)) / (T : ℝ) ≤ v

/-- Unfolding characterization of `SatisfiesTimeAvgConstraint`. -/
theorem satisfiesTimeAvgConstraint_def {A : Type*} (C₀ : A → A → ℝ) (seqA B : ℕ → A)
    (v : ℝ) (T : ℕ) :
    SatisfiesTimeAvgConstraint C₀ seqA B v T ↔
      (∑ t ∈ Finset.range T, C₀ (seqA t) (B t)) / (T : ℝ) ≤ v :=
  Iff.rfl

/-- For positive horizons `T > 0`, `SatisfiesTimeAvgConstraint` is equivalent to the cumulative
bound `∑ t < T, C₀ (seqA t) (B t) ≤ v * T`. -/
theorem satisfiesTimeAvgConstraint_iff_sum_le {A : Type*} (C₀ : A → A → ℝ) (seqA B : ℕ → A)
    (v : ℝ) {T : ℕ} (hT : 0 < T) :
    SatisfiesTimeAvgConstraint C₀ seqA B v T ↔
      ∑ t ∈ Finset.range T, C₀ (seqA t) (B t) ≤ v * (T : ℝ) :=
  div_le_iff₀ (Nat.cast_pos.2 hT)

/-- Hindsight feasible set `G_t` of static actions `a` whose cumulative constraint cost over
every prefix `1 ≤ s ≤ t` is at most `v * s`. -/
noncomputable def hindsightFeasibleSet {A : Type*} [Fintype A] (C₀ : A → A → ℝ) (B : ℕ → A)
    (v : ℝ) (t : ℕ) : Finset A :=
  @Finset.filter A (fun a ↦ ∀ s ∈ Finset.Icc 1 t, ∑ r ∈ Finset.range s, C₀ a (B r) ≤ v * (s : ℝ))
    (Classical.decPred _) Finset.univ

/-- Membership characterization for `hindsightFeasibleSet`. -/
@[simp]
theorem mem_hindsightFeasibleSet_iff {A : Type*} [Fintype A] (C₀ : A → A → ℝ)
    (B : ℕ → A) (v : ℝ) (t : ℕ) (a : A) :
    a ∈ hindsightFeasibleSet C₀ B v t ↔
      ∀ s ∈ Finset.Icc 1 t, ∑ r ∈ Finset.range s, C₀ a (B r) ≤ v * (s : ℝ) := by
  simp [hindsightFeasibleSet]

/-- At horizon `0`, every action is in `hindsightFeasibleSet`. -/
@[simp]
theorem hindsightFeasibleSet_zero {A : Type*} [Fintype A] (C₀ : A → A → ℝ)
    (B : ℕ → A) (v : ℝ) :
    hindsightFeasibleSet C₀ B v 0 = Finset.univ := by
  ext a
  simp

/-- The hindsight feasible sets `hindsightFeasibleSet C₀ B v t` are antitone in the horizon
`t`. -/
theorem hindsightFeasibleSet_antitone {A : Type*} [Fintype A] (C₀ : A → A → ℝ)
    (B : ℕ → A) (v : ℝ) :
    Antitone (hindsightFeasibleSet C₀ B v) := by
  intro t₁ t₂ ht a ha
  rw [mem_hindsightFeasibleSet_iff] at ha ⊢
  intro s hs
  exact ha s (Finset.Icc_subset_Icc_right ht hs)

/-- Any element of `hindsightFeasibleSet C₀ B v T` satisfies the time-averaged constraint over
horizon `T ≥ 1` as a constant sequence. -/
theorem satisfiesTimeAvgConstraint_const_of_mem_hindsightFeasibleSet {A : Type*} [Fintype A]
    (C₀ : A → A → ℝ) (B : ℕ → A) (v : ℝ) {T : ℕ} (hT : 1 ≤ T) {a : A}
    (ha : a ∈ hindsightFeasibleSet C₀ B v T) :
    SatisfiesTimeAvgConstraint C₀ (fun _ ↦ a) B v T := by
  rw [satisfiesTimeAvgConstraint_iff_sum_le C₀ (fun _ ↦ a) B v hT]
  exact (mem_hindsightFeasibleSet_iff C₀ B v T a).1 ha T (Finset.mem_Icc.2 ⟨hT, le_rfl⟩)

/-- Strict hindsight feasible set of static actions `a` whose cumulative constraint cost over
every prefix `1 ≤ s ≤ t` is at most `v`. -/
noncomputable def strictHindsightFeasibleSet {A : Type*} [Fintype A] (C₀ : A → A → ℝ)
    (B : ℕ → A) (v : ℝ) (t : ℕ) : Finset A :=
  @Finset.filter A (fun a ↦ ∀ s ∈ Finset.Icc 1 t, ∑ r ∈ Finset.range s, C₀ a (B r) ≤ v)
    (Classical.decPred _) Finset.univ

/-- Membership characterization for `strictHindsightFeasibleSet`. -/
@[simp]
theorem mem_strictHindsightFeasibleSet_iff {A : Type*} [Fintype A] (C₀ : A → A → ℝ)
    (B : ℕ → A) (v : ℝ) (t : ℕ) (a : A) :
    a ∈ strictHindsightFeasibleSet C₀ B v t ↔
      ∀ s ∈ Finset.Icc 1 t, ∑ r ∈ Finset.range s, C₀ a (B r) ≤ v := by
  simp [strictHindsightFeasibleSet]

/-- At horizon `0`, every action is in `strictHindsightFeasibleSet`. -/
@[simp]
theorem strictHindsightFeasibleSet_zero {A : Type*} [Fintype A] (C₀ : A → A → ℝ)
    (B : ℕ → A) (v : ℝ) :
    strictHindsightFeasibleSet C₀ B v 0 = Finset.univ := by
  ext a
  simp

/-- The strict hindsight feasible sets `strictHindsightFeasibleSet C₀ B v t` are antitone in the
horizon `t`. -/
theorem strictHindsightFeasibleSet_antitone {A : Type*} [Fintype A] (C₀ : A → A → ℝ)
    (B : ℕ → A) (v : ℝ) :
    Antitone (strictHindsightFeasibleSet C₀ B v) := by
  intro t₁ t₂ ht a ha
  rw [mem_strictHindsightFeasibleSet_iff] at ha ⊢
  intro s hs
  exact ha s (Finset.Icc_subset_Icc_right ht hs)

/-- When `C₀` is nonnegative, `strictHindsightFeasibleSet C₀ B v t` is a subset of
`hindsightFeasibleSet C₀ B v t`. -/
theorem strictHindsightFeasibleSet_subset_hindsightFeasibleSet {A : Type*} [Fintype A]
    (C₀ : A → A → ℝ) (hC₀ : ∀ a b, 0 ≤ C₀ a b) (B : ℕ → A) (v : ℝ) (t : ℕ) :
    strictHindsightFeasibleSet C₀ B v t ⊆ hindsightFeasibleSet C₀ B v t := by
  intro a ha
  rw [mem_strictHindsightFeasibleSet_iff] at ha
  rw [mem_hindsightFeasibleSet_iff]
  intro s hs
  have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
  have hsum_nonneg : 0 ≤ ∑ r ∈ Finset.range s, C₀ a (B r) :=
    Finset.sum_nonneg fun r _ ↦ hC₀ a (B r)
  have hsum_le : ∑ r ∈ Finset.range s, C₀ a (B r) ≤ v := ha s hs
  have hv : 0 ≤ v := hsum_nonneg.trans hsum_le
  have hs_real : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  exact hsum_le.trans (le_mul_of_one_le_right hv hs_real)

/-- Optimal per-slot static cost `min_{a ∈ G} C a` over a nonempty finite feasible set `G`. -/
def optimalStaticCost {A : Type*} (C : A → ℝ) (G : Finset A) (hG : G.Nonempty) : ℝ :=
  G.inf' hG C

/-- Unfolding characterization of `optimalStaticCost`. -/
theorem optimalStaticCost_def {A : Type*} (C : A → ℝ) (G : Finset A) (hG : G.Nonempty) :
    optimalStaticCost C G hG = G.inf' hG C :=
  rfl

/-- There exists an element in `G` attaining `optimalStaticCost C G hG`. -/
theorem exists_mem_optimalStaticCost_eq {A : Type*} (C : A → ℝ) (G : Finset A)
    (hG : G.Nonempty) :
    ∃ a ∈ G, optimalStaticCost C G hG = C a :=
  Finset.exists_mem_eq_inf' hG C

/-- For every `a ∈ G`, `optimalStaticCost C G hG ≤ C a`. -/
theorem optimalStaticCost_le {A : Type*} (C : A → ℝ) {G : Finset A}
    (hG : G.Nonempty) {a : A} (ha : a ∈ G) :
    optimalStaticCost C G hG ≤ C a :=
  Finset.inf'_le C ha

/-- If `x ≤ C a` for all `a ∈ G`, then `x ≤ optimalStaticCost C G hG`. -/
theorem le_optimalStaticCost {A : Type*} (C : A → ℝ) {G : Finset A}
    (hG : G.Nonempty) {x : ℝ} (hx : ∀ a ∈ G, x ≤ C a) :
    x ≤ optimalStaticCost C G hG :=
  Finset.le_inf' hG C hx

/-- Inclusion of nonempty feasible sets reverses `optimalStaticCost`. -/
theorem optimalStaticCost_le_of_subset {A : Type*} (C : A → ℝ)
    {G₁ G₂ : Finset A} (hG₁ : G₁.Nonempty) (hG₂ : G₂.Nonempty) (hsub : G₁ ⊆ G₂) :
    optimalStaticCost C G₂ hG₂ ≤ optimalStaticCost C G₁ hG₁ := by
  obtain ⟨a, ha, hEq⟩ := exists_mem_optimalStaticCost_eq C G₁ hG₁
  rw [hEq]
  exact optimalStaticCost_le C hG₂ (hsub ha)

/-- Static regret `∑ t < T, (C (seqA t) - C aStar)` of an action sequence `seqA` relative to a
fixed benchmark action `aStar` over horizon `T`. -/
def staticRegret {A : Type*} (C : A → ℝ) (seqA : ℕ → A) (aStar : A) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, (C (seqA t) - C aStar)

/-- Unfolding characterization of `staticRegret`. -/
theorem staticRegret_def {A : Type*} (C : A → ℝ) (seqA : ℕ → A) (aStar : A) (T : ℕ) :
    staticRegret C seqA aStar T = ∑ t ∈ Finset.range T, (C (seqA t) - C aStar) :=
  rfl

/-- Static regret over horizon `0` vanishes. -/
@[simp]
theorem staticRegret_zero {A : Type*} (C : A → ℝ) (seqA : ℕ → A) (aStar : A) :
    staticRegret C seqA aStar 0 = 0 := by
  simp [staticRegret]

/-- One-step recurrence for `staticRegret`. -/
theorem staticRegret_succ {A : Type*} (C : A → ℝ) (seqA : ℕ → A) (aStar : A) (T : ℕ) :
    staticRegret C seqA aStar (T + 1) =
      staticRegret C seqA aStar T + (C (seqA T) - C aStar) := by
  simp [staticRegret, Finset.sum_range_succ]
  ring

/-- Cumulative-sum minus scaled-benchmark expression for `staticRegret`. -/
theorem staticRegret_eq_sum_sub {A : Type*} (C : A → ℝ) (seqA : ℕ → A) (aStar : A) (T : ℕ) :
    staticRegret C seqA aStar T =
      (∑ t ∈ Finset.range T, C (seqA t)) - (T : ℝ) * C aStar := by
  simp [staticRegret, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

end Papers.arxiv_2405_02373

end
