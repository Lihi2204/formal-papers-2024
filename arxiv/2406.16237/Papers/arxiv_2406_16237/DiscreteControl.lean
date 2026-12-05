module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Matheus Cavalheiro, Alexandre José
   Santana, Eduardo Celso Viscovini, "An accessibility condition for discrete-time linear
   systems on Lie groups", arXiv:2406.16237, https://arxiv.org/abs/2406.16237. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Topology.Algebra.Group.Basic

import TauCeti.Geometry.Manifold.RegularValue.Section

/-!
# Discrete-Time Control Systems and Linear Systems on Lie Groups

Formalization of Section 2 of Cavalheiro, Santana, and Viscovini,
*An accessibility condition for discrete-time linear systems on Lie groups* (`arXiv:2406.16237v1`):
general discrete-time control systems on smooth manifolds, trajectories `φ` in positive and
negative integer time, the shift map `Θ`, cocycle and concatenation laws, reachable and
controllable sets `R_k`, `C_k`, `R`, `C`, regular pairs and open regular reachable sets `R̂_k`,
`R̂`, forward/backward accessibility, controllability, control sets, discrete-time linear systems
on Lie groups (Proposition 2.6), and reversed-time systems (Lemma 2.7).

## Main declarations

* `Papers.arxiv_2406_16237.shiftControl`, `Papers.arxiv_2406_16237.forwardTrajectory`,
  `Papers.arxiv_2406_16237.trajectory`: shift map, forward trajectory, and signed-time trajectory
  for invertible transitions.
* `Papers.arxiv_2406_16237.trajectory_add`, `Papers.arxiv_2406_16237.exists_trajectory_concat`:
  cocycle property and trajectory concatenation.
* `Papers.arxiv_2406_16237.reachableSetAt`, `Papers.arxiv_2406_16237.controllableSetAt`,
  `Papers.arxiv_2406_16237.reachableSet`, `Papers.arxiv_2406_16237.controllableSet`,
  `Papers.arxiv_2406_16237.trajFin`, `Papers.arxiv_2406_16237.IsRegularPair`,
  `Papers.arxiv_2406_16237.hatReachableSetAt`, `Papers.arxiv_2406_16237.hatReachableSet`,
  `Papers.arxiv_2406_16237.isOpen_hatReachableSet`: reachable, controllable, and regular
  reachable sets.
* `Papers.arxiv_2406_16237.IsForwardAccessible`, `Papers.arxiv_2406_16237.IsBackwardAccessible`,
  `Papers.arxiv_2406_16237.IsAccessible`, `Papers.arxiv_2406_16237.IsControllable`,
  `Papers.arxiv_2406_16237.HasControlSetProps`, `Papers.arxiv_2406_16237.IsControlSet`:
  accessibility, controllability, and control set predicates.
* `Papers.arxiv_2406_16237.linearStep`, `Papers.arxiv_2406_16237.linearStepPerm`,
  `Papers.arxiv_2406_16237.reversedLinearStep`,
  `Papers.arxiv_2406_16237.trajectory_linearStepPerm`,
  `Papers.arxiv_2406_16237.reachableSetAt_reversedLinearStep_eq_controllableSetAt`:
  discrete-time linear systems on Lie groups, translation property, and reversed-time duality.

## Source correspondence

Compiled `main.tex` (`arXiv:2406.16237v1`):
* Section 2 (eq. (2), cocycle & concatenation): `shiftControl`, `forwardTrajectory`,
  `trajectory`, `trajectory_add`, `exists_trajectory_concat`.
* Section 2, Definition 2.1: `reachableSetAt`, `controllableSetAt`, `reachableSet`,
  `controllableSet`.
* Section 2, Definition 2.2 & openness of `R̂`: `trajFin`, `IsRegularPair`,
  `hatReachableSetAt`, `hatReachableSet`, `isOpen_hatReachableSet`.
* Section 2, Definitions 2.3–2.5: `IsForwardAccessible`, `IsBackwardAccessible`, `IsAccessible`,
  `IsControllable`, `HasControlSetProps`, `IsControlSet`.
* Section 2, eq. (5), Proposition 2.6, eq. (7), Lemma 2.7: `linearStep`, `linearStepPerm`,
  `reversedLinearStep`, `forwardTrajectory_linearStep`, `trajectory_linearStepPerm`,
  `reachableSetAt_reversedLinearStep_eq_controllableSetAt`,
  `controllableSetAt_reversedLinearStep_eq_reachableSetAt`.
-/

@[expose] public section

noncomputable section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2406_16237

section Trajectories

variable {V : Type*} {M : Type*}

/-- The time-`k` shift `Θ_k` on control sequences `ℤ → V`, sending `(u_i)` to `(u_{i+k})`. -/
def shiftControl (k : ℤ) (u : ℤ → V) : ℤ → V :=
  fun i ↦ u (i + k)

/-- Pointwise evaluation of `shiftControl`. -/
@[simp]
theorem shiftControl_apply (k : ℤ) (u : ℤ → V) (i : ℤ) :
    shiftControl k u i = u (i + k) := rfl

/-- Shifting by zero fixes every control sequence. -/
@[simp]
theorem shiftControl_zero (u : ℤ → V) : shiftControl 0 u = u := by
  ext i
  simp

/-- Shifting composes additively. -/
@[simp]
theorem shiftControl_add (k l : ℤ) (u : ℤ → V) :
    shiftControl k (shiftControl l u) = shiftControl (k + l) u := by
  ext i
  simp [add_assoc]

/-- Forward discrete-time trajectory `φ(k, x₀, u) = f_{u_{k-1}} ∘ ... ∘ f_{u_0}(x₀)` for `k : ℕ`. -/
def forwardTrajectory (f : V → M → M) : ℕ → M → (ℤ → V) → M
  | 0, x, _ => x
  | k + 1, x, u => f (u k) (forwardTrajectory f k x u)

@[simp]
theorem forwardTrajectory_zero (f : V → M → M) (x : M) (u : ℤ → V) :
    forwardTrajectory f 0 x u = x := rfl

@[simp]
theorem forwardTrajectory_succ (f : V → M → M) (k : ℕ) (x : M) (u : ℤ → V) :
    forwardTrajectory f (k + 1) x u = f (u k) (forwardTrajectory f k x u) := rfl

/-- Changing `u` outside `[0, k)` does not alter `forwardTrajectory f k x u`. -/
theorem forwardTrajectory_congr (f : V → M → M) {k : ℕ} (x : M) {u v : ℤ → V}
    (h : ∀ j : ℕ, j < k → u j = v j) :
    forwardTrajectory f k x u = forwardTrajectory f k x v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [forwardTrajectory_succ]
    rw [ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

/-- Cocycle property for forward trajectories in `ℕ`. -/
theorem forwardTrajectory_add (f : V → M → M) (k t : ℕ) (x : M) (u : ℤ → V) :
    forwardTrajectory f (k + t) x u =
      forwardTrajectory f k (forwardTrajectory f t x u) (shiftControl t u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, forwardTrajectory_succ, forwardTrajectory_succ, ih, shiftControl_apply]
    have hidx : ((k + t : ℕ) : ℤ) = (k : ℤ) + (t : ℤ) := by push_cast; ring
    rw [hidx]

/-- Backward discrete-time trajectory for invertible transitions `f : V → Equiv.Perm M`,
applying `f_{u_{-m}}^{-1} ∘ ... ∘ f_{u_{-1}}^{-1}`. -/
def backwardTrajectory (f : V → Equiv.Perm M) : ℕ → M → (ℤ → V) → M
  | 0, x, _ => x
  | m + 1, x, u => (f (u (-((m + 1 : ℕ) : ℤ)))).symm (backwardTrajectory f m x u)

@[simp]
theorem backwardTrajectory_zero (f : V → Equiv.Perm M) (x : M) (u : ℤ → V) :
    backwardTrajectory f 0 x u = x := rfl

@[simp]
theorem backwardTrajectory_succ (f : V → Equiv.Perm M) (m : ℕ) (x : M) (u : ℤ → V) :
    backwardTrajectory f (m + 1) x u =
      (f (u (-((m + 1 : ℕ) : ℤ)))).symm (backwardTrajectory f m x u) := rfl

private theorem backwardTrajectory_congr (f : V → Equiv.Perm M) {k : ℕ} (x : M) {u v : ℤ → V}
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ k → u (-((j : ℕ) : ℤ)) = v (-((j : ℕ) : ℤ))) :
    backwardTrajectory f k x u = backwardTrajectory f k x v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [backwardTrajectory_succ]
    rw [ih (fun j hj1 hjk ↦ h j hj1 (Nat.le_succ_of_le hjk)),
      h (k + 1) (Nat.succ_pos k) le_rfl]

/-- Full signed-time solution `φ : ℤ → M → (ℤ → V) → M` for a discrete-time system with
invertible step maps `f : V → Equiv.Perm M`. -/
def trajectory (f : V → Equiv.Perm M) : ℤ → M → (ℤ → V) → M
  | Int.ofNat k, x, u => forwardTrajectory (fun v ↦ (f v : M → M)) k x u
  | Int.negSucc m, x, u => backwardTrajectory f (m + 1) x u

@[simp]
theorem trajectory_ofNat (f : V → Equiv.Perm M) (k : ℕ) (x : M) (u : ℤ → V) :
    trajectory f (k : ℤ) x u = forwardTrajectory (fun v ↦ (f v : M → M)) k x u := rfl

@[simp]
theorem trajectory_zero (f : V → Equiv.Perm M) (x : M) (u : ℤ → V) :
    trajectory f 0 x u = x := rfl

theorem trajectory_one (f : V → Equiv.Perm M) (x : M) (u : ℤ → V) :
    trajectory f 1 x u = f (u 0) x := rfl

theorem trajectory_neg_one (f : V → Equiv.Perm M) (x : M) (u : ℤ → V) :
    trajectory f (-1) x u = (f (u (-1))).symm x := rfl

private theorem trajectory_neg_ofNat (f : V → Equiv.Perm M) (m : ℕ) (x : M) (u : ℤ → V) :
    trajectory f (-(m : ℤ)) x u = backwardTrajectory f m x u := by
  cases m with
  | zero => rfl
  | succ m => rfl

private theorem trajectory_add_one (f : V → Equiv.Perm M) (t : ℤ) (x : M) (u : ℤ → V) :
    trajectory f (1 + t) x u = f (u t) (trajectory f t x u) := by
  cases t with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, show (1 + (n : ℤ) : ℤ) = ((n + 1 : ℕ) : ℤ) by omega,
      trajectory_ofNat, forwardTrajectory_succ, trajectory_ofNat]
  | negSucc m =>
    rcases m with _ | m
    · change trajectory f 0 x u = f (u (-1)) (backwardTrajectory f 1 x u)
      simp
    · rw [show (1 + Int.negSucc (m + 1) : ℤ) = Int.negSucc m by omega]
      simp only [trajectory, backwardTrajectory_succ]
      have hidx : (-((m + 2 : ℕ) : ℤ)) = Int.negSucc (m + 1) := by omega
      rw [hidx, Equiv.apply_symm_apply]

private theorem trajectory_neg_one_add (f : V → Equiv.Perm M) (t : ℤ) (x : M) (u : ℤ → V) :
    trajectory f (-1 + t) x u = (f (u (t - 1))).symm (trajectory f t x u) := by
  have h := trajectory_add_one f (-1 + t) x u
  rw [show (1 + (-1 + t) : ℤ) = t by ring] at h
  calc
    trajectory f (-1 + t) x u
        = (f (u (-1 + t))).symm (f (u (-1 + t)) (trajectory f (-1 + t) x u)) :=
      ((f (u (-1 + t))).symm_apply_apply _).symm
    _ = (f (u (t - 1))).symm (trajectory f t x u) := by
      rw [← h, show (-1 + t : ℤ) = t - 1 by ring]

/-- **Cocycle property** of `φ`: for all `k, t ∈ ℤ`,
`φ(k + t, x, u) = φ(k, φ(t, x, u), Θ_t u) = φ(t, φ(k, x, u), Θ_k u)`. -/
theorem trajectory_add (f : V → Equiv.Perm M) (k t : ℤ) (x : M) (u : ℤ → V) :
    trajectory f (k + t) x u =
      trajectory f k (trajectory f t x u) (shiftControl t u) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show ((k : ℤ) + 1 + t : ℤ) = 1 + ((k : ℤ) + t) by ring, trajectory_add_one, ih,
      show ((k : ℤ) + 1 : ℤ) = 1 + (k : ℤ) by ring, trajectory_add_one, shiftControl_apply]
  | pred k ih =>
    rw [show (-(k : ℤ) - 1 + t : ℤ) = -1 + (-(k : ℤ) + t) by ring,
      trajectory_neg_one_add, ih,
      show (-(k : ℤ) - 1 : ℤ) = -1 + (-(k : ℤ)) by ring,
      trajectory_neg_one_add, shiftControl_apply]
    ring_nf

/-- Commuted form of the cocycle identity `φ(k + t, x, u) = φ(t, φ(k, x, u), Θ_k u)`. -/
theorem trajectory_add_comm (f : V → Equiv.Perm M) (k t : ℤ) (x : M) (u : ℤ → V) :
    trajectory f (k + t) x u =
      trajectory f t (trajectory f k x u) (shiftControl k u) := by
  rw [add_comm, trajectory_add]

/-- Trajectory concatenation: whenever `t * s > 0` in `ℤ`, two control sequences `u, v` taking
values in `U` concatenate into a control sequence `w` in `U` satisfying
`φ(t, φ(s, x, u), v) = φ(t + s, x, w)` for all `x`. -/
theorem exists_trajectory_concat (f : V → Equiv.Perm M) {U : Set V} {t s : ℤ} (hts : 0 < t * s)
    {u v : ℤ → V} (hu : ∀ i, u i ∈ U) (hv : ∀ i, v i ∈ U) :
    ∃ w : ℤ → V, (∀ i, w i ∈ U) ∧ ∀ x : M,
      trajectory f t (trajectory f s x u) v = trajectory f (t + s) x w := by
  rcases mul_pos_iff.mp hts with ⟨ht, hs⟩ | ⟨ht, hs⟩
  · let w : ℤ → V := fun i ↦ if i < s then u i else v (i - s)
    refine ⟨w, fun i ↦ by dsimp [w]; split_ifs; exacts [hu i, hv (i - s)], fun x ↦ ?_⟩
    rw [trajectory_add]
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hs.le
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ht.le
    have h1 : trajectory f (n : ℤ) x w = trajectory f (n : ℤ) x u := by
      simp only [trajectory_ofNat]
      refine forwardTrajectory_congr _ x fun j hj ↦ ?_
      simp [w, Int.ofNat_lt.mpr hj]
    have h2 : trajectory f (m : ℤ) (trajectory f (n : ℤ) x u) (shiftControl (n : ℤ) w) =
        trajectory f (m : ℤ) (trajectory f (n : ℤ) x u) v := by
      simp only [trajectory_ofNat]
      refine forwardTrajectory_congr _ _ fun j _ ↦ ?_
      simp [w, shiftControl]
    rw [h1, h2]
  · let w : ℤ → V := fun i ↦ if s ≤ i then u i else v (i - s)
    refine ⟨w, fun i ↦ by dsimp [w]; split_ifs; exacts [hu i, hv (i - s)], fun x ↦ ?_⟩
    rw [trajectory_add]
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hs.le)
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr ht.le)
    have hsn : s = -(n : ℤ) := by omega
    have htm : t = -(m : ℤ) := by omega
    simp only [hsn, htm, trajectory_neg_ofNat]
    have h1 : backwardTrajectory f n x w = backwardTrajectory f n x u := by
      refine backwardTrajectory_congr f x fun j _ hjn ↦ ?_
      dsimp [w]
      split_ifs with h
      · rfl
      · omega
    have h2 : ∀ y : M, backwardTrajectory f m y (shiftControl (-(n : ℤ)) w) =
        backwardTrajectory f m y v := fun y ↦ by
      refine backwardTrajectory_congr f y fun j hj1 _ ↦ ?_
      simp only [shiftControl_apply]
      dsimp [w]
      split_ifs with h
      · omega
      · rw [hsn]; ring_nf
    rw [h1, h2]

end Trajectories

section ReachableSets

variable {V : Type*} {M : Type*}

/-- The set `R_k(x)` of points reachable from `x` at time `k : ℕ` using controls in `U`. -/
def reachableSetAt (f : V → M → M) (U : Set V) (k : ℕ) (x : M) : Set M :=
  {y | ∃ u : ℤ → V, (∀ i, u i ∈ U) ∧ forwardTrajectory f k x u = y}

theorem mem_reachableSetAt_iff (f : V → M → M) (U : Set V) (k : ℕ) (x y : M) :
    y ∈ reachableSetAt f U k x ↔
      ∃ u : ℤ → V, (∀ i, u i ∈ U) ∧ forwardTrajectory f k x u = y := Iff.rfl

/-- The set `R_{\le k}(x)` of points reachable from `x` in times `t ∈ {0, ..., k}`. -/
def reachableSetLe (f : V → M → M) (U : Set V) (k : ℕ) (x : M) : Set M :=
  ⋃ t ≤ k, reachableSetAt f U t x

theorem mem_reachableSetLe_iff (f : V → M → M) (U : Set V) (k : ℕ) (x y : M) :
    y ∈ reachableSetLe f U k x ↔ ∃ t ≤ k, y ∈ reachableSetAt f U t x := by
  simp [reachableSetLe]

/-- The set `C_k(x)` of points controllable to `x` in time `k : ℕ` using controls in `U`. -/
def controllableSetAt (f : V → M → M) (U : Set V) (k : ℕ) (x : M) : Set M :=
  {y | ∃ u : ℤ → V, (∀ i, u i ∈ U) ∧ forwardTrajectory f k y u = x}

theorem mem_controllableSetAt_iff (f : V → M → M) (U : Set V) (k : ℕ) (x y : M) :
    y ∈ controllableSetAt f U k x ↔
      ∃ u : ℤ → V, (∀ i, u i ∈ U) ∧ forwardTrajectory f k y u = x := Iff.rfl

/-- The reachable set `R(x) = ⋃_{k ≥ 1} R_k(x)` in positive integer time. -/
def reachableSet (f : V → M → M) (U : Set V) (x : M) : Set M :=
  ⋃ (k : ℕ) (_ : 1 ≤ k), reachableSetAt f U k x

theorem mem_reachableSet_iff (f : V → M → M) (U : Set V) (x y : M) :
    y ∈ reachableSet f U x ↔ ∃ k ≥ 1, y ∈ reachableSetAt f U k x := by
  simp [reachableSet]

/-- The controllable set `C(x) = ⋃_{k ≥ 1} C_k(x)` in positive integer time. -/
def controllableSet (f : V → M → M) (U : Set V) (x : M) : Set M :=
  ⋃ (k : ℕ) (_ : 1 ≤ k), controllableSetAt f U k x

theorem mem_controllableSet_iff (f : V → M → M) (U : Set V) (x y : M) :
    y ∈ controllableSet f U x ↔ ∃ k ≥ 1, y ∈ controllableSetAt f U k x := by
  simp [controllableSet]

/-- Reversibility of reachability and controllability over `ℕ`: `y ∈ R_k(x) ↔ x ∈ C_k(y)`. -/
theorem mem_reachableSetAt_iff_mem_controllableSetAt (f : V → M → M) (U : Set V) (k : ℕ)
    (x y : M) : y ∈ reachableSetAt f U k x ↔ x ∈ controllableSetAt f U k y := Iff.rfl

/-- Reversibility of reachable and controllable sets: `y ∈ R(x) ↔ x ∈ C(y)`. -/
theorem mem_reachableSet_iff_mem_controllableSet (f : V → M → M) (U : Set V) (x y : M) :
    y ∈ reachableSet f U x ↔ x ∈ controllableSet f U y := by
  simp only [reachableSet, controllableSet, mem_iUnion,
    mem_reachableSetAt_iff_mem_controllableSetAt]

variable [TopologicalSpace M]

/-- Forward accessibility: `int R(x) ≠ ∅` for every `x ∈ M`. -/
def IsForwardAccessible (f : V → M → M) (U : Set V) : Prop :=
  ∀ x : M, (interior (reachableSet f U x)).Nonempty

/-- Backward accessibility: `int C(x) ≠ ∅` for every `x ∈ M`. -/
def IsBackwardAccessible (f : V → M → M) (U : Set V) : Prop :=
  ∀ x : M, (interior (controllableSet f U x)).Nonempty

/-- Accessibility of a discrete-time control system: forward and backward accessible. -/
def IsAccessible (f : V → M → M) (U : Set V) : Prop :=
  IsForwardAccessible f U ∧ IsBackwardAccessible f U

/-- Global controllability: every `y ∈ M` is reachable from every `x ∈ M` in some positive time. -/
def IsControllable (f : V → M → M) (U : Set V) : Prop :=
  ∀ x y : M, y ∈ reachableSet f U x

/-- Positive forward invariance modulo `D` and density of reachable sets inside `D`
(control-set axioms 1 and 2). -/
def HasControlSetProps (f : V → M → M) (U : Set V) (D : Set M) : Prop :=
  (∀ x ∈ D, ∃ u : ℤ → V, (∀ i, u i ∈ U) ∧ ∀ k ≥ 1, forwardTrajectory f k x u ∈ D) ∧
    (∀ x ∈ D, D ⊆ closure (reachableSet f U x))

/-- A control set is a maximal subset `D ⊆ M` satisfying forward invariance along some trajectory
and approximate controllability `D ⊆ cl(R(x))` for every `x ∈ D`. -/
def IsControlSet (f : V → M → M) (U : Set V) (D : Set M) : Prop :=
  HasControlSetProps f U D ∧ ∀ D', HasControlSetProps f U D' → D ⊆ D' → D' = D

end ReachableSets

section RegularReachability

section TrajFin

variable {V : Type*} {M : Type*}

/-- The finite-horizon trajectory map `G_k(x, ·) : (Fin k → V) → M` sending `(u_0, ..., u_{k-1})`
to `f_{u_{k-1}} ∘ ... ∘ f_{u_0}(x)`. -/
def trajFin (f : V → M → M) : (k : ℕ) → M → (Fin k → V) → M
  | 0, x, _ => x
  | k + 1, x, u => f (u ⟨k, Nat.lt_succ_self k⟩) (trajFin f k x (fun i ↦ u i.castSucc))

@[simp]
theorem trajFin_zero (f : V → M → M) (x : M) (u : Fin 0 → V) :
    trajFin f 0 x u = x := rfl

@[simp]
theorem trajFin_succ (f : V → M → M) (k : ℕ) (x : M) (u : Fin (k + 1) → V) :
    trajFin f (k + 1) x u = f (u (Fin.last k)) (trajFin f k x (fun i ↦ u i.castSucc)) := rfl

/-- `trajFin` agrees with `forwardTrajectory` on any extension of `u : Fin k → V` to `ℤ → V`. -/
theorem trajFin_eq_forwardTrajectory (f : V → M → M) {k : ℕ} (x : M) (u : Fin k → V)
    (u' : ℤ → V) (hu : ∀ i : Fin k, u' i = u i) :
    trajFin f k x u = forwardTrajectory f k x u' := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [trajFin_succ, forwardTrajectory_succ]
    rw [ih (fun i ↦ u i.castSucc) (fun i ↦ hu i.castSucc)]
    have hlast := hu (Fin.last k)
    simp only [Fin.val_last] at hlast
    rw [hlast]

end TrajFin

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Smoothness (`C^1`) of `trajFin f k x` on `(interior U)^k` when `(v, y) ↦ f v y` is `C^1` on an
open neighborhood `Uhat ×ˢ Set.univ` of `interior U ×ˢ Set.univ`. -/
theorem contMDiffOn_trajFin (f : V → M → M) {U Uhat : Set V} (hU : interior U ⊆ Uhat)
    (hf : ContMDiffOn (𝓘(ℝ, V).prod I) I 1 (fun p : V × M ↦ f p.1 p.2) (Uhat ×ˢ Set.univ))
    (k : ℕ) (x : M) :
    ContMDiffOn 𝓘(ℝ, Fin k → V) I 1 (trajFin f k x)
      (Set.pi Set.univ fun _ : Fin k ↦ interior U) := by
  induction k with
  | zero =>
    intro u _
    exact contMDiffWithinAt_const
  | succ k ih =>
    let p : (Fin (k + 1) → V) → V × M :=
      fun u ↦ (u (Fin.last k), trajFin f k x (fun i ↦ u i.castSucc))
    have hproj1 : ContMDiff 𝓘(ℝ, Fin (k + 1) → V) 𝓘(ℝ, V) 1
        (fun u : Fin (k + 1) → V ↦ u (Fin.last k)) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ V)
        (Fin.last k)).contDiff.contMDiff
    have hcast : ContMDiff 𝓘(ℝ, Fin (k + 1) → V) 𝓘(ℝ, Fin k → V) 1
        (fun u : Fin (k + 1) → V ↦ fun i : Fin k ↦ u i.castSucc) :=
      (ContinuousLinearMap.pi fun i : Fin k ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ V)
          i.castSucc).contDiff.contMDiff
    have hmaps1 : Set.MapsTo (fun u : Fin (k + 1) → V ↦ fun i : Fin k ↦ u i.castSucc)
        (Set.pi Set.univ fun _ ↦ interior U) (Set.pi Set.univ fun _ ↦ interior U) :=
      fun u hu i _ ↦ hu i.castSucc (Set.mem_univ _)
    have hp_smooth : ContMDiffOn 𝓘(ℝ, Fin (k + 1) → V) (𝓘(ℝ, V).prod I) 1 p
        (Set.pi Set.univ fun _ ↦ interior U) := by
      refine hproj1.contMDiffOn.prodMk ?_
      exact ih.comp hcast.contMDiffOn hmaps1
    have hmaps2 : Set.MapsTo p (Set.pi Set.univ fun _ ↦ interior U) (Uhat ×ˢ Set.univ) :=
      fun u hu ↦ ⟨hU (hu (Fin.last k) (Set.mem_univ _)), Set.mem_univ _⟩
    exact (hf.comp hp_smooth hmaps2).congr fun u _ ↦ rfl

/-- A pair `(x, u)` with `u ∈ (interior U)^k` (`k ≥ 1`) is regular if the differential
`∂(G_k(x, ·))/∂u` at `u` is surjective onto `T_{G_k(x, u)} M`. -/
def IsRegularPair (f : V → M → M) (U : Set V) (k : ℕ) (x : M) (u : Fin k → V) : Prop :=
  1 ≤ k ∧ (∀ i : Fin k, u i ∈ interior U) ∧
    Function.Surjective (mfderiv 𝓘(ℝ, Fin k → V) I (trajFin f k x) u)

/-- In finite dimensions, surjectivity of the differential coincides with `rank = dim M`. -/
theorem isRegularPair_iff_finrank_range [FiniteDimensional ℝ E]
    (f : V → M → M) (U : Set V) (k : ℕ) (x : M) (u : Fin k → V) :
    IsRegularPair I f U k x u ↔
      1 ≤ k ∧ (∀ i : Fin k, u i ∈ interior U) ∧
        Module.finrank ℝ (LinearMap.range
          (mfderiv 𝓘(ℝ, Fin k → V) I (trajFin f k x) u).toLinearMap) =
          Module.finrank ℝ E := by
  simp only [IsRegularPair]
  constructor
  · rintro ⟨hk, hu, hsurj⟩
    refine ⟨hk, hu, ?_⟩
    have htop : LinearMap.range (mfderiv 𝓘(ℝ, Fin k → V) I (trajFin f k x) u).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    rw [htop, finrank_top]
    rfl
  · rintro ⟨hk, hu, hrank⟩
    refine ⟨hk, hu, ?_⟩
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrank)

/-- The regular reachable set `R̂_k(x)` at time `k : ℕ`. -/
def hatReachableSetAt (f : V → M → M) (U : Set V) (k : ℕ) (x : M) : Set M :=
  {y | ∃ u : Fin k → V, IsRegularPair I f U k x u ∧ trajFin f k x u = y}

/-- The regular reachable set `R̂(x) = ⋃_{k ≥ 1} R̂_k(x)`. -/
def hatReachableSet (f : V → M → M) (U : Set V) (x : M) : Set M :=
  ⋃ (k : ℕ) (_ : 1 ≤ k), hatReachableSetAt I f U k x

/-- Every regular reachable point lies in the reachable set (`R̂_k(x) ⊆ R_k(x)`). -/
theorem hatReachableSetAt_subset_reachableSetAt (f : V → M → M) (U : Set V) (k : ℕ) (x : M) :
    hatReachableSetAt I f U k x ⊆ reachableSetAt f U k x := by
  rintro y ⟨u, ⟨hk, hu, _⟩, rfl⟩
  have hkpos : 0 < k := hk
  let u₀ : V := u ⟨0, hkpos⟩
  let u' : ℤ → V := fun i ↦ if h : 0 ≤ i ∧ i < k then u ⟨i.toNat, by omega⟩ else u₀
  refine ⟨u', fun i ↦ ?_, ?_⟩
  · dsimp [u']
    split_ifs
    · exact interior_subset (hu _)
    · exact interior_subset (hu _)
  · symm
    refine trajFin_eq_forwardTrajectory f x u u' fun i ↦ ?_
    dsimp [u']
    split_ifs with h
    · simp
    · exfalso
      exact h ⟨Int.natCast_nonneg i, Int.ofNat_lt.mpr i.isLt⟩

/-- Every regular reachable point lies in the reachable set (`R̂(x) ⊆ R(x)`). -/
theorem hatReachableSet_subset_reachableSet (f : V → M → M) (U : Set V) (x : M) :
    hatReachableSet I f U x ⊆ reachableSet f U x :=
  Set.iUnion₂_mono fun k _ ↦ hatReachableSetAt_subset_reachableSetAt I f U k x

/-- Each time-`k` regular reachable set `R̂_k(x)` is open in `M`. -/
theorem isOpen_hatReachableSetAt [FiniteDimensional ℝ E] [IsManifold I 1 M]
    (f : V → M → M) {U Uhat : Set V} (hU : interior U ⊆ Uhat)
    (hf : ContMDiffOn (𝓘(ℝ, V).prod I) I 1 (fun p : V × M ↦ f p.1 p.2) (Uhat ×ˢ Set.univ))
    (k : ℕ) (x : M) :
    IsOpen (hatReachableSetAt I f U k x) := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨u₀, ⟨hk, hu₀, hsurj⟩, rfl⟩
  let D : Set (Fin k → V) := Set.pi Set.univ fun _ ↦ interior U
  have hD_open : IsOpen D := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_interior
  have hu₀D : u₀ ∈ D := fun i _ ↦ hu₀ i
  have hsmooth : ContMDiffOn 𝓘(ℝ, Fin k → V) I 1 (trajFin f k x) D :=
    contMDiffOn_trajFin I f hU hf k x
  have hreg : TauCeti.IsRegularPoint 𝓘(ℝ, Fin k → V) I (trajFin f k x) u₀ :=
    (TauCeti.isRegularPoint_iff).mpr hsurj
  obtain ⟨t, ht_open, hyt, s, hsy, hs_smooth, hsect⟩ :=
    hreg.exists_contMDiffOn_section hsmooth hD_open hu₀D le_rfl
  let t' : Set M := t ∩ s ⁻¹' D
  have ht'_open : IsOpen t' := hs_smooth.continuousOn.isOpen_inter_preimage ht_open hD_open
  refine ⟨t', ?_, ht'_open, ⟨hyt, by simpa [hsy] using hu₀D⟩⟩
  intro z hz
  have hzs : s z ∈ D := hz.2
  have hcomp_ev : (trajFin f k x ∘ s) =ᶠ[𝓝 z] id := by
    filter_upwards [ht'_open.mem_nhds hz] with w hw
    exact hsect w hw.1
  have hs_diff : MDifferentiableAt I 𝓘(ℝ, Fin k → V) s z :=
    (hs_smooth.contMDiffAt (ht_open.mem_nhds hz.1)).mdifferentiableAt one_ne_zero
  have hG_diff : MDifferentiableAt 𝓘(ℝ, Fin k → V) I (trajFin f k x) (s z) :=
    (hsmooth.contMDiffAt (hD_open.mem_nhds hzs)).mdifferentiableAt one_ne_zero
  have hcomp_mf : (mfderiv 𝓘(ℝ, Fin k → V) I (trajFin f k x) (s z)).comp
      (mfderiv I 𝓘(ℝ, Fin k → V) s z) =
      (tangentSpaceCast I (id z) ((trajFin f k x ∘ s) z) :
        TangentSpace I (id z) →L[ℝ] TangentSpace I ((trajFin f k x ∘ s) z)).comp
        (ContinuousLinearMap.id ℝ (TangentSpace I z)) := by
    rw [← mfderiv_comp z hG_diff hs_diff, hcomp_ev.mfderiv_eq, mfderiv_id]
  have hsurj_comp : Function.Surjective
      ((mfderiv 𝓘(ℝ, Fin k → V) I (trajFin f k x) (s z)).comp
        (mfderiv I 𝓘(ℝ, Fin k → V) s z)) := by
    rw [hcomp_mf]
    exact (tangentSpaceCast I (id z) ((trajFin f k x ∘ s) z)).surjective.comp
      Function.surjective_id
  have hsurj_z : Function.Surjective (mfderiv 𝓘(ℝ, Fin k → V) I (trajFin f k x) (s z)) := by
    intro v
    obtain ⟨w, hw⟩ := hsurj_comp v
    exact ⟨mfderiv I 𝓘(ℝ, Fin k → V) s z w, hw⟩
  exact ⟨s z, ⟨hk, fun i ↦ hzs i (Set.mem_univ i), hsurj_z⟩, hsect z hz.1⟩

/-- The regular reachable set `R̂(x)` is open in `M`. -/
theorem isOpen_hatReachableSet [FiniteDimensional ℝ E] [IsManifold I 1 M]
    (f : V → M → M) {U Uhat : Set V} (hU : interior U ⊆ Uhat)
    (hf : ContMDiffOn (𝓘(ℝ, V).prod I) I 1 (fun p : V × M ↦ f p.1 p.2) (Uhat ×ˢ Set.univ))
    (x : M) :
    IsOpen (hatReachableSet I f U x) :=
  isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ isOpen_hatReachableSetAt I f hU hf k x

end RegularReachability

section LinearSystems

variable {V : Type*} {G : Type*} [Group G]

/-- Discrete-time linear system step map `f_u(g) = F(u) * ψ(g)` on a group `G`, where
`F(u) = f_u(1)` and `ψ = f_0` is a group automorphism. -/
def linearStep (F : V → G) (ψ : G ≃* G) (u : V) (g : G) : G :=
  F u * ψ g

@[simp]
theorem linearStep_apply (F : V → G) (ψ : G ≃* G) (u : V) (g : G) :
    linearStep F ψ u g = F u * ψ g := rfl

theorem linearStep_one (F : V → G) (ψ : G ≃* G) (u : V) :
    linearStep F ψ u 1 = F u := by
  simp [linearStep]

/-- At `u = 0` when `F 0 = 1`, `linearStep F ψ 0` is the automorphism `ψ`. -/
theorem linearStep_zero [Zero V] {F : V → G} (hF0 : F 0 = 1) (ψ : G ≃* G) (g : G) :
    linearStep F ψ 0 g = ψ g := by
  simp [linearStep, hF0]

/-- Each step map `f_u` of a discrete-time linear system as an invertible permutation of `G`,
with inverse `f_u⁻¹(g) = ψ⁻¹(F(u)⁻¹ * g)`. -/
def linearStepPerm (F : V → G) (ψ : G ≃* G) (u : V) : Equiv.Perm G where
  toFun g := F u * ψ g
  invFun g := ψ.symm ((F u)⁻¹ * g)
  left_inv g := by simp
  right_inv g := by simp

@[simp]
theorem linearStepPerm_apply (F : V → G) (ψ : G ≃* G) (u : V) (g : G) :
    linearStepPerm F ψ u g = F u * ψ g := rfl

@[simp]
theorem linearStepPerm_symm_apply (F : V → G) (ψ : G ≃* G) (u : V) (g : G) :
    (linearStepPerm F ψ u).symm g = ψ.symm ((F u)⁻¹ * g) := rfl

theorem coe_linearStepPerm (F : V → G) (ψ : G ≃* G) :
    (fun u g ↦ (linearStepPerm F ψ u : G → G) g) = linearStep F ψ := rfl

/-- The reversed-time linear system `f̂_u(g) = f_u⁻¹(1) * ψ⁻¹(g) = ψ⁻¹(F(u)⁻¹) * ψ⁻¹(g)`. -/
def reversedLinearStep (F : V → G) (ψ : G ≃* G) : V → G → G :=
  linearStep (fun u ↦ ψ.symm (F u)⁻¹) ψ.symm

@[simp]
theorem reversedLinearStep_eq_symm (F : V → G) (ψ : G ≃* G) (u : V) (g : G) :
    reversedLinearStep F ψ u g = (linearStepPerm F ψ u).symm g := by
  simp [reversedLinearStep, linearStep, linearStepPerm, map_mul]

/-- Forward translation property for `k : ℕ`: `φ(k, g, u) = φ(k, 1, u) * ψ^[k](g)`. -/
theorem forwardTrajectory_linearStep (F : V → G) (ψ : G ≃* G) (k : ℕ) (g : G) (u : ℤ → V) :
    forwardTrajectory (linearStep F ψ) k g u =
      forwardTrajectory (linearStep F ψ) k 1 u * (ψ^[k] g) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [forwardTrajectory_succ, linearStep_apply, ih, map_mul, Function.iterate_succ_apply']
    rw [mul_assoc]

/-- Signed-time translation property for all `k : ℤ`:
`φ(k, g, u) = φ(k, 1, u) * ((ψ : MulAut G) ^ k) g`. -/
theorem trajectory_linearStepPerm (F : V → G) (ψ : G ≃* G) (k : ℤ) (g : G) (u : ℤ → V) :
    trajectory (linearStepPerm F ψ) k g u =
      trajectory (linearStepPerm F ψ) k 1 u * ((((ψ : MulAut G) ^ k)) g) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1 : ℤ) = 1 + k by ring, trajectory_add_one, trajectory_add_one, ih]
    simp only [linearStepPerm_apply, map_mul, mul_assoc, zpow_add, zpow_one, MulAut.mul_apply]
  | pred k ih =>
    rw [show (-(k : ℤ) - 1 : ℤ) = -1 + (-(k : ℤ)) by ring,
      trajectory_neg_one_add, trajectory_neg_one_add, ih]
    have hinv : ((ψ : MulAut G) ^ (-1 : ℤ)) = ψ.symm := by
      rw [zpow_neg_one]
      rfl
    simp [linearStepPerm_symm_apply, map_mul, zpow_add, hinv, mul_assoc]

/-- Forward trajectory of `f` equals reversed-index backward step in `reversedLinearStep`:
`y = φ_f(k, x, u) ↔ x = φ_{f̂}(k, y, v)` with `v_j = u_{k - 1 - j}`. -/
private theorem forwardTrajectory_linearStep_iff_reversed (F : V → G) (ψ : G ≃* G)
    (k : ℕ) (x y : G) (u v : ℤ → V) (huv : ∀ j < k, v j = u ((k - 1 - j : ℕ) : ℤ)) :
    forwardTrajectory (linearStep F ψ) k x u = y ↔
      forwardTrajectory (reversedLinearStep F ψ) k y v = x := by
  induction k generalizing x y u v with
  | zero => simp [eq_comm]
  | succ k ih =>
    have hrev_last :
        forwardTrajectory (reversedLinearStep F ψ) (k + 1) y v =
          (linearStepPerm F ψ (u 0)).symm
            (forwardTrajectory (reversedLinearStep F ψ) k y v) := by
      rw [forwardTrajectory_succ, reversedLinearStep_eq_symm, huv k (Nat.lt_succ_self k)]
      simp
    have ih' := ih (linearStep F ψ (u 0) x) y (shiftControl 1 u) v fun j hj ↦ by
      rw [huv j (Nat.lt_succ_of_lt hj), shiftControl_apply]
      have hidx : ((k + 1 - 1 - j : ℕ) : ℤ) = ((k - 1 - j : ℕ) : ℤ) + 1 := by omega
      rw [hidx]
    have hshift : forwardTrajectory (linearStep F ψ) (k + 1) x u =
        forwardTrajectory (linearStep F ψ) k (linearStep F ψ (u 0) x) (shiftControl 1 u) := by
      simpa using forwardTrajectory_add (linearStep F ψ) k 1 x u
    rw [hshift, hrev_last, ih']
    constructor
    · intro h
      rw [h]
      exact (linearStepPerm F ψ (u 0)).left_inv x
    · intro h
      have h' := congrArg (linearStepPerm F ψ (u 0)) h
      simpa [linearStepPerm_apply] using h'

/-- For invertible step maps on a discrete-time linear system, reachability of `y` from `x` in
time `k` coincides with reachability of `x` from `y` in time `k` for `reversedLinearStep`. -/
theorem mem_reachableSetAt_reversedLinearStep_iff (F : V → G) (ψ : G ≃* G) {U : Set V}
    (hUne : U.Nonempty) (k : ℕ) (x y : G) :
    y ∈ reachableSetAt (reversedLinearStep F ψ) U k x ↔
      x ∈ reachableSetAt (linearStep F ψ) U k y := by
  obtain ⟨u₀, hu₀⟩ := hUne
  constructor
  · rintro ⟨v, hvU, hvy⟩
    let u : ℤ → V := fun i ↦ if h : 0 ≤ i ∧ i < k then v ((k - 1 - i.toNat : ℕ) : ℤ) else u₀
    refine ⟨u, fun i ↦ by dsimp [u]; split_ifs; exacts [hvU _, hu₀], ?_⟩
    refine (forwardTrajectory_linearStep_iff_reversed F ψ k y x u v fun j hj ↦ ?_).mpr hvy
    dsimp [u]
    split_ifs with h
    · exact congrArg v (by omega)
    · exfalso; omega
  · rintro ⟨u, huU, hux⟩
    let v : ℤ → V := fun i ↦ if h : 0 ≤ i ∧ i < k then u ((k - 1 - i.toNat : ℕ) : ℤ) else u₀
    refine ⟨v, fun i ↦ by dsimp [v]; split_ifs; exacts [huU _, hu₀], ?_⟩
    refine (forwardTrajectory_linearStep_iff_reversed F ψ k y x u v fun j hj ↦ ?_).mp hux
    dsimp [v]
    split_ifs with h
    · simp
    · exfalso
      exact h ⟨Int.natCast_nonneg j, Int.ofNat_lt.mpr hj⟩

/-- Time-`k` reachable set of the reversed linear system equals the time-`k` controllable set
of the original linear system: `R^*_k(x) = C_k(x)` for all `k : ℕ`. -/
theorem reachableSetAt_reversedLinearStep_eq_controllableSetAt (F : V → G) (ψ : G ≃* G)
    {U : Set V} (hUne : U.Nonempty) (k : ℕ) (x : G) :
    reachableSetAt (reversedLinearStep F ψ) U k x = controllableSetAt (linearStep F ψ) U k x := by
  ext y
  rw [mem_reachableSetAt_reversedLinearStep_iff F ψ hUne,
    mem_reachableSetAt_iff_mem_controllableSetAt]

/-- Time-`k` controllable set of the reversed linear system equals the time-`k` reachable set
of the original linear system: `C^*_k(x) = R_k(x)` for all `k : ℕ`. -/
theorem controllableSetAt_reversedLinearStep_eq_reachableSetAt (F : V → G) (ψ : G ≃* G)
    {U : Set V} (hUne : U.Nonempty) (k : ℕ) (x : G) :
    controllableSetAt (reversedLinearStep F ψ) U k x = reachableSetAt (linearStep F ψ) U k x := by
  ext y
  rw [← mem_reachableSetAt_iff_mem_controllableSetAt,
    mem_reachableSetAt_reversedLinearStep_iff F ψ hUne]

end LinearSystems

end Papers.arxiv_2406_16237
