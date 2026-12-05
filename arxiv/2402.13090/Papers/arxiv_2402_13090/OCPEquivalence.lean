module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Schmitz, Manuel Schaller, Matthias
   Voigt, Karl Worthmann, "Fast and memory-efficient optimization for large-scale data-driven
   predictive control", arXiv:2402.13090 (v1), https://arxiv.org/abs/2402.13090. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13090.PredictiveControl

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Equivalence of Model-Based and Data-Driven Predictive Control and Unique Solvability

This module formalizes the exact equivalence between the model-based optimal control problem (OCP)
and the data-driven quadratic program (DOCP), together with unique optimal trajectory solvability
and concrete rank-deficient witnesses from Section 2 (`main.tex`, lines 145–180) and Section 5
(`main.tex`, line 374) of Philipp Schmitz, Manuel Schaller, Matthias Voigt, and Karl Worthmann,
*"Fast and memory-efficient optimization for large-scale data-driven predictive control"*
(`arXiv:2402.13090v1`):

1. **OCP–DOCP equivalence and setpoint-tracking equivalence**: exact equivalence between
   model-based OCP optimality and data-driven DOCP optimality
   (`isOCPOptimal_iff_exists_isDOCPOptimal`, `isDOCPOptimal_iff_isOCPOptimal_trajectory`) as well as
   their setpoint-tracking counterparts (`isOCPTrackingOptimal_iff_exists_isDOCPTrackingOptimal`,
   `isDOCPTrackingOptimal_iff_isOCPTrackingOptimal_trajectory`).
2. **Unique solvability and trajectory uniqueness**: existence and uniqueness of the optimal OCP
   trajectory under positive definite stage weights (`existsUnique_isOCPOptimal`), existence of
   DOCP minimizers (`exists_isDOCPOptimal`), and trajectory invariance across all DOCP minimizers
   (`eq_trajectory_of_isDOCPOptimal`).
3. **Concrete rank-deficient witness (`n = 2, m = 1, L = 2, N = 7`)**: instantiation on the
   $2$-state shift-register data (`rank_deePCMatrixS_shiftData`, `rank_deePCMatrixP_shiftData`,
   `not_posDef_deePCMatrixS_shiftData`).

## Main declarations

- `Papers.«arxiv-2402.13090».isOCPOptimal_iff_exists_isDOCPOptimal`,
  `Papers.«arxiv-2402.13090».isDOCPOptimal_iff_isOCPOptimal_trajectory`,
  `Papers.«arxiv-2402.13090».isOCPTrackingOptimal_iff_exists_isDOCPTrackingOptimal`,
  `Papers.«arxiv-2402.13090».isDOCPTrackingOptimal_iff_isOCPTrackingOptimal_trajectory`.
- `Papers.«arxiv-2402.13090».existsUnique_isOCPOptimal`,
  `Papers.«arxiv-2402.13090».exists_isDOCPOptimal`,
  `Papers.«arxiv-2402.13090».eq_trajectory_of_isDOCPOptimal`.
- `Papers.«arxiv-2402.13090».rank_deePCMatrixS_shiftData`,
  `Papers.«arxiv-2402.13090».rank_deePCMatrixP_shiftData`,
  `Papers.«arxiv-2402.13090».not_posDef_deePCMatrixS_shiftData`.

## Source correspondence

In `main.tex` (`arXiv:2402.13090v1`):
- `\label{eq:ocp}`, `\label{eq:docp}` (`main.tex:145–174`):
  `isOCPOptimal_iff_exists_isDOCPOptimal`, `isDOCPOptimal_iff_isOCPOptimal_trajectory`,
  `existsUnique_isOCPOptimal`, `exists_isDOCPOptimal`, `eq_trajectory_of_isDOCPOptimal`.
- Setpoint tracking (`main.tex:175, 374`):
  `isOCPTrackingOptimal_iff_exists_isDOCPTrackingOptimal`,
  `isDOCPTrackingOptimal_iff_isOCPTrackingOptimal_trajectory`.
- Rank-deficient $\mathcal{S}$ and full-row-rank $\mathcal{P}$ (`main.tex:175–179`):
  `rank_deePCMatrixS_shiftData`, `rank_deePCMatrixP_shiftData`, `not_posDef_deePCMatrixS_shiftData`.
-/

@[expose] public section

namespace Papers.arxiv_2402_13090

open Matrix

/-! ### 1. Equivalence of OCP and DOCP and unique solvability -/

section EquivalenceAndExistence

open scoped Kronecker in
private lemma dotProduct_one_kronecker_mulVec {L d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v w : Fin L × Fin d → ℝ) :
    v ⬝ᵥ (((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ M) *ᵥ w) =
      ∑ k : Fin L, (fun r ↦ v (k, r)) ⬝ᵥ (M *ᵥ fun r ↦ w (k, r)) := by
  simp [dotProduct, mulVec, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, Finset.sum_ite_eq]

/-- Equivalence between model-based OCP optimality and existence of an optimal DOCP weight vector
representing `(x, u)` through the Hankel data matrices. -/
theorem isOCPOptimal_iff_exists_isDOCPOptimal {n m N L : ℕ} (hL : 1 ≤ L)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B)
    {xTilde : Fin N → Fin n → ℝ} {uTilde : Fin N → Fin m → ℝ}
    (htraj : IsLTITrajectory A B xTilde uTilde)
    (hpe : IsPersistentlyExciting (L + n) uTilde)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (xInit : Fin n → ℝ) (x : Fin L → Fin n → ℝ) (u : Fin L → Fin m → ℝ) :
    IsOCPOptimal hL A B Q R xInit x u ↔
      ∃ z : Fin (N - L + 1) → ℝ,
        Function.uncurry x = blockHankel L xTilde *ᵥ z ∧
        Function.uncurry u = blockHankel L uTilde *ᵥ z ∧
        IsDOCPOptimal (deePCMatrixS L Q R xTilde uTilde) (deePCMatrixP L xTilde) xInit z := by
  constructor
  · rintro ⟨⟨hxutraj, hx₀⟩, hmin⟩
    obtain ⟨z, hx, hu⟩ := (willems_fundamental_lemma hL hctrl htraj hpe x u).mp hxutraj
    refine ⟨z, hx, hu, ⟨?_, fun z' hz' ↦ ?_⟩⟩
    · rw [deePCMatrixP_mulVec hL, ← hx, ← hx₀]; rfl
    · let x' : Fin L → Fin n → ℝ := fun k r ↦ (blockHankel L xTilde *ᵥ z') (k, r)
      let u' : Fin L → Fin m → ℝ := fun k r ↦ (blockHankel L uTilde *ᵥ z') (k, r)
      have hx'traj : IsLTITrajectory A B x' u' :=
        (willems_fundamental_lemma hL hctrl htraj hpe x' u').mpr ⟨z', rfl, rfl⟩
      have hx'₀ : x' ⟨0, hL⟩ = xInit := by
        rw [← hz', deePCMatrixP_mulVec hL]
      have hcost_z : docpCost (deePCMatrixS L Q R xTilde uTilde) z = ocpCost Q R x u := by
        rw [docpCost_deePCMatrixS_eq_ocpCost, ← hx, ← hu]; rfl
      rw [hcost_z, docpCost_deePCMatrixS_eq_ocpCost]
      exact hmin x' u' ⟨hx'traj, hx'₀⟩
  · rintro ⟨z, hx, hu, ⟨hPz, hmin⟩⟩
    have hxutraj : IsLTITrajectory A B x u :=
      (willems_fundamental_lemma hL hctrl htraj hpe x u).mpr ⟨z, hx, hu⟩
    have hx₀ : x ⟨0, hL⟩ = xInit := by
      rw [← hPz, deePCMatrixP_mulVec hL, ← hx]; rfl
    refine ⟨⟨hxutraj, hx₀⟩, fun x' u' ⟨hx'traj, hx'₀⟩ ↦ ?_⟩
    obtain ⟨z', hx', hu'⟩ :=
      (willems_fundamental_lemma hL hctrl htraj hpe x' u').mp hx'traj
    have hPz' : deePCMatrixP L xTilde *ᵥ z' = xInit := by
      rw [deePCMatrixP_mulVec hL, ← hx', ← hx'₀]; rfl
    have hle := hmin z' hPz'
    rwa [docpCost_deePCMatrixS_eq_ocpCost, docpCost_deePCMatrixS_eq_ocpCost, ← hx, ← hu, ← hx',
      ← hu'] at hle

/-- A weight vector $z \in \mathbb{R}^{N - L + 1}$ is optimal for the data-driven QP if and only if
its generated trajectory `(H_L(x̃) z, H_L(ũ) z)` is optimal for the model-based OCP. -/
theorem isDOCPOptimal_iff_isOCPOptimal_trajectory {n m N L : ℕ} (hL : 1 ≤ L)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B)
    {xTilde : Fin N → Fin n → ℝ} {uTilde : Fin N → Fin m → ℝ}
    (htraj : IsLTITrajectory A B xTilde uTilde)
    (hpe : IsPersistentlyExciting (L + n) uTilde)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (xInit : Fin n → ℝ) (z : Fin (N - L + 1) → ℝ) :
    IsDOCPOptimal (deePCMatrixS L Q R xTilde uTilde) (deePCMatrixP L xTilde) xInit z ↔
      IsOCPOptimal hL A B Q R xInit
        (fun k r ↦ (blockHankel L xTilde *ᵥ z) (k, r))
        (fun k r ↦ (blockHankel L uTilde *ᵥ z) (k, r)) := by
  constructor
  · intro hzopt
    exact (isOCPOptimal_iff_exists_isDOCPOptimal hL hctrl htraj hpe Q R xInit _ _).mpr
      ⟨z, rfl, rfl, hzopt⟩
  · rintro ⟨⟨_, hx₀⟩, hmin⟩
    refine ⟨?_, fun z' hz' ↦ ?_⟩
    · rw [deePCMatrixP_mulVec hL]; exact hx₀
    · let x' : Fin L → Fin n → ℝ := fun k r ↦ (blockHankel L xTilde *ᵥ z') (k, r)
      let u' : Fin L → Fin m → ℝ := fun k r ↦ (blockHankel L uTilde *ᵥ z') (k, r)
      have hx'traj : IsLTITrajectory A B x' u' :=
        (willems_fundamental_lemma hL hctrl htraj hpe x' u').mpr ⟨z', rfl, rfl⟩
      have hx'₀ : x' ⟨0, hL⟩ = xInit := by rw [← hz', deePCMatrixP_mulVec hL]
      rw [docpCost_deePCMatrixS_eq_ocpCost, docpCost_deePCMatrixS_eq_ocpCost]
      exact hmin x' u' ⟨hx'traj, hx'₀⟩

/-- Equivalence between model-based setpoint-tracking OCP optimality and existence of an optimal
setpoint-tracking DOCP weight vector under symmetric stage-cost weights `Q` and `R`. -/
theorem isOCPTrackingOptimal_iff_exists_isDOCPTrackingOptimal {n m N L : ℕ} (hL : 1 ≤ L)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B)
    {xTilde : Fin N → Fin n → ℝ} {uTilde : Fin N → Fin m → ℝ}
    (htraj : IsLTITrajectory A B xTilde uTilde)
    (hpe : IsPersistentlyExciting (L + n) uTilde)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm)
    (xRef : Fin L → Fin n → ℝ) (uRef : Fin L → Fin m → ℝ)
    (xInit : Fin n → ℝ) (x : Fin L → Fin n → ℝ) (u : Fin L → Fin m → ℝ) :
    IsOCPTrackingOptimal hL A B Q R xRef uRef xInit x u ↔
      ∃ z : Fin (N - L + 1) → ℝ,
        Function.uncurry x = blockHankel L xTilde *ᵥ z ∧
        Function.uncurry u = blockHankel L uTilde *ᵥ z ∧
        IsDOCPTrackingOptimal (deePCMatrixS L Q R xTilde uTilde)
          (docpTrackingLinearVec L Q R xTilde uTilde xRef uRef)
          (deePCMatrixP L xTilde) xInit z := by
  constructor
  · rintro ⟨⟨hxutraj, hx₀⟩, hmin⟩
    obtain ⟨z, hx, hu⟩ := (willems_fundamental_lemma hL hctrl htraj hpe x u).mp hxutraj
    refine ⟨z, hx, hu, ⟨?_, fun z' hz' ↦ ?_⟩⟩
    · rw [deePCMatrixP_mulVec hL, ← hx, ← hx₀]; rfl
    · let x' : Fin L → Fin n → ℝ := fun k r ↦ (blockHankel L xTilde *ᵥ z') (k, r)
      let u' : Fin L → Fin m → ℝ := fun k r ↦ (blockHankel L uTilde *ᵥ z') (k, r)
      have hx'traj : IsLTITrajectory A B x' u' :=
        (willems_fundamental_lemma hL hctrl htraj hpe x' u').mpr ⟨z', rfl, rfl⟩
      have hx'₀ : x' ⟨0, hL⟩ = xInit := by rw [← hz', deePCMatrixP_mulVec hL]
      have hle := hmin x' u' ⟨hx'traj, hx'₀⟩
      have heq_z : ocpTrackingCost Q R xRef uRef x u =
          docpTrackingCost (deePCMatrixS L Q R xTilde uTilde)
            (docpTrackingLinearVec L Q R xTilde uTilde xRef uRef) z +
            ocpCost Q R xRef uRef := by
        have h1 := ocpTrackingCost_blockHankel_eq_docpTrackingCost_add L hQ hR xTilde uTilde xRef
          uRef z
        rwa [← hx, ← hu] at h1
      rw [heq_z,
        ocpTrackingCost_blockHankel_eq_docpTrackingCost_add L hQ hR xTilde uTilde xRef uRef z']
        at hle
      linarith
  · rintro ⟨z, hx, hu, ⟨hPz, hmin⟩⟩
    have hxutraj : IsLTITrajectory A B x u :=
      (willems_fundamental_lemma hL hctrl htraj hpe x u).mpr ⟨z, hx, hu⟩
    have hx₀ : x ⟨0, hL⟩ = xInit := by rw [← hPz, deePCMatrixP_mulVec hL, ← hx]; rfl
    refine ⟨⟨hxutraj, hx₀⟩, fun x' u' ⟨hx'traj, hx'₀⟩ ↦ ?_⟩
    obtain ⟨z', hx', hu'⟩ :=
      (willems_fundamental_lemma hL hctrl htraj hpe x' u').mp hx'traj
    have hPz' : deePCMatrixP L xTilde *ᵥ z' = xInit := by
      rw [deePCMatrixP_mulVec hL, ← hx', ← hx'₀]; rfl
    have hle := hmin z' hPz'
    have heq_z : ocpTrackingCost Q R xRef uRef x u =
        docpTrackingCost (deePCMatrixS L Q R xTilde uTilde)
          (docpTrackingLinearVec L Q R xTilde uTilde xRef uRef) z +
          ocpCost Q R xRef uRef := by
      have h1 := ocpTrackingCost_blockHankel_eq_docpTrackingCost_add L hQ hR xTilde uTilde xRef
        uRef z
      rwa [← hx, ← hu] at h1
    have heq_z' : ocpTrackingCost Q R xRef uRef x' u' =
        docpTrackingCost (deePCMatrixS L Q R xTilde uTilde)
          (docpTrackingLinearVec L Q R xTilde uTilde xRef uRef) z' +
          ocpCost Q R xRef uRef := by
      have h1 := ocpTrackingCost_blockHankel_eq_docpTrackingCost_add L hQ hR xTilde uTilde xRef
        uRef z'
      rwa [← hx', ← hu'] at h1
    linarith

/-- Setpoint-tracking DOCP optimality of $z$ is equivalent to setpoint-tracking OCP optimality of
its generated trajectory `(H_L(x̃) z, H_L(ũ) z)` under symmetric `Q` and `R`. -/
theorem isDOCPTrackingOptimal_iff_isOCPTrackingOptimal_trajectory {n m N L : ℕ} (hL : 1 ≤ L)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B)
    {xTilde : Fin N → Fin n → ℝ} {uTilde : Fin N → Fin m → ℝ}
    (htraj : IsLTITrajectory A B xTilde uTilde)
    (hpe : IsPersistentlyExciting (L + n) uTilde)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm)
    (xRef : Fin L → Fin n → ℝ) (uRef : Fin L → Fin m → ℝ)
    (xInit : Fin n → ℝ) (z : Fin (N - L + 1) → ℝ) :
    IsDOCPTrackingOptimal (deePCMatrixS L Q R xTilde uTilde)
        (docpTrackingLinearVec L Q R xTilde uTilde xRef uRef)
        (deePCMatrixP L xTilde) xInit z ↔
      IsOCPTrackingOptimal hL A B Q R xRef uRef xInit
        (fun k r ↦ (blockHankel L xTilde *ᵥ z) (k, r))
        (fun k r ↦ (blockHankel L uTilde *ᵥ z) (k, r)) := by
  constructor
  · intro hzopt
    exact (isOCPTrackingOptimal_iff_exists_isDOCPTrackingOptimal hL hctrl htraj hpe hQ hR xRef
      uRef xInit _ _).mpr ⟨z, rfl, rfl, hzopt⟩
  · rintro ⟨⟨_, hx₀⟩, hmin⟩
    refine ⟨?_, fun z' hz' ↦ ?_⟩
    · rw [deePCMatrixP_mulVec hL]; exact hx₀
    · let x' : Fin L → Fin n → ℝ := fun k r ↦ (blockHankel L xTilde *ᵥ z') (k, r)
      let u' : Fin L → Fin m → ℝ := fun k r ↦ (blockHankel L uTilde *ᵥ z') (k, r)
      have hx'traj : IsLTITrajectory A B x' u' :=
        (willems_fundamental_lemma hL hctrl htraj hpe x' u').mpr ⟨z', rfl, rfl⟩
      have hx'₀ : x' ⟨0, hL⟩ = xInit := by rw [← hz', deePCMatrixP_mulVec hL]
      have hle := hmin x' u' ⟨hx'traj, hx'₀⟩
      rw [ocpTrackingCost_blockHankel_eq_docpTrackingCost_add L hQ hR xTilde uTilde xRef uRef z,
        ocpTrackingCost_blockHankel_eq_docpTrackingCost_add L hQ hR xTilde uTilde xRef uRef z']
        at hle
      linarith

private def ocpRollout {n m L : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (xInit : Fin n → ℝ) (u : Fin L → Fin m → ℝ) : Fin L → Fin n → ℝ :=
  fun k ↦ Matrix.controlTrajectory A B xInit (fun t ↦ if ht : t < L then u ⟨t, ht⟩ else 0) k.val

private lemma isOCPFeasible_ocpRollout {n m L : ℕ} (hL : 1 ≤ L)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (xInit : Fin n → ℝ) (u : Fin L → Fin m → ℝ) :
    IsOCPFeasible hL A B xInit (ocpRollout A B xInit u) u := by
  refine ⟨isLTITrajectory_iff_exists_controlTrajectory.mpr
    ⟨xInit, fun t ↦ if ht : t < L then u ⟨t, ht⟩ else 0, fun _ ↦ rfl,
      fun k ↦ by simp [k.isLt]⟩, ?_⟩
  simp [ocpRollout]

private lemma ocpForcedMatrix_mulVec {n m L : ℕ} (hL : 1 ≤ L)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (xInit : Fin n → ℝ) {x : Fin L → Fin n → ℝ} {u : Fin L → Fin m → ℝ}
    (hfeas : IsOCPFeasible hL A B xInit x u) :
    let G : Matrix (Fin L × Fin n) (Fin L × Fin m) ℝ :=
      Matrix.of fun p q ↦ if q.1.val < p.1.val then (A ^ (p.1.val - 1 - q.1.val) * B) p.2 q.2 else 0
    Function.uncurry x =
      (fun p ↦ ((A ^ p.1.val) *ᵥ xInit) p.2) + G *ᵥ Function.uncurry u := by
  intro G
  rcases hfeas with ⟨htraj, hx₀⟩
  ext ⟨s, r⟩
  have hs0 : 0 + s.val < L := by simp [s.isLt]
  have hroll := htraj.eq_pow_add_sum 0 s.val hs0
  have hs_idx : (⟨0 + s.val, hs0⟩ : Fin L) = s := Fin.ext (Nat.zero_add s.val)
  have h0_idx : (⟨0, Nat.lt_of_le_of_lt (Nat.le_add_right 0 s.val) hs0⟩ :
      Fin L) = ⟨0, hL⟩ := rfl
  rw [hs_idx, h0_idx, hx₀] at hroll
  have hsr := congr_fun hroll r
  simp only [Function.uncurry_apply_pair, Pi.add_apply, Finset.sum_apply] at hsr ⊢
  rw [hsr]
  congr 1
  simp only [G, mulVec, dotProduct, of_apply, Fintype.sum_prod_type]
  let emb : Fin s.val ↪ Fin L :=
    ⟨fun i ↦ ⟨i.val, Nat.lt_trans i.isLt s.isLt⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
  have hemb : ∀ i, (emb i).val = i.val := fun _ ↦ rfl
  calc (∑ i : Fin s.val,
        ((A ^ (s.val - 1 - i.val) * B) *ᵥ
          u ⟨0 + i.val, Nat.lt_trans (Nat.add_lt_add_left i.isLt 0) hs0⟩) r)
      = ∑ j ∈ Finset.univ.map emb,
          ∑ c : Fin m,
            (if j.val < s.val then (A ^ (s.val - 1 - j.val) * B) r c else 0) * u j c := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (emb i).val < s.val := i.isLt
        have hu_idx : (⟨0 + i.val, Nat.lt_trans (Nat.add_lt_add_left i.isLt 0) hs0⟩ : Fin L) =
            emb i := Fin.ext (Nat.zero_add i.val)
        rw [hu_idx, mulVec, dotProduct]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [ite_eq_left hi, hemb]
    _ = ∑ j : Fin L,
          ∑ c : Fin m,
            (if j.val < s.val then (A ^ (s.val - 1 - j.val) * B) r c else 0) * u j c := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        have hj' : ¬ j.val < s.val := fun hlt ↦
          hj (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, rfl⟩)
        simp [hj']

/-- Under positive definite stage-cost matrices `Q` and `R`, the model-based OCP ($1 \le L$) admits
a **unique** optimal trajectory `(x*, u*)`. -/
theorem existsUnique_isOCPOptimal {n m L : ℕ} (hL : 1 ≤ L)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (xInit : Fin n → ℝ) :
    ∃! xu : (Fin L → Fin n → ℝ) × (Fin L → Fin m → ℝ),
      IsOCPOptimal hL A B Q R xInit xu.1 xu.2 := by
  open scoped Kronecker in
  let G : Matrix (Fin L × Fin n) (Fin L × Fin m) ℝ :=
    Matrix.of fun p q ↦ if q.1.val < p.1.val then (A ^ (p.1.val - 1 - q.1.val) * B) p.2 q.2 else 0
  let xZero : Fin L × Fin n → ℝ := fun p ↦ ((A ^ p.1.val) *ᵥ xInit) p.2
  let QL : Matrix (Fin L × Fin n) (Fin L × Fin n) ℝ := (1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ Q
  let RL : Matrix (Fin L × Fin m) (Fin L × Fin m) ℝ := (1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ R
  have hQL : QL.PosDef := hQ.one_kronecker
  have hRL : RL.PosDef := hR.one_kronecker
  have hQL_symm : QL.IsSymm := isHermitian_iff_isSymm.mp hQL.isHermitian
  let H : Matrix (Fin L × Fin m) (Fin L × Fin m) ℝ := RL + Gᵀ * QL * G
  have hG_psd : (Gᵀ * QL * G).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hQL.posSemidef.conjTranspose_mul_mul_same G
  have hH : H.PosDef := hRL.add_posSemidef hG_psd
  have hH_symm : H.IsSymm := isHermitian_iff_isSymm.mp hH.isHermitian
  let b : Fin L × Fin m → ℝ := -(Gᵀ *ᵥ (QL *ᵥ xZero))
  let vStar : Fin L × Fin m → ℝ := H⁻¹ *ᵥ b
  have hHvStar : H *ᵥ vStar = b := by
    rw [mulVec_mulVec, mul_nonsing_inv H ((isUnit_iff_isUnit_det H).mp hH.isUnit), one_mulVec]
  let uStar : Fin L → Fin m → ℝ := Function.curry vStar
  let xStar : Fin L → Fin n → ℝ := ocpRollout A B xInit uStar
  have hfeasStar : IsOCPFeasible hL A B xInit xStar uStar :=
    isOCPFeasible_ocpRollout hL A B xInit uStar
  have hCostFormula : ∀ {x : Fin L → Fin n → ℝ} {u : Fin L → Fin m → ℝ},
      IsOCPFeasible hL A B xInit x u →
      let v := Function.uncurry u
      ocpCost Q R x u =
        (1 / 2 : ℝ) * (xZero ⬝ᵥ (QL *ᵥ xZero) - 2 * (b ⬝ᵥ v) + v ⬝ᵥ (H *ᵥ v)) := by
    intro x u hfeas v
    have hx_vec : Function.uncurry x = xZero + G *ᵥ v :=
      ocpForcedMatrix_mulVec hL A B xInit hfeas
    have hx_quad : ∑ k : Fin L, x k ⬝ᵥ (Q *ᵥ x k) =
        (xZero + G *ᵥ v) ⬝ᵥ (QL *ᵥ (xZero + G *ᵥ v)) := by
      have hkr : ∑ k : Fin L, x k ⬝ᵥ (Q *ᵥ x k) =
          Function.uncurry x ⬝ᵥ (QL *ᵥ Function.uncurry x) :=
        (dotProduct_one_kronecker_mulVec Q (Function.uncurry x) (Function.uncurry x)).symm
      rwa [hx_vec] at hkr
    have hu_quad : ∑ k : Fin L, u k ⬝ᵥ (R *ᵥ u k) = v ⬝ᵥ (RL *ᵥ v) :=
      (dotProduct_one_kronecker_mulVec R v v).symm
    have hcross₁ : (G *ᵥ v) ⬝ᵥ (QL *ᵥ xZero) = -(b ⬝ᵥ v) := by
      simp only [b, neg_dotProduct, neg_neg]
      rw [dotProduct_comm, ← dotProduct_transpose_mulVec, dotProduct_comm]
    have hcross₂ : xZero ⬝ᵥ (QL *ᵥ (G *ᵥ v)) = -(b ⬝ᵥ v) := by
      calc xZero ⬝ᵥ (QL *ᵥ (G *ᵥ v)) = xZero ⬝ᵥ (QLᵀ *ᵥ (G *ᵥ v)) := by rw [hQL_symm.eq]
        _ = (G *ᵥ v) ⬝ᵥ (QL *ᵥ xZero) := dotProduct_transpose_mulVec QL xZero (G *ᵥ v)
        _ = -(b ⬝ᵥ v) := hcross₁
    have hGG : (G *ᵥ v) ⬝ᵥ (QL *ᵥ (G *ᵥ v)) = v ⬝ᵥ ((Gᵀ * QL * G) *ᵥ v) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_transpose_mulVec, ← mulVec_mulVec,
        dotProduct_comm]
    rw [ocpCost_def, Finset.sum_add_distrib, hx_quad, hu_quad]
    congr 1
    simp only [H, add_mulVec, mulVec_add, add_dotProduct, dotProduct_add, hcross₁, hcross₂, hGG]
    ring
  have hDiff : ∀ {x : Fin L → Fin n → ℝ} {u : Fin L → Fin m → ℝ},
      IsOCPFeasible hL A B xInit x u →
      ocpCost Q R x u - ocpCost Q R xStar uStar =
        (1 / 2 : ℝ) * ((Function.uncurry u - vStar) ⬝ᵥ (H *ᵥ (Function.uncurry u - vStar))) := by
    intro x u hfeas
    let δ : Fin L × Fin m → ℝ := Function.uncurry u - vStar
    have hv : Function.uncurry u = vStar + δ := (add_sub_cancel vStar _).symm
    have hvStar_u : Function.uncurry uStar = vStar := Function.uncurry_curry vStar
    rw [hCostFormula hfeas, hCostFormula hfeasStar]
    change (1 / 2 : ℝ) * (xZero ⬝ᵥ (QL *ᵥ xZero) - 2 * (b ⬝ᵥ Function.uncurry u) +
        Function.uncurry u ⬝ᵥ (H *ᵥ Function.uncurry u)) -
      (1 / 2 : ℝ) * (xZero ⬝ᵥ (QL *ᵥ xZero) - 2 * (b ⬝ᵥ Function.uncurry uStar) +
        Function.uncurry uStar ⬝ᵥ (H *ᵥ Function.uncurry uStar)) =
      (1 / 2 : ℝ) * (δ ⬝ᵥ (H *ᵥ δ))
    rw [hvStar_u, hv]
    have hHcomm : vStar ⬝ᵥ (H *ᵥ δ) = b ⬝ᵥ δ := by
      calc vStar ⬝ᵥ (H *ᵥ δ) = vStar ⬝ᵥ (Hᵀ *ᵥ δ) := by rw [hH_symm.eq]
        _ = δ ⬝ᵥ (H *ᵥ vStar) := dotProduct_transpose_mulVec H vStar δ
        _ = b ⬝ᵥ δ := by rw [hHvStar, dotProduct_comm]
    have hδvStar : δ ⬝ᵥ (H *ᵥ vStar) = b ⬝ᵥ δ := by rw [hHvStar, dotProduct_comm]
    simp only [mulVec_add, add_dotProduct, dotProduct_add, hHcomm, hδvStar]
    ring
  refine ⟨(xStar, uStar), ⟨hfeasStar, fun x' u' hfeas' ↦ ?_⟩, fun ⟨x', u'⟩ ⟨hfeas', hmin'⟩ ↦ ?_⟩
  · have hnonneg : 0 ≤ (Function.uncurry u' - vStar) ⬝ᵥ (H *ᵥ (Function.uncurry u' - vStar)) := by
      simpa using hH.posSemidef.dotProduct_mulVec_nonneg (Function.uncurry u' - vStar)
    linarith [hDiff hfeas']
  · have hle : ocpCost Q R x' u' ≤ ocpCost Q R xStar uStar := hmin' xStar uStar hfeasStar
    have heq_u : Function.uncurry u' = vStar := by
      by_contra hne
      have hpos : 0 < (Function.uncurry u' - vStar) ⬝ᵥ (H *ᵥ (Function.uncurry u' - vStar)) := by
        simpa using hH.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
      linarith [hDiff hfeas']
    have hu_eq : u' = uStar := by
      calc u' = Function.curry (Function.uncurry u') := (Function.curry_uncurry u').symm
        _ = uStar := congrArg Function.curry heq_u
    have hx_eq : x' = xStar :=
      eq_of_isLTITrajectory hfeas'.1 hfeasStar.1 hL (hfeas'.2.trans hfeasStar.2.symm) hu_eq
    exact Prod.ext hx_eq hu_eq

/-- Under the assumptions of Willems' fundamental lemma and positive definite weights `Q` and `R`,
the data-driven QP admits at least one global minimizer `zStar`. -/
theorem exists_isDOCPOptimal {n m N L : ℕ} (hL : 1 ≤ L)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B)
    {xTilde : Fin N → Fin n → ℝ} {uTilde : Fin N → Fin m → ℝ}
    (htraj : IsLTITrajectory A B xTilde uTilde)
    (hpe : IsPersistentlyExciting (L + n) uTilde)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (xInit : Fin n → ℝ) :
    ∃ zStar : Fin (N - L + 1) → ℝ,
      IsDOCPOptimal (deePCMatrixS L Q R xTilde uTilde) (deePCMatrixP L xTilde) xInit zStar := by
  obtain ⟨⟨xStar, uStar⟩, hopt, _⟩ := existsUnique_isOCPOptimal hL A B hQ hR xInit
  obtain ⟨zStar, _, _, hzopt⟩ :=
    (isOCPOptimal_iff_exists_isDOCPOptimal hL hctrl htraj hpe Q R xInit xStar uStar).mp hopt
  exact ⟨zStar, hzopt⟩

/-- Under the assumptions of Willems' fundamental lemma and positive definite weights `Q` and `R`,
any two DOCP minimizers generate the exact same optimal state and input trajectories. -/
theorem eq_trajectory_of_isDOCPOptimal {n m N L : ℕ} (hL : 1 ≤ L)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B)
    {xTilde : Fin N → Fin n → ℝ} {uTilde : Fin N → Fin m → ℝ}
    (htraj : IsLTITrajectory A B xTilde uTilde)
    (hpe : IsPersistentlyExciting (L + n) uTilde)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) {xInit : Fin n → ℝ}
    {z₁ z₂ : Fin (N - L + 1) → ℝ}
    (hz₁ : IsDOCPOptimal (deePCMatrixS L Q R xTilde uTilde) (deePCMatrixP L xTilde) xInit z₁)
    (hz₂ : IsDOCPOptimal (deePCMatrixS L Q R xTilde uTilde) (deePCMatrixP L xTilde) xInit z₂) :
    blockHankel L xTilde *ᵥ z₁ = blockHankel L xTilde *ᵥ z₂ ∧
      blockHankel L uTilde *ᵥ z₁ = blockHankel L uTilde *ᵥ z₂ := by
  obtain ⟨xuStar, _, huniq⟩ := existsUnique_isOCPOptimal hL A B hQ hR xInit
  have hopt₁ := (isDOCPOptimal_iff_isOCPOptimal_trajectory hL hctrl htraj hpe Q R xInit z₁).mp hz₁
  have hopt₂ := (isDOCPOptimal_iff_isOCPOptimal_trajectory hL hctrl htraj hpe Q R xInit z₂).mp hz₂
  have heq : (fun k r ↦ (blockHankel L xTilde *ᵥ z₁) (k, r),
        fun k r ↦ (blockHankel L uTilde *ᵥ z₁) (k, r)) =
      (fun k r ↦ (blockHankel L xTilde *ᵥ z₂) (k, r),
        fun k r ↦ (blockHankel L uTilde *ᵥ z₂) (k, r)) :=
    (huniq _ hopt₁).trans (huniq _ hopt₂).symm
  refine ⟨funext fun ⟨k, r⟩ ↦ ?_, funext fun ⟨k, r⟩ ↦ ?_⟩
  · exact congr_fun (congr_fun (congrArg Prod.fst heq) k) r
  · exact congr_fun (congr_fun (congrArg Prod.snd heq) k) r

/-! ### 2. Concrete shift-register instantiation (`n = 2, m = 1, L = 2, N = 7`) -/

/-- On the $2$-state shift-register trajectory `(shiftDataX, shiftDataU)` at horizon $L = 2$ with
identity stage-cost weights $Q = I_2$ and $R = I_1$, the $6 \times 6$ DeePC matrix $\mathcal{S}$
has rank $m L + n = 4$. -/
theorem rank_deePCMatrixS_shiftData :
    (deePCMatrixS 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      shiftDataX shiftDataU).rank = 4 := by
  simpa using rank_deePCMatrixS (by omega : 1 ≤ 2) isControllable_shiftControllable
    isLTITrajectory_shiftData isPersistentlyExciting_shiftDataU
    Matrix.PosDef.one Matrix.PosDef.one

/-- On the $2$-state shift-register trajectory at horizon $L = 2$, the $2 \times 6$ initial-state
constraint matrix $\mathcal{P}$ has full row rank $2$. -/
theorem rank_deePCMatrixP_shiftData :
    (deePCMatrixP 2 shiftDataX).rank = 2 :=
  rank_deePCMatrixP (by omega : 1 ≤ 2) isControllable_shiftControllable
    isLTITrajectory_shiftData isPersistentlyExciting_shiftDataU

/-- On the $2$-state shift-register trajectory (`N = 7, L = 2`), the $6 \times 6$ DeePC matrix
$\mathcal{S}$ is positive semidefinite of rank $4 < 6$, hence **not** positive definite (it has a
nontrivial $2$-dimensional kernel). -/
theorem not_posDef_deePCMatrixS_shiftData :
    ¬ (deePCMatrixS 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      shiftDataX shiftDataU).PosDef := by
  intro hpd
  have hrank_six : (deePCMatrixS 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      shiftDataX shiftDataU).rank = 6 := by
    simpa using rank_of_isUnit _ hpd.isUnit
  have hrank_four := rank_deePCMatrixS_shiftData
  omega

end EquivalenceAndExistence

end Papers.arxiv_2402_13090
