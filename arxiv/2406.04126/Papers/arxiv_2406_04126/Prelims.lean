

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, "A
   characterization of $(μ,ν)$-dichotomies via admissibility", arXiv:2406.04126,
   https://arxiv.org/abs/2406.04126, DOI: https://doi.org/10.1002/mana.70005. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.WeightedLp

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Preliminaries for $(\mu, \nu)$-Dichotomies

Section 2 (`Preliminaries`) of the paper on $(\mu, \nu)$-dichotomies and admissibility for
$x_{n+1} = A_n x_n$ over $I = \mathbb{N}$ (one-sided) and $I = \mathbb{Z}$ (two-sided).

## Main declarations

* **Evolution operators**: `oneSidedEvolAux`, `oneSidedEvol`, `twoSidedEvolAux`, `twoSidedEvol`,
  `IsKerIsomorphism`, `isKerIsomorphism_iff_bijective`, `kerEvolBack`, `oneSidedEvolBack`,
  `step_comp_oneSidedEvolBack`, `twoSidedEvolBack`, `step_comp_twoSidedEvolBack`.
* **Growth rates & dichotomies**: `IsOneSidedGrowthRate`, `IsTwoSidedGrowthRate`,
  `twoSidedThreshold`, `HasOneSidedMuNuDichotomyWith`, `AdmitsOneSidedMuNuDichotomy`,
  `HasTwoSidedMuNuDichotomyWith`, `AdmitsTwoSidedMuNuDichotomy`, `expGrowthRate`,
  `polyGrowthRate`, `logGrowthRate`.
* **Weighted spaces**: `oneSidedInftyWeight`, `oneSidedOneWeight`, `twoSidedInftyWeight`,
  `twoSidedOneWeight`, `twoSidedAbsInftyWeight`, `twoSidedAbsOneWeight`, `OneSidedLInfty`,
  `OneSidedLOne`, `OneSidedLInftySub`, `OneSidedLOneZero`, `TwoSidedLInfty`, `TwoSidedLOne`,
  `TwoSidedAbsLInfty`, `TwoSidedAbsLOne`, `twoSidedAbsLInfty_norm_eq_max_ciSup`,
  `twoSidedAbsLOne_norm_eq_tsum_add_tsum`, `oneSidedLInftyInclNeg`, `oneSidedLInftySubInclNeg`,
  `twoSidedLInftyToAbs`, `twoSidedLInftyNegToAbs`, `twoSidedLOneToAbs`,
  `twoSidedLOneNegToAbs`.

## Source correspondence

`mainFinal.tex`, Section 2 (`\label{sec: prelim}`):
* Lines 307–320 (Section 2, $\mathcal{A}(m, n)$): `oneSidedEvol`, `oneSidedEvol_eq_of_sol`,
  `oneSidedEvol_diff_eq`, `twoSidedEvol`, `twoSidedEvol_eq_of_sol`, `twoSidedEvol_diff_eq`.
* Lines 322–327 (Subsection 2.1): `IsOneSidedGrowthRate`, `IsTwoSidedGrowthRate`,
  `twoSidedThreshold`.
* Lines 329–352 (Dichotomies): `IsKerIsomorphism`, `oneSidedEvolBack`, `twoSidedEvolBack`,
  `HasOneSidedMuNuDichotomyWith`, `AdmitsOneSidedMuNuDichotomy`, `HasTwoSidedMuNuDichotomyWith`,
  `AdmitsTwoSidedMuNuDichotomy`.
* Lines 354–356 (Remark 2.1, `\label{remark: particular cases of dich}`): `expGrowthRate`,
  `polyGrowthRate`, `logGrowthRate`, `isOneSidedGrowthRate_expGrowthRate`,
  `isOneSidedGrowthRate_polyGrowthRate`, `isOneSidedGrowthRate_logGrowthRate`,
  `one_le_logGrowthRate`, `logGrowthRate_zero_lt_one`.
* Lines 364–387 (Subsection 2.2): `OneSidedLInfty`, `OneSidedLOne`, `OneSidedLInftySub`,
  `OneSidedLOneZero`, `TwoSidedLInfty`, `TwoSidedLOne`, `TwoSidedAbsLInfty`, `TwoSidedAbsLOne`,
  `isClosed_oneSidedLInftySub`, `completeSpace_oneSidedLInftySub`, `isClosed_oneSidedLOneZero`,
  `completeSpace_oneSidedLOneZero`, `twoSidedAbsLInfty_norm_eq_max_ciSup`,
  `twoSidedAbsLOne_norm_eq_tsum_add_tsum`.

-/

@[expose] public noncomputable section

open Filter Set SequenceSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2406_04126

/-! ### Section 1: Evolution operators and kernel-restriction backward inverses -/

section Evolution

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

private lemma sub_proj_mem_ker' {P : X →L[𝕜] X} (hP : IsIdempotentElem P) (x : X) :
    (ContinuousLinearMap.id 𝕜 X - P) x ∈ LinearMap.ker (P : X →ₗ[𝕜] X) := by
  rw [LinearMap.mem_ker]; change P (x - P x) = 0
  have hx : P (P x) = P x := DFunLike.congr_fun hP x
  rw [map_sub, hx, sub_self]

private lemma diff_sol_step {A : X →L[𝕜] X} {x₁ x₁' x₂ x₂' : X}
    (h : x₁' - A x₁ = x₂' - A x₂) : x₁' - x₂' = A (x₁ - x₂) := by
  have hlin : x₁' - x₂' = (x₁' - A x₁) - (x₂' - A x₂) + A (x₁ - x₂) := by rw [map_sub]; abel
  rw [hlin, h, sub_self, zero_add]

/-- Helper recursion defining `A (n + d - 1) ∘ ⋯ ∘ A n` by induction on step count `d : ℕ`. -/
def oneSidedEvolAux (A : ℕ → X →L[𝕜] X) (n : ℕ) : ℕ → X →L[𝕜] X
  | 0 => ContinuousLinearMap.id 𝕜 X
  | d + 1 => (A (n + d)).comp (oneSidedEvolAux A n d)

/-- Forward evolution operator `𝒜(m, n) = A_{m-1} ∘ ⋯ ∘ A_n` on `ℕ` for `n ≤ m`. -/
def oneSidedEvol (A : ℕ → X →L[𝕜] X) (m n : ℕ) : X →L[𝕜] X := oneSidedEvolAux A n (m - n)
theorem oneSidedEvol_def (A : ℕ → X →L[𝕜] X) (m n : ℕ) :
    oneSidedEvol A m n = oneSidedEvolAux A n (m - n) := rfl
@[simp, grind =] theorem oneSidedEvol_self (A : ℕ → X →L[𝕜] X) (n : ℕ) :
    oneSidedEvol A n n = ContinuousLinearMap.id 𝕜 X := by simp [oneSidedEvol, oneSidedEvolAux]

/-- Left step relation on `ℕ`: for `n ≤ m`, `𝒜(m + 1, n) = A_m ∘ 𝒜(m, n)`. -/
theorem oneSidedEvol_succ_left (A : ℕ → X →L[𝕜] X) {m n : ℕ} (hnm : n ≤ m) :
    oneSidedEvol A (m + 1) n = (A m).comp (oneSidedEvol A m n) := by
  have hsub : m + 1 - n = (m - n) + 1 := by omega
  have hadd : n + (m - n) = m := by omega
  simp only [oneSidedEvol, hsub, oneSidedEvolAux, hadd]

@[simp, grind =] theorem oneSidedEvol_succ_self (A : ℕ → X →L[𝕜] X) (n : ℕ) :
    oneSidedEvol A (n + 1) n = A n := by
  rw [oneSidedEvol_succ_left A le_rfl, oneSidedEvol_self, ContinuousLinearMap.comp_id]

/-- Cocycle law on `ℕ`: for `n ≤ k ≤ m`, `𝒜(m, k) ∘ 𝒜(k, n) = 𝒜(m, n)`. -/
theorem oneSidedEvol_comp (A : ℕ → X →L[𝕜] X) {m k n : ℕ} (hnk : n ≤ k) (hkm : k ≤ m) :
    (oneSidedEvol A m k).comp (oneSidedEvol A k n) = oneSidedEvol A m n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simp
  | succ d ih =>
    have hkd : k ≤ k + d := Nat.le_add_right k d
    rw [← Nat.add_assoc, oneSidedEvol_succ_left A hkd,
      oneSidedEvol_succ_left A (le_trans hnk hkd), ContinuousLinearMap.comp_assoc, ih hkd]

/-- Right step relation on `ℕ`: for `n + 1 ≤ m`, `𝒜(m, n + 1) ∘ A_n = 𝒜(m, n)`. -/
theorem oneSidedEvol_succ_right (A : ℕ → X →L[𝕜] X) {m n : ℕ} (hnm : n + 1 ≤ m) :
    (oneSidedEvol A m (n + 1)).comp (A n) = oneSidedEvol A m n := by
  rw [← oneSidedEvol_succ_self A n, oneSidedEvol_comp A (Nat.le_succ n) hnm]

/-- Solutions of `x_{k+1} = A_k x_k` on `n ≤ k < m` satisfy `𝒜(m, n) x_n = x_m`. -/
theorem oneSidedEvol_eq_of_sol (A : ℕ → X →L[𝕜] X) {x : ℕ → X} {m n : ℕ} (hnm : n ≤ m)
    (hsol : ∀ k : ℕ, n ≤ k → k < m → x (k + 1) = A k (x k)) :
    oneSidedEvol A m n (x n) = x m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => simp
  | succ d ih =>
    have hnd : n ≤ n + d := Nat.le_add_right n d
    rw [← Nat.add_assoc, oneSidedEvol_succ_left A hnd, ContinuousLinearMap.comp_apply,
      ih hnd (fun k hk₁ hk₂ ↦ hsol k hk₁ (Nat.lt_succ_of_lt hk₂)),
      ← hsol (n + d) hnd (Nat.lt_succ_self _)]

/-- Two sequences on `ℕ` with identical residuals on `n ≤ k < m` satisfy
`𝒜(m, n) (x₁ n - x₂ n) = x₁ m - x₂ m`. -/
theorem oneSidedEvol_diff_eq (A : ℕ → X →L[𝕜] X) {x₁ x₂ : ℕ → X} {m n : ℕ} (hnm : n ≤ m)
    (hdiff : ∀ k : ℕ, n ≤ k → k < m → x₁ (k + 1) - A k (x₁ k) = x₂ (k + 1) - A k (x₂ k)) :
    oneSidedEvol A m n (x₁ n - x₂ n) = x₁ m - x₂ m :=
  oneSidedEvol_eq_of_sol A hnm (x := fun k ↦ x₁ k - x₂ k)
    fun k hk₁ hk₂ ↦ diff_sol_step (hdiff k hk₁ hk₂)

/-- One-step projection intertwining on `ℕ` is equivalent to intertwining of `oneSidedEvol`. -/
theorem oneSidedEvol_commute_proj_iff (A P : ℕ → X →L[𝕜] X) :
    (∀ k : ℕ, (A k).comp (P k) = (P (k + 1)).comp (A k)) ↔
      (∀ m n : ℕ, n ≤ m → (oneSidedEvol A m n).comp (P n) = (P m).comp (oneSidedEvol A m n)) := by
  refine ⟨fun h m n hnm ↦ ?_, fun h k ↦ by simpa using h (k + 1) k (Nat.le_succ k)⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => simp
  | succ d ih =>
    have hnd : n ≤ n + d := Nat.le_add_right n d
    rw [← Nat.add_assoc, oneSidedEvol_succ_left A hnd, ContinuousLinearMap.comp_assoc, ih hnd,
      ← ContinuousLinearMap.comp_assoc, h (n + d), ContinuousLinearMap.comp_assoc]

/-- Helper recursion defining `A (n + d - 1) ∘ ⋯ ∘ A n` on `ℤ` by step count `d : ℕ`. -/
def twoSidedEvolAux (A : ℤ → X →L[𝕜] X) (n : ℤ) : ℕ → X →L[𝕜] X
  | 0 => ContinuousLinearMap.id 𝕜 X
  | d + 1 => (A (n + d)).comp (twoSidedEvolAux A n d)

/-- Forward evolution operator `𝒜(m, n) = A_{m-1} ∘ ⋯ ∘ A_n` on `ℤ` for `n ≤ m`. -/
def twoSidedEvol (A : ℤ → X →L[𝕜] X) (m n : ℤ) : X →L[𝕜] X :=
  twoSidedEvolAux A n (m - n).toNat
theorem twoSidedEvol_def (A : ℤ → X →L[𝕜] X) (m n : ℤ) :
    twoSidedEvol A m n = twoSidedEvolAux A n (m - n).toNat := rfl
@[simp, grind =] theorem twoSidedEvol_self (A : ℤ → X →L[𝕜] X) (n : ℤ) :
    twoSidedEvol A n n = ContinuousLinearMap.id 𝕜 X := by simp [twoSidedEvol, twoSidedEvolAux]

/-- Left step relation on `ℤ`: for `n ≤ m`, `𝒜(m + 1, n) = A_m ∘ 𝒜(m, n)`. -/
theorem twoSidedEvol_add_one_left (A : ℤ → X →L[𝕜] X) {m n : ℤ} (hnm : n ≤ m) :
    twoSidedEvol A (m + 1) n = (A m).comp (twoSidedEvol A m n) := by
  have hsub : (m + 1 - n).toNat = (m - n).toNat + 1 := by omega
  have hadd : n + ↑(m - n).toNat = m := by omega
  simp only [twoSidedEvol, hsub, twoSidedEvolAux, hadd]

@[simp, grind =] theorem twoSidedEvol_add_one_self (A : ℤ → X →L[𝕜] X) (n : ℤ) :
    twoSidedEvol A (n + 1) n = A n := by
  rw [twoSidedEvol_add_one_left A le_rfl, twoSidedEvol_self, ContinuousLinearMap.comp_id]

/-- Cocycle law on `ℤ`: for `n ≤ k ≤ m`, `𝒜(m, k) ∘ 𝒜(k, n) = 𝒜(m, n)`. -/
theorem twoSidedEvol_comp (A : ℤ → X →L[𝕜] X) {m k n : ℤ} (hnk : n ≤ k) (hkm : k ≤ m) :
    (twoSidedEvol A m k).comp (twoSidedEvol A k n) = twoSidedEvol A m n := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = k + d := ⟨(m - k).toNat, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have hkd : k ≤ k + d := by omega
    rw [Nat.cast_succ, ← add_assoc, twoSidedEvol_add_one_left A hkd,
      twoSidedEvol_add_one_left A (le_trans hnk hkd), ContinuousLinearMap.comp_assoc, ih hkd]

/-- Right step relation on `ℤ`: for `n + 1 ≤ m`, `𝒜(m, n + 1) ∘ A_n = 𝒜(m, n)`. -/
theorem twoSidedEvol_add_one_right (A : ℤ → X →L[𝕜] X) {m n : ℤ} (hnm : n + 1 ≤ m) :
    (twoSidedEvol A m (n + 1)).comp (A n) = twoSidedEvol A m n := by
  rw [← twoSidedEvol_add_one_self A n, twoSidedEvol_comp A (by omega) hnm]

/-- Solutions of `x_{k+1} = A_k x_k` on `ℤ` for `n ≤ k < m` satisfy `𝒜(m, n) x_n = x_m`. -/
theorem twoSidedEvol_eq_of_sol (A : ℤ → X →L[𝕜] X) {x : ℤ → X} {m n : ℤ} (hnm : n ≤ m)
    (hsol : ∀ k : ℤ, n ≤ k → k < m → x (k + 1) = A k (x k)) :
    twoSidedEvol A m n (x n) = x m := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = n + d := ⟨(m - n).toNat, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have hnd : n ≤ n + d := by omega
    rw [Nat.cast_succ, ← add_assoc, twoSidedEvol_add_one_left A hnd,
      ContinuousLinearMap.comp_apply, ih hnd (fun k hk₁ hk₂ ↦ hsol k hk₁ (by omega)),
      ← hsol (n + d) hnd (by omega)]

/-- Two sequences on `ℤ` with identical residuals on `n ≤ k < m` satisfy
`𝒜(m, n) (x₁ n - x₂ n) = x₁ m - x₂ m`. -/
theorem twoSidedEvol_diff_eq (A : ℤ → X →L[𝕜] X) {x₁ x₂ : ℤ → X} {m n : ℤ} (hnm : n ≤ m)
    (hdiff : ∀ k : ℤ, n ≤ k → k < m → x₁ (k + 1) - A k (x₁ k) = x₂ (k + 1) - A k (x₂ k)) :
    twoSidedEvol A m n (x₁ n - x₂ n) = x₁ m - x₂ m :=
  twoSidedEvol_eq_of_sol A hnm (x := fun k ↦ x₁ k - x₂ k)
    fun k hk₁ hk₂ ↦ diff_sol_step (hdiff k hk₁ hk₂)

/-- One-step projection intertwining on `ℤ` is equivalent to intertwining of `twoSidedEvol`. -/
theorem twoSidedEvol_commute_proj_iff (A P : ℤ → X →L[𝕜] X) :
    (∀ k : ℤ, (A k).comp (P k) = (P (k + 1)).comp (A k)) ↔
      (∀ m n : ℤ, n ≤ m → (twoSidedEvol A m n).comp (P n) = (P m).comp (twoSidedEvol A m n)) := by
  refine ⟨fun h m n hnm ↦ ?_, fun h k ↦ by simpa using h (k + 1) k (by omega)⟩
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = n + d := ⟨(m - n).toNat, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have hnd : n ≤ n + d := by omega
    rw [Nat.cast_succ, ← add_assoc, twoSidedEvol_add_one_left A hnd,
      ContinuousLinearMap.comp_assoc, ih hnd, ← ContinuousLinearMap.comp_assoc, h (n + d),
      ContinuousLinearMap.comp_assoc]

/-- `T` restricts to a topological linear isomorphism from `ker P₁` onto `ker P₂`. -/
def IsKerIsomorphism (T P₁ P₂ : X →L[𝕜] X) : Prop :=
  ∃ e : LinearMap.ker (P₁ : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker (P₂ : X →ₗ[𝕜] X),
    ∀ v : LinearMap.ker (P₁ : X →ₗ[𝕜] X), (e v : X) = T v
theorem isKerIsomorphism_def (T P₁ P₂ : X →L[𝕜] X) :
    IsKerIsomorphism T P₁ P₂ ↔
      ∃ e : LinearMap.ker (P₁ : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker (P₂ : X →ₗ[𝕜] X),
        ∀ v : LinearMap.ker (P₁ : X →ₗ[𝕜] X), (e v : X) = T v := Iff.rfl
@[simp, grind =] theorem isKerIsomorphism_iff {T P₁ P₂ : X →L[𝕜] X} :
    IsKerIsomorphism T P₁ P₂ ↔
      ∃ e : LinearMap.ker (P₁ : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker (P₂ : X →ₗ[𝕜] X),
        ∀ v : LinearMap.ker (P₁ : X →ₗ[𝕜] X), (e v : X) = T v := Iff.rfl

/-- The identity operator restricts to a kernel isomorphism for any `P`. -/
theorem isKerIsomorphism_id (P : X →L[𝕜] X) : IsKerIsomorphism (ContinuousLinearMap.id 𝕜 X) P P :=
  ⟨ContinuousLinearEquiv.refl 𝕜 _, fun _ ↦ rfl⟩

/-- Composition of kernel-restriction isomorphisms is a kernel-restriction isomorphism. -/
theorem IsKerIsomorphism.comp {T₁ T₂ P₁ P₂ P₃ : X →L[𝕜] X}
    (h₂ : IsKerIsomorphism T₂ P₂ P₃) (h₁ : IsKerIsomorphism T₁ P₁ P₂) :
    IsKerIsomorphism (T₂.comp T₁) P₁ P₃ := by
  rcases h₁ with ⟨e₁, he₁⟩; rcases h₂ with ⟨e₂, he₂⟩
  exact ⟨e₁.trans e₂, fun v ↦ by simp [he₂ (e₁ v), he₁ v]⟩

/-- A kernel-restriction isomorphism `T` maps `ker P₁` into `ker P₂`. -/
theorem IsKerIsomorphism.map_ker {T P₁ P₂ : X →L[𝕜] X} (h : IsKerIsomorphism T P₁ P₂)
    {v : X} (hv : v ∈ LinearMap.ker (P₁ : X →ₗ[𝕜] X)) :
    T v ∈ LinearMap.ker (P₂ : X →ₗ[𝕜] X) := by
  rcases h with ⟨e, he⟩; rw [← he ⟨v, hv⟩]; exact Submodule.coe_mem _

/-- One-step kernel-restriction isomorphisms on `ℕ` match those for `oneSidedEvol`. -/
theorem oneSidedEvol_isKerIsomorphism_iff (A P : ℕ → X →L[𝕜] X) :
    (∀ k : ℕ, IsKerIsomorphism (A k) (P k) (P (k + 1))) ↔
      (∀ m n : ℕ, n ≤ m → IsKerIsomorphism (oneSidedEvol A m n) (P n) (P m)) := by
  refine ⟨fun h m n hnm ↦ ?_, fun h k ↦ by simpa using h (k + 1) k (Nat.le_succ k)⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => simpa using isKerIsomorphism_id (P n)
  | succ d ih =>
    have hnd : n ≤ n + d := Nat.le_add_right n d
    rw [← Nat.add_assoc, oneSidedEvol_succ_left A hnd]; exact (h (n + d)).comp (ih hnd)

/-- One-step kernel-restriction isomorphisms on `ℤ` match those for `twoSidedEvol`. -/
theorem twoSidedEvol_isKerIsomorphism_iff (A P : ℤ → X →L[𝕜] X) :
    (∀ k : ℤ, IsKerIsomorphism (A k) (P k) (P (k + 1))) ↔
      (∀ m n : ℤ, n ≤ m → IsKerIsomorphism (twoSidedEvol A m n) (P n) (P m)) := by
  refine ⟨fun h m n hnm ↦ ?_, fun h k ↦ by simpa using h (k + 1) k (by omega)⟩
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = n + d := ⟨(m - n).toNat, by omega⟩
  induction d with
  | zero => simpa using isKerIsomorphism_id (P n)
  | succ d ih =>
    have hnd : n ≤ n + d := by omega
    rw [Nat.cast_succ, ← add_assoc, twoSidedEvol_add_one_left A hnd]
    exact (h (n + d)).comp (ih hnd)

/-- On a Banach space `X`, `T` mapping `ker P₁` into `ker P₂` is a kernel-restriction isomorphism
iff its restriction `ker P₁ →L[𝕜] ker P₂` is bijective. -/
theorem isKerIsomorphism_iff_bijective [CompleteSpace X] {T P₁ P₂ : X →L[𝕜] X}
    (hmap : ∀ v ∈ LinearMap.ker (P₁ : X →ₗ[𝕜] X), T v ∈ LinearMap.ker (P₂ : X →ₗ[𝕜] X)) :
    IsKerIsomorphism T P₁ P₂ ↔
      Function.Bijective
        ((T.comp (LinearMap.ker (P₁ : X →ₗ[𝕜] X)).subtypeL).codRestrict
          (LinearMap.ker (P₂ : X →ₗ[𝕜] X)) fun v ↦ hmap v.1 v.2) := by
  let f : LinearMap.ker (P₁ : X →ₗ[𝕜] X) →L[𝕜] LinearMap.ker (P₂ : X →ₗ[𝕜] X) :=
    (T.comp (LinearMap.ker (P₁ : X →ₗ[𝕜] X)).subtypeL).codRestrict
      (LinearMap.ker (P₂ : X →ₗ[𝕜] X)) fun v ↦ hmap v.1 v.2
  have hc₁ : CompleteSpace (LinearMap.ker (P₁ : X →ₗ[𝕜] X)) := P₁.isClosed_ker.completeSpace_coe
  have hc₂ : CompleteSpace (LinearMap.ker (P₂ : X →ₗ[𝕜] X)) := P₂.isClosed_ker.completeSpace_coe
  constructor
  · rintro ⟨e, he⟩; have hfe : ⇑f = ⇑e := by ext v; exact (he v).symm
    rw [hfe]; exact e.bijective
  · intro hbij; obtain ⟨e, he⟩ := ContinuousLinearMap.isInvertible_iff_bijective.mpr hbij
    exact ⟨e, fun v ↦ congrArg Subtype.val (DFunLike.congr_fun he v)⟩

private lemma eq_of_ker_iso_apply_eq {T P₁ P₂ : X →L[𝕜] X} (hiso : IsKerIsomorphism T P₁ P₂)
    {x y : X} (hx : x ∈ LinearMap.ker (P₁ : X →ₗ[𝕜] X))
    (hy : y ∈ LinearMap.ker (P₁ : X →ₗ[𝕜] X)) (hxy : T x = T y) : x = y := by
  rcases hiso with ⟨e, he⟩
  have heq : (e ⟨x, hx⟩ : X) = (e ⟨y, hy⟩ : X) := by rw [he, he]; exact hxy
  exact congrArg Subtype.val (e.injective (Subtype.ext heq))

/-- Kernel-restricted backward inverse `(T|_{ker P₁})⁻¹ ∘ (Id - P₂)` for idempotent `P₂` and a
kernel-restriction isomorphism `T` from `ker P₁` onto `ker P₂` (defaulting to `0`). -/
def kerEvolBack (T P₁ P₂ : X →L[𝕜] X) : X →L[𝕜] X := by
  classical
  exact if h : IsIdempotentElem P₂ ∧ IsKerIsomorphism T P₁ P₂ then
    let e := Classical.choose h.2
    let q : X →L[𝕜] LinearMap.ker (P₂ : X →ₗ[𝕜] X) :=
      (ContinuousLinearMap.id 𝕜 X - P₂).codRestrict (LinearMap.ker (P₂ : X →ₗ[𝕜] X))
        fun x ↦ by
          rw [LinearMap.mem_ker]; change P₂ (x - P₂ x) = 0
          have hx : P₂ (P₂ x) = P₂ x := DFunLike.congr_fun h.1 x
          rw [map_sub, hx, sub_self]
    ((LinearMap.ker (P₁ : X →ₗ[𝕜] X)).subtypeL.comp (e.symm : _ →L[𝕜] _)).comp q
  else 0

private lemma kerEvolBack_apply_mem_ker {T P₁ P₂ : X →L[𝕜] X}
    (hP₂ : IsIdempotentElem P₂) (hiso : IsKerIsomorphism T P₁ P₂) (x : X) :
    kerEvolBack T P₁ P₂ x ∈ LinearMap.ker (P₁ : X →ₗ[𝕜] X) := by
  classical
  rw [kerEvolBack, dite_eq_left_of_eq_true (eq_true ⟨hP₂, hiso⟩)]; exact Submodule.coe_mem _

private lemma comp_kerEvolBack {T P₁ P₂ : X →L[𝕜] X}
    (hP₂ : IsIdempotentElem P₂) (hiso : IsKerIsomorphism T P₁ P₂) :
    T.comp (kerEvolBack T P₁ P₂) = ContinuousLinearMap.id 𝕜 X - P₂ := by
  classical
  have h : IsIdempotentElem P₂ ∧ IsKerIsomorphism T P₁ P₂ := ⟨hP₂, hiso⟩
  ext x; rw [ContinuousLinearMap.comp_apply, kerEvolBack, dite_eq_left_of_eq_true (eq_true h)]
  set e := Classical.choose h.2
  have he : ∀ v : LinearMap.ker (P₁ : X →ₗ[𝕜] X), (e v : X) = T v := Classical.choose_spec h.2
  change T (e.symm ⟨(ContinuousLinearMap.id 𝕜 X - P₂) x, sub_proj_mem_ker' hP₂ x⟩ : X) =
    (ContinuousLinearMap.id 𝕜 X - P₂) x
  rw [← he _, e.apply_symm_apply]

private lemma eq_kerEvolBack_of_comp {T P₁ P₂ B : X →L[𝕜] X}
    (hP₂ : IsIdempotentElem P₂) (hiso : IsKerIsomorphism T P₁ P₂)
    (hker : ∀ x : X, B x ∈ LinearMap.ker (P₁ : X →ₗ[𝕜] X))
    (hcomp : T.comp B = ContinuousLinearMap.id 𝕜 X - P₂) : B = kerEvolBack T P₁ P₂ := by
  have hback := comp_kerEvolBack hP₂ hiso
  ext x; exact eq_of_ker_iso_apply_eq hiso (hker x) (kerEvolBack_apply_mem_ker hP₂ hiso x)
    ((DFunLike.congr_fun hcomp x).trans (DFunLike.congr_fun hback x).symm)

private lemma kerEvolBack_comp_proj {T P₁ P₂ : X →L[𝕜] X}
    (hP₂ : IsIdempotentElem P₂) (hiso : IsKerIsomorphism T P₁ P₂) :
    (kerEvolBack T P₁ P₂).comp P₂ = 0 := by
  have hback := comp_kerEvolBack hP₂ hiso
  ext x; refine eq_of_ker_iso_apply_eq hiso (kerEvolBack_apply_mem_ker hP₂ hiso (P₂ x))
    (LinearMap.ker _).zero_mem ?_
  have h1 : T (kerEvolBack T P₁ P₂ (P₂ x)) = P₂ x - P₂ (P₂ x) := DFunLike.congr_fun hback (P₂ x)
  have hx : P₂ (P₂ x) = P₂ x := DFunLike.congr_fun hP₂ x
  rw [ContinuousLinearMap.comp_apply, h1, hx, sub_self, zero_apply, map_zero]

private lemma kerEvolBack_comp {T₁ T₂ P₁ P₂ P₃ : X →L[𝕜] X}
    (hP₂ : IsIdempotentElem P₂) (hP₃ : IsIdempotentElem P₃)
    (hiso₁ : IsKerIsomorphism T₁ P₁ P₂) (hiso₂ : IsKerIsomorphism T₂ P₂ P₃) :
    (kerEvolBack T₁ P₁ P₂).comp (kerEvolBack T₂ P₂ P₃) = kerEvolBack (T₂.comp T₁) P₁ P₃ := by
  refine eq_kerEvolBack_of_comp hP₃ (hiso₂.comp hiso₁)
    (fun x ↦ kerEvolBack_apply_mem_ker hP₂ hiso₁ _) ?_
  have hproj : P₂.comp (kerEvolBack T₂ P₂ P₃) = 0 := by
    ext x; exact kerEvolBack_apply_mem_ker hP₃ hiso₂ x
  rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc T₁,
    comp_kerEvolBack hP₂ hiso₁, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
    hproj, sub_zero, comp_kerEvolBack hP₃ hiso₂]

private lemma kerEvolBack_apply_mem_eq_symm {T P₁ P₂ : X →L[𝕜] X} (hP₂ : IsIdempotentElem P₂)
    (e : LinearMap.ker (P₁ : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker (P₂ : X →ₗ[𝕜] X))
    (he : ∀ u, (e u : X) = T u) {v : X} (hv : v ∈ LinearMap.ker (P₂ : X →ₗ[𝕜] X)) :
    kerEvolBack T P₁ P₂ v = (e.symm ⟨v, hv⟩ : X) := by
  have hiso : IsKerIsomorphism T P₁ P₂ := ⟨e, he⟩
  have h1 := DFunLike.congr_fun (comp_kerEvolBack hP₂ hiso) v
  have hp : P₂ v = 0 := hv
  rw [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, hp, sub_zero] at h1
  have heq : (e ⟨kerEvolBack T P₁ P₂ v, kerEvolBack_apply_mem_ker hP₂ hiso v⟩ : X) =
      (e (e.symm ⟨v, hv⟩) : X) := by rw [he, e.apply_symm_apply]; exact h1
  exact congrArg Subtype.val (e.injective (Subtype.ext heq))

/-- Backward evolution operator `𝒜(m, n) (Id - P_n)` on `ℕ` for `m ≤ n` (defaulting to `0`). -/
def oneSidedEvolBack (A P : ℕ → X →L[𝕜] X) (m n : ℕ) : X →L[𝕜] X :=
  if m ≤ n then kerEvolBack (oneSidedEvol A n m) (P m) (P n) else 0
theorem oneSidedEvolBack_def (A P : ℕ → X →L[𝕜] X) (m n : ℕ) :
    oneSidedEvolBack A P m n =
      if m ≤ n then kerEvolBack (oneSidedEvol A n m) (P m) (P n) else 0 := rfl

section OneSidedBackLemmas
variable {A P : ℕ → X →L[𝕜] X}

section
variable {m n : ℕ} (hmn : m ≤ n) (hPn : IsIdempotentElem (P n))
  (hiso : IsKerIsomorphism (oneSidedEvol A n m) (P m) (P n))
include hmn hPn hiso
theorem oneSidedEvolBack_apply_mem_ker (x : X) :
    oneSidedEvolBack A P m n x ∈ LinearMap.ker (P m : X →ₗ[𝕜] X) := by
  simp only [oneSidedEvolBack, hmn, ↓reduceIte]; exact kerEvolBack_apply_mem_ker hPn hiso x
/-- Left inverse relation: `𝒜(n, m) ∘ oneSidedEvolBack A P m n = Id - P_n`. -/
theorem oneSidedEvol_comp_oneSidedEvolBack :
    (oneSidedEvol A n m).comp (oneSidedEvolBack A P m n) = ContinuousLinearMap.id 𝕜 X - P n := by
  simp only [oneSidedEvolBack, hmn, ↓reduceIte]; exact comp_kerEvolBack hPn hiso
/-- Uniqueness of `oneSidedEvolBack A P m n`. -/
theorem eq_oneSidedEvolBack_of_comp {B : X →L[𝕜] X}
    (hker : ∀ x : X, B x ∈ LinearMap.ker (P m : X →ₗ[𝕜] X))
    (hcomp : (oneSidedEvol A n m).comp B = ContinuousLinearMap.id 𝕜 X - P n) :
    B = oneSidedEvolBack A P m n := by
  simp only [oneSidedEvolBack, hmn, ↓reduceIte]; exact eq_kerEvolBack_of_comp hPn hiso hker hcomp
theorem proj_comp_oneSidedEvolBack : (P m).comp (oneSidedEvolBack A P m n) = 0 := by
  ext x; exact oneSidedEvolBack_apply_mem_ker hmn hPn hiso x
theorem oneSidedEvolBack_comp_proj : (oneSidedEvolBack A P m n).comp (P n) = 0 := by
  simp only [oneSidedEvolBack, hmn, ↓reduceIte]; exact kerEvolBack_comp_proj hPn hiso
theorem oneSidedEvolBack_comp_id_sub_proj :
    (oneSidedEvolBack A P m n).comp (ContinuousLinearMap.id 𝕜 X - P n) =
      oneSidedEvolBack A P m n := by
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
    oneSidedEvolBack_comp_proj hmn hPn hiso, sub_zero]
/-- For `v ∈ ker (P n)`, applying `𝒜(n, m)` after `oneSidedEvolBack A P m n` recovers `v`. -/
theorem oneSidedEvolBack_apply_ker_eq {v : X} (hv : v ∈ LinearMap.ker (P n : X →ₗ[𝕜] X)) :
    oneSidedEvol A n m (oneSidedEvolBack A P m n v) = v := by
  have h1 := DFunLike.congr_fun (oneSidedEvol_comp_oneSidedEvolBack hmn hPn hiso) v
  have hp : P n v = 0 := hv
  rwa [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, hp, sub_zero] at h1
/-- For `w ∈ ker (P m)`, applying `oneSidedEvolBack A P m n` after `𝒜(n, m)` recovers `w`. -/
theorem oneSidedEvolBack_apply_oneSidedEvol {w : X} (hw : w ∈ LinearMap.ker (P m : X →ₗ[𝕜] X)) :
    oneSidedEvolBack A P m n (oneSidedEvol A n m w) = w :=
  eq_of_ker_iso_apply_eq hiso (oneSidedEvolBack_apply_mem_ker hmn hPn hiso _) hw
    (oneSidedEvolBack_apply_ker_eq hmn hPn hiso (hiso.map_ker hw))
end

@[simp, grind =] theorem oneSidedEvolBack_self {n : ℕ} (hPn : IsIdempotentElem (P n)) :
    oneSidedEvolBack A P n n = ContinuousLinearMap.id 𝕜 X - P n := by
  symm; exact eq_oneSidedEvolBack_of_comp le_rfl hPn (by simpa using isKerIsomorphism_id (P n))
    (sub_proj_mem_ker' hPn) (by simp)
/-- Backward cocycle law on `ℕ`: for `m ≤ k ≤ n`,
`oneSidedEvolBack A P m k ∘ oneSidedEvolBack A P k n = oneSidedEvolBack A P m n`. -/
theorem oneSidedEvolBack_comp {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n)
    (hPk : IsIdempotentElem (P k)) (hPn : IsIdempotentElem (P n))
    (hiso₁ : IsKerIsomorphism (oneSidedEvol A k m) (P m) (P k))
    (hiso₂ : IsKerIsomorphism (oneSidedEvol A n k) (P k) (P n)) :
    (oneSidedEvolBack A P m k).comp (oneSidedEvolBack A P k n) = oneSidedEvolBack A P m n := by
  simp only [oneSidedEvolBack, hmk, hkn, le_trans hmk hkn, ↓reduceIte,
    ← oneSidedEvol_comp A hmk hkn]
  exact kerEvolBack_comp hPk hPn hiso₁ hiso₂
theorem oneSidedEvolBack_apply_mem_eq_symm {m n : ℕ} (hmn : m ≤ n) (hPn : IsIdempotentElem (P n))
    (e : LinearMap.ker (P m : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker (P n : X →ₗ[𝕜] X))
    (he : ∀ u, (e u : X) = oneSidedEvol A n m u)
    {v : X} (hv : v ∈ LinearMap.ker (P n : X →ₗ[𝕜] X)) :
    oneSidedEvolBack A P m n v = (e.symm ⟨v, hv⟩ : X) := by
  simp only [oneSidedEvolBack, hmn, ↓reduceIte]; exact kerEvolBack_apply_mem_eq_symm hPn e he hv
/-- Norm bound on `oneSidedEvolBack A P m n v` for `v ∈ ker (P n)` in terms of `‖e.symm‖`. -/
theorem norm_oneSidedEvolBack_apply_le {m n : ℕ} (hmn : m ≤ n) (hPn : IsIdempotentElem (P n))
    (e : LinearMap.ker (P m : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker (P n : X →ₗ[𝕜] X))
    (he : ∀ u, (e u : X) = oneSidedEvol A n m u)
    {v : X} (hv : v ∈ LinearMap.ker (P n : X →ₗ[𝕜] X)) :
    ‖oneSidedEvolBack A P m n v‖ ≤
      ‖(e.symm : LinearMap.ker (P n : X →ₗ[𝕜] X) →L[𝕜] LinearMap.ker (P m : X →ₗ[𝕜] X))‖ *
        ‖v‖ := by
  rw [oneSidedEvolBack_apply_mem_eq_symm hmn hPn e he hv]
  exact ContinuousLinearMap.le_opNorm e.symm.toContinuousLinearMap ⟨v, hv⟩
/-- One-step forward shift of `oneSidedEvolBack`: for `m + 1 ≤ n`,
`A_m ∘ oneSidedEvolBack A P m n = oneSidedEvolBack A P (m + 1) n`. -/
theorem step_comp_oneSidedEvolBack {m n : ℕ} (hmn : m + 1 ≤ n) (hPn : IsIdempotentElem (P n))
    (hcomm : (A m).comp (P m) = (P (m + 1)).comp (A m))
    (hiso₁ : IsKerIsomorphism (A m) (P m) (P (m + 1)))
    (hiso₂ : IsKerIsomorphism (oneSidedEvol A n (m + 1)) (P (m + 1)) (P n)) :
    (A m).comp (oneSidedEvolBack A P m n) = oneSidedEvolBack A P (m + 1) n := by
  have hiso : IsKerIsomorphism (oneSidedEvol A n m) (P m) (P n) := by
    rw [← oneSidedEvol_succ_right A hmn]; exact hiso₂.comp hiso₁
  refine eq_oneSidedEvolBack_of_comp hmn hPn hiso₂ (fun x ↦ ?_) ?_
  · rw [LinearMap.mem_ker]; change P (m + 1) (A m (oneSidedEvolBack A P m n x)) = 0
    have h1 : A m (P m (oneSidedEvolBack A P m n x)) = P (m + 1) (A m _) :=
      DFunLike.congr_fun hcomm _
    have hker : P m (oneSidedEvolBack A P m n x) = 0 :=
      oneSidedEvolBack_apply_mem_ker (Nat.le_of_succ_le hmn) hPn hiso x
    rw [← h1, hker, map_zero]
  · rw [← ContinuousLinearMap.comp_assoc, oneSidedEvol_succ_right A hmn,
      oneSidedEvol_comp_oneSidedEvolBack (Nat.le_of_succ_le hmn) hPn hiso]
end OneSidedBackLemmas

/-- Backward evolution operator `𝒜(m, n) (Id - P_n)` on `ℤ` for `m ≤ n` (defaulting to `0`). -/
def twoSidedEvolBack (A P : ℤ → X →L[𝕜] X) (m n : ℤ) : X →L[𝕜] X :=
  if m ≤ n then kerEvolBack (twoSidedEvol A n m) (P m) (P n) else 0
theorem twoSidedEvolBack_def (A P : ℤ → X →L[𝕜] X) (m n : ℤ) :
    twoSidedEvolBack A P m n =
      if m ≤ n then kerEvolBack (twoSidedEvol A n m) (P m) (P n) else 0 := rfl

section TwoSidedBackLemmas
variable {A P : ℤ → X →L[𝕜] X}

section
variable {m n : ℤ} (hmn : m ≤ n) (hPn : IsIdempotentElem (P n))
  (hiso : IsKerIsomorphism (twoSidedEvol A n m) (P m) (P n))
include hmn hPn hiso
theorem twoSidedEvolBack_apply_mem_ker (x : X) :
    twoSidedEvolBack A P m n x ∈ LinearMap.ker (P m : X →ₗ[𝕜] X) := by
  simp only [twoSidedEvolBack, hmn, ↓reduceIte]; exact kerEvolBack_apply_mem_ker hPn hiso x
/-- Left inverse relation on `ℤ`: `𝒜(n, m) ∘ twoSidedEvolBack A P m n = Id - P_n`. -/
theorem twoSidedEvol_comp_twoSidedEvolBack :
    (twoSidedEvol A n m).comp (twoSidedEvolBack A P m n) = ContinuousLinearMap.id 𝕜 X - P n := by
  simp only [twoSidedEvolBack, hmn, ↓reduceIte]; exact comp_kerEvolBack hPn hiso
/-- Uniqueness of `twoSidedEvolBack A P m n`. -/
theorem eq_twoSidedEvolBack_of_comp {B : X →L[𝕜] X}
    (hker : ∀ x : X, B x ∈ LinearMap.ker (P m : X →ₗ[𝕜] X))
    (hcomp : (twoSidedEvol A n m).comp B = ContinuousLinearMap.id 𝕜 X - P n) :
    B = twoSidedEvolBack A P m n := by
  simp only [twoSidedEvolBack, hmn, ↓reduceIte]; exact eq_kerEvolBack_of_comp hPn hiso hker hcomp
theorem proj_comp_twoSidedEvolBack : (P m).comp (twoSidedEvolBack A P m n) = 0 := by
  ext x; exact twoSidedEvolBack_apply_mem_ker hmn hPn hiso x
theorem twoSidedEvolBack_comp_proj : (twoSidedEvolBack A P m n).comp (P n) = 0 := by
  simp only [twoSidedEvolBack, hmn, ↓reduceIte]; exact kerEvolBack_comp_proj hPn hiso
theorem twoSidedEvolBack_comp_id_sub_proj :
    (twoSidedEvolBack A P m n).comp (ContinuousLinearMap.id 𝕜 X - P n) =
      twoSidedEvolBack A P m n := by
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
    twoSidedEvolBack_comp_proj hmn hPn hiso, sub_zero]
/-- For `v ∈ ker (P n)` on `ℤ`, applying `𝒜(n, m)` after `twoSidedEvolBack A P m n` recovers `v`.
-/
theorem twoSidedEvolBack_apply_ker_eq {v : X} (hv : v ∈ LinearMap.ker (P n : X →ₗ[𝕜] X)) :
    twoSidedEvol A n m (twoSidedEvolBack A P m n v) = v := by
  have h1 := DFunLike.congr_fun (twoSidedEvol_comp_twoSidedEvolBack hmn hPn hiso) v
  have hp : P n v = 0 := hv
  rwa [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, hp, sub_zero] at h1
/-- For `w ∈ ker (P m)` on `ℤ`, applying `twoSidedEvolBack A P m n` after `𝒜(n, m)` recovers `w`.
-/
theorem twoSidedEvolBack_apply_twoSidedEvol {w : X} (hw : w ∈ LinearMap.ker (P m : X →ₗ[𝕜] X)) :
    twoSidedEvolBack A P m n (twoSidedEvol A n m w) = w :=
  eq_of_ker_iso_apply_eq hiso (twoSidedEvolBack_apply_mem_ker hmn hPn hiso _) hw
    (twoSidedEvolBack_apply_ker_eq hmn hPn hiso (hiso.map_ker hw))
end

@[simp, grind =] theorem twoSidedEvolBack_self {n : ℤ} (hPn : IsIdempotentElem (P n)) :
    twoSidedEvolBack A P n n = ContinuousLinearMap.id 𝕜 X - P n := by
  symm; exact eq_twoSidedEvolBack_of_comp le_rfl hPn (by simpa using isKerIsomorphism_id (P n))
    (sub_proj_mem_ker' hPn) (by simp)
/-- Backward cocycle law on `ℤ`: for `m ≤ k ≤ n`,
`twoSidedEvolBack A P m k ∘ twoSidedEvolBack A P k n = twoSidedEvolBack A P m n`. -/
theorem twoSidedEvolBack_comp {m k n : ℤ} (hmk : m ≤ k) (hkn : k ≤ n)
    (hPk : IsIdempotentElem (P k)) (hPn : IsIdempotentElem (P n))
    (hiso₁ : IsKerIsomorphism (twoSidedEvol A k m) (P m) (P k))
    (hiso₂ : IsKerIsomorphism (twoSidedEvol A n k) (P k) (P n)) :
    (twoSidedEvolBack A P m k).comp (twoSidedEvolBack A P k n) = twoSidedEvolBack A P m n := by
  simp only [twoSidedEvolBack, hmk, hkn, le_trans hmk hkn, ↓reduceIte,
    ← twoSidedEvol_comp A hmk hkn]
  exact kerEvolBack_comp hPk hPn hiso₁ hiso₂
theorem twoSidedEvolBack_apply_mem_eq_symm {m n : ℤ} (hmn : m ≤ n) (hPn : IsIdempotentElem (P n))
    (e : LinearMap.ker (P m : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker (P n : X →ₗ[𝕜] X))
    (he : ∀ u, (e u : X) = twoSidedEvol A n m u)
    {v : X} (hv : v ∈ LinearMap.ker (P n : X →ₗ[𝕜] X)) :
    twoSidedEvolBack A P m n v = (e.symm ⟨v, hv⟩ : X) := by
  simp only [twoSidedEvolBack, hmn, ↓reduceIte]; exact kerEvolBack_apply_mem_eq_symm hPn e he hv
/-- Norm bound on `twoSidedEvolBack A P m n v` for `v ∈ ker (P n)` in terms of `‖e.symm‖`. -/
theorem norm_twoSidedEvolBack_apply_le {m n : ℤ} (hmn : m ≤ n) (hPn : IsIdempotentElem (P n))
    (e : LinearMap.ker (P m : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker (P n : X →ₗ[𝕜] X))
    (he : ∀ u, (e u : X) = twoSidedEvol A n m u)
    {v : X} (hv : v ∈ LinearMap.ker (P n : X →ₗ[𝕜] X)) :
    ‖twoSidedEvolBack A P m n v‖ ≤
      ‖(e.symm : LinearMap.ker (P n : X →ₗ[𝕜] X) →L[𝕜] LinearMap.ker (P m : X →ₗ[𝕜] X))‖ *
        ‖v‖ := by
  rw [twoSidedEvolBack_apply_mem_eq_symm hmn hPn e he hv]
  exact ContinuousLinearMap.le_opNorm e.symm.toContinuousLinearMap ⟨v, hv⟩
/-- One-step forward shift of `twoSidedEvolBack`: for `m + 1 ≤ n`,
`A_m ∘ twoSidedEvolBack A P m n = twoSidedEvolBack A P (m + 1) n`. -/
theorem step_comp_twoSidedEvolBack {m n : ℤ} (hmn : m + 1 ≤ n) (hPn : IsIdempotentElem (P n))
    (hcomm : (A m).comp (P m) = (P (m + 1)).comp (A m))
    (hiso₁ : IsKerIsomorphism (A m) (P m) (P (m + 1)))
    (hiso₂ : IsKerIsomorphism (twoSidedEvol A n (m + 1)) (P (m + 1)) (P n)) :
    (A m).comp (twoSidedEvolBack A P m n) = twoSidedEvolBack A P (m + 1) n := by
  have hiso : IsKerIsomorphism (twoSidedEvol A n m) (P m) (P n) := by
    rw [← twoSidedEvol_add_one_right A hmn]; exact hiso₂.comp hiso₁
  refine eq_twoSidedEvolBack_of_comp hmn hPn hiso₂ (fun x ↦ ?_) ?_
  · rw [LinearMap.mem_ker]; change P (m + 1) (A m (twoSidedEvolBack A P m n x)) = 0
    have h1 : A m (P m (twoSidedEvolBack A P m n x)) = P (m + 1) (A m _) :=
      DFunLike.congr_fun hcomm _
    have hker : P m (twoSidedEvolBack A P m n x) = 0 :=
      twoSidedEvolBack_apply_mem_ker (by omega) hPn hiso x
    rw [← h1, hker, map_zero]
  · rw [← ContinuousLinearMap.comp_assoc, twoSidedEvol_add_one_right A hmn,
      twoSidedEvol_comp_twoSidedEvolBack (by omega) hPn hiso]
end TwoSidedBackLemmas

end Evolution

/-! ### Section 2: Growth rates, $(\mu, \nu)$-dichotomy predicates, and examples -/

section GrowthRates

/-- A sequence `μ : ℕ → ℝ` is a one-sided growth rate if `0 < μ n`, `μ` is strictly increasing,
and `μ n → +∞` as `n → ∞`. -/
def IsOneSidedGrowthRate (μ : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 < μ n) ∧ StrictMono μ ∧ Tendsto μ atTop atTop
theorem isOneSidedGrowthRate_def (μ : ℕ → ℝ) :
    IsOneSidedGrowthRate μ ↔ (∀ n : ℕ, 0 < μ n) ∧ StrictMono μ ∧ Tendsto μ atTop atTop := Iff.rfl
@[simp, grind =] theorem isOneSidedGrowthRate_iff {μ : ℕ → ℝ} :
    IsOneSidedGrowthRate μ ↔ (∀ n : ℕ, 0 < μ n) ∧ StrictMono μ ∧ Tendsto μ atTop atTop := Iff.rfl

namespace IsOneSidedGrowthRate
variable {μ : ℕ → ℝ}
theorem pos (hμ : IsOneSidedGrowthRate μ) (n : ℕ) : 0 < μ n := hμ.1 n
theorem strictMono (hμ : IsOneSidedGrowthRate μ) : StrictMono μ := hμ.2.1
theorem tendsto_atTop (hμ : IsOneSidedGrowthRate μ) : Tendsto μ atTop atTop := hμ.2.2
theorem monotone (hμ : IsOneSidedGrowthRate μ) : Monotone μ := hμ.strictMono.monotone
theorem lt_of_lt (hμ : IsOneSidedGrowthRate μ) {m n : ℕ} (h : m < n) : μ m < μ n := hμ.strictMono h
theorem le_of_le (hμ : IsOneSidedGrowthRate μ) {m n : ℕ} (h : m ≤ n) : μ m ≤ μ n := hμ.monotone h
theorem div_pos (hμ : IsOneSidedGrowthRate μ) (m n : ℕ) : 0 < μ m / μ n :=
  _root_.div_pos (hμ.pos m) (hμ.pos n)
theorem div_le_one_of_le (hμ : IsOneSidedGrowthRate μ) {m n : ℕ} (h : m ≤ n) : μ m / μ n ≤ 1 :=
  (div_le_one (hμ.pos n)).mpr (hμ.le_of_le h)
theorem one_le_div_of_le (hμ : IsOneSidedGrowthRate μ) {m n : ℕ} (h : m ≤ n) : 1 ≤ μ n / μ m :=
  (one_le_div (hμ.pos m)).mpr (hμ.le_of_le h)
theorem inv_pos (hμ : IsOneSidedGrowthRate μ) (n : ℕ) : 0 < (μ n)⁻¹ := _root_.inv_pos.mpr (hμ.pos n)
end IsOneSidedGrowthRate

/-- A sequence `μ : ℤ → ℝ` is a two-sided growth rate if `0 < μ n`, `μ` is strictly increasing,
`μ n → +∞` as `n → +∞`, and `μ n → 0` as `n → -∞`. -/
def IsTwoSidedGrowthRate (μ : ℤ → ℝ) : Prop :=
  (∀ n : ℤ, 0 < μ n) ∧ StrictMono μ ∧ Tendsto μ atTop atTop ∧ Tendsto μ atBot (𝓝 0)
theorem isTwoSidedGrowthRate_def (μ : ℤ → ℝ) :
    IsTwoSidedGrowthRate μ ↔
      (∀ n : ℤ, 0 < μ n) ∧ StrictMono μ ∧ Tendsto μ atTop atTop ∧ Tendsto μ atBot (𝓝 0) :=
  Iff.rfl
@[simp, grind =] theorem isTwoSidedGrowthRate_iff {μ : ℤ → ℝ} :
    IsTwoSidedGrowthRate μ ↔
      (∀ n : ℤ, 0 < μ n) ∧ StrictMono μ ∧ Tendsto μ atTop atTop ∧ Tendsto μ atBot (𝓝 0) :=
  Iff.rfl

namespace IsTwoSidedGrowthRate
variable {μ : ℤ → ℝ}
theorem pos (hμ : IsTwoSidedGrowthRate μ) (n : ℤ) : 0 < μ n := hμ.1 n
theorem strictMono (hμ : IsTwoSidedGrowthRate μ) : StrictMono μ := hμ.2.1
theorem tendsto_atTop (hμ : IsTwoSidedGrowthRate μ) : Tendsto μ atTop atTop := hμ.2.2.1
theorem tendsto_atBot (hμ : IsTwoSidedGrowthRate μ) : Tendsto μ atBot (𝓝 0) := hμ.2.2.2
theorem monotone (hμ : IsTwoSidedGrowthRate μ) : Monotone μ := hμ.strictMono.monotone
theorem lt_of_lt (hμ : IsTwoSidedGrowthRate μ) {m n : ℤ} (h : m < n) : μ m < μ n := hμ.strictMono h
theorem le_of_le (hμ : IsTwoSidedGrowthRate μ) {m n : ℤ} (h : m ≤ n) : μ m ≤ μ n := hμ.monotone h
theorem div_pos (hμ : IsTwoSidedGrowthRate μ) (m n : ℤ) : 0 < μ m / μ n :=
  _root_.div_pos (hμ.pos m) (hμ.pos n)
theorem div_le_one_of_le (hμ : IsTwoSidedGrowthRate μ) {m n : ℤ} (h : m ≤ n) : μ m / μ n ≤ 1 :=
  (div_le_one (hμ.pos n)).mpr (hμ.le_of_le h)
theorem one_le_div_of_le (hμ : IsTwoSidedGrowthRate μ) {m n : ℤ} (h : m ≤ n) : 1 ≤ μ n / μ m :=
  (one_le_div (hμ.pos m)).mpr (hμ.le_of_le h)
theorem inv_pos (hμ : IsTwoSidedGrowthRate μ) (n : ℤ) : 0 < (μ n)⁻¹ := _root_.inv_pos.mpr (hμ.pos n)
end IsTwoSidedGrowthRate

/-- Crossing index `n₀ = inf {n : ℤ | 1 ≤ μ n}` separating `μ n < 1` from `1 ≤ μ n`. -/
def twoSidedThreshold (μ : ℤ → ℝ) : ℤ := sInf {n : ℤ | 1 ≤ μ n}
theorem twoSidedThreshold_def (μ : ℤ → ℝ) : twoSidedThreshold μ = sInf {n : ℤ | 1 ≤ μ n} := rfl

private lemma bddBelow_one_le_of_isTwoSidedGrowthRate {μ : ℤ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) : BddBelow {n : ℤ | 1 ≤ μ n} := by
  have hev : ∀ᶠ n : ℤ in atBot, μ n < 1 :=
    hμ.tendsto_atBot.eventually (Iio_mem_nhds zero_lt_one)
  rw [eventually_atBot] at hev; obtain ⟨M, hM⟩ := hev
  exact ⟨M, fun n hn ↦ by by_contra hlt; exact (hM n (le_of_not_ge hlt)).not_ge hn⟩

/-- Below `twoSidedThreshold μ`, one has `μ n < 1`. -/
theorem lt_one_of_lt_twoSidedThreshold {μ : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    {n : ℤ} (hn : n < twoSidedThreshold μ) : μ n < 1 := by
  by_contra hle; push Not at hle
  exact hn.not_ge (csInf_le (bddBelow_one_le_of_isTwoSidedGrowthRate hμ) hle)

/-- At and above `twoSidedThreshold μ`, one has `1 ≤ μ n`. -/
theorem one_le_of_twoSidedThreshold_le {μ : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    {n : ℤ} (hn : twoSidedThreshold μ ≤ n) : 1 ≤ μ n := by
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hμ.tendsto_atTop) 1
  exact le_trans (Int.csInf_mem ⟨N, hN N le_rfl⟩ (bddBelow_one_le_of_isTwoSidedGrowthRate hμ))
    (hμ.le_of_le hn)

/-- Uniqueness characterization of `twoSidedThreshold μ`. -/
theorem twoSidedThreshold_eq_of {μ : ℤ → ℝ} {n₀ : ℤ}
    (hlt : ∀ n : ℤ, n < n₀ → μ n < 1) (hle : ∀ n : ℤ, n₀ ≤ n → 1 ≤ μ n) :
    twoSidedThreshold μ = n₀ := by
  have hset : {n : ℤ | 1 ≤ μ n} = Set.Ici n₀ := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    exact ⟨fun hn ↦ by by_contra h; exact (hlt n (not_le.mp h)).not_ge hn, hle n⟩
  rw [twoSidedThreshold, hset, csInf_Ici]

/-- The exponential growth rate `n ↦ exp n` on `ℕ`. -/
def expGrowthRate (n : ℕ) : ℝ := Real.exp n
theorem expGrowthRate_def (n : ℕ) : expGrowthRate n = Real.exp n := rfl
@[simp, grind =] theorem expGrowthRate_apply (n : ℕ) : expGrowthRate n = Real.exp n := rfl
/-- The exponential sequence `n ↦ exp n` is a one-sided growth rate. -/
theorem isOneSidedGrowthRate_expGrowthRate : IsOneSidedGrowthRate expGrowthRate :=
  ⟨fun n ↦ Real.exp_pos n, fun _ _ hmn ↦ Real.exp_lt_exp.mpr (Nat.cast_lt.mpr hmn),
    Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop⟩

/-- The polynomial growth rate `n ↦ 1 + n` on `ℕ`. -/
def polyGrowthRate (n : ℕ) : ℝ := (1 : ℝ) + n
theorem polyGrowthRate_def (n : ℕ) : polyGrowthRate n = (1 : ℝ) + n := rfl
@[simp, grind =] theorem polyGrowthRate_apply (n : ℕ) : polyGrowthRate n = (1 : ℝ) + n := rfl
/-- The polynomial sequence `n ↦ 1 + n` is a one-sided growth rate. -/
theorem isOneSidedGrowthRate_polyGrowthRate : IsOneSidedGrowthRate polyGrowthRate := by
  refine ⟨fun n ↦ add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg n), fun m n hmn ↦ ?_, ?_⟩
  · dsimp [polyGrowthRate]; linarith [Nat.cast_lt (α := ℝ).mpr hmn]
  · exact (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id).comp tendsto_natCast_atTop_atTop

/-- The logarithmic growth rate `n ↦ log (2 + n)` on `ℕ`. -/
def logGrowthRate (n : ℕ) : ℝ := Real.log (2 + n)
theorem logGrowthRate_def (n : ℕ) : logGrowthRate n = Real.log (2 + n) := rfl
@[simp, grind =] theorem logGrowthRate_apply (n : ℕ) : logGrowthRate n = Real.log (2 + n) := rfl
/-- The logarithmic sequence `n ↦ log (2 + n)` is a one-sided growth rate. -/
theorem isOneSidedGrowthRate_logGrowthRate : IsOneSidedGrowthRate logGrowthRate := by
  refine ⟨fun n ↦ Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]), ?_, ?_⟩
  · intro m n hmn
    exact Real.log_lt_log (by positivity) (by linarith [Nat.cast_lt (α := ℝ).mpr hmn])
  · exact Real.tendsto_log_atTop.comp
      ((tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id).comp tendsto_natCast_atTop_atTop)
/-- At `n = 0`, `logGrowthRate 0 = log 2 < 1`. -/
theorem logGrowthRate_zero_lt_one : logGrowthRate 0 < 1 := by
  rw [logGrowthRate_apply, Nat.cast_zero, add_zero, Real.log_lt_iff_lt_exp zero_lt_two]
  linarith [Real.exp_one_gt_d9]
/-- For `1 ≤ n`, `1 ≤ logGrowthRate n = log (2 + n)`. -/
theorem one_le_logGrowthRate {n : ℕ} (hn : 1 ≤ n) : 1 ≤ logGrowthRate n := by
  rw [logGrowthRate_apply, Real.le_log_iff_exp_le (by positivity)]
  have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

end GrowthRates

section Dichotomy

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- Explicit-parameter one-sided `(μ, ν)`-dichotomy for `x_{n+1} = A_n x_n` on `ℕ` relative to
projections `P`, with constants `D > 0` and `lam > 0`. -/
def HasOneSidedMuNuDichotomyWith (A P : ℕ → X →L[𝕜] X) (μ ν : ℕ → ℝ) (D lam : ℝ) : Prop :=
  0 < D ∧ 0 < lam ∧ (∀ n : ℕ, IsIdempotentElem (P n)) ∧
  (∀ n : ℕ, (A n).comp (P n) = (P (n + 1)).comp (A n)) ∧
  (∀ n : ℕ, IsKerIsomorphism (A n) (P n) (P (n + 1))) ∧
  (∀ m n : ℕ, n ≤ m → ‖(oneSidedEvol A m n).comp (P n)‖ ≤ D * ν n * (μ m / μ n) ^ (-lam)) ∧
  (∀ m n : ℕ, m ≤ n → ‖oneSidedEvolBack A P m n‖ ≤ D * ν n * (μ n / μ m) ^ (-lam))
theorem hasOneSidedMuNuDichotomyWith_def (A P : ℕ → X →L[𝕜] X) (μ ν : ℕ → ℝ) (D lam : ℝ) :
    HasOneSidedMuNuDichotomyWith A P μ ν D lam ↔
      0 < D ∧ 0 < lam ∧ (∀ n : ℕ, IsIdempotentElem (P n)) ∧
      (∀ n : ℕ, (A n).comp (P n) = (P (n + 1)).comp (A n)) ∧
      (∀ n : ℕ, IsKerIsomorphism (A n) (P n) (P (n + 1))) ∧
      (∀ m n : ℕ, n ≤ m → ‖(oneSidedEvol A m n).comp (P n)‖ ≤ D * ν n * (μ m / μ n) ^ (-lam)) ∧
      (∀ m n : ℕ, m ≤ n → ‖oneSidedEvolBack A P m n‖ ≤ D * ν n * (μ n / μ m) ^ (-lam)) := Iff.rfl
@[simp, grind =]
theorem hasOneSidedMuNuDichotomyWith_iff {A P : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ} {D lam : ℝ} :
    HasOneSidedMuNuDichotomyWith A P μ ν D lam ↔
      0 < D ∧ 0 < lam ∧ (∀ n : ℕ, IsIdempotentElem (P n)) ∧
      (∀ n : ℕ, (A n).comp (P n) = (P (n + 1)).comp (A n)) ∧
      (∀ n : ℕ, IsKerIsomorphism (A n) (P n) (P (n + 1))) ∧
      (∀ m n : ℕ, n ≤ m → ‖(oneSidedEvol A m n).comp (P n)‖ ≤ D * ν n * (μ m / μ n) ^ (-lam)) ∧
      (∀ m n : ℕ, m ≤ n → ‖oneSidedEvolBack A P m n‖ ≤ D * ν n * (μ n / μ m) ^ (-lam)) := Iff.rfl

namespace HasOneSidedMuNuDichotomyWith
variable {A P : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ} {D lam : ℝ}
theorem D_pos (h : HasOneSidedMuNuDichotomyWith A P μ ν D lam) : 0 < D := h.1
theorem lam_pos (h : HasOneSidedMuNuDichotomyWith A P μ ν D lam) : 0 < lam := h.2.1
theorem proj_idem (h : HasOneSidedMuNuDichotomyWith A P μ ν D lam) (n : ℕ) :
    IsIdempotentElem (P n) := h.2.2.1 n
theorem commute (h : HasOneSidedMuNuDichotomyWith A P μ ν D lam) (n : ℕ) :
    (A n).comp (P n) = (P (n + 1)).comp (A n) := h.2.2.2.1 n
theorem ker_isom (h : HasOneSidedMuNuDichotomyWith A P μ ν D lam) (n : ℕ) :
    IsKerIsomorphism (A n) (P n) (P (n + 1)) := h.2.2.2.2.1 n
theorem stable_bound (h : HasOneSidedMuNuDichotomyWith A P μ ν D lam) {m n : ℕ} (hnm : n ≤ m) :
    ‖(oneSidedEvol A m n).comp (P n)‖ ≤ D * ν n * (μ m / μ n) ^ (-lam) := h.2.2.2.2.2.1 m n hnm
theorem unstable_bound (h : HasOneSidedMuNuDichotomyWith A P μ ν D lam) {m n : ℕ} (hmn : m ≤ n) :
    ‖oneSidedEvolBack A P m n‖ ≤ D * ν n * (μ n / μ m) ^ (-lam) := h.2.2.2.2.2.2 m n hmn
theorem evol_commute (h : HasOneSidedMuNuDichotomyWith A P μ ν D lam) {m n : ℕ} (hnm : n ≤ m) :
    (oneSidedEvol A m n).comp (P n) = (P m).comp (oneSidedEvol A m n) :=
  (oneSidedEvol_commute_proj_iff A P).mp h.commute m n hnm
theorem evol_ker_isom (h : HasOneSidedMuNuDichotomyWith A P μ ν D lam) {m n : ℕ} (hnm : n ≤ m) :
    IsKerIsomorphism (oneSidedEvol A m n) (P n) (P m) :=
  (oneSidedEvol_isKerIsomorphism_iff A P).mp h.ker_isom m n hnm
end HasOneSidedMuNuDichotomyWith

/-- Existence of a one-sided `(μ, ν)`-dichotomy for `x_{n+1} = A_n x_n` on `ℕ`. -/
def AdmitsOneSidedMuNuDichotomy (A : ℕ → X →L[𝕜] X) (μ ν : ℕ → ℝ) : Prop :=
  ∃ (P : ℕ → X →L[𝕜] X) (D lam : ℝ), HasOneSidedMuNuDichotomyWith A P μ ν D lam
theorem admitsOneSidedMuNuDichotomy_def (A : ℕ → X →L[𝕜] X) (μ ν : ℕ → ℝ) :
    AdmitsOneSidedMuNuDichotomy A μ ν ↔
      ∃ (P : ℕ → X →L[𝕜] X) (D lam : ℝ), HasOneSidedMuNuDichotomyWith A P μ ν D lam := Iff.rfl
@[simp, grind =] theorem admitsOneSidedMuNuDichotomy_iff {A : ℕ → X →L[𝕜] X} {μ ν : ℕ → ℝ} :
    AdmitsOneSidedMuNuDichotomy A μ ν ↔
      ∃ (P : ℕ → X →L[𝕜] X) (D lam : ℝ), HasOneSidedMuNuDichotomyWith A P μ ν D lam := Iff.rfl

/-- Explicit-parameter two-sided `(μ, ν)`-dichotomy for `x_{n+1} = A_n x_n` on `ℤ` relative to
projections `P`, with constants `D > 0` and `lam > 0`. -/
def HasTwoSidedMuNuDichotomyWith (A P : ℤ → X →L[𝕜] X) (μ ν : ℤ → ℝ) (D lam : ℝ) : Prop :=
  0 < D ∧ 0 < lam ∧ (∀ n : ℤ, IsIdempotentElem (P n)) ∧
  (∀ n : ℤ, (A n).comp (P n) = (P (n + 1)).comp (A n)) ∧
  (∀ n : ℤ, IsKerIsomorphism (A n) (P n) (P (n + 1))) ∧
  (∀ m n : ℤ, n ≤ m → ‖(twoSidedEvol A m n).comp (P n)‖ ≤ D * ν n * (μ m / μ n) ^ (-lam)) ∧
  (∀ m n : ℤ, m ≤ n → ‖twoSidedEvolBack A P m n‖ ≤ D * ν n * (μ n / μ m) ^ (-lam))
theorem hasTwoSidedMuNuDichotomyWith_def (A P : ℤ → X →L[𝕜] X) (μ ν : ℤ → ℝ) (D lam : ℝ) :
    HasTwoSidedMuNuDichotomyWith A P μ ν D lam ↔
      0 < D ∧ 0 < lam ∧ (∀ n : ℤ, IsIdempotentElem (P n)) ∧
      (∀ n : ℤ, (A n).comp (P n) = (P (n + 1)).comp (A n)) ∧
      (∀ n : ℤ, IsKerIsomorphism (A n) (P n) (P (n + 1))) ∧
      (∀ m n : ℤ, n ≤ m → ‖(twoSidedEvol A m n).comp (P n)‖ ≤ D * ν n * (μ m / μ n) ^ (-lam)) ∧
      (∀ m n : ℤ, m ≤ n → ‖twoSidedEvolBack A P m n‖ ≤ D * ν n * (μ n / μ m) ^ (-lam)) := Iff.rfl
@[simp, grind =]
theorem hasTwoSidedMuNuDichotomyWith_iff {A P : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ} {D lam : ℝ} :
    HasTwoSidedMuNuDichotomyWith A P μ ν D lam ↔
      0 < D ∧ 0 < lam ∧ (∀ n : ℤ, IsIdempotentElem (P n)) ∧
      (∀ n : ℤ, (A n).comp (P n) = (P (n + 1)).comp (A n)) ∧
      (∀ n : ℤ, IsKerIsomorphism (A n) (P n) (P (n + 1))) ∧
      (∀ m n : ℤ, n ≤ m → ‖(twoSidedEvol A m n).comp (P n)‖ ≤ D * ν n * (μ m / μ n) ^ (-lam)) ∧
      (∀ m n : ℤ, m ≤ n → ‖twoSidedEvolBack A P m n‖ ≤ D * ν n * (μ n / μ m) ^ (-lam)) := Iff.rfl

namespace HasTwoSidedMuNuDichotomyWith
variable {A P : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ} {D lam : ℝ}
theorem D_pos (h : HasTwoSidedMuNuDichotomyWith A P μ ν D lam) : 0 < D := h.1
theorem lam_pos (h : HasTwoSidedMuNuDichotomyWith A P μ ν D lam) : 0 < lam := h.2.1
theorem proj_idem (h : HasTwoSidedMuNuDichotomyWith A P μ ν D lam) (n : ℤ) :
    IsIdempotentElem (P n) := h.2.2.1 n
theorem commute (h : HasTwoSidedMuNuDichotomyWith A P μ ν D lam) (n : ℤ) :
    (A n).comp (P n) = (P (n + 1)).comp (A n) := h.2.2.2.1 n
theorem ker_isom (h : HasTwoSidedMuNuDichotomyWith A P μ ν D lam) (n : ℤ) :
    IsKerIsomorphism (A n) (P n) (P (n + 1)) := h.2.2.2.2.1 n
theorem stable_bound (h : HasTwoSidedMuNuDichotomyWith A P μ ν D lam) {m n : ℤ} (hnm : n ≤ m) :
    ‖(twoSidedEvol A m n).comp (P n)‖ ≤ D * ν n * (μ m / μ n) ^ (-lam) := h.2.2.2.2.2.1 m n hnm
theorem unstable_bound (h : HasTwoSidedMuNuDichotomyWith A P μ ν D lam) {m n : ℤ} (hmn : m ≤ n) :
    ‖twoSidedEvolBack A P m n‖ ≤ D * ν n * (μ n / μ m) ^ (-lam) := h.2.2.2.2.2.2 m n hmn
theorem evol_commute (h : HasTwoSidedMuNuDichotomyWith A P μ ν D lam) {m n : ℤ} (hnm : n ≤ m) :
    (twoSidedEvol A m n).comp (P n) = (P m).comp (twoSidedEvol A m n) :=
  (twoSidedEvol_commute_proj_iff A P).mp h.commute m n hnm
theorem evol_ker_isom (h : HasTwoSidedMuNuDichotomyWith A P μ ν D lam) {m n : ℤ} (hnm : n ≤ m) :
    IsKerIsomorphism (twoSidedEvol A m n) (P n) (P m) :=
  (twoSidedEvol_isKerIsomorphism_iff A P).mp h.ker_isom m n hnm
end HasTwoSidedMuNuDichotomyWith

/-- Existence of a two-sided `(μ, ν)`-dichotomy for `x_{n+1} = A_n x_n` on `ℤ`. -/
def AdmitsTwoSidedMuNuDichotomy (A : ℤ → X →L[𝕜] X) (μ ν : ℤ → ℝ) : Prop :=
  ∃ (P : ℤ → X →L[𝕜] X) (D lam : ℝ), HasTwoSidedMuNuDichotomyWith A P μ ν D lam
theorem admitsTwoSidedMuNuDichotomy_def (A : ℤ → X →L[𝕜] X) (μ ν : ℤ → ℝ) :
    AdmitsTwoSidedMuNuDichotomy A μ ν ↔
      ∃ (P : ℤ → X →L[𝕜] X) (D lam : ℝ), HasTwoSidedMuNuDichotomyWith A P μ ν D lam := Iff.rfl
@[simp, grind =] theorem admitsTwoSidedMuNuDichotomy_iff {A : ℤ → X →L[𝕜] X} {μ ν : ℤ → ℝ} :
    AdmitsTwoSidedMuNuDichotomy A μ ν ↔
      ∃ (P : ℤ → X →L[𝕜] X) (D lam : ℝ), HasTwoSidedMuNuDichotomyWith A P μ ν D lam := Iff.rfl

end Dichotomy

/-! ### Section 3: Weighted sequence spaces -/

section WeightedSpaces

/-- Weight `n ↦ (μ n) ^ β` for `ℓ_β^∞(ℕ, X)`. -/
def oneSidedInftyWeight (μ : ℕ → ℝ) (β : ℝ) (n : ℕ) : ℝ := (μ n) ^ β
theorem oneSidedInftyWeight_def (μ : ℕ → ℝ) (β : ℝ) (n : ℕ) :
    oneSidedInftyWeight μ β n = (μ n) ^ β := rfl
theorem oneSidedInftyWeight_pos {μ : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) (β : ℝ) (n : ℕ) :
    0 < oneSidedInftyWeight μ β n := Real.rpow_pos_of_pos (hμ.pos n) β

/-- Weight `n ↦ (μ n) ^ β * ν n` for `ℓ_β^1(ℕ, X)`. -/
def oneSidedOneWeight (μ ν : ℕ → ℝ) (β : ℝ) (n : ℕ) : ℝ := (μ n) ^ β * ν n
theorem oneSidedOneWeight_def (μ ν : ℕ → ℝ) (β : ℝ) (n : ℕ) :
    oneSidedOneWeight μ ν β n = (μ n) ^ β * ν n := rfl
theorem oneSidedOneWeight_pos {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    (hν : ∀ n : ℕ, 1 ≤ ν n) (β : ℝ) (n : ℕ) : 0 < oneSidedOneWeight μ ν β n :=
  mul_pos (Real.rpow_pos_of_pos (hμ.pos n) β) (lt_of_lt_of_le zero_lt_one (hν n))

/-- Weight `n ↦ (μ n) ^ β` for `ℓ_β^∞(ℤ, X)`. -/
def twoSidedInftyWeight (μ : ℤ → ℝ) (β : ℝ) (n : ℤ) : ℝ := (μ n) ^ β
theorem twoSidedInftyWeight_def (μ : ℤ → ℝ) (β : ℝ) (n : ℤ) :
    twoSidedInftyWeight μ β n = (μ n) ^ β := rfl
theorem twoSidedInftyWeight_pos {μ : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (β : ℝ) (n : ℤ) :
    0 < twoSidedInftyWeight μ β n := Real.rpow_pos_of_pos (hμ.pos n) β

/-- Weight `n ↦ (μ n) ^ β * ν n` for `ℓ_β^1(ℤ, X)`. -/
def twoSidedOneWeight (μ ν : ℤ → ℝ) (β : ℝ) (n : ℤ) : ℝ := (μ n) ^ β * ν n
theorem twoSidedOneWeight_def (μ ν : ℤ → ℝ) (β : ℝ) (n : ℤ) :
    twoSidedOneWeight μ ν β n = (μ n) ^ β * ν n := rfl
theorem twoSidedOneWeight_pos {μ ν : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ) (n : ℤ) : 0 < twoSidedOneWeight μ ν β n :=
  mul_pos (Real.rpow_pos_of_pos (hμ.pos n) β) (lt_of_lt_of_le zero_lt_one (hν n))

/-- Weight for the two-sided absolute-value space `ℓ_{β,|·|}^∞(ℤ, X)`. -/
def twoSidedAbsInftyWeight (μ : ℤ → ℝ) (β : ℝ) (n : ℤ) : ℝ :=
  if n < twoSidedThreshold μ then (μ n) ^ |β| else (μ n) ^ (-|β|)
theorem twoSidedAbsInftyWeight_def (μ : ℤ → ℝ) (β : ℝ) (n : ℤ) :
    twoSidedAbsInftyWeight μ β n =
      if n < twoSidedThreshold μ then (μ n) ^ |β| else (μ n) ^ (-|β|) := rfl
theorem twoSidedAbsInftyWeight_pos {μ : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (β : ℝ) (n : ℤ) :
    0 < twoSidedAbsInftyWeight μ β n := by
  by_cases hn : n < twoSidedThreshold μ
  · simp only [twoSidedAbsInftyWeight, hn, ↓reduceIte]; exact Real.rpow_pos_of_pos (hμ.pos n) |β|
  · simp only [twoSidedAbsInftyWeight, hn, ↓reduceIte]; exact Real.rpow_pos_of_pos (hμ.pos n) (-|β|)

/-- For a two-sided growth rate `μ`, `twoSidedAbsInftyWeight μ β n` equals
`min ((μ n) ^ |β|) ((μ n) ^ (-|β|))`. -/
theorem twoSidedAbsInftyWeight_eq_min {μ : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (β : ℝ) (n : ℤ) :
    twoSidedAbsInftyWeight μ β n = min ((μ n) ^ |β|) ((μ n) ^ (-|β|)) := by
  have hexp : -|β| ≤ |β| := neg_le_self (abs_nonneg β)
  by_cases hn : n < twoSidedThreshold μ
  · have hle : (μ n) ^ |β| ≤ (μ n) ^ (-|β|) :=
      Real.rpow_le_rpow_of_exponent_ge (hμ.pos n) (lt_one_of_lt_twoSidedThreshold hμ hn).le hexp
    simp [twoSidedAbsInftyWeight, hn, min_eq_left hle]
  · have hle : (μ n) ^ (-|β|) ≤ (μ n) ^ |β| :=
      Real.rpow_le_rpow_of_exponent_le (one_le_of_twoSidedThreshold_le hμ (not_lt.mp hn)) hexp
    simp [twoSidedAbsInftyWeight, hn, min_eq_right hle]

/-- Weight for the two-sided absolute-value space `ℓ_{β,|·|}^1(ℤ, X)`. -/
def twoSidedAbsOneWeight (μ ν : ℤ → ℝ) (β : ℝ) (n : ℤ) : ℝ :=
  twoSidedAbsInftyWeight μ β n * ν n
theorem twoSidedAbsOneWeight_def (μ ν : ℤ → ℝ) (β : ℝ) (n : ℤ) :
    twoSidedAbsOneWeight μ ν β n = twoSidedAbsInftyWeight μ β n * ν n := rfl
theorem twoSidedAbsOneWeight_pos {μ ν : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ) (n : ℤ) : 0 < twoSidedAbsOneWeight μ ν β n :=
  mul_pos (twoSidedAbsInftyWeight_pos hμ β n) (lt_of_lt_of_le zero_lt_one (hν n))

/-- The one-sided weighted Banach sequence space `ℓ_β^∞(ℕ, X)`. -/
abbrev OneSidedLInfty {μ : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) (β : ℝ)
    (X : Type*) [NormedAddCommGroup X] :=
  WeightedLp ∞ (oneSidedInftyWeight μ β) (oneSidedInftyWeight_pos hμ β) X
/-- The one-sided weighted Banach sequence space `ℓ_β^1(ℕ, X)`. -/
abbrev OneSidedLOne {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) (hν : ∀ n : ℕ, 1 ≤ ν n)
    (β : ℝ) (X : Type*) [NormedAddCommGroup X] :=
  WeightedLp 1 (oneSidedOneWeight μ ν β) (oneSidedOneWeight_pos hμ hν β) X
/-- The closed subspace `ℓ_{β, Z}^∞(ℕ, X) = {x ∈ ℓ_β^∞ | x_0 ∈ Z}` for `Z ≤ X`. -/
abbrev OneSidedLInftySub (𝕜 : Type*) [NormedField 𝕜] {μ : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    (β : ℝ) {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (Z : Submodule 𝕜 X) :
    Submodule 𝕜 (OneSidedLInfty hμ β X) :=
  WeightedLp.coordSubmodule 𝕜 fun n : ℕ ↦ if n = 0 then Z else ⊤
/-- The closed subspace `ℓ_{β, 0}^1(ℕ, X) = {y ∈ ℓ_β^1 | y_0 = 0}`. -/
abbrev OneSidedLOneZero (𝕜 : Type*) [NormedField 𝕜] {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    (hν : ∀ n : ℕ, 1 ≤ ν n) (β : ℝ) (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    Submodule 𝕜 (OneSidedLOne hμ hν β X) :=
  WeightedLp.coordSubmodule 𝕜 fun n : ℕ ↦ if n = 0 then (⊥ : Submodule 𝕜 X) else ⊤
/-- The two-sided weighted Banach sequence space `ℓ_β^∞(ℤ, X)`. -/
abbrev TwoSidedLInfty {μ : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (β : ℝ)
    (X : Type*) [NormedAddCommGroup X] :=
  WeightedLp ∞ (twoSidedInftyWeight μ β) (twoSidedInftyWeight_pos hμ β) X
/-- The two-sided weighted Banach sequence space `ℓ_β^1(ℤ, X)`. -/
abbrev TwoSidedLOne {μ ν : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n)
    (β : ℝ) (X : Type*) [NormedAddCommGroup X] :=
  WeightedLp 1 (twoSidedOneWeight μ ν β) (twoSidedOneWeight_pos hμ hν β) X
/-- The two-sided absolute-value weighted Banach sequence space `ℓ_{β, |·|}^∞(ℤ, X)`. -/
abbrev TwoSidedAbsLInfty {μ : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (β : ℝ)
    (X : Type*) [NormedAddCommGroup X] :=
  WeightedLp ∞ (twoSidedAbsInftyWeight μ β) (twoSidedAbsInftyWeight_pos hμ β) X
/-- The two-sided absolute-value weighted Banach sequence space `ℓ_{β, |·|}^1(ℤ, X)`. -/
abbrev TwoSidedAbsLOne {μ ν : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (hν : ∀ n : ℤ, 1 ≤ ν n)
    (β : ℝ) (X : Type*) [NormedAddCommGroup X] :=
  WeightedLp 1 (twoSidedAbsOneWeight μ ν β) (twoSidedAbsOneWeight_pos hμ hν β) X

section SubspaceClosed
variable {𝕜 : Type*} [NormedField 𝕜] {μ ν : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem mem_oneSidedLInftySub_iff (β : ℝ) (Z : Submodule 𝕜 X) (f : OneSidedLInfty hμ β X) :
    f ∈ OneSidedLInftySub 𝕜 hμ β Z ↔ f 0 ∈ Z := by
  rw [WeightedLp.mem_coordSubmodule_iff]
  refine ⟨fun h ↦ by simpa using h 0, fun h0 n ↦ ?_⟩
  by_cases hn : n = 0 <;> [subst hn; skip] <;> simp [*]

theorem mem_oneSidedLOneZero_iff (hν : ∀ n : ℕ, 1 ≤ ν n) (β : ℝ) (f : OneSidedLOne hμ hν β X) :
    f ∈ OneSidedLOneZero 𝕜 hμ hν β X ↔ f 0 = 0 := by
  rw [WeightedLp.mem_coordSubmodule_iff]
  refine ⟨fun h ↦ by simpa using h 0, fun h0 n ↦ ?_⟩
  by_cases hn : n = 0 <;> [subst hn; skip] <;> simp [*]

/-- `OneSidedLInftySub 𝕜 hμ β Z` is closed in `OneSidedLInfty hμ β X` when `Z` is closed. -/
theorem isClosed_oneSidedLInftySub (β : ℝ) {Z : Submodule 𝕜 X} (hZ : IsClosed (Z : Set X)) :
    IsClosed (OneSidedLInftySub 𝕜 hμ β Z : Set (OneSidedLInfty hμ β X)) := by
  refine WeightedLp.isClosed_coordSubmodule fun n ↦ ?_
  by_cases hn : n = 0 <;> [subst hn; skip] <;> simp [*, isClosed_univ]

/-- Completeness of `OneSidedLInftySub 𝕜 hμ β Z` when `X` is complete and `Z` is closed. -/
theorem completeSpace_oneSidedLInftySub (β : ℝ) [CompleteSpace X] {Z : Submodule 𝕜 X}
    (hZ : IsClosed (Z : Set X)) : CompleteSpace (OneSidedLInftySub 𝕜 hμ β Z) :=
  (isClosed_oneSidedLInftySub hμ β hZ).completeSpace_coe

/-- `OneSidedLOneZero 𝕜 hμ hν β X` is closed in `OneSidedLOne hμ hν β X`. -/
theorem isClosed_oneSidedLOneZero (hν : ∀ n : ℕ, 1 ≤ ν n) (β : ℝ) :
    IsClosed (OneSidedLOneZero 𝕜 hμ hν β X : Set (OneSidedLOne hμ hν β X)) := by
  refine WeightedLp.isClosed_coordSubmodule fun n ↦ ?_
  by_cases hn : n = 0 <;> [subst hn; skip] <;> simp [*, isClosed_univ]

/-- Completeness of `OneSidedLOneZero 𝕜 hμ hν β X` whenever `X` is complete. -/
theorem completeSpace_oneSidedLOneZero (hν : ∀ n : ℕ, 1 ≤ ν n) (β : ℝ) [CompleteSpace X] :
    CompleteSpace (OneSidedLOneZero 𝕜 hμ hν β X) :=
  (isClosed_oneSidedLOneZero hμ hν β).completeSpace_coe
end SubspaceClosed

/-- Norm formula for `TwoSidedAbsLInfty`, matching `‖x‖_{∞, β, |·|}` in Subsection 2.2. -/
theorem twoSidedAbsLInfty_norm_eq_max_ciSup {μ : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (β : ℝ)
    {X : Type*} [NormedAddCommGroup X] (f : TwoSidedAbsLInfty hμ β X) :
    ‖f‖ = max
      (⨆ n : {n : ℤ // n < twoSidedThreshold μ}, (μ n.1) ^ |β| * ‖f n.1‖)
      (⨆ n : {n : ℤ // twoSidedThreshold μ ≤ n}, (μ n.1) ^ (-|β|) * ‖f n.1‖) := by
  let S₁ := ⨆ n : {n : ℤ // n < twoSidedThreshold μ}, (μ n.1) ^ |β| * ‖f n.1‖
  let S₂ := ⨆ n : {n : ℤ // twoSidedThreshold μ ≤ n}, (μ n.1) ^ (-|β|) * ‖f n.1‖
  have hb₁ : BddAbove
      (Set.range fun n : {n : ℤ // n < twoSidedThreshold μ} ↦ (μ n.1) ^ |β| * ‖f n.1‖) :=
    ⟨‖f‖, by rintro _ ⟨n, rfl⟩; simpa [twoSidedAbsInftyWeight, n.2] using
      WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero f n.1⟩
  have hb₂ : BddAbove
      (Set.range fun n : {n : ℤ // twoSidedThreshold μ ≤ n} ↦ (μ n.1) ^ (-|β|) * ‖f n.1‖) := by
    refine ⟨‖f‖, ?_⟩; rintro _ ⟨n, rfl⟩
    have hnot : ¬ n.1 < twoSidedThreshold μ := not_lt.mpr n.2
    simpa [twoSidedAbsInftyWeight, hnot] using
      WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero f n.1
  refine le_antisymm ?_ (max_le (ciSup_le fun n ↦ ?_) (ciSup_le fun n ↦ ?_))
  · have h0 : 0 ≤ max S₁ S₂ := le_trans
      (mul_nonneg (Real.rpow_nonneg (hμ.pos _).le _) (norm_nonneg (f (twoSidedThreshold μ - 1))))
      (le_trans (le_ciSup hb₁ ⟨twoSidedThreshold μ - 1, sub_one_lt _⟩) (le_max_left S₁ S₂))
    refine WeightedLp.norm_le_of_forall_mul_le f h0 fun n ↦ ?_
    by_cases hn : n < twoSidedThreshold μ
    · simpa [twoSidedAbsInftyWeight, hn] using le_trans (le_ciSup hb₁ ⟨n, hn⟩) (le_max_left S₁ S₂)
    · simpa [twoSidedAbsInftyWeight, hn] using
        le_trans (le_ciSup hb₂ ⟨n, not_lt.mp hn⟩) (le_max_right S₁ S₂)
  · simpa [twoSidedAbsInftyWeight, n.2] using
      WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero f n.1
  · have hnot : ¬ n.1 < twoSidedThreshold μ := not_lt.mpr n.2
    simpa [twoSidedAbsInftyWeight, hnot] using
      WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero f n.1

/-- Norm formula for `TwoSidedAbsLOne`, matching `‖x‖_{1, β, |·|}` in Subsection 2.2. -/
theorem twoSidedAbsLOne_norm_eq_tsum_add_tsum {μ ν : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ) {X : Type*} [NormedAddCommGroup X]
    (f : TwoSidedAbsLOne hμ hν β X) :
    ‖f‖ =
      (∑' n : {n : ℤ // n < twoSidedThreshold μ}, (μ n.1) ^ |β| * ν n.1 * ‖f n.1‖) +
      (∑' n : {n : ℤ // twoSidedThreshold μ ≤ n}, (μ n.1) ^ (-|β|) * ν n.1 * ‖f n.1‖) := by
  rw [WeightedLp.norm_eq_tsum_mul_norm_one]
  let s : Set ℤ := {n : ℤ | n < twoSidedThreshold μ}
  rw [← (WeightedLp.summable_mul_norm_one f).tsum_subtype_add_tsum_subtype_compl s]
  congr 1
  · refine tsum_congr fun n ↦ ?_
    have hn : n.1 < twoSidedThreshold μ := n.2
    simp [twoSidedAbsOneWeight, twoSidedAbsInftyWeight, hn, mul_assoc]
  · let e : {n : ℤ // n ∈ sᶜ} ≃ {n : ℤ // twoSidedThreshold μ ≤ n} :=
      Equiv.subtypeEquivRight fun n ↦ by simp [s]
    rw [← e.tsum_eq]; refine tsum_congr fun n ↦ ?_
    have hnot : ¬ n.1 < twoSidedThreshold μ := n.2
    change twoSidedAbsOneWeight μ ν β n.1 * ‖f n.1‖ = (μ n.1) ^ (-|β|) * ν n.1 * ‖f n.1‖
    simp [twoSidedAbsOneWeight, twoSidedAbsInftyWeight, hnot, mul_assoc]

section Inclusions

variable (𝕜 : Type*) [NormedField 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Continuous linear inclusion `OneSidedLInfty hμ β X →L[𝕜] OneSidedLInfty hμ (-β) X` for
`0 ≤ β`, with constant `(μ 0) ^ (-2 * β)`. -/
def oneSidedLInftyInclNeg {μ : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) {β : ℝ} (hβ : 0 ≤ β) :
    OneSidedLInfty hμ β X →L[𝕜] OneSidedLInfty hμ (-β) X :=
  WeightedLp.changeWeight 𝕜 (oneSidedInftyWeight_pos hμ (-β)) (oneSidedInftyWeight_pos hμ β)
    (Real.rpow_nonneg (hμ.pos 0).le (-2 * β)) fun n ↦ by
      rw [oneSidedInftyWeight_def, oneSidedInftyWeight_def, show -β = -2 * β + β by ring,
        Real.rpow_add (hμ.pos n)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (hμ.pos 0) (hμ.le_of_le (Nat.zero_le n)) (by linarith))
        (Real.rpow_nonneg (hμ.pos n).le β)
@[simp, grind =] theorem oneSidedLInftyInclNeg_apply {μ : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    {β : ℝ} (hβ : 0 ≤ β) (f : OneSidedLInfty hμ β X) (n : ℕ) :
    oneSidedLInftyInclNeg 𝕜 hμ hβ f n = f n := rfl

/-- Continuous linear inclusion `OneSidedLInftySub 𝕜 hμ β Z →L[𝕜] OneSidedLInftySub 𝕜 hμ (-β) Z`
for `0 ≤ β` and any one-sided growth rate `μ` (including `μ 0 < 1`). -/
def oneSidedLInftySubInclNeg {μ : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) {β : ℝ} (hβ : 0 ≤ β)
    (Z : Submodule 𝕜 X) : OneSidedLInftySub 𝕜 hμ β Z →L[𝕜] OneSidedLInftySub 𝕜 hμ (-β) Z :=
  ((oneSidedLInftyInclNeg 𝕜 hμ hβ).comp (OneSidedLInftySub 𝕜 hμ β Z).subtypeL).codRestrict
    (OneSidedLInftySub 𝕜 hμ (-β) Z) fun f ↦ by
      rw [mem_oneSidedLInftySub_iff]
      change oneSidedLInftyInclNeg 𝕜 hμ hβ (f : OneSidedLInfty hμ β X) 0 ∈ Z
      rw [oneSidedLInftyInclNeg_apply]
      exact (mem_oneSidedLInftySub_iff hμ β Z (f : OneSidedLInfty hμ β X)).mp f.2
@[simp, grind =] theorem oneSidedLInftySubInclNeg_apply {μ : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ)
    {β : ℝ} (hβ : 0 ≤ β) (Z : Submodule 𝕜 X) (f : OneSidedLInftySub 𝕜 hμ β Z) (n : ℕ) :
    (oneSidedLInftySubInclNeg 𝕜 hμ hβ Z f : OneSidedLInfty hμ (-β) X) n =
      (f : OneSidedLInfty hμ β X) n := rfl

section TwoSidedInclusions
variable {μ : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ)

/-- Continuous linear inclusion `TwoSidedLInfty hμ β X →L[𝕜] TwoSidedAbsLInfty hμ β X`. -/
def twoSidedLInftyToAbs (β : ℝ) : TwoSidedLInfty hμ β X →L[𝕜] TwoSidedAbsLInfty hμ β X :=
  WeightedLp.changeWeight 𝕜 (twoSidedAbsInftyWeight_pos hμ β) (twoSidedInftyWeight_pos hμ β)
    zero_le_one fun n ↦ by
      rw [one_mul, twoSidedAbsInftyWeight_eq_min hμ β n, twoSidedInftyWeight_def]
      rcases le_total 0 β with hβ | hβ <;> simp [abs_of_nonneg, abs_of_nonpos, hβ]
@[simp, grind =] theorem twoSidedLInftyToAbs_apply (β : ℝ) (f : TwoSidedLInfty hμ β X) (n : ℤ) :
    twoSidedLInftyToAbs 𝕜 hμ β f n = f n := rfl

/-- Continuous linear inclusion `TwoSidedLInfty hμ (-β) X →L[𝕜] TwoSidedAbsLInfty hμ β X`. -/
def twoSidedLInftyNegToAbs (β : ℝ) :
    TwoSidedLInfty hμ (-β) X →L[𝕜] TwoSidedAbsLInfty hμ β X :=
  WeightedLp.changeWeight 𝕜 (twoSidedAbsInftyWeight_pos hμ β) (twoSidedInftyWeight_pos hμ (-β))
    zero_le_one fun n ↦ by
      rw [one_mul, twoSidedAbsInftyWeight_eq_min hμ β n, twoSidedInftyWeight_def]
      rcases le_total 0 β with hβ | hβ <;> simp [abs_of_nonneg, abs_of_nonpos, hβ]
@[simp, grind =] theorem twoSidedLInftyNegToAbs_apply (β : ℝ) (f : TwoSidedLInfty hμ (-β) X)
    (n : ℤ) : twoSidedLInftyNegToAbs 𝕜 hμ β f n = f n := rfl

/-- Continuous linear inclusion `TwoSidedLOne hμ hν β X →L[𝕜] TwoSidedAbsLOne hμ hν β X`. -/
def twoSidedLOneToAbs {ν : ℤ → ℝ} (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ) :
    TwoSidedLOne hμ hν β X →L[𝕜] TwoSidedAbsLOne hμ hν β X :=
  WeightedLp.changeWeight 𝕜 (twoSidedAbsOneWeight_pos hμ hν β) (twoSidedOneWeight_pos hμ hν β)
    zero_le_one fun n ↦ by
      rw [one_mul, twoSidedAbsOneWeight_def, twoSidedOneWeight_def,
        twoSidedAbsInftyWeight_eq_min hμ β n]
      refine mul_le_mul_of_nonneg_right ?_ (le_trans zero_le_one (hν n))
      rcases le_total 0 β with hβ | hβ <;> simp [abs_of_nonneg, abs_of_nonpos, hβ]
@[simp, grind =] theorem twoSidedLOneToAbs_apply {ν : ℤ → ℝ} (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ)
    (f : TwoSidedLOne hμ hν β X) (n : ℤ) : twoSidedLOneToAbs 𝕜 hμ hν β f n = f n := rfl

/-- Continuous linear inclusion `TwoSidedLOne hμ hν (-β) X →L[𝕜] TwoSidedAbsLOne hμ hν β X`. -/
def twoSidedLOneNegToAbs {ν : ℤ → ℝ} (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ) :
    TwoSidedLOne hμ hν (-β) X →L[𝕜] TwoSidedAbsLOne hμ hν β X :=
  WeightedLp.changeWeight 𝕜 (twoSidedAbsOneWeight_pos hμ hν β) (twoSidedOneWeight_pos hμ hν (-β))
    zero_le_one fun n ↦ by
      rw [one_mul, twoSidedAbsOneWeight_def, twoSidedOneWeight_def,
        twoSidedAbsInftyWeight_eq_min hμ β n]
      refine mul_le_mul_of_nonneg_right ?_ (le_trans zero_le_one (hν n))
      rcases le_total 0 β with hβ | hβ <;> simp [abs_of_nonneg, abs_of_nonpos, hβ]
@[simp, grind =] theorem twoSidedLOneNegToAbs_apply {ν : ℤ → ℝ} (hν : ∀ n : ℤ, 1 ≤ ν n)
    (β : ℝ) (f : TwoSidedLOne hμ hν (-β) X) (n : ℤ) :
    twoSidedLOneNegToAbs 𝕜 hμ hν β f n = f n := rfl
end TwoSidedInclusions

end Inclusions

section InclusionNorms

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

theorem norm_oneSidedLInftyInclNeg_le {μ : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) {β : ℝ}
    (hβ : 0 ≤ β) :
    ‖(oneSidedLInftyInclNeg 𝕜 hμ hβ :
      OneSidedLInfty hμ β X →L[𝕜] OneSidedLInfty hμ (-β) X)‖ ≤ (μ 0) ^ (-2 * β) :=
  WeightedLp.norm_changeWeight_le 𝕜 _ _ _ _

theorem norm_oneSidedLInftySubInclNeg_le {μ : ℕ → ℝ} (hμ : IsOneSidedGrowthRate μ) {β : ℝ}
    (hβ : 0 ≤ β) (Z : Submodule 𝕜 X) :
    ‖oneSidedLInftySubInclNeg 𝕜 hμ hβ Z‖ ≤ (μ 0) ^ (-2 * β) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (hμ.pos 0).le _) fun f ↦ ?_
  have h1 : ‖oneSidedLInftySubInclNeg 𝕜 hμ hβ Z f‖ =
      ‖oneSidedLInftyInclNeg 𝕜 hμ hβ (f : OneSidedLInfty hμ β X)‖ := rfl
  have h2 : ‖(f : OneSidedLInfty hμ β X)‖ = ‖f‖ := rfl
  rw [h1]; refine ((oneSidedLInftyInclNeg 𝕜 hμ hβ (X := X)).le_opNorm _).trans ?_
  rw [h2]
  exact mul_le_mul_of_nonneg_right (norm_oneSidedLInftyInclNeg_le 𝕜 hμ hβ) (norm_nonneg f)

section TwoSidedInclusionNorms
variable {μ : ℤ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
theorem norm_twoSidedLInftyToAbs_le (β : ℝ) :
    ‖(twoSidedLInftyToAbs 𝕜 hμ β :
      TwoSidedLInfty hμ β X →L[𝕜] TwoSidedAbsLInfty hμ β X)‖ ≤ 1 :=
  WeightedLp.norm_changeWeight_le 𝕜 _ _ _ _
theorem norm_twoSidedLInftyNegToAbs_le (β : ℝ) :
    ‖(twoSidedLInftyNegToAbs 𝕜 hμ β :
      TwoSidedLInfty hμ (-β) X →L[𝕜] TwoSidedAbsLInfty hμ β X)‖ ≤ 1 :=
  WeightedLp.norm_changeWeight_le 𝕜 _ _ _ _
theorem norm_twoSidedLOneToAbs_le {ν : ℤ → ℝ} (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ) :
    ‖(twoSidedLOneToAbs 𝕜 hμ hν β :
      TwoSidedLOne hμ hν β X →L[𝕜] TwoSidedAbsLOne hμ hν β X)‖ ≤ 1 :=
  WeightedLp.norm_changeWeight_le 𝕜 _ _ _ _
theorem norm_twoSidedLOneNegToAbs_le {ν : ℤ → ℝ} (hν : ∀ n : ℤ, 1 ≤ ν n) (β : ℝ) :
    ‖(twoSidedLOneNegToAbs 𝕜 hμ hν β :
      TwoSidedLOne hμ hν (-β) X →L[𝕜] TwoSidedAbsLOne hμ hν β X)‖ ≤ 1 :=
  WeightedLp.norm_changeWeight_le 𝕜 _ _ _ _
end TwoSidedInclusionNorms

end InclusionNorms

end WeightedSpaces

end Papers.arxiv_2406_04126
