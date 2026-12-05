module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. P. Burskii, "On differential operators
   and linear differential equations on torus", arXiv:2407.01632,
   https://arxiv.org/abs/2407.01632. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01632.FunctionSpaces
public import Mathlib.Order.CompleteBooleanAlgebra

import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Finsupp.Span

/-!
# Linear Sections, Frame Structure, Duality, and Convolution on Formal Series

This module formalizes under standard Lean axioms the regularity preorder on formal Fourier
series, the complete lattice and frame structure on linear sections, canonical function-space
sections, sequence-pairing duality, and convolution of linear sections from Section 2.4 of
V. P. Burskii, *"On differential operators and linear differential equations on torus"*
(`arXiv:2407.01632`).

## Main declarations

* `Papers.«arxiv-2407.01632».MoreRegular`, `Papers.«arxiv-2407.01632».expShift`: regularity
  preorder on `FormalSeries` and frequency-shift multiplication by $e^{i n x}$.
* `Papers.«arxiv-2407.01632».LinearSection`, `Papers.«arxiv-2407.01632».principalSection`,
  `Papers.«arxiv-2407.01632».linSecClosure`: linear sections of `FormalSeries` with their
  `CompleteLattice` and `Order.Frame` instances, principal sections, and minimal closures.
* `Papers.«arxiv-2407.01632».sobolevSection`, `Papers.«arxiv-2407.01632».hInftySection`,
  `Papers.«arxiv-2407.01632».hNegInftySection`, `Papers.«arxiv-2407.01632».analyticSection`,
  `Papers.«arxiv-2407.01632».analyticDualSection`, `Papers.«arxiv-2407.01632».factorialL1Section`,
  `Papers.«arxiv-2407.01632».factorialDualSection`: canonical function spaces as linear sections.
* `Papers.«arxiv-2407.01632».sectionDual`, `Papers.«arxiv-2407.01632».sectionConv`,
  `Papers.«arxiv-2407.01632».sectionDual_twice_hyperplane_ne`: duality pairing,
  associative/commutative/distributive convolution on `LinearSection`, and non-reflexivity.

## Source correspondence

* `main.tex` (Section 2.4, lines 394–435 and 497–513):
  * Regularity order and linear sections: `MoreRegular`, `LinearSection`, `principalSection`,
    `sectionDual`, `sectionConv`
  * Sobolev duality: `sectionDual_sobolevSection`, `sectionDual_hNegInftySection`
  * Non-reflexivity counterexamples for `Remark 2` (line 507): `sectionDual_twice_bot_ne_bot`,
    `sectionDual_twice_hyperplane_ne`. Defining `MoreRegular` via bounded complex multipliers
    ensures complex linearity and spectral differentiation invariance (`MoreRegular.smul`,
    `MoreRegular.polyOp`).
-/

public section

noncomputable section

open Complex Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2407_01632

/-! ### 1. Regularity Preorder on Formal Series -/

section RegularityPreorder

/-- Regularity preorder on formal Fourier series: `MoreRegular u v` holds when
`∃ C : ℝ, 0 < C ∧ ∀ k : Fin 2 → ℤ, ‖u k‖ ≤ C * ‖v k‖`. -/
def MoreRegular (u v : FormalSeries) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : Fin 2 → ℤ, ‖u k‖ ≤ C * ‖v k‖

/-- Definitional unfolding of `MoreRegular`. -/
theorem moreRegular_def (u v : FormalSeries) :
    MoreRegular u v ↔ ∃ C : ℝ, 0 < C ∧ ∀ k : Fin 2 → ℤ, ‖u k‖ ≤ C * ‖v k‖ := by rfl

/-- Convolution characterization: `MoreRegular u v` iff `u = seriesConv v h` for some
uniformly bounded `h : FormalSeries`. -/
theorem moreRegular_iff_exists_seriesConv (u v : FormalSeries) :
    MoreRegular u v ↔
      ∃ h : FormalSeries, (∃ C : ℝ, ∀ k : Fin 2 → ℤ, ‖h k‖ ≤ C) ∧ u = seriesConv v h := by
  classical
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨fun k ↦ if v k = 0 then 0 else u k / v k, ⟨C, fun k ↦ ?_⟩, funext fun k ↦ ?_⟩
    · by_cases hvk : v k = 0
      · simp [hvk, hC.le]
      · simp only [hvk, ↓reduceIte, norm_div]; exact (div_le_iff₀ (norm_pos_iff.2 hvk)).2 (h k)
    · by_cases hvk : v k = 0
      · simp [hvk, norm_le_zero_iff.1 (by simpa [hvk] using h k)]
      · simp [hvk, seriesConv_apply, mul_div_cancel₀ _ hvk]
  · rintro ⟨h, ⟨C, hC⟩, rfl⟩; refine ⟨max C 1, by positivity, fun k ↦ ?_⟩
    rw [seriesConv_apply, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC k).trans (le_max_left C 1)) (norm_nonneg _)
/-- Reflexivity of `MoreRegular`. -/
theorem moreRegular_refl (u : FormalSeries) : MoreRegular u u :=
  ⟨1, zero_lt_one, fun k ↦ by rw [one_mul]⟩
/-- Transitivity of `MoreRegular`. -/
theorem moreRegular_trans {u v w : FormalSeries}
    (huv : MoreRegular u v) (hvw : MoreRegular v w) : MoreRegular u w := by
  rcases huv with ⟨C₁, hC₁, h₁⟩; rcases hvw with ⟨C₂, hC₂, h₂⟩
  exact ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun k ↦ (h₁ k).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h₂ k) hC₁.le)⟩
/-- `0` is more regular than every formal series. -/
theorem zero_moreRegular (u : FormalSeries) : MoreRegular 0 u := ⟨1, zero_lt_one, fun _ ↦ by simp⟩
/-- A series is more regular than `0` iff it equals `0`. -/
@[simp] theorem moreRegular_zero_iff {u : FormalSeries} : MoreRegular u 0 ↔ u = 0 :=
  ⟨fun ⟨_, _, h⟩ ↦ funext fun k ↦ norm_le_zero_iff.1 (by simpa using h k),
   fun h ↦ h ▸ zero_moreRegular 0⟩
/-- `MoreRegular` with fixed right-hand side is closed under addition. -/
theorem MoreRegular.add {u₁ u₂ v : FormalSeries}
    (h₁ : MoreRegular u₁ v) (h₂ : MoreRegular u₂ v) : MoreRegular (u₁ + u₂) v := by
  rcases h₁ with ⟨C₁, hC₁, hu₁⟩; rcases h₂ with ⟨C₂, hC₂, hu₂⟩
  exact ⟨C₁ + C₂, add_pos hC₁ hC₂, fun k ↦ (norm_add_le _ _).trans
    (by rw [add_mul]; exact add_le_add (hu₁ k) (hu₂ k))⟩
/-- `MoreRegular` is closed under complex scalar multiplication on the left. -/
theorem MoreRegular.smul (c : ℂ) {u v : FormalSeries} (h : MoreRegular u v) :
    MoreRegular (c • u) v := by
  rcases h with ⟨C, hC, hu⟩
  refine ⟨(‖c‖ + 1) * C, mul_pos (by positivity) hC, fun k ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hu k) (norm_nonneg _)).trans
    (by nlinarith [norm_nonneg (v k), hC.le])
/-- Scalar multiplication is more regular than the original series. -/
theorem moreRegular_smul_self (c : ℂ) (u : FormalSeries) : MoreRegular (c • u) u :=
  (moreRegular_refl u).smul c
/-- `MoreRegular` is closed under negation. -/
theorem MoreRegular.neg {u v : FormalSeries} (h : MoreRegular u v) : MoreRegular (-u) v := by
  simpa only [neg_one_smul] using h.smul (-1)
/-- `MoreRegular` is compatible with `seriesConv`. -/
theorem MoreRegular.seriesConv {u₁ u₂ v₁ v₂ : FormalSeries}
    (hu : MoreRegular u₁ u₂) (hv : MoreRegular v₁ v₂) :
    MoreRegular (seriesConv u₁ v₁) (seriesConv u₂ v₂) := by
  rcases hu with ⟨C₁, hC₁, h₁⟩; rcases hv with ⟨C₂, hC₂, h₂⟩
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun k ↦ ?_⟩
  simp only [seriesConv_apply, norm_mul]
  exact (mul_le_mul (h₁ k) (h₂ k) (norm_nonneg _)
    (mul_nonneg hC₁.le (norm_nonneg _))).trans_eq (by ring)
/-- Spectral partial differentiation `partialDeriv1` preserves `MoreRegular`. -/
theorem MoreRegular.partialDeriv1 {u v : FormalSeries} (h : MoreRegular u v) :
    MoreRegular (Papers.arxiv_2407_01632.partialDeriv1 u)
      (Papers.arxiv_2407_01632.partialDeriv1 v) := by
  rcases h with ⟨C, hC, hu⟩
  refine ⟨C, hC, fun k ↦ ?_⟩; simp only [partialDeriv1_apply, norm_mul]
  exact (mul_le_mul_of_nonneg_left (hu k)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
/-- Spectral partial differentiation `partialDeriv2` preserves `MoreRegular`. -/
theorem MoreRegular.partialDeriv2 {u v : FormalSeries} (h : MoreRegular u v) :
    MoreRegular (Papers.arxiv_2407_01632.partialDeriv2 u)
      (Papers.arxiv_2407_01632.partialDeriv2 v) := by
  rcases h with ⟨C, hC, hu⟩
  refine ⟨C, hC, fun k ↦ ?_⟩; simp only [partialDeriv2_apply, norm_mul]
  exact (mul_le_mul_of_nonneg_left (hu k)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
/-- Constant-coefficient differential operators `polyOp P` preserve `MoreRegular`. -/
theorem MoreRegular.polyOp (P : MvPolynomial (Fin 2) ℂ) {u v : FormalSeries} (h : MoreRegular u v) :
    MoreRegular (Papers.arxiv_2407_01632.polyOp P u)
      (Papers.arxiv_2407_01632.polyOp P v) := by
  rcases h with ⟨C, hC, hu⟩
  refine ⟨C, hC, fun k ↦ ?_⟩; rw [polyOp_apply, polyOp_apply, norm_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left (hu k) (norm_nonneg _)).trans_eq (by ring)
/-- A unit Fourier monomial `Pi.single k 1` is more regular than `v` iff `v k ≠ 0`. -/
@[simp] theorem moreRegular_single_iff (k : Fin 2 → ℤ) (v : FormalSeries) :
    MoreRegular (Pi.single k 1) v ↔ v k ≠ 0 := by
  classical
  constructor
  · rintro ⟨_, _, h⟩ hvk
    have h1 := h k; simp only [Pi.single_eq_same, norm_one, hvk, norm_zero, mul_zero] at h1
    linarith
  · intro hvk; refine ⟨‖v k‖⁻¹, inv_pos.2 (norm_pos_iff.2 hvk), fun j ↦ ?_⟩
    by_cases hjk : j = k
    · subst hjk; simp [Pi.single_eq_same, inv_mul_cancel₀ (norm_ne_zero_iff.2 hvk)]
    · simp [Pi.single_eq_of_ne hjk, mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _)]

/-- Multiplication of a formal trigonometric series by `e^{i n x}` (`k ↦ k - n`). -/
def expShift (n : Fin 2 → ℤ) (u : FormalSeries) : FormalSeries := fun k ↦ u (k - n)
/-- Definitional unfolding of `expShift`. -/
theorem expShift_def (n : Fin 2 → ℤ) (u : FormalSeries) :
    expShift n u = fun k ↦ u (k - n) := by rfl
/-- Pointwise evaluation of `expShift`. -/
@[simp] theorem expShift_apply (n : Fin 2 → ℤ) (u : FormalSeries) (k : Fin 2 → ℤ) :
    expShift n u k = u (k - n) := by rfl
/-- `expShift 0` is the identity. -/
@[simp] theorem expShift_zero (u : FormalSeries) : expShift 0 u = u := by ext k; simp
/-- Additivity of `expShift` in the series argument. -/
theorem expShift_add_fun (n : Fin 2 → ℤ) (u v : FormalSeries) :
    expShift n (u + v) = expShift n u + expShift n v := by ext k; simp
/-- Scalar homogeneity of `expShift` in the series argument. -/
theorem expShift_smul_fun (n : Fin 2 → ℤ) (c : ℂ) (u : FormalSeries) :
    expShift n (c • u) = c • expShift n u := by ext k; simp
/-- `expShift n` preserves `MoreRegular`. -/
theorem MoreRegular.expShift (n : Fin 2 → ℤ) {u v : FormalSeries}
    (h : MoreRegular u v) : MoreRegular (expShift n u) (expShift n v) := by
  rcases h with ⟨C, hC, hu⟩; exact ⟨C, hC, fun k ↦ hu (k - n)⟩

end RegularityPreorder

/-! ### 2. Linear Sections, Complete Lattice, and Frame Structure -/

section LinearSectionLattice

/-- A linear section of `FormalSeries`: a complex linear subspace closed downward under
`MoreRegular`. -/
structure LinearSection where
  /-- Underlying `ℂ`-submodule of `FormalSeries`. -/
  toSubmodule : Submodule ℂ FormalSeries
  /-- Downward closure under `MoreRegular`. -/
  downward' : ∀ {u v : FormalSeries}, v ∈ toSubmodule → MoreRegular u v → u ∈ toSubmodule

namespace LinearSection

noncomputable instance instSetLike : SetLike LinearSection FormalSeries where
  coe α := α.toSubmodule
  coe_injective := by rintro ⟨A, _⟩ ⟨B, _⟩ h; congr 1; exact SetLike.coe_injective h

noncomputable instance instPartialOrder : PartialOrder LinearSection := .ofSetLike LinearSection

/-- Extensionality for linear sections by membership. -/
@[ext]
theorem ext {α β : LinearSection} (h : ∀ u, u ∈ α ↔ u ∈ β) : α = β := SetLike.ext h

/-- Membership in `α.toSubmodule` coincides with membership in `α`. -/
@[simp]
theorem mem_toSubmodule {α : LinearSection} {u : FormalSeries} : u ∈ α.toSubmodule ↔ u ∈ α :=
  Iff.rfl

/-- Downward closure of a linear section under `MoreRegular`. -/
theorem downward {α : LinearSection} {u v : FormalSeries}
    (hv : v ∈ α) (huv : MoreRegular u v) : u ∈ α := α.downward' hv huv

/-- `0` belongs to every linear section. -/
theorem zero_mem (α : LinearSection) : (0 : FormalSeries) ∈ α := α.toSubmodule.zero_mem

/-- Closure under addition. -/
theorem add_mem {α : LinearSection} {u v : FormalSeries} (hu : u ∈ α) (hv : v ∈ α) :
    u + v ∈ α := α.toSubmodule.add_mem hu hv

/-- Closure under complex scalar multiplication. -/
theorem smul_mem {α : LinearSection} (c : ℂ) {u : FormalSeries} (hu : u ∈ α) :
    c • u ∈ α := α.toSubmodule.smul_mem c hu

/-- If `v ∈ α` has nonzero `k`-th coefficient, then `Pi.single k 1 ∈ α`. -/
theorem single_mem_of_ne_zero {α : LinearSection} {v : FormalSeries} (hv : v ∈ α)
    {k : Fin 2 → ℤ} (hvk : v k ≠ 0) : Pi.single k (1 : ℂ) ∈ α :=
  α.downward hv ((moreRegular_single_iff k v).2 hvk)

/-- Closure of the sum of two downward-closed submodules under `MoreRegular`. -/
theorem downward_sup_aux {M₁ M₂ : Submodule ℂ FormalSeries}
    (h₁ : ∀ {u v : FormalSeries}, v ∈ M₁ → MoreRegular u v → u ∈ M₁)
    (h₂ : ∀ {u v : FormalSeries}, v ∈ M₂ → MoreRegular u v → u ∈ M₂) :
    ∀ {w v : FormalSeries}, v ∈ M₁ ⊔ M₂ → MoreRegular w v → w ∈ M₁ ⊔ M₂ := by
  classical
  rintro w v hv ⟨C, hC, hw⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 hv
  let w₁ : FormalSeries := fun k ↦ if u₁ k + u₂ k = 0 then 0 else (u₁ k / (u₁ k + u₂ k)) * w k
  let w₂ : FormalSeries := fun k ↦ if u₁ k + u₂ k = 0 then 0 else (u₂ k / (u₁ k + u₂ k)) * w k
  have hpart (a : FormalSeries) : MoreRegular
      (fun k ↦ if u₁ k + u₂ k = 0 then 0 else (a k / (u₁ k + u₂ k)) * w k) a := ⟨C, hC, fun k ↦ by
    by_cases hs : u₁ k + u₂ k = 0
    · simp [hs, mul_nonneg hC.le (norm_nonneg _)]
    · have hp : 0 < ‖u₁ k + u₂ k‖ := norm_pos_iff.2 hs
      simp only [hs, ↓reduceIte, norm_mul, norm_div]
      calc (‖a k‖ / ‖u₁ k + u₂ k‖) * ‖w k‖
          ≤ (‖a k‖ / ‖u₁ k + u₂ k‖) * (C * ‖u₁ k + u₂ k‖) :=
            mul_le_mul_of_nonneg_left (hw k) (by positivity)
        _ = C * ‖a k‖ := by field_simp [hp.ne']⟩
  have hsum : w₁ + w₂ = w := by
    ext k; by_cases hs : u₁ k + u₂ k = 0
    · simp [w₁, w₂, hs, norm_le_zero_iff.1 (by simpa [hs] using hw k)]
    · simp only [Pi.add_apply, w₁, w₂, hs, ↓reduceIte]; field_simp [hs]
  rw [← hsum]; exact Submodule.add_mem_sup (h₁ hu₁ (hpart u₁)) (h₂ hu₂ (hpart u₂))

/-- Closure of a finite supremum of downward-closed submodules under `MoreRegular`. -/
theorem downward_biSup_aux (F : Finset (Submodule ℂ FormalSeries))
    (hF : ∀ M ∈ F, ∀ {u v : FormalSeries}, v ∈ M → MoreRegular u v → u ∈ M) :
    ∀ {w v : FormalSeries}, v ∈ ⨆ M ∈ F, M → MoreRegular w v → w ∈ ⨆ M ∈ F, M := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      intro w v hv hw
      simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hv ⊢
      subst hv; exact moreRegular_zero_iff.1 hw
  | @insert M F _ ih =>
      intro w v hv hw
      have hM : ∀ {u v}, v ∈ M → MoreRegular u v → u ∈ M := hF M (Finset.mem_insert_self _ _)
      have hF' : ∀ {u v}, v ∈ ⨆ N ∈ F, N → MoreRegular u v → u ∈ ⨆ N ∈ F, N :=
        ih fun N hN ↦ hF N (Finset.mem_insert_of_mem hN)
      have heq : (⨆ N ∈ insert M F, N) = M ⊔ (⨆ N ∈ F, N) := by
        simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
      rw [heq] at hv ⊢; exact downward_sup_aux hM hF' hv hw

/-- Complete lattice instance on `LinearSection`. -/
noncomputable instance instCompleteLattice : CompleteLattice LinearSection where
  sup α β := ⟨α.toSubmodule ⊔ β.toSubmodule, downward_sup_aux α.downward β.downward⟩
  le_sup_left _ _ _ hu := Submodule.mem_sup_left hu
  le_sup_right _ _ _ hu := Submodule.mem_sup_right hu
  sup_le _ _ _ h₁ h₂ _ hu := by
    rcases Submodule.mem_sup.1 hu with ⟨a, ha, b, hb, rfl⟩; exact add_mem (h₁ ha) (h₂ hb)
  inf α β := ⟨α.toSubmodule ⊓ β.toSubmodule,
    fun ⟨h₁, h₂⟩ huv ↦ ⟨α.downward h₁ huv, β.downward h₂ huv⟩⟩
  inf_le_left _ _ _ hu := hu.1
  inf_le_right _ _ _ hu := hu.2
  le_inf _ _ _ h₁ h₂ _ hu := ⟨h₁ hu, h₂ hu⟩
  sSup S := ⟨sSup (toSubmodule '' S), fun hv huv ↦ by
    rw [Submodule.mem_sSup_iff_exists_finset] at hv ⊢
    rcases hv with ⟨F, hFS, hvF⟩
    refine ⟨F, hFS, downward_biSup_aux F (fun M hM ↦ ?_) hvF huv⟩
    rcases hFS hM with ⟨α, _, rfl⟩; exact α.downward⟩
  isLUB_sSup S := ⟨fun α hα _ hu ↦ by
      change _ ∈ sSup (toSubmodule '' S)
      exact Submodule.mem_sSup_of_mem (Set.mem_image_of_mem toSubmodule hα) hu,
    fun β hβ _ hu ↦ by
      change _ ∈ sSup (toSubmodule '' S) at hu
      rw [Submodule.mem_sSup_iff_exists_finset] at hu; rcases hu with ⟨F, hFS, huF⟩
      have hle : (⨆ M ∈ F, M) ≤ β.toSubmodule := by
        refine iSup₂_le fun M hM ↦ ?_; rcases hFS hM with ⟨α, hα, rfl⟩; exact hβ hα
      exact hle huF⟩
  sInf S := ⟨sInf (toSubmodule '' S), fun hv huv ↦ by
    rw [Submodule.mem_sInf] at hv ⊢
    rintro M ⟨α, hα, rfl⟩; exact α.downward (hv _ ⟨α, hα, rfl⟩) huv⟩
  isGLB_sInf S := ⟨fun α hα _ hu ↦ by
      change _ ∈ sInf (toSubmodule '' S) at hu
      exact (Submodule.mem_sInf.1 hu) _ ⟨α, hα, rfl⟩,
    fun β hβ _ hu ↦ by
      change _ ∈ sInf (toSubmodule '' S)
      exact Submodule.mem_sInf.2 fun _ ⟨α, hα, hM⟩ ↦ hM ▸ hβ hα hu⟩
  top := ⟨⊤, fun _ _ ↦ Submodule.mem_top⟩
  le_top _ _ _ := Submodule.mem_top
  bot := ⟨⊥, fun hv huv ↦ by
    rw [Submodule.mem_bot] at hv ⊢; subst hv; exact moreRegular_zero_iff.1 huv⟩
  bot_le _ _ hu := by
    change _ ∈ (⊥ : Submodule ℂ FormalSeries) at hu
    rw [Submodule.mem_bot] at hu; subst hu; exact zero_mem _

/-- Order characterization on `LinearSection`. -/
theorem le_def {α β : LinearSection} : α ≤ β ↔ ∀ ⦃u : FormalSeries⦄, u ∈ α → u ∈ β := Iff.rfl
/-- Membership in `⊥ : LinearSection`. -/
@[simp] theorem mem_bot {u : FormalSeries} : u ∈ (⊥ : LinearSection) ↔ u = 0 := Submodule.mem_bot ℂ
/-- Membership in `⊤ : LinearSection`. -/
@[simp] theorem mem_top {u : FormalSeries} : u ∈ (⊤ : LinearSection) := Submodule.mem_top
/-- Membership in `α ⊓ β`. -/
@[simp] theorem mem_inf {α β : LinearSection} {u : FormalSeries} :
    u ∈ α ⊓ β ↔ u ∈ α ∧ u ∈ β := Submodule.mem_inf
/-- Membership in `α ⊔ β`. -/
theorem mem_sup {α β : LinearSection} {u : FormalSeries} :
    u ∈ α ⊔ β ↔ ∃ a ∈ α, ∃ b ∈ β, a + b = u := Submodule.mem_sup
/-- Membership in `sInf S`. -/
@[simp] theorem mem_sInf {S : Set LinearSection} {u : FormalSeries} :
    u ∈ sInf S ↔ ∀ α ∈ S, u ∈ α := by
  change u ∈ sInf (toSubmodule '' S) ↔ ∀ α ∈ S, u ∈ α
  rw [Submodule.mem_sInf]
  exact ⟨fun h α hα ↦ h _ ⟨α, hα, rfl⟩, fun h _ ⟨α, hα, hM⟩ ↦ hM ▸ h α hα⟩
/-- Membership in `sSup S` via finite sums of elements in `S`. -/
theorem mem_sSup_iff_exists_finset {S : Set LinearSection} {u : FormalSeries} :
    u ∈ sSup S ↔ ∃ F : Finset LinearSection, (F : Set LinearSection) ⊆ S ∧
      u ∈ ⨆ α ∈ F, α.toSubmodule := by
  classical
  change u ∈ sSup (toSubmodule '' S) ↔ _; rw [Submodule.mem_sSup_iff_exists_finset]
  constructor
  · rintro ⟨G, hGS, huG⟩
    choose g hgS hg_eq using fun M (hM : M ∈ G) ↦ hGS hM
    let F : Finset LinearSection := G.attach.image fun M ↦ g M.1 M.2
    refine ⟨F, fun α hα ↦ ?_, ?_⟩
    · simp only [Finset.mem_coe, F, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at hα
      rcases hα with ⟨M, hM, rfl⟩; exact hgS M hM
    · have hle : (⨆ M ∈ G, M) ≤ ⨆ α ∈ F, α.toSubmodule := by
        refine iSup₂_le fun M hM ↦ ?_; rw [← hg_eq M hM]
        exact le_iSup₂ (f := fun α (_ : α ∈ F) ↦ α.toSubmodule) (g M hM)
          (Finset.mem_image.2 ⟨⟨M, hM⟩, Finset.mem_attach _ _, rfl⟩)
      exact hle huG
  · rintro ⟨F, hFS, huF⟩
    refine ⟨F.image toSubmodule, fun M hM ↦ ?_, ?_⟩
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hM
      rcases hM with ⟨α, hα, rfl⟩; exact ⟨α, hFS hα, rfl⟩
    · have hle : (⨆ α ∈ F, α.toSubmodule) ≤ ⨆ M ∈ F.image toSubmodule, M :=
        iSup₂_le fun α hα ↦ le_iSup₂ (f := fun M (_ : M ∈ F.image toSubmodule) ↦ M) α.toSubmodule
          (Finset.mem_image_of_mem _ hα)
      exact hle huF

/-- Complete Heyting algebra / frame structure on `LinearSection`. -/
noncomputable instance instFrame : Order.Frame LinearSection :=
  Order.Frame.ofMinimalAxioms ⟨by
    classical
    intro α S w hw; obtain ⟨hwα, hwS⟩ := mem_inf.1 hw
    rw [mem_sSup_iff_exists_finset] at hwS; rcases hwS with ⟨F, hFS, hwF⟩
    by_cases hF : F = ∅
    · subst hF; simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hwF
      subst hwF; exact zero_mem _
    have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.2 hF
    rw [Submodule.mem_iSup_finset_iff_exists_sum] at hwF; rcases hwF with ⟨μ, hμ⟩
    let dom : (Fin 2 → ℤ) → LinearSection := fun k ↦
      (F.exists_max_image (fun β : LinearSection ↦ ‖(μ β : FormalSeries) k‖) hFne).choose
    have hdom_mem : ∀ k, dom k ∈ F := fun k ↦
      (F.exists_max_image (fun β : LinearSection ↦ ‖(μ β : FormalSeries) k‖) hFne).choose_spec.1
    have hdom_max : ∀ k, ∀ β ∈ F,
        ‖(μ β : FormalSeries) k‖ ≤ ‖(μ (dom k) : FormalSeries) k‖ := fun k ↦
      (F.exists_max_image (fun β : LinearSection ↦ ‖(μ β : FormalSeries) k‖) hFne).choose_spec.2
    let h : LinearSection → FormalSeries := fun β k ↦ if β = dom k then w k else 0
    have hsum_h : (∑ β ∈ F, h β) = w := by
      ext k; rw [Finset.sum_apply, Finset.sum_eq_single (dom k)]
      · simp [h]
      · intro β _ hne; simp [h, hne]
      · intro hnot; exact absurd (hdom_mem k) hnot
    rw [← hsum_h]; change (∑ β ∈ F, h β) ∈ (⨆ β ∈ S, α ⊓ β).toSubmodule
    refine Submodule.sum_mem _ fun β hβ ↦
      (le_iSup₂ (f := fun γ (_ : γ ∈ S) ↦ α ⊓ γ) β (hFS hβ)) ⟨?_, ?_⟩
    · exact α.downward hwα ⟨1, zero_lt_one, fun k ↦ by
        rw [one_mul]; by_cases hbd : β = dom k <;> simp [h, hbd]⟩
    · exact β.downward (μ β).2 ⟨(F.card : ℝ), by exact_mod_cast hFne.card_pos, fun k ↦ by
        by_cases hbd : β = dom k
        · subst hbd; simp only [h, ↓reduceIte]
          calc ‖w k‖ = ‖∑ γ ∈ F, (μ γ : FormalSeries) k‖ := by rw [← hμ]; simp
            _ ≤ ∑ γ ∈ F, ‖(μ γ : FormalSeries) k‖ := norm_sum_le _ _
            _ ≤ ∑ _γ ∈ F, ‖(μ (dom k) : FormalSeries) k‖ :=
                Finset.sum_le_sum fun γ hγ ↦ hdom_max k γ hγ
            _ = (F.card : ℝ) * ‖(μ (dom k) : FormalSeries) k‖ := by simp [Finset.sum_const]
        · simp [h, hbd, mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)]⟩⟩

/-- Binary distributivity of intersection over sum for linear sections. -/
theorem inf_sup_eq_sup_inf (α β γ : LinearSection) :
    α ⊓ (β ⊔ γ) = (α ⊓ β) ⊔ (α ⊓ γ) := inf_sup_left α β γ
/-- Binary distributivity of sum over intersection for linear sections. -/
theorem sup_inf_eq_inf_sup (α β γ : LinearSection) :
    α ⊔ (β ⊓ γ) = (α ⊔ β) ⊓ (α ⊔ γ) := sup_inf_left α β γ
/-- Infinite distributivity of intersection over arbitrary suprema of linear sections. -/
theorem inf_sSup_eq_biSup_inf (α : LinearSection) (S : Set LinearSection) :
    α ⊓ sSup S = ⨆ β ∈ S, α ⊓ β := inf_sSup_eq

end LinearSection

/-- The principal linear section generated by `v : FormalSeries`. -/
def principalSection (v : FormalSeries) : LinearSection where
  toSubmodule :=
    { carrier := { u | MoreRegular u v }
      zero_mem' := zero_moreRegular v
      add_mem' := fun hu₁ hu₂ ↦ hu₁.add hu₂
      smul_mem' := fun c _ hu ↦ hu.smul c }
  downward' hv huv := moreRegular_trans huv hv
/-- Membership in `principalSection v` coincides with `MoreRegular · v`. -/
@[simp] theorem mem_principalSection_iff (u v : FormalSeries) :
    u ∈ principalSection v ↔ MoreRegular u v := by rfl
/-- `v` belongs to `principalSection v`. -/
theorem self_mem_principalSection (v : FormalSeries) : v ∈ principalSection v :=
  moreRegular_refl v
/-- `principalSection v ≤ α` holds iff `v ∈ α`. -/
@[simp] theorem principalSection_le_iff {v : FormalSeries} {α : LinearSection} :
    principalSection v ≤ α ↔ v ∈ α :=
  ⟨fun h ↦ h (self_mem_principalSection v), fun hv _ hu ↦ α.downward hv hu⟩
/-- `principalSection 0 = ⊥`. -/
@[simp] theorem principalSection_zero : principalSection 0 = ⊥ := by ext u; simp
/-- Minimal linear section containing a set `S : Set FormalSeries`. -/
def linSecClosure (S : Set FormalSeries) : LinearSection := sInf { α : LinearSection | S ⊆ α }
/-- `S` is contained in `linSecClosure S`. -/
theorem subset_linSecClosure (S : Set FormalSeries) : S ⊆ (linSecClosure S : Set FormalSeries) :=
  fun _ hu ↦ LinearSection.mem_sInf.2 fun _ hα ↦ hα hu
/-- Galois insertion property of `linSecClosure`. -/
@[simp] theorem linSecClosure_le_iff {S : Set FormalSeries} {α : LinearSection} :
    linSecClosure S ≤ α ↔ S ⊆ (α : Set FormalSeries) :=
  ⟨fun h _ hu ↦ h (subset_linSecClosure S hu), fun h ↦ sInf_le h⟩
/-- Every linear section is the supremum of its principal sections. -/
theorem sSup_principalSection_eq (α : LinearSection) :
    (⨆ v ∈ (α : Set FormalSeries), principalSection v) = α :=
  le_antisymm (iSup₂_le fun _ hv ↦ principalSection_le_iff.2 hv) fun u hu ↦
    (le_iSup₂ (f := fun v (_ : v ∈ (α : Set FormalSeries)) ↦ principalSection v) u hu)
      (self_mem_principalSection u)

end LinearSectionLattice

/-! ### 3. Canonical Function Spaces as Linear Sections, Duality, and Convolution -/

section CanonicalSectionsAndDuality

/-- The real-order Sobolev space $H^s(\mathbb{T}^2)$ as a `LinearSection`. -/
def sobolevSection (s : ℝ) : LinearSection where
  toSubmodule :=
    { carrier := { u | MemRealSobolev s u }
      zero_mem' := memRealSobolev_zero s
      add_mem' := fun hu hv ↦ MemRealSobolev.add hu hv
      smul_mem' := fun c _ hu ↦ MemRealSobolev.smul c hu }
  downward' := by
    rintro u v hv ⟨C, _, huv⟩; change MemRealSobolev s v at hv; change MemRealSobolev s u
    rw [memRealSobolev_iff] at hv ⊢
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity [oneAddFreqSq_rpow_pos s k])
      (fun k ↦ ?_) (hv.mul_left (C ^ 2))
    have hsq : ‖u k‖ ^ 2 ≤ C ^ 2 * ‖v k‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (huv k) 2
    exact (mul_le_mul_of_nonneg_left hsq (oneAddFreqSq_rpow_pos s k).le).trans_eq (by ring)

/-- Membership in `sobolevSection s`. -/
@[simp] theorem mem_sobolevSection_iff (s : ℝ) (u : FormalSeries) :
    u ∈ sobolevSection s ↔ MemRealSobolev s u := by rfl
/-- Antitonicity of `sobolevSection` in the Sobolev order `s`. -/
theorem sobolevSection_antitone {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    sobolevSection s₂ ≤ sobolevSection s₁ := fun _ hu ↦ MemRealSobolev.of_le h hu

/-- The space $H^\infty(\mathbb{T}^2)$ as a `LinearSection`. -/
def hInftySection : LinearSection where
  toSubmodule := HInfty
  downward' := by
    intro u v hv huv; rw [mem_HInfty_iff, memHInfty_def] at hv ⊢
    exact fun m ↦ (sobolevSection m).downward (hv m) huv
/-- Membership in `hInftySection`. -/
@[simp] theorem mem_hInftySection_iff (u : FormalSeries) : u ∈ hInftySection ↔ MemHInfty u :=
  mem_HInfty_iff u
/-- `hInftySection = ⨅ s : ℝ, sobolevSection s`. -/
theorem hInftySection_eq_iInf : hInftySection = ⨅ s : ℝ, sobolevSection s := by
  ext u; rw [iInf, mem_hInftySection_iff, memHInfty_def, LinearSection.mem_sInf]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, mem_sobolevSection_iff]

/-- The space $H^{-\infty}(\mathbb{T}^2)$ as a `LinearSection`. -/
def hNegInftySection : LinearSection where
  toSubmodule := HNegInfty
  downward' := by
    intro u v hv huv; rw [mem_HNegInfty_iff, memHNegInfty_def] at hv ⊢
    rcases hv with ⟨m, hm⟩; exact ⟨m, (sobolevSection m).downward hm huv⟩
/-- Membership in `hNegInftySection`. -/
@[simp] theorem mem_hNegInftySection_iff (u : FormalSeries) :
    u ∈ hNegInftySection ↔ MemHNegInfty u := mem_HNegInfty_iff u
/-- `hNegInftySection = ⨆ s : ℝ, sobolevSection s`. -/
theorem hNegInftySection_eq_iSup : hNegInftySection = ⨆ s : ℝ, sobolevSection s := by
  refine le_antisymm ?_ (iSup_le fun s _ hu ↦ by
    rw [mem_hNegInftySection_iff, memHNegInfty_def]; exact ⟨s, hu⟩)
  intro u hu; rw [mem_hNegInftySection_iff, memHNegInfty_def] at hu
  rcases hu with ⟨m, hm⟩; exact le_iSup sobolevSection m hm

/-- The analytic space $E_0$ as a `LinearSection`. -/
def analyticSection : LinearSection where
  toSubmodule := AnalyticSpace
  downward' := by
    intro u v hv huv; rw [mem_AnalyticSpace_iff, memAnalyticSpace_def] at hv ⊢
    rcases hv with ⟨δ₁, hδ₁, δ₂, hδ₂, hv⟩; rcases huv with ⟨C, _, huv⟩
    refine ⟨δ₁, hδ₁, δ₂, hδ₂, Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ ?_) (hv.mul_left C)⟩
    exact (mul_le_mul_of_nonneg_left (huv k) (Real.exp_pos _).le).trans_eq (by ring)

/-- Membership in `analyticSection`. -/
@[simp] theorem mem_analyticSection_iff (u : FormalSeries) :
    u ∈ analyticSection ↔ MemAnalyticSpace u := mem_AnalyticSpace_iff u

/-- The dual analytic space $E_0^*$ as a `LinearSection`. -/
def analyticDualSection : LinearSection where
  toSubmodule := AnalyticDual
  downward' := by
    intro u v hv huv; rw [mem_AnalyticDual_iff, memAnalyticDual_def] at hv ⊢
    rcases huv with ⟨C₁, hC₁, huv⟩
    intro δ₁ hδ₁ δ₂ hδ₂; obtain ⟨C₂, hC₂, h₂⟩ := hv δ₁ hδ₁ δ₂ hδ₂
    exact ⟨C₁ * C₂, mul_nonneg hC₁.le hC₂, fun k ↦ (huv k).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h₂ k) hC₁.le)⟩

/-- Membership in `analyticDualSection`. -/
@[simp] theorem mem_analyticDualSection_iff (u : FormalSeries) :
    u ∈ analyticDualSection ↔ MemAnalyticDual u := mem_AnalyticDual_iff u

/-- The factorial space $l_1(|k_1|!)$ as a `LinearSection`. -/
def factorialL1Section : LinearSection where
  toSubmodule := FactorialL1
  downward' := by
    intro u v hv huv; rw [mem_FactorialL1_iff, memFactorialL1_def] at hv ⊢
    rcases huv with ⟨C, _, huv⟩
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦
      (mul_le_mul_of_nonneg_left (huv k) (Nat.cast_nonneg _)).trans_eq (by ring)) (hv.mul_left C)

/-- Membership in `factorialL1Section`. -/
@[simp] theorem mem_factorialL1Section_iff (u : FormalSeries) :
    u ∈ factorialL1Section ↔ MemFactorialL1 u := mem_FactorialL1_iff u

/-- The factorial dual space $l_1^*(|k_1|!)$ as a `LinearSection`. -/
def factorialDualSection : LinearSection where
  toSubmodule := FactorialDual
  downward' := by
    intro u v hv huv; rw [mem_FactorialDual_iff, memFactorialDual_def] at hv ⊢
    rcases hv with ⟨C₂, hC₂, hv⟩; rcases huv with ⟨C₁, hC₁, huv⟩
    exact ⟨C₁ * C₂, mul_nonneg hC₁.le hC₂, fun k ↦ (huv k).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hv k) hC₁.le)⟩

/-- Membership in `factorialDualSection`. -/
@[simp] theorem mem_factorialDualSection_iff (u : FormalSeries) :
    u ∈ factorialDualSection ↔ MemFactorialDual u := mem_FactorialDual_iff u

/-- Linear section of trigonometric polynomials (finitely supported formal Fourier series). -/
def trigPolySection : LinearSection where
  toSubmodule :=
    { carrier := { u | Set.Finite { k : Fin 2 → ℤ | u k ≠ 0 } }
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv ↦ (hu.union hv).subset fun k hk ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, ne_eq] at hk
        simp only [Set.mem_union, Set.mem_ofPred_eq, ne_eq]
        by_contra h; push Not at h; exact hk (by simp [h.1, h.2])
      smul_mem' := fun c _ hu ↦ hu.subset fun k hk ↦ by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero] at hk ⊢
        tauto }
  downward' := fun {u v} hv ⟨_, _, huv⟩ ↦ hv.subset fun k hk ↦ by
    simp only [Set.mem_ofPred_eq, ne_eq] at hk ⊢
    intro hvk; exact hk (norm_le_zero_iff.1 (by simpa [hvk] using huv k))

/-- Membership in `trigPolySection`. -/
@[simp] theorem mem_trigPolySection_iff (u : FormalSeries) :
    u ∈ trigPolySection ↔ Set.Finite { k : Fin 2 → ℤ | u k ≠ 0 } := by rfl
/-- Principal linear section of uniformly bounded formal Fourier series. -/
def boundedSection : LinearSection := principalSection (fun _ ↦ 1)
/-- Membership in `boundedSection`. -/
@[simp] theorem mem_boundedSection_iff (u : FormalSeries) :
    u ∈ boundedSection ↔ ∃ C : ℝ, 0 < C ∧ ∀ k : Fin 2 → ℤ, ‖u k‖ ≤ C := by
  simp [boundedSection, moreRegular_def]

/-- Sequence-pairing dual section `α^*` consisting of `g` such that `∑' k, f k * star (g k)`
converges unconditionally for every `f ∈ α`. -/
def sectionDual (α : LinearSection) : LinearSection where
  toSubmodule :=
    { carrier := { g | ∀ f ∈ α, Summable fun k : Fin 2 → ℤ ↦ f k * star (g k) }
      zero_mem' := fun _ _ ↦ by simp [summable_zero]
      add_mem' := fun hg₁ hg₂ f hf ↦ ((hg₁ f hf).add (hg₂ f hf)).congr fun k ↦ by
        simp only [Pi.add_apply, star_add, mul_add]
      smul_mem' := fun c _ hg f hf ↦ by
        simpa only [Pi.smul_apply, smul_eq_mul, star_mul', mul_left_comm, mul_comm] using
          (hg f hf).mul_left (star c) }
  downward' := by
    classical
    rintro g' g hg ⟨C, hC, hgg⟩ f hf
    let f' : FormalSeries := fun k ↦ if g k = 0 then 0 else f k * (star (g' k) / star (g k))
    have hf' : MoreRegular f' f := ⟨C, hC, fun k ↦ by
      by_cases hgk : g k = 0
      · simp [f', hgk, mul_nonneg hC.le (norm_nonneg _)]
      · have hpos : 0 < ‖g k‖ := norm_pos_iff.2 hgk
        simp only [f', hgk, ↓reduceIte, norm_mul, norm_div, Complex.star_def, RCLike.norm_conj]
        calc ‖f k‖ * (‖g' k‖ / ‖g k‖)
            ≤ ‖f k‖ * ((C * ‖g k‖) / ‖g k‖) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hgg k) hpos.le) (norm_nonneg _)
          _ = C * ‖f k‖ := by field_simp [hpos.ne']⟩
    refine (hg f' (α.downward hf hf')).congr fun k ↦ ?_
    by_cases hgk : g k = 0
    · simp [f', hgk, norm_le_zero_iff.1 (by simpa [hgk] using hgg k)]
    · have hsgk : star (g k) ≠ 0 := star_ne_zero.2 hgk
      simp only [f', hgk, ↓reduceIte]; field_simp [hsgk]

/-- Membership in `sectionDual α`. -/
@[simp] theorem mem_sectionDual_iff (α : LinearSection) (g : FormalSeries) :
    g ∈ sectionDual α ↔ ∀ f ∈ α, Summable fun k : Fin 2 → ℤ ↦ f k * star (g k) := by rfl

private theorem summable_star_pair_iff {u v : FormalSeries} :
    Summable (fun k : Fin 2 → ℤ ↦ u k * star (v k)) ↔
      Summable (fun k : Fin 2 → ℤ ↦ v k * star (u k)) := by
  have hfun : (fun k : Fin 2 → ℤ ↦ star (u k * star (v k))) = fun k ↦ v k * star (u k) := by
    ext k; simp only [star_mul', star_star, mul_comm]
  exact ⟨fun h ↦ by rw [← hfun]; exact (Complex.conjCLE.summable.2 h).congr fun _ ↦ rfl,
    fun h ↦ (Complex.conjCLE.summable.2 h).congr fun k ↦ by simp [mul_comm]⟩

/-- Galois symmetry of `sectionDual`: `α ≤ sectionDual β ↔ β ≤ sectionDual α`. -/
theorem le_sectionDual_iff (α β : LinearSection) : α ≤ sectionDual β ↔ β ≤ sectionDual α :=
  ⟨fun h _ hf _ hg ↦ summable_star_pair_iff.1 (h hg _ hf),
   fun h _ hf _ hg ↦ summable_star_pair_iff.1 (h hg _ hf)⟩
/-- Every linear section embeds into its bidual. -/
theorem le_sectionDual_twice (α : LinearSection) : α ≤ sectionDual (sectionDual α) :=
  (le_sectionDual_iff α (sectionDual α)).2 le_rfl
/-- Antitonicity of `sectionDual`. -/
theorem sectionDual_antitone {α β : LinearSection} (h : α ≤ β) :
    sectionDual β ≤ sectionDual α := fun _ hg f hf ↦ hg f (h hf)
/-- Triple dual equals single dual. -/
@[simp] theorem sectionDual_three (α : LinearSection) :
    sectionDual (sectionDual (sectionDual α)) = sectionDual α :=
  le_antisymm (sectionDual_antitone (le_sectionDual_twice α)) (le_sectionDual_twice (sectionDual α))
/-- `sectionDual ⊥ = ⊤`. -/
@[simp] theorem sectionDual_bot : sectionDual ⊥ = ⊤ := by
  ext g; simp only [mem_sectionDual_iff, LinearSection.mem_bot, LinearSection.mem_top, iff_true]
  rintro f rfl; simp [summable_zero]

/-- `sectionDual ⊤ = trigPolySection`. -/
@[simp] theorem sectionDual_top : sectionDual ⊤ = trigPolySection := by
  classical
  ext g; constructor
  · intro hg; by_contra hinf
    have hinf' : Set.Infinite { k : Fin 2 → ℤ | g k ≠ 0 } := hinf
    let f : FormalSeries := fun k ↦ if g k = 0 then 0 else (star (g k))⁻¹
    have htend : Tendsto (fun k : Fin 2 → ℤ ↦ f k * star (g k)) Filter.cofinite (𝓝 0) :=
      (hg f LinearSection.mem_top).tendsto_cofinite_zero
    have hev : ∀ᶠ k in Filter.cofinite, ‖f k * star (g k)‖ < 1 :=
      (htend.norm).eventually (Iio_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))
    rw [Filter.eventually_cofinite] at hev
    obtain ⟨k, hk_ne, hk_lt⟩ := (hinf'.sdiff hev).nonempty
    simp only [Set.mem_ofPred_eq, ne_eq] at hk_ne
    have h1 : ‖f k * star (g k)‖ = 1 := by simp [f, hk_ne]
    linarith [show ‖f k * star (g k)‖ < 1 from by simpa using hk_lt]
  · intro hg f _
    refine summable_of_ne_finset_zero (s := hg.toFinset) fun k hk ↦ ?_
    have hgk : g k = 0 := by by_contra hne; exact hk (hg.mem_toFinset.2 hne)
    simp [hgk]
/-- `sectionDual (sectionDual ⊥) = trigPolySection`. -/
theorem sectionDual_twice_bot : sectionDual (sectionDual ⊥) = trigPolySection := by
  rw [sectionDual_bot, sectionDual_top]
/-- Counterexample to universal reflexivity of linear sections under `sectionDual`. -/
theorem sectionDual_twice_bot_ne_bot : sectionDual (sectionDual ⊥) ≠ ⊥ := fun h ↦ by
  have hp : Pi.single (0 : Fin 2 → ℤ) (1 : ℂ) ∈ trigPolySection :=
    (mem_trigPolySection_iff _).2 ((Set.finite_singleton 0).subset fun k hk ↦ by
      by_contra hne
      exact hk (Pi.single_eq_of_ne (Set.mem_singleton_iff.not.mp hne) _))
  rw [← sectionDual_twice_bot, h, LinearSection.mem_bot] at hp; simpa using congrFun hp 0

/-- Nonzero closed-hyperplane counterexample to universal reflexivity under `sectionDual`:
for `α = {u | u 0 = 0}`, `α ≠ ⊥`, `α ≠ ⊤`, `sectionDual α = trigPolySection`, and
`sectionDual (sectionDual α) = ⊤ ≠ α`. -/
theorem sectionDual_twice_hyperplane_ne :
    ∃ α : LinearSection, α ≠ ⊥ ∧ α ≠ ⊤ ∧
      sectionDual α = trigPolySection ∧ sectionDual (sectionDual α) = ⊤ ∧
      sectionDual (sectionDual α) ≠ α := by
  classical
  let αM : Submodule ℂ FormalSeries :=
    { carrier := { u | u 0 = 0 }, zero_mem' := rfl,
      add_mem' := fun ha hb ↦ by simp_all, smul_mem' := fun c _ ha ↦ by simp_all }
  let α : LinearSection := ⟨αM, fun {u v} hv ⟨_, _, huv⟩ ↦ by
    change v 0 = 0 at hv; change u 0 = 0; exact norm_le_zero_iff.1 (by simpa [hv] using huv 0)⟩
  have hmem_e1 : Pi.single (![1, 0] : Fin 2 → ℤ) (1 : ℂ) ∈ α := by
    change (Pi.single (![1, 0] : Fin 2 → ℤ) (1 : ℂ) : FormalSeries) 0 = 0
    rw [Pi.single_eq_of_ne (by intro h; have h0 := congrFun h 0; simp at h0)]
  have hne_bot : α ≠ ⊥ := fun h ↦ by
    have h0 : Pi.single (![1, 0] : Fin 2 → ℤ) (1 : ℂ) ∈ (⊥ : LinearSection) := h ▸ hmem_e1
    rw [LinearSection.mem_bot] at h0; simpa using congrFun h0 ![1, 0]
  have hne_top : α ≠ ⊤ := fun h ↦ by
    have h0 : Pi.single (0 : Fin 2 → ℤ) (1 : ℂ) ∈ α := h ▸ LinearSection.mem_top
    change (Pi.single (0 : Fin 2 → ℤ) (1 : ℂ) : FormalSeries) 0 = 0 at h0; simp at h0
  have hdual : sectionDual α = trigPolySection := by
    refine le_antisymm ?_ fun g hg ↦ sectionDual_antitone le_top (sectionDual_top.symm ▸ hg)
    intro g hg; by_contra hinf
    rw [mem_trigPolySection_iff] at hinf
    have hinf' : Set.Infinite ({ k : Fin 2 → ℤ | g k ≠ 0 } \ {(0 : Fin 2 → ℤ)}) :=
      Set.Infinite.sdiff hinf (Set.finite_singleton 0)
    let f : FormalSeries := fun k ↦ if k = 0 ∨ g k = 0 then 0 else (star (g k))⁻¹
    have hfα : f ∈ α := by change f 0 = 0; simp [f]
    have htend : Tendsto (fun k : Fin 2 → ℤ ↦ f k * star (g k)) Filter.cofinite (𝓝 0) :=
      ((mem_sectionDual_iff α g).1 hg f hfα).tendsto_cofinite_zero
    have hev : ∀ᶠ k in Filter.cofinite, ‖f k * star (g k)‖ < 1 :=
      (htend.norm).eventually (Iio_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))
    rw [Filter.eventually_cofinite] at hev
    obtain ⟨k, ⟨hk_ne, hk0⟩, hk_lt⟩ := (hinf'.sdiff hev).nonempty
    simp only [Set.mem_ofPred_eq, ne_eq, Set.mem_singleton_iff] at hk_ne hk0
    have h1 : ‖f k * star (g k)‖ = 1 := by simp [f, hk0, hk_ne]
    linarith [show ‖f k * star (g k)‖ < 1 from by simpa using hk_lt]
  have hbidual : sectionDual (sectionDual α) = ⊤ := by
    rw [hdual, ← sectionDual_twice_bot, sectionDual_three, sectionDual_bot]
  exact ⟨α, hne_bot, hne_top, hdual, hbidual, hbidual.symm ▸ hne_top.symm⟩
/-- `sectionDual (α ⊔ β) = sectionDual α ⊓ sectionDual β`. -/
@[simp] theorem sectionDual_sup (α β : LinearSection) :
    sectionDual (α ⊔ β) = sectionDual α ⊓ sectionDual β := by
  ext g; constructor
  · intro hg
    exact (LinearSection.mem_inf).2 ⟨fun f hf ↦ hg f (le_sup_left (α := LinearSection) hf),
      fun f hf ↦ hg f (le_sup_right (α := LinearSection) hf)⟩
  · intro hg f hf; obtain ⟨hg₁, hg₂⟩ := (LinearSection.mem_inf).1 hg
    rcases (LinearSection.mem_sup).1 hf with ⟨a, ha, b, hb, rfl⟩
    simpa only [Pi.add_apply, add_mul] using (hg₁ a ha).add (hg₂ b hb)
/-- `sectionDual (⨆ i, α i) = ⨅ i, sectionDual (α i)`. -/
theorem sectionDual_iSup {ι : Sort*} (α : ι → LinearSection) :
    sectionDual (⨆ i, α i) = ⨅ i, sectionDual (α i) := by
  ext g; rw [iInf, LinearSection.mem_sInf]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun hg i ↦ sectionDual_antitone (le_iSup α i) hg, fun hg ↦ ?_⟩
  rw [← principalSection_le_iff, le_sectionDual_iff, iSup_le_iff]
  intro i; rw [le_sectionDual_iff, principalSection_le_iff]; exact hg i

/-- Duality of Sobolev sections: `sectionDual (sobolevSection s) = sobolevSection (-s)`. -/
@[simp] theorem sectionDual_sobolevSection (s : ℝ) :
    sectionDual (sobolevSection s) = sobolevSection (-s) := by
  classical
  refine le_antisymm ?_ (fun g hg f hf ↦ RealSobolev.summable_seriesPair s ⟨f, hf⟩ ⟨g, hg⟩)
  intro g hg
  let T : ℕ → StrongDual ℂ (RealSobolev s) :=
    fun N ↦ ∑ k ∈ sphereBall N, star (g k) • RealSobolev.coeffCLM s k
  have hlim : ∀ u : RealSobolev s,
      Tendsto (fun N ↦ T N u) atTop (𝓝 (seriesPair u.coeff g)) := fun u ↦ by
    have hball := ((hg u.coeff u.mem).hasSum).comp tendsto_sphereBall_atTop
    rw [seriesPair_def]; refine hball.congr fun N ↦ ?_
    simp only [T, sum_apply, smul_apply, RealSobolev.coeffCLM_apply, smul_eq_mul,
      Function.comp_apply]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  let φ : StrongDual ℂ (RealSobolev s) := continuousLinearMapOfTendsto T (tendsto_pi_nhds.2 hlim)
  let w : RealSobolev s := (InnerProductSpace.toDual ℂ (RealSobolev s)).symm φ
  have hphi_mon : ∀ k : Fin 2 → ℤ, φ (RealSobolev.monomial s k) = star (g k) := fun k ↦ by
    have hev : ∀ᶠ N in atTop, T N (RealSobolev.monomial s k) = star (g k) := by
      refine Filter.eventually_atTop.2 ⟨(k 0).natAbs ^ 2 + (k 1).natAbs ^ 2, fun N hN ↦ ?_⟩
      simp only [T, sum_apply, smul_apply, RealSobolev.coeffCLM_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k]
      · simp [RealSobolev.coeff_monomial, Pi.single_eq_same]
      · intro j _ hjk; simp [RealSobolev.coeff_monomial, Pi.single_eq_of_ne hjk]
      · intro hk_mem; exact absurd ((mem_sphereBall N k).2 hN) hk_mem
    exact tendsto_nhds_unique (hlim (RealSobolev.monomial s k))
      (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hg_eq : ∀ k : Fin 2 → ℤ, g k = ((oneAddFreqSq k ^ s : ℝ) : ℂ) * w.coeff k := fun k ↦ by
    have h1 : star (g k) = ⟪w, RealSobolev.monomial s k⟫_ℂ := by rw [← hphi_mon]; simp [w]
    have h2 : ⟪RealSobolev.monomial s k, w⟫_ℂ = ((oneAddFreqSq k ^ s : ℝ) : ℂ) * w.coeff k :=
      RealSobolev.inner_monomial_left s k w
    exact star_injective (by rw [h1, ← inner_conj_symm, h2, RCLike.star_def])
  rw [mem_sobolevSection_iff, memRealSobolev_iff]
  refine ((memRealSobolev_iff s w.coeff).1 w.mem).congr fun k ↦ ?_
  rw [hg_eq k, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (oneAddFreqSq_rpow_pos s k).le, mul_pow, ← mul_assoc]
  have hpow : oneAddFreqSq k ^ (-s) * (oneAddFreqSq k ^ s) ^ 2 = oneAddFreqSq k ^ s := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (oneAddFreqSq_pos k).le,
      ← Real.rpow_add (oneAddFreqSq_pos k)]
    ring_nf
  rw [hpow]

/-- `sectionDual hNegInftySection = hInftySection`. -/
@[simp] theorem sectionDual_hNegInftySection : sectionDual hNegInftySection = hInftySection := by
  rw [hNegInftySection_eq_iSup, sectionDual_iSup, hInftySection_eq_iInf]
  refine le_antisymm (le_iInf fun s ↦ ?_) (le_iInf fun s ↦ ?_)
  · exact (iInf_le (fun t : ℝ ↦ sectionDual (sobolevSection t)) (-s)).trans_eq
      (by rw [sectionDual_sobolevSection, neg_neg])
  · rw [sectionDual_sobolevSection]; exact iInf_le sobolevSection (-s)

private theorem maxAbs_mem {α : LinearSection} {u₁ u₂ : FormalSeries}
    (hu₁ : u₁ ∈ α) (hu₂ : u₂ ∈ α) :
    (fun k ↦ if ‖u₁ k‖ ≤ ‖u₂ k‖ then u₂ k else u₁ k) ∈ α := by
  classical
  have hsp : (fun k ↦ if ‖u₁ k‖ ≤ ‖u₂ k‖ then u₂ k else u₁ k) =
      (fun k ↦ if ‖u₁ k‖ ≤ ‖u₂ k‖ then 0 else u₁ k) +
      (fun k ↦ if ‖u₁ k‖ ≤ ‖u₂ k‖ then u₂ k else 0) := by
    ext k; by_cases h : ‖u₁ k‖ ≤ ‖u₂ k‖ <;> simp [h]
  rw [hsp]
  exact α.add_mem
    (α.downward hu₁ ⟨1, zero_lt_one, fun k ↦ by by_cases h : ‖u₁ k‖ ≤ ‖u₂ k‖ <;> simp [h]⟩)
    (α.downward hu₂ ⟨1, zero_lt_one, fun k ↦ by by_cases h : ‖u₁ k‖ ≤ ‖u₂ k‖ <;> simp [h]⟩)

private theorem ratio_mul_mem {β : LinearSection} {a u v : FormalSeries}
    (hv : v ∈ β) (hle : ∀ k, ‖a k‖ ≤ ‖u k‖) :
    (fun k ↦ if u k = 0 then 0 else (a k / u k) * v k) ∈ β :=
  β.downward hv ⟨1, zero_lt_one, fun k ↦ by
    rw [one_mul]; by_cases hu0 : u k = 0; · simp [hu0]
    have hd : ‖a k / u k‖ ≤ 1 := by rw [norm_div]; exact (div_le_one (norm_pos_iff.2 hu0)).2 (hle k)
    simpa [hu0, norm_mul] using mul_le_mul_of_nonneg_right hd (norm_nonneg (v k))⟩

/-- Linear section convolution `α * β`. -/
def sectionConv (α β : LinearSection) : LinearSection where
  toSubmodule :=
    { carrier := { w | ∃ u ∈ α, ∃ v ∈ β, w = seriesConv u v }
      zero_mem' := ⟨0, α.zero_mem, 0, β.zero_mem, by ext k; simp [seriesConv_apply]⟩
      add_mem' := by
        classical
        rintro _ _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, rfl⟩
        let u : FormalSeries := fun k ↦ if ‖u₁ k‖ ≤ ‖u₂ k‖ then u₂ k else u₁ k
        have hle₁ : ∀ k, ‖u₁ k‖ ≤ ‖u k‖ := fun k ↦ by by_cases h : ‖u₁ k‖ ≤ ‖u₂ k‖ <;> simp [u, h]
        have hle₂ : ∀ k, ‖u₂ k‖ ≤ ‖u k‖ := fun k ↦ by
          by_cases h : ‖u₁ k‖ ≤ ‖u₂ k‖ <;> simp [u, h, le_of_not_ge]
        let v : FormalSeries := fun k ↦
          if u k = 0 then 0 else (u₁ k * v₁ k + u₂ k * v₂ k) / u k
        have heq : v = (fun k ↦ if u k = 0 then 0 else (u₁ k / u k) * v₁ k) +
            (fun k ↦ if u k = 0 then 0 else (u₂ k / u k) * v₂ k) := by
          ext k; by_cases hu0 : u k = 0 <;> simp [v, hu0]; ring
        refine ⟨u, maxAbs_mem hu₁ hu₂, v,
          heq ▸ β.add_mem (ratio_mul_mem hv₁ hle₁) (ratio_mul_mem hv₂ hle₂), funext fun k ↦ ?_⟩
        by_cases hu0 : u k = 0
        · simp [seriesConv_apply, v, hu0, norm_le_zero_iff.1 (by simpa [hu0] using hle₁ k),
            norm_le_zero_iff.1 (by simpa [hu0] using hle₂ k)]
        · simp [seriesConv_apply, v, hu0, mul_div_cancel₀ _ hu0]
      smul_mem' := fun c _ ⟨u, hu, v, hv, h⟩ ↦
        ⟨c • u, α.smul_mem c hu, v, hv, h ▸ (smul_seriesConv c u v).symm⟩ }
  downward' := by
    classical
    rintro w _ ⟨u, hu, v, hv, rfl⟩ ⟨C, hC, hw⟩
    let u' : FormalSeries := fun k ↦ if v k = 0 then 0 else w k / v k
    have hu' : MoreRegular u' u := ⟨C, hC, fun k ↦ by
      by_cases hvk : v k = 0
      · simp [u', hvk, mul_nonneg hC.le (norm_nonneg _)]
      · simp only [u', hvk, ↓reduceIte, norm_div]
        have hle := hw k; rw [seriesConv_apply, norm_mul] at hle
        exact (div_le_iff₀ (norm_pos_iff.2 hvk)).2 (by simpa [mul_assoc] using hle)⟩
    refine ⟨u', α.downward hu hu', v, hv, funext fun k ↦ ?_⟩
    by_cases hvk : v k = 0
    · simp [seriesConv_apply, u', hvk,
        norm_le_zero_iff.1 (by simpa [seriesConv_apply, hvk] using hw k)]
    · simp [seriesConv_apply, u', hvk, div_mul_cancel₀ _ hvk]

/-- Membership in `sectionConv α β`. -/
@[simp] theorem mem_sectionConv_iff (α β : LinearSection) (w : FormalSeries) :
    w ∈ sectionConv α β ↔ ∃ u ∈ α, ∃ v ∈ β, w = seriesConv u v := by rfl
/-- Monotonicity of `sectionConv`. -/
theorem sectionConv_mono {α α' β β' : LinearSection} (hα : α ≤ α') (hβ : β ≤ β') :
    sectionConv α β ≤ sectionConv α' β' := fun _ ⟨u, hu, v, hv, h⟩ ↦ ⟨u, hα hu, v, hβ hv, h⟩
/-- Commutativity of `sectionConv`. -/
theorem sectionConv_comm (α β : LinearSection) : sectionConv α β = sectionConv β α := by
  ext w; simp only [mem_sectionConv_iff]
  constructor <;> rintro ⟨u, hu, v, hv, rfl⟩ <;> exact ⟨v, hv, u, hu, seriesConv_comm _ _⟩
/-- Associativity of `sectionConv`. -/
theorem sectionConv_assoc (α β γ : LinearSection) :
    sectionConv (sectionConv α β) γ = sectionConv α (sectionConv β γ) := by
  ext w; simp only [mem_sectionConv_iff]; constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, s, hs, rfl⟩
    exact ⟨u, hu, seriesConv v s, ⟨v, hv, s, hs, rfl⟩, seriesConv_assoc u v s⟩
  · rintro ⟨u, hu, _, ⟨v, hv, s, hs, rfl⟩, rfl⟩
    exact ⟨seriesConv u v, ⟨u, hu, v, hv, rfl⟩, s, hs, (seriesConv_assoc u v s).symm⟩
/-- `boundedSection` is the left identity for `sectionConv`. -/
@[simp] theorem boundedSection_sectionConv (α : LinearSection) :
    sectionConv boundedSection α = α := by
  ext w; simp only [mem_sectionConv_iff]; constructor
  · rintro ⟨u, hu, v, hv, rfl⟩; obtain ⟨C, hC, hu⟩ := (mem_boundedSection_iff u).1 hu
    refine α.downward hv ⟨C, hC, fun k ↦ ?_⟩
    rw [seriesConv_apply, norm_mul]; exact mul_le_mul_of_nonneg_right (hu k) (norm_nonneg _)
  · intro hw; exact ⟨fun _ ↦ 1, (mem_boundedSection_iff _).2 ⟨1, zero_lt_one, fun _ ↦ by simp⟩,
      w, hw, by ext k; simp [seriesConv_apply]⟩
/-- `boundedSection` is the right identity for `sectionConv`. -/
@[simp] theorem sectionConv_boundedSection (α : LinearSection) :
    sectionConv α boundedSection = α := by rw [sectionConv_comm, boundedSection_sectionConv]
/-- `⊥` is an absorbing element for `sectionConv`. -/
@[simp] theorem bot_sectionConv (α : LinearSection) : sectionConv ⊥ α = ⊥ := by
  ext w; simp only [mem_sectionConv_iff, LinearSection.mem_bot]
  exact ⟨fun ⟨_, h, _, _, hw⟩ ↦ by subst h; subst hw; ext k; simp,
    fun h ↦ ⟨0, rfl, 0, α.zero_mem, by subst h; ext k; simp⟩⟩

/-- Left distributivity of `sectionConv` over `⊔`. -/
theorem sectionConv_sup_left (α β γ : LinearSection) :
    sectionConv α (β ⊔ γ) = sectionConv α β ⊔ sectionConv α γ := by
  refine le_antisymm ?_ (sup_le (sectionConv_mono le_rfl (le_sup_left (α := LinearSection)))
    (sectionConv_mono le_rfl (le_sup_right (α := LinearSection))))
  rintro _ ⟨u, hu, v, hv, rfl⟩
  rcases (LinearSection.mem_sup).1 hv with ⟨b, hb, c, hc, rfl⟩
  rw [seriesConv_add]
  exact LinearSection.add_mem (le_sup_left (α := LinearSection) ⟨u, hu, b, hb, rfl⟩)
    (le_sup_right (α := LinearSection) ⟨u, hu, c, hc, rfl⟩)

/-- Left distributivity of `sectionConv` over `⊓`. -/
theorem sectionConv_inf_left (α β γ : LinearSection) :
    sectionConv α (β ⊓ γ) = sectionConv α β ⊓ sectionConv α γ := by
  classical
  refine le_antisymm (le_inf (sectionConv_mono le_rfl (inf_le_left (α := LinearSection)))
    (sectionConv_mono le_rfl (inf_le_right (α := LinearSection)))) ?_
  rintro w ⟨⟨u₁, hu₁, b, hb, hwb⟩, ⟨u₂, hu₂, c, hc, hwc⟩⟩
  let u : FormalSeries := fun k ↦ if ‖u₁ k‖ ≤ ‖u₂ k‖ then u₂ k else u₁ k
  have hle₁ : ∀ k, ‖u₁ k‖ ≤ ‖u k‖ := fun k ↦ by by_cases h : ‖u₁ k‖ ≤ ‖u₂ k‖ <;> simp [u, h]
  have hle₂ : ∀ k, ‖u₂ k‖ ≤ ‖u k‖ := fun k ↦ by
    by_cases h : ‖u₁ k‖ ≤ ‖u₂ k‖ <;> simp [u, h, le_of_not_ge]
  let v : FormalSeries := fun k ↦ if u k = 0 then 0 else w k / u k
  have hside (δ : LinearSection) {x d : FormalSeries} (hd : d ∈ δ) (hwx : w = seriesConv x d)
      (hle : ∀ k, ‖x k‖ ≤ ‖u k‖) : v ∈ δ := δ.downward hd ⟨1, zero_lt_one, fun k ↦ by
    rw [one_mul]; by_cases hu0 : u k = 0; · simp [v, hu0]
    have hwk : ‖w k‖ = ‖x k‖ * ‖d k‖ := by
      simpa [seriesConv_apply, norm_mul] using congrArg (fun f : FormalSeries ↦ ‖f k‖) hwx
    simp only [v, hu0, ↓reduceIte, norm_div, hwk]
    rw [div_le_iff₀ (norm_pos_iff.2 hu0), mul_comm (‖d k‖)]
    exact mul_le_mul_of_nonneg_right (hle k) (norm_nonneg _)⟩
  refine ⟨u, maxAbs_mem hu₁ hu₂, v, ⟨hside β hb hwb hle₁, hside γ hc hwc hle₂⟩, funext fun k ↦ ?_⟩
  by_cases hu0 : u k = 0
  · have hu1 : u₁ k = 0 := norm_le_zero_iff.1 (by simpa [hu0] using hle₁ k)
    have hw0 : w k = 0 := by
      simpa [seriesConv_apply, hu1] using congrArg (fun f : FormalSeries ↦ f k) hwb
    simp [seriesConv_apply, hu0, hw0]
  · simp [seriesConv_apply, v, hu0, mul_div_cancel₀ _ hu0]

end CanonicalSectionsAndDuality

end Papers.arxiv_2407_01632

end
