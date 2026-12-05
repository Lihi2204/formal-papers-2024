/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
   "3-Heisenberg-Robertson-Schrodinger Uncertainty Principle", arXiv:2412.10396 (v1),
   https://arxiv.org/abs/2412.10396. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Topology.Algebra.Module.Multilinear.Bounded

/-!
# 3-Product Spaces, 3-Self-Adjoint Operators, and Uncertainty Definitions

This module defines real 3-product spaces, 3-self-adjoint unbounded linear operators, the
3-uncertainty functional `Δ_x(3, A)`, and the standard Hilbert-space operator uncertainty
`Δ_h(A)`, together with their trilinearity, permutation-symmetry, and multilinear-operator APIs.

## Main declarations

* `Papers.«arxiv-2412.10396».ThreeProductSpace`: Typeclass equipping a real normed space `X` with
  a symmetric trilinear 3-product `⟪x, y, z⟫₃` satisfying `|⟪x, y, z⟫₃| ≤ ‖x‖ * ‖y‖ * ‖z‖`.
* `Papers.«arxiv-2412.10396».threeInner`: The 3-product `X → X → X → ℝ`.
* `Papers.«arxiv-2412.10396».threeInnerContinuousMultilinear`: The 3-product bundled as a
  `ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ X) ℝ` of operator norm at most `1`.
* `Papers.«arxiv-2412.10396».IsThreeSelfAdjoint`: Predicate asserting that a partially defined
  linear operator `A : X →ₗ.[ℝ] X` satisfies `⟪Ax, y, z⟫₃ = ⟪x, Ay, z⟫₃ = ⟪x, y, Az⟫₃` on its
  domain.
* `Papers.«arxiv-2412.10396».threeUncertainty`: The 3-uncertainty `‖Ax - ⟪Ax, x, x⟫₃ • x‖`.
* `Papers.«arxiv-2412.10396».hilbertUncertainty`: The standard Hilbert-space uncertainty
  `‖Ah - ⟪Ah, h⟫ • h‖`.

## Source correspondence

* `ThreeProductSpace`: Definition 2.1 in `HEISENBERG.tex`
  (arXiv:2412.10396v1).
* `IsThreeSelfAdjoint`: Definition 2.3 in `HEISENBERG.tex`.
* `threeUncertainty`: Inline definition preceding Theorem 2.7 in
  `HEISENBERG.tex`.
* `hilbertUncertainty`: Inline definition in Section 1 of
  `HEISENBERG.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2412_10396

section ThreeProduct

/-- A real normed space equipped with a symmetric trilinear 3-product
`⟪·, ·, ·⟫₃ : X × X × X → ℝ` bounded by `|⟪x, y, z⟫₃| ≤ ‖x‖ * ‖y‖ * ‖z‖`. -/
class ThreeProductSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  /-- The real-valued symmetric trilinear 3-product on `X`. -/
  threeInner : X → X → X → ℝ
  /-- Symmetry in the first two arguments. -/
  threeInner_swap_left : ∀ x y z : X, threeInner y x z = threeInner x y z
  /-- Symmetry in the last two arguments. -/
  threeInner_swap_right : ∀ x y z : X, threeInner x z y = threeInner x y z
  /-- Homogeneity in the first argument. -/
  threeInner_smul_left : ∀ (α : ℝ) (x y z : X), threeInner (α • x) y z = α * threeInner x y z
  /-- Additivity in the first argument. -/
  threeInner_add_left : ∀ x w y z : X,
    threeInner (x + w) y z = threeInner x y z + threeInner w y z
  /-- Trilinear norm bound `|⟪x, y, z⟫₃| ≤ ‖x‖ * ‖y‖ * ‖z‖`. -/
  abs_threeInner_le : ∀ x y z : X, |threeInner x y z| ≤ ‖x‖ * ‖y‖ * ‖z‖

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Construct a `ThreeProductSpace` from a symmetric continuous trilinear form of operator
norm at most `1`. -/
@[instance_reducible]
def ThreeProductSpace.ofSymmetricContinuousMultilinear
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ X) ℝ)
    (hsym_left : ∀ x y z : X, T ![y, x, z] = T ![x, y, z])
    (hsym_right : ∀ x y z : X, T ![x, z, y] = T ![x, y, z])
    (hnorm : ‖T‖ ≤ 1) : ThreeProductSpace X where
  threeInner x y z := T ![x, y, z]
  threeInner_swap_left := hsym_left
  threeInner_swap_right := hsym_right
  threeInner_smul_left α x y z := by
    have h := T.map_update_smul ![x, y, z] 0 α x
    have hupd : Function.update (![x, y, z] : Fin 3 → X) 0 (α • x) = ![α • x, y, z] := by
      ext i; fin_cases i <;> rfl
    have hupd0 : Function.update (![x, y, z] : Fin 3 → X) 0 x = ![x, y, z] := by
      ext i; fin_cases i <;> rfl
    rw [hupd, hupd0] at h
    exact h
  threeInner_add_left x w y z := by
    have h := T.map_update_add ![x, y, z] 0 x w
    have hupd0 : Function.update (![x, y, z] : Fin 3 → X) 0 (x + w) = ![x + w, y, z] := by
      ext i; fin_cases i <;> rfl
    have hupd1 : Function.update (![x, y, z] : Fin 3 → X) 0 x = ![x, y, z] := by
      ext i; fin_cases i <;> rfl
    have hupd2 : Function.update (![x, y, z] : Fin 3 → X) 0 w = ![w, y, z] := by
      ext i; fin_cases i <;> rfl
    rw [hupd0, hupd1, hupd2] at h
    exact h
  abs_threeInner_le x y z := by
    have h1 : |T ![x, y, z]| ≤ ‖T‖ * ∏ i : Fin 3, ‖(![x, y, z] : Fin 3 → X) i‖ :=
      T.le_opNorm ![x, y, z]
    have hprod : (∏ i : Fin 3, ‖(![x, y, z] : Fin 3 → X) i‖) = ‖x‖ * ‖y‖ * ‖z‖ := by
      simp [Fin.prod_univ_three, mul_assoc]
    rw [hprod] at h1
    have hnonneg : 0 ≤ ‖x‖ * ‖y‖ * ‖z‖ :=
      mul_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg y)) (norm_nonneg z)
    exact h1.trans (by simpa using mul_le_mul_of_nonneg_right hnorm hnonneg)

variable [ThreeProductSpace X]

/-- The 3-product `⟪x, y, z⟫₃` on a `ThreeProductSpace`. -/
def threeInner (x y z : X) : ℝ :=
  ThreeProductSpace.threeInner x y z

theorem threeInner_def (x y z : X) :
    threeInner x y z = ThreeProductSpace.threeInner x y z :=
  rfl

theorem threeInner_swap_left (x y z : X) :
    threeInner y x z = threeInner x y z :=
  ThreeProductSpace.threeInner_swap_left x y z

theorem threeInner_swap_right (x y z : X) :
    threeInner x z y = threeInner x y z :=
  ThreeProductSpace.threeInner_swap_right x y z

theorem threeInner_swap_outer (x y z : X) :
    threeInner z y x = threeInner x y z := by
  rw [threeInner_swap_left, threeInner_swap_right, threeInner_swap_left]

theorem threeInner_cycle_left (x y z : X) :
    threeInner y z x = threeInner x y z := by
  rw [threeInner_swap_right, threeInner_swap_left]

theorem threeInner_cycle_right (x y z : X) :
    threeInner z x y = threeInner x y z := by
  rw [threeInner_swap_left, threeInner_swap_right]

theorem abs_threeInner_le (x y z : X) :
    |threeInner x y z| ≤ ‖x‖ * ‖y‖ * ‖z‖ :=
  ThreeProductSpace.abs_threeInner_le x y z

theorem threeInner_smul_left (α : ℝ) (x y z : X) :
    threeInner (α • x) y z = α * threeInner x y z :=
  ThreeProductSpace.threeInner_smul_left α x y z

theorem threeInner_smul_mid (α : ℝ) (x y z : X) :
    threeInner x (α • y) z = α * threeInner x y z := by
  rw [← threeInner_swap_left, threeInner_smul_left, threeInner_swap_left]

theorem threeInner_smul_right (α : ℝ) (x y z : X) :
    threeInner x y (α • z) = α * threeInner x y z := by
  rw [← threeInner_swap_outer, threeInner_smul_left, threeInner_swap_outer]

theorem threeInner_add_left (x w y z : X) :
    threeInner (x + w) y z = threeInner x y z + threeInner w y z :=
  ThreeProductSpace.threeInner_add_left x w y z

theorem threeInner_add_mid (x y w z : X) :
    threeInner x (y + w) z = threeInner x y z + threeInner x w z := by
  rw [← threeInner_swap_left, threeInner_add_left, threeInner_swap_left,
    threeInner_swap_left w x z]

theorem threeInner_add_right (x y z w : X) :
    threeInner x y (z + w) = threeInner x y z + threeInner x y w := by
  rw [← threeInner_swap_outer, threeInner_add_left, threeInner_swap_outer,
    threeInner_swap_outer w y x]

@[simp]
theorem threeInner_zero_left (y z : X) : threeInner 0 y z = 0 := by
  have h := threeInner_smul_left 0 (0 : X) y z
  simpa using h

@[simp]
theorem threeInner_zero_mid (x z : X) : threeInner x 0 z = 0 := by
  rw [← threeInner_swap_left, threeInner_zero_left]

@[simp]
theorem threeInner_zero_right (x y : X) : threeInner x y 0 = 0 := by
  rw [← threeInner_swap_outer, threeInner_zero_left]

@[simp]
theorem threeInner_neg_left (x y z : X) : threeInner (-x) y z = -threeInner x y z := by
  have h := threeInner_smul_left (-1) x y z
  simpa using h

@[simp]
theorem threeInner_neg_mid (x y z : X) : threeInner x (-y) z = -threeInner x y z := by
  rw [← threeInner_swap_left, threeInner_neg_left, threeInner_swap_left]

@[simp]
theorem threeInner_neg_right (x y z : X) : threeInner x y (-z) = -threeInner x y z := by
  rw [← threeInner_swap_outer, threeInner_neg_left, threeInner_swap_outer]

theorem threeInner_sub_left (x w y z : X) :
    threeInner (x - w) y z = threeInner x y z - threeInner w y z := by
  rw [sub_eq_add_neg, threeInner_add_left, threeInner_neg_left, ← sub_eq_add_neg]

theorem threeInner_sub_mid (x y w z : X) :
    threeInner x (y - w) z = threeInner x y z - threeInner x w z := by
  rw [sub_eq_add_neg, threeInner_add_mid, threeInner_neg_mid, ← sub_eq_add_neg]

theorem threeInner_sub_right (x y z w : X) :
    threeInner x y (z - w) = threeInner x y z - threeInner x y w := by
  rw [sub_eq_add_neg, threeInner_add_right, threeInner_neg_right, ← sub_eq_add_neg]

/-- Invariance of the 3-product under any permutation of the three argument positions. -/
theorem threeInner_perm (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → X) :
    threeInner (v (σ 0)) (v (σ 1)) (v (σ 2)) = threeInner (v 0) (v 1) (v 2) := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  generalize σ 0 = a, σ 1 = b, σ 2 = c at h01 h02 h12 ⊢
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, Fin.mk_one,
      ne_eq, not_true_eq_false] at h01 h02 h12 ⊢
  · rw [threeInner_swap_right]
  · rw [threeInner_swap_left]
  · rw [threeInner_cycle_left]
  · rw [threeInner_cycle_right]
  · rw [threeInner_swap_outer]

end ThreeProduct

section Multilinear

/-- The 3-product on `X` bundled as a `MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 ↦ X) ℝ`. -/
def threeInnerMultilinear (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [ThreeProductSpace X] : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 ↦ X) ℝ where
  toFun v := threeInner (v 0) (v 1) (v 2)
  map_update_add' := fun {inst} v i x y ↦ by
    have hinst : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hinst
    fin_cases i <;>
      simp only [Function.update_apply, Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, Fin.mk_one,
        Fin.reduceEq, ↓reduceIte, threeInner_add_left, threeInner_add_mid, threeInner_add_right]
  map_update_smul' := fun {inst} v i c x ↦ by
    have hinst : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hinst
    fin_cases i <;>
      simp only [Function.update_apply, Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, Fin.mk_one,
        Fin.reduceEq, ↓reduceIte, threeInner_smul_left, threeInner_smul_mid, threeInner_smul_right,
        RingHom.id_apply, smul_eq_mul]

@[simp]
theorem threeInnerMultilinear_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [ThreeProductSpace X] (v : Fin 3 → X) :
    threeInnerMultilinear X v = threeInner (v 0) (v 1) (v 2) :=
  rfl

/-- The 3-product on `X` bundled as a `ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ X) ℝ`
with operator norm at most `1`. -/
noncomputable def threeInnerContinuousMultilinear (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [ThreeProductSpace X] :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ X) ℝ :=
  (threeInnerMultilinear X).mkContinuous 1 fun v ↦ by
    simpa [Fin.prod_univ_three, mul_assoc] using abs_threeInner_le (v 0) (v 1) (v 2)

@[simp]
theorem threeInnerContinuousMultilinear_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [ThreeProductSpace X] (v : Fin 3 → X) :
    threeInnerContinuousMultilinear X v = threeInner (v 0) (v 1) (v 2) :=
  rfl

theorem norm_threeInnerContinuousMultilinear_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [ThreeProductSpace X] :
    ‖threeInnerContinuousMultilinear X‖ ≤ 1 :=
  MultilinearMap.mkContinuous_norm_le _ zero_le_one _

end Multilinear

section Operators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ThreeProductSpace X]

/-- A partially defined real-linear operator `A : X →ₗ.[ℝ] X` on a 3-product space is
**3-self-adjoint** if `⟪Ax, y, z⟫₃ = ⟪x, Ay, z⟫₃ = ⟪x, y, Az⟫₃` for all `x, y, z ∈ D(A)`. -/
def IsThreeSelfAdjoint (A : X →ₗ.[ℝ] X) : Prop :=
  ∀ x y z : A.domain,
    threeInner (A x) y z = threeInner (x : X) (A y) z ∧
    threeInner (x : X) (A y) z = threeInner (x : X) y (A z)

theorem isThreeSelfAdjoint_iff (A : X →ₗ.[ℝ] X) :
    IsThreeSelfAdjoint A ↔
      ∀ x y z : A.domain, threeInner (A x) y z = threeInner (x : X) (A y) z := by
  refine ⟨fun h x y z ↦ (h x y z).1, fun h x y z ↦ ⟨h x y z, ?_⟩⟩
  calc
    threeInner (x : X) (A y) z = threeInner (A y) x z := threeInner_swap_left _ _ _
    _ = threeInner (y : X) (A x) z := h y x z
    _ = threeInner (A x) y z := threeInner_swap_left _ _ _
    _ = threeInner (A x) z y := threeInner_swap_right _ _ _
    _ = threeInner (x : X) (A z) y := h x z y
    _ = threeInner (x : X) y (A z) := threeInner_swap_right _ _ _

/-- Every everywhere-defined linear map `T : X →ₗ[ℝ] X` satisfying `⟪Tx, y, z⟫₃ = ⟪x, Ty, z⟫₃`
yields a 3-self-adjoint operator `T.toPMap ⊤ : X →ₗ.[ℝ] X`. -/
theorem isThreeSelfAdjoint_toPMap_top {T : X →ₗ[ℝ] X}
    (hT : ∀ x y z : X, threeInner (T x) y z = threeInner x (T y) z) :
    IsThreeSelfAdjoint (T.toPMap ⊤) :=
  (isThreeSelfAdjoint_iff _).mpr fun x y z ↦ hT x y z

theorem IsThreeSelfAdjoint.apply_left_eq_mid {A : X →ₗ.[ℝ] X} (hA : IsThreeSelfAdjoint A)
    (x y z : A.domain) :
    threeInner (A x) y z = threeInner (x : X) (A y) z :=
  (hA x y z).1

theorem IsThreeSelfAdjoint.apply_mid_eq_right {A : X →ₗ.[ℝ] X} (hA : IsThreeSelfAdjoint A)
    (x y z : A.domain) :
    threeInner (x : X) (A y) z = threeInner (x : X) y (A z) :=
  (hA x y z).2

theorem IsThreeSelfAdjoint.apply_left_eq_right {A : X →ₗ.[ℝ] X} (hA : IsThreeSelfAdjoint A)
    (x y z : A.domain) :
    threeInner (A x) y z = threeInner (x : X) y (A z) :=
  (hA x y z).1.trans (hA x y z).2

/-- The **3-uncertainty** `Δ_x(3, A) = ‖Ax - ⟪Ax, x, x⟫₃ • x‖` of an operator `A : X →ₗ.[ℝ] X`
at a point `x ∈ D(A)`. -/
noncomputable def threeUncertainty (A : X →ₗ.[ℝ] X) (x : X) (hx : x ∈ A.domain) : ℝ :=
  ‖A ⟨x, hx⟩ - threeInner (A ⟨x, hx⟩) x x • x‖

theorem threeUncertainty_def (A : X →ₗ.[ℝ] X) (x : X) (hx : x ∈ A.domain) :
    threeUncertainty A x hx = ‖A ⟨x, hx⟩ - threeInner (A ⟨x, hx⟩) x x • x‖ :=
  rfl

theorem threeUncertainty_nonneg (A : X →ₗ.[ℝ] X) (x : X) (hx : x ∈ A.domain) :
    0 ≤ threeUncertainty A x hx :=
  norm_nonneg _

end Operators

section HilbertUncertainty

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The standard **uncertainty** `Δ_h(A) = ‖Ah - ⟪h, Ah⟫ • h‖` of a complex-linear operator
`A : H →ₗ.[ℂ] H` at a vector `h ∈ D(A)` (matching `‖Ah - ⟪Ah, h⟫ • h‖` in the physics convention
where the inner product is linear in its first argument). -/
noncomputable def hilbertUncertainty (A : H →ₗ.[ℂ] H) (h : H) (hh : h ∈ A.domain) : ℝ :=
  ‖A ⟨h, hh⟩ - inner ℂ h (A ⟨h, hh⟩) • h‖

theorem hilbertUncertainty_def (A : H →ₗ.[ℂ] H) (h : H) (hh : h ∈ A.domain) :
    hilbertUncertainty A h hh = ‖A ⟨h, hh⟩ - inner ℂ h (A ⟨h, hh⟩) • h‖ :=
  rfl

theorem hilbertUncertainty_nonneg (A : H →ₗ.[ℂ] H) (h : H) (hh : h ∈ A.domain) :
    0 ≤ hilbertUncertainty A h hh :=
  norm_nonneg _

end HilbertUncertainty

end Papers.arxiv_2412_10396
