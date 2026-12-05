module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S Arut Prakash, Aditya Ganesh Kumar, Prabhu
   Shankar K. C., Lithicka Anandavel, Aditya Lakshmi Narayanan, "Selective Encryption using
   Segmentation Mask with Chaotic Henon Map for Multidimensional Medical Images",
   arXiv:2403.04781, https://arxiv.org/abs/2403.04781. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real

/-!
# The Two-Dimensional Hénon Map and Dynamical Properties

This module formalizes the two-dimensional Hénon chaotic map from Section 3.3 and the parameter
configuration from Section 5 of Prakash et al., *Selective Encryption using Segmentation Mask with
Chaotic Henon Map for Multidimensional Medical Images* (`arXiv:2403.04781`).

## Main definitions

- `Papers.arxiv_2403_04781.henonMap`: the 2D Hénon recurrence
  `(x, y) ↦ (1 - a x^2 + y, b x)` (Section 3.3).
- `Papers.arxiv_2403_04781.henonInv`, `henonEquiv`, `henonHomeomorph`: explicit global inverse,
  bijection, and homeomorphism for `b ≠ 0`.
- `Papers.arxiv_2403_04781.classicalA`, `classicalB`, `paperKey`: the paper's chaotic bifurcation
  parameters `(a, b) = (1.4, 0.3)` (Section 3.3) and key `(0.1, 0.1)` (Section 5).
- `Papers.arxiv_2403_04781.henonFDeriv`, `henonJacobianMatrix`: Fréchet derivative and Jacobian
  matrix of the Hénon map.
- `Papers.arxiv_2403_04781.henonFixedPtPlus`, `henonFixedPtMinus`: the two fixed points.
- `Papers.arxiv_2403_04781.henonPeriodTwoPt`: explicit period-2 orbit point.
- `Papers.arxiv_2403_04781.henonTrappingRegion`: Hénon's 1976 absorbing quadrilateral for
  `(a, b) = (1.4, 0.3)`.

## Main results

- `henonMap_not_linear`, `henonMap_centered_not_additive`: failure of the principle of
  superposition (nonlinearity; Section 3.3).
- `henonMap_bijective_iff`, `henonMap_iterate_injective`: global invertibility iff `b ≠ 0`, and
  trajectory disjointness for distinct encryption keys.
- `hasFDerivAt_henonMap`, `det_henonJacobianMatrix`: exact Fréchet derivative and constant
  Jacobian determinant `-b` (area contraction `|det J| = 0.3 < 1` at classical parameters).
- `fixedPoints_henonMap_eq_pair`: complete classification of fixed points when `a ≠ 0` and
  `(1 - b)^2 + 4 a > 0`.
- `classical_fixedPoints_hyperbolic`: both classical fixed points are hyperbolic saddles with
  eigenvalues satisfying `|λ₁| > 1 > |λ₂| > 0`.
- `minimalPeriod_henonPeriodTwoPt`: genuine period-2 orbit when `4 a > 3 (1 - b)^2`.
- `henonMap_mapsTo_trappingRegion`, `paperKey_orbit_mem_trappingRegion`,
  `paperKey_orbit_bounded`: proof of Hénon's 1976 absorbing quadrilateral theorem and global
  boundedness of every iterate from the paper's encryption key `(0.1, 0.1)`.
-/

public section

namespace Papers.arxiv_2403_04781

/-! ### Definition and Classical Parameters (Sections 3.3 and 5) -/

/-- The classical chaotic Hénon bifurcation parameter `a = 1.4` (Section 3.3). -/
noncomputable def classicalA : ℝ := 7 / 5

/-- The classical chaotic Hénon bifurcation parameter `b = 0.3` (Section 3.3). -/
noncomputable def classicalB : ℝ := 3 / 10

/-- The initial encryption key `(x₀, y₀) = (0.1, 0.1)` used in Section 5. -/
noncomputable def paperKey : ℝ × ℝ := (1 / 10, 1 / 10)

/-- Value of `classicalA = 1.4 = 7 / 5`. -/
theorem classicalA_eq : classicalA = 7 / 5 := by rfl

/-- Value of `classicalB = 0.3 = 3 / 10`. -/
theorem classicalB_eq : classicalB = 3 / 10 := by rfl

/-- Value of `paperKey = (0.1, 0.1) = (1 / 10, 1 / 10)`. -/
theorem paperKey_eq : paperKey = (1 / 10, 1 / 10) := by rfl

/-- The two-dimensional discrete-time Hénon map `H_{a,b}(x, y) = (1 - a x^2 + y, b x)`
(Section 3.3). -/
noncomputable def henonMap (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 - a * p.1 ^ 2 + p.2, b * p.1)

/-- Explicit inverse of the Hénon map for `b ≠ 0`:
`H_{a,b}^{-1}(u, v) = (v / b, u - 1 + a (v / b)^2)`. -/
noncomputable def henonInv (a b : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.2 / b, q.1 - 1 + a * (q.2 / b) ^ 2)

/-- First coordinate of `henonMap a b (x, y)`. -/
@[simp]
theorem henonMap_fst (a b x y : ℝ) : (henonMap a b (x, y)).1 = 1 - a * x ^ 2 + y := by
  rfl

/-- Second coordinate of `henonMap a b (x, y)`. -/
@[simp]
theorem henonMap_snd (a b x y : ℝ) : (henonMap a b (x, y)).2 = b * x := by
  rfl

/-- Value of `henonMap a b` at the origin `(0, 0)`. -/
@[simp]
theorem henonMap_zero (a b : ℝ) : henonMap a b (0, 0) = (1, 0) := by
  simp [henonMap]

/-- First iterate of the paper's key `(0.1, 0.1)` under classical parameters `(1.4, 0.3)`. -/
theorem henonMap_paperKey :
    henonMap classicalA classicalB paperKey = (543 / 500, 3 / 100) := by
  ext <;> simp [henonMap, classicalA, classicalB, paperKey] <;> norm_num

/-! ### Nonlinearity / Failure of Superposition (Section 3.3) -/

/-- The Hénon map fails the principle of superposition (Section 3.3): no `ℝ`-linear map on
`ℝ × ℝ` agrees with `henonMap a b`. -/
theorem henonMap_not_linear (a b : ℝ) :
    ¬ ∃ L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ), ∀ p, L p = henonMap a b p := by
  rintro ⟨L, hL⟩
  have h0 : L (0, 0) = (0, 0) := L.map_zero
  have h1 : L (0, 0) = (1, 0) := by simpa using hL (0, 0)
  have : (0 : ℝ) = 1 := congrArg Prod.fst (h0.symm.trans h1)
  norm_num at this

/-- For `a ≠ 0`, even the origin-centered Hénon map `p ↦ H_{a,b}(p) - H_{a,b}(0, 0)` fails
additivity (superposition) because of the quadratic term `-a x^2`. -/
theorem henonMap_centered_not_additive {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ¬ ∀ p q : ℝ × ℝ,
      henonMap a b (p + q) - henonMap a b (0, 0) =
        (henonMap a b p - henonMap a b (0, 0)) + (henonMap a b q - henonMap a b (0, 0)) := by
  intro h
  have h11 := congrArg Prod.fst (h (1, 0) (1, 0))
  simp [henonMap] at h11
  apply ha
  linarith

/-! ### Global Bijectivity, Homeomorphism, and Orbit Disjointness -/

/-- `henonInv a b` is a left inverse of `henonMap a b` whenever `b ≠ 0`. -/
theorem henonInv_henonMap {a b : ℝ} (hb : b ≠ 0) (p : ℝ × ℝ) :
    henonInv a b (henonMap a b p) = p := by
  rcases p with ⟨x, y⟩
  ext
  · simp only [henonMap, henonInv]
    exact mul_div_cancel_left₀ x hb
  · simp only [henonMap, henonInv]
    field_simp
    ring

/-- `henonInv a b` is a right inverse of `henonMap a b` whenever `b ≠ 0`. -/
theorem henonMap_henonInv {a b : ℝ} (hb : b ≠ 0) (q : ℝ × ℝ) :
    henonMap a b (henonInv a b q) = q := by
  rcases q with ⟨u, v⟩
  ext
  · simp only [henonMap, henonInv]
    field_simp
    ring
  · simp only [henonMap, henonInv]
    exact mul_div_cancel₀ v hb

/-- The Hénon map is bijective on `ℝ × ℝ` if and only if `b ≠ 0`. -/
theorem henonMap_bijective_iff (a b : ℝ) :
    Function.Bijective (henonMap a b) ↔ b ≠ 0 := by
  constructor
  · intro hbij hb
    have hsurj := hbij.2 (0, 1)
    rcases hsurj with ⟨⟨x, y⟩, hxy⟩
    have h2 := congrArg Prod.snd hxy
    simp [henonMap, hb] at h2
  · intro hb
    exact Function.bijective_iff_has_inverse.mpr
      ⟨henonInv a b, henonInv_henonMap hb, henonMap_henonInv hb⟩

/-- The Hénon map as an explicit equivalence `(ℝ × ℝ) ≃ (ℝ × ℝ)` for `b ≠ 0`. -/
noncomputable def henonEquiv (a b : ℝ) (hb : b ≠ 0) : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun := henonMap a b
  invFun := henonInv a b
  left_inv := henonInv_henonMap hb
  right_inv := henonMap_henonInv hb

/-- Forward application of `henonEquiv` equals `henonMap`. -/
@[simp]
theorem henonEquiv_apply (a b : ℝ) (hb : b ≠ 0) (p : ℝ × ℝ) :
    henonEquiv a b hb p = henonMap a b p := by
  rfl

/-- Inverse application of `henonEquiv` equals `henonInv`. -/
@[simp]
theorem henonEquiv_symm_apply (a b : ℝ) (hb : b ≠ 0) (q : ℝ × ℝ) :
    (henonEquiv a b hb).symm q = henonInv a b q := by
  rfl

/-- Continuity of `henonMap a b`. -/
@[fun_prop]
theorem continuous_henonMap (a b : ℝ) : Continuous (henonMap a b) := by
  unfold henonMap
  fun_prop

/-- Continuity of `henonInv a b`. -/
@[fun_prop]
theorem continuous_henonInv (a b : ℝ) : Continuous (henonInv a b) := by
  unfold henonInv
  fun_prop

/-- The Hénon map as a global homeomorphism `(ℝ × ℝ) ≃ₜ (ℝ × ℝ)` for `b ≠ 0`. -/
noncomputable def henonHomeomorph (a b : ℝ) (hb : b ≠ 0) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toEquiv := henonEquiv a b hb
  continuous_toFun := continuous_henonMap a b
  continuous_invFun := continuous_henonInv a b

/-- Forward application of `henonHomeomorph` equals `henonMap`. -/
@[simp]
theorem henonHomeomorph_apply (a b : ℝ) (hb : b ≠ 0) (p : ℝ × ℝ) :
    henonHomeomorph a b hb p = henonMap a b p := by
  rfl

/-- Inverse application of `henonHomeomorph` equals `henonInv`. -/
@[simp]
theorem henonHomeomorph_symm_apply (a b : ℝ) (hb : b ≠ 0) (q : ℝ × ℝ) :
    (henonHomeomorph a b hb).symm q = henonInv a b q := by
  rfl

/-- Distinct initial keys `(x₀, y₀) ≠ (x₀', y₀')` yield strictly distinct iterates at every step
`n : ℕ` whenever `b ≠ 0`. -/
theorem henonMap_iterate_injective {a b : ℝ} (hb : b ≠ 0) (n : ℕ) :
    Function.Injective ((henonMap a b)^[n]) :=
  ((henonMap_bijective_iff a b).mpr hb).1.iterate n

/-! ### Fréchet Derivative and Constant Jacobian Determinant -/

/-- Fréchet derivative of `henonMap a b` at `(x, y)` as a continuous linear map
`(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)`. -/
noncomputable def henonFDeriv (a b x : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((-2 * a * x) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (b • ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Action of `henonFDeriv a b x` on a tangent vector `(dx, dy)`. -/
@[simp]
theorem henonFDeriv_apply (a b x dx dy : ℝ) :
    henonFDeriv a b x (dx, dy) = (-2 * a * x * dx + dy, b * dx) := by
  simp [henonFDeriv]

/-- Exact Fréchet differentiability of `henonMap a b` at every point `p = (x, y) ∈ ℝ × ℝ`. -/
theorem hasFDerivAt_henonMap (a b : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (henonMap a b) (henonFDeriv a b p.1) p := by
  unfold henonMap henonFDeriv
  have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hsq : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    simpa [pow_one] using hfst.pow 2
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - a * q.1 ^ 2 + q.2)
      ((-2 * a * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hconst : HasFDerivAt (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (0 : (ℝ × ℝ) →L[ℝ] ℝ) p :=
      hasFDerivAt_const (1 : ℝ) p
    have hmul : HasFDerivAt (fun q : ℝ × ℝ ↦ a * q.1 ^ 2)
        (a • ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := hsq.const_mul a
    have hsub := (hconst.sub hmul).add hsnd
    convert hsub using 1
    ext
    · simp
      ring
    · simp
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ b * q.1) (b • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hfst.const_mul b
  exact h1.prodMk h2

/-- The `2 × 2` Jacobian matrix of `henonMap a b` at `(x, y)`:
`[[-2 a x, 1], [b, 0]]`. -/
noncomputable def henonJacobianMatrix (a b x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -2 * a * x
    | 0, 1 => 1
    | 1, 0 => b
    | 1, 1 => 0

/-- The Jacobian determinant of `henonMap a b` is identically `-b` at every point `(x, y)`. -/
@[simp]
theorem det_henonJacobianMatrix (a b x : ℝ) : (henonJacobianMatrix a b x).det = -b := by
  rw [Matrix.det_fin_two]
  simp [henonJacobianMatrix]

/-- At the classical parameters `(a, b) = (1.4, 0.3)`, the Hénon map is strictly area-contracting
with constant Jacobian determinant magnitude `|det J| = 0.3 < 1`. -/
theorem abs_det_henonJacobianMatrix_classical (x : ℝ) :
    |(henonJacobianMatrix classicalA classicalB x).det| = 3 / 10 ∧
      |(henonJacobianMatrix classicalA classicalB x).det| < 1 := by
  rw [det_henonJacobianMatrix, classicalB]
  norm_num

/-- Along any `n`-step orbit, the product of Jacobian determinants equals `(-b)^n`. -/
theorem det_prod_henonJacobianMatrix {n : ℕ} (a b : ℝ) (xs : Fin n → ℝ) :
    (∏ k : Fin n, (henonJacobianMatrix a b (xs k)).det) = (-b) ^ n := by
  simp

/-! ### Fixed Points and Hyperbolic Saddle Instability -/

/-- Discriminant `(1 - b)^2 + 4 a` of the Hénon fixed-point quadratic. -/
noncomputable def henonDisc (a b : ℝ) : ℝ :=
  (1 - b) ^ 2 + 4 * a

/-- Positive-branch fixed point of `henonMap a b`. -/
noncomputable def henonFixedPtPlus (a b : ℝ) : ℝ × ℝ :=
  let x := (-(1 - b) + Real.sqrt (henonDisc a b)) / (2 * a)
  (x, b * x)

/-- Negative-branch fixed point of `henonMap a b`. -/
noncomputable def henonFixedPtMinus (a b : ℝ) : ℝ × ℝ :=
  let x := (-(1 - b) - Real.sqrt (henonDisc a b)) / (2 * a)
  (x, b * x)

/-- Fixed points of `henonMap a b` satisfy `y = b x` and `a x^2 + (1 - b) x - 1 = 0`. -/
theorem mem_fixedPoints_henonMap_iff (a b : ℝ) (p : ℝ × ℝ) :
    p ∈ Function.fixedPoints (henonMap a b) ↔
      p.2 = b * p.1 ∧ a * p.1 ^ 2 + (1 - b) * p.1 - 1 = 0 := by
  rcases p with ⟨x, y⟩
  simp only [Function.mem_fixedPoints_iff, henonMap, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2.symm, ?_⟩
    linarith
  · rintro ⟨hy, hq⟩
    refine ⟨?_, hy.symm⟩
    linarith

/-- Complete classification of fixed points of `henonMap a b` when `a ≠ 0` and
`(1 - b)^2 + 4 a ≥ 0`: the fixed-point set is `{henonFixedPtPlus a b, henonFixedPtMinus a b}`. -/
theorem fixedPoints_henonMap_eq_pair {a b : ℝ} (ha : a ≠ 0) (hΔ : 0 ≤ henonDisc a b) :
    Function.fixedPoints (henonMap a b) = {henonFixedPtPlus a b, henonFixedPtMinus a b} := by
  ext ⟨x, y⟩
  rw [mem_fixedPoints_henonMap_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, henonFixedPtPlus, henonFixedPtMinus,
    Prod.mk.injEq]
  have hsq : Real.sqrt (henonDisc a b) ^ 2 = (1 - b) ^ 2 + 4 * a := by
    rw [Real.sq_sqrt hΔ, henonDisc]
  have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  constructor
  · rintro ⟨hy, hq⟩
    have hcomp : (2 * a * x + (1 - b)) ^ 2 = Real.sqrt (henonDisc a b) ^ 2 := by
      rw [hsq]
      nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcomp with hpos | hneg
    · left
      have hx : x = (-(1 - b) + Real.sqrt (henonDisc a b)) / (2 * a) := by
        field_simp
        linarith
      exact ⟨hx, by rw [hy, hx]⟩
    · right
      have hx : x = (-(1 - b) - Real.sqrt (henonDisc a b)) / (2 * a) := by
        field_simp
        linarith
      exact ⟨hx, by rw [hy, hx]⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨rfl, ?_⟩
      field_simp
      nlinarith [hsq]
    · refine ⟨rfl, ?_⟩
      field_simp
      nlinarith [hsq]

/-- When `a ≠ 0` and `(1 - b)^2 + 4 a > 0`, the two Hénon fixed points are distinct. -/
theorem henonFixedPtPlus_ne_minus {a b : ℝ} (ha : a ≠ 0) (hΔ : 0 < henonDisc a b) :
    henonFixedPtPlus a b ≠ henonFixedPtMinus a b := by
  intro h
  have h1 := congrArg Prod.fst h
  simp only [henonFixedPtPlus, henonFixedPtMinus] at h1
  have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  have hsqPos : 0 < Real.sqrt (henonDisc a b) := Real.sqrt_pos.mpr hΔ
  have : -(1 - b) + Real.sqrt (henonDisc a b) = -(1 - b) - Real.sqrt (henonDisc a b) :=
    (div_left_inj₀ h2a).mp h1
  linarith

/-- Characteristic polynomial `λ^2 + 2 a x λ - b` of `henonJacobianMatrix a b x`. -/
noncomputable def henonJacobianCharPoly (a b x lam : ℝ) : ℝ :=
  lam ^ 2 + 2 * a * x * lam - b

/-- Hyperbolic saddle criterion: for any point `(x, y)` with `b > 0` and `|2 a x| > 1 - b`,
the Jacobian characteristic polynomial has two real eigenvalues `λ₁, λ₂` satisfying
`|λ₁| > 1 > |λ₂| > 0`. -/
theorem exists_hyperbolic_eigenvalues {a b x : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (htr : 1 - b < |2 * a * x|) :
    ∃ lam₁ lam₂ : ℝ,
      henonJacobianCharPoly a b x lam₁ = 0 ∧
      henonJacobianCharPoly a b x lam₂ = 0 ∧
      1 < |lam₁| ∧ 0 < |lam₂| ∧ |lam₂| < 1 := by
  set t := 2 * a * x
  set d := Real.sqrt (t ^ 2 + 4 * b)
  have hd_nonneg : 0 ≤ t ^ 2 + 4 * b := by positivity
  have hd_sq : d ^ 2 = t ^ 2 + 4 * b := Real.sq_sqrt hd_nonneg
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  by_cases ht : 0 ≤ t
  · refine ⟨(-t - d) / 2, (-t + d) / 2, ?_, ?_, ?_, ?_, ?_⟩
    · unfold henonJacobianCharPoly
      nlinarith [hd_sq]
    · unfold henonJacobianCharPoly
      nlinarith [hd_sq]
    · have ht' : 1 - b < t := by rwa [abs_of_nonneg ht] at htr
      have hd_gt : 2 - t < d := by
        by_cases h2t : 2 - t ≤ 0
        · linarith
        · push Not at h2t
          have hsq' : (2 - t) ^ 2 < d ^ 2 := by rw [hd_sq]; nlinarith
          nlinarith
      rw [abs_of_neg (by linarith)]
      linarith
    · have hlt : t < d := by
        have : t ^ 2 < d ^ 2 := by rw [hd_sq]; linarith
        nlinarith
      rw [abs_of_pos (by linarith)]
      linarith
    · have ht' : 1 - b < t := by rwa [abs_of_nonneg ht] at htr
      have hd_lt : d < t + 2 := by
        have hsq' : d ^ 2 < (t + 2) ^ 2 := by rw [hd_sq]; nlinarith
        nlinarith
      have hlt : t < d := by
        have : t ^ 2 < d ^ 2 := by rw [hd_sq]; linarith
        nlinarith
      rw [abs_of_pos (by linarith)]
      linarith
  · push Not at ht
    refine ⟨(-t + d) / 2, (-t - d) / 2, ?_, ?_, ?_, ?_, ?_⟩
    · unfold henonJacobianCharPoly
      nlinarith [hd_sq]
    · unfold henonJacobianCharPoly
      nlinarith [hd_sq]
    · have ht' : 1 - b < -t := by rwa [abs_of_neg ht] at htr
      have hd_gt : 2 + t < d := by
        by_cases h2t : 2 + t ≤ 0
        · linarith
        · push Not at h2t
          have hsq' : (2 + t) ^ 2 < d ^ 2 := by rw [hd_sq]; nlinarith
          nlinarith
      rw [abs_of_pos (by linarith)]
      linarith
    · have hlt : -t < d := by
        have : (-t) ^ 2 < d ^ 2 := by rw [hd_sq]; nlinarith
        nlinarith
      rw [abs_of_neg (by linarith)]
      linarith
    · have ht' : 1 - b < -t := by rwa [abs_of_neg ht] at htr
      have hd_lt : d < -t + 2 := by
        have hsq' : d ^ 2 < (-t + 2) ^ 2 := by rw [hd_sq]; nlinarith
        nlinarith
      have hlt : -t < d := by
        have : (-t) ^ 2 < d ^ 2 := by rw [hd_sq]; nlinarith
        nlinarith
      rw [abs_of_neg (by linarith)]
      linarith

/-- At the classical chaotic parameters `(a, b) = (1.4, 0.3)`, every fixed point of the Hénon map
is a hyperbolic saddle with eigenvalues satisfying `|λ₁| > 1 > |λ₂| > 0`. -/
theorem classical_fixedPoints_hyperbolic {p : ℝ × ℝ}
    (hp : p ∈ Function.fixedPoints (henonMap classicalA classicalB)) :
    ∃ lam₁ lam₂ : ℝ,
      henonJacobianCharPoly classicalA classicalB p.1 lam₁ = 0 ∧
      henonJacobianCharPoly classicalA classicalB p.1 lam₂ = 0 ∧
      1 < |lam₁| ∧ 0 < |lam₂| ∧ |lam₂| < 1 := by
  have hΔ : (0 : ℝ) ≤ henonDisc classicalA classicalB := by
    unfold henonDisc classicalA classicalB; norm_num
  have hΔ_gt : (4 : ℝ) < henonDisc classicalA classicalB := by
    unfold henonDisc classicalA classicalB; norm_num
  have hsqrt : (2 : ℝ) < Real.sqrt (henonDisc classicalA classicalB) := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) hΔ_gt
  have hpair := fixedPoints_henonMap_eq_pair (by unfold classicalA; norm_num) hΔ
  rw [hpair] at hp
  apply exists_hyperbolic_eigenvalues (by unfold classicalB; norm_num)
    (by unfold classicalB; norm_num)
  have hbVal : classicalB = 3 / 10 := rfl
  rcases hp with rfl | rfl
  · simp only [henonFixedPtPlus]
    have hval : 2 * classicalA *
        ((-(1 - classicalB) + Real.sqrt (henonDisc classicalA classicalB)) / (2 * classicalA)) =
        -(1 - classicalB) + Real.sqrt (henonDisc classicalA classicalB) := by
      have h2a : 2 * classicalA ≠ 0 := by unfold classicalA; norm_num
      exact mul_div_cancel₀ _ h2a
    rw [hval, abs_of_pos (by linarith)]
    linarith
  · simp only [henonFixedPtMinus]
    have hval : 2 * classicalA *
        ((-(1 - classicalB) - Real.sqrt (henonDisc classicalA classicalB)) / (2 * classicalA)) =
        -(1 - classicalB) - Real.sqrt (henonDisc classicalA classicalB) := by
      have h2a : 2 * classicalA ≠ 0 := by unfold classicalA; norm_num
      exact mul_div_cancel₀ _ h2a
    rw [hval, abs_of_neg (by linarith)]
    linarith

/-! ### Period-2 Orbit Existence (`Function.IsPeriodicPt`, `Function.minimalPeriod`) -/

/-- Explicit period-2 point of `henonMap a b` when `4 a > 3 (1 - b)^2`. -/
noncomputable def henonPeriodTwoPt (a b : ℝ) : ℝ × ℝ :=
  let s := Real.sqrt (4 * a - 3 * (1 - b) ^ 2)
  let x₁ := ((1 - b) + s) / (2 * a)
  let x₂ := ((1 - b) - s) / (2 * a)
  (x₁, b * x₂)

/-- When `a ≠ 0` and `4 a > 3 (1 - b)^2`, `henonPeriodTwoPt a b` has exact minimal period `2`
under `henonMap a b`. -/
theorem minimalPeriod_henonPeriodTwoPt {a b : ℝ} (ha : a ≠ 0)
    (hcrit : 3 * (1 - b) ^ 2 < 4 * a) :
    Function.minimalPeriod (henonMap a b) (henonPeriodTwoPt a b) = 2 := by
  set s := Real.sqrt (4 * a - 3 * (1 - b) ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 4 * a - 3 * (1 - b) ^ 2 := Real.sq_sqrt (by linarith)
  set x₁ := ((1 - b) + s) / (2 * a)
  set x₂ := ((1 - b) - s) / (2 * a)
  have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  have hstep1 : henonMap a b (x₁, b * x₂) = (x₂, b * x₁) := by
    ext
    · simp only [henonMap_fst, x₁, x₂]
      field_simp
      nlinarith [hs_sq]
    · simp [henonMap_snd]
  have hstep2 : henonMap a b (x₂, b * x₁) = (x₁, b * x₂) := by
    ext
    · simp only [henonMap_fst, x₁, x₂]
      field_simp
      nlinarith [hs_sq]
    · simp [henonMap_snd]
  have hper2 : Function.IsPeriodicPt (henonMap a b) 2 (henonPeriodTwoPt a b) := by
    change (henonMap a b)^[2] (x₁, b * x₂) = (x₁, b * x₂)
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hstep1,
      hstep2]
  have hnot1 : ¬ Function.IsPeriodicPt (henonMap a b) 1 (henonPeriodTwoPt a b) := by
    intro h1
    have hfst : x₂ = x₁ := by
      have hfix : henonMap a b (x₁, b * x₂) = (x₁, b * x₂) := by
        simpa [Function.IsPeriodicPt, Function.IsFixedPt, henonPeriodTwoPt] using h1
      rw [hstep1] at hfix
      exact congrArg Prod.fst hfix
    have : (1 - b) - s = (1 - b) + s := (div_left_inj₀ h2a).mp hfst
    linarith
  have hdvd : Function.minimalPeriod (henonMap a b) (henonPeriodTwoPt a b) ∣ 2 :=
    hper2.minimalPeriod_dvd
  have hpos : 0 < Function.minimalPeriod (henonMap a b) (henonPeriodTwoPt a b) :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨2, by norm_num, hper2⟩
  have hle : Function.minimalPeriod (henonMap a b) (henonPeriodTwoPt a b) ≤ 2 :=
    Nat.le_of_dvd (by norm_num) hdvd
  have hne1 : Function.minimalPeriod (henonMap a b) (henonPeriodTwoPt a b) ≠ 1 := by
    intro h1
    apply hnot1
    have := Function.isPeriodicPt_minimalPeriod (henonMap a b) (henonPeriodTwoPt a b)
    rwa [h1] at this
  omega

/-- The classical chaotic Hénon map (`a = 1.4, b = 0.3`) possesses a genuine period-2 orbit. -/
theorem classical_exists_periodTwo :
    ∃ p : ℝ × ℝ, Function.minimalPeriod (henonMap classicalA classicalB) p = 2 :=
  ⟨henonPeriodTwoPt classicalA classicalB,
    minimalPeriod_henonPeriodTwoPt (by unfold classicalA; norm_num)
      (by unfold classicalA classicalB; norm_num)⟩

/-! ### Hénon (1976) Absorbing Trapping Region and Boundedness of the Paper's Key `(0.1, 0.1)` -/

/-- Hénon's 1976 absorbing quadrilateral `Q ⊂ ℝ × ℝ` with vertices
`A = (-1.33, 0.42)`, `B = (1.32, 0.133)`, `C = (1.245, -0.14)`, `D = (-1.06, -0.5)`,
characterized by its four exact integer half-plane inequalities. -/
def henonTrappingRegion : Set (ℝ × ℝ) :=
  {p |
    -28700 * p.1 - 265000 * p.2 + 73129 ≥ 0 ∧
    -18200 * p.1 + 5000 * p.2 + 23359 ≥ 0 ∧
    -3600 * p.1 + 23050 * p.2 + 7709 ≥ 0 ∧
    4600 * p.1 + 1350 * p.2 + 5551 ≥ 0}

/-- Every point in `henonTrappingRegion` satisfies the explicit coordinate box bounds
`-1.33 ≤ x ≤ 1.32` and `-0.5 ≤ y ≤ 0.42`. -/
theorem henonTrappingRegion_bounds {p : ℝ × ℝ} (hp : p ∈ henonTrappingRegion) :
    -133 / 100 ≤ p.1 ∧ p.1 ≤ 132 / 100 ∧ -1 / 2 ≤ p.2 ∧ p.2 ≤ 42 / 100 := by
  rcases hp with ⟨hAB, hBC, hCD, hDA⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Hénon (1976) Absorbing Trapping Region Theorem**: for the classical chaotic parameters
`(a, b) = (1.4, 0.3)`, `henonMap` maps `henonTrappingRegion` strictly into itself. -/
theorem henonMap_mapsTo_trappingRegion :
    Set.MapsTo (henonMap classicalA classicalB) henonTrappingRegion henonTrappingRegion := by
  rintro ⟨x, y⟩ ⟨hAB, hBC, hCD, hDA⟩
  have hxmin : -133 / 100 ≤ x := by linarith
  have hxmax : x ≤ 132 / 100 := by linarith
  simp only [henonTrappingRegion, Set.mem_ofPred_eq, henonMap_fst, henonMap_snd,
    classicalA, classicalB]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Target AB eliminated against source AB: globally convex quadratic with min > 199 > 0.
    nlinarith [sq_nonneg (x - 19 / 20)]
  · -- Target BC eliminated against source AB: globally convex quadratic with min > 18 > 0.
    nlinarith [sq_nonneg (x + 7 / 100)]
  · -- Target CD eliminated against source AB: globally convex quadratic with min > 468 > 0.
    nlinarith [sq_nonneg (x + 72 / 100)]
  · -- Target DA eliminated piecewise across [-1.33, -1.06], [-1.06, 1.245], [1.245, 1.32].
    by_cases h1 : x ≤ -106 / 100
    · nlinarith [mul_nonneg (show (0 : ℝ) ≤ x + 133 / 100 by linarith)
        (show (0 : ℝ) ≤ -106 / 100 - x by linarith)]
    · by_cases h2 : x ≤ 1245 / 1000
      · nlinarith [mul_nonneg (show (0 : ℝ) ≤ x + 106 / 100 by linarith)
          (show (0 : ℝ) ≤ 1245 / 1000 - x by linarith)]
      · nlinarith [mul_nonneg (show (0 : ℝ) ≤ x - 1245 / 1000 by linarith)
          (show (0 : ℝ) ≤ 132 / 100 - x by linarith)]

/-- The paper's initial encryption key `(0.1, 0.1)` (Section 5) lies inside
`henonTrappingRegion`. -/
theorem paperKey_mem_trappingRegion : paperKey ∈ henonTrappingRegion := by
  simp only [henonTrappingRegion, Set.mem_ofPred_eq, paperKey]
  norm_num

/-- Every iterate of the paper's key `(0.1, 0.1)` under the classical Hénon map `(1.4, 0.3)` remains
inside `henonTrappingRegion` for all `n : ℕ`. -/
theorem paperKey_orbit_mem_trappingRegion (n : ℕ) :
    (henonMap classicalA classicalB)^[n] paperKey ∈ henonTrappingRegion :=
  henonMap_mapsTo_trappingRegion.iterate n paperKey_mem_trappingRegion

/-- Global boundedness of the chaotic keystream orbit generated from the paper's key `(0.1, 0.1)`:
every iterate satisfies `|x_n| ≤ 1.33` and `|y_n| ≤ 0.5`. -/
theorem paperKey_orbit_bounded (n : ℕ) :
    |((henonMap classicalA classicalB)^[n] paperKey).1| ≤ 133 / 100 ∧
      |((henonMap classicalA classicalB)^[n] paperKey).2| ≤ 1 / 2 := by
  have ⟨hx1, hx2, hy1, hy2⟩ := henonTrappingRegion_bounds (paperKey_orbit_mem_trappingRegion n)
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end Papers.arxiv_2403_04781
