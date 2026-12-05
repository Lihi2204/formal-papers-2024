module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, "Toda field theories and
   Calogero models associated to infinite Weyl groups", arXiv:2409.19161 (v1),
   https://arxiv.org/abs/2409.19161, DOI: https://doi.org/10.1088/1742-6596/2912/1/012021.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shared Definitions for Lorentzian Root Systems, Weyl Reflections, and Root Data

Core definitions and canonical bilinear-form, root-system, Weyl-reflection, and concrete
finite root-data (`A₂` and `E₈`) APIs for the formalization of Andreas Fring (2024),
*Toda field theories and Calogero models associated to infinite Weyl groups* (`arXiv:2409.19161v1`),
under standard Lean axioms.

## Main declarations

* `eucDot`, `lorentzDot`, `embedEuc`, `nullK`, `nullKBar`, `lorentzVec_ext`: Euclidean and
  Lorentzian bilinear forms, null basis pairs `(k_i, \bar{k}_i)`, and coordinate extensionality.
* `ExtendedRootDatum`, `ExtRootIdx`, `extRoot`, `extCartanMatrix`: `n`-extended root system.
* `weylRefl`, `extWeylRefl`, `coxeterWord`, `defaultRootOrder`, `coxeterElem`: Weyl
  reflections and Coxeter elements.
* `a2RootDatum`, `e8RootDatum`: concrete realizations of `A₂` in `ℝ³` and `E₈` in `ℝ⁸`
  matching `CartanMatrix.A 2` and `CartanMatrix.E 8`.

## Source correspondence

* `lorentzDot`, `nullK`, `nullKBar`: `\label{vecmult}` and null-basis pairs in Section 2.
* `extRoot`: `\label{roots}` in Section 2.
* `weylRefl`, `coxeterElem`: `\label{Weyldef}` and following Coxeter product in Section 2.
* `a2RootDatum`: explicit `A₂` root subsystem in Section 4.
* `e8RootDatum`: `E₈` base datum used in Sections 2 and 3.
-/

public section

namespace Papers.arxiv_2409_19161

/-! ### 1. Euclidean and Lorentzian Bilinear Forms and Null Basis Vectors -/

/-- Standard Euclidean bilinear form on `Fin ℓ → ℝ`. -/
def eucDot (ℓ : ℕ) : LinearMap.BilinForm ℝ (Fin ℓ → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y ↦ ∑ i : Fin ℓ, x i * y i)
    (fun _ _ _ ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [mul_left_comm, Finset.mul_sum])

/-- Coordinate expansion of `eucDot`. -/
theorem eucDot_apply (ℓ : ℕ) (x y : Fin ℓ → ℝ) :
    eucDot ℓ x y = ∑ i : Fin ℓ, x i * y i := by rw [eucDot]; rfl

/-- Symmetry of the Euclidean bilinear form. -/
theorem eucDot_symm (ℓ : ℕ) : (eucDot ℓ).IsSymm :=
  ⟨fun _ _ ↦ by simp [eucDot_apply, mul_comm]⟩

/-- Commutativity of `eucDot`. -/
theorem eucDot_comm (ℓ : ℕ) (x y : Fin ℓ → ℝ) : eucDot ℓ x y = eucDot ℓ y x :=
  (eucDot_symm ℓ).eq x y

/-- Lorentzian bilinear form on `Fin (ℓ + 2 * m) → ℝ` with `ℓ` Euclidean and `m` hyperbolic
pairs. -/
def lorentzDot (ℓ m : ℕ) : LinearMap.BilinForm ℝ (Fin (ℓ + 2 * m) → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun x y ↦ (∑ i : Fin ℓ, x ⟨i.1, by omega⟩ * y ⟨i.1, by omega⟩) -
      ∑ i : Fin m, (x ⟨ℓ + 2 * i.1, by omega⟩ * y ⟨ℓ + 2 * i.1 + 1, by omega⟩ +
        x ⟨ℓ + 2 * i.1 + 1, by omega⟩ * y ⟨ℓ + 2 * i.1, by omega⟩))
    (fun _ _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_sub, mul_add, mul_assoc,
      Finset.mul_sum])
    (fun _ _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_sub, mul_add, mul_left_comm,
      Finset.mul_sum])

/-- Coordinate expansion of `lorentzDot`. -/
theorem lorentzDot_apply (ℓ m : ℕ) (x y : Fin (ℓ + 2 * m) → ℝ) :
    lorentzDot ℓ m x y = (∑ i : Fin ℓ, x ⟨i.1, by omega⟩ * y ⟨i.1, by omega⟩) -
      ∑ i : Fin m, (x ⟨ℓ + 2 * i.1, by omega⟩ * y ⟨ℓ + 2 * i.1 + 1, by omega⟩ +
        x ⟨ℓ + 2 * i.1 + 1, by omega⟩ * y ⟨ℓ + 2 * i.1, by omega⟩) := by
  rw [lorentzDot]; rfl

/-- Symmetry of the Lorentzian bilinear form. -/
theorem lorentzDot_symm (ℓ m : ℕ) : (lorentzDot ℓ m).IsSymm :=
  ⟨fun _ _ ↦ by
    simp only [lorentzDot_apply]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩

/-- Commutativity of `lorentzDot`. -/
theorem lorentzDot_comm (ℓ m : ℕ) (x y : Fin (ℓ + 2 * m) → ℝ) :
    lorentzDot ℓ m x y = lorentzDot ℓ m y x := (lorentzDot_symm ℓ m).eq x y

theorem lorentzDot_add_left {ℓ m : ℕ} (x₁ x₂ y : Fin (ℓ + 2 * m) → ℝ) :
    lorentzDot ℓ m (x₁ + x₂) y = lorentzDot ℓ m x₁ y + lorentzDot ℓ m x₂ y := by
  rw [map_add, LinearMap.add_apply]
@[simp] theorem lorentzDot_add_right {ℓ m : ℕ} (x y₁ y₂ : Fin (ℓ + 2 * m) → ℝ) :
    lorentzDot ℓ m x (y₁ + y₂) = lorentzDot ℓ m x y₁ + lorentzDot ℓ m x y₂ :=
  map_add (lorentzDot ℓ m x) y₁ y₂
theorem lorentzDot_sub_left {ℓ m : ℕ} (x₁ x₂ y : Fin (ℓ + 2 * m) → ℝ) :
    lorentzDot ℓ m (x₁ - x₂) y = lorentzDot ℓ m x₁ y - lorentzDot ℓ m x₂ y := by
  rw [map_sub, LinearMap.sub_apply]
@[simp] theorem lorentzDot_sub_right {ℓ m : ℕ} (x y₁ y₂ : Fin (ℓ + 2 * m) → ℝ) :
    lorentzDot ℓ m x (y₁ - y₂) = lorentzDot ℓ m x y₁ - lorentzDot ℓ m x y₂ :=
  map_sub (lorentzDot ℓ m x) y₁ y₂
theorem lorentzDot_neg_left {ℓ m : ℕ} (x y : Fin (ℓ + 2 * m) → ℝ) :
    lorentzDot ℓ m (-x) y = -lorentzDot ℓ m x y := by rw [map_neg, LinearMap.neg_apply]
@[simp] theorem lorentzDot_neg_right {ℓ m : ℕ} (x y : Fin (ℓ + 2 * m) → ℝ) :
    lorentzDot ℓ m x (-y) = -lorentzDot ℓ m x y := map_neg (lorentzDot ℓ m x) y
theorem lorentzDot_smul_left {ℓ m : ℕ} (c : ℝ) (x y : Fin (ℓ + 2 * m) → ℝ) :
    lorentzDot ℓ m (c • x) y = c * lorentzDot ℓ m x y := by
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
theorem lorentzDot_smul_right {ℓ m : ℕ} (c : ℝ) (x y : Fin (ℓ + 2 * m) → ℝ) :
    lorentzDot ℓ m x (c • y) = c * lorentzDot ℓ m x y := by rw [map_smul, smul_eq_mul]
theorem lorentzDot_zero_left {ℓ m : ℕ} (y : Fin (ℓ + 2 * m) → ℝ) :
    lorentzDot ℓ m 0 y = 0 := by rw [map_zero, LinearMap.zero_apply]
@[simp] theorem lorentzDot_zero_right {ℓ m : ℕ} (x : Fin (ℓ + 2 * m) → ℝ) :
    lorentzDot ℓ m x 0 = 0 := map_zero (lorentzDot ℓ m x)
/-- Left additivity of `lorentzDot` over finite sums. -/
theorem lorentzDot_sum_left {ℓ m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Fin (ℓ + 2 * m) → ℝ) (y : Fin (ℓ + 2 * m) → ℝ) :
    lorentzDot ℓ m (∑ i ∈ s, f i) y = ∑ i ∈ s, lorentzDot ℓ m (f i) y := by
  rw [map_sum, LinearMap.sum_apply]
/-- Right additivity of `lorentzDot` over finite sums. -/
theorem lorentzDot_sum_right {ℓ m : ℕ} {ι : Type*} (s : Finset ι)
    (x : Fin (ℓ + 2 * m) → ℝ) (f : ι → Fin (ℓ + 2 * m) → ℝ) :
    lorentzDot ℓ m x (∑ i ∈ s, f i) = ∑ i ∈ s, lorentzDot ℓ m x (f i) :=
  map_sum (lorentzDot ℓ m x) f s

/-- Linear embedding of the `ℓ`-dimensional Euclidean space into `Fin (ℓ + 2 * m) → ℝ`. -/
def embedEuc (ℓ m : ℕ) : (Fin ℓ → ℝ) →ₗ[ℝ] (Fin (ℓ + 2 * m) → ℝ) where
  toFun v idx := if h : idx.1 < ℓ then v ⟨idx.1, h⟩ else 0
  map_add' _ _ := by ext idx; by_cases h : idx.1 < ℓ <;> simp [h]
  map_smul' _ _ := by ext idx; by_cases h : idx.1 < ℓ <;> simp [h]

theorem embedEuc_apply (ℓ m : ℕ) (v : Fin ℓ → ℝ) (idx : Fin (ℓ + 2 * m)) :
    embedEuc ℓ m v idx = if h : idx.1 < ℓ then v ⟨idx.1, h⟩ else 0 := by rw [embedEuc]; rfl
@[simp] theorem embedEuc_apply_lt (ℓ m : ℕ) (v : Fin ℓ → ℝ) {idx : Fin (ℓ + 2 * m)}
    (h : idx.1 < ℓ) : embedEuc ℓ m v idx = v ⟨idx.1, h⟩ := by rw [embedEuc_apply]; simp [h]
@[simp] theorem embedEuc_apply_ge (ℓ m : ℕ) (v : Fin ℓ → ℝ) {idx : Fin (ℓ + 2 * m)}
    (h : ℓ ≤ idx.1) : embedEuc ℓ m v idx = 0 := by
  rw [embedEuc_apply]; simp [Nat.not_lt_of_ge h]

/-- First null basis vector `k_i = (1, 0)` in the `i`-th hyperbolic pair. -/
def nullK (ℓ m : ℕ) (i : Fin m) : Fin (ℓ + 2 * m) → ℝ := Pi.single ⟨ℓ + 2 * i.1, by omega⟩ 1
/-- Second null basis vector `\bar{k}_i = (0, -1)` in the `i`-th hyperbolic pair. -/
def nullKBar (ℓ m : ℕ) (i : Fin m) : Fin (ℓ + 2 * m) → ℝ :=
  Pi.single ⟨ℓ + 2 * i.1 + 1, by omega⟩ (-1)

theorem nullK_apply (ℓ m : ℕ) (i : Fin m) (idx : Fin (ℓ + 2 * m)) :
    nullK ℓ m i idx = if idx.1 = ℓ + 2 * i.1 then 1 else 0 := by
  rw [nullK, Pi.single_apply]; congr 1; exact propext Fin.ext_iff
theorem nullKBar_apply (ℓ m : ℕ) (i : Fin m) (idx : Fin (ℓ + 2 * m)) :
    nullKBar ℓ m i idx = if idx.1 = ℓ + 2 * i.1 + 1 then -1 else 0 := by
  rw [nullKBar, Pi.single_apply]; congr 1; exact propext Fin.ext_iff

/-- Extensionality on `Fin (ℓ + 2 * m) → ℝ` split into Euclidean, even-hyperbolic, and
odd-hyperbolic coordinates. -/
theorem lorentzVec_ext {ℓ m : ℕ} {x y : Fin (ℓ + 2 * m) → ℝ}
    (heuc : ∀ k : Fin ℓ, x ⟨k.1, by omega⟩ = y ⟨k.1, by omega⟩)
    (heven : ∀ p : Fin m, x ⟨ℓ + 2 * p.1, by omega⟩ = y ⟨ℓ + 2 * p.1, by omega⟩)
    (hodd : ∀ p : Fin m, x ⟨ℓ + 2 * p.1 + 1, by omega⟩ = y ⟨ℓ + 2 * p.1 + 1, by omega⟩) :
    x = y := by
  ext idx
  by_cases hlt : idx.1 < ℓ
  · exact heuc ⟨idx.1, hlt⟩
  · have hq : (idx.1 - ℓ) / 2 < m := by have := idx.isLt; omega
    rcases Nat.even_or_odd (idx.1 - ℓ) with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hi : (⟨ℓ + 2 * ((idx.1 - ℓ) / 2), by omega⟩ : Fin (ℓ + 2 * m)) = idx := by
        ext; dsimp; omega
      simpa [hi] using heven ⟨(idx.1 - ℓ) / 2, hq⟩
    · have hi : (⟨ℓ + 2 * ((idx.1 - ℓ) / 2) + 1, by omega⟩ : Fin (ℓ + 2 * m)) = idx := by
        ext; dsimp; omega
      simpa [hi] using hodd ⟨(idx.1 - ℓ) / 2, hq⟩

theorem embedEuc_euc (ℓ m : ℕ) (v : Fin ℓ → ℝ) (k : Fin ℓ) :
    embedEuc ℓ m v ⟨k.1, by omega⟩ = v k := by simp [k.isLt]
theorem embedEuc_even (ℓ m : ℕ) (v : Fin ℓ → ℝ) (p : Fin m) :
    embedEuc ℓ m v ⟨ℓ + 2 * p.1, by omega⟩ = 0 := embedEuc_apply_ge ℓ m v (by simp)
@[simp] theorem embedEuc_odd (ℓ m : ℕ) (v : Fin ℓ → ℝ) (p : Fin m) :
    embedEuc ℓ m v ⟨ℓ + 2 * p.1 + 1, by omega⟩ = 0 := embedEuc_apply_ge ℓ m v (by simp; omega)
@[simp] theorem nullK_euc (ℓ m : ℕ) (i : Fin m) (k : Fin ℓ) :
    nullK ℓ m i ⟨k.1, by omega⟩ = 0 := by
  rw [nullK_apply, ite_eq_right_iff]; intro h; dsimp at h; have := k.isLt; omega
@[simp] theorem nullK_even (ℓ m : ℕ) (i p : Fin m) :
    nullK ℓ m i ⟨ℓ + 2 * p.1, by omega⟩ = if i = p then 1 else 0 := by
  rw [nullK_apply]; simp [Fin.ext_iff, eq_comm]
@[simp] theorem nullK_odd (ℓ m : ℕ) (i p : Fin m) :
    nullK ℓ m i ⟨ℓ + 2 * p.1 + 1, by omega⟩ = 0 := by
  rw [nullK_apply, ite_eq_right_iff]; intro h; dsimp at h; omega
@[simp] theorem nullKBar_euc (ℓ m : ℕ) (i : Fin m) (k : Fin ℓ) :
    nullKBar ℓ m i ⟨k.1, by omega⟩ = 0 := by
  rw [nullKBar_apply, ite_eq_right_iff]; intro h; dsimp at h; have := k.isLt; omega
@[simp] theorem nullKBar_even (ℓ m : ℕ) (i p : Fin m) :
    nullKBar ℓ m i ⟨ℓ + 2 * p.1, by omega⟩ = 0 := by
  rw [nullKBar_apply, ite_eq_right_iff]; intro h; dsimp at h; omega
@[simp] theorem nullKBar_odd (ℓ m : ℕ) (i p : Fin m) :
    nullKBar ℓ m i ⟨ℓ + 2 * p.1 + 1, by omega⟩ = if i = p then -1 else 0 := by
  rw [nullKBar_apply]; simp [Fin.ext_iff, eq_comm]

@[simp] theorem lorentzDot_eq_euclidean (ℓ m : ℕ) (x y : Fin ℓ → ℝ) :
    lorentzDot ℓ m (embedEuc ℓ m x) (embedEuc ℓ m y) = eucDot ℓ x y := by
  simp [lorentzDot_apply, eucDot_apply]
@[simp] theorem lorentzDot_nullK_nullK (ℓ m : ℕ) (i j : Fin m) :
    lorentzDot ℓ m (nullK ℓ m i) (nullK ℓ m j) = 0 := by simp [lorentzDot_apply]
@[simp] theorem lorentzDot_nullKBar_nullKBar (ℓ m : ℕ) (i j : Fin m) :
    lorentzDot ℓ m (nullKBar ℓ m i) (nullKBar ℓ m j) = 0 := by simp [lorentzDot_apply]
@[simp] theorem lorentzDot_nullK_nullKBar (ℓ m : ℕ) (i j : Fin m) :
    lorentzDot ℓ m (nullK ℓ m i) (nullKBar ℓ m j) = if i = j then 1 else 0 := by
  simp only [lorentzDot_apply, nullK_euc, nullK_even, nullK_odd, nullKBar_euc, nullKBar_even,
    nullKBar_odd, mul_zero, add_zero, Finset.sum_const_zero, zero_sub]
  have hc : (∑ p : Fin m, (if i = p then (1 : ℝ) else 0) * (if j = p then -1 else 0)) =
      ∑ p : Fin m, if p = i then (if j = p then (-1 : ℝ) else 0) else 0 :=
    Finset.sum_congr rfl fun p _ ↦ by
      by_cases hip : p = i
      · subst hip; simp
      · simp [hip, Ne.symm hip]
  rw [hc, Finset.sum_ite_eq' Finset.univ i]; simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]
@[simp] theorem lorentzDot_nullKBar_nullK (ℓ m : ℕ) (i j : Fin m) :
    lorentzDot ℓ m (nullKBar ℓ m i) (nullK ℓ m j) = if i = j then 1 else 0 := by
  rw [lorentzDot_comm, lorentzDot_nullK_nullKBar]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]
@[simp] theorem lorentzDot_embedEuc_nullK (ℓ m : ℕ) (x : Fin ℓ → ℝ) (i : Fin m) :
    lorentzDot ℓ m (embedEuc ℓ m x) (nullK ℓ m i) = 0 := by simp [lorentzDot_apply]
@[simp] theorem lorentzDot_nullK_embedEuc (ℓ m : ℕ) (i : Fin m) (x : Fin ℓ → ℝ) :
    lorentzDot ℓ m (nullK ℓ m i) (embedEuc ℓ m x) = 0 := by
  rw [lorentzDot_comm, lorentzDot_embedEuc_nullK]
@[simp] theorem lorentzDot_embedEuc_nullKBar (ℓ m : ℕ) (x : Fin ℓ → ℝ) (i : Fin m) :
    lorentzDot ℓ m (embedEuc ℓ m x) (nullKBar ℓ m i) = 0 := by simp [lorentzDot_apply]
@[simp] theorem lorentzDot_nullKBar_embedEuc (ℓ m : ℕ) (i : Fin m) (x : Fin ℓ → ℝ) :
    lorentzDot ℓ m (nullKBar ℓ m i) (embedEuc ℓ m x) = 0 := by
  rw [lorentzDot_comm, lorentzDot_embedEuc_nullKBar]

/-! ### 2. `n`-Extended Root System -/

/-- Finite simply-laced / normalized simple root datum on `Fin ℓ → ℝ`. -/
structure ExtendedRootDatum (r ℓ : ℕ) where
  /-- Simple roots `α_1, …, α_r` of the finite algebra. -/
  alpha : Fin r → (Fin ℓ → ℝ)
  /-- Fundamental weights `λ_1^f, …, λ_r^f` of the finite algebra. -/
  lambdaFin : Fin r → (Fin ℓ → ℝ)
  /-- Kac labels (marks) `n_1, …, n_r` expanding the highest root `θ`. -/
  kacLabel : Fin r → ℕ
  /-- Coxeter number `h = 1 + ∑ n_i`. -/
  h : ℕ
  /-- Normalization `α_i · α_i = 2`. -/
  alpha_sq : ∀ i : Fin r, eucDot ℓ (alpha i) (alpha i) = 2
  /-- Normalization `θ · θ = 2` of the highest root. -/
  theta_sq : eucDot ℓ (∑ i : Fin r, (kacLabel i : ℝ) • alpha i)
    (∑ i : Fin r, (kacLabel i : ℝ) • alpha i) = 2
  /-- Defining duality `λ_i^f · α_j = δ_{ij}`. -/
  lambdaFin_dot_alpha : ∀ i j : Fin r, eucDot ℓ (lambdaFin i) (alpha j) = if i = j then 1 else 0
  /-- Relation between Kac labels and Coxeter number. -/
  kacLabel_sum : (∑ i : Fin r, kacLabel i) + 1 = h
  /-- Finite Freudenthal--de Vries norm squared of `ρ^f`. -/
  rhoFin_sq : eucDot ℓ (∑ i : Fin r, lambdaFin i) (∑ i : Fin r, lambdaFin i) =
    ((h : ℝ) * ((h : ℝ) + 1) * (r : ℝ)) / 12

namespace ExtendedRootDatum

/-- Highest root `θ = ∑ i, n_i α_i`. -/
def theta {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) : Fin ℓ → ℝ :=
  ∑ i : Fin r, (D.kacLabel i : ℝ) • D.alpha i
theorem theta_def {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) :
    D.theta = ∑ i : Fin r, (D.kacLabel i : ℝ) • D.alpha i := by rw [theta]
@[simp] theorem eucDot_theta_theta {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) :
    eucDot ℓ D.theta D.theta = 2 := by rw [theta_def]; exact D.theta_sq
@[simp] theorem eucDot_lambdaFin_theta {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (i : Fin r) :
    eucDot ℓ (D.lambdaFin i) D.theta = D.kacLabel i := by
  rw [theta_def, map_sum]
  simp only [map_smul, smul_eq_mul, D.lambdaFin_dot_alpha, mul_ite, mul_one, mul_zero]
  have hc : (∑ x : Fin r, if i = x then (D.kacLabel x : ℝ) else 0) =
      ∑ x : Fin r, if x = i then (D.kacLabel x : ℝ) else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by simp [eq_comm]
  rw [hc, Finset.sum_ite_eq' Finset.univ i]; simp

/-- Finite Weyl vector `ρ^f = ∑ i, λ_i^f`. -/
def rhoFin {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) : Fin ℓ → ℝ := ∑ i : Fin r, D.lambdaFin i
theorem rhoFin_def {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) :
    D.rhoFin = ∑ i : Fin r, D.lambdaFin i := by rw [rhoFin]
@[simp] theorem eucDot_rhoFin_rhoFin {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) :
    eucDot ℓ D.rhoFin D.rhoFin = ((D.h : ℝ) * ((D.h : ℝ) + 1) * (r : ℝ)) / 12 := by
  rw [rhoFin_def]; exact D.rhoFin_sq

end ExtendedRootDatum

/-- Index set `{-n, …, -1, 0, 1, …, r}` for the `n`-extended root system. -/
inductive ExtRootIdx (r n : ℕ) : Type
  /-- Finite simple root index `1, …, r`. -/
  | finite : Fin r → ExtRootIdx r n
  /-- Affine root index `0`. -/
  | affine : ExtRootIdx r n
  /-- Lorentzian extension index `-1, …, -n` (encoded by `0, …, n - 1`). -/
  | lorentz : Fin n → ExtRootIdx r n
  deriving DecidableEq, Repr

/-- Equivalence between `ExtRootIdx r n` and `Fin r ⊕ Unit ⊕ Fin n`. -/
def extRootIdxEquivSum (r n : ℕ) : ExtRootIdx r n ≃ Fin r ⊕ Unit ⊕ Fin n where
  toFun | .finite i => .inl i | .affine => .inr (.inl ()) | .lorentz j => .inr (.inr j)
  invFun | .inl i => .finite i | .inr (.inl ()) => .affine | .inr (.inr j) => .lorentz j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | ⟨⟨⟩ | j⟩ <;> rfl

/-- Finite typeclass instance for `ExtRootIdx r n`. -/
instance instFintypeExtRootIdx (r n : ℕ) : Fintype (ExtRootIdx r n) :=
  Fintype.ofEquiv (Fin r ⊕ Unit ⊕ Fin n) (extRootIdxEquivSum r n).symm

/-- Cardinality of `ExtRootIdx r n`. -/
theorem card_extRootIdx (r n : ℕ) : Fintype.card (ExtRootIdx r n) = r + 1 + n := by
  rw [Fintype.card_congr (extRootIdxEquivSum r n)]; simp [add_comm, add_left_comm]

/-- Decomposition of a sum over `ExtRootIdx r n` into finite, affine, and Lorentzian parts. -/
theorem sum_extRootIdx {M : Type*} [AddCommMonoid M] (r n : ℕ) (f : ExtRootIdx r n → M) :
    (∑ i : ExtRootIdx r n, f i) =
      (∑ i : Fin r, f (.finite i)) + f .affine + ∑ j : Fin n, f (.lorentz j) := by
  let g : Fin r ⊕ Unit ⊕ Fin n → M := Sum.elim (fun i ↦ f (.finite i))
    (Sum.elim (fun _ ↦ f .affine) (fun j ↦ f (.lorentz j)))
  rw [Fintype.sum_equiv (extRootIdxEquivSum r n) f g (fun x ↦ by cases x <;> rfl)]
  simp [g, Fintype.sum_sum_type, add_assoc]

/-- The `n`-extended simple roots `α_i^{(n)}` in `Fin (ℓ + 2 * n) → ℝ`. -/
def extRoot {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n] :
    ExtRootIdx r n → Fin (ℓ + 2 * n) → ℝ
  | .finite i => embedEuc ℓ n (D.alpha i)
  | .affine => nullK ℓ n 0 - embedEuc ℓ n D.theta
  | .lorentz j => if j.1 = 0 then -(nullK ℓ n 0 + nullKBar ℓ n 0)
    else nullK ℓ n ⟨j.1 - 1, by omega⟩ - (nullK ℓ n j + nullKBar ℓ n j)

@[simp] theorem extRoot_finite {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    (i : Fin r) : extRoot D n (.finite i) = embedEuc ℓ n (D.alpha i) := by rw [extRoot]
@[simp] theorem extRoot_affine {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n] :
    extRoot D n .affine = nullK ℓ n 0 - embedEuc ℓ n D.theta := by rw [extRoot]
@[simp] theorem extRoot_lorentz_zero {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n] :
    extRoot D n (.lorentz 0) = -(nullK ℓ n 0 + nullKBar ℓ n 0) := by rw [extRoot]; simp
@[simp] theorem extRoot_lorentz_of_pos {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    {j : Fin n} (hj : 1 ≤ j.1) : extRoot D n (.lorentz j) =
      nullK ℓ n ⟨j.1 - 1, by omega⟩ - (nullK ℓ n j + nullKBar ℓ n j) := by
  rw [extRoot]; simp [show j.1 ≠ 0 by omega]

/-- Extended Cartan matrix `K_{ij} = α_i^{(n)} · α_j^{(n)}`. -/
def extCartanMatrix {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    (i j : ExtRootIdx r n) : ℝ := lorentzDot ℓ n (extRoot D n i) (extRoot D n j)

theorem extCartanMatrix_apply {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    (i j : ExtRootIdx r n) :
    extCartanMatrix D n i j = lorentzDot ℓ n (extRoot D n i) (extRoot D n j) := by
  rw [extCartanMatrix]
/-- Symmetry of the extended Cartan matrix. -/
theorem extCartanMatrix_comm {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    (i j : ExtRootIdx r n) : extCartanMatrix D n i j = extCartanMatrix D n j i := by
  simp only [extCartanMatrix_apply, lorentzDot_comm]
@[simp] theorem extCartanMatrix_diag {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    (i : ExtRootIdx r n) : extCartanMatrix D n i i = 2 := by
  cases i with
  | finite a => rw [extCartanMatrix_apply]; simp [D.alpha_sq a]
  | affine => rw [extCartanMatrix_apply]; simp
  | lorentz j =>
    by_cases hj : j.1 = 0
    · have hj0 : j = 0 := Fin.ext hj; subst hj0; rw [extCartanMatrix_apply]; simp; ring
    · rw [extCartanMatrix_apply, extRoot_lorentz_of_pos D n (Nat.pos_of_ne_zero hj)]
      simp only [lorentzDot_sub_left, lorentzDot_sub_right, lorentzDot_add_left,
        lorentzDot_add_right, lorentzDot_nullK_nullK, lorentzDot_nullKBar_nullKBar,
        lorentzDot_nullK_nullKBar, lorentzDot_nullKBar_nullK, Fin.ext_iff]
      simp only [↓reduceIte, show j.1 - 1 ≠ j.1 by omega, show j.1 ≠ j.1 - 1 by omega]; ring
/-- Finite-finite entries of `extCartanMatrix` recover the finite Cartan inner products. -/
theorem extCartanMatrix_finite_finite {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    (i j : Fin r) :
    extCartanMatrix D n (.finite i) (.finite j) = eucDot ℓ (D.alpha i) (D.alpha j) := by
  rw [extCartanMatrix_apply]; simp
/-- Finite-affine entries of `extCartanMatrix`. -/
theorem extCartanMatrix_finite_affine {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    (i : Fin r) : extCartanMatrix D n (.finite i) .affine = -eucDot ℓ (D.alpha i) D.theta := by
  rw [extCartanMatrix_apply]; simp
@[simp] theorem extCartanMatrix_finite_lorentz {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ)
    [NeZero n] (i : Fin r) (j : Fin n) : extCartanMatrix D n (.finite i) (.lorentz j) = 0 := by
  by_cases hj : j.1 = 0
  · have hj0 : j = 0 := Fin.ext hj; subst hj0; rw [extCartanMatrix_apply]; simp
  · have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero hj
    rw [extCartanMatrix_apply, extRoot_finite, extRoot_lorentz_of_pos D n hj1]; simp
@[simp] theorem extCartanMatrix_affine_lorentz_zero {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ)
    (n : ℕ) [NeZero n] : extCartanMatrix D n .affine (.lorentz 0) = -1 := by
  rw [extCartanMatrix_apply]; simp
@[simp] theorem extCartanMatrix_affine_lorentz_of_pos {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ)
    (n : ℕ) [NeZero n] {j : Fin n} (hj : 1 ≤ j.1) :
    extCartanMatrix D n .affine (.lorentz j) = 0 := by
  rw [extCartanMatrix_apply, extRoot_affine, extRoot_lorentz_of_pos D n hj]
  have hne : (0 : Fin n) ≠ j := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  simp [hne]
/-- Adjacent Lorentzian chain roots have Cartan entry `-1`. -/
theorem extCartanMatrix_lorentz_succ {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    {j : Fin n} (hj : j.1 + 1 < n) :
    extCartanMatrix D n (.lorentz j) (.lorentz ⟨j.1 + 1, hj⟩) = -1 := by
  rw [extCartanMatrix_apply, extRoot_lorentz_of_pos D n (by simp : 1 ≤ (⟨j.1 + 1, hj⟩ : Fin n).1)]
  by_cases hj0 : j.1 = 0
  · have hz : j = 0 := Fin.ext hj0; subst hz; rw [extRoot_lorentz_zero]
    have hne : (0 : Fin n) ≠ ⟨1, hj⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [hne]
  · rw [extRoot_lorentz_of_pos D n (Nat.pos_of_ne_zero hj0)]
    simp only [lorentzDot_sub_left, lorentzDot_sub_right, lorentzDot_add_left,
      lorentzDot_add_right, lorentzDot_nullK_nullK, lorentzDot_nullKBar_nullKBar,
      lorentzDot_nullK_nullKBar, lorentzDot_nullKBar_nullK, Fin.ext_iff]
    simp only [Nat.add_sub_cancel, ↓reduceIte, show j.1 - 1 ≠ j.1 + 1 by omega,
      show j.1 ≠ j.1 + 1 by omega]; ring
/-- Non-adjacent Lorentzian chain roots are orthogonal. -/
theorem extCartanMatrix_lorentz_far {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    {i j : Fin n} (hfar : i.1 + 1 < j.1) :
    extCartanMatrix D n (.lorentz i) (.lorentz j) = 0 := by
  rw [extCartanMatrix_apply, extRoot_lorentz_of_pos (j := j) D n (by omega)]
  have h01 : (0 : Fin n) ≠ ⟨j.1 - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have h0j : (0 : Fin n) ≠ j := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  by_cases hi0 : i.1 = 0
  · have hz : i = 0 := Fin.ext hi0; subst hz; rw [extRoot_lorentz_zero]
    simp [h01, h0j]
  · rw [extRoot_lorentz_of_pos (j := i) D n (Nat.pos_of_ne_zero hi0)]
    have h1 : (⟨i.1 - 1, by omega⟩ : Fin n) ≠ j := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have h3 : i ≠ ⟨j.1 - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have h4 : i ≠ j := fun h ↦ by
      have := congrArg Fin.val h; omega
    simp [h1, h3, h4]

/-! ### 3. Weyl Reflections and Coxeter Elements -/

/-- Simple Weyl reflection `σ_α(x) = x - (α · x) α` on `Fin (ℓ + 2 * m) → ℝ`. -/
def weylRefl (ℓ m : ℕ) (α : Fin (ℓ + 2 * m) → ℝ) :
    (Fin (ℓ + 2 * m) → ℝ) →ₗ[ℝ] (Fin (ℓ + 2 * m) → ℝ) where
  toFun x := x - lorentzDot ℓ m α x • α
  map_add' _ _ := by simp only [lorentzDot_add_right, add_smul]; module
  map_smul' _ _ := by simp only [lorentzDot_smul_right, RingHom.id_apply, smul_sub, smul_smul]
@[simp] theorem weylRefl_apply (ℓ m : ℕ) (α x : Fin (ℓ + 2 * m) → ℝ) :
    weylRefl ℓ m α x = x - lorentzDot ℓ m α x • α := by rw [weylRefl]; rfl
/-- Any reflection along a vector of squared norm `2` is an involution. -/
theorem weylRefl_involutive {ℓ m : ℕ} {α : Fin (ℓ + 2 * m) → ℝ}
    (hα : lorentzDot ℓ m α α = 2) : Function.Involutive (weylRefl ℓ m α) := by
  intro x; simp only [weylRefl_apply, lorentzDot_sub_right, lorentzDot_smul_right, hα]; module
/-- Any reflection along a vector of squared norm `2` preserves `lorentzDot`. -/
theorem lorentzDot_weylRefl_weylRefl {ℓ m : ℕ} {α : Fin (ℓ + 2 * m) → ℝ}
    (hα : lorentzDot ℓ m α α = 2) (x y : Fin (ℓ + 2 * m) → ℝ) :
    lorentzDot ℓ m (weylRefl ℓ m α x) (weylRefl ℓ m α y) = lorentzDot ℓ m x y := by
  simp only [weylRefl_apply, lorentzDot_sub_left, lorentzDot_sub_right,
    lorentzDot_smul_left, lorentzDot_smul_right, hα]
  rw [lorentzDot_comm ℓ m x α]; ring

/-- Simple Weyl reflection `σ_i` associated with the `i`-th extended simple root. -/
def extWeylRefl {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    (i : ExtRootIdx r n) : (Fin (ℓ + 2 * n) → ℝ) →ₗ[ℝ] (Fin (ℓ + 2 * n) → ℝ) :=
  weylRefl ℓ n (extRoot D n i)
@[simp] theorem extWeylRefl_apply {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    (i : ExtRootIdx r n) (x : Fin (ℓ + 2 * n) → ℝ) :
    extWeylRefl D n i x = x - lorentzDot ℓ n (extRoot D n i) x • extRoot D n i := by
  rw [extWeylRefl, weylRefl_apply]
/-- Every extended simple reflection is an involution. -/
theorem extWeylRefl_involutive {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    (i : ExtRootIdx r n) : Function.Involutive (extWeylRefl D n i) :=
  weylRefl_involutive (extCartanMatrix_diag D n i)
/-- Every extended simple reflection preserves `lorentzDot`. -/
theorem lorentzDot_extWeylRefl_extWeylRefl {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ)
    [NeZero n] (i : ExtRootIdx r n) (x y : Fin (ℓ + 2 * n) → ℝ) :
    lorentzDot ℓ n (extWeylRefl D n i x) (extWeylRefl D n i y) = lorentzDot ℓ n x y :=
  lorentzDot_weylRefl_weylRefl (extCartanMatrix_diag D n i) x y
/-- Action of `σ_i` on simple root `α_j^{(n)}`. -/
theorem extWeylRefl_apply_extRoot {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    (i j : ExtRootIdx r n) : extWeylRefl D n i (extRoot D n j) =
      extRoot D n j - extCartanMatrix D n i j • extRoot D n i := by
  rw [extWeylRefl_apply, extCartanMatrix_apply]

/-- Ordered product of extended simple Weyl reflections. -/
def coxeterWord {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    (order : List (ExtRootIdx r n)) : (Fin (ℓ + 2 * n) → ℝ) →ₗ[ℝ] (Fin (ℓ + 2 * n) → ℝ) :=
  order.foldr (fun i f ↦ (extWeylRefl D n i).comp f) LinearMap.id
@[simp] theorem coxeterWord_nil {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n] :
    coxeterWord D n [] = LinearMap.id := by rw [coxeterWord]; rfl
@[simp] theorem coxeterWord_cons {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    (i : ExtRootIdx r n) (rest : List (ExtRootIdx r n)) (x : Fin (ℓ + 2 * n) → ℝ) :
    coxeterWord D n (i :: rest) x = extWeylRefl D n i (coxeterWord D n rest x) := by
  rw [coxeterWord]; rfl
/-- Any Weyl group word preserves `lorentzDot`. -/
theorem lorentzDot_coxeterWord_coxeterWord {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ)
    [NeZero n] (order : List (ExtRootIdx r n)) (x y : Fin (ℓ + 2 * n) → ℝ) :
    lorentzDot ℓ n (coxeterWord D n order x) (coxeterWord D n order y) =
      lorentzDot ℓ n x y := by
  induction order with
  | nil => simp
  | cons i rest ih => simp only [coxeterWord_cons, lorentzDot_extWeylRefl_extWeylRefl, ih]
/-- Every Weyl group word is a bijection, inverted by its reverse word. -/
theorem coxeterWord_bijective {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    (order : List (ExtRootIdx r n)) : Function.Bijective (coxeterWord D n order) := by
  have happend : ∀ (l₁ l₂ : List (ExtRootIdx r n)) (x : Fin (ℓ + 2 * n) → ℝ),
      coxeterWord D n (l₁ ++ l₂) x = coxeterWord D n l₁ (coxeterWord D n l₂ x) := by
    intro l₁ l₂; induction l₁ with | nil => intro x; simp | cons a as iha => intro x; simp [iha]
  have hinv : ∀ (l : List (ExtRootIdx r n)) (x : Fin (ℓ + 2 * n) → ℝ),
      coxeterWord D n l.reverse (coxeterWord D n l x) = x := by
    intro l; induction l with
    | nil => intro x; simp
    | cons i rest ih =>
      intro x; rw [List.reverse_cons, happend, coxeterWord_cons, coxeterWord_cons,
        coxeterWord_nil, LinearMap.id_apply, extWeylRefl_involutive D n i, ih]
  refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨coxeterWord D n order.reverse y, ?_⟩⟩
  · simpa [hinv order x, hinv order y] using congrArg (coxeterWord D n order.reverse) h
  · simpa only [List.reverse_reverse] using hinv order.reverse y

/-- Canonical root ordering `[-n, …, -1, 0, 1, …, r]` for the extended Coxeter element. -/
def defaultRootOrder (r n : ℕ) : List (ExtRootIdx r n) :=
  (List.finRange n).reverse.map .lorentz ++ [.affine] ++ (List.finRange r).map .finite
theorem defaultRootOrder_def (r n : ℕ) :
    defaultRootOrder r n =
      (List.finRange n).reverse.map .lorentz ++ [.affine] ++ (List.finRange r).map .finite := by
  rw [defaultRootOrder]
/-- Extended Coxeter element `σ^{(n)} = ∏_{i=-n}^r σ_i`. -/
def coxeterElem {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n] :
    (Fin (ℓ + 2 * n) → ℝ) →ₗ[ℝ] (Fin (ℓ + 2 * n) → ℝ) :=
  coxeterWord D n (defaultRootOrder r n)
theorem coxeterElem_def {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n] :
    coxeterElem D n = coxeterWord D n (defaultRootOrder r n) := by rw [coxeterElem]
/-- The extended Coxeter element preserves `lorentzDot`. -/
theorem lorentzDot_coxeterElem_coxeterElem {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ)
    [NeZero n] (x y : Fin (ℓ + 2 * n) → ℝ) :
    lorentzDot ℓ n (coxeterElem D n x) (coxeterElem D n y) = lorentzDot ℓ n x y := by
  rw [coxeterElem_def]; exact lorentzDot_coxeterWord_coxeterWord D n _ x y

/-! ### 4. Concrete Finite Root Data: `A₂` and `E₈` -/

/-- Concrete `A₂` simple root datum in `ℝ³` (`r = 2`, `ℓ = 3`, `h = 3`, `kacLabel = ![1, 1]`). -/
noncomputable def a2RootDatum : ExtendedRootDatum 2 3 where
  alpha := ![ ![1, -1, 0], ![0, 1, -1] ]
  lambdaFin := ![ ![2 / 3, -1 / 3, -1 / 3], ![1 / 3, 1 / 3, -2 / 3] ]
  kacLabel := ![1, 1]
  h := 3
  alpha_sq i := by fin_cases i <;> simp [eucDot_apply, Fin.sum_univ_three] <;> norm_num
  theta_sq := by simp [eucDot_apply, Fin.sum_univ_two, Fin.sum_univ_three]; norm_num
  lambdaFin_dot_alpha i j := by
    fin_cases i <;> fin_cases j <;> simp [eucDot_apply, Fin.sum_univ_three] <;> norm_num
  kacLabel_sum := by decide
  rhoFin_sq := by simp [eucDot_apply, Fin.sum_univ_two, Fin.sum_univ_three]; norm_num

@[simp] theorem a2RootDatum_h : a2RootDatum.h = 3 := by rw [a2RootDatum]
@[simp] theorem a2RootDatum_alpha :
    a2RootDatum.alpha = ![ ![1, -1, 0], ![0, 1, -1] ] := by rw [a2RootDatum]
@[simp] theorem a2RootDatum_lambdaFin :
    a2RootDatum.lambdaFin = ![ ![2 / 3, -1 / 3, -1 / 3], ![1 / 3, 1 / 3, -2 / 3] ] := by
  rw [a2RootDatum]
@[simp] theorem a2RootDatum_kacLabel : a2RootDatum.kacLabel = ![1, 1] := by rw [a2RootDatum]

/-- Verification that `a2RootDatum` realizes `CartanMatrix.A 2`. -/
theorem a2RootDatum_cartan_eq (i j : Fin 2) :
    eucDot 3 (a2RootDatum.alpha i) (a2RootDatum.alpha j) = (CartanMatrix.A 2 i j : ℝ) := by
  fin_cases i <;> fin_cases j <;>
    simp [eucDot_apply, Fin.sum_univ_three, CartanMatrix.A] <;> norm_num

/-- Verification that the `A₂` fundamental weights lie in the span of the simple roots. -/
theorem a2RootDatum_lambdaFin_mem_span (i : Fin 2) :
    a2RootDatum.lambdaFin i ∈ Submodule.span ℝ (Set.range a2RootDatum.alpha) := by
  have h0 : a2RootDatum.lambdaFin 0 =
      (2 / 3 : ℝ) • a2RootDatum.alpha 0 + (1 / 3 : ℝ) • a2RootDatum.alpha 1 := by
    ext k; fin_cases k <;> simp <;> norm_num
  have h1 : a2RootDatum.lambdaFin 1 =
      (1 / 3 : ℝ) • a2RootDatum.alpha 0 + (2 / 3 : ℝ) • a2RootDatum.alpha 1 := by
    ext k; fin_cases k <;> simp <;> norm_num
  fin_cases i
  · change a2RootDatum.lambdaFin 0 ∈ _; rw [h0]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  · change a2RootDatum.lambdaFin 1 ∈ _; rw [h1]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

private noncomputable def e8Alpha : Fin 8 → (Fin 8 → ℝ) :=
  ![ ![1 / 2, -1 / 2, -1 / 2, -1 / 2, -1 / 2, -1 / 2, -1 / 2, 1 / 2],
     ![1, 1, 0, 0, 0, 0, 0, 0],
     ![-1, 1, 0, 0, 0, 0, 0, 0],
     ![0, -1, 1, 0, 0, 0, 0, 0],
     ![0, 0, -1, 1, 0, 0, 0, 0],
     ![0, 0, 0, -1, 1, 0, 0, 0],
     ![0, 0, 0, 0, -1, 1, 0, 0],
     ![0, 0, 0, 0, 0, -1, 1, 0] ]

private noncomputable def e8Lambda : Fin 8 → (Fin 8 → ℝ) :=
  ![ ![0, 0, 0, 0, 0, 0, 0, 2],
     ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 5 / 2],
     ![-1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 7 / 2],
     ![0, 0, 1, 1, 1, 1, 1, 5],
     ![0, 0, 0, 1, 1, 1, 1, 4],
     ![0, 0, 0, 0, 1, 1, 1, 3],
     ![0, 0, 0, 0, 0, 1, 1, 2],
     ![0, 0, 0, 0, 0, 0, 1, 1] ]

private def e8Marks : Fin 8 → ℕ := ![2, 3, 4, 6, 5, 4, 3, 2]

private lemma e8Alpha_theta_eq :
    (∑ i : Fin 8, (e8Marks i : ℝ) • e8Alpha i) = ![0, 0, 0, 0, 0, 0, 1, 1] := by
  ext k; fin_cases k <;> simp [e8Marks, e8Alpha, Fin.sum_univ_eight] <;> norm_num

private lemma e8Lambda_sum_eq :
    (∑ i : Fin 8, e8Lambda i) = ![0, 1, 2, 3, 4, 5, 6, 23] := by
  ext k; fin_cases k <;> simp [e8Lambda, Fin.sum_univ_eight] <;> norm_num

/-- Concrete `E₈` simple root datum in `ℝ⁸` (`r = 8`, `ℓ = 8`, `h = 30`,
`kacLabel = ![2, 3, 4, 6, 5, 4, 3, 2]`). -/
noncomputable def e8RootDatum : ExtendedRootDatum 8 8 where
  alpha := e8Alpha
  lambdaFin := e8Lambda
  kacLabel := e8Marks
  h := 30
  alpha_sq i := by
    fin_cases i <;> simp [eucDot_apply, e8Alpha, Fin.sum_univ_eight] <;> norm_num
  theta_sq := by
    rw [e8Alpha_theta_eq]; simp [eucDot_apply, Fin.sum_univ_eight]; norm_num
  lambdaFin_dot_alpha i j := by
    fin_cases i <;> fin_cases j <;>
      simp [eucDot_apply, e8Lambda, e8Alpha, Fin.sum_univ_eight] <;> norm_num
  kacLabel_sum := by decide
  rhoFin_sq := by
    rw [e8Lambda_sum_eq]; simp [eucDot_apply, Fin.sum_univ_eight]; norm_num

@[simp] theorem e8RootDatum_h : e8RootDatum.h = 30 := by rw [e8RootDatum]
@[simp] theorem e8RootDatum_kacLabel : e8RootDatum.kacLabel = ![2, 3, 4, 6, 5, 4, 3, 2] := by
  rw [e8RootDatum]; rfl
theorem e8RootDatum_alpha_def : e8RootDatum.alpha =
    ![ ![1 / 2, -1 / 2, -1 / 2, -1 / 2, -1 / 2, -1 / 2, -1 / 2, 1 / 2],
       ![1, 1, 0, 0, 0, 0, 0, 0],
       ![-1, 1, 0, 0, 0, 0, 0, 0],
       ![0, -1, 1, 0, 0, 0, 0, 0],
       ![0, 0, -1, 1, 0, 0, 0, 0],
       ![0, 0, 0, -1, 1, 0, 0, 0],
       ![0, 0, 0, 0, -1, 1, 0, 0],
       ![0, 0, 0, 0, 0, -1, 1, 0] ] := by rw [e8RootDatum]; rfl
theorem e8RootDatum_lambdaFin_def : e8RootDatum.lambdaFin =
    ![ ![0, 0, 0, 0, 0, 0, 0, 2],
       ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 5 / 2],
       ![-1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 7 / 2],
       ![0, 0, 1, 1, 1, 1, 1, 5],
       ![0, 0, 0, 1, 1, 1, 1, 4],
       ![0, 0, 0, 0, 1, 1, 1, 3],
       ![0, 0, 0, 0, 0, 1, 1, 2],
       ![0, 0, 0, 0, 0, 0, 1, 1] ] := by rw [e8RootDatum]; rfl
@[simp] theorem e8RootDatum_theta : e8RootDatum.theta = ![0, 0, 0, 0, 0, 0, 1, 1] := by
  rw [ExtendedRootDatum.theta_def]; change (∑ i : Fin 8, (e8Marks i : ℝ) • e8Alpha i) = _
  exact e8Alpha_theta_eq
@[simp] theorem e8RootDatum_rhoFin : e8RootDatum.rhoFin = ![0, 1, 2, 3, 4, 5, 6, 23] := by
  rw [ExtendedRootDatum.rhoFin_def]; change (∑ i : Fin 8, e8Lambda i) = _
  exact e8Lambda_sum_eq

/-- Verification that `e8RootDatum` realizes `CartanMatrix.E 8`. -/
theorem e8RootDatum_cartan_eq (i j : Fin 8) :
    eucDot 8 (e8RootDatum.alpha i) (e8RootDatum.alpha j) = (CartanMatrix.E 8 i j : ℝ) := by
  change eucDot 8 (e8Alpha i) (e8Alpha j) = _
  fin_cases i <;> fin_cases j <;>
    simp [eucDot_apply, e8Alpha, Fin.sum_univ_eight, CartanMatrix.E_eight_eq] <;> norm_num

private def e8InvCartan : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 4,  5,  7, 10,  8,  6,  4, 2;
      5,  8, 10, 15, 12,  9,  6, 3;
      7, 10, 14, 20, 16, 12,  8, 4;
     10, 15, 20, 30, 24, 18, 12, 6;
      8, 12, 16, 24, 20, 15, 10, 5;
      6,  9, 12, 18, 15, 12,  8, 4;
      4,  6,  8, 12, 10,  8,  6, 3;
      2,  3,  4,  6,  5,  4,  3, 2]

/-- Each `E₈` fundamental weight lies in the span of the `E₈` simple roots. -/
theorem e8RootDatum_lambdaFin_mem_span (i : Fin 8) :
    e8RootDatum.lambdaFin i ∈ Submodule.span ℝ (Set.range e8RootDatum.alpha) := by
  have hrow : e8RootDatum.lambdaFin i =
      ∑ j : Fin 8, (e8InvCartan i j : ℝ) • e8RootDatum.alpha j := by
    change e8Lambda i = ∑ j : Fin 8, (e8InvCartan i j : ℝ) • e8Alpha j
    fin_cases i <;> ext k <;> fin_cases k <;>
      simp [e8Lambda, e8Alpha, e8InvCartan, Fin.sum_univ_eight] <;> norm_num
  rw [hrow]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end Papers.arxiv_2409_19161
