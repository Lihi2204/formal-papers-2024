module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas Vaszary, "Carleman Linearization of
   Partial Differential Equations", arXiv:2412.00014 (v1), https://arxiv.org/abs/2412.00014v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_00014.OdeIndex
public import Papers.arxiv_2412_00014.OdeKronecker

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed

/-!
# Carleman Linearization of Quadratic ODEs

This module formalizes the Carleman linearization of finite-dimensional quadratic ordinary
differential equations (composite tridiagonal operators, infinite tridiagonal linear ODE system,
finite-level truncation, explicit matrix-exponential variation-of-constants solution, uniqueness,
and exact truncation residual) following Section 2 of Tamás Á. Vaszary, *Carleman Linearization
of Partial Differential Equations* (`arXiv:2412.00014v1`).

## Main declarations

- `carlemanGenerator`, `carlemanBlock`, and `ode_carleman_infinite_system`: composite block
  matrices $A_{i+j-1}^i$ and proof that Kronecker powers of any solution of
  $\frac{\mathrm{d}\mathbf{u}}{\mathrm{d}t} = F_0 + F_1 \mathbf{u} + F_2 \mathbf{u}^{\otimes 2}$
  satisfy the infinite tridiagonal linear system.
- `carlemanMatrix`, `carlemanForce`, `carlemanInit`, `carlemanTruncatedSol`,
  `carlemanTruncatedSol_hasDerivAt`, `carlemanTruncatedSol_unique`,
  `ode_carleman_truncation_residual`, and
  `carlemanExactVec_eq_carlemanTruncatedSol_of_F2_eq_zero`: the truncated linear ODE system, its
  explicit analytical solution, uniqueness, and exact truncation residual.
- `ode_carleman_nonvacuity_witness`: explicit non-degenerate 2D nonlinear quadratic ODE
  instantiating the infinite Carleman system and truncation residual.

## Source correspondence

- Composite matrices $A_{i+j-1}^i$ and infinite tridiagonal ODE system: Section 2
  (`sec:formulation`) of `arxiv.tex`.
- Block-tridiagonal matrix $\mathcal{A}_N$, inhomogeneous vector $b_N$, explicit
  variation-of-constants solution, and truncation residual: Section 2 (`sec:truncation_ODE`) of
  `arxiv.tex`.

## Formalization Notes

- In the explicit block-matrix display of the truncation subsection in `arXiv:2412.00014v1`, the
  bottom subdiagonal entry in row $N$, column $N - 1$ is printed as $A_N^{N-1}$ rather than
  $A_{N-1}^N$ (whereas the blockwise recurrence in the preceding display has the matching
  subdiagonal term $A_{i-1}^i \mathbf{z}_{i-1}$ for $i = N$).
-/

@[expose] public section

namespace Papers.arxiv_2412_00014

open scoped Kronecker Matrix

/-! ### Infinite Carleman linear ODE system -/

/-- Infinite tridiagonal linear ODE system for Carleman linearization: if $\mathbf{u}(t)$ solves
$\frac{\mathrm{d}\mathbf{u}}{\mathrm{d}t} = F_0 + F_1 \mathbf{u} + F_2 \mathbf{u}^{\otimes 2}$ at
time $t$, then every Kronecker power $\mathbf{y}_{r+1}(t) = \mathbf{u}(t)^{\otimes (r+1)}$
($r \ge 0$) satisfies
$\frac{\mathrm{d}\mathbf{y}_{r+1}}{\mathrm{d}t} = \sum_{j=0}^2 A_{r+j}^{r+1}\mathbf{y}_{r+j}$. -/
theorem ode_carleman_infinite_system (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) ℝ) (F₁ : Matrix (Fin n) (Fin n) ℝ)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) ℝ) (u : ℝ → Fin n → ℝ) (t : ℝ)
    (hode : ∀ k, HasDerivAt (fun s ↦ u s k)
      (F₀ k 0 + (F₁ *ᵥ u t) k + (F₂ *ᵥ kroneckerPowerVec n 2 (u t)) k) t)
    (r : ℕ) (idx : Fin (n ^ (r + 1))) :
    HasDerivAt (fun s ↦ kroneckerPowerVec n (r + 1) (u s) idx)
      ((carlemanBlock n F₀ F₁ F₂ (r + 1) 0 *ᵥ kroneckerPowerVec n r (u t) +
        carlemanBlock n F₀ F₁ F₂ (r + 1) 1 *ᵥ kroneckerPowerVec n (r + 1) (u t) +
        carlemanBlock n F₀ F₁ F₂ (r + 1) 2 *ᵥ kroneckerPowerVec n (r + 2) (u t)) idx) t := by
  obtain ⟨α, rfl⟩ := (finTupleEquiv (r + 1) n).surjective idx
  have hfun : (fun s ↦ kroneckerPowerVec n (r + 1) (u s) (finTupleEquiv (r + 1) n α)) =
      fun s ↦ ∏ k ∈ (Finset.univ : Finset (Fin (r + 1))), u s (α k) := by
    ext s; exact kroneckerPowerVec_apply_equiv n (r + 1) (u s) α
  rw [hfun]
  have hprod : HasDerivAt
      (fun s ↦ ∏ k ∈ (Finset.univ : Finset (Fin (r + 1))), u s (α k))
      (∑ ν ∈ (Finset.univ : Finset (Fin (r + 1))),
        (∏ k ∈ Finset.univ.erase ν, u t (α k)) *
          (F₀ (α ν) 0 + (F₁ *ᵥ u t) (α ν) + (F₂ *ᵥ kroneckerPowerVec n 2 (u t)) (α ν))) t := by
    have hind : ∀ s : Finset (Fin (r + 1)),
        HasDerivAt (fun x ↦ ∏ k ∈ s, u x (α k))
          (∑ ν ∈ s, (∏ k ∈ s.erase ν, u t (α k)) *
            (F₀ (α ν) 0 + (F₁ *ᵥ u t) (α ν) + (F₂ *ᵥ kroneckerPowerVec n 2 (u t)) (α ν))) t := by
      intro s
      induction s using Finset.induction with
      | empty => simp [hasDerivAt_const]
      | insert a s ha ih =>
        simp only [Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
        convert (hode (α a)).mul ih using 1
        rw [Finset.mul_sum, mul_comm (∏ k ∈ s, u t (α k) : ℝ)]; congr 1
        refine Finset.sum_congr rfl fun ν hν ↦ ?_
        have hne : a ≠ ν := fun h ↦ ha (h ▸ hν)
        have hnotmem : a ∉ s.erase ν := fun h ↦ ha (Finset.erase_subset ν s h)
        rw [Finset.erase_insert_of_ne hne, Finset.prod_insert hnotmem]; ring
    exact hind Finset.univ
  convert hprod using 1
  simp only [Pi.add_apply]
  have h0 := carlemanBlock_mulVec_kroneckerPowerVec n F₀ F₁ F₂ r 0 (u t) α
  have h1 := carlemanBlock_mulVec_kroneckerPowerVec n F₀ F₁ F₂ r 1 (u t) α
  have h2 := carlemanBlock_mulVec_kroneckerPowerVec n F₀ F₁ F₂ r 2 (u t) α
  simp only [carlemanGenerator_zero_mulVec] at h0
  change (carlemanBlock n F₀ F₁ F₂ (r + 1) 0 *ᵥ kroneckerPowerVec n r (u t)) _ = _ at h0
  rw [carlemanGenerator_one_mulVec] at h1
  rw [carlemanGenerator_two_mulVec] at h2
  rw [h0, h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_; ring

/-! ### Truncated Carleman system, analytical solution, and residual -/

private theorem dite_pos_eq {α : Type*} {P : Prop} [Decidable P]
    {f : P → α} {g : ¬ P → α} (h : P) : (if hp : P then f hp else g hp) = f h := by split_ifs; rfl

private theorem dite_neg_eq {α : Type*} {P : Prop} [Decidable P]
    {f : P → α} {g : ¬ P → α} (h : ¬ P) : (if hp : P then f hp else g hp) = g h := by split_ifs; rfl

private theorem ite_pos_eq {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by split_ifs; rfl

private theorem ite_neg_eq {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by split_ifs; rfl

/-- Block `(i, j)` of the truncated Carleman matrix $\mathcal{A}_N$ (0-indexed block indices
$i, j \in \{0, \dots, N - 1\}$, corresponding to Kronecker levels $i + 1$ and $j + 1$). -/
noncomputable def carlemanBlockEntry {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) (i j : ℕ) :
    Matrix (Fin (n ^ (i + 1))) (Fin (n ^ (j + 1))) R :=
  if hsub : j + 1 = i then
    (carlemanBlock n F₀ F₁ F₂ (i + 1) 0).reindex (Equiv.refl _)
      (Fin.castOrderIso (by rw [Nat.add_sub_cancel, add_zero, hsub])).toEquiv
  else if hdiag : j = i then
    (carlemanBlock n F₀ F₁ F₂ (i + 1) 1).reindex (Equiv.refl _)
      (Fin.castOrderIso (by rw [Nat.add_sub_cancel, hdiag])).toEquiv
  else if hsup : j = i + 1 then
    (carlemanBlock n F₀ F₁ F₂ (i + 1) 2).reindex (Equiv.refl _)
      (Fin.castOrderIso (by rw [Nat.add_sub_cancel, hsup])).toEquiv
  else 0

/-- Definitional equation for `carlemanBlockEntry`. -/
theorem carlemanBlockEntry_def {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) (i j : ℕ) :
    carlemanBlockEntry n F₀ F₁ F₂ i j =
      if hsub : j + 1 = i then
        (carlemanBlock n F₀ F₁ F₂ (i + 1) 0).reindex (Equiv.refl _)
          (Fin.castOrderIso (by rw [Nat.add_sub_cancel, add_zero, hsub])).toEquiv
      else if hdiag : j = i then
        (carlemanBlock n F₀ F₁ F₂ (i + 1) 1).reindex (Equiv.refl _)
          (Fin.castOrderIso (by rw [Nat.add_sub_cancel, hdiag])).toEquiv
      else if hsup : j = i + 1 then
        (carlemanBlock n F₀ F₁ F₂ (i + 1) 2).reindex (Equiv.refl _)
          (Fin.castOrderIso (by rw [Nat.add_sub_cancel, hsup])).toEquiv
      else 0 := rfl

private theorem carlemanBlockEntry_sub {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) (i j : ℕ) (h : j + 1 = i) :
    carlemanBlockEntry n F₀ F₁ F₂ i j =
      (carlemanBlock n F₀ F₁ F₂ (i + 1) 0).reindex (Equiv.refl _)
        (Fin.castOrderIso (by rw [Nat.add_sub_cancel, add_zero, h])).toEquiv := dite_pos_eq h

private theorem carlemanBlockEntry_diag {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) (i j : ℕ) (h : j = i) :
    carlemanBlockEntry n F₀ F₁ F₂ i j =
      (carlemanBlock n F₀ F₁ F₂ (i + 1) 1).reindex (Equiv.refl _)
        (Fin.castOrderIso (by rw [Nat.add_sub_cancel, h])).toEquiv := by
  unfold carlemanBlockEntry; rw [dite_neg_eq (by omega), dite_pos_eq h]

private theorem carlemanBlockEntry_sup {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) (i j : ℕ) (h : j = i + 1) :
    carlemanBlockEntry n F₀ F₁ F₂ i j =
      (carlemanBlock n F₀ F₁ F₂ (i + 1) 2).reindex (Equiv.refl _)
        (Fin.castOrderIso (by rw [Nat.add_sub_cancel, h])).toEquiv := by
  unfold carlemanBlockEntry; rw [dite_neg_eq (by omega), dite_neg_eq (by omega), dite_pos_eq h]

private theorem carlemanBlockEntry_of_ne {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) (i j : ℕ)
    (h1 : j + 1 ≠ i) (h2 : j ≠ i) (h3 : j ≠ i + 1) :
    carlemanBlockEntry n F₀ F₁ F₂ i j = 0 := by simp [carlemanBlockEntry, h1, h2, h3]

/-- Truncated block-tridiagonal Carleman matrix $\mathcal{A}_N \in R^{\Delta \times \Delta}$. -/
noncomputable def carlemanMatrix {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) (N : ℕ) :
    Matrix (Fin (carlemanDim n N)) (Fin (carlemanDim n N)) R :=
  packCarlemanMatrix n N fun i j ↦ carlemanBlockEntry n F₀ F₁ F₂ i.1 j.1

/-- Definitional equation for `carlemanMatrix`. -/
theorem carlemanMatrix_def {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) (N : ℕ) :
    carlemanMatrix n F₀ F₁ F₂ N =
      packCarlemanMatrix n N fun i j ↦ carlemanBlockEntry n F₀ F₁ F₂ i.1 j.1 := rfl

/-- Inhomogeneous forcing vector $b_N = [F_0^\mathsf{T}, 0, \dots, 0]^\mathsf{T} \in R^\Delta$. -/
noncomputable def carlemanForce {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (N : ℕ) : Fin (carlemanDim n N) → R :=
  packCarlemanVec n N fun m v ↦
    if hm : m.1 = 0 then F₀ (Fin.cast (by rw [hm, zero_add, pow_one]) v) 0 else 0

/-- Definitional equation for `carlemanForce`. -/
theorem carlemanForce_def {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (N : ℕ) :
    carlemanForce n F₀ N =
      packCarlemanVec n N fun m v ↦
        if hm : m.1 = 0 then F₀ (Fin.cast (by rw [hm, zero_add, pow_one]) v) 0 else 0 := rfl

@[simp]
theorem unpackCarlemanVec_carlemanForce_zero {R : Type*} [CommRing R] (n N : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (hN : 0 < N) :
    unpackCarlemanVec n N (carlemanForce n F₀ N) ⟨0, hN⟩ =
      fun v ↦ F₀ (Fin.cast (pow_one n) v) 0 := by ext v; simp [carlemanForce]

@[simp]
theorem unpackCarlemanVec_carlemanForce_of_pos {R : Type*} [CommRing R] (n N : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (m : Fin N) (hm : 0 < m.1) :
    unpackCarlemanVec n N (carlemanForce n F₀ N) m = 0 := by
  ext v; have hne : m.1 ≠ 0 := Nat.ne_of_gt hm; simp [carlemanForce, hne]

/-- Initial Carleman lifted state vector
$\mathbf{z}_0 = [\mathbf{u}_0^\mathsf{T}, \dots, (\mathbf{u}_0^{\otimes N})^\mathsf{T}]^\mathsf{T}
\in R^\Delta$. -/
noncomputable def carlemanInit {R : Type*} [CommRing R] (n : ℕ) (u₀ : Fin n → R) (N : ℕ) :
    Fin (carlemanDim n N) → R :=
  packCarlemanVec n N fun m ↦ kroneckerPowerVec n (m.1 + 1) u₀

/-- Definitional equation for `carlemanInit`. -/
theorem carlemanInit_def {R : Type*} [CommRing R] (n : ℕ) (u₀ : Fin n → R) (N : ℕ) :
    carlemanInit n u₀ N = packCarlemanVec n N fun m ↦ kroneckerPowerVec n (m.1 + 1) u₀ := rfl

@[simp]
theorem unpackCarlemanVec_carlemanInit {R : Type*} [CommRing R] (n N : ℕ)
    (u₀ : Fin n → R) (m : Fin N) :
    unpackCarlemanVec n N (carlemanInit n u₀ N) m = kroneckerPowerVec n (m.1 + 1) u₀ := by
  simp [carlemanInit]

private theorem reindex_refl_cast_mulVec {R : Type*} [CommRing R] {m a b : ℕ}
    (M : Matrix (Fin m) (Fin a) R) (h : a = b) (v : Fin b → R) :
    (M.reindex (Equiv.refl (Fin m)) (Fin.castOrderIso h).toEquiv *ᵥ v) =
      M *ᵥ (fun k : Fin a ↦ v (Fin.cast h k)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Equiv.refl_symm]
  exact (Fintype.sum_equiv (Fin.castOrderIso h).toEquiv
    (fun k : Fin a ↦ M i k * v (Fin.cast h k))
    (fun k : Fin b ↦ M i ((Fin.castOrderIso h).symm k) * v k) (fun k ↦ by simp)).symm

/-- Unified blockwise formula for $\mathcal{A}_N \mathbf{z} + b_N$ at any block index
$i \in \mathrm{Fin}\, N$. -/
theorem carlemanMatrix_mulVec_add_force_block {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) (N : ℕ)
    (z : Fin (carlemanDim n N) → R) (i : Fin N) :
    unpackCarlemanVec n N (carlemanMatrix n F₀ F₁ F₂ N *ᵥ z + carlemanForce n F₀ N) i =
      (if h₀ : 0 < i.1 then
        (carlemanBlock n F₀ F₁ F₂ (i.1 + 1) 0).reindex (Equiv.refl _)
          (Fin.castOrderIso (by congr 1; simp; omega)).toEquiv *ᵥ
          unpackCarlemanVec n N z ⟨i.1 - 1, by omega⟩
      else fun v ↦ F₀ (Fin.cast (by simp [show i.1 = 0 by omega]) v) 0) +
      carlemanBlock n F₀ F₁ F₂ (i.1 + 1) 1 *ᵥ unpackCarlemanVec n N z i +
      (if hN : i.1 + 1 < N then
        carlemanBlock n F₀ F₁ F₂ (i.1 + 1) 2 *ᵥ unpackCarlemanVec n N z ⟨i.1 + 1, hN⟩
      else 0) := by
  rw [unpackCarlemanVec_add, carlemanMatrix, unpackCarlemanVec_mulVec_packCarlemanMatrix]
  have hsubSum :
      (∑ j : Fin N,
        if j.1 + 1 = i.1 then carlemanBlockEntry n F₀ F₁ F₂ i.1 j.1 *ᵥ unpackCarlemanVec n N z j
        else 0) =
      if h₀ : 0 < i.1 then
        (carlemanBlock n F₀ F₁ F₂ (i.1 + 1) 0).reindex (Equiv.refl _)
          (Fin.castOrderIso (by congr 1; simp; omega)).toEquiv *ᵥ
          unpackCarlemanVec n N z ⟨i.1 - 1, by omega⟩
      else 0 := by
    by_cases h₀ : 0 < i.1
    · rw [dite_pos_eq h₀, Finset.sum_eq_single ⟨i.1 - 1, by omega⟩
        (fun j _ hj ↦ ite_neg_eq (fun h ↦ hj (Fin.ext (by dsimp only; omega))))
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hpred : (⟨i.1 - 1, by omega⟩ : Fin N).1 + 1 = i.1 := by dsimp only; omega
      rw [ite_pos_eq hpred, carlemanBlockEntry_sub n F₀ F₁ F₂ i.1 _ hpred]
    · rw [dite_neg_eq h₀]; exact Finset.sum_eq_zero fun j _ ↦ ite_neg_eq (by omega)
  have hdiagSum :
      (∑ j : Fin N,
        if j.1 = i.1 then carlemanBlockEntry n F₀ F₁ F₂ i.1 j.1 *ᵥ unpackCarlemanVec n N z j
        else 0) =
      carlemanBlock n F₀ F₁ F₂ (i.1 + 1) 1 *ᵥ unpackCarlemanVec n N z i := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ ite_neg_eq (fun h ↦ hj (Fin.ext h)))
      (fun h ↦ absurd (Finset.mem_univ _) h), ite_pos_eq rfl,
      carlemanBlockEntry_diag n F₀ F₁ F₂ i.1 i.1 rfl]
    ext u; simp [Matrix.mulVec, dotProduct]
  have hsupSum :
      (∑ j : Fin N,
        if j.1 = i.1 + 1 then carlemanBlockEntry n F₀ F₁ F₂ i.1 j.1 *ᵥ unpackCarlemanVec n N z j
        else 0) =
      if hN : i.1 + 1 < N then
        carlemanBlock n F₀ F₁ F₂ (i.1 + 1) 2 *ᵥ unpackCarlemanVec n N z ⟨i.1 + 1, hN⟩
      else 0 := by
    by_cases hN : i.1 + 1 < N
    · rw [dite_pos_eq hN, Finset.sum_eq_single ⟨i.1 + 1, hN⟩
        (fun j _ hj ↦ ite_neg_eq (fun h ↦ hj (Fin.ext h)))
        (fun h ↦ absurd (Finset.mem_univ _) h),
        ite_pos_eq rfl, carlemanBlockEntry_sup n F₀ F₁ F₂ i.1 (i.1 + 1) rfl]
      ext u; simp [Matrix.mulVec, dotProduct]
    · rw [dite_neg_eq hN]; exact Finset.sum_eq_zero fun j _ ↦ ite_neg_eq (by omega)
  have hsplit :
      (∑ j : Fin N, carlemanBlockEntry n F₀ F₁ F₂ i.1 j.1 *ᵥ unpackCarlemanVec n N z j) =
      (∑ j : Fin N,
        if j.1 + 1 = i.1 then carlemanBlockEntry n F₀ F₁ F₂ i.1 j.1 *ᵥ unpackCarlemanVec n N z j
        else 0) +
      (∑ j : Fin N,
        if j.1 = i.1 then carlemanBlockEntry n F₀ F₁ F₂ i.1 j.1 *ᵥ unpackCarlemanVec n N z j
        else 0) +
      (∑ j : Fin N,
        if j.1 = i.1 + 1 then carlemanBlockEntry n F₀ F₁ F₂ i.1 j.1 *ᵥ unpackCarlemanVec n N z j
        else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : j.1 + 1 = i.1
    · rw [ite_pos_eq h1, ite_neg_eq (by omega), ite_neg_eq (by omega), add_zero, add_zero]
    · by_cases h2 : j.1 = i.1
      · rw [ite_neg_eq h1, ite_pos_eq h2, ite_neg_eq (by omega), zero_add, add_zero]
      · by_cases h3 : j.1 = i.1 + 1
        · rw [ite_neg_eq h1, ite_neg_eq h2, ite_pos_eq h3, zero_add, zero_add]
        · rw [carlemanBlockEntry_of_ne n F₀ F₁ F₂ i.1 j.1 h1 h2 h3,
            ite_neg_eq h1, ite_neg_eq h2, ite_neg_eq h3, Matrix.zero_mulVec, add_zero, add_zero]
  rw [hsplit, hsubSum, hdiagSum, hsupSum]
  clear hsplit hsubSum hdiagSum hsupSum
  by_cases h₀ : 0 < i.1
  · have hf : unpackCarlemanVec n N (carlemanForce n F₀ N) i = 0 :=
      unpackCarlemanVec_carlemanForce_of_pos n N F₀ i h₀
    simp [h₀, hf]
  · obtain ⟨val, isLt⟩ := i; dsimp only at h₀
    have hval : val = 0 := by omega
    subst hval; dsimp only
    rw [dite_neg_eq (Nat.lt_irrefl 0), unpackCarlemanVec_carlemanForce_zero n N F₀ isLt]; abel

/-- Block $i = 0$ of $\mathcal{A}_1 \mathbf{z} + b_1$ when $N = 1$. -/
theorem carlemanMatrix_mulVec_add_force_block_one_zero {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) (z : Fin (carlemanDim n 1) → R) :
    unpackCarlemanVec n 1 (carlemanMatrix n F₀ F₁ F₂ 1 *ᵥ z + carlemanForce n F₀ 1) 0 =
      (fun v ↦ F₀ (Fin.cast (pow_one n) v) 0) +
        carlemanBlock n F₀ F₁ F₂ 1 1 *ᵥ unpackCarlemanVec n 1 z 0 := by
  simpa using carlemanMatrix_mulVec_add_force_block n F₀ F₁ F₂ 1 z 0

/-- Block $i = 0$ of $\mathcal{A}_N \mathbf{z} + b_N$ when $N \ge 2$. -/
theorem carlemanMatrix_mulVec_add_force_block_zero {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) (N : ℕ) (hN : 2 ≤ N)
    (z : Fin (carlemanDim n N) → R) :
    unpackCarlemanVec n N (carlemanMatrix n F₀ F₁ F₂ N *ᵥ z + carlemanForce n F₀ N)
        ⟨0, by omega⟩ =
      (fun v ↦ F₀ (Fin.cast (pow_one n) v) 0) +
        carlemanBlock n F₀ F₁ F₂ 1 1 *ᵥ unpackCarlemanVec n N z ⟨0, by omega⟩ +
        carlemanBlock n F₀ F₁ F₂ 1 2 *ᵥ unpackCarlemanVec n N z ⟨1, by omega⟩ := by
  have h := carlemanMatrix_mulVec_add_force_block n F₀ F₁ F₂ N z ⟨0, by omega⟩
  have h1 : (0 : ℕ) + 1 < N := by omega
  simpa [h1] using h

/-- Interior block $0 < i < N - 1$ of $\mathcal{A}_N \mathbf{z} + b_N$. -/
theorem carlemanMatrix_mulVec_add_force_block_interior {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) (N : ℕ)
    (z : Fin (carlemanDim n N) → R) (i : Fin N) (h₀ : 0 < i.1) (hN : i.1 + 1 < N) :
    unpackCarlemanVec n N (carlemanMatrix n F₀ F₁ F₂ N *ᵥ z + carlemanForce n F₀ N) i =
      (carlemanBlock n F₀ F₁ F₂ (i.1 + 1) 0).reindex (Equiv.refl _)
        (Fin.castOrderIso (by congr 1; simp; omega)).toEquiv *ᵥ
        unpackCarlemanVec n N z ⟨i.1 - 1, by omega⟩ +
      carlemanBlock n F₀ F₁ F₂ (i.1 + 1) 1 *ᵥ unpackCarlemanVec n N z i +
      carlemanBlock n F₀ F₁ F₂ (i.1 + 1) 2 *ᵥ unpackCarlemanVec n N z ⟨i.1 + 1, hN⟩ := by
  have h := carlemanMatrix_mulVec_add_force_block n F₀ F₁ F₂ N z i
  rw [dite_pos_eq h₀, dite_pos_eq hN] at h; exact h

/-- Terminal block $i = N - 1$ of $\mathcal{A}_N \mathbf{z} + b_N$ when $N \ge 2$. -/
theorem carlemanMatrix_mulVec_add_force_block_last {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) (N : ℕ) (hN : 2 ≤ N)
    (z : Fin (carlemanDim n N) → R) :
    unpackCarlemanVec n N (carlemanMatrix n F₀ F₁ F₂ N *ᵥ z + carlemanForce n F₀ N)
        ⟨N - 1, by omega⟩ =
      (carlemanBlock n F₀ F₁ F₂ ((N - 1) + 1) 0).reindex (Equiv.refl _)
        (Fin.castOrderIso (by congr 1; simp; omega)).toEquiv *ᵥ
        unpackCarlemanVec n N z ⟨N - 2, by omega⟩ +
      carlemanBlock n F₀ F₁ F₂ ((N - 1) + 1) 1 *ᵥ
        unpackCarlemanVec n N z ⟨N - 1, by omega⟩ := by
  have h := carlemanMatrix_mulVec_add_force_block n F₀ F₁ F₂ N z ⟨N - 1, by omega⟩
  have h₀ : 0 < (⟨N - 1, by omega⟩ : Fin N).1 := by dsimp only; omega
  have hnot : ¬ ((⟨N - 1, by omega⟩ : Fin N).1 + 1 < N) := by dsimp only; omega
  rw [dite_pos_eq h₀, dite_neg_eq hnot, add_zero] at h; exact h

/-- Entrywise interval integral $\int_0^t \exp(\mathcal{A}_N s)\, \mathrm{d}s$. -/
noncomputable def carlemanExpIntegral (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) ℝ) (F₁ : Matrix (Fin n) (Fin n) ℝ)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) ℝ) (N : ℕ) (t : ℝ) :
    Matrix (Fin (carlemanDim n N)) (Fin (carlemanDim n N)) ℝ :=
  Matrix.of fun a b ↦ ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • carlemanMatrix n F₀ F₁ F₂ N) a b

/-- Definitional equation for `carlemanExpIntegral`. -/
theorem carlemanExpIntegral_def (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) ℝ) (F₁ : Matrix (Fin n) (Fin n) ℝ)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) ℝ) (N : ℕ) (t : ℝ) :
    carlemanExpIntegral n F₀ F₁ F₂ N t =
      Matrix.of fun a b ↦
        ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • carlemanMatrix n F₀ F₁ F₂ N) a b := rfl

/-- Explicit analytical solution
$\mathbf{z}(t) = \exp(\mathcal{A}_N t)\mathbf{z}_0 +
\left(\int_0^t \exp(\mathcal{A}_N s)\,\mathrm{d}s\right) b_N$ of the truncated Carleman linear
ODE system. -/
noncomputable def carlemanTruncatedSol (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) ℝ) (F₁ : Matrix (Fin n) (Fin n) ℝ)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) ℝ) (u₀ : Fin n → ℝ) (N : ℕ) (t : ℝ) :
    Fin (carlemanDim n N) → ℝ :=
  NormedSpace.exp (t • carlemanMatrix n F₀ F₁ F₂ N) *ᵥ carlemanInit n u₀ N +
    carlemanExpIntegral n F₀ F₁ F₂ N t *ᵥ carlemanForce n F₀ N

/-- Definitional equation for `carlemanTruncatedSol`. -/
theorem carlemanTruncatedSol_def (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) ℝ) (F₁ : Matrix (Fin n) (Fin n) ℝ)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) ℝ) (u₀ : Fin n → ℝ) (N : ℕ) (t : ℝ) :
    carlemanTruncatedSol n F₀ F₁ F₂ u₀ N t =
      NormedSpace.exp (t • carlemanMatrix n F₀ F₁ F₂ N) *ᵥ carlemanInit n u₀ N +
        carlemanExpIntegral n F₀ F₁ F₂ N t *ᵥ carlemanForce n F₀ N := rfl

@[simp]
theorem carlemanExpIntegral_zero (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) ℝ) (F₁ : Matrix (Fin n) (Fin n) ℝ)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) ℝ) (N : ℕ) :
    carlemanExpIntegral n F₀ F₁ F₂ N 0 = 0 := by ext a b; simp [carlemanExpIntegral]

@[simp]
theorem carlemanTruncatedSol_zero (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) ℝ) (F₁ : Matrix (Fin n) (Fin n) ℝ)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) ℝ) (u₀ : Fin n → ℝ) (N : ℕ) :
    carlemanTruncatedSol n F₀ F₁ F₂ u₀ N 0 = carlemanInit n u₀ N := by simp [carlemanTruncatedSol]

section ExpDerivative
open scoped Matrix.Norms.Operator
private theorem hasDerivAt_matrix_exp_smul_apply {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) (a b : d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) a b) ((A * NormedSpace.exp (t • A)) a b) t :=
  ((ContinuousLinearMap.proj (R := ℝ) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d ↦ d → ℝ) a)).hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t)
end ExpDerivative

private theorem continuous_matrix_exp_smul_apply {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) (a b : d) : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • A) a b) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_matrix_exp_smul_apply A a b t).continuousAt

private theorem hasDerivAt_integral_matrix_exp_smul_apply {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) (a b : d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, NormedSpace.exp (r • A) a b)
      (NormedSpace.exp (t • A) a b) t := by
  open MeasureTheory Filter in
  have hcont := continuous_matrix_exp_smul_apply A a b
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (nhds t)) hcont.continuousAt

private theorem mul_integral_matrix_exp_smul_add_one {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) (t : ℝ) :
    A * (Matrix.of fun a b ↦ ∫ r in (0 : ℝ)..t, NormedSpace.exp (r • A) a b) + 1 =
      NormedSpace.exp (t • A) := by
  ext a b
  let g : ℝ → ℝ := fun s ↦
    (∑ k : d, A a k * ∫ r in (0 : ℝ)..s, NormedSpace.exp (r • A) k b) +
      (1 : Matrix d d ℝ) a b - NormedSpace.exp (s • A) a b
  have hgderiv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hsum : HasDerivAt
        (fun x : ℝ ↦ ∑ k : d, A a k * ∫ r in (0 : ℝ)..x, NormedSpace.exp (r • A) k b)
        (∑ k : d, A a k * NormedSpace.exp (s • A) k b) s := by
      simpa using HasDerivAt.fun_sum fun k _ ↦
        (hasDerivAt_integral_matrix_exp_smul_apply A k b s).const_mul (A a k)
    have hsub := (hsum.add_const ((1 : Matrix d d ℝ) a b)).sub
      (hasDerivAt_matrix_exp_smul_apply A a b s)
    have heq : (∑ k : d, A a k * NormedSpace.exp (s • A) k b) -
        (A * NormedSpace.exp (s • A)) a b = 0 := by simp [Matrix.mul_apply]
    rwa [heq] at hsub
  have hgconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hgderiv s).differentiableAt)
      (fun s ↦ (hgderiv s).deriv) t 0
  have hgt : g t = 0 := hgconst.trans (by simp [g])
  simp only [g, sub_eq_zero] at hgt; simpa [Matrix.mul_apply] using hgt

/-- `carlemanTruncatedSol` satisfies the truncated Carleman linear ODE
$\frac{\mathrm{d}\mathbf{z}}{\mathrm{d}t} = \mathcal{A}_N \mathbf{z} + b_N$ componentwise at
every time $t \in \mathbb{R}$. -/
theorem carlemanTruncatedSol_hasDerivAt (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) ℝ) (F₁ : Matrix (Fin n) (Fin n) ℝ)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) ℝ) (u₀ : Fin n → ℝ) (N : ℕ) (t : ℝ)
    (idx : Fin (carlemanDim n N)) :
    HasDerivAt (fun s ↦ carlemanTruncatedSol n F₀ F₁ F₂ u₀ N s idx)
      ((carlemanMatrix n F₀ F₁ F₂ N *ᵥ carlemanTruncatedSol n F₀ F₁ F₂ u₀ N t +
        carlemanForce n F₀ N) idx) t := by
  let A := carlemanMatrix n F₀ F₁ F₂ N
  let z₀ := carlemanInit n u₀ N
  let b := carlemanForce n F₀ N
  have h1 : HasDerivAt (fun s ↦ (NormedSpace.exp (s • A) *ᵥ z₀) idx)
      ((A *ᵥ (NormedSpace.exp (t • A) *ᵥ z₀)) idx) t := by
    have hsum : HasDerivAt
        (fun s ↦ ∑ c : Fin (carlemanDim n N), NormedSpace.exp (s • A) idx c * z₀ c)
        (∑ c : Fin (carlemanDim n N), (A * NormedSpace.exp (t • A)) idx c * z₀ c) t := by
      simpa using HasDerivAt.fun_sum fun c _ ↦
        (hasDerivAt_matrix_exp_smul_apply A idx c t).mul_const (z₀ c)
    have heq : (∑ c : Fin (carlemanDim n N), (A * NormedSpace.exp (t • A)) idx c * z₀ c) =
        (A *ᵥ (NormedSpace.exp (t • A) *ᵥ z₀)) idx := by
      change ((A * NormedSpace.exp (t • A)) *ᵥ z₀) idx = _; rw [Matrix.mulVec_mulVec]
    simpa [Matrix.mulVec, dotProduct, heq] using hsum
  have h2 : HasDerivAt (fun s ↦ (carlemanExpIntegral n F₀ F₁ F₂ N s *ᵥ b) idx)
      ((NormedSpace.exp (t • A) *ᵥ b) idx) t := by
    have hsum : HasDerivAt
        (fun s ↦ ∑ c : Fin (carlemanDim n N),
          (∫ r in (0 : ℝ)..s, NormedSpace.exp (r • A) idx c) * b c)
        (∑ c : Fin (carlemanDim n N), NormedSpace.exp (t • A) idx c * b c) t := by
      simpa using HasDerivAt.fun_sum fun c _ ↦
        (hasDerivAt_integral_matrix_exp_smul_apply A idx c t).mul_const (b c)
    simpa [carlemanExpIntegral, Matrix.mulVec, dotProduct] using hsum
  have hid : NormedSpace.exp (t • A) *ᵥ b = A *ᵥ (carlemanExpIntegral n F₀ F₁ F₂ N t *ᵥ b) + b := by
    have hm := mul_integral_matrix_exp_smul_add_one A t
    change A * carlemanExpIntegral n F₀ F₁ F₂ N t + 1 = NormedSpace.exp (t • A) at hm
    rw [← hm, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  refine (h1.add h2).congr_deriv ?_
  dsimp only [A, z₀, b] at hid ⊢
  rw [hid]; simp only [carlemanTruncatedSol, Matrix.mulVec_add, Pi.add_apply]; ring

/-- Vector-valued derivative form of `carlemanTruncatedSol_hasDerivAt`. -/
theorem carlemanTruncatedSol_hasDerivAt_vec (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) ℝ) (F₁ : Matrix (Fin n) (Fin n) ℝ)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) ℝ) (u₀ : Fin n → ℝ) (N : ℕ) (t : ℝ) :
    HasDerivAt (carlemanTruncatedSol n F₀ F₁ F₂ u₀ N)
      (carlemanMatrix n F₀ F₁ F₂ N *ᵥ carlemanTruncatedSol n F₀ F₁ F₂ u₀ N t +
        carlemanForce n F₀ N) t :=
  hasDerivAt_pi.mpr (carlemanTruncatedSol_hasDerivAt n F₀ F₁ F₂ u₀ N t)

/-- Uniqueness of the solution to the truncated Carleman linear ODE initial-value problem. -/
theorem carlemanTruncatedSol_unique (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) ℝ) (F₁ : Matrix (Fin n) (Fin n) ℝ)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) ℝ) (u₀ : Fin n → ℝ) (N : ℕ)
    (z : ℝ → Fin (carlemanDim n N) → ℝ) (hz0 : z 0 = carlemanInit n u₀ N)
    (hderiv : ∀ t idx, HasDerivAt (fun s ↦ z s idx)
      ((carlemanMatrix n F₀ F₁ F₂ N *ᵥ z t + carlemanForce n F₀ N) idx) t) :
    z = carlemanTruncatedSol n F₀ F₁ F₂ u₀ N := by
  let A := carlemanMatrix n F₀ F₁ F₂ N
  let b := carlemanForce n F₀ N
  let L : (Fin (carlemanDim n N) → ℝ) →L[ℝ] (Fin (carlemanDim n N) → ℝ) :=
    A.mulVecLin.toContinuousLinearMap
  have hLip : ∀ t : ℝ, LipschitzOnWith ‖L‖₊ (fun w ↦ A *ᵥ w + b) Set.univ := fun _ ↦
    LipschitzWith.lipschitzOnWith fun x y ↦ by
      have hL := L.lipschitzWith x y
      change edist (A *ᵥ x) (A *ᵥ y) ≤ ↑‖L‖₊ * edist x y at hL
      simpa [edist_add_right] using hL
  refine ODE_solution_unique_univ (t₀ := (0 : ℝ)) hLip
    (fun t ↦ ⟨hasDerivAt_pi.mpr (hderiv t), trivial⟩)
    (fun t ↦ ⟨carlemanTruncatedSol_hasDerivAt_vec n F₀ F₁ F₂ u₀ N t, trivial⟩) ?_
  rw [hz0, carlemanTruncatedSol_zero]

/-- Embed a level-$N$ vector $w \in R^{n^N}$ into the final block of $R^{\Delta}$, with zeros in all
lower blocks. -/
noncomputable def carlemanLastBlock {R : Type*} [Zero R] (n N : ℕ) (w : Fin (n ^ N) → R) :
    Fin (carlemanDim n N) → R :=
  packCarlemanVec n N fun m v ↦ if hm : m.1 + 1 = N then w (Fin.cast (by rw [hm]) v) else 0

/-- Definitional equation for `carlemanLastBlock`. -/
theorem carlemanLastBlock_def {R : Type*} [Zero R] (n N : ℕ) (w : Fin (n ^ N) → R) :
    carlemanLastBlock n N w =
      packCarlemanVec n N fun m v ↦
        if hm : m.1 + 1 = N then w (Fin.cast (by rw [hm]) v) else 0 := rfl

@[simp]
theorem carlemanLastBlock_zero {R : Type*} [Zero R] (n N : ℕ) :
    carlemanLastBlock n N (0 : Fin (n ^ N) → R) = 0 := by
  ext idx; simp [carlemanLastBlock, packCarlemanVec_def]

@[simp]
theorem unpackCarlemanVec_carlemanLastBlock_of_lt {R : Type*} [Zero R] (n N : ℕ)
    (w : Fin (n ^ N) → R) (m : Fin N) (hm : m.1 + 1 < N) :
    unpackCarlemanVec n N (carlemanLastBlock n N w) m = 0 := by
  ext v; simp [carlemanLastBlock, Nat.ne_of_lt hm]

@[simp]
theorem unpackCarlemanVec_carlemanLastBlock_last {R : Type*} [Zero R] (n N : ℕ) (hN : 1 ≤ N)
    (w : Fin (n ^ N) → R) :
    unpackCarlemanVec n N (carlemanLastBlock n N w) ⟨N - 1, by omega⟩ =
      fun v ↦ w (Fin.cast (by congr 1; simp; omega) v) := by
  ext v; have hm : (⟨N - 1, by omega⟩ : Fin N).1 + 1 = N := by dsimp only; omega
  rw [carlemanLastBlock, unpackCarlemanVec_packCarlemanVec]; exact dite_pos_eq hm

/-- Exact truncated Kronecker-power vector
$\mathbf{z}_{\mathrm{exact}}(t) = [\mathbf{u}(t)^\mathsf{T}, \dots,
(\mathbf{u}(t)^{\otimes N})^\mathsf{T}]^\mathsf{T} \in R^\Delta$. -/
noncomputable def carlemanExactVec {R : Type*} [CommRing R] (n : ℕ) (u : ℝ → Fin n → R)
    (N : ℕ) (t : ℝ) : Fin (carlemanDim n N) → R :=
  carlemanInit n (u t) N

/-- Definitional equation for `carlemanExactVec`. -/
theorem carlemanExactVec_def {R : Type*} [CommRing R] (n : ℕ) (u : ℝ → Fin n → R)
    (N : ℕ) (t : ℝ) :
    carlemanExactVec n u N t = carlemanInit n (u t) N := rfl

@[simp]
theorem unpackCarlemanVec_carlemanExactVec {R : Type*} [CommRing R] (n : ℕ)
    (u : ℝ → Fin n → R) (N : ℕ) (t : ℝ) (m : Fin N) :
    unpackCarlemanVec n N (carlemanExactVec n u N t) m = kroneckerPowerVec n (m.1 + 1) (u t) := by
  simp [carlemanExactVec]

private theorem carlemanBlock_cast_mulVec {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) {i₁ i₂ j d : ℕ}
    (hi : i₁ = i₂) (hd : d = i₁ - 1 + j) (hpow : n ^ (i₁ - 1 + j) = n ^ d)
    (u : Fin n → R) (v : Fin (n ^ i₁)) :
    (carlemanBlock n F₀ F₁ F₂ i₁ j *ᵥ
      (fun k : Fin (n ^ (i₁ - 1 + j)) ↦ kroneckerPowerVec n d u (Fin.cast hpow k))) v =
      (carlemanBlock n F₀ F₁ F₂ i₂ j *ᵥ
        (fun k : Fin (n ^ (i₂ - 1 + j)) ↦
          kroneckerPowerVec n (i₂ - 1 + j) u (Fin.cast rfl k)))
        (Fin.cast (congrArg (n ^ ·) hi) v) := by subst hi hd; rfl

private theorem carlemanBlock_cast_mulVec_apply {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) {i₁ i₂ j d₁ d₂ : ℕ}
    (hi : i₁ = i₂) (hd : d₁ = d₂)
    (hpow₁ : n ^ (i₁ - 1 + j) = n ^ d₁) (hpow₂ : n ^ (i₂ - 1 + j) = n ^ d₂)
    (u : Fin n → R) (v : Fin (n ^ i₂)) :
    (carlemanBlock n F₀ F₁ F₂ i₁ j *ᵥ
      (fun k : Fin (n ^ (i₁ - 1 + j)) ↦ kroneckerPowerVec n d₁ u (Fin.cast hpow₁ k)))
      (Fin.cast (congrArg (n ^ ·) hi.symm) v) =
      (carlemanBlock n F₀ F₁ F₂ i₂ j *ᵥ
        (fun k : Fin (n ^ (i₂ - 1 + j)) ↦
          kroneckerPowerVec n d₂ u (Fin.cast hpow₂ k))) v := by subst hi hd; rfl

private theorem carlemanBlock_one_zero_mulVec_eq {R : Type*} [CommRing R] (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) R) (F₁ : Matrix (Fin n) (Fin n) R)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) R) (u : Fin n → R)
    {k : ℕ} (hk : k = 0) (v : Fin (n ^ (k + 1))) (hpow : n ^ (k + 1) = n) :
    (carlemanBlock n F₀ F₁ F₂ (k + 1) 0 *ᵥ kroneckerPowerVec n k u) v =
      F₀ (Fin.cast hpow v) 0 := by subst hk; exact carlemanBlock_level_one_zero n F₀ F₁ F₂ u v

private theorem unpackCarlemanVec_carlemanLastBlock_eq {R : Type*} [Zero R] (n N : ℕ)
    (w : Fin (n ^ N) → R) (i : Fin N) (hi : i.1 + 1 = N) :
    unpackCarlemanVec n N (carlemanLastBlock n N w) i =
      fun v ↦ w (Fin.cast (by rw [hi]) v) := by ext v; simp [carlemanLastBlock, hi]

/-- Truncation residual theorem for Carleman linearization: for any truncation order $N \ge 1$,
the time derivative of the exact truncated Kronecker-power vector `carlemanExactVec n u N t`
equals $\mathcal{A}_N \mathbf{z}_{\mathrm{exact}}(t) + b_N$ plus the unclosed level-$N$ quadratic
coupling term $A_{N+1}^N \mathbf{u}(t)^{\otimes (N + 1)}$ in the final block. -/
theorem ode_carleman_truncation_residual (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) ℝ) (F₁ : Matrix (Fin n) (Fin n) ℝ)
    (F₂ : Matrix (Fin n) (Fin (n ^ 2)) ℝ) (u : ℝ → Fin n → ℝ) (t : ℝ)
    (hode : ∀ k, HasDerivAt (fun s ↦ u s k)
      (F₀ k 0 + (F₁ *ᵥ u t) k + (F₂ *ᵥ kroneckerPowerVec n 2 (u t)) k) t)
    (N : ℕ) (hN : 1 ≤ N) (idx : Fin (carlemanDim n N)) :
    HasDerivAt (fun s ↦ carlemanExactVec n u N s idx)
      ((carlemanMatrix n F₀ F₁ F₂ N *ᵥ carlemanExactVec n u N t + carlemanForce n F₀ N +
        carlemanLastBlock n N
          ((carlemanBlock n F₀ F₁ F₂ N 2).reindex (Equiv.refl _)
            (Fin.castOrderIso (by congr 1; omega)).toEquiv *ᵥ
            kroneckerPowerVec n (N + 1) (u t))) idx) t := by
  obtain ⟨⟨i, v⟩, rfl⟩ := (carlemanBlockEquiv n N).surjective idx
  have hfun : (fun s ↦ carlemanExactVec n u N s (carlemanBlockEquiv n N ⟨i, v⟩)) =
      fun s ↦ kroneckerPowerVec n (i.1 + 1) (u s) v := by
    ext s; simp [carlemanExactVec, carlemanInit]
  rw [hfun]
  convert ode_carleman_infinite_system n F₀ F₁ F₂ u t hode i.1 v using 1
  change unpackCarlemanVec n N _ i v = _
  rw [unpackCarlemanVec_add, carlemanMatrix_mulVec_add_force_block]
  simp only [unpackCarlemanVec_carlemanExactVec, Pi.add_apply]
  by_cases h₀ : 0 < i.1 <;> by_cases hN' : i.1 + 1 < N
  · rw [dite_pos_eq h₀, dite_pos_eq hN', unpackCarlemanVec_carlemanLastBlock_of_lt n N _ i hN',
      Pi.zero_apply, add_zero, reindex_refl_cast_mulVec,
      carlemanBlock_cast_mulVec n F₀ F₁ F₂ rfl (by simp; omega) _ (u t) v]; rfl
  · have hiN : i.1 + 1 = N := (by omega); have hN2 : N + 1 = i.1 + 2 := (by omega)
    rw [dite_pos_eq h₀, dite_neg_eq hN', Pi.zero_apply, add_zero,
      unpackCarlemanVec_carlemanLastBlock_eq n N _ i hiN]; dsimp only
    rw [reindex_refl_cast_mulVec, reindex_refl_cast_mulVec,
      carlemanBlock_cast_mulVec n F₀ F₁ F₂ rfl (by simp; omega) _ (u t) v]
    exact congrArg _ (carlemanBlock_cast_mulVec_apply n F₀ F₁ F₂ hiN.symm hN2 _ rfl (u t) v)
  · rw [dite_neg_eq h₀, dite_pos_eq hN', unpackCarlemanVec_carlemanLastBlock_of_lt n N _ i hN',
      Pi.zero_apply, add_zero, ← carlemanBlock_one_zero_mulVec_eq n F₀ F₁ F₂ (u t) (by omega) v _]
  · have hiN : i.1 + 1 = N := (by omega); have hN2 : N + 1 = i.1 + 2 := (by omega)
    rw [dite_neg_eq h₀, dite_neg_eq hN', Pi.zero_apply, add_zero,
      unpackCarlemanVec_carlemanLastBlock_eq n N _ i hiN]; dsimp only
    rw [reindex_refl_cast_mulVec,
      ← carlemanBlock_one_zero_mulVec_eq n F₀ F₁ F₂ (u t) (by omega) v _]
    exact congrArg _ (carlemanBlock_cast_mulVec_apply n F₀ F₁ F₂ hiN.symm hN2 _ rfl (u t) v)

/-- When $F_2 = 0$ (linear inhomogeneous ODE), the truncated Carleman system is exact without
truncation error: `carlemanExactVec n u N = carlemanTruncatedSol n F₀ F₁ 0 (u 0) N` for all
$N \ge 0$. -/
theorem carlemanExactVec_eq_carlemanTruncatedSol_of_F2_eq_zero (n : ℕ)
    (F₀ : Matrix (Fin n) (Fin 1) ℝ) (F₁ : Matrix (Fin n) (Fin n) ℝ) (u : ℝ → Fin n → ℝ)
    (hode : ∀ t k, HasDerivAt (fun s ↦ u s k) (F₀ k 0 + (F₁ *ᵥ u t) k) t)
    (N : ℕ) :
    carlemanExactVec n u N =
      carlemanTruncatedSol n F₀ F₁ (0 : Matrix (Fin n) (Fin (n ^ 2)) ℝ) (u 0) N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext t idx; exact Fin.elim0 (Fin.cast (carlemanDim_zero n) idx)
  · refine carlemanTruncatedSol_unique n F₀ F₁ 0 (u 0) N (carlemanExactVec n u N) rfl fun t idx ↦ ?_
    have hode' : ∀ k, HasDerivAt (fun s ↦ u s k) (F₀ k 0 + (F₁ *ᵥ u t) k +
        ((0 : Matrix (Fin n) (Fin (n ^ 2)) ℝ) *ᵥ kroneckerPowerVec n 2 (u t)) k) t :=
      fun k ↦ by simpa using hode t k
    have hres := ode_carleman_truncation_residual n F₀ F₁ 0 u t hode' N hN idx
    have hzero : ((carlemanBlock n F₀ F₁ 0 N 2).reindex (Equiv.refl _)
        (Fin.castOrderIso (by congr 1; omega)).toEquiv *ᵥ
        kroneckerPowerVec n (N + 1) (u t)) = 0 := by ext v; simp [carlemanBlock_F2_zero]
    rw [hzero, carlemanLastBlock_zero, add_zero] at hres; exact hres

/-- Explicit non-degenerate 2D nonlinear quadratic ODE witness instantiating
`ode_carleman_infinite_system` and `ode_carleman_truncation_residual`:
$\frac{\mathrm{d}}{\mathrm{d}t}(e^t, e^{2t}) = (e^t, 2 (e^t)^2)$ with $F_1 \neq 0$ and $F_2 \neq 0$.
-/
theorem ode_carleman_nonvacuity_witness :
    ∃ (F₀ : Matrix (Fin 2) (Fin 1) ℝ) (F₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (F₂ : Matrix (Fin 2) (Fin (2 ^ 2)) ℝ) (u : ℝ → Fin 2 → ℝ),
      F₁ ≠ 0 ∧ F₂ ≠ 0 ∧ (∀ t, u t ≠ 0) ∧
      ∀ (t : ℝ) (r : ℕ) (idx : Fin (2 ^ (r + 1))),
        HasDerivAt (fun s ↦ kroneckerPowerVec 2 (r + 1) (u s) idx)
          ((carlemanBlock 2 F₀ F₁ F₂ (r + 1) 0 *ᵥ kroneckerPowerVec 2 r (u t) +
            carlemanBlock 2 F₀ F₁ F₂ (r + 1) 1 *ᵥ kroneckerPowerVec 2 (r + 1) (u t) +
            carlemanBlock 2 F₀ F₁ F₂ (r + 1) 2 *ᵥ kroneckerPowerVec 2 (r + 2) (u t)) idx) t := by
  let F₀ : Matrix (Fin 2) (Fin 1) ℝ := 0
  let F₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let F₂ : Matrix (Fin 2) (Fin (2 ^ 2)) ℝ :=
    Matrix.of fun i c ↦ if i = 1 ∧ c = finTupleEquiv 2 2 ![0, 0] then 2 else 0
  let u : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then Real.exp t else Real.exp (2 * t)
  refine ⟨F₀, F₁, F₂, u, ?_, ?_, ?_, ?_⟩
  · intro h; have := congr_fun (congr_fun h 0) 0; simp [F₁] at this
  · intro h; have := congr_fun (congr_fun h 1) (finTupleEquiv 2 2 ![0, 0]); simp [F₂] at this
  · intro t h; have := congr_fun h 0; simp [u, Real.exp_ne_zero] at this
  · intro t r idx
    refine ode_carleman_infinite_system 2 F₀ F₁ F₂ u t (fun k ↦ ?_) r idx
    fin_cases k
    · have hmul : (F₁ *ᵥ u t) 0 = Real.exp t := by
        simp [F₁, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hquad : (F₂ *ᵥ kroneckerPowerVec 2 2 (u t)) 0 = 0 := by
        simp [F₂, Matrix.mulVec, dotProduct]
      have hderiv : HasDerivAt (fun s ↦ u s 0) (Real.exp t) t := by
        simpa [u] using Real.hasDerivAt_exp t
      simpa [F₀, hmul, hquad] using hderiv
    · have hmul : (F₁ *ᵥ u t) 1 = 0 := by
        simp [F₁, Matrix.mulVec, dotProduct]
      have hquad : (F₂ *ᵥ kroneckerPowerVec 2 2 (u t)) 1 = 2 * (Real.exp t * Real.exp t) := by
        rw [Matrix.mulVec, dotProduct,
          Fintype.sum_equiv (finTupleEquiv 2 2).symm _
            (fun α ↦ F₂ 1 (finTupleEquiv 2 2 α) *
              kroneckerPowerVec 2 2 (u t) (finTupleEquiv 2 2 α))
            (fun c ↦ by simp)]
        rw [Finset.sum_eq_single ![0, 0]]
        · rw [kroneckerPowerVec_two_apply]; simp [F₂, u]
        · intro α _ hα
          have hne : finTupleEquiv 2 2 α ≠ finTupleEquiv 2 2 ![0, 0] :=
            fun heq ↦ hα ((finTupleEquiv 2 2).injective heq)
          simp [F₂, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hderiv : HasDerivAt (fun s ↦ u s 1) (2 * (Real.exp t * Real.exp t)) t := by
        have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (Real.exp (2 * t) * 2) t :=
          (Real.hasDerivAt_exp (2 * t)).comp t (by simpa using (hasDerivAt_id t).const_mul 2)
        have heq : Real.exp (2 * t) * 2 = 2 * (Real.exp t * Real.exp t) := by
          rw [two_mul, Real.exp_add]; ring
        simpa [u, heq] using hd
      simpa [F₀, hmul, hquad] using hderiv

end Papers.arxiv_2412_00014
