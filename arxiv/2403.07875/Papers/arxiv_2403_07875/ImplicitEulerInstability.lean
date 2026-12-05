module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Bressan, Alen Kushova, Gabriele
   Loli, Monica Montardini, Giancarlo Sangalli, Mattia Tani, "Factorizations and fast
   diagonalization for the heat equation", arXiv:2403.07875, https://arxiv.org/abs/2403.07875.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Basic.Real.Basic

/-!
# Implicit Euler Time-Stepping Matrix and Diagonalizability

This module formalizes the finite-difference time-stepping matrix `A_t` for the implicit Euler
discretization of the heat equation, proves its lower-triangular structure, determinant, and
characteristic polynomial, establishes one-dimensionality of its eigenspaces, proves that `A_t`
is diagonalizable over `ℂ` if and only if the time steps `τ_n` are pairwise distinct, and
deduces the diagonalizability of geometric time partitions (`β > 1`) versus non-diagonalizability
for uniform time steps (`N_t ≥ 2`). All results are proved under standard Lean axioms.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2403_07875

/-! ### Implicit Euler time-stepping matrix -/

/-- The implicit Euler time-stepping matrix associated with a positive time-step vector
`τ : Fin N_t → ℝ`, having diagonal entries `1 / τ i` and first subdiagonal entries `-1 / τ i`. -/
noncomputable def implicitEulerTimeMatrix {N_t : ℕ} (τ : Fin N_t → ℝ) :
    Matrix (Fin N_t) (Fin N_t) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 / τ i
    else if i.val = j.val + 1 then -(1 / τ i)
    else 0

theorem implicitEulerTimeMatrix_def {N_t : ℕ} (τ : Fin N_t → ℝ) :
    implicitEulerTimeMatrix τ = Matrix.of fun i j ↦
      if i = j then 1 / τ i
      else if i.val = j.val + 1 then -(1 / τ i)
      else 0 := rfl

theorem implicitEulerTimeMatrix_apply {N_t : ℕ} (τ : Fin N_t → ℝ) (i j : Fin N_t) :
    implicitEulerTimeMatrix τ i j =
      if i = j then 1 / τ i
      else if i.val = j.val + 1 then -(1 / τ i)
      else 0 := rfl

@[simp]
theorem implicitEulerTimeMatrix_apply_diag {N_t : ℕ} (τ : Fin N_t → ℝ) (i : Fin N_t) :
    implicitEulerTimeMatrix τ i i = 1 / τ i := by
  simp [implicitEulerTimeMatrix_apply]

@[simp]
theorem implicitEulerTimeMatrix_apply_subdiag {N_t : ℕ} (τ : Fin N_t → ℝ) (i j : Fin N_t)
    (hij : i.val = j.val + 1) :
    implicitEulerTimeMatrix τ i j = -(1 / τ i) := by
  have hne : i ≠ j := fun h ↦ by subst h; omega
  simp [implicitEulerTimeMatrix_apply, hne, hij]

theorem implicitEulerTimeMatrix_apply_of_lt {N_t : ℕ} (τ : Fin N_t → ℝ) {i j : Fin N_t}
    (hij : i < j) :
    implicitEulerTimeMatrix τ i j = 0 := by
  have hne : i ≠ j := ne_of_lt hij
  have hsub : i.val ≠ j.val + 1 := by
    have : i.val < j.val := hij
    omega
  simp [implicitEulerTimeMatrix_apply, hne, hsub]

/-! ### Lower-triangularity, determinant, and characteristic polynomial -/

/-- The implicit Euler time-stepping matrix is lower triangular. -/
theorem implicitEulerTimeMatrix_blockTriangular {N_t : ℕ} (τ : Fin N_t → ℝ) :
    (implicitEulerTimeMatrix τ).IsLowerTriangular :=
  fun _ _ hij ↦ implicitEulerTimeMatrix_apply_of_lt τ hij

/-- The determinant of the implicit Euler time-stepping matrix is the product of the inverse
time steps `∏ i, 1 / τ i`. -/
theorem implicitEulerTimeMatrix_det {N_t : ℕ} (τ : Fin N_t → ℝ) :
    (implicitEulerTimeMatrix τ).det = ∏ i : Fin N_t, (1 / τ i) := by
  rw [Matrix.det_of_isLowerTriangular _ (implicitEulerTimeMatrix_blockTriangular τ)]
  simp

/-- The characteristic polynomial of the implicit Euler time-stepping matrix splits linearly
with eigenvalues `1 / τ i`. -/
theorem implicitEulerTimeMatrix_charpoly {N_t : ℕ} (τ : Fin N_t → ℝ) :
    (implicitEulerTimeMatrix τ).charpoly =
      ∏ i : Fin N_t, (Polynomial.X - Polynomial.C (1 / τ i)) := by
  rw [Matrix.charpoly,
    Matrix.det_of_isLowerTriangular _ (implicitEulerTimeMatrix_blockTriangular τ).charmatrix]
  simp

/-! ### Bidiagonal eigenvector uniqueness -/

private lemma mulVec_row_zero {N_t : ℕ} (τ : Fin N_t → ℝ) (v : Fin N_t → ℂ) (hN : 0 < N_t) :
    (((implicitEulerTimeMatrix τ).map Complex.ofReal) *ᵥ v) ⟨0, hN⟩ =
      (1 / (τ ⟨0, hN⟩ : ℂ)) * v ⟨0, hN⟩ := by
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.sum_eq_single ⟨0, hN⟩ ?_ (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
  · intro j _ hj
    have hne : (⟨0, hN⟩ : Fin N_t) ≠ j := hj.symm
    simp [implicitEulerTimeMatrix_apply, hne]
  · simp

private lemma mulVec_row_succ {N_t : ℕ} (τ : Fin N_t → ℝ) (v : Fin N_t → ℂ)
    {k : ℕ} (hk1 : k + 1 < N_t) :
    (((implicitEulerTimeMatrix τ).map Complex.ofReal) *ᵥ v) ⟨k + 1, hk1⟩ =
      -(1 / (τ ⟨k + 1, hk1⟩ : ℂ)) * v ⟨k, Nat.lt_of_succ_lt hk1⟩ +
        (1 / (τ ⟨k + 1, hk1⟩ : ℂ)) * v ⟨k + 1, hk1⟩ := by
  let i : Fin N_t := ⟨k + 1, hk1⟩
  let j₀ : Fin N_t := ⟨k, Nat.lt_of_succ_lt hk1⟩
  have hne : j₀ ≠ i := fun h ↦ by
    have := congrArg Fin.val h
    simp [i, j₀] at this
  change (((implicitEulerTimeMatrix τ).map Complex.ofReal) *ᵥ v) i =
    -(1 / (τ i : ℂ)) * v j₀ + (1 / (τ i : ℂ)) * v i
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₀⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase i).erase j₀,
      (implicitEulerTimeMatrix τ i x : ℂ) * v x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    have hxi : i ≠ x := hx.2.1.symm
    have hxsub : i.val ≠ x.val + 1 := by
      intro heq
      apply hx.1
      ext
      simp [i, j₀] at heq ⊢
      omega
    simp [implicitEulerTimeMatrix_apply, hxi, hxsub]
  have hsub : implicitEulerTimeMatrix τ i j₀ = -(1 / τ i) :=
    implicitEulerTimeMatrix_apply_subdiag τ i j₀ rfl
  simp [hrest, hsub, add_comm]

private lemma eigenvector_pred_eq {N_t : ℕ} {τ : Fin N_t → ℝ} (hτ : ∀ i, τ i ≠ 0)
    {μ : ℂ} {v : Fin N_t → ℂ}
    (hv : ((implicitEulerTimeMatrix τ).map Complex.ofReal) *ᵥ v = μ • v)
    {k : ℕ} (hk1 : k + 1 < N_t) :
    v ⟨k, Nat.lt_of_succ_lt hk1⟩ =
      (1 - (τ ⟨k + 1, hk1⟩ : ℂ) * μ) * v ⟨k + 1, hk1⟩ := by
  have hrow := congrFun hv ⟨k + 1, hk1⟩
  rw [mulVec_row_succ, Pi.smul_apply, smul_eq_mul] at hrow
  have hτc : (τ ⟨k + 1, hk1⟩ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hτ _)
  have hmul := congrArg (fun z : ℂ ↦ (τ ⟨k + 1, hk1⟩ : ℂ) * z) hrow
  have h1 : (τ ⟨k + 1, hk1⟩ : ℂ) * (-(1 / (τ ⟨k + 1, hk1⟩ : ℂ)) * v ⟨k, Nat.lt_of_succ_lt hk1⟩ +
      (1 / (τ ⟨k + 1, hk1⟩ : ℂ)) * v ⟨k + 1, hk1⟩) =
      -v ⟨k, Nat.lt_of_succ_lt hk1⟩ + v ⟨k + 1, hk1⟩ := by
    field_simp [hτc]
  rw [h1] at hmul
  calc
    v ⟨k, Nat.lt_of_succ_lt hk1⟩
      = v ⟨k + 1, hk1⟩ - (-v ⟨k, Nat.lt_of_succ_lt hk1⟩ + v ⟨k + 1, hk1⟩) := by ring
    _ = v ⟨k + 1, hk1⟩ - (τ ⟨k + 1, hk1⟩ : ℂ) * (μ * v ⟨k + 1, hk1⟩) := by rw [hmul]
    _ = (1 - (τ ⟨k + 1, hk1⟩ : ℂ) * μ) * v ⟨k + 1, hk1⟩ := by ring

/-- Any two complex eigenvectors of the implicit Euler time-stepping matrix sharing an eigenvalue
and agreeing in their final component are identical. -/
theorem implicitEuler_eigenvector_unique_of_last {N_t : ℕ} {τ : Fin N_t → ℝ}
    (hτ : ∀ i, τ i ≠ 0) {μ : ℂ} {v w : Fin N_t → ℂ}
    (hv : ((implicitEulerTimeMatrix τ).map Complex.ofReal) *ᵥ v = μ • v)
    (hw : ((implicitEulerTimeMatrix τ).map Complex.ofReal) *ᵥ w = μ • w)
    (hN : 0 < N_t)
    (hlast : v ⟨N_t - 1, Nat.sub_lt hN Nat.one_pos⟩ = w ⟨N_t - 1, Nat.sub_lt hN Nat.one_pos⟩) :
    v = w := by
  have hdown : ∀ d : ℕ, ∀ (hd : d ≤ N_t - 1),
      v ⟨N_t - 1 - d, by omega⟩ = w ⟨N_t - 1 - d, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using hlast
    | succ d ih =>
      intro hd
      have hk1 : (N_t - 1 - (d + 1)) + 1 < N_t := by omega
      have heq1 : (⟨(N_t - 1 - (d + 1)) + 1, hk1⟩ : Fin N_t) = ⟨N_t - 1 - d, by omega⟩ := by
        ext; dsimp; omega
      have heq2 : (⟨N_t - 1 - (d + 1), Nat.lt_of_succ_lt hk1⟩ : Fin N_t) =
          ⟨N_t - 1 - (d + 1), by omega⟩ := rfl
      rw [← heq2, eigenvector_pred_eq hτ hv hk1, eigenvector_pred_eq hτ hw hk1, heq1,
        ih (by omega)]
  funext i
  have hi : i.val ≤ N_t - 1 := by omega
  have hidx : (⟨N_t - 1 - (N_t - 1 - i.val), by omega⟩ : Fin N_t) = i := by
    ext; dsimp; omega
  rw [← hidx]
  exact hdown (N_t - 1 - i.val) (by omega)

/-- A complex eigenvector of the implicit Euler time-stepping matrix whose last entry vanishes
must be identically zero. -/
theorem implicitEuler_eigenvector_eq_zero_of_last_eq_zero {N_t : ℕ} {τ : Fin N_t → ℝ}
    (hτ : ∀ i, τ i ≠ 0) {μ : ℂ} {v : Fin N_t → ℂ}
    (hv : ((implicitEulerTimeMatrix τ).map Complex.ofReal) *ᵥ v = μ • v)
    (hN : 0 < N_t)
    (hlast : v ⟨N_t - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0) :
    v = 0 :=
  implicitEuler_eigenvector_unique_of_last hτ hv (by simp) hN hlast

/-! ### Diagonalizability criterion -/

private noncomputable def eigenvecCoeffUp {N_t : ℕ} (τ : Fin N_t → ℝ) (j : Fin N_t) : ℕ → ℂ
  | 0 => 1
  | d + 1 =>
    if h : j.val + d + 1 < N_t then
      ((1 / (τ ⟨j.val + d + 1, h⟩ : ℂ)) /
        (1 / (τ ⟨j.val + d + 1, h⟩ : ℂ) - 1 / (τ j : ℂ))) * eigenvecCoeffUp τ j d
    else 0

private noncomputable def explicitEigenvector {N_t : ℕ} (τ : Fin N_t → ℝ) (j i : Fin N_t) : ℂ :=
  if j ≤ i then eigenvecCoeffUp τ j (i.val - j.val) else 0

private lemma explicitEigenvector_self {N_t : ℕ} (τ : Fin N_t → ℝ) (j : Fin N_t) :
    explicitEigenvector τ j j = 1 := by
  simp [explicitEigenvector, eigenvecCoeffUp]

private lemma explicitEigenvector_of_lt {N_t : ℕ} (τ : Fin N_t → ℝ) {j i : Fin N_t} (hij : i < j) :
    explicitEigenvector τ j i = 0 := by
  simp [explicitEigenvector, not_le.mpr hij]

private lemma explicitEigenvector_succ {N_t : ℕ} {τ : Fin N_t → ℝ}
    (hτ : ∀ i, τ i ≠ 0) (hinj : Function.Injective τ) (j : Fin N_t)
    {k : ℕ} (hk1 : k + 1 < N_t) (hjk : j.val ≤ k) :
    (1 / (τ ⟨k + 1, hk1⟩ : ℂ) - 1 / (τ j : ℂ)) *
        explicitEigenvector τ j ⟨k + 1, hk1⟩ =
      (1 / (τ ⟨k + 1, hk1⟩ : ℂ)) * explicitEigenvector τ j ⟨k, Nat.lt_of_succ_lt hk1⟩ := by
  have hle1 : j ≤ ⟨k + 1, hk1⟩ := Fin.le_def.mpr (by dsimp; omega)
  have hle0 : j ≤ ⟨k, Nat.lt_of_succ_lt hk1⟩ := Fin.le_def.mpr hjk
  have hd : (k + 1) - j.val = (k - j.val) + 1 := by omega
  have hbound : j.val + (k - j.val) + 1 < N_t := by omega
  have hidx : (⟨j.val + (k - j.val) + 1, hbound⟩ : Fin N_t) = ⟨k + 1, hk1⟩ := by
    ext; dsimp; omega
  have hne_idx : (⟨k + 1, hk1⟩ : Fin N_t) ≠ j := fun h ↦ by
    have := congrArg Fin.val h
    dsimp at this
    omega
  have hτ_ne : (τ ⟨k + 1, hk1⟩ : ℂ) ≠ (τ j : ℂ) :=
    fun h ↦ hne_idx (hinj (Complex.ofReal_injective h))
  have hτ1 : (τ ⟨k + 1, hk1⟩ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hτ _)
  have hτj : (τ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hτ _)
  have hdiff : (1 / (τ ⟨k + 1, hk1⟩ : ℂ) - 1 / (τ j : ℂ)) ≠ 0 := by
    intro h
    have heq : (τ ⟨k + 1, hk1⟩ : ℂ)⁻¹ = (τ j : ℂ)⁻¹ := by
      simpa [one_div] using sub_eq_zero.mp h
    exact hτ_ne (inv_injective heq)
  simp only [explicitEigenvector, hle1, hle0, ↓reduceIte, hd, eigenvecCoeffUp, hbound,
    dite_eq_left, hidx]
  field_simp [hdiff, hτ1, hτj]

private lemma explicitEigenvector_mulVec {N_t : ℕ} {τ : Fin N_t → ℝ}
    (hτ : ∀ i, τ i ≠ 0) (hinj : Function.Injective τ) (j : Fin N_t) :
    ((implicitEulerTimeMatrix τ).map Complex.ofReal) *ᵥ (explicitEigenvector τ j) =
      (1 / (τ j : ℂ)) • explicitEigenvector τ j := by
  have : NeZero N_t := ⟨Nat.ne_of_gt (Fin.pos j)⟩
  funext i
  rw [Pi.smul_apply, smul_eq_mul]
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · have hi : i = ⟨0, Fin.pos i⟩ := Fin.ext hi0
    rw [hi, mulVec_row_zero]
    rcases eq_or_ne j ⟨0, Fin.pos i⟩ with rfl | hjne
    · simp [explicitEigenvector_self]
    · have hlt : (⟨0, Fin.pos i⟩ : Fin N_t) < j :=
        lt_of_le_of_ne (Fin.zero_le j) hjne.symm
      rw [explicitEigenvector_of_lt τ hlt, mul_zero, mul_zero]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hipos)
    have hk1 : k + 1 < N_t := by
      have := i.isLt
      omega
    have hi : i = ⟨k + 1, hk1⟩ := Fin.ext hk
    rw [hi, mulVec_row_succ]
    by_cases hjk : j.val ≤ k
    · have hrel := explicitEigenvector_succ hτ hinj j hk1 hjk
      calc
        -(1 / (τ ⟨k + 1, hk1⟩ : ℂ)) * explicitEigenvector τ j ⟨k, Nat.lt_of_succ_lt hk1⟩ +
            (1 / (τ ⟨k + 1, hk1⟩ : ℂ)) * explicitEigenvector τ j ⟨k + 1, hk1⟩
          = (1 / (τ ⟨k + 1, hk1⟩ : ℂ) - 1 / (τ j : ℂ)) * explicitEigenvector τ j ⟨k + 1, hk1⟩ -
              (1 / (τ ⟨k + 1, hk1⟩ : ℂ)) * explicitEigenvector τ j ⟨k, Nat.lt_of_succ_lt hk1⟩ +
              (1 / (τ j : ℂ)) * explicitEigenvector τ j ⟨k + 1, hk1⟩ := by ring
        _ = (1 / (τ j : ℂ)) * explicitEigenvector τ j ⟨k + 1, hk1⟩ := by
              rw [hrel, sub_self, zero_add]
    · have hklt : k + 1 ≤ j.val := by omega
      have hlt0 : (⟨k, Nat.lt_of_succ_lt hk1⟩ : Fin N_t) < j := Fin.lt_def.mpr (by dsimp; omega)
      rw [explicitEigenvector_of_lt τ hlt0]
      rcases lt_or_eq_of_le hklt with hlt | heq
      · have hlt1 : (⟨k + 1, hk1⟩ : Fin N_t) < j := Fin.lt_def.mpr hlt
        rw [explicitEigenvector_of_lt τ hlt1]
        ring
      · have heq' : (⟨k + 1, hk1⟩ : Fin N_t) = j := Fin.ext heq
        rw [heq', explicitEigenvector_self]
        ring

private lemma eigenvalue_mem_inv_range {N_t : ℕ} {τ : Fin N_t → ℝ}
    {μ : ℂ} {v : Fin N_t → ℂ} (hv_ne : v ≠ 0)
    (hv : ((implicitEulerTimeMatrix τ).map Complex.ofReal) *ᵥ v = μ • v) :
    ∃ r : Fin N_t, μ = 1 / (τ r : ℂ) := by
  have hne : (Finset.univ.filter fun r : Fin N_t ↦ v r ≠ 0).Nonempty := by
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hv_ne
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  let r₀ := (Finset.univ.filter fun r : Fin N_t ↦ v r ≠ 0).min' hne
  have hr₀_ne : v r₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  refine ⟨r₀, ?_⟩
  rcases Nat.eq_zero_or_pos r₀.val with hr0 | hrpos
  · have hr0' : r₀ = ⟨0, Fin.pos r₀⟩ := Fin.ext hr0
    have hrow := congrFun hv ⟨0, Fin.pos r₀⟩
    rw [mulVec_row_zero, Pi.smul_apply, smul_eq_mul, ← hr0'] at hrow
    exact mul_right_cancel₀ hr₀_ne hrow.symm
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hrpos)
    have hk1 : k + 1 < N_t := by
      have := r₀.isLt
      omega
    have hr0' : r₀ = ⟨k + 1, hk1⟩ := Fin.ext hk
    have hprev_lt : (⟨k, Nat.lt_of_succ_lt hk1⟩ : Fin N_t) < r₀ :=
      Fin.lt_def.mpr (by dsimp; omega)
    have hprev_zero : v ⟨k, Nat.lt_of_succ_lt hk1⟩ = 0 := by
      by_contra hnz
      have hmem : (⟨k, Nat.lt_of_succ_lt hk1⟩ : Fin N_t) ∈
          Finset.univ.filter (fun r : Fin N_t ↦ v r ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
      exact not_lt_of_ge (Finset.min'_le _ _ hmem) hprev_lt
    have hrow := congrFun hv ⟨k + 1, hk1⟩
    rw [mulVec_row_succ, hprev_zero, mul_zero, zero_add, Pi.smul_apply, smul_eq_mul,
      ← hr0'] at hrow
    exact mul_right_cancel₀ hr₀_ne hrow.symm

/-- For nonzero time steps `τ`, the implicit Euler time-stepping matrix is diagonalizable
over `ℂ` if and only if the time steps `τ` are pairwise distinct. -/
theorem implicitEuler_diagonalizable_iff {N_t : ℕ} {τ : Fin N_t → ℝ} (hτ : ∀ i, τ i ≠ 0) :
    (∃ (U : Matrix (Fin N_t) (Fin N_t) ℂ) (Λ : Fin N_t → ℂ),
      IsUnit U ∧
        (implicitEulerTimeMatrix τ).map Complex.ofReal * U = U * Matrix.diagonal Λ) ↔
      Function.Injective τ := by
  constructor
  · rintro ⟨U, Λ, hU, hdiag⟩
    rcases Nat.eq_zero_or_pos N_t with rfl | hN
    · intro i
      exact i.elim0
    let last : Fin N_t := ⟨N_t - 1, Nat.sub_lt hN Nat.one_pos⟩
    have hcol_eig : ∀ c : Fin N_t,
        ((implicitEulerTimeMatrix τ).map Complex.ofReal) *ᵥ (fun r ↦ U r c) =
          Λ c • (fun r ↦ U r c) := by
      intro c
      funext r
      have h := congrFun (congrFun hdiag r) c
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using h
    have hUdet : U.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det U).mp hU |>.ne_zero
    have hcol_ne : ∀ c : Fin N_t, (fun r ↦ U r c) ≠ 0 := by
      intro c hc
      exact hUdet (Matrix.det_eq_zero_of_column_eq_zero c (congrFun hc))
    have hlast_ne : ∀ c : Fin N_t, U last c ≠ 0 := by
      intro c h0
      exact hcol_ne c (implicitEuler_eigenvector_eq_zero_of_last_eq_zero hτ (hcol_eig c) hN h0)
    have hΛ_inj : Function.Injective Λ := by
      intro c₁ c₂ hΛ
      by_contra hne
      let α : ℂ := U last c₂
      let β : ℂ := U last c₁
      have hα : α ≠ 0 := hlast_ne c₂
      have hv1 : ((implicitEulerTimeMatrix τ).map Complex.ofReal) *ᵥ (α • fun r ↦ U r c₁) =
          Λ c₁ • (α • fun r ↦ U r c₁) := by
        rw [Matrix.mulVec_smul, hcol_eig c₁, smul_comm]
      have hv2 : ((implicitEulerTimeMatrix τ).map Complex.ofReal) *ᵥ (β • fun r ↦ U r c₂) =
          Λ c₁ • (β • fun r ↦ U r c₂) := by
        rw [Matrix.mulVec_smul, hcol_eig c₂, hΛ, smul_comm]
      have hmatch : (α • fun r ↦ U r c₁) last = (β • fun r ↦ U r c₂) last := by
        simp [α, β, mul_comm]
      have hvec := implicitEuler_eigenvector_unique_of_last hτ hv1 hv2 hN hmatch
      have hcol_rel : ∀ r : Fin N_t, U r c₁ = (α⁻¹ * β) * U r c₂ := by
        intro r
        have hr := congrFun hvec r
        simp only [Pi.smul_apply, smul_eq_mul] at hr
        calc U r c₁ = α⁻¹ * (α * U r c₁) := by field_simp [hα]
          _ = α⁻¹ * (β * U r c₂) := by rw [hr]
          _ = (α⁻¹ * β) * U r c₂ := by ring
      have hdet0 : (U.updateCol c₁ fun k ↦ U k c₁ + (-(α⁻¹ * β)) • U k c₂).det = 0 :=
        Matrix.det_eq_zero_of_column_eq_zero c₁ fun r ↦ by
          simp [Matrix.updateCol_self, hcol_rel r]
      rw [Matrix.det_updateCol_add_smul_self U hne (-(α⁻¹ * β))] at hdet0
      exact hUdet hdet0
    have hex : ∀ c : Fin N_t, ∃ r : Fin N_t, Λ c = 1 / (τ r : ℂ) :=
      fun c ↦ eigenvalue_mem_inv_range (hcol_ne c) (hcol_eig c)
    choose f hf using hex
    have hf_inj : Function.Injective f := by
      intro c₁ c₂ hfc
      apply hΛ_inj
      rw [hf c₁, hf c₂, hfc]
    have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
    intro i j hij
    obtain ⟨c₁, rfl⟩ := hf_surj i
    obtain ⟨c₂, rfl⟩ := hf_surj j
    have hΛeq : Λ c₁ = Λ c₂ := by
      rw [hf c₁, hf c₂, hij]
    rw [hΛ_inj hΛeq]
  · intro hinj
    let U : Matrix (Fin N_t) (Fin N_t) ℂ := Matrix.of fun i j ↦ explicitEigenvector τ j i
    let Λ : Fin N_t → ℂ := fun j ↦ 1 / (τ j : ℂ)
    refine ⟨U, Λ, ?_, ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det]
      have htri : U.IsLowerTriangular := fun _ _ hij ↦ explicitEigenvector_of_lt τ hij
      rw [Matrix.det_of_isLowerTriangular _ htri]
      have hprod : ∏ i : Fin N_t, U i i = 1 := by
        refine Finset.prod_eq_one fun i _ ↦ ?_
        exact explicitEigenvector_self τ i
      rw [hprod]
      exact isUnit_one
    · ext i j
      have hrow := congrFun (explicitEigenvector_mulVec hτ hinj j) i
      simpa [U, Λ, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
        mul_comm] using hrow

/-! ### Geometric partition versus uniform time steps -/

/-- Geometric time-step sequence with `τ_n = β^(n - 1) * τ₁` for `n ≥ 1` and `τ_0 = τ₁ / β`. -/
noncomputable def geometricTimeSteps {N_t : ℕ} (τ₁ β : ℝ) : Fin N_t → ℝ :=
  fun n ↦ if n.val = 0 then τ₁ / β else β ^ (n.val - 1) * τ₁

theorem geometricTimeSteps_def {N_t : ℕ} (τ₁ β : ℝ) :
    geometricTimeSteps (N_t := N_t) τ₁ β =
      fun n ↦ if n.val = 0 then τ₁ / β else β ^ (n.val - 1) * τ₁ := rfl

@[simp]
theorem geometricTimeSteps_apply {N_t : ℕ} (τ₁ β : ℝ) (n : Fin N_t) :
    geometricTimeSteps τ₁ β n =
      if n.val = 0 then τ₁ / β else β ^ (n.val - 1) * τ₁ := rfl

theorem geometricTimeSteps_apply_zero {N_t : ℕ} (τ₁ β : ℝ) (hN : 0 < N_t) :
    geometricTimeSteps τ₁ β ⟨0, hN⟩ = τ₁ / β := rfl

theorem geometricTimeSteps_apply_of_pos {N_t : ℕ} (τ₁ β : ℝ) (n : Fin N_t) (hn : 0 < n.val) :
    geometricTimeSteps τ₁ β n = β ^ (n.val - 1) * τ₁ := by
  simp [geometricTimeSteps_apply, Nat.ne_of_gt hn]

/-- Every step in a geometric partition with `0 < τ₁` and `1 < β` is strictly positive, hence
nonzero. -/
theorem geometricTimeSteps_ne_zero {N_t : ℕ} {τ₁ β : ℝ} (hτ₁ : 0 < τ₁) (hβ : 1 < β)
    (n : Fin N_t) :
    geometricTimeSteps τ₁ β n ≠ 0 := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  rw [geometricTimeSteps_apply]
  split_ifs
  · exact ne_of_gt (div_pos hτ₁ hβ0)
  · exact ne_of_gt (mul_pos (pow_pos hβ0 _) hτ₁)

/-- A geometric partition with `0 < τ₁` and `1 < β` has strictly increasing time steps. -/
theorem geometricTimeSteps_strictMono {N_t : ℕ} {τ₁ β : ℝ} (hτ₁ : 0 < τ₁) (hβ : 1 < β) :
    StrictMono (geometricTimeSteps (N_t := N_t) τ₁ β) := by
  intro m n hmn
  have hmn_val : m.val < n.val := hmn
  have hn_pos : 0 < n.val := Nat.zero_lt_of_lt hmn_val
  rw [geometricTimeSteps_apply_of_pos τ₁ β n hn_pos]
  rcases Nat.eq_zero_or_pos m.val with hm0 | hm_pos
  · simp only [geometricTimeSteps_apply, hm0, ↓reduceIte]
    have hpow : (1 : ℝ) ≤ β ^ (n.val - 1) := one_le_pow₀ (le_of_lt hβ)
    calc τ₁ / β < τ₁ := div_lt_self hτ₁ hβ
      _ = 1 * τ₁ := (one_mul τ₁).symm
      _ ≤ β ^ (n.val - 1) * τ₁ := mul_le_mul_of_nonneg_right hpow (le_of_lt hτ₁)
  · rw [geometricTimeSteps_apply_of_pos τ₁ β m hm_pos]
    have hpow : β ^ (m.val - 1) < β ^ (n.val - 1) := pow_lt_pow_right₀ hβ (by omega)
    exact mul_lt_mul_of_pos_right hpow hτ₁

/-- For a geometric time partition with `0 < τ₁` and `1 < β`, the implicit Euler time-stepping
matrix is diagonalizable over `ℂ`. -/
theorem geometricTimeSteps_diagonalizable {N_t : ℕ} {τ₁ β : ℝ} (hτ₁ : 0 < τ₁) (hβ : 1 < β) :
    ∃ (U : Matrix (Fin N_t) (Fin N_t) ℂ) (Λ : Fin N_t → ℂ),
      IsUnit U ∧
        (implicitEulerTimeMatrix (geometricTimeSteps τ₁ β)).map Complex.ofReal * U =
          U * Matrix.diagonal Λ :=
  (implicitEuler_diagonalizable_iff (geometricTimeSteps_ne_zero hτ₁ hβ)).mpr
    (geometricTimeSteps_strictMono hτ₁ hβ).injective

/-- For a uniform time partition (`τ_n = h ≠ 0`) with at least two time steps (`2 ≤ N_t`), the
implicit Euler time-stepping matrix is not diagonalizable over `ℂ`. -/
theorem uniformTimeSteps_not_diagonalizable {N_t : ℕ} (hN : 2 ≤ N_t) {h : ℝ} (hh : h ≠ 0) :
    ¬ ∃ (U : Matrix (Fin N_t) (Fin N_t) ℂ) (Λ : Fin N_t → ℂ),
      IsUnit U ∧
        (implicitEulerTimeMatrix (fun _ : Fin N_t ↦ h)).map Complex.ofReal * U =
          U * Matrix.diagonal Λ := by
  rw [implicitEuler_diagonalizable_iff (fun _ ↦ hh)]
  intro hinj
  have h01 : (⟨0, by omega⟩ : Fin N_t) = ⟨1, by omega⟩ := hinj rfl
  have hval := congrArg Fin.val h01
  dsimp at hval
  omega

end Papers.arxiv_2403_07875
