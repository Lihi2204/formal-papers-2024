module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toby van Gastelen, Wouter Edeling, Benjamin
   Sanderse, "Modeling Advection-Dominated Flows with Space-Local Reduced-Order Models",
   arXiv:2409.08793, https://arxiv.org/abs/2409.08793. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Overlapping Space-Local POD (LO-POD) Lift Matrix and Gram Coupling

Formalization of the overlapping subdomain matrix structure and normal-equations projection in
Section 3.3 ("Local POD with overlapping subdomains") of Toby van Gastelen, Wouter Edeling, and
Benjamin Sanderse, *Modeling Advection-Dominated Flows with Space-Local Reduced-Order Models*
(`arXiv:2409.08793`):

1. **Overlapping lift matrix**: `lopodLiftMatrix`, left/right half local blocks
   `lopodLocalLeftBlock` and `lopodLocalRightBlock`, cyclic shift matrix `cyclicShiftMatrix`,
   support evaluation `lopodLiftMatrix_apply_eq`, and matrix-vector action `lopodLiftMatrix_mulVec`.
2. **Non-orthogonal Gram coupling**: `transpose_mul_self_eq_left_add_right`, entrywise formula
   `lopodLiftMatrix_transpose_mul_self_apply`, block-Kronecker decomposition
   `lopodLiftMatrix_transpose_mul_self` (`Γᵀ Γ = I ⊗ Γhatᵀ Γhat + S_+ ⊗ Γhat_Rᵀ Γhat_L +
   S_+ᵀ ⊗ Γhat_Lᵀ Γhat_R`), non-orthonormality criterion
   `lopodLiftMatrix_transpose_mul_self_ne_one`, and concrete witness
   `exists_orthonormal_local_not_orthonormal_lopodLiftMatrix`.
3. **Least-squares normal equations**: `lopod_normal_eq_iff_isLeastSquaresSol`.

## Main declarations

* `Papers.arxiv_2409_08793.lopodLiftMatrix`, `Papers.arxiv_2409_08793.lopodLocalLeftBlock`,
  `Papers.arxiv_2409_08793.lopodLocalRightBlock`, `Papers.arxiv_2409_08793.cyclicShiftMatrix`.
* `Papers.arxiv_2409_08793.lopodLiftMatrix_apply_eq`,
  `Papers.arxiv_2409_08793.lopodLiftMatrix_mulVec_apply`,
  `Papers.arxiv_2409_08793.lopodLiftMatrix_transpose_mul_self_apply`,
  `Papers.arxiv_2409_08793.lopodLiftMatrix_transpose_mul_self`,
  `Papers.arxiv_2409_08793.lopodLiftMatrix_transpose_mul_self_ne_one`,
  `Papers.arxiv_2409_08793.exists_orthonormal_local_not_orthonormal_lopodLiftMatrix`,
  `Papers.arxiv_2409_08793.lopod_normal_eq_iff_isLeastSquaresSol`.

## Source correspondence

* `main.tex`, Section 3.3 (lines 548–555):
  * Overlapping block structure `Γ` and non-orthonormality `Γᵀ Γ ≠ I`: `lopodLiftMatrix`,
    `lopodLiftMatrix_transpose_mul_self`, `lopodLiftMatrix_transpose_mul_self_ne_one`,
    `exists_orthonormal_local_not_orthonormal_lopodLiftMatrix`.
  * Normal equations `(Γᵀ Γ) a_ℓ = Γᵀ u`: `lopod_normal_eq_iff_isLeastSquaresSol`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_08793

open Finset
open scoped BigOperators Kronecker Matrix

section LOPODMatrix

/-- Overlapping LO-POD lift matrix `Γ : Matrix (ZMod (I * m)) (ZMod I × Fin q) ℝ` mapping
`q` local modes per subdomain across `I` subdomains of `2 * m` grid points on the periodic
grid of `I * m` points. -/
def lopodLiftMatrix (I m q : ℕ) (Γhat : Matrix (Fin (2 * m)) (Fin q) ℝ) :
    Matrix (ZMod (I * m)) (ZMod I × Fin q) ℝ :=
  fun g (i, a) ↦ ∑ j : Fin (2 * m),
    if g = ((i.val * m + j.val : ℕ) : ZMod (I * m)) then Γhat j a else 0

/-- Definitional expansion of `lopodLiftMatrix`. -/
theorem lopodLiftMatrix_def (I m q : ℕ) (Γhat : Matrix (Fin (2 * m)) (Fin q) ℝ) :
    lopodLiftMatrix I m q Γhat = fun g (i, a) ↦ ∑ j : Fin (2 * m),
      if g = ((i.val * m + j.val : ℕ) : ZMod (I * m)) then Γhat j a else 0 := rfl

/-- Left half (first `m` rows) of `Γhat : Matrix (Fin (2 * m)) (Fin q) ℝ`. -/
def lopodLocalLeftBlock {m q : ℕ} (Γhat : Matrix (Fin (2 * m)) (Fin q) ℝ) :
    Matrix (Fin m) (Fin q) ℝ := fun k a ↦ Γhat ⟨k.val, by omega⟩ a

/-- Definitional expansion of `lopodLocalLeftBlock`. -/
theorem lopodLocalLeftBlock_def {m q : ℕ} (Γhat : Matrix (Fin (2 * m)) (Fin q) ℝ) :
    lopodLocalLeftBlock Γhat = fun k a ↦ Γhat ⟨k.val, by omega⟩ a := rfl

@[simp, grind =]
theorem lopodLocalLeftBlock_apply {m q : ℕ} (Γhat : Matrix (Fin (2 * m)) (Fin q) ℝ)
    (k : Fin m) (a : Fin q) : lopodLocalLeftBlock Γhat k a = Γhat ⟨k.val, by omega⟩ a := rfl

/-- Right half (second `m` rows) of `Γhat : Matrix (Fin (2 * m)) (Fin q) ℝ`. -/
def lopodLocalRightBlock {m q : ℕ} (Γhat : Matrix (Fin (2 * m)) (Fin q) ℝ) :
    Matrix (Fin m) (Fin q) ℝ := fun k a ↦ Γhat ⟨m + k.val, by omega⟩ a

/-- Definitional expansion of `lopodLocalRightBlock`. -/
theorem lopodLocalRightBlock_def {m q : ℕ} (Γhat : Matrix (Fin (2 * m)) (Fin q) ℝ) :
    lopodLocalRightBlock Γhat = fun k a ↦ Γhat ⟨m + k.val, by omega⟩ a := rfl

@[simp, grind =]
theorem lopodLocalRightBlock_apply {m q : ℕ} (Γhat : Matrix (Fin (2 * m)) (Fin q) ℝ)
    (k : Fin m) (a : Fin q) :
    lopodLocalRightBlock Γhat k a = Γhat ⟨m + k.val, by omega⟩ a := rfl

/-- Cyclic shift matrix `(S_+)_{i₁, i₂} = 1` iff `i₂ = i₁ + 1` on `ZMod I`. -/
def cyclicShiftMatrix (I : ℕ) : Matrix (ZMod I) (ZMod I) ℝ :=
  fun i₁ i₂ ↦ if i₂ = i₁ + 1 then 1 else 0

/-- Definitional expansion of `cyclicShiftMatrix`. -/
theorem cyclicShiftMatrix_def (I : ℕ) :
    cyclicShiftMatrix I = fun i₁ i₂ ↦ if i₂ = i₁ + 1 then 1 else 0 := rfl

@[simp, grind =]
theorem cyclicShiftMatrix_apply (I : ℕ) (i₁ i₂ : ZMod I) :
    cyclicShiftMatrix I i₁ i₂ = if i₂ = i₁ + 1 then 1 else 0 := rfl

private lemma sum_fin_two_mul {m : ℕ} (f : Fin (2 * m) → ℝ) :
    ∑ j : Fin (2 * m), f j =
      (∑ k : Fin m, f ⟨k.val, by omega⟩) + (∑ k : Fin m, f ⟨m + k.val, by omega⟩) := by
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
    finSumFinEquiv.trans (finCongr (by omega : m + m = 2 * m))
  rw [← e.sum_comp, Fintype.sum_sum_type]
  rfl

/-- Splitting `Γhatᵀ * Γhat` into left-half and right-half Gram contributions. -/
theorem transpose_mul_self_eq_left_add_right {m q : ℕ}
    (Γhat : Matrix (Fin (2 * m)) (Fin q) ℝ) :
    Γhatᵀ * Γhat =
      (lopodLocalLeftBlock Γhat)ᵀ * lopodLocalLeftBlock Γhat +
        (lopodLocalRightBlock Γhat)ᵀ * lopodLocalRightBlock Γhat := by
  ext a₁ a₂
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    lopodLocalLeftBlock_apply, lopodLocalRightBlock_apply]
  exact sum_fin_two_mul fun j ↦ Γhat j a₁ * Γhat j a₂

private lemma zmod_val_one_of_two_le' {I : ℕ} (hI : 2 ≤ I) : (1 : ZMod I).val = 1 := by
  simpa using ZMod.val_natCast_of_lt (n := I) (a := 1) (by omega)

private lemma zmod_grid_eq_iff {I m : ℕ} [NeZero I] [NeZero m]
    (i₁ i₂ : ZMod I) (k₁ k₂ : Fin m) :
    ((i₁.val * m + k₁.val : ℕ) : ZMod (I * m)) =
      ((i₂.val * m + k₂.val : ℕ) : ZMod (I * m)) ↔ i₁ = i₂ ∧ k₁ = k₂ := by
  have h1 : i₁.val * m + k₁.val < I * m := by have := i₁.val_lt; have := k₁.isLt; nlinarith
  have h2 : i₂.val * m + k₂.val < I * m := by have := i₂.val_lt; have := k₂.isLt; nlinarith
  constructor
  · intro h; have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    have hm_pos : 0 < m := NeZero.pos m
    have hk : k₁.val = k₂.val := by
      have hmod := congrArg (· % m) hv
      rwa [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt k₁.isLt, Nat.mod_eq_of_lt k₂.isLt] at hmod
    have hi : i₁.val = i₂.val := mul_right_cancel₀ hm_pos.ne' (by omega)
    exact ⟨ZMod.val_injective I hi, Fin.ext hk⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma zmod_grid_succ_eq {I m : ℕ} [NeZero I] (hI : 2 ≤ I)
    (i : ZMod I) (k : Fin m) :
    ((i.val * m + (m + k.val) : ℕ) : ZMod (I * m)) =
      (((i + 1).val * m + k.val : ℕ) : ZMod (I * m)) := by
  rcases Nat.lt_or_ge (i.val + 1) I with hlt | hge
  · have hsucc : (i + 1).val = i.val + 1 := by
      rw [ZMod.val_add, zmod_val_one_of_two_le' hI, Nat.mod_eq_of_lt hlt]
    rw [hsucc, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  · have hi_last : i.val + 1 = I := le_antisymm i.val_lt hge
    have hsucc : (i + 1).val = 0 := by
      rw [ZMod.val_add, zmod_val_one_of_two_le' hI, hi_last, Nat.mod_self]
    have hlhs : i.val * m + (m + k.val) = I * m + k.val := by
      calc i.val * m + (m + k.val) = (i.val + 1) * m + k.val := by ring
        _ = I * m + k.val := by rw [hi_last]
    rw [hsucc, Nat.zero_mul, Nat.zero_add, hlhs]; simp

/-- Bijection between subdomain-offset pairs `(i, k) : ZMod I × Fin m` and periodic grid indices
`ZMod (I * m)`. -/
def zmodGridEquiv (I m : ℕ) [NeZero I] [NeZero m] : ZMod I × Fin m ≃ ZMod (I * m) where
  toFun p := ((p.1.val * m + p.2.val : ℕ) : ZMod (I * m))
  invFun g := (((g.val / m : ℕ) : ZMod I), ⟨g.val % m, Nat.mod_lt _ (NeZero.pos m)⟩)
  left_inv p := by
    dsimp only
    have hp : p.1.val * m + p.2.val < I * m := by have := p.1.val_lt; have := p.2.isLt; nlinarith
    have hm_pos : 0 < m := NeZero.pos m
    rw [ZMod.val_natCast_of_lt hp]; ext
    · have hdiv : (p.1.val * m + p.2.val) / m = p.1.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt p.2.isLt, Nat.zero_add]
      exact ZMod.val_injective I (by
        change (((p.1.val * m + p.2.val) / m : ℕ) : ZMod I).val = p.1.val
        rw [hdiv, ZMod.val_natCast_of_lt p.1.val_lt])
    · simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
  right_inv g := by
    dsimp only
    have hdiv : g.val / m < I := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using g.val_lt)
    rw [ZMod.val_natCast_of_lt hdiv, Nat.div_add_mod', ZMod.natCast_zmod_val]

@[simp, grind =]
theorem zmodGridEquiv_apply (I m : ℕ) [NeZero I] [NeZero m] (i : ZMod I) (k : Fin m) :
    zmodGridEquiv I m (i, k) = ((i.val * m + k.val : ℕ) : ZMod (I * m)) := rfl

/-- Entrywise evaluation of `lopodLiftMatrix` at grid point
`((i₀.val * m + k₀.val : ℕ) : ZMod (I * m))` for `2 ≤ I`: each grid point receives contributions
from subdomain `i₀` (left half) and subdomain `i₀ - 1` (right half). -/
theorem lopodLiftMatrix_apply_eq {I m q : ℕ} [NeZero I] [NeZero m] (hI : 2 ≤ I)
    (Γhat : Matrix (Fin (2 * m)) (Fin q) ℝ) (i₀ : ZMod I) (k₀ : Fin m)
    (i : ZMod I) (a : Fin q) :
    lopodLiftMatrix I m q Γhat ((i₀.val * m + k₀.val : ℕ) : ZMod (I * m)) (i, a) =
      (if i = i₀ then lopodLocalLeftBlock Γhat k₀ a else 0) +
        (if i + 1 = i₀ then lopodLocalRightBlock Γhat k₀ a else 0) := by
  dsimp [lopodLiftMatrix]; rw [sum_fin_two_mul]; congr 1
  · simp_rw [eq_comm (a := ((i₀.val * m + k₀.val : ℕ) : ZMod (I * m))), zmod_grid_eq_iff]
    by_cases hi : i = i₀
    · subst hi
      have hs : (∑ k : Fin m, if i = i ∧ k = k₀ then Γhat ⟨k.val, by omega⟩ a else 0) =
          ∑ k : Fin m, if k = k₀ then Γhat ⟨k.val, by omega⟩ a else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by simp
      rw [hs, Finset.sum_ite_eq']; simp
    · simp [hi]
  · simp_rw [zmod_grid_succ_eq hI, eq_comm (a := ((i₀.val * m + k₀.val : ℕ) : ZMod (I * m))),
      zmod_grid_eq_iff]
    by_cases hi : i + 1 = i₀
    · have hs : (∑ k : Fin m, if i + 1 = i₀ ∧ k = k₀ then Γhat ⟨m + k.val, by omega⟩ a else 0) =
          ∑ k : Fin m, if k = k₀ then Γhat ⟨m + k.val, by omega⟩ a else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by simp [hi]
      rw [hs, Finset.sum_ite_eq']; simp [hi]
    · simp [hi]

/-- Matrix-vector action of `lopodLiftMatrix` at grid point `zmodGridEquiv I m (i₀, k₀)`:
the reconstructed value sums the left-half contribution from subdomain `i₀` and the right-half
contribution from subdomain `i₀ - 1`. -/
theorem lopodLiftMatrix_mulVec_apply {I m q : ℕ} [NeZero I] [NeZero m] (hI : 2 ≤ I)
    (Γhat : Matrix (Fin (2 * m)) (Fin q) ℝ) (a : ZMod I × Fin q → ℝ)
    (i₀ : ZMod I) (k₀ : Fin m) :
    (lopodLiftMatrix I m q Γhat *ᵥ a) (zmodGridEquiv I m (i₀, k₀)) =
      (∑ b : Fin q, lopodLocalLeftBlock Γhat k₀ b * a (i₀, b)) +
        (∑ b : Fin q, lopodLocalRightBlock Γhat k₀ b * a (i₀ - 1, b)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hterm (i : ZMod I) :
      (∑ b : Fin q, lopodLiftMatrix I m q Γhat (zmodGridEquiv I m (i₀, k₀)) (i, b) * a (i, b)) =
        (if i = i₀ then ∑ b : Fin q, lopodLocalLeftBlock Γhat k₀ b * a (i, b) else 0) +
          (if i + 1 = i₀ then ∑ b : Fin q, lopodLocalRightBlock Γhat k₀ b * a (i, b) else 0) := by
    simp_rw [zmodGridEquiv_apply, lopodLiftMatrix_apply_eq hI, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul]
    have hs1 : (∑ b : Fin q, if i = i₀ then lopodLocalLeftBlock Γhat k₀ b * a (i, b) else 0) =
        if i = i₀ then ∑ b : Fin q, lopodLocalLeftBlock Γhat k₀ b * a (i, b) else 0 := by
      by_cases h : i = i₀ <;> simp [h]
    have hs2 : (∑ b : Fin q, if i + 1 = i₀ then lopodLocalRightBlock Γhat k₀ b * a (i, b) else 0) =
        if i + 1 = i₀ then ∑ b : Fin q, lopodLocalRightBlock Γhat k₀ b * a (i, b) else 0 := by
      by_cases h : i + 1 = i₀ <;> simp [h]
    rw [hs1, hs2]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hi)
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single (i₀ - 1)]
    · simp
    · intro i _ hi
      have hne : i + 1 ≠ i₀ := fun h ↦ hi (eq_sub_of_add_eq h)
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hne)
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_zmod_ite_mul_ite {I m : ℕ} [NeZero I] (u v : ZMod I) (p q : Fin m → ℝ) :
    (∑ i₀ : ZMod I, ∑ k₀ : Fin m,
        (if u = i₀ then p k₀ else 0) * (if v = i₀ then q k₀ else 0)) =
      if u = v then ∑ k₀ : Fin m, p k₀ * q k₀ else 0 := by
  rw [Finset.sum_comm]
  have hinner (k₀ : Fin m) :
      (∑ i₀ : ZMod I, (if u = i₀ then p k₀ else 0) * (if v = i₀ then q k₀ else 0)) =
        if u = v then p k₀ * q k₀ else 0 := by
    rw [Finset.sum_eq_single u]
    · by_cases huv : u = v
      · subst huv; simp
      · have hvu : v ≠ u := fun h ↦ huv h.symm
        simp [huv, hvu]
    · intro i₀ _ hi₀; simp [hi₀.symm]
    · intro hm; exact absurd (Finset.mem_univ u) hm
  simp_rw [hinner]; by_cases huv : u = v <;> simp [huv]

/-- Explicit entrywise Gram matrix formula for LO-POD (`2 ≤ I`), displaying self, right-neighbor
(`i₂ = i₁ + 1`), and left-neighbor (`i₁ = i₂ + 1`) block couplings. -/
theorem lopodLiftMatrix_transpose_mul_self_apply {I m q : ℕ} [NeZero I] [NeZero m] (hI : 2 ≤ I)
    (Γhat : Matrix (Fin (2 * m)) (Fin q) ℝ) (i₁ i₂ : ZMod I) (a₁ a₂ : Fin q) :
    ((lopodLiftMatrix I m q Γhat)ᵀ * lopodLiftMatrix I m q Γhat) (i₁, a₁) (i₂, a₂) =
      (if i₁ = i₂ then (Γhatᵀ * Γhat) a₁ a₂ else 0) +
        (if i₂ = i₁ + 1 then
          ((lopodLocalRightBlock Γhat)ᵀ * lopodLocalLeftBlock Γhat) a₁ a₂ else 0) +
        (if i₁ = i₂ + 1 then
          ((lopodLocalLeftBlock Γhat)ᵀ * lopodLocalRightBlock Γhat) a₁ a₂ else 0) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [← (zmodGridEquiv I m).sum_comp, Fintype.sum_prod_type]
  have heq (i₀ : ZMod I) (k₀ : Fin m) :
      lopodLiftMatrix I m q Γhat (zmodGridEquiv I m (i₀, k₀)) (i₁, a₁) *
          lopodLiftMatrix I m q Γhat (zmodGridEquiv I m (i₀, k₀)) (i₂, a₂) =
        (if i₁ = i₀ then lopodLocalLeftBlock Γhat k₀ a₁ else 0) *
            (if i₂ = i₀ then lopodLocalLeftBlock Γhat k₀ a₂ else 0) +
          (if i₁ + 1 = i₀ then lopodLocalRightBlock Γhat k₀ a₁ else 0) *
            (if i₂ + 1 = i₀ then lopodLocalRightBlock Γhat k₀ a₂ else 0) +
          (if i₁ + 1 = i₀ then lopodLocalRightBlock Γhat k₀ a₁ else 0) *
            (if i₂ = i₀ then lopodLocalLeftBlock Γhat k₀ a₂ else 0) +
          (if i₁ = i₀ then lopodLocalLeftBlock Γhat k₀ a₁ else 0) *
            (if i₂ + 1 = i₀ then lopodLocalRightBlock Γhat k₀ a₂ else 0) := by
    rw [zmodGridEquiv_apply, lopodLiftMatrix_apply_eq hI, lopodLiftMatrix_apply_eq hI]; ring
  simp_rw [heq, Finset.sum_add_distrib, sum_zmod_ite_mul_ite]
  have heq_succ : (if i₁ + 1 = i₂ + 1 then
      ∑ k₀ : Fin m, lopodLocalRightBlock Γhat k₀ a₁ * lopodLocalRightBlock Γhat k₀ a₂ else 0) =
      if i₁ = i₂ then
        ∑ k₀ : Fin m, lopodLocalRightBlock Γhat k₀ a₁ * lopodLocalRightBlock Γhat k₀ a₂ else 0 := by
    by_cases hi : i₁ = i₂
    · subst hi; simp
    · have hne : i₁ + 1 ≠ i₂ + 1 := fun h ↦ hi (add_right_cancel h); simp [hi, hne]
  have heq_rl : (if i₁ + 1 = i₂ then
      ∑ k₀ : Fin m, lopodLocalRightBlock Γhat k₀ a₁ * lopodLocalLeftBlock Γhat k₀ a₂ else 0) =
      if i₂ = i₁ + 1 then
        ∑ k₀ : Fin m, lopodLocalRightBlock Γhat k₀ a₁ * lopodLocalLeftBlock Γhat k₀ a₂ else 0 := by
    by_cases h : i₁ + 1 = i₂
    · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd h hne),
        ite_eq_left_iff.mpr (fun hne ↦ absurd h.symm hne)]
    · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h),
        ite_eq_right_iff.mpr (fun heq : i₂ = i₁ + 1 ↦ absurd heq.symm h)]
  rw [heq_succ, heq_rl]
  have hdiag := congrFun (congrFun (transpose_mul_self_eq_left_add_right Γhat) a₁) a₂
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply] at hdiag
  rw [hdiag]
  by_cases hi : i₁ = i₂
  · subst hi; simp only [ite_true]
  · simp [hi]

/-- Block-Kronecker Gram matrix decomposition of the LO-POD lift (`2 ≤ I`):
`Γᵀ * Γ = I_I ⊗ (Γhatᵀ * Γhat) + S_+ ⊗ (Γhat_Rᵀ * Γhat_L) + S_+ᵀ ⊗ (Γhat_Lᵀ * Γhat_R)`. -/
theorem lopodLiftMatrix_transpose_mul_self {I m q : ℕ} [NeZero I] [NeZero m] (hI : 2 ≤ I)
    (Γhat : Matrix (Fin (2 * m)) (Fin q) ℝ) :
    (lopodLiftMatrix I m q Γhat)ᵀ * lopodLiftMatrix I m q Γhat =
      (1 : Matrix (ZMod I) (ZMod I) ℝ) ⊗ₖ (Γhatᵀ * Γhat) +
        cyclicShiftMatrix I ⊗ₖ ((lopodLocalRightBlock Γhat)ᵀ * lopodLocalLeftBlock Γhat) +
        (cyclicShiftMatrix I)ᵀ ⊗ₖ ((lopodLocalLeftBlock Γhat)ᵀ * lopodLocalRightBlock Γhat) := by
  ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
  rw [lopodLiftMatrix_transpose_mul_self_apply hI]
  simp only [Matrix.add_apply, Matrix.kronecker_apply, Matrix.one_apply, cyclicShiftMatrix_apply,
    Matrix.transpose_apply]
  split_ifs <;> simp

/-- For `3 ≤ I`, whenever the overlap coupling `(Γhat_Rᵀ * Γhat_L)` is nonzero, the LO-POD Gram
matrix `Γᵀ * Γ` is not the identity. -/
theorem lopodLiftMatrix_transpose_mul_self_ne_one {I m q : ℕ} [NeZero I] [NeZero m]
    (hI : 3 ≤ I) {Γhat : Matrix (Fin (2 * m)) (Fin q) ℝ}
    (hcoup : (lopodLocalRightBlock Γhat)ᵀ * lopodLocalLeftBlock Γhat ≠ 0) :
    (lopodLiftMatrix I m q Γhat)ᵀ * lopodLiftMatrix I m q Γhat ≠ 1 := by
  have hne_entry : ∃ a₁ a₂ : Fin q,
      ((lopodLocalRightBlock Γhat)ᵀ * lopodLocalLeftBlock Γhat) a₁ a₂ ≠ 0 := by
    by_contra hall; push Not at hall; exact hcoup (Matrix.ext fun a₁ a₂ ↦ hall a₁ a₂)
  obtain ⟨a₁, a₂, ha⟩ := hne_entry; intro heq
  have hent := congrArg (fun M : Matrix (ZMod I × Fin q) (ZMod I × Fin q) ℝ ↦
    M (0, a₁) (1, a₂)) heq
  rw [lopodLiftMatrix_transpose_mul_self_apply (by omega : 2 ≤ I)] at hent
  have h01 : (0 : ZMod I) ≠ 1 := by
    intro h; have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, zmod_val_one_of_two_le' (by omega)] at hv; omega
  have h02 : (0 : ZMod I) ≠ (1 : ZMod I) + 1 := by
    intro h; have hv := congrArg ZMod.val h
    have h2 : ((1 : ZMod I) + 1).val = 2 := by
      have : ((1 : ZMod I) + 1) = ((2 : ℕ) : ZMod I) := by norm_num
      rw [this, ZMod.val_natCast_of_lt (by omega)]
    rw [ZMod.val_zero, h2] at hv; omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h01),
    ite_eq_left_iff.mpr (fun h ↦ absurd (zero_add (1 : ZMod I)).symm h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h02), zero_add, add_zero,
    Matrix.one_apply_ne (fun h ↦ h01 (congrArg Prod.fst h))] at hent
  exact ha hent

/-- Witness showing that even when the local basis `Γhat` is orthonormal (`Γhatᵀ * Γhat = 1`),
the overlapping LO-POD lift matrix fails to be orthonormal (`Γᵀ * Γ ≠ 1`). -/
theorem exists_orthonormal_local_not_orthonormal_lopodLiftMatrix :
    ∃ (I m q : ℕ) (_ : NeZero I) (_ : NeZero m)
      (Γhat : Matrix (Fin (2 * m)) (Fin q) ℝ),
      2 ≤ I ∧ Γhatᵀ * Γhat = 1 ∧
        (lopodLiftMatrix I m q Γhat)ᵀ * lopodLiftMatrix I m q Γhat ≠ 1 := by
  let Γhat : Matrix (Fin (2 * 1)) (Fin 1) ℝ := fun _ _ ↦ 1 / Real.sqrt 2
  have hΓ : Γhatᵀ * Γhat = 1 := by
    ext a₁ a₂; fin_cases a₁; fin_cases a₂
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.one_apply_eq, Matrix.transpose_apply]
    change Γhat 0 0 * Γhat 0 0 + Γhat 1 0 * Γhat 1 0 = 1; dsimp [Γhat]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [← sq, one_div, inv_pow, hsq]; norm_num
  have hcoup : (lopodLocalRightBlock Γhat)ᵀ * lopodLocalLeftBlock Γhat ≠ 0 := by
    intro h0; have hent := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.zero_apply] at hent
    change lopodLocalRightBlock Γhat 0 0 * lopodLocalLeftBlock Γhat 0 0 = 0 at hent
    dsimp [lopodLocalRightBlock, lopodLocalLeftBlock, Γhat] at hent
    have hpos : (0 : ℝ) < (1 / Real.sqrt 2) * (1 / Real.sqrt 2) := by positivity
    linarith
  refine ⟨3, 1, 1, inferInstance, inferInstance, Γhat, by omega, hΓ,
    lopodLiftMatrix_transpose_mul_self_ne_one (by omega) hcoup⟩

/-- The LO-POD linear system `(Γᵀ * Γ) *ᵥ a = Γᵀ *ᵥ u` is equivalent to the Euclidean
least-squares minimization `Γ.IsLeastSquaresSol (WithLp.toLp 2 u) (WithLp.toLp 2 a)`. -/
theorem lopod_normal_eq_iff_isLeastSquaresSol {I m q : ℕ} [NeZero I] [NeZero m]
    (Γhat : Matrix (Fin (2 * m)) (Fin q) ℝ)
    (u : ZMod (I * m) → ℝ) (a : ZMod I × Fin q → ℝ) :
    ((lopodLiftMatrix I m q Γhat)ᵀ * lopodLiftMatrix I m q Γhat) *ᵥ a =
        (lopodLiftMatrix I m q Γhat)ᵀ *ᵥ u ↔
      (lopodLiftMatrix I m q Γhat).IsLeastSquaresSol
        (WithLp.toLp 2 u) (WithLp.toLp 2 a) := by
  symm
  simpa using (Matrix.isLeastSquaresSol_iff_normal_mulVec
    (A := lopodLiftMatrix I m q Γhat)
    (b := WithLp.toLp 2 u) (x := WithLp.toLp 2 a))

end LOPODMatrix

end Papers.arxiv_2409_08793
