module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Yannick De
   Bruijn, Ping Liu, Clemens Thalhammer, "Spectra and pseudo-spectra of tridiagonal $k$-Toeplitz
   matrices and the topological origin of the non-Hermitian skin effect", arXiv:2401.12626 (v1),
   https://arxiv.org/abs/2401.12626. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12626.Defs
public import Papers.arxiv_2401_12626.Determinant
public import Papers.arxiv_2401_12626.Pseudospectra
public import Papers.arxiv_2401_12626.PseudospectraDecay

import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Reversal Symmetry, Repaired Theorem 3.2, and Boundary Separation for Matrix Pseudospectra

Completes Section 3 (`Pseudo_spectra.tex`, Definition 3.1 boundary remark and repaired Theorem 3.2)
of Ammari--Barandun--De Bruijn--Liu--Thalhammer (`arXiv:2401.12626v1`):

- **Index-reversal symmetry**: `revPhaseEquiv`, `revEdgeEquiv`, `revUnitaryMatrix`,
  `revUnitaryMatrix_conj_tridiagToeplitzMatrix`, `det_tridiagSymbol_revShift`, and
  `mem_omegaLower_iff_mem_omegaUpper_revShift`, reducing `Ω_r` to `Ω^{1/r}` for all `N ≥ 1` and
  all `k`-periodic residue classes `s : Fin k`.
- **Uniform `Ω_r` decay & region disjointness**: `disjoint_omegaLower_omegaUpper` and
  `omegaLower_uniform_decay`.
- **Repaired Theorem 3.2 (`thm_exponential_decay_tridiag_k_matrices`,
  `thm_exponential_decay_tridiag_k_matrices_pseudoeigenvector`)**: proves `(3.3)-(3.5)` for all
  `N ≥ 1`, `k ≥ 1`, `0 < r < 1`, and `ρ > r` (with `σ(A_N)` in place of `σ(T(f))`, both
  `closedPseudospectrum` and `Matrix.pseudospectrum` inclusions, explicit `IsPseudoeigenvector`
  witnesses, and `N`-uniform constants).
- **Definition 3.1 boundary distinction (`pseudospectrum_ssubset_closedPseudospectrum`)**: proves
  that the open pseudospectrum `(ii)` (`< ε`) is strictly smaller than the closed pseudospectrum
  `(i)`/`(iii)` (`≤ ε`) for every matrix of dimension `N ≥ 1` and every `ε > 0`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Pointwise

namespace Papers.arxiv_2401_12626

/-! ### 1. $k$-Phase Index Reversal Symmetry and Winding Correspondence -/

private lemma intModFin_sub_intModFin {k : ℕ} (hk : 0 < k) (x y : ℤ) :
    intModFin hk (x - (intModFin hk y).1) = intModFin hk (x - y) := by
  apply Fin.ext
  simp only [val_intModFin]
  have hkZ : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk
  have hy0 : 0 ≤ y % (k : ℤ) := Int.emod_nonneg y hkZ.ne'
  have hcast : ((y % (k : ℤ)).toNat : ℤ) = y % (k : ℤ) := Int.toNat_of_nonneg hy0
  change ((x - (((y % (k : ℤ)).toNat : ℤ))) % (k : ℤ)).toNat = ((x - y) % (k : ℤ)).toNat
  rw [hcast]
  congr 1
  rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]

private lemma intModFin_coe_fin {k : ℕ} (hk : 0 < k) (r : Fin k) :
    intModFin hk (r.1 : ℤ) = r := by
  simpa using (intModFin_natCast hk r.1).trans (Fin.ext (Nat.mod_eq_of_lt r.isLt))

/-- Involutive index-reversal equivalence `r ↦ (s - r) mod k` on `Fin k`. -/
def revPhaseEquiv {k : ℕ} (hk : 0 < k) (s : Fin k) : Fin k ≃ Fin k where
  toFun r := intModFin hk ((s.1 : ℤ) - (r.1 : ℤ))
  invFun r := intModFin hk ((s.1 : ℤ) - (r.1 : ℤ))
  left_inv r := by
    dsimp only
    rw [intModFin_sub_intModFin hk (s.1 : ℤ) ((s.1 : ℤ) - (r.1 : ℤ)), sub_sub_cancel]
    exact intModFin_coe_fin hk r
  right_inv r := by
    dsimp only
    rw [intModFin_sub_intModFin hk (s.1 : ℤ) ((s.1 : ℤ) - (r.1 : ℤ)), sub_sub_cancel]
    exact intModFin_coe_fin hk r

@[simp] theorem revPhaseEquiv_apply {k : ℕ} (hk : 0 < k) (s r : Fin k) :
    revPhaseEquiv hk s r = intModFin hk ((s.1 : ℤ) - (r.1 : ℤ)) := (rfl)

/-- Involutive edge-index reversal equivalence `r ↦ (s - 1 - r) mod k` on `Fin k`. -/
def revEdgeEquiv {k : ℕ} (hk : 0 < k) (s : Fin k) : Fin k ≃ Fin k :=
  revPhaseEquiv hk (intModFin hk ((s.1 : ℤ) - 1))

@[simp] theorem revEdgeEquiv_apply {k : ℕ} (hk : 0 < k) (s r : Fin k) :
    revEdgeEquiv hk s r = intModFin hk ((s.1 : ℤ) - 1 - (r.1 : ℤ)) := by
  change intModFin hk (((intModFin hk ((s.1 : ℤ) - 1)).1 : ℤ) - (r.1 : ℤ)) =
    intModFin hk ((s.1 : ℤ) - 1 - (r.1 : ℤ))
  apply Fin.ext
  simp only [val_intModFin]
  have hkZ : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk
  have h0 : 0 ≤ ((s.1 : ℤ) - 1) % (k : ℤ) := Int.emod_nonneg _ hkZ.ne'
  change ((((((s.1 : ℤ) - 1) % (k : ℤ)).toNat : ℤ) - (r.1 : ℤ)) % (k : ℤ)).toNat =
    (((s.1 : ℤ) - 1 - (r.1 : ℤ)) % (k : ℤ)).toNat
  rw [Int.toNat_of_nonneg h0]
  congr 1
  rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]

private lemma revPhaseEquiv_val {k : ℕ} (hk : 0 < k) (s r : Fin k) :
    (revPhaseEquiv hk s r).1 = if r.1 ≤ s.1 then s.1 - r.1 else s.1 + k - r.1 := by
  rw [revPhaseEquiv_apply, val_intModFin]
  change (((s.1 : ℤ) - (r.1 : ℤ)) % (k : ℤ)).toNat = _
  have hsk := s.isLt
  have hrk := r.isLt
  by_cases h : r.1 ≤ s.1
  · have hmod : ((s.1 : ℤ) - (r.1 : ℤ)) % (k : ℤ) = ((s.1 - r.1 : ℕ) : ℤ) := by
      rw [show (s.1 : ℤ) - (r.1 : ℤ) = ((s.1 - r.1 : ℕ) : ℤ) by omega]
      exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr (by omega))
    simp only [h, ↓reduceIte, hmod, Int.toNat_natCast]
  · have hmod : ((s.1 : ℤ) - (r.1 : ℤ)) % (k : ℤ) = ((s.1 + k - r.1 : ℕ) : ℤ) := by
      have heq : (s.1 : ℤ) - (r.1 : ℤ) = ((s.1 + k - r.1 : ℕ) : ℤ) + (-1 : ℤ) * (k : ℤ) := by
        omega
      rw [heq, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr (by omega))
    simp only [h, ↓reduceIte, hmod, Int.toNat_natCast]

private lemma revEdgeEquiv_eq_revPhaseEquiv_succ {k : ℕ} (hk : 0 < k) (s r : Fin k) :
    revEdgeEquiv hk s r = revPhaseEquiv hk s ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩ := by
  rw [revEdgeEquiv_apply, revPhaseEquiv_apply]
  apply Fin.ext
  simp only [val_intModFin]
  congr 1
  change ((s.1 : ℤ) - 1 - (r.1 : ℤ)) % (k : ℤ) =
    ((s.1 : ℤ) - (((r.1 + 1) % k : ℕ) : ℤ)) % (k : ℤ)
  rw [Int.sub_emod (s.1 : ℤ) (((r.1 + 1) % k : ℕ) : ℤ),
    show (((r.1 + 1) % k : ℕ) : ℤ) = (((r.1 + 1 : ℕ) : ℤ) % (k : ℤ)) by
      rw [← Int.natCast_emod],
    Int.emod_emod, ← Int.sub_emod]
  congr 1
  omega

/-- The `N × N` unitary index-reversal permutation matrix `J_N` (`(J_N)_{i, j} = δ_{i, rev j}`). -/
def revUnitaryMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ if i = Fin.rev j then 1 else 0

@[simp] theorem revUnitaryMatrix_apply (N : ℕ) (i j : Fin N) :
    revUnitaryMatrix N i j = if i = Fin.rev j then 1 else 0 := (rfl)

/-- `revUnitaryMatrix N` is Hermitian (`J_Nᴴ = J_N`). -/
theorem revUnitaryMatrix_conjTranspose (N : ℕ) :
    (revUnitaryMatrix N)ᴴ = revUnitaryMatrix N := by
  ext i j
  simp only [Matrix.conjTranspose_apply, revUnitaryMatrix_apply]
  have hij : j = Fin.rev i ↔ i = Fin.rev j :=
    ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
  by_cases h1 : j = Fin.rev i
  · have h2 : i = Fin.rev j := hij.mp h1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
    exact star_one (R := ℂ)
  · have h2 : i ≠ Fin.rev j := fun h ↦ h1 (hij.mpr h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
    exact star_zero (R := ℂ)

/-- `revUnitaryMatrix N` is an involution (`J_N * J_N = 1`). -/
theorem revUnitaryMatrix_mul_self (N : ℕ) :
    revUnitaryMatrix N * revUnitaryMatrix N = 1 := by
  ext i j
  simp only [Matrix.mul_apply, revUnitaryMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.rev i)]
  · simp only [Fin.rev_rev, ↓reduceIte, one_mul]
    have hij : Fin.rev i = Fin.rev j ↔ i = j := Fin.rev_injective.eq_iff
    by_cases h : i = j <;> simp only [h, hij, ↓reduceIte]
  · intro m _ hm
    have hne : i ≠ Fin.rev m := fun h ↦ hm (by rw [h, Fin.rev_rev])
    simp only [hne, ↓reduceIte, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `revUnitaryMatrix N` lies in `Matrix.unitaryGroup (Fin N) ℂ`. -/
theorem revUnitaryMatrix_mem_unitaryGroup (N : ℕ) :
    revUnitaryMatrix N ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, revUnitaryMatrix_conjTranspose]
  exact revUnitaryMatrix_mul_self N

/-- Action of `revUnitaryMatrix N` reverses coordinates: `(J_N *ᵥ w) i = w (Fin.rev i)`. -/
@[simp] theorem revUnitaryMatrix_mulVec {N : ℕ} (w : Fin N → ℂ) (i : Fin N) :
    (revUnitaryMatrix N *ᵥ w) i = w (Fin.rev i) := by
  simp only [Matrix.mulVec, dotProduct, revUnitaryMatrix_apply]
  rw [Finset.sum_eq_single (Fin.rev i)]
  · simp
  · intro j _ hj
    have hne : i ≠ Fin.rev j := fun h ↦ hj (by rw [h, Fin.rev_rev])
    simp only [hne, ↓reduceIte, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Unitary conjugation by `revUnitaryMatrix N` maps `tridiagToeplitzMatrix hk a b c N` (for
`1 ≤ N`) to `tridiagToeplitzMatrix hk a' b' c' N` with `s = ⟨(N - 1) % k, _⟩`-reversed
coefficients. -/
theorem revUnitaryMatrix_conj_tridiagToeplitzMatrix {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    {N : ℕ} (hN : 1 ≤ N) :
    let s : Fin k := ⟨(N - 1) % k, Nat.mod_lt _ hk⟩
    let a' : Fin k → ℂ := fun r ↦ a (revPhaseEquiv hk s r)
    let b' : Fin k → ℂ := fun r ↦ c (revEdgeEquiv hk s r)
    let c' : Fin k → ℂ := fun r ↦ b (revEdgeEquiv hk s r)
    revUnitaryMatrix N * tridiagToeplitzMatrix hk a b c N * (revUnitaryMatrix N)ᴴ =
      tridiagToeplitzMatrix hk a' b' c' N := by
  intro s a' b' c'
  ext i j
  have hconj : (revUnitaryMatrix N * tridiagToeplitzMatrix hk a b c N *
      (revUnitaryMatrix N)ᴴ) i j =
      tridiagToeplitzMatrix hk a b c N (Fin.rev i) (Fin.rev j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev j)]
    · rw [revUnitaryMatrix_conjTranspose, revUnitaryMatrix_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one,
        Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
      · rw [revUnitaryMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.rev_rev i).symm h),
          one_mul]
      · intro l _ hl
        rw [revUnitaryMatrix_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd (by rw [h, Fin.rev_rev]) hl), zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro l _ hl
      rw [revUnitaryMatrix_conjTranspose, revUnitaryMatrix_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hl), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hconj, tridiagToeplitzMatrix_apply, tridiagToeplitzMatrix_apply]
  have hiN : i.1 < N := i.isLt
  have hjN : j.1 < N := j.isLt
  have hrev_i : (Fin.rev i).1 = N - 1 - i.1 := by rw [Fin.val_rev]; omega
  have hrev_j : (Fin.rev j).1 = N - 1 - j.1 := by rw [Fin.val_rev]; omega
  have hmod_phase (x : ℕ) (hx : x < N) :
      (⟨(N - 1 - x) % k, Nat.mod_lt _ hk⟩ : Fin k) =
        revPhaseEquiv hk s ⟨x % k, Nat.mod_lt _ hk⟩ := by
    rw [revPhaseEquiv_apply]
    apply Fin.ext
    simp only [val_intModFin]
    have hkZ : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk
    apply Nat.cast_injective (R := ℤ)
    change (((N - 1 - x) % k : ℕ) : ℤ) =
      ((((((N - 1) % k : ℕ) : ℤ) - ((x % k : ℕ) : ℤ)) % (k : ℤ)).toNat : ℤ)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hkZ.ne'), Int.natCast_emod,
      Int.natCast_emod (N - 1) k, Int.natCast_emod x k, ← Int.sub_emod]
    congr 1
    omega
  have hmod_edge (x : ℕ) (hx : x + 1 < N) :
      (⟨(N - 1 - (x + 1)) % k, Nat.mod_lt _ hk⟩ : Fin k) =
        revEdgeEquiv hk s ⟨x % k, Nat.mod_lt _ hk⟩ := by
    rw [revEdgeEquiv_apply]
    apply Fin.ext
    simp only [val_intModFin]
    have hkZ : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk
    apply Nat.cast_injective (R := ℤ)
    change (((N - 1 - (x + 1)) % k : ℕ) : ℤ) =
      (((((((N - 1) % k : ℕ) : ℤ) - 1) - ((x % k : ℕ) : ℤ)) % (k : ℤ)).toNat : ℤ)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hkZ.ne'), Int.natCast_emod,
      Int.natCast_emod (N - 1) k, Int.natCast_emod x k,
      Int.sub_emod _ ((x : ℤ) % (k : ℤ)),
      Int.sub_emod (((N - 1 : ℕ) : ℤ) % (k : ℤ)) 1]
    simp only [Int.emod_emod]
    rw [← Int.sub_emod (((N - 1 : ℕ) : ℤ)) 1, ← Int.sub_emod]
    congr 1
    omega
  rw [hrev_i, hrev_j, tridiagCoeff_def, tridiagCoeff_def]
  by_cases hij : i.1 = j.1
  · simp only [hij, ↓reduceIte, a']
    exact congrArg a (hmod_phase j.1 hjN)
  · by_cases h1 : i.1 + 1 = j.1
    · have hrev_ne : N - 1 - i.1 ≠ N - 1 - j.1 := by omega
      have h1' : (N - 1 - j.1) + 1 = N - 1 - i.1 := by omega
      have h2' : ¬ (N - 1 - i.1) + 1 = N - 1 - j.1 := by omega
      have hrev_j' : N - 1 - j.1 = N - 1 - (i.1 + 1) := by omega
      simp only [hij, ↓reduceIte, h1, hrev_ne, h2', h1', b']
      rw [hrev_j']
      exact congrArg c (hmod_edge i.1 (by omega))
    · by_cases h2 : j.1 + 1 = i.1
      · have hrev_ne : N - 1 - i.1 ≠ N - 1 - j.1 := by omega
        have h1' : (N - 1 - i.1) + 1 = N - 1 - j.1 := by omega
        have hrev_i' : N - 1 - i.1 = N - 1 - (j.1 + 1) := by omega
        simp only [hij, ↓reduceIte, h1, h2, hrev_ne, h1', c']
        rw [hrev_i']
        exact congrArg b (hmod_edge j.1 (by omega))
      · have hrev_ne : N - 1 - i.1 ≠ N - 1 - j.1 := by omega
        have h1' : ¬ (N - 1 - i.1) + 1 = N - 1 - j.1 := by omega
        have h2' : ¬ (N - 1 - j.1) + 1 = N - 1 - i.1 := by omega
        simp only [hij, ↓reduceIte, h1, h2, hrev_ne, h1', h2']

private def nextFin {k : ℕ} (hk : 0 < k) (r : Fin k) : Fin k :=
  ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩

private lemma nextFin_injective {k : ℕ} (hk : 0 < k) : Function.Injective (nextFin hk) := by
  intro i j hij
  apply Fin.ext
  have hv := congrArg Fin.val hij
  change (i.1 + 1) % k = (j.1 + 1) % k at hv
  have hi := i.isLt
  have hj := j.isLt
  by_cases hi1 : i.1 + 1 < k <;> by_cases hj1 : j.1 + 1 < k
  · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hv; omega
  · have hj_last : j.1 = k - 1 := by omega
    rw [Nat.mod_eq_of_lt hi1, hj_last, Nat.sub_add_cancel hk, Nat.mod_self] at hv
    omega
  · have hi_last : i.1 = k - 1 := by omega
    rw [hi_last, Nat.sub_add_cancel hk, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hv
    omega
  · omega

private lemma tridiagSymbol_apply_of_two_le_nextFin {k : ℕ} (hk2 : 2 ≤ k) (a b c : Fin k → ℂ)
    (w : ℂ) (i j : Fin k) :
    tridiagSymbol (by omega : 0 < k) a b c w i j =
      (if i = j then a i else 0) +
      (if j = nextFin (by omega) i then (if i.1 = k - 1 then w⁻¹ else 1) * b i else 0) +
      (if i = nextFin (by omega) j then (if j.1 = k - 1 then w else 1) * c j else 0) := by
  have hk0 : 0 < k := by omega
  have hb_eq : (if i.1 + 1 = j.1 then b i else 0) +
      (if i.1 = k - 1 ∧ j.1 = 0 then w⁻¹ * b ⟨k - 1, by omega⟩ else 0) =
      if j = nextFin hk0 i then (if i.1 = k - 1 then w⁻¹ else 1) * b i else 0 := by
    by_cases hij : j = nextFin hk0 i
    · have hjval : j.1 = (i.1 + 1) % k := congrArg Fin.val hij
      by_cases hilast : i.1 = k - 1
      · have hj0 : j.1 = 0 := by rw [hjval, hilast, Nat.sub_add_cancel hk0, Nat.mod_self]
        have hi_eq : (⟨k - 1, by omega⟩ : Fin k) = i := Fin.ext hilast.symm
        rw [hij] at hj0; rw [hij]
        simp [hilast, hj0, hi_eq]
      · have hilt : i.1 + 1 < k := by have := i.isLt; omega
        have h1 : i.1 + 1 = j.1 := by rw [hjval, Nat.mod_eq_of_lt hilt]
        simp [hij, hilast, h1]
    · have hne_val : j.1 ≠ (i.1 + 1) % k := fun h ↦ hij (Fin.ext h)
      have h1 : i.1 + 1 ≠ j.1 := fun h ↦ hne_val (by rw [h, Nat.mod_eq_of_lt j.isLt])
      have h2 : ¬ (i.1 = k - 1 ∧ j.1 = 0) := fun ⟨ha, hb⟩ ↦
        hne_val (by rw [ha, hb, Nat.sub_add_cancel hk0, Nat.mod_self])
      simp [hij, h1, h2]
  have hc_eq : (if j.1 + 1 = i.1 then c j else 0) +
      (if i.1 = 0 ∧ j.1 = k - 1 then w * c ⟨k - 1, by omega⟩ else 0) =
      if i = nextFin hk0 j then (if j.1 = k - 1 then w else 1) * c j else 0 := by
    by_cases hij : i = nextFin hk0 j
    · have hival : i.1 = (j.1 + 1) % k := congrArg Fin.val hij
      by_cases hjlast : j.1 = k - 1
      · have hi0 : i.1 = 0 := by rw [hival, hjlast, Nat.sub_add_cancel hk0, Nat.mod_self]
        have hj_eq : (⟨k - 1, by omega⟩ : Fin k) = j := Fin.ext hjlast.symm
        rw [hij] at hi0; rw [hij]
        simp [hjlast, hi0, hj_eq]
      · have hjlt : j.1 + 1 < k := by have := j.isLt; omega
        have h2 : j.1 + 1 = i.1 := by rw [hival, Nat.mod_eq_of_lt hjlt]
        simp [hij, hjlast, h2]
    · have hne_val : i.1 ≠ (j.1 + 1) % k := fun h ↦ hij (Fin.ext h)
      have h2 : j.1 + 1 ≠ i.1 := fun h ↦ hne_val (by rw [h, Nat.mod_eq_of_lt i.isLt])
      have h3 : ¬ (i.1 = 0 ∧ j.1 = k - 1) := fun ⟨ha, hb⟩ ↦
        hne_val (by rw [ha, hb, Nat.sub_add_cancel hk0, Nat.mod_self])
      simp [hij, h2, h3]
  have hsplit_ite :
      (if i.1 = j.1 then a i else if i.1 + 1 = j.1 then b i else
        if j.1 + 1 = i.1 then c j else 0) =
        (if i = j then a i else 0) + (if i.1 + 1 = j.1 then b i else 0) +
          (if j.1 + 1 = i.1 then c j else 0) := by
    by_cases h0 : i = j
    · subst h0; simp
    · have h0v : i.1 ≠ j.1 := fun h ↦ h0 (Fin.ext h)
      by_cases h1 : i.1 + 1 = j.1
      · have h2 : j.1 + 1 ≠ i.1 := by omega
        simp [h0, h0v, h1, h2]
      · simp [h0, h0v, h1]
  calc tridiagSymbol hk0 a b c w i j
      = (if i = j then a i else 0) +
          ((if i.1 + 1 = j.1 then b i else 0) +
            (if i.1 = k - 1 ∧ j.1 = 0 then w⁻¹ * b ⟨k - 1, by omega⟩ else 0)) +
          ((if j.1 + 1 = i.1 then c j else 0) +
            (if i.1 = 0 ∧ j.1 = k - 1 then w * c ⟨k - 1, by omega⟩ else 0)) := by
          rw [tridiagSymbol_apply_of_two_le hk2 a b c w i j, hsplit_ite]
          ring
    _ = (if i = j then a i else 0) +
          (if j = nextFin hk0 i then (if i.1 = k - 1 then w⁻¹ else 1) * b i else 0) +
          (if i = nextFin hk0 j then (if j.1 = k - 1 then w else 1) * c j else 0) := by
          rw [hb_eq, hc_eq]

private lemma nextFin_revPhaseEquiv_nextFin {k : ℕ} (hk : 0 < k) (s r : Fin k) :
    nextFin hk (revPhaseEquiv hk s (nextFin hk r)) = revPhaseEquiv hk s r := by
  apply Fin.ext
  have hkZ : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk
  apply Nat.cast_injective (R := ℤ)
  simp only [nextFin, revPhaseEquiv_apply, val_intModFin]
  change ((((((s.1 : ℤ) - (((r.1 + 1) % k : ℕ) : ℤ)) % (k : ℤ)).toNat + 1 : ℕ) % k : ℕ) : ℤ) =
    ((((s.1 : ℤ) - (r.1 : ℤ)) % (k : ℤ)).toNat : ℤ)
  rw [Int.natCast_emod, Int.natCast_emod (r.1 + 1) k, Nat.cast_add, Nat.cast_one,
    Int.toNat_of_nonneg (Int.emod_nonneg _ hkZ.ne'),
    Int.toNat_of_nonneg (Int.emod_nonneg _ hkZ.ne'),
    Int.add_emod, Int.sub_emod (s.1 : ℤ) (((r.1 + 1 : ℕ) : ℤ) % (k : ℤ))]
  simp only [Int.emod_emod]
  rw [← Int.sub_emod (s.1 : ℤ) ((r.1 + 1 : ℕ) : ℤ), ← Int.add_emod]
  congr 1
  push_cast
  ring

private lemma revPhaseEquiv_eq_nextFin_iff {k : ℕ} (hk : 0 < k) (s i j : Fin k) :
    revPhaseEquiv hk s j = nextFin hk (revPhaseEquiv hk s i) ↔ i = nextFin hk j := by
  constructor
  · intro h
    rw [← nextFin_revPhaseEquiv_nextFin hk s j] at h
    exact ((revPhaseEquiv hk s).injective (nextFin_injective hk h)).symm
  · intro h
    subst h
    exact (nextFin_revPhaseEquiv_nextFin hk s j).symm

/-- Determinant invariance of `tridiagSymbol` under `k`-phase index reversal and `z ↦ z⁻¹`. -/
theorem det_tridiagSymbol_revShift {k : ℕ} (hk : 0 < k) (s : Fin k) (a b c : Fin k → ℂ)
    (μ z : ℂ) (hz : z ≠ 0) :
    let a' : Fin k → ℂ := fun r ↦ a (revPhaseEquiv hk s r)
    let b' : Fin k → ℂ := fun r ↦ c (revEdgeEquiv hk s r)
    let c' : Fin k → ℂ := fun r ↦ b (revEdgeEquiv hk s r)
    (tridiagSymbol hk a' b' c' z⁻¹ - μ • 1).det = (tridiagSymbol hk a b c z - μ • 1).det := by
  intro a' b' c'
  let σ : Fin k ≃ Fin k := revPhaseEquiv hk s
  let d : Fin k → ℂ := fun i ↦ if i.1 ≤ s.1 then 1 else z
  let dinv : Fin k → ℂ := fun i ↦ if i.1 ≤ s.1 then 1 else z⁻¹
  let Q : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal d
  let Qinv : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal dinv
  have hd_mul (i : Fin k) : d i * dinv i = 1 := by
    dsimp only [d, dinv]; split_ifs <;> [exact mul_one 1; exact mul_inv_cancel₀ hz]
  have hQQinv : Q * Qinv = 1 := by
    ext i j
    simp only [Q, Qinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply,
      hd_mul]
  have hM_conj :
      Q * ((tridiagSymbol hk a b c z - μ • 1).submatrix σ σ) * Qinv =
        tridiagSymbol hk a' b' c' z⁻¹ - μ • 1 := by
    ext i j
    have hlhs : (Q * ((tridiagSymbol hk a b c z - μ • 1).submatrix σ σ) * Qinv) i j =
        d i * (tridiagSymbol hk a b c z (σ i) (σ j) -
          (if i = j then μ else 0)) * dinv j := by
      simp only [Q, Qinv, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.submatrix_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, mul_one]
      · have hne : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
        simp only [hij, hne, ↓reduceIte, mul_zero, sub_zero]
    rw [hlhs]
    have hdiag_term : d i * (if i = j then μ else 0) * dinv j =
        (μ • (1 : Matrix (Fin k) (Fin k) ℂ)) i j := by
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          mul_one]; rw [mul_right_comm, hd_mul i, one_mul]
      · simp only [hij, ↓reduceIte, mul_zero, zero_mul, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
    rw [mul_sub, sub_mul, hdiag_term, Matrix.sub_apply]
    congr 1
    by_cases hk1 : k = 1
    · subst hk1
      have hs0 : s = 0 := Fin.ext (Fin.val_eq_zero s)
      have hi0 : i = 0 := Fin.ext (Fin.val_eq_zero i)
      have hj0 : j = 0 := Fin.ext (Fin.val_eq_zero j)
      subst hs0; subst hi0; subst hj0
      have hσ0 : revPhaseEquiv hk 0 0 = 0 := Fin.ext (Fin.val_eq_zero _)
      have hτ0 : revEdgeEquiv hk 0 0 = 0 := Fin.ext (Fin.val_eq_zero _)
      have hσ0' : σ 0 = 0 := hσ0
      rw [hσ0', tridiagSymbol_one_apply, tridiagSymbol_one_apply]
      simp only [a', b', c', hσ0, hτ0, d, dinv, Fin.val_zero, le_rfl, ↓reduceIte, one_mul,
        mul_one, inv_inv]
      ring
    · have hk2 : 2 ≤ k := by omega
      rw [tridiagSymbol_apply_of_two_le_nextFin hk2 a b c z (σ i) (σ j),
        tridiagSymbol_apply_of_two_le_nextFin hk2 a' b' c' z⁻¹ i j]
      have hσ_eq : (σ i = σ j ↔ i = j) := σ.injective.eq_iff
      have hσ_next_j : (σ j = nextFin hk (σ i) ↔ i = nextFin hk j) :=
        revPhaseEquiv_eq_nextFin_iff hk s i j
      have hσ_next_i : (σ i = nextFin hk (σ j) ↔ j = nextFin hk i) :=
        revPhaseEquiv_eq_nextFin_iff hk s j i
      have hb_factor (u : Fin k) :
          d (nextFin hk u) * (if (σ (nextFin hk u)).1 = k - 1 then z⁻¹ else 1) * dinv u =
            if u.1 = k - 1 then z⁻¹ else 1 := by
        have hval_next : (nextFin hk u).1 = (u.1 + 1) % k := rfl
        have hσ_next : (σ (nextFin hk u)).1 =
            if (u.1 + 1) % k ≤ s.1 then s.1 - (u.1 + 1) % k else s.1 + k - (u.1 + 1) % k :=
          revPhaseEquiv_val hk s (nextFin hk u)
        by_cases hu_last : u.1 = k - 1
        · have hnext0 : (nextFin hk u).1 = 0 := by
            rw [hval_next, hu_last, Nat.sub_add_cancel hk, Nat.mod_self]
          have hσ0 : (σ (nextFin hk u)).1 = s.1 := by
            rw [hσ_next, hu_last, Nat.sub_add_cancel hk, Nat.mod_self]
            simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
          have hd_next : d (nextFin hk u) = 1 := by simp only [d, hnext0, Nat.zero_le, ↓reduceIte]
          by_cases hslast : s.1 = k - 1
          · have hle : u.1 ≤ s.1 := by omega
            have hd_u : dinv u = 1 := by simp only [dinv, hle, ↓reduceIte]
            rw [hd_next, hσ0, hslast, hd_u]
            simp [hu_last]
          · have hnotle : ¬ u.1 ≤ s.1 := by have := s.isLt; omega
            have hd_u : dinv u = z⁻¹ := by simp only [dinv, hnotle, ↓reduceIte]
            rw [hd_next, hσ0, hd_u]
            simp [hslast, hu_last]
        · have hult : u.1 + 1 < k := by have := u.isLt; omega
          have hnext_eq : (nextFin hk u).1 = u.1 + 1 := by rw [hval_next, Nat.mod_eq_of_lt hult]
          by_cases hus : u.1 = s.1
          · have hnotle : ¬ (nextFin hk u).1 ≤ s.1 := by omega
            have hσk : (σ (nextFin hk u)).1 = k - 1 := by
              rw [hσ_next, Nat.mod_eq_of_lt hult]
              simp only [show ¬ u.1 + 1 ≤ s.1 by omega, ↓reduceIte]; omega
            have hd_next : d (nextFin hk u) = z := by simp only [d, hnotle, ↓reduceIte]
            have hd_u : dinv u = 1 := by simp only [dinv, hus, le_rfl, ↓reduceIte]
            rw [hd_next, hσk, hd_u]
            simp [mul_inv_cancel₀ hz, hu_last]
          · by_cases hlt_s : u.1 < s.1
            · have hle1 : u.1 ≤ s.1 := hlt_s.le
              have hle2 : (nextFin hk u).1 ≤ s.1 := by omega
              have hσnot : (σ (nextFin hk u)).1 ≠ k - 1 := by
                rw [hσ_next, Nat.mod_eq_of_lt hult]
                simp only [show u.1 + 1 ≤ s.1 by omega, ↓reduceIte]; have := s.isLt; omega
              have hd_next : d (nextFin hk u) = 1 := by simp only [d, hle2, ↓reduceIte]
              have hd_u : dinv u = 1 := by simp only [dinv, hle1, ↓reduceIte]
              rw [hd_next, hd_u]
              simp [hσnot, hu_last]
            · have hgt_s : s.1 < u.1 := by omega
              have hnotle1 : ¬ u.1 ≤ s.1 := by omega
              have hnotle2 : ¬ (nextFin hk u).1 ≤ s.1 := by omega
              have hσnot : (σ (nextFin hk u)).1 ≠ k - 1 := by
                rw [hσ_next, Nat.mod_eq_of_lt hult]
                simp only [show ¬ u.1 + 1 ≤ s.1 by omega, ↓reduceIte]; omega
              have hd_next : d (nextFin hk u) = z := by simp only [d, hnotle2, ↓reduceIte]
              have hd_u : dinv u = z⁻¹ := by simp only [dinv, hnotle1, ↓reduceIte]
              rw [hd_next, hd_u]
              simp [hσnot, mul_inv_cancel₀ hz, hu_last]
      have hc_factor (u : Fin k) :
          d u * (if (σ (nextFin hk u)).1 = k - 1 then z else 1) * dinv (nextFin hk u) =
            if u.1 = k - 1 then (z⁻¹)⁻¹ else 1 := by
        have hmul_eq :
            (d u * (if (σ (nextFin hk u)).1 = k - 1 then z else 1) * dinv (nextFin hk u)) *
              (d (nextFin hk u) * (if (σ (nextFin hk u)).1 = k - 1 then z⁻¹ else 1) * dinv u) =
            1 := by
          have h1 : (d u * dinv u) = 1 := hd_mul u
          have h2 : (d (nextFin hk u) * dinv (nextFin hk u)) = 1 := hd_mul (nextFin hk u)
          have h3 : (if (σ (nextFin hk u)).1 = k - 1 then z else 1) *
              (if (σ (nextFin hk u)).1 = k - 1 then z⁻¹ else 1) = 1 := by
            split_ifs <;> [exact mul_inv_cancel₀ hz; exact mul_one 1]
          calc (d u * (if (σ (nextFin hk u)).1 = k - 1 then z else 1) * dinv (nextFin hk u)) *
                (d (nextFin hk u) * (if (σ (nextFin hk u)).1 = k - 1 then z⁻¹ else 1) * dinv u)
              = (d u * dinv u) * (d (nextFin hk u) * dinv (nextFin hk u)) *
                  ((if (σ (nextFin hk u)).1 = k - 1 then z else 1) *
                    (if (σ (nextFin hk u)).1 = k - 1 then z⁻¹ else 1)) := by ring
            _ = 1 := by rw [h1, h2, h3, mul_one, mul_one]
        rw [hb_factor u] at hmul_eq
        have hinv := eq_inv_of_mul_eq_one_left hmul_eq
        rw [hinv]
        split_ifs <;> simp
      have hterm1 : d i * (if σ i = σ j then a (σ i) else 0) * dinv j =
          if i = j then a' i else 0 := by
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, a']; rw [mul_right_comm, hd_mul i, one_mul]
        · simp only [hij, hσ_eq.not.mpr hij, ↓reduceIte, mul_zero, zero_mul]
      have hterm2 : d i * (if σ j = nextFin hk (σ i) then
            (if (σ i).1 = k - 1 then z⁻¹ else 1) * b (σ i) else 0) * dinv j =
          if i = nextFin hk j then (if j.1 = k - 1 then z⁻¹ else 1) * c' j else 0 := by
        by_cases hij : i = nextFin hk j
        · have hij' : σ j = nextFin hk (σ i) := hσ_next_j.mpr hij
          have hc_eq : b (σ i) = c' j := by
            rw [hij]
            exact congrArg b (by rw [revEdgeEquiv_eq_revPhaseEquiv_succ]; rfl)
          rw [show (if σ j = nextFin hk (σ i) then
                (if (σ i).1 = k - 1 then z⁻¹ else 1) * b (σ i) else 0) =
              (if (σ i).1 = k - 1 then z⁻¹ else 1) * b (σ i) from by simp [hij'],
            show (if i = nextFin hk j then (if j.1 = k - 1 then z⁻¹ else 1) * c' j else 0) =
              (if j.1 = k - 1 then z⁻¹ else 1) * c' j from by simp [hij],
            hc_eq, hij]
          calc d (nextFin hk j) * ((if (σ (nextFin hk j)).1 = k - 1 then z⁻¹ else 1) * c' j) *
                dinv j
              = (d (nextFin hk j) * (if (σ (nextFin hk j)).1 = k - 1 then z⁻¹ else 1) * dinv j) *
                  c' j := by ring
            _ = (if j.1 = k - 1 then z⁻¹ else 1) * c' j := by rw [hb_factor j]
        · have hij' : ¬ σ j = nextFin hk (σ i) := fun h ↦ hij (hσ_next_j.mp h)
          simp only [hij', hij, ↓reduceIte, mul_zero, zero_mul]
      have hterm3 : d i * (if σ i = nextFin hk (σ j) then
            (if (σ j).1 = k - 1 then z else 1) * c (σ j) else 0) * dinv j =
          if j = nextFin hk i then (if i.1 = k - 1 then (z⁻¹)⁻¹ else 1) * b' i else 0 := by
        by_cases hij : j = nextFin hk i
        · have hij' : σ i = nextFin hk (σ j) := hσ_next_i.mpr hij
          have hb_eq : c (σ j) = b' i := by
            rw [hij]
            exact congrArg c (by rw [revEdgeEquiv_eq_revPhaseEquiv_succ]; rfl)
          rw [show (if σ i = nextFin hk (σ j) then
                (if (σ j).1 = k - 1 then z else 1) * c (σ j) else 0) =
              (if (σ j).1 = k - 1 then z else 1) * c (σ j) from by simp [hij'],
            show (if j = nextFin hk i then (if i.1 = k - 1 then (z⁻¹)⁻¹ else 1) * b' i else 0) =
              (if i.1 = k - 1 then (z⁻¹)⁻¹ else 1) * b' i from by simp [hij],
            hb_eq, hij]
          calc d i * ((if (σ (nextFin hk i)).1 = k - 1 then z else 1) * b' i) *
                dinv (nextFin hk i)
              = (d i * (if (σ (nextFin hk i)).1 = k - 1 then z else 1) * dinv (nextFin hk i)) *
                  b' i := by ring
            _ = (if i.1 = k - 1 then (z⁻¹)⁻¹ else 1) * b' i := by rw [hc_factor i]
        · have hij' : ¬ σ i = nextFin hk (σ j) := fun h ↦ hij (hσ_next_i.mp h)
          simp only [hij', hij, ↓reduceIte, mul_zero, zero_mul]
      rw [mul_add, mul_add, add_mul, add_mul, hterm1, hterm2, hterm3]
      ring
  rw [← hM_conj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hQQinv,
    Matrix.det_one, one_mul]
  exact Matrix.det_submatrix_equiv_self σ (tridiagSymbol hk a b c z - μ • 1)

/-- Winding equivalence under `k`-phase index reversal and `r ↦ r⁻¹`:
`μ ∈ Ω_r(a, b, c) ↔ μ ∈ Ω^{1/r}(a', b', c')`. -/
theorem mem_omegaLower_iff_mem_omegaUpper_revShift {k : ℕ} (hk : 0 < k) (s : Fin k)
    (a b c : Fin k → ℂ) {r : ℝ} (hr : 0 < r) (μ : ℂ) :
    let a' : Fin k → ℂ := fun q ↦ a (revPhaseEquiv hk s q)
    let b' : Fin k → ℂ := fun q ↦ c (revEdgeEquiv hk s q)
    let c' : Fin k → ℂ := fun q ↦ b (revEdgeEquiv hk s q)
    μ ∈ omegaLower hk a b c r ↔ μ ∈ omegaUpper hk a' b' c' r⁻¹ := by
  intro a' b' c'
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hinv_eq (t : UnitAddCircle) :
      ((r⁻¹ : ℝ) : ℂ) * fourier (T := 1) 1 t = ((r : ℂ) * fourier (T := 1) 1 (-t))⁻¹ := by
    have hmul : fourier (T := 1) 1 (-t) * fourier (T := 1) 1 t = 1 := by
      have h1 := TauCeti.fourier_neg_mul_fourier (T := 1) 1 t
      simpa [fourier_neg] using h1
    rw [mul_inv, Complex.ofReal_inv, inv_eq_of_mul_eq_one_right hmul]
  let φ : C(UnitAddCircle, ℂ) :=
    ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c r t - μ • 1).det,
      ((tridiagSymbolScaledCircle hk a b c r).continuous.sub continuous_const).matrix_det⟩
  let φ_neg : C(UnitAddCircle, ℂ) := ⟨fun t ↦ φ (-t), φ.continuous.comp continuous_neg⟩
  let φ' : C(UnitAddCircle, ℂ) :=
    ⟨fun t ↦ (tridiagSymbolScaledCircle hk a' b' c' r⁻¹ t - μ • 1).det,
      ((tridiagSymbolScaledCircle hk a' b' c' r⁻¹).continuous.sub continuous_const).matrix_det⟩
  have hdet_eq : ∀ t : UnitAddCircle, φ' t = φ (-t) := fun t ↦ by
    change (tridiagSymbolScaledCircle hk a' b' c' r⁻¹ t - μ • 1).det =
      (tridiagSymbolScaledCircle hk a b c r (-t) - μ • 1).det
    simp only [tridiagSymbolScaledCircle_apply, hinv_eq t]
    exact det_tridiagSymbol_revShift hk s a b c μ _
      (mul_ne_zero hrc (TauCeti.fourier_apply_ne_zero (T := 1) 1 (-t)))
  rw [mem_omegaLower_iff, mem_omegaUpper_iff]
  constructor
  · rintro ⟨h, hpos⟩
    have h' : ∀ t : UnitAddCircle, φ' t ≠ 0 := fun t ↦ by rw [hdet_eq t]; exact h (-t)
    refine ⟨h', ?_⟩
    rw [Toeplitz.unitCircleWinding_congr (ψ := φ_neg) h' (fun t ↦ h (-t)) hdet_eq,
      show Toeplitz.unitCircleWinding φ_neg (fun t ↦ h (-t)) = -Toeplitz.unitCircleWinding φ h from
        Toeplitz.unitCircleWinding_comp_neg h]
    exact neg_lt_zero.mpr hpos
  · rintro ⟨h', hneg⟩
    have h : ∀ t : UnitAddCircle, φ t ≠ 0 := fun t ↦ by
      have h0 : φ' (-t) ≠ 0 := h' (-t)
      rw [hdet_eq (-t), neg_neg] at h0
      exact h0
    refine ⟨h, ?_⟩
    have hw : -Toeplitz.unitCircleWinding φ h < 0 := by
      have hc : Toeplitz.unitCircleWinding φ' h' =
          Toeplitz.unitCircleWinding φ_neg (fun t ↦ h (-t)) :=
        Toeplitz.unitCircleWinding_congr (ψ := φ_neg) h' (fun t ↦ h (-t)) hdet_eq
      rwa [← Toeplitz.unitCircleWinding_comp_neg h, ← hc]
    exact neg_lt_zero.mp hw

/-! ### 2. Disjointness of `Ω_r` and `Ω^{1/r}` and Uniform Decay on `Ω_r` -/

/-- For `0 < r < 1` with `∏ b ≠ 0` and `∏ c ≠ 0`, `Ω_r` and `Ω^{1/r}` are disjoint. -/
theorem disjoint_omegaLower_omegaUpper {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hb : ∏ i : Fin k, b i ≠ 0) (hc : ∏ i : Fin k, c i ≠ 0) :
    Disjoint (omegaLower hk a b c r) (omegaUpper hk a b c r⁻¹) := by
  rw [Set.disjoint_left]
  intro μ hlow hupp
  obtain ⟨z₁, z₂, hz₁, _, hz₁_lt, _, hfac1⟩ :=
    exists_roots_norm_lt_of_mem_omegaLower hk a b c hr0 hb hc hlow
  obtain ⟨w₁, w₂, _, _, hw₁_gt, hw₂_gt, hfac2⟩ :=
    exists_roots_norm_gt_of_mem_omegaUpper hk a b c (inv_pos.mpr hr0) hb hc hupp
  have hc_ne : (-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hc
  have hq := hfac2 z₁ hz₁
  rw [hfac1 z₁ hz₁, sub_self, mul_zero, zero_mul, mul_assoc] at hq
  have hmul0 : (z₁ - w₁) * (z₁ - w₂) = 0 :=
    (mul_eq_zero.mp hq.symm).resolve_left (mul_ne_zero hc_ne (inv_ne_zero hz₁))
  have hr_inv : r < r⁻¹ := hr1.trans ((one_lt_inv₀ hr0).mpr hr1)
  rcases mul_eq_zero.mp hmul0 with h11 | h12
  · rw [sub_eq_zero.mp h11] at hz₁_lt; linarith
  · rw [sub_eq_zero.mp h12] at hz₁_lt; linarith

/-- Uniform pseudospectral residual and component-decay bounds on `Ω_r` (`0 < r < 1`) for all
dimensions `N ≥ 1`. -/
theorem omegaLower_uniform_decay {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (hb : ∏ i : Fin k, b i ≠ 0) (hc : ∏ i : Fin k, c i ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C₃ C₄ C₅ : ℝ, 0 < C₃ ∧ 0 < C₄ ∧ 0 < C₅ ∧
      ∀ N : ℕ, 1 ≤ N →
        let A := tridiagToeplitzMatrix hk a b c N
        let cN : ℕ := Nat.ceil ((N : ℝ) / (k : ℝ))
        ∀ μ ∈ omegaLower hk a b c r,
          ∃ v : EuclideanSpace ℂ (Fin N), v ≠ 0 ∧
            ‖(A - μ • (1 : Matrix (Fin N) (Fin N) ℂ)).toEuclideanLin v‖ / ‖v‖ ≤
              max C₃ ((cN : ℝ) * C₄) * r ^ (cN - 1) ∧
            (∃ i₀ : Fin N, (∀ i : Fin N, ‖v i‖ ≤ ‖v i₀‖) ∧ 0 < ‖v i₀‖ ∧
              ∀ j : ℕ, (hj1 : 1 ≤ j) → (hj : j ≤ N) →
                ‖v ⟨j - 1, by omega⟩‖ / ‖v i₀‖ ≤
                  C₅ * (cN : ℝ) * r ^ (Nat.ceil (((N : ℝ) - (j : ℝ)) / (k : ℝ)) - 1)) := by
  let aS (s : Fin k) : Fin k → ℂ := fun q ↦ a (revPhaseEquiv hk s q)
  let bS (s : Fin k) : Fin k → ℂ := fun q ↦ c (revEdgeEquiv hk s q)
  let cS (s : Fin k) : Fin k → ℂ := fun q ↦ b (revEdgeEquiv hk s q)
  have hbS (s : Fin k) : ∏ i : Fin k, bS s i ≠ 0 := by
    rw [show ∏ i : Fin k, bS s i = ∏ i : Fin k, c i from
      Fintype.prod_equiv (revEdgeEquiv hk s) _ c fun _ ↦ rfl]
    exact hc
  have hcS (s : Fin k) : ∏ i : Fin k, cS s i ≠ 0 := by
    rw [show ∏ i : Fin k, cS s i = ∏ i : Fin k, b i from
      Fintype.prod_equiv (revEdgeEquiv hk s) _ b fun _ ↦ rfl]
    exact hb
  have hper (s : Fin k) := omegaUpper_uniform_decay hk (aS s) (bS s) (cS s) (hbS s) (hcS s) hr0
  choose D3 D4 D5 hD3 hD4 hD5 hbd using hper
  let C₃ : ℝ := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ D3
  let C₄ : ℝ := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ D4
  let C₅ : ℝ := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ D5
  have hC₃ : 0 < C₃ := (hD3 ⟨0, hk⟩).trans_le (Finset.le_sup' D3 (Finset.mem_univ _))
  have hC₄ : 0 < C₄ := (hD4 ⟨0, hk⟩).trans_le (Finset.le_sup' D4 (Finset.mem_univ _))
  have hC₅ : 0 < C₅ := (hD5 ⟨0, hk⟩).trans_le (Finset.le_sup' D5 (Finset.mem_univ _))
  refine ⟨C₃, C₄, C₅, hC₃, hC₄, hC₅, fun N hN μ hμ ↦ ?_⟩
  let s : Fin k := ⟨(N - 1) % k, Nat.mod_lt _ hk⟩
  have hμ' : μ ∈ omegaUpper hk (aS s) (bS s) (cS s) r⁻¹ :=
    (mem_omegaLower_iff_mem_omegaUpper_revShift hk s a b c hr0 μ).mp hμ
  obtain ⟨w, hw_ne, hw_res, i₀', hi₀'_max, hi₀'_pos, hw_dec⟩ := hbd s N hN μ hμ'
  let J : Matrix (Fin N) (Fin N) ℂ := revUnitaryMatrix N
  have hJ_unit : J ∈ Matrix.unitaryGroup (Fin N) ℂ := revUnitaryMatrix_mem_unitaryGroup N
  let e := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨J, hJ_unit⟩
  let v : EuclideanSpace ℂ (Fin N) := e w
  have hv_norm : ‖v‖ = ‖w‖ := e.norm_map w
  have hv_ne : v ≠ 0 := fun h0 ↦ hw_ne (e.injective (by simp [v, h0]))
  have hv_entry (i : Fin N) : v i = w (Fin.rev i) := by
    have heq : v.ofLp = J *ᵥ w.ofLp :=
      congrArg WithLp.ofLp (Matrix.UnitaryGroup.toLinearIsometryEquiv_apply ⟨J, hJ_unit⟩ w)
    exact (congrFun heq i).trans (revUnitaryMatrix_mulVec w.ofLp i)
  have hA_conj : J * tridiagToeplitzMatrix hk a b c N * Jᴴ =
      tridiagToeplitzMatrix hk (aS s) (bS s) (cS s) N :=
    revUnitaryMatrix_conj_tridiagToeplitzMatrix hk a b c hN
  have hJ_mul : J * J = 1 := revUnitaryMatrix_mul_self N
  have hJ_star : Jᴴ = J := revUnitaryMatrix_conjTranspose N
  have hlin_conj :
      (tridiagToeplitzMatrix hk a b c N - μ • (1 : Matrix (Fin N) (Fin N) ℂ)).toEuclideanLin v =
        e ((tridiagToeplitzMatrix hk (aS s) (bS s) (cS s) N -
          μ • (1 : Matrix (Fin N) (Fin N) ℂ)).toEuclideanLin w) := by
    apply WithLp.ofLp_injective 2
    have hv_of : v.ofLp = J *ᵥ w.ofLp := by
      ext i; exact (hv_entry i).trans (revUnitaryMatrix_mulVec w.ofLp i).symm
    have he_of : ∀ y : EuclideanSpace ℂ (Fin N), (e y).ofLp = J *ᵥ y.ofLp := fun y ↦
      congrArg WithLp.ofLp (Matrix.UnitaryGroup.toLinearIsometryEquiv_apply ⟨J, hJ_unit⟩ y)
    rw [he_of, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.toLpLin_apply, hv_of,
      WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    calc (tridiagToeplitzMatrix hk a b c N - μ • 1) * J
        = J * J * (tridiagToeplitzMatrix hk a b c N - μ • 1) * J := by
            rw [hJ_mul, Matrix.one_mul]
      _ = J * ((J * tridiagToeplitzMatrix hk a b c N * Jᴴ) - μ • (J * J)) := by
            rw [hJ_star]
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, Matrix.mul_assoc]
      _ = J * (tridiagToeplitzMatrix hk (aS s) (bS s) (cS s) N - μ • 1) := by
            rw [hA_conj, hJ_mul]
  let i₀ : Fin N := Fin.rev i₀'
  have hi₀_entry : v i₀ = w i₀' := by rw [hv_entry, Fin.rev_rev]
  refine ⟨v, hv_ne, ?_, ⟨i₀, fun i ↦ ?_, by rw [hi₀_entry]; exact hi₀'_pos, fun j hj1 hjN ↦ ?_⟩⟩
  · rw [hlin_conj, e.norm_map, hv_norm]
    have hle1 : D3 s ≤ C₃ := Finset.le_sup' D3 (Finset.mem_univ s)
    have hle2 : D4 s ≤ C₄ := Finset.le_sup' D4 (Finset.mem_univ s)
    have hmax : max (D3 s) ((Nat.ceil ((N : ℝ) / (k : ℝ)) : ℝ) * D4 s) ≤
        max C₃ ((Nat.ceil ((N : ℝ) / (k : ℝ)) : ℝ) * C₄) :=
      max_le_max hle1 (mul_le_mul_of_nonneg_left hle2 (Nat.cast_nonneg _))
    exact hw_res.trans (mul_le_mul_of_nonneg_right hmax (pow_nonneg hr0.le _))
  · rw [hv_entry, hi₀_entry]; exact hi₀'_max (Fin.rev i)
  · rw [hi₀_entry, hv_entry]
    have hj_lt : j - 1 < N := by omega
    have hj'_lt : N + 1 - j - 1 < N := by omega
    have hrev_idx : Fin.rev ⟨j - 1, hj_lt⟩ = ⟨(N + 1 - j) - 1, hj'_lt⟩ :=
      Fin.ext (by rw [Fin.val_rev]; dsimp only; omega)
    rw [hrev_idx]
    have hj'_dec := hw_dec (N + 1 - j) (by omega) (by omega)
    have hle3 : D5 s ≤ C₅ := Finset.le_sup' D5 (Finset.mem_univ s)
    have hpow_le : r ^ (Nat.ceil (((N + 1 - j : ℕ) : ℝ) / (k : ℝ)) - 1) ≤
        r ^ (Nat.ceil (((N : ℝ) - (j : ℝ)) / (k : ℝ)) - 1) := by
      refine pow_le_pow_of_le_one hr0.le hr1.le ?_
      refine Nat.sub_le_sub_right (Nat.ceil_mono ?_) 1
      have hcast : ((N : ℝ) - (j : ℝ)) = ((N - j : ℕ) : ℝ) := by
        rw [Nat.cast_sub hjN]
      rw [hcast]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : N - j ≤ N + 1 - j))
        (Nat.cast_nonneg k)
    calc ‖w ⟨(N + 1 - j) - 1, hj'_lt⟩‖ / ‖w i₀'‖
        ≤ D5 s * (Nat.ceil ((N : ℝ) / (k : ℝ)) : ℝ) *
            r ^ (Nat.ceil (((N + 1 - j : ℕ) : ℝ) / (k : ℝ)) - 1) := hj'_dec
      _ ≤ C₅ * (Nat.ceil ((N : ℝ) / (k : ℝ)) : ℝ) *
            r ^ (Nat.ceil (((N + 1 - j : ℕ) : ℝ) / (k : ℝ)) - 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle3 (Nat.cast_nonneg _)) (pow_nonneg hr0.le _)
      _ ≤ C₅ * (Nat.ceil ((N : ℝ) / (k : ℝ)) : ℝ) *
            r ^ (Nat.ceil (((N : ℝ) - (j : ℝ)) / (k : ℝ)) - 1) :=
          mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hC₅.le (Nat.cast_nonneg _))

/-! ### 3. Repaired Theorem 3.2 and Strict Open-vs-Closed Pseudospectrum Inclusion -/

/-- **Repaired Theorem 3.2 (`thm: exponential_decay_tridiag_k_matrices`, `(3.3)-(3.5)`)**:
for any `k ≥ 1`, periodic coefficients `a, b, c : Fin k → ℂ` with `∏ b ≠ 0` and `∏ c ≠ 0`, and any
`0 < r < 1` and `ρ > r`, there exist `N`-independent constants `C₁, C₂, C₃, C₄, C₅ > 0` such that
for all `N ≥ 1` with `ε = max C₁ (⌈N/k⌉ C₂) ρ^{⌈N/k⌉ - 1}`:
- `Ω_r ∪ Ω^{1/r} ∪ (σ(A_N) + Δ_ε) ⊆ closedPseudospectrum A_N ε`,
- `Ω_r ∪ Ω^{1/r} ∪ (σ(A_N) + ball 0 ε) ⊆ A_N.pseudospectrum ε` (strict `< ε`), and
- every `λ ∈ Ω_r ∪ Ω^{1/r}` admits a nonzero pseudoeigenvector `v` satisfying `(3.4)` and the
  piecewise exponential decay `(3.5)` (noting `Disjoint Ω_r Ω^{1/r}`). -/
theorem thm_exponential_decay_tridiag_k_matrices {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (hb : ∏ i : Fin k, b i ≠ 0) (hc : ∏ i : Fin k, c i ≠ 0)
    {r ρ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hrρ : r < ρ) :
    ∃ C₁ C₂ C₃ C₄ C₅ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧ 0 < C₅ ∧
      ∀ N : ℕ, 1 ≤ N →
        let A := tridiagToeplitzMatrix hk a b c N
        let cN : ℕ := Nat.ceil ((N : ℝ) / (k : ℝ))
        let ε : ℝ := max C₁ ((cN : ℝ) * C₂) * ρ ^ (cN - 1)
        (omegaLower hk a b c r ∪ omegaUpper hk a b c r⁻¹ ∪
            (spectrum ℂ A + Metric.closedBall (0 : ℂ) ε) ⊆ closedPseudospectrum A ε) ∧
        (omegaLower hk a b c r ∪ omegaUpper hk a b c r⁻¹ ∪
            (spectrum ℂ A + Metric.ball (0 : ℂ) ε) ⊆ A.pseudospectrum ε) ∧
        (∀ μ ∈ omegaLower hk a b c r ∪ omegaUpper hk a b c r⁻¹,
          ∃ v : EuclideanSpace ℂ (Fin N), v ≠ 0 ∧
            ‖(A - μ • (1 : Matrix (Fin N) (Fin N) ℂ)).toEuclideanLin v‖ / ‖v‖ ≤
              max C₃ ((cN : ℝ) * C₄) * ρ ^ (cN - 1) ∧
            (∃ i₀ : Fin N, (∀ i : Fin N, ‖v i‖ ≤ ‖v i₀‖) ∧ 0 < ‖v i₀‖ ∧
              ∀ j : ℕ, (hj1 : 1 ≤ j) → (hj : j ≤ N) →
                (μ ∈ omegaUpper hk a b c r⁻¹ →
                  ‖v ⟨j - 1, by omega⟩‖ / ‖v i₀‖ ≤
                    C₅ * (cN : ℝ) * ρ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1)) ∧
                (μ ∈ omegaLower hk a b c r →
                  ‖v ⟨j - 1, by omega⟩‖ / ‖v i₀‖ ≤
                    C₅ * (cN : ℝ) * ρ ^ (Nat.ceil (((N : ℝ) - (j : ℝ)) / (k : ℝ)) - 1)))) := by
  obtain ⟨U3, U4, U5, hU3, hU4, hU5, hU⟩ := omegaUpper_uniform_decay hk a b c hb hc hr0
  obtain ⟨L3, L4, L5, hL3, hL4, hL5, hL⟩ := omegaLower_uniform_decay hk a b c hb hc hr0 hr1
  let C₃ := max L3 U3
  let C₄ := max L4 U4
  let C₅ := max L5 U5
  let C₁ := C₃ + 1
  let C₂ := C₄ + 1
  have hC₃ : 0 < C₃ := lt_of_lt_of_le hU3 (le_max_right _ _)
  have hC₄ : 0 < C₄ := lt_of_lt_of_le hU4 (le_max_right _ _)
  have hC₅ : 0 < C₅ := lt_of_lt_of_le hU5 (le_max_right _ _)
  have hC₁ : 0 < C₁ := by linarith
  have hC₂ : 0 < C₂ := by linarith
  refine ⟨C₁, C₂, C₃, C₄, C₅, hC₁, hC₂, hC₃, hC₄, hC₅, fun N hN ↦ ?_⟩
  intro A cN ε
  have hcN : 1 ≤ cN := by
    dsimp only [cN]; rw [nat_ceil_div_eq hk hN]; exact Nat.le_add_left 1 _
  have hρ_pos : 0 < ρ := hr0.trans hrρ
  have hε_pos : 0 < ε := by
    dsimp only [ε]; positivity
  have hdisj := disjoint_omegaLower_omegaUpper hk a b c hr0 hr1 hb hc
  have hvec : ∀ μ ∈ omegaLower hk a b c r ∪ omegaUpper hk a b c r⁻¹,
      ∃ v : EuclideanSpace ℂ (Fin N), v ≠ 0 ∧
        ‖(A - μ • (1 : Matrix (Fin N) (Fin N) ℂ)).toEuclideanLin v‖ / ‖v‖ ≤
          max C₃ ((cN : ℝ) * C₄) * r ^ (cN - 1) ∧
        (∃ i₀ : Fin N, (∀ i : Fin N, ‖v i‖ ≤ ‖v i₀‖) ∧ 0 < ‖v i₀‖ ∧
          ∀ j : ℕ, 1 ≤ j → (hj : j ≤ N) →
            (μ ∈ omegaUpper hk a b c r⁻¹ →
              ‖v ⟨j - 1, by omega⟩‖ / ‖v i₀‖ ≤
                C₅ * (cN : ℝ) * ρ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1)) ∧
            (μ ∈ omegaLower hk a b c r →
              ‖v ⟨j - 1, by omega⟩‖ / ‖v i₀‖ ≤
                C₅ * (cN : ℝ) * ρ ^ (Nat.ceil (((N : ℝ) - (j : ℝ)) / (k : ℝ)) - 1))) := by
    intro μ hμ
    rcases hμ with hlow | hupp
    · obtain ⟨v, hv_ne, hv_res, i₀, hi₀_max, hi₀_pos, hv_dec⟩ := hL N hN μ hlow
      have hnot_upp : μ ∉ omegaUpper hk a b c r⁻¹ := Set.disjoint_left.mp hdisj hlow
      refine ⟨v, hv_ne, hv_res.trans (mul_le_mul_of_nonneg_right
        (max_le_max (le_max_left _ _) (mul_le_mul_of_nonneg_left (le_max_left _ _)
          (Nat.cast_nonneg _))) (pow_nonneg hr0.le _)),
        ⟨i₀, hi₀_max, hi₀_pos, fun j hj1 hjN ↦ ⟨fun hupp ↦ absurd hupp hnot_upp, fun _ ↦ ?_⟩⟩⟩
      calc ‖v ⟨j - 1, by omega⟩‖ / ‖v i₀‖
          ≤ L5 * (cN : ℝ) * r ^ (Nat.ceil (((N : ℝ) - (j : ℝ)) / (k : ℝ)) - 1) := hv_dec j hj1 hjN
        _ ≤ C₅ * (cN : ℝ) * ρ ^ (Nat.ceil (((N : ℝ) - (j : ℝ)) / (k : ℝ)) - 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
              (pow_le_pow_left₀ hr0.le hrρ.le _) (pow_nonneg hr0.le _)
              (mul_nonneg hC₅.le (Nat.cast_nonneg _))
    · obtain ⟨v, hv_ne, hv_res, i₀, hi₀_max, hi₀_pos, hv_dec⟩ := hU N hN μ hupp
      have hnot_low : μ ∉ omegaLower hk a b c r := Set.disjoint_right.mp hdisj hupp
      refine ⟨v, hv_ne, hv_res.trans (mul_le_mul_of_nonneg_right
        (max_le_max (le_max_right _ _) (mul_le_mul_of_nonneg_left (le_max_right _ _)
          (Nat.cast_nonneg _))) (pow_nonneg hr0.le _)),
        ⟨i₀, hi₀_max, hi₀_pos, fun j hj1 hjN ↦ ⟨fun _ ↦ ?_, fun hlow ↦ absurd hlow hnot_low⟩⟩⟩
      calc ‖v ⟨j - 1, by omega⟩‖ / ‖v i₀‖
          ≤ U5 * (cN : ℝ) * r ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1) := hv_dec j hj1 hjN
        _ ≤ C₅ * (cN : ℝ) * ρ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
              (pow_le_pow_left₀ hr0.le hrρ.le _) (pow_nonneg hr0.le _)
              (mul_nonneg hC₅.le (Nat.cast_nonneg _))
  have hwind_open : omegaLower hk a b c r ∪ omegaUpper hk a b c r⁻¹ ⊆ A.pseudospectrum ε := by
    intro μ hμ
    obtain ⟨v, hv_ne, hv_res, _⟩ := hvec μ hμ
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let u : EuclideanSpace ℂ (Fin N) := (‖v‖ : ℂ)⁻¹ • v
    have hu1 : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
        inv_mul_cancel₀ hv_pos.ne']
    have hu_norm : ‖(μ • (1 : Matrix (Fin N) (Fin N) ℂ) - A).toEuclideanLin u‖ =
        ‖(A - μ • (1 : Matrix (Fin N) (Fin N) ℂ)).toEuclideanLin v‖ / ‖v‖ := by
      rw [show μ • (1 : Matrix (Fin N) (Fin N) ℂ) - A = -(A - μ • 1) by abel, map_neg,
        LinearMap.neg_apply, norm_neg, map_smul, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hv_pos.le, inv_mul_eq_div]
    have hlt : max C₃ ((cN : ℝ) * C₄) * r ^ (cN - 1) < ε := by
      have hmax_lt : max C₃ ((cN : ℝ) * C₄) < max C₁ ((cN : ℝ) * C₂) := by
        apply max_lt
        · exact (lt_add_one C₃).trans_le (le_max_left _ _)
        · have hcN_pos : (0 : ℝ) < (cN : ℝ) := by exact_mod_cast hcN
          exact (mul_lt_mul_of_pos_left (lt_add_one C₄) hcN_pos).trans_le (le_max_right _ _)
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hmax_lt (pow_le_pow_left₀ hr0.le hrρ.le _)
        (by positivity) (pow_pos hρ_pos _)
    rw [Matrix.mem_pseudospectrum_iff_exists_norm_one]
    exact ⟨hε_pos, u, hu1, hu_norm.symm ▸ hv_res.trans_lt hlt⟩
  have hspec_open : spectrum ℂ A + Metric.ball (0 : ℂ) ε ⊆ A.pseudospectrum ε := by
    rintro z ⟨μ, hμ, w, hw, rfl⟩
    rw [Matrix.mem_pseudospectrum_iff_exists_add_spectrum]
    refine ⟨w • (1 : Matrix (Fin N) (Fin N) ℂ), ?_, ?_⟩
    · have hwlt : ‖w‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hw
      exact (norm_smul_le w (1 : Matrix (Fin N) (Fin N) ℂ)).trans_lt
        ((mul_le_of_le_one_right (norm_nonneg w) Matrix.l2_opNorm_one_le).trans_lt hwlt)
    · rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ ⊢
      rwa [show (μ + w) • (1 : Matrix (Fin N) (Fin N) ℂ) - (A + w • 1) = μ • 1 - A by
        simp only [add_smul]; abel]
  refine ⟨?_, Set.union_subset hwind_open hspec_open, ?_⟩
  · exact Set.union_subset
      (hwind_open.trans (pseudospectrum_subset_closedPseudospectrum A ε))
      (spectrum_add_closedBall_subset_closedPseudospectrum hε_pos)
  · intro μ hμ
    obtain ⟨v, hv_ne, hv_res, hv_dec⟩ := hvec μ hμ
    exact ⟨v, hv_ne, hv_res.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hrρ.le _)
      (by positivity)), hv_dec⟩

/-- **Repaired Theorem 3.2 (`IsPseudoeigenvector` form)**: strengthens the pseudoeigenvector
conclusion of `thm_exponential_decay_tridiag_k_matrices` to witness `IsPseudoeigenvector A ε μ v`
explicitly alongside `(3.3)-(3.5)`. -/
theorem thm_exponential_decay_tridiag_k_matrices_pseudoeigenvector {k : ℕ} (hk : 0 < k)
    (a b c : Fin k → ℂ) (hb : ∏ i : Fin k, b i ≠ 0) (hc : ∏ i : Fin k, c i ≠ 0)
    {r ρ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hrρ : r < ρ) :
    ∃ C₁ C₂ C₃ C₄ C₅ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧ 0 < C₅ ∧
      ∀ N : ℕ, 1 ≤ N →
        let A := tridiagToeplitzMatrix hk a b c N
        let cN : ℕ := Nat.ceil ((N : ℝ) / (k : ℝ))
        let ε : ℝ := max C₁ ((cN : ℝ) * C₂) * ρ ^ (cN - 1)
        (omegaLower hk a b c r ∪ omegaUpper hk a b c r⁻¹ ∪
            (spectrum ℂ A + Metric.closedBall (0 : ℂ) ε) ⊆ closedPseudospectrum A ε) ∧
        (omegaLower hk a b c r ∪ omegaUpper hk a b c r⁻¹ ∪
            (spectrum ℂ A + Metric.ball (0 : ℂ) ε) ⊆ A.pseudospectrum ε) ∧
        (∀ μ ∈ omegaLower hk a b c r ∪ omegaUpper hk a b c r⁻¹,
          ∃ v : EuclideanSpace ℂ (Fin N), IsPseudoeigenvector A ε μ v ∧
            ‖(A - μ • (1 : Matrix (Fin N) (Fin N) ℂ)).toEuclideanLin v‖ / ‖v‖ ≤
              max C₃ ((cN : ℝ) * C₄) * ρ ^ (cN - 1) ∧
            (∃ i₀ : Fin N, (∀ i : Fin N, ‖v i‖ ≤ ‖v i₀‖) ∧ 0 < ‖v i₀‖ ∧
              ∀ j : ℕ, (hj1 : 1 ≤ j) → (hj : j ≤ N) →
                (μ ∈ omegaUpper hk a b c r⁻¹ →
                  ‖v ⟨j - 1, by omega⟩‖ / ‖v i₀‖ ≤
                    C₅ * (cN : ℝ) * ρ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1)) ∧
                (μ ∈ omegaLower hk a b c r →
                  ‖v ⟨j - 1, by omega⟩‖ / ‖v i₀‖ ≤
                    C₅ * (cN : ℝ) * ρ ^ (Nat.ceil (((N : ℝ) - (j : ℝ)) / (k : ℝ)) - 1)))) := by
  obtain ⟨D₁, D₂, C₃, C₄, C₅, hD₁, hD₂, hC₃, hC₄, hC₅, hbase⟩ :=
    thm_exponential_decay_tridiag_k_matrices hk a b c hb hc hr0 hr1 hrρ
  let C₁ := max D₁ (C₃ + 1)
  let C₂ := max D₂ (C₄ + 1)
  have hC₁ : 0 < C₁ := lt_of_lt_of_le hD₁ (le_max_left _ _)
  have hC₂ : 0 < C₂ := lt_of_lt_of_le hD₂ (le_max_left _ _)
  refine ⟨C₁, C₂, C₃, C₄, C₅, hC₁, hC₂, hC₃, hC₄, hC₅, fun N hN ↦ ?_⟩
  intro A cN ε
  have hcN : 1 ≤ cN := by
    dsimp only [cN]; rw [nat_ceil_div_eq hk hN]; exact Nat.le_add_left 1 _
  have hρ_pos : 0 < ρ := hr0.trans hrρ
  have hε_pos : 0 < ε := by
    dsimp only [ε]; positivity
  obtain ⟨_, _, hvec₀⟩ := hbase N hN
  have hvec : ∀ μ ∈ omegaLower hk a b c r ∪ omegaUpper hk a b c r⁻¹,
      ∃ v : EuclideanSpace ℂ (Fin N), IsPseudoeigenvector A ε μ v ∧
        ‖(A - μ • (1 : Matrix (Fin N) (Fin N) ℂ)).toEuclideanLin v‖ / ‖v‖ ≤
          max C₃ ((cN : ℝ) * C₄) * ρ ^ (cN - 1) ∧
        (∃ i₀ : Fin N, (∀ i : Fin N, ‖v i‖ ≤ ‖v i₀‖) ∧ 0 < ‖v i₀‖ ∧
          ∀ j : ℕ, (hj1 : 1 ≤ j) → (hj : j ≤ N) →
            (μ ∈ omegaUpper hk a b c r⁻¹ →
              ‖v ⟨j - 1, by omega⟩‖ / ‖v i₀‖ ≤
                C₅ * (cN : ℝ) * ρ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1)) ∧
            (μ ∈ omegaLower hk a b c r →
              ‖v ⟨j - 1, by omega⟩‖ / ‖v i₀‖ ≤
                C₅ * (cN : ℝ) * ρ ^ (Nat.ceil (((N : ℝ) - (j : ℝ)) / (k : ℝ)) - 1))) := by
    intro μ hμ
    obtain ⟨v, hv_ne, hv_res, hv_dec⟩ := hvec₀ μ hμ
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hmax_lt : max C₃ ((cN : ℝ) * C₄) < max C₁ ((cN : ℝ) * C₂) := by
      apply max_lt
      · exact ((lt_add_one C₃).trans_le (le_max_right D₁ (C₃ + 1))).trans_le
          (le_max_left C₁ ((cN : ℝ) * C₂))
      · have hcN_pos : (0 : ℝ) < (cN : ℝ) := by exact_mod_cast hcN
        exact ((mul_lt_mul_of_pos_left (lt_add_one C₄) hcN_pos).trans_le
          (mul_le_mul_of_nonneg_left (le_max_right D₂ (C₄ + 1)) hcN_pos.le)).trans_le
          (le_max_right C₁ ((cN : ℝ) * C₂))
    have hlt : max C₃ ((cN : ℝ) * C₄) * ρ ^ (cN - 1) < ε :=
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hmax_lt le_rfl (by positivity) (pow_pos hρ_pos _)
    have hnorm_sub : ‖(μ • (1 : Matrix (Fin N) (Fin N) ℂ) - A).toEuclideanLin v‖ =
        ‖(A - μ • (1 : Matrix (Fin N) (Fin N) ℂ)).toEuclideanLin v‖ := by
      rw [show μ • (1 : Matrix (Fin N) (Fin N) ℂ) - A = -(A - μ • 1) by abel, map_neg,
        LinearMap.neg_apply, norm_neg]
    have hv_pe : IsPseudoeigenvector A ε μ v := by
      rw [isPseudoeigenvector_def]
      refine ⟨hv_ne, ?_⟩
      rw [hnorm_sub]
      exact (div_lt_iff₀ hv_pos).mp (hv_res.trans_lt hlt)
    exact ⟨v, hv_pe, hv_res, hv_dec⟩
  have hwind_open : omegaLower hk a b c r ∪ omegaUpper hk a b c r⁻¹ ⊆ A.pseudospectrum ε := by
    intro μ hμ
    obtain ⟨v, hv_pe, -⟩ := hvec μ hμ
    exact mem_pseudospectrum_iff_exists_isPseudoeigenvector.mpr ⟨hε_pos, v, hv_pe⟩
  have hspec_open : spectrum ℂ A + Metric.ball (0 : ℂ) ε ⊆ A.pseudospectrum ε := by
    rintro z ⟨μ, hμ, w, hw, rfl⟩
    rw [Matrix.mem_pseudospectrum_iff_exists_add_spectrum]
    refine ⟨w • (1 : Matrix (Fin N) (Fin N) ℂ), ?_, ?_⟩
    · have hwlt : ‖w‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hw
      exact (norm_smul_le w (1 : Matrix (Fin N) (Fin N) ℂ)).trans_lt
        ((mul_le_of_le_one_right (norm_nonneg w) Matrix.l2_opNorm_one_le).trans_lt hwlt)
    · rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ ⊢
      rwa [show (μ + w) • (1 : Matrix (Fin N) (Fin N) ℂ) - (A + w • 1) = μ • 1 - A by
        simp only [add_smul]; abel]
  refine ⟨?_, Set.union_subset hwind_open hspec_open, hvec⟩
  exact Set.union_subset
    (hwind_open.trans (pseudospectrum_subset_closedPseudospectrum A ε))
    (spectrum_add_closedBall_subset_closedPseudospectrum hε_pos)

/-- **Definition 3.1 strict boundary distinction**: for any square complex matrix `A` of positive
dimension `1 ≤ N` and any `ε > 0`, the open `ε`-pseudospectrum (`< ε`) is a proper subset of
the closed `ε`-pseudospectrum (`≤ ε`). -/
theorem pseudospectrum_ssubset_closedPseudospectrum {N : ℕ} (hN : 1 ≤ N)
    (A : Matrix (Fin N) (Fin N) ℂ) {ε : ℝ} (hε : 0 < ε) :
    A.pseudospectrum ε ⊂ closedPseudospectrum A ε := by
  refine ⟨pseudospectrum_subset_closedPseudospectrum A ε, ?_⟩
  intro hsub
  have instNonempty : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hdeg : A.charpoly.natDegree = N := by simp
  have hcp_ne : A.charpoly ≠ 0 := fun h0 ↦ by
    have hnd0 : A.charpoly.natDegree = 0 := by rw [h0, Polynomial.natDegree_zero]
    omega
  obtain ⟨μ₀, hμ₀_root⟩ := IsAlgClosed.exists_root A.charpoly (fun h0 ↦ by
    rw [Polynomial.degree_eq_natDegree hcp_ne, hdeg] at h0
    have hN0 : (N : ℕ) = 0 := by exact_mod_cast h0
    omega)
  have hscal (z : ℂ) : Matrix.scalar (Fin N) z = z • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext a b; by_cases h : a = b <;> simp [Matrix.scalar_apply, h]
  have hmem_spec : ∀ μ : ℂ, μ ∈ spectrum ℂ A ↔ μ ∈ A.charpoly.roots.toFinset := fun μ ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hcp_ne, Polynomial.IsRoot,
      Matrix.eval_charpoly, hscal, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hspec_ne : A.charpoly.roots.toFinset.Nonempty := by
    refine ⟨μ₀, (hmem_spec μ₀).mp ?_⟩
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not, ← hscal]
    simpa [Matrix.eval_charpoly] using hμ₀_root
  obtain ⟨z₀, hz₀_fin, hz₀_max⟩ := Finset.exists_max_image _ Complex.re hspec_ne
  have hz₀_spec : z₀ ∈ spectrum ℂ A := (hmem_spec z₀).mpr hz₀_fin
  have hdet0 : (z₀ • (1 : Matrix (Fin N) (Fin N) ℂ) - A).det = 0 := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero] using hz₀_spec
  obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let x₀ : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 v₀
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr fun h ↦ hv₀_ne (congrArg WithLp.ofLp h)
  let u₀ : EuclideanSpace ℂ (Fin N) := (‖x₀‖ : ℂ)⁻¹ • x₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx₀_pos.le,
      inv_mul_cancel₀ hx₀_pos.ne']
  have hu₀_ker : (z₀ • (1 : Matrix (Fin N) (Fin N) ℂ) - A).toEuclideanLin u₀ = 0 := by
    apply WithLp.ofLp_injective 2
    change (z₀ • (1 : Matrix (Fin N) (Fin N) ℂ) - A) *ᵥ u₀.ofLp = 0
    simp [u₀, x₀, Matrix.mulVec_smul, hv₀_ker]
  have hnotin : ∀ t : ℝ, 0 < t → z₀ + (t : ℂ) ∉ spectrum ℂ A := fun t ht hmem ↦ by
    have hle := hz₀_max (z₀ + (t : ℂ)) ((hmem_spec _).mp hmem)
    simp only [Complex.add_re, Complex.ofReal_re] at hle
    linarith
  let M : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t ↦ (z₀ + (t : ℂ)) • 1 - A
  let φ : ℝ → ℝ := fun t ↦ ‖(M t)⁻¹‖⁻¹
  have hM_unit : ∀ t : ℝ, 0 < t → IsUnit (M t) := fun t ht ↦ by
    have hnot := hnotin t ht
    rwa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not] at hnot
  have hM_det : ∀ t : ℝ, 0 < t → (M t).det ≠ 0 := fun t ht ↦
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hM_unit t ht))
  have hM_cont : Continuous M :=
    ((continuous_const.add Complex.continuous_ofReal).smul continuous_const).sub continuous_const
  have hinv_cont : ContinuousOn (fun t : ℝ ↦ (M t)⁻¹) (Set.Ioi 0) := by
    have hinv_eq : ∀ t : ℝ, (M t)⁻¹ = ((M t).det)⁻¹ • (M t).adjugate := fun t ↦ by
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
    have hcont_det : Continuous fun t : ℝ ↦ (M t).det := hM_cont.matrix_det
    have hcont_adj : Continuous fun t : ℝ ↦ (M t).adjugate := by
      have hadj : ∀ i j : Fin N, Continuous fun t : ℝ ↦ (M t).adjugate i j := fun i j ↦ by
        simp only [Matrix.adjugate_apply]
        refine Continuous.matrix_det (continuous_matrix fun a b ↦ ?_)
        by_cases ha : a = j
        · subst ha; simpa [Matrix.updateRow_self] using continuous_const
        · simpa [Matrix.updateRow_ne ha] using hM_cont.matrix_elem a b
      exact continuous_matrix hadj
    exact ((hcont_det.continuousOn.inv₀ fun t ht ↦ hM_det t ht).smul
      hcont_adj.continuousOn).congr fun t _ ↦ hinv_eq t
  have hφ_cont : ContinuousOn φ (Set.Ioi 0) := by
    refine hinv_cont.norm.inv₀ fun t ht h0 ↦ ?_
    have hmul : M t * (M t)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (M t) ((Matrix.isUnit_iff_isUnit_det _).mp (hM_unit t ht))
    have hinv0 : (M t)⁻¹ = 0 := norm_eq_zero.mp h0
    rw [hinv0, Matrix.mul_zero] at hmul
    exact zero_ne_one (congrFun (congrFun hmul ⟨0, hN⟩) ⟨0, hN⟩)
  let t₀ : ℝ := ε / 2
  let t₁ : ℝ := ‖z₀‖ + ‖A‖ + ε + 1
  have ht₀ : 0 < t₀ := half_pos hε
  have ht₀₁ : t₀ ≤ t₁ := by
    have hn1 : 0 ≤ ‖z₀‖ := norm_nonneg _
    have hn2 : 0 ≤ ‖A‖ := norm_nonneg _
    dsimp only [t₀, t₁]
    linarith
  have hφ_t₀ : φ t₀ < ε := by
    have h1u₀ : (1 : Matrix (Fin N) (Fin N) ℂ).toEuclideanLin u₀ = u₀ := by
      simp [Matrix.toEuclideanLin]
    have hMt₀ : (M t₀).toEuclideanLin u₀ = (t₀ : ℂ) • u₀ := by
      apply WithLp.ofLp_injective 2
      have hu₀_of : (z₀ • (1 : Matrix (Fin N) (Fin N) ℂ) - A) *ᵥ u₀.ofLp = 0 :=
        congrArg WithLp.ofLp hu₀_ker
      have hsum : M t₀ = (z₀ • (1 : Matrix (Fin N) (Fin N) ℂ) - A) + (t₀ : ℂ) • 1 := by
        dsimp only [M]; rw [add_smul]; abel
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        WithLp.ofLp_smul, hsum, Matrix.add_mulVec, hu₀_of, zero_add, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have hmul : (M t₀)⁻¹ * M t₀ = 1 :=
      Matrix.nonsing_inv_mul (M t₀) ((Matrix.isUnit_iff_isUnit_det _).mp (hM_unit t₀ ht₀))
    have hu_eq : u₀ = (M t₀)⁻¹.toEuclideanLin ((t₀ : ℂ) • u₀) := by
      rw [← hMt₀, ← LinearMap.comp_apply, show (M t₀)⁻¹.toEuclideanLin ∘ₗ (M t₀).toEuclideanLin =
        ((M t₀)⁻¹ * M t₀).toEuclideanLin by simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same],
        hmul, h1u₀]
    have hle : 1 ≤ ‖(M t₀)⁻¹‖ * t₀ := by
      calc (1 : ℝ) = ‖u₀‖ := hu₀_norm.symm
        _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M t₀)⁻¹ ((t₀ : ℂ) • u₀)‖ :=
            congrArg Norm.norm hu_eq
        _ ≤ ‖(M t₀)⁻¹‖ * ‖(t₀ : ℂ) • u₀‖ := by
            rw [← Matrix.l2_opNorm_toEuclideanCLM (M t₀)⁻¹]
            exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (M t₀)⁻¹).le_opNorm ((t₀ : ℂ) • u₀)
        _ = ‖(M t₀)⁻¹‖ * t₀ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht₀.le, hu₀_norm, mul_one]
    have hinv_pos : 0 < ‖(M t₀)⁻¹‖ := by
      by_contra! h0
      have hz0 : ‖(M t₀)⁻¹‖ = 0 := le_antisymm h0 (norm_nonneg _)
      rw [hz0, zero_mul] at hle; linarith
    rw [mul_comm] at hle
    have hφ_le : φ t₀ ≤ t₀ := (inv_le_iff_one_le_mul₀ hinv_pos).mpr hle
    dsimp only [t₀] at hφ_le
    linarith
  have hφ_t₁ : ε < φ t₁ := by
    have ht₁ : 0 < t₁ := lt_of_lt_of_le ht₀ ht₀₁
    have hre : ‖A‖ + ε + 1 ≤ ‖z₀ + (t₁ : ℂ)‖ := by
      have hre1 : ‖A‖ + ε + 1 ≤ (z₀ + (t₁ : ℂ)).re := by
        simp only [Complex.add_re, Complex.ofReal_re, t₁]
        linarith [neg_le_abs z₀.re, Complex.abs_re_le_norm z₀]
      exact hre1.trans (Complex.re_le_norm _)
    have hinv_le : ‖(M t₁)⁻¹‖ ≤ (ε + 1)⁻¹ := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
      let x := Matrix.toEuclideanCLM (𝕜 := ℂ) (M t₁)⁻¹ y
      have hmul : M t₁ * (M t₁)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv (M t₁) ((Matrix.isUnit_iff_isUnit_det _).mp (hM_unit t₁ ht₁))
      have hMx : (M t₁).toEuclideanLin x = (z₀ + (t₁ : ℂ)) • x - A.toEuclideanLin x := by
        apply WithLp.ofLp_injective 2
        simp [M, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      have hy_eq : (z₀ + (t₁ : ℂ)) • x - A.toEuclideanLin x = y := by
        rw [← hMx]
        change (M t₁).toEuclideanLin ((M t₁)⁻¹.toEuclideanLin y) = y
        rw [← LinearMap.comp_apply, show (M t₁).toEuclideanLin ∘ₗ (M t₁)⁻¹.toEuclideanLin =
          (M t₁ * (M t₁)⁻¹).toEuclideanLin by simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same],
          hmul, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
      have htri : ‖(z₀ + (t₁ : ℂ)) • x‖ - ‖A.toEuclideanLin x‖ ≤ ‖y‖ := by
        rw [← hy_eq]; exact norm_sub_norm_le _ _
      have hAx : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM A]
        exact (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm x
      have hzx : (‖A‖ + ε + 1) * ‖x‖ ≤ ‖(z₀ + (t₁ : ℂ)) • x‖ := by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right hre (norm_nonneg x)
      have hmul_le : (ε + 1) * ‖x‖ ≤ ‖y‖ := by linarith
      exact (le_inv_mul_iff₀ (by positivity : 0 < ε + 1)).mpr hmul_le
    have hinv_pos : 0 < ‖(M t₁)⁻¹‖ := norm_pos_iff.mpr fun h0 ↦ by
      have hmul : M t₁ * (M t₁)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv (M t₁) ((Matrix.isUnit_iff_isUnit_det _).mp (hM_unit t₁ ht₁))
      rw [h0, Matrix.mul_zero] at hmul
      exact zero_ne_one (congrFun (congrFun hmul ⟨0, hN⟩) ⟨0, hN⟩)
    have hle_φ : ε + 1 ≤ φ t₁ := (le_inv_comm₀ (by positivity : 0 < ε + 1) hinv_pos).mpr hinv_le
    linarith
  have hIcc_sub : Set.Icc t₀ t₁ ⊆ Set.Ioi 0 := fun t ht ↦ ht₀.trans_le ht.1
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc ht₀₁ (hφ_cont.mono hIcc_sub)
    ⟨hφ_t₀.le, hφ_t₁.le⟩
  have ht_pos : 0 < t := ht₀.trans_le ht_mem.1
  have hinv_eq : ‖(M t)⁻¹‖ = ε⁻¹ := by
    have h1 : (φ t)⁻¹ = ε⁻¹ := congrArg Inv.inv ht_eq
    simpa [φ, inv_inv] using h1
  have hmem_cl : z₀ + (t : ℂ) ∈ closedPseudospectrum A ε := by
    rw [mem_closedPseudospectrum_iff]
    exact ⟨hε, Or.inr hinv_eq.ge⟩
  have hmem_open := hsub hmem_cl
  rw [Matrix.mem_pseudospectrum_iff] at hmem_open
  rcases hmem_open with ⟨_, hsp | hlt⟩
  · exact hnotin t ht_pos hsp
  · exact lt_irrefl _ (hinv_eq ▸ hlt)

end Papers.arxiv_2401_12626
end
