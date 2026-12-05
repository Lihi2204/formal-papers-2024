module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijia Yang, Yong Xia, "Closing the duality
   gap of the generalized trace ratio problem", arXiv:2411.09187,
   https://arxiv.org/abs/2411.09187. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec

import PaperLib.Analysis.Matrix.CongruenceDiag
import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Spectral Bounds and Rayleigh Quotient Identities

This module formalizes the Rayleigh quotient theorem, the von Neumann–Xia orthogonal trace
inequality, and the generalized Rayleigh quotient supremum identity for Kronecker quadratic forms.

## Main declarations

- `Papers.arxiv_2411_09187.rayleigh_le_max`, `Papers.arxiv_2411_09187.rayleigh_min_le`,
  `Papers.arxiv_2411_09187.rayleigh_eq_max_iff`,
  `Papers.arxiv_2411_09187.rayleigh_eq_min_iff`,
  `Papers.arxiv_2411_09187.sSup_rayleigh_eq`,
  `Papers.arxiv_2411_09187.sSup_unit_rayleigh_eq`,
  `Papers.arxiv_2411_09187.sInf_rayleigh_eq`,
  `Papers.arxiv_2411_09187.sInf_unit_rayleigh_eq`: Rayleigh quotient bounds, eigenvector
  equality characterizations, and variational extrema for real symmetric matrices.
- `Papers.arxiv_2411_09187.trace_orth_mul_le`,
  `Papers.arxiv_2411_09187.le_trace_orth_mul`,
  `Papers.arxiv_2411_09187.trace_orth_mul_le_eigenvalues`,
  `Papers.arxiv_2411_09187.le_trace_orth_mul_eigenvalues`: orthogonal trace inequalities via
  Birkhoff's theorem and the rearrangement inequality.
- `Papers.arxiv_2411_09187.maxRealEig`, `Papers.arxiv_2411_09187.maxRealEig_def`,
  `Papers.arxiv_2411_09187.maxRealEig_one_kronecker`,
  `Papers.arxiv_2411_09187.generalized_rayleigh_iSup_eq`: largest real eigenvalue of a matrix,
  Kronecker invariance with an identity factor, and the generalized Kronecker Rayleigh quotient
  supremum.

## Source correspondence

Corresponds to `main.tex`:
- `\label{ray}`: `rayleigh_le_max`, `rayleigh_min_le`, `rayleigh_eq_max_iff`,
  `rayleigh_eq_min_iff`, `sSup_rayleigh_eq`, `sSup_unit_rayleigh_eq`, `sInf_rayleigh_eq`,
  `sInf_unit_rayleigh_eq`.
- `\label{Xia2011}`: `trace_orth_mul_le`, `le_trace_orth_mul`, `trace_orth_mul_le_eigenvalues`,
  `le_trace_orth_mul_eigenvalues`.
- `\label{lemma7}`: `maxRealEig`, `maxRealEig_def`, `maxRealEig_one_kronecker`,
  `generalized_rayleigh_iSup_eq`.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Kronecker Matrix

namespace Papers.arxiv_2411_09187

/-! ### 1. Rayleigh Quotient Theorem -/

section RayleighQuotient

private lemma linearIndependent_of_orthonormal {n : ℕ} {u : Fin n → Fin n → ℝ}
    (horth : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0) :
    LinearIndependent ℝ u := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hdot : (∑ j, c j • u j) ⬝ᵥ u i = (0 : Fin n → ℝ) ⬝ᵥ u i := congrArg (· ⬝ᵥ u i) hc
  simpa only [sum_dotProduct, smul_dotProduct, horth, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_dotProduct] using hdot

private lemma exists_orthonormal_coords {n : ℕ} (hn : 0 < n) {u : Fin n → Fin n → ℝ}
    (horth : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0) (x : Fin n → ℝ) :
    ∃ c : Fin n → ℝ, x = ∑ i, c i • u i := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank (linearIndependent_of_orthonormal horth) (by simp)
  refine ⟨b.repr x, ?_⟩
  simpa [b] using (b.sum_repr x).symm

private lemma dotProduct_self_of_sum_orthonormal {n : ℕ} {u : Fin n → Fin n → ℝ}
    (horth : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0) (c : Fin n → ℝ) :
    (∑ i, c i • u i) ⬝ᵥ (∑ j, c j • u j) = ∑ i, c i * c i := by
  simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, horth,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma mulVec_of_sum_orthonormal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {u : Fin n → Fin n → ℝ}
    (heig : ∀ i, Q *ᵥ u i = lam i • u i) (c : Fin n → ℝ) :
    Q *ᵥ (∑ i, c i • u i) = ∑ i, (c i * lam i) • u i := by
  rw [← mulVecLin_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVecLin_apply, mulVec_smul, heig, smul_smul]

private lemma dotProduct_mulVec_of_sum_orthonormal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {u : Fin n → Fin n → ℝ} (hQ : Q.IsSymm)
    (horth : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (heig : ∀ i, Q *ᵥ u i = lam i • u i) (c : Fin n → ℝ) :
    (∑ i, c i • u i) ⬝ᵥ Q *ᵥ (∑ j, c j • u j) = ∑ i, lam i * (c i * c i) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq, mulVec_of_sum_orthonormal heig]
  simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, horth,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma dotProduct_self_pos {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  have hnonneg : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hx ?_
  have hsum : ∑ i : Fin n, x i * x i = 0 := hzero.symm
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (x i)] at hsum
  ext i
  exact mul_self_eq_zero.mp (hsum i (Finset.mem_univ i))

private lemma unit_rayleigh_of_ne_zero {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∃ y : Fin n → ℝ, y ⬝ᵥ y = 1 ∧ (x ⬝ᵥ Q *ᵥ x) / (x ⬝ᵥ x) = y ⬝ᵥ Q *ᵥ y := by
  have hpos : 0 < x ⬝ᵥ x := dotProduct_self_pos hx
  let s : ℝ := (Real.sqrt (x ⬝ᵥ x))⁻¹
  have hs_sq : s * s = (x ⬝ᵥ x)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  refine ⟨s • x, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hs_sq,
      inv_mul_cancel₀ hpos.ne']
  · rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      hs_sq, inv_mul_eq_div]

/-- **Rayleigh quotient upper bound.** For a real symmetric matrix `Q` with antitone eigenvalues
`lam` and orthonormal eigenvectors `u`, every unit vector `x` satisfies `x ⬝ᵥ Q *ᵥ x ≤ lam 0`. -/
theorem rayleigh_le_max {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    {u : Fin n → Fin n → ℝ} (hQ : Q.IsSymm) (hanti : Antitone lam)
    (horth : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (heig : ∀ i, Q *ᵥ u i = lam i • u i) (hn : 0 < n) {x : Fin n → ℝ}
    (hx : x ⬝ᵥ x = 1) :
    x ⬝ᵥ Q *ᵥ x ≤ lam ⟨0, hn⟩ := by
  obtain ⟨c, rfl⟩ := exists_orthonormal_coords hn horth x
  have hcsum : ∑ i : Fin n, c i * c i = 1 := by
    rwa [dotProduct_self_of_sum_orthonormal horth] at hx
  rw [dotProduct_mulVec_of_sum_orthonormal hQ horth heig]
  calc
    ∑ i : Fin n, lam i * (c i * c i)
      ≤ ∑ i : Fin n, lam ⟨0, hn⟩ * (c i * c i) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hanti (Nat.zero_le i.1)) (mul_self_nonneg (c i))
    _ = lam ⟨0, hn⟩ * ∑ i : Fin n, c i * c i := (Finset.mul_sum _ _ _).symm
    _ = lam ⟨0, hn⟩ := by rw [hcsum, mul_one]

/-- **Rayleigh quotient lower bound.** For a real symmetric matrix `Q` with antitone eigenvalues
`lam` and orthonormal eigenvectors `u`, every unit vector `x` satisfies
`lam ⟨n - 1, _⟩ ≤ x ⬝ᵥ Q *ᵥ x`. -/
theorem rayleigh_min_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    {u : Fin n → Fin n → ℝ} (hQ : Q.IsSymm) (hanti : Antitone lam)
    (horth : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (heig : ∀ i, Q *ᵥ u i = lam i • u i) (hn : 0 < n) {x : Fin n → ℝ}
    (hx : x ⬝ᵥ x = 1) :
    lam ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ x ⬝ᵥ Q *ᵥ x := by
  obtain ⟨c, rfl⟩ := exists_orthonormal_coords hn horth x
  have hcsum : ∑ i : Fin n, c i * c i = 1 := by
    rwa [dotProduct_self_of_sum_orthonormal horth] at hx
  rw [dotProduct_mulVec_of_sum_orthonormal hQ horth heig]
  calc
    lam ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      = lam ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ * ∑ i : Fin n, c i * c i := by
        rw [hcsum, mul_one]
    _ = ∑ i : Fin n, lam ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ * (c i * c i) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin n, lam i * (c i * c i) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hanti (Nat.le_sub_one_of_lt i.2)) (mul_self_nonneg (c i))

/-- **Rayleigh quotient maximum equality characterization.** A unit vector `x` achieves
`x ⬝ᵥ Q *ᵥ x = lam 0` if and only if `x` is an eigenvector of `Q` with eigenvalue `lam 0`. -/
theorem rayleigh_eq_max_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    {u : Fin n → Fin n → ℝ} (hQ : Q.IsSymm) (hanti : Antitone lam)
    (horth : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (heig : ∀ i, Q *ᵥ u i = lam i • u i) (hn : 0 < n) {x : Fin n → ℝ}
    (hx : x ⬝ᵥ x = 1) :
    x ⬝ᵥ Q *ᵥ x = lam ⟨0, hn⟩ ↔ Q *ᵥ x = lam ⟨0, hn⟩ • x := by
  constructor
  · intro hmax
    obtain ⟨c, rfl⟩ := exists_orthonormal_coords hn horth x
    have hcsum : ∑ i : Fin n, c i * c i = 1 := by
      rwa [dotProduct_self_of_sum_orthonormal horth] at hx
    have hquad : ∑ i : Fin n, lam i * (c i * c i) = lam ⟨0, hn⟩ := by
      rwa [dotProduct_mulVec_of_sum_orthonormal hQ horth heig] at hmax
    have hzero : ∑ i : Fin n, (lam ⟨0, hn⟩ - lam i) * (c i * c i) = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hcsum, mul_one, hquad, sub_self]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (sub_nonneg.mpr (hanti (Nat.zero_le i.1))) (mul_self_nonneg (c i))] at hzero
    rw [mulVec_of_sum_orthonormal heig, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases mul_eq_zero.mp (hzero i (Finset.mem_univ i)) with hlam_eq | hc_eq
    · rw [sub_eq_zero.mp hlam_eq, smul_smul, mul_comm]
    · rw [mul_self_eq_zero.mp hc_eq, zero_mul, zero_smul, smul_zero]
  · intro heigx
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq, heigx, smul_dotProduct, hx, smul_eq_mul,
      mul_one]

/-- **Rayleigh quotient minimum equality characterization.** A unit vector `x` achieves
`x ⬝ᵥ Q *ᵥ x = lam ⟨n - 1, _⟩` if and only if `x` is an eigenvector of `Q` with eigenvalue
`lam ⟨n - 1, _⟩`. -/
theorem rayleigh_eq_min_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    {u : Fin n → Fin n → ℝ} (hQ : Q.IsSymm) (hanti : Antitone lam)
    (horth : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (heig : ∀ i, Q *ᵥ u i = lam i • u i) (hn : 0 < n) {x : Fin n → ℝ}
    (hx : x ⬝ᵥ x = 1) :
    x ⬝ᵥ Q *ᵥ x = lam ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ↔
      Q *ᵥ x = lam ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ • x := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  change x ⬝ᵥ Q *ᵥ x = lam lastIdx ↔ Q *ᵥ x = lam lastIdx • x
  constructor
  · intro hmin
    obtain ⟨c, rfl⟩ := exists_orthonormal_coords hn horth x
    have hcsum : ∑ i : Fin n, c i * c i = 1 := by
      rwa [dotProduct_self_of_sum_orthonormal horth] at hx
    have hquad : ∑ i : Fin n, lam i * (c i * c i) = lam lastIdx := by
      rwa [dotProduct_mulVec_of_sum_orthonormal hQ horth heig] at hmin
    have hzero : ∑ i : Fin n, (lam i - lam lastIdx) * (c i * c i) = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hcsum, mul_one, hquad, sub_self]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (sub_nonneg.mpr (hanti (Nat.le_sub_one_of_lt i.2)))
        (mul_self_nonneg (c i))] at hzero
    rw [mulVec_of_sum_orthonormal heig, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases mul_eq_zero.mp (hzero i (Finset.mem_univ i)) with hlam_eq | hc_eq
    · rw [sub_eq_zero.mp hlam_eq, smul_smul, mul_comm]
    · rw [mul_self_eq_zero.mp hc_eq, zero_mul, zero_smul, smul_zero]
  · intro heigx
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq, heigx, smul_dotProduct, hx, smul_eq_mul,
      mul_one]

/-- **Supremum of unit-sphere Rayleigh quotients.** The supremum of `x ⬝ᵥ Q *ᵥ x` over unit
vectors `x` equals the largest eigenvalue `lam 0`. -/
theorem sSup_unit_rayleigh_eq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    {u : Fin n → Fin n → ℝ} (hQ : Q.IsSymm) (hanti : Antitone lam)
    (horth : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (heig : ∀ i, Q *ᵥ u i = lam i • u i) (hn : 0 < n) :
    sSup {r : ℝ | ∃ x : Fin n → ℝ, x ⬝ᵥ x = 1 ∧ r = x ⬝ᵥ Q *ᵥ x} = lam ⟨0, hn⟩ := by
  let idx0 : Fin n := ⟨0, hn⟩
  have hu0 : u idx0 ⬝ᵥ u idx0 = 1 := by simp [horth]
  have hmem : lam idx0 ∈ {r : ℝ | ∃ x : Fin n → ℝ, x ⬝ᵥ x = 1 ∧ r = x ⬝ᵥ Q *ᵥ x} := by
    refine ⟨u idx0, hu0, ?_⟩
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq, heig idx0, smul_dotProduct, hu0,
      smul_eq_mul, mul_one]
  have hub : ∀ r ∈ {r : ℝ | ∃ x : Fin n → ℝ, x ⬝ᵥ x = 1 ∧ r = x ⬝ᵥ Q *ᵥ x}, r ≤ lam idx0 := by
    rintro r ⟨x, hx, rfl⟩
    exact rayleigh_le_max hQ hanti horth heig hn hx
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)

/-- **Supremum of nonzero Rayleigh quotients.** The supremum of `(x ⬝ᵥ Q *ᵥ x) / (x ⬝ᵥ x)` over
nonzero vectors `x` equals the largest eigenvalue `lam 0`. -/
theorem sSup_rayleigh_eq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    {u : Fin n → Fin n → ℝ} (hQ : Q.IsSymm) (hanti : Antitone lam)
    (horth : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (heig : ∀ i, Q *ᵥ u i = lam i • u i) (hn : 0 < n) :
    sSup {r : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧ r = (x ⬝ᵥ Q *ᵥ x) / (x ⬝ᵥ x)} = lam ⟨0, hn⟩ := by
  let idx0 : Fin n := ⟨0, hn⟩
  have hu0 : u idx0 ⬝ᵥ u idx0 = 1 := by simp [horth]
  have hu0_ne : u idx0 ≠ 0 := by
    intro hzero
    rw [hzero, zero_dotProduct] at hu0
    exact zero_ne_one hu0
  have hmem :
      lam idx0 ∈ {r : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧ r = (x ⬝ᵥ Q *ᵥ x) / (x ⬝ᵥ x)} := by
    refine ⟨u idx0, hu0_ne, ?_⟩
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq, heig idx0, smul_dotProduct, hu0,
      smul_eq_mul, mul_one, div_one]
  have hub :
      ∀ r ∈ {r : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧ r = (x ⬝ᵥ Q *ᵥ x) / (x ⬝ᵥ x)}, r ≤ lam idx0 := by
    rintro r ⟨x, hx, rfl⟩
    obtain ⟨y, hy1, hy_eq⟩ := unit_rayleigh_of_ne_zero (Q := Q) hx
    rw [hy_eq]
    exact rayleigh_le_max hQ hanti horth heig hn hy1
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)

/-- **Infimum of unit-sphere Rayleigh quotients.** The infimum of `x ⬝ᵥ Q *ᵥ x` over unit
vectors `x` equals the smallest eigenvalue `lam ⟨n - 1, _⟩`. -/
theorem sInf_unit_rayleigh_eq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    {u : Fin n → Fin n → ℝ} (hQ : Q.IsSymm) (hanti : Antitone lam)
    (horth : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (heig : ∀ i, Q *ᵥ u i = lam i • u i) (hn : 0 < n) :
    sInf {r : ℝ | ∃ x : Fin n → ℝ, x ⬝ᵥ x = 1 ∧ r = x ⬝ᵥ Q *ᵥ x} =
      lam ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hulast : u lastIdx ⬝ᵥ u lastIdx = 1 := by simp [horth]
  have hmem : lam lastIdx ∈ {r : ℝ | ∃ x : Fin n → ℝ, x ⬝ᵥ x = 1 ∧ r = x ⬝ᵥ Q *ᵥ x} := by
    refine ⟨u lastIdx, hulast, ?_⟩
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq, heig lastIdx, smul_dotProduct, hulast,
      smul_eq_mul, mul_one]
  have hlb :
      ∀ r ∈ {r : ℝ | ∃ x : Fin n → ℝ, x ⬝ᵥ x = 1 ∧ r = x ⬝ᵥ Q *ᵥ x}, lam lastIdx ≤ r := by
    rintro r ⟨x, hx, rfl⟩
    exact rayleigh_min_le hQ hanti horth heig hn hx
  exact le_antisymm (csInf_le ⟨_, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

/-- **Infimum of nonzero Rayleigh quotients.** The infimum of `(x ⬝ᵥ Q *ᵥ x) / (x ⬝ᵥ x)` over
nonzero vectors `x` equals the smallest eigenvalue `lam ⟨n - 1, _⟩`. -/
theorem sInf_rayleigh_eq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    {u : Fin n → Fin n → ℝ} (hQ : Q.IsSymm) (hanti : Antitone lam)
    (horth : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (heig : ∀ i, Q *ᵥ u i = lam i • u i) (hn : 0 < n) :
    sInf {r : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧ r = (x ⬝ᵥ Q *ᵥ x) / (x ⬝ᵥ x)} =
      lam ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hulast : u lastIdx ⬝ᵥ u lastIdx = 1 := by simp [horth]
  have hulast_ne : u lastIdx ≠ 0 := by
    intro hzero
    rw [hzero, zero_dotProduct] at hulast
    exact zero_ne_one hulast
  have hmem :
      lam lastIdx ∈ {r : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧ r = (x ⬝ᵥ Q *ᵥ x) / (x ⬝ᵥ x)} := by
    refine ⟨u lastIdx, hulast_ne, ?_⟩
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq, heig lastIdx, smul_dotProduct, hulast,
      smul_eq_mul, mul_one, div_one]
  have hlb :
      ∀ r ∈ {r : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧ r = (x ⬝ᵥ Q *ᵥ x) / (x ⬝ᵥ x)}, lam lastIdx ≤ r := by
    rintro r ⟨x, hx, rfl⟩
    obtain ⟨y, hy1, hy_eq⟩ := unit_rayleigh_of_ne_zero (Q := Q) hx
    rw [hy_eq]
    exact rayleigh_min_le hQ hanti horth heig hn hy1
  exact le_antisymm (csInf_le ⟨_, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

end RayleighQuotient

/-! ### 2. von Neumann–Xia Orthogonal Trace Inequality -/

section TraceInequality

private lemma exists_convex_comb_perm_trace_orth_mul {n : ℕ} {H Q : Matrix (Fin n) (Fin n) ℝ}
    {lam sigma : Fin n → ℝ} {Uh Uq : Matrix (Fin n) (Fin n) ℝ}
    (hUh : Uhᵀ * Uh = 1) (hUq : Uqᵀ * Uq = 1)
    (hH : H = Uh * Matrix.diagonal lam * Uhᵀ) (hQ : Q = Uq * Matrix.diagonal sigma * Uqᵀ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : Xᵀ * X = 1) :
    ∃ w : Equiv.Perm (Fin n) → ℝ,
      (∀ τ, 0 ≤ w τ) ∧ ∑ τ, w τ = 1 ∧
      (H * Xᵀ * Q * X).trace = ∑ τ, w τ * ∑ i : Fin n, lam i * sigma (τ i) := by
  have hUht : Uh * Uhᵀ = 1 := mul_eq_one_comm.mp hUh
  have hUqt : Uq * Uqᵀ = 1 := mul_eq_one_comm.mp hUq
  have hXt : X * Xᵀ = 1 := mul_eq_one_comm.mp hX
  let V : Matrix (Fin n) (Fin n) ℝ := Uqᵀ * X * Uh
  have hVtV : Vᵀ * V = 1 := by
    calc
      Vᵀ * V = Uhᵀ * Xᵀ * (Uq * Uqᵀ) * X * Uh := by
        simp only [V, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = Uhᵀ * (Xᵀ * X) * Uh := by
        rw [hUqt, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hX, Matrix.mul_one, hUh]
  have hVVt : V * Vᵀ = 1 := by
    calc
      V * Vᵀ = Uqᵀ * X * (Uh * Uhᵀ) * Xᵀ * Uq := by
        simp only [V, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = Uqᵀ * (X * Xᵀ) * Uq := by
        rw [hUht, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hXt, Matrix.mul_one, hUq]
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦ V k i * V k i
  have hM : M ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i k ↦ mul_self_nonneg (V k i), fun i ↦ ?_, fun k ↦ ?_⟩
    · have hii := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i i) hVtV
      simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq, M, Matrix.of_apply] using
        hii
    · have hkk := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A k k) hVVt
      simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq, M, Matrix.of_apply] using
        hkk
  have htr : (H * Xᵀ * Q * X).trace = ∑ i : Fin n, ∑ k : Fin n, M i k * (lam i * sigma k) := by
    rw [hH, hQ]
    have hassoc :
        (Uh * Matrix.diagonal lam * Uhᵀ) * Xᵀ * (Uq * Matrix.diagonal sigma * Uqᵀ) * X =
          Uh * (Matrix.diagonal lam * Vᵀ * Matrix.diagonal sigma * (Uqᵀ * X)) := by
      simp only [V, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [hassoc, trace_mul_comm]
    have hV :
        (Matrix.diagonal lam * Vᵀ * Matrix.diagonal sigma * (Uqᵀ * X)) * Uh =
          Matrix.diagonal lam * Vᵀ * Matrix.diagonal sigma * V := by
      simp only [V, Matrix.mul_assoc]
    rw [hV]
    simp only [trace, diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, transpose_apply, M,
      Matrix.of_apply, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  obtain ⟨w, hw0, hw1, hwM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  refine ⟨w, hw0, hw1, ?_⟩
  rw [htr]
  have hM_entry : ∀ i k : Fin n,
      M i k = ∑ τ : Equiv.Perm (Fin n), if τ i = k then w τ else 0 := by
    intro i k
    have hik := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i k) hwM.symm
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, mul_ite, mul_one, mul_zero] using hik
  simp_rw [hM_entry, Finset.sum_mul]
  have hswap :
      (∑ x : Fin n, ∑ y : Fin n, ∑ τ : Equiv.Perm (Fin n),
        (if τ x = y then w τ else 0) * (lam x * sigma y)) =
        ∑ x : Fin n, ∑ τ : Equiv.Perm (Fin n), w τ * (lam x * sigma (τ x)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [← Finset.mul_sum]

/-- **Upper bound of the von Neumann–Xia orthogonal trace inequality.** For real symmetric matrices
`H = Uh * diag(lam) * Uhᵀ` and `Q = Uq * diag(sigma) * Uqᵀ` with antitone eigenvalue sequences
`lam` and `sigma`, any orthogonal matrix `X` satisfies
`(H * Xᵀ * Q * X).trace ≤ ∑ i, lam i * sigma i`. -/
theorem trace_orth_mul_le {n : ℕ} {H Q : Matrix (Fin n) (Fin n) ℝ} {lam sigma : Fin n → ℝ}
    {Uh Uq : Matrix (Fin n) (Fin n) ℝ} (hlam : Antitone lam) (hsigma : Antitone sigma)
    (hUh : Uhᵀ * Uh = 1) (hUq : Uqᵀ * Uq = 1)
    (hH : H = Uh * Matrix.diagonal lam * Uhᵀ) (hQ : Q = Uq * Matrix.diagonal sigma * Uqᵀ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : Xᵀ * X = 1) :
    (H * Xᵀ * Q * X).trace ≤ ∑ i : Fin n, lam i * sigma i := by
  obtain ⟨w, hw0, hw1, htr⟩ := exists_convex_comb_perm_trace_orth_mul hUh hUq hH hQ hX
  rw [htr]
  have hmono : Monovary lam sigma := hlam.monovary hsigma
  calc
    ∑ τ : Equiv.Perm (Fin n), w τ * ∑ i : Fin n, lam i * sigma (τ i)
      ≤ ∑ τ : Equiv.Perm (Fin n), w τ * ∑ i : Fin n, lam i * sigma i :=
        Finset.sum_le_sum fun τ _ ↦
          mul_le_mul_of_nonneg_left (hmono.sum_mul_comp_perm_le_sum_mul) (hw0 τ)
    _ = (∑ τ : Equiv.Perm (Fin n), w τ) * ∑ i : Fin n, lam i * sigma i :=
        (Finset.sum_mul _ _ _).symm
    _ = ∑ i : Fin n, lam i * sigma i := by rw [hw1, one_mul]

/-- **Lower bound of the von Neumann–Xia orthogonal trace inequality.** For real symmetric matrices
`H = Uh * diag(lam) * Uhᵀ` and `Q = Uq * diag(sigma) * Uqᵀ` with antitone eigenvalue sequences
`lam` and `sigma`, any orthogonal matrix `X` satisfies
`∑ i, lam i * sigma (Fin.rev i) ≤ (H * Xᵀ * Q * X).trace`. -/
theorem le_trace_orth_mul {n : ℕ} {H Q : Matrix (Fin n) (Fin n) ℝ} {lam sigma : Fin n → ℝ}
    {Uh Uq : Matrix (Fin n) (Fin n) ℝ} (hlam : Antitone lam) (hsigma : Antitone sigma)
    (hUh : Uhᵀ * Uh = 1) (hUq : Uqᵀ * Uq = 1)
    (hH : H = Uh * Matrix.diagonal lam * Uhᵀ) (hQ : Q = Uq * Matrix.diagonal sigma * Uqᵀ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : Xᵀ * X = 1) :
    ∑ i : Fin n, lam i * sigma (Fin.rev i) ≤ (H * Xᵀ * Q * X).trace := by
  obtain ⟨w, hw0, hw1, htr⟩ := exists_convex_comb_perm_trace_orth_mul hUh hUq hH hQ hX
  rw [htr]
  let sigmaRev : Fin n → ℝ := fun i ↦ sigma (Fin.rev i)
  have hanti : Antivary lam sigmaRev :=
    hlam.antivary fun _ _ h ↦ hsigma (Fin.rev_le_rev.mpr h)
  let revPerm : Equiv.Perm (Fin n) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  calc
    ∑ i : Fin n, lam i * sigma (Fin.rev i)
      = (∑ τ : Equiv.Perm (Fin n), w τ) * ∑ i : Fin n, lam i * sigmaRev i := by
        rw [hw1, one_mul]
    _ = ∑ τ : Equiv.Perm (Fin n), w τ * ∑ i : Fin n, lam i * sigmaRev i :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ τ : Equiv.Perm (Fin n), w τ * ∑ i : Fin n, lam i * sigma (τ i) := by
        refine Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left ?_ (hw0 τ)
        have hperm := hanti.sum_mul_le_sum_mul_comp_perm (σ := τ.trans revPerm)
        simpa only [Equiv.coe_trans, Function.comp_apply, revPerm, Equiv.coe_fn_mk, Fin.rev_rev,
          sigmaRev] using hperm

private lemma exists_sorted_eigen_decomp {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ,
      Uᵀ * U = 1 ∧
      M = U * Matrix.diagonal (fun i : Fin n ↦
        (isHermitian_iff_isSymm.mpr hM).eigenvalues₀ (i.cast (Fintype.card_fin n).symm)) * Uᵀ := by
  let hMh := isHermitian_iff_isSymm.mpr hM
  let eCard : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  let σ : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm
  let τ : Fin n ≃ Fin n := σ.trans eCard.symm
  let lam : Fin n → ℝ := fun i ↦ hMh.eigenvalues₀ (i.cast (Fintype.card_fin n).symm)
  let U₀ : Matrix (Fin n) (Fin n) ℝ := (hMh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let U : Matrix (Fin n) (Fin n) ℝ := U₀.submatrix id τ.symm
  have hU₀ : U₀ ∈ orthogonalGroup (Fin n) ℝ := hMh.eigenvectorUnitary.2
  have hU : U ∈ orthogonalGroup (Fin n) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    have hU₀t : U₀ * U₀ᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hU₀
    have h := congrArg (fun A ↦ A i j) hU₀t
    simp only [U, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq] at h ⊢
    rwa [← Equiv.sum_comp τ.symm] at h
  have hUtU : Uᵀ * U = 1 := by rwa [mem_orthogonalGroup_iff'] at hU
  have heig : ∀ k : Fin n, lam (τ k) = hMh.eigenvalues k := by
    intro k
    simp [lam, τ, σ, IsHermitian.eigenvalues, eCard]
  have hdecomp : M = U * Matrix.diagonal lam * Uᵀ := by
    have hspec : M = U₀ * Matrix.diagonal hMh.eigenvalues * U₀ᵀ := by
      simpa [U₀, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using hMh.spectral_theorem
    rw [hspec]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [U, Matrix.mul_diagonal, transpose_apply, submatrix_apply, id_eq]
    rw [← Equiv.sum_comp τ.symm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact congrArg (fun x ↦ U₀ i (τ.symm k) * x * U₀ j (τ.symm k))
      (by rw [← heig, τ.apply_symm_apply])
  exact ⟨U, hUtU, hdecomp⟩

/-- **Upper bound of the orthogonal trace inequality in terms of `eigenvalues₀`.** For real
symmetric matrices `H` and `Q` and any orthogonal matrix `X`, `(H * Xᵀ * Q * X).trace` is bounded
above by the sum of products of their sorted eigenvalues `eigenvalues₀`. -/
theorem trace_orth_mul_le_eigenvalues {n : ℕ} {H Q : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (hQ : Q.IsSymm) {X : Matrix (Fin n) (Fin n) ℝ} (hX : Xᵀ * X = 1) :
    (H * Xᵀ * Q * X).trace ≤
      ∑ i : Fin n,
        (isHermitian_iff_isSymm.mpr hH).eigenvalues₀ (i.cast (Fintype.card_fin n).symm) *
          (isHermitian_iff_isSymm.mpr hQ).eigenvalues₀ (i.cast (Fintype.card_fin n).symm) := by
  let lam : Fin n → ℝ :=
    fun i ↦ (isHermitian_iff_isSymm.mpr hH).eigenvalues₀ (i.cast (Fintype.card_fin n).symm)
  let sigma : Fin n → ℝ :=
    fun i ↦ (isHermitian_iff_isSymm.mpr hQ).eigenvalues₀ (i.cast (Fintype.card_fin n).symm)
  have hlam : Antitone lam := fun _ _ h ↦ (isHermitian_iff_isSymm.mpr hH).eigenvalues₀_antitone h
  have hsigma : Antitone sigma :=
    fun _ _ h ↦ (isHermitian_iff_isSymm.mpr hQ).eigenvalues₀_antitone h
  obtain ⟨Uh, hUh, hH_eq⟩ := exists_sorted_eigen_decomp hH
  obtain ⟨Uq, hUq, hQ_eq⟩ := exists_sorted_eigen_decomp hQ
  exact trace_orth_mul_le hlam hsigma hUh hUq hH_eq hQ_eq hX

/-- **Lower bound of the orthogonal trace inequality in terms of `eigenvalues₀`.** For real
symmetric matrices `H` and `Q` and any orthogonal matrix `X`, `(H * Xᵀ * Q * X).trace` is bounded
below by the anti-sorted sum of products of their eigenvalues `eigenvalues₀`. -/
theorem le_trace_orth_mul_eigenvalues {n : ℕ} {H Q : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (hQ : Q.IsSymm) {X : Matrix (Fin n) (Fin n) ℝ} (hX : Xᵀ * X = 1) :
    ∑ i : Fin n,
        (isHermitian_iff_isSymm.mpr hH).eigenvalues₀ (i.cast (Fintype.card_fin n).symm) *
          (isHermitian_iff_isSymm.mpr hQ).eigenvalues₀ (i.rev.cast (Fintype.card_fin n).symm) ≤
      (H * Xᵀ * Q * X).trace := by
  let lam : Fin n → ℝ :=
    fun i ↦ (isHermitian_iff_isSymm.mpr hH).eigenvalues₀ (i.cast (Fintype.card_fin n).symm)
  let sigma : Fin n → ℝ :=
    fun i ↦ (isHermitian_iff_isSymm.mpr hQ).eigenvalues₀ (i.cast (Fintype.card_fin n).symm)
  have hlam : Antitone lam := fun _ _ h ↦ (isHermitian_iff_isSymm.mpr hH).eigenvalues₀_antitone h
  have hsigma : Antitone sigma :=
    fun _ _ h ↦ (isHermitian_iff_isSymm.mpr hQ).eigenvalues₀_antitone h
  obtain ⟨Uh, hUh, hH_eq⟩ := exists_sorted_eigen_decomp hH
  obtain ⟨Uq, hUq, hQ_eq⟩ := exists_sorted_eigen_decomp hQ
  exact le_trace_orth_mul hlam hsigma hUh hUq hH_eq hQ_eq hX

end TraceInequality

/-! ### 3. Generalized Rayleigh Quotient Supremum -/

section GeneralizedRayleigh

/-- The largest real eigenvalue of a square real matrix `M`, defined as `sSup (spectrum ℝ M)`. -/
def maxRealEig {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) : ℝ :=
  sSup (spectrum ℝ M)

/-- Definitional expansion of `maxRealEig`. -/
theorem maxRealEig_def {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    maxRealEig M = sSup (spectrum ℝ M) :=
  rfl

private lemma isUnit_one_kronecker_iff {n p : ℕ} (hp : 0 < p) (K : Matrix (Fin n) (Fin n) ℝ) :
    IsUnit ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ K) ↔ IsUnit K := by
  refine ⟨fun h1K ↦ ?_, fun hK ↦ Matrix.IsUnit.kronecker isUnit_one hK⟩
  by_contra hK
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hK
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hK
  let e0 : Fin p → ℝ := Pi.single ⟨0, hp⟩ 1
  let w : Fin p × Fin n → ℝ := fun ij ↦ e0 ij.1 * v ij.2
  have hw0 : w ≠ 0 := by
    obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hv0
    intro hw
    have hw_entry := congr_fun hw (⟨0, hp⟩, j0)
    simp only [w, e0, Pi.single_eq_same, one_mul, Pi.zero_apply] at hw_entry
    exact hj0 hw_entry
  have hw_mul : ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ K) *ᵥ w = 0 := by
    rw [kronecker_mulVec_mul, one_mulVec, hv]
    ext ij
    simp
  exact ((isUnit_iff_isUnit_det _).mp h1K).ne_zero
    (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw0, hw_mul⟩)

/-- **Kronecker identity invariance of `maxRealEig`.** For `0 < p`, tensoring `M` on the left with
the `p × p` identity matrix preserves `maxRealEig`. -/
theorem maxRealEig_one_kronecker {n p : ℕ} (hp : 0 < p) (M : Matrix (Fin n) (Fin n) ℝ) :
    maxRealEig ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ M) = maxRealEig M := by
  rw [maxRealEig_def, maxRealEig_def]
  congr 1
  ext μ
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  have hsub :
      μ • (1 : Matrix (Fin p × Fin n) (Fin p × Fin n) ℝ) - (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ M =
        (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ (μ • (1 : Matrix (Fin n) (Fin n) ℝ) - M) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [kronecker_apply, Matrix.one_apply]
    by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl]
  rw [hsub, isUnit_one_kronecker_iff hp]

private lemma spectrum_inv_mul_eq_range_of_congruence {n : ℕ}
    {A B P : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hP : IsUnit P) (hPAP : Pᵀ * A * P = 1) (hPBP : Pᵀ * B * P = Matrix.diagonal d) :
    spectrum ℝ (A⁻¹ * B) = Set.range d := by
  have hP_det : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hAA : (P * Pᵀ) * A = 1 := by
    calc
      (P * Pᵀ) * A
        = (P * Pᵀ) * A * (P * P⁻¹) := by rw [mul_nonsing_inv P hP_det, Matrix.mul_one]
      _ = P * (Pᵀ * A * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P * 1 * P⁻¹ := by rw [hPAP]
      _ = 1 := by rw [Matrix.mul_one, mul_nonsing_inv P hP_det]
  have hAinv : A⁻¹ = P * Pᵀ := inv_eq_left_inv hAA
  have hAinvB : A⁻¹ * B = P * Matrix.diagonal d * P⁻¹ := by
    calc
      A⁻¹ * B
        = (P * Pᵀ) * B := by rw [hAinv]
      _ = (P * Pᵀ) * B * (P * P⁻¹) := by rw [mul_nonsing_inv P hP_det, Matrix.mul_one]
      _ = P * (Pᵀ * B * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P * Matrix.diagonal d * P⁻¹ := by rw [hPBP]
  let uP := hP.unit
  let e : Matrix (Fin n) (Fin n) ℝ ≃ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun M ↦ (uP : Matrix (Fin n) (Fin n) ℝ) * M *
        (uP⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ)
      invFun := fun M ↦ (uP⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) * M *
        (uP : Matrix (Fin n) (Fin n) ℝ)
      left_inv := fun M ↦ by simp [Matrix.mul_assoc]
      right_inv := fun M ↦ by simp [Matrix.mul_assoc]
      map_mul' := fun M N ↦ by simp [Matrix.mul_assoc]
      map_add' := fun M N ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun r ↦ by
        simp [Algebra.algebraMap_eq_smul_one] }
  have he_diag : e (Matrix.diagonal d) = A⁻¹ * B := by
    dsimp [e]
    rw [Matrix.coe_units_inv, hAinvB]
    rfl
  rw [← he_diag, AlgEquiv.spectrum_eq e]
  ext μ
  have hsub :
      μ • (1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal d =
        Matrix.diagonal (fun i ↦ μ - d i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, hsub, isUnit_diagonal, Pi.isUnit_iff]
  simp [sub_eq_zero, eq_comm]

private lemma trace_single_transpose_diagonal_single_mul {n p : ℕ}
    (i0 : Fin n) (j0 : Fin p) (v : Fin n → ℝ) (G : Matrix (Fin p) (Fin p) ℝ) :
    ((Matrix.single i0 j0 (1 : ℝ))ᵀ * Matrix.diagonal v *
      Matrix.single i0 j0 (1 : ℝ) * G).trace = v i0 * G j0 j0 := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, Matrix.diagonal_apply,
    Matrix.single_apply, ite_and, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul, mul_one]

/-- **Generalized Rayleigh quotient supremum.** For positive-definite `G` and `A` and symmetric
`B`, the supremum of `(X.vec ⬝ᵥ (G ⊗ₖ B) *ᵥ X.vec) / (X.vec ⬝ᵥ (G ⊗ₖ A) *ᵥ X.vec)` over all
nonzero `n × p` matrices `X` equals the largest real eigenvalue of `A⁻¹ * B`. -/
theorem generalized_rayleigh_iSup_eq {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {G : Matrix (Fin p) (Fin p) ℝ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) (hB : B.IsSymm) :
    sSup {r : ℝ | ∃ X : Matrix (Fin n) (Fin p) ℝ, X ≠ 0 ∧
      r = (X.vec ⬝ᵥ (G ⊗ₖ B) *ᵥ X.vec) / (X.vec ⬝ᵥ (G ⊗ₖ A) *ᵥ X.vec)} =
      maxRealEig (A⁻¹ * B) := by
  obtain ⟨P, d, hP, hPAP, hPBP⟩ := hA.exists_simultaneous_congruence_diag hB
  have hP_det : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hspec : spectrum ℝ (A⁻¹ * B) = Set.range d :=
    spectrum_inv_mul_eq_range_of_congruence hP hPAP hPBP
  let μ : ℝ := maxRealEig (A⁻¹ * B)
  have hμ_eq : μ = sSup (Set.range d) := by
    dsimp [μ]
    rw [maxRealEig_def, hspec]
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hrange_fin : (Set.range d).Finite := Set.finite_range d
  have hrange_ne : (Set.range d).Nonempty := Set.range_nonempty d
  have hd_le : ∀ i : Fin n, d i ≤ μ := fun i ↦ by
    rw [hμ_eq]
    exact le_csSup hrange_fin.bddAbove (Set.mem_range_self i)
  have hμ_mem : μ ∈ Set.range d := by
    rw [hμ_eq]
    exact IsClosed.csSup_mem hrange_fin.isClosed hrange_ne hrange_fin.bddAbove
  obtain ⟨i0, hi0⟩ := hμ_mem
  have hG_symm : G.IsSymm := hG.isHermitian.isSymm
  have hquad_B : ∀ Y : Matrix (Fin n) (Fin p) ℝ,
      (P * Y).vec ⬝ᵥ (G ⊗ₖ B) *ᵥ (P * Y).vec = (Yᵀ * Matrix.diagonal d * Y * G).trace := by
    intro Y
    rw [hG_symm.vec_dotProduct_kronecker_mulVec_vec]
    congr 1
    calc
      (P * Y)ᵀ * B * (P * Y) * G
        = Yᵀ * (Pᵀ * B * P) * Y * G := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = Yᵀ * Matrix.diagonal d * Y * G := by rw [hPBP]
  have hquad_A : ∀ Y : Matrix (Fin n) (Fin p) ℝ,
      (P * Y).vec ⬝ᵥ (G ⊗ₖ A) *ᵥ (P * Y).vec =
        (Yᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * Y * G).trace := by
    intro Y
    rw [hG_symm.vec_dotProduct_kronecker_mulVec_vec]
    congr 1
    calc
      (P * Y)ᵀ * A * (P * Y) * G
        = Yᵀ * (Pᵀ * A * P) * Y * G := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = Yᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * Y * G := by rw [hPAP]
  have hub :
      ∀ r ∈ {r : ℝ | ∃ X : Matrix (Fin n) (Fin p) ℝ, X ≠ 0 ∧
        r = (X.vec ⬝ᵥ (G ⊗ₖ B) *ᵥ X.vec) / (X.vec ⬝ᵥ (G ⊗ₖ A) *ᵥ X.vec)}, r ≤ μ := by
    rintro r ⟨X, hX, rfl⟩
    let Y : Matrix (Fin n) (Fin p) ℝ := P⁻¹ * X
    have hPY : P * Y = X := by
      rw [← Matrix.mul_assoc, mul_nonsing_inv P hP_det, Matrix.one_mul]
    have hY : Y ≠ 0 := by
      intro hY0
      apply hX
      rw [← hPY, hY0, Matrix.mul_zero]
    rw [← hPY, hquad_B Y, hquad_A Y]
    have hden : 0 < (Yᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * Y * G).trace :=
      Matrix.PosDef.trace_transpose_mul_mul_mul_pos Matrix.PosDef.one hG hY
    have hdiff :
        μ * (Yᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * Y * G).trace -
            (Yᵀ * Matrix.diagonal d * Y * G).trace =
          (Yᵀ * Matrix.diagonal (fun i ↦ μ - d i) * Y * G).trace := by
      have hdiag : μ • (1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal d =
          Matrix.diagonal (fun i ↦ μ - d i) := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      calc
        μ * (Yᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * Y * G).trace -
            (Yᵀ * Matrix.diagonal d * Y * G).trace
          = (μ • (Yᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * Y * G) -
              Yᵀ * Matrix.diagonal d * Y * G).trace := by
            rw [trace_sub, trace_smul, smul_eq_mul]
        _ = (Yᵀ * (μ • (1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal d) * Y * G).trace := by
            congr 1
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = (Yᵀ * Matrix.diagonal (fun i ↦ μ - d i) * Y * G).trace := by rw [hdiag]
    have hpsd : (Matrix.diagonal (fun i ↦ μ - d i)).PosSemidef :=
      PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hd_le i)
    have hnonneg : 0 ≤ (Yᵀ * Matrix.diagonal (fun i ↦ μ - d i) * Y * G).trace :=
      Matrix.PosSemidef.trace_transpose_mul_mul_mul_nonneg hpsd hG.posSemidef Y
    have hnum_le :
        (Yᵀ * Matrix.diagonal d * Y * G).trace ≤
          μ * (Yᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * Y * G).trace := by
      linarith
    exact (div_le_iff₀ hden).mpr hnum_le
  let j0 : Fin p := ⟨0, hp⟩
  let Y0 : Matrix (Fin n) (Fin p) ℝ := Matrix.single i0 j0 1
  have hY0 : Y0 ≠ 0 := by
    intro hzero
    have h01 := congrArg (fun M : Matrix (Fin n) (Fin p) ℝ ↦ M i0 j0) hzero
    simp only [Y0, Matrix.single_apply, and_self, ↓reduceIte, Matrix.zero_apply] at h01
    exact one_ne_zero h01
  have hX0 : P * Y0 ≠ 0 := by
    intro hzero
    apply hY0
    calc
      Y0 = (P⁻¹ * P) * Y0 := by rw [nonsing_inv_mul P hP_det, Matrix.one_mul]
      _ = P⁻¹ * (P * Y0) := Matrix.mul_assoc P⁻¹ P Y0
      _ = 0 := by rw [hzero, Matrix.mul_zero]
  have hmem :
      μ ∈ {r : ℝ | ∃ X : Matrix (Fin n) (Fin p) ℝ, X ≠ 0 ∧
        r = (X.vec ⬝ᵥ (G ⊗ₖ B) *ᵥ X.vec) / (X.vec ⬝ᵥ (G ⊗ₖ A) *ᵥ X.vec)} := by
    refine ⟨P * Y0, hX0, ?_⟩
    rw [hquad_B Y0, hquad_A Y0]
    have hnum : (Y0ᵀ * Matrix.diagonal d * Y0 * G).trace = μ * G j0 j0 := by
      rw [trace_single_transpose_diagonal_single_mul i0 j0 d G, hi0]
    have hden : (Y0ᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * Y0 * G).trace = G j0 j0 := by
      have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ ↦ 1) := diagonal_one.symm
      rw [h1, trace_single_transpose_diagonal_single_mul i0 j0 (fun _ ↦ 1) G, one_mul]
    rw [hnum, hden, mul_div_cancel_right₀ μ (hG.diag_pos (i := j0)).ne']
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)

end GeneralizedRayleigh

end Papers.arxiv_2411_09187
