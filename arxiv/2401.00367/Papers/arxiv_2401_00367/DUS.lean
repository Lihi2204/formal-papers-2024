module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven W. Su, "Special Stable Matrices and
   Their Non-square Counterpart", arXiv:2401.00367, https://arxiv.org/abs/2401.00367. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00367.Defs

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Topology.Instances.Matrix

/-!
# Decentralized Unconditional Stability for Non-Square Systems

This module formalizes the decentralized unconditional stability (DUS) sufficient condition for
proper, asymptotically stable finite-dimensional linear time-invariant plants `(F, G, C, D)` under
distributed integral feedback (`closedLoopPlant`, `closedLoopPlantComplex`) in Lean with standard
axioms:

1. **Complex-matrix stability predicates and eigenvector bridges**: `IsHurwitzStableC`,
   `IsPosStableC`, compatibility with real `Matrix.IsHurwitzStable` and `IsPosStable`
   (`isHurwitzStableC_map_iff`, `isPosStableC_map_iff`), and eigenvector characterizations
   (`isHurwitzStableC_iff_forall_eigenvector`, `isPosStableC_iff_forall_eigenvector`).
2. **Complex block-diagonal non-square D-stability and closed-loop plant**: `IsBlockDiagComplex`,
   `IsNonSquareDStableComplex`, and `closedLoopPlantComplex`.
3. **Schur-complement stabilization and DUS theorem**: `dus_stabilization_of_isPosStable_complex`,
   `dus_stabilization_of_isPosStable`, `theorem1_dus_complex`, and `theorem1_dus`, proved via a
   compactness and Schur-complement transfer-function argument at the low-gain limit `ε → 0⁺`.

## Main declarations

* `Papers.«arxiv-2401.00367».IsHurwitzStableC`, `Papers.«arxiv-2401.00367».IsPosStableC`,
  `Papers.«arxiv-2401.00367».isHurwitzStableC_map_iff`,
  `Papers.«arxiv-2401.00367».isPosStableC_map_iff`,
  `Papers.«arxiv-2401.00367».isHurwitzStableC_iff_forall_eigenvector`,
  `Papers.«arxiv-2401.00367».isPosStableC_iff_forall_eigenvector`.
* `Papers.«arxiv-2401.00367».IsBlockDiagComplex`,
  `Papers.«arxiv-2401.00367».IsNonSquareDStableComplex`,
  `Papers.«arxiv-2401.00367».closedLoopPlantComplex`.
* `Papers.«arxiv-2401.00367».dus_stabilization_of_isPosStable_complex`,
  `Papers.«arxiv-2401.00367».dus_stabilization_of_isPosStable`,
  `Papers.«arxiv-2401.00367».theorem1_dus_complex`,
  `Papers.«arxiv-2401.00367».theorem1_dus`.

## Source correspondence

* `VO2.tex`: Theorem `1` (`\label{theorem1}`), Equation `(1)`
  (`\label{suf_con}`).
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2401_00367

/-! ### 1. Complex-Matrix Stability Predicates and Eigenvalue Bridges -/

section ComplexStability

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A complex square matrix `M : Matrix κ κ ℂ` is **Hurwitz stable** if every complex root of its
characteristic polynomial has strictly negative real part. -/
def IsHurwitzStableC (M : Matrix κ κ ℂ) : Prop :=
  ∀ z : ℂ, M.charpoly.eval z = 0 → z.re < 0

/-- Definitional unfolding of `IsHurwitzStableC`. -/
theorem isHurwitzStableC_def (M : Matrix κ κ ℂ) :
    IsHurwitzStableC M = (∀ z : ℂ, M.charpoly.eval z = 0 → z.re < 0) := rfl

/-- Characterization of `IsHurwitzStableC`. -/
@[simp, grind =]
theorem isHurwitzStableC_iff {M : Matrix κ κ ℂ} :
    IsHurwitzStableC M ↔ ∀ z : ℂ, M.charpoly.eval z = 0 → z.re < 0 := Iff.rfl

/-- A complex square matrix `M : Matrix κ κ ℂ` is **positive stable** if every complex root of its
characteristic polynomial has strictly positive real part. -/
def IsPosStableC (M : Matrix κ κ ℂ) : Prop :=
  ∀ z : ℂ, M.charpoly.eval z = 0 → 0 < z.re

/-- Definitional unfolding of `IsPosStableC`. -/
theorem isPosStableC_def (M : Matrix κ κ ℂ) :
    IsPosStableC M = (∀ z : ℂ, M.charpoly.eval z = 0 → 0 < z.re) := rfl

/-- Characterization of `IsPosStableC`. -/
@[simp, grind =]
theorem isPosStableC_iff {M : Matrix κ κ ℂ} :
    IsPosStableC M ↔ ∀ z : ℂ, M.charpoly.eval z = 0 → 0 < z.re := Iff.rfl

/-- Compatibility between complex Hurwitz stability of `M.map (algebraMap ℝ ℂ)` and real Hurwitz
stability `Matrix.IsHurwitzStable M`. -/
theorem isHurwitzStableC_map_iff (M : Matrix κ κ ℝ) :
    IsHurwitzStableC (M.map (algebraMap ℝ ℂ)) ↔ M.IsHurwitzStable := by
  simp only [isHurwitzStableC_iff, Matrix.isHurwitzStable_def, Matrix.charpoly_map,
    Polynomial.eval_map_algebraMap]

/-- Compatibility between complex positive stability of `M.map (algebraMap ℝ ℂ)` and real positive
stability `IsPosStable M`. -/
theorem isPosStableC_map_iff (M : Matrix κ κ ℝ) :
    IsPosStableC (M.map (algebraMap ℝ ℂ)) ↔ IsPosStable M := by
  simp only [isPosStableC_iff, isPosStable_iff, Matrix.charpoly_map,
    Polynomial.eval_map_algebraMap]

private lemma charpoly_eval_eq_zero_iff_exists_eigenvector (M : Matrix κ κ ℂ) (z : ℂ) :
    M.charpoly.eval z = 0 ↔ ∃ v : κ → ℂ, v ≠ 0 ∧ M *ᵥ v = z • v := by
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]

/-- Eigenvector characterization of `IsHurwitzStableC`: every complex eigenpair `(z, v)` with
`v ≠ 0` and `M *ᵥ v = z • v` satisfies `z.re < 0`. -/
theorem isHurwitzStableC_iff_forall_eigenvector (M : Matrix κ κ ℂ) :
    IsHurwitzStableC M ↔
      ∀ (z : ℂ) (v : κ → ℂ), v ≠ 0 → M *ᵥ v = z • v → z.re < 0 := by
  constructor
  · intro hM z v hv hmv
    exact hM z ((charpoly_eval_eq_zero_iff_exists_eigenvector M z).2 ⟨v, hv, hmv⟩)
  · intro heig z hz
    obtain ⟨v, hv, hmv⟩ := (charpoly_eval_eq_zero_iff_exists_eigenvector M z).1 hz
    exact heig z v hv hmv

/-- Eigenvector characterization of `IsPosStableC`: every complex eigenpair `(z, v)` with
`v ≠ 0` and `M *ᵥ v = z • v` satisfies `0 < z.re`. -/
theorem isPosStableC_iff_forall_eigenvector (M : Matrix κ κ ℂ) :
    IsPosStableC M ↔
      ∀ (z : ℂ) (v : κ → ℂ), v ≠ 0 → M *ᵥ v = z • v → 0 < z.re := by
  constructor
  · intro hM z v hv hmv
    exact hM z ((charpoly_eval_eq_zero_iff_exists_eigenvector M z).2 ⟨v, hv, hmv⟩)
  · intro heig z hz
    obtain ⟨v, hv, hmv⟩ := (charpoly_eval_eq_zero_iff_exists_eigenvector M z).1 hz
    exact heig z v hv hmv

private lemma det_smul_one_sub_ne_zero_of_isHurwitzStableC {M : Matrix κ κ ℂ}
    (hM : IsHurwitzStableC M) {z : ℂ} (hz : 0 ≤ z.re) : (z • (1 : Matrix κ κ ℂ) - M).det ≠ 0 := by
  intro hdet
  have heval : M.charpoly.eval z = 0 := by
    rw [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
    exact hdet
  exact absurd (hM z heval) (not_lt.2 hz)

private lemma det_ne_zero_of_isHurwitzStable {M : Matrix κ κ ℝ}
    (hM : M.IsHurwitzStable) : M.det ≠ 0 := by
  intro hdet
  have hzero : Polynomial.aeval (0 : ℂ) M.charpoly = 0 := by
    have hae : Polynomial.aeval (0 : ℂ) M.charpoly = (M.map (algebraMap ℝ ℂ)).charpoly.eval 0 := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    have hmap : (M.map (algebraMap ℝ ℂ)).det = algebraMap ℝ ℂ M.det := by
      simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (algebraMap ℝ ℂ) M).symm
    rw [hae, Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg, hmap, hdet, map_zero,
      mul_zero]
  have hlt := (Matrix.isHurwitzStable_def M).mp hM 0 hzero
  simp at hlt

end ComplexStability

/-! ### 2. Complex Block-Diagonal Gain and Closed-Loop State Matrix -/

section ComplexPlantDefs

/-- Predicate expressing that a complex matrix `K : Matrix (Fin n) (Fin m) ℂ` has the
block-diagonal structure associated with input partition `p` (`∑ i, p i = n`), i.e., all entries
outside the `i`-th row block in column `i` vanish. -/
def IsBlockDiagComplex {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (K : Matrix (Fin n) (Fin m) ℂ) : Prop :=
  ∀ (i c : Fin m) (r : Fin (p i)), i ≠ c → K (blockEquiv p hsum ⟨i, r⟩) c = 0

/-- Definitional unfolding of `IsBlockDiagComplex`. -/
theorem isBlockDiagComplex_def {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (K : Matrix (Fin n) (Fin m) ℂ) :
    IsBlockDiagComplex p hsum K =
      (∀ (i c : Fin m) (r : Fin (p i)), i ≠ c → K (blockEquiv p hsum ⟨i, r⟩) c = 0) := rfl

/-- Characterization of `IsBlockDiagComplex`. -/
@[simp, grind =]
theorem isBlockDiagComplex_iff {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (K : Matrix (Fin n) (Fin m) ℂ) :
    IsBlockDiagComplex p hsum K ↔
      ∀ (i c : Fin m) (r : Fin (p i)), i ≠ c → K (blockEquiv p hsum ⟨i, r⟩) c = 0 := Iff.rfl

/-- Complex-gain non-square D-stability-like condition for a real steady-state matrix `A` with
respect to complex block-diagonal gain `K` (and partition `p`): for every nonnegative diagonal
scaling `E` and every active nonempty channel subset `J`, the principal submatrix `[A E K]_J` is
positive stable. -/
def IsNonSquareDStableComplex {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (K : Matrix (Fin n) (Fin m) ℂ) : Prop :=
  IsBlockDiagComplex p hsum K ∧
    ∀ (E : Fin n → ℝ), (∀ r, 0 ≤ E r) →
      ∀ (J : Finset (Fin m)), IsActiveChannels p hsum E J →
        IsPosStableC
          (principalSubmatrix
            (A.map (algebraMap ℝ ℂ) * Matrix.diagonal (fun r ↦ (E r : ℂ)) * K) J)

/-- Definitional unfolding of `IsNonSquareDStableComplex`. -/
theorem isNonSquareDStableComplex_def {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (K : Matrix (Fin n) (Fin m) ℂ) :
    IsNonSquareDStableComplex p hsum A K =
      (IsBlockDiagComplex p hsum K ∧
        ∀ (E : Fin n → ℝ), (∀ r, 0 ≤ E r) →
          ∀ (J : Finset (Fin m)), IsActiveChannels p hsum E J →
            IsPosStableC
              (principalSubmatrix
                (A.map (algebraMap ℝ ℂ) * Matrix.diagonal (fun r ↦ (E r : ℂ)) * K) J)) := rfl

/-- Characterization of `IsNonSquareDStableComplex`. -/
@[simp, grind =]
theorem isNonSquareDStableComplex_iff {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (K : Matrix (Fin n) (Fin m) ℂ) :
    IsNonSquareDStableComplex p hsum A K ↔
      (IsBlockDiagComplex p hsum K ∧
        ∀ (E : Fin n → ℝ), (∀ r, 0 ≤ E r) →
          ∀ (J : Finset (Fin m)), IsActiveChannels p hsum E J →
            IsPosStableC
              (principalSubmatrix
                (A.map (algebraMap ℝ ℂ) * Matrix.diagonal (fun r ↦ (E r : ℂ)) * K) J)) := Iff.rfl

/-- Real non-square D-stability embeds into the complex-gain non-square D-stability predicate via
entrywise inclusion `ℝ →+* ℂ`. -/
theorem isNonSquareDStableComplex_map {m n : ℕ} {p : Fin m → ℕ} {hsum : ∑ i, p i = n}
    {A : Matrix (Fin m) (Fin n) ℝ} {K : Matrix (Fin n) (Fin m) ℝ}
    (hK : IsNonSquareDStable p hsum A K) :
    IsNonSquareDStableComplex p hsum A (K.map (algebraMap ℝ ℂ)) := by
  refine ⟨fun i c r hic ↦ by simp [hK.1 i c r hic], fun E hE J hJ ↦ ?_⟩
  have hpos : IsPosStable (principalSubmatrix (A * Matrix.diagonal E * K) J) := hK.2.2 E hE J hJ
  have hmap :
      (principalSubmatrix (A * Matrix.diagonal E * K) J).map (algebraMap ℝ ℂ) =
        principalSubmatrix
          (A.map (algebraMap ℝ ℂ) * Matrix.diagonal (fun r ↦ (E r : ℂ)) *
            K.map (algebraMap ℝ ℂ)) J := by
    ext i j
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  rw [← hmap]
  exact (isPosStableC_map_iff _).2 hpos

/-- Complex-gain closed-loop state matrix `M(ε)` of the real plant `(F, G, C, D)` coupled to
distributed integral feedback on active channels `J : Finset (Fin m)` with complex block-diagonal
gain matrix `K : Matrix (Fin n) (Fin m) ℂ`, real channel weights `E : Fin n → ℝ`, and scalar
integral gain `ε : ℝ`. -/
noncomputable def closedLoopPlantComplex {ι : Type*} {m n : ℕ}
    (F : Matrix ι ι ℝ) (G : Matrix ι (Fin n) ℝ) (C : Matrix (Fin m) ι ℝ)
    (D : Matrix (Fin m) (Fin n) ℝ) (E : Fin n → ℝ) (K : Matrix (Fin n) (Fin m) ℂ)
    (J : Finset (Fin m)) (ε : ℝ) : Matrix (ι ⊕ J) (ι ⊕ J) ℂ :=
  let Fc : Matrix ι ι ℂ := F.map (algebraMap ℝ ℂ)
  let Gc : Matrix ι (Fin n) ℂ := G.map (algebraMap ℝ ℂ)
  let Cc : Matrix (Fin m) ι ℂ := C.map (algebraMap ℝ ℂ)
  let Dc : Matrix (Fin m) (Fin n) ℂ := D.map (algebraMap ℝ ℂ)
  let ekJ : Matrix (Fin n) J ℂ :=
    (Matrix.diagonal (fun r ↦ (E r : ℂ)) * K).submatrix id Subtype.val
  let cJ : Matrix J ι ℂ := Cc.submatrix Subtype.val id
  let dJ : Matrix J (Fin n) ℂ := Dc.submatrix Subtype.val id
  Matrix.fromBlocks Fc (-(Gc * ekJ)) ((ε : ℂ) • cJ) (-((ε : ℂ) • (dJ * ekJ)))

/-- Definitional unfolding of `closedLoopPlantComplex`. -/
theorem closedLoopPlantComplex_def {ι : Type*} {m n : ℕ}
    (F : Matrix ι ι ℝ) (G : Matrix ι (Fin n) ℝ) (C : Matrix (Fin m) ι ℝ)
    (D : Matrix (Fin m) (Fin n) ℝ) (E : Fin n → ℝ) (K : Matrix (Fin n) (Fin m) ℂ)
    (J : Finset (Fin m)) (ε : ℝ) :
    closedLoopPlantComplex F G C D E K J ε =
      Matrix.fromBlocks (F.map (algebraMap ℝ ℂ))
        (-(G.map (algebraMap ℝ ℂ) *
          (Matrix.diagonal (fun r ↦ (E r : ℂ)) * K).submatrix id Subtype.val))
        ((ε : ℂ) • (C.map (algebraMap ℝ ℂ)).submatrix Subtype.val id)
        (-((ε : ℂ) • ((D.map (algebraMap ℝ ℂ)).submatrix Subtype.val id *
          (Matrix.diagonal (fun r ↦ (E r : ℂ)) * K).submatrix id Subtype.val))) := rfl

/-- When the feedback gain `K` is real, the complex embedding of `closedLoopPlant` coincides with
`closedLoopPlantComplex`. -/
theorem closedLoopPlantComplex_map_eq {ι : Type*} {m n : ℕ}
    (F : Matrix ι ι ℝ) (G : Matrix ι (Fin n) ℝ) (C : Matrix (Fin m) ι ℝ)
    (D : Matrix (Fin m) (Fin n) ℝ) (E : Fin n → ℝ) (K : Matrix (Fin n) (Fin m) ℝ)
    (J : Finset (Fin m)) (ε : ℝ) :
    (closedLoopPlant F G C D E K J ε).map (algebraMap ℝ ℂ) =
      closedLoopPlantComplex F G C D E (K.map (algebraMap ℝ ℂ)) J ε := by
  rw [closedLoopPlant_def, closedLoopPlantComplex_def]
  ext (i | i) (j | j) <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply]

end ComplexPlantDefs

/-! ### 3. Low-Gain Schur-Complement Stabilization and Theorem 1 -/

section StabilizationProofs

private lemma continuous_closedLoopPlantComplex {ι : Type*} {m n : ℕ}
    (F : Matrix ι ι ℝ) (G : Matrix ι (Fin n) ℝ) (C : Matrix (Fin m) ι ℝ)
    (D : Matrix (Fin m) (Fin n) ℝ) (E : Fin n → ℝ) (K : Matrix (Fin n) (Fin m) ℂ)
    (J : Finset (Fin m)) :
    Continuous (closedLoopPlantComplex F G C D E K J) := by
  refine continuous_matrix fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j <;> simp only [closedLoopPlantComplex,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  · exact continuous_const
  · exact continuous_const
  · exact Complex.continuous_ofReal.mul continuous_const
  · exact (Complex.continuous_ofReal.mul continuous_const).neg

private lemma norm_closedLoopPlantComplex_entry_le {ι : Type*} {m n : ℕ}
    (F : Matrix ι ι ℝ) (G : Matrix ι (Fin n) ℝ) (C : Matrix (Fin m) ι ℝ)
    (D : Matrix (Fin m) (Fin n) ℝ) (E : Fin n → ℝ) (K : Matrix (Fin n) (Fin m) ℂ)
    (J : Finset (Fin m)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (i j : ι ⊕ J) :
    ‖closedLoopPlantComplex F G C D E K J ε i j‖ ≤
      ‖closedLoopPlantComplex F G C D E K J 1 i j‖ := by
  have hεabs : |ε| ≤ 1 := abs_le.2 ⟨by linarith, hε1⟩
  rcases i with i | i <;> rcases j with j | j <;> simp only [closedLoopPlantComplex,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
    Complex.ofReal_one, one_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  · exact le_rfl
  · exact le_rfl
  · exact mul_le_of_le_one_left (norm_nonneg _) hεabs
  · exact mul_le_of_le_one_left (norm_nonneg _) hεabs

private lemma charpoly_eval_tendsto_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : ℕ → Matrix κ κ ℂ} {A₀ : Matrix κ κ ℂ} {s : ℕ → ℂ} {s₀ : ℂ}
    (hA : Tendsto A atTop (𝓝 A₀)) (hs : Tendsto s atTop (𝓝 s₀))
    (hzero : ∀ k, (A k).charpoly.eval (s k) = 0) :
    A₀.charpoly.eval s₀ = 0 := by
  let N : ℕ := Fintype.card κ
  have hsum (M : Matrix κ κ ℂ) (z : ℂ) :
      M.charpoly.eval z = ∑ d ∈ Finset.range (N + 1), M.charpoly.coeff d * z ^ d := by
    have hdeg : M.charpoly.natDegree < N + 1 := by
      rw [Matrix.charpoly_natDegree_eq_dim]
      exact Nat.lt_succ_self N
    conv_lhs => rw [M.charpoly.as_sum_range_C_mul_X_pow' hdeg]
    simp [Polynomial.eval_finsetSum]
  have htend :
      Tendsto (fun k ↦ ∑ d ∈ Finset.range (N + 1), (A k).charpoly.coeff d * (s k) ^ d)
        atTop (𝓝 (∑ d ∈ Finset.range (N + 1), A₀.charpoly.coeff d * s₀ ^ d)) := by
    refine tendsto_finsetSum _ fun d _ ↦ ?_
    exact ((Matrix.continuous_charpoly_coeff d).continuousAt.tendsto.comp hA).mul (hs.pow d)
  have htend' : Tendsto (fun k ↦ (A k).charpoly.eval (s k)) atTop (𝓝 (A₀.charpoly.eval s₀)) := by
    simpa only [← hsum] using htend
  have hconst : Tendsto (fun k ↦ (A k).charpoly.eval (s k)) atTop (𝓝 0) := by
    simpa only [hzero] using tendsto_const_nhds
  exact tendsto_nhds_unique htend' hconst

private lemma neg_inv_real_map_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ} (hF : F.IsHurwitzStable) :
    ((0 : ℂ) • (1 : Matrix ι ι ℂ) - F.map (algebraMap ℝ ℂ))⁻¹ =
      -(F⁻¹.map (algebraMap ℝ ℂ)) := by
  have hFdet : F.det ≠ 0 := det_ne_zero_of_isHurwitzStable hF
  have hFinv : F * F⁻¹ = 1 := Matrix.mul_nonsing_inv F (isUnit_iff_ne_zero.2 hFdet)
  refine Matrix.inv_eq_right_inv ?_
  calc
    ((0 : ℂ) • (1 : Matrix ι ι ℂ) - F.map (algebraMap ℝ ℂ)) * -(F⁻¹.map (algebraMap ℝ ℂ)) =
        (F.map (algebraMap ℝ ℂ)) * (F⁻¹.map (algebraMap ℝ ℂ)) := by
      simp
    _ = (F * F⁻¹).map (algebraMap ℝ ℂ) := by
      ext i j
      simp [Matrix.mul_apply]
    _ = 1 := by
      rw [hFinv]
      ext i j
      simp [Matrix.one_apply, apply_ite]

private lemma transferMatrix_zero_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ}
    {F : Matrix ι ι ℝ} {G : Matrix ι (Fin n) ℝ} {C : Matrix (Fin m) ι ℝ}
    {D : Matrix (Fin m) (Fin n) ℝ} (hF : F.IsHurwitzStable)
    (E : Fin n → ℝ) (K : Matrix (Fin n) (Fin m) ℂ) (J : Finset (Fin m)) :
    ((D.map (algebraMap ℝ ℂ)).submatrix Subtype.val id +
        (C.map (algebraMap ℝ ℂ)).submatrix Subtype.val id *
          ((0 : ℂ) • (1 : Matrix ι ι ℂ) - F.map (algebraMap ℝ ℂ))⁻¹ *
            G.map (algebraMap ℝ ℂ)) *
        (Matrix.diagonal (fun r ↦ (E r : ℂ)) * K).submatrix id Subtype.val =
      principalSubmatrix
        ((steadyStateGain F G C D).map (algebraMap ℝ ℂ) *
          Matrix.diagonal (fun r ↦ (E r : ℂ)) * K) J := by
  have hL :
      D.map (algebraMap ℝ ℂ) +
        C.map (algebraMap ℝ ℂ) * (-(F⁻¹.map (algebraMap ℝ ℂ))) * G.map (algebraMap ℝ ℂ) =
      (steadyStateGain F G C D).map (algebraMap ℝ ℂ) := by
    rw [steadyStateGain_def]
    ext i r
    simp [Matrix.mul_apply, sub_eq_add_neg]
  have hsub :
      (D.map (algebraMap ℝ ℂ)).submatrix (Subtype.val : J → Fin m) id +
        (C.map (algebraMap ℝ ℂ)).submatrix (Subtype.val : J → Fin m) id *
          (-(F⁻¹.map (algebraMap ℝ ℂ))) * G.map (algebraMap ℝ ℂ) =
      ((steadyStateGain F G C D).map (algebraMap ℝ ℂ)).submatrix (Subtype.val : J → Fin m) id := by
    rw [← hL]
    ext i r
    simp [Matrix.mul_apply]
  rw [neg_inv_real_map_eq hF, hsub,
    Matrix.mul_assoc ((steadyStateGain F G C D).map (algebraMap ℝ ℂ))]
  ext i j
  simp [Matrix.mul_apply]

private lemma neg_Fc_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ} (hF : F.IsHurwitzStable) :
    ((0 : ℂ) • (1 : Matrix ι ι ℂ) - F.map (algebraMap ℝ ℂ)).det ≠ 0 := by
  have hFdet : F.det ≠ 0 := det_ne_zero_of_isHurwitzStable hF
  have hmap : (F.map (algebraMap ℝ ℂ)).det = algebraMap ℝ ℂ F.det := by
    simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (algebraMap ℝ ℂ) F).symm
  rw [zero_smul, zero_sub, Matrix.det_neg, hmap]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by simp [hFdet])

private lemma row_sum_bounded {J : Type*} [Fintype J] {M : ℕ → Matrix J J ℂ} {M₀ : Matrix J J ℂ}
    (hM : Tendsto M atTop (𝓝 M₀)) :
    ∃ B : ℝ, ∀ k : ℕ, ∀ i₀ : J, ∑ j : J, ‖M k i₀ j‖ ≤ B := by
  have hM_ev : ∀ᶠ k in atTop, ∀ i j : J, ‖M k i j - M₀ i j‖ ≤ 1 := by
    refine Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦ ?_
    have hij : Tendsto (fun k ↦ M k i j) atTop (𝓝 (M₀ i j)) :=
      (continuous_id.matrix_elem i j).continuousAt.tendsto.comp hM
    filter_upwards [Metric.tendsto_nhds.1 hij 1 one_pos] with k hk
    exact (Complex.dist_eq _ _ ▸ hk).le
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hM_ev
  let B₀ : ℝ := ∑ i : J, ∑ j : J, (‖M₀ i j‖ + 1)
  let B₁ : ℝ := ∑ r ∈ Finset.range N, ∑ i : J, ∑ j : J, ‖M r i j‖
  refine ⟨max B₀ B₁, fun k i₀ ↦ ?_⟩
  by_cases hk : N ≤ k
  · calc
      ∑ j : J, ‖M k i₀ j‖ ≤ ∑ j : J, (‖M₀ i₀ j‖ + 1) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc
          ‖M k i₀ j‖ = ‖M₀ i₀ j + (M k i₀ j - M₀ i₀ j)‖ := by ring_nf
          _ ≤ ‖M₀ i₀ j‖ + ‖M k i₀ j - M₀ i₀ j‖ := norm_add_le _ _
          _ ≤ ‖M₀ i₀ j‖ + 1 := add_le_add_right (hN k hk i₀ j) _
      _ ≤ B₀ := Finset.single_le_sum
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ add_nonneg (norm_nonneg _) zero_le_one)
        (Finset.mem_univ i₀)
      _ ≤ max B₀ B₁ := le_max_left _ _
  · have hklt : k ∈ Finset.range N := Finset.mem_range.2 (Nat.lt_of_not_ge hk)
    refine le_trans ?_ (le_max_right B₀ B₁)
    calc
      ∑ j : J, ‖M k i₀ j‖ ≤ ∑ i : J, ∑ j : J, ‖M k i j‖ :=
        Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _)
          (Finset.mem_univ i₀)
      _ ≤ B₁ :=
        Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun i _ ↦
          Finset.sum_nonneg fun j _ ↦ norm_nonneg _) hklt

/-- **Low-gain Schur-complement stabilization (complex-gain form).** Given an asymptotically
stable real plant `(F, G, C, D)` (`F.IsHurwitzStable`), real diagonal weights `E`, complex gain
`K`, and loop subset `J` such that the compressed transfer matrix `[A(0) E K]_J` is positive
stable (`IsPosStableC`), there exists `ε₀ > 0` such that the closed-loop state matrix
`closedLoopPlantComplex F G C D E K J ε` is Hurwitz stable for every `ε ∈ (0, ε₀)`. -/
theorem dus_stabilization_of_isPosStable_complex
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ}
    {F : Matrix ι ι ℝ} {G : Matrix ι (Fin n) ℝ} {C : Matrix (Fin m) ι ℝ}
    {D : Matrix (Fin m) (Fin n) ℝ} (hF : F.IsHurwitzStable)
    (E : Fin n → ℝ) (K : Matrix (Fin n) (Fin m) ℂ) (J : Finset (Fin m))
    (hAEK : IsPosStableC
      (principalSubmatrix
        ((steadyStateGain F G C D).map (algebraMap ℝ ℂ) *
          Matrix.diagonal (fun r ↦ (E r : ℂ)) * K) J)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      IsHurwitzStableC (closedLoopPlantComplex F G C D E K J ε) := by
  classical
  by_contra hno
  push Not at hno
  have hex : ∀ k : ℕ, ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)),
      ¬ IsHurwitzStableC (closedLoopPlantComplex F G C D E K J ε) :=
    fun k ↦ hno (1 / ((k : ℝ) + 1)) (by positivity)
  choose ε hε_mem hε_not using hex
  have heig : ∀ k : ℕ, ∃ s : ℂ, ∃ v : (ι ⊕ J) → ℂ,
      v ≠ 0 ∧ 0 ≤ s.re ∧ closedLoopPlantComplex F G C D E K J (ε k) *ᵥ v = s • v := by
    intro k
    have hnot := hε_not k
    rw [isHurwitzStableC_iff_forall_eigenvector] at hnot
    push Not at hnot
    obtain ⟨s, v, hv, hmv, hsre⟩ := hnot
    exact ⟨s, v, hv, hsre, hmv⟩
  choose s v hv_ne hs_re hmv using heig
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ (hε_mem k).1
  have hε_lt : ∀ k, ε k < 1 / ((k : ℝ) + 1) := fun k ↦ (hε_mem k).2
  have hε_le_one : ∀ k, ε k ≤ 1 := by
    intro k
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (hε_lt k).le.trans (div_le_one_of_le₀ hk (by positivity))
  let R : ℝ := ∑ i : ι ⊕ J, ∑ j : ι ⊕ J, ‖closedLoopPlantComplex F G C D E K J 1 i j‖
  have hs_bound : ∀ k : ℕ, s k ∈ Metric.closedBall (0 : ℂ) R := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (hv_ne k)
    have : Nonempty (ι ⊕ J) := ⟨i₀⟩
    obtain ⟨⟨i_max, hi_max⟩, _⟩ := IsGreatest.pi_norm (v k)
    have hv_pos : 0 < ‖v k‖ := norm_pos_iff.2 (hv_ne k)
    have hi_pos : 0 < ‖v k i_max‖ := lt_of_lt_of_eq hv_pos hi_max.symm
    have hrow : s k * v k i_max =
        ∑ j : ι ⊕ J, closedLoopPlantComplex F G C D E K J (ε k) i_max j * v k j := by
      have := congrFun (hmv k) i_max
      simpa [Matrix.mulVec, dotProduct, eq_comm] using this
    have hnorm_row : ‖s k‖ * ‖v k i_max‖ ≤
        (∑ j : ι ⊕ J, ‖closedLoopPlantComplex F G C D E K J (ε k) i_max j‖) * ‖v k i_max‖ := by
      calc
        ‖s k‖ * ‖v k i_max‖ = ‖s k * v k i_max‖ := (norm_mul _ _).symm
        _ = ‖∑ j : ι ⊕ J, closedLoopPlantComplex F G C D E K J (ε k) i_max j * v k j‖ := by
          rw [hrow]
        _ ≤ ∑ j : ι ⊕ J, ‖closedLoopPlantComplex F G C D E K J (ε k) i_max j * v k j‖ :=
          norm_sum_le _ _
        _ = ∑ j : ι ⊕ J, ‖closedLoopPlantComplex F G C D E K J (ε k) i_max j‖ * ‖v k j‖ := by
          simp_rw [norm_mul]
        _ ≤ ∑ j : ι ⊕ J, ‖closedLoopPlantComplex F G C D E K J (ε k) i_max j‖ * ‖v k i_max‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            ((norm_le_pi_norm (v k) j).trans hi_max.symm.le) (norm_nonneg _)
        _ = (∑ j : ι ⊕ J, ‖closedLoopPlantComplex F G C D E K J (ε k) i_max j‖) * ‖v k i_max‖ := by
          rw [Finset.sum_mul]
    have hle_row : ‖s k‖ ≤ ∑ j : ι ⊕ J, ‖closedLoopPlantComplex F G C D E K J (ε k) i_max j‖ :=
      le_of_mul_le_mul_right hnorm_row hi_pos
    refine hle_row.trans ?_
    calc
      ∑ j : ι ⊕ J, ‖closedLoopPlantComplex F G C D E K J (ε k) i_max j‖ ≤
          ∑ j : ι ⊕ J, ‖closedLoopPlantComplex F G C D E K J 1 i_max j‖ :=
        Finset.sum_le_sum fun j _ ↦
          norm_closedLoopPlantComplex_entry_le F G C D E K J (hε_pos k).le (hε_le_one k) i_max j
      _ ≤ R := Finset.single_le_sum
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _) (Finset.mem_univ i_max)
  obtain ⟨s_star, _, φ, hφ_mono, hs_tend⟩ :=
    (isCompact_closedBall (0 : ℂ) R).tendsto_subseq hs_bound
  have hs_star_re : 0 ≤ s_star.re :=
    ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hs_tend)
      (Eventually.of_forall fun k ↦ hs_re (φ k))
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun k ↦ (hε_pos k).le) (fun k ↦ (hε_lt k).le)
  have hεφ_tend : Tendsto (fun k ↦ ε (φ k)) atTop (𝓝 0) :=
    hε_tend.comp hφ_mono.tendsto_atTop
  have hM_tend : Tendsto (fun k ↦ closedLoopPlantComplex F G C D E K J (ε (φ k))) atTop
      (𝓝 (closedLoopPlantComplex F G C D E K J 0)) :=
    (continuous_closedLoopPlantComplex F G C D E K J).continuousAt.tendsto.comp hεφ_tend
  have hchar_zero :
      ∀ k, (closedLoopPlantComplex F G C D E K J (ε (φ k))).charpoly.eval (s (φ k)) = 0 :=
    fun k ↦ (charpoly_eval_eq_zero_iff_exists_eigenvector _ _).2
      ⟨v (φ k), hv_ne (φ k), hmv (φ k)⟩
  have hM0_eval : (closedLoopPlantComplex F G C D E K J 0).charpoly.eval s_star = 0 :=
    charpoly_eval_tendsto_zero hM_tend hs_tend hchar_zero
  let Fc : Matrix ι ι ℂ := F.map (algebraMap ℝ ℂ)
  let Gc : Matrix ι (Fin n) ℂ := G.map (algebraMap ℝ ℂ)
  let Cc : Matrix (Fin m) ι ℂ := C.map (algebraMap ℝ ℂ)
  let Dc : Matrix (Fin m) (Fin n) ℂ := D.map (algebraMap ℝ ℂ)
  let ekJc : Matrix (Fin n) J ℂ :=
    (Matrix.diagonal (fun r ↦ (E r : ℂ)) * K).submatrix id Subtype.val
  let cJc : Matrix J ι ℂ := Cc.submatrix Subtype.val id
  let dJc : Matrix J (Fin n) ℂ := Dc.submatrix Subtype.val id
  have hM0_char : (closedLoopPlantComplex F G C D E K J 0).charpoly =
      Fc.charpoly * Polynomial.X ^ Fintype.card J := by
    have hM0_eq : closedLoopPlantComplex F G C D E K J 0 =
        Matrix.fromBlocks Fc (-(Gc * ekJc)) 0 0 := by
      simp [closedLoopPlantComplex, Fc, Gc, ekJc]
    rw [hM0_eq, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_zero]
  have hs_star_eq0 : s_star = 0 := by
    by_contra hne
    rw [hM0_char, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hM0_eval
    have hFc0 : Fc.charpoly.eval s_star = 0 :=
      (mul_eq_zero.1 hM0_eval).resolve_right (pow_ne_zero _ hne)
    have hFcH : IsHurwitzStableC Fc := (isHurwitzStableC_map_iff F).2 hF
    exact absurd (hFcH s_star hFc0) (not_lt.2 hs_star_re)
  have hsφ_zero : Tendsto (fun k ↦ s (φ k)) atTop (𝓝 0) := hs_star_eq0 ▸ hs_tend
  let x : ℕ → ι → ℂ := fun k ↦ v (φ k) ∘ Sum.inl
  let y : ℕ → J → ℂ := fun k ↦ v (φ k) ∘ Sum.inr
  have hFcH : IsHurwitzStableC Fc := (isHurwitzStableC_map_iff F).2 hF
  have hx_eq :
      ∀ k : ℕ, x k = -((s (φ k) • (1 : Matrix ι ι ℂ) - Fc)⁻¹ *ᵥ ((Gc * ekJc) *ᵥ y k)) := by
    intro k
    have hblock := hmv (φ k)
    change Matrix.fromBlocks Fc (-(Gc * ekJc)) ((ε (φ k) : ℂ) • cJc)
        (-((ε (φ k) : ℂ) • (dJc * ekJc))) *ᵥ v (φ k) = s (φ k) • v (φ k) at hblock
    rw [Matrix.fromBlocks_mulVec] at hblock
    have h1 : Fc *ᵥ x k + (-(Gc * ekJc)) *ᵥ y k = s (φ k) • x k := by
      ext a
      exact congrFun hblock (Sum.inl a)
    have h1' : (s (φ k) • (1 : Matrix ι ι ℂ) - Fc) *ᵥ x k = -((Gc * ekJc) *ᵥ y k) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      have hsub : s (φ k) • x k - Fc *ᵥ x k = (-(Gc * ekJc)) *ᵥ y k := by
        rw [← h1]
        abel
      simpa [Matrix.neg_mulVec] using hsub
    have hdet : IsUnit (s (φ k) • (1 : Matrix ι ι ℂ) - Fc).det :=
      isUnit_iff_ne_zero.2 (det_smul_one_sub_ne_zero_of_isHurwitzStableC hFcH (hs_re (φ k)))
    calc
      x k = (1 : Matrix ι ι ℂ) *ᵥ x k := (Matrix.one_mulVec _).symm
      _ = ((s (φ k) • (1 : Matrix ι ι ℂ) - Fc)⁻¹ * (s (φ k) • (1 : Matrix ι ι ℂ) - Fc)) *ᵥ x k := by
        rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (s (φ k) • (1 : Matrix ι ι ℂ) - Fc)⁻¹ *ᵥ
            ((s (φ k) • (1 : Matrix ι ι ℂ) - Fc) *ᵥ x k) := by
        rw [Matrix.mulVec_mulVec]
      _ = -((s (φ k) • (1 : Matrix ι ι ℂ) - Fc)⁻¹ *ᵥ ((Gc * ekJc) *ᵥ y k)) := by
        rw [h1', Matrix.mulVec_neg]
  have hy_ne : ∀ k : ℕ, y k ≠ 0 := by
    intro k hy0
    apply hv_ne (φ k)
    have hx0 : x k = 0 := by
      rw [hx_eq k, hy0, Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero]
    ext (a | b)
    · exact congrFun hx0 a
    · exact congrFun hy0 b
  have : Nonempty J := let ⟨j, _⟩ := Function.ne_iff.1 (hy_ne 0); ⟨j⟩
  let T : ℂ → Matrix J J ℂ := fun z ↦
    (dJc + cJc * (z • (1 : Matrix ι ι ℂ) - Fc)⁻¹ * Gc) * ekJc
  let w : ℕ → ℂ := fun k ↦ s (φ k) / (ε (φ k) : ℂ)
  have hw_re : ∀ k : ℕ, 0 ≤ (w k).re := by
    intro k
    have hdiv : (w k).re = (s (φ k)).re / ε (φ k) := Complex.div_ofReal_re (s (φ k)) (ε (φ k))
    rw [hdiv]
    exact div_nonneg (hs_re (φ k)) (hε_pos (φ k)).le
  have hT_eig : ∀ k : ℕ, T (s (φ k)) *ᵥ y k = (-w k) • y k := by
    intro k
    have hblock := hmv (φ k)
    change Matrix.fromBlocks Fc (-(Gc * ekJc)) ((ε (φ k) : ℂ) • cJc)
        (-((ε (φ k) : ℂ) • (dJc * ekJc))) *ᵥ v (φ k) = s (φ k) • v (φ k) at hblock
    rw [Matrix.fromBlocks_mulVec] at hblock
    have h2 : ((ε (φ k) : ℂ) • cJc) *ᵥ x k + (-((ε (φ k) : ℂ) • (dJc * ekJc))) *ᵥ y k =
        s (φ k) • y k := by
      ext b
      exact congrFun hblock (Sum.inr b)
    have h2' : (ε (φ k) : ℂ) • (-(T (s (φ k)) *ᵥ y k)) = s (φ k) • y k := by
      have hlhs : ((ε (φ k) : ℂ) • cJc) *ᵥ x k + (-((ε (φ k) : ℂ) • (dJc * ekJc))) *ᵥ y k =
          (ε (φ k) : ℂ) • (-(T (s (φ k)) *ᵥ y k)) := by
        rw [hx_eq k, Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
          Matrix.mulVec_neg, smul_neg, ← neg_add, ← smul_add, ← smul_neg]
        congr 2
        dsimp only [T]
        rw [Matrix.add_mul, Matrix.add_mulVec, add_comm]
        simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      rwa [hlhs] at h2
    have hεc_ne : (ε (φ k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hε_pos (φ k)).ne'
    have hsm := congrArg (fun u : J → ℂ ↦ -((ε (φ k) : ℂ)⁻¹ • u)) h2'
    simp only [smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hεc_ne, one_smul] at hsm
    simpa [← neg_smul, mul_comm ((ε (φ k) : ℂ)⁻¹) (s (φ k)), ← div_eq_mul_inv] using hsm
  let u : ℕ → J → ℂ := fun k ↦ (‖y k‖ : ℂ)⁻¹ • y k
  have hu_norm : ∀ k : ℕ, ‖u k‖ = 1 := by
    intro k
    have hy_pos : 0 < ‖y k‖ := norm_pos_iff.2 (hy_ne k)
    calc
      ‖(‖y k‖ : ℂ)⁻¹ • y k‖ = ‖(‖y k‖ : ℂ)⁻¹‖ * ‖y k‖ := norm_smul _ _
      _ = ‖y k‖⁻¹ * ‖y k‖ := by simp
      _ = 1 := inv_mul_cancel₀ hy_pos.ne'
  have hu_eig : ∀ k : ℕ, T (s (φ k)) *ᵥ u k = (-w k) • u k := by
    intro k
    dsimp only [u]
    rw [Matrix.mulVec_smul, hT_eig k, smul_comm]
  have hT_cont : ContinuousAt T 0 := by
    have hlin : Continuous (fun z : ℂ ↦ z • (1 : Matrix ι ι ℂ) - Fc) :=
      (continuous_id.smul continuous_const).sub continuous_const
    have hinv : ContinuousAt (fun z : ℂ ↦ (z • (1 : Matrix ι ι ℂ) - Fc)⁻¹) 0 :=
      ContinuousAt.matrix_inv hlin.continuousAt (neg_Fc_det_ne_zero hF)
    have hwrap : Continuous (fun M : Matrix ι ι ℂ ↦ (dJc + cJc * M * Gc) * ekJc) :=
      ((continuous_const.add ((continuous_const.matrix_mul continuous_id).matrix_mul
        continuous_const))).matrix_mul continuous_const
    exact hwrap.continuousAt.comp hinv
  have hT_tend : Tendsto (fun k ↦ T (s (φ k))) atTop (𝓝 (T 0)) :=
    hT_cont.tendsto.comp hsφ_zero
  obtain ⟨B, hB_row⟩ := row_sum_bounded hT_tend
  have hwu_mem : ∀ k : ℕ,
      (w k, u k) ∈ Metric.closedBall (0 : ℂ) B ×ˢ Metric.sphere (0 : J → ℂ) 1 := by
    intro k
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      obtain ⟨⟨j₀, hj₀⟩, _⟩ := IsGreatest.pi_norm (u k)
      have hj₀_norm : ‖u k j₀‖ = 1 := hj₀.trans (hu_norm k)
      have hrow : (-w k) * u k j₀ = ∑ j : J, T (s (φ k)) j₀ j * u k j := by
        have := congrFun (hu_eig k) j₀
        simpa [Matrix.mulVec, dotProduct, eq_comm] using this
      calc
        ‖w k‖ = ‖-w k‖ * ‖u k j₀‖ := by rw [norm_neg, hj₀_norm, mul_one]
        _ = ‖(-w k) * u k j₀‖ := (norm_mul _ _).symm
        _ = ‖∑ j : J, T (s (φ k)) j₀ j * u k j‖ := by rw [hrow]
        _ ≤ ∑ j : J, ‖T (s (φ k)) j₀ j * u k j‖ := norm_sum_le _ _
        _ = ∑ j : J, ‖T (s (φ k)) j₀ j‖ * ‖u k j‖ := by simp_rw [norm_mul]
        _ ≤ ∑ j : J, ‖T (s (φ k)) j₀ j‖ * 1 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (u k) j).trans (hu_norm k).le)
            (norm_nonneg _)
        _ = ∑ j : J, ‖T (s (φ k)) j₀ j‖ := by simp
        _ ≤ B := hB_row k j₀
    · simpa [Metric.mem_sphere, dist_zero_right] using hu_norm k
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) B ×ˢ Metric.sphere (0 : J → ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) B).prod (isCompact_sphere (0 : J → ℂ) 1)
  obtain ⟨⟨w_star, u_star⟩, hwu_star, ψ, hψ_mono, hwu_tend⟩ := hcomp.tendsto_subseq hwu_mem
  have hw_tend : Tendsto (fun k ↦ w (ψ k)) atTop (𝓝 w_star) :=
    continuous_fst.continuousAt.tendsto.comp hwu_tend
  have hu_tend : Tendsto (fun k ↦ u (ψ k)) atTop (𝓝 u_star) :=
    continuous_snd.continuousAt.tendsto.comp hwu_tend
  have hw_star_re : 0 ≤ w_star.re :=
    ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hw_tend)
      (Eventually.of_forall fun k ↦ hw_re (ψ k))
  have hu_star_ne : u_star ≠ 0 := by
    have hnorm : ‖u_star‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hwu_star.2
    exact norm_pos_iff.1 (hnorm ▸ one_pos)
  have hTψ_tend : Tendsto (fun k ↦ T (s (φ (ψ k)))) atTop (𝓝 (T 0)) :=
    hT_tend.comp hψ_mono.tendsto_atTop
  have hlhs_tend : Tendsto (fun k ↦ T (s (φ (ψ k))) *ᵥ u (ψ k)) atTop (𝓝 (T 0 *ᵥ u_star)) :=
    (continuous_fst.matrix_mulVec continuous_snd).continuousAt.tendsto.comp
      (hTψ_tend.prodMk_nhds hu_tend)
  have hrhs_tend : Tendsto (fun k ↦ (-w (ψ k)) • u (ψ k)) atTop (𝓝 ((-w_star) • u_star)) :=
    hw_tend.neg.smul hu_tend
  have heig_eq : T 0 *ᵥ u_star = (-w_star) • u_star := by
    have hlhs' : Tendsto (fun k ↦ T (s (φ (ψ k))) *ᵥ u (ψ k)) atTop (𝓝 ((-w_star) • u_star)) := by
      simpa only [hu_eig] using hrhs_tend
    exact tendsto_nhds_unique hlhs_tend hlhs'
  have hT0_eq : T 0 = principalSubmatrix
      ((steadyStateGain F G C D).map (algebraMap ℝ ℂ) *
        Matrix.diagonal (fun r ↦ (E r : ℂ)) * K) J :=
    transferMatrix_zero_eq hF E K J
  rw [hT0_eq] at heig_eq
  have hpos := (isPosStableC_iff_forall_eigenvector _).1 hAEK (-w_star) u_star hu_star_ne heig_eq
  have hneg : w_star.re < 0 := by simpa using hpos
  exact absurd hw_star_re (not_le.2 hneg)

/-- **Low-gain Schur-complement stabilization (real-gain form).** Given an asymptotically stable
real plant `(F, G, C, D)` (`F.IsHurwitzStable`), diagonal weights `E`, real feedback gain `K`, and
loop subset `J` such that the compressed transfer matrix `[A(0) E K]_J` is positive stable
(`IsPosStable`), there exists `ε₀ > 0` such that the closed-loop state matrix
`closedLoopPlant F G C D E K J ε` is Hurwitz stable for every `ε ∈ (0, ε₀)`. -/
theorem dus_stabilization_of_isPosStable
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ}
    {F : Matrix ι ι ℝ} {G : Matrix ι (Fin n) ℝ} {C : Matrix (Fin m) ι ℝ}
    {D : Matrix (Fin m) (Fin n) ℝ} (hF : F.IsHurwitzStable)
    (E : Fin n → ℝ) (K : Matrix (Fin n) (Fin m) ℝ) (J : Finset (Fin m))
    (hAEK : IsPosStable (principalSubmatrix (steadyStateGain F G C D * Matrix.diagonal E * K) J)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      (closedLoopPlant F G C D E K J ε).IsHurwitzStable := by
  have hAEKc : IsPosStableC
      (principalSubmatrix
        ((steadyStateGain F G C D).map (algebraMap ℝ ℂ) *
          Matrix.diagonal (fun r ↦ (E r : ℂ)) * K.map (algebraMap ℝ ℂ)) J) := by
    have hmap :
        (principalSubmatrix (steadyStateGain F G C D * Matrix.diagonal E * K) J).map
            (algebraMap ℝ ℂ) =
          principalSubmatrix
            ((steadyStateGain F G C D).map (algebraMap ℝ ℂ) *
              Matrix.diagonal (fun r ↦ (E r : ℂ)) * K.map (algebraMap ℝ ℂ)) J := by
      ext i j
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    rw [← hmap]
    exact (isPosStableC_map_iff _).2 hAEK
  obtain ⟨ε₀, hε₀, hstab⟩ :=
    dus_stabilization_of_isPosStable_complex hF E (K.map (algebraMap ℝ ℂ)) J hAEKc
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  rw [← isHurwitzStableC_map_iff, closedLoopPlantComplex_map_eq]
  exact hstab ε hε

/-- **Decentralized unconditional stability (complex-gain form).** If the open-loop plant
`(F, G, C, D)` is asymptotically stable (`F.IsHurwitzStable`) and its steady-state gain
`steadyStateGain F G C D` satisfies the complex-gain non-square D-stability-like condition with
block-diagonal gain `K : Matrix (Fin n) (Fin m) ℂ`, then for every nonnegative channel scaling `E`
and every active loop subset `J`, the closed-loop system is Hurwitz stable for all sufficiently
small positive integral gains `ε ∈ (0, ε₀)`. -/
theorem theorem1_dus_complex
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ}
    {p : Fin m → ℕ} {hsum : ∑ i, p i = n}
    {F : Matrix ι ι ℝ} {G : Matrix ι (Fin n) ℝ} {C : Matrix (Fin m) ι ℝ}
    {D : Matrix (Fin m) (Fin n) ℝ} (hF : F.IsHurwitzStable)
    {K : Matrix (Fin n) (Fin m) ℂ}
    (hK : IsNonSquareDStableComplex p hsum (steadyStateGain F G C D) K) :
    ∀ (E : Fin n → ℝ), (∀ r, 0 ≤ E r) →
      ∀ (J : Finset (Fin m)), IsActiveChannels p hsum E J →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
          IsHurwitzStableC (closedLoopPlantComplex F G C D E K J ε) :=
  fun E hE J hJ ↦ dus_stabilization_of_isPosStable_complex hF E K J (hK.2 E hE J hJ)

/-- **Decentralized unconditional stability (real-gain form).** If the open-loop plant
`(F, G, C, D)` is asymptotically stable (`F.IsHurwitzStable`) and its steady-state gain
`steadyStateGain F G C D` satisfies the non-square D-stability-like condition `IsNonSquareDStable`
with block-diagonal gain `K : Matrix (Fin n) (Fin m) ℝ`, then for every nonnegative channel scaling
`E` and every active loop subset `J`, the closed-loop system `closedLoopPlant F G C D E K J ε` is
Hurwitz stable for all sufficiently small positive integral gains `ε ∈ (0, ε₀)`. -/
theorem theorem1_dus
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ}
    {p : Fin m → ℕ} {hsum : ∑ i, p i = n}
    {F : Matrix ι ι ℝ} {G : Matrix ι (Fin n) ℝ} {C : Matrix (Fin m) ι ℝ}
    {D : Matrix (Fin m) (Fin n) ℝ} (hF : F.IsHurwitzStable)
    {K : Matrix (Fin n) (Fin m) ℝ}
    (hK : IsNonSquareDStable p hsum (steadyStateGain F G C D) K) :
    ∀ (E : Fin n → ℝ), (∀ r, 0 ≤ E r) →
      ∀ (J : Finset (Fin m)), IsActiveChannels p hsum E J →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
          (closedLoopPlant F G C D E K J ε).IsHurwitzStable :=
  fun E hE J hJ ↦ dus_stabilization_of_isPosStable hF E K J (hK.2.2 E hE J hJ)

end StabilizationProofs

end Papers.arxiv_2401_00367
