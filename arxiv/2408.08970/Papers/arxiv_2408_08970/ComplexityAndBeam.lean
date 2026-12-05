module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas A. Corbin, Boris Kramer, "Scalable
   Computation of $\mathcal{H}_\infty$ Energy Functions for Polynomial Control-Affine Systems",
   arXiv:2408.08970v1, https://arxiv.org/abs/2408.08970v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08970.KWayLyapunov
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectangular $k$-Way Lyapunov Operators, Computational Complexity, and Cable-Actuated Beam Model

This module formalizes the rectangular $k$-way Lyapunov matrix operator and its symmetric
contraction identities, the level-3 BLAS Kronecker reshaping and $O(d n^{d + 1})$ floating-point
complexity analysis for computing polynomial $\mathcal{H}_\infty$ energy approximations, and the
cable-actuated von Kármán Euler–Bernoulli cantilever beam model with fourth-order bivariate Taylor
remainder bounds under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_08970.kWayLyapunovRectTerm`,
  `Papers.arxiv_2408_08970.kWayLyapunovRect`: rectangular $k$-way Lyapunov matrix
  $\mathcal{L}_k(A) \in \mathbb{R}^{p^k \times p^{k - 1} q}$, linearity, and
  `kWayLyapunovRect_eq_kWayLyapunov`.
* `Papers.arxiv_2408_08970.symmetrizeCoeff_kWayLyapunov_transpose_mulVec` and
  `Papers.arxiv_2408_08970.kWayLyapunovRect_contraction_symmetric`: $S_k$-equivariance and
  symmetric Kronecker contraction $(i + 1) (V_{i+1} x^{[i]})^\top (F_p x^{[p]}) =
  (\mathcal{L}_{i+1}(F_p)^\top v)^\top x^{[i + p]}$.
* `Papers.arxiv_2408_08970.kronMat_transpose_one_mulVec_symmetric`,
  `Papers.arxiv_2408_08970.kWayLyapunovRectTerm_transpose_mulVec_symmetric`: level-3 BLAS
  reshaping $(F_p^\top \otimes I_{n^i}) v = \mathrm{vec}[V_{i+1}^\top F_p]$ and Kronecker-shuffle
  summand formulas.
* `Papers.arxiv_2408_08970.totalEnergyApproxFlops`,
  `Papers.arxiv_2408_08970.totalNaiveEnergyFlops`,
  `Papers.arxiv_2408_08970.totalEnergyApproxFlops_isBigO`,
  `Papers.arxiv_2408_08970.tendsto_energyFlops_div_naiveFlops`: flop-count model and
  $O(d n^{d + 1})$ complexity vs. $O(n^{3 d})$ naive dense solve.
* `Papers.arxiv_2408_08970.vonKarmanAxialForce`, `Papers.arxiv_2408_08970.eulerBernoulliMoment`,
  `Papers.arxiv_2408_08970.cableCosTheta`, `Papers.arxiv_2408_08970.cableSinTheta`,
  `Papers.arxiv_2408_08970.cableBoundaryForce`, `Papers.arxiv_2408_08970.cableCosThetaCubic`,
  `Papers.arxiv_2408_08970.cableSinThetaCubic`,
  `Papers.arxiv_2408_08970.cableBoundaryForceCubic`,
  `Papers.arxiv_2408_08970.cableCosTheta_sub_cubic_isBigO`,
  `Papers.arxiv_2408_08970.cableSinTheta_sub_cubic_isBigO`,
  `Papers.arxiv_2408_08970.cableBoundaryForce_sub_cubic_isBigO`,
  `Papers.arxiv_2408_08970.cableInputB`, `Papers.arxiv_2408_08970.cableInputG`,
  `Papers.arxiv_2408_08970.cableInputPoly_mulVec_eq_cableBoundaryForceCubic`.

## Source correspondence

Corresponds to Nicholas A. Corbin and Boris Kramer, `arXiv:2408.08970v1`:
* Section II.A, Eq. (2), and Section III.A, Eq. (19): `kWayLyapunovRectTerm`,
  `kWayLyapunovRect`, `symmetrizeCoeff_kWayLyapunov_transpose_mulVec`,
  `kWayLyapunovRect_contraction_symmetric`.
* Section III.B, Algorithm 1, Proposition 2, Eqs.
  (32)–(35): `kronMat_transpose_one_mulVec_symmetric`,
  `kWayLyapunovRectTerm_transpose_mulVec_symmetric`, `totalEnergyApproxFlops_isBigO`,
  `tendsto_energyFlops_div_naiveFlops`.
* Section V, Eqs. (36)–(39) (–,
  , ): `vonKarmanAxialForce` through
  `cableInputPoly_mulVec_eq_cableBoundaryForceCubic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_08970

open Matrix Filter
open scoped Kronecker Topology Asymptotics

/-! ### 1. Rectangular $k$-way Lyapunov matrix, $S_k$-equivariance, and symmetric contraction -/

/-- Row-dimension identity `p ^ r * p * p ^ (k - r) = p ^ (k + 1)` for `r : Fin (k + 1)`. -/
theorem kWayLyapunovRect_row_dim {p k : ℕ} (r : Fin (k + 1)) :
    p ^ r.val * p * p ^ (k - r.val) = p ^ (k + 1) := by
  have hr : r.val ≤ k := Nat.lt_succ_iff.mp r.isLt
  calc p ^ r.val * p * p ^ (k - r.val) = p ^ (r.val + 1 + (k - r.val)) := by
        simp [pow_add, pow_one, mul_assoc]
    _ = p ^ (k + 1) := by congr 1; omega

/-- Column-dimension identity `p ^ r * q * p ^ (k - r) = p ^ k * q` for `r : Fin (k + 1)`. -/
theorem kWayLyapunovRect_col_dim {p q k : ℕ} (r : Fin (k + 1)) :
    p ^ r.val * q * p ^ (k - r.val) = p ^ k * q := by
  have hr : r.val ≤ k := Nat.lt_succ_iff.mp r.isLt
  calc p ^ r.val * q * p ^ (k - r.val) = (p ^ r.val * p ^ (k - r.val)) * q := by ring
    _ = p ^ (r.val + (k - r.val)) * q := by rw [← pow_add]
    _ = p ^ k * q := by congr 2; omega

/-- Single `r`-th Kronecker summand `I_{p^r} ⊗ A ⊗ I_{p^{k - r}}` of the rectangular
`(k + 1)`-way Lyapunov matrix for `A : Matrix (Fin p) (Fin q) ℝ`. -/
def kWayLyapunovRectTerm {k p q : ℕ} (r : Fin (k + 1)) (A : Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Fin (p ^ (k + 1))) (Fin (p ^ k * q)) ℝ :=
  reindexMat (kWayLyapunovRect_row_dim r) (kWayLyapunovRect_col_dim r)
    (kronMat (kronMat (1 : Matrix (Fin (p ^ r.val)) (Fin (p ^ r.val)) ℝ) A)
      (1 : Matrix (Fin (p ^ (k - r.val))) (Fin (p ^ (k - r.val))) ℝ))

/-- Definitional expansion of `kWayLyapunovRectTerm`. -/
theorem kWayLyapunovRectTerm_def {k p q : ℕ} (r : Fin (k + 1)) (A : Matrix (Fin p) (Fin q) ℝ) :
    kWayLyapunovRectTerm r A =
      reindexMat (kWayLyapunovRect_row_dim r) (kWayLyapunovRect_col_dim r)
        (kronMat (kronMat (1 : Matrix (Fin (p ^ r.val)) (Fin (p ^ r.val)) ℝ) A)
          (1 : Matrix (Fin (p ^ (k - r.val))) (Fin (p ^ (k - r.val))) ℝ)) := by rfl

/-- `kWayLyapunovRectTerm` preserves the zero matrix. -/
@[simp, grind =]
theorem kWayLyapunovRectTerm_map_zero {k p q : ℕ} (r : Fin (k + 1)) :
    kWayLyapunovRectTerm r (0 : Matrix (Fin p) (Fin q) ℝ) = 0 := by
  rw [kWayLyapunovRectTerm_def, kronMat_zero, zero_kronMat, reindexMat_zero]

/-- `kWayLyapunovRectTerm` distributes over matrix addition. -/
@[simp, grind =]
theorem kWayLyapunovRectTerm_add {k p q : ℕ} (r : Fin (k + 1)) (A B : Matrix (Fin p) (Fin q) ℝ) :
    kWayLyapunovRectTerm r (A + B) = kWayLyapunovRectTerm r A + kWayLyapunovRectTerm r B := by
  rw [kWayLyapunovRectTerm_def, kWayLyapunovRectTerm_def, kWayLyapunovRectTerm_def,
    kronMat_add, add_kronMat, reindexMat_add]

/-- `kWayLyapunovRectTerm` commutes with scalar multiplication. -/
@[simp, grind =]
theorem kWayLyapunovRectTerm_smul {k p q : ℕ} (r : Fin (k + 1)) (c : ℝ)
    (A : Matrix (Fin p) (Fin q) ℝ) :
    kWayLyapunovRectTerm r (c • A) = c • kWayLyapunovRectTerm r A := by
  rw [kWayLyapunovRectTerm_def, kWayLyapunovRectTerm_def, kronMat_smul, smul_kronMat,
    reindexMat_smul]

/-- Rectangular `k`-way Lyapunov matrix
`ℒ_k(A) = ∑_{r = 0}^{k - 1} I_{p^r} ⊗ A ⊗ I_{p^{k - 1 - r}}` of size
`p^k × (p^{k - 1} * q)` for `A : Matrix (Fin p) (Fin q) ℝ` (`0` when `k = 0`). -/
def kWayLyapunovRect (k : ℕ) {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Fin (p ^ k)) (Fin (p ^ (k - 1) * q)) ℝ :=
  match k with
  | 0 => 0
  | k + 1 => ∑ r : Fin (k + 1), kWayLyapunovRectTerm r A

/-- At order `k = 0`, `kWayLyapunovRect 0 A = 0`. -/
@[simp, grind =]
theorem kWayLyapunovRect_zero {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    kWayLyapunovRect 0 A = 0 := by rfl

/-- Successor expansion of `kWayLyapunovRect (k + 1) A` as a sum over `r : Fin (k + 1)`. -/
theorem kWayLyapunovRect_succ_def {k p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    kWayLyapunovRect (k + 1) A =
      ∑ r : Fin (k + 1),
        reindexMat (kWayLyapunovRect_row_dim r) (kWayLyapunovRect_col_dim r)
          (kronMat (kronMat (1 : Matrix (Fin (p ^ r.val)) (Fin (p ^ r.val)) ℝ) A)
            (1 : Matrix (Fin (p ^ (k - r.val))) (Fin (p ^ (k - r.val))) ℝ)) := by rfl

/-- Sum-of-terms expansion of `kWayLyapunovRect (k + 1) A` in terms of `kWayLyapunovRectTerm`. -/
theorem kWayLyapunovRect_succ_eq_sum {k p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    kWayLyapunovRect (k + 1) A = ∑ r : Fin (k + 1), kWayLyapunovRectTerm r A := by rfl

/-- `kWayLyapunovRect` maps the zero matrix to `0`. -/
@[simp, grind =]
theorem kWayLyapunovRect_map_zero (k : ℕ) {p q : ℕ} :
    kWayLyapunovRect k (0 : Matrix (Fin p) (Fin q) ℝ) = 0 := by
  cases k with | zero => rfl | succ k => simp [kWayLyapunovRect_succ_eq_sum]

/-- `kWayLyapunovRect` is additive in the matrix argument `A`. -/
@[simp, grind =]
theorem kWayLyapunovRect_add (k : ℕ) {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) :
    kWayLyapunovRect k (A + B) = kWayLyapunovRect k A + kWayLyapunovRect k B := by
  cases k with
  | zero => exact (add_zero 0).symm
  | succ k => simp [kWayLyapunovRect_succ_eq_sum, Finset.sum_add_distrib]

/-- `kWayLyapunovRect` is homogeneous with respect to real scalar multiplication. -/
@[simp, grind =]
theorem kWayLyapunovRect_smul (k : ℕ) {p q : ℕ} (c : ℝ) (A : Matrix (Fin p) (Fin q) ℝ) :
    kWayLyapunovRect k (c • A) = c • kWayLyapunovRect k A := by
  cases k with
  | zero => exact (smul_zero c).symm
  | succ k => simp [kWayLyapunovRect_succ_eq_sum, Finset.smul_sum]

/-- At order `k = 1`, `kWayLyapunovRect 1 A` recovers `A` up to `p ^ 1 = p` and `p ^ 0 * q = q`. -/
@[simp, grind =]
theorem kWayLyapunovRect_one {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    reindexMat (pow_one p) (by simp : p ^ 0 * q = q) (kWayLyapunovRect 1 A) = A := by
  rw [kWayLyapunovRect_succ_def, Fin.sum_univ_one]
  ext i j
  let zL : Fin (p ^ (0 : Fin 1).val) := ⟨0, by simp⟩
  let zR : Fin (p ^ (0 - (0 : Fin 1).val)) := ⟨0, by simp⟩
  have hi : Fin.cast (kWayLyapunovRect_row_dim (0 : Fin 1)).symm (Fin.cast (pow_one p).symm i) =
      finProdFinEquiv (finProdFinEquiv (zL, i), zR) := by
    ext; rw [Fin.val_cast, Fin.val_cast, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
    simp [zL, zR]
  have hj : Fin.cast (kWayLyapunovRect_col_dim (0 : Fin 1)).symm
      (Fin.cast (by simp : p ^ 0 * q = q).symm j) =
      finProdFinEquiv (finProdFinEquiv (zL, j), zR) := by
    ext; rw [Fin.val_cast, Fin.val_cast, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
    simp [zL, zR]
  rw [reindexMat_apply, reindexMat_apply, hi, hj, kronMat_apply_finProdFinEquiv,
    kronMat_apply_finProdFinEquiv]
  simp

/-- Square specialization of `kWayLyapunovRect`: when `q = n`, `kWayLyapunovRect (k + 1) A`
agrees with `kWayLyapunov (k + 1) A` along `n ^ k * n = n ^ (k + 1)`. -/
theorem kWayLyapunovRect_eq_kWayLyapunov {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    reindexMat rfl (pow_succ n k).symm (kWayLyapunovRect (k + 1) A) = kWayLyapunov (k + 1) A := by
  rw [kWayLyapunovRect_succ_def, kWayLyapunov_succ_def]
  ext i j; simp only [reindexMat_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by simp only [Fin.cast_refl, id_eq, Fin.cast_cast]

/-- Equivalent cast direction of `kWayLyapunovRect_eq_kWayLyapunov`: reindexing the columns of
`kWayLyapunov (k + 1) A` along `pow_succ n k` yields `kWayLyapunovRect (k + 1) A`. -/
theorem kWayLyapunov_eq_kWayLyapunovRect {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    reindexMat rfl (pow_succ n k) (kWayLyapunov (k + 1) A) = kWayLyapunovRect (k + 1) A := by
  rw [← kWayLyapunovRect_eq_kWayLyapunov A, reindexMat_trans, reindexMat_rfl]

/-- Permutation equivariance of the transposed square `k`-way Lyapunov operator: symmetrizing
`(kWayLyapunov k M)ᵀ *ᵥ v` equals applying `(kWayLyapunov k M)ᵀ` to `symmetrizeCoeff v`. -/
theorem symmetrizeCoeff_kWayLyapunov_transpose_mulVec {n k : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin (n ^ k) → ℝ) :
    symmetrizeCoeff ((kWayLyapunov k M)ᵀ *ᵥ v) = (kWayLyapunov k M)ᵀ *ᵥ symmetrizeCoeff v := by
  ext idx
  obtain ⟨α, rfl⟩ := (finTensorEquiv n k).surjective idx
  rw [symmetrizeCoeff_apply_finTensorEquiv, kWayLyapunov_transpose]
  simp only [mulVec, dotProduct]
  rw [← (finTensorEquiv n k).sum_comp]
  have hinner : ∀ σ : Equiv.Perm (Fin k),
      (∑ j : Fin (n ^ k), kWayLyapunov k Mᵀ (finTensorEquiv n k (α ∘ σ)) j * v j) =
        ∑ β : Fin k → Fin n, kWayLyapunov k Mᵀ (finTensorEquiv n k α) (finTensorEquiv n k β) *
          v (finTensorEquiv n k (β ∘ σ)) := by
    intro σ
    let e : (Fin k → Fin n) ≃ (Fin k → Fin n) := Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))
    rw [← (finTensorEquiv n k).sum_comp, ← e.sum_comp]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    change kWayLyapunov k Mᵀ (finTensorEquiv n k (α ∘ σ)) (finTensorEquiv n k (β ∘ σ)) *
        v (finTensorEquiv n k (β ∘ σ)) = _
    congr 1
    rw [kWayLyapunov_apply_finTensorEquiv, kWayLyapunov_apply_finTensorEquiv, ← σ.symm.sum_comp]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcond : (∀ q : Fin k, q ≠ σ.symm r → (α ∘ σ) q = (β ∘ σ) q) ↔
        (∀ q' : Fin k, q' ≠ r → α q' = β q') :=
      ⟨fun h q' hq' ↦ by
        simpa [Function.comp_apply] using h (σ.symm q') (fun heq ↦ hq' (σ.symm.injective heq)),
       fun h q hq ↦ h (σ q) (fun heq ↦ hq (by rw [← heq, Equiv.symm_apply_apply]))⟩
    by_cases hc : ∀ q' : Fin k, q' ≠ r → α q' = β q'
    · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]; simp [Function.comp_apply]
    · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc]
  simp_rw [hinner, symmetrizeCoeff_apply_finTensorEquiv]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← Finset.mul_sum]; ring

private lemma finTensorEquiv_cast_val_local {n a b : ℕ} (h : a = b) (δ : Fin b → Fin n) :
    (finTensorEquiv n a (δ ∘ Fin.cast h)).val = (finTensorEquiv n b δ).val := by subst h; rfl

private lemma finTensorEquiv_split_three {n i : ℕ} (r : Fin (i + 1)) (α : Fin (i + 1) → Fin n) :
    let α₁ : Fin r.val → Fin n := fun q ↦ α ⟨q.val, by omega⟩
    let α₂ : Fin (i - r.val) → Fin n := fun q ↦ α ⟨r.val + 1 + q.val, by omega⟩
    Fin.cast (kWayLyapunovRect_row_dim r).symm (finTensorEquiv n (i + 1) α) =
      finProdFinEquiv (finProdFinEquiv (finTensorEquiv n r.val α₁, α r),
        finTensorEquiv n (i - r.val) α₂) := by
  intro α₁ α₂
  have hr : r.val ≤ i := Nat.lt_succ_iff.mp r.isLt
  let αm : Fin 1 → Fin n := fun _ ↦ α r
  let αfull : Fin (r.val + 1 + (i - r.val)) → Fin n := Fin.append (Fin.append α₁ αm) α₂
  have hsum : i + 1 = r.val + 1 + (i - r.val) := by omega
  have hα_full : α = αfull ∘ Fin.cast hsum := by
    funext q
    rcases lt_trichotomy q.val r.val with hlt | heq | hgt
    · have h1 : Fin.cast hsum q = Fin.castAdd (i - r.val) (Fin.castAdd 1 ⟨q.val, hlt⟩) := by
        ext; simp
      change α q = αfull (Fin.cast hsum q); rw [h1]
      simp only [αfull, Fin.append_left, α₁]
    · have h1 : Fin.cast hsum q = Fin.castAdd (i - r.val) (Fin.natAdd r.val (0 : Fin 1)) := by
        ext; simp [heq]
      change α q = αfull (Fin.cast hsum q); rw [h1]
      simp only [αfull, Fin.append_left, Fin.append_right, αm]; congr 1; ext; exact heq
    · have hqlt : q.val < i + 1 := q.isLt
      have h1 : Fin.cast hsum q = Fin.natAdd (r.val + 1) ⟨q.val - (r.val + 1), by omega⟩ := by
        ext; simp; omega
      change α q = αfull (Fin.cast hsum q); rw [h1]
      simp only [αfull, Fin.append_right, α₂]; congr 1; ext; dsimp; omega
  have h0 : (finTensorEquiv n (i + 1) α).val =
      (finTensorEquiv n (r.val + 1 + (i - r.val)) αfull).val := by
    conv_lhs => rw [hα_full]
    exact finTensorEquiv_cast_val_local hsum αfull
  have hm : (finTensorEquiv n 1 αm).val = (α r).val := by
    rw [finTensorEquiv_succ_apply, Fin.val_cast, finProdFinEquiv_apply_val,
      finTensorEquiv_zero_apply]; simp [αm]
  ext
  rw [Fin.val_cast, h0, finTensorEquiv_append, Fin.val_cast, finProdFinEquiv_apply_val,
    finTensorEquiv_append, Fin.val_cast, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val,
    finProdFinEquiv_apply_val, hm]
  simp only [pow_one]

private lemma kWayLyapunovRectTerm_mulVec_kronPow {n i p : ℕ} (r : Fin (i + 1))
    (F_p : Matrix (Fin n) (Fin (n ^ p)) ℝ) (x : Fin n → ℝ) :
    kWayLyapunovRectTerm r F_p *ᵥ kronVec (kronPow x i) (kronPow x p) =
      multiKron (Function.update (fun _ : Fin (i + 1) ↦ x) r (F_p *ᵥ kronPow x p)) := by
  have hr : r.val ≤ i := Nat.lt_succ_iff.mp r.isLt
  have hexp : r.val + p + (i - r.val) = i + p := by omega
  have hvec : kronVec (kronPow x i) (kronPow x p) =
      reindexVec (kWayLyapunovRect_col_dim r)
        (kronVec (kronVec (kronPow x r.val) (kronPow x p)) (kronPow x (i - r.val))) := by
    have hk_congr : ∀ {a b : ℕ} (h : a = b),
        kronPow x a = reindexVec (congr_arg (n ^ ·) h.symm) (kronPow x b) := by
      intro a b h; subst h; exact (reindexVec_rfl _).symm
    have hk2 : kronVec (reindexVec (pow_add n r.val p) (kronPow x (r.val + p)))
          (kronPow x (i - r.val)) =
        reindexVec (congr_arg (· * n ^ (i - r.val)) (pow_add n r.val p))
          (kronVec (kronPow x (r.val + p)) (kronPow x (i - r.val))) := by
      ext uv; obtain ⟨⟨u, v⟩, rfl⟩ := finProdFinEquiv.surjective uv
      have hc : Fin.cast (congr_arg (· * n ^ (i - r.val)) (pow_add n r.val p)).symm
          (finProdFinEquiv (u, v)) = finProdFinEquiv (Fin.cast (pow_add n r.val p).symm u, v) := by
        ext; rw [Fin.val_cast, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val, Fin.val_cast]
      rw [reindexVec_apply, hc, kronVec_apply_finProdFinEquiv, kronVec_apply_finProdFinEquiv,
        reindexVec_apply]
    have hL : kronVec (kronVec (kronPow x r.val) (kronPow x p)) (kronPow x (i - r.val)) =
        reindexVec ((congr_arg (n ^ ·) hexp.symm).trans
          ((pow_add n (r.val + p) (i - r.val)).trans
            (congr_arg (· * n ^ (i - r.val)) (pow_add n r.val p)))) (kronPow x (i + p)) := by
      rw [kronVec_kronPow x r.val p, hk2, kronVec_kronPow, hk_congr hexp.symm, reindexVec_trans,
        reindexVec_trans]
    rw [hL, kronVec_kronPow, reindexVec_trans]
  rw [hvec, kWayLyapunovRectTerm_def, reindexMat_mulVec, kronMat_mulVec_kronVec,
    kronMat_mulVec_kronVec, Matrix.one_mulVec, Matrix.one_mulVec]
  ext idx; obtain ⟨α, rfl⟩ := (finTensorEquiv n (i + 1)).surjective idx
  let α₁ : Fin r.val → Fin n := fun q ↦ α ⟨q.val, by omega⟩
  let α₂ : Fin (i - r.val) → Fin n := fun q ↦ α ⟨r.val + 1 + q.val, by omega⟩
  rw [reindexVec_apply, finTensorEquiv_split_three r α, kronVec_apply_finProdFinEquiv,
    kronVec_apply_finProdFinEquiv, kronPow_apply_finTensorEquiv, kronPow_apply_finTensorEquiv,
    multiKron_apply_finTensorEquiv, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
    Function.update_self]
  have h1 : (∏ q ∈ Finset.univ.erase r,
        Function.update (fun _ : Fin (i + 1) ↦ x) r (F_p *ᵥ kronPow x p) q (α q)) =
      ∏ q ∈ Finset.univ.erase r, x (α q) :=
    Finset.prod_congr rfl fun q hq ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  rw [h1]
  let embL : Fin r.val ↪ Fin (i + 1) :=
    ⟨fun q ↦ ⟨q.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  let embR : Fin (i - r.val) ↪ Fin (i + 1) :=
    ⟨fun q ↦ ⟨r.val + 1 + q.val, by omega⟩, fun a b h ↦ Fin.ext (by
      have hval : r.val + 1 + a.val = r.val + 1 + b.val := Fin.mk.inj h; omega)⟩
  have hdisj : Disjoint (Finset.univ.map embL) (Finset.univ.map embR) := by
    rw [Finset.disjoint_left]; intro a ha hb
    rcases Finset.mem_map.mp ha with ⟨q₁, _, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨q₂, _, heq⟩
    have hval : q₁.val = r.val + 1 + q₂.val := (Fin.mk.inj heq).symm
    have hq₁ : q₁.val < r.val := q₁.isLt; omega
  have hunion : Finset.univ.erase r = Finset.univ.map embL ∪ Finset.univ.map embR := by
    ext q; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_map, true_and]
    refine ⟨fun hqr ↦ ?_, ?_⟩
    · have hqlt : q.val < i + 1 := q.isLt
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hqr) with hlt | hgt
      · exact Or.inl ⟨⟨q.val, hlt⟩, Fin.ext rfl⟩
      · exact Or.inr ⟨⟨q.val - (r.val + 1), by omega⟩, Fin.ext (by
          change r.val + 1 + (q.val - (r.val + 1)) = q.val; omega)⟩
    · rintro (⟨q₁, rfl⟩ | ⟨q₂, rfl⟩)
      · exact Fin.ne_of_val_ne (Nat.ne_of_lt q₁.isLt)
      · exact Fin.ne_of_val_ne (by change r.val + 1 + q₂.val ≠ r.val; omega)
  rw [hunion, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
  change (∏ x_1 : Fin r.val, x (α₁ x_1)) * (F_p *ᵥ kronPow x p) (α r) *
      (∏ x_1 : Fin (i - r.val), x (α₂ x_1)) =
    (F_p *ᵥ kronPow x p) (α r) *
      ((∏ x_1 : Fin r.val, x (α₁ x_1)) * ∏ x_1 : Fin (i - r.val), x (α₂ x_1))
  ring

private lemma transpose_mulVec_dotProduct {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (u : Fin a → ℝ) (w : Fin b → ℝ) : (Mᵀ *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (M *ᵥ w) := by
  rw [mulVec_transpose, dotProduct_mulVec]

/-- Symmetric contraction identity for the rectangular `(i + 1)`-way Lyapunov matrix:
for any symmetric coefficient vector `v : Fin (n ^ (i + 1)) → ℝ` and any matrix
`F_p : Matrix (Fin n) (Fin (n ^ p)) ℝ`,
`(i + 1) * ((coeffMat i v *ᵥ kronPow x i) ⬝ᵥ (F_p *ᵥ kronPow x p))` equals
`reindexVec (pow_add n i p).symm ((kWayLyapunovRect (i + 1) F_p)ᵀ *ᵥ v) ⬝ᵥ kronPow x (i + p)`. -/
theorem kWayLyapunovRect_contraction_symmetric {n i p : ℕ}
    (F_p : Matrix (Fin n) (Fin (n ^ p)) ℝ)
    {v : Fin (n ^ (i + 1)) → ℝ} (hv : IsSymmetricCoeff v) (x : Fin n → ℝ) :
    ((i + 1 : ℝ)) * ((coeffMat i v *ᵥ kronPow x i) ⬝ᵥ (F_p *ᵥ kronPow x p)) =
      reindexVec (pow_add n i p).symm ((kWayLyapunovRect (i + 1) F_p)ᵀ *ᵥ v) ⬝ᵥ
        kronPow x (i + p) := by
  rw [reindexVec_dotProduct_left, ← kronVec_kronPow, transpose_mulVec_dotProduct,
    kWayLyapunovRect_succ_eq_sum, Matrix.sum_mulVec, dotProduct_sum]
  have hterm : ∀ r : Fin (i + 1),
      v ⬝ᵥ (kWayLyapunovRectTerm r F_p *ᵥ kronVec (kronPow x i) (kronPow x p)) =
        (coeffMat i v *ᵥ kronPow x i) ⬝ᵥ (F_p *ᵥ kronPow x p) := by
    intro r
    rw [kWayLyapunovRectTerm_mulVec_kronPow]
    let y : Fin n → ℝ := F_p *ᵥ kronPow x p
    let τ : Equiv.Perm (Fin (i + 1)) := Equiv.swap r (Fin.last i)
    rw [(isSymmetricCoeff_def v).mp hv (Function.update (fun _ ↦ x) r y) τ,
      dotProduct_comm (coeffMat i v *ᵥ kronPow x i) y,
      dotProduct_mulVec_eq_vecFlat_kronVec, coeffMat_def,
      vecFlat_vecFlatEquiv_symm, reindexVec_dotProduct_left]
    congr 1; ext idx; obtain ⟨α, rfl⟩ := (finTensorEquiv n (i + 1)).surjective idx
    rw [multiKron_apply_finTensorEquiv, reindexVec_apply, finTensorEquiv_succ_apply,
      Fin.cast_cast, Fin.cast_refl, id_eq, kronVec_apply_finProdFinEquiv,
      kronPow_apply_finTensorEquiv, Fin.prod_univ_castSucc]
    have hrest : (∏ q : Fin i,
          Function.update (fun _ : Fin (i + 1) ↦ x) r y (τ q.castSucc) (α q.castSucc)) =
        ∏ q : Fin i, x (α q.castSucc) :=
      Finset.prod_congr rfl fun q _ ↦ by
        have hne : τ q.castSucc ≠ r := fun heq ↦
          (Fin.castSucc_lt_last q).ne (τ.injective (by rw [heq, Equiv.swap_apply_right]))
        rw [Function.update_of_ne hne]
    rw [hrest, Equiv.swap_apply_right, Function.update_self]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]

/-- Right-reindexed form of `kWayLyapunovRect_contraction_symmetric` matching the column index
`Fin (n ^ i * n ^ p)` of `kWayLyapunovRect (i + 1) F_p`. -/
theorem kWayLyapunovRect_contraction_symmetric_reindexRight {n i p : ℕ}
    (F_p : Matrix (Fin n) (Fin (n ^ p)) ℝ)
    {v : Fin (n ^ (i + 1)) → ℝ} (hv : IsSymmetricCoeff v) (x : Fin n → ℝ) :
    ((i + 1 : ℝ)) * ((coeffMat i v *ᵥ kronPow x i) ⬝ᵥ (F_p *ᵥ kronPow x p)) =
      ((kWayLyapunovRect (i + 1) F_p)ᵀ *ᵥ v) ⬝ᵥ
        reindexVec (pow_add n i p) (kronPow x (i + p)) := by
  rw [kWayLyapunovRect_contraction_symmetric F_p hv x, reindexVec_dotProduct_left]

/-! ### 2. Reshaped BLAS Lyapunov products and $O(d n^{d + 1})$ complexity bounds -/

/-- For a symmetric coefficient vector `v : Fin (n ^ (i + 1)) → ℝ`, vectorizing the transposed
matricization `(coeffMat i v)ᵀ` recovers `v` reindexed along `n ^ (i + 1) = n * n ^ i`. -/
theorem IsSymmetricCoeff.vecFlat_transpose_coeffMat {n i : ℕ}
    {v : Fin (n ^ (i + 1)) → ℝ} (hv : IsSymmetricCoeff v) :
    vecFlat (coeffMat i v)ᵀ = reindexVec (pow_succ' n i) v := by
  have hperm := isSymmetricCoeff_iff_perm.mp hv
  ext idx; obtain ⟨⟨z, u⟩, rfl⟩ := finProdFinEquiv.surjective idx
  obtain ⟨α, rfl⟩ := (finTensorEquiv n i).surjective u
  rw [vecFlat_apply_finProdFinEquiv, transpose_apply, coeffMat_apply_finTensorEquiv,
    reindexVec_apply]
  let α₀ : Fin 1 → Fin n := fun _ ↦ z
  have hcast : Fin.cast (pow_succ' n i).symm (finProdFinEquiv (z, finTensorEquiv n i α)) =
      finTensorEquiv n (i + 1) (Fin.append α₀ α ∘ Fin.cast (Nat.add_comm 1 i).symm) := by
    have hz : (finTensorEquiv n 1 α₀).val = z.val := by
      rw [finTensorEquiv_succ_apply, Fin.val_cast, finProdFinEquiv_apply_val,
        finTensorEquiv_zero_apply]; simp [α₀]
    ext
    rw [Fin.val_cast, finTensorEquiv_cast_val_local (Nat.add_comm 1 i).symm (Fin.append α₀ α),
      finTensorEquiv_append, Fin.val_cast, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val, hz]
  let rotPerm : Equiv.Perm (Fin (i + 1)) :=
    { toFun := Fin.cases (Fin.last i) Fin.castSucc
      invFun := Fin.lastCases 0 Fin.succ
      left_inv := fun q ↦ by rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨q', rfl⟩ <;> simp
      right_inv := fun q ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) q }
  have hrot : Fin.append α₀ α ∘ Fin.cast (Nat.add_comm 1 i).symm =
      Fin.snoc (α := fun _ ↦ Fin n) α z ∘ rotPerm := by
    funext q; rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨q', rfl⟩
    · have h0 : Fin.cast (Nat.add_comm 1 i).symm (0 : Fin (i + 1)) = Fin.castAdd i 0 := rfl
      change (Fin.append α₀ α ∘ Fin.cast (Nat.add_comm 1 i).symm) 0 =
        Fin.snoc (α := fun _ ↦ Fin n) α z (Fin.cases (Fin.last i) Fin.castSucc 0)
      rw [Function.comp_apply, h0, Fin.append_left, Fin.cases_zero, Fin.snoc_last]
    · have hnat : Fin.cast (Nat.add_comm 1 i).symm q'.succ = Fin.natAdd 1 q' := by
        ext; simp; omega
      change (Fin.append α₀ α ∘ Fin.cast (Nat.add_comm 1 i).symm) q'.succ =
        Fin.snoc (α := fun _ ↦ Fin n) α z (Fin.cases (Fin.last i) Fin.castSucc q'.succ)
      rw [Function.comp_apply, hnat, Fin.append_right, Fin.cases_succ, Fin.snoc_castSucc]
  rw [hcast, hrot]
  exact hperm (Fin.snoc α z) rotPerm

/-- Level-3 BLAS reshaping identity for the leading Lyapunov summand: for symmetric
`v : Fin (n ^ (i + 1)) → ℝ` and `F_p : Matrix (Fin n) (Fin (n ^ p)) ℝ`,
`(F_pᵀ ⊗ I_{n^i}) *ᵥ v = vecFlat ((coeffMat i v)ᵀ * F_p)`. -/
theorem kronMat_transpose_one_mulVec_symmetric {n i p : ℕ}
    (F_p : Matrix (Fin n) (Fin (n ^ p)) ℝ)
    {v : Fin (n ^ (i + 1)) → ℝ} (hv : IsSymmetricCoeff v) :
    kronMat F_pᵀ (1 : Matrix (Fin (n ^ i)) (Fin (n ^ i)) ℝ) *ᵥ
        reindexVec (pow_succ' n i) v =
      vecFlat ((coeffMat i v)ᵀ * F_p) := by
  rw [← hv.vecFlat_transpose_coeffMat, ← vecFlat_mul_right_one]

/-- Column-dimension identity `(n ^ p * n ^ r) * n ^ (i - r) = n ^ p * n ^ i` for the Kronecker
shuffle acting on `vecFlat ((coeffMat i v)ᵀ * F_p)`. -/
theorem kWayLyapunovShuffle_col_dim {n i p : ℕ} (r : Fin (i + 1)) :
    (n ^ p * n ^ r.val) * n ^ (i - r.val) = n ^ p * n ^ i := by
  have hr : r.val ≤ i := Nat.lt_succ_iff.mp r.isLt
  calc (n ^ p * n ^ r.val) * n ^ (i - r.val) = n ^ p * (n ^ r.val * n ^ (i - r.val)) := by ring
    _ = n ^ p * n ^ (r.val + (i - r.val)) := by rw [← pow_add]
    _ = n ^ p * n ^ i := by congr 2; omega

/-- Every `r`-th summand of `(kWayLyapunovRect (i + 1) F_p)ᵀ *ᵥ v` for symmetric `v` is obtained
from the single matrix-matrix product `vecFlat ((coeffMat i v)ᵀ * F_p)` via the Kronecker-shuffle
permutation `S_{n^p × n^r} ⊗ I_{n^{i - r}}`. -/
theorem kWayLyapunovRectTerm_transpose_mulVec_symmetric {n i p : ℕ} (r : Fin (i + 1))
    (F_p : Matrix (Fin n) (Fin (n ^ p)) ℝ)
    {v : Fin (n ^ (i + 1)) → ℝ} (hv : IsSymmetricCoeff v) :
    (kWayLyapunovRectTerm r F_p)ᵀ *ᵥ v =
      reindexVec (kWayLyapunovRect_col_dim r)
        (kronMat (perfectShuffle (n ^ p) (n ^ r.val))
            (1 : Matrix (Fin (n ^ (i - r.val))) (Fin (n ^ (i - r.val))) ℝ) *ᵥ
          reindexVec (kWayLyapunovShuffle_col_dim r).symm
            (vecFlat ((coeffMat i v)ᵀ * F_p))) := by
  have hr : r.val ≤ i := Nat.lt_succ_iff.mp r.isLt
  have hperm := isSymmetricCoeff_iff_perm.mp hv
  ext idx
  obtain ⟨⟨uw, u₂⟩, hidx_cast⟩ :=
    finProdFinEquiv.surjective (Fin.cast (kWayLyapunovRect_col_dim r).symm idx)
  obtain ⟨⟨u₁, w⟩, rfl⟩ := finProdFinEquiv.surjective uw
  obtain ⟨α₁, rfl⟩ := (finTensorEquiv n r.val).surjective u₁
  obtain ⟨α₂, rfl⟩ := (finTensorEquiv n (i - r.val)).surjective u₂
  let α : Fin i → Fin n := Fin.append α₁ α₂ ∘ Fin.cast (by omega : i = r.val + (i - r.val))
  have hval_α : (finTensorEquiv n i α).val =
      (finProdFinEquiv (finTensorEquiv n r.val α₁, finTensorEquiv n (i - r.val) α₂)).val := by
    dsimp [α]; rw [finTensorEquiv_cast_val_local, finTensorEquiv_append, Fin.val_cast]
  have hrhs :
      reindexVec (kWayLyapunovRect_col_dim r)
        (kronMat (perfectShuffle (n ^ p) (n ^ r.val))
            (1 : Matrix (Fin (n ^ (i - r.val))) (Fin (n ^ (i - r.val))) ℝ) *ᵥ
          reindexVec (kWayLyapunovShuffle_col_dim r).symm (vecFlat ((coeffMat i v)ᵀ * F_p))) idx =
      ∑ z : Fin n, v (finTensorEquiv n (i + 1) (Fin.snoc α z)) * F_p z w := by
    rw [reindexVec_apply, ← hidx_cast]
    simp only [mulVec, dotProduct]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [kronMat_apply_finProdFinEquiv, Matrix.one_apply]
    rw [Finset.sum_eq_single (finProdFinEquiv (w, finTensorEquiv n r.val α₁))]
    · rw [Finset.sum_eq_single (finTensorEquiv n (i - r.val) α₂)]
      · have hshuf_one : perfectShuffle (n ^ p) (n ^ r.val)
            (finProdFinEquiv (finTensorEquiv n r.val α₁, w))
            (finProdFinEquiv (w, finTensorEquiv n r.val α₁)) = 1 := by simp
        have hpow_ri : n ^ (i - r.val) * n ^ r.val = n ^ i := by rw [← pow_add]; congr 1; omega
        have hcol_cast : Fin.cast (kWayLyapunovShuffle_col_dim r)
            (finProdFinEquiv (finProdFinEquiv (w, finTensorEquiv n r.val α₁),
              finTensorEquiv n (i - r.val) α₂)) = finProdFinEquiv (w, finTensorEquiv n i α) := by
          ext
          rw [Fin.val_cast, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val,
            finProdFinEquiv_apply_val, hval_α, finProdFinEquiv_apply_val]
          calc (finTensorEquiv n (i - r.val) α₂).val +
                n ^ (i - r.val) * ((finTensorEquiv n r.val α₁).val + n ^ r.val * w.val)
              = (finTensorEquiv n (i - r.val) α₂).val +
                  n ^ (i - r.val) * (finTensorEquiv n r.val α₁).val +
                  (n ^ (i - r.val) * n ^ r.val) * w.val := by ring
            _ = _ := by rw [hpow_ri]
        simp only [hshuf_one, ↓reduceIte, one_mul, reindexVec_apply, hcol_cast,
          vecFlat_apply_finProdFinEquiv, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun z _ ↦ by rw [transpose_apply, coeffMat_apply_finTensorEquiv]
      · intro b _ hb; simp [Ne.symm hb]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro a _ ha
      obtain ⟨⟨w', u'⟩, rfl⟩ := finProdFinEquiv.surjective a
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [perfectShuffle_apply_finProdFinEquiv]
      by_cases hcond : w = w' ∧ finTensorEquiv n r.val α₁ = u'
      · rcases hcond with ⟨rfl, rfl⟩; exact absurd rfl ha
      · rw [ite_eq_right hcond, zero_mul, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hrhs, kWayLyapunovRectTerm_def, reindexMat_transpose, transpose_kronMat, transpose_kronMat,
    transpose_one, transpose_one]
  simp only [mulVec, dotProduct]
  rw [← (finTensorEquiv n (i + 1)).sum_comp]
  have hlhs_term : ∀ β : Fin (i + 1) → Fin n,
      reindexMat (kWayLyapunovRect_col_dim r) (kWayLyapunovRect_row_dim r)
        (kronMat (kronMat (1 : Matrix (Fin (n ^ r.val)) (Fin (n ^ r.val)) ℝ) F_pᵀ)
          (1 : Matrix (Fin (n ^ (i - r.val))) (Fin (n ^ (i - r.val))) ℝ))
        idx (finTensorEquiv n (i + 1) β) * v (finTensorEquiv n (i + 1) β) =
      if (∀ q : Fin r.val, α₁ q = β ⟨q.val, by omega⟩) ∧
          (∀ q : Fin (i - r.val), α₂ q = β ⟨r.val + 1 + q.val, by omega⟩) then
        F_p (β r) w * v (finTensorEquiv n (i + 1) β) else 0 := by
    intro β
    let β₁ : Fin r.val → Fin n := fun q ↦ β ⟨q.val, by omega⟩
    let β₂ : Fin (i - r.val) → Fin n := fun q ↦ β ⟨r.val + 1 + q.val, by omega⟩
    rw [reindexMat_apply, ← hidx_cast, finTensorEquiv_split_three r β,
      kronMat_apply_finProdFinEquiv, kronMat_apply_finProdFinEquiv,
      Matrix.one_apply, Matrix.one_apply, transpose_apply]
    have h1 : finTensorEquiv n r.val α₁ = finTensorEquiv n r.val β₁ ↔ ∀ q, α₁ q = β₁ q := by
      rw [(finTensorEquiv n r.val).injective.eq_iff, funext_iff]
    have h2 : finTensorEquiv n (i - r.val) α₂ = finTensorEquiv n (i - r.val) β₂ ↔
        ∀ q, α₂ q = β₂ q := by rw [(finTensorEquiv n (i - r.val)).injective.eq_iff, funext_iff]
    by_cases hc1 : finTensorEquiv n r.val α₁ = finTensorEquiv n r.val β₁
    · by_cases hc2 : finTensorEquiv n (i - r.val) α₂ = finTensorEquiv n (i - r.val) β₂
      · rw [ite_eq_left hc1, ite_eq_left hc2, ite_eq_left ⟨h1.mp hc1, h2.mp hc2⟩, one_mul, mul_one]
      · have hn2 : ¬((∀ q, α₁ q = β₁ q) ∧ ∀ q, α₂ q = β₂ q) := fun h ↦ hc2 (h2.mpr h.2)
        rw [ite_eq_right hc2, ite_eq_right hn2, mul_zero, zero_mul]
    · have hn1 : ¬((∀ q, α₁ q = β₁ q) ∧ ∀ q, α₂ q = β₂ q) := fun h ↦ hc1 (h1.mpr h.1)
      rw [ite_eq_right hc1, ite_eq_right hn1, zero_mul, zero_mul, zero_mul]
  simp_rw [hlhs_term, ← Finset.sum_filter]
  let ins : Fin n → (Fin (i + 1) → Fin n) := fun z q ↦
    if hlt : q.val < r.val then α₁ ⟨q.val, hlt⟩
    else if heq : q.val = r.val then z
    else α₂ ⟨q.val - (r.val + 1), by have hqlt : q.val < i + 1 := q.isLt; omega⟩
  rw [← Finset.sum_bij (s := Finset.univ) (i := fun z _ ↦ ins z)
    (hi := fun z _ ↦ by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ⟨fun q ↦ ?_, fun q ↦ ?_⟩⟩
      · dsimp [ins]; rw [dite_eq_left q.isLt]
      · dsimp [ins]; have hq2 : q.val < i - r.val := q.isLt
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]; congr 1; ext; dsimp; omega)
    (i_inj := fun z₁ _ z₂ _ heq ↦ by simpa [ins] using congr_fun heq r)
    (i_surj := fun β hβ ↦ by
      rcases Finset.mem_filter.mp hβ with ⟨_, hβ₁, hβ₂⟩
      refine ⟨β r, Finset.mem_univ _, funext fun q ↦ ?_⟩
      have hqlt : q.val < i + 1 := q.isLt; dsimp [ins]
      by_cases hlt : q.val < r.val
      · rw [dite_eq_left hlt]; exact hβ₁ ⟨q.val, hlt⟩
      · rw [dite_eq_right hlt]
        by_cases heq : q.val = r.val
        · rw [dite_eq_left heq]; congr 1; ext; exact heq.symm
        · rw [dite_eq_right heq, hβ₂ ⟨q.val - (r.val + 1), by omega⟩]; congr 1; ext; dsimp; omega)
    (h := fun _ _ ↦ rfl)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hins_r : ins z r = z := by simp [ins]
  rw [hins_r]
  let fwd : Fin (i + 1) → Fin (i + 1) := fun q ↦
    if q.val < r.val then q else if q.val = r.val then Fin.last i
    else ⟨q.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le q.val 1) q.isLt⟩
  let bwd : Fin (i + 1) → Fin (i + 1) := fun q ↦
    if q.val < r.val then q else if hqi : q.val = i then r
    else ⟨q.val + 1, by have hqlt : q.val < i + 1 := q.isLt; omega⟩
  let σ : Equiv.Perm (Fin (i + 1)) :=
    { toFun := fwd, invFun := bwd
      left_inv := fun q ↦ by
        have hq : q.val < i + 1 := q.isLt; dsimp [fwd, bwd]
        by_cases h1 : q.val < r.val
        · simp [h1]
        · rw [ite_eq_right h1]
          by_cases h2 : q.val = r.val
          · rw [ite_eq_left h2]
            have hnr : ¬(i < r.val) := by omega
            simp only [Fin.val_last, hnr, ↓reduceIte, ↓reduceDIte]; ext; exact h2.symm
          · rw [ite_eq_right h2]; dsimp
            rw [ite_eq_right (by omega), dite_eq_right (by omega)]; ext; dsimp; omega
      right_inv := fun q ↦ by
        have hq : q.val < i + 1 := q.isLt; dsimp [fwd, bwd]
        by_cases h1 : q.val < r.val
        · simp [h1]
        · rw [ite_eq_right h1]
          by_cases h2 : q.val = i
          · rw [dite_eq_left h2]; simp only [lt_self_iff_false, ↓reduceIte]; ext; exact h2.symm
          · rw [dite_eq_right h2]
            have h3 : ¬(q.val + 1 < r.val) := by omega
            have h4 : q.val + 1 ≠ r.val := by omega
            simp [h3, h4] }
  have hσ_eq : ins z = Fin.snoc (α := fun _ ↦ Fin n) α z ∘ σ := by
    funext q; have hq : q.val < i + 1 := q.isLt
    change ins z q = Fin.snoc (α := fun _ ↦ Fin n) α z (fwd q); dsimp [ins, fwd]
    by_cases h1 : q.val < r.val
    · rw [dite_eq_left h1, ite_eq_left h1]
      have hqc : q = (⟨q.val, by omega⟩ : Fin i).castSucc := by ext; rfl
      have hcast_l : Fin.cast (by omega : i = r.val + (i - r.val)) ⟨q.val, by omega⟩ =
          Fin.castAdd (i - r.val) ⟨q.val, h1⟩ := by ext; simp
      conv_rhs => rw [hqc, Fin.snoc_castSucc]
      change α₁ ⟨q.val, h1⟩ = Fin.append α₁ α₂ (Fin.cast _ ⟨q.val, _⟩)
      rw [hcast_l, Fin.append_left]
    · rw [dite_eq_right h1, ite_eq_right h1]
      by_cases h2 : q.val = r.val
      · rw [dite_eq_left h2, ite_eq_left h2, Fin.snoc_last]
      · rw [dite_eq_right h2, ite_eq_right h2]
        have hqc : (⟨q.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le q.val 1) q.isLt⟩ : Fin (i + 1)) =
            (⟨q.val - 1, by omega⟩ : Fin i).castSucc := by ext; rfl
        have hcast_r : Fin.cast (by omega : i = r.val + (i - r.val)) ⟨q.val - 1, by omega⟩ =
            Fin.natAdd r.val ⟨q.val - (r.val + 1), by omega⟩ := by ext; simp; omega
        rw [hqc, Fin.snoc_castSucc]
        change α₂ ⟨q.val - (r.val + 1), _⟩ = Fin.append α₁ α₂ (Fin.cast _ ⟨q.val - 1, _⟩)
        rw [hcast_r, Fin.append_right]
  rw [hσ_eq, ← hperm (Fin.snoc α z) σ, mul_comm]

/-- Level-2 BLAS flop count `2 * n ^ (k + i)` for a naive dense matrix-vector product with the
`n^i × n^k` matrix `ℒ_i(F_p)`. -/
def naiveLyapunovTermFlops (n k i : ℕ) : ℕ := 2 * n ^ (k + i)

/-- Definitional expansion of `naiveLyapunovTermFlops`. -/
theorem naiveLyapunovTermFlops_def (n k i : ℕ) :
    naiveLyapunovTermFlops n k i = 2 * n ^ (k + i) := by rfl

/-- At the dominant index `i = k - 1` (`1 ≤ k`), naive evaluation of `ℒ_{k-1}(F_2)ᵀ v_{k-1}`
requires `2 * n ^ (2 * k - 1)` floating-point operations. -/
theorem naiveLyapunovTermFlops_dominant (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    naiveLyapunovTermFlops n k (k - 1) = 2 * n ^ (2 * k - 1) := by
  rw [naiveLyapunovTermFlops_def]; congr 2; omega

/-- Flop count for forming all `F_p` terms on the degree-`k` right-hand side using reshaped
level-3 BLAS matrix products `V_iᵀ * F_p` (`i = k + 1 - p` summands of cost `2 * n ^ (k + 1)`). -/
def reshapedFTermFlops (ℓ n k : ℕ) : ℕ :=
  ∑ p ∈ Finset.Icc 2 (min ℓ (k - 1)), 2 * (k + 1 - p) * n ^ (k + 1)

/-- Definitional expansion of `reshapedFTermFlops`. -/
theorem reshapedFTermFlops_def (ℓ n k : ℕ) :
    reshapedFTermFlops ℓ n k =
      ∑ p ∈ Finset.Icc 2 (min ℓ (k - 1)), 2 * (k + 1 - p) * n ^ (k + 1) := by rfl

/-- Naive level-2 BLAS flop count for forming all `F_p` terms on the degree-`k` right-hand side. -/
def naiveFTermFlops (ℓ n k : ℕ) : ℕ :=
  ∑ p ∈ Finset.Icc 2 (min ℓ (k - 1)), naiveLyapunovTermFlops n k (k + 1 - p)

/-- Definitional expansion of `naiveFTermFlops`. -/
theorem naiveFTermFlops_def (ℓ n k : ℕ) :
    naiveFTermFlops ℓ n k =
      ∑ p ∈ Finset.Icc 2 (min ℓ (k - 1)), naiveLyapunovTermFlops n k (k + 1 - p) := by rfl

/-- Flop count `(k - 3) * (2 * m * n ^ k)` for forming the degree-`k` `B`-terms from cached
products `V_iᵀ B`. -/
def bTermFlops (m n k : ℕ) : ℕ := (k - 3) * (2 * m * n ^ k)

/-- Definitional expansion of `bTermFlops`. -/
theorem bTermFlops_def (m n k : ℕ) : bTermFlops m n k = (k - 3) * (2 * m * n ^ k) := by rfl

/-- Flop count `(k - 1) * (2 * pOut * n ^ k)` for forming the degree-`k` output terms `H_pᵀ H_q`. -/
def hTermFlops (pOut n k : ℕ) : ℕ := (k - 1) * (2 * pOut * n ^ k)

/-- Definitional expansion of `hTermFlops`. -/
theorem hTermFlops_def (pOut n k : ℕ) : hTermFlops pOut n k = (k - 1) * (2 * pOut * n ^ k) := by rfl

/-- Upper-bound flop count `2 * ℓ * (2 * ℓ + 1) * k * m ^ 4 * n ^ k` for forming the degree-`k`
polynomial input `G_p` Kronecker terms. -/
def gTermFlops (ℓ m n k : ℕ) : ℕ := 2 * ℓ * (2 * ℓ + 1) * k * m ^ 4 * n ^ k

/-- Definitional expansion of `gTermFlops`. -/
theorem gTermFlops_def (ℓ m n k : ℕ) :
    gTermFlops ℓ m n k = 2 * ℓ * (2 * ℓ + 1) * k * m ^ 4 * n ^ k := by rfl

/-- Total flop count for forming the degree-`k` right-hand side of the polynomial energy system. -/
def rhsFormingFlops (ℓ m pOut n k : ℕ) : ℕ :=
  reshapedFTermFlops ℓ n k + bTermFlops m n k + hTermFlops pOut n k + gTermFlops ℓ m n k

/-- Definitional expansion of `rhsFormingFlops`. -/
theorem rhsFormingFlops_def (ℓ m pOut n k : ℕ) :
    rhsFormingFlops ℓ m pOut n k =
      reshapedFTermFlops ℓ n k + bTermFlops m n k + hTermFlops pOut n k + gTermFlops ℓ m n k := by
  rfl

/-- Flop-count scale `k * n ^ (k + 1)` of the Kronecker-structured `k`-way Lyapunov solver. -/
def kroneckerLyapunovSolveFlops (n k : ℕ) : ℕ := k * n ^ (k + 1)

/-- Definitional expansion of `kroneckerLyapunovSolveFlops`. -/
theorem kroneckerLyapunovSolveFlops_def (n k : ℕ) :
    kroneckerLyapunovSolveFlops n k = k * n ^ (k + 1) := by rfl

/-- Flop-count scale `n ^ (3 * k)` of a naive dense direct linear solve on `ℝ^{n^k}`. -/
def naiveDenseSolveFlops (n k : ℕ) : ℕ := n ^ (3 * k)

/-- Definitional expansion of `naiveDenseSolveFlops`. -/
theorem naiveDenseSolveFlops_def (n k : ℕ) : naiveDenseSolveFlops n k = n ^ (3 * k) := by rfl

/-- Flop-count scale `n ^ 3` of the degree-2 algebraic Riccati equation solve on `ℝ^{n × n}`. -/
def areBaseFlops (n : ℕ) : ℕ := n ^ 3

/-- Definitional expansion of `areBaseFlops`. -/
theorem areBaseFlops_def (n : ℕ) : areBaseFlops n = n ^ 3 := by rfl

/-- Total arithmetic flop count for computing both past and future degree-`d` polynomial
$\mathcal{H}_\infty$ energy approximations via reshaped BLAS assembly and structured `k`-way
Lyapunov solves. -/
def totalEnergyApproxFlops (ℓ m pOut d n : ℕ) : ℕ :=
  2 * (areBaseFlops n +
    ∑ k ∈ Finset.Icc 3 d, (rhsFormingFlops ℓ m pOut n k + kroneckerLyapunovSolveFlops n k))

/-- Definitional expansion of `totalEnergyApproxFlops`. -/
theorem totalEnergyApproxFlops_def (ℓ m pOut d n : ℕ) :
    totalEnergyApproxFlops ℓ m pOut d n =
      2 * (areBaseFlops n + ∑ k ∈ Finset.Icc 3 d,
        (rhsFormingFlops ℓ m pOut n k + kroneckerLyapunovSolveFlops n k)) := by rfl

/-- Total arithmetic flop count of the naive baseline (level-2 BLAS Lyapunov products and dense
`O(n^{3 k})` direct linear solves) for both past and future degree-`d` energy approximations. -/
def totalNaiveEnergyFlops (ℓ m pOut d n : ℕ) : ℕ :=
  2 * (areBaseFlops n + ∑ k ∈ Finset.Icc 3 d,
    (naiveFTermFlops ℓ n k + bTermFlops m n k + hTermFlops pOut n k +
      gTermFlops ℓ m n k + naiveDenseSolveFlops n k))

/-- Definitional expansion of `totalNaiveEnergyFlops`. -/
theorem totalNaiveEnergyFlops_def (ℓ m pOut d n : ℕ) :
    totalNaiveEnergyFlops ℓ m pOut d n =
      2 * (areBaseFlops n + ∑ k ∈ Finset.Icc 3 d,
        (naiveFTermFlops ℓ n k + bTermFlops m n k + hTermFlops pOut n k +
          gTermFlops ℓ m n k + naiveDenseSolveFlops n k)) := by rfl

/-- Explicit constant factor `C(ℓ, m, pOut)` bounding a single degree-`k` forming-and-solving step
by `C(ℓ, m, pOut) * k * n ^ (k + 1)`. -/
def stepFlopConst (ℓ m pOut : ℕ) : ℕ :=
  2 * ℓ + 2 * m + 2 * pOut + 2 * ℓ * (2 * ℓ + 1) * m ^ 4 + 1

/-- Per-step complexity bound: for fixed `(ℓ, m, pOut)` and any `n ≥ 1` and `k : ℕ`, forming and
solving the degree-`k` linear system requires at most `stepFlopConst ℓ m pOut * k * n ^ (k + 1)`
flops. -/
theorem rhsForming_add_solve_le (ℓ m pOut : ℕ) {n k : ℕ} (hn : 1 ≤ n) :
    rhsFormingFlops ℓ m pOut n k + kroneckerLyapunovSolveFlops n k ≤
      stepFlopConst ℓ m pOut * k * n ^ (k + 1) := by
  have hpow : n ^ k ≤ n ^ (k + 1) := Nat.pow_le_pow_right hn (Nat.le_succ k)
  have hf : reshapedFTermFlops ℓ n k ≤ (2 * ℓ) * k * n ^ (k + 1) := by
    rw [reshapedFTermFlops_def]
    have hsub : Finset.Icc 2 (min ℓ (k - 1)) ⊆ Finset.Icc 1 ℓ := fun p hp ↦ by
      rw [Finset.mem_Icc] at hp ⊢; exact ⟨by omega, le_trans hp.2 (min_le_left _ _)⟩
    calc (∑ p ∈ Finset.Icc 2 (min ℓ (k - 1)), 2 * (k + 1 - p) * n ^ (k + 1))
        ≤ ∑ _p ∈ Finset.Icc 2 (min ℓ (k - 1)), 2 * k * n ^ (k + 1) :=
          Finset.sum_le_sum fun p hp ↦ Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left 2 (by rw [Finset.mem_Icc] at hp; omega))
      _ ≤ ∑ _p ∈ Finset.Icc 1 ℓ, 2 * k * n ^ (k + 1) := Finset.sum_le_sum_of_subset hsub
      _ = (Finset.Icc 1 ℓ).card * (2 * k * n ^ (k + 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (2 * ℓ) * k * n ^ (k + 1) := by
          rw [Nat.card_Icc, show ℓ + 1 - 1 = ℓ by omega]; ring
  have hb : bTermFlops m n k ≤ (2 * m) * k * n ^ (k + 1) := by
    rw [bTermFlops_def]
    calc (k - 3) * (2 * m * n ^ k) ≤ k * (2 * m * n ^ (k + 1)) :=
          Nat.mul_le_mul (Nat.sub_le k 3) (Nat.mul_le_mul_left (2 * m) hpow)
      _ = (2 * m) * k * n ^ (k + 1) := by ring
  have hh : hTermFlops pOut n k ≤ (2 * pOut) * k * n ^ (k + 1) := by
    rw [hTermFlops_def]
    calc (k - 1) * (2 * pOut * n ^ k) ≤ k * (2 * pOut * n ^ (k + 1)) :=
          Nat.mul_le_mul (Nat.sub_le k 1) (Nat.mul_le_mul_left (2 * pOut) hpow)
      _ = (2 * pOut) * k * n ^ (k + 1) := by ring
  have hg : gTermFlops ℓ m n k ≤ (2 * ℓ * (2 * ℓ + 1) * m ^ 4) * k * n ^ (k + 1) := by
    rw [gTermFlops_def]
    calc 2 * ℓ * (2 * ℓ + 1) * k * m ^ 4 * n ^ k
        ≤ 2 * ℓ * (2 * ℓ + 1) * k * m ^ 4 * n ^ (k + 1) := Nat.mul_le_mul_left _ hpow
      _ = (2 * ℓ * (2 * ℓ + 1) * m ^ 4) * k * n ^ (k + 1) := by ring
  rw [rhsFormingFlops_def, kroneckerLyapunovSolveFlops_def, stepFlopConst]
  calc reshapedFTermFlops ℓ n k + bTermFlops m n k + hTermFlops pOut n k +
        gTermFlops ℓ m n k + k * n ^ (k + 1)
      ≤ (2 * ℓ) * k * n ^ (k + 1) + (2 * m) * k * n ^ (k + 1) + (2 * pOut) * k * n ^ (k + 1) +
          (2 * ℓ * (2 * ℓ + 1) * m ^ 4) * k * n ^ (k + 1) + 1 * (k * n ^ (k + 1)) := by linarith
    _ = (2 * ℓ + 2 * m + 2 * pOut + 2 * ℓ * (2 * ℓ + 1) * m ^ 4 + 1) * k * n ^ (k + 1) := by ring

/-- Geometric-series dominance bound: for all `n ≥ 2` and `d : ℕ`,
`∑ k ∈ Finset.Icc 3 d, k * n ^ (k + 1) ≤ 2 * d * n ^ (d + 1)`. -/
theorem sum_Icc_mul_pow_le {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    ∑ k ∈ Finset.Icc 3 d, k * n ^ (k + 1) ≤ 2 * d * n ^ (d + 1) := by
  have hrange : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), k * n ^ (k + 1) ≤ 2 * m * n ^ (m + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm_le : 2 * m * n ^ (m + 1) ≤ 2 * (m + 1) * n ^ (m + 1) :=
        Nat.mul_le_mul_right (n ^ (m + 1)) (Nat.mul_le_mul_left 2 (Nat.le_succ m))
      have hn_mul : 2 * (m + 1) * n ^ (m + 1) ≤ (m + 1) * n ^ (m + 2) := by
        calc 2 * (m + 1) * n ^ (m + 1) ≤ n * (m + 1) * n ^ (m + 1) :=
              Nat.mul_le_mul_right (n ^ (m + 1)) (Nat.mul_le_mul_right (m + 1) hn)
          _ = (m + 1) * n ^ (m + 2) := by rw [pow_succ]; ring
      calc (∑ k ∈ Finset.range (m + 1), k * n ^ (k + 1)) + (m + 1) * n ^ (m + 2)
          ≤ 2 * m * n ^ (m + 1) + (m + 1) * n ^ (m + 2) := Nat.add_le_add_right ih _
        _ ≤ 2 * (m + 1) * n ^ (m + 1) + (m + 1) * n ^ (m + 2) := Nat.add_le_add_right hm_le _
        _ ≤ (m + 1) * n ^ (m + 2) + (m + 1) * n ^ (m + 2) := Nat.add_le_add_right hn_mul _
        _ = 2 * (m + 1) * n ^ (m + 2) := by ring
  refine le_trans (Finset.sum_le_sum_of_subset fun k hk ↦ ?_) (hrange d)
  rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega

/-- Explicit global upper bound on `totalEnergyApproxFlops ℓ m pOut d n` for all `d ≥ 2` and
`n ≥ 2`. -/
theorem totalEnergyApproxFlops_le (ℓ m pOut : ℕ) {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) :
    totalEnergyApproxFlops ℓ m pOut d n ≤
      2 * (1 + 2 * stepFlopConst ℓ m pOut) * (d * n ^ (d + 1)) := by
  have hn1 : 1 ≤ n := by omega
  have hare : areBaseFlops n ≤ d * n ^ (d + 1) := by
    rw [areBaseFlops_def]
    calc n ^ 3 ≤ n ^ (d + 1) := Nat.pow_le_pow_right hn1 (by omega)
      _ = 1 * n ^ (d + 1) := (one_mul _).symm
      _ ≤ d * n ^ (d + 1) := Nat.mul_le_mul_right _ (by omega)
  have hsum : (∑ k ∈ Finset.Icc 3 d,
        (rhsFormingFlops ℓ m pOut n k + kroneckerLyapunovSolveFlops n k)) ≤
      2 * stepFlopConst ℓ m pOut * (d * n ^ (d + 1)) := by
    calc (∑ k ∈ Finset.Icc 3 d, (rhsFormingFlops ℓ m pOut n k + kroneckerLyapunovSolveFlops n k))
        ≤ ∑ k ∈ Finset.Icc 3 d, stepFlopConst ℓ m pOut * (k * n ^ (k + 1)) :=
          Finset.sum_le_sum fun k _ ↦ by
            simpa [mul_assoc] using rhsForming_add_solve_le ℓ m pOut hn1 (k := k)
      _ = stepFlopConst ℓ m pOut * ∑ k ∈ Finset.Icc 3 d, k * n ^ (k + 1) := by
          rw [← Finset.mul_sum]
      _ ≤ stepFlopConst ℓ m pOut * (2 * d * n ^ (d + 1)) :=
          Nat.mul_le_mul_left _ (sum_Icc_mul_pow_le hn d)
      _ = 2 * stepFlopConst ℓ m pOut * (d * n ^ (d + 1)) := by ring
  rw [totalEnergyApproxFlops_def]
  calc 2 * (areBaseFlops n + ∑ k ∈ Finset.Icc 3 d,
        (rhsFormingFlops ℓ m pOut n k + kroneckerLyapunovSolveFlops n k))
      ≤ 2 * (d * n ^ (d + 1) + 2 * stepFlopConst ℓ m pOut * (d * n ^ (d + 1))) :=
        Nat.mul_le_mul_left 2 (Nat.add_le_add hare hsum)
    _ = 2 * (1 + 2 * stepFlopConst ℓ m pOut) * (d * n ^ (d + 1)) := by ring

/-- Joint `IsBigO` complexity bound: for fixed system parameters `(ℓ, m, pOut)`, the total flop
count `totalEnergyApproxFlops ℓ m pOut d n` is `O(d * n ^ (d + 1))` uniformly on
`{(d, n) | 2 ≤ d ∧ 2 ≤ n}`. -/
theorem totalEnergyApproxFlops_isBigO (ℓ m pOut : ℕ) :
    (fun p : ℕ × ℕ ↦ (totalEnergyApproxFlops ℓ m pOut p.1 p.2 : ℝ))
      =O[Filter.principal {p : ℕ × ℕ | 2 ≤ p.1 ∧ 2 ≤ p.2}]
    (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) ^ (p.1 + 1)) := by
  refine Asymptotics.IsBigO.of_bound ((2 * (1 + 2 * stepFlopConst ℓ m pOut) : ℕ) : ℝ) ?_
  rw [Filter.eventually_principal]; rintro ⟨d, n⟩ ⟨hd, hn⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast totalEnergyApproxFlops_le ℓ m pOut hd hn

/-- Fixed-degree state-dimension scaling: for any fixed degree `d ≥ 2`,
`totalEnergyApproxFlops ℓ m pOut d n = O(n ^ (d + 1))` as `n → ∞`. -/
theorem totalEnergyApproxFlops_isBigO_atTop (ℓ m pOut : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    (fun n : ℕ ↦ (totalEnergyApproxFlops ℓ m pOut d n : ℝ))
      =O[Filter.atTop]
    (fun n : ℕ ↦ (n : ℝ) ^ (d + 1)) := by
  refine Asymptotics.IsBigO.of_bound (((2 * (1 + 2 * stepFlopConst ℓ m pOut) * d : ℕ) : ℝ)) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hle' : totalEnergyApproxFlops ℓ m pOut d n ≤
      (2 * (1 + 2 * stepFlopConst ℓ m pOut) * d) * n ^ (d + 1) := by
    simpa [mul_assoc] using totalEnergyApproxFlops_le ℓ m pOut hd hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hle'

private lemma tendsto_const_mul_inv_nat_atTop_zero (c : ℝ) (hc : 0 ≤ c) :
    Filter.Tendsto (fun n : ℕ ↦ c * ((n : ℝ))⁻¹) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (c / ε)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : c / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  calc c * ((n : ℝ))⁻¹ = c / (n : ℝ) := (div_eq_mul_inv c (n : ℝ)).symm
    _ < ((n : ℝ) * ε) / (n : ℝ) := div_lt_div_of_pos_right ((div_lt_iff₀ hε).mp hlt) hn_pos
    _ = ε := mul_div_cancel_left₀ ε hn_pos.ne'

/-- Strict asymptotic speedup of Kronecker-structured polynomial energy computation over naive
dense linear solves: for every approximation degree `d ≥ 3`, the flop ratio
`totalEnergyApproxFlops / totalNaiveEnergyFlops` tends to `0` as `n → ∞`. -/
theorem tendsto_energyFlops_div_naiveFlops (ℓ m pOut : ℕ) {d : ℕ} (hd : 3 ≤ d) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (totalEnergyApproxFlops ℓ m pOut d n : ℝ) / (totalNaiveEnergyFlops ℓ m pOut d n : ℝ))
      Filter.atTop (nhds 0) := by
  let C : ℕ := 2 * (1 + 2 * stepFlopConst ℓ m pOut) * d
  have hlim := tendsto_const_mul_inv_nat_atTop_zero ((C : ℝ) / 2) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with n; positivity
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hnum_nat : totalEnergyApproxFlops ℓ m pOut d n ≤ C * n ^ (d + 1) := by
      simpa [C, mul_assoc] using totalEnergyApproxFlops_le ℓ m pOut (by omega) hn
    have hden_nat : 2 * n * n ^ (d + 1) ≤ totalNaiveEnergyFlops ℓ m pOut d n := by
      let fNaive : ℕ → ℕ := fun k ↦ naiveFTermFlops ℓ n k + bTermFlops m n k +
        hTermFlops pOut n k + gTermFlops ℓ m n k + naiveDenseSolveFlops n k
      have hterm : naiveDenseSolveFlops n d ≤ ∑ k ∈ Finset.Icc 3 d, fNaive k :=
        le_trans (Nat.le_add_left _ _) (Finset.single_le_sum (f := fNaive)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hd, le_rfl⟩))
      have hpow3 : n * n ^ (d + 1) ≤ n ^ (3 * d) := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
      rw [totalNaiveEnergyFlops_def, mul_assoc]
      exact Nat.mul_le_mul_left 2
        (le_trans ((naiveDenseSolveFlops_def n d).symm ▸ hpow3)
          (le_trans hterm (Nat.le_add_left _ _)))
    have hnum : (totalEnergyApproxFlops ℓ m pOut d n : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ (d + 1) := by
      exact_mod_cast hnum_nat
    have hden : (2 : ℝ) * (n : ℝ) * (n : ℝ) ^ (d + 1) ≤
        (totalNaiveEnergyFlops ℓ m pOut d n : ℝ) := by exact_mod_cast hden_nat
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (d + 1) := pow_pos hn_pos _
    calc (totalEnergyApproxFlops ℓ m pOut d n : ℝ) / (totalNaiveEnergyFlops ℓ m pOut d n : ℝ)
        ≤ ((C : ℝ) * (n : ℝ) ^ (d + 1)) / ((2 : ℝ) * (n : ℝ) * (n : ℝ) ^ (d + 1)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = ((C : ℝ) / 2) * ((n : ℝ))⁻¹ := by field_simp [hn_pos.ne', hpow_pos.ne']

/-! ### 3. Cable-actuated von Kármán Euler–Bernoulli beam and bivariate Taylor bounds -/

/-- Axial force `N_{xx} = E * A * (w_x + (1 / 2) * v_x ^ 2)` of a von Kármán geometrically
nonlinear beam with elastic modulus `E`, cross-sectional area `A`, axial strain `w_x`, and
transverse slope `v_x`. -/
noncomputable def vonKarmanAxialForce (E A w_x v_x : ℝ) : ℝ :=
  E * A * (w_x + (1 / 2 : ℝ) * v_x ^ 2)

/-- Definitional expansion of `vonKarmanAxialForce`. -/
theorem vonKarmanAxialForce_def (E A w_x v_x : ℝ) :
    vonKarmanAxialForce E A w_x v_x = E * A * (w_x + (1 / 2 : ℝ) * v_x ^ 2) := by rfl

/-- When the transverse slope `v_x` vanishes, `vonKarmanAxialForce` recovers `E * A * w_x`. -/
@[simp, grind =]
theorem vonKarmanAxialForce_zero_slope (E A w_x : ℝ) :
    vonKarmanAxialForce E A w_x 0 = E * A * w_x := by simp [vonKarmanAxialForce]

/-- Euler–Bernoulli bending moment `M_{xx} = E * I * v_xx` with elastic modulus `E`, second moment
of area `I`, and curvature `v_xx`. -/
def eulerBernoulliMoment (E I v_xx : ℝ) : ℝ := E * I * v_xx

/-- Definitional expansion of `eulerBernoulliMoment`. -/
theorem eulerBernoulliMoment_def (E I v_xx : ℝ) :
    eulerBernoulliMoment E I v_xx = E * I * v_xx := by rfl

/-- Cosine of the tip cable angle `cos θ = (L + w_L) / √((L + w_L)^2 + v_L^2)`. -/
noncomputable def cableCosTheta (L wL vL : ℝ) : ℝ :=
  (L + wL) / Real.sqrt ((L + wL) ^ 2 + vL ^ 2)

/-- Definitional expansion of `cableCosTheta`. -/
theorem cableCosTheta_def (L wL vL : ℝ) :
    cableCosTheta L wL vL = (L + wL) / Real.sqrt ((L + wL) ^ 2 + vL ^ 2) := by rfl

/-- Sine of the tip cable angle `sin θ = v_L / √((L + w_L)^2 + v_L^2)`. -/
noncomputable def cableSinTheta (L wL vL : ℝ) : ℝ :=
  vL / Real.sqrt ((L + wL) ^ 2 + vL ^ 2)

/-- Definitional expansion of `cableSinTheta`. -/
theorem cableSinTheta_def (L wL vL : ℝ) :
    cableSinTheta L wL vL = vL / Real.sqrt ((L + wL) ^ 2 + vL ^ 2) := by rfl

/-- Exact trigonometric identity `cos² θ + sin² θ = 1` whenever `(L + wL) ^ 2 + vL ^ 2 ≠ 0`. -/
theorem cableCosTheta_sq_add_cableSinTheta_sq {L wL vL : ℝ} (h : (L + wL) ^ 2 + vL ^ 2 ≠ 0) :
    (cableCosTheta L wL vL) ^ 2 + (cableSinTheta L wL vL) ^ 2 = 1 := by
  rw [cableCosTheta_def, cableSinTheta_def, div_pow, div_pow, ← add_div,
    Real.sq_sqrt (by positivity), div_self h]

/-- At zero tip deflection (`wL = 0, vL = 0`) for `0 < L`, `cableCosTheta L 0 0 = 1`. -/
@[simp, grind =]
theorem cableCosTheta_zero_zero {L : ℝ} (hL : 0 < L) : cableCosTheta L 0 0 = 1 := by
  rw [cableCosTheta_def, add_zero, sq (0 : ℝ), mul_zero, add_zero, Real.sqrt_sq hL.le,
    div_self hL.ne']

/-- At zero tip deflection (`wL = 0, vL = 0`), `cableSinTheta L 0 0 = 0`. -/
@[simp, grind =]
theorem cableSinTheta_zero_zero (L : ℝ) : cableSinTheta L 0 0 = 0 := by simp [cableSinTheta]

/-- Exact forced-end cable boundary load vector
`![-(u_1 + u_2) cos θ, -(u_1 + u_2) sin θ, δ (u_1 - u_2) cos θ]`. -/
noncomputable def cableBoundaryForce (δ L wL vL : ℝ) (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![-(u 0 + u 1) * cableCosTheta L wL vL, -(u 0 + u 1) * cableSinTheta L wL vL,
    δ * (u 0 - u 1) * cableCosTheta L wL vL]

/-- Definitional expansion of `cableBoundaryForce`. -/
theorem cableBoundaryForce_def (δ L wL vL : ℝ) (u : Fin 2 → ℝ) :
    cableBoundaryForce δ L wL vL u =
      ![-(u 0 + u 1) * cableCosTheta L wL vL, -(u 0 + u 1) * cableSinTheta L wL vL,
        δ * (u 0 - u 1) * cableCosTheta L wL vL] := by rfl

/-- Third-order bivariate Taylor polynomial `1 - v_L^2 / (2 L^2) + w_L v_L^2 / L^3` of
`cableCosTheta L wL vL` around `(wL, vL) = (0, 0)`. -/
noncomputable def cableCosThetaCubic (L wL vL : ℝ) : ℝ :=
  1 - vL ^ 2 / (2 * L ^ 2) + wL * vL ^ 2 / L ^ 3

/-- Definitional expansion of `cableCosThetaCubic`. -/
theorem cableCosThetaCubic_def (L wL vL : ℝ) :
    cableCosThetaCubic L wL vL = 1 - vL ^ 2 / (2 * L ^ 2) + wL * vL ^ 2 / L ^ 3 := by rfl

/-- Third-order bivariate Taylor polynomial
`v_L / L - w_L v_L / L^2 + (2 w_L^2 v_L - v_L^3) / (2 L^3)` of `cableSinTheta L wL vL`. -/
noncomputable def cableSinThetaCubic (L wL vL : ℝ) : ℝ :=
  vL / L - wL * vL / L ^ 2 + (2 * wL ^ 2 * vL - vL ^ 3) / (2 * L ^ 3)

/-- Definitional expansion of `cableSinThetaCubic`. -/
theorem cableSinThetaCubic_def (L wL vL : ℝ) :
    cableSinThetaCubic L wL vL =
      vL / L - wL * vL / L ^ 2 + (2 * wL ^ 2 * vL - vL ^ 3) / (2 * L ^ 3) := by rfl

/-- Cubic Taylor approximation of the forced-end cable boundary load vector. -/
noncomputable def cableBoundaryForceCubic (δ L wL vL : ℝ) (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![-(u 0 + u 1) * cableCosThetaCubic L wL vL, -(u 0 + u 1) * cableSinThetaCubic L wL vL,
    δ * (u 0 - u 1) * cableCosThetaCubic L wL vL]

/-- Definitional expansion of `cableBoundaryForceCubic`. -/
theorem cableBoundaryForceCubic_def (δ L wL vL : ℝ) (u : Fin 2 → ℝ) :
    cableBoundaryForceCubic δ L wL vL u =
      ![-(u 0 + u 1) * cableCosThetaCubic L wL vL, -(u 0 + u 1) * cableSinThetaCubic L wL vL,
        δ * (u 0 - u 1) * cableCosThetaCubic L wL vL] := by rfl

private lemma poly_coeff_bound {ξ : ℝ} (h1 : -(1 / 2 : ℝ) ≤ ξ) (h2 : ξ ≤ 1 / 2) :
    |(1 + ξ) ^ 2 * (ξ - 1 / 2) ^ 2 + 2 * ξ - 1| ≤ 5 := by
  have hsq1 : (1 + ξ) ^ 2 ≤ 9 / 4 := by nlinarith
  have hsq2 : (ξ - 1 / 2) ^ 2 ≤ 1 := by nlinarith
  have hprod_le : (1 + ξ) ^ 2 * (ξ - 1 / 2) ^ 2 ≤ 9 / 4 :=
    le_trans (mul_le_mul hsq1 hsq2 (sq_nonneg _) (by positivity)) (mul_one _).le
  have hprod_nn : 0 ≤ (1 + ξ) ^ 2 * (ξ - 1 / 2) ^ 2 := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_cos_algebraic {ξ b t R : ℝ} (ht_nn : 0 ≤ t) (ht_half : t ≤ 1 / 2)
    (hξ_t : |ξ| ≤ t) (hb_t : |b| ≤ t) (hR_half : 1 / 2 ≤ R)
    (hR_sq : R ^ 2 = (1 + ξ) ^ 2 + b ^ 2) :
    |(1 + ξ) / R - (1 - b ^ 2 / 2 + ξ * b ^ 2)| ≤ 40 * t ^ 4 := by
  have hξ_bd : -(1 / 2 : ℝ) ≤ ξ ∧ ξ ≤ 1 / 2 := abs_le.mp (le_trans hξ_t ht_half)
  have hb_bd : -(1 / 2 : ℝ) ≤ b ∧ b ≤ 1 / 2 := abs_le.mp (le_trans hb_t ht_half)
  have ha_half : 1 / 2 ≤ 1 + ξ := by linarith [hξ_bd.1]
  have hP_nn : 0 ≤ 1 - b ^ 2 / 2 + ξ * b ^ 2 := by nlinarith [hξ_bd.1, hb_bd.1, hb_bd.2]
  have hap_half : 1 / 2 ≤ (1 + ξ) + R * (1 - b ^ 2 / 2 + ξ * b ^ 2) := by
    have hRP_nn : 0 ≤ R * (1 - b ^ 2 / 2 + ξ * b ^ 2) := mul_nonneg (by linarith) hP_nn
    linarith
  have hden_ge : 1 / 4 ≤ R * ((1 + ξ) + R * (1 - b ^ 2 / 2 + ξ * b ^ 2)) := by
    calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ _ := mul_le_mul hR_half hap_half (by positivity) (by linarith)
  have hden_pos : 0 < R * ((1 + ξ) + R * (1 - b ^ 2 / 2 + ξ * b ^ 2)) := by linarith
  have hR_ne : R ≠ 0 := by linarith
  have hrat : (1 + ξ) / R - (1 - b ^ 2 / 2 + ξ * b ^ 2) =
      ((1 + ξ) ^ 2 - ((1 + ξ) ^ 2 + b ^ 2) * (1 - b ^ 2 / 2 + ξ * b ^ 2) ^ 2) /
        (R * ((1 + ξ) + R * (1 - b ^ 2 / 2 + ξ * b ^ 2))) := by
    rw [← hR_sq, eq_div_iff hden_pos.ne', sub_mul]
    have hmul : (1 + ξ) / R * (R * (1 + ξ + R * (1 - b ^ 2 / 2 + ξ * b ^ 2))) =
        (1 + ξ) * (1 + ξ + R * (1 - b ^ 2 / 2 + ξ * b ^ 2)) := by field_simp [hR_ne]
    rw [hmul]; ring
  have hpoly : (1 + ξ) ^ 2 - ((1 + ξ) ^ 2 + b ^ 2) * (1 - b ^ 2 / 2 + ξ * b ^ 2) ^ 2 =
      (-(3 + 2 * ξ)) * (ξ ^ 2 * b ^ 2) +
        (-((1 + ξ) ^ 2 * (ξ - 1 / 2) ^ 2 + 2 * ξ - 1)) * b ^ 4 +
        (-((ξ - 1 / 2) ^ 2)) * b ^ 6 := by ring
  have hξ_sq : ξ ^ 2 ≤ t ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg ht_nn])
  have hb_sq : b ^ 2 ≤ t ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg ht_nn])
  have hm1 : ξ ^ 2 * b ^ 2 ≤ t ^ 4 := by
    calc ξ ^ 2 * b ^ 2 ≤ t ^ 2 * t ^ 2 := mul_le_mul hξ_sq hb_sq (sq_nonneg b) (sq_nonneg t)
      _ = t ^ 4 := by ring
  have hm2 : b ^ 4 ≤ t ^ 4 := by
    calc b ^ 4 = b ^ 2 * b ^ 2 := by ring
      _ ≤ t ^ 2 * t ^ 2 := mul_le_mul hb_sq hb_sq (sq_nonneg b) (sq_nonneg t)
      _ = t ^ 4 := by ring
  have hm3 : b ^ 6 ≤ t ^ 4 := by
    have hb2_le1 : b ^ 2 ≤ 1 := by nlinarith [hb_bd.1, hb_bd.2]
    calc b ^ 6 = b ^ 2 * b ^ 4 := by ring
      _ ≤ 1 * t ^ 4 := mul_le_mul hb2_le1 hm2 (by positivity) zero_le_one
      _ = t ^ 4 := one_mul _
  have hc1 : |-(3 + 2 * ξ)| ≤ 4 := abs_le.mpr ⟨by linarith [hξ_bd.2], by linarith [hξ_bd.1]⟩
  have hc2 : |(1 + ξ) ^ 2 * (ξ - 1 / 2) ^ 2 + 2 * ξ - 1| ≤ 5 := poly_coeff_bound hξ_bd.1 hξ_bd.2
  have hc3 : |(ξ - 1 / 2) ^ 2| ≤ 1 :=
    abs_le.mpr ⟨by nlinarith [hξ_bd.1, hξ_bd.2], by nlinarith [hξ_bd.1, hξ_bd.2]⟩
  have ht1 : |(-(3 + 2 * ξ)) * (ξ ^ 2 * b ^ 2)| ≤ 4 * t ^ 4 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ ξ ^ 2 * b ^ 2 by positivity)]
    exact mul_le_mul hc1 hm1 (by positivity) (by positivity)
  have ht2 : |(-((1 + ξ) ^ 2 * (ξ - 1 / 2) ^ 2 + 2 * ξ - 1)) * b ^ 4| ≤ 5 * t ^ 4 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ b ^ 4 by positivity)]
    exact mul_le_mul hc2 hm2 (by positivity) (by positivity)
  have ht3 : |(-((ξ - 1 / 2) ^ 2)) * b ^ 6| ≤ 1 * t ^ 4 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ b ^ 6 by positivity)]
    exact mul_le_mul hc3 hm3 (by positivity) (by positivity)
  have hnum_le : |(1 + ξ) ^ 2 - ((1 + ξ) ^ 2 + b ^ 2) * (1 - b ^ 2 / 2 + ξ * b ^ 2) ^ 2| ≤
      10 * t ^ 4 := by
    rw [hpoly]
    calc _ ≤ |(-(3 + 2 * ξ)) * (ξ ^ 2 * b ^ 2) +
              (-((1 + ξ) ^ 2 * (ξ - 1 / 2) ^ 2 + 2 * ξ - 1)) * b ^ 4| +
            |(-((ξ - 1 / 2) ^ 2)) * b ^ 6| := abs_add_le _ _
      _ ≤ |(-(3 + 2 * ξ)) * (ξ ^ 2 * b ^ 2)| +
            |(-((1 + ξ) ^ 2 * (ξ - 1 / 2) ^ 2 + 2 * ξ - 1)) * b ^ 4| +
            |(-((ξ - 1 / 2) ^ 2)) * b ^ 6| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 4 * t ^ 4 + 5 * t ^ 4 + 1 * t ^ 4 := add_le_add (add_le_add ht1 ht2) ht3
      _ = 10 * t ^ 4 := by ring
  rw [hrat, abs_div, abs_of_pos hden_pos]
  exact le_trans (div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge) (by ring_nf; rfl)

private lemma abs_sin_algebraic {ξ b t R : ℝ} (ht_nn : 0 ≤ t) (ht_half : t ≤ 1 / 2)
    (hξ_t : |ξ| ≤ t) (hb_t : |b| ≤ t) (hR_half : 1 / 2 ≤ R)
    (hR_sq : R ^ 2 = (1 + ξ) ^ 2 + b ^ 2) :
    |b / R - (b - ξ * b + (2 * ξ ^ 2 * b - b ^ 3) / 2)| ≤ 45 * t ^ 4 := by
  have hcos := abs_cos_algebraic ht_nn ht_half hξ_t hb_t hR_half hR_sq
  have hξ_bd : -(1 / 2 : ℝ) ≤ ξ ∧ ξ ≤ 1 / 2 := abs_le.mp (le_trans hξ_t ht_half)
  have ha_half : 1 / 2 ≤ 1 + ξ := by linarith [hξ_bd.1]
  have ha_pos : 0 < 1 + ξ := by linarith
  have hR_pos : 0 < R := by linarith
  have hdecomp : b / R - (b - ξ * b + (2 * ξ ^ 2 * b - b ^ 3) / 2) =
      (b / (1 + ξ)) * ((1 + ξ) / R - (1 - b ^ 2 / 2 + ξ * b ^ 2)) +
        (-ξ ^ 3 * b + (3 / 2 : ℝ) * ξ * b ^ 3) / (1 + ξ) := by
    field_simp [ha_pos.ne', hR_pos.ne']; ring
  have hba_le : |b / (1 + ξ)| ≤ 1 := by
    rw [abs_div, abs_of_pos ha_pos]
    exact (div_le_one ha_pos).mpr (le_trans (le_trans hb_t ht_half) ha_half)
  have hm_31 : |ξ| ^ 3 * |b| ≤ t ^ 4 := by
    calc |ξ| ^ 3 * |b| ≤ t ^ 3 * t :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg ξ) hξ_t 3) hb_t (abs_nonneg b) (by positivity)
      _ = t ^ 4 := by ring
  have hm_13 : |ξ| * |b| ^ 3 ≤ t ^ 4 := by
    calc |ξ| * |b| ^ 3 ≤ t * t ^ 3 :=
          mul_le_mul hξ_t (pow_le_pow_left₀ (abs_nonneg b) hb_t 3) (by positivity) ht_nn
      _ = t ^ 4 := by ring
  have hrem_num : |-ξ ^ 3 * b + (3 / 2 : ℝ) * ξ * b ^ 3| ≤ (5 / 2 : ℝ) * t ^ 4 := by
    have ht1 : |-ξ ^ 3 * b| = |ξ| ^ 3 * |b| := by rw [neg_mul, abs_neg, abs_mul, abs_pow]
    have ht2 : |(3 / 2 : ℝ) * ξ * b ^ 3| = (3 / 2 : ℝ) * (|ξ| * |b| ^ 3) := by
      rw [mul_assoc, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 2)]
    calc |-ξ ^ 3 * b + (3 / 2 : ℝ) * ξ * b ^ 3|
        ≤ |-ξ ^ 3 * b| + |(3 / 2 : ℝ) * ξ * b ^ 3| := abs_add_le _ _
      _ = |ξ| ^ 3 * |b| + (3 / 2 : ℝ) * (|ξ| * |b| ^ 3) := by rw [ht1, ht2]
      _ ≤ t ^ 4 + (3 / 2 : ℝ) * t ^ 4 := by linarith
      _ = (5 / 2 : ℝ) * t ^ 4 := by ring
  have hrem_div : |(-ξ ^ 3 * b + (3 / 2 : ℝ) * ξ * b ^ 3) / (1 + ξ)| ≤ 5 * t ^ 4 := by
    rw [abs_div, abs_of_pos ha_pos]
    exact le_trans (div_le_div₀ (by positivity) hrem_num (by norm_num) ha_half) (by ring_nf; rfl)
  have hterm1 : |(b / (1 + ξ)) * ((1 + ξ) / R - (1 - b ^ 2 / 2 + ξ * b ^ 2))| ≤ 40 * t ^ 4 := by
    rw [abs_mul]
    exact le_trans (mul_le_mul hba_le hcos (abs_nonneg _) zero_le_one) (by ring_nf; rfl)
  rw [hdecomp]
  calc _ ≤ |(b / (1 + ξ)) * ((1 + ξ) / R - (1 - b ^ 2 / 2 + ξ * b ^ 2))| +
          |(-ξ ^ 3 * b + (3 / 2 : ℝ) * ξ * b ^ 3) / (1 + ξ)| := abs_add_le _ _
    _ ≤ 40 * t ^ 4 + 5 * t ^ 4 := add_le_add hterm1 hrem_div
    _ = 45 * t ^ 4 := by ring

private lemma abs_cableTrig_sub_cubic_le {L : ℝ} (hL : 0 < L) {q : Fin 2 → ℝ} (hq : ‖q‖ ≤ L / 2) :
    |cableCosTheta L (q 0) (q 1) - cableCosThetaCubic L (q 0) (q 1)| ≤ (40 / L ^ 4) * ‖q‖ ^ 4 ∧
      |cableSinTheta L (q 0) (q 1) - cableSinThetaCubic L (q 0) (q 1)| ≤
        (45 / L ^ 4) * ‖q‖ ^ 4 := by
  have hq0 : |q 0| ≤ ‖q‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm q 0
  have hq1 : |q 1| ≤ ‖q‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm q 1
  have ht_half : ‖q‖ / L ≤ 1 / 2 := by rw [div_le_iff₀ hL]; linarith
  have hξ_t : |q 0 / L| ≤ ‖q‖ / L := by
    rw [abs_div, abs_of_pos hL]; exact div_le_div_of_nonneg_right hq0 hL.le
  have hb_t : |q 1 / L| ≤ ‖q‖ / L := by
    rw [abs_div, abs_of_pos hL]; exact div_le_div_of_nonneg_right hq1 hL.le
  have hξ_low : -(1 / 2 : ℝ) ≤ q 0 / L := (abs_le.mp (le_trans hξ_t ht_half)).1
  have ha_half : 1 / 2 ≤ 1 + q 0 / L := by linarith
  have hR_half : 1 / 2 ≤ Real.sqrt ((1 + q 0 / L) ^ 2 + (q 1 / L) ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [ha_half])
  have hR_sq : (Real.sqrt ((1 + q 0 / L) ^ 2 + (q 1 / L) ^ 2)) ^ 2 =
      (1 + q 0 / L) ^ 2 + (q 1 / L) ^ 2 := Real.sq_sqrt (by positivity)
  have hrad : Real.sqrt ((L + q 0) ^ 2 + (q 1) ^ 2) =
      L * Real.sqrt ((1 + q 0 / L) ^ 2 + (q 1 / L) ^ 2) := by
    have hsq : (L + q 0) ^ 2 + (q 1) ^ 2 = L ^ 2 * ((1 + q 0 / L) ^ 2 + (q 1 / L) ^ 2) := by
      field_simp [hL.ne']
    rw [hsq, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le]
  refine ⟨?_, ?_⟩
  · have hcos_eq : cableCosTheta L (q 0) (q 1) =
        (1 + q 0 / L) / Real.sqrt ((1 + q 0 / L) ^ 2 + (q 1 / L) ^ 2) := by
      rw [cableCosTheta_def, hrad, show L + q 0 = L * (1 + q 0 / L) by field_simp [hL.ne'],
        mul_div_mul_left _ _ hL.ne']
    have hcub_eq : cableCosThetaCubic L (q 0) (q 1) =
        1 - (q 1 / L) ^ 2 / 2 + (q 0 / L) * (q 1 / L) ^ 2 := by
      rw [cableCosThetaCubic_def]; field_simp [hL.ne']
    rw [hcos_eq, hcub_eq]
    calc _ ≤ 40 * (‖q‖ / L) ^ 4 :=
          abs_cos_algebraic (by positivity) ht_half hξ_t hb_t hR_half hR_sq
      _ = (40 / L ^ 4) * ‖q‖ ^ 4 := by field_simp [hL.ne']
  · have hsin_eq : cableSinTheta L (q 0) (q 1) =
        (q 1 / L) / Real.sqrt ((1 + q 0 / L) ^ 2 + (q 1 / L) ^ 2) := by
      rw [cableSinTheta_def, hrad, div_mul_eq_div_div]
    have hcub_eq : cableSinThetaCubic L (q 0) (q 1) = q 1 / L - (q 0 / L) * (q 1 / L) +
        (2 * (q 0 / L) ^ 2 * (q 1 / L) - (q 1 / L) ^ 3) / 2 := by
      rw [cableSinThetaCubic_def]; field_simp [hL.ne']
    rw [hsin_eq, hcub_eq]
    calc _ ≤ 45 * (‖q‖ / L) ^ 4 :=
          abs_sin_algebraic (by positivity) ht_half hξ_t hb_t hR_half hR_sq
      _ = (45 / L ^ 4) * ‖q‖ ^ 4 := by field_simp [hL.ne']

/-- Fourth-order bivariate Taylor remainder bound for `cos θ`: for `0 < L`,
`cableCosTheta L (q 0) (q 1) - cableCosThetaCubic L (q 0) (q 1) = O(‖q‖ ^ 4)` as
`q → 0` in `Fin 2 → ℝ`. -/
theorem cableCosTheta_sub_cubic_isBigO {L : ℝ} (hL : 0 < L) :
    (fun q : Fin 2 → ℝ ↦ cableCosTheta L (q 0) (q 1) - cableCosThetaCubic L (q 0) (q 1))
      =O[nhds 0]
    (fun q : Fin 2 → ℝ ↦ ‖q‖ ^ 4) := by
  refine Asymptotics.IsBigO.of_bound (40 / L ^ 4) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℝ) (half_pos hL)] with q hq
  rw [Metric.mem_ball, dist_zero_right] at hq
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg q) 4)]
  exact (abs_cableTrig_sub_cubic_le hL hq.le).1

/-- Fourth-order bivariate Taylor remainder bound for `sin θ`: for `0 < L`,
`cableSinTheta L (q 0) (q 1) - cableSinThetaCubic L (q 0) (q 1) = O(‖q‖ ^ 4)` as
`q → 0` in `Fin 2 → ℝ`. -/
theorem cableSinTheta_sub_cubic_isBigO {L : ℝ} (hL : 0 < L) :
    (fun q : Fin 2 → ℝ ↦ cableSinTheta L (q 0) (q 1) - cableSinThetaCubic L (q 0) (q 1))
      =O[nhds 0]
    (fun q : Fin 2 → ℝ ↦ ‖q‖ ^ 4) := by
  refine Asymptotics.IsBigO.of_bound (45 / L ^ 4) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℝ) (half_pos hL)] with q hq
  rw [Metric.mem_ball, dist_zero_right] at hq
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg q) 4)]
  exact (abs_cableTrig_sub_cubic_le hL hq.le).2

/-- Fourth-order bivariate Taylor remainder bound for the forced-end cable boundary load vector:
for `0 < L` and any fixed control input `u : Fin 2 → ℝ`,
`cableBoundaryForce δ L (q 0) (q 1) u - cableBoundaryForceCubic δ L (q 0) (q 1) u = O(‖q‖ ^ 4)`
as `q → 0` in `Fin 2 → ℝ`. -/
theorem cableBoundaryForce_sub_cubic_isBigO (δ : ℝ) {L : ℝ} (hL : 0 < L) (u : Fin 2 → ℝ) :
    (fun q : Fin 2 → ℝ ↦
      cableBoundaryForce δ L (q 0) (q 1) u - cableBoundaryForceCubic δ L (q 0) (q 1) u)
      =O[nhds 0]
    (fun q : Fin 2 → ℝ ↦ ‖q‖ ^ 4) := by
  let M : ℝ := max (|u 0 + u 1|) (|δ * (u 0 - u 1)|)
  refine Asymptotics.IsBigO.of_bound (M * (45 / L ^ 4)) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℝ) (half_pos hL)] with q hq
  rw [Metric.mem_ball, dist_zero_right] at hq
  rcases abs_cableTrig_sub_cubic_le hL hq.le with ⟨hcos0, hsin⟩
  have hcos : |cableCosTheta L (q 0) (q 1) - cableCosThetaCubic L (q 0) (q 1)| ≤
      (45 / L ^ 4) * ‖q‖ ^ 4 :=
    le_trans hcos0 (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
  have hM1 : |u 0 + u 1| ≤ M := le_max_left _ _
  have hM2 : |δ * (u 0 - u 1)| ≤ M := le_max_right _ _
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg q) 4), mul_assoc]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun idx ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  fin_cases idx
  · dsimp [cableBoundaryForce, cableBoundaryForceCubic]
    rw [show -(u 0 + u 1) * cableCosTheta L (q 0) (q 1) -
          -(u 0 + u 1) * cableCosThetaCubic L (q 0) (q 1) =
        -(u 0 + u 1) * (cableCosTheta L (q 0) (q 1) - cableCosThetaCubic L (q 0) (q 1)) by ring,
      abs_mul, abs_neg]
    exact mul_le_mul hM1 hcos (abs_nonneg _) (by positivity)
  · dsimp [cableBoundaryForce, cableBoundaryForceCubic]
    rw [show -(u 0 + u 1) * cableSinTheta L (q 0) (q 1) -
          -(u 0 + u 1) * cableSinThetaCubic L (q 0) (q 1) =
        -(u 0 + u 1) * (cableSinTheta L (q 0) (q 1) - cableSinThetaCubic L (q 0) (q 1)) by ring,
      abs_mul, abs_neg]
    exact mul_le_mul hM1 hsin (abs_nonneg _) (by positivity)
  · dsimp [cableBoundaryForce, cableBoundaryForceCubic]
    rw [show δ * (u 0 - u 1) * cableCosTheta L (q 0) (q 1) -
          δ * (u 0 - u 1) * cableCosThetaCubic L (q 0) (q 1) =
        (δ * (u 0 - u 1)) *
          (cableCosTheta L (q 0) (q 1) - cableCosThetaCubic L (q 0) (q 1)) by ring,
      abs_mul]
    exact mul_le_mul hM2 hcos (abs_nonneg _) (by positivity)

/-- Zeroth-order linear input matrix `B ∈ ℝ^{3 × 2}` of the cable-actuated cantilever beam. -/
def cableInputB (δ : ℝ) : Matrix (Fin 3) (Fin 2) ℝ := !![-1, -1; 0, 0; δ, -δ]

/-- Definitional expansion of `cableInputB`. -/
theorem cableInputB_def (δ : ℝ) : cableInputB δ = !![-1, -1; 0, 0; δ, -δ] := by rfl

/-- Degree-`p` Kronecker polynomial input coefficient matrix `G_p ∈ ℝ^{3 × (2^p · 2)}` of the
cubic Taylor cable boundary force (supported on `1 ≤ p ≤ 3`, vanishing at `p = 0` and `p > 3`). -/
noncomputable def cableInputG (δ L : ℝ) : (p : ℕ) → Matrix (Fin 3) (Fin (2 ^ p * 2)) ℝ
  | 1 => Matrix.of fun row col ↦
      let ij := finProdFinEquiv.symm col
      if row = 1 ∧ ij.1.val = 1 then -(1 / L) else 0
  | 2 => Matrix.of fun row col ↦
      let ij := finProdFinEquiv.symm col
      if row = 0 ∧ ij.1.val = 3 then 1 / (2 * L ^ 2)
      else if row = 1 ∧ ij.1.val = 1 then 1 / L ^ 2
      else if row = 2 ∧ ij.1.val = 3 then
        if ij.2 = 0 then -(δ / (2 * L ^ 2)) else δ / (2 * L ^ 2)
      else 0
  | 3 => Matrix.of fun row col ↦
      let ij := finProdFinEquiv.symm col
      if row = 0 ∧ ij.1.val = 3 then -(1 / L ^ 3)
      else if row = 1 ∧ ij.1.val = 1 then -(1 / L ^ 3)
      else if row = 1 ∧ ij.1.val = 7 then 1 / (2 * L ^ 3)
      else if row = 2 ∧ ij.1.val = 3 then
        if ij.2 = 0 then δ / L ^ 3 else -(δ / L ^ 3)
      else 0
  | _ => 0

/-- `cableInputG δ L 0 = 0`. -/
@[simp, grind =]
theorem cableInputG_zero (δ L : ℝ) : cableInputG δ L 0 = 0 := by rfl

/-- `cableInputG δ L p = 0` for all `p > 3`. -/
theorem cableInputG_of_gt_three (δ L : ℝ) {p : ℕ} (hp : 3 < p) : cableInputG δ L p = 0 := by
  match p, hp with
  | p + 4, _ => rfl

private lemma kronMat_colMat_one_mulVec {a m : ℕ} (w : Fin a → ℝ) (u : Fin m → ℝ) :
    reindexMat rfl (Nat.one_mul m)
        (kronMat (colMat w) (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ u = kronVec w u := by
  have hu : u = reindexVec (Nat.one_mul m) (kronVec (fun _ : Fin 1 ↦ 1) u) := by
    simpa using (one_kronVec (fun _ : Fin 1 ↦ 1) u).symm
  conv_lhs => rw [hu]
  rw [reindexMat_mulVec, reindexVec_rfl, kronMat_mulVec_kronVec, Matrix.one_mulVec]
  congr 1; ext i; simp [mulVec, dotProduct, colMat_apply]

private lemma kronPow_two_one_apply (q : Fin 2 → ℝ) (i : Fin 2) :
    kronPow q 1 ⟨i.val, by simp [i.isLt]⟩ = q i := by
  have hi : (⟨i.val, by simp [i.isLt]⟩ : Fin (2 ^ 1)) = finTensorEquiv 2 1 (fun _ ↦ i) := by
    ext; rw [finTensorEquiv_succ_apply, Fin.val_cast, finProdFinEquiv_apply_val,
      finTensorEquiv_zero_apply]; simp
  rw [hi, kronPow_apply_finTensorEquiv, Fin.prod_univ_one]

private lemma kronPow_two_two_apply (q : Fin 2 → ℝ) (i j : Fin 2) :
    kronPow q 2 ⟨2 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩ = q i * q j := by
  let α : Fin 2 → Fin 2 := ![i, j]
  have hα : (⟨2 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩ : Fin (2 ^ 2)) =
      finTensorEquiv 2 2 α := by
    ext; rw [finTensorEquiv_succ_apply, Fin.val_cast, finProdFinEquiv_apply_val,
      finTensorEquiv_succ_apply, Fin.val_cast, finProdFinEquiv_apply_val, finTensorEquiv_zero_apply]
    change 2 * i.val + j.val = (α 1).val + 2 * ((α 0).val + 2 * 0)
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hα, kronPow_apply_finTensorEquiv, Fin.prod_univ_two]; simp [α]

private lemma kronPow_two_three_apply (q : Fin 2 → ℝ) (i j k : Fin 2) :
    kronPow q 3 ⟨4 * i.val + 2 * j.val + k.val,
        by have := i.isLt; have := j.isLt; have := k.isLt; omega⟩ = q i * q j * q k := by
  let α : Fin 3 → Fin 2 := ![i, j, k]
  have hα : (⟨4 * i.val + 2 * j.val + k.val,
        by have := i.isLt; have := j.isLt; have := k.isLt; omega⟩ : Fin (2 ^ 3)) =
      finTensorEquiv 2 3 α := by
    ext; rw [finTensorEquiv_succ_apply, Fin.val_cast, finProdFinEquiv_apply_val,
      finTensorEquiv_succ_apply, Fin.val_cast, finProdFinEquiv_apply_val,
      finTensorEquiv_succ_apply, Fin.val_cast, finProdFinEquiv_apply_val, finTensorEquiv_zero_apply]
    change 4 * i.val + 2 * j.val + k.val = (α 2).val + 2 * ((α 1).val + 2 * ((α 0).val + 2 * 0))
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  rw [hα, kronPow_apply_finTensorEquiv, Fin.prod_univ_three]; simp [α]

/-- Exact degree-`ℓ = 3` Kronecker polynomial input representation of the cubic Taylor cable
boundary conditions: for every tip displacement state `q : Fin 2 → ℝ` (`q 0 = wL`, `q 1 = vL`)
and cable control vector `u : Fin 2 → ℝ`,
`((cableInputB δ + ∑ p ∈ Icc 1 3, cableInputG δ L p * (q^{[p]} ⊗ I_2)) *ᵥ u)` equals
`cableBoundaryForceCubic δ L (q 0) (q 1) u`. -/
theorem cableInputPoly_mulVec_eq_cableBoundaryForceCubic (δ L : ℝ) (q u : Fin 2 → ℝ) :
    ((cableInputB δ + ∑ p ∈ Finset.Icc 1 3,
        cableInputG δ L p * reindexMat rfl (Nat.one_mul 2)
          (kronMat (colMat (kronPow q p)) (1 : Matrix (Fin 2) (Fin 2) ℝ))) *ᵥ u) =
      cableBoundaryForceCubic δ L (q 0) (q 1) u := by
  have hIcc : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  rw [Matrix.add_mulVec, Matrix.sum_mulVec, hIcc]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_singleton, ← Matrix.mulVec_mulVec, kronMat_colMat_one_mulVec]
  have h11 : kronPow q 1 1 = q 1 := kronPow_two_one_apply q 1
  have h201 : kronPow q 2 1 = q 0 * q 1 := kronPow_two_two_apply q 0 1
  have h211 : kronPow q 2 3 = q 1 * q 1 := kronPow_two_two_apply q 1 1
  have h3001 : kronPow q 3 1 = q 0 * q 0 * q 1 := kronPow_two_three_apply q 0 0 1
  have h3011 : kronPow q 3 3 = q 0 * q 1 * q 1 := kronPow_two_three_apply q 0 1 1
  have h3111 : kronPow q 3 7 = q 1 * q 1 * q 1 := kronPow_two_three_apply q 1 1 1
  have hg1 : cableInputG δ L 1 *ᵥ kronVec (kronPow q 1) u =
      ![0, -(1 / L) * q 1 * (u 0 + u 1), 0] := by
    ext row; simp only [mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
      kronVec_apply_finProdFinEquiv, cableInputG, Matrix.of_apply, Equiv.symm_apply_apply]
    change (∑ x : Fin 2, ∑ y : Fin 2, _) = _; simp only [Fin.sum_univ_two]
    fin_cases row <;> · dsimp; rw [h11]; ring
  have hg2 : cableInputG δ L 2 *ᵥ kronVec (kronPow q 2) u =
      ![(1 / (2 * L ^ 2)) * (q 1) ^ 2 * (u 0 + u 1), (1 / L ^ 2) * (q 0 * q 1) * (u 0 + u 1),
        -(δ / (2 * L ^ 2)) * (q 1) ^ 2 * (u 0 - u 1)] := by
    ext row; simp only [mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
      kronVec_apply_finProdFinEquiv, cableInputG, Matrix.of_apply, Equiv.symm_apply_apply]
    change (∑ x : Fin 4, ∑ y : Fin 2, _) = _; simp only [Fin.sum_univ_four, Fin.sum_univ_two]
    fin_cases row
    · dsimp; rw [h211]; ring
    · dsimp; rw [h201]; ring
    · dsimp; rw [h211]; ring
  have hg3 : cableInputG δ L 3 *ᵥ kronVec (kronPow q 3) u =
      ![-(1 / L ^ 3) * (q 0 * (q 1) ^ 2) * (u 0 + u 1),
        -(1 / L ^ 3) * ((q 0) ^ 2 * q 1) * (u 0 + u 1) +
          (1 / (2 * L ^ 3)) * (q 1) ^ 3 * (u 0 + u 1),
        (δ / L ^ 3) * (q 0 * (q 1) ^ 2) * (u 0 - u 1)] := by
    ext row; simp only [mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
      kronVec_apply_finProdFinEquiv, cableInputG, Matrix.of_apply, Equiv.symm_apply_apply]
    change (∑ x : Fin 8, ∑ y : Fin 2, _) = _; simp only [Fin.sum_univ_eight, Fin.sum_univ_two]
    fin_cases row
    · dsimp; rw [h3011]; ring
    · dsimp; rw [h3001, h3111]; ring
    · dsimp; rw [h3011]; ring
  rw [hg1, hg2, hg3]; ext row
  fin_cases row <;>
  · dsimp [cableInputB, cableBoundaryForceCubic, cableCosThetaCubic, cableSinThetaCubic,
      mulVec, dotProduct]
    simp only [Fin.sum_univ_two]; dsimp; ring

end Papers.arxiv_2408_08970
