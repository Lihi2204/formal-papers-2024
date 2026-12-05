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

public import Papers.arxiv_2408_08970.KroneckerIdentities
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# Symmetric Tensor Contractions, $k$-Way Lyapunov Matrices, and Monomial Gradients

This module builds on `Papers.arxiv-2408.08970.KroneckerIdentities` to formalize coefficient
matricization, quadratic matrix reshapes, the $k$-way Lyapunov operator `kWayLyapunov`, symmetric
polynomial contraction identities, and Fréchet derivatives of homogeneous Kronecker monomials over
`ℝ` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_08970.coeffMat`: reshaping a degree-`k` coefficient vector
  `v : Fin (n ^ k) → ℝ` into an `n × n ^ (k - 1)` matrix `V_i` (satisfying `vecFlat V_i = v`).
* `Papers.arxiv_2408_08970.quadCoeffMat`: reshaping a coefficient vector `v : Fin (n ^ k) → ℝ`
  into an `(n ^ i) × (n ^ j)` matrix for `i + j = k`.
* `Papers.arxiv_2408_08970.kWayLyapunov`:
  the $k$-way Lyapunov matrix `ℒ_k(A) = ∑_{r=0}^{k-1} I_{n^r} ⊗ A ⊗ I_{n^{k-1-r}}`.
* `Papers.arxiv_2408_08970.dotProduct_kronPow_eq_dotProduct_coeffMat_mulVec`,
  `Papers.arxiv_2408_08970.kWayLyapunov_contraction_symmetric`,
  `Papers.arxiv_2408_08970.hasFDerivAt_half_dotProduct_kronPow`,
  `Papers.arxiv_2408_08970.hasFDerivAt_half_dotProduct_kronPow_symmetric`:
  symmetric polynomial contraction identities and Fréchet gradients of `1/2 * (v ⬝ᵥ x^{[k]})`.

## Source correspondence

Corresponds to Nicholas A. Corbin and Boris Kramer, `arXiv:2408.08970v1`:
* Section II.A, Eq. (2):
  `kWayLyapunov`, `kWayLyapunov_transpose`, `kWayLyapunov_add`,
  `kWayLyapunov_smul`, `kWayLyapunov_mulVec_kronPow`.
* Section III.A, Eqs. (15), (17), and (19):
  `coeffMat`, `quadCoeffMat`, `hasFDerivAt_half_dotProduct_kronPow`,
  `fderiv_half_dotProduct_kronPow_apply`, `hasFDerivAt_half_dotProduct_kronPow_symmetric`,
  `kWayLyapunov_contraction_symmetric`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_08970

open Matrix
open scoped Kronecker

/-! ### 1. Coefficient matricization (`coeffMat`, `quadCoeffMat`) and polynomial contractions -/

/-- Reshapes a degree-`(k + 1)` coefficient vector `v : Fin (n ^ (k + 1)) → ℝ` into an
`n × (n ^ k)` matrix `V` such that `vecFlat V = v` up to `n ^ k * n = n ^ (k + 1)`. -/
def coeffMat {n : ℕ} (k : ℕ) (v : Fin (n ^ (k + 1)) → ℝ) :
    Matrix (Fin n) (Fin (n ^ k)) ℝ :=
  (vecFlatEquiv n (n ^ k)).symm (reindexVec (pow_succ n k) v)

/-- Definitional expansion of `coeffMat`. -/
theorem coeffMat_def {n k : ℕ} (v : Fin (n ^ (k + 1)) → ℝ) :
    coeffMat k v = (vecFlatEquiv n (n ^ k)).symm (reindexVec (pow_succ n k) v) := by
  rfl

/-- Entrywise evaluation of `coeffMat k v`. -/
@[simp, grind =]
theorem coeffMat_apply {n k : ℕ} (v : Fin (n ^ (k + 1)) → ℝ)
    (i : Fin n) (j : Fin (n ^ k)) :
    coeffMat k v i j = v (Fin.cast (pow_succ n k).symm (finProdFinEquiv (j, i))) := by
  rw [coeffMat_def, vecFlatEquiv_symm_apply, reindexVec_apply]

/-- Entrywise evaluation of `coeffMat k v` in multi-index coordinates: row `i : Fin n` and column
`finTensorEquiv n k α` picks out entry `Fin.snoc α i`. -/
@[grind =]
theorem coeffMat_apply_finTensorEquiv {n k : ℕ} (v : Fin (n ^ (k + 1)) → ℝ)
    (i : Fin n) (α : Fin k → Fin n) :
    coeffMat k v i (finTensorEquiv n k α) = v (finTensorEquiv n (k + 1) (Fin.snoc α i)) := by
  rw [coeffMat_apply]
  congr 1
  ext
  rw [Fin.val_cast, finProdFinEquiv_apply_val, finTensorEquiv_succ_apply, Fin.val_cast,
    finProdFinEquiv_apply_val]
  simp only [Fin.snoc_last]
  have hsnoc : (fun r : Fin k ↦ Fin.snoc (α := fun _ ↦ Fin n) α i r.castSucc) = α := by
    funext r
    exact Fin.snoc_castSucc (α := fun _ ↦ Fin n) i α r
  rw [hsnoc]

/-- Vectorizing `coeffMat k v` recovers `v` up to `n ^ k * n = n ^ (k + 1)`. -/
@[simp, grind =]
theorem vecFlat_coeffMat {n k : ℕ} (v : Fin (n ^ (k + 1)) → ℝ) :
    reindexVec (pow_succ n k).symm (vecFlat (coeffMat k v)) = v := by
  rw [coeffMat_def, vecFlat_vecFlatEquiv_symm, reindexVec_trans, reindexVec_rfl]

/-- Linearity: `coeffMat` preserves `0`. -/
@[simp, grind =]
theorem coeffMat_zero {n k : ℕ} : coeffMat k (0 : Fin (n ^ (k + 1)) → ℝ) = 0 := by
  ext i j; simp

/-- Linearity: `coeffMat` distributes over addition. -/
@[simp, grind =]
theorem coeffMat_add {n k : ℕ} (u v : Fin (n ^ (k + 1)) → ℝ) :
    coeffMat k (u + v) = coeffMat k u + coeffMat k v := by
  ext i j; simp

/-- Linearity: `coeffMat` commutes with scalar multiplication. -/
@[simp, grind =]
theorem coeffMat_smul {n k : ℕ} (c : ℝ) (v : Fin (n ^ (k + 1)) → ℝ) :
    coeffMat k (c • v) = c • coeffMat k v := by
  ext i j; simp

/-- Reshapes a coefficient vector `v : Fin (n ^ k) → ℝ` with `i + j = k` into an
`(n ^ i) × (n ^ j)` matrix `Q` such that `Q (u) (v_idx)` holds entry `finProdFinEquiv (u, v_idx)`
of `v` (up to `n ^ i * n ^ j = n ^ k`). -/
def quadCoeffMat {n k i j : ℕ} (hij : i + j = k) (v : Fin (n ^ k) → ℝ) :
    Matrix (Fin (n ^ i)) (Fin (n ^ j)) ℝ :=
  Matrix.of fun r c ↦
    v (Fin.cast (congr_arg (n ^ ·) hij)
      (Fin.cast (pow_add n i j).symm (finProdFinEquiv (r, c))))

/-- Definitional expansion of `quadCoeffMat`. -/
theorem quadCoeffMat_def {n k i j : ℕ} (hij : i + j = k) (v : Fin (n ^ k) → ℝ) :
    quadCoeffMat hij v = Matrix.of fun r c ↦
      v (Fin.cast (congr_arg (n ^ ·) hij)
        (Fin.cast (pow_add n i j).symm (finProdFinEquiv (r, c)))) := by
  rfl

/-- Entrywise evaluation of `quadCoeffMat`. -/
@[simp, grind =]
theorem quadCoeffMat_apply {n k i j : ℕ} (hij : i + j = k) (v : Fin (n ^ k) → ℝ)
    (r : Fin (n ^ i)) (c : Fin (n ^ j)) :
    quadCoeffMat hij v r c =
      v (Fin.cast (congr_arg (n ^ ·) hij)
        (Fin.cast (pow_add n i j).symm (finProdFinEquiv (r, c)))) := by
  rfl

/-- Entrywise evaluation of `quadCoeffMat` in `finTensorEquiv` coordinates. -/
@[grind =]
theorem quadCoeffMat_apply_finTensorEquiv {n k i j : ℕ} (hij : i + j = k)
    (v : Fin (n ^ k) → ℝ) (α : Fin i → Fin n) (β : Fin j → Fin n) :
    quadCoeffMat hij v (finTensorEquiv n i α) (finTensorEquiv n j β) =
      v (Fin.cast (congr_arg (n ^ ·) hij) (finTensorEquiv n (i + j) (Fin.append α β))) := by
  rw [quadCoeffMat_apply, finTensorEquiv_append]

private lemma finTensorEquiv_cast_congr {n a b : ℕ} (h : a = b) (γ : Fin a → Fin n) :
    Fin.cast (congr_arg (n ^ ·) h) (finTensorEquiv n a γ) =
      finTensorEquiv n b (γ ∘ Fin.cast h.symm) := by
  subst h; rfl

private lemma finTensorEquiv_cast_val_kway {n a b : ℕ} (h : a = b) (γ : Fin a → Fin n) :
    (finTensorEquiv n a γ).val = (finTensorEquiv n b (γ ∘ Fin.cast h.symm)).val := by
  subst h; rfl

/-- For symmetric coefficients `v : Fin (n ^ k) → ℝ`, `vecFlat (quadCoeffMat hij v)` recovers
`v` up to `n ^ j * n ^ i = n ^ k`. -/
theorem IsSymmetricCoeff.vecFlat_quadCoeffMat {n k i j : ℕ} (hij : i + j = k)
    {v : Fin (n ^ k) → ℝ} (hv : IsSymmetricCoeff v) :
    reindexVec ((Nat.add_comm i j ▸ pow_add n j i).symm.trans (congr_arg (n ^ ·) hij))
        (vecFlat (quadCoeffMat hij v)) =
      v := by
  subst hij
  have hperm := isSymmetricCoeff_iff_perm.mp hv
  ext idx
  obtain ⟨γ, rfl⟩ := (finTensorEquiv n (i + j)).surjective idx
  rw [reindexVec_apply]
  let cr := finProdFinEquiv.symm
    (Fin.cast ((Nat.add_comm i j ▸ pow_add n j i).symm.trans rfl).symm
      (finTensorEquiv n (i + j) γ))
  have hcr : Fin.cast ((Nat.add_comm i j ▸ pow_add n j i).symm.trans rfl).symm
      (finTensorEquiv n (i + j) γ) = finProdFinEquiv (cr.1, cr.2) :=
    (finProdFinEquiv.apply_symm_apply _).symm
  have hcr' : Fin.cast (Nat.add_comm i j ▸ pow_add n j i) (finTensorEquiv n (i + j) γ) =
      finProdFinEquiv (cr.1, cr.2) := hcr
  rw [hcr', vecFlat_apply_finProdFinEquiv, quadCoeffMat_apply, Fin.cast_refl, id_eq]
  obtain ⟨β, hβ⟩ := (finTensorEquiv n j).surjective cr.1
  obtain ⟨α, hα⟩ := (finTensorEquiv n i).surjective cr.2
  rw [← hβ, ← hα, ← finTensorEquiv_append]
  have hval2 : (finTensorEquiv n (i + j) γ).val =
      (Fin.cast (pow_add n j i).symm
        (finProdFinEquiv (finTensorEquiv n j β, finTensorEquiv n i α))).val := by
    have heq := congr_arg Fin.val hcr'
    simpa [hβ, hα] using heq
  have hval3 : (finTensorEquiv n (i + j) γ).val =
      (finTensorEquiv n (j + i) (Fin.append β α)).val := by
    rw [hval2, ← finTensorEquiv_append]
  have hγ : γ = Fin.append β α ∘ Fin.cast (Nat.add_comm i j) := by
    have hfin : finTensorEquiv n (i + j) γ =
        finTensorEquiv n (i + j) (Fin.append β α ∘ Fin.cast (Nat.add_comm i j)) := by
      ext
      rw [hval3]
      exact finTensorEquiv_cast_val_kway (Nat.add_comm j i) (Fin.append β α)
    exact (finTensorEquiv n (i + j)).injective hfin
  rw [hγ]
  let ρ : Equiv.Perm (Fin (i + j)) :=
    (finCongr (Nat.add_comm i j)).trans finAddFlip.symm
  have hρ : (Fin.append β α ∘ Fin.cast (Nat.add_comm i j)) = Fin.append α β ∘ ρ := by
    funext r
    have hfin : Fin.cast (Nat.add_comm i j) r = finAddFlip (ρ r) := by
      simp [ρ, finCongr]
    rw [Function.comp_apply, Function.comp_apply, hfin]
    refine Fin.addCases (fun r₁ ↦ ?_) (fun r₂ ↦ ?_) (ρ r)
    · rw [finAddFlip_apply_castAdd, Fin.append_right, Fin.append_left]
    · rw [finAddFlip_apply_natAdd, Fin.append_left, Fin.append_right]
  rw [hρ]
  exact hperm (Fin.append α β) ρ

/-- For symmetric `v`, `quadCoeffMat hij v` and `quadCoeffMat hij' v` are transposes of each
other. -/
theorem IsSymmetricCoeff.transpose_quadCoeffMat {n k i j : ℕ} (hij : i + j = k)
    {v : Fin (n ^ k) → ℝ} (hv : IsSymmetricCoeff v) :
    (quadCoeffMat hij v)ᵀ = quadCoeffMat (Nat.add_comm j i ▸ hij) v := by
  subst hij
  have hperm := isSymmetricCoeff_iff_perm.mp hv
  ext c r
  obtain ⟨α, rfl⟩ := (finTensorEquiv n i).surjective r
  obtain ⟨β, rfl⟩ := (finTensorEquiv n j).surjective c
  rw [transpose_apply, quadCoeffMat_apply_finTensorEquiv, quadCoeffMat_apply_finTensorEquiv,
    Fin.cast_refl, id_eq, finTensorEquiv_cast_congr (Nat.add_comm j i)]
  let ρ : Equiv.Perm (Fin (i + j)) := (finCongr (Nat.add_comm i j)).trans finAddFlip.symm
  have hρ : Fin.append β α ∘ Fin.cast (Nat.add_comm j i).symm = Fin.append α β ∘ ρ := by
    funext r
    have hfin : Fin.cast (Nat.add_comm j i).symm r = finAddFlip (ρ r) := by
      simp [ρ, finCongr]
    rw [Function.comp_apply, Function.comp_apply, hfin]
    refine Fin.addCases (fun r₁ ↦ ?_) (fun r₂ ↦ ?_) (ρ r)
    · rw [finAddFlip_apply_castAdd, Fin.append_right, Fin.append_left]
    · rw [finAddFlip_apply_natAdd, Fin.append_left, Fin.append_right]
  rw [hρ]
  exact hperm (Fin.append α β) ρ

/-- Contraction identity relating `v ⬝ᵥ x^{[k+1]}` to `x ⬝ᵥ (coeffMat k v *ᵥ x^{[k]})`. -/
theorem dotProduct_kronPow_eq_dotProduct_coeffMat_mulVec {n k : ℕ}
    (v : Fin (n ^ (k + 1)) → ℝ) (x : Fin n → ℝ) :
    v ⬝ᵥ kronPow x (k + 1) = x ⬝ᵥ (coeffMat k v *ᵥ kronPow x k) := by
  rw [dotProduct_mulVec_eq_vecFlat_kronVec, coeffMat_def, vecFlat_vecFlatEquiv_symm,
    reindexVec_dotProduct_left, kronPow_succ]

/-- Contraction identity for `quadCoeffMat`: for `i + j = k`,
`v ⬝ᵥ x^{[k]} = x^{[i]} ⬝ᵥ (quadCoeffMat hij v *ᵥ x^{[j]})`. -/
theorem dotProduct_kronPow_eq_dotProduct_quadCoeffMat_mulVec {n k i j : ℕ}
    (hij : i + j = k) (v : Fin (n ^ k) → ℝ) (x : Fin n → ℝ) :
    v ⬝ᵥ kronPow x k = kronPow x i ⬝ᵥ (quadCoeffMat hij v *ᵥ kronPow x j) := by
  subst hij
  simp only [dotProduct, mulVec]
  rw [← (finTensorEquiv n (i + j)).sum_comp, ← (finTensorEquiv n i).sum_comp]
  have hsum : (∑ α : Fin i → Fin n, kronPow x i (finTensorEquiv n i α) *
        ∑ c : Fin (n ^ j),
          quadCoeffMat rfl v (finTensorEquiv n i α) c * kronPow x j c) =
      ∑ p : (Fin i → Fin n) × (Fin j → Fin n),
        v (finTensorEquiv n (i + j) (Fin.append p.1 p.2)) *
          kronPow x (i + j) (finTensorEquiv n (i + j) (Fin.append p.1 p.2)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← (finTensorEquiv n j).sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [quadCoeffMat_apply_finTensorEquiv, Fin.cast_refl, id_eq, kronPow_apply_finTensorEquiv,
      kronPow_apply_finTensorEquiv, kronPow_apply_finTensorEquiv, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    ring
  rw [hsum]
  let e : (Fin i → Fin n) × (Fin j → Fin n) ≃ (Fin (i + j) → Fin n) :=
    { toFun := fun p ↦ Fin.append p.1 p.2
      invFun := fun γ ↦ (fun r ↦ γ (Fin.castAdd j r), fun r ↦ γ (Fin.natAdd i r))
      left_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext (by ext r; simp) (by ext r; simp)
      right_inv := fun γ ↦ by
        funext r
        refine Fin.addCases (fun r₁ ↦ ?_) (fun r₂ ↦ ?_) r
        · simp [Fin.append_left]
        · simp [Fin.append_right] }
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

/-! ### 2. The $k$-way Lyapunov matrix `ℒ_k(A)` -/

/-- The `k`-way Lyapunov matrix `ℒ_k(A) = ∑_{r=0}^{k-1} I_{n^r} ⊗ A ⊗ I_{n^{k-1-r}}` acting on
`ℝ^{n^k}` (`0` for `k = 0`). -/
def kWayLyapunov {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n ^ k)) (Fin (n ^ k)) ℝ :=
  match k with
  | 0 => 0
  | k + 1 =>
    ∑ r : Fin (k + 1),
      have hdim : n ^ r.val * n * n ^ (k - r.val) = n ^ (k + 1) := by
        calc
          n ^ r.val * n * n ^ (k - r.val) = n ^ (r.val + 1 + (k - r.val)) := by
            simp [pow_add, pow_one, mul_assoc]
          _ = n ^ (k + 1) := by
            have hr : r.val ≤ k := Nat.lt_succ_iff.mp r.isLt
            congr 1; omega
      reindexMat hdim hdim
        (kronMat (kronMat (1 : Matrix (Fin (n ^ r.val)) (Fin (n ^ r.val)) ℝ) A)
          (1 : Matrix (Fin (n ^ (k - r.val))) (Fin (n ^ (k - r.val))) ℝ))

/-- Definitional expansion of `kWayLyapunov` for `k + 1`. -/
theorem kWayLyapunov_succ_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    kWayLyapunov (k + 1) A =
      ∑ r : Fin (k + 1),
        reindexMat
          (by
            have hr : r.val ≤ k := Nat.lt_succ_iff.mp r.isLt
            calc
              n ^ r.val * n * n ^ (k - r.val) = n ^ (r.val + 1 + (k - r.val)) := by
                simp [pow_add, pow_one, mul_assoc]
              _ = n ^ (k + 1) := by congr 1; omega)
          (by
            have hr : r.val ≤ k := Nat.lt_succ_iff.mp r.isLt
            calc
              n ^ r.val * n * n ^ (k - r.val) = n ^ (r.val + 1 + (k - r.val)) := by
                simp [pow_add, pow_one, mul_assoc]
              _ = n ^ (k + 1) := by congr 1; omega)
          (kronMat (kronMat (1 : Matrix (Fin (n ^ r.val)) (Fin (n ^ r.val)) ℝ) A)
            (1 : Matrix (Fin (n ^ (k - r.val))) (Fin (n ^ (k - r.val))) ℝ)) := by
  rfl

/-- `kWayLyapunov 0 A = 0`. -/
@[simp, grind =]
theorem kWayLyapunov_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    kWayLyapunov 0 A = 0 := by rfl

private lemma finTensorEquiv_split_val {n k : ℕ} (r : Fin (k + 1)) (α : Fin (k + 1) → Fin n) :
    let α₁ : Fin r.val → Fin n := fun q ↦ α ⟨q.val, by omega⟩
    let α₂ : Fin (k - r.val) → Fin n := fun q ↦ α ⟨r.val + 1 + q.val, by omega⟩
    (finTensorEquiv n (k + 1) α).val =
      (finProdFinEquiv (finProdFinEquiv (finTensorEquiv n r.val α₁, α r),
        finTensorEquiv n (k - r.val) α₂)).val := by
  intro α₁ α₂
  have hrle : r.val ≤ k := Nat.lt_succ_iff.mp r.isLt
  have hsum : r.val + 1 + (k - r.val) = k + 1 := by omega
  let αm : Fin 1 → Fin n := fun _ ↦ α r
  let αL : Fin (r.val + 1) → Fin n := Fin.append α₁ αm
  let αfull : Fin (r.val + 1 + (k - r.val)) → Fin n := Fin.append αL α₂
  have hα : α = αfull ∘ Fin.cast hsum.symm := by
    funext q
    rcases lt_trichotomy q.val r.val with hlt | heq | hgt
    · have h1 : Fin.cast hsum.symm q =
          Fin.castAdd (k - r.val) (Fin.castAdd 1 ⟨q.val, hlt⟩) := by
        ext; simp
      rw [Function.comp_apply, h1]
      change α q = αfull (Fin.castAdd (k - r.val) (Fin.castAdd 1 ⟨q.val, hlt⟩))
      simp only [αfull, αL, Fin.append_left, α₁]
    · have h1 : Fin.cast hsum.symm q =
          Fin.castAdd (k - r.val) (Fin.natAdd r.val (0 : Fin 1)) := by
        ext; simp [heq]
      rw [Function.comp_apply, h1]
      change α q = αfull (Fin.castAdd (k - r.val) (Fin.natAdd r.val (0 : Fin 1)))
      simp only [αfull, αL, Fin.append_left, Fin.append_right, αm]
      congr 1; ext; exact heq
    · have hqlt : q.val < k + 1 := q.isLt
      have h1 : Fin.cast hsum.symm q =
          Fin.natAdd (r.val + 1) ⟨q.val - (r.val + 1), by omega⟩ := by
        ext; simp; omega
      rw [Function.comp_apply, h1]
      change α q = αfull (Fin.natAdd (r.val + 1) ⟨q.val - (r.val + 1), by omega⟩)
      simp only [αfull, Fin.append_right, α₂]
      congr 1; ext; dsimp; omega
  have h0 : (finTensorEquiv n (k + 1) α).val =
      (finTensorEquiv n (r.val + 1 + (k - r.val)) αfull).val := by
    rw [hα]
    exact (finTensorEquiv_cast_val_kway hsum αfull).symm
  rw [h0, finTensorEquiv_append, Fin.val_cast, finProdFinEquiv_apply_val, finTensorEquiv_append,
    Fin.val_cast, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  have hm : (finTensorEquiv n 1 αm).val = (α r).val := by
    rw [finTensorEquiv_succ_apply, Fin.val_cast, finProdFinEquiv_apply_val,
      finTensorEquiv_zero_apply]
    simp [αm]
  rw [hm]
  simp only [pow_one]

/-- Entrywise formula for `kWayLyapunov k A` in `finTensorEquiv` multi-index coordinates:
`(ℒ_k(A))_{α, β} = ∑_{r : Fin k} (if ∀ q ≠ r, α q = β q then A (α r) (β r) else 0)`. -/
theorem kWayLyapunov_apply_finTensorEquiv {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (α β : Fin k → Fin n) :
    kWayLyapunov k A (finTensorEquiv n k α) (finTensorEquiv n k β) =
      ∑ r : Fin k, if ∀ q : Fin k, q ≠ r → α q = β q then A (α r) (β r) else 0 := by
  cases k with
  | zero =>
    change (0 : Matrix (Fin (n ^ 0)) (Fin (n ^ 0)) ℝ) _ _ = 0
    simp
  | succ k =>
    rw [kWayLyapunov_succ_def, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let α₁ : Fin r.val → Fin n := fun q ↦ α ⟨q.val, by omega⟩
    let α₂ : Fin (k - r.val) → Fin n := fun q ↦ α ⟨r.val + 1 + q.val, by omega⟩
    let β₁ : Fin r.val → Fin n := fun q ↦ β ⟨q.val, by omega⟩
    let β₂ : Fin (k - r.val) → Fin n := fun q ↦ β ⟨r.val + 1 + q.val, by omega⟩
    have hα := finTensorEquiv_split_val r α
    have hβ := finTensorEquiv_split_val r β
    have hdim : n ^ r.val * n * n ^ (k - r.val) = n ^ (k + 1) := by
      have hr : r.val ≤ k := Nat.lt_succ_iff.mp r.isLt
      calc
        n ^ r.val * n * n ^ (k - r.val) = n ^ (r.val + 1 + (k - r.val)) := by
          simp [pow_add, pow_one, mul_assoc]
        _ = n ^ (k + 1) := by congr 1; omega
    have hcast_α : Fin.cast hdim.symm (finTensorEquiv n (k + 1) α) =
        finProdFinEquiv (finProdFinEquiv (finTensorEquiv n r.val α₁, α r),
          finTensorEquiv n (k - r.val) α₂) := by
      ext; simpa using hα
    have hcast_β : Fin.cast hdim.symm (finTensorEquiv n (k + 1) β) =
        finProdFinEquiv (finProdFinEquiv (finTensorEquiv n r.val β₁, β r),
          finTensorEquiv n (k - r.val) β₂) := by
      ext; simpa using hβ
    rw [reindexMat_apply, hcast_α, hcast_β, kronMat_apply_finProdFinEquiv,
      kronMat_apply_finProdFinEquiv, Matrix.one_apply, Matrix.one_apply]
    have h1 : finTensorEquiv n r.val α₁ = finTensorEquiv n r.val β₁ ↔
        ∀ q : Fin r.val, α₁ q = β₁ q := by
      rw [(finTensorEquiv n r.val).injective.eq_iff, funext_iff]
    have h2 : finTensorEquiv n (k - r.val) α₂ = finTensorEquiv n (k - r.val) β₂ ↔
        ∀ q : Fin (k - r.val), α₂ q = β₂ q := by
      rw [(finTensorEquiv n (k - r.val)).injective.eq_iff, funext_iff]
    have hall : (∀ q : Fin (k + 1), q ≠ r → α q = β q) ↔
        (finTensorEquiv n r.val α₁ = finTensorEquiv n r.val β₁ ∧
          finTensorEquiv n (k - r.val) α₂ = finTensorEquiv n (k - r.val) β₂) := by
      rw [h1, h2]
      constructor
      · intro h
        refine ⟨fun q ↦ h ⟨q.val, by omega⟩ (Fin.ne_of_val_ne (by
            have hq : q.val < r.val := q.isLt
            exact Nat.ne_of_lt hq)),
          fun q ↦ h ⟨r.val + 1 + q.val, by omega⟩ (Fin.ne_of_val_ne (by
            dsimp; omega))⟩
      · rintro ⟨hl, hr'⟩ q hqr
        have hne : q.val ≠ r.val := Fin.val_ne_of_ne hqr
        have hqlt : q.val < k + 1 := q.isLt
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hl ⟨q.val, by omega⟩
        · have hsub := hr' ⟨q.val - (r.val + 1), by omega⟩
          have hqeq : (⟨r.val + 1 + (q.val - (r.val + 1)), by omega⟩ : Fin (k + 1)) = q := by
            ext; dsimp; omega
          change α q = β q
          rw [← hqeq]
          exact hsub
    by_cases hcond : ∀ q : Fin (k + 1), q ≠ r → α q = β q
    · have hpair := hall.mp hcond
      rw [ite_eq_left hcond, ite_eq_left hpair.1, ite_eq_left hpair.2, one_mul, mul_one]
    · have hnpair : ¬(finTensorEquiv n r.val α₁ = finTensorEquiv n r.val β₁ ∧
          finTensorEquiv n (k - r.val) α₂ = finTensorEquiv n (k - r.val) β₂) :=
        mt hall.mpr hcond
      rw [ite_eq_right hcond]
      by_cases ha : finTensorEquiv n r.val α₁ = finTensorEquiv n r.val β₁
      · have hb : finTensorEquiv n (k - r.val) α₂ ≠ finTensorEquiv n (k - r.val) β₂ :=
          fun hb' ↦ hnpair ⟨ha, hb'⟩
        rw [ite_eq_right hb, mul_zero]
      · rw [ite_eq_right ha, zero_mul, zero_mul]

/-- `kWayLyapunov 1 A = A` up to `n ^ 1 = n`. -/
@[simp, grind =]
theorem kWayLyapunov_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    reindexMat (pow_one n) (pow_one n) (kWayLyapunov 1 A) = A := by
  ext i j
  have hi : Fin.cast (pow_one n).symm i = finTensorEquiv n 1 (fun _ ↦ i) := by
    ext
    rw [Fin.val_cast, finTensorEquiv_succ_apply, Fin.val_cast, finProdFinEquiv_apply_val,
      finTensorEquiv_zero_apply]
    simp
  have hj : Fin.cast (pow_one n).symm j = finTensorEquiv n 1 (fun _ ↦ j) := by
    ext
    rw [Fin.val_cast, finTensorEquiv_succ_apply, Fin.val_cast, finProdFinEquiv_apply_val,
      finTensorEquiv_zero_apply]
    simp
  rw [reindexMat_apply, hi, hj, kWayLyapunov_apply_finTensorEquiv, Fin.sum_univ_one]
  simp

/-- Transposing `kWayLyapunov k A` equals `kWayLyapunov k Aᵀ`. -/
@[simp, grind =]
theorem kWayLyapunov_transpose {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (kWayLyapunov k A)ᵀ = kWayLyapunov k Aᵀ := by
  ext idx₁ idx₂
  obtain ⟨α, rfl⟩ := (finTensorEquiv n k).surjective idx₁
  obtain ⟨β, rfl⟩ := (finTensorEquiv n k).surjective idx₂
  rw [transpose_apply, kWayLyapunov_apply_finTensorEquiv, kWayLyapunov_apply_finTensorEquiv]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases h : ∀ q, q ≠ r → β q = α q
  · have h' : ∀ q, q ≠ r → α q = β q := fun q hqr ↦ (h q hqr).symm
    rw [ite_eq_left h, ite_eq_left h', transpose_apply]
  · have h' : ¬∀ q, q ≠ r → α q = β q := fun h'' ↦ h fun q hqr ↦ (h'' q hqr).symm
    rw [ite_eq_right h, ite_eq_right h']

/-- `kWayLyapunov k 0 = 0`. -/
@[simp, grind =]
theorem kWayLyapunov_map_zero {n k : ℕ} :
    kWayLyapunov k (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext idx₁ idx₂
  obtain ⟨α, rfl⟩ := (finTensorEquiv n k).surjective idx₁
  obtain ⟨β, rfl⟩ := (finTensorEquiv n k).surjective idx₂
  simp [kWayLyapunov_apply_finTensorEquiv]

/-- `kWayLyapunov` is additive in `A`. -/
@[simp, grind =]
theorem kWayLyapunov_add {n k : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    kWayLyapunov k (A + B) = kWayLyapunov k A + kWayLyapunov k B := by
  ext idx₁ idx₂
  obtain ⟨α, rfl⟩ := (finTensorEquiv n k).surjective idx₁
  obtain ⟨β, rfl⟩ := (finTensorEquiv n k).surjective idx₂
  simp only [Matrix.add_apply, kWayLyapunov_apply_finTensorEquiv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases h : ∀ q, q ≠ r → α q = β q
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, add_zero]

/-- `kWayLyapunov` is homogeneous in `A`. -/
@[simp, grind =]
theorem kWayLyapunov_smul {n k : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    kWayLyapunov k (c • A) = c • kWayLyapunov k A := by
  ext idx₁ idx₂
  obtain ⟨α, rfl⟩ := (finTensorEquiv n k).surjective idx₁
  obtain ⟨β, rfl⟩ := (finTensorEquiv n k).surjective idx₂
  simp only [Matrix.smul_apply, smul_eq_mul, kWayLyapunov_apply_finTensorEquiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases h : ∀ q, q ≠ r → α q = β q
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- Action of `kWayLyapunov (k + 1) A` on a Kronecker power `kronPow x (k + 1)` gives the sum of
all single-slot applications `A *ᵥ x`. -/
theorem kWayLyapunov_mulVec_kronPow {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    kWayLyapunov (k + 1) A *ᵥ kronPow x (k + 1) =
      ∑ r : Fin (k + 1), multiKron (Function.update (fun _ ↦ x) r (A *ᵥ x)) := by
  ext idx
  obtain ⟨α, rfl⟩ := (finTensorEquiv n (k + 1)).surjective idx
  rw [mulVec, dotProduct, ← (finTensorEquiv n (k + 1)).sum_comp, Finset.sum_apply]
  simp_rw [kWayLyapunov_apply_finTensorEquiv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [multiKron_apply_finTensorEquiv]
  let S : Finset (Fin (k + 1) → Fin n) :=
    Finset.univ.filter fun β ↦ ∀ q : Fin (k + 1), q ≠ r → α q = β q
  have hfil : (∑ β : Fin (k + 1) → Fin n,
        (if ∀ q : Fin (k + 1), q ≠ r → α q = β q then A (α r) (β r) else 0) *
          kronPow x (k + 1) (finTensorEquiv n (k + 1) β)) =
      ∑ β ∈ S, A (α r) (β r) * kronPow x (k + 1) (finTensorEquiv n (k + 1) β) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    by_cases h : ∀ q : Fin (k + 1), q ≠ r → α q = β q <;> simp [h]
  rw [hfil]
  have hbij : (∑ β ∈ S, A (α r) (β r) * kronPow x (k + 1) (finTensorEquiv n (k + 1) β)) =
      ∑ j : Fin n, A (α r) j * kronPow x (k + 1)
        (finTensorEquiv n (k + 1) (Function.update α r j)) := by
    refine Finset.sum_bij (fun β _ ↦ β r)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun β₁ hβ₁ β₂ hβ₂ heq ↦ by
        funext q
        rcases eq_or_ne q r with rfl | hqr
        · exact heq
        · exact ((Finset.mem_filter.mp hβ₁).2 q hqr).symm.trans
            ((Finset.mem_filter.mp hβ₂).2 q hqr))
      (fun j _ ↦ ⟨Function.update α r j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hqr ↦ (Function.update_of_ne hqr j α).symm⟩,
        Function.update_self r j α⟩)
      (fun β hβ ↦ by
        have heq : Function.update α r (β r) = β := by
          funext q
          rcases eq_or_ne q r with rfl | hqr
          · simp
          · rw [Function.update_of_ne hqr]
            exact (Finset.mem_filter.mp hβ).2 q hqr
        rw [heq])
  rw [hbij]
  have hprod : ∀ j : Fin n,
      kronPow x (k + 1) (finTensorEquiv n (k + 1) (Function.update α r j)) =
        x j * ∏ q ∈ Finset.univ.erase r, x (α q) := by
    intro j
    rw [kronPow_apply_finTensorEquiv, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  simp_rw [hprod]
  have hmul : (∑ j : Fin n, A (α r) j * (x j * ∏ q ∈ Finset.univ.erase r, x (α q))) =
      (∑ j : Fin n, A (α r) j * x j) * ∏ q ∈ Finset.univ.erase r, x (α q) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmul, ← Finset.mul_prod_erase (s := Finset.univ)
      (f := fun q : Fin (k + 1) ↦ Function.update (fun _ ↦ x) r (A *ᵥ x) q (α q))
      (Finset.mem_univ r), Function.update_self]
  have hrest : (∏ q ∈ Finset.univ.erase r, Function.update (fun _ ↦ x) r (A *ᵥ x) q (α q)) =
      ∏ q ∈ Finset.univ.erase r, x (α q) :=
    Finset.prod_congr rfl fun q hq ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  rw [hrest]
  rfl

/-- For any matrix `A : Matrix (Fin n) (Fin n) ℝ`, any degree `k ≥ 1`, and any symmetric
coefficient `v : Fin (n ^ (k + 1)) → ℝ`, the contraction with `(A *ᵥ x) ⊗ x^{[k]}` satisfies the
symmetry identity:
`v ⬝ᵥ ((A *ᵥ x) ⊗ x^{[k]}) = (1 / (k + 1)) * (ℒ_{k+1}(A)ᵀ *ᵥ v) ⬝ᵥ x^{[k+1]}`
(up to the dimension cast `pow_succ'`), matching Eq. (19) of the source paper. -/
theorem kWayLyapunov_contraction_symmetric {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {v : Fin (n ^ (k + 1)) → ℝ} (hv : IsSymmetricCoeff v) (x : Fin n → ℝ) :
    v ⬝ᵥ reindexVec (pow_succ' n k).symm (kronVec (A *ᵥ x) (kronPow x k)) =
      ((k + 1 : ℝ))⁻¹ * ((kWayLyapunov (k + 1) A)ᵀ *ᵥ v ⬝ᵥ kronPow x (k + 1)) := by
  have hdot : (kWayLyapunov (k + 1) A)ᵀ *ᵥ v ⬝ᵥ kronPow x (k + 1) =
      v ⬝ᵥ (kWayLyapunov (k + 1) A *ᵥ kronPow x (k + 1)) := by
    rw [mulVec_transpose, dotProduct_mulVec]
  rw [hdot, kWayLyapunov_mulVec_kronPow, dotProduct_sum]
  have hterm : ∀ r : Fin (k + 1),
      v ⬝ᵥ multiKron (Function.update (fun _ ↦ x) r (A *ᵥ x)) =
        v ⬝ᵥ reindexVec (pow_succ' n k).symm (kronVec (A *ᵥ x) (kronPow x k)) := by
    intro r
    let τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap r 0
    have h1 := (isSymmetricCoeff_def v).mp hv (Function.update (fun _ ↦ x) r (A *ᵥ x)) τ
    rw [h1]
    congr 1
    ext idx
    obtain ⟨α, rfl⟩ := (finTensorEquiv n (k + 1)).surjective idx
    rw [multiKron_apply_finTensorEquiv]
    have hcast : Fin.cast (pow_succ' n k) (finTensorEquiv n (k + 1) α) =
        finProdFinEquiv (α 0, finTensorEquiv n k (fun q : Fin k ↦ α q.succ)) := by
      let α₀ : Fin 1 → Fin n := fun _ ↦ α 0
      let α' : Fin k → Fin n := fun q ↦ α q.succ
      have h1_α : α = Fin.append α₀ α' ∘ Fin.cast (Nat.add_comm 1 k).symm := by
        funext q
        rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨q', rfl⟩
        · have h0 : Fin.cast (Nat.add_comm 1 k).symm (0 : Fin (k + 1)) = Fin.castAdd k 0 := rfl
          rw [Function.comp_apply, h0, Fin.append_left]
        · have hnat : Fin.cast (Nat.add_comm 1 k).symm q'.succ = Fin.natAdd 1 q' := by
            ext; simp; omega
          rw [Function.comp_apply, hnat, Fin.append_right]
      have happ := finTensorEquiv_append (n := n) α₀ α'
      have hval1 : (finTensorEquiv n (k + 1) α).val =
          (finTensorEquiv n (1 + k) (Fin.append α₀ α')).val := by
        rw [h1_α]
        exact (finTensorEquiv_cast_val_kway (Nat.add_comm 1 k) (Fin.append α₀ α')).symm
      ext
      rw [Fin.val_cast, hval1, happ, Fin.val_cast, finProdFinEquiv_apply_val,
        finProdFinEquiv_apply_val, finTensorEquiv_succ_apply, Fin.val_cast,
        finProdFinEquiv_apply_val, finTensorEquiv_zero_apply]
      simp [α₀, α']
    rw [reindexVec_apply, hcast, kronVec_apply_finProdFinEquiv, kronPow_apply_finTensorEquiv,
      Fin.prod_univ_succ]
    congr 1
    · simp [τ]
    · refine Finset.prod_congr rfl fun q _ ↦ ?_
      have hne : (q.succ : Fin (k + 1)) ≠ 0 := Fin.succ_ne_zero q
      have hτ : τ q.succ ≠ r := fun h ↦ by
        have hq : τ q.succ = τ 0 := by rw [h, Equiv.swap_apply_right]
        exact hne (τ.injective hq)
      rw [Function.update_of_ne hτ]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  have hne : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-! ### 3. Fréchet gradients of homogeneous Kronecker monomials -/

/-- The `r`-th directional linear map `dx ↦ v ⬝ᵥ multiKron (Function.update (fun _ ↦ x) r dx)`
appearing in the Fréchet derivative of `y ↦ v ⬝ᵥ kronPow y (k + 1)`. -/
noncomputable def kronSlotCLM {n k : ℕ} (v : Fin (n ^ (k + 1)) → ℝ)
    (x : Fin n → ℝ) (r : Fin (k + 1)) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.mk
    ({ toFun := fun dx ↦ v ⬝ᵥ multiKron (Function.update (fun _ ↦ x) r dx)
       map_add' := fun dx₁ dx₂ ↦ by
         simp only [dotProduct, ← (finTensorEquiv n (k + 1)).sum_comp,
           multiKron_apply_finTensorEquiv]
         rw [← Finset.sum_add_distrib]
         refine Finset.sum_congr rfl fun α _ ↦ ?_
         have hprod : ∀ y : Fin n → ℝ,
             (∏ q : Fin (k + 1), Function.update (fun _ ↦ x) r y q (α q)) =
               y (α r) * ∏ q ∈ Finset.univ.erase r, x (α q) := by
           intro y
           rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), Function.update_self]
           congr 1
           refine Finset.prod_congr rfl fun q hq ↦ ?_
           rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
         rw [hprod (dx₁ + dx₂), hprod dx₁, hprod dx₂, Pi.add_apply]
         ring
       map_smul' := fun c dx ↦ by
         simp only [dotProduct, ← (finTensorEquiv n (k + 1)).sum_comp,
           multiKron_apply_finTensorEquiv, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
         refine Finset.sum_congr rfl fun α _ ↦ ?_
         have hprod : ∀ y : Fin n → ℝ,
             (∏ q : Fin (k + 1), Function.update (fun _ ↦ x) r y q (α q)) =
               y (α r) * ∏ q ∈ Finset.univ.erase r, x (α q) := by
           intro y
           rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), Function.update_self]
           congr 1
           refine Finset.prod_congr rfl fun q hq ↦ ?_
           rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
         rw [hprod (c • dx), hprod dx, Pi.smul_apply, smul_eq_mul]
         ring } : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (LinearMap.continuous_of_finiteDimensional _)

/-- Evaluation of `kronSlotCLM`. -/
@[simp, grind =]
theorem kronSlotCLM_apply {n k : ℕ} (v : Fin (n ^ (k + 1)) → ℝ)
    (x dx : Fin n → ℝ) (r : Fin (k + 1)) :
    kronSlotCLM v x r dx = v ⬝ᵥ multiKron (Function.update (fun _ ↦ x) r dx) := by
  rfl

private lemma hasFDerivAt_kronPow {n k : ℕ} (v : Fin (n ^ (k + 1)) → ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ v ⬝ᵥ kronPow y (k + 1))
      (∑ r : Fin (k + 1), kronSlotCLM v x r) x := by
  have hfun : (fun y : Fin n → ℝ ↦ v ⬝ᵥ kronPow y (k + 1)) =
      ∑ α : Fin (k + 1) → Fin n,
        fun y : Fin n → ℝ ↦ v (finTensorEquiv n (k + 1) α) * ∏ r : Fin (k + 1), y (α r) := by
    funext y
    simp only [Finset.sum_apply, dotProduct, ← (finTensorEquiv n (k + 1)).sum_comp,
      kronPow_apply_finTensorEquiv]
  rw [hfun]
  have hterm : ∀ α : Fin (k + 1) → Fin n,
      HasFDerivAt (fun y : Fin n → ℝ ↦ v (finTensorEquiv n (k + 1) α) * ∏ r : Fin (k + 1), y (α r))
        (v (finTensorEquiv n (k + 1) α) •
          ∑ r : Fin (k + 1),
            (∏ q ∈ Finset.univ.erase r, x (α q)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) (α r))
        x := by
    intro α
    have hprod : HasFDerivAt (fun y : Fin n → ℝ ↦ ∏ r : Fin (k + 1), y (α r))
        (∑ r : Fin (k + 1),
          (∏ q ∈ Finset.univ.erase r, x (α q)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) (α r)) x :=
      HasFDerivAt.finsetProd fun r _ ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) (α r)).hasFDerivAt
    exact hprod.const_mul (v (finTensorEquiv n (k + 1) α))
  have hsum := HasFDerivAt.sum (u := Finset.univ) (fun α _ ↦ hterm α)
  convert hsum using 1
  ext dx
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, kronSlotCLM_apply,
    Finset.mul_sum]
  have hswap : (∑ r : Fin (k + 1), v ⬝ᵥ multiKron (Function.update (fun _ ↦ x) r dx)) =
      ∑ r : Fin (k + 1), ∑ α : Fin (k + 1) → Fin n,
        v (finTensorEquiv n (k + 1) α) * ((∏ q ∈ Finset.univ.erase r, x (α q)) * dx (α r)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [dotProduct, ← (finTensorEquiv n (k + 1)).sum_comp]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [multiKron_apply_finTensorEquiv, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
      Function.update_self]
    have hrest : (∏ q ∈ Finset.univ.erase r, Function.update (fun _ ↦ x) r dx q (α q)) =
        ∏ q ∈ Finset.univ.erase r, x (α q) :=
      Finset.prod_congr rfl fun q hq ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
    rw [hrest]
    ring
  rw [hswap, Finset.sum_comm]

/-- The Fréchet derivative of `x ↦ (1 / 2) * (v ⬝ᵥ kronPow x (k + 1))` at `x` in direction `dx`
for a general (not necessarily symmetric) coefficient vector `v : Fin (n ^ (k + 1)) → ℝ` is
`(1 / 2) * ∑_{r : Fin (k + 1)} v ⬝ᵥ multiKron (Function.update (fun _ ↦ x) r dx)`. -/
theorem hasFDerivAt_half_dotProduct_kronPow {n k : ℕ} (v : Fin (n ^ (k + 1)) → ℝ)
    (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * (v ⬝ᵥ kronPow y (k + 1)))
      ((1 / 2 : ℝ) • ∑ r : Fin (k + 1), kronSlotCLM v x r) x :=
  (hasFDerivAt_kronPow v x).const_mul (1 / 2 : ℝ)

/-- Directional evaluation of `hasFDerivAt_half_dotProduct_kronPow` at `dx`:
`fderiv ℝ (fun y ↦ (1 / 2) * (v ⬝ᵥ kronPow y (k + 1))) x dx =
  (1 / 2) * ∑_{r : Fin (k + 1)} v ⬝ᵥ multiKron (Function.update (fun _ ↦ x) r dx)`. -/
theorem fderiv_half_dotProduct_kronPow_apply {n k : ℕ} (v : Fin (n ^ (k + 1)) → ℝ)
    (x dx : Fin n → ℝ) :
    fderiv ℝ (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * (v ⬝ᵥ kronPow y (k + 1))) x dx =
      (1 / 2 : ℝ) * ∑ r : Fin (k + 1), v ⬝ᵥ multiKron (Function.update (fun _ ↦ x) r dx) := by
  rw [(hasFDerivAt_half_dotProduct_kronPow v x).fderiv]
  simp

/-- For a symmetric coefficient vector `v : Fin (n ^ (k + 1)) → ℝ`, all `(k + 1)` product-rule
terms in the Fréchet derivative of `x ↦ (1 / 2) * (v ⬝ᵥ kronPow x (k + 1))` coincide and yield
`(((k + 1) / 2) • (coeffMat k v *ᵥ kronPow x k)) ⬝ᵥ dx`, matching Eq. (15) & (17) of the paper. -/
theorem hasFDerivAt_half_dotProduct_kronPow_symmetric {n k : ℕ}
    {v : Fin (n ^ (k + 1)) → ℝ} (hv : IsSymmetricCoeff v) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * (v ⬝ᵥ kronPow y (k + 1)))
      (ContinuousLinearMap.mk
        ({ toFun := fun dx ↦
             ((((k + 1 : ℝ) / 2) • (coeffMat k v *ᵥ kronPow x k)) ⬝ᵥ dx)
           map_add' := fun dx₁ dx₂ ↦ dotProduct_add _ dx₁ dx₂
           map_smul' := fun c dx ↦ by simp [dotProduct_smul] } : (Fin n → ℝ) →ₗ[ℝ] ℝ)
        (LinearMap.continuous_of_finiteDimensional _))
      x := by
  have hbase := hasFDerivAt_half_dotProduct_kronPow v x
  convert hbase using 1
  ext dx
  simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    smul_apply, sum_apply, smul_eq_mul, kronSlotCLM_apply]
  have hterm : ∀ r : Fin (k + 1),
      v ⬝ᵥ multiKron (Function.update (fun _ ↦ x) r dx) =
        (coeffMat k v *ᵥ kronPow x k) ⬝ᵥ dx := by
    intro r
    let τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap r (Fin.last k)
    have h1 := (isSymmetricCoeff_def v).mp hv (Function.update (fun _ ↦ x) r dx) τ
    rw [h1, dotProduct_comm (coeffMat k v *ᵥ kronPow x k) dx,
      dotProduct_mulVec_eq_vecFlat_kronVec, coeffMat_def,
      vecFlat_vecFlatEquiv_symm, reindexVec_dotProduct_left]
    congr 1
    ext idx
    obtain ⟨α, rfl⟩ := (finTensorEquiv n (k + 1)).surjective idx
    rw [multiKron_apply_finTensorEquiv, reindexVec_apply, finTensorEquiv_succ_apply,
      Fin.cast_cast, Fin.cast_refl, id_eq, kronVec_apply_finProdFinEquiv,
      kronPow_apply_finTensorEquiv, Fin.prod_univ_castSucc]
    have hrest : (∏ q : Fin k, Function.update (fun _ ↦ x) r dx (τ q.castSucc) (α q.castSucc)) =
        ∏ q : Fin k, x (α q.castSucc) := by
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      have hne : τ q.castSucc ≠ r := fun heq ↦ by
        have hq : τ q.castSucc = τ (Fin.last k) := by rw [heq, Equiv.swap_apply_right]
        exact (Fin.castSucc_lt_last q).ne (τ.injective hq)
      rw [Function.update_of_ne hne]
    rw [hrest, Equiv.swap_apply_right, Function.update_self]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, smul_dotProduct, smul_eq_mul]
  ring

end Papers.arxiv_2408_08970
