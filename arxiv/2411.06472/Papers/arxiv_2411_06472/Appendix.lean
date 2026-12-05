module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saori Morimoto, Makoto Katori, Tomoyuki
   Shirai, "Generalized Eigenspaces and Pseudospectra of Nonnormal and Defective Matrix-Valued
   Dynamical Systems", arXiv:2411.06472 (v1), https://arxiv.org/abs/2411.06472. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2411_06472.Model

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Nilpotent Toeplitz Systems and Explicit $b = 0$ Generalized Eigenvectors

Formalization of Remark 3.4 (`thm:remark3_2`, `eq:v0_ell2`), Appendix A (`sec:general`,
`thm:wsol`, `eq:solw`, `thm:v_corr`, `eq:Appendix_w`, `eq:example`), and Appendix B (`sec:b0`,
`eq:w0_eigenvector2`, `eq:tkappa0_b0`) of `arXiv:2411.06472v1` (`MKS_KIAS_2024_e3a_submit.tex`),
including counterexamples to literal source discrepancies. All proofs use standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2411_06472

open Matrix BigOperators Polynomial

/-! ### Appendix A: General Nilpotent Toeplitz Equation -/

/-- General nilpotent Toeplitz system $S^{t+1}(I + h(S)) + \delta J$ for $h \in \mathbb{C}[X]$. -/
noncomputable def genDynMat (n t : ℕ) (h : ℂ[X]) (δ : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  shiftMat n ^ (t + 1) * (1 + Polynomial.aeval (shiftMat n) h) + δ • allOnesMat n
theorem genDynMat_def (n t : ℕ) (h : ℂ[X]) (δ : ℂ) : genDynMat n t h δ =
    shiftMat n ^ (t + 1) * (1 + Polynomial.aeval (shiftMat n) h) + δ • allOnesMat n := rfl
theorem genDynMat_mulVec (n t : ℕ) (h : ℂ[X]) (δ : ℂ) (v : Fin n → ℂ) :
    genDynMat n t h δ *ᵥ v = (shiftMat n ^ (t + 1) * (1 + Polynomial.aeval (shiftMat n) h)) *ᵥ v +
      (δ * vecSum v) • allOnesVec n := by
  rw [genDynMat_def, Matrix.add_mulVec, Matrix.smul_mulVec, allOnesMat_mulVec, smul_smul]

private lemma range_eq_insert_Ico {n : ℕ} (hn : 1 ≤ n) :
    Finset.range n = insert 0 (Finset.Ico 1 n) := by
  ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
private lemma Icc_one_succ (m : ℕ) : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
private lemma nilpotent_geom_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hAn : A ^ n = 0) :
    (1 + A) * ∑ k ∈ Finset.range n, (-A) ^ k = 1 := by
  by_cases hn : n = 0
  · subst hn; ext i; exact i.elim0
  · rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ show (1 + A) * (-A) ^ k =
        (-A) ^ k - (-A) ^ (k + 1) by rw [add_mul, one_mul, pow_succ', neg_mul, sub_neg_eq_add],
      Finset.sum_range_sub' (fun k ↦ (-A) ^ k) n, pow_zero, neg_pow, hAn, mul_zero, sub_zero]

/-- Existence of a polynomial inverse $I + \hat{h}(S)$ to $I + h(S)$ when $h(0) = 0$. -/
theorem exists_nilpotent_poly_inv (n : ℕ) (h : ℂ[X]) (h0 : h.coeff 0 = 0) :
    ∃ hhat : ℂ[X], hhat.coeff 0 = 0 ∧
      (1 + Polynomial.aeval (shiftMat n) h) * (1 + Polynomial.aeval (shiftMat n) hhat) = 1 := by
  have hXdvd : X ∣ h := Polynomial.X_dvd_iff.mpr h0
  refine ⟨∑ k ∈ Finset.Ico 1 n, (-h) ^ k, Polynomial.X_dvd_iff.mp (Finset.dvd_sum fun k hk ↦
    dvd_pow (dvd_neg.mpr hXdvd) (by have := (Finset.mem_Ico.mp hk).1; omega)), ?_⟩
  by_cases hn : n = 0
  · subst hn; ext i; exact i.elim0
  · set A := Polynomial.aeval (shiftMat n) h; obtain ⟨q, hq⟩ := hXdvd
    rw [show 1 + Polynomial.aeval (shiftMat n) (∑ k ∈ Finset.Ico 1 n, (-h) ^ k) =
        ∑ k ∈ Finset.range n, (-A) ^ k by
      rw [map_sum, range_eq_insert_Ico (by omega), Finset.sum_insert (by simp), pow_zero]
      exact congrArg (1 + ·) (Finset.sum_congr rfl fun k _ ↦ by rw [map_pow, map_neg])]
    exact nilpotent_geom_inv A (by
      rw [show A ^ n = Polynomial.aeval (shiftMat n) (X ^ n * q ^ n) by rw [← map_pow, hq, mul_pow],
        map_mul, map_pow, Polynomial.aeval_X, shiftMat_pow_eq_zero_of_le le_rfl, zero_mul])

private lemma aeval_shiftMat_mulVec_eq_zero_of_ge {n m : ℕ} (p : ℂ[X]) (v : Fin n → ℂ)
    (hv : ∀ j : Fin n, m ≤ (j : ℕ) → v j = 0) :
    ∀ j : Fin n, m ≤ (j : ℕ) → (Polynomial.aeval (shiftMat n) p *ᵥ v) j = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro j hj; rw [map_add, Matrix.add_mulVec, Pi.add_apply, hp j hj, hq j hj, add_zero]
  | monomial k a =>
    intro j hj; rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      one_mul, Matrix.smul_mulVec, Pi.smul_apply, shiftMat_pow_mulVec_apply]
    split_ifs with hjk; · rw [hv ⟨(j : ℕ) + k, hjk⟩ (by simp; omega), smul_zero]
    · exact smul_zero _

/-- Explicit solution $-\alpha(S^{-(t+1)}(I + \hat{h}(S))\mathbf{v})\mathbf{e}_1 +
S^{-(t+1)}(I + \hat{h}(S))\mathbf{v}$. -/
noncomputable def wsolVec (n t : ℕ) (hn : 1 ≤ n) (hhat : ℂ[X]) (v : Fin n → ℂ) : Fin n → ℂ :=
  -(vecSum (downShift n (t + 1) *ᵥ ((1 + Polynomial.aeval (shiftMat n) hhat) *ᵥ v))) •
    stdBasisVec n ⟨0, hn⟩ + downShift n (t + 1) *ᵥ ((1 + Polynomial.aeval (shiftMat n) hhat) *ᵥ v)
theorem wsolVec_def (n t : ℕ) (hn : 1 ≤ n) (hhat : ℂ[X]) (v : Fin n → ℂ) : wsolVec n t hn hhat v =
    -(vecSum (downShift n (t + 1) *ᵥ ((1 + Polynomial.aeval (shiftMat n) hhat) *ᵥ v))) •
      stdBasisVec n ⟨0, hn⟩ +
    downShift n (t + 1) *ᵥ ((1 + Polynomial.aeval (shiftMat n) hhat) *ᵥ v) := rfl
@[simp] theorem vecSum_wsolVec (n t : ℕ) (hn : 1 ≤ n) (hhat : ℂ[X]) (v : Fin n → ℂ) :
    vecSum (wsolVec n t hn hhat v) = 0 := by simp [wsolVec_def]

/-- Repaired general nilpotent Toeplitz solution when $v_j = 0$ for all $j \ge n - (t + 1)$. -/
theorem lemma_wsol {n t : ℕ} (hn : 1 ≤ n) (h hhat : ℂ[X])
    (hinv : (1 + Polynomial.aeval (shiftMat n) h) * (1 + Polynomial.aeval (shiftMat n) hhat) = 1)
    (δ : ℂ) (v : Fin n → ℂ) (hv : ∀ j : Fin n, n - (t + 1) ≤ (j : ℕ) → v j = 0) :
    vecSum (wsolVec n t hn hhat v) = 0 ∧ genDynMat n t h δ *ᵥ wsolVec n t hn hhat v = v := by
  refine ⟨vecSum_wsolVec n t hn hhat v, ?_⟩
  have hcomm : shiftMat n ^ (t + 1) * (1 + Polynomial.aeval (shiftMat n) h) =
      (1 + Polynomial.aeval (shiftMat n) h) * shiftMat n ^ (t + 1) := by
    rw [show shiftMat n ^ (t + 1) = Polynomial.aeval (shiftMat n) ((X : ℂ[X]) ^ (t + 1)) by simp,
      show (1 : Matrix (Fin n) (Fin n) ℂ) + Polynomial.aeval (shiftMat n) h =
        Polynomial.aeval (shiftMat n) (1 + h) by simp, ← map_mul, mul_comm, map_mul]
  have hu : ∀ j : Fin n, n - (t + 1) ≤ (j : ℕ) →
      ((1 + Polynomial.aeval (shiftMat n) hhat) *ᵥ v) j = 0 := by
    simpa [map_add, map_one] using aeval_shiftMat_mulVec_eq_zero_of_ge (1 + hhat) v hv
  have hSe0 : shiftMat n ^ (t + 1) *ᵥ stdBasisVec n ⟨0, hn⟩ = 0 := by
    ext i; rw [shiftMat_pow_mulVec_apply, Pi.zero_apply]; split_ifs <;> simp [Fin.ext_iff]
  rw [genDynMat_mulVec, vecSum_wsolVec, mul_zero, zero_smul, add_zero, hcomm,
    ← Matrix.mulVec_mulVec, wsolVec_def, Matrix.mulVec_add, Matrix.mulVec_smul, hSe0, smul_zero,
    zero_add, shiftMat_pow_mulVec_downShift (t + 1) _ hu, Matrix.mulVec_mulVec, hinv,
    Matrix.one_mulVec]

/-- Counterexample showing $v_j = 0$ for a single $j \ge n - (t + 1)$ does not suffice: at
$n = 4, t = 1, h = \hat{h} = 0, \delta = 1, \mathbf{v} = \mathbf{e}_3$, no solution exists. -/
theorem counterexample_lemma_wsol_some_index :
    let v : Fin 4 → ℂ := stdBasisVec 4 ⟨2, by omega⟩
    (4 - (1 + 1) ≤ (⟨3, by omega⟩ : Fin 4).1 ∧ v ⟨3, by omega⟩ = 0) ∧
      genDynMat 4 1 0 1 *ᵥ wsolVec 4 1 (by omega) 0 v ≠ v ∧
      ∀ w : Fin 4 → ℂ, genDynMat 4 1 0 1 *ᵥ w ≠ v := by
  intro v; have hv3 : v ⟨3, by omega⟩ = 0 := by simp [v]
  have hno : ∀ w : Fin 4 → ℂ, genDynMat 4 1 0 1 *ᵥ w ≠ v := fun w hw ↦ by
    have hz : ∀ j : Fin 4, 2 ≤ (j : ℕ) → (genDynMat 4 1 0 1 *ᵥ w) j = vecSum w := fun j hj ↦ by
      rw [genDynMat_mulVec, map_zero, add_zero, mul_one, Pi.add_apply, shiftMat_pow_mulVec_apply]
      simp [show ¬ ((j : ℕ) + 2 < 4) by omega]
    exact zero_ne_one ((by rw [← hz ⟨3, by omega⟩ (by simp), hw, hv3] : vecSum w = 0).symm.trans
      (by rw [← hz ⟨2, by omega⟩ (by simp), hw]; simp [v]))
  exact ⟨⟨by simp, hv3⟩, hno _, hno⟩

/-- Explicit $q = 2$ generalized right-eigenvector for $1 + \hat{h}(s) = \sum_{k=0}^{n-1} b_k s^k$
and $t + (\ell + 1) + 2 \le n$. -/
def corrSolVec (n t : ℕ) (b : ℕ → ℂ) (ℓ : Fin t) (htℓ : t + (ℓ : ℕ) + 3 ≤ n) : Fin n → ℂ :=
  (∑ k ∈ Finset.Icc 1 ((ℓ : ℕ) + 1), b k) • stdBasisVec n ⟨0, by omega⟩ +
    (1 - b ((ℓ : ℕ) + 1)) • stdBasisVec n ⟨t + 1, by omega⟩ -
    ∑ p : Fin ((ℓ : ℕ) + 1), b ((ℓ : ℕ) - p.1) • stdBasisVec n ⟨t + 2 + p.1, by omega⟩
theorem corrSolVec_def (n t : ℕ) (b : ℕ → ℂ) (ℓ : Fin t) (htℓ : t + (ℓ : ℕ) + 3 ≤ n) :
    corrSolVec n t b ℓ htℓ =
      (∑ k ∈ Finset.Icc 1 ((ℓ : ℕ) + 1), b k) • stdBasisVec n ⟨0, by omega⟩ +
        (1 - b ((ℓ : ℕ) + 1)) • stdBasisVec n ⟨t + 1, by omega⟩ -
        ∑ p : Fin ((ℓ : ℕ) + 1), b ((ℓ : ℕ) - p.1) • stdBasisVec n ⟨t + 2 + p.1, by omega⟩ := rfl

private lemma shiftMat_pow_mulVec_stdBasisVec_eq {n : ℕ} (k : ℕ) (j : Fin n) :
    shiftMat n ^ k *ᵥ stdBasisVec n j =
      if h : k ≤ (j : ℕ) then stdBasisVec n ⟨(j : ℕ) - k, by omega⟩ else 0 := by
  ext i; rw [shiftMat_pow_mulVec_apply]; by_cases hk : k ≤ (j : ℕ)
  · simp only [hk, ↓reduceDIte, stdBasisVec_apply]; by_cases hi : (i : ℕ) + k < n
    · simp only [hi, ↓reduceDIte, Fin.ext_iff]; exact if_congr (by omega) rfl rfl
    · simp only [hi, ↓reduceDIte]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd (by rw [Fin.ext_iff] at h; dsimp at h; omega)
        hi).symm
  · simp only [hk, ↓reduceDIte, Pi.zero_apply]
    split_ifs <;> simp [Fin.ext_iff, show (i : ℕ) + k ≠ (j : ℕ) by omega]
private lemma downShift_mulVec_stdBasisVec {n k : ℕ} (j : Fin n) (hj : (j : ℕ) + k < n) :
    downShift n k *ᵥ stdBasisVec n j = stdBasisVec n ⟨(j : ℕ) + k, hj⟩ := by
  ext i; rw [downShift_mulVec_apply, stdBasisVec_apply]; by_cases hi : k ≤ (i : ℕ)
  · simp only [hi, ↓reduceDIte, stdBasisVec_apply, Fin.ext_iff]; exact if_congr (by omega) rfl rfl
  · simp [hi, Fin.ext_iff, show (i : ℕ) ≠ (j : ℕ) + k by omega]
private lemma sum_rev_eq (b : ℕ → ℂ) :
    ∀ m, ∑ p : Fin (m + 1), b (m - p.1) = b 0 + ∑ k ∈ Finset.Icc 1 m, b k
  | 0 => by simp
  | m + 1 => by
    rw [Fin.sum_univ_succ, Fin.val_zero, Nat.sub_zero,
      show ∑ p : Fin (m + 1), b (m + 1 - p.succ.1) = ∑ p : Fin (m + 1), b (m - p.1) by simp,
      sum_rev_eq b m, Icc_one_succ, Finset.sum_insert (by simp)]; ring

/-- Explicit solution for $\mathbf{v} = \mathbf{e}_1 - \mathbf{e}_{\ell+2}$ when
$1 + \hat{h}(S) = \sum_{k=0}^{n-1} b_k S^k$ with $b_0 = 1$ and $t + (\ell + 1) + 2 \le n$. -/
theorem corollary_v_corr {n t : ℕ} (h hhat : ℂ[X]) (b : ℕ → ℂ) (δ : ℂ) (ℓ : Fin t)
    (htℓ : t + (ℓ : ℕ) + 3 ≤ n)
    (hinv : (1 + Polynomial.aeval (shiftMat n) h) * (1 + Polynomial.aeval (shiftMat n) hhat) = 1)
    (hb0 : b 0 = 1)
    (hhat_eq : 1 + Polynomial.aeval (shiftMat n) hhat =
      ∑ k ∈ Finset.range n, b k • shiftMat n ^ k) :
    vecSum (corrSolVec n t b ℓ htℓ) = 0 ∧
      genDynMat n t h δ *ᵥ corrSolVec n t b ℓ htℓ = rightEigVecBase n t (by omega) ℓ := by
  have hn : 1 ≤ n := by omega
  set v := rightEigVecBase n t (by omega) ℓ
  have hv : ∀ j : Fin n, n - (t + 1) ≤ (j : ℕ) → v j = 0 := fun j hj ↦ by
    simp [v, rightEigVecBase_def, Fin.ext_iff, show (j : ℕ) ≠ 0 by omega,
      show (j : ℕ) ≠ (ℓ : ℕ) + 1 by omega]
  have hu_eq : (1 + Polynomial.aeval (shiftMat n) hhat) *ᵥ v = stdBasisVec n ⟨0, by omega⟩ -
      ∑ k : Fin ((ℓ : ℕ) + 2), b k.1 • stdBasisVec n ⟨(ℓ : ℕ) + 1 - k.1, by omega⟩ := by
    rw [hhat_eq, Matrix.sum_mulVec]; simp_rw [Matrix.smul_mulVec, v, rightEigVecBase_def,
      Matrix.mulVec_sub, smul_sub, Finset.sum_sub_distrib, shiftMat_pow_mulVec_stdBasisVec_eq]
    congr 1
    · rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [show ¬ k ≤ 0 by omega])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (by omega)) h0)]; simp [hb0]
    · rw [← Finset.sum_subset (Finset.range_mono (by omega : (ℓ : ℕ) + 2 ≤ n)) (fun k _ hk ↦ by
            simp [show ¬ k ≤ (ℓ : ℕ) + 1 by simp only [Finset.mem_range] at hk; omega]),
        ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [show k.1 ≤ (ℓ : ℕ) + 1 by omega]
  have hy_eq : downShift n (t + 1) *ᵥ ((1 + Polynomial.aeval (shiftMat n) hhat) *ᵥ v) =
      (1 - b ((ℓ : ℕ) + 1)) • stdBasisVec n ⟨t + 1, by omega⟩ -
        ∑ p : Fin ((ℓ : ℕ) + 1), b ((ℓ : ℕ) - p.1) • stdBasisVec n ⟨t + 2 + p.1, by omega⟩ := by
    rw [hu_eq, Matrix.mulVec_sub, downShift_mulVec_stdBasisVec _ (by simp; omega),
      Matrix.mulVec_sum, Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc]
    rw [show downShift n (t + 1) *ᵥ (b (Fin.last ((ℓ : ℕ) + 1)).1 •
        stdBasisVec n ⟨(ℓ : ℕ) + 1 - (Fin.last ((ℓ : ℕ) + 1)).1, by omega⟩) =
        b ((ℓ : ℕ) + 1) • stdBasisVec n ⟨t + 1, by omega⟩ by
      rw [Matrix.mulVec_smul, downShift_mulVec_stdBasisVec _ (by simp; omega)]; simp,
      show (∑ k : Fin ((ℓ : ℕ) + 1), downShift n (t + 1) *ᵥ
          (b k.1 • stdBasisVec n ⟨(ℓ : ℕ) + 1 - k.1, by omega⟩)) =
        ∑ p : Fin ((ℓ : ℕ) + 1), b ((ℓ : ℕ) - p.1) • stdBasisVec n ⟨t + 2 + p.1, by omega⟩ from
      Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ by
        rw [Matrix.mulVec_smul, downShift_mulVec_stdBasisVec _ (by simp; omega),
          show (ℓ : ℕ) - (Fin.revPerm k).1 = k.1 by simp [Fin.val_rev]; omega]
        congr 2; exact Fin.ext (by simp [Fin.val_rev]; omega),
      show (⟨0 + (t + 1), by omega⟩ : Fin n) = ⟨t + 1, by omega⟩ from Fin.ext (by simp),
      sub_smul, one_smul]; abel
  have hvec_sum : -vecSum (downShift n (t + 1) *ᵥ ((1 + Polynomial.aeval (shiftMat n) hhat) *ᵥ v)) =
      ∑ k ∈ Finset.Icc 1 ((ℓ : ℕ) + 1), b k := by
    rw [hy_eq, vecSum_sub, vecSum_smul, vecSum_stdBasisVec, mul_one,
      show vecSum (∑ p : Fin ((ℓ : ℕ) + 1), b ((ℓ : ℕ) - p.1) •
        stdBasisVec n ⟨t + 2 + p.1, by omega⟩) = ∑ p : Fin ((ℓ : ℕ) + 1), b ((ℓ : ℕ) - p.1) by
        simp [vecSum_def, Finset.sum_comm], sum_rev_eq, hb0, Icc_one_succ,
      Finset.sum_insert (by simp)]; ring
  rw [show corrSolVec n t b ℓ htℓ = wsolVec n t hn hhat v by
    rw [wsolVec_def, hvec_sum, hy_eq, corrSolVec_def, add_sub_assoc]]
  exact lemma_wsol hn h hhat hinv δ v hv

/-- Specialization of `genDynMat` to $h(s) = b s$ recovers `dynMat`. -/
theorem genDynMat_linear (n t : ℕ) (b δ : ℂ) : genDynMat n t (C b * X) δ = dynMat n t b δ := by
  rw [genDynMat_def, dynMat_eq_nilpotentToeplitz_add, nilpotentToeplitz_eq_mul_right]
  simp [Algebra.algebraMap_eq_smul_one]

/-- Linear specialization ($h(s) = b s$) of the $q = 2$ generalized right-eigenvector. -/
theorem example_linear_sol {n t : ℕ} (b δ : ℂ) (ℓ : Fin t) (htℓ : t + (ℓ : ℕ) + 3 ≤ n) :
    vecSum (corrSolVec n t (fun k ↦ (-b) ^ k) ℓ htℓ) = 0 ∧
      dynMat n t b δ *ᵥ corrSolVec n t (fun k ↦ (-b) ^ k) ℓ htℓ =
        rightEigVecBase n t (by omega) ℓ := by
  let hhat : ℂ[X] := ∑ k ∈ Finset.Ico 1 n, C ((-b) ^ k) * X ^ k
  have hhat_eq : 1 + Polynomial.aeval (shiftMat n) hhat =
      ∑ k ∈ Finset.range n, (-b) ^ k • shiftMat n ^ k := by
    rw [range_eq_insert_Ico (by omega), Finset.sum_insert (by simp), pow_zero, pow_zero, one_smul]
    refine congrArg (1 + ·) ?_; rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul,
        map_pow, Polynomial.aeval_X]
  have hinv : (1 + Polynomial.aeval (shiftMat n) (C b * X)) *
      (1 + Polynomial.aeval (shiftMat n) hhat) = 1 := by
    rw [hhat_eq, show Polynomial.aeval (shiftMat n) (C b * X) = b • shiftMat n by
      simp [Algebra.algebraMap_eq_smul_one],
      show ∑ k ∈ Finset.range n, (-b) ^ k • shiftMat n ^ k =
        ∑ k ∈ Finset.range n, (-(b • shiftMat n)) ^ k from
          Finset.sum_congr rfl fun k _ ↦ by rw [← neg_smul, smul_pow]]
    exact nilpotent_geom_inv _ (by rw [smul_pow, shiftMat_pow_eq_zero_of_le le_rfl, smul_zero])
  simpa [genDynMat_linear] using
    corollary_v_corr (C b * X) hhat (fun k ↦ (-b) ^ k) δ ℓ htℓ hinv (pow_zero _) hhat_eq

/-- Geometric-sum closed form for the leading coordinate when $1 + b \ne 0$. -/
theorem sum_neg_pow_eq_closed_form (b : ℂ) (hb : 1 + b ≠ 0) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, (-b) ^ k) = b * (-1 + (-b) ^ m) / (1 + b) := by
  rw [eq_div_iff hb]; induction m with
  | zero => simp
  | succ m ih => rw [Icc_one_succ, Finset.sum_insert (by simp), add_mul, ih]; ring

/-- Closed-form expression of the $q = 2$ generalized right-eigenvector for $1 + b \ne 0$. -/
theorem remark3_2_closed_form {n t : ℕ} (b : ℂ) (hb : 1 + b ≠ 0) (ℓ : Fin t)
    (htℓ : t + (ℓ : ℕ) + 3 ≤ n) :
    corrSolVec n t (fun k ↦ (-b) ^ k) ℓ htℓ =
      (b * (-1 + (-b) ^ ((ℓ : ℕ) + 1)) / (1 + b)) • stdBasisVec n ⟨0, by omega⟩ +
        (1 - (-b) ^ ((ℓ : ℕ) + 1)) • stdBasisVec n ⟨t + 1, by omega⟩ -
        ∑ p : Fin ((ℓ : ℕ) + 1), (-b) ^ ((ℓ : ℕ) - p.1) •
          stdBasisVec n ⟨t + 2 + p.1, by omega⟩ := by
  rw [corrSolVec_def, sum_neg_pow_eq_closed_form b hb]

/-- At $b = 0$, the $q = 2$ generalized right-eigenvector equals
$(S^{\mathsf{T}})^{t+1} \mathbf{v}_0^{(\ell, 1)}(t)$. -/
theorem remark3_2_b_zero {n t : ℕ} (ℓ : Fin t) (htℓ : t + (ℓ : ℕ) + 3 ≤ n) :
    corrSolVec n t (fun k ↦ (-(0 : ℂ)) ^ k) ℓ htℓ =
      downShift n (t + 1) *ᵥ rightEigVecBase n t (by omega) ℓ ∧
      downShift n (t + 1) *ᵥ rightEigVecBase n t (by omega) ℓ =
        (shiftMat n)ᵀ ^ (t + 1) *ᵥ rightEigVecBase n t (by omega) ℓ := by
  refine ⟨?_, by rw [downShift_def]⟩
  have hps : ∑ p : Fin ((ℓ : ℕ) + 1), (-(0 : ℂ)) ^ ((ℓ : ℕ) - p.1) •
      stdBasisVec n ⟨t + 2 + p.1, by omega⟩ = stdBasisVec n ⟨t + 2 + (ℓ : ℕ), by omega⟩ := by
    rw [Finset.sum_eq_single (⟨(ℓ : ℕ), Nat.lt_succ_self _⟩ : Fin ((ℓ : ℕ) + 1))
      (fun p _ hp ↦ by have : p.1 ≠ (ℓ : ℕ) := fun h ↦ hp (Fin.ext h)
                       simp [show (ℓ : ℕ) - p.1 ≠ 0 by have := p.2; omega])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  rw [corrSolVec_def, Finset.sum_eq_zero fun k hk ↦ by
      have := (Finset.mem_Icc.mp hk).1; rw [neg_zero, zero_pow (by omega)],
    hps, neg_zero, zero_pow (by omega), zero_smul, zero_add, sub_zero, one_smul,
    rightEigVecBase_def, Matrix.mulVec_sub, downShift_mulVec_stdBasisVec _ (by simp; omega),
    downShift_mulVec_stdBasisVec _ (by simp; omega)]
  congr 1 <;> (congr 1; exact Fin.ext (by dsimp; omega))

/-- Counterexample witnessing the missing exponent $t + 1$ in the displayed $b = 0$ transpose
formula at $n = 4, t = 1$. -/
theorem counterexample_remark3_2_b0_transpose :
    (shiftMat 4)ᵀ *ᵥ rightEigVecBase 4 1 (by omega) ⟨0, by omega⟩ ≠
      downShift 4 2 *ᵥ rightEigVecBase 4 1 (by omega) ⟨0, by omega⟩ := by
  intro heq; have h1 := congrFun heq ⟨1, by omega⟩
  rw [show (shiftMat 4)ᵀ = downShift 4 1 by rw [downShift_def, pow_one],
    downShift_mulVec_apply, downShift_mulVec_apply] at h1; simp [rightEigVecBase_def] at h1

/-! ### Appendix B: Explicit Generalized Eigenvectors and Condition Numbers for $b = 0$ -/

/-- Explicit generalized right-eigenvectors $\mathbf{v}_0^{(\ell+1, q+1)}(t) =
\mathbf{e}_{q(t+1)+1} - \mathbf{e}_{q(t+1)+\ell+2}$ for $b = 0$. -/
def bZeroRightEigVec (n t : ℕ) (ℓ : Fin t) (q : Fin (jordanBlockSize n t ℓ)) : Fin n → ℂ :=
  have hq := (mul_add_lt_iff_lt_jordanBlockSize ℓ q.1).mpr q.2
  stdBasisVec n ⟨q.1 * (t + 1), by omega⟩ - stdBasisVec n ⟨q.1 * (t + 1) + ((ℓ : ℕ) + 1), hq⟩
theorem bZeroRightEigVec_def (n t : ℕ) (ℓ : Fin t) (q : Fin (jordanBlockSize n t ℓ)) :
    bZeroRightEigVec n t ℓ q =
      stdBasisVec n ⟨q.1 * (t + 1), by
        have := (mul_add_lt_iff_lt_jordanBlockSize ℓ q.1).mpr q.2; omega⟩ -
      stdBasisVec n ⟨q.1 * (t + 1) + ((ℓ : ℕ) + 1),
        (mul_add_lt_iff_lt_jordanBlockSize ℓ q.1).mpr q.2⟩ := rfl
@[simp] theorem vecSum_bZeroRightEigVec (n t : ℕ) (ℓ : Fin t) (q : Fin (jordanBlockSize n t ℓ)) :
    vecSum (bZeroRightEigVec n t ℓ q) = 0 := by simp [bZeroRightEigVec_def]

/-- The $q = 0$ vector of the $b = 0$ right Jordan chain is a zero-eigenvector. -/
theorem dynMat_mulVec_bZeroRightEigVec_zero {n t : ℕ} (δ : ℂ) (ℓ : Fin t)
    (h0 : 0 < jordanBlockSize n t ℓ) : dynMat n t 0 δ *ᵥ bZeroRightEigVec n t ℓ ⟨0, h0⟩ = 0 := by
  rw [dynMat_mulVec, vecSum_bZeroRightEigVec, mul_zero, zero_smul, add_zero, nilpotentToeplitz_def,
    zero_smul, add_zero, bZeroRightEigVec_def, Matrix.mulVec_sub,
    shiftMat_pow_mulVec_stdBasisVec_eq, shiftMat_pow_mulVec_stdBasisVec_eq]
  simp [show ¬ (t + 1 ≤ (ℓ : ℕ) + 1) by have := ℓ.2; omega]

/-- Right Jordan chain step $S^{(0)}(t, \delta J) \mathbf{v}_0^{(\ell, q+1)} =
\mathbf{v}_0^{(\ell, q)}$ for $b = 0$. -/
theorem dynMat_mulVec_bZeroRightEigVec_succ {n t : ℕ} (δ : ℂ) (ℓ : Fin t)
    (q : Fin (jordanBlockSize n t ℓ)) (hq : q.1 + 1 < jordanBlockSize n t ℓ) :
    dynMat n t 0 δ *ᵥ bZeroRightEigVec n t ℓ ⟨q.1 + 1, hq⟩ = bZeroRightEigVec n t ℓ q := by
  rw [dynMat_mulVec, vecSum_bZeroRightEigVec, mul_zero, zero_smul, add_zero, nilpotentToeplitz_def,
    zero_smul, add_zero, bZeroRightEigVec_def, Matrix.mulVec_sub,
    shiftMat_pow_mulVec_stdBasisVec_eq, shiftMat_pow_mulVec_stdBasisVec_eq, bZeroRightEigVec_def]
  simp only [show t + 1 ≤ (q.1 + 1) * (t + 1) by nlinarith,
    show t + 1 ≤ (q.1 + 1) * (t + 1) + ((ℓ : ℕ) + 1) by nlinarith, ↓reduceDIte]
  congr 1 <;> (congr 1; exact Fin.ext (by simp; ring_nf; omega))

/-- Every $b = 0$ generalized right-eigenvector has exact Euclidean norm $\sqrt{2}$. -/
theorem norm_bZeroRightEigVec (n t : ℕ) (ℓ : Fin t) (q : Fin (jordanBlockSize n t ℓ)) :
    ‖WithLp.toLp 2 (bZeroRightEigVec n t ℓ q)‖ = Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq]; congr 1
  have hq := (mul_add_lt_iff_lt_jordanBlockSize ℓ q.1).mpr q.2
  let i0 : Fin n := ⟨q.1 * (t + 1), by omega⟩; let i1 : Fin n := ⟨q.1 * (t + 1) + (ℓ.1 + 1), hq⟩
  have hne : i0 ≠ i1 := fun h ↦ by simp [Fin.ext_iff, i0, i1] at h
  change ∑ i : Fin n, ‖bZeroRightEigVec n t ℓ q i‖ ^ 2 = 2
  rw [← Finset.sum_subset (Finset.subset_univ {i0, i1}) fun i _ hi ↦ by
      simp [bZeroRightEigVec_def, i0, i1, show i ≠ i0 from fun h ↦ hi (by simp [h]),
        show i ≠ i1 from fun h ↦ hi (by simp [h])], Finset.sum_pair hne]
  simp [bZeroRightEigVec_def, i0, i1, hne, hne.symm]; norm_num
/-- Initial $b = 0$ right-eigenvector $\mathbf{v}_0^{(\ell, 1)}(t)$ has norm $\sqrt{2}$. -/
theorem norm_bZeroRightEigVec_first (n t : ℕ) (ℓ : Fin t) (h0 : 0 < jordanBlockSize n t ℓ) :
    ‖WithLp.toLp 2 (bZeroRightEigVec n t ℓ ⟨0, h0⟩)‖ = Real.sqrt 2 :=
  norm_bZeroRightEigVec n t ℓ ⟨0, h0⟩

/-- Geometric amplitude ratio $\Omega_{t, \xi} = -(t - \xi + 1)/\xi$ for $b = 0$ left vectors. -/
noncomputable def omegaParam (t ξ : ℕ) : ℂ := -(((t - ξ + 1 : ℕ) : ℂ) / (ξ : ℂ))
theorem omegaParam_def (t ξ : ℕ) : omegaParam t ξ = -(((t - ξ + 1 : ℕ) : ℂ) / (ξ : ℂ)) := rfl

/-- Amplitude regimes: $|\Omega_{t, \xi}| > 1$ for $1 \le \xi < (t + 1)/2$ and
$|\Omega_{t, \xi}| < 1$ for $(t + 1)/2 < \xi \le t$. -/
theorem norm_omegaParam_regimes {t ξ : ℕ} (hξ1 : 1 ≤ ξ) (hξt : ξ ≤ t) :
    (2 * ξ < t + 1 → 1 < ‖omegaParam t ξ‖) ∧ (t + 1 < 2 * ξ → ‖omegaParam t ξ‖ < 1) := by
  rw [omegaParam_def, norm_neg, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hξpos : (0 : ℝ) < (ξ : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨fun h ↦ (one_lt_div hξpos).mpr (by exact_mod_cast (by omega : ξ < t - ξ + 1)),
    fun h ↦ (div_lt_one hξpos).mpr (by exact_mod_cast (by omega : t - ξ + 1 < ξ))⟩

/-- Block-coordinate entries of the $b = 0$ generalized left-eigenvectors for all $\xi(t, n)$. -/
noncomputable def bZeroLeftEntry (n t : ℕ) (ℓ : Fin t) (s blk rem : ℕ) : ℂ :=
  if xi n t = 0 then
    if blk = s then if rem = ℓ.1 + 1 then -((t : ℂ) / ((t + 1 : ℕ) : ℂ)) else 1 / ((t + 1 : ℕ) : ℂ)
    else 0
  else if ℓ.1 + 1 ≤ xi n t - 1 then
    if blk < s then 0
    else if blk = s then
      if rem = ℓ.1 + 1 then (1 - (xi n t : ℂ)) / (xi n t : ℂ) else 1 / (xi n t : ℂ)
    else omegaParam t (xi n t) ^ (blk - s) / (xi n t : ℂ)
  else
    if blk < s then 0 else if blk = s then if rem = ℓ.1 + 1 then -1 else 0
    else omegaParam t (xi n t) ^ (blk - s - 1) / (xi n t : ℂ)

/-- Explicit generalized left-eigenvectors $\mathbf{w}_0^{(\ell+1, p+1)}(t)$ for $b = 0$,
uniformly covering all remainders $\xi(t, n) \in \{0, 1, \dots, t\}$. -/
noncomputable def bZeroLeftEigVec (n t : ℕ) (ℓ : Fin t) (p : Fin (jordanBlockSize n t ℓ)) :
    Fin n → ℂ := fun i ↦ bZeroLeftEntry n t ℓ p.1 ((i : ℕ) / (t + 1)) ((i : ℕ) % (t + 1))
@[simp] theorem bZeroLeftEigVec_apply (n t : ℕ) (ℓ : Fin t) (p : Fin (jordanBlockSize n t ℓ))
    (i : Fin n) : bZeroLeftEigVec n t ℓ p i =
      bZeroLeftEntry n t ℓ p.1 ((i : ℕ) / (t + 1)) ((i : ℕ) % (t + 1)) := rfl

/-- Every coordinate of `bZeroLeftEigVec` is real, so complex conjugation leaves it invariant. -/
theorem star_bZeroLeftEigVec (n t : ℕ) (ℓ : Fin t) (p : Fin (jordanBlockSize n t ℓ)) :
    star (bZeroLeftEigVec n t ℓ p) = bZeroLeftEigVec n t ℓ p := by
  have hΩ : (starRingEnd ℂ) (omegaParam t (xi n t)) = omegaParam t (xi n t) := by
    simp [omegaParam_def]
  ext i; rw [Pi.star_apply, bZeroLeftEigVec_apply]
  change (starRingEnd ℂ) (bZeroLeftEntry n t ℓ p.1 ((i : ℕ) / (t + 1)) ((i : ℕ) % (t + 1))) = _
  simp only [bZeroLeftEntry, apply_ite (starRingEnd ℂ), map_zero, map_neg, map_one, map_div₀,
    map_sub, map_pow, Complex.conj_natCast, hΩ]

private lemma sum_fin_block_split {α : Type*} [AddCommMonoid α] (n t : ℕ) (f : ℕ → ℕ → α) :
    ∑ i : Fin n, f ((i : ℕ) / (t + 1)) ((i : ℕ) % (t + 1)) =
      (∑ b ∈ Finset.range (n / (t + 1)), ∑ r ∈ Finset.range (t + 1), f b r) +
        ∑ r ∈ Finset.range (n % (t + 1)), f (n / (t + 1)) r := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ f (i / (t + 1)) (i % (t + 1)))]
  conv_lhs => rw [(Nat.div_add_mod n (t + 1)).symm]
  have hstep : ∀ Q m, m ≤ t + 1 →
      ∑ r ∈ Finset.range m, f (((t + 1) * Q + r) / (t + 1)) (((t + 1) * Q + r) % (t + 1)) =
        ∑ r ∈ Finset.range m, f Q r := fun Q m hm ↦ Finset.sum_congr rfl fun r hr ↦ by
    have hrlt : r < t + 1 := lt_of_lt_of_le (Finset.mem_range.mp hr) hm
    rw [Nat.mul_add_div (Nat.succ_pos t), Nat.div_eq_of_lt hrlt, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
  rw [Finset.sum_range_add, hstep _ _ (Nat.le_of_lt (Nat.mod_lt n (Nat.succ_pos t)))]; congr 1
  generalize n / (t + 1) = Q; induction Q with
  | zero => simp
  | succ Q ih => rw [mul_add_one, Finset.sum_range_add, ih, hstep Q (t + 1) le_rfl,
      Finset.sum_range_succ (n := Q)]
private lemma sum_range_ite_eq {α : Type*} [AddCommMonoid α] (m k : ℕ) (hk : k < m) (a b : α) :
    ∑ r ∈ Finset.range m, (if r = k then a else b) = a + (m - 1) • b := by
  have hmem : k ∈ Finset.range m := Finset.mem_range.mpr hk
  rw [← Finset.add_sum_erase _ _ hmem]; simp only [↓reduceIte]; congr 1
  rw [Finset.sum_congr rfl fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd h
    (Finset.ne_of_mem_erase hr), Finset.sum_const, Finset.card_erase_of_mem hmem, Finset.card_range]
private lemma vecSum_omega_blocks {n t : ℕ} (s k0 : ℕ) (hξ0 : xi n t ≠ 0) (hs : s < n / (t + 1))
    (hk0 : k0 ≤ 1) (c : ℂ) (g : ℕ → ℕ → ℂ) (hlt : ∀ b < s, ∀ r, g b r = 0)
    (heq : ∑ r ∈ Finset.range (t + 1), g s r = c)
    (hgt : ∀ b, s < b → ∀ r, g b r = omegaParam t (xi n t) ^ (b - s - k0) / (xi n t : ℂ))
    (hc : c + omegaParam t (xi n t) ^ (1 - k0) = 0) :
    (∑ b ∈ Finset.range (n / (t + 1)), ∑ r ∈ Finset.range (t + 1), g b r) +
      ∑ r ∈ Finset.range (xi n t), g (n / (t + 1)) r = 0 := by
  have hξc : (xi n t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hξ0
  have h1Ω : 1 - omegaParam t (xi n t) = ((t + 1 : ℕ) : ℂ) / (xi n t : ℂ) := by
    have := xi_lt n t; rw [omegaParam_def, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
    field_simp [hξc]; push_cast; ring
  rw [Finset.sum_congr rfl fun r _ ↦ hgt _ hs r, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ hξc, Finset.sum_congr rfl fun b _ ↦ show ∑ r ∈ Finset.range (t + 1), g b r =
      if b < s then 0 else if b = s then c else
        omegaParam t (xi n t) ^ (b - s - k0) - omegaParam t (xi n t) ^ (b - s + 1 - k0) by
    split_ifs with h1 h2; · simp [hlt b h1]
    · exact h2 ▸ heq
    · rw [Finset.sum_congr rfl fun r _ ↦ hgt b (by omega) r, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, show ((t + 1 : ℕ) : ℂ) * (omegaParam t (xi n t) ^ (b - s - k0) /
          (xi n t : ℂ)) = (1 - omegaParam t (xi n t)) * omegaParam t (xi n t) ^ (b - s - k0) by
            rw [h1Ω]; ring, show b - s + 1 - k0 = (b - s - k0) + 1 by omega, pow_succ']; ring]
  obtain ⟨k, hQ⟩ : ∃ k, n / (t + 1) = s + 1 + k := ⟨n / (t + 1) - s - 1, by omega⟩
  rw [hQ]; clear hs hQ; induction k with
  | zero => rw [add_zero, Finset.sum_range_succ, Finset.sum_eq_zero fun b hb ↦ by
      simp [Finset.mem_range.mp hb]]; simpa [Nat.add_sub_cancel_left] using hc
  | succ k ih =>
    rw [show s + 1 + (k + 1) = (s + 1 + k) + 1 by omega, Finset.sum_range_succ]
    simp only [show ¬ (s + 1 + k < s) by omega, show s + 1 + k ≠ s by omega,
      show s + 1 + k - s = k + 1 by omega, ↓reduceIte]
    rw [show s + 1 + k - s = k + 1 by omega] at ih
    rw [show s + 1 + k + 1 - s = k + 2 by omega]; linear_combination ih

/-- Every $b = 0$ generalized left-eigenvector satisfies the zero coordinate-sum condition. -/
theorem vecSum_bZeroLeftEigVec (n t : ℕ) (ℓ : Fin t) (p : Fin (jordanBlockSize n t ℓ)) :
    vecSum (bZeroLeftEigVec n t ℓ p) = 0 := by
  rw [vecSum_def]; simp_rw [bZeroLeftEigVec_apply]
  rw [sum_fin_block_split n t (bZeroLeftEntry n t ℓ p.1)]
  have hξlt := xi_lt n t; have hℓlt : (ℓ : ℕ) + 1 < t + 1 := Nat.succ_lt_succ ℓ.2
  by_cases hξ0 : xi n t = 0
  · have hd : jordanBlockSize n t ℓ = n / (t + 1) := by rw [jordanBlockSize_def]; simp [hξ0]
    rw [show n % (t + 1) = 0 from hξ0, Finset.range_zero, Finset.sum_empty, add_zero,
      Finset.sum_eq_single p.1 (fun b _ hb ↦ by simp [bZeroLeftEntry, hξ0, hb])
        (fun h ↦ absurd (Finset.mem_range.mpr (by have := p.2; omega)) h)]
    simp only [bZeroLeftEntry, hξ0, ↓reduceIte, sum_range_ite_eq (t + 1) ((ℓ : ℕ) + 1) hℓlt,
      Nat.add_sub_cancel, nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)]; ring
  · have hξc : (xi n t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hξ0
    rw [show n % (t + 1) = xi n t from rfl]
    by_cases hsub : (ℓ : ℕ) + 1 ≤ xi n t - 1
    · have hd : jordanBlockSize n t ℓ = n / (t + 1) + 1 := by
        rw [jordanBlockSize_def]; simp [show 2 ≤ xi n t by omega, hsub]
      rcases eq_or_lt_of_le (show p.1 ≤ n / (t + 1) by have := p.2; omega) with hp_eq | hp_lt
      · rw [Finset.sum_eq_zero fun b hb ↦ Finset.sum_eq_zero fun r _ ↦ by
            simp [bZeroLeftEntry, hξ0, hsub, show b < p.1 by have := Finset.mem_range.mp hb; omega],
          zero_add]
        simp only [bZeroLeftEntry, hξ0, hsub, hp_eq, lt_irrefl, ↓reduceIte,
          sum_range_ite_eq (xi n t) ((ℓ : ℕ) + 1) (by omega), nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ xi n t), Nat.cast_one]; field_simp [hξc]; ring
      · exact vecSum_omega_blocks p.1 0 hξ0 hp_lt (by omega) (-omegaParam t (xi n t)) _
          (fun b hb r ↦ by simp [bZeroLeftEntry, hξ0, hsub, hb])
          (by simp only [bZeroLeftEntry, hξ0, hsub, lt_irrefl, ↓reduceIte,
                sum_range_ite_eq (t + 1) ((ℓ : ℕ) + 1) hℓlt, Nat.add_sub_cancel, nsmul_eq_mul]
              rw [omegaParam_def, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
              field_simp [hξc]; ring)
          (fun b hb r ↦ by simp [bZeroLeftEntry, hξ0, hsub, show ¬ b < p.1 by omega,
            show b ≠ p.1 by omega]) (by simp)
    · have hd : jordanBlockSize n t ℓ = n / (t + 1) := by rw [jordanBlockSize_def]; simp [hsub]
      exact vecSum_omega_blocks p.1 1 hξ0 (by have := p.2; omega) le_rfl (-1) _
        (fun b hb r ↦ by simp [bZeroLeftEntry, hξ0, hsub, hb])
        (by simp [bZeroLeftEntry, hξ0, hsub, sum_range_ite_eq (t + 1) ((ℓ : ℕ) + 1) hℓlt])
        (fun b hb r ↦ by simp [bZeroLeftEntry, hξ0, hsub, show ¬ b < p.1 by omega,
          show b ≠ p.1 by omega]) (by simp)

private lemma vecMul_dynMat_bZero {n t : ℕ} (δ : ℂ) (w : Fin n → ℂ) (hw : vecSum w = 0)
    (j : Fin n) : (w ᵥ* dynMat n t 0 δ) j =
      if h : t + 1 ≤ (j : ℕ) then w ⟨(j : ℕ) - (t + 1), by omega⟩ else 0 := by
  rw [dynMat_eq_nilpotentToeplitz_add, Matrix.vecMul_add, Matrix.vecMul_smul, vecMul_allOnesMat,
    hw, zero_smul, smul_zero, add_zero, nilpotentToeplitz_def, zero_smul, add_zero,
    ← Matrix.mulVec_transpose, Matrix.transpose_pow, ← downShift_def, downShift_mulVec_apply]
private lemma sub_div_self {a d : ℕ} (hd : 0 < d) (h : d ≤ a) : (a - d) / d = a / d - 1 := by
  conv_rhs => rw [← Nat.sub_add_cancel h, Nat.add_div_right _ hd, Nat.add_sub_cancel]
private lemma sub_mod_self {a d : ℕ} (h : d ≤ a) : (a - d) % d = a % d := by
  conv_rhs => rw [← Nat.sub_add_cancel h, Nat.add_mod_right]

/-- The top vector $p = d_0^{(\ell)}(t) - 1$ of the $b = 0$ left Jordan chain is a genuine
left-eigenvector with eigenvalue $0$. -/
theorem bZeroLeftEigVec_left_chain_top {n t : ℕ} (δ : ℂ) (ℓ : Fin t)
    (hd : 0 < jordanBlockSize n t ℓ) :
    bZeroLeftEigVec n t ℓ ⟨jordanBlockSize n t ℓ - 1, Nat.sub_lt hd Nat.one_pos⟩ ᵥ*
      dynMat n t 0 δ = 0 := by
  ext j; rw [vecMul_dynMat_bZero δ _ (vecSum_bZeroLeftEigVec n t ℓ _), Pi.zero_apply]
  split_ifs with hj
  · rw [bZeroLeftEigVec_apply, sub_div_self (Nat.succ_pos t) hj, sub_mod_self hj]
    have hdiv_n : n = (t + 1) * (n / (t + 1)) + xi n t := (Nat.div_add_mod n (t + 1)).symm
    have hblk_le : (j : ℕ) / (t + 1) ≤ n / (t + 1) := Nat.div_le_div_right (le_of_lt j.2)
    have hblk_pos : 1 ≤ (j : ℕ) / (t + 1) := Nat.div_pos hj (Nat.succ_pos t)
    by_cases hξ0 : xi n t = 0
    · have hlt : (j : ℕ) / (t + 1) < n / (t + 1) := by
        have := Nat.div_mul_le_self (j : ℕ) (t + 1); by_contra; have := j.2; nlinarith
      have : jordanBlockSize n t ℓ = n / (t + 1) := by rw [jordanBlockSize_def]; simp [hξ0]
      simp [bZeroLeftEntry, hξ0, show (j : ℕ) / (t + 1) - 1 ≠ jordanBlockSize n t ℓ - 1 by omega]
    · by_cases hsub : (ℓ : ℕ) + 1 ≤ xi n t - 1
      · have : jordanBlockSize n t ℓ = n / (t + 1) + 1 := by
          rw [jordanBlockSize_def]; simp [show 2 ≤ xi n t by omega, hsub]
        simp [bZeroLeftEntry, hξ0, hsub,
          show (j : ℕ) / (t + 1) - 1 < jordanBlockSize n t ℓ - 1 by omega]
      · have : jordanBlockSize n t ℓ = n / (t + 1) := by rw [jordanBlockSize_def]; simp [hsub]
        by_cases htop : (j : ℕ) / (t + 1) = n / (t + 1)
        · have : (j : ℕ) % (t + 1) < xi n t := by
            have := Nat.div_add_mod (j : ℕ) (t + 1); have := j.2; nlinarith
          simp [bZeroLeftEntry, hξ0, hsub,
            show (j : ℕ) / (t + 1) - 1 = jordanBlockSize n t ℓ - 1 by omega,
            show (j : ℕ) % (t + 1) ≠ (ℓ : ℕ) + 1 by omega]
        · simp [bZeroLeftEntry, hξ0, hsub,
            show (j : ℕ) / (t + 1) - 1 < jordanBlockSize n t ℓ - 1 by omega]
  · rfl

/-- Left Jordan chain step $\mathbf{w}_0^{(\ell, p)} S^{(0)}(t, \delta J) =
\mathbf{w}_0^{(\ell, p + 1)}$ for $b = 0$. -/
theorem bZeroLeftEigVec_left_chain_step {n t : ℕ} (δ : ℂ) (ℓ : Fin t)
    (p : Fin (jordanBlockSize n t ℓ)) (hp : p.1 + 1 < jordanBlockSize n t ℓ) :
    bZeroLeftEigVec n t ℓ p ᵥ* dynMat n t 0 δ = bZeroLeftEigVec n t ℓ ⟨p.1 + 1, hp⟩ := by
  ext j; rw [vecMul_dynMat_bZero δ _ (vecSum_bZeroLeftEigVec n t ℓ p)]
  by_cases hj : t + 1 ≤ (j : ℕ)
  · simp only [hj, ↓reduceDIte, bZeroLeftEigVec_apply, sub_div_self (Nat.succ_pos t) hj,
      sub_mod_self hj]; have : 1 ≤ (j : ℕ) / (t + 1) := Nat.div_pos hj (Nat.succ_pos t)
    simp only [bZeroLeftEntry,
      show ((j : ℕ) / (t + 1) - 1 < p.1) ↔ ((j : ℕ) / (t + 1) < p.1 + 1) by omega,
      show ((j : ℕ) / (t + 1) - 1 = p.1) ↔ ((j : ℕ) / (t + 1) = p.1 + 1) by omega,
      show (j : ℕ) / (t + 1) - 1 - p.1 = (j : ℕ) / (t + 1) - (p.1 + 1) by omega]
  · simp [hj, bZeroLeftEntry, Nat.div_eq_of_lt (by omega : (j : ℕ) < t + 1)]

/-- Complete biorthonormality $\langle \mathbf{w}_0^{(\ell, p)}, \mathbf{v}_0^{(r, q)} \rangle =
\delta_{\ell, r} \delta_{p, q}$ for $b = 0$. -/
theorem bZeroLeftEigVec_biorthonormal (n t : ℕ) (ℓ r : Fin t)
    (p : Fin (jordanBlockSize n t ℓ)) (q : Fin (jordanBlockSize n t r)) :
    dotProduct (star (bZeroLeftEigVec n t ℓ p)) (bZeroRightEigVec n t r q) =
      if ℓ = r ∧ p.1 = q.1 then 1 else 0 := by
  rw [star_bZeroLeftEigVec, bZeroRightEigVec_def, dotProduct_sub]
  have hrlt : (r : ℕ) + 1 < t + 1 := Nat.succ_lt_succ r.2
  simp only [dotProduct, stdBasisVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, bZeroLeftEigVec_apply, Nat.mul_div_cancel q.1 (Nat.succ_pos t),
    Nat.mul_mod_left, show (q.1 * (t + 1) + ((r : ℕ) + 1)) / (t + 1) = q.1 by
      rw [mul_comm, Nat.mul_add_div (Nat.succ_pos t), Nat.div_eq_of_lt hrlt, add_zero],
    show (q.1 * (t + 1) + ((r : ℕ) + 1)) % (t + 1) = (r : ℕ) + 1 by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]]
  have h0ne : (0 : ℕ) ≠ (ℓ : ℕ) + 1 := (Nat.succ_ne_zero _).symm
  by_cases hpq : p.1 = q.1
  · by_cases hℓr : ℓ = r
    · subst hℓr; simp only [bZeroLeftEntry, hpq, ↓reduceIte, h0ne, lt_irrefl, and_self]
      split_ifs with hξ0 _
      · field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)]; push_cast; ring
      · field_simp [Nat.cast_ne_zero.mpr hξ0]; ring
      · ring
    · simp only [bZeroLeftEntry, hpq, hℓr, false_and, ↓reduceIte, h0ne,
        show (r : ℕ) + 1 ≠ (ℓ : ℕ) + 1 from fun h ↦ hℓr (Fin.ext (by omega)), lt_irrefl]
      split_ifs <;> ring
  · simp only [bZeroLeftEntry, hpq, and_false, ↓reduceIte, Ne.symm hpq]; split_ifs <;> ring

/-! ### Exact Euclidean Norms and Generalized Condition Numbers for $b = 0$ -/

private lemma norm_toLp_bZeroLeftEigVec {n t : ℕ} (ℓ : Fin t) (p : Fin (jordanBlockSize n t ℓ)) :
    ‖WithLp.toLp 2 (bZeroLeftEigVec n t ℓ p)‖ = Real.sqrt
      ((∑ b ∈ Finset.range (n / (t + 1)), ∑ r ∈ Finset.range (t + 1),
          ‖bZeroLeftEntry n t ℓ p.1 b r‖ ^ 2) +
        ∑ r ∈ Finset.range (n % (t + 1)), ‖bZeroLeftEntry n t ℓ p.1 (n / (t + 1)) r‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq]; congr 1
  exact sum_fin_block_split n t fun blk rem ↦ ‖bZeroLeftEntry n t ℓ p.1 blk rem‖ ^ 2
private lemma sum_sq_balanced_block {m k : ℕ} (hk : k < m) :
    (∑ r ∈ Finset.range m, ‖if r = k then (1 - (m : ℂ)) / (m : ℂ) else (1 : ℂ) / (m : ℂ)‖ ^ 2) =
      ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
  rw [Finset.sum_congr rfl fun r _ ↦ show
      ‖if r = k then (1 - (m : ℂ)) / (m : ℂ) else (1 : ℂ) / (m : ℂ)‖ ^ 2 =
        if r = k then (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2 else (1 / (m : ℝ)) ^ 2 by
    split_ifs
    · rw [show (1 : ℂ) - (m : ℂ) = -(((m - 1 : ℕ) : ℂ)) by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring,
        neg_div, norm_neg, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    · rw [norm_div, norm_one, Complex.norm_natCast],
    sum_range_ite_eq m k hk, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]; ring

/-- Exact norm $\|\mathbf{w}_0^{(\ell, d_0^{(\ell)}(t))}(t)\| = \sqrt{t/(t + 1)}$ at $\xi = 0$. -/
theorem norm_bZeroLeftEigVec_top_xi_zero {n t : ℕ} (ℓ : Fin t)
    (hd : 0 < jordanBlockSize n t ℓ) (hξ : xi n t = 0) :
    ‖WithLp.toLp 2 (bZeroLeftEigVec n t ℓ ⟨jordanBlockSize n t ℓ - 1,
      Nat.sub_lt hd Nat.one_pos⟩)‖ = Real.sqrt ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) := by
  have hd_eq : jordanBlockSize n t ℓ = n / (t + 1) := by rw [jordanBlockSize_def]; simp [hξ]
  rw [norm_toLp_bZeroLeftEigVec]; congr 1
  rw [show n % (t + 1) = 0 from hξ, Finset.range_zero, Finset.sum_empty, add_zero,
    Finset.sum_eq_single (n / (t + 1) - 1) (fun b _ hb ↦ by simp [bZeroLeftEntry, hξ, hd_eq, hb])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
    Finset.sum_congr rfl fun r _ ↦ show
      ‖bZeroLeftEntry n t ℓ (jordanBlockSize n t ℓ - 1) (n / (t + 1) - 1) r‖ ^ 2 =
        ‖if r = (ℓ : ℕ) + 1 then (1 - ((t + 1 : ℕ) : ℂ)) / ((t + 1 : ℕ) : ℂ)
         else (1 : ℂ) / ((t + 1 : ℕ) : ℂ)‖ ^ 2 by
      simp only [bZeroLeftEntry, hξ, hd_eq, ↓reduceIte]; split_ifs <;> [congr 2; rfl]
      push_cast; ring, sum_sq_balanced_block (Nat.succ_lt_succ ℓ.2)]; simp
/-- Exact norm $\|\mathbf{w}_0^{(\ell, d_0^{(\ell)}(t))}(t)\| = \sqrt{2}$ at $\xi = 1$. -/
theorem norm_bZeroLeftEigVec_top_xi_one {n t : ℕ} (ℓ : Fin t)
    (hd : 0 < jordanBlockSize n t ℓ) (hξ : xi n t = 1) :
    ‖WithLp.toLp 2 (bZeroLeftEigVec n t ℓ ⟨jordanBlockSize n t ℓ - 1,
      Nat.sub_lt hd Nat.one_pos⟩)‖ = Real.sqrt 2 := by
  have hd_eq : jordanBlockSize n t ℓ = n / (t + 1) := by
    rw [jordanBlockSize_def]; simp [show ¬ ((ℓ : ℕ) + 1 ≤ xi n t - 1) by omega]
  rw [norm_toLp_bZeroLeftEigVec]; congr 1; rw [show n % (t + 1) = 1 from hξ]
  rw [show ∑ b ∈ Finset.range (n / (t + 1)), ∑ r ∈ Finset.range (t + 1),
      ‖bZeroLeftEntry n t ℓ (jordanBlockSize n t ℓ - 1) b r‖ ^ 2 = 1 by
    rw [Finset.sum_eq_single (n / (t + 1) - 1) (fun b hb _ ↦ by simp [bZeroLeftEntry, hξ, hd_eq,
        show b < n / (t + 1) - 1 by have := Finset.mem_range.mp hb; omega])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
      Finset.sum_congr rfl fun r _ ↦ show
        ‖bZeroLeftEntry n t ℓ (jordanBlockSize n t ℓ - 1) (n / (t + 1) - 1) r‖ ^ 2 =
          if r = (ℓ : ℕ) + 1 then (1 : ℝ) else 0 by
      simp only [bZeroLeftEntry, hξ, one_ne_zero, Nat.sub_self, Nat.le_zero, Nat.succ_ne_zero,
        hd_eq, lt_irrefl, ↓reduceIte]; split_ifs <;> simp,
      sum_range_ite_eq (t + 1) ((ℓ : ℕ) + 1) (Nat.succ_lt_succ ℓ.2)]; simp,
    show ∑ r ∈ Finset.range 1,
      ‖bZeroLeftEntry n t ℓ (jordanBlockSize n t ℓ - 1) (n / (t + 1)) r‖ ^ 2 = 1 by
    simp [bZeroLeftEntry, hξ, hd_eq, show ¬ (n / (t + 1) < n / (t + 1) - 1) by omega,
      show n / (t + 1) ≠ n / (t + 1) - 1 by omega,
      show n / (t + 1) - (n / (t + 1) - 1) - 1 = 0 by omega]]; norm_num
/-- Exact norm $\|\mathbf{w}_0^{(\ell, d_0^{(\ell)}(t))}(t)\| = \sqrt{(\xi - 1)/\xi} \le
\sqrt{(t - 1)/t}$ when $2 \le \xi(t, n)$ and $\ell + 1 \le \xi(t, n) - 1$. -/
theorem norm_bZeroLeftEigVec_top_subcase_a {n t : ℕ} (ℓ : Fin t)
    (hd : 0 < jordanBlockSize n t ℓ) (hsub : (ℓ : ℕ) + 1 ≤ xi n t - 1) :
    ‖WithLp.toLp 2 (bZeroLeftEigVec n t ℓ ⟨jordanBlockSize n t ℓ - 1,
      Nat.sub_lt hd Nat.one_pos⟩)‖ = Real.sqrt (((xi n t - 1 : ℕ) : ℝ) / (xi n t : ℝ)) ∧
    Real.sqrt (((xi n t - 1 : ℕ) : ℝ) / (xi n t : ℝ)) ≤
      Real.sqrt (((t - 1 : ℕ) : ℝ) / (t : ℝ)) := by
  have hξ0 : xi n t ≠ 0 := by omega
  have hξlt := xi_lt n t
  have hd_eq : jordanBlockSize n t ℓ = n / (t + 1) + 1 := by
    rw [jordanBlockSize_def]; simp [show 2 ≤ xi n t by omega, hsub]
  refine ⟨?_, Real.sqrt_le_sqrt ?_⟩
  · rw [norm_toLp_bZeroLeftEigVec]; congr 1
    rw [Finset.sum_eq_zero fun b hb ↦ Finset.sum_eq_zero fun r _ ↦ by
        simp [bZeroLeftEntry, hξ0, hsub, hd_eq, Finset.mem_range.mp hb],
      zero_add, show n % (t + 1) = xi n t from rfl,
      Finset.sum_congr rfl fun r _ ↦ show
        ‖bZeroLeftEntry n t ℓ (jordanBlockSize n t ℓ - 1) (n / (t + 1)) r‖ ^ 2 =
          ‖if r = (ℓ : ℕ) + 1 then (1 - (xi n t : ℂ)) / (xi n t : ℂ)
           else (1 : ℂ) / (xi n t : ℂ)‖ ^ 2 by simp [bZeroLeftEntry, hξ0, hsub, hd_eq],
      sum_sq_balanced_block (by omega)]
  · rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)),
      Nat.cast_sub (by omega : 1 ≤ xi n t), Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    have : (xi n t : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (by omega); nlinarith

/-- Per-block generalized condition number $\kappa_0^{(\ell)}(t)$ for $b = 0$. -/
noncomputable def bZeroGenCondNumEll (n t : ℕ) (ht : 1 ≤ t) (ht2 : t ≤ n - 2) (ℓ : Fin t) : ℝ :=
  ‖WithLp.toLp 2 (bZeroRightEigVec n t ℓ ⟨0, jordanBlockSize_pos (by omega) ht2 ℓ⟩)‖ *
    ‖WithLp.toLp 2 (bZeroLeftEigVec n t ℓ ⟨jordanBlockSize n t ℓ - 1,
      Nat.sub_lt (jordanBlockSize_pos (by omega) ht2 ℓ) Nat.one_pos⟩)‖
/-- Generalized condition number $\kappa_0(t) = \max_{\ell : d_0^{(\ell)}(t) = k_0(t)}
\kappa_0^{(\ell)}(t)$ for $b = 0$ at $1 \le t \le n - 2$. -/
noncomputable def bZeroGenCondNum (n t : ℕ) (ht : 1 ≤ t) (ht2 : t ≤ n - 2) : ℝ :=
  (Finset.univ.filter fun ℓ : Fin t ↦ jordanBlockSize n t ℓ = jordanIndex n t).sup'
    (let ⟨ℓ, hℓ⟩ := exists_jordanBlockSize_eq_jordanIndex (n := n) ht
     ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hℓ⟩⟩)
    (bZeroGenCondNumEll n t ht ht2)
private lemma bZeroGenCondNum_eq_of_const {n t : ℕ} (ht : 1 ≤ t) (ht2 : t ≤ n - 2) (c : ℝ)
    (hc : ∀ ℓ : Fin t, jordanBlockSize n t ℓ = jordanIndex n t →
      bZeroGenCondNumEll n t ht ht2 ℓ = c) : bZeroGenCondNum n t ht ht2 = c := by
  unfold bZeroGenCondNum
  refine le_antisymm (Finset.sup'_le _ _ fun ℓ hℓ ↦ (hc ℓ (Finset.mem_filter.mp hℓ).2).le) ?_
  obtain ⟨ℓ, hℓ⟩ := exists_jordanBlockSize_eq_jordanIndex (n := n) ht
  exact (hc ℓ hℓ).symm.le.trans (Finset.le_sup' (bZeroGenCondNumEll n t ht ht2)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hℓ⟩))

/-- Exact $t \kappa_0(t) = t \sqrt{2 t / (t + 1)}$ for $b = 0$ when $\xi(t, n) = 0$. -/
theorem mul_bZeroGenCondNum_xi_zero {n t : ℕ} (ht : 1 ≤ t) (ht2 : t ≤ n - 2) (hξ : xi n t = 0) :
    (t : ℝ) * bZeroGenCondNum n t ht ht2 =
      (t : ℝ) * Real.sqrt (2 * (t : ℝ) / ((t + 1 : ℕ) : ℝ)) := by
  rw [bZeroGenCondNum_eq_of_const ht ht2 (Real.sqrt (2 * (t : ℝ) / ((t + 1 : ℕ) : ℝ))) fun ℓ _ ↦ by
    rw [bZeroGenCondNumEll, norm_bZeroRightEigVec_first,
      norm_bZeroLeftEigVec_top_xi_zero ℓ (jordanBlockSize_pos (by omega) ht2 ℓ) hξ,
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_div_assoc]]
/-- Exact $t \kappa_0(t) = 2 t$ for $b = 0$ when $\xi(t, n) = 1$. -/
theorem mul_bZeroGenCondNum_xi_one {n t : ℕ} (ht : 1 ≤ t) (ht2 : t ≤ n - 2) (hξ : xi n t = 1) :
    (t : ℝ) * bZeroGenCondNum n t ht ht2 = 2 * (t : ℝ) := by
  rw [bZeroGenCondNum_eq_of_const ht ht2 2 fun ℓ _ ↦ by
    rw [bZeroGenCondNumEll, norm_bZeroRightEigVec_first,
      norm_bZeroLeftEigVec_top_xi_one ℓ (jordanBlockSize_pos (by omega) ht2 ℓ) hξ,
      Real.mul_self_sqrt (by norm_num)]]; ring
/-- At $t = n - 2$ ($n \ge 3$), $\xi(n - 2, n) = 1$ and $(n - 2)\kappa_0(n - 2) = 2(n - 2)$. -/
theorem mul_bZeroGenCondNum_terminal {n : ℕ} (hn : 3 ≤ n) :
    ((n - 2 : ℕ) : ℝ) * bZeroGenCondNum n (n - 2) (by omega) le_rfl = 2 * ((n - 2 : ℕ) : ℝ) :=
  mul_bZeroGenCondNum_xi_one (by omega) le_rfl (by
    rw [xi_def, show n % (n - 2 + 1) = ((n - 2 + 1) * 1 + 1) % (n - 2 + 1) by congr 1; omega,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)])
/-- Exact formula and sharp upper bound $t \kappa_0(t) = t \sqrt{2(\xi - 1)/\xi} \le
\sqrt{2 t (t - 1)}$ (equality iff $\xi = t$) for $b = 0$ and $2 \le \xi(t, n)$. -/
theorem mul_bZeroGenCondNum_ge_two {n t : ℕ} (ht : 1 ≤ t) (ht2 : t ≤ n - 2) (hξ : 2 ≤ xi n t) :
    (t : ℝ) * bZeroGenCondNum n t ht ht2 =
      (t : ℝ) * Real.sqrt (2 * ((xi n t - 1 : ℕ) : ℝ) / (xi n t : ℝ)) ∧
    (t : ℝ) * bZeroGenCondNum n t ht ht2 ≤ Real.sqrt (2 * (t : ℝ) * ((t - 1 : ℕ) : ℝ)) ∧
    ((t : ℝ) * bZeroGenCondNum n t ht ht2 = Real.sqrt (2 * (t : ℝ) * ((t - 1 : ℕ) : ℝ)) ↔
      xi n t = t) := by
  have hval : bZeroGenCondNum n t ht ht2 =
      Real.sqrt (2 * ((xi n t - 1 : ℕ) : ℝ) / (xi n t : ℝ)) :=
    bZeroGenCondNum_eq_of_const ht ht2 _ fun ℓ hℓ ↦ by
      have hsub : (ℓ : ℕ) + 1 ≤ xi n t - 1 := by
        rw [jordanBlockSize_def, jordanIndex_def] at hℓ
        by_contra hnot; simp only [hξ, hnot, and_false, ↓reduceIte] at hℓ; omega
      rw [bZeroGenCondNumEll, norm_bZeroRightEigVec_first,
        (norm_bZeroLeftEigVec_top_subcase_a ℓ (jordanBlockSize_pos (by omega) ht2 ℓ) hsub).1,
        ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_div_assoc]
  rw [hval]; have hξlt := xi_lt n t
  have hξpos : (0 : ℝ) < (xi n t : ℝ) := Nat.cast_pos.mpr (by omega)
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hsq : (t : ℝ) * Real.sqrt (2 * ((xi n t - 1 : ℕ) : ℝ) / (xi n t : ℝ)) =
      Real.sqrt ((t : ℝ) ^ 2 * (2 * ((xi n t - 1 : ℕ) : ℝ) / (xi n t : ℝ))) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg t)]
  refine ⟨rfl, ?_, ?_⟩
  · rw [hsq]; refine Real.sqrt_le_sqrt ?_
    rw [Nat.cast_sub (by omega : 1 ≤ xi n t), Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one,
      mul_div_assoc', div_le_iff₀ hξpos]
    have : (xi n t : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (by omega); nlinarith
  · rw [hsq, Real.sqrt_inj (by positivity) (by positivity), Nat.cast_sub (by omega : 1 ≤ xi n t),
      Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one, mul_div_assoc', div_eq_iff hξpos.ne']
    exact ⟨fun heq ↦ Nat.cast_injective (by nlinarith : (xi n t : ℝ) = (t : ℝ)),
      fun heq ↦ by rw [heq]; ring⟩

/-- Counterexample showing the literal $\xi \in \{0, 1\}$ left-eigenvector formula fails
biorthonormality at $\xi = 1$: at $(n, t) = (5, 1)$, the inner product is $-1/2 \ne 1$. -/
theorem counterexample_appendixB_xi_one :
    let wLit : Fin 5 → ℂ := ![0, 0, 0, (1 : ℂ) / 2, -(1 : ℂ) / 2]
    xi 5 1 = 1 ∧
      dotProduct (star wLit) (bZeroRightEigVec 5 1 ⟨0, by omega⟩ ⟨1, by decide⟩) = -(1 / 2 : ℂ) ∧
      dotProduct (star wLit) (bZeroRightEigVec 5 1 ⟨0, by omega⟩ ⟨1, by decide⟩) ≠ 1 := by
  intro wLit
  have hval : dotProduct (star wLit) (bZeroRightEigVec 5 1 ⟨0, by omega⟩ ⟨1, by decide⟩) =
      -(1 / 2 : ℂ) := by simp [wLit, bZeroRightEigVec_def, dotProduct, Fin.sum_univ_five, map_ofNat]
  exact ⟨by decide, hval, by rw [hval]; norm_num⟩
/-- Counterexamples to $t\kappa_0(t) = \sqrt{2t(t-1)}$ and $T\kappa_0(T) = \sqrt{2(n-2)(n-1)}$ at
$(n, t) = (10, 3)$ ($\xi = 2$) and $(5, 3)$ ($\xi = 1$). -/
theorem counterexample_eq_tkappa0_b0_strict_ineq :
    ((3 : ℝ) * bZeroGenCondNum 10 3 (by omega) (by omega) = 3 ∧
      (3 : ℝ) * bZeroGenCondNum 10 3 (by omega) (by omega) <
        Real.sqrt (2 * (3 : ℝ) * ((3 - 1 : ℕ) : ℝ))) ∧
    ((3 : ℝ) * bZeroGenCondNum 5 3 (by omega) (by omega) = 2 * (3 : ℝ) ∧
      (3 : ℝ) * bZeroGenCondNum 5 3 (by omega) (by omega) ≠ Real.sqrt (2 * 3 * 4)) := by
  have h10 : (3 : ℝ) * bZeroGenCondNum 10 3 (by omega) (by omega) = 3 := by
    have h := (mul_bZeroGenCondNum_ge_two (n := 10) (t := 3) (by omega) (by omega) (by decide)).1
    rw [show xi 10 3 = 2 by decide] at h; norm_num at h; linarith
  have h5 : (3 : ℝ) * bZeroGenCondNum 5 3 (by omega) (by omega) = 2 * (3 : ℝ) :=
    mul_bZeroGenCondNum_xi_one (n := 5) (t := 3) (by omega) (by omega) (by decide)
  refine ⟨⟨h10, ?_⟩, ⟨h5, ?_⟩⟩
  · rw [h10]; calc (3 : ℝ) = Real.sqrt (3 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (2 * (3 : ℝ) * ((3 - 1 : ℕ) : ℝ)) :=
          Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [h5]; intro heq; have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq
    rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

end Papers.arxiv_2411_06472
