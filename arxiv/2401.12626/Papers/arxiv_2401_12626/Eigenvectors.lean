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
public import Papers.arxiv_2401_12626.Spectra

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Exponentially Decaying Eigenvectors of Tridiagonal $k$-Toeplitz Operators

Formalization of Section 2.4 (`thm: exponential_decay_k_operators`, `(eq: bound on eigenvector)`,
`(eq: condition)`, and Remarks 2.8–2.9) of Ammari--Barandun--De Bruijn--Liu--Thalhammer,
*Spectra and pseudo-spectra of tridiagonal $k$-Toeplitz matrices and the topological origin of the
non-Hermitian skin effect* (`arXiv:2401.12626v1`):

- **Block-indexed `ℓ²` sequences & ceiling-decay equivalence**: `blockSeqFun`, `blockSeqLp`,
  `memℓp_blockSeqFun_of_bound`, `exists_max_norm_coord_of_ne_zero`, and
  `exists_ceil_decay_of_block_decay`.
- **Tail recurrence solutions**: `tridiagToeplitzOp_sub_smul_geom_tail_eq_zero` and
  `tridiagToeplitzOp_sub_smul_jordan_tail_eq_zero`.
- **Confluent rank-1 Jordan chain**: `exists_jordanVector_of_doubleRoot_finrank_one`, proved via
  the exact polynomial-adjugate derivative identity on `P(z) = A_{-1} + z(A₀ - μI) + z² A₁`.
- **Span of tail solutions & arbitrary `(0, 0)` boundary perturbations**:
  `exists_two_linIndep_tail_solutions` and `exists_eigenvector_of_tail_span`.
- **Theorem 2.7 & Remark 2.9**: `thm_exponential_decay_k_operators`,
  `thm_exponential_decay_k_operators_of_eigenvalueLoops`,
  `thm_exponential_decay_k_operators_of_eigenvalueBranches`, `adjoint_tridiagToeplitzOp`,
  `adjoint_perturbedTridiagToeplitzOp`, and `remark_positive_winding_adjoint_eigenvector`.

## Source correspondence

Corresponds to `spectrum_tridiag.tex` (`arXiv:2401.12626v1`,
Section 2.4):
- `\label{thm: exponential_decay_k_operators}`, `\label{eq: bound on eigenvector}`:
  `thm_exponential_decay_k_operators`, `thm_exponential_decay_k_operators_of_eigenvalueLoops`,
  `thm_exponential_decay_k_operators_of_eigenvalueBranches`.
- `\label{eq: condition}`: `exists_jordanVector_of_doubleRoot_finrank_one`.
- Remark 2.9: `remark_positive_winding_adjoint_eigenvector`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2401_12626

/-! ### 1. Block-Indexed `ℓ²` Sequences and Exponential Decay Bounds -/

private lemma mul_add_div_eq {k q s : ℕ} (hs : s < k) : (q * k + s) / k = q := by
  rw [mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt hs), Nat.div_eq_of_lt hs, add_zero]

private lemma mul_add_mod_eq {k q s : ℕ} (hs : s < k) : (q * k + s) % k = s := by
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]

/-- Flatten a `k`-block sequence `U : ℕ → Fin k → ℂ` via `u (m * k + r.1) = U m r`. -/
def blockSeqFun {k : ℕ} (hk : 0 < k) (U : ℕ → Fin k → ℂ) (n : ℕ) : ℂ :=
  U (n / k) ⟨n % k, Nat.mod_lt n hk⟩

/-- Definitional expansion of `blockSeqFun`. -/
theorem blockSeqFun_def {k : ℕ} (hk : 0 < k) (U : ℕ → Fin k → ℂ) :
    blockSeqFun hk U = fun n ↦ U (n / k) ⟨n % k, Nat.mod_lt n hk⟩ := (rfl)

@[simp] theorem blockSeqFun_apply {k : ℕ} (hk : 0 < k) (U : ℕ → Fin k → ℂ) (n : ℕ) :
    blockSeqFun hk U n = U (n / k) ⟨n % k, Nat.mod_lt n hk⟩ := (rfl)

theorem blockSeqFun_block {k : ℕ} (hk : 0 < k) (U : ℕ → Fin k → ℂ) (m : ℕ) (r : Fin k) :
    blockSeqFun hk U (m * k + r.1) = U m r := by
  have hdiv : (m * k + r.1) / k = m := mul_add_div_eq r.2
  have hmod : (m * k + r.1) % k = r.1 := mul_add_mod_eq r.2
  simp only [blockSeqFun_apply, hdiv]
  congr 1
  exact Fin.ext hmod

/-- Any block sequence with `‖U m r‖ ≤ C₀ * (m + 1) * ρ ^ m` (`0 ≤ ρ < 1`) lies in `ℓ²(ℕ, ℂ)`. -/
theorem memℓp_blockSeqFun_of_bound {k : ℕ} (hk : 0 < k) (U : ℕ → Fin k → ℂ) {C₀ ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hbound : ∀ (m : ℕ) (r : Fin k), ‖U m r‖ ≤ C₀ * ((m + 1 : ℕ) : ℝ) * ρ ^ m) :
    Memℓp (blockSeqFun hk U) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hρ2 : ‖ρ ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg ρ), sq_lt_one_iff_abs_lt_one, abs_of_nonneg hρ₀]; exact hρ₁
  have hs0 := summable_pow_mul_geometric_of_norm_lt_one 0 hρ2
  have hs1 := summable_pow_mul_geometric_of_norm_lt_one 1 hρ2
  have hs2 := summable_pow_mul_geometric_of_norm_lt_one 2 hρ2
  have hbase : Summable fun m : ℕ ↦ C₀ ^ 2 * ((m : ℝ) + 1) ^ 2 * (ρ ^ 2) ^ m := by
    have hsum : Summable fun m : ℕ ↦
        (m : ℝ) ^ 2 * (ρ ^ 2) ^ m + 2 * ((m : ℝ) ^ 1 * (ρ ^ 2) ^ m) +
          (m : ℝ) ^ 0 * (ρ ^ 2) ^ m :=
      (hs2.add (hs1.mul_left 2)).add hs0
    refine (hsum.mul_left (C₀ ^ 2)).congr fun m ↦ ?_; ring
  let e : (Σ _ : Fin k, ℕ) ≃ ℕ :=
    { toFun := fun p ↦ p.2 * k + p.1.1
      invFun := fun n ↦ ⟨⟨n % k, Nat.mod_lt n hk⟩, n / k⟩
      left_inv := fun ⟨r, m⟩ ↦ Sigma.ext (Fin.ext (mul_add_mod_eq r.2))
        (by simp [mul_add_div_eq r.2])
      right_inv := fun n ↦ by simpa [mul_comm] using Nat.div_add_mod n k }
  have hmaj : Summable fun n : ℕ ↦ (C₀ ^ 2 * ((n / k + 1 : ℕ) : ℝ) ^ 2) * (ρ ^ 2) ^ (n / k) := by
    refine (Equiv.summable_iff e).mp ?_
    dsimp only [Function.comp_def]
    rw [summable_sigma_of_nonneg fun _ ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_nonneg (sq_nonneg _) _)]
    refine ⟨fun r ↦ hbase.congr fun m ↦ ?_, ⟨_, hasSum_fintype _⟩⟩
    change C₀ ^ 2 * ((m : ℝ) + 1) ^ 2 * (ρ ^ 2) ^ m =
      C₀ ^ 2 * ((m * k + r.1) / k + 1 : ℕ) ^ 2 * (ρ ^ 2) ^ ((m * k + r.1) / k)
    rw [mul_add_div_eq r.2]
    push_cast; ring
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hmaj
  have hb := hbound (n / k) ⟨n % k, Nat.mod_lt n hk⟩
  rw [blockSeqFun_apply]
  have hsq : ‖U (n / k) ⟨n % k, Nat.mod_lt n hk⟩‖ ^ 2 ≤
      (C₀ * ((n / k + 1 : ℕ) : ℝ) * ρ ^ (n / k)) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (U (n / k) ⟨n % k, Nat.mod_lt n hk⟩)]) hb
  refine hsq.trans_eq ?_
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm (n / k) 2, pow_mul]

/-- Bundle a bounded block sequence `U` with its `Memℓp` proof as an element of `ℓ²(ℕ, ℂ)`. -/
def blockSeqLp {k : ℕ} (hk : 0 < k) (U : ℕ → Fin k → ℂ) (hmem : Memℓp (blockSeqFun hk U) 2) :
    lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨blockSeqFun hk U, hmem⟩

/-- Definitional expansion of `blockSeqLp`. -/
theorem blockSeqLp_def {k : ℕ} (hk : 0 < k) (U : ℕ → Fin k → ℂ)
    (hmem : Memℓp (blockSeqFun hk U) 2) :
    (blockSeqLp hk U hmem : ℕ → ℂ) = blockSeqFun hk U := (rfl)

@[simp] theorem blockSeqLp_apply {k : ℕ} (hk : 0 < k) (U : ℕ → Fin k → ℂ)
    (hmem : Memℓp (blockSeqFun hk U) 2) (n : ℕ) :
    blockSeqLp hk U hmem n = U (n / k) ⟨n % k, Nat.mod_lt n hk⟩ := (rfl)

theorem blockSeqLp_block {k : ℕ} (hk : 0 < k) (U : ℕ → Fin k → ℂ)
    (hmem : Memℓp (blockSeqFun hk U) 2) (m : ℕ) (r : Fin k) :
    blockSeqLp hk U hmem (m * k + r.1) = U m r :=
  blockSeqFun_block hk U m r

/-- Every nonzero `x : lp (fun _ : ℕ ↦ ℂ) 2` attains its maximum coordinate norm at some `i₀`. -/
theorem exists_max_norm_coord_of_ne_zero {x : lp (fun _ : ℕ ↦ ℂ) 2} (hx : x ≠ 0) :
    ∃ i₀ : ℕ, (∀ i : ℕ, ‖x i‖ ≤ ‖x i₀‖) ∧ 0 < ‖x i₀‖ := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, x j₀ ≠ 0 := by
    by_contra h; push Not at h; exact hx (lp.ext (funext h))
  have hr : 0 < ‖x j₀‖ := norm_pos_iff.mpr hj₀
  have hsum : Summable fun i : ℕ ↦ ‖x i‖ ^ (2 : ℝ) := by
    simpa [ENNReal.toReal_ofNat] using (memℓp_gen_iff (by norm_num)).mp (lp.memℓp x)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds (sq_pos_of_pos hr)))
  let M : ℕ := max N (j₀ + 1)
  have hmem : j₀ ∈ Finset.range M :=
    Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self j₀) (le_max_right N (j₀ + 1)))
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image (Finset.range M) (fun i ↦ ‖x i‖) ⟨j₀, hmem⟩
  refine ⟨i₀, fun i ↦ ?_, hr.trans_le (hi₀_max j₀ hmem)⟩
  by_cases hi : i < M
  · exact hi₀_max i (Finset.mem_range.mpr hi)
  · have hsq : ‖x i‖ ^ 2 < ‖x j₀‖ ^ 2 := by
      simpa [Real.rpow_two] using hN i ((le_max_left N (j₀ + 1)).trans (not_lt.mp hi))
    have hlt : ‖x i‖ < ‖x j₀‖ := by nlinarith [norm_nonneg (x i), hr]
    exact hlt.le.trans (hi₀_max j₀ hmem)

/-- Convert a `0`-indexed block decay bound into the `1`-indexed ceiling bound `(2.14)`. -/
theorem exists_ceil_decay_of_block_decay {k : ℕ} (hk : 0 < k)
    {x : lp (fun _ : ℕ ↦ ℂ) 2} {ρ C : ℝ} {i₀ : ℕ}
    (hmax : ∀ i : ℕ, ‖x i‖ ≤ ‖x i₀‖)
    (hdecay : ∀ j : ℕ, ‖x j‖ / ‖x i₀‖ ≤ C * ((j / k + 1 : ℕ) : ℝ) * ρ ^ (j / k)) :
    (⨆ i : ℕ, ‖x i‖) = ‖x i₀‖ ∧
      ∀ j : ℕ, 1 ≤ j →
        ‖x (j - 1)‖ / (⨆ i : ℕ, ‖x i‖) ≤
          C * ((Nat.ceil ((j : ℝ) / (k : ℝ)) : ℕ) : ℝ) *
            ρ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1) := by
  have hbdd : BddAbove (Set.range fun i : ℕ ↦ ‖x i‖) := ⟨‖x i₀‖, by rintro _ ⟨i, rfl⟩; exact hmax i⟩
  have hsup : (⨆ i : ℕ, ‖x i‖) = ‖x i₀‖ := le_antisymm (ciSup_le hmax) (le_ciSup hbdd i₀)
  refine ⟨hsup, fun j hj ↦ ?_⟩
  have hceil : Nat.ceil ((j : ℝ) / (k : ℝ)) = (j - 1) / k + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _)]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hdivmod : ((j - 1) / k) * k + (j - 1) % k = j - 1 := by
      simpa [mul_comm] using Nat.div_add_mod (j - 1) k
    have hmod_lt : (j - 1) % k < k := Nat.mod_lt (j - 1) hk
    have h1 : (((j - 1) / k : ℕ) : ℝ) * (k : ℝ) < (j : ℝ) := by
      have : ((j - 1) / k) * k < j := by omega
      exact_mod_cast this
    have h2 : (j : ℝ) ≤ (((j - 1) / k + 1 : ℕ) : ℝ) * (k : ℝ) := by
      have : j ≤ ((j - 1) / k + 1) * k := by rw [Nat.add_mul, one_mul]; omega
      exact_mod_cast this
    exact ⟨(lt_div_iff₀ hk_pos).mpr h1, (div_le_iff₀ hk_pos).mpr h2⟩
  rw [hsup, hceil, Nat.add_sub_cancel]
  exact hdecay (j - 1)

/-! ### 2. Tail Recurrence Verification on `ℓ²(ℕ, ℂ)` -/

private lemma sum_blockAMinus1_mul' {k : ℕ} (hk : 0 < k) (b : Fin k → ℂ) (r : Fin k)
    (v : Fin k → ℂ) :
    (blockAMinus1 hk b *ᵥ v) r =
      if r.1 = k - 1 then b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * v ⟨0, hk⟩ else 0 := by
  change ∑ j : Fin k, blockAMinus1 hk b r j * v j = _
  rw [Finset.sum_eq_single ⟨0, hk⟩]
  · simp [blockAMinus1_apply]
  · intro j _ hj; have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h); simp [blockAMinus1_apply, hj0]
  · simp

private lemma sum_blockAPlus1_mul' {k : ℕ} (hk : 0 < k) (c : Fin k → ℂ) (r : Fin k)
    (v : Fin k → ℂ) :
    (blockAPlus1 hk c *ᵥ v) r =
      if r.1 = 0 then c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ *
        v ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
      else 0 := by
  change ∑ j : Fin k, blockAPlus1 hk c r j * v j = _
  rw [Finset.sum_eq_single ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩]
  · simp [blockAPlus1_apply]
  · intro j _ hj; have hjk : j.1 ≠ k - 1 := fun h ↦ hj (Fin.ext h); simp [blockAPlus1_apply, hjk]
  · simp

private lemma sum_blockA0_sub_mul {k : ℕ} (a b c : Fin k → ℂ) (μ : ℂ) (r : Fin k)
    (v : Fin k → ℂ) :
    ((blockA0 a b c - μ • 1) *ᵥ v) r =
      (if _ : 0 < r.1 then
        c ⟨r.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩ *
          v ⟨r.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩
      else 0) +
        (a r - μ) * v r +
        (if h : r.1 + 1 < k then b r * v ⟨r.1 + 1, h⟩ else 0) := by
  rw [← blockA0_sub_const]
  have hterm : ∀ j : Fin k, blockA0 (fun i ↦ a i - μ) b c r j * v j =
      (if j = r then (a r - μ) * v r else 0) +
      (if j.1 = r.1 + 1 then b r * v j else 0) +
      (if j.1 + 1 = r.1 then c j * v j else 0) := fun j ↦ by
    rw [blockA0_apply]
    by_cases hijr : j = r
    · subst hijr; simp
    · have hne : r.1 ≠ j.1 := fun h ↦ hijr (Fin.ext h.symm)
      simp only [hijr, ite_false, hne]
      split_ifs <;> first | omega | ring
  change ∑ j : Fin k, blockA0 (fun i ↦ a i - μ) b c r j * v j = _
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hs1 : (∑ j : Fin k, if j.1 = r.1 + 1 then b r * v j else 0) =
      if h : r.1 + 1 < k then b r * v ⟨r.1 + 1, h⟩ else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨r.1 + 1, h⟩]
      · simp
      · intro j _ hj; simp [show j.1 ≠ r.1 + 1 from fun heq ↦ hj (Fin.ext heq)]
      · simp
    · exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 ≠ r.1 + 1 by omega]
  have hs2 : (∑ j : Fin k, if j.1 + 1 = r.1 then c j * v j else 0) =
      if _ : 0 < r.1 then
        c ⟨r.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩ *
          v ⟨r.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩
      else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨r.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩]
      · simp [Nat.sub_add_cancel h]
      · intro j _ hj
        simp [show j.1 + 1 ≠ r.1 from fun heq ↦ hj (Fin.ext (by dsimp only; omega))]
      · simp
    · exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 + 1 ≠ r.1 by omega]
  rw [hs1, hs2]; ring

private lemma tridiagToeplitzOp_sub_smul_blockSeqLp_apply_succ {k : ℕ} (hk : 0 < k)
    (a b c : Fin k → ℂ) (μ : ℂ) (U : ℕ → Fin k → ℂ) (hmem : Memℓp (blockSeqFun hk U) 2)
    (n : ℕ) :
    let q := (n + 1) / k
    let r : Fin k := ⟨(n + 1) % k, Nat.mod_lt (n + 1) hk⟩
    ((tridiagToeplitzOp hk a b c - μ • 1) (blockSeqLp hk U hmem)) (n + 1) =
      (if q = 0 then 0 else (blockAPlus1 hk c *ᵥ U (q - 1)) r) +
        ((blockA0 a b c - μ • 1) *ᵥ U q) r +
        (blockAMinus1 hk b *ᵥ U (q + 1)) r := by
  intro q r
  change (tridiagToeplitzOp hk a b c (blockSeqLp hk U hmem)) (n + 1) -
      μ * blockSeqLp hk U hmem (n + 1) = _
  rw [tridiagToeplitzOp_apply_succ]
  have hdivmod : q * k + r.1 = n + 1 := by simpa [q, r, mul_comm] using Nat.div_add_mod (n + 1) k
  have h_curr : blockSeqLp hk U hmem (n + 1) = U q r := rfl
  have hblk (m : ℕ) (s : Fin k) : blockSeqLp hk U hmem (m * k + s.1) = U m s :=
    blockSeqLp_block hk U hmem m s
  have hc_prev : c ⟨n % k, Nat.mod_lt n hk⟩ * blockSeqLp hk U hmem n =
      (if q = 0 then 0 else (blockAPlus1 hk c *ᵥ U (q - 1)) r) +
        (if _ : 0 < r.1 then
          c ⟨r.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩ *
            U q ⟨r.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩
        else 0) := by
    rw [sum_blockAPlus1_mul']
    by_cases hr0 : r.1 = 0
    · have hqpos : q ≠ 0 := fun hq0 ↦ by rw [hq0, zero_mul, hr0] at hdivmod; omega
      have hidx : (q - 1) * k + (k - 1) = n := by
        have : (q - 1) * k + k = q * k := by
          calc (q - 1) * k + k = (q - 1 + 1) * k := by rw [Nat.add_mul, one_mul]
            _ = q * k := by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hqpos)]
        omega
      have hlt : k - 1 < k := Nat.sub_lt hk Nat.one_pos
      have hfin : (⟨n % k, Nat.mod_lt n hk⟩ : Fin k) = ⟨k - 1, hlt⟩ :=
        Fin.ext (by simp [← hidx, mul_add_mod_eq hlt])
      rw [hfin, ← hidx, hblk (q - 1) ⟨k - 1, hlt⟩]
      simp [hqpos, hr0]
    · have hrpos : 0 < r.1 := Nat.pos_of_ne_zero hr0
      have hlt : r.1 - 1 < k := lt_of_le_of_lt (Nat.sub_le _ _) r.2
      have hidx : q * k + (r.1 - 1) = n := by omega
      have hfin : (⟨n % k, Nat.mod_lt n hk⟩ : Fin k) = ⟨r.1 - 1, hlt⟩ :=
        Fin.ext (by simp [← hidx, mul_add_mod_eq hlt])
      rw [hfin, ← hidx, hblk q ⟨r.1 - 1, hlt⟩]
      simp [hr0, hrpos]
  have hb_next : b r * blockSeqLp hk U hmem (n + 2) =
      (if h : r.1 + 1 < k then b r * U q ⟨r.1 + 1, h⟩ else 0) +
        (blockAMinus1 hk b *ᵥ U (q + 1)) r := by
    rw [sum_blockAMinus1_mul']
    by_cases hrk : r.1 + 1 < k
    · have hidx : q * k + (r.1 + 1) = n + 2 := by omega
      rw [← hidx, hblk q ⟨r.1 + 1, hrk⟩]
      simp [hrk, show r.1 ≠ k - 1 by omega]
    · have hidx : (q + 1) * k + (⟨0, hk⟩ : Fin k).1 = n + 2 := by
        dsimp only; rw [Nat.add_mul, one_mul, add_zero]; omega
      have hr_eq' : r = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.le_sub_one_of_lt r.isLt)
          (Nat.sub_le_of_le_add (not_lt.mp hrk)))
      rw [← hidx, hblk (q + 1) ⟨0, hk⟩, hr_eq']
      simp [show ¬ k - 1 + 1 < k by omega]
  have hr_eq : (⟨(n + 1) % k, Nat.mod_lt (n + 1) hk⟩ : Fin k) = r := rfl
  rw [hr_eq, h_curr, hc_prev, hb_next, sum_blockA0_sub_mul]; ring

/-- A geometric block sequence `U m = z⁻¹ ^ m • v` with `(f(z) - μ I) *ᵥ v = 0` solves
`((T(f) - μ I) u) (n + 1) = 0` for all `n : ℕ`. -/
theorem tridiagToeplitzOp_sub_smul_geom_tail_eq_zero {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    {μ z : ℂ} (hz : z ≠ 0) {v : Fin k → ℂ}
    (hv : (tridiagSymbol hk a b c z - μ • 1) *ᵥ v = 0)
    (hmem : Memℓp (blockSeqFun hk fun m ↦ z⁻¹ ^ m • v) 2) (n : ℕ) :
    ((tridiagToeplitzOp hk a b c - μ • 1)
      (blockSeqLp hk (fun m ↦ z⁻¹ ^ m • v) hmem)) (n + 1) = 0 := by
  rw [tridiagToeplitzOp_sub_smul_blockSeqLp_apply_succ]
  set q := (n + 1) / k
  set r : Fin k := ⟨(n + 1) % k, Nat.mod_lt (n + 1) hk⟩
  have hsym : ((z • blockAPlus1 hk c + (blockA0 a b c - μ • 1) +
      z⁻¹ • blockAMinus1 hk b) *ᵥ v) r = 0 := by
    have hmat : tridiagSymbol hk a b c z - μ • 1 =
        z • blockAPlus1 hk c + (blockA0 a b c - μ • 1) + z⁻¹ • blockAMinus1 hk b := by
      rw [tridiagSymbol_def]; abel
    rw [← hmat, hv, Pi.zero_apply]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    at hsym
  by_cases hq : q = 0
  · have hrpos : r.1 ≠ 0 := fun hr0 ↦ by
      have hdivmod : q * k + r.1 = n + 1 := by
        simpa [q, r, mul_comm] using Nat.div_add_mod (n + 1) k
      rw [hq, zero_mul, hr0] at hdivmod; omega
    have hA1 : (blockAPlus1 hk c *ᵥ v) r = 0 := by
      rw [sum_blockAPlus1_mul', ite_eq_right_iff.mpr fun h ↦ absurd h hrpos]
    simp only [hq, ↓reduceIte, zero_add, pow_zero, one_smul, pow_one, Matrix.mulVec_smul,
      Pi.smul_apply, smul_eq_mul]
    rw [hA1, mul_zero, zero_add] at hsym; exact hsym
  · have hqpos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq
    have hpow_prev : z⁻¹ ^ (q - 1) = z⁻¹ ^ q * z := by
      conv_rhs => rw [← Nat.sub_add_cancel hqpos, pow_succ, mul_assoc, inv_mul_cancel₀ hz, mul_one]
    simp only [hq, ↓reduceIte, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [hpow_prev, pow_succ]
    linear_combination z⁻¹ ^ q * hsym

/-- A Jordan-chain sequence `U m = z₁⁻¹ ^ m • v₂ + (m * z₁⁻¹ ^ (m - 1)) • v₁` satisfies
`((T(f) - μ I) u) (n + 1) = 0` for all `n : ℕ` when `(f(z₁) - μ I) *ᵥ v₁ = 0` and `(2.16)`
holds. -/
theorem tridiagToeplitzOp_sub_smul_jordan_tail_eq_zero {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    {μ z₁ : ℂ} (hz₁ : z₁ ≠ 0) {v₁ v₂ : Fin k → ℂ}
    (hv₁ : (tridiagSymbol hk a b c z₁ - μ • 1) *ᵥ v₁ = 0)
    (hv₂ : (blockAPlus1 hk c + z₁⁻¹ • (blockA0 a b c - μ • 1) +
        z₁⁻¹ ^ 2 • blockAMinus1 hk b) *ᵥ v₂ =
      -((blockA0 a b c - μ • 1) + (2 : ℂ) • z₁⁻¹ • blockAMinus1 hk b) *ᵥ v₁)
    (hmem : Memℓp (blockSeqFun hk fun m ↦
      z₁⁻¹ ^ m • v₂ + ((m : ℂ) * z₁⁻¹ ^ (m - 1)) • v₁) 2)
    (n : ℕ) :
    ((tridiagToeplitzOp hk a b c - μ • 1) (blockSeqLp hk
      (fun m ↦ z₁⁻¹ ^ m • v₂ + ((m : ℂ) * z₁⁻¹ ^ (m - 1)) • v₁) hmem)) (n + 1) = 0 := by
  rw [tridiagToeplitzOp_sub_smul_blockSeqLp_apply_succ]
  set q := (n + 1) / k
  set r : Fin k := ⟨(n + 1) % k, Nat.mod_lt (n + 1) hk⟩
  have h1 : ((z₁ • blockAPlus1 hk c + (blockA0 a b c - μ • 1) +
      z₁⁻¹ • blockAMinus1 hk b) *ᵥ v₁) r = 0 := by
    have hmat : tridiagSymbol hk a b c z₁ - μ • 1 =
        z₁ • blockAPlus1 hk c + (blockA0 a b c - μ • 1) + z₁⁻¹ • blockAMinus1 hk b := by
      rw [tridiagSymbol_def]; abel
    rw [← hmat, hv₁, Pi.zero_apply]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
  have h2 :
      ((blockAPlus1 hk c + z₁⁻¹ • (blockA0 a b c - μ • 1) +
          z₁⁻¹ ^ 2 • blockAMinus1 hk b) *ᵥ v₂) r +
        (((blockA0 a b c - μ • 1) + (2 : ℂ) • z₁⁻¹ • blockAMinus1 hk b) *ᵥ v₁) r = 0 := by
    have hmat : (blockAPlus1 hk c + z₁⁻¹ • (blockA0 a b c - μ • 1) +
        z₁⁻¹ ^ 2 • blockAMinus1 hk b) *ᵥ v₂ +
        ((blockA0 a b c - μ • 1) + (2 : ℂ) • z₁⁻¹ • blockAMinus1 hk b) *ᵥ v₁ = 0 := by
      rw [hv₂, Matrix.neg_mulVec, neg_add_cancel]
    exact congrFun hmat r
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
  by_cases hq : q = 0
  · have hrpos : r.1 ≠ 0 := fun hr0 ↦ by
      have hdivmod : q * k + r.1 = n + 1 := by
        simpa [q, r, mul_comm] using Nat.div_add_mod (n + 1) k
      rw [hq, zero_mul, hr0] at hdivmod; omega
    have hA1_v₁ : (blockAPlus1 hk c *ᵥ v₁) r = 0 := by
      rw [sum_blockAPlus1_mul', ite_eq_right_iff.mpr fun h ↦ absurd h hrpos]
    have hA1_v₂ : (blockAPlus1 hk c *ᵥ v₂) r = 0 := by
      rw [sum_blockAPlus1_mul', ite_eq_right_iff.mpr fun h ↦ absurd h hrpos]
    simp only [hq, ↓reduceIte, zero_add, pow_zero, one_smul, Nat.cast_zero, zero_mul, zero_smul,
      add_zero, pow_one, Nat.cast_one, Nat.sub_self, one_mul, Matrix.mulVec_add, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hA1_v₁, mul_zero, zero_add] at h1
    rw [hA1_v₂, zero_add] at h2
    linear_combination (norm := (field_simp [hz₁]; ring)) z₁ * h2 - z₁ * h1
  · have hqpos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq
    simp only [hq, ↓reduceIte, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have hq_prev : q = (q - 1) + 1 := (Nat.sub_add_cancel hqpos).symm
    have hq_succ : q + 1 = (q - 1) + 2 := by omega
    rw [hq_succ, hq_prev]
    cases hqm : q - 1 with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul, pow_zero, pow_one,
        Nat.sub_self]
      linear_combination h2
    | succ m =>
      have hm1 : ((m + 1 : ℕ) : ℂ) = (m : ℂ) + 1 := by push_cast; ring
      have hm2 : ((m + 1 + 1 : ℕ) : ℂ) = (m : ℂ) + 2 := by push_cast; ring
      have hm3 : ((m + 1 + 2 : ℕ) : ℂ) = (m : ℂ) + 3 := by push_cast; ring
      simp only [hm1, hm2, hm3, Nat.add_sub_cancel]
      have hp0 : z₁⁻¹ ^ (m + 1 + 2 - 1) = z₁⁻¹ ^ (m + 2) := rfl
      have hp1 : z₁⁻¹ ^ (m + 2) = z₁⁻¹ ^ (m + 1) * z₁⁻¹ := by rw [pow_succ]
      have hp2 : z₁⁻¹ ^ (m + 3) = z₁⁻¹ ^ (m + 1) * z₁⁻¹ ^ 2 := by
        rw [show m + 3 = (m + 1) + 2 by omega, pow_add]
      rw [hp0, hp1, hp2]
      linear_combination (norm := (simp only [inv_pow]; field_simp [hz₁]; ring))
        (z₁⁻¹ ^ (m + 1)) * h2 + ((m + 1 : ℂ) * z₁⁻¹ ^ (m + 1)) * h1

/-! ### 3. Confluent Rank-1 Jordan Vector and Linearly Independent Tail Solutions -/

/-- Exact algebraic construction of the Jordan-chain vector `v₂` satisfying `(2.16)` in the
confluent rank-1 case (`z₁ = z₂`, `finrank ker (f(z₁) - μ I) = 1`), proved by differentiating
`P.adjugate * P = P.det • 1` for `P(X) = A_{-1} + X(A₀ - μI) + X² A₁`. -/
theorem exists_jordanVector_of_doubleRoot_finrank_one {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    {μ z₁ : ℂ} (hz₁ : z₁ ≠ 0)
    (hfac : ∀ z : ℂ, z ≠ 0 →
      (tridiagSymbol hk a b c z - μ • 1).det =
        ((-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i) * z⁻¹ * (z - z₁) * (z - z₁))
    (hrank : Module.finrank ℂ (LinearMap.ker (tridiagSymbol hk a b c z₁ - μ • 1).mulVecLin) = 1)
    {v₁ : Fin k → ℂ} (hv₁_ne : v₁ ≠ 0)
    (hv₁ : (tridiagSymbol hk a b c z₁ - μ • 1) *ᵥ v₁ = 0) :
    ∃ v₂ : Fin k → ℂ,
      (blockAPlus1 hk c + z₁⁻¹ • (blockA0 a b c - μ • 1) +
          z₁⁻¹ ^ 2 • blockAMinus1 hk b) *ᵥ v₂ =
        -((blockA0 a b c - μ • 1) + (2 : ℂ) • z₁⁻¹ • blockAMinus1 hk b) *ᵥ v₁ := by
  classical
  let A_m1 := blockAMinus1 hk b
  let M₀ := blockA0 a b c - μ • 1
  let A_p1 := blockAPlus1 hk c
  let P : Matrix (Fin k) (Fin k) (Polynomial ℂ) := Matrix.of fun i j ↦
    Polynomial.C (A_m1 i j) + Polynomial.C (M₀ i j) * Polynomial.X +
      Polynomial.C (A_p1 i j) * Polynomial.X ^ 2
  have hP_eval (z : ℂ) : P.map (Polynomial.eval z) = A_m1 + z • M₀ + z ^ 2 • A_p1 := by
    ext i j; simp [P]; ring
  have hP_eq (z : ℂ) (hz : z ≠ 0) :
      P.map (Polynomial.eval z) = z • (tridiagSymbol hk a b c z - μ • 1) := by
    rw [hP_eval z]; ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      tridiagSymbol_def, A_m1, M₀, A_p1]
    field_simp [hz]; ring
  let A : ℂ := (-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i
  let D_poly : Polynomial ℂ :=
    Polynomial.C A * Polynomial.X ^ (k - 1) * (Polynomial.X - Polynomial.C z₁) ^ 2
  have hP_det : P.det = D_poly := by
    by_contra hne
    let R := P.det - D_poly
    have hR_ne : R ≠ 0 := sub_ne_zero.mpr hne
    let S := Finset.image (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)) (Finset.range (R.roots.card + 1))
    have hS_sub : S ⊆ R.roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨n, _, rfl⟩
      have hne0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot,
        Polynomial.eval_sub, sub_eq_zero]
      change (Polynomial.evalRingHom ((n + 1 : ℕ) : ℂ)) P.det = D_poly.eval _
      rw [RingHom.map_det]
      change (P.map (Polynomial.eval ((n + 1 : ℕ) : ℂ))).det = D_poly.eval _
      rw [hP_eq _ hne0, Matrix.det_smul, Fintype.card_fin, hfac _ hne0]
      simp only [D_poly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_sub]
      have hzk : ((n + 1 : ℕ) : ℂ) ^ k * ((n + 1 : ℕ) : ℂ)⁻¹ = ((n + 1 : ℕ) : ℂ) ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_assoc, mul_inv_cancel₀ hne0, mul_one]
      calc ((n + 1 : ℕ) : ℂ) ^ k * (A * ((n + 1 : ℕ) : ℂ)⁻¹ *
              (((n + 1 : ℕ) : ℂ) - z₁) * (((n + 1 : ℕ) : ℂ) - z₁))
          = A * (((n + 1 : ℕ) : ℂ) ^ k * ((n + 1 : ℕ) : ℂ)⁻¹) *
              (((n + 1 : ℕ) : ℂ) - z₁) ^ 2 := by ring
        _ = A * ((n + 1 : ℕ) : ℂ) ^ (k - 1) * (((n + 1 : ℕ) : ℂ) - z₁) ^ 2 := by rw [hzk]
    have hS_card : S.card = R.roots.card + 1 := by
      rw [Finset.card_image_of_injective _ (fun m n h ↦ Nat.succ_inj.mp (Nat.cast_injective h)),
        Finset.card_range]
    have hle := (Finset.card_le_card hS_sub).trans (Multiset.toFinset_card_le R.roots)
    omega
  have hd_det : P.det.derivative.eval z₁ = 0 := by
    rw [hP_det]; simp [D_poly, Polynomial.derivative_mul, Polynomial.derivative_pow]
  let B : Matrix (Fin k) (Fin k) ℂ := P.map (Polynomial.eval z₁)
  let B' : Matrix (Fin k) (Fin k) ℂ := P.map (fun p ↦ p.derivative.eval z₁)
  let Q_adj : Matrix (Fin k) (Fin k) ℂ := P.adjugate.map (fun p ↦ p.derivative.eval z₁)
  have hB_eq : B = z₁ • (tridiagSymbol hk a b c z₁ - μ • 1) := hP_eq z₁ hz₁
  have hB_adj : P.adjugate.map (Polynomial.eval z₁) = B.adjugate :=
    (Polynomial.evalRingHom z₁).map_adjugate P
  have hdiff (i j : Fin k) :
      ∑ l : Fin k, (Q_adj i l * B l j + B.adjugate i l * B' l j) = 0 := by
    have h0 : ∑ l : Fin k, P.adjugate i l * P l j = if i = j then P.det else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun (Matrix.adjugate_mul P) i) j
    have hsum_eq : ∑ l : Fin k, (Q_adj i l * B l j + B.adjugate i l * B' l j) =
        (Polynomial.evalRingHom z₁) (∑ l : Fin k, P.adjugate i l * P l j).derivative := by
      rw [Polynomial.derivative_sum, map_sum]
      simp only [Polynomial.derivative_mul, map_add, map_mul, Polynomial.coe_evalRingHom]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have he1 : (P.adjugate i l).eval z₁ = B.adjugate i l := by rw [← hB_adj]; rfl
      rw [he1]; rfl
    rw [hsum_eq, h0]
    split_ifs <;> simp [hd_det]
  have hBv₁ : B *ᵥ v₁ = 0 := by rw [hB_eq, Matrix.smul_mulVec, hv₁, smul_zero]
  have hBadj_v : B.adjugate *ᵥ (B' *ᵥ v₁) = 0 := by
    ext i; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsum : ∑ j : Fin k, (∑ l : Fin k, (Q_adj i l * B l j + B.adjugate i l * B' l j)) *
        v₁ j = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hdiff i j, zero_mul]
    have hswap : (∑ j : Fin k, (∑ l : Fin k, (Q_adj i l * B l j + B.adjugate i l * B' l j)) *
          v₁ j) =
        ∑ l : Fin k, Q_adj i l * (B *ᵥ v₁) l + ∑ l : Fin k, B.adjugate i l * (B' *ᵥ v₁) l := by
      simp_rw [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun j l ↦ B.adjugate i l * B' l j * v₁ j)]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hswap, hBv₁] at hsum
    simpa [Matrix.mulVec, dotProduct] using hsum
  have hB_ker : LinearMap.ker B.mulVecLin =
      LinearMap.ker (tridiagSymbol hk a b c z₁ - μ • 1).mulVecLin := by
    ext u; simp [LinearMap.mem_ker, hB_eq, hz₁]
  have hB_rank : Module.finrank ℂ (LinearMap.ker B.mulVecLin) = 1 := hB_ker ▸ hrank
  have hB_span : Submodule.span ℂ {v₁} = LinearMap.ker B.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hBv₁))
      (by rw [finrank_span_singleton hv₁_ne, hB_rank])
  have hB_det : B.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v₁, hv₁_ne, hBv₁⟩
  have hrange_le : LinearMap.range B.mulVecLin ≤ LinearMap.ker B.adjugate.mulVecLin := by
    rintro _ ⟨u, rfl⟩
    change B.adjugate *ᵥ (B *ᵥ u) = 0
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hB_det, zero_smul, Matrix.zero_mulVec]
  have hrange_rank : Module.finrank ℂ (LinearMap.range B.mulVecLin) = k - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_fin_fun, hB_rank] at hrn; omega
  have hnot_top : LinearMap.range B.mulVecLin ≠ ⊤ := fun htop ↦ by
    have hfr : Module.finrank ℂ (LinearMap.range B.mulVecLin) =
        Module.finrank ℂ (⊤ : Submodule ℂ (Fin k → ℂ)) := by rw [htop]
    rw [hrange_rank, finrank_top, Module.finrank_fin_fun] at hfr; omega
  obtain ⟨w, hw⟩ : ∃ w : Fin k → ℂ, w ∉ LinearMap.range B.mulVecLin := by
    by_contra h; push Not at h; exact hnot_top (Submodule.eq_top_iff'.mpr h)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, v₁ i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hv₁_ne (funext h)
  have hM_det : (B.updateCol i₀ w).det ≠ 0 := fun hd ↦ by
    obtain ⟨u, hu_ne, hu_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have hsplit : (B.updateCol i₀ w) *ᵥ u = B *ᵥ (Function.update u i₀ 0) + u i₀ • w := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.updateCol_apply]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ B r j * Function.update u i₀ 0 j)
          (Finset.mem_univ i₀)]
      simp only [↓reduceIte, Function.update_self, mul_zero, zero_add]
      rw [add_comm (w r * u i₀)]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ ?_) (mul_comm _ _)
      have hj' := Finset.ne_of_mem_erase hj; simp [hj']
    rw [hsplit] at hu_mul
    have hw_mem : u i₀ • w ∈ LinearMap.range B.mulVecLin :=
      ⟨-(Function.update u i₀ 0), by
        change B *ᵥ (-Function.update u i₀ 0) = u i₀ • w
        rw [Matrix.mulVec_neg]; exact (eq_neg_of_add_eq_zero_right hu_mul).symm⟩
    have hui0 : u i₀ = 0 := by
      by_contra hne0
      exact hw (by simpa [hne0] using (LinearMap.range B.mulVecLin).smul_mem (u i₀)⁻¹ hw_mem)
    have hu_ker : u ∈ LinearMap.ker B.mulVecLin := by
      change B *ᵥ u = 0
      rwa [show Function.update u i₀ 0 = u by ext j; by_cases hj : j = i₀ <;> simp [hj, hui0],
        hui0, zero_smul, add_zero] at hu_mul
    rw [← hB_span, Submodule.mem_span_singleton] at hu_ker
    obtain ⟨c, rfl⟩ := hu_ker
    have hc0 : c = 0 := (mul_eq_zero.mp (by simpa using hui0)).resolve_right hi₀
    exact hu_ne (by simp [hc0])
  have hadj_ne : B.adjugate *ᵥ w ≠ 0 := fun h0 ↦ hM_det (by
    have hcramer := congrFun (Matrix.cramer_eq_adjugate_mulVec B w) i₀
    rw [Matrix.cramer_apply] at hcramer; rw [hcramer, h0, Pi.zero_apply])
  have hadj_range_pos : 0 < Module.finrank ℂ (LinearMap.range B.adjugate.mulVecLin) :=
    Module.finrank_pos_iff.mpr ⟨⟨B.adjugate *ᵥ w, ⟨w, rfl⟩⟩, ⟨0, Subtype.coe_ne_coe.mp hadj_ne⟩⟩
  have hadj_ker_le : Module.finrank ℂ (LinearMap.ker B.adjugate.mulVecLin) ≤ k - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.adjugate.mulVecLin
    rw [Module.finrank_fin_fun] at hrn; omega
  have hrange_eq_ker : LinearMap.range B.mulVecLin = LinearMap.ker B.adjugate.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hrange_le
      (le_antisymm (Submodule.finrank_mono hrange_le) (hrange_rank ▸ hadj_ker_le))
  obtain ⟨vtilde, hvtilde⟩ : B' *ᵥ v₁ ∈ LinearMap.range B.mulVecLin := by
    rw [hrange_eq_ker]; exact hBadj_v
  refine ⟨z₁ ^ 2 • vtilde, ?_⟩
  have hB'_eq : B' = M₀ + (2 * z₁) • A_p1 := by
    ext i j
    simp only [B', P, Matrix.map_apply, Matrix.of_apply, Polynomial.derivative_add,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X, mul_one, Polynomial.derivative_X_pow, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hz₁Ap1 : z₁ • (A_p1 *ᵥ v₁) = -(M₀ *ᵥ v₁ + z₁⁻¹ • (A_m1 *ᵥ v₁)) := by
    have hmat : tridiagSymbol hk a b c z₁ - μ • 1 = z₁ • A_p1 + M₀ + z₁⁻¹ • A_m1 := by
      dsimp only [A_p1, M₀, A_m1]; rw [tridiagSymbol_def]; abel
    have hv1' : z₁ • (A_p1 *ᵥ v₁) + M₀ *ᵥ v₁ + z₁⁻¹ • (A_m1 *ᵥ v₁) = 0 := by
      simpa [hmat, Matrix.add_mulVec, Matrix.smul_mulVec] using hv₁
    exact eq_neg_of_add_eq_zero_left (by linear_combination hv1')
  have hB'v_eq : B' *ᵥ v₁ = -(M₀ + (2 : ℂ) • z₁⁻¹ • A_m1) *ᵥ v₁ := by
    rw [hB'_eq, Matrix.add_mulVec, Matrix.smul_mulVec,
      show (2 * z₁) • (A_p1 *ᵥ v₁) = (2 : ℂ) • (z₁ • (A_p1 *ᵥ v₁)) by rw [smul_smul], hz₁Ap1]
    ext r; simp only [Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hB_def : B = A_m1 + z₁ • M₀ + z₁ ^ 2 • A_p1 := hP_eval z₁
  have hlhs : (A_p1 + z₁⁻¹ • M₀ + z₁⁻¹ ^ 2 • A_m1) *ᵥ (z₁ ^ 2 • vtilde) = B *ᵥ vtilde := by
    rw [hB_def, Matrix.mulVec_smul]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec]
    ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hz₁]; ring
  rw [hlhs]
  exact (show B.mulVecLin vtilde = B' *ᵥ v₁ from hvtilde).trans hB'v_eq

private lemma exists_two_linIndep_of_finrank_ge_two {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (K : Submodule ℂ V) (hK : 2 ≤ Module.finrank ℂ K) :
    ∃ v₁ v₂ : V, v₁ ∈ K ∧ v₂ ∈ K ∧ LinearIndependent ℂ ![v₁, v₂] := by
  have : Nontrivial K := (Module.finrank_pos_iff (R := ℂ) (M := K)).mp (by omega)
  obtain ⟨⟨v₁, hv₁_mem⟩, hv₁_ne⟩ := exists_ne (0 : K)
  have hv₁_ne' : v₁ ≠ 0 := fun h ↦ hv₁_ne (Subtype.ext h)
  obtain ⟨v₂, hv₂_mem, hv₂_not⟩ : ∃ v₂ ∈ K, v₂ ∉ Submodule.span ℂ {v₁} := by
    by_contra h; push Not at h
    have hfr := (Submodule.finrank_mono (h : K ≤ _)).trans (by rw [finrank_span_singleton hv₁_ne'])
    omega
  refine ⟨v₁, v₂, hv₁_mem, hv₂_mem, Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_⟩
  rw [Fin.sum_univ_two] at hg
  change g 0 • v₁ + g 1 • v₂ = 0 at hg
  have hg1 : g 1 = 0 := by
    by_contra hne; apply hv₂_not; rw [Submodule.mem_span_singleton]
    refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
    have h1 : g 1 • v₂ = -(g 0 • v₁) := eq_neg_of_add_eq_zero_right hg
    calc (-(g 1)⁻¹ * g 0) • v₁ = (g 1)⁻¹ • (-(g 0 • v₁)) := by rw [← neg_smul, smul_smul]; simp
      _ = (g 1)⁻¹ • (g 1 • v₂) := by rw [h1]
      _ = v₂ := inv_smul_smul₀ hne v₂
  have hg0 : g 0 = 0 := by
    rw [hg1, zero_smul, add_zero] at hg
    exact (smul_eq_zero.mp hg).resolve_right hv₁_ne'
  fin_cases i <;> assumption

private lemma geom_block_bound {k : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) {z : ℂ} (hzr : ‖z⁻¹‖ ≤ ρ)
    (v : Fin k → ℂ) {C₀ : ℝ} (hCv : ∀ r : Fin k, ‖v r‖ ≤ C₀) (m : ℕ) (r : Fin k) :
    ‖(z⁻¹ ^ m • v) r‖ ≤ C₀ * ((m + 1 : ℕ) : ℝ) * ρ ^ m := by
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow]
  have hC0 : 0 ≤ C₀ := (norm_nonneg (v r)).trans (hCv r)
  have hm : 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  calc ‖z⁻¹‖ ^ m * ‖v r‖ = ‖v r‖ * ‖z⁻¹‖ ^ m := mul_comm _ _
    _ ≤ C₀ * ρ ^ m := mul_le_mul (hCv r) (pow_le_pow_left₀ (norm_nonneg _) hzr m)
        (pow_nonneg (norm_nonneg _) _) hC0
    _ ≤ C₀ * ((m + 1 : ℕ) : ℝ) * ρ ^ m := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (pow_nonneg hρ₀ _) hm) hC0

/-- For `μ ∈ omegaUpper hk a b c 1` (`∏ b ≠ 0`, `∏ c ≠ 0`), constructs two linearly independent
exponentially decaying tail solutions `u₁, u₂ : ℓ²(ℕ, ℂ)` solving `((T(f) - μ I) u_j) (n + 1) = 0`
for all `n : ℕ`. -/
theorem exists_two_linIndep_tail_solutions {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (hb : ∏ i : Fin k, b i ≠ 0) (hc : ∏ i : Fin k, c i ≠ 0) {μ : ℂ}
    (hμ : μ ∈ omegaUpper hk a b c 1) :
    ∃ (u₁ u₂ : lp (fun _ : ℕ ↦ ℂ) 2) (ρ C₀ : ℝ),
      0 < ρ ∧ ρ < 1 ∧ 0 < C₀ ∧
      LinearIndependent ℂ ![u₁, u₂] ∧
      (∀ n : ℕ, ((tridiagToeplitzOp hk a b c - μ • 1) u₁) (n + 1) = 0) ∧
      (∀ n : ℕ, ((tridiagToeplitzOp hk a b c - μ • 1) u₂) (n + 1) = 0) ∧
      (∀ j : ℕ, ‖u₁ j‖ ≤ C₀ * ((j / k + 1 : ℕ) : ℝ) * ρ ^ (j / k)) ∧
      (∀ j : ℕ, ‖u₂ j‖ ≤ C₀ * ((j / k + 1 : ℕ) : ℝ) * ρ ^ (j / k)) := by
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨z₁, z₂, hz₁, hz₂, hz₁_gt, hz₂_gt, hfac⟩ :=
    exists_roots_norm_gt_of_mem_omegaUpper hk a b c one_pos hb hc hμ
  let ρ : ℝ := max ‖z₁‖⁻¹ ‖z₂‖⁻¹
  have hρ₀ : 0 < ρ := lt_max_of_lt_left (inv_pos.mpr (by linarith))
  have hρ₁ : ρ < 1 := max_lt ((inv_lt_one₀ (by linarith)).mpr hz₁_gt)
    ((inv_lt_one₀ (by linarith)).mpr hz₂_gt)
  have hdet₁ : (tridiagSymbol hk a b c z₁ - μ • 1).det = 0 := by
    rw [hfac z₁ hz₁, sub_self, mul_zero, zero_mul]
  have hdet₂ : (tridiagSymbol hk a b c z₂ - μ • 1).det = 0 := by
    rw [hfac z₂ hz₂, sub_self, mul_zero]
  have hz₁_le : ‖z₁⁻¹‖ ≤ ρ := by rw [norm_inv]; exact le_max_left _ _
  have hz₂_le : ‖z₂⁻¹‖ ≤ ρ := by rw [norm_inv]; exact le_max_right _ _
  let supN (v : Fin k → ℂ) : ℝ := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun r ↦ ‖v r‖)
  have hsupN (v : Fin k → ℂ) (r : Fin k) : ‖v r‖ ≤ supN v :=
    Finset.le_sup' (fun r ↦ ‖v r‖) (Finset.mem_univ r)
  by_cases hzz : z₁ = z₂
  · subst hzz
    let K := LinearMap.ker (tridiagSymbol hk a b c z₁ - μ • 1).mulVecLin
    obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet₁
    have hK_pos : 0 < Module.finrank ℂ K :=
      Module.finrank_pos_iff.mpr ⟨⟨v₀, hv₀_ker⟩, ⟨0, Subtype.coe_ne_coe.mp hv₀_ne⟩⟩
    by_cases hrank : Module.finrank ℂ K = 1
    · obtain ⟨v₂, hv₂⟩ := exists_jordanVector_of_doubleRoot_finrank_one hk a b c hz₁
        (by simpa using hfac) hrank hv₀_ne hv₀_ker
      let U₁ : ℕ → Fin k → ℂ := fun m ↦ z₁⁻¹ ^ m • v₀
      let U₂ : ℕ → Fin k → ℂ := fun m ↦ z₁⁻¹ ^ m • v₂ + ((m : ℂ) * z₁⁻¹ ^ (m - 1)) • v₀
      let C₀ : ℝ := max 1 (supN v₂ + ρ⁻¹ * supN v₀)
      have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hCv₀ (r : Fin k) : ‖v₀ r‖ ≤ C₀ := (hsupN v₀ r).trans (by
        have h1 : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ₀).mpr hρ₁.le
        have hM0 : 0 ≤ supN v₀ := (norm_nonneg _).trans (hsupN v₀ ⟨0, hk⟩)
        have hM2 : 0 ≤ supN v₂ := (norm_nonneg _).trans (hsupN v₂ ⟨0, hk⟩)
        exact (le_mul_of_one_le_left hM0 h1).trans
          ((le_add_of_nonneg_left hM2).trans (le_max_right _ _)))
      have hU₁_bd := geom_block_bound hρ₀.le hz₁_le v₀ hCv₀
      have hU₂_bd (m : ℕ) (r : Fin k) : ‖U₂ m r‖ ≤ C₀ * ((m + 1 : ℕ) : ℝ) * ρ ^ m := by
        dsimp only [U₂]
        rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, norm_pow, Complex.norm_natCast]
        have h1 : ‖z₁⁻¹‖ ^ m * ‖v₂ r‖ ≤ supN v₂ * ((m + 1 : ℕ) : ℝ) * ρ ^ m := by
          have hm : 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          calc ‖z₁⁻¹‖ ^ m * ‖v₂ r‖ ≤ ρ ^ m * supN v₂ :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz₁_le m) (hsupN v₂ r)
                  (norm_nonneg _) (pow_nonneg hρ₀.le _)
            _ ≤ supN v₂ * ((m + 1 : ℕ) : ℝ) * ρ ^ m := by
                rw [mul_comm (ρ ^ m), mul_assoc]
                exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (pow_nonneg hρ₀.le _) hm)
                  ((norm_nonneg _).trans (hsupN v₂ r))
        have hsup0 : 0 ≤ supN v₀ := (norm_nonneg _).trans (hsupN v₀ ⟨0, hk⟩)
        have h2 : (m : ℝ) * ‖z₁⁻¹‖ ^ (m - 1) * ‖v₀ r‖ ≤
            (ρ⁻¹ * supN v₀) * ((m + 1 : ℕ) : ℝ) * ρ ^ m := by
          cases m with
          | zero =>
            simp only [Nat.cast_zero, zero_mul]
            exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hρ₀.le) hsup0)
              (Nat.cast_nonneg _)) (pow_nonneg hρ₀.le _)
          | succ m' =>
            have hpow : ρ ^ m' = ρ⁻¹ * ρ ^ (m' + 1) := by
              rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hρ₀.ne', one_mul]
            have hm' : ((m' + 1 : ℕ) : ℝ) ≤ ((m' + 1 + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_succ _
            calc ((m' + 1 : ℕ) : ℝ) * ‖z₁⁻¹‖ ^ m' * ‖v₀ r‖
                ≤ ((m' + 1 : ℕ) : ℝ) * ρ ^ m' * supN v₀ := by
                    refine mul_le_mul (mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (norm_nonneg _) hz₁_le m') (Nat.cast_nonneg _))
                      (hsupN v₀ r) (norm_nonneg _) (by positivity)
              _ = (ρ⁻¹ * supN v₀) * ((m' + 1 : ℕ) : ℝ) * ρ ^ (m' + 1) := by rw [hpow]; ring
              _ ≤ (ρ⁻¹ * supN v₀) * ((m' + 1 + 1 : ℕ) : ℝ) * ρ ^ (m' + 1) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hm' (mul_nonneg (inv_nonneg.mpr hρ₀.le) hsup0))
                      (pow_nonneg hρ₀.le _)
        calc ‖z₁⁻¹‖ ^ m * ‖v₂ r‖ + (m : ℝ) * ‖z₁⁻¹‖ ^ (m - 1) * ‖v₀ r‖
            ≤ (supN v₂ + ρ⁻¹ * supN v₀) * ((m + 1 : ℕ) : ℝ) * ρ ^ m := by linarith
          _ ≤ C₀ * ((m + 1 : ℕ) : ℝ) * ρ ^ m :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
                (Nat.cast_nonneg _)) (pow_nonneg hρ₀.le _)
      have hm₁ := memℓp_blockSeqFun_of_bound hk U₁ hρ₀.le hρ₁ hU₁_bd
      have hm₂ := memℓp_blockSeqFun_of_bound hk U₂ hρ₀.le hρ₁ hU₂_bd
      let u₁ := blockSeqLp hk U₁ hm₁
      let u₂ := blockSeqLp hk U₂ hm₂
      have hu_li : LinearIndependent ℂ ![u₁, u₂] := by
        refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
        rw [Fin.sum_univ_two] at hg
        have heval (m : ℕ) (r : Fin k) : g 0 * U₁ m r + g 1 * U₂ m r = 0 := by
          have hval := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x (m * k + r.1)) hg
          change (g 0 • u₁ + g 1 • u₂) (m * k + r.1) = 0 at hval
          rwa [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
            Pi.smul_apply, smul_eq_mul, smul_eq_mul, blockSeqLp_block, blockSeqLp_block] at hval
        obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin k, v₀ r₀ ≠ 0 := by
          by_contra h; push Not at h; exact hv₀_ne (funext h)
        have h0 : g 0 * v₀ r₀ + g 1 * v₂ r₀ = 0 := by simpa [U₁, U₂] using heval 0 r₀
        have h1 : g 0 * (z₁⁻¹ * v₀ r₀) + g 1 * (z₁⁻¹ * v₂ r₀ + v₀ r₀) = 0 := by
          simpa [U₁, U₂] using heval 1 r₀
        have hg1 : g 1 = 0 := (mul_eq_zero.mp (show g 1 * v₀ r₀ = 0 by
          linear_combination h1 - z₁⁻¹ * h0)).resolve_right hr₀
        have hg0 : g 0 = 0 := (mul_eq_zero.mp (show g 0 * v₀ r₀ = 0 by
          linear_combination h0 - v₂ r₀ * hg1)).resolve_right hr₀
        fin_cases i <;> assumption
      exact ⟨u₁, u₂, ρ, C₀, hρ₀, hρ₁, hC₀, hu_li,
        tridiagToeplitzOp_sub_smul_geom_tail_eq_zero hk a b c hz₁ hv₀_ker hm₁,
        tridiagToeplitzOp_sub_smul_jordan_tail_eq_zero hk a b c hz₁ hv₀_ker hv₂ hm₂,
        fun j ↦ hU₁_bd (j / k) ⟨j % k, Nat.mod_lt j hk⟩,
        fun j ↦ hU₂_bd (j / k) ⟨j % k, Nat.mod_lt j hk⟩⟩
    · have hge2 : 2 ≤ Module.finrank ℂ K := by omega
      obtain ⟨v₁, v₂, hv₁_ker, hv₂_ker, hv_li⟩ := exists_two_linIndep_of_finrank_ge_two K hge2
      let U₁ : ℕ → Fin k → ℂ := fun m ↦ z₁⁻¹ ^ m • v₁
      let U₂ : ℕ → Fin k → ℂ := fun m ↦ z₁⁻¹ ^ m • v₂
      let C₀ : ℝ := max 1 (max (supN v₁) (supN v₂))
      have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hU₁_bd := geom_block_bound hρ₀.le hz₁_le v₁ (C₀ := C₀)
        (fun r ↦ (hsupN v₁ r).trans ((le_max_left _ _).trans (le_max_right _ _)))
      have hU₂_bd := geom_block_bound hρ₀.le hz₁_le v₂ (C₀ := C₀)
        (fun r ↦ (hsupN v₂ r).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have hm₁ := memℓp_blockSeqFun_of_bound hk U₁ hρ₀.le hρ₁ hU₁_bd
      have hm₂ := memℓp_blockSeqFun_of_bound hk U₂ hρ₀.le hρ₁ hU₂_bd
      let u₁ := blockSeqLp hk U₁ hm₁
      let u₂ := blockSeqLp hk U₂ hm₂
      have hu_li : LinearIndependent ℂ ![u₁, u₂] := by
        refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
        rw [Fin.sum_univ_two] at hg
        have hv0 : g 0 • v₁ + g 1 • v₂ = 0 := by
          ext r
          have hval := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x (0 * k + r.1)) hg
          change (g 0 • u₁ + g 1 • u₂) (0 * k + r.1) = 0 at hval
          rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
            Pi.smul_apply, smul_eq_mul, smul_eq_mul, blockSeqLp_block, blockSeqLp_block] at hval
          simpa [U₁, U₂] using hval
        exact Fintype.linearIndependent_iff.mp hv_li g (by simpa [Fin.sum_univ_two] using hv0) i
      exact ⟨u₁, u₂, ρ, C₀, hρ₀, hρ₁, hC₀, hu_li,
        tridiagToeplitzOp_sub_smul_geom_tail_eq_zero hk a b c hz₁ hv₁_ker hm₁,
        tridiagToeplitzOp_sub_smul_geom_tail_eq_zero hk a b c hz₁ hv₂_ker hm₂,
        fun j ↦ hU₁_bd (j / k) ⟨j % k, Nat.mod_lt j hk⟩,
        fun j ↦ hU₂_bd (j / k) ⟨j % k, Nat.mod_lt j hk⟩⟩
  · obtain ⟨v₁, hv₁_ne, hv₁⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet₁
    obtain ⟨v₂, hv₂_ne, hv₂⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet₂
    let U₁ : ℕ → Fin k → ℂ := fun m ↦ z₁⁻¹ ^ m • v₁
    let U₂ : ℕ → Fin k → ℂ := fun m ↦ z₂⁻¹ ^ m • v₂
    let C₀ : ℝ := max 1 (max (supN v₁) (supN v₂))
    have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hU₁_bd := geom_block_bound hρ₀.le hz₁_le v₁ (C₀ := C₀)
      (fun r ↦ (hsupN v₁ r).trans ((le_max_left _ _).trans (le_max_right _ _)))
    have hU₂_bd := geom_block_bound hρ₀.le hz₂_le v₂ (C₀ := C₀)
      (fun r ↦ (hsupN v₂ r).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hm₁ := memℓp_blockSeqFun_of_bound hk U₁ hρ₀.le hρ₁ hU₁_bd
    have hm₂ := memℓp_blockSeqFun_of_bound hk U₂ hρ₀.le hρ₁ hU₂_bd
    let u₁ := blockSeqLp hk U₁ hm₁
    let u₂ := blockSeqLp hk U₂ hm₂
    have hu_li : LinearIndependent ℂ ![u₁, u₂] := by
      refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
      rw [Fin.sum_univ_two] at hg
      have hm (m : ℕ) (r : Fin k) : g 0 * (z₁⁻¹ ^ m * v₁ r) + g 1 * (z₂⁻¹ ^ m * v₂ r) = 0 := by
        have hval := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x (m * k + r.1)) hg
        change (g 0 • u₁ + g 1 • u₂) (m * k + r.1) = 0 at hval
        rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul, blockSeqLp_block, blockSeqLp_block] at hval
        simpa [U₁, U₂] using hval
      obtain ⟨r₁, hr₁⟩ : ∃ r₁ : Fin k, v₁ r₁ ≠ 0 := by
        by_contra h; push Not at h; exact hv₁_ne (funext h)
      obtain ⟨r₂, hr₂⟩ : ∃ r₂ : Fin k, v₂ r₂ ≠ 0 := by
        by_contra h; push Not at h; exact hv₂_ne (funext h)
      have hg01 : g 0 = 0 ∧ g 1 = 0 := by
        by_cases h2 : v₂ r₁ = 0
        · have h0' := hm 0 r₁
          simp only [pow_zero, one_mul, h2, mul_zero, add_zero] at h0'
          have hg0 : g 0 = 0 := (mul_eq_zero.mp h0').resolve_right hr₁
          have h1' := hm 0 r₂
          simp only [pow_zero, one_mul, hg0, zero_mul, zero_add] at h1'
          exact ⟨hg0, (mul_eq_zero.mp h1').resolve_right hr₂⟩
        · have e0 := hm 0 r₁
          have e1 := hm 1 r₁
          simp only [pow_zero, one_mul, pow_one] at e0 e1
          have hd : z₁⁻¹ - z₂⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_inj.ne.mpr hzz)
          have hg1 : g 1 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp (show g 1 * (z₁⁻¹ - z₂⁻¹) *
              v₂ r₁ = 0 by linear_combination z₁⁻¹ * e0 - e1)).resolve_right h2)).resolve_right hd
          exact ⟨(mul_eq_zero.mp (by simpa [hg1] using e0)).resolve_right hr₁, hg1⟩
      fin_cases i
      · exact hg01.1
      · exact hg01.2
    exact ⟨u₁, u₂, ρ, C₀, hρ₀, hρ₁, hC₀, hu_li,
      tridiagToeplitzOp_sub_smul_geom_tail_eq_zero hk a b c hz₁ hv₁ hm₁,
      tridiagToeplitzOp_sub_smul_geom_tail_eq_zero hk a b c hz₂ hv₂ hm₂,
      fun j ↦ hU₁_bd (j / k) ⟨j % k, Nat.mod_lt j hk⟩,
      fun j ↦ hU₂_bd (j / k) ⟨j % k, Nat.mod_lt j hk⟩⟩

/-! ### 4. Uniform-in-`α` Eigenvector Construction and Theorem 2.7 -/

/-- From linearly independent tail solutions `u₁, u₂` satisfying block decay `(ρ, C₀)`, produces
`C > 0` independent of `α : ℂ` such that every `T^α(f)` admits a `μ`-eigenvector `x ≠ 0`
in `span{u₁, u₂}` with `0`-indexed decay bound `C * (j / k + 1) * ρ ^ (j / k)`. -/
theorem exists_eigenvector_of_tail_span {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) {μ : ℂ}
    {u₁ u₂ : lp (fun _ : ℕ ↦ ℂ) 2} {ρ C₀ : ℝ} (hC₀ : 0 < C₀) (hρ₀ : 0 < ρ)
    (hu_li : LinearIndependent ℂ ![u₁, u₂])
    (h_tail₁ : ∀ n : ℕ, ((tridiagToeplitzOp hk a b c - μ • 1) u₁) (n + 1) = 0)
    (h_tail₂ : ∀ n : ℕ, ((tridiagToeplitzOp hk a b c - μ • 1) u₂) (n + 1) = 0)
    (h_decay₁ : ∀ j : ℕ, ‖u₁ j‖ ≤ C₀ * ((j / k + 1 : ℕ) : ℝ) * ρ ^ (j / k))
    (h_decay₂ : ∀ j : ℕ, ‖u₂ j‖ ≤ C₀ * ((j / k + 1 : ℕ) : ℝ) * ρ ^ (j / k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℂ,
      ∃ x : lp (fun _ : ℕ ↦ ℂ) 2, x ≠ 0 ∧
        perturbedTridiagToeplitzOp hk a b c α x = μ • x ∧
        ∃ i₀ : ℕ, (∀ i : ℕ, ‖x i‖ ≤ ‖x i₀‖) ∧ 0 < ‖x i₀‖ ∧
          ∀ j : ℕ, ‖x j‖ / ‖x i₀‖ ≤ C * ((j / k + 1 : ℕ) : ℝ) * ρ ^ (j / k) := by
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ one_ne_zero
    (Fintype.linearIndependent_iff.mp hu_li ![1, 0] (by simp [Fin.sum_univ_two, h0]) 0)
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : ℕ, u₁ i₁ ≠ 0 := by
    by_contra h; push Not at h; exact hu₁_ne (lp.ext (funext h))
  let w : lp (fun _ : ℕ ↦ ℂ) 2 := u₁ i₁ • u₂ - u₂ i₁ • u₁
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have hsum : (-u₂ i₁) • u₁ + u₁ i₁ • u₂ = 0 := by
      have h0' : u₁ i₁ • u₂ - u₂ i₁ • u₁ = 0 := h0
      rw [sub_eq_add_neg, add_comm, ← neg_smul] at h0'
      exact h0'
    exact hi₁ (Fintype.linearIndependent_iff.mp hu_li ![-u₂ i₁, u₁ i₁]
      (by rw [Fin.sum_univ_two]; exact hsum) 1)
  obtain ⟨i₂, hi₂⟩ : ∃ i₂ : ℕ, w i₂ ≠ 0 := by
    by_contra h; push Not at h; exact hw_ne (lp.ext (funext h))
  let d : ℂ := u₁ i₁ * u₂ i₂ - u₂ i₁ * u₁ i₂
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (by
    rw [lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul] at hi₂
    simpa [d, mul_comm] using hi₂)
  let K : ℝ := (‖u₂ i₂‖ + ‖u₂ i₁‖ + ‖u₁ i₂‖ + ‖u₁ i₁‖ + 1) / ‖d‖
  refine ⟨K * C₀, mul_pos (div_pos (by positivity) hd_pos) hC₀, fun α ↦ ?_⟩
  let Tα := perturbedTridiagToeplitzOp hk a b c α
  let r₁ : ℂ := ((Tα - μ • 1) u₁) 0
  let r₂ : ℂ := ((Tα - μ • 1) u₂) 0
  let c₁ : ℂ := if r₁ = 0 ∧ r₂ = 0 then 1 else r₂
  let c₂ : ℂ := if r₁ = 0 ∧ r₂ = 0 then 0 else -r₁
  have hc_ne : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
    by_cases h0 : r₁ = 0 ∧ r₂ = 0
    · left; simp [c₁, h0]
    · rcases not_and_or.mp h0 with h1 | h2
      · right; simp [c₂, h1]
      · left; simp [c₁, h2]
  let x : lp (fun _ : ℕ ↦ ℂ) 2 := c₁ • u₁ + c₂ • u₂
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have hsum := Fintype.linearIndependent_iff.mp hu_li ![c₁, c₂]
      (by simpa [Fin.sum_univ_two, x] using h0)
    exact hc_ne.elim (fun h1 ↦ h1 (hsum 0)) (fun h2 ↦ h2 (hsum 1))
  have hx_eig : Tα x = μ • x := by
    rw [← sub_eq_zero]; change (Tα - μ • 1) x = 0
    refine lp.ext (funext fun n ↦ ?_)
    rw [lp.coeFn_zero, Pi.zero_apply]
    dsimp only [x]
    rw [map_add, map_smul, map_smul, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    cases n with
    | zero =>
      change c₁ * r₁ + c₂ * r₂ = 0
      dsimp only [c₁, c₂]; split_ifs with h0 <;> [simp [h0.1, h0.2]; ring]
    | succ m =>
      have hsucc (u : lp (fun _ : ℕ ↦ ℂ) 2) :
          ((Tα - μ • 1) u) (m + 1) = ((tridiagToeplitzOp hk a b c - μ • 1) u) (m + 1) := by
        change (Tα u) (m + 1) - μ * u (m + 1) =
          (tridiagToeplitzOp hk a b c u) (m + 1) - μ * u (m + 1)
        rw [perturbedTridiagToeplitzOp_apply_succ]
      rw [hsucc u₁, hsucc u₂, h_tail₁ m, h_tail₂ m, mul_zero, mul_zero, add_zero]
  obtain ⟨i₀, hi₀_max, hi₀_pos⟩ := exists_max_norm_coord_of_ne_zero hx_ne
  have hx_at (i : ℕ) : x i = c₁ * u₁ i + c₂ * u₂ i := rfl
  have h1 : ‖c₁‖ * ‖d‖ ≤ (‖u₂ i₂‖ + ‖u₂ i₁‖) * ‖x i₀‖ := by
    rw [← norm_mul, show c₁ * d = u₂ i₂ * x i₁ - u₂ i₁ * x i₂ by rw [hx_at i₁, hx_at i₂]; ring]
    calc ‖u₂ i₂ * x i₁ - u₂ i₁ * x i₂‖
        ≤ ‖u₂ i₂‖ * ‖x i₁‖ + ‖u₂ i₁‖ * ‖x i₂‖ :=
          (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ (‖u₂ i₂‖ + ‖u₂ i₁‖) * ‖x i₀‖ := by
          linarith [mul_le_mul_of_nonneg_left (hi₀_max i₁) (norm_nonneg (u₂ i₂)),
            mul_le_mul_of_nonneg_left (hi₀_max i₂) (norm_nonneg (u₂ i₁))]
  have h2 : ‖c₂‖ * ‖d‖ ≤ (‖u₁ i₂‖ + ‖u₁ i₁‖) * ‖x i₀‖ := by
    rw [← norm_mul, show c₂ * d = -u₁ i₂ * x i₁ + u₁ i₁ * x i₂ by rw [hx_at i₁, hx_at i₂]; ring]
    calc ‖-u₁ i₂ * x i₁ + u₁ i₁ * x i₂‖
        ≤ ‖u₁ i₂‖ * ‖x i₁‖ + ‖u₁ i₁‖ * ‖x i₂‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul, norm_neg])
      _ ≤ (‖u₁ i₂‖ + ‖u₁ i₁‖) * ‖x i₀‖ := by
          linarith [mul_le_mul_of_nonneg_left (hi₀_max i₁) (norm_nonneg (u₁ i₂)),
            mul_le_mul_of_nonneg_left (hi₀_max i₂) (norm_nonneg (u₁ i₁))]
  have hc_sum_le : ‖c₁‖ + ‖c₂‖ ≤ K * ‖x i₀‖ := by
    have hsum : (‖c₁‖ + ‖c₂‖) * ‖d‖ ≤ (‖u₂ i₂‖ + ‖u₂ i₁‖ + ‖u₁ i₂‖ + ‖u₁ i₁‖ + 1) * ‖x i₀‖ := by
      have hx0 : 0 ≤ ‖x i₀‖ := norm_nonneg _
      linarith
    exact ((le_div_iff₀ hd_pos).mpr hsum).trans_eq (by dsimp only [K]; ring)
  refine ⟨x, hx_ne, hx_eig, i₀, hi₀_max, hi₀_pos, fun j ↦ (div_le_iff₀ hi₀_pos).mpr ?_⟩
  have hdecay_pos : 0 ≤ C₀ * ((j / k + 1 : ℕ) : ℝ) * ρ ^ (j / k) :=
    mul_nonneg (mul_nonneg hC₀.le (Nat.cast_nonneg _)) (pow_nonneg hρ₀.le _)
  calc ‖x j‖ = ‖c₁ * u₁ j + c₂ * u₂ j‖ := by rw [hx_at j]
    _ ≤ (‖c₁‖ + ‖c₂‖) * (C₀ * ((j / k + 1 : ℕ) : ℝ) * ρ ^ (j / k)) := by
        have hb1 := mul_le_mul_of_nonneg_left (h_decay₁ j) (norm_nonneg c₁)
        have hb2 := mul_le_mul_of_nonneg_left (h_decay₂ j) (norm_nonneg c₂)
        calc ‖c₁ * u₁ j + c₂ * u₂ j‖ ≤ ‖c₁‖ * ‖u₁ j‖ + ‖c₂‖ * ‖u₂ j‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          _ ≤ (‖c₁‖ + ‖c₂‖) * (C₀ * ((j / k + 1 : ℕ) : ℝ) * ρ ^ (j / k)) := by linarith
    _ ≤ (K * C₀ * ((j / k + 1 : ℕ) : ℝ) * ρ ^ (j / k)) * ‖x i₀‖ := by
        nlinarith [mul_le_mul_of_nonneg_right hc_sum_le hdecay_pos]

/-- **Theorem 2.7 (`thm: exponential_decay_k_operators`, `(2.14)`)**:
if `∏ b_i ≠ 0`, `∏ c_i ≠ 0`, `μ ∉ σ_ess(T(f))`, and `μ ∈ Ω^1` (`wind < 0`), then `T(f)` admits a
nonzero eigenvector `x ∈ ℓ²(ℕ, ℂ)` for `μ` satisfying both `0`-indexed and `1`-indexed exponential
decay bounds with some `ρ < 1` and `C > 0`. -/
theorem thm_exponential_decay_k_operators {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (hb : ∏ i : Fin k, b i ≠ 0) (hc : ∏ i : Fin k, c i ≠ 0) {μ : ℂ}
    (hμ_ess : μ ∉ ContinuousLinearMap.essentialSpectrum ℂ (tridiagToeplitzOp hk a b c))
    (hμ : μ ∈ omegaUpper hk a b c 1) :
    ∃ (x : lp (fun _ : ℕ ↦ ℂ) 2) (ρ C : ℝ),
      x ≠ 0 ∧ tridiagToeplitzOp hk a b c x = μ • x ∧
      0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
      (∃ i₀ : ℕ, (∀ i : ℕ, ‖x i‖ ≤ ‖x i₀‖) ∧ 0 < ‖x i₀‖ ∧
        ∀ j : ℕ, ‖x j‖ / ‖x i₀‖ ≤ C * ((j / k + 1 : ℕ) : ℝ) * ρ ^ (j / k)) ∧
      (∀ j : ℕ, 1 ≤ j →
        ‖x (j - 1)‖ / (⨆ i : ℕ, ‖x i‖) ≤
          C * ((Nat.ceil ((j : ℝ) / (k : ℝ)) : ℕ) : ℝ) *
            ρ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1)) := by
  have hdet_circ : ∀ t : UnitAddCircle, (tridiagSymbolCircle hk a b c t - μ • 1).det ≠ 0 := by
    rw [essentialSpectrum_tridiagToeplitzOp, mem_sigmaDet_iff] at hμ_ess
    push Not at hμ_ess; exact hμ_ess
  have hdet_scaled : ∀ t : UnitAddCircle,
      (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det ≠ 0 := by
    simpa [tridiagSymbolScaledCircle_one] using hdet_circ
  obtain ⟨h₀, hneg₀⟩ := (mem_omegaUpper_iff).mp hμ
  have hneg : Toeplitz.unitCircleWinding
      ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det,
        ((tridiagSymbolScaledCircle hk a b c 1).continuous.sub continuous_const).matrix_det⟩
      hdet_scaled < 0 :=
    (Toeplitz.unitCircleWinding_congr hdet_scaled h₀ fun _ ↦ rfl).trans_lt hneg₀
  obtain ⟨u₁, u₂, ρ, C₀, hρ₀, hρ₁, hC₀, hu_li, ht₁, ht₂, hd₁, hd₂⟩ :=
    exists_two_linIndep_tail_solutions hk a b c hb hc ((mem_omegaUpper_iff).mpr ⟨hdet_scaled, hneg⟩)
  obtain ⟨C, hC, hα⟩ := exists_eigenvector_of_tail_span hk a b c hC₀ hρ₀ hu_li ht₁ ht₂ hd₁ hd₂
  obtain ⟨x, hx_ne, hx_eig, i₀, hi₀_max, hi₀_pos, hdecay⟩ := hα 0
  rw [perturbedTridiagToeplitzOp_zero] at hx_eig
  exact ⟨x, ρ, C, hx_ne, hx_eig, hρ₀, hρ₁, hC, ⟨i₀, hi₀_max, hi₀_pos, hdecay⟩,
    (exists_ceil_decay_of_block_decay hk hi₀_max hdecay).2⟩

/-- **Theorem 2.7 via single-valued eigenvalue loops**: `∑ j, wind(eig j, μ) < 0`. -/
theorem thm_exponential_decay_k_operators_of_eigenvalueLoops {k : ℕ} (hk : 0 < k)
    (a b c : Fin k → ℂ) (hb : ∏ i : Fin k, b i ≠ 0) (hc : ∏ i : Fin k, c i ≠ 0) {μ : ℂ}
    (hμ_ess : μ ∉ ContinuousLinearMap.essentialSpectrum ℂ (tridiagToeplitzOp hk a b c))
    (eig : Fin k → C(UnitAddCircle, ℂ))
    (hfac : ∀ (t : UnitAddCircle) (μ' : ℂ),
      (tridiagSymbolCircle hk a b c t - μ' • 1).det = ∏ j : Fin k, (eig j t - μ'))
    (hwind : ∃ hlam : ∀ (j : Fin k) (t : UnitAddCircle), eig j t - μ ≠ 0,
      ∑ j : Fin k,
        Toeplitz.unitCircleWinding
          ⟨fun t ↦ eig j t - μ, (eig j).continuous.sub continuous_const⟩ (hlam j) < 0) :
    ∃ (x : lp (fun _ : ℕ ↦ ℂ) 2) (ρ C : ℝ),
      x ≠ 0 ∧ tridiagToeplitzOp hk a b c x = μ • x ∧
      0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
      (∃ i₀ : ℕ, (∀ i : ℕ, ‖x i‖ ≤ ‖x i₀‖) ∧ 0 < ‖x i₀‖ ∧
        ∀ j : ℕ, ‖x j‖ / ‖x i₀‖ ≤ C * ((j / k + 1 : ℕ) : ℝ) * ρ ^ (j / k)) ∧
      (∀ j : ℕ, 1 ≤ j →
        ‖x (j - 1)‖ / (⨆ i : ℕ, ‖x i‖) ≤
          C * ((Nat.ceil ((j : ℝ) / (k : ℝ)) : ℕ) : ℝ) *
            ρ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1)) := by
  have hdet_circ : ∀ t : UnitAddCircle, (tridiagSymbolCircle hk a b c t - μ • 1).det ≠ 0 := by
    rw [essentialSpectrum_tridiagToeplitzOp, mem_sigmaDet_iff] at hμ_ess
    push Not at hμ_ess; exact hμ_ess
  obtain ⟨hlam, hneg_sum⟩ := hwind
  obtain ⟨hlam', hwind_eq⟩ := unitCircleWinding_det_eq_sum_eigenvalueLoops hk a b c μ eig hfac
    hdet_circ
  have hdet_scaled : ∀ t : UnitAddCircle,
      (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det ≠ 0 := by
    simpa [tridiagSymbolScaledCircle_one] using hdet_circ
  have hneg_scaled : Toeplitz.unitCircleWinding
      ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det,
        ((tridiagSymbolScaledCircle hk a b c 1).continuous.sub continuous_const).matrix_det⟩
      hdet_scaled < 0 :=
    (Toeplitz.unitCircleWinding_congr
      (φ := ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det,
        ((tridiagSymbolScaledCircle hk a b c 1).continuous.sub continuous_const).matrix_det⟩)
      (ψ := ⟨fun t ↦ (tridiagSymbolCircle hk a b c t - μ • 1).det,
        ((tridiagSymbolCircle hk a b c).continuous.sub continuous_const).matrix_det⟩)
      hdet_scaled hdet_circ fun t ↦ by simp [tridiagSymbolScaledCircle_one]).trans_lt
      (by rwa [hwind_eq])
  exact thm_exponential_decay_k_operators hk a b c hb hc hμ_ess
    ((mem_omegaUpper_iff).mpr ⟨hdet_scaled, hneg_scaled⟩)

/-- **Theorem 2.7 via continuous `[0, 1]` eigenvalue branches with monodromy**:
`∑ j, (θ j 1 - θ j 0) < 0`. -/
theorem thm_exponential_decay_k_operators_of_eigenvalueBranches {k : ℕ} (hk : 0 < k)
    (a b c : Fin k → ℂ) (hb : ∏ i : Fin k, b i ≠ 0) (hc : ∏ i : Fin k, c i ≠ 0) {μ : ℂ}
    (hμ_ess : μ ∉ ContinuousLinearMap.essentialSpectrum ℂ (tridiagToeplitzOp hk a b c))
    (branch : Fin k → C(unitInterval, ℂ)) (perm : Equiv.Perm (Fin k))
    (hmono : ∀ j : Fin k, branch j 1 = branch (perm j) 0)
    (hfac : ∀ (t : unitInterval) (μ' : ℂ),
      (tridiagSymbolCircle hk a b c ((t : ℝ) : UnitAddCircle) - μ' • 1).det =
        ∏ j : Fin k, (branch j t - μ'))
    (hwind : ∃ θ : Fin k → C(unitInterval, ℝ),
      (∀ (j : Fin k) (t : unitInterval),
        branch j t - μ = (‖branch j t - μ‖ : ℂ) * Complex.exp ((θ j t : ℂ) * Complex.I)) ∧
      ∑ j : Fin k, (θ j 1 - θ j 0) < 0) :
    ∃ (x : lp (fun _ : ℕ ↦ ℂ) 2) (ρ C : ℝ),
      x ≠ 0 ∧ tridiagToeplitzOp hk a b c x = μ • x ∧
      0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
      (∃ i₀ : ℕ, (∀ i : ℕ, ‖x i‖ ≤ ‖x i₀‖) ∧ 0 < ‖x i₀‖ ∧
        ∀ j : ℕ, ‖x j‖ / ‖x i₀‖ ≤ C * ((j / k + 1 : ℕ) : ℝ) * ρ ^ (j / k)) ∧
      (∀ j : ℕ, 1 ≤ j →
        ‖x (j - 1)‖ / (⨆ i : ℕ, ‖x i‖) ≤
          C * ((Nat.ceil ((j : ℝ) / (k : ℝ)) : ℕ) : ℝ) *
            ρ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1)) := by
  have hdet_circ : ∀ t : UnitAddCircle, (tridiagSymbolCircle hk a b c t - μ • 1).det ≠ 0 := by
    rw [essentialSpectrum_tridiagToeplitzOp, mem_sigmaDet_iff] at hμ_ess
    push Not at hμ_ess; exact hμ_ess
  obtain ⟨θ, hθ_lift, hneg_sum⟩ := hwind
  have hm_ex : ∀ j : Fin k, ∃ m : ℤ, θ j 1 - θ (perm j) 0 = 2 * Real.pi * (m : ℝ) := by
    intro j
    have hlam_p0 : branch (perm j) 0 - μ ≠ 0 := fun h0 ↦
      (hdet_circ ((0 : ℝ) : UnitAddCircle)) (by
        have hval := hfac 0 μ
        rw [Finset.prod_eq_zero (Finset.mem_univ (perm j)) h0] at hval
        exact hval)
    have hnorm : (‖branch (perm j) 0 - μ‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hlam_p0)
    have h1' : (‖branch (perm j) 0 - μ‖ : ℂ) * Complex.exp ((θ j 1 : ℂ) * Complex.I) =
        (‖branch (perm j) 0 - μ‖ : ℂ) * Complex.exp ((θ (perm j) 0 : ℂ) * Complex.I) := by
      rw [← hθ_lift (perm j) 0, ← hmono j]; exact (hθ_lift j 1).symm
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp
      (Circle.ext (by simpa [Circle.coe_exp] using mul_left_cancel₀ hnorm h1'))
    exact ⟨m, by linarith⟩
  choose m hm using hm_ex
  let Θ : ℝ → ℝ := fun t ↦ ∑ j : Fin k, θ j (Set.projIcc 0 1 zero_le_one t)
  have hΘ_lift : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (tridiagSymbolCircle hk a b c (t : UnitAddCircle) - μ • 1).det =
        (‖(tridiagSymbolCircle hk a b c (t : UnitAddCircle) - μ • 1).det‖ : ℂ) *
          Complex.exp ((Θ t : ℂ) * Complex.I) := fun t ht ↦ by
    let ti : unitInterval := ⟨t, ht⟩; rw [hfac ti μ]
    have hprod : ∏ j : Fin k, (branch j ti - μ) = (∏ j : Fin k, (‖branch j ti - μ‖ : ℂ)) *
        ∏ j : Fin k, Complex.exp ((θ j ti : ℂ) * Complex.I) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ hθ_lift j ti
    have hexp : ∏ j : Fin k, Complex.exp ((θ j ti : ℂ) * Complex.I) =
        Complex.exp ((Θ t : ℂ) * Complex.I) := by
      rw [← Complex.exp_sum]; congr 1
      simp only [Θ, Set.projIcc_of_mem zero_le_one ht, ti, Complex.ofReal_sum, Finset.sum_mul]
    rw [hprod, hexp]
    congr 1
    have hnp : ‖(∏ j : Fin k, (‖branch j ti - μ‖ : ℂ)) * Complex.exp ((Θ t : ℂ) * Complex.I)‖ =
        ∏ j : Fin k, ‖branch j ti - μ‖ := by
      rw [norm_mul, norm_prod, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact Finset.prod_congr rfl fun j _ ↦ by simp
    rw [hnp, Complex.ofReal_prod]
  have hΘ_sub : Θ 1 - Θ 0 = 2 * Real.pi * ((∑ j : Fin k, m j : ℤ) : ℝ) := by
    calc Θ 1 - Θ 0 = ∑ j : Fin k, θ j 1 - ∑ j : Fin k, θ j 0 := by
          simp only [Θ, Set.projIcc_of_mem zero_le_one (Set.right_mem_Icc.mpr zero_le_one),
            Set.projIcc_of_mem zero_le_one (Set.left_mem_Icc.mpr zero_le_one)]; rfl
      _ = ∑ j : Fin k, θ j 1 - ∑ j : Fin k, θ (perm j) 0 := by
          rw [(Equiv.sum_comp perm fun j ↦ θ j 0).symm]
      _ = ∑ j : Fin k, (θ j 1 - θ (perm j) 0) := by rw [Finset.sum_sub_distrib]
      _ = 2 * Real.pi * ((∑ j : Fin k, m j : ℤ) : ℝ) := by
          simp_rw [hm, ← Finset.mul_sum]; push_cast; rfl
  have hwind_eq := Toeplitz.unitCircleWinding_eq_of_argLift
    ⟨fun t ↦ (tridiagSymbolCircle hk a b c t - μ • 1).det,
      ((tridiagSymbolCircle hk a b c).continuous.sub continuous_const).matrix_det⟩
    hdet_circ (Continuous.continuousOn (by fun_prop)) hΘ_lift hΘ_sub
  have hm_neg : (∑ j : Fin k, m j : ℤ) < 0 := by
    have hsum_eq : ∑ j : Fin k, (θ j 1 - θ j 0) = 2 * Real.pi * ((∑ j : Fin k, m j : ℤ) : ℝ) := by
      rw [← hΘ_sub]; simp [Θ, Finset.sum_sub_distrib]
    rw [hsum_eq] at hneg_sum
    exact_mod_cast (show ((∑ j : Fin k, m j : ℤ) : ℝ) < 0 by
      have hpi : 0 < 2 * Real.pi := by positivity
      nlinarith)
  have hdet_scaled : ∀ t : UnitAddCircle,
      (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det ≠ 0 := by
    simpa [tridiagSymbolScaledCircle_one] using hdet_circ
  have hneg_scaled : Toeplitz.unitCircleWinding
      ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det,
        ((tridiagSymbolScaledCircle hk a b c 1).continuous.sub continuous_const).matrix_det⟩
      hdet_scaled < 0 := by
    rw [Toeplitz.unitCircleWinding_congr
      (φ := ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det,
        ((tridiagSymbolScaledCircle hk a b c 1).continuous.sub continuous_const).matrix_det⟩)
      (ψ := ⟨fun t ↦ (tridiagSymbolCircle hk a b c t - μ • 1).det,
        ((tridiagSymbolCircle hk a b c).continuous.sub continuous_const).matrix_det⟩)
      hdet_scaled hdet_circ fun t ↦ by simp [tridiagSymbolScaledCircle_one], hwind_eq]
    exact hm_neg
  exact thm_exponential_decay_k_operators hk a b c hb hc hμ_ess
    ((mem_omegaUpper_iff).mpr ⟨hdet_scaled, hneg_scaled⟩)

/-! ### 5. Adjoint Formula and Remark 2.9 -/

/-- The Hilbert-space adjoint of `tridiagToeplitzOp hk a b c` on `ℓ²(ℕ, ℂ)` is
`tridiagToeplitzOp hk (star ∘ a) (star ∘ c) (star ∘ b)`. -/
theorem adjoint_tridiagToeplitzOp {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    ContinuousLinearMap.adjoint (tridiagToeplitzOp hk a b c) =
      tridiagToeplitzOp hk (star ∘ a) (star ∘ c) (star ∘ b) := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, tridiagToeplitzOp_def, tridiagToeplitzOp_def]
  let e := Toeplitz.hardyVecEquivLp hk
  change ⟪e (tridiagHardyOp hk a b c (e.symm x)), y⟫_ℂ =
      ⟪x, e (tridiagHardyOp hk (star ∘ a) (star ∘ c) (star ∘ b) (e.symm y))⟫_ℂ
  rw [← adjoint_tridiagHardyOp]
  calc ⟪e (tridiagHardyOp hk a b c (e.symm x)), y⟫_ℂ
      = ⟪e (tridiagHardyOp hk a b c (e.symm x)), e (e.symm y)⟫_ℂ := by simp
    _ = ⟪tridiagHardyOp hk a b c (e.symm x), e.symm y⟫_ℂ := e.inner_map_map _ _
    _ = ⟪e.symm x, (ContinuousLinearMap.adjoint (tridiagHardyOp hk a b c)) (e.symm y)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = ⟪e (e.symm x), e ((ContinuousLinearMap.adjoint (tridiagHardyOp hk a b c)) (e.symm y))⟫_ℂ :=
        (e.inner_map_map _ _).symm
    _ = ⟪x, e ((ContinuousLinearMap.adjoint (tridiagHardyOp hk a b c)) (e.symm y))⟫_ℂ := by simp

/-- The Hilbert-space adjoint of `perturbedTridiagToeplitzOp hk a b c α` is
`perturbedTridiagToeplitzOp hk (star ∘ a) (star ∘ c) (star ∘ b) (star α)`. -/
theorem adjoint_perturbedTridiagToeplitzOp {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (α : ℂ) :
    ContinuousLinearMap.adjoint (perturbedTridiagToeplitzOp hk a b c α) =
      perturbedTridiagToeplitzOp hk (star ∘ a) (star ∘ c) (star ∘ b) (star α) := by
  have hpert (a' b' c' : Fin k → ℂ) (α' : ℂ) (z : lp (fun _ : ℕ ↦ ℂ) 2) :
      perturbedTridiagToeplitzOp hk a' b' c' α' z =
        tridiagToeplitzOp hk a' b' c' z + (α' * z 0) • lp.single 2 0 (1 : ℂ) := by
    refine lp.ext (funext fun n ↦ ?_)
    rw [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, lp.single_apply,
      Pi.single_apply, smul_eq_mul]
    cases n with
    | zero => simp [perturbedTridiagToeplitzOp_apply_zero, tridiagToeplitzOp_apply_zero]; ring
    | succ m => simp [perturbedTridiagToeplitzOp_apply_succ]
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, hpert a b c α x,
    hpert (star ∘ a) (star ∘ c) (star ∘ b) (star α) y, inner_add_left, inner_add_right,
    ← ContinuousLinearMap.adjoint_inner_right, adjoint_tridiagToeplitzOp, inner_smul_left,
    inner_smul_right, lp.inner_single_left, lp.inner_single_right]
  simp [RCLike.inner_apply]; ring

/-- Positive winding for `(a, b, c)` at `μ` implies negative winding for the adjoint symbol
`(star ∘ a, star ∘ c, star ∘ b)` at `star μ`. -/
theorem star_mem_omegaUpper_of_mem_omegaLower {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    {μ : ℂ} (hμ : μ ∈ omegaLower hk a b c 1) :
    star μ ∈ omegaUpper hk (star ∘ a) (star ∘ c) (star ∘ b) 1 := by
  obtain ⟨h, hpos⟩ := (mem_omegaLower_iff).mp hμ
  have hconj (t : UnitAddCircle) :
      (tridiagSymbolScaledCircle hk (star ∘ a) (star ∘ c) (star ∘ b) 1 t - star μ • 1).det =
        star ((tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det) := by
    rw [tridiagSymbolScaledCircle_one, tridiagSymbolScaledCircle_one,
      ← conjTranspose_tridiagSymbolCircle hk a b c t, ← Matrix.det_conjTranspose,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  have hne : ∀ t : UnitAddCircle,
      (tridiagSymbolScaledCircle hk (star ∘ a) (star ∘ c) (star ∘ b) 1 t - star μ • 1).det ≠ 0 :=
    fun t ↦ by rw [hconj t]; exact star_ne_zero.mpr (h t)
  refine (mem_omegaUpper_iff).mpr ⟨hne, ?_⟩
  let φ : C(UnitAddCircle, ℂ) :=
    ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det,
      ((tridiagSymbolScaledCircle hk a b c 1).continuous.sub continuous_const).matrix_det⟩
  rw [Toeplitz.unitCircleWinding_congr (ψ := star φ) hne (fun t ↦ star_ne_zero.mpr (h t)) hconj]
  change Toeplitz.unitCircleWinding (star φ) _ < 0
  rw [Toeplitz.unitCircleWinding_conj h]
  exact neg_lt_zero.mpr hpos

/-- Positive winding for `(a, b, c)` at `μ` implies negative winding for the transpose symbol
`(a, c, b)` at `μ`. -/
theorem mem_omegaUpper_transpose_of_mem_omegaLower {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    {μ : ℂ} (hμ : μ ∈ omegaLower hk a b c 1) :
    μ ∈ omegaUpper hk a c b 1 := by
  obtain ⟨h, hpos⟩ := (mem_omegaLower_iff).mp hμ
  have htrans (t : UnitAddCircle) :
      (tridiagSymbolScaledCircle hk a c b 1 t - μ • 1).det =
        (tridiagSymbolScaledCircle hk a b c 1 (-t) - μ • 1).det := by
    rw [tridiagSymbolScaledCircle_one, tridiagSymbolScaledCircle_one,
      ← Matrix.det_transpose (tridiagSymbolCircle hk a b c (-t) - μ • 1)]
    congr 1; ext i j
    simp only [tridiagSymbolCircle_apply, tridiagSymbol_def, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      blockAMinus1_apply, blockAPlus1_apply, blockA0_apply]
    have hinv : (fourier (T := 1) 1 (-t))⁻¹ = fourier (T := 1) 1 t := by
      have hmul : fourier (T := 1) 1 (-t) * fourier (T := 1) 1 t = 1 := by
        obtain ⟨x, -, rfl⟩ := show t ∈ (fun x : ℝ ↦ (x : UnitAddCircle)) '' Set.Ico 0 (0 + 1) by
          rw [AddCircle.coe_image_Ico_eq (1 : ℝ) 0]; exact Set.mem_univ t
        rw [show -(x : UnitAddCircle) = ((-x : ℝ) : UnitAddCircle) by rfl,
          fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
        simp
      exact inv_eq_of_mul_eq_one_right hmul
    have hinv' : fourier (T := 1) 1 (-t) = (fourier (T := 1) 1 t)⁻¹ := by rw [← hinv, inv_inv]
    rw [hinv, hinv']
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; split_ifs <;> first | tauto | ring
    · have hne : j.1 ≠ i.1 := fun heq ↦ hij (Fin.ext heq.symm)
      have hne' : i.1 ≠ j.1 := fun heq ↦ hij (Fin.ext heq)
      split_ifs <;> first | omega | tauto | ring
  have hne : ∀ t : UnitAddCircle,
      (tridiagSymbolScaledCircle hk a c b 1 t - μ • 1).det ≠ 0 :=
    fun t ↦ by rw [htrans t]; exact h (-t)
  refine (mem_omegaUpper_iff).mpr ⟨hne, ?_⟩
  let φ : C(UnitAddCircle, ℂ) :=
    ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c 1 t - μ • 1).det,
      ((tridiagSymbolScaledCircle hk a b c 1).continuous.sub continuous_const).matrix_det⟩
  rw [Toeplitz.unitCircleWinding_congr
    (ψ := ⟨fun t ↦ φ (-t), φ.continuous.comp continuous_neg⟩) hne (fun t ↦ h (-t)) htrans]
  change Toeplitz.unitCircleWinding ⟨fun t ↦ φ (-t), φ.continuous.comp continuous_neg⟩ _ < 0
  rw [Toeplitz.unitCircleWinding_comp_neg h]
  exact neg_lt_zero.mpr hpos

/-- **Remark 2.9**: when `μ ∈ Ω₁` (`wind > 0`), `T(f) - μ I` has non-dense range, its Hilbert
adjoint `(T(f))^*` admits an exponentially decaying eigenvector for `star μ`, and the transposed
operator `tridiagToeplitzOp hk a c b` admits an exponentially decaying eigenvector for `μ`. -/
theorem remark_positive_winding_adjoint_eigenvector {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (hb : ∏ i : Fin k, b i ≠ 0) (hc : ∏ i : Fin k, c i ≠ 0) {μ : ℂ}
    (hμ : μ ∈ omegaLower hk a b c 1) :
    ¬ DenseRange (tridiagToeplitzOp hk a b c -
        μ • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) ∧
    (∃ (y : lp (fun _ : ℕ ↦ ℂ) 2) (ρ C : ℝ),
      y ≠ 0 ∧ (ContinuousLinearMap.adjoint (tridiagToeplitzOp hk a b c)) y = star μ • y ∧
      0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
      (∃ i₀ : ℕ, (∀ i : ℕ, ‖y i‖ ≤ ‖y i₀‖) ∧ 0 < ‖y i₀‖ ∧
        ∀ j : ℕ, ‖y j‖ / ‖y i₀‖ ≤ C * ((j / k + 1 : ℕ) : ℝ) * ρ ^ (j / k)) ∧
      (∀ j : ℕ, 1 ≤ j →
        ‖y (j - 1)‖ / (⨆ i : ℕ, ‖y i‖) ≤
          C * ((Nat.ceil ((j : ℝ) / (k : ℝ)) : ℕ) : ℝ) *
            ρ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1))) ∧
    (∃ (w : lp (fun _ : ℕ ↦ ℂ) 2) (ρ C : ℝ),
      w ≠ 0 ∧ tridiagToeplitzOp hk a c b w = μ • w ∧
      0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
      (∃ i₀ : ℕ, (∀ i : ℕ, ‖w i‖ ≤ ‖w i₀‖) ∧ 0 < ‖w i₀‖ ∧
        ∀ j : ℕ, ‖w j‖ / ‖w i₀‖ ≤ C * ((j / k + 1 : ℕ) : ℝ) * ρ ^ (j / k)) ∧
      (∀ j : ℕ, 1 ≤ j →
        ‖w (j - 1)‖ / (⨆ i : ℕ, ‖w i‖) ≤
          C * ((Nat.ceil ((j : ℝ) / (k : ℝ)) : ℕ) : ℝ) *
            ρ ^ (Nat.ceil ((j : ℝ) / (k : ℝ)) - 1))) := by
  have hstar_b : ∏ i : Fin k, (star ∘ b) i ≠ 0 := by
    simpa [Function.comp_apply, star_prod] using star_ne_zero.mpr hb
  have hstar_c : ∏ i : Fin k, (star ∘ c) i ≠ 0 := by
    simpa [Function.comp_apply, star_prod] using star_ne_zero.mpr hc
  have hμ_adj := star_mem_omegaUpper_of_mem_omegaLower hk a b c hμ
  have hμ_adj_ess : star μ ∉ ContinuousLinearMap.essentialSpectrum ℂ
      (tridiagToeplitzOp hk (star ∘ a) (star ∘ c) (star ∘ b)) := by
    rw [essentialSpectrum_tridiagToeplitzOp, mem_sigmaDet_iff]; push Not
    obtain ⟨h, _⟩ := (mem_omegaUpper_iff).mp hμ_adj
    simpa [tridiagSymbolScaledCircle_one] using h
  obtain ⟨y, ρ₁, C₁, hy_ne, hy_eig, hρ₁₀, hρ₁₁, hC₁, hy_bd0, hy_bd1⟩ :=
    thm_exponential_decay_k_operators hk (star ∘ a) (star ∘ c) (star ∘ b) hstar_c hstar_b
      hμ_adj_ess hμ_adj
  have hy_adj : (ContinuousLinearMap.adjoint (tridiagToeplitzOp hk a b c)) y = star μ • y := by
    rwa [adjoint_tridiagToeplitzOp]
  have hμ_tr := mem_omegaUpper_transpose_of_mem_omegaLower hk a b c hμ
  have hμ_tr_ess : μ ∉ ContinuousLinearMap.essentialSpectrum ℂ (tridiagToeplitzOp hk a c b) := by
    rw [essentialSpectrum_tridiagToeplitzOp, mem_sigmaDet_iff]; push Not
    obtain ⟨h, _⟩ := (mem_omegaUpper_iff).mp hμ_tr
    simpa [tridiagSymbolScaledCircle_one] using h
  obtain ⟨w, ρ₂, C₂, hw_ne, hw_eig, hρ₂₀, hρ₂₁, hC₂, hw_bd0, hw_bd1⟩ :=
    thm_exponential_decay_k_operators hk a c b hc hb hμ_tr_ess hμ_tr
  refine ⟨fun hdense ↦ hy_ne ?_,
    ⟨y, ρ₁, C₁, hy_ne, hy_adj, hρ₁₀, hρ₁₁, hC₁, hy_bd0, hy_bd1⟩,
    ⟨w, ρ₂, C₂, hw_ne, hw_eig, hρ₂₀, hρ₂₁, hC₂, hw_bd0, hw_bd1⟩⟩
  let Tμ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    tridiagToeplitzOp hk a b c - μ • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
  have horth : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2, ⟪Tμ x, y⟫_ℂ = 0 := fun x ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    have hadj : ContinuousLinearMap.adjoint Tμ y = 0 := by
      have hadj_y : ContinuousLinearMap.adjoint Tμ y =
          ContinuousLinearMap.adjoint (tridiagToeplitzOp hk a b c) y - star μ • y := by
        refine ext_inner_left ℂ fun z ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_right, inner_sub_right,
          ContinuousLinearMap.adjoint_inner_right, inner_smul_right]
        change ⟪Tμ z, y⟫_ℂ = ⟪tridiagToeplitzOp hk a b c z, y⟫_ℂ - star μ * ⟪z, y⟫_ℂ
        rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left]
        simp
      rw [hadj_y, hy_adj, sub_self]
    rw [hadj, inner_zero_right]
  have hcl : closure (Set.range Tμ) ⊆ {v : lp (fun _ : ℕ ↦ ℂ) 2 | ⟪v, y⟫_ℂ = 0} :=
    closure_minimal (by rintro _ ⟨x, rfl⟩; exact horth x)
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  exact inner_self_eq_zero.mp (hcl (hdense.closure_eq ▸ Set.mem_univ y))

end Papers.arxiv_2401_12626
end
