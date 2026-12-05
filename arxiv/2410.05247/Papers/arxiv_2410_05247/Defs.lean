module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Morozov, Dmitry Zheltkov,
   Alexander Osinsky, "Accelerated alternating minimization algorithm for low-rank
   approximations in the Chebyshev norm", arXiv:2410.05247 (v1),
   https://arxiv.org/abs/2410.05247. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevMatrix
public import PaperLib.NumericalAnalysis.Approximation.DzyadykFormula
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Shared Definitions for `arXiv:2410.05247`

Core definitions and foundational properties for Morozov–Zheltkov–Osinsky,
*Accelerated alternating minimization algorithm for low-rank approximations in the Chebyshev norm*:

* `AlternatingSigns`: strict sign alternation of a finite real sequence.
* `phi`, `psi`: row-wise and column-wise best uniform approximation operators.
* `amStep`, `amV`, `amU`, `IsAMCorrect`, `IsAlternatingMinimization`, `amLimitError`: the
  alternating minimization method (`definition:alternating_minimization`) and its limit error
  `E(A, V)`.
* `activeSet`, `activeRows`, `activeCols`, `HasTwoWayAlternance`: the active residual sets
  `S(A, U, V)`, `𝓘(A, U, V)`, `𝓙(A, U, V)` and the notion of a `2`-way alternance of rank `r`
  (`definition:alternance_rank_r`).
-/

public section

namespace Papers.arxiv_2410_05247

open scoped Matrix Matrix.Norms.Elementwise

/-! ### Elementwise matrix Chebyshev norm utilities -/

/-- Row `ℓ_∞` norm is bounded by the Chebyshev matrix norm. -/
theorem norm_row_le_matrixNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ‖A i‖ ≤ ‖A‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg A)]
  intro j
  exact Matrix.norm_apply_le_norm A (i := i) (j := j)

/-- Column `ℓ_∞` norm is bounded by the Chebyshev matrix norm. -/
theorem norm_col_le_matrixNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    ‖fun i ↦ A i j‖ ≤ ‖A‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg A)]
  intro i
  exact Matrix.norm_apply_le_norm A (i := i) (j := j)

/-- A nonempty real matrix attains its Chebyshev norm at some entry. -/
theorem exists_entry_abs_eq_matrixNorm {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (i : Fin m) (j : Fin n), |A i j| = ‖A‖ := by
  have hne : (Finset.univ : Finset (Fin m × Fin n)).Nonempty :=
    ⟨(⟨0, hm⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
  obtain ⟨⟨i, j⟩, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun p : Fin m × Fin n ↦ |A p.1 p.2|) hne
  refine ⟨i, j, le_antisymm
    (by simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_norm A (i := i) (j := j)) ?_⟩
  rw [Matrix.norm_le_iff (abs_nonneg _)]
  intro i' j'
  simpa [Real.norm_eq_abs] using hmax (i', j') (Finset.mem_univ _)

/-- Row `i` of the low-rank residual `A - U * Vᵀ` equals `A i - V *ᵥ U i`. -/
theorem sub_mul_transpose_row {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (i : Fin m) :
    (A - U * Vᵀ) i = A i - V *ᵥ U i := by
  ext j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Pi.sub_apply,
    Matrix.mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Column `j` of the low-rank residual `A - U * Vᵀ` equals `Aᵀ j - U *ᵥ V j`. -/
theorem sub_mul_transpose_col {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (j : Fin n) :
    (fun i ↦ (A - U * Vᵀ) i j) = Aᵀ j - U *ᵥ V j := by
  ext i
  simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]

/-- If `r < A.rank`, then every rank-`r` approximation `U * Vᵀ` has strictly positive Chebyshev
residual norm. -/
theorem matrixNorm_sub_mul_transpose_pos_of_rank_lt {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hr : r < A.rank)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) :
    0 < ‖A - U * Vᵀ‖ := by
  rw [norm_pos_iff, sub_ne_zero]
  intro hEq
  have hle : (U * Vᵀ).rank ≤ r :=
    (Matrix.rank_mul_le_left U Vᵀ).trans (Matrix.rank_le_width U)
  rw [hEq] at hr
  omega

/-- If `0 < V.uniformApproxError (A i)`, then row `A i` does not lie in the column space of `V`. -/
theorem not_mem_range_mulVec_of_norm_row_pos {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {V : Matrix (Fin n) (Fin r) ℝ} {i : Fin m}
    (hpos : 0 < V.uniformApproxError (A i)) :
    A i ∉ Set.range V.mulVec :=
  (Matrix.uniformApproxError_pos_iff (V := V) (a := A i)).mp hpos

/-! ### Alternating sign sequences -/

/-- Multiplicativity of `Real.sign`. -/
theorem real_sign_mul (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [Real.sign_of_neg ha, Real.sign_of_neg hb, Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb)]
    norm_num
  · simp
  · rw [Real.sign_of_neg ha, Real.sign_of_pos hb, Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb)]
    norm_num
  · simp
  · simp
  · simp
  · rw [Real.sign_of_pos ha, Real.sign_of_neg hb, Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb)]
    norm_num
  · simp
  · rw [Real.sign_of_pos ha, Real.sign_of_pos hb, Real.sign_of_pos (mul_pos ha hb)]
    norm_num

/-- A sequence `x : Fin k → ℝ` has *alternating signs* if every entry is nonzero and its signs
strictly alternate: `∃ σ ∈ {-1, 1}, ∀ j, sign (x j) = σ * (-1) ^ j`. -/
def AlternatingSigns {k : ℕ} (x : Fin k → ℝ) : Prop :=
  ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ j : Fin k, Real.sign (x j) = σ * (-1 : ℝ) ^ (j : ℕ)

/-- Definitional unfolding of `AlternatingSigns`. -/
theorem alternatingSigns_def {k : ℕ} (x : Fin k → ℝ) :
    AlternatingSigns x ↔
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ j : Fin k, Real.sign (x j) = σ * (-1 : ℝ) ^ (j : ℕ) := by
  rfl

/-- Every coordinate of an alternating-sign sequence is nonzero. -/
theorem AlternatingSigns.ne_zero {k : ℕ} {x : Fin k → ℝ} (hx : AlternatingSigns x) (j : Fin k) :
    x j ≠ 0 := by
  obtain ⟨σ, hσ, hsign⟩ := hx
  intro h0
  have hj := hsign j
  rw [h0, Real.sign_zero] at hj
  have hpow : (-1 : ℝ) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
  rcases hσ with rfl | rfl
  · exact hpow (by simpa using hj.symm)
  · exact hpow (by linarith [show (-1 : ℝ) * (-1 : ℝ) ^ (j : ℕ) = -((-1 : ℝ) ^ (j : ℕ)) by ring])

/-- Pairwise product characterization of alternating signs (`appendix.tex:157`):
for a nonempty sequence `x : Fin (n + 1) → ℝ`, `AlternatingSigns x` holds iff
`sign (x i * x j) = (-1) ^ (i + j)` for all `i, j`. -/
theorem alternatingSigns_iff_sign_mul {n : ℕ} {x : Fin (n + 1) → ℝ} :
    AlternatingSigns x ↔
      ∀ i j : Fin (n + 1), Real.sign (x i * x j) = (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) := by
  constructor
  · rintro ⟨σ, hσ, hsign⟩ i j
    rw [real_sign_mul, hsign i, hsign j]
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    calc (σ * (-1 : ℝ) ^ (i : ℕ)) * (σ * (-1 : ℝ) ^ (j : ℕ))
        = (σ * σ) * ((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (j : ℕ)) := by ring
      _ = (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) := by rw [hσ2, one_mul, pow_add]
  · intro h
    have h00 := h 0 0
    simp only [Fin.val_zero, add_zero, pow_zero] at h00
    have hx0 : x 0 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, Real.sign_zero] at h00
      norm_num at h00
    refine ⟨Real.sign (x 0), ?_, ?_⟩
    · rcases lt_or_gt_of_ne hx0 with hneg | hpos
      · right; exact Real.sign_of_neg hneg
      · left; exact Real.sign_of_pos hpos
    · intro j
      have h0j := h 0 j
      rw [real_sign_mul, Fin.val_zero, zero_add] at h0j
      have hsq : Real.sign (x 0) * Real.sign (x 0) = 1 := by
        rw [← real_sign_mul]
        exact h00
      calc Real.sign (x j)
          = (Real.sign (x 0) * Real.sign (x 0)) * Real.sign (x j) := by rw [hsq, one_mul]
        _ = Real.sign (x 0) * (Real.sign (x 0) * Real.sign (x j)) := by ring
        _ = Real.sign (x 0) * (-1 : ℝ) ^ (j : ℕ) := by rw [h0j]

/-- Adjacent-product characterization of `AlternatingSigns`. -/
theorem alternatingSigns_iff_adj_neg {k : ℕ} {x : Fin k → ℝ} :
    AlternatingSigns x ↔
      (∀ j : Fin k, x j ≠ 0) ∧
        ∀ (j : Fin k) (hj : (j : ℕ) + 1 < k), x j * x ⟨(j : ℕ) + 1, hj⟩ < 0 := by
  constructor
  · intro hx
    refine ⟨hx.ne_zero, ?_⟩
    obtain ⟨σ, hσ, hsign⟩ := hx
    intro j hj
    have hmul : Real.sign (x j * x ⟨(j : ℕ) + 1, hj⟩) = -1 := by
      rw [real_sign_mul, hsign j, hsign ⟨(j : ℕ) + 1, hj⟩]
      have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have hpow : (-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ ((j : ℕ) + 1) = -1 := by
        rw [pow_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
        norm_num
      calc (σ * (-1 : ℝ) ^ (j : ℕ)) * (σ * (-1 : ℝ) ^ ((j : ℕ) + 1))
          = (σ * σ) * ((-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ ((j : ℕ) + 1)) := by ring
        _ = -1 := by rw [hσ2, hpow, one_mul]
    by_contra hge
    push Not at hge
    rcases lt_or_eq_of_le hge with hpos | hzero
    · rw [Real.sign_of_pos hpos] at hmul; norm_num at hmul
    · rw [← hzero, Real.sign_zero] at hmul; norm_num at hmul
  · rintro ⟨hne, hadj⟩
    cases k with
    | zero => exact ⟨1, Or.inl rfl, fun j ↦ Fin.elim0 j⟩
    | succ n =>
      refine ⟨Real.sign (x 0), ?_, ?_⟩
      · rcases lt_or_gt_of_ne (hne 0) with hneg | hpos
        · right; exact Real.sign_of_neg hneg
        · left; exact Real.sign_of_pos hpos
      · intro j
        induction j using Fin.induction with
        | zero => simp
        | succ i ih =>
          have hstep : Real.sign (x i.castSucc * x i.succ) = -1 :=
            Real.sign_of_neg (hadj i.castSucc i.succ.isLt)
          rw [real_sign_mul] at hstep
          have hsi_sq : Real.sign (x i.castSucc) * Real.sign (x i.castSucc) = 1 := by
            rcases lt_or_gt_of_ne (hne i.castSucc) with hneg | hpos
            · rw [Real.sign_of_neg hneg]; norm_num
            · rw [Real.sign_of_pos hpos]; norm_num
          calc Real.sign (x i.succ)
              = (Real.sign (x i.castSucc) * Real.sign (x i.castSucc)) * Real.sign (x i.succ) := by
                rw [hsi_sq, one_mul]
            _ = Real.sign (x i.castSucc) * (Real.sign (x i.castSucc) * Real.sign (x i.succ)) := by
                ring
            _ = Real.sign (x i.castSucc) * (-1) := by rw [hstep]
            _ = Real.sign (x 0) * (-1 : ℝ) ^ (i.succ : ℕ) := by
                rw [ih, Fin.val_castSucc, Fin.val_succ, pow_succ]
                ring

/-- Multiplying every coordinate by a nonzero constant preserves `AlternatingSigns`. -/
theorem alternatingSigns_smul_iff {k : ℕ} {c : ℝ} (hc : c ≠ 0) {x : Fin k → ℝ} :
    AlternatingSigns (c • x) ↔ AlternatingSigns x := by
  have hc_sign : Real.sign c = 1 ∨ Real.sign c = -1 := by
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · right; exact Real.sign_of_neg hneg
    · left; exact Real.sign_of_pos hpos
  constructor <;> rintro ⟨σ, hσ, hsign⟩
  · refine ⟨Real.sign c * σ, ?_, fun j ↦ ?_⟩
    · rcases hc_sign with h1 | h1 <;> rcases hσ with h2 | h2 <;> simp [h1, h2]
    · have hj := hsign j
      simp only [Pi.smul_apply, smul_eq_mul] at hj
      rw [real_sign_mul] at hj
      have hsq : Real.sign c * Real.sign c = 1 := by rcases hc_sign with h | h <;> simp [h]
      calc Real.sign (x j)
          = (Real.sign c * Real.sign c) * Real.sign (x j) := by rw [hsq, one_mul]
        _ = Real.sign c * (Real.sign c * Real.sign (x j)) := by ring
        _ = Real.sign c * σ * (-1 : ℝ) ^ (j : ℕ) := by rw [hj]; ring
  · refine ⟨Real.sign c * σ, ?_, fun j ↦ ?_⟩
    · rcases hc_sign with h1 | h1 <;> rcases hσ with h2 | h2 <;> simp [h1, h2]
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [real_sign_mul, hsign j]
      ring

/-- Pointwise multiplication by strictly positive scalars preserves `AlternatingSigns`. -/
theorem alternatingSigns_mul_pos_iff {k : ℕ} {x c : Fin k → ℝ} (hc : ∀ j, 0 < c j) :
    AlternatingSigns (fun j ↦ x j * c j) ↔ AlternatingSigns x := by
  have hsign : ∀ j, Real.sign (x j * c j) = Real.sign (x j) := fun j ↦ by
    rw [real_sign_mul, Real.sign_of_pos (hc j), mul_one]
  simp only [alternatingSigns_def, hsign]

/-! ### Alternating minimization operators `phi`, `psi`, and iterates -/

/-- Row-wise best uniform approximation operator `φ(A, V)` (`alternance.tex:20`), whose `i`-th row
minimizes `‖A i - V *ᵥ x‖` over `x : Fin r → ℝ`. -/
noncomputable def phi {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  Matrix.of fun i ↦ V.bestUniformApprox (A i)

/-- Definitional unfolding of `phi`. -/
theorem phi_def {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) :
    phi A V = Matrix.of fun i ↦ V.bestUniformApprox (A i) := by
  rfl

/-- Row `i` of `phi A V` is `V.bestUniformApprox (A i)`. -/
@[simp]
theorem phi_row {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (i : Fin m) :
    phi A V i = V.bestUniformApprox (A i) := by
  rfl

/-- Column-wise best uniform approximation operator `ψ(A, U)` (`alternance.tex:22`), whose `j`-th
row minimizes `‖Aᵀ j - U *ᵥ x‖` over `x : Fin r → ℝ`. -/
noncomputable def psi {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  phi Aᵀ U

/-- Definitional unfolding of `psi`. -/
theorem psi_def {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) :
    psi A U = phi Aᵀ U := by
  rfl

/-- Row `j` of `psi A U` is `U.bestUniformApprox (Aᵀ j)`. -/
@[simp]
theorem psi_row {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (j : Fin n) :
    psi A U j = U.bestUniformApprox (Aᵀ j) := by
  rfl

/-- `phi A V` minimizes `‖A - U * Vᵀ‖` over all `U : Matrix (Fin m) (Fin r) ℝ`. -/
theorem norm_sub_phi_mul_transpose_le {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) :
    ‖A - phi A V * Vᵀ‖ ≤ ‖A - U * Vᵀ‖ := by
  rw [Matrix.norm_le_iff (norm_nonneg _)]
  intro i j
  have h1 : ‖(A - phi A V * Vᵀ) i j‖ ≤ ‖(A - phi A V * Vᵀ) i‖ :=
    norm_le_pi_norm ((A - phi A V * Vᵀ) i) j
  have h2 : ‖(A - phi A V * Vᵀ) i‖ = ‖A i - V *ᵥ V.bestUniformApprox (A i)‖ := by
    rw [sub_mul_transpose_row, phi_row]
  have hopt : ‖A i - V *ᵥ V.bestUniformApprox (A i)‖ ≤ ‖A i - V *ᵥ U i‖ :=
    (Matrix.isBestUniformApprox_iff (V := V) (a := A i)
      (u := V.bestUniformApprox (A i))).mp (Matrix.isBestUniformApprox_bestUniformApprox V (A i))
      (U i)
  have hrow : ‖A i - V *ᵥ U i‖ ≤ ‖A - U * Vᵀ‖ := by
    rw [← sub_mul_transpose_row]
    exact norm_row_le_matrixNorm _ i
  exact ((h1.trans h2.le).trans hopt).trans hrow

/-- `psi A U` minimizes `‖A - U * Vᵀ‖` over all `V : Matrix (Fin n) (Fin r) ℝ`. -/
theorem norm_sub_mul_psi_transpose_le {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) :
    ‖A - U * (psi A U)ᵀ‖ ≤ ‖A - U * Vᵀ‖ := by
  have h := norm_sub_phi_mul_transpose_le Aᵀ V U
  have h1 : (A - U * (psi A U)ᵀ)ᵀ = Aᵀ - phi Aᵀ U * Uᵀ := by
    simp [psi_def, Matrix.transpose_sub, Matrix.transpose_mul]
  have h2 : (A - U * Vᵀ)ᵀ = Aᵀ - V * Uᵀ := by
    simp [Matrix.transpose_sub, Matrix.transpose_mul]
  rw [← Matrix.norm_transpose (A - U * (psi A U)ᵀ), h1,
    ← Matrix.norm_transpose (A - U * Vᵀ), h2]
  exact h

/-- Scaling homogeneity of `phi` for Chebyshev `V` and nonzero `α`. -/
theorem phi_smul {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {V : Matrix (Fin n) (Fin r) ℝ} (hV : V.IsChebyshev) {α : ℝ} (hα : α ≠ 0) :
    phi A (α • V) = α⁻¹ • phi A V := by
  ext i k
  have h := hV.bestUniformApprox_smul (A i) hα
  exact congr_fun h k

/-- Scaling homogeneity of `psi` for Chebyshev `U` and nonzero `α`. -/
theorem psi_smul {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : U.IsChebyshev) {α : ℝ} (hα : α ≠ 0) :
    psi A (α • U) = α⁻¹ • psi A U :=
  phi_smul Aᵀ hU hα

/-- Continuity of `V ↦ phi A V` at any Chebyshev matrix `V`. -/
theorem continuousAt_phi {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {V : Matrix (Fin n) (Fin r) ℝ} (hV : V.IsChebyshev) :
    ContinuousAt (phi A) V := by
  have hpi : ContinuousAt (fun W : Matrix (Fin n) (Fin r) ℝ ↦ fun i : Fin m ↦
      W.bestUniformApprox (A i)) V := by
    rw [continuousAt_pi]
    intro i
    have hcont : ContinuousAt
        (fun p : Matrix (Fin n) (Fin r) ℝ × (Fin n → ℝ) ↦ Matrix.bestUniformApprox p.1 p.2)
        (V, A i) :=
      Matrix.continuousAt_bestUniformApprox hV (A i)
    have hpair : ContinuousAt (fun W : Matrix (Fin n) (Fin r) ℝ ↦ (W, A i)) V :=
      continuousAt_id.prodMk continuousAt_const
    exact ContinuousAt.comp (f := fun W : Matrix (Fin n) (Fin r) ℝ ↦ (W, A i))
      (g := fun p : Matrix (Fin n) (Fin r) ℝ × (Fin n → ℝ) ↦ Matrix.bestUniformApprox p.1 p.2)
      hcont hpair
  exact hpi

/-- Continuity of `U ↦ psi A U` at any Chebyshev matrix `U`. -/
theorem continuousAt_psi {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : U.IsChebyshev) :
    ContinuousAt (psi A) U :=
  continuousAt_phi Aᵀ hU

/-- One full iteration `V ↦ ψ(A, φ(A, V))` of alternating minimization. -/
noncomputable def amStep {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  psi A (phi A V)

/-- Definitional unfolding of `amStep`. -/
theorem amStep_def {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) :
    amStep A V = psi A (phi A V) := by
  rfl

/-- Sequence `V^{(t)}` generated by alternating minimization starting from `V0`. -/
noncomputable def amV {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ) (t : ℕ) : Matrix (Fin n) (Fin r) ℝ :=
  (amStep A)^[t] V0

/-- Sequence `U^{(t+1)} = φ(A, V^{(t)})` generated by alternating minimization starting from
`V0`. -/
noncomputable def amU {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ) (t : ℕ) : Matrix (Fin m) (Fin r) ℝ :=
  phi A (amV A V0 t)

/-- Base case `amV A V0 0 = V0`. -/
@[simp]
theorem amV_zero {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ) : amV A V0 0 = V0 := by
  rfl

/-- Recurrence `amV A V0 (t + 1) = psi A (amU A V0 t)`. -/
theorem amV_succ {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ) (t : ℕ) :
    amV A V0 (t + 1) = psi A (amU A V0 t) := by
  simp [amV, amU, amStep, Function.iterate_succ_apply']

/-- Definitional relation `amU A V0 t = phi A (amV A V0 t)`. -/
theorem amU_eq {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ) (t : ℕ) :
    amU A V0 t = phi A (amV A V0 t) := by
  rfl

/-- Base case `amU A V0 0 = phi A V0`. -/
@[simp]
theorem amU_zero {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ) : amU A V0 0 = phi A V0 := by
  rfl

/-- Shift identity for `amV`: advancing by `s` then `t` equals `amV A V0 (t + s)`. -/
theorem amV_add {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ) (s t : ℕ) :
    amV A (amV A V0 s) t = amV A V0 (t + s) := by
  simp [amV, Function.iterate_add_apply]

/-- Shift identity for `amU`. -/
theorem amU_add {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ) (s t : ℕ) :
    amU A (amV A V0 s) t = amU A V0 (t + s) := by
  rw [amU_eq, amV_add, ← amU_eq]

/-- Alternating minimization starting from `V0` is *correct* if every generated matrix `V^{(t)}`
and `U^{(t+1)}` is Chebyshev (`alternance.tex:40, 75`). -/
def IsAMCorrect {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  ∀ t : ℕ, (amV A V0 t).IsChebyshev ∧ (amU A V0 t).IsChebyshev

/-- Definitional unfolding of `IsAMCorrect`. -/
theorem isAMCorrect_def {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ) :
    IsAMCorrect A V0 ↔ ∀ t : ℕ, (amV A V0 t).IsChebyshev ∧ (amU A V0 t).IsChebyshev := by
  rfl

/-- Relational definition of the alternating minimization method
(`definition:alternating_minimization`, `alternance.tex:28-38`), indexed by `t : ℕ` so that
`U t` denotes `U^{(t+1)} = φ(A, V^{(t)})` and `V (t + 1) = ψ(A, U^{(t+1)})`. -/
def IsAlternatingMinimization {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ)
    (U : ℕ → Matrix (Fin m) (Fin r) ℝ) (V : ℕ → Matrix (Fin n) (Fin r) ℝ) : Prop :=
  V0.IsChebyshev ∧ V 0 = V0 ∧
    (∀ t : ℕ, U t = phi A (V t) ∧ V (t + 1) = psi A (U t)) ∧
    (∀ t : ℕ, (U t).IsChebyshev ∧ (V t).IsChebyshev)

/-- Equivalence between `IsAlternatingMinimization` and `IsAMCorrect` with `amU`/`amV`. -/
theorem isAlternatingMinimization_iff {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ)
    (U : ℕ → Matrix (Fin m) (Fin r) ℝ) (V : ℕ → Matrix (Fin n) (Fin r) ℝ) :
    IsAlternatingMinimization A V0 U V ↔
      IsAMCorrect A V0 ∧ U = amU A V0 ∧ V = amV A V0 := by
  constructor
  · rintro ⟨_, hV0, hrec, hcheb⟩
    have hVeq : ∀ t, V t = amV A V0 t := by
      intro t
      induction t with
      | zero => exact hV0
      | succ t ih => rw [(hrec t).2, (hrec t).1, ih, amV_succ, amU_eq]
    have hUeq : ∀ t, U t = amU A V0 t := fun t ↦ by rw [(hrec t).1, hVeq t, amU_eq]
    refine ⟨fun t ↦ ?_, funext hUeq, funext hVeq⟩
    rw [← hVeq t, ← hUeq t]
    exact ⟨(hcheb t).2, (hcheb t).1⟩
  · rintro ⟨hcorr, rfl, rfl⟩
    refine ⟨(hcorr 0).1, rfl, fun t ↦ ⟨rfl, amV_succ A V0 t⟩,
      fun t ↦ ⟨(hcorr t).2, (hcorr t).1⟩⟩

/-- Correctness is preserved under advancing by one alternating-minimization step. -/
theorem IsAMCorrect.step {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {V0 : Matrix (Fin n) (Fin r) ℝ} (h : IsAMCorrect A V0) :
    IsAMCorrect A (amStep A V0) := by
  intro t
  have h1 : amV A (amStep A V0) t = amV A V0 (t + 1) := by
    simp [amV, Function.iterate_succ_apply]
  have h2 : amU A (amStep A V0) t = amU A V0 (t + 1) := by
    rw [amU_eq, h1, ← amU_eq]
  rw [h1, h2]
  exact h (t + 1)

/-- Scaling homogeneity of the full alternating-minimization sequences under `V0 ↦ α • V0`. -/
theorem IsAMCorrect.amV_smul_and_amU_smul {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {V0 : Matrix (Fin n) (Fin r) ℝ} (h : IsAMCorrect A V0) {α : ℝ} (hα : α ≠ 0) (t : ℕ) :
    amV A (α • V0) t = α • amV A V0 t ∧ amU A (α • V0) t = α⁻¹ • amU A V0 t := by
  induction t with
  | zero =>
    refine ⟨rfl, ?_⟩
    exact phi_smul A (h 0).1 hα
  | succ t ih =>
    have hVnext : amV A (α • V0) (t + 1) = α • amV A V0 (t + 1) := by
      rw [amV_succ, ih.2, psi_smul A (h t).2 (inv_ne_zero hα), inv_inv, amV_succ]
    refine ⟨hVnext, ?_⟩
    rw [amU_eq, hVnext, phi_smul A (h (t + 1)).1 hα, ← amU_eq]

/-- Correctness is invariant under nonzero scalar scaling of the initial point. -/
theorem IsAMCorrect.smul {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {V0 : Matrix (Fin n) (Fin r) ℝ} (h : IsAMCorrect A V0) {α : ℝ} (hα : α ≠ 0) :
    IsAMCorrect A (α • V0) := by
  intro t
  have heq := h.amV_smul_and_amU_smul hα t
  rw [heq.1, heq.2]
  exact ⟨(h t).1.smul hα, (h t).2.smul (inv_ne_zero hα)⟩

/-- Limit approximation error `E(A, V0) = inf_t ‖A - U^{(t+1)} (V^{(t+1)})ᵀ‖`
(`alternance.tex:71`). -/
noncomputable def amLimitError {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  ⨅ t : ℕ, ‖A - amU A V0 t * (amV A V0 (t + 1))ᵀ‖

/-- Definitional unfolding of `amLimitError`. -/
theorem amLimitError_def {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V0 : Matrix (Fin n) (Fin r) ℝ) :
    amLimitError A V0 = ⨅ t : ℕ, ‖A - amU A V0 t * (amV A V0 (t + 1))ᵀ‖ := by
  rfl

/-! ### Active sets and `2`-way alternance of rank `r` -/

/-- The active residual index set `S(A, U, V) = {(i, j) | |(A - U Vᵀ)_{ij}| = ‖A - U Vᵀ‖}`
(`alternance.tex:116`). -/
noncomputable def activeSet {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) :
    Finset (Fin m × Fin n) :=
  @Finset.filter (Fin m × Fin n) (fun p ↦ |(A - U * Vᵀ) p.1 p.2| = ‖A - U * Vᵀ‖)
    (Classical.decPred _) Finset.univ

/-- Membership characterization of `activeSet`. -/
theorem mem_activeSet_iff {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    {p : Fin m × Fin n} :
    p ∈ activeSet A U V ↔ |(A - U * Vᵀ) p.1 p.2| = ‖A - U * Vᵀ‖ := by
  simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The set of active row indices `𝓘(A, U, V)` (`alternance.tex:119`). -/
noncomputable def activeRows {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) : Finset (Fin m) :=
  (activeSet A U V).image Prod.fst

/-- Membership characterization of `activeRows`. -/
theorem mem_activeRows_iff {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ} {i : Fin m} :
    i ∈ activeRows A U V ↔ ∃ j : Fin n, (i, j) ∈ activeSet A U V := by
  simp [activeRows]

/-- The set of active column indices `𝓙(A, U, V)` (`alternance.tex:122`). -/
noncomputable def activeCols {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) : Finset (Fin n) :=
  (activeSet A U V).image Prod.snd

/-- Membership characterization of `activeCols`. -/
theorem mem_activeCols_iff {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ} {j : Fin n} :
    j ∈ activeCols A U V ↔ ∃ i : Fin m, (i, j) ∈ activeSet A U V := by
  simp [activeCols]

/-- For nonempty dimensions, `activeSet A U V` is nonempty. -/
theorem activeSet_nonempty {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) : (activeSet A U V).Nonempty := by
  obtain ⟨i, j, hij⟩ := exists_entry_abs_eq_matrixNorm hm hn (A - U * Vᵀ)
  exact ⟨(i, j), mem_activeSet_iff.mpr hij⟩

/-- Transposition swaps the coordinates of `activeSet`. -/
theorem mem_activeSet_transpose_iff {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    {i : Fin m} {j : Fin n} :
    (j, i) ∈ activeSet Aᵀ V U ↔ (i, j) ∈ activeSet A U V := by
  have hT : (A - U * Vᵀ)ᵀ = Aᵀ - V * Uᵀ := by
    simp [Matrix.transpose_sub, Matrix.transpose_mul]
  rw [mem_activeSet_iff, mem_activeSet_iff, ← hT, Matrix.norm_transpose]
  rfl

/-- A triple `(A, U, V)` possesses a *`2`-way alternance of rank `r`*
(`definition:alternance_rank_r`, `alternance.tex:125-152`) if there is a nonempty subset
`𝒜 ⊆ activeSet A U V` such that every `(i, j) ∈ 𝒜` belongs both to a strictly increasing row
selection `I` of length `r + 1` in `𝒜` with alternating `(G_{i_k, j} D_k(U(I)))_k` and to a
strictly increasing column selection `J` of length `r + 1` in `𝒜` with alternating
`(G_{i, j_k} D_k(V(J)))_k`. -/
def HasTwoWayAlternance {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  ∃ 𝒜 : Finset (Fin m × Fin n),
    𝒜.Nonempty ∧
    𝒜 ⊆ activeSet A U V ∧
    ∀ p ∈ 𝒜,
      (∃ I : Fin (r + 1) → Fin m,
        StrictMono I ∧
        p.1 ∈ Set.range I ∧
        (∀ k : Fin (r + 1), (I k, p.2) ∈ 𝒜) ∧
        AlternatingSigns fun k : Fin (r + 1) ↦
          (A - U * Vᵀ) (I k) p.2 * (U.submatrix I id).omitRowDet k) ∧
      (∃ J : Fin (r + 1) → Fin n,
        StrictMono J ∧
        p.2 ∈ Set.range J ∧
        (∀ k : Fin (r + 1), (p.1, J k) ∈ 𝒜) ∧
        AlternatingSigns fun k : Fin (r + 1) ↦
          (A - U * Vᵀ) p.1 (J k) * (V.submatrix J id).omitRowDet k)

/-- Definitional unfolding of `HasTwoWayAlternance`. -/
theorem hasTwoWayAlternance_def {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) :
    HasTwoWayAlternance A U V ↔
      ∃ 𝒜 : Finset (Fin m × Fin n),
        𝒜.Nonempty ∧
        𝒜 ⊆ activeSet A U V ∧
        ∀ p ∈ 𝒜,
          (∃ I : Fin (r + 1) → Fin m,
            StrictMono I ∧
            p.1 ∈ Set.range I ∧
            (∀ k : Fin (r + 1), (I k, p.2) ∈ 𝒜) ∧
            AlternatingSigns fun k : Fin (r + 1) ↦
              (A - U * Vᵀ) (I k) p.2 * (U.submatrix I id).omitRowDet k) ∧
          (∃ J : Fin (r + 1) → Fin n,
            StrictMono J ∧
            p.2 ∈ Set.range J ∧
            (∀ k : Fin (r + 1), (p.1, J k) ∈ 𝒜) ∧
            AlternatingSigns fun k : Fin (r + 1) ↦
              (A - U * Vᵀ) p.1 (J k) * (V.submatrix J id).omitRowDet k) := by
  rfl

end Papers.arxiv_2410_05247
