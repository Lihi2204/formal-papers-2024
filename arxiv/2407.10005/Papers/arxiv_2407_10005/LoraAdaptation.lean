module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Ankit Singh Rawat, Samet
   Oymak, "Fine-grained Analysis of In-context Linear Estimation: Data, Architecture, and
   Beyond", arXiv:2407.10005 (v1), https://arxiv.org/abs/2407.10005. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2407_10005.IndependentData

/-!
# Low-Rank Adaptation (LoRA) under Task Distribution Shift

Formalizes the population risk of low-rank adaptation (LoRA) for one-step preconditioned gradient
descent under shifted independent Gaussian linear data distributions, under standard Lean axioms,
minimizing $\tilde{\mathcal{L}}(W_{\mathrm{lora}}) :=
\mathcal{L}^{\mathrm{new}}(W + W_{\mathrm{lora}})$ over $\mathrm{rank}(W_{\mathrm{lora}}) \le r$.

## Main declarations

* `loraShiftedRisk`, `loraRankSet`, `optLoraRisk`, `loraSubsets`, `loraJointlyDiagRankSet`,
  `pos_eigenvalues_of_posDef_conj_diagonal`, `whitened_old_opt_eq_diagonal`.
* `loraSpectralTerm`, `loraRetainedTerm`, `loraRetainedTerm_eq_min_add_sq`,
  `loraPaperSubsetBound`, `loraRepairedSubsetBound`,
  `loraRepairedSubsetBound_eq_paper_of_unchanged`.
* `loraSubsetDiag`, `loraSubsetUpdate`, `lora_general_upper_bound`,
  `lora_repaired_formula_upper_bound`, `lora_repaired_formula_of_mem_orthogonalGroup`,
  `lora_jointly_diag_min_eq`, `lora_paper_formula_counterexample_fin2`.

## Source correspondence

* `sec/main.tex`: lines 131–140 ("Impact of LoRA",
  `\eqref{formula lora}`).
* `sec/exp.tex`: lines 59–62 (two-phase LoRA experiment and
  exactness under joint diagonalizability).

## Formalization Notes

* In `sec/main.tex` lines 136–139 (`\eqref{formula lora}`), the
  $i \notin \mathcal{I}$ summand in `arXiv:2407.10005v1` uses the old optimal term
  $(\lambda_i + M) / (n + 1 + M / \lambda_i)$ instead of `loraRetainedTerm` at
  $w_i = \lambda_i / ((n + 1)\lambda_i + M)$. For `d = 2, n = 1, r = 1`,
  $\Sigma_x = \Sigma_\beta = I_2$, $\Sigma_\beta^{\mathrm{new}} = \mathrm{diag}(4/3, 2/3)$,
  $\sigma = 0$, $M = 2$, the global minimum of $\mathcal{L}^{\mathrm{new}}$ is $52/35$ and
  `optLoraRisk` at $W_{\mathrm{old}}^\star = \frac{1}{4} I_2$ is $179/120$, whereas literal
  `\eqref{formula lora}` at $\mathcal{I} = \{1\}$ gives $77/60 < 52/35$
  (`lora_paper_formula_counterexample_fin2`). Replacing that summand by `loraRetainedTerm` gives
  `lora_repaired_formula_upper_bound` and `lora_jointly_diag_min_eq`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2407_10005

/-! ### 1. Shifted LoRA risk, rank-constrained sets, and joint diagonalization -/

section LoraDefsAndDiag
variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} (P_new : Measure Ω)
  (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ)

/-- Population squared-error risk $\tilde{\mathcal{L}}(W_{\mathrm{lora}}) =
\mathcal{L}^{\mathrm{new}}(W + W_{\mathrm{lora}})$ of adapting $W$ by $W_{\mathrm{lora}}$. -/
def loraShiftedRisk (W W_lora : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  pgdRisk P_new X x β ξ ξ_query (W + W_lora)
theorem loraShiftedRisk_def (W : Matrix (Fin d) (Fin d) ℝ) :
    loraShiftedRisk P_new X x β ξ ξ_query W =
      fun W_lora ↦ pgdRisk P_new X x β ξ ξ_query (W + W_lora) := by rfl
@[simp, grind =] theorem loraShiftedRisk_apply (W W_lora : Matrix (Fin d) (Fin d) ℝ) :
    loraShiftedRisk P_new X x β ξ ξ_query W W_lora =
      pgdRisk P_new X x β ξ ξ_query (W + W_lora) := by rfl
theorem loraShiftedRisk_nonneg (W W_lora : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ loraShiftedRisk P_new X x β ξ ξ_query W W_lora := by
  rw [loraShiftedRisk_apply]; exact pgdRisk_nonneg ..
theorem loraShiftedRisk_zero (W : Matrix (Fin d) (Fin d) ℝ) :
    loraShiftedRisk P_new X x β ξ ξ_query W 0 = pgdRisk P_new X x β ξ ξ_query W := by simp

/-- Set of $d \times d$ real LoRA update matrices of rank at most $r$. -/
def loraRankSet (d r : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) := {W_lora | W_lora.rank ≤ r}
theorem loraRankSet_def (d r : ℕ) :
    loraRankSet d r = {W_lora : Matrix (Fin d) (Fin d) ℝ | W_lora.rank ≤ r} := by rfl
@[simp, grind =] theorem mem_loraRankSet_iff {r : ℕ} {W_lora : Matrix (Fin d) (Fin d) ℝ} :
    W_lora ∈ loraRankSet d r ↔ W_lora.rank ≤ r := by rfl
theorem zero_mem_loraRankSet (d r : ℕ) : (0 : Matrix (Fin d) (Fin d) ℝ) ∈ loraRankSet d r := by
  simp [Matrix.rank_zero]
theorem loraRankSet_nonempty (d r : ℕ) : (loraRankSet d r).Nonempty :=
  ⟨0, zero_mem_loraRankSet d r⟩
theorem bddBelow_image_loraShiftedRisk (W : Matrix (Fin d) (Fin d) ℝ) (r : ℕ) :
    BddBelow (loraShiftedRisk P_new X x β ξ ξ_query W '' loraRankSet d r) :=
  ⟨0, by rintro _ ⟨_, -, rfl⟩; exact loraShiftedRisk_nonneg ..⟩

/-- Optimal LoRA population risk $\inf_{\mathrm{rank}(W_{\mathrm{lora}}) \le r}
\tilde{\mathcal{L}}(W_{\mathrm{lora}})$ for adapting $W$ with rank budget $r$. -/
def optLoraRisk (W : Matrix (Fin d) (Fin d) ℝ) (r : ℕ) : ℝ :=
  sInf (loraShiftedRisk P_new X x β ξ ξ_query W '' loraRankSet d r)
theorem optLoraRisk_def (W : Matrix (Fin d) (Fin d) ℝ) (r : ℕ) :
    optLoraRisk P_new X x β ξ ξ_query W r =
      sInf (loraShiftedRisk P_new X x β ξ ξ_query W '' loraRankSet d r) := by rfl
theorem optLoraRisk_le (W : Matrix (Fin d) (Fin d) ℝ) {r : ℕ} {W_lora : Matrix (Fin d) (Fin d) ℝ}
    (hW : W_lora ∈ loraRankSet d r) :
    optLoraRisk P_new X x β ξ ξ_query W r ≤ loraShiftedRisk P_new X x β ξ ξ_query W W_lora := by
  rw [optLoraRisk_def]; exact csInf_le (bddBelow_image_loraShiftedRisk ..) ⟨W_lora, hW, rfl⟩
theorem le_optLoraRisk (W : Matrix (Fin d) (Fin d) ℝ) {r : ℕ} {b : ℝ}
    (hb : ∀ W_lora ∈ loraRankSet d r, b ≤ loraShiftedRisk P_new X x β ξ ξ_query W W_lora) :
    b ≤ optLoraRisk P_new X x β ξ ξ_query W r := by
  rw [optLoraRisk_def]
  exact le_csInf ((loraRankSet_nonempty d r).image _) (by rintro _ ⟨_, hW, rfl⟩; exact hb _ hW)
theorem optPgdRisk_le_optLoraRisk (W : Matrix (Fin d) (Fin d) ℝ) (r : ℕ) :
    optPgdRisk P_new X x β ξ ξ_query ≤ optLoraRisk P_new X x β ξ ξ_query W r :=
  le_optLoraRisk P_new X x β ξ ξ_query W fun _ _ ↦ by
    rw [loraShiftedRisk_apply]; exact optPgdRisk_le ..
theorem optLoraRisk_nonneg (W : Matrix (Fin d) (Fin d) ℝ) (r : ℕ) :
    0 ≤ optLoraRisk P_new X x β ξ ξ_query W r :=
  le_optLoraRisk P_new X x β ξ ξ_query W fun _ _ ↦ loraShiftedRisk_nonneg ..

/-- Finite collection of coordinate subsets $I \subseteq \{0, \dots, d - 1\}$ with $|I| \le r$. -/
def loraSubsets (d r : ℕ) : Finset (Finset (Fin d)) :=
  Finset.univ.filter fun I : Finset (Fin d) ↦ I.card ≤ r
theorem loraSubsets_def (d r : ℕ) :
    loraSubsets d r = Finset.univ.filter fun I : Finset (Fin d) ↦ I.card ≤ r := by rfl
@[simp, grind =] theorem mem_loraSubsets_iff {r : ℕ} {I : Finset (Fin d)} :
    I ∈ loraSubsets d r ↔ I.card ≤ r := by simp [loraSubsets]
theorem empty_mem_loraSubsets (d r : ℕ) : (∅ : Finset (Fin d)) ∈ loraSubsets d r := by simp
theorem loraSubsets_nonempty (d r : ℕ) : (loraSubsets d r).Nonempty :=
  ⟨∅, empty_mem_loraSubsets d r⟩

private lemma cfcSqrt_transpose_local (S : Matrix (Fin d) (Fin d) ℝ) :
    (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
private lemma mul_transpose_eq_one_of_transpose_mul {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : Uᵀ * U = 1) : U * Uᵀ = 1 := by
  rwa [← Matrix.mem_orthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
private lemma quad_basis_col_of_conj_diagonal {S U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hU : Uᵀ * U = 1) (hdiag : S = U * Matrix.diagonal lam * Uᵀ) (i : Fin d) :
    let v := U.mulVec (Pi.single i 1); v ≠ 0 ∧ v ⬝ᵥ S.mulVec v = lam i := by
  dsimp only; let e : Fin d → ℝ := Pi.single i 1; let v : Fin d → ℝ := U.mulVec e
  have hUtv : Uᵀ.mulVec v = e := by rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h10 : (1 : ℝ) = 0 := by
      simpa [e] using congrFun (by rw [← hUtv, hv0, Matrix.mulVec_zero] : e = 0) i
    norm_num at h10
  have hvv : v ⬝ᵥ v = 1 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUtv]; simp [e]
  have hde : (Matrix.diagonal lam).mulVec e = lam i • e := by
    ext k; by_cases hki : k = i <;> simp [e, Matrix.mulVec_diagonal, hki]
  have hSv : S.mulVec v = lam i • v := by
    rw [hdiag, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUtv, hde,
      Matrix.mulVec_smul]
  exact ⟨hv_ne, by rw [hSv, dotProduct_smul, smul_eq_mul, hvv, mul_one]⟩
private lemma nonneg_eigenvalues_of_sandwich_conj_diagonal {Sx Sβ U : Matrix (Fin d) (Fin d) ℝ}
    {lam : Fin d → ℝ} (hSβ : Sβ.PosSemidef) (hU : Uᵀ * U = 1)
    (hdiag : CFC.sqrt Sx * Sβ * CFC.sqrt Sx = U * Matrix.diagonal lam * Uᵀ) (i : Fin d) :
    0 ≤ lam i := by
  rw [← (quad_basis_col_of_conj_diagonal hU hdiag i).2, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    cfcSqrt_transpose_local]
  simpa [star_trivial] using
    hSβ.dotProduct_mulVec_nonneg ((CFC.sqrt Sx).mulVec (U.mulVec (Pi.single i 1)))
private lemma pos_eigenvalues_of_sandwich_conj_diagonal {Sx Sβ U : Matrix (Fin d) (Fin d) ℝ}
    {lam : Fin d → ℝ} (hSx : Sx.PosDef) (hSβ : Sβ.PosDef) (hU : Uᵀ * U = 1)
    (hdiag : CFC.sqrt Sx * Sβ * CFC.sqrt Sx = U * Matrix.diagonal lam * Uᵀ) (i : Fin d) :
    0 < lam i := by
  obtain ⟨hv, hval⟩ := quad_basis_col_of_conj_diagonal hU hdiag i
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hSx.isStrictlyPositive.isUnit_cfcSqrt Sx)
  have hRv : (CFC.sqrt Sx).mulVec (U.mulVec (Pi.single i 1)) ≠ 0 := fun h0 ↦ hv <| by
    rw [← Matrix.one_mulVec (U.mulVec _), ← Matrix.nonsing_inv_mul _ hdet,
      ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  rw [← hval, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, cfcSqrt_transpose_local]
  simpa [star_trivial] using hSβ.dotProduct_mulVec_pos hRv

/-- Every diagonal entry $\lambda_i$ in an orthogonal eigendecomposition
$S = U\,\mathrm{diag}(\lambda)\,U^\top$ of a positive-definite matrix $S$ is strictly positive. -/
theorem pos_eigenvalues_of_posDef_conj_diagonal {S U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hS : S.PosDef) (hU : Uᵀ * U = 1) (hdiag : S = U * Matrix.diagonal lam * Uᵀ) (i : Fin d) :
    0 < lam i := by
  obtain ⟨hv, hval⟩ := quad_basis_col_of_conj_diagonal hU hdiag i
  rw [← hval]; simpa [star_trivial] using hS.dotProduct_mulVec_pos hv

private lemma orthogonal_conj_diagonal_mul {U : Matrix (Fin d) (Fin d) ℝ} (hU : Uᵀ * U = 1)
    (f g : Fin d → ℝ) : (U * Matrix.diagonal f * Uᵀ) * (U * Matrix.diagonal g * Uᵀ) =
      U * Matrix.diagonal (fun i ↦ f i * g i) * Uᵀ := by
  calc (U * Matrix.diagonal f * Uᵀ) * (U * Matrix.diagonal g * Uᵀ)
      = U * diagonal f * (Uᵀ * U) * diagonal g * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (diagonal f * diagonal g) * Uᵀ := by
        rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i ↦ f i * g i) * Uᵀ := by rw [Matrix.diagonal_mul_diagonal]
private lemma orthogonal_conj_diagonal_add (U : Matrix (Fin d) (Fin d) ℝ) (f g : Fin d → ℝ) :
    U * Matrix.diagonal f * Uᵀ + U * Matrix.diagonal g * Uᵀ =
      U * Matrix.diagonal (fun i ↦ f i + g i) * Uᵀ := by
  have hd : Matrix.diagonal f + Matrix.diagonal g = Matrix.diagonal (fun i ↦ f i + g i) := by
    ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> ring
  rw [← Matrix.add_mul, ← Matrix.mul_add, hd]
private lemma orthogonal_conj_diagonal_smul (c : ℝ) (U : Matrix (Fin d) (Fin d) ℝ)
    (f : Fin d → ℝ) :
    c • (U * Matrix.diagonal f * Uᵀ) = U * Matrix.diagonal (fun i ↦ c * f i) * Uᵀ := by
  have hd : c • diagonal f = diagonal (fun i ↦ c * f i) := by
    ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, mul_ite, mul_zero]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, hd]
private lemma inv_orthogonal_conj_diagonal {U : Matrix (Fin d) (Fin d) ℝ} {f : Fin d → ℝ}
    (hU : Uᵀ * U = 1) (hf : ∀ i : Fin d, f i ≠ 0) :
    (U * Matrix.diagonal f * Uᵀ)⁻¹ = U * Matrix.diagonal (fun i ↦ (f i)⁻¹) * Uᵀ :=
  Matrix.inv_eq_right_inv <| by
    rw [orthogonal_conj_diagonal_mul hU, show (fun i ↦ f i * (f i)⁻¹) = fun _ ↦ (1 : ℝ) from
      funext fun i ↦ mul_inv_cancel₀ (hf i), Matrix.diagonal_one, Matrix.mul_one,
      mul_transpose_eq_one_of_transpose_mul hU]
private lemma trace_orthogonal_conj_diagonal {U : Matrix (Fin d) (Fin d) ℝ} (hU : Uᵀ * U = 1)
    (f : Fin d → ℝ) : (U * Matrix.diagonal f * Uᵀ).trace = ∑ i : Fin d, f i := by
  rw [Matrix.trace_mul_comm _ Uᵀ, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace_diagonal]

/-- In any orthonormal eigenbasis $U$ diagonalizing the whitened old covariance
$\Sigma = \Sigma_x^{1/2} \Sigma_\beta \Sigma_x^{1/2} = U\,\mathrm{diag}(\lambda)\,U^\top$, the
whitened pretrained optimal matrix $\Sigma_x^{1/2} W_{\mathrm{old}}^\star \Sigma_x^{1/2}$ is
diagonalized in $U$ with eigenvalues $\lambda_i / ((n + 1)\lambda_i + M)$. -/
theorem whitened_old_opt_eq_diagonal {Sx Sβ U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    {σ_old : ℝ} (hSx : Sx.PosDef) (hSβ : Sβ.PosDef) (hU : Uᵀ * U = 1)
    (hS : CFC.sqrt Sx * Sβ * CFC.sqrt Sx = U * Matrix.diagonal lam * Uᵀ) :
    let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx; let M := S.trace + σ_old ^ 2
    let W_old_opt := (CFC.sqrt Sx)⁻¹ * (((n + 1 : ℝ) • 1 + M • S⁻¹)⁻¹) * (CFC.sqrt Sx)⁻¹
    CFC.sqrt Sx * W_old_opt * CFC.sqrt Sx =
      U * Matrix.diagonal (fun i ↦ lam i / (((n : ℝ) + 1) * lam i + M)) * Uᵀ := by
  intro S M W_old_opt
  have hlam_pos : ∀ i, 0 < lam i := pos_eigenvalues_of_sandwich_conj_diagonal hSx hSβ hU hS
  have hM_nn : 0 ≤ M := by
    have htr : S.trace = ∑ i, lam i := by
      change (CFC.sqrt Sx * Sβ * CFC.sqrt Sx).trace = _
      rw [hS, trace_orthogonal_conj_diagonal hU]
    exact add_nonneg (htr ▸ Finset.sum_nonneg fun i _ ↦ (hlam_pos i).le) (sq_nonneg σ_old)
  have hRx_det := (Matrix.isUnit_iff_isUnit_det _).mp (hSx.isStrictlyPositive.isUnit_cfcSqrt Sx)
  have hS_inv : S⁻¹ = U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ := by
    change (CFC.sqrt Sx * Sβ * CFC.sqrt Sx)⁻¹ = _
    rw [hS, inv_orthogonal_conj_diagonal hU (fun i ↦ (hlam_pos i).ne')]
  have h1 : (n + 1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) =
      U * Matrix.diagonal (fun _ ↦ (n : ℝ) + 1) * Uᵀ := by
    rw [← mul_transpose_eq_one_of_transpose_mul hU, show U * Uᵀ =
      U * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Uᵀ by rw [Matrix.diagonal_one, Matrix.mul_one],
      orthogonal_conj_diagonal_smul]; simp
  have hA_ne : ∀ i : Fin d, ((n : ℝ) + 1) + M * (lam i)⁻¹ ≠ 0 := fun i ↦ by
    linarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity,
      mul_nonneg hM_nn (inv_nonneg.mpr (hlam_pos i).le)]
  have hA_inv : (((n + 1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) + M • S⁻¹)⁻¹) =
      U * Matrix.diagonal (fun i ↦ lam i / (((n : ℝ) + 1) * lam i + M)) * Uᵀ := by
    rw [h1, hS_inv, orthogonal_conj_diagonal_smul, orthogonal_conj_diagonal_add,
      inv_orthogonal_conj_diagonal hU hA_ne]; congr 3; ext i
    have hli : lam i ≠ 0 := (hlam_pos i).ne'
    have hden : ((n : ℝ) + 1) * lam i + M ≠ 0 := by
      nlinarith [hlam_pos i, show (0 : ℝ) < (n : ℝ) + 1 by positivity]
    rw [inv_eq_one_div]; field_simp
  simp only [W_old_opt, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hRx_det, Matrix.one_mul]
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hRx_det, Matrix.mul_one, hA_inv]

end LoraDefsAndDiag

/-! ### 2. Per-coordinate summands, completed square, and literal vs. repaired bounds -/

section LoraCoordinateSummands

variable {d : ℕ}

/-- Optimal noiseless per-coordinate risk contribution $(\mu + M) / (n + 1 + M / \mu)$. -/
def loraSpectralTerm (n : ℕ) (M μ : ℝ) : ℝ := (μ + M) / ((n : ℝ) + 1 + M / μ)
theorem loraSpectralTerm_def (n : ℕ) :
    loraSpectralTerm n = fun M μ ↦ (μ + M) / ((n : ℝ) + 1 + M / μ) := by rfl
@[simp, grind =] theorem loraSpectralTerm_apply (n : ℕ) (M μ : ℝ) :
    loraSpectralTerm n M μ = (μ + M) / ((n : ℝ) + 1 + M / μ) := by rfl
theorem loraSpectralTerm_eq_sub (n : ℕ) {M μ : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M) :
    loraSpectralTerm n M μ = μ - (n : ℝ) * μ ^ 2 / (((n : ℝ) + 1) * μ + M) := by
  rw [loraSpectralTerm_apply]; have hμ_ne : μ ≠ 0 := hμ.ne'
  have hden : ((n : ℝ) + 1) * μ + M ≠ 0 := by
    nlinarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity]
  have hden2 : (n : ℝ) + 1 + M / μ ≠ 0 := by
    rw [show (n : ℝ) + 1 + M / μ = (((n : ℝ) + 1) * μ + M) / μ by field_simp]
    exact div_ne_zero hden hμ_ne
  field_simp; ring

/-- Per-coordinate new-distribution risk contribution at retained whitened eigenvalue $w_i$. -/
def loraRetainedTerm (n : ℕ) (M_new μ_new w_i : ℝ) : ℝ :=
  μ_new - 2 * (n : ℝ) * μ_new * w_i + (n : ℝ) * (((n : ℝ) + 1) * μ_new + M_new) * w_i ^ 2
theorem loraRetainedTerm_def (n : ℕ) :
    loraRetainedTerm n = fun M_new μ_new w_i ↦ μ_new - 2 * (n : ℝ) * μ_new * w_i +
      (n : ℝ) * (((n : ℝ) + 1) * μ_new + M_new) * w_i ^ 2 := by rfl
@[simp, grind =] theorem loraRetainedTerm_apply (n : ℕ) (M_new μ_new w_i : ℝ) :
    loraRetainedTerm n M_new μ_new w_i = μ_new - 2 * (n : ℝ) * μ_new * w_i +
      (n : ℝ) * (((n : ℝ) + 1) * μ_new + M_new) * w_i ^ 2 := by rfl

/-- Completed-square identity decomposing `loraRetainedTerm` into `loraSpectralTerm` plus a
nonnegative quadratic mismatch penalty around
$\mu_{\mathrm{new}} / ((n + 1)\mu_{\mathrm{new}} + M_{\mathrm{new}})$. -/
theorem loraRetainedTerm_eq_min_add_sq (n : ℕ) {M_new μ_new : ℝ} (w_i : ℝ)
    (hμ : 0 < μ_new) (hM : 0 ≤ M_new) :
    loraRetainedTerm n M_new μ_new w_i = loraSpectralTerm n M_new μ_new +
      (n : ℝ) * (((n : ℝ) + 1) * μ_new + M_new) *
        (w_i - μ_new / (((n : ℝ) + 1) * μ_new + M_new)) ^ 2 := by
  rw [loraSpectralTerm_eq_sub n hμ hM, loraRetainedTerm_apply]
  have hden : ((n : ℝ) + 1) * μ_new + M_new ≠ 0 := by
    nlinarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity]
  field_simp; ring

/-- Literal coordinate-subset expression combining old `loraSpectralTerm` summands outside $I$
with new `loraSpectralTerm` summands inside $I$. -/
def loraPaperSubsetBound (n : ℕ) (M : ℝ) (lam lam_new : Fin d → ℝ) (I : Finset (Fin d)) : ℝ :=
  (∑ i ∈ Iᶜ, loraSpectralTerm n M (lam i)) + ∑ i ∈ I, loraSpectralTerm n M (lam_new i)
theorem loraPaperSubsetBound_def (n : ℕ) (M : ℝ) (lam lam_new : Fin d → ℝ) :
    loraPaperSubsetBound n M lam lam_new = fun I ↦ (∑ i ∈ Iᶜ, loraSpectralTerm n M (lam i)) +
      ∑ i ∈ I, loraSpectralTerm n M (lam_new i) := by rfl
@[simp, grind =] theorem loraPaperSubsetBound_apply (n : ℕ) (M : ℝ) (lam lam_new : Fin d → ℝ)
    (I : Finset (Fin d)) : loraPaperSubsetBound n M lam lam_new I =
      (∑ i ∈ Iᶜ, loraSpectralTerm n M (lam i)) +
        ∑ i ∈ I, loraSpectralTerm n M (lam_new i) := by rfl

/-- Repaired coordinate-subset bound evaluating `loraRetainedTerm` at the retained pretrained
eigenvalues $\lambda_i / ((n + 1)\lambda_i + M)$ outside $I$ and `loraSpectralTerm` inside $I$. -/
def loraRepairedSubsetBound (n : ℕ) (M : ℝ) (lam lam_new : Fin d → ℝ) (I : Finset (Fin d)) : ℝ :=
  (∑ i ∈ Iᶜ, loraRetainedTerm n M (lam_new i) (lam i / (((n : ℝ) + 1) * lam i + M))) +
    ∑ i ∈ I, loraSpectralTerm n M (lam_new i)
theorem loraRepairedSubsetBound_def (n : ℕ) (M : ℝ) (lam lam_new : Fin d → ℝ) :
    loraRepairedSubsetBound n M lam lam_new = fun I ↦
      (∑ i ∈ Iᶜ, loraRetainedTerm n M (lam_new i) (lam i / (((n : ℝ) + 1) * lam i + M))) +
        ∑ i ∈ I, loraSpectralTerm n M (lam_new i) := by rfl
@[simp, grind =] theorem loraRepairedSubsetBound_apply (n : ℕ) (M : ℝ) (lam lam_new : Fin d → ℝ)
    (I : Finset (Fin d)) : loraRepairedSubsetBound n M lam lam_new I =
      (∑ i ∈ Iᶜ, loraRetainedTerm n M (lam_new i) (lam i / (((n : ℝ) + 1) * lam i + M))) +
        ∑ i ∈ I, loraSpectralTerm n M (lam_new i) := by rfl

/-- When the new eigenvalues agree with the old eigenvalues on all un-updated coordinates
$i \notin I$, `loraRepairedSubsetBound` coincides with `loraPaperSubsetBound`. -/
theorem loraRepairedSubsetBound_eq_paper_of_unchanged (n : ℕ) {M : ℝ} {lam lam_new : Fin d → ℝ}
    {I : Finset (Fin d)} (hM : 0 ≤ M) (hpos : ∀ i ∉ I, 0 < lam_new i)
    (h_eq : ∀ i ∉ I, lam_new i = lam i) :
    loraRepairedSubsetBound n M lam lam_new I = loraPaperSubsetBound n M lam lam_new I := by
  rw [loraRepairedSubsetBound_apply, loraPaperSubsetBound_apply]; congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ∉ I := Finset.mem_compl.mp hi; have hli : lam_new i = lam i := h_eq i hi'
  rw [hli, loraRetainedTerm_eq_min_add_sq n _ (hli ▸ hpos i hi') hM, sub_self]; ring

end LoraCoordinateSummands

/-! ### 3. Explicit subset LoRA update, upper bounds, and jointly-diagonalizable exactness -/

section LoraBoundsAndExactness

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P_new : Measure Ω}
  {Sx Sβ Sβ_new U W : Matrix (Fin d) (Fin d) ℝ} {σ M : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ}
  {x β : Ω → Fin d → ℝ} {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ} {lam lam_new w : Fin d → ℝ}

/-- Whitened diagonal increment updating coordinates $i \in I$ from $w_i$ to
$\lambda_i^{\mathrm{new}} / ((n + 1)\lambda_i^{\mathrm{new}} + M_{\mathrm{new}})$ and $0$
outside $I$. -/
def loraSubsetDiag (n : ℕ) (w lam_new : Fin d → ℝ) (M_new : ℝ) (I : Finset (Fin d)) (i : Fin d) :
    ℝ := if i ∈ I then lam_new i / (((n : ℝ) + 1) * lam_new i + M_new) - w i else 0
theorem loraSubsetDiag_def (n : ℕ) (w lam_new : Fin d → ℝ) (M_new : ℝ) (I : Finset (Fin d)) :
    loraSubsetDiag n w lam_new M_new I = fun i ↦
      if i ∈ I then lam_new i / (((n : ℝ) + 1) * lam_new i + M_new) - w i else 0 := by rfl
@[simp, grind =] theorem loraSubsetDiag_apply (n : ℕ) (w lam_new : Fin d → ℝ) (M_new : ℝ)
    (I : Finset (Fin d)) (i : Fin d) : loraSubsetDiag n w lam_new M_new I i =
      if i ∈ I then lam_new i / (((n : ℝ) + 1) * lam_new i + M_new) - w i else 0 := by rfl

/-- Explicit symmetric LoRA update matrix
$\Sigma_x^{-1/2} U\,\mathrm{diag}(\Delta_I)\,U^\top \Sigma_x^{-1/2}$ of rank at most $|I|$. -/
def loraSubsetUpdate (n : ℕ) (Sx U : Matrix (Fin d) (Fin d) ℝ) (w lam_new : Fin d → ℝ) (M_new : ℝ)
    (I : Finset (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (CFC.sqrt Sx)⁻¹ * (U * Matrix.diagonal (loraSubsetDiag n w lam_new M_new I) * Uᵀ) *
    (CFC.sqrt Sx)⁻¹
theorem loraSubsetUpdate_def (n : ℕ) (Sx U : Matrix (Fin d) (Fin d) ℝ) (w lam_new : Fin d → ℝ)
    (M_new : ℝ) (I : Finset (Fin d)) : loraSubsetUpdate n Sx U w lam_new M_new I =
      (CFC.sqrt Sx)⁻¹ * (U * Matrix.diagonal (loraSubsetDiag n w lam_new M_new I) * Uᵀ) *
        (CFC.sqrt Sx)⁻¹ := by rfl

/-- Every coordinate-subset LoRA update `loraSubsetUpdate` is symmetric. -/
@[simp] theorem transpose_loraSubsetUpdate (n : ℕ) (Sx U : Matrix (Fin d) (Fin d) ℝ)
    (w lam_new : Fin d → ℝ) (M_new : ℝ) (I : Finset (Fin d)) :
    (loraSubsetUpdate n Sx U w lam_new M_new I)ᵀ = loraSubsetUpdate n Sx U w lam_new M_new I := by
  rw [loraSubsetUpdate_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, cfcSqrt_transpose_local, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
  simp only [Matrix.mul_assoc]

/-- The rank of `loraSubsetUpdate` is bounded above by $|I|$. -/
theorem rank_loraSubsetUpdate_le (n : ℕ) (Sx U : Matrix (Fin d) (Fin d) ℝ) (w lam_new : Fin d → ℝ)
    (M_new : ℝ) (I : Finset (Fin d)) :
    (loraSubsetUpdate n Sx U w lam_new M_new I).rank ≤ I.card := by
  classical
  rw [loraSubsetUpdate_def]
  refine ((((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans
    (Matrix.rank_mul_le_left _ _)).trans (Matrix.rank_mul_le_right _ _)).trans ?_
  rw [Matrix.rank_diagonal, Fintype.card_subtype]
  refine Finset.card_le_card fun i hi ↦ ?_
  by_contra hni; exact (Finset.mem_filter.mp hi).2 (by simp [loraSubsetDiag_apply, hni])
theorem loraSubsetUpdate_mem_loraRankSet (n : ℕ) (Sx U : Matrix (Fin d) (Fin d) ℝ)
    (w lam_new : Fin d → ℝ) (M_new : ℝ) {I : Finset (Fin d)} {r : ℕ} (hI : I.card ≤ r) :
    loraSubsetUpdate n Sx U w lam_new M_new I ∈ loraRankSet d r :=
  mem_loraRankSet_iff.mpr ((rank_loraSubsetUpdate_le n Sx U w lam_new M_new I).trans hI)

private lemma whitened_loraSubsetUpdate (hSx : Sx.PosDef) (n : ℕ) (U : Matrix (Fin d) (Fin d) ℝ)
    (w lam_new : Fin d → ℝ) (M_new : ℝ) (I : Finset (Fin d)) :
    CFC.sqrt Sx * loraSubsetUpdate n Sx U w lam_new M_new I * CFC.sqrt Sx =
      U * Matrix.diagonal (loraSubsetDiag n w lam_new M_new I) * Uᵀ := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (hSx.isStrictlyPositive.isUnit_cfcSqrt Sx)
  rw [loraSubsetUpdate_def]; simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, one_mul]
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
private lemma whitened_add_loraSubsetUpdate (hSx : Sx.PosDef)
    (hW : CFC.sqrt Sx * W * CFC.sqrt Sx = U * Matrix.diagonal w * Uᵀ) (n : ℕ) (M_new : ℝ)
    (I : Finset (Fin d)) : CFC.sqrt Sx * (W + loraSubsetUpdate n Sx U w lam_new M_new I) *
      CFC.sqrt Sx = U * Matrix.diagonal (fun i ↦
        if i ∈ I then lam_new i / (((n : ℝ) + 1) * lam_new i + M_new) else w i) * Uᵀ := by
  rw [Matrix.mul_add, Matrix.add_mul, hW, whitened_loraSubsetUpdate hSx,
    orthogonal_conj_diagonal_add]
  congr 3; ext i; by_cases hi : i ∈ I <;> simp [loraSubsetDiag_apply, hi]
private lemma pgdRisk_eq_sum_loraRetainedTerm {W_tot : Matrix (Fin d) (Fin d) ℝ} {v : Fin d → ℝ}
    (hSx : Sx.PosSemidef) (hSβ_new : Sβ_new.PosSemidef)
    (h_new : IsIndependentLinearData P_new Sx Sβ_new σ X x β ξ ξ_query) (hU : Uᵀ * U = 1)
    (hS_new : CFC.sqrt Sx * Sβ_new * CFC.sqrt Sx = U * Matrix.diagonal lam_new * Uᵀ)
    (hW_tot : CFC.sqrt Sx * W_tot * CFC.sqrt Sx = U * Matrix.diagonal v * Uᵀ) :
    pgdRisk P_new X x β ξ ξ_query W_tot = σ ^ 2 + ∑ i : Fin d,
      loraRetainedTerm n ((CFC.sqrt Sx * Sβ_new * CFC.sqrt Sx).trace + σ ^ 2)
        (lam_new i) (v i) := by
  let S_new := CFC.sqrt Sx * Sβ_new * CFC.sqrt Sx; let M_new := S_new.trace + σ ^ 2
  have hW_T : (U * Matrix.diagonal v * Uᵀ)ᵀ = U * Matrix.diagonal v * Uᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [pgdRisk_independent_eq hSx hSβ_new h_new W_tot]
  change M_new - 2 * (n : ℝ) * (S_new * (CFC.sqrt Sx * W_tot * CFC.sqrt Sx)).trace +
      (n : ℝ) * (n + 1 : ℝ) * (S_new * ((CFC.sqrt Sx * W_tot * CFC.sqrt Sx)ᵀ *
        (CFC.sqrt Sx * W_tot * CFC.sqrt Sx))).trace +
      (n : ℝ) * M_new * ((CFC.sqrt Sx * W_tot * CFC.sqrt Sx) *
        (CFC.sqrt Sx * W_tot * CFC.sqrt Sx)ᵀ).trace =
      σ ^ 2 + ∑ i : Fin d, loraRetainedTerm n M_new (lam_new i) (v i)
  have hS_eq : S_new = U * Matrix.diagonal lam_new * Uᵀ := hS_new
  have hM_eq : M_new = (∑ i : Fin d, lam_new i) + σ ^ 2 := by
    change S_new.trace + σ ^ 2 = _; rw [hS_eq, trace_orthogonal_conj_diagonal hU]
  rw [hW_tot, hW_T, hS_eq, orthogonal_conj_diagonal_mul hU, orthogonal_conj_diagonal_mul hU,
    orthogonal_conj_diagonal_mul hU, trace_orthogonal_conj_diagonal hU,
    trace_orthogonal_conj_diagonal hU, trace_orthogonal_conj_diagonal hU]
  have hsum : (∑ i : Fin d, loraRetainedTerm n M_new (lam_new i) (v i)) =
      (∑ i : Fin d, lam_new i) - 2 * (n : ℝ) * (∑ i : Fin d, lam_new i * v i) +
        (n : ℝ) * ((n : ℝ) + 1) * (∑ i : Fin d, lam_new i * (v i * v i)) +
        (n : ℝ) * M_new * (∑ i : Fin d, v i * v i) := by
    simp only [loraRetainedTerm_apply, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; linarith [hM_eq]
private lemma eval_loraSubsetUpdate (I : Finset (Fin d)) (hSx : Sx.PosDef)
    (hSβ_new : Sβ_new.PosSemidef)
    (h_new : IsIndependentLinearData P_new Sx Sβ_new σ X x β ξ ξ_query) (hU : Uᵀ * U = 1)
    (hS_new : CFC.sqrt Sx * Sβ_new * CFC.sqrt Sx = U * Matrix.diagonal lam_new * Uᵀ)
    (hW : CFC.sqrt Sx * W * CFC.sqrt Sx = U * Matrix.diagonal w * Uᵀ)
    (hden : ∀ i ∈ I, ((n : ℝ) + 1) * lam_new i +
      ((CFC.sqrt Sx * Sβ_new * CFC.sqrt Sx).trace + σ ^ 2) ≠ 0) :
    let M_new := (CFC.sqrt Sx * Sβ_new * CFC.sqrt Sx).trace + σ ^ 2
    loraShiftedRisk P_new X x β ξ ξ_query W (loraSubsetUpdate n Sx U w lam_new M_new I) =
      σ ^ 2 + (∑ i ∈ Iᶜ, loraRetainedTerm n M_new (lam_new i) (w i)) +
        ∑ i ∈ I, (lam_new i - (n : ℝ) * (lam_new i) ^ 2 /
          (((n : ℝ) + 1) * lam_new i + M_new)) := by
  dsimp only; let M_new := (CFC.sqrt Sx * Sβ_new * CFC.sqrt Sx).trace + σ ^ 2
  rw [loraShiftedRisk_apply, pgdRisk_eq_sum_loraRetainedTerm hSx.posSemidef hSβ_new h_new hU
    hS_new (whitened_add_loraSubsetUpdate hSx hW n M_new I)]
  change σ ^ 2 + ∑ i : Fin d, loraRetainedTerm n M_new (lam_new i) _ = _
  rw [← Finset.sum_compl_add_sum I, ← add_assoc]; congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by simp only [Finset.mem_compl.mp hi, ↓reduceIte]; rfl
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hd := hden i hi; simp only [hi, ↓reduceIte, loraRetainedTerm_apply]; field_simp; ring

/-- General LoRA upper bound for any pretrained matrix $W$ jointly diagonalizable with
$\Sigma_{\mathrm{new}} = \Sigma_x^{1/2} \Sigma_\beta^{\mathrm{new}} \Sigma_x^{1/2}$ in orthonormal
basis $U$, allowing positive-semidefinite $\Sigma_\beta^{\mathrm{new}}$ and label noise $\sigma$
whenever $M_{\mathrm{new}} = \mathrm{tr}(\Sigma_{\mathrm{new}}) + \sigma^2 > 0$. -/
theorem lora_general_upper_bound {I : Finset (Fin d)} {r : ℕ}
    (hSx : Sx.PosDef) (hSβ_new : Sβ_new.PosSemidef)
    (hM_new : 0 < (CFC.sqrt Sx * Sβ_new * CFC.sqrt Sx).trace + σ ^ 2)
    (h_new : IsIndependentLinearData P_new Sx Sβ_new σ X x β ξ ξ_query) (hU : Uᵀ * U = 1)
    (hS_new : CFC.sqrt Sx * Sβ_new * CFC.sqrt Sx = U * Matrix.diagonal lam_new * Uᵀ)
    (hW : CFC.sqrt Sx * W * CFC.sqrt Sx = U * Matrix.diagonal w * Uᵀ) (hI : I.card ≤ r) :
    let M_new := (CFC.sqrt Sx * Sβ_new * CFC.sqrt Sx).trace + σ ^ 2
    let subsetRisk := σ ^ 2 + (∑ i ∈ Iᶜ, loraRetainedTerm n M_new (lam_new i) (w i)) +
      ∑ i ∈ I, (lam_new i - (n : ℝ) * (lam_new i) ^ 2 / (((n : ℝ) + 1) * lam_new i + M_new))
    loraShiftedRisk P_new X x β ξ ξ_query W (loraSubsetUpdate n Sx U w lam_new M_new I) =
      subsetRisk ∧ optLoraRisk P_new X x β ξ ξ_query W r ≤ subsetRisk := by
  dsimp only; have heval := eval_loraSubsetUpdate I hSx hSβ_new h_new hU hS_new hW fun i _ ↦ by
    nlinarith [nonneg_eigenvalues_of_sandwich_conj_diagonal hSβ_new hU hS_new i,
      show (0 : ℝ) < (n : ℝ) + 1 by positivity]
  exact ⟨heval, heval ▸ optLoraRisk_le P_new X x β ξ ξ_query W
    (loraSubsetUpdate_mem_loraRankSet _ Sx U w lam_new _ hI)⟩
private lemma eval_repaired_subset_risk (hSx : Sx.PosDef) (hSβ : Sβ.PosDef)
    (hSβ_new : Sβ_new.PosDef)
    (h_new : IsIndependentLinearData P_new Sx Sβ_new 0 X x β ξ ξ_query) (hU : Uᵀ * U = 1)
    (hS : CFC.sqrt Sx * Sβ * CFC.sqrt Sx = U * Matrix.diagonal lam * Uᵀ)
    (hS_new : CFC.sqrt Sx * Sβ_new * CFC.sqrt Sx = U * Matrix.diagonal lam_new * Uᵀ)
    (hM : (CFC.sqrt Sx * Sβ * CFC.sqrt Sx).trace = M)
    (hM_new : (CFC.sqrt Sx * Sβ_new * CFC.sqrt Sx).trace = M) (I : Finset (Fin d)) :
    let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx
    let W_old_opt := (CFC.sqrt Sx)⁻¹ * (((n + 1 : ℝ) • 1 + M • S⁻¹)⁻¹) * (CFC.sqrt Sx)⁻¹
    let w_old : Fin d → ℝ := fun i ↦ lam i / (((n : ℝ) + 1) * lam i + M)
    loraShiftedRisk P_new X x β ξ ξ_query W_old_opt (loraSubsetUpdate n Sx U w_old lam_new M I) =
      loraRepairedSubsetBound n M lam lam_new I := by
  dsimp only; have hlam_new_pos := pos_eigenvalues_of_sandwich_conj_diagonal hSx hSβ_new hU hS_new
  have hM_nn : 0 ≤ M := by
    rw [← hM_new, hS_new, trace_orthogonal_conj_diagonal hU]
    exact Finset.sum_nonneg fun i _ ↦ (hlam_new_pos i).le
  have hW_old := whitened_old_opt_eq_diagonal (n := n) (σ_old := 0) hSx hSβ hU hS
  dsimp only at hW_old; rw [sq, mul_zero, add_zero, hM] at hW_old
  have hev := eval_loraSubsetUpdate I hSx hSβ_new.posSemidef h_new hU hS_new hW_old
    fun i _ ↦ by nlinarith [hlam_new_pos i, show (0 : ℝ) < (n : ℝ) + 1 by positivity]
  dsimp only at hev; rw [hM_new, sq, mul_zero, add_zero, zero_add] at hev
  rw [hev, loraRepairedSubsetBound_apply]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (loraSpectralTerm_eq_sub n (hlam_new_pos i) hM_nn).symm

/-- Repaired upper bound on the optimal LoRA population risk for adapting $W_{\mathrm{old}}^\star$
to a noiseless shifted distribution of matching trace $M$ in shared orthonormal eigenbasis $U$. -/
theorem lora_repaired_formula_upper_bound (r : ℕ) (hSx : Sx.PosDef) (hSβ : Sβ.PosDef)
    (hSβ_new : Sβ_new.PosDef)
    (h_new : IsIndependentLinearData P_new Sx Sβ_new 0 X x β ξ ξ_query) (hU : Uᵀ * U = 1)
    (hS : CFC.sqrt Sx * Sβ * CFC.sqrt Sx = U * Matrix.diagonal lam * Uᵀ)
    (hS_new : CFC.sqrt Sx * Sβ_new * CFC.sqrt Sx = U * Matrix.diagonal lam_new * Uᵀ)
    (hM : (CFC.sqrt Sx * Sβ * CFC.sqrt Sx).trace = M)
    (hM_new : (CFC.sqrt Sx * Sβ_new * CFC.sqrt Sx).trace = M) :
    let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx
    let W_old_opt := (CFC.sqrt Sx)⁻¹ * (((n + 1 : ℝ) • 1 + M • S⁻¹)⁻¹) * (CFC.sqrt Sx)⁻¹
    (∀ i : Fin d, 0 < lam i ∧ 0 < lam_new i) ∧
    (∀ I : Finset (Fin d), I.card ≤ r →
      optLoraRisk P_new X x β ξ ξ_query W_old_opt r ≤ loraRepairedSubsetBound n M lam lam_new I) ∧
    optLoraRisk P_new X x β ξ ξ_query W_old_opt r ≤
      (loraSubsets d r).inf' (loraSubsets_nonempty d r)
        (loraRepairedSubsetBound n M lam lam_new) := by
  intro S W_old_opt
  have hsub : ∀ I : Finset (Fin d), I.card ≤ r →
      optLoraRisk P_new X x β ξ ξ_query W_old_opt r ≤
        loraRepairedSubsetBound n M lam lam_new I := fun I hI ↦ by
    rw [← eval_repaired_subset_risk hSx hSβ hSβ_new h_new hU hS hS_new hM hM_new I]
    exact optLoraRisk_le P_new X x β ξ ξ_query _
      (loraSubsetUpdate_mem_loraRankSet n Sx U _ _ M hI)
  exact ⟨fun i ↦ ⟨pos_eigenvalues_of_sandwich_conj_diagonal hSx hSβ hU hS i,
      pos_eigenvalues_of_sandwich_conj_diagonal hSx hSβ_new hU hS_new i⟩,
    hsub, (Finset.le_inf'_iff _ _).mpr fun I hI ↦ hsub I (mem_loraSubsets_iff.mp hI)⟩

/-- Orthogonal-group formulation of `lora_repaired_formula_upper_bound` for $U \in O(d)$. -/
theorem lora_repaired_formula_of_mem_orthogonalGroup (r : ℕ) (hSx : Sx.PosDef) (hSβ : Sβ.PosDef)
    (hSβ_new : Sβ_new.PosDef)
    (h_new : IsIndependentLinearData P_new Sx Sβ_new 0 X x β ξ ξ_query)
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hS : CFC.sqrt Sx * Sβ * CFC.sqrt Sx = U * Matrix.diagonal lam * Uᵀ)
    (hS_new : CFC.sqrt Sx * Sβ_new * CFC.sqrt Sx = U * Matrix.diagonal lam_new * Uᵀ)
    (hM : (CFC.sqrt Sx * Sβ * CFC.sqrt Sx).trace = M)
    (hM_new : (CFC.sqrt Sx * Sβ_new * CFC.sqrt Sx).trace = M) :
    let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx
    let W_old_opt := (CFC.sqrt Sx)⁻¹ * (((n + 1 : ℝ) • 1 + M • S⁻¹)⁻¹) * (CFC.sqrt Sx)⁻¹
    optLoraRisk P_new X x β ξ ξ_query W_old_opt r ≤
      (loraSubsets d r).inf' (loraSubsets_nonempty d r)
        (loraRepairedSubsetBound n M lam lam_new) := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hU
  exact (lora_repaired_formula_upper_bound r hSx hSβ hSβ_new h_new hU hS hS_new hM hM_new).2.2

/-- Set of rank-$\le r$ LoRA updates whose whitened form is diagonalized in basis $U$. -/
def loraJointlyDiagRankSet (Sx U : Matrix (Fin d) (Fin d) ℝ) (r : ℕ) :
    Set (Matrix (Fin d) (Fin d) ℝ) :=
  {W_lora | W_lora.rank ≤ r ∧
    ∃ d_lora : Fin d → ℝ, CFC.sqrt Sx * W_lora * CFC.sqrt Sx = U * Matrix.diagonal d_lora * Uᵀ}
theorem loraJointlyDiagRankSet_def (Sx U : Matrix (Fin d) (Fin d) ℝ) (r : ℕ) :
    loraJointlyDiagRankSet Sx U r = {W_lora | W_lora.rank ≤ r ∧ ∃ d_lora : Fin d → ℝ,
      CFC.sqrt Sx * W_lora * CFC.sqrt Sx = U * Matrix.diagonal d_lora * Uᵀ} := by rfl
@[simp, grind =] theorem mem_loraJointlyDiagRankSet_iff {r : ℕ}
    {W_lora : Matrix (Fin d) (Fin d) ℝ} :
    W_lora ∈ loraJointlyDiagRankSet Sx U r ↔ W_lora.rank ≤ r ∧ ∃ d_lora : Fin d → ℝ,
      CFC.sqrt Sx * W_lora * CFC.sqrt Sx = U * Matrix.diagonal d_lora * Uᵀ := by rfl

/-- Over rank-$\le r$ LoRA updates jointly diagonalizable with $\Sigma$, $\Sigma_{\mathrm{new}}$,
and $W_{\mathrm{old}}^\star$ in orthonormal basis $U$, the minimum of `loraShiftedRisk` equals the
subset minimum of `loraRepairedSubsetBound` over $|I| \le r$ and is attained by
`loraSubsetUpdate`. -/
theorem lora_jointly_diag_min_eq (r : ℕ) (hSx : Sx.PosDef) (hSβ : Sβ.PosDef)
    (hSβ_new : Sβ_new.PosDef)
    (h_new : IsIndependentLinearData P_new Sx Sβ_new 0 X x β ξ ξ_query) (hU : Uᵀ * U = 1)
    (hS : CFC.sqrt Sx * Sβ * CFC.sqrt Sx = U * Matrix.diagonal lam * Uᵀ)
    (hS_new : CFC.sqrt Sx * Sβ_new * CFC.sqrt Sx = U * Matrix.diagonal lam_new * Uᵀ)
    (hM : (CFC.sqrt Sx * Sβ * CFC.sqrt Sx).trace = M)
    (hM_new : (CFC.sqrt Sx * Sβ_new * CFC.sqrt Sx).trace = M) :
    let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx
    let W_old_opt := (CFC.sqrt Sx)⁻¹ * (((n + 1 : ℝ) • 1 + M • S⁻¹)⁻¹) * (CFC.sqrt Sx)⁻¹
    let w_old : Fin d → ℝ := fun i ↦ lam i / (((n : ℝ) + 1) * lam i + M)
    let optVal := (loraSubsets d r).inf' (loraSubsets_nonempty d r)
      (loraRepairedSubsetBound n M lam lam_new)
    sInf (loraShiftedRisk P_new X x β ξ ξ_query W_old_opt '' loraJointlyDiagRankSet Sx U r) =
      optVal ∧
    ∃ I ∈ loraSubsets d r,
      IsMinOn (loraShiftedRisk P_new X x β ξ ξ_query W_old_opt) (loraJointlyDiagRankSet Sx U r)
        (loraSubsetUpdate n Sx U w_old lam_new M I) ∧
      loraShiftedRisk P_new X x β ξ ξ_query W_old_opt
        (loraSubsetUpdate n Sx U w_old lam_new M I) = optVal := by
  classical
  intro S W_old_opt w_old optVal
  have hlam_new_pos := pos_eigenvalues_of_sandwich_conj_diagonal hSx hSβ_new hU hS_new
  have hM_nn : 0 ≤ M := by
    rw [← hM_new, hS_new, trace_orthogonal_conj_diagonal hU]
    exact Finset.sum_nonneg fun i _ ↦ (hlam_new_pos i).le
  have hW_old := whitened_old_opt_eq_diagonal (n := n) (σ_old := 0) hSx hSβ hU hS
  dsimp only at hW_old; rw [sq, mul_zero, add_zero, hM] at hW_old
  have h_lower : ∀ W_lora ∈ loraJointlyDiagRankSet Sx U r,
      optVal ≤ loraShiftedRisk P_new X x β ξ ξ_query W_old_opt W_lora := fun W_lora hW_mem ↦ by
    obtain ⟨hrank, d_lora, hd_lora⟩ := mem_loraJointlyDiagRankSet_iff.mp hW_mem
    let I : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ d_lora i ≠ 0
    have hdiag_eq : Matrix.diagonal d_lora = Uᵀ * (CFC.sqrt Sx * W_lora * CFC.sqrt Sx) * U := by
      rw [hd_lora]; simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
      rw [Matrix.mul_assoc, hU, Matrix.mul_one]
    have hI_mem : I ∈ loraSubsets d r := by
      rw [mem_loraSubsets_iff, show I.card = (Matrix.diagonal d_lora).rank by
        rw [Matrix.rank_diagonal, Fintype.card_subtype], hdiag_eq]
      exact ((((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans
        (Matrix.rank_mul_le_left _ _)).trans (Matrix.rank_mul_le_right _ _)).trans hrank
    have hW_tot : CFC.sqrt Sx * (W_old_opt + W_lora) * CFC.sqrt Sx =
        U * Matrix.diagonal (fun i ↦ w_old i + d_lora i) * Uᵀ := by
      rw [Matrix.mul_add, Matrix.add_mul, hW_old, hd_lora, orthogonal_conj_diagonal_add]
    rw [loraShiftedRisk_apply, pgdRisk_eq_sum_loraRetainedTerm hSx.posSemidef hSβ_new.posSemidef
      h_new hU hS_new hW_tot, hM_new, sq, mul_zero, add_zero, zero_add,
      ← Finset.sum_compl_add_sum I]
    refine (Finset.inf'_le (loraRepairedSubsetBound n M lam lam_new) hI_mem).trans ?_
    rw [loraRepairedSubsetBound_apply]
    refine add_le_add (le_of_eq (Finset.sum_congr rfl fun i hi ↦ ?_))
      (Finset.sum_le_sum fun i _ ↦ ?_)
    · have hd0 : d_lora i = 0 := by
        by_contra hne
        exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      rw [hd0, add_zero]
    · rw [loraRetainedTerm_eq_min_add_sq n _ (hlam_new_pos i) hM_nn]
      have h2 : 0 ≤ ((n : ℝ) + 1) * lam_new i + M := by
        nlinarith [hlam_new_pos i, show (0 : ℝ) < (n : ℝ) + 1 by positivity]
      linarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg n) h2)
        (sq_nonneg (w_old i + d_lora i - lam_new i / (((n : ℝ) + 1) * lam_new i + M)))]
  obtain ⟨I_star, hI_star_mem, hI_star_eq⟩ :=
    Finset.exists_mem_eq_inf' (loraSubsets_nonempty d r) (loraRepairedSubsetBound n M lam lam_new)
  let W_star := loraSubsetUpdate n Sx U w_old lam_new M I_star
  have hW_star_mem : W_star ∈ loraJointlyDiagRankSet Sx U r := mem_loraJointlyDiagRankSet_iff.mpr
    ⟨(rank_loraSubsetUpdate_le n Sx U w_old lam_new M I_star).trans
      (mem_loraSubsets_iff.mp hI_star_mem), loraSubsetDiag n w_old lam_new M I_star,
      whitened_loraSubsetUpdate hSx n U w_old lam_new M I_star⟩
  have hW_star_val : loraShiftedRisk P_new X x β ξ ξ_query W_old_opt W_star = optVal :=
    (eval_repaired_subset_risk hSx hSβ hSβ_new h_new hU hS hS_new hM hM_new I_star).trans
      hI_star_eq.symm
  have hmin_star : IsMinOn (loraShiftedRisk P_new X x β ξ ξ_query W_old_opt)
      (loraJointlyDiagRankSet Sx U r) W_star := fun W_lora hW ↦ by
    change loraShiftedRisk P_new X x β ξ ξ_query W_old_opt W_star ≤ _
    rw [hW_star_val]; exact h_lower W_lora hW
  have hbdd : BddBelow (loraShiftedRisk P_new X x β ξ ξ_query W_old_opt ''
      loraJointlyDiagRankSet Sx U r) :=
    ⟨0, by rintro _ ⟨_, -, rfl⟩; exact loraShiftedRisk_nonneg ..⟩
  exact ⟨le_antisymm (by rw [← hW_star_val]; exact csInf_le hbdd ⟨W_star, hW_star_mem, rfl⟩)
    (le_csInf ⟨_, ⟨W_star, hW_star_mem, rfl⟩⟩ (by rintro _ ⟨_, hW, rfl⟩; exact h_lower _ hW)),
    I_star, hI_star_mem, hmin_star, hW_star_val⟩

end LoraBoundsAndExactness

/-! ### 4. Genuine Gaussian counterexample to the literal un-updated summand (`d = 2`) -/

section LoraCounterexample

/-- Sample space of `indepDataLaw 1 2` for a single two-dimensional demonstration and query. -/
abbrev LoraFin2Sample : Type :=
  (Fin 1 → EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) ×
    EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℝ)

/-- Concrete `d = 2, n = 1, r = 1` Gaussian linear data instance with $\Sigma_x = I_2$,
$\Sigma_\beta = I_2$, $\Sigma_\beta^{\mathrm{new}} = \mathrm{diag}(4/3, 2/3)$, $\sigma = 0$, and
shared trace $M = 2$: $W_{\mathrm{old}}^\star = \frac{1}{4} I_2$ globally minimizes `pgdRisk` on
$P_{\mathrm{old}}$, every $2 \times 2$ predictor has shifted risk at least $52/35$, the optimal
rank-$\le 1$ LoRA risk at $W_{\mathrm{old}}^\star$ equals $179/120$, and `loraPaperSubsetBound`
at $I = \{1\}$ evaluates to $77/60 < 52/35$. -/
theorem lora_paper_formula_counterexample_fin2 :
    let Sx : Matrix (Fin 2) (Fin 2) ℝ := 1; let Sβ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let lam : Fin 2 → ℝ := ![1, 1]; let lam_new : Fin 2 → ℝ := ![4 / 3, 2 / 3]
    let Sβ_new : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal lam_new
    let P_old := indepDataLaw 1 2 Sx Sβ 0; let P_new := indepDataLaw 1 2 Sx Sβ_new 0
    let X : LoraFin2Sample → Matrix (Fin 1) (Fin 2) ℝ := fun ω ↦ Matrix.of fun i k ↦ ω.1 i k
    let x : LoraFin2Sample → Fin 2 → ℝ := fun ω ↦ ω.2.1.ofLp
    let β : LoraFin2Sample → Fin 2 → ℝ := fun ω ↦ ω.2.2.1.ofLp
    let ξ : LoraFin2Sample → Fin 1 → ℝ := fun ω i ↦ ω.2.2.2 i.castSucc
    let ξ_query : LoraFin2Sample → ℝ := fun ω ↦ ω.2.2.2 (Fin.last 1)
    let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx; let S_new := CFC.sqrt Sx * Sβ_new * CFC.sqrt Sx
    let W_old_opt := (CFC.sqrt Sx)⁻¹ * (((1 + 1 : ℝ) • 1 + (2 : ℝ) • S⁻¹)⁻¹) * (CFC.sqrt Sx)⁻¹
    Sx.PosDef ∧ Sβ.PosDef ∧ Sβ_new.PosDef ∧ S.trace = 2 ∧ S_new.trace = 2 ∧
    IsIndependentLinearData P_old Sx Sβ 0 X x β ξ ξ_query ∧
    IsIndependentLinearData P_new Sx Sβ_new 0 X x β ξ ξ_query ∧
    W_old_opt = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    IsMinOn (pgdRisk P_old X x β ξ ξ_query) Set.univ W_old_opt ∧
    (∀ W W_lora : Matrix (Fin 2) (Fin 2) ℝ,
      (52 / 35 : ℝ) ≤ loraShiftedRisk P_new X x β ξ ξ_query W W_lora) ∧
    (52 / 35 : ℝ) ≤ optLoraRisk P_new X x β ξ ξ_query W_old_opt 1 ∧
    optLoraRisk P_new X x β ξ ξ_query W_old_opt 1 = 179 / 120 ∧
    loraPaperSubsetBound 1 2 lam lam_new {1} = 77 / 60 ∧
    (loraSubsets 2 1).inf' (loraSubsets_nonempty 2 1)
      (loraPaperSubsetBound 1 2 lam lam_new) = 77 / 60 ∧
    (loraSubsets 2 1).inf' (loraSubsets_nonempty 2 1) (loraPaperSubsetBound 1 2 lam lam_new) <
      optLoraRisk P_new X x β ξ ξ_query W_old_opt 1 := by
  intro Sx Sβ lam lam_new Sβ_new P_old P_new X x β ξ ξ_query S S_new W_old_opt
  have hSx : Sx.PosDef := Matrix.PosDef.one; have hSβ : Sβ.PosDef := Matrix.PosDef.one
  have hSβ_new : Sβ_new.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num [lam_new]
  have hsqrt1 : CFC.sqrt Sx = 1 := CFC.sqrt_one
  have hS_eq : S = 1 := by change CFC.sqrt Sx * Sβ * CFC.sqrt Sx = 1; rw [hsqrt1]; simp [Sβ]
  have hS_new_eq : S_new = Sβ_new := by
    change CFC.sqrt Sx * Sβ_new * CFC.sqrt Sx = Sβ_new; rw [hsqrt1]; simp
  have htr_S : S.trace = 2 := by rw [hS_eq, Matrix.trace_one, Fintype.card_fin]; norm_num
  have htr_S_new : S_new.trace = 2 := by
    rw [hS_new_eq, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num [lam_new]
  have h_old := isIndependentLinearData_indepDataLaw 1 2 Sx Sβ 0
  have h_new := isIndependentLinearData_indepDataLaw 1 2 Sx Sβ_new 0
  have hW_old_eq : W_old_opt = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    change (CFC.sqrt Sx)⁻¹ * (((1 + 1 : ℝ) • 1 + (2 : ℝ) • S⁻¹)⁻¹) * (CFC.sqrt Sx)⁻¹ = _
    rw [hS_eq, hsqrt1, inv_one, ← add_smul, show (1 + 1 : ℝ) + 2 = 4 by norm_num,
      Matrix.one_mul, Matrix.mul_one]
    exact Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num)
  have hW_old_min : IsMinOn (pgdRisk P_old X x β ξ ξ_query) Set.univ W_old_opt := by
    have hmin_raw := (independent_optimal_pgd hSx hSβ h_old).1
    dsimp only at hmin_raw
    have htr2_eq : (CFC.sqrt Sx * Sβ * CFC.sqrt Sx).trace + (0 : ℝ) ^ 2 = (2 : ℝ) := by
      change S.trace + (0 : ℝ) ^ 2 = 2
      rw [htr_S]; norm_num
    have hmat_eq : (CFC.sqrt Sx)⁻¹ *
        ((((1 : ℕ) : ℝ) + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          ((CFC.sqrt Sx * Sβ * CFC.sqrt Sx).trace + (0 : ℝ) ^ 2) •
            (CFC.sqrt Sx * Sβ * CFC.sqrt Sx)⁻¹)⁻¹ *
        (CFC.sqrt Sx)⁻¹ = W_old_opt := by
      have hS_raw : CFC.sqrt Sx * Sβ * CFC.sqrt Sx = 1 := hS_eq
      rw [htr2_eq, hS_raw, hsqrt1, Nat.cast_one, inv_one, ← add_smul,
        show (1 + 1 : ℝ) + 2 = 4 by norm_num, Matrix.one_mul, Matrix.mul_one, hW_old_eq]
      exact Matrix.inv_eq_right_inv (by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num)
    rwa [hmat_eq] at hmin_raw
  have hexplicit_risk : ∀ M_w : Matrix (Fin 2) (Fin 2) ℝ,
      pgdRisk P_new X x β ξ ξ_query M_w = 2 - (8 / 3 : ℝ) * M_w 0 0 - (4 / 3 : ℝ) * M_w 1 1 +
        (14 / 3 : ℝ) * ((M_w 0 0) ^ 2 + (M_w 1 0) ^ 2) +
        (10 / 3 : ℝ) * ((M_w 0 1) ^ 2 + (M_w 1 1) ^ 2) := fun M_w ↦ by
    have htr2 : Sβ_new.trace = 2 := by rwa [hS_new_eq] at htr_S_new
    rw [pgdRisk_independent_eq hSx.posSemidef hSβ_new.posSemidef h_new M_w,
      show CFC.sqrt Sx * Sβ_new * CFC.sqrt Sx = Sβ_new from hS_new_eq, htr2, hsqrt1,
      Matrix.one_mul, Matrix.mul_one]
    simp only [Sβ_new, lam_new, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue, Nat.cast_one]
    norm_num; ring
  have hglobal_lb : ∀ W W_lora : Matrix (Fin 2) (Fin 2) ℝ,
      (52 / 35 : ℝ) ≤ loraShiftedRisk P_new X x β ξ ξ_query W W_lora := fun W W_lora ↦ by
    rw [loraShiftedRisk_apply, hexplicit_risk]; let M_w := W + W_lora
    have hsq : 2 - (8 / 3 : ℝ) * M_w 0 0 - (4 / 3 : ℝ) * M_w 1 1 +
        (14 / 3 : ℝ) * ((M_w 0 0) ^ 2 + (M_w 1 0) ^ 2) +
        (10 / 3 : ℝ) * ((M_w 0 1) ^ 2 + (M_w 1 1) ^ 2) - 52 / 35 =
        (14 / 3 : ℝ) * (M_w 0 0 - 2 / 7) ^ 2 + (14 / 3 : ℝ) * (M_w 1 0) ^ 2 +
          (10 / 3 : ℝ) * (M_w 0 1) ^ 2 + (10 / 3 : ℝ) * (M_w 1 1 - 1 / 5) ^ 2 := by ring
    nlinarith [sq_nonneg (M_w 0 0 - 2 / 7), sq_nonneg (M_w 1 0),
      sq_nonneg (M_w 0 1), sq_nonneg (M_w 1 1 - 1 / 5)]
  have hopt_lb_52 : (52 / 35 : ℝ) ≤ optLoraRisk P_new X x β ξ ξ_query W_old_opt 1 :=
    le_optLoraRisk P_new X x β ξ ξ_query W_old_opt fun W_lora _ ↦ hglobal_lb W_old_opt W_lora
  have hopt_eq_179 : optLoraRisk P_new X x β ξ ξ_query W_old_opt 1 = 179 / 120 := by
    rw [hW_old_eq]; refine le_antisymm ?_ ?_
    · let W1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, -1 / 20]
      have hW1_rank : W1 ∈ loraRankSet 2 1 := by
        rw [mem_loraRankSet_iff, Matrix.rank_diagonal, Fintype.card_subtype]
        refine (Finset.card_le_card (s := _) (t := ({1} : Finset (Fin 2))) ?_).trans (by decide)
        intro i hi; fin_cases i
        · exact ((Finset.mem_filter.mp hi).2 (by norm_num)).elim
        · simp
      refine (optLoraRisk_le P_new X x β ξ ξ_query ((1 / 4 : ℝ) • 1) hW1_rank).trans (le_of_eq ?_)
      rw [loraShiftedRisk_apply, hexplicit_risk]; simp [W1]; norm_num
    · refine le_optLoraRisk P_new X x β ξ ξ_query ((1 / 4 : ℝ) • 1) fun W_lora hW ↦ ?_
      have hdet0 : W_lora.det = 0 := by
        by_contra hne; have hr2 : W_lora.rank = 2 := by simpa using Matrix.rank_of_det_ne_zero hne
        exact absurd (mem_loraRankSet_iff.mp hW) (by omega)
      have had_bc : W_lora 0 0 * W_lora 1 1 - W_lora 0 1 * W_lora 1 0 = 0 := by
        rwa [Matrix.det_fin_two] at hdet0
      rw [loraShiftedRisk_apply, hexplicit_risk]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
        ↓reduceIte, one_ne_zero, zero_ne_one, mul_one, mul_zero, zero_add]
      let a := W_lora 0 0; let b := W_lora 0 1; let c := W_lora 1 0; let d_e := W_lora 1 1
      change (179 / 120 : ℝ) ≤ 2 - (8 / 3 : ℝ) * (1 / 4 + a) - (4 / 3 : ℝ) * (1 / 4 + d_e) +
        (14 / 3 : ℝ) * ((1 / 4 + a) ^ 2 + c ^ 2) + (10 / 3 : ℝ) * (b ^ 2 + (1 / 4 + d_e) ^ 2)
      have hsos : 840 * (2 - (8 / 3 : ℝ) * (1 / 4 + a) - (4 / 3 : ℝ) * (1 / 4 + d_e) +
          (14 / 3 : ℝ) * ((1 / 4 + a) ^ 2 + c ^ 2) +
          (10 / 3 : ℝ) * (b ^ 2 + (1 / 4 + d_e) ^ 2) - 179 / 120) =
          2800 * (d_e + 1 / 20 - a) ^ 2 + 1120 * a ^ 2 + 2800 * (b + c) ^ 2 + 1120 * c ^ 2 +
            5600 * (a * d_e - b * c) := by ring
      have hnn : 0 ≤ 2800 * (d_e + 1 / 20 - a) ^ 2 + 1120 * a ^ 2 + 2800 * (b + c) ^ 2 +
          1120 * c ^ 2 := by positivity
      linarith [had_bc]
  have hpaper_1 : loraPaperSubsetBound 1 2 lam lam_new {1} = 77 / 60 := by
    rw [loraPaperSubsetBound_apply, show ({1}ᶜ : Finset (Fin 2)) = {0} by decide,
      Finset.sum_singleton, Finset.sum_singleton]; simp [loraSpectralTerm_apply, lam, lam_new]
    norm_num
  have hpaper_inf : (loraSubsets 2 1).inf' (loraSubsets_nonempty 2 1)
      (loraPaperSubsetBound 1 2 lam lam_new) = 77 / 60 := by
    refine le_antisymm (hpaper_1 ▸ Finset.inf'_le _ (by decide)) ?_
    rw [Finset.le_inf'_iff]; intro I hI
    have hc : ∀ J ∈ loraSubsets 2 1, J = ∅ ∨ J = {0} ∨ J = {1} := by decide
    rcases hc I hI with rfl | rfl | rfl
    · rw [loraPaperSubsetBound_apply, show (∅ᶜ : Finset (Fin 2)) = Finset.univ by decide,
        Fin.sum_univ_two, Finset.sum_empty]; simp [loraSpectralTerm_apply, lam]; norm_num
    · rw [loraPaperSubsetBound_apply, show ({0}ᶜ : Finset (Fin 2)) = {1} by decide,
        Finset.sum_singleton, Finset.sum_singleton]; simp [loraSpectralTerm_apply, lam, lam_new]
      norm_num
    · rw [hpaper_1]
  refine ⟨hSx, hSβ, hSβ_new, htr_S, htr_S_new, h_old, h_new, hW_old_eq, hW_old_min, hglobal_lb,
    hopt_lb_52, hopt_eq_179, hpaper_1, hpaper_inf, ?_⟩
  rw [hpaper_inf, hopt_eq_179]; norm_num

end LoraCounterexample

end Papers.arxiv_2407_10005
