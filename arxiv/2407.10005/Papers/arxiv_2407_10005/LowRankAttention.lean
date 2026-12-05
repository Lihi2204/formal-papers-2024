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

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2407_10005.IndependentData
import PaperLib.Analysis.Matrix.Interlacing
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Low-Rank Linear Attention and Spectral Risk Characterization

Formalizes the low-rank attention parameterization, its equivalence with rank-constrained
symmetric one-step PGD, the fixed-subspace trace risk and optimizer, the Cauchy-interlacing proof
of the optimal rank-`r` symmetric risk under independent Gaussian linear data, the full-rank and
noiseless spectral risk formulas, and a two-dimensional witness under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_10005.lowRankSymmSet`,
  `Papers.arxiv_2407_10005.optLowRankSymmPgdRisk`,
  `Papers.arxiv_2407_10005.lowRankAttPred_eq_pgdPred`,
  `Papers.arxiv_2407_10005.exists_lowRankAttPred_eq_pgdPred`:
  rank-`r` symmetric preconditioner constraint set, optimal constrained risk, and low-rank
  attention parameterization equivalence.
- `Papers.arxiv_2407_10005.lowRankSubspaceOptMatrix`,
  `Papers.arxiv_2407_10005.pgdRisk_subspace_eq`,
  `Papers.arxiv_2407_10005.pgdRisk_subspace_min_eq`:
  fixed orthonormal-subspace PGD risk and unique matrix optimizer.
- `Papers.arxiv_2407_10005.low_rank_attn_psd`, `Papers.arxiv_2407_10005.low_rank_attn`,
  `Papers.arxiv_2407_10005.trace_eq_sum_eigenvalues₀`,
  `Papers.arxiv_2407_10005.optLowRankSymmPgdRisk_full_eq_optPgdRisk`,
  `Papers.arxiv_2407_10005.optPgdRisk_independent_noiseless_spectral`,
  `Papers.arxiv_2407_10005.low_rank_attn_witness_dim2`:
  optimal rank-`r` spectral risk via Cauchy eigenvalue interlacing, full-rank and noiseless
  specializations, and non-degenerate two-dimensional witness.

## Source correspondence (`arXiv:2407.10005v1`)
* `sec/main.tex` (lines 104–130): `\label{sec:low rank}`, Lemma 5
  (`\label{low rank attn}`, `\eqref{formula low rank}`: `low_rank_attn`, `low_rank_attn_psd`),
  `trace_eq_sum_eigenvalues₀`, and noiseless risk (`optPgdRisk_independent_noiseless_spectral`).
* `app/proof_low_rank.tex` (lines 68–99): whitened covariances
  (`posSemidef_whitenedTaskCov`, `posDef_whitenedTaskCov`, `posSemidef_subspace`), subspace risk
  (`pgdRisk_subspace_eq`), `\eqref{ebst eq}` (`lowRankSubspaceOptMatrix`,
  `pgdRisk_subspace_min_eq`), and top-`r` attainment (`isHermitian_half_add_transpose`,
  `topEigenvectorMatrix`, `lowRankOptWeight`).

## Formalization Notes
None.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder NNReal
namespace Papers.arxiv_2407_10005
variable {Ω : Type*} [MeasurableSpace Ω] {n d r : ℕ}

/-! ### 1. Constraint set, low-rank attention bridge, and constrained objective -/
/-- Set of symmetric `d × d` real matrices of rank at most `r`. -/
def lowRankSymmSet (d r : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) := {W | W.rank ≤ r ∧ Wᵀ = W}
theorem lowRankSymmSet_def (d r : ℕ) : lowRankSymmSet d r = {W | W.rank ≤ r ∧ Wᵀ = W} := by rfl
@[simp, grind =] theorem mem_lowRankSymmSet (W : Matrix (Fin d) (Fin d) ℝ) :
    W ∈ lowRankSymmSet d r ↔ W.rank ≤ r ∧ Wᵀ = W := by rfl
theorem zero_mem_lowRankSymmSet (d r : ℕ) : (0 : Matrix (Fin d) (Fin d) ℝ) ∈ lowRankSymmSet d r :=
  ⟨by simp, Matrix.transpose_zero⟩
theorem lowRankSymmSet_nonempty (d r : ℕ) : (lowRankSymmSet d r).Nonempty :=
  ⟨0, zero_mem_lowRankSymmSet d r⟩
section Objective
variable (P : Measure Ω) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
  (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ)
/-- Optimal one-step PGD population risk over symmetric preconditioners of rank at most `r`. -/
def optLowRankSymmPgdRisk (r : ℕ) : ℝ := sInf (pgdRisk P X x β ξ ξ_query '' lowRankSymmSet d r)
theorem optLowRankSymmPgdRisk_def (r : ℕ) : optLowRankSymmPgdRisk P X x β ξ ξ_query r =
    sInf (pgdRisk P X x β ξ ξ_query '' lowRankSymmSet d r) := by rfl
theorem bddBelow_image_pgdRisk_lowRankSymmSet (r : ℕ) :
    BddBelow (pgdRisk P X x β ξ ξ_query '' lowRankSymmSet d r) :=
  ⟨0, fun _ ⟨W, _, hW⟩ ↦ hW ▸ pgdRisk_nonneg P X x β ξ ξ_query W⟩
theorem optLowRankSymmPgdRisk_le {W : Matrix (Fin d) (Fin d) ℝ} (hW : W ∈ lowRankSymmSet d r) :
    optLowRankSymmPgdRisk P X x β ξ ξ_query r ≤ pgdRisk P X x β ξ ξ_query W :=
  optLowRankSymmPgdRisk_def P X x β ξ ξ_query r ▸
    csInf_le (bddBelow_image_pgdRisk_lowRankSymmSet P X x β ξ ξ_query r) ⟨W, hW, rfl⟩
theorem optPgdRisk_le_optLowRankSymmPgdRisk (r : ℕ) :
    optPgdRisk P X x β ξ ξ_query ≤ optLowRankSymmPgdRisk P X x β ξ ξ_query r :=
  optLowRankSymmPgdRisk_def P X x β ξ ξ_query r ▸ le_csInf ((lowRankSymmSet_nonempty d r).image _)
    fun _ ⟨W, _, hW⟩ ↦ hW ▸ optPgdRisk_le P X x β ξ ξ_query W
@[simp] theorem optLowRankSymmPgdRisk_zero :
    optLowRankSymmPgdRisk P X x β ξ ξ_query 0 = pgdRisk P X x β ξ ξ_query 0 := by
  refine le_antisymm (optLowRankSymmPgdRisk_le P X x β ξ ξ_query (zero_mem_lowRankSymmSet d 0)) ?_
  rw [optLowRankSymmPgdRisk_def]
  refine le_csInf ((lowRankSymmSet_nonempty d 0).image _) fun _ ⟨W, hW, hval⟩ ↦ ?_
  obtain ⟨L, R, rfl⟩ := (Matrix.rank_le_iff_exists_eq_mul W 0).mp hW.1
  rw [← hval, show L * R = 0 by ext i j; simp [Matrix.mul_apply]]
end Objective
/-- Single-layer causally masked linear attention predictor with rank-`r` key/query matrices. -/
def lowRankAttPred (Wk Wq : Matrix (Fin (d + 1)) (Fin r) ℝ)
    (Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) : ℝ :=
  (vecMul (queryToken x)
    (Wq * Wkᵀ * (maskedPromptMatrix X y)ᵀ * maskedPromptMatrix X y * Wv)) ⬝ᵥ v
theorem lowRankAttPred_def : lowRankAttPred (n := n) (d := d) (r := r) = fun Wk Wq Wv v X y x ↦
    (vecMul (queryToken x)
      (Wq * Wkᵀ * (maskedPromptMatrix X y)ᵀ * maskedPromptMatrix X y * Wv)) ⬝ᵥ v := by rfl
@[simp, grind =] theorem lowRankAttPred_apply (Wk Wq : Matrix (Fin (d + 1)) (Fin r) ℝ)
    (Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    lowRankAttPred Wk Wq Wv v X y x = (vecMul (queryToken x)
      (Wq * Wkᵀ * (maskedPromptMatrix X y)ᵀ * maskedPromptMatrix X y * Wv)) ⬝ᵥ v := by rfl
/-- Effective `d × d` preconditioner induced by low-rank key/query matrices and value readout. -/
def lowRankAttEffectiveWeight (Wk Wq : Matrix (Fin (d + 1)) (Fin r) ℝ)
    (Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (Wv.mulVec v (Fin.last d)) • (Wq * Wkᵀ).submatrix Fin.castSucc Fin.castSucc +
    vecMulVec (fun k ↦ (Wq * Wkᵀ) k.castSucc (Fin.last d)) (fun k ↦ (Wv.mulVec v) k.castSucc)
theorem lowRankAttEffectiveWeight_def (Wk Wq : Matrix (Fin (d + 1)) (Fin r) ℝ)
    (Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ) :
    lowRankAttEffectiveWeight Wk Wq Wv v =
      (Wv.mulVec v (Fin.last d)) • (Wq * Wkᵀ).submatrix Fin.castSucc Fin.castSucc +
        vecMulVec (fun k ↦ (Wq * Wkᵀ) k.castSucc (Fin.last d))
          (fun k ↦ (Wv.mulVec v) k.castSucc) := by rfl
@[simp, grind =] theorem lowRankAttEffectiveWeight_apply (Wk Wq : Matrix (Fin (d + 1)) (Fin r) ℝ)
    (Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ) (k l : Fin d) :
    lowRankAttEffectiveWeight Wk Wq Wv v k l =
      Wv.mulVec v (Fin.last d) * (Wq * Wkᵀ) k.castSucc l.castSucc +
        (Wq * Wkᵀ) k.castSucc (Fin.last d) * Wv.mulVec v l.castSucc := by rfl
/-- Under standard value-head readout, symmetric kernel `Wq * Wkᵀ`, and zero query-label column,
`lowRankAttPred` equals `pgdPred` on `lowRankSymmSet d r`. -/
theorem lowRankAttPred_eq_pgdPred (Wk Wq : Matrix (Fin (d + 1)) (Fin r) ℝ)
    (Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ)
    (hv : ∀ k : Fin d, (Wv.mulVec v) k.castSucc = 0) (hker_symm : (Wq * Wkᵀ)ᵀ = Wq * Wkᵀ)
    (hker_last : ∀ k : Fin d, (Wq * Wkᵀ) k.castSucc (Fin.last d) = 0) :
    lowRankAttEffectiveWeight Wk Wq Wv v ∈ lowRankSymmSet d r ∧
    ∀ (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ),
      lowRankAttPred Wk Wq Wv v X y x = pgdPred (lowRankAttEffectiveWeight Wk Wq Wv v) X y x := by
  have heff : lowRankAttEffectiveWeight Wk Wq Wv v =
      (Wv.mulVec v (Fin.last d)) • (Wq * Wkᵀ).submatrix Fin.castSucc Fin.castSucc := by
    ext k l; simp [lowRankAttEffectiveWeight_apply, hv l, hker_last k]
  have hrank : (lowRankAttEffectiveWeight Wk Wq Wv v).rank ≤ r := by
    rw [heff, Matrix.rank_le_iff_exists_eq_mul]
    exact ⟨(Wv.mulVec v (Fin.last d)) • Wq.submatrix Fin.castSucc id,
      (Wk.submatrix Fin.castSucc id)ᵀ, by ext; simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]⟩
  have hsymm : (lowRankAttEffectiveWeight Wk Wq Wv v)ᵀ =
      lowRankAttEffectiveWeight Wk Wq Wv v := by
    ext k l; simp only [heff, Matrix.transpose_apply, Matrix.smul_apply, Matrix.submatrix_apply]
    rw [← congrFun (congrFun hker_symm k.castSucc) l.castSucc, Matrix.transpose_apply]
  refine ⟨⟨hrank, hsymm⟩, fun X y x ↦ ?_⟩
  have heff_eq : attEffectiveWeight (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Wq * Wkᵀ) Wv v =
      lowRankAttEffectiveWeight Wk Wq Wv v := by
    ext k l; simp [attEffectiveWeight_apply, lowRankAttEffectiveWeight_apply]
  rw [lowRankAttPred_apply, ← Matrix.mul_one (Wq * Wkᵀ), ← Matrix.transpose_one, ← attPred_def,
    attPred_eq_pgdPred_add_attResidual, heff_eq, attResidual_def]
  have hv0 : (fun k : Fin d ↦ (Wv.mulVec v) k.castSucc) = 0 := funext hv
  have hw0 : (fun k : Fin d ↦ (Wq * Wkᵀ) k.castSucc (Fin.last d)) = 0 := funext hker_last
  rw [Matrix.transpose_one, Matrix.mul_one, hv0, hw0, Matrix.mulVec_zero, smul_zero, add_zero,
    dotProduct_zero, add_zero]

/-- Every `W : Matrix (Fin d) (Fin d) ℝ` with `W.rank ≤ r` is realized identically by rank-`r`
key and query matrices `Wk, Wq ∈ ℝ^{(d+1) × r}` under canonical value/head readout. -/
theorem exists_lowRankAttPred_eq_pgdPred {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.rank ≤ r) :
    ∃ Wk Wq : Matrix (Fin (d + 1)) (Fin r) ℝ,
      (∀ k : Fin d, (Wq * Wkᵀ) k.castSucc (Fin.last d) = 0) ∧
      (Wᵀ = W → (Wq * Wkᵀ)ᵀ = Wq * Wkᵀ) ∧
      lowRankAttEffectiveWeight Wk Wq (attWvOfPgd (d := d)) (attHeadOfPgd (d := d)) = W ∧
      ∀ (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ),
        lowRankAttPred Wk Wq (attWvOfPgd (d := d)) (attHeadOfPgd (d := d)) X y x =
          pgdPred W X y x := by
  obtain ⟨L, R, hLR⟩ := Matrix.exists_eq_mul_of_rank_le W hW
  let Wq : Matrix (Fin (d + 1)) (Fin r) ℝ := Matrix.of (Fin.snoc (fun k : Fin d ↦ L k) 0)
  let Wk : Matrix (Fin (d + 1)) (Fin r) ℝ := Matrix.of (Fin.snoc (fun k : Fin d ↦ Rᵀ k) 0)
  have h1 : attWkOfPgd (d := d) = 1 := rfl
  have h2 : attWqOfPgd W =
      Matrix.of (Fin.snoc (fun k : Fin d ↦ Fin.snoc (α := fun _ ↦ ℝ) (W k) 0) 0) := rfl
  have hker_eq : Wq * Wkᵀ = attWqOfPgd W * (attWkOfPgd (d := d))ᵀ := by
    rw [h1, Matrix.transpose_one, Matrix.mul_one, h2, hLR]; ext a b
    refine Fin.lastCases ?_ (fun _ ↦ ?_) a <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) b <;>
      simp [Wq, Wk, Matrix.mul_apply, Function.swap]
  have hker_symm : Wᵀ = W → (Wq * Wkᵀ)ᵀ = Wq * Wkᵀ := fun hWT ↦ by
    rw [hker_eq, h1, Matrix.transpose_one, Matrix.mul_one, h2]; ext a b
    refine Fin.lastCases (fun b ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) b) (fun k b ↦ ?_) a b
    refine Fin.lastCases (by simp) (fun l ↦ ?_) b
    simpa [Matrix.transpose_apply] using congrFun (congrFun hWT k) l
  refine ⟨Wk, Wq, fun k ↦ by simp [Wq, Wk, Matrix.mul_apply, Function.swap],
    hker_symm, ?_, fun X y x ↦ ?_⟩
  · rw [← attEffectiveWeight_ofPgd W]
    ext k l; simp [lowRankAttEffectiveWeight_apply, attEffectiveWeight_apply, hker_eq]
  · rw [lowRankAttPred_apply, hker_eq, ← attPred_def, attPred_ofPgd]

/-! ### 2. Fixed-subspace quadratic trace expansion and subspace minimizer -/

variable {P : Measure Ω} {Sx Sβ : Matrix (Fin d) (Fin d) ℝ} {σ : ℝ}
  {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
  {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}

private lemma cfcSqrt_transpose_eq (S : Matrix (Fin d) (Fin d) ℝ) :
    (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
/-- When `Sβ` is positive semidefinite, the whitened task covariance `Sx^{1/2} * Sβ * Sx^{1/2}`
is also positive semidefinite. -/
theorem posSemidef_whitenedTaskCov (hSβ : Sβ.PosSemidef) :
    (CFC.sqrt Sx * Sβ * CFC.sqrt Sx).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, cfcSqrt_transpose_eq] using
    hSβ.conjTranspose_mul_mul_same (CFC.sqrt Sx)

/-- When `Sx` and `Sβ` are positive definite, the whitened task covariance
`Sx^{1/2} * Sβ * Sx^{1/2}` is positive definite. -/
theorem posDef_whitenedTaskCov (hSx : Sx.PosDef) (hSβ : Sβ.PosDef) :
    (CFC.sqrt Sx * Sβ * CFC.sqrt Sx).PosDef := by
  have hR : IsUnit (CFC.sqrt Sx).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hSx.isStrictlyPositive.isUnit_cfcSqrt Sx)
  have hinj : Function.Injective (CFC.sqrt Sx).mulVec := fun u v huv ↦ by
    rw [← Matrix.one_mulVec u, ← Matrix.nonsing_inv_mul _ hR, ← Matrix.mulVec_mulVec, huv,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hR, Matrix.one_mulVec]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, cfcSqrt_transpose_eq] using
    hSβ.conjTranspose_mul_mul_same hinj

/-- Congruence restriction `Uᵀ * S * U` of a positive-semidefinite matrix `S` to a `d × r`
subspace basis `U` is positive semidefinite. -/
theorem posSemidef_subspace {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (U : Matrix (Fin d) (Fin r) ℝ) : (Uᵀ * S * U).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same U
private lemma eigenvalues₀_congr {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by subst h; rfl
private lemma eigenvectorUnitary_props {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) :
    let V : Matrix (Fin m) (Fin m) ℝ := hA.eigenvectorUnitary
    Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧ A = V * Matrix.diagonal hA.eigenvalues * Vᵀ ∧
    Vᵀ * A * V = Matrix.diagonal hA.eigenvalues := by
  intro V; have hstar : star V = Vᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have h1 : Vᵀ * V = 1 := hstar ▸ Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hs := hA.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hs
  have hc := hA.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at hc
  exact ⟨h1, mul_eq_one_comm.mp h1, by simpa [V, hstar] using hs, by simpa [V, hstar] using hc⟩
private lemma trace_conj_orthog {m : ℕ} {Q X : Matrix (Fin m) (Fin m) ℝ} (hQTQ : Qᵀ * Q = 1) :
    (Qᵀ * X * Q).trace = X.trace := by
  rw [Matrix.trace_mul_comm (Qᵀ * X) Q, ← Matrix.mul_assoc, mul_eq_one_comm.mp hQTQ,
    Matrix.one_mul]
private lemma orthog_conj_mul {m : ℕ} {Q A B : Matrix (Fin m) (Fin m) ℝ} (hQTQ : Qᵀ * Q = 1) :
    (Q * A * Qᵀ) * (Q * B * Qᵀ) = Q * (A * B) * Qᵀ := by
  calc (Q * A * Qᵀ) * (Q * B * Qᵀ) = Q * (A * ((Qᵀ * Q) * B)) * Qᵀ := by simp [Matrix.mul_assoc]
    _ = Q * (A * B) * Qᵀ := by rw [hQTQ, Matrix.one_mul]
private lemma quad_complete_sum {m : ℕ} (a M : ℝ) (μ f s dA : Fin m → ℝ)
    (hd : ∀ j, dA j = (a + 1) * μ j + M) (hd0 : ∀ j, dA j ≠ 0) :
    M - 2 * a * (∑ j, μ j * f j) + a * (a + 1) * (∑ j, μ j * s j) + a * M * (∑ j, s j) =
      (M - ∑ j, a * (μ j) ^ 2 / dA j) +
        ∑ j, a * dA j * ((f j - μ j / dA j) ^ 2 + (s j - (f j) ^ 2)) := by
  have hterm : ∀ j, -2 * a * (μ j * f j) + a * (a + 1) * (μ j * s j) + a * M * s j =
      -(a * (μ j) ^ 2 / dA j) + a * dA j * ((f j - μ j / dA j) ^ 2 + (s j - (f j) ^ 2)) :=
    fun j ↦ by
      rw [show -2 * a * (μ j * f j) + a * (a + 1) * (μ j * s j) + a * M * s j =
        -2 * a * (μ j * f j) + a * ((a + 1) * μ j + M) * s j by ring, ← hd j]
      field_simp [hd0 j]; ring
  have hcomb : M - 2 * a * (∑ j, μ j * f j) + a * (a + 1) * (∑ j, μ j * s j) +
      a * M * (∑ j, s j) =
      M + ∑ j, (-2 * a * (μ j * f j) + a * (a + 1) * (μ j * s j) + a * M * s j) := by
    simp only [Finset.mul_sum, sub_eq_add_neg, add_assoc, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact congrArg (M + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
  rw [hcomb, Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]; ring

/-- Closed-form optimal `r × r` matrix `(((n + 1) • S_bar + M • 1)⁻¹) * S_bar` on a fixed
orthonormal `r`-dimensional whitened subspace with projected covariance `S_bar`. -/
def lowRankSubspaceOptMatrix (n : ℕ) (S_bar : Matrix (Fin r) (Fin r) ℝ) (M : ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  (((n + 1 : ℝ) • S_bar + M • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹) * S_bar
theorem lowRankSubspaceOptMatrix_def (n : ℕ) (S_bar : Matrix (Fin r) (Fin r) ℝ) (M : ℝ) :
    lowRankSubspaceOptMatrix n S_bar M =
      (((n + 1 : ℝ) • S_bar + M • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹) * S_bar := by rfl
@[simp, grind =] theorem lowRankSubspaceOptMatrix_apply (n : ℕ) (S_bar : Matrix (Fin r) (Fin r) ℝ)
    (M : ℝ) (i j : Fin r) : lowRankSubspaceOptMatrix n S_bar M i j =
      ((((n + 1 : ℝ) • S_bar + M • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹) * S_bar) i j := by rfl

/-- Reduced population risk formula on a fixed `r`-dimensional subspace with orthonormal columns
`Uᵀ * U = 1` and symmetric core matrix `Eᵀ = E` under independent Gaussian linear data. -/
theorem pgdRisk_subspace_eq (hSx : Sx.PosDef) (hSβ : Sβ.PosSemidef)
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) {E : Matrix (Fin r) (Fin r) ℝ} (hE : Eᵀ = E) :
    let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx; let M := S.trace + σ ^ 2; let S_bar := Uᵀ * S * U
    pgdRisk P X x β ξ ξ_query ((CFC.sqrt Sx)⁻¹ * (U * E * Uᵀ) * (CFC.sqrt Sx)⁻¹) =
      M - 2 * (n : ℝ) * (S_bar * E).trace +
        (n : ℝ) * (n + 1 : ℝ) * (S_bar * (E ^ 2)).trace + (n : ℝ) * M * (E ^ 2).trace := by
  intro S M S_bar
  let W := (CFC.sqrt Sx)⁻¹ * (U * E * Uᵀ) * (CFC.sqrt Sx)⁻¹
  have hR : IsUnit (CFC.sqrt Sx).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hSx.isStrictlyPositive.isUnit_cfcSqrt Sx)
  have hW_bar : CFC.sqrt Sx * W * CFC.sqrt Sx = U * E * Uᵀ := by
    simp only [W, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR, Matrix.one_mul]
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR, Matrix.mul_one]
  have hWT : (U * E * Uᵀ)ᵀ = U * E * Uᵀ := by simp [Matrix.transpose_mul, hE, Matrix.mul_assoc]
  have hsq : (U * E * Uᵀ) * (U * E * Uᵀ) = U * (E ^ 2) * Uᵀ := by
    calc (U * E * Uᵀ) * (U * E * Uᵀ) = U * (E * ((Uᵀ * U) * E)) * Uᵀ := by simp [Matrix.mul_assoc]
      _ = U * (E ^ 2) * Uᵀ := by rw [hU, Matrix.one_mul, sq]
  rw [pgdRisk_independent_eq hSx.posSemidef hSβ h W, hW_bar, hWT, hsq,
    ← Matrix.mul_assoc S (U * E) Uᵀ, Matrix.trace_mul_comm _ Uᵀ,
    ← Matrix.mul_assoc S (U * (E ^ 2)) Uᵀ, Matrix.trace_mul_comm _ Uᵀ,
    Matrix.trace_mul_comm (U * (E ^ 2)) Uᵀ, ← Matrix.mul_assoc Uᵀ U (E ^ 2), hU, Matrix.one_mul]
  simp [S, M, S_bar, Matrix.mul_assoc]

/-- On a fixed `r`-dimensional subspace with `Uᵀ * U = 1` and `0 < M`, `lowRankSubspaceOptMatrix`
satisfies the first-order stationarity equation, is symmetric, and minimizes the whitened subspace
risk over symmetric `r × r` matrices. -/
theorem pgdRisk_subspace_min_eq (hSx : Sx.PosDef) (hSβ : Sβ.PosSemidef)
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query)
    (hM : 0 < (CFC.sqrt Sx * Sβ * CFC.sqrt Sx).trace + σ ^ 2)
    {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx; let M := S.trace + σ ^ 2; let S_bar := Uᵀ * S * U
    let hS_bar : S_bar.IsHermitian :=
      (posSemidef_subspace (posSemidef_whitenedTaskCov (Sx := Sx) hSβ) U).isHermitian
    let E_star := lowRankSubspaceOptMatrix n S_bar M
    E_starᵀ = E_star ∧
    IsMinOn (fun E : Matrix (Fin r) (Fin r) ℝ ↦
      pgdRisk P X x β ξ ξ_query ((CFC.sqrt Sx)⁻¹ * (U * E * Uᵀ) * (CFC.sqrt Sx)⁻¹))
      {E | Eᵀ = E} E_star ∧
    pgdRisk P X x β ξ ξ_query ((CFC.sqrt Sx)⁻¹ * (U * E_star * Uᵀ) * (CFC.sqrt Sx)⁻¹) =
      M - ∑ i : Fin (Fintype.card (Fin r)),
        (n : ℝ) * (hS_bar.eigenvalues₀ i) ^ 2 / (((n : ℝ) + 1) * hS_bar.eigenvalues₀ i + M) ∧
    (n + 1 : ℝ) • (S_bar * E_star) + M • E_star = S_bar ∧
    pgdRisk P X x β ξ ξ_query ((CFC.sqrt Sx)⁻¹ * (U * E_star * Uᵀ) * (CFC.sqrt Sx)⁻¹) =
      M - (n : ℝ) * (S_bar * E_star).trace := by
  intro S M S_bar hS_bar E_star
  have hS_bar_psd : S_bar.PosSemidef := posSemidef_subspace (posSemidef_whitenedTaskCov hSβ) U
  obtain ⟨hQTQ, hQQT, hspec, hQSQ⟩ := eigenvectorUnitary_props hS_bar
  let Q : Matrix (Fin r) (Fin r) ℝ := hS_bar.eigenvectorUnitary
  let μ : Fin r → ℝ := hS_bar.eigenvalues; let dA : Fin r → ℝ := fun j ↦ ((n : ℝ) + 1) * μ j + M
  have hdA_pos : ∀ j : Fin r, 0 < dA j := fun j ↦ by
    linarith [mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
      (hS_bar_psd.eigenvalues_nonneg j)]
  have hA_rinv : ((n + 1 : ℝ) • S_bar + M • (1 : Matrix (Fin r) (Fin r) ℝ)) *
      (Q * Matrix.diagonal (fun j ↦ (dA j)⁻¹) * Qᵀ) = 1 := by
    have hA_eq : (n + 1 : ℝ) • S_bar + M • (1 : Matrix (Fin r) (Fin r) ℝ) =
        Q * Matrix.diagonal dA * Qᵀ := by
      rw [hspec, show (1 : Matrix (Fin r) (Fin r) ℝ) = Q * Matrix.diagonal (fun _ ↦ 1) * Qᵀ by
        rw [Matrix.diagonal_one, Matrix.mul_one, hQQT],
        show (n + 1 : ℝ) • (Q * Matrix.diagonal μ * Qᵀ) +
          M • (Q * Matrix.diagonal (fun _ ↦ 1) * Qᵀ) =
          Q * (((n + 1 : ℝ) • Matrix.diagonal μ + M • Matrix.diagonal (fun _ ↦ 1))) * Qᵀ by
        simp [Matrix.mul_add, Matrix.add_mul]]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij, dA, μ]
    rw [hA_eq, orthog_conj_mul hQTQ, Matrix.diagonal_mul_diagonal,
      show Matrix.diagonal (fun i ↦ dA i * (dA i)⁻¹) = 1 by
        convert Matrix.diagonal_one (n := Fin r) (α := ℝ) with j
        exact mul_inv_cancel₀ (hdA_pos j).ne', Matrix.mul_one, hQQT]
  have hA_inv : ((n + 1 : ℝ) • S_bar + M • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹ =
      Q * Matrix.diagonal (fun j ↦ (dA j)⁻¹) * Qᵀ := Matrix.inv_eq_right_inv hA_rinv
  have hstat : (n + 1 : ℝ) • (S_bar * E_star) + M • E_star = S_bar := by
    calc (n + 1 : ℝ) • (S_bar * E_star) + M • E_star
      _ = (((n + 1 : ℝ) • S_bar + M • 1) * ((n + 1 : ℝ) • S_bar + M • 1)⁻¹) * S_bar := by
        rw [show E_star = lowRankSubspaceOptMatrix n S_bar M from rfl,
          lowRankSubspaceOptMatrix_def]; simp [Matrix.add_mul, Matrix.mul_assoc]
      _ = S_bar := by rw [hA_inv, hA_rinv, Matrix.one_mul]
  have hE_star_eq : E_star = Q * Matrix.diagonal (fun j ↦ μ j / dA j) * Qᵀ := by
    rw [show E_star = lowRankSubspaceOptMatrix n S_bar M from rfl, lowRankSubspaceOptMatrix_def,
      hA_inv, hspec, orthog_conj_mul hQTQ, Matrix.diagonal_mul_diagonal,
      show (fun j ↦ (dA j)⁻¹ * μ j) = (fun j ↦ μ j / dA j) from
        funext fun j ↦ by rw [div_eq_mul_inv, mul_comm]]
  have hE_symm : E_starᵀ = E_star := by
    simp [hE_star_eq, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hmul_c : ∀ A B : Matrix (Fin r) (Fin r) ℝ,
      (Qᵀ * A * Q) * (Qᵀ * B * Q) = Qᵀ * (A * B) * Q :=
    fun A B ↦ by simpa using orthog_conj_mul (by simpa using hQQT : (Qᵀ)ᵀ * Qᵀ = 1) (A := A)
  have htr_lin : ∀ E : Matrix (Fin r) (Fin r) ℝ,
      (S_bar * E).trace = ∑ j : Fin r, μ j * (Qᵀ * E * Q) j j := fun E ↦ by
    rw [← trace_conj_orthog hQTQ, ← hmul_c, hQSQ]; simp [μ, Matrix.trace, Matrix.diagonal_mul]
  let rem : Matrix (Fin r) (Fin r) ℝ → ℝ := fun F ↦ ∑ j : Fin r,
    (n : ℝ) * dA j * ((F j j - μ j / dA j) ^ 2 + ((∑ k : Fin r, (F j k) ^ 2) - (F j j) ^ 2))
  have h_eigen_risk : ∀ {E : Matrix (Fin r) (Fin r) ℝ}, Eᵀ = E →
      pgdRisk P X x β ξ ξ_query ((CFC.sqrt Sx)⁻¹ * (U * E * Uᵀ) * (CFC.sqrt Sx)⁻¹) =
        (M - ∑ j : Fin r, (n : ℝ) * (μ j) ^ 2 / dA j) + rem (Qᵀ * E * Q) := fun {E} hE ↦ by
    let F := Qᵀ * E * Q
    have hFT : Fᵀ = F := by simp [F, Matrix.transpose_mul, hE, Matrix.mul_assoc]
    have hFsq : Qᵀ * (E ^ 2) * Q = F * Fᵀ := by
      rw [sq, ← hmul_c]; change F * F = F * Fᵀ; rw [hFT]
    rw [pgdRisk_subspace_eq hSx hSβ h hU hE, htr_lin E,
      show (S_bar * (E ^ 2)).trace = ∑ j : Fin r, μ j * ∑ k : Fin r, (F j k) ^ 2 by
        rw [← trace_conj_orthog hQTQ, ← hmul_c, hQSQ, hFsq]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
        simp [μ, Matrix.mul_apply, sq],
      show (E ^ 2).trace = ∑ j : Fin r, ∑ k : Fin r, (F j k) ^ 2 by
        rw [← trace_conj_orthog hQTQ, hFsq]; simp [Matrix.trace, Matrix.mul_apply, sq]]
    exact quad_complete_sum (n : ℝ) M μ (fun j ↦ F j j) (fun j ↦ ∑ k, (F j k) ^ 2) dA
      (fun _ ↦ rfl) (fun j ↦ (hdA_pos j).ne')
  have hF_star : Qᵀ * E_star * Q = Matrix.diagonal (fun j ↦ μ j / dA j) := by
    rw [hE_star_eq, ← Matrix.mul_assoc Qᵀ, ← Matrix.mul_assoc Qᵀ, hQTQ, Matrix.one_mul,
      Matrix.mul_assoc, hQTQ, Matrix.mul_one]
  have hval_mu : pgdRisk P X x β ξ ξ_query
      ((CFC.sqrt Sx)⁻¹ * (U * E_star * Uᵀ) * (CFC.sqrt Sx)⁻¹) =
      M - ∑ j : Fin r, (n : ℝ) * (μ j) ^ 2 / dA j := by
    rw [h_eigen_risk hE_symm, show rem (Qᵀ * E_star * Q) = 0 from Finset.sum_eq_zero fun j _ ↦ by
      rw [hF_star, Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj])
        (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]; simp, add_zero]
  have hval_tr : pgdRisk P X x β ξ ξ_query
      ((CFC.sqrt Sx)⁻¹ * (U * E_star * Uᵀ) * (CFC.sqrt Sx)⁻¹) =
      M - (n : ℝ) * (S_bar * E_star).trace := by
    rw [hval_mu, htr_lin E_star, hF_star, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp; ring
  have hmin : IsMinOn (fun E : Matrix (Fin r) (Fin r) ℝ ↦
      pgdRisk P X x β ξ ξ_query ((CFC.sqrt Sx)⁻¹ * (U * E * Uᵀ) * (CFC.sqrt Sx)⁻¹))
      {E | Eᵀ = E} E_star := fun E hE ↦ by
    change pgdRisk P X x β ξ ξ_query ((CFC.sqrt Sx)⁻¹ * (U * E_star * Uᵀ) * (CFC.sqrt Sx)⁻¹) ≤
      pgdRisk P X x β ξ ξ_query ((CFC.sqrt Sx)⁻¹ * (U * E * Uᵀ) * (CFC.sqrt Sx)⁻¹)
    rw [hval_mu, h_eigen_risk hE]
    have hrem_nn : 0 ≤ rem (Qᵀ * E * Q) := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (hdA_pos j).le) (add_nonneg (sq_nonneg _)
        (sub_nonneg.mpr <| Finset.single_le_sum (fun k _ ↦ sq_nonneg ((Qᵀ * E * Q) j k))
          (Finset.mem_univ j)))
    linarith
  refine ⟨hE_symm, hmin, hval_mu.trans ?_, hstat, hval_tr⟩
  congr 1; rw [← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r))))]
  exact Finset.sum_congr rfl fun i _ ↦ by
    dsimp only [μ, dA]; rw [hS_bar.eigenvalues_apply_equivOfCardEq i]

/-! ### 3. Cauchy interlacing and optimal rank-`r` symmetric risk -/

private lemma exists_orthonormal_symm_factorization {A : Matrix (Fin d) (Fin d) ℝ}
    (hr : r ≤ d) (hA_rank : A.rank ≤ r) (hA_symm : Aᵀ = A) :
    ∃ (U : Matrix (Fin d) (Fin r) ℝ) (E : Matrix (Fin r) (Fin r) ℝ),
      Uᵀ * U = 1 ∧ Eᵀ = E ∧ A = U * E * Uᵀ := by
  classical
  have hA : A.IsHermitian := by rwa [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
  let S_nz : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ hA.eigenvalues i ≠ 0
  have hcard_nz : S_nz.card ≤ r := by
    simpa [S_nz, Fintype.card_subtype] using hA.rank_eq_card_non_zero_eigs.symm.trans_le hA_rank
  obtain ⟨J, hSJ, hJ_card⟩ :=
    Finset.exists_superset_card_eq hcard_nz (by simpa using hr : r ≤ Fintype.card (Fin d))
  let emb : Fin r ≃ J := (Finset.equivFinOfCardEq hJ_card).symm; let f := fun j ↦ (emb j).1
  have hf_inj : Function.Injective f := fun _ _ h ↦ emb.injective (Subtype.ext h)
  obtain ⟨hVTV, _, hspec, _⟩ := eigenvectorUnitary_props hA
  let V : Matrix (Fin d) (Fin d) ℝ := hA.eigenvectorUnitary; let U := V.submatrix id f
  let E : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun j ↦ hA.eigenvalues (f j)
  have hUTU : Uᵀ * U = 1 := by
    ext j₁ j₂; rw [show (Uᵀ * U) j₁ j₂ = (Vᵀ * V) (f j₁) (f j₂) by simp [U, Matrix.mul_apply],
      hVTV, Matrix.one_apply, Matrix.one_apply]; simp [hf_inj.eq_iff]
  refine ⟨U, E, hUTU, Matrix.diagonal_transpose _, ?_⟩; ext k l
  rw [show A k l = ∑ i : Fin d, V k i * hA.eigenvalues i * V l i by
    rw [congrFun (congrFun hspec k) l, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_diagonal, Matrix.transpose_apply],
    show (U * E * Uᵀ) k l = ∑ i ∈ J, V k i * hA.eigenvalues i * V l i by
      rw [show (U * E * Uᵀ) k l = ∑ j : Fin r, V k (f j) * hA.eigenvalues (f j) * V l (f j) by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_diagonal]; rfl,
        ← Finset.sum_coe_sort J, ← Equiv.sum_comp emb]]
  refine (Finset.sum_subset (Finset.subset_univ J) fun i _ hiJ ↦ ?_).symm
  have hi0 : hA.eigenvalues i = 0 := by
    by_contra hne; exact hiJ (hSJ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
  simp [hi0]
private lemma eigenvalues₀_subspace_le {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian)
    {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hSB : (Uᵀ * S * U).IsHermitian)
    (j : Fin (Fintype.card (Fin r))) :
    hSB.eigenvalues₀ j ≤ hS.eigenvalues₀ (Fin.castLE (by
      have hU' : Uᴴ * U = 1 := by rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.Interlaces.conjTranspose_mul_mul hS hU').card_le) j) := by
  have hU' : Uᴴ * U = 1 := by rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hint := Matrix.Interlaces.conjTranspose_mul_mul hS hU'
  have hmat : Uᵀ * S * U = Uᴴ * S * U := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [congrFun (eigenvalues₀_congr hmat hSB (Matrix.isHermitian_conjTranspose_mul_mul U hS)) j,
    ← Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀,
    ← Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀]
  have hle := hint.eigenvaluesInc_le j.rev
  rwa [show (⟨(j.rev).1 + (Fintype.card (Fin d) - Fintype.card (Fin r)),
      by have := (j.rev).2; have := hint.card_le; omega⟩ : Fin (Fintype.card (Fin d))) =
      (Fin.castLE hint.card_le j).rev by
    ext; have := j.2; have := hint.card_le; dsimp [Fin.rev]; omega] at hle
private lemma spectral_gain_mono (n : ℕ) {M a b : ℝ} (hM : 0 < M) (ha : 0 ≤ a) (hab : a ≤ b) :
    (n : ℝ) * a ^ 2 / (((n : ℝ) + 1) * a + M) ≤ (n : ℝ) * b ^ 2 / (((n : ℝ) + 1) * b + M) := by
  have hb : 0 ≤ b := ha.trans hab; have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ (by linarith [mul_nonneg hn1 ha]) (by linarith [mul_nonneg hn1 hb])]
  have hdiff : (n : ℝ) * b ^ 2 * (((n : ℝ) + 1) * a + M) -
      (n : ℝ) * a ^ 2 * (((n : ℝ) + 1) * b + M) =
      (n : ℝ) * (b - a) * (((n : ℝ) + 1) * (a * b) + M * (a + b)) := by ring
  linarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hab))
    (add_nonneg (mul_nonneg hn1 (mul_nonneg ha hb)) (mul_nonneg hM.le (add_nonneg ha hb)))]
private lemma eigenvalues₀_diagonal_of_antitone {k : ℕ} {lam : Fin k → ℝ} (hlam : Antitone lam)
    (hD : (Matrix.diagonal lam).IsHermitian) (i : Fin (Fintype.card (Fin k))) :
    hD.eigenvalues₀ i = lam (Fin.cast (Fintype.card_fin k) i) := by
  have hmat : Matrix.diagonal (fun j ↦ -lam j) = -Matrix.diagonal lam :=
    (Matrix.diagonal_neg lam).symm
  have hDneg : (Matrix.diagonal (fun j ↦ -lam j)).IsHermitian := hmat ▸ hD.neg
  have hinc := Matrix.IsHermitian.eigenvaluesInc_diagonal (𝕜 := ℝ)
    (fun _ _ hab ↦ neg_le_neg (hlam hab)) hDneg i
  rw [congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hmat hDneg hD.neg) i,
    hD.eigenvaluesInc_neg i, hD.eigenvaluesInc_rev_eq_eigenvalues₀ i] at hinc
  exact neg_inj.mp hinc
/-- The symmetric part `(2⁻¹ : ℝ) • (S + Sᵀ)` of any `d × d` real matrix is Hermitian. -/
theorem isHermitian_half_add_transpose (S : Matrix (Fin d) (Fin d) ℝ) :
    ((2⁻¹ : ℝ) • (S + Sᵀ)).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm]
/-- `d × r` matrix whose columns are the top-`r` unit eigenvectors of a symmetric matrix `S`. -/
def topEigenvectorMatrix {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian) (hr : r ≤ d) :
    Matrix (Fin d) (Fin r) ℝ :=
  (hS.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ).submatrix id fun j : Fin r ↦
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))) (Fin.castLE (by simpa) j)
theorem topEigenvectorMatrix_def {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian)
    (hr : r ≤ d) : topEigenvectorMatrix hS hr =
      (hS.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ).submatrix id fun j : Fin r ↦
        Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
          (Fin.castLE (by simpa) j) := by rfl
@[simp, grind =] theorem topEigenvectorMatrix_apply {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (hr : r ≤ d) (i : Fin d) (j : Fin r) :
    topEigenvectorMatrix hS hr i j = (hS.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) i
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
        (Fin.castLE (by simpa) j)) := by rfl
private lemma topEigenvectorMatrix_congr {A B : Matrix (Fin d) (Fin d) ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hr : r ≤ d) :
    topEigenvectorMatrix hA hr = topEigenvectorMatrix hB hr := by subst h; rfl
private def topEigCol (hr : r ≤ d) (j : Fin r) : Fin d :=
  Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
    (Fin.castLE (by simpa using hr) j)
private lemma topEigCol_injective (hr : r ≤ d) : Function.Injective (topEigCol hr) :=
  (Fintype.equivOfCardEq _).injective.comp (Fin.castLE_injective (by simpa using hr))
theorem topEigenvectorMatrix_transpose_mul_self {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (hr : r ≤ d) :
    (topEigenvectorMatrix hS hr)ᵀ * topEigenvectorMatrix hS hr = 1 := by
  obtain ⟨hVTV, _, _, _⟩ := eigenvectorUnitary_props hS; ext j₁ j₂
  rw [show ((topEigenvectorMatrix hS hr)ᵀ * topEigenvectorMatrix hS hr) j₁ j₂ =
      ((hS.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ * hS.eigenvectorUnitary)
        (topEigCol hr j₁) (topEigCol hr j₂) by
      simp [topEigenvectorMatrix_apply, topEigCol, Matrix.mul_apply],
    hVTV, Matrix.one_apply, Matrix.one_apply]; simp [(topEigCol_injective hr).eq_iff]
theorem topEigenvectorMatrix_quad {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (hr : r ≤ d) :
    (topEigenvectorMatrix hS hr)ᵀ * S * topEigenvectorMatrix hS hr =
      Matrix.diagonal (fun j : Fin r ↦ hS.eigenvalues₀ (Fin.castLE (by simpa using hr) j)) := by
  obtain ⟨_, _, _, hVSV⟩ := eigenvectorUnitary_props hS; ext j₁ j₂
  rw [show ((topEigenvectorMatrix hS hr)ᵀ * S * topEigenvectorMatrix hS hr) j₁ j₂ =
      ((hS.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ * S * hS.eigenvectorUnitary)
        (topEigCol hr j₁) (topEigCol hr j₂) by
      simp [topEigenvectorMatrix_apply, topEigCol, Matrix.mul_apply, Finset.sum_mul, mul_assoc],
    hVSV, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h12 : j₁ = j₂
  · subst h12; simp [topEigCol, hS.eigenvalues_apply_equivOfCardEq]
  · simp [h12, show topEigCol hr j₁ ≠ topEigCol hr j₂ from
      fun hc ↦ h12 (topEigCol_injective hr hc)]

/-- Explicit rank-`≤ r` symmetric preconditioner constructed from the top-`r` eigenvectors of
the whitened task covariance `CFC.sqrt Sx * Sβ * CFC.sqrt Sx`. -/
def lowRankOptWeight (n : ℕ) (Sx Sβ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) (r : ℕ) (hr : r ≤ d) :
    Matrix (Fin d) (Fin d) ℝ :=
  let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx
  let U := topEigenvectorMatrix (isHermitian_half_add_transpose S) hr
  (CFC.sqrt Sx)⁻¹ * (U * lowRankSubspaceOptMatrix n (Uᵀ * S * U) (S.trace + σ ^ 2) * Uᵀ) *
    (CFC.sqrt Sx)⁻¹
theorem lowRankOptWeight_def (n : ℕ) (Sx Sβ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) (r : ℕ)
    (hr : r ≤ d) : lowRankOptWeight n Sx Sβ σ r hr =
      let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx
      let U := topEigenvectorMatrix (isHermitian_half_add_transpose S) hr
      (CFC.sqrt Sx)⁻¹ * (U * lowRankSubspaceOptMatrix n (Uᵀ * S * U) (S.trace + σ ^ 2) * Uᵀ) *
        (CFC.sqrt Sx)⁻¹ := by rfl
@[simp, grind =] theorem lowRankOptWeight_apply (n : ℕ) (Sx Sβ : Matrix (Fin d) (Fin d) ℝ)
    (σ : ℝ) (r : ℕ) (hr : r ≤ d) (i j : Fin d) : lowRankOptWeight n Sx Sβ σ r hr i j =
      (let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx
       let U := topEigenvectorMatrix (isHermitian_half_add_transpose S) hr
       (CFC.sqrt Sx)⁻¹ * (U * lowRankSubspaceOptMatrix n (Uᵀ * S * U) (S.trace + σ ^ 2) * Uᵀ) *
         (CFC.sqrt Sx)⁻¹) i j := by rfl
theorem lowRankOptWeight_eq_of_isHermitian (n : ℕ)
    (hS : (CFC.sqrt Sx * Sβ * CFC.sqrt Sx).IsHermitian) (σ : ℝ) (r : ℕ) (hr : r ≤ d) :
    lowRankOptWeight n Sx Sβ σ r hr =
      let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx; let U := topEigenvectorMatrix hS hr
      (CFC.sqrt Sx)⁻¹ * (U * lowRankSubspaceOptMatrix n (Uᵀ * S * U) (S.trace + σ ^ 2) * Uᵀ) *
        (CFC.sqrt Sx)⁻¹ := by
  let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx
  have hST : Sᵀ = S := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.eq
  have h_eq : (2⁻¹ : ℝ) • (S + Sᵀ) = S := by rw [hST, ← two_smul ℝ S, smul_smul]; norm_num
  rw [lowRankOptWeight_def]; dsimp only
  rw [topEigenvectorMatrix_congr h_eq (isHermitian_half_add_transpose S) hS hr]

/-- Optimal rank-`≤ r` symmetric PGD population risk under positive-definite `Sx`,
positive-semidefinite `Sβ`, and `0 < S.trace + σ^2`. -/
theorem low_rank_attn_psd (hSx : Sx.PosDef) (hSβ : Sβ.PosSemidef)
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query)
    (hM : 0 < (CFC.sqrt Sx * Sβ * CFC.sqrt Sx).trace + σ ^ 2) (hr : r ≤ d) :
    let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx
    let hS := (posSemidef_whitenedTaskCov (Sx := Sx) hSβ).isHermitian
    let M := S.trace + σ ^ 2; let W_r := lowRankOptWeight n Sx Sβ σ r hr
    let val := M - ∑ i : Fin r,
      (n : ℝ) * (hS.eigenvalues₀ (Fin.castLE (by simpa using hr) i)) ^ 2 /
        (((n : ℝ) + 1) * hS.eigenvalues₀ (Fin.castLE (by simpa using hr) i) + M)
    W_r ∈ lowRankSymmSet d r ∧ IsMinOn (pgdRisk P X x β ξ ξ_query) (lowRankSymmSet d r) W_r ∧
    pgdRisk P X x β ξ ξ_query W_r = val ∧ optLowRankSymmPgdRisk P X x β ξ ξ_query r = val ∧
    (∀ i : Fin r,
      0 < ((n : ℝ) + 1) * hS.eigenvalues₀ (Fin.castLE (by simpa using hr) i) + M) := by
  intro S hS M W_r val
  have hS_psd : S.PosSemidef := posSemidef_whitenedTaskCov hSβ
  let U_top := topEigenvectorMatrix hS hr
  have hsub_top := pgdRisk_subspace_min_eq (n := n) hSx hSβ h hM
    (topEigenvectorMatrix_transpose_mul_self hS hr)
  let E_top := lowRankSubspaceOptMatrix n (U_topᵀ * S * U_top) M
  have hE_topT : E_topᵀ = E_top := hsub_top.1
  have hWr_eq : W_r = (CFC.sqrt Sx)⁻¹ * (U_top * E_top * U_topᵀ) * (CFC.sqrt Sx)⁻¹ :=
    lowRankOptWeight_eq_of_isHermitian n hS σ r hr
  have hmem : W_r ∈ lowRankSymmSet d r := by
    have hRxT : ((CFC.sqrt Sx)⁻¹)ᵀ = (CFC.sqrt Sx)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, cfcSqrt_transpose_eq]
    rw [mem_lowRankSymmSet, hWr_eq, Matrix.rank_le_iff_exists_eq_mul]
    exact ⟨⟨(CFC.sqrt Sx)⁻¹ * (U_top * E_top), U_topᵀ * (CFC.sqrt Sx)⁻¹,
      by simp [Matrix.mul_assoc]⟩,
      by simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hRxT, hE_topT,
        Matrix.mul_assoc]⟩
  have hden_pos : ∀ i : Fin r,
      0 < ((n : ℝ) + 1) * hS.eigenvalues₀ (Fin.castLE (by simpa using hr) i) + M := fun i ↦ by
    linarith [mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
      (hS_psd.eigenvalues₀_nonneg (Fin.castLE (by simpa using hr) i))]
  let lam_top : Fin r → ℝ := fun j ↦ hS.eigenvalues₀ (Fin.castLE (by simpa using hr) j)
  have hlam_anti : Antitone lam_top := fun _ _ hab ↦ hS.eigenvalues₀_antitone (by simpa using hab)
  let e_r : Fin (Fintype.card (Fin r)) ≃ Fin r := (Fin.castOrderIso (Fintype.card_fin r)).toEquiv
  have hWr_val : pgdRisk P X x β ξ ξ_query W_r = val := by
    rw [hWr_eq, hsub_top.2.2.1]; dsimp only [val]; congr 1
    rw [← Equiv.sum_comp e_r]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hD : (Matrix.diagonal lam_top).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.diagonal_transpose]
    have hSB_symm : (U_topᵀ * S * U_top).IsHermitian := (posSemidef_subspace hS_psd U_top).1
    have hSB_eq : hSB_symm.eigenvalues₀ k = lam_top (e_r k) :=
      (congrFun (eigenvalues₀_congr (topEigenvectorMatrix_quad hS hr) hSB_symm hD) k).trans
        (eigenvalues₀_diagonal_of_antitone hlam_anti hD k)
    change (n : ℝ) * (hSB_symm.eigenvalues₀ k) ^ 2 /
        (((n : ℝ) + 1) * hSB_symm.eigenvalues₀ k + M) =
      (n : ℝ) * (lam_top (e_r k)) ^ 2 / (((n : ℝ) + 1) * lam_top (e_r k) + M)
    rw [hSB_eq]
  have hRx_det : IsUnit (CFC.sqrt Sx).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hSx.isStrictlyPositive.isUnit_cfcSqrt Sx)
  have hmin : IsMinOn (pgdRisk P X x β ξ ξ_query) (lowRankSymmSet d r) W_r := fun W hW ↦ by
    change pgdRisk P X x β ξ ξ_query W_r ≤ pgdRisk P X x β ξ ξ_query W
    let W_bar := CFC.sqrt Sx * W * CFC.sqrt Sx
    have hW_bar_rank : W_bar.rank ≤ r :=
      (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hW.1)
    have hW_bar_symm : W_barᵀ = W_bar := by
      simp [W_bar, Matrix.transpose_mul, cfcSqrt_transpose_eq, hW.2, Matrix.mul_assoc]
    obtain ⟨U, E, hU, hE, hW_bar_fac⟩ :=
      exists_orthonormal_symm_factorization hr hW_bar_rank hW_bar_symm
    have hW_recover : W = (CFC.sqrt Sx)⁻¹ * (U * E * Uᵀ) * (CFC.sqrt Sx)⁻¹ := by
      rw [← Matrix.one_mul W, ← Matrix.nonsing_inv_mul _ hRx_det, ← Matrix.mul_one (_ * W),
        ← Matrix.mul_nonsing_inv _ hRx_det]; simp only [W_bar, ← hW_bar_fac, Matrix.mul_assoc]
    have hsub := pgdRisk_subspace_min_eq (n := n) hSx hSβ h hM hU
    refine le_trans ?_ (show pgdRisk P X x β ξ ξ_query
        ((CFC.sqrt Sx)⁻¹ * (U * lowRankSubspaceOptMatrix n (Uᵀ * S * U) M * Uᵀ) *
          (CFC.sqrt Sx)⁻¹) ≤ pgdRisk P X x β ξ ξ_query W by rw [hW_recover]; exact hsub.2.1 hE)
    rw [hWr_val]; dsimp only [val]
    rw [hsub.2.2.1, ← Equiv.sum_comp e_r
      (fun i ↦ (n : ℝ) * (lam_top i) ^ 2 / (((n : ℝ) + 1) * lam_top i + M))]
    have hSB_psd := posSemidef_subspace hS_psd U
    suffices (∑ k : Fin (Fintype.card (Fin r)),
        (n : ℝ) * (hSB_psd.isHermitian.eigenvalues₀ k) ^ 2 /
          (((n : ℝ) + 1) * hSB_psd.isHermitian.eigenvalues₀ k + M)) ≤
        ∑ k : Fin (Fintype.card (Fin r)),
          (n : ℝ) * (lam_top (e_r k)) ^ 2 / (((n : ℝ) + 1) * lam_top (e_r k) + M) by
      change M - _ ≤ M - _; linarith
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hinter := eigenvalues₀_subspace_le hS hU hSB_psd.isHermitian k
    rw [show hS.eigenvalues₀ (Fin.castLE (by
        have hU' : Uᴴ * U = 1 := by rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (Matrix.Interlaces.conjTranspose_mul_mul hS hU').card_le) k) =
        lam_top (e_r k) by dsimp [lam_top, e_r]; congr 1] at hinter
    exact spectral_gain_mono n hM (hSB_psd.eigenvalues₀_nonneg k) hinter
  have hopt_eq : optLowRankSymmPgdRisk P X x β ξ ξ_query r = val := by
    rw [← hWr_val]; refine le_antisymm (optLowRankSymmPgdRisk_le P X x β ξ ξ_query hmem) ?_
    rw [optLowRankSymmPgdRisk_def]
    exact le_csInf ((lowRankSymmSet_nonempty d r).image _) fun _ ⟨W, hW, hval⟩ ↦ hval ▸ hmin hW
  exact ⟨hmem, hmin, hWr_val, hopt_eq, hden_pos⟩

/-- Optimal rank-`≤ r` symmetric PGD population risk for positive-definite feature and task
covariances `Sx` and `Sβ` across all dimensions `d, n, r : ℕ` with `r ≤ d`. -/
theorem low_rank_attn (hSx : Sx.PosDef) (hSβ : Sβ.PosDef)
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) (hr : r ≤ d) :
    let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx
    let hS := (posDef_whitenedTaskCov hSx hSβ).isHermitian
    let M := S.trace + σ ^ 2; let W_r := lowRankOptWeight n Sx Sβ σ r hr
    let val := M - ∑ i : Fin r,
      (n : ℝ) * (hS.eigenvalues₀ (Fin.castLE (by simpa using hr) i)) ^ 2 /
        (((n : ℝ) + 1) * hS.eigenvalues₀ (Fin.castLE (by simpa using hr) i) + M)
    W_r ∈ lowRankSymmSet d r ∧ IsMinOn (pgdRisk P X x β ξ ξ_query) (lowRankSymmSet d r) W_r ∧
    pgdRisk P X x β ξ ξ_query W_r = val ∧ optLowRankSymmPgdRisk P X x β ξ ξ_query r = val ∧
    (∀ i : Fin r,
      0 < ((n : ℝ) + 1) * hS.eigenvalues₀ (Fin.castLE (by simpa using hr) i) + M) := by
  by_cases hd : d = 0
  · subst hd; obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr; intro S hS M W_r val
    have hW0 : ∀ W : Matrix (Fin 0) (Fin 0) ℝ, W = 0 := fun W ↦ by ext i; exact Fin.elim0 i
    have hval0 : pgdRisk P X x β ξ ξ_query 0 = M := by
      simpa [M, S] using pgdRisk_independent_eq hSx.posSemidef hSβ.posSemidef h 0
    refine ⟨hW0 W_r ▸ zero_mem_lowRankSymmSet 0 0, fun W _ ↦ ?_,
      by rw [hW0 W_r, hval0]; simp [val],
      by rw [optLowRankSymmPgdRisk_zero, hval0]; simp [val], fun i ↦ Fin.elim0 i⟩
    change pgdRisk P X x β ξ ξ_query W_r ≤ pgdRisk P X x β ξ ξ_query W; rw [hW0 W_r, hW0 W]
  · have hS_pd : (CFC.sqrt Sx * Sβ * CFC.sqrt Sx).PosDef := posDef_whitenedTaskCov hSx hSβ
    have htr_pos : 0 < (CFC.sqrt Sx * Sβ * CFC.sqrt Sx).trace := by
      rw [hS_pd.isHermitian.trace_eq_sum_eigenvalues]
      exact Finset.sum_pos (fun i _ ↦ hS_pd.eigenvalues_pos i)
        ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩
    exact low_rank_attn_psd hSx hSβ.posSemidef h
      (add_pos_of_pos_of_nonneg htr_pos (sq_nonneg σ)) hr

/-! ### 4. Full-rank and noiseless spectral risk reductions -/

/-- The trace of any symmetric `d × d` real matrix equals the sum of its sorted eigenvalues. -/
theorem trace_eq_sum_eigenvalues₀ {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian) :
    S.trace = ∑ i : Fin (Fintype.card (Fin d)), hS.eigenvalues₀ i := by
  rw [hS.trace_eq_sum_eigenvalues,
    ← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))]
  exact Finset.sum_congr rfl fun i _ ↦ hS.eigenvalues_apply_equivOfCardEq i
/-- Removing the rank restriction (`r = d`) equates the symmetric rank-constrained optimal PGD
risk with the unconstrained optimal PGD risk under independent Gaussian linear data. -/
theorem optLowRankSymmPgdRisk_full_eq_optPgdRisk (hSx : Sx.PosDef) (hSβ : Sβ.PosDef)
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) :
    optLowRankSymmPgdRisk P X x β ξ ξ_query d = optPgdRisk P X x β ξ ξ_query := by
  refine le_antisymm ?_ (optPgdRisk_le_optLowRankSymmPgdRisk P X x β ξ ξ_query d)
  have hthm := independent_optimal_pgd hSx hSβ h; let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx
  let A := (n + 1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) + (S.trace + σ ^ 2) • S⁻¹
  let W_opt := (CFC.sqrt Sx)⁻¹ * A⁻¹ * (CFC.sqrt Sx)⁻¹
  have hST : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (posDef_whitenedTaskCov hSx hSβ).isHermitian.eq
  have hRxT : ((CFC.sqrt Sx)⁻¹)ᵀ = (CFC.sqrt Sx)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, cfcSqrt_transpose_eq]
  have hW_mem : W_opt ∈ lowRankSymmSet d d := ⟨by simpa using Matrix.rank_le_width W_opt, by
    simp [W_opt, A, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_add,
      Matrix.transpose_smul, hST, hRxT, Matrix.mul_assoc]⟩
  exact (optLowRankSymmPgdRisk_le P X x β ξ ξ_query hW_mem).trans
    (le_of_eq (hthm.2.1.trans hthm.2.2.1.symm))
/-- Unconstrained and noiseless (`σ = 0`) spectral risk formula under independent Gaussian linear
data with positive-definite covariances `Sx` and `Sβ`. -/
theorem optPgdRisk_independent_noiseless_spectral (hSx : Sx.PosDef) (hSβ : Sβ.PosDef)
    (h : IsIndependentLinearData P Sx Sβ 0 X x β ξ ξ_query) :
    let S := CFC.sqrt Sx * Sβ * CFC.sqrt Sx; let hS := posDef_whitenedTaskCov hSx hSβ
    let M := S.trace; let val := ∑ i : Fin (Fintype.card (Fin d)),
      (hS.isHermitian.eigenvalues₀ i + M) / ((n : ℝ) + 1 + M / hS.isHermitian.eigenvalues₀ i)
    (∀ i : Fin (Fintype.card (Fin d)), 0 < hS.isHermitian.eigenvalues₀ i) ∧
    (∀ i : Fin (Fintype.card (Fin d)), 0 < (n : ℝ) + 1 + M / hS.isHermitian.eigenvalues₀ i) ∧
    optPgdRisk P X x β ξ ξ_query = val ∧ optAttRisk P X x β ξ ξ_query = val ∧
    optSsmRisk P X x β ξ ξ_query = val ∧ optLowRankSymmPgdRisk P X x β ξ ξ_query d = val := by
  intro S hS M val
  have heig_pos : ∀ i : Fin (Fintype.card (Fin d)), 0 < hS.isHermitian.eigenvalues₀ i :=
    fun i ↦ by rw [← hS.isHermitian.eigenvalues_apply_equivOfCardEq i]; exact hS.eigenvalues_pos _
  have hM_eq : M = ∑ i : Fin (Fintype.card (Fin d)), hS.isHermitian.eigenvalues₀ i :=
    trace_eq_sum_eigenvalues₀ hS.isHermitian
  have hM_nn : 0 ≤ M := hM_eq ▸ Finset.sum_nonneg fun i _ ↦ (heig_pos i).le
  have hden_pos : ∀ i : Fin (Fintype.card (Fin d)),
      0 < (n : ℝ) + 1 + M / hS.isHermitian.eigenvalues₀ i := fun i ↦ by
    linarith [div_nonneg hM_nn (heig_pos i).le, show (0 : ℝ) < (n : ℝ) + 1 by positivity]
  have hlow := low_rank_attn hSx hSβ h (le_rfl : d ≤ d)
  have hfull := optLowRankSymmPgdRisk_full_eq_optPgdRisk hSx hSβ h
  have hpgd : optPgdRisk P X x β ξ ξ_query = val := by
    rw [← hfull, hlow.2.2.2.1, show S.trace + (0 : ℝ) ^ 2 = M by simp [M]]
    let e_d : Fin (Fintype.card (Fin d)) ≃ Fin d :=
      (Fin.castOrderIso (Fintype.card_fin d)).toEquiv
    rw [show (∑ j : Fin d, (n : ℝ) * (hS.isHermitian.eigenvalues₀ (Fin.castLE (by simp) j)) ^ 2 /
          (((n : ℝ) + 1) * hS.isHermitian.eigenvalues₀ (Fin.castLE (by simp) j) + M)) =
        ∑ i : Fin (Fintype.card (Fin d)), (n : ℝ) * (hS.isHermitian.eigenvalues₀ i) ^ 2 /
          (((n : ℝ) + 1) * hS.isHermitian.eigenvalues₀ i + M) by
      rw [← Equiv.sum_comp e_d]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show Fin.castLE (by simp) (e_d i) = i by ext; rfl],
      hM_eq, ← Finset.sum_sub_distrib, ← hM_eq]; dsimp only [val]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let lam := hS.isHermitian.eigenvalues₀ i; have hlam : 0 < lam := heig_pos i
    have hden1 : 0 < ((n : ℝ) + 1) * lam + M := by
      nlinarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity]
    change lam - (n : ℝ) * lam ^ 2 / (((n : ℝ) + 1) * lam + M) =
      (lam + M) / ((n : ℝ) + 1 + M / lam)
    field_simp [hden1.ne', (hden_pos i).ne', hlam.ne']; ring
  have heqv := optRisk_equivalence_of_isIndependentLinearData h
  exact ⟨heig_pos, hden_pos, hpgd, heqv.1.symm.trans hpgd, heqv.2.2.1.symm.trans hpgd,
    hfull.trans hpgd⟩

/-! ### 5. Non-degenerate two-dimensional Gaussian witness -/

/-- Non-degenerate `d = 2, n = 2, r = 1` Gaussian independent linear data witness with
`Sx = 1`, `Sβ = diagonal ![2, 1]`, and `σ = 1`, exhibiting explicit rational optimal risks
`102 / 35 < 16 / 5 < 4` across full-rank, rank-`1`, and rank-`0` symmetric preconditioners. -/
theorem low_rank_attn_witness_dim2 :
    let Ω₂ := (Fin 2 → EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ)
    let Sx : Matrix (Fin 2) (Fin 2) ℝ := 1; let Sβ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    let P := indepDataLaw 2 2 Sx Sβ 1
    let X : Ω₂ → Matrix (Fin 2) (Fin 2) ℝ := fun ω ↦ Matrix.of fun i k ↦ ω.1 i k
    let x : Ω₂ → Fin 2 → ℝ := fun ω ↦ ω.2.1.ofLp; let β : Ω₂ → Fin 2 → ℝ := fun ω ↦ ω.2.2.1.ofLp
    let ξ : Ω₂ → Fin 2 → ℝ := fun ω i ↦ ω.2.2.2 i.castSucc
    let ξ_query : Ω₂ → ℝ := fun ω ↦ ω.2.2.2 (Fin.last 2)
    IsIndependentLinearData P Sx Sβ 1 X x β ξ ξ_query ∧
    pgdRisk P X x β ξ ξ_query 0 = 4 ∧ optLowRankSymmPgdRisk P X x β ξ ξ_query 1 = 16 / 5 ∧
    optLowRankSymmPgdRisk P X x β ξ ξ_query 2 = 102 / 35 ∧
    optPgdRisk P X x β ξ ξ_query = 102 / 35 ∧
    optLowRankSymmPgdRisk P X x β ξ ξ_query 2 < optLowRankSymmPgdRisk P X x β ξ ξ_query 1 ∧
    optLowRankSymmPgdRisk P X x β ξ ξ_query 1 < pgdRisk P X x β ξ ξ_query 0 := by
  intro Ω₂ Sx Sβ P X x β ξ ξ_q
  have hSx : Sx.PosDef := Matrix.PosDef.one
  have hSβ : Sβ.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hlaw : IsIndependentLinearData P Sx Sβ 1 X x β ξ ξ_q :=
    isIndependentLinearData_indepDataLaw 2 2 Sx Sβ 1
  have hS_eq : CFC.sqrt Sx * Sβ * CFC.sqrt Sx = diagonal ![2, (1 : ℝ)] := by
    simp [Sx, Sβ, CFC.sqrt_one]
  have hM_eq : (CFC.sqrt Sx * Sβ * CFC.sqrt Sx).trace + (1 : ℝ) ^ 2 = 4 := by
    rw [hS_eq, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  have hanti : Antitone (![2, (1 : ℝ)]) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hD : (diagonal ![2, (1 : ℝ)]).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.diagonal_transpose]
  have heig : ∀ i, (posDef_whitenedTaskCov hSx hSβ).isHermitian.eigenvalues₀ i =
      ![2, (1 : ℝ)] (Fin.cast (Fintype.card_fin 2) i) := fun i ↦
    (congrFun (eigenvalues₀_congr hS_eq (posDef_whitenedTaskCov hSx hSβ).isHermitian hD) i).trans
      (eigenvalues₀_diagonal_of_antitone hanti hD i)
  have hr0 : pgdRisk P X x β ξ ξ_q 0 = 4 := by
    have heq := pgdRisk_independent_eq hSx.posSemidef hSβ.posSemidef hlaw 0; dsimp only at heq
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.transpose_zero, Matrix.trace_zero] at heq
    linarith [hM_eq]
  have hr1 : optLowRankSymmPgdRisk P X x β ξ ξ_q 1 = 16 / 5 := by
    rw [(low_rank_attn hSx hSβ hlaw (by decide : 1 ≤ 2)).2.2.2.1, hM_eq, Fin.sum_univ_one, heig]
    norm_num [Fin.cast]
  have hr2 : optLowRankSymmPgdRisk P X x β ξ ξ_q 2 = 102 / 35 := by
    rw [(low_rank_attn hSx hSβ hlaw (by decide : 2 ≤ 2)).2.2.2.1, hM_eq, Fin.sum_univ_two,
      heig, heig]; norm_num [Fin.cast]
  have hfull := optLowRankSymmPgdRisk_full_eq_optPgdRisk hSx hSβ hlaw
  refine ⟨hlaw, hr0, hr1, hr2, hfull.symm.trans hr2, ?_, ?_⟩ <;> linarith
end Papers.arxiv_2407_10005
