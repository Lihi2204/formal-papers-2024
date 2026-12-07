module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youbang Sun, Shixiang Chen, Alfredo Garcia,
   Shahin Shahrampour, "Retraction-Free Decentralized Non-convex Optimization with Orthogonal
   Constraints", arXiv:2405.11590 (v2), https://arxiv.org/abs/2405.11590. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11590.GlobalConvergence
public import Papers.arxiv_2405_11590.LocalLinearConvergence

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Section 5.1 Decentralized PCA Joint Non-Vacuity Witness (`arXiv:2405.11590v2`)

This module defines the decentralized PCA objective `pcaObj` from Section 5.1
(`\eqref{eq:numerical}`, `root.tex:742-750`) and constructs an explicit non-degenerate 3-agent
heterogeneous decentralized PCA instance on a connected 3-node ring network (`σ_W = 1 / 4`)
jointly witnessing all hypotheses and convergence conclusions of `drfgtIter_safe_all`,
`drfgtWarmIter_safe_all`, `drfgtIter_ergodic_convergence`, `drfgtWarmIter_ergodic_convergence`,
`drfgtIter_ergodic_complexity`, `drfgtIter_localLinear_convergence_of_init`, and
`drfgtWarmIter_localLinear_convergence`, starting strictly off `St(2, 1)` and strictly off the
local minimizer set `S`.

## Main declarations

* `Papers.arxiv_2405_11590.pcaObj`, `pcaObj_def`: the decentralized PCA agent objective
  $\langle A_i^\top A_i x, x D \rangle$.
* `Papers.arxiv_2405_11590.pcaSection5_joint_witness`: joint non-vacuity witness instantiating
  a connected heterogeneous 3-agent PCA problem on `St(2, 1)` and proving safety, global ergodic
  convergence (`O(1 / tol)` complexity), and local linear convergence for both `drfgtIter` and
  warm-started `drfgtWarmIter` under standard Lean axioms.

## Source correspondence

* Decentralized PCA problem (`root.tex:742-750`): `pcaObj`,
  `pcaSection5_joint_witness`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_11590

open Filter Matrix Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Decentralized PCA Objective -/

/-- Decentralized PCA objective for agent data matrix `A ∈ ℝ^{m × d}` and positive diagonal
weighting matrix `D ∈ ℝ^{r × r}` (`\eqref{eq:numerical}`, `root.tex:744-748`). -/
def pcaObj {m d r : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (x : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  ⟪Aᵀ * A * x, x * D⟫_ℝ

theorem pcaObj_def {m d r : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (x : Matrix (Fin d) (Fin r) ℝ) :
    pcaObj A D x = ⟪Aᵀ * A * x, x * D⟫_ℝ := by rfl

/-! ### 2. Frobenius Inner-Product, Basis, and Smoothness Helpers -/

private def eCol2 (k : Fin 2) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = k then 1 else 0

@[simp]
private lemma eCol2_apply (k i : Fin 2) (j : Fin 1) :
    eCol2 k i j = if i = k then 1 else 0 := rfl

private lemma frob_inner_eq {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    ⟪A, B⟫_ℝ = ∑ i, ∑ j, A i j * B i j := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]

private lemma frob_inner_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) : ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simpa using Matrix.frobenius_inner_smul_left c A B

private lemma frob_inner_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) : ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frob_inner_smul_left, real_inner_comm]

private lemma frob_norm_sq_eq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frob_inner_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma abs_entry_le_frob_norm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ ‖A‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, frob_norm_sq_eq]
  exact (Finset.single_le_sum (fun b _ ↦ sq_nonneg (A i b)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (A a b))
      (Finset.mem_univ i))

private lemma frob_norm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  classical
  exact (Matrix.frobenius_norm_mul_le_spectralNorm_mul A B).trans
    (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_le_frobenius_norm A) (norm_nonneg B))

private lemma frob_norm_symPart_le {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    ‖M.symPart‖ ≤ ‖M‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Matrix.frobenius_norm_sq_eq_symPart_add_skewPart M]
  linarith [sq_nonneg ‖M.skewPart‖]

private lemma frob_norm_skewPart_le {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    ‖M.skewPart‖ ≤ ‖M‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Matrix.frobenius_norm_sq_eq_symPart_add_skewPart M]
  linarith [sq_nonneg ‖M.symPart‖]

private lemma mem_stiefel_col2_iff (x : Matrix (Fin 2) (Fin 1) ℝ) :
    x ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ↔ (x 0 0) ^ 2 + (x 1 0) ^ 2 = 1 := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using congr_fun (congr_fun hx 0) 0
  · ext j₁ j₂; fin_cases j₁; fin_cases j₂
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using hx

private lemma norm_gram_sub_one_col2 (x : Matrix (Fin 2) (Fin 1) ℝ) :
    ‖xᵀ * x - 1‖ = |(x 0 0) ^ 2 + (x 1 0) ^ 2 - 1| := by
  have hsq : ‖xᵀ * x - 1‖ ^ 2 = ((x 0 0) ^ 2 + (x 1 0) ^ 2 - 1) ^ 2 := by
    rw [frob_norm_sq_eq]; simp [Matrix.mul_apply, Fin.sum_univ_two, sq]
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using congr_arg Real.sqrt hsq

private lemma norm_sq_of_mem_safetyRegion2 {ε : ℝ} {x : Matrix (Fin 2) (Fin 1) ℝ}
    (hx : x ∈ safetyRegion 2 1 ε) : ‖x‖ ^ 2 = (x 0 0) ^ 2 + (x 1 0) ^ 2 ∧
      1 - ε ≤ (x 0 0) ^ 2 + (x 1 0) ^ 2 ∧ (x 0 0) ^ 2 + (x 1 0) ^ 2 ≤ 1 + ε := by
  rw [mem_safetyRegion_iff, norm_gram_sub_one_col2] at hx
  have hsq : ‖x‖ ^ 2 = (x 0 0) ^ 2 + (x 1 0) ^ 2 := by
    rw [frob_norm_sq_eq, Fin.sum_univ_two]; simp
  exact ⟨hsq, by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩

private lemma apply_le_of_hasGradientAt_lipOn_convex {d r : ℕ} {K : ℝ}
    {C : Set (Matrix (Fin d) (Fin r) ℝ)} (hC : Convex ℝ C)
    {φ : Matrix (Fin d) (Fin r) ℝ → ℝ} {gradφ : Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ}
    (hgrad : ∀ x ∈ C, HasGradientAt φ (gradφ x) x)
    (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖gradφ x - gradφ y‖ ≤ K * ‖x - y‖)
    {x y : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ C) (hy : y ∈ C) :
    φ y ≤ φ x + ⟪gradφ x, y - x⟫_ℝ + K / 2 * ‖y - x‖ ^ 2 := by
  let γ : ℝ → Matrix (Fin d) (Fin r) ℝ := fun t ↦ x + t • (y - x)
  let ψ : ℝ → ℝ := φ ∘ γ
  let B : ℝ → ℝ := fun t ↦ φ x + t * ⟪gradφ x, y - x⟫_ℝ + K * ‖y - x‖ ^ 2 * (t * t / 2)
  have hseg : ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → γ t ∈ C := fun t ht ↦ by
    have heq : γ t = (1 - t) • x + t • y := by
      ext i j; simp only [γ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [heq]; exact hC hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hψ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ ⟪gradφ (γ t), y - x⟫_ℝ t := fun t ht ↦ by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hgrad_o := Asymptotics.isLittleO_iff.mp
      (hasGradientAt_iff_isLittleO_nhds_zero.mp (hgrad (γ t) (hseg ht)))
      (div_pos hc (by positivity : 0 < ‖y - x‖ + 1))
    rw [Metric.eventually_nhds_iff] at hgrad_o ⊢
    obtain ⟨δ, hδ, hδ_ball⟩ := hgrad_o
    refine ⟨δ / (‖y - x‖ + 1), div_pos hδ (by positivity), fun h hh ↦ ?_⟩
    have hv_ball : h • (y - x) ∈ Metric.ball (0 : Matrix (Fin d) (Fin r) ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
      have hh' : |h| < δ / (‖y - x‖ + 1) := by simpa [Real.dist_eq] using hh
      calc |h| * ‖y - x‖
          ≤ δ / (‖y - x‖ + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right hh'.le (norm_nonneg _)
        _ < δ / (‖y - x‖ + 1) * (‖y - x‖ + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hδ (by positivity))
        _ = δ := div_mul_cancel₀ _ (by positivity)
    have hpt := hδ_ball hv_ball
    have hγ_add : γ (t + h) = γ t + h • (y - x) := by
      ext i j; simp only [γ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hψ_diff : ψ (t + h) - ψ t - h • ⟪gradφ (γ t), y - x⟫_ℝ =
        φ (γ t + h • (y - x)) - φ (γ t) - ⟪gradφ (γ t), h • (y - x)⟫_ℝ := by
      simp only [ψ, Function.comp_apply, hγ_add, frob_inner_smul_right, smul_eq_mul]
    rw [hψ_diff]
    have hle1 : ‖φ (γ t + h • (y - x)) - φ (γ t) - ⟪gradφ (γ t), h • (y - x)⟫_ℝ‖ ≤
        c / (‖y - x‖ + 1) * ‖h • (y - x)‖ := by simpa using hpt
    rw [norm_smul, Real.norm_eq_abs] at hle1
    have hle2 : c / (‖y - x‖ + 1) * (|h| * ‖y - x‖) ≤ c * ‖h‖ := by
      rw [Real.norm_eq_abs]
      have hfrac : ‖y - x‖ / (‖y - x‖ + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      calc c / (‖y - x‖ + 1) * (|h| * ‖y - x‖)
          = c * |h| * (‖y - x‖ / (‖y - x‖ + 1)) := by ring
        _ ≤ c * |h| * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = c * |h| := mul_one _
    exact hle1.trans hle2
  have hB : ∀ t : ℝ, HasDerivAt B (⟪gradφ x, y - x⟫_ℝ + K * ‖y - x‖ ^ 2 * t) t := fun t ↦ by
    have hid := (hasDerivAt_id' t).mul_const ⟪gradφ x, y - x⟫_ℝ; rw [one_mul] at hid
    have hcm := ((HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)).div_const 2).const_mul
      (K * ‖y - x‖ ^ 2)
    rw [show K * ‖y - x‖ ^ 2 * ((1 * t + t * 1) / 2) = K * ‖y - x‖ ^ 2 * t by ring] at hcm
    exact (hid.const_add (φ x)).add hcm
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪gradφ (γ t), y - x⟫_ℝ ≤ ⟪gradφ x, y - x⟫_ℝ + K * ‖y - x‖ ^ 2 * t := by
    intro t ht
    have hcs := real_inner_le_norm (gradφ (γ t) - gradφ x) (y - x)
    rw [inner_sub_left] at hcs
    have hlt := hlip _ (hseg (Ico_subset_Icc_self ht)) _ hx
    have hsub : γ t - x = t • (y - x) := by simp [γ]
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at hlt
    nlinarith [mul_le_mul_of_nonneg_right hlt (norm_nonneg (y - x))]
  have hψ0 : ψ 0 = B 0 := by simp [ψ, γ, B]
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hψ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hψ t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hψ0.le
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (right_mem_Icc.2 zero_le_one)
  have hψ1 : ψ 1 = φ y := by simp [ψ, γ]
  have hB1 : B 1 = φ x + ⟪gradφ x, y - x⟫_ℝ + K / 2 * ‖y - x‖ ^ 2 := by simp [B]; ring
  linarith

private lemma abs_sub_sub_inner_le_of_hasGradientAt_lipOn_convex {d r : ℕ} {K : ℝ}
    {C : Set (Matrix (Fin d) (Fin r) ℝ)} (hC : Convex ℝ C)
    {φ : Matrix (Fin d) (Fin r) ℝ → ℝ} {gradφ : Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ}
    (hgrad : ∀ x ∈ C, HasGradientAt φ (gradφ x) x)
    (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖gradφ x - gradφ y‖ ≤ K * ‖x - y‖)
    {x y : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ C) (hy : y ∈ C) :
    |φ y - φ x - ⟪gradφ x, y - x⟫_ℝ| ≤ K / 2 * ‖y - x‖ ^ 2 := by
  refine abs_le.2 ⟨?_, ?_⟩
  · have hneg := apply_le_of_hasGradientAt_lipOn_convex (K := K) hC
      (fun z hz ↦ hasGradientAt_const_smul (-1 : ℝ) (hgrad z hz))
      (fun u hu v hv ↦ by
        rw [← smul_sub, norm_smul, norm_neg, norm_one, one_mul]; exact hlip u hu v hv)
      hx hy
    simp only [neg_one_mul, neg_one_smul, inner_neg_left] at hneg; linarith
  · linarith [apply_le_of_hasGradientAt_lipOn_convex hC hgrad hlip hx hy]

/-! ### 3. Connected 3-Agent Ring Mixing Matrix (`σ_W = 1 / 4`) -/

private def pcaMixMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else (1 / 4 : ℝ)

private lemma pcaMixMat_isSymm : pcaMixMat.IsSymm := by
  ext i j; simp [pcaMixMat, eq_comm]

private lemma pcaMixMat_ds : pcaMixMat ∈ doublyStochastic ℝ (Fin 3) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [pcaMixMat],
    fun i ↦ by fin_cases i <;> simp [pcaMixMat, Fin.sum_univ_three] <;> norm_num,
    fun j ↦ by fin_cases j <;> simp [pcaMixMat, Fin.sum_univ_three] <;> norm_num⟩

private lemma pcaMixMat_connected : IsConnectedMixingNetwork (⊤ : SimpleGraph (Fin 3)) pcaMixMat :=
  isConnectedMixingNetwork_of_pos_diag_and_edges SimpleGraph.connected_top pcaMixMat_isSymm
    pcaMixMat_ds (fun i ↦ by simp [pcaMixMat]) (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [pcaMixMat])

private lemma pcaMixMat_sigma : mixingSecondSingularValue pcaMixMat = 1 / 4 := by
  have hsp := spectralNorm_sub_ones_div_eq_mixingSecondSingularValue (by decide : 0 < 3)
    pcaMixMat_isSymm pcaMixMat_ds
  set ones3 : Matrix (Fin 3) (Fin 3) ℝ := (1 / (3 : ℝ)) • Matrix.of (fun _ _ : Fin 3 ↦ (1 : ℝ))
  have hsub_eq : pcaMixMat - ones3 = (1 / 4 : ℝ) • (1 - ones3) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pcaMixMat, ones3] <;> norm_num
  have hle : Matrix.spectralNorm (pcaMixMat - ones3) ≤ 1 / 4 := by
    refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun v ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have hid : ∀ i : Fin 3, ((pcaMixMat - ones3).toEuclideanLin v).ofLp i =
        (1 / 4 : ℝ) * (v.ofLp i - (v.ofLp 0 + v.ofLp 1 + v.ofLp 2) / 3) := fun i ↦ by
      rw [hsub_eq, map_smul]
      change (1 / 4 : ℝ) * ((1 - ones3) *ᵥ v.ofLp) i = _
      fin_cases i <;>
        simp [ones3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply] <;> ring
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, hid, Real.norm_eq_abs, sq_abs]
    have hdiff : (1 / 4 : ℝ) ^ 2 * ((v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 + (v.ofLp 2) ^ 2) -
        (((1 / 4 : ℝ) * (v.ofLp 0 - (v.ofLp 0 + v.ofLp 1 + v.ofLp 2) / 3)) ^ 2 +
          ((1 / 4 : ℝ) * (v.ofLp 1 - (v.ofLp 0 + v.ofLp 1 + v.ofLp 2) / 3)) ^ 2 +
          ((1 / 4 : ℝ) * (v.ofLp 2 - (v.ofLp 0 + v.ofLp 1 + v.ofLp 2) / 3)) ^ 2) =
        (1 / 48 : ℝ) * (v.ofLp 0 + v.ofLp 1 + v.ofLp 2) ^ 2 := by ring
    linarith [show 0 ≤ (1 / 48 : ℝ) * (v.ofLp 0 + v.ofLp 1 + v.ofLp 2) ^ 2 by positivity]
  have hge : 1 / 4 ≤ Matrix.spectralNorm (pcaMixMat - ones3) := by
    set u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 0]
    have hu_pos : 0 < ‖u‖ := by
      have hsq : ‖u‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [u]; norm_num
      nlinarith [norm_nonneg u]
    have heig : (pcaMixMat - ones3).toEuclideanLin u = (1 / 4 : ℝ) • u := by
      ext i; rw [hsub_eq, map_smul]
      change (1 / 4 : ℝ) * ((1 - ones3) *ᵥ u.ofLp) i = (1 / 4 : ℝ) * u.ofLp i
      fin_cases i <;>
        simp [ones3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply, u]
      norm_num
    have hnorm := Matrix.norm_toEuclideanLin_le_spectralNorm (pcaMixMat - ones3) u
    rw [heig, norm_smul, Real.norm_of_nonneg (by norm_num)] at hnorm
    exact le_of_mul_le_mul_right hnorm hu_pos
  exact hsp.symm.trans (le_antisymm hle hge)

/-! ### 4. Concrete Heterogeneous 3-Agent PCA Instance and Regularity Bounds -/

private def pcaEta : ℝ := 1 / 10 ^ 15
private def pcaZeta : ℝ := 1 / 10 ^ 25

private def pcaMat (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦
    if a = 0 then (if b = 0 then 1 else match i with | 0 => pcaEta | 1 => -pcaEta | 2 => 0)
    else (if b = 0 then 0 else 2)

private def pcaAgents (i : Fin 3) (x : Matrix (Fin 2) (Fin 1) ℝ) : ℝ :=
  pcaObj (pcaMat i) 1 x

private def pcaQuad (a b c : ℝ) (x : Matrix (Fin 2) (Fin 1) ℝ) : ℝ :=
  (a * x 0 0 + b * x 1 0) ^ 2 + c * (x 1 0) ^ 2

private lemma pcaAgents_eq_pcaQuad (i : Fin 3) (x : Matrix (Fin 2) (Fin 1) ℝ) :
    pcaAgents i x = match i with
      | 0 => pcaQuad 1 pcaEta 4 x
      | 1 => pcaQuad 1 (-pcaEta) 4 x
      | 2 => pcaQuad 1 0 4 x := by
  fin_cases i <;>
  · simp only [pcaAgents, pcaObj, pcaQuad, frob_inner_eq, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Fin.sum_univ_two, Fin.sum_univ_one, pcaMat]
    norm_num; ring

private lemma pcaAgents_eq_0 : pcaAgents 0 = pcaQuad 1 pcaEta 4 := funext (pcaAgents_eq_pcaQuad 0)
private lemma pcaAgents_eq_1 : pcaAgents 1 = pcaQuad 1 (-pcaEta) 4 :=
  funext (pcaAgents_eq_pcaQuad 1)
private lemma pcaAgents_eq_2 : pcaAgents 2 = pcaQuad 1 0 4 := funext (pcaAgents_eq_pcaQuad 2)

private def pcaC : ℝ := 4 + (2 / 3 : ℝ) * pcaEta ^ 2

private lemma globalObj_pcaAgents_eq :
    globalObj pcaAgents = pcaQuad 1 0 pcaC := by
  ext x
  simp only [globalObj_def, Fin.sum_univ_three, pcaAgents_eq_pcaQuad, pcaQuad, pcaC]
  ring

private def entryCLM (a : Fin 2) : Matrix (Fin 2) (Fin 1) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x a 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by change |x a 0| ≤ 1 * ‖x‖; rw [one_mul]; exact abs_entry_le_frob_norm x a 0)

private lemma contDiff_pcaQuad (a b c : ℝ) : ContDiff ℝ ⊤ (pcaQuad a b c) := by
  have h0 : ContDiff ℝ ⊤ fun x : Matrix (Fin 2) (Fin 1) ℝ ↦ x 0 0 := (entryCLM 0).contDiff
  have h1 : ContDiff ℝ ⊤ fun x : Matrix (Fin 2) (Fin 1) ℝ ↦ x 1 0 := (entryCLM 1).contDiff
  exact (((contDiff_const.mul h0).add (contDiff_const.mul h1)).pow 2).add
    (contDiff_const.mul (h1.pow 2))

private def pcaQuadGrad (a b c : ℝ) (x : Matrix (Fin 2) (Fin 1) ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  (2 * a * (a * x 0 0 + b * x 1 0)) • eCol2 0 +
    (2 * b * (a * x 0 0 + b * x 1 0) + 2 * c * x 1 0) • eCol2 1

private lemma hasGradientAt_pcaQuad (a b c : ℝ) (x : Matrix (Fin 2) (Fin 1) ℝ) :
    HasGradientAt (pcaQuad a b c) (pcaQuadGrad a b c x) x := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let K : ℝ := (|a| + |b|) ^ 2 + |c| + 1
  have hK : 0 < K := by positivity
  filter_upwards [Metric.ball_mem_nhds x (div_pos hε hK)] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hdiff : pcaQuad a b c y - pcaQuad a b c x - ⟪pcaQuadGrad a b c x, y - x⟫_ℝ =
      pcaQuad a b c (y - x) := by
    simp only [pcaQuad, pcaQuadGrad, frob_inner_eq, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, eCol2_apply, smul_eq_mul,
      ↓reduceIte, Fin.reduceEq]
    ring
  have htri : |a * (y - x) 0 0 + b * (y - x) 1 0| ≤ (|a| + |b|) * ‖y - x‖ :=
    (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_mul]
      have h0 := abs_entry_le_frob_norm (y - x) 0 0
      have h1 := abs_entry_le_frob_norm (y - x) 1 0
      nlinarith [abs_nonneg a, abs_nonneg b]
  have hquad : ‖pcaQuad a b c (y - x)‖ ≤ K * ‖y - x‖ ^ 2 := by
    rw [Real.norm_eq_abs, pcaQuad]
    have hsq1 : |a * (y - x) 0 0 + b * (y - x) 1 0| ^ 2 ≤ ((|a| + |b|) * ‖y - x‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) htri 2
    have hsq2 : |c| * |(y - x) 1 0| ^ 2 ≤ |c| * ‖y - x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
        (abs_entry_le_frob_norm (y - x) 1 0) 2) (abs_nonneg c)
    refine (abs_add_le _ _).trans ?_
    rw [abs_pow, abs_mul, abs_pow]; nlinarith [sq_nonneg ‖y - x‖]
  rw [hdiff]
  calc ‖pcaQuad a b c (y - x)‖ ≤ K * ‖y - x‖ ^ 2 := hquad
    _ = K * ‖y - x‖ * ‖y - x‖ := by ring
    _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right ((le_div_iff₀' hK).mp hy.le) (norm_nonneg _)

private lemma gradient_pcaQuad (a b c : ℝ) (x : Matrix (Fin 2) (Fin 1) ℝ) :
    gradient (pcaQuad a b c) x = pcaQuadGrad a b c x :=
  (hasGradientAt_pcaQuad a b c x).gradient

private lemma norm_pcaQuadGrad_le {a b c : ℝ} (ha : |a| = 1) (hb : |b| ≤ 1 / 10)
    (hc0 : 0 ≤ c) (hc : c ≤ 401 / 100) (x : Matrix (Fin 2) (Fin 1) ℝ) :
    ‖pcaQuadGrad a b c x‖ ^ 2 ≤ 75 * ((x 0 0) ^ 2 + (x 1 0) ^ 2) := by
  rw [frob_norm_sq_eq, Fin.sum_univ_two]
  simp only [Fin.sum_univ_one, pcaQuadGrad, Matrix.add_apply, Matrix.smul_apply, eCol2_apply,
    smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_add, mul_one]
  set u := x 0 0; set v := x 1 0
  have ha2 : a ^ 2 = 1 := by rw [← sq_abs, ha]; norm_num
  have hb2 : b ^ 2 ≤ 1 / 100 := by
    rw [← sq_abs b]; exact (pow_le_pow_left₀ (abs_nonneg b) hb 2).trans (by norm_num)
  have hab_le : |a * b| ≤ 1 / 10 := by rw [abs_mul, ha, one_mul]; exact hb
  have h2ab : 2 * |a * b| ≤ 1 / 5 := by linarith
  have hid1 : (2 * a * (a * u + b * v)) ^ 2 =
      4 * a ^ 4 * u ^ 2 + 8 * a ^ 2 * (a * b) * (u * v) + 4 * a ^ 2 * b ^ 2 * v ^ 2 := by ring
  have hid2 : (2 * b * (a * u + b * v) + 2 * c * v) ^ 2 =
      4 * a ^ 2 * b ^ 2 * u ^ 2 + 8 * (b ^ 2 + c) * (a * b) * (u * v) +
        4 * (b ^ 2 + c) ^ 2 * v ^ 2 := by ring
  have hprod : |u * v| ≤ (u ^ 2 + v ^ 2) / 2 := by
    rw [abs_mul]; linarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
  have huv1 : |8 * a ^ 2 * (a * b) * (u * v)| ≤ (1 / 2) * (u ^ 2 + v ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul, ha2, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_of_pos (by norm_num : (0 : ℝ) < 1)]
    nlinarith [abs_nonneg (a * b)]
  have huv2 : |8 * (b ^ 2 + c) * (a * b) * (u * v)| ≤ 2 * (u ^ 2 + v ^ 2) := by
    have hbc : |b ^ 2 + c| ≤ 9 / 2 := by rw [abs_of_nonneg (by positivity)]; linarith
    calc |8 * (b ^ 2 + c) * (a * b) * (u * v)|
        = 8 * |b ^ 2 + c| * |a * b| * |u * v| := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      _ ≤ 8 * (9 / 2) * (1 / 10) * ((u ^ 2 + v ^ 2) / 2) := by gcongr
      _ ≤ 2 * (u ^ 2 + v ^ 2) := by linarith [sq_nonneg u, sq_nonneg v]
  have ha4 : a ^ 4 = 1 := by rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha2, one_pow]
  have ha2b2_u : 4 * a ^ 2 * b ^ 2 * u ^ 2 ≤ (1 / 25 : ℝ) * u ^ 2 := by
    rw [ha2, mul_one]; nlinarith [sq_nonneg u]
  have ha2b2_v : 4 * a ^ 2 * b ^ 2 * v ^ 2 ≤ (1 / 25 : ℝ) * v ^ 2 := by
    rw [ha2, mul_one]; nlinarith [sq_nonneg v]
  have hbc2 : 4 * (b ^ 2 + c) ^ 2 * v ^ 2 ≤ 65 * v ^ 2 := by
    have hle : b ^ 2 + c ≤ 402 / 100 := by linarith
    have hsq : (b ^ 2 + c) ^ 2 ≤ 65 / 4 :=
      (pow_le_pow_left₀ (by positivity) hle 2).trans (by norm_num)
    nlinarith [sq_nonneg v]
  rw [hid1, hid2, ha4]
  linarith [(abs_le.mp huv1).2, (abs_le.mp huv2).2, sq_nonneg u, sq_nonneg v]

private lemma pcaQuad_hasLipschitzGrad {a b c : ℝ} (ha : |a| = 1) (hb : |b| ≤ 1 / 10)
    (hc0 : 0 ≤ c) (hc : c ≤ 401 / 100) :
    TauCeti.HasLipschitzGrad 10 (pcaQuad a b c) (gradient (pcaQuad a b c)) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_pcaQuad]
    exact hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_pcaQuad a b c x)
  · rw [gradient_pcaQuad, gradient_pcaQuad]
    have hsub : pcaQuadGrad a b c x - pcaQuadGrad a b c y = pcaQuadGrad a b c (x - y) := by
      ext i j; fin_cases j; fin_cases i <;>
        simp [pcaQuadGrad, Matrix.sub_apply] <;> ring
    rw [hsub, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
    have h := norm_pcaQuadGrad_le ha hb hc0 hc (x - y)
    have hx2 : ((x - y) 0 0) ^ 2 + ((x - y) 1 0) ^ 2 = ‖x - y‖ ^ 2 := by
      rw [frob_norm_sq_eq, Fin.sum_univ_two]; simp
    rw [hx2] at h; linarith [sq_nonneg ‖x - y‖]

private lemma pcaAgents_smooth : HasSmoothLocalObjectives 10 16 (1 / 4) pcaAgents := by
  have hη_le : pcaEta ≤ 1 / 10 := by norm_num [pcaEta]
  have hη_nn : 0 ≤ pcaEta := by norm_num [pcaEta]
  have hloc_lip :
      ∀ i : Fin 3, TauCeti.HasLipschitzGrad 10 (pcaAgents i) (gradient (pcaAgents i)) := fun i ↦ by
    fin_cases i
    · simpa only [Fin.zero_eta, Fin.isValue, pcaAgents_eq_0] using pcaQuad_hasLipschitzGrad
        (by norm_num) (by rw [abs_of_nonneg hη_nn]; exact hη_le) (by norm_num) (by norm_num)
    · simpa only [Fin.mk_one, Fin.isValue, pcaAgents_eq_1] using pcaQuad_hasLipschitzGrad
        (by norm_num) (by rw [abs_neg, abs_of_nonneg hη_nn]; exact hη_le)
        (by norm_num) (by norm_num)
    · simpa only [Fin.reduceFinMk, Fin.isValue, pcaAgents_eq_2] using
        pcaQuad_hasLipschitzGrad (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hasSmoothLocalObjectives_def]
  refine ⟨by norm_num, by norm_num, hloc_lip, ?_, ?_⟩
  · rw [globalObj_pcaAgents_eq]; exact (contDiff_pcaQuad 1 0 pcaC).of_le le_top
  · intro i x hx
    obtain ⟨_, _, hx_ub⟩ := norm_sq_of_mem_safetyRegion2 hx
    have hgrad_bd : ‖gradient (pcaAgents i) x‖ ≤ 10 := by
      have hb : ∀ a b : ℝ, |a| = 1 → |b| ≤ 1 / 10 → ‖pcaQuadGrad a b 4 x‖ ≤ 10 := fun a b ha hb ↦
        (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
          (by linarith [norm_pcaQuadGrad_le (c := 4) ha hb (by norm_num) (by norm_num) x])
      fin_cases i
      · simpa only [Fin.zero_eta, Fin.isValue, pcaAgents_eq_0, gradient_pcaQuad] using
          hb 1 pcaEta (by norm_num) (by rw [abs_of_nonneg hη_nn]; exact hη_le)
      · simpa only [Fin.mk_one, Fin.isValue, pcaAgents_eq_1, gradient_pcaQuad] using
          hb 1 (-pcaEta) (by norm_num) (by rw [abs_neg, abs_of_nonneg hη_nn]; exact hη_le)
      · simpa only [Fin.reduceFinMk, Fin.isValue, pcaAgents_eq_2, gradient_pcaQuad] using
          hb 1 0 (by norm_num) (by norm_num)
    rw [relGrad_def]
    calc ‖(gradient (pcaAgents i) x * xᵀ).skewPart * x‖
        ≤ ‖(gradient (pcaAgents i) x * xᵀ).skewPart‖ * ‖x‖ := frob_norm_mul_le _ x
      _ ≤ ‖gradient (pcaAgents i) x * xᵀ‖ * ‖x‖ :=
          mul_le_mul_of_nonneg_right (frob_norm_skewPart_le _) (norm_nonneg x)
      _ ≤ (‖gradient (pcaAgents i) x‖ * ‖xᵀ‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (frob_norm_mul_le _ _) (norm_nonneg x)
      _ = ‖gradient (pcaAgents i) x‖ * ‖x‖ ^ 2 := by
          rw [Matrix.frobenius_norm_transpose]; ring
      _ ≤ 10 * (5 / 4) := mul_le_mul hgrad_bd (by linarith) (sq_nonneg _) (by norm_num)
      _ ≤ 16 := by norm_num

private def pcaGlobalGradCLM :
    Matrix (Fin 2) (Fin 1) ℝ →L[ℝ] Matrix (Fin 2) (Fin 1) ℝ :=
  LinearMap.mkContinuous
    { toFun := pcaQuadGrad 1 0 pcaC
      map_add' := fun x y ↦ by
        ext i j; fin_cases j; fin_cases i <;> simp [pcaQuadGrad] <;> ring
      map_smul' := fun r x ↦ by
        ext i j; fin_cases j; fin_cases i <;> simp [pcaQuadGrad] <;> ring }
    10 (fun x ↦ by
      have hC_le : pcaC ≤ 401 / 100 := by rw [pcaC]; norm_num [pcaEta]
      have hC_nn : 0 ≤ pcaC := by rw [pcaC]; positivity
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      have h := norm_pcaQuadGrad_le (a := 1) (b := 0) (c := pcaC) (by norm_num) (by norm_num)
        hC_nn hC_le x
      have hx2 : (x 0 0) ^ 2 + (x 1 0) ^ 2 = ‖x‖ ^ 2 := by
        rw [frob_norm_sq_eq, Fin.sum_univ_two]; simp
      change ‖pcaQuadGrad 1 0 pcaC x‖ ^ 2 ≤ (10 * ‖x‖) ^ 2
      rw [hx2] at h; rw [mul_pow]; linarith [h, sq_nonneg ‖x‖])

private lemma pcaAgents_hess : HasLocallyLipschitzHessian (globalObj pcaAgents) := by
  have hgrad_g : gradient (globalObj pcaAgents) = pcaGlobalGradCLM := funext fun x ↦ by
    rw [globalObj_pcaAgents_eq, gradient_pcaQuad]; rfl
  have hfd : ∀ z, fderiv ℝ (gradient (globalObj pcaAgents)) z = pcaGlobalGradCLM := fun z ↦ by
    rw [hgrad_g]; exact pcaGlobalGradCLM.hasFDerivAt.fderiv
  rw [hasLocallyLipschitzHessian_def]
  refine ⟨?_, ?_, fun _ ↦ ⟨0, le_rfl, fun x _ y _ v ↦ by simp [hfd]⟩⟩
  · rw [globalObj_pcaAgents_eq]; exact (contDiff_pcaQuad 1 0 pcaC).of_le le_top
  · rw [hgrad_g]; exact pcaGlobalGradCLM.differentiable

private lemma pca_gradLipBound_eq :
    gradLipBound 10 (1 / 4) (globalObj pcaAgents) = 10 := by
  have hC_le : pcaC ≤ 401 / 100 := by rw [pcaC]; norm_num [pcaEta]
  have hC_nn : 0 ≤ pcaC := by rw [pcaC]; positivity
  rw [gradLipBound_def, max_eq_left]
  rw [gradNormBound_def]
  refine Real.sSup_le ?_ (by norm_num)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨_, _, hx_ub⟩ := norm_sq_of_mem_safetyRegion2 hx
  dsimp only
  rw [globalObj_pcaAgents_eq, gradient_pcaQuad]
  refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [frob_norm_sq_eq, Fin.sum_univ_two]
  simp only [Fin.sum_univ_one, pcaQuadGrad, Matrix.add_apply, Matrix.smul_apply, eCol2_apply,
    smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq, one_mul, zero_mul, mul_one]
  have hc2 : pcaC ^ 2 ≤ 161 / 10 := (pow_le_pow_left₀ hC_nn hC_le 2).trans (by norm_num)
  nlinarith [sq_nonneg (x 0 0), sq_nonneg (x 1 0)]

private lemma pca_symGradBound_le : symGradBound (1 / 4) (globalObj pcaAgents) ≤ 11 := by
  have hC_le : pcaC ≤ 401 / 100 := by rw [pcaC]; norm_num [pcaEta]
  have hC_nn : 0 ≤ pcaC := by rw [pcaC]; positivity
  rw [symGradBound_def]
  refine Real.sSup_le ?_ (by norm_num)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨_, _, hx_ub⟩ := norm_sq_of_mem_safetyRegion2 hx
  refine (frob_norm_symPart_le _).trans ?_
  rw [globalObj_pcaAgents_eq, gradient_pcaQuad]
  refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [frob_norm_sq_eq, Fin.sum_univ_one]
  simp only [Fin.sum_univ_one, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    pcaQuadGrad, Matrix.add_apply, Matrix.smul_apply, eCol2_apply, smul_eq_mul, Fin.isValue,
    ↓reduceIte, Fin.reduceEq, one_mul, zero_mul, zero_add, mul_zero, add_zero, mul_one]
  have hval : |x 0 0 * (2 * x 0 0) + x 1 0 * (2 * pcaC * x 1 0)| ≤ 11 := by
    rw [abs_of_nonneg (by nlinarith [sq_nonneg (x 0 0), sq_nonneg (x 1 0)])]
    nlinarith [sq_nonneg (x 0 0), sq_nonneg (x 1 0)]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hval 2
  rw [sq_abs] at hsq; linarith

private lemma pca_gammaLowerBound_le :
    gammaLowerBound 10 1 (1 / 4) (globalObj pcaAgents) ≤ 300 := by
  rw [gammaLowerBound_def, pca_gradLipBound_eq]
  linarith [pca_symGradBound_le]

private lemma pca_meritRho : meritRho 300 1 (1 / 4) = 1 / 2 := by
  rw [meritRho_def]; norm_num

private lemma pca_auxSmoothConst_le :
    auxSmoothConst (1 / 4) (globalObj pcaAgents) ≤ 125 := by
  rw [auxSmoothConst_def]
  refine smoothConstOn_le ?_
  set g := globalObj pcaAgents
  set φ : Matrix (Fin 2) (Fin 1) ℝ → ℝ := fun x ↦ g x + meritAux g x
  have hg_c2 : ContDiff ℝ 2 g :=
    ((hasSmoothLocalObjectives_def _ _ _ _).mp pcaAgents_smooth).2.2.2.1
  have hg_lip : TauCeti.HasLipschitzGrad 10 g (gradient g) :=
    globalObj_hasLipschitzGrad pcaAgents_smooth
  have hg_lin_sub : ∀ x y, gradient g (x - y) = gradient g x - gradient g y := fun x y ↦ by
    ext i j; fin_cases j; fin_cases i <;>
    · simp only [g, globalObj_pcaAgents_eq, gradient_pcaQuad, pcaQuadGrad, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, eCol2_apply, smul_eq_mul, Fin.isValue]
      ring
  have hg_zero : gradient g 0 = 0 := by
    ext i j; fin_cases j; fin_cases i <;>
      simp [g, globalObj_pcaAgents_eq, gradient_pcaQuad, pcaQuadGrad]
  have hgrad_le_10 : ∀ z : Matrix (Fin 2) (Fin 1) ℝ, ‖gradient g z‖ ≤ 10 * ‖z‖ := fun z ↦ by
    have h := hg_lip.lipschitz z 0
    simpa only [sub_zero, hg_zero] using h
  have hfd_apply : ∀ x p : Matrix (Fin 2) (Fin 1) ℝ,
      fderiv ℝ (gradient g) x p = gradient g p := fun x p ↦ by
    have hconst : ∀ z, gradient g z = pcaGlobalGradCLM z := fun z ↦ by
      rw [show g = pcaQuad 1 0 pcaC from globalObj_pcaAgents_eq, gradient_pcaQuad]; rfl
    rw [show gradient g = pcaGlobalGradCLM from funext hconst, pcaGlobalGradCLM.hasFDerivAt.fderiv]
  have hφ_grad : ∀ x, HasGradientAt φ (gradient g x + gradient (meritAux g) x) x := fun x ↦ by
    have h1 : HasGradientAt g (gradient g x) x := by
      have hq := hasGradientAt_pcaQuad 1 0 pcaC x
      rw [← globalObj_pcaAgents_eq] at hq
      rwa [← hq.gradient] at hq
    have h2 := hasGradientAt_meritAux hg_c2 x
    rw [← gradient_meritAux hg_c2 x] at h2
    exact hasGradientAt_add h1 h2
  have hφ_grad_at : ∀ x, HasGradientAt φ (gradient φ x) x := fun x ↦ by
    have h := hφ_grad x; rwa [← h.gradient] at h
  set B : Set (Matrix (Fin 2) (Fin 1) ℝ) := Metric.closedBall 0 (5 / 4)
  have hlip_B : ∀ x ∈ B, ∀ y ∈ B, ‖gradient φ x - gradient φ y‖ ≤ 125 * ‖x - y‖ := by
    intro x hx y hy
    have hxR : ‖x‖ ≤ 5 / 4 := by simpa [B] using hx
    have hyR : ‖y‖ ≤ 5 / 4 := by simpa [B] using hy
    have hgx : ‖gradient g x‖ ≤ 25 / 2 := (hgrad_le_10 x).trans (by linarith)
    have hgy : ‖gradient g y‖ ≤ 25 / 2 := (hgrad_le_10 y).trans (by linarith)
    have hΔx : ‖xᵀ * x - 1‖ ≤ 41 / 16 := by
      have hxx : ‖xᵀ * x‖ ≤ (5 / 4 : ℝ) ^ 2 :=
        ((frob_norm_mul_le xᵀ x).trans_eq (by rw [Matrix.frobenius_norm_transpose])).trans
          (by nlinarith [norm_nonneg x])
      have h1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, frob_norm_sq_eq]; simp
      linarith [norm_sub_le (xᵀ * x) (1 : Matrix (Fin 1) (Fin 1) ℝ)]
    have hΔ_diff : ‖(xᵀ * x - 1) - (yᵀ * y - 1)‖ ≤ (5 / 2 : ℝ) * ‖x - y‖ := by
      have hid : (xᵀ * x - 1) - (yᵀ * y - 1) = xᵀ * (x - y) + (x - y)ᵀ * y := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_sub]; abel
      have ha : ‖xᵀ * (x - y)‖ ≤ (5 / 4 : ℝ) * ‖x - y‖ :=
        ((frob_norm_mul_le xᵀ _).trans_eq (by rw [Matrix.frobenius_norm_transpose])).trans
          (mul_le_mul_of_nonneg_right hxR (norm_nonneg _))
      have hb : ‖(x - y)ᵀ * y‖ ≤ (5 / 4 : ℝ) * ‖x - y‖ :=
        ((frob_norm_mul_le (x - y)ᵀ y).trans_eq (by rw [Matrix.frobenius_norm_transpose])).trans
          ((mul_le_mul_of_nonneg_left hyR (norm_nonneg _)).trans_eq (mul_comm _ _))
      rw [hid]; linarith [norm_add_le (xᵀ * (x - y)) ((x - y)ᵀ * y)]
    have hp_diff : ‖quarticPenaltyGrad x - quarticPenaltyGrad y‖ ≤ 7 * ‖x - y‖ := by
      have hid : quarticPenaltyGrad x - quarticPenaltyGrad y =
          (x - y) * (xᵀ * x - 1) + y * ((xᵀ * x - 1) - (yᵀ * y - 1)) := by
        simp only [quarticPenaltyGrad_def, Matrix.sub_mul, Matrix.mul_sub]; abel
      have ha : ‖(x - y) * (xᵀ * x - 1)‖ ≤ (41 / 16 : ℝ) * ‖x - y‖ :=
        (frob_norm_mul_le _ _).trans
          ((mul_le_mul_of_nonneg_left hΔx (norm_nonneg _)).trans_eq (mul_comm _ _))
      have hb : ‖y * ((xᵀ * x - 1) - (yᵀ * y - 1))‖ ≤ (25 / 8 : ℝ) * ‖x - y‖ :=
        (frob_norm_mul_le y _).trans
          ((mul_le_mul hyR hΔ_diff (norm_nonneg _) (by positivity)).trans_eq (by ring))
      rw [hid]; linarith [norm_add_le ((x - y) * (xᵀ * x - 1))
        (y * ((xᵀ * x - 1) - (yᵀ * y - 1))), norm_nonneg (x - y)]
    have hterm_gΔ : ‖gradient g x * (xᵀ * x - 1) - gradient g y * (yᵀ * y - 1)‖ ≤ 60 * ‖x - y‖ := by
      have hid : gradient g x * (xᵀ * x - 1) - gradient g y * (yᵀ * y - 1) =
          (gradient g x - gradient g y) * (xᵀ * x - 1) +
            gradient g y * ((xᵀ * x - 1) - (yᵀ * y - 1)) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
      have ha : ‖(gradient g x - gradient g y) * (xᵀ * x - 1)‖ ≤ (410 / 16 : ℝ) * ‖x - y‖ :=
        (frob_norm_mul_le _ _).trans
          ((mul_le_mul (hg_lip.lipschitz x y) hΔx (norm_nonneg _) (by positivity)).trans_eq
            (by ring))
      have hb : ‖gradient g y * ((xᵀ * x - 1) - (yᵀ * y - 1))‖ ≤ (125 / 4 : ℝ) * ‖x - y‖ :=
        (frob_norm_mul_le _ _).trans
          ((mul_le_mul hgy hΔ_diff (norm_nonneg _) (by positivity)).trans_eq (by ring))
      rw [hid]; linarith [norm_add_le ((gradient g x - gradient g y) * (xᵀ * x - 1))
        (gradient g y * ((xᵀ * x - 1) - (yᵀ * y - 1))), norm_nonneg (x - y)]
    have hterm_sym :
        ‖x * (xᵀ * gradient g x).symPart - y * (yᵀ * gradient g y).symPart‖ ≤ 48 * ‖x - y‖ := by
      have hid : x * (xᵀ * gradient g x).symPart - y * (yᵀ * gradient g y).symPart =
          (x - y) * (xᵀ * gradient g x).symPart +
            y * (xᵀ * gradient g x - yᵀ * gradient g y).symPart := by
        rw [Matrix.symPart_sub]; simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
      have hSx : ‖(xᵀ * gradient g x).symPart‖ ≤ 125 / 8 :=
        (frob_norm_symPart_le _).trans
          (((frob_norm_mul_le xᵀ _).trans_eq (by rw [Matrix.frobenius_norm_transpose])).trans
            ((mul_le_mul hxR hgx (norm_nonneg _) (by positivity)).trans_eq (by norm_num)))
      have hSdiff : ‖(xᵀ * gradient g x - yᵀ * gradient g y).symPart‖ ≤ 25 * ‖x - y‖ := by
        have hid2 : xᵀ * gradient g x - yᵀ * gradient g y =
            (x - y)ᵀ * gradient g x + yᵀ * (gradient g x - gradient g y) := by
          simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
        have h1 : ‖(x - y)ᵀ * gradient g x‖ ≤ (25 / 2 : ℝ) * ‖x - y‖ :=
          ((frob_norm_mul_le (x - y)ᵀ _).trans_eq
            (by rw [Matrix.frobenius_norm_transpose])).trans
            ((mul_le_mul_of_nonneg_left hgx (norm_nonneg _)).trans_eq (mul_comm _ _))
        have h2 : ‖yᵀ * (gradient g x - gradient g y)‖ ≤ (25 / 2 : ℝ) * ‖x - y‖ :=
          ((frob_norm_mul_le yᵀ _).trans_eq (by rw [Matrix.frobenius_norm_transpose])).trans
            ((mul_le_mul hyR (hg_lip.lipschitz x y) (norm_nonneg _) (by positivity)).trans_eq
              (by ring))
        refine (frob_norm_symPart_le _).trans ?_
        rw [hid2]; linarith [norm_add_le ((x - y)ᵀ * gradient g x)
          (yᵀ * (gradient g x - gradient g y))]
      have ha : ‖(x - y) * (xᵀ * gradient g x).symPart‖ ≤ (125 / 8 : ℝ) * ‖x - y‖ :=
        (frob_norm_mul_le _ _).trans
          ((mul_le_mul_of_nonneg_left hSx (norm_nonneg _)).trans_eq (mul_comm _ _))
      have hb : ‖y * (xᵀ * gradient g x - yᵀ * gradient g y).symPart‖ ≤ (125 / 4 : ℝ) * ‖x - y‖ :=
        (frob_norm_mul_le y _).trans
          ((mul_le_mul hyR hSdiff (norm_nonneg _) (by positivity)).trans_eq (by ring))
      rw [hid]; linarith [norm_add_le ((x - y) * (xᵀ * gradient g x).symPart)
        (y * (xᵀ * gradient g x - yᵀ * gradient g y).symPart), norm_nonneg (x - y)]
    rw [(hφ_grad x).gradient, (hφ_grad y).gradient, gradient_meritAux hg_c2 x,
      gradient_meritAux hg_c2 y, hfd_apply, hfd_apply]
    have hdecomp :
        (gradient g x + (-(1 / 2 : ℝ) • gradient g (quarticPenaltyGrad x) -
          (1 / 2 : ℝ) • (gradient g x * (xᵀ * x - 1)) - x * (xᵀ * gradient g x).symPart)) -
        (gradient g y + (-(1 / 2 : ℝ) • gradient g (quarticPenaltyGrad y) -
          (1 / 2 : ℝ) • (gradient g y * (yᵀ * y - 1)) - y * (yᵀ * gradient g y).symPart)) =
        (gradient g x - gradient g y) -
          (1 / 2 : ℝ) • gradient g (quarticPenaltyGrad x - quarticPenaltyGrad y) -
          (1 / 2 : ℝ) • (gradient g x * (xᵀ * x - 1) - gradient g y * (yᵀ * y - 1)) -
          (x * (xᵀ * gradient g x).symPart - y * (yᵀ * gradient g y).symPart) := by
      rw [hg_lin_sub]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]; ring
    rw [hdecomp]
    have h1 := norm_sub_le
      ((gradient g x - gradient g y) -
        (1 / 2 : ℝ) • gradient g (quarticPenaltyGrad x - quarticPenaltyGrad y) -
        (1 / 2 : ℝ) • (gradient g x * (xᵀ * x - 1) - gradient g y * (yᵀ * y - 1)))
      (x * (xᵀ * gradient g x).symPart - y * (yᵀ * gradient g y).symPart)
    have h2 := norm_sub_le
      ((gradient g x - gradient g y) -
        (1 / 2 : ℝ) • gradient g (quarticPenaltyGrad x - quarticPenaltyGrad y))
      ((1 / 2 : ℝ) • (gradient g x * (xᵀ * x - 1) - gradient g y * (yᵀ * y - 1)))
    have h3 := norm_sub_le (gradient g x - gradient g y)
      ((1 / 2 : ℝ) • gradient g (quarticPenaltyGrad x - quarticPenaltyGrad y))
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)] at h2 h3
    have hhess : ‖gradient g (quarticPenaltyGrad x - quarticPenaltyGrad y)‖ ≤ 70 * ‖x - y‖ :=
      (hgrad_le_10 _).trans (by linarith)
    linarith [hg_lip.lipschitz x y, norm_nonneg (x - y)]
  have hsub : safetyRegion 2 1 (1 / 4) ⊆ B := fun x hx ↦ by
    obtain ⟨hx_sq, _, hx_ub⟩ := norm_sq_of_mem_safetyRegion2 hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (sq_le_sq₀ (norm_nonneg x) (by norm_num)).mp (by linarith)
  rw [isSmoothOnWith_def]
  exact ⟨by norm_num, fun x _ ↦ differentiableAt_of_hasGradientAt (hφ_grad x),
    fun x hx y hy ↦ hlip_B x (hsub hx) y (hsub hy),
    fun x hx y hy ↦ abs_sub_sub_inner_le_of_hasGradientAt_lipOn_convex (convex_closedBall 0 (5 / 4))
      (fun z _ ↦ hφ_grad_at z) hlip_B (hsub hx) (hsub hy)⟩

private lemma pca_meritSmoothConst_le :
    meritSmoothConst 300 (1 / 4) (globalObj pcaAgents) ≤ 950 := by
  have h := meritSmoothConst_le (γ := 300) pcaAgents_smooth pcaAgents_hess
    (by norm_num) (by norm_num) (by norm_num)
  linarith [pca_auxSmoothConst_le]

private lemma pca_landingLipConst_le : landingLipConst 1 (1 / 4) pcaAgents ≤ 51 := by
  rw [landingLipConst_def]
  refine jointLipConstOn_le ?_
  have hη_le : pcaEta ≤ 1 / 10 := by norm_num [pcaEta]
  have hη_nn : 0 ≤ pcaEta := by norm_num [pcaEta]
  have hC_le : pcaC ≤ 401 / 100 := by rw [pcaC]; norm_num [pcaEta]
  have hC_nn : 0 ≤ pcaC := by rw [pcaC]; positivity
  have hnorm_rad : ∀ x ∈ safetyRegion 2 1 (1 / 4), ‖x‖ ≤ 5 / 4 := fun x hx ↦ by
    obtain ⟨hsq, _, hub⟩ := norm_sq_of_mem_safetyRegion2 hx
    exact (sq_le_sq₀ (norm_nonneg x) (by norm_num)).mp (by linarith)
  have hquad_lip : ∀ a b c : ℝ, |a| = 1 → |b| ≤ 1 / 10 → 0 ≤ c → c ≤ 401 / 100 →
      ∀ x ∈ safetyRegion 2 1 (1 / 4), ∀ y ∈ safetyRegion 2 1 (1 / 4),
        ‖landingField 1 (pcaQuad a b c) x - landingField 1 (pcaQuad a b c) y‖ ≤
          51 * ‖x - y‖ := by
    intro a b c ha hb hc0 hc x hx y hy
    have hxR := hnorm_rad x hx; have hyR := hnorm_rad y hy
    have hgy : ‖gradient (pcaQuad a b c) y‖ ≤ 25 / 2 := by
      rw [gradient_pcaQuad]
      refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      obtain ⟨_, _, hy_ub⟩ := norm_sq_of_mem_safetyRegion2 hy
      linarith [norm_pcaQuadGrad_le ha hb hc0 hc y]
    have hglip : ‖gradient (pcaQuad a b c) x - gradient (pcaQuad a b c) y‖ ≤ 10 * ‖x - y‖ := by
      rw [gradient_pcaQuad, gradient_pcaQuad]
      have hsub : pcaQuadGrad a b c x - pcaQuadGrad a b c y = pcaQuadGrad a b c (x - y) := by
        ext i j; fin_cases j; fin_cases i <;>
          simp [pcaQuadGrad, Matrix.sub_apply] <;> ring
      rw [hsub, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
      have h := norm_pcaQuadGrad_le ha hb hc0 hc (x - y)
      have hx2 : ((x - y) 0 0) ^ 2 + ((x - y) 1 0) ^ 2 = ‖x - y‖ ^ 2 := by
        rw [frob_norm_sq_eq, Fin.sum_univ_two]; simp
      rw [hx2] at h; linarith [sq_nonneg ‖x - y‖]
    have hrel_diff : ‖relGrad (pcaQuad a b c) x - relGrad (pcaQuad a b c) y‖ ≤ 47 * ‖x - y‖ := by
      have hsplit : relGrad (pcaQuad a b c) x - relGrad (pcaQuad a b c) y =
          (gradient (pcaQuad a b c) x * xᵀ - gradient (pcaQuad a b c) y * yᵀ).skewPart * x +
            (gradient (pcaQuad a b c) y * yᵀ).skewPart * (x - y) := by
        simp only [relGrad_def, Matrix.skewPart_sub, Matrix.sub_mul, Matrix.mul_sub]; abel_nf
      have hprod : ‖gradient (pcaQuad a b c) x * xᵀ - gradient (pcaQuad a b c) y * yᵀ‖ ≤
          25 * ‖x - y‖ := by
        have hid : gradient (pcaQuad a b c) x * xᵀ - gradient (pcaQuad a b c) y * yᵀ =
            (gradient (pcaQuad a b c) x - gradient (pcaQuad a b c) y) * xᵀ +
              gradient (pcaQuad a b c) y * (x - y)ᵀ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub]; abel
        have ha1 : ‖(gradient (pcaQuad a b c) x - gradient (pcaQuad a b c) y) * xᵀ‖ ≤
            (25 / 2 : ℝ) * ‖x - y‖ :=
          ((frob_norm_mul_le _ xᵀ).trans_eq (by rw [Matrix.frobenius_norm_transpose])).trans
            ((mul_le_mul hglip hxR (norm_nonneg _) (by positivity)).trans_eq (by ring))
        have hb1 : ‖gradient (pcaQuad a b c) y * (x - y)ᵀ‖ ≤ (25 / 2 : ℝ) * ‖x - y‖ :=
          ((frob_norm_mul_le _ (x - y)ᵀ).trans_eq (by rw [Matrix.frobenius_norm_transpose])).trans
            (mul_le_mul_of_nonneg_right hgy (norm_nonneg _))
        rw [hid]; linarith [norm_add_le
          ((gradient (pcaQuad a b c) x - gradient (pcaQuad a b c) y) * xᵀ)
          (gradient (pcaQuad a b c) y * (x - y)ᵀ)]
      have ht1 :
          ‖(gradient (pcaQuad a b c) x * xᵀ -
            gradient (pcaQuad a b c) y * yᵀ).skewPart * x‖ ≤ (125 / 4 : ℝ) * ‖x - y‖ :=
        ((frob_norm_mul_le _ x).trans (mul_le_mul (frob_norm_skewPart_le _) le_rfl (norm_nonneg _)
          (norm_nonneg _))).trans ((mul_le_mul hprod hxR (norm_nonneg _) (by positivity)).trans_eq
          (by ring))
      have ht2 : ‖(gradient (pcaQuad a b c) y * yᵀ).skewPart * (x - y)‖ ≤
          (125 / 8 : ℝ) * ‖x - y‖ := by
        have hk : ‖(gradient (pcaQuad a b c) y * yᵀ).skewPart‖ ≤ 125 / 8 :=
          (frob_norm_skewPart_le _).trans
            (((frob_norm_mul_le _ yᵀ).trans_eq (by rw [Matrix.frobenius_norm_transpose])).trans
              ((mul_le_mul hgy hyR (norm_nonneg _) (by positivity)).trans_eq (by norm_num)))
        exact (frob_norm_mul_le _ (x - y)).trans
          ((mul_le_mul_of_nonneg_right hk (norm_nonneg _)).trans_eq (by ring))
      rw [hsplit]
      linarith [norm_add_le
        ((gradient (pcaQuad a b c) x * xᵀ - gradient (pcaQuad a b c) y * yᵀ).skewPart * x)
        ((gradient (pcaQuad a b c) y * yᵀ).skewPart * (x - y)), norm_nonneg (x - y)]
    have hp_diff : ‖quarticPenaltyGrad x - quarticPenaltyGrad y‖ ≤ 4 * ‖x - y‖ := by
      have hid : quarticPenaltyGrad x - quarticPenaltyGrad y =
          (x - y) * (xᵀ * x - 1) + y * (xᵀ * (x - y) + (x - y)ᵀ * y) := by
        ext a b
        simp [quarticPenaltyGrad_def, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
        ring
      have hΔ : ‖xᵀ * x - 1‖ ≤ 1 / 4 := mem_safetyRegion_iff.mp hx
      have ha1 : ‖(x - y) * (xᵀ * x - 1)‖ ≤ (1 / 4 : ℝ) * ‖x - y‖ :=
        (frob_norm_mul_le _ _).trans
          ((mul_le_mul_of_nonneg_left hΔ (norm_nonneg _)).trans_eq (mul_comm _ _))
      have hgram : ‖xᵀ * (x - y) + (x - y)ᵀ * y‖ ≤ (5 / 2 : ℝ) * ‖x - y‖ := by
        have h1 : ‖xᵀ * (x - y)‖ ≤ (5 / 4 : ℝ) * ‖x - y‖ :=
          ((frob_norm_mul_le xᵀ _).trans_eq (by rw [Matrix.frobenius_norm_transpose])).trans
            (mul_le_mul_of_nonneg_right hxR (norm_nonneg _))
        have h2 : ‖(x - y)ᵀ * y‖ ≤ (5 / 4 : ℝ) * ‖x - y‖ :=
          ((frob_norm_mul_le (x - y)ᵀ y).trans_eq (by rw [Matrix.frobenius_norm_transpose])).trans
            ((mul_le_mul_of_nonneg_left hyR (norm_nonneg _)).trans_eq (mul_comm _ _))
        linarith [norm_add_le (xᵀ * (x - y)) ((x - y)ᵀ * y)]
      have hb1 : ‖y * (xᵀ * (x - y) + (x - y)ᵀ * y)‖ ≤ (25 / 8 : ℝ) * ‖x - y‖ :=
        (frob_norm_mul_le y _).trans
          ((mul_le_mul hyR hgram (norm_nonneg _) (by positivity)).trans_eq (by ring))
      rw [hid]
      linarith [norm_add_le ((x - y) * (xᵀ * x - 1)) (y * (xᵀ * (x - y) + (x - y)ᵀ * y)),
        norm_nonneg (x - y)]
    simp only [landingField_def, one_smul]
    have hsplit : (relGrad (pcaQuad a b c) x + quarticPenaltyGrad x) -
        (relGrad (pcaQuad a b c) y + quarticPenaltyGrad y) =
        (relGrad (pcaQuad a b c) x - relGrad (pcaQuad a b c) y) +
          (quarticPenaltyGrad x - quarticPenaltyGrad y) := by abel
    rw [hsplit]
    linarith [norm_add_le (relGrad (pcaQuad a b c) x - relGrad (pcaQuad a b c) y)
      (quarticPenaltyGrad x - quarticPenaltyGrad y), norm_nonneg (x - y)]
  rw [isJointLipOnWith_def]
  refine ⟨by norm_num, fun x hx y hy ↦ ?_, fun i x hx y hy ↦ ?_⟩
  · rw [globalObj_pcaAgents_eq]
    exact hquad_lip 1 0 pcaC (by norm_num) (by norm_num) hC_nn hC_le x hx y hy
  · fin_cases i
    · simpa only [Fin.zero_eta, Fin.isValue, pcaAgents_eq_0] using hquad_lip 1 pcaEta 4
        (by norm_num) (by rw [abs_of_nonneg hη_nn]; exact hη_le)
        (by norm_num) (by norm_num) x hx y hy
    · simpa only [Fin.mk_one, Fin.isValue, pcaAgents_eq_1] using hquad_lip 1 (-pcaEta) 4
        (by norm_num) (by rw [abs_neg, abs_of_nonneg hη_nn]; exact hη_le)
        (by norm_num) (by norm_num) x hx y hy
    · simpa only [Fin.reduceFinMk, Fin.isValue, pcaAgents_eq_2] using
        hquad_lip 1 0 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x hx y hy

private lemma pca_combinedLip_bounds :
    10 ≤ combinedLip 10 300 1 (1 / 4) pcaAgents ∧
      combinedLip 10 300 1 (1 / 4) pcaAgents ≤ 950 := by
  refine ⟨?_, ?_⟩
  · exact le_trans (by rw [pca_gradLipBound_eq]) (gradLipBound_le_combinedLip _ _ _ _ _)
  · rw [combinedLip_def, pca_gradLipBound_eq]
    exact max_le (by norm_num) (max_le pca_meritSmoothConst_le (pca_landingLipConst_le.trans
      (by norm_num)))

/-! ### 5. Local Riemannian PL and Basin Minimality -/

private def pcaMinSet : Set (Matrix (Fin 2) (Fin 1) ℝ) := {eCol2 0, -eCol2 0}

private lemma eCol2_0_mem_stiefel : eCol2 0 ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
  rw [mem_stiefel_col2_iff]; simp [eCol2]

private lemma neg_eCol2_0_mem_stiefel : -eCol2 0 ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
  rw [mem_stiefel_col2_iff]; simp [eCol2]

private lemma pca_globalObj_sub_one_on_stiefel {x : Matrix (Fin 2) (Fin 1) ℝ}
    (hx : x ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) :
    globalObj pcaAgents x - 1 = (pcaC - 1) * (x 1 0) ^ 2 := by
  have hx1 := (mem_stiefel_col2_iff x).mp hx
  rw [globalObj_pcaAgents_eq, pcaQuad]; nlinarith

private lemma pca_localBasinMin :
    HasLocalBasinMinOn (1 / 4) 1 pcaMinSet (globalObj pcaAgents) := by
  rw [hasLocalBasinMinOn_def]
  intro x ⟨hx_st, _⟩
  have hc1 : 3 ≤ pcaC - 1 := by rw [pcaC]; linarith [sq_nonneg pcaEta]
  nlinarith [pca_globalObj_sub_one_on_stiefel hx_st, sq_nonneg (x 1 0)]

private lemma pca_localMinSet :
    IsLocalMinSetWithValue (globalObj pcaAgents) pcaMinSet 1 := by
  have hc1 : 3 ≤ pcaC - 1 := by rw [pcaC]; linarith [sq_nonneg pcaEta]
  have hval : ∀ z ∈ pcaMinSet, globalObj pcaAgents z = 1 := by
    rintro z (rfl | rfl) <;> simp [globalObj_pcaAgents_eq, pcaQuad, eCol2]
  have hloc : ∀ z ∈ pcaMinSet, IsLocalMinOn (globalObj pcaAgents)
      (Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) z := fun z hz ↦ by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    refine Eventually.of_forall fun y hy_st ↦ ?_
    rw [hval z hz]; nlinarith [pca_globalObj_sub_one_on_stiefel hy_st, sq_nonneg (y 1 0)]
  rw [isLocalMinSetWithValue_def]
  refine ⟨⟨eCol2 0, Or.inl rfl⟩, Set.Subset.antisymm ?_ ?_⟩
  · rintro z (rfl | rfl)
    · exact ⟨eCol2_0_mem_stiefel, hloc _ (Or.inl rfl), hval _ (Or.inl rfl)⟩
    · exact ⟨neg_eCol2_0_mem_stiefel, hloc _ (Or.inr rfl), hval _ (Or.inr rfl)⟩
  · rintro x ⟨hx_st, _, hx1⟩
    have hdiff := pca_globalObj_sub_one_on_stiefel hx_st
    rw [hx1, sub_self] at hdiff
    have hx10 : x 1 0 = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hdiff.symm).resolve_left (by linarith))
    have hx00 : (x 0 0) ^ 2 = 1 := by
      have h := (mem_stiefel_col2_iff x).mp hx_st; rw [hx10] at h; linarith
    rcases sq_eq_one_iff.mp hx00 with h0 | h0
    · left; ext i j; fin_cases j; fin_cases i <;> simp [eCol2, h0, hx10]
    · right; ext i j; fin_cases j; fin_cases i <;> simp [eCol2, h0, hx10]

private lemma pca_localRiemannianPL :
    HasLocalRiemannianPL 1 (1 / 4) 1 pcaMinSet (globalObj pcaAgents) := by
  rw [hasLocalRiemannianPL_def]
  refine ⟨by norm_num, by norm_num, pca_localMinSet, fun x ⟨hx_st, hx_ct⟩ ↦ ?_⟩
  have hc1 : 3 ≤ pcaC - 1 := by rw [pcaC]; linarith [sq_nonneg pcaEta]
  have hx_sum := (mem_stiefel_col2_iff x).mp hx_st
  have hx1_sq : (x 1 0) ^ 2 ≤ 1 / 4 := by
    rw [pcaMinSet, Set.insert_eq, Metric.cthickening_union,
      Metric.cthickening_singleton _ (by norm_num),
      Metric.cthickening_singleton _ (by norm_num)] at hx_ct
    rcases hx_ct with h | h
    · have hd := pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using h) 2
      rw [frob_norm_sq_eq, Fin.sum_univ_two] at hd
      simp only [Fin.sum_univ_one, Matrix.sub_apply, eCol2_apply, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, sub_zero] at hd
      linarith [sq_nonneg (x 0 0 - 1)]
    · have hd := pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using h) 2
      rw [frob_norm_sq_eq, Fin.sum_univ_two] at hd
      simp only [Fin.sum_univ_one, Matrix.add_apply, eCol2_apply, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, add_zero] at hd
      linarith [sq_nonneg (x 0 0 + 1)]
  have hx0_sq : 3 / 4 ≤ (x 0 0) ^ 2 := by linarith
  have hrel_sq : ‖relGrad (globalObj pcaAgents) x‖ ^ 2 =
      (pcaC - 1) ^ 2 * (x 0 0) ^ 2 * (x 1 0) ^ 2 := by
    have hg0 : pcaQuadGrad 1 0 pcaC x 0 0 = 2 * x 0 0 := by simp [pcaQuadGrad]
    have hg1 : pcaQuadGrad 1 0 pcaC x 1 0 = 2 * pcaC * x 1 0 := by simp [pcaQuadGrad]
    rw [relGrad_def, globalObj_pcaAgents_eq, gradient_pcaQuad, frob_norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.sum_univ_one, Matrix.mul_apply, Matrix.skewPart_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, hg0, hg1]
    have hid :
        (2⁻¹ * (2 * x 0 0 * x 0 0 - 2 * x 0 0 * x 0 0) * x 0 0 +
            2⁻¹ * (2 * x 0 0 * x 1 0 - 2 * pcaC * x 1 0 * x 0 0) * x 1 0) ^ 2 +
          (2⁻¹ * (2 * pcaC * x 1 0 * x 0 0 - 2 * x 0 0 * x 1 0) * x 0 0 +
            2⁻¹ * (2 * pcaC * x 1 0 * x 1 0 - 2 * pcaC * x 1 0 * x 1 0) * x 1 0) ^ 2 =
        (pcaC - 1) ^ 2 * (x 0 0) ^ 2 * (x 1 0) ^ 2 * ((x 0 0) ^ 2 + (x 1 0) ^ 2) := by ring
    rw [hid, hx_sum, mul_one]
  have hg_diff := pca_globalObj_sub_one_on_stiefel hx_st
  have hnn : 0 ≤ globalObj pcaAgents x - 1 := by
    rw [hg_diff]; exact mul_nonneg (by linarith) (sq_nonneg _)
  rw [abs_of_nonneg hnn, hg_diff, hrel_sq]
  have hprod : 1 ≤ (1 / 2 : ℝ) * (pcaC - 1) * (x 0 0) ^ 2 := by nlinarith
  calc (pcaC - 1) * (x 1 0) ^ 2
      ≤ ((1 / 2 : ℝ) * (pcaC - 1) * (x 0 0) ^ 2) * ((pcaC - 1) * (x 1 0) ^ 2) :=
        le_mul_of_one_le_left (mul_nonneg (by linarith) (sq_nonneg _)) hprod
    _ = 1 / (2 * 1) * ((pcaC - 1) ^ 2 * (x 0 0) ^ 2 * (x 1 0) ^ 2) := by ring

/-! ### 6. Initial State, Step Size, Perron Initialization, and Main Joint Witness -/

private def pcaX0 : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else pcaZeta

private lemma pcaX0_mem_safety_cthickening :
    pcaX0 ∈ safetyRegion 2 1 (1 / 4 / 2) ∩ Metric.cthickening (1 / 4) pcaMinSet := by
  refine ⟨?_, ?_⟩
  · rw [mem_safetyRegion_iff, norm_gram_sub_one_col2]
    simp only [pcaX0, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, one_pow,
      add_sub_cancel_left]
    rw [abs_of_nonneg (sq_nonneg _)]; norm_num [pcaZeta]
  · refine Metric.mem_cthickening_iff.mpr ?_
    refine (Metric.infEDist_le_edist_of_mem (Or.inl rfl : eCol2 0 ∈ pcaMinSet)).trans ?_
    rw [edist_dist, dist_eq_norm]
    have hnorm : ‖pcaX0 - eCol2 0‖ = pcaZeta := by
      have hsq : ‖pcaX0 - eCol2 0‖ ^ 2 = pcaZeta ^ 2 := by
        rw [frob_norm_sq_eq, Fin.sum_univ_two]; simp [pcaX0, eCol2]
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num [pcaZeta])).mp hsq
    rw [hnorm]; exact ENNReal.ofReal_le_ofReal (by norm_num [pcaZeta])

private lemma pcaX0_not_mem_stiefel :
    pcaX0 ∉ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
  rw [mem_stiefel_col2_iff]
  simp [pcaX0]; norm_num [pcaZeta]

private lemma pcaX0_not_mem_minSet : pcaX0 ∉ pcaMinSet := fun h ↦ by
  rcases h with h | h
  · exact pcaX0_not_mem_stiefel (h ▸ eCol2_0_mem_stiefel)
  · exact pcaX0_not_mem_stiefel (h ▸ neg_eCol2_0_mem_stiefel)

private lemma pca_landingField_het :
    landingField 1 (pcaAgents 0) pcaX0 ≠ landingField 1 (pcaAgents 1) pcaX0 := by
  intro heq
  have h1 := congrFun (congrFun heq 1) 0
  rw [landingField_def, landingField_def, relGrad_def, relGrad_def, pcaAgents_eq_0, pcaAgents_eq_1,
    gradient_pcaQuad, gradient_pcaQuad] at h1
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.skewPart_apply,
    Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one, pcaQuadGrad, eCol2_apply, pcaX0,
    Matrix.of_apply, smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one] at h1
  simp only [mul_zero, add_zero, zero_add] at h1
  have hdiff : pcaEta * (1 - pcaZeta ^ 2) = 0 := by linarith
  norm_num [pcaEta, pcaZeta] at hdiff

private def pcaAlpha : ℝ := 1 / 10 ^ 10

private lemma pca_step_bounds :
    let σW := mixingSecondSingularValue pcaMixMat
    let Lp := combinedLip 10 300 1 (1 / 4) pcaAgents
    let ρ := meritRho 300 1 (1 / 4)
    let μ' := plMeritFactor 1 Lp (gradLipBound 10 (1 / 4) (globalObj pcaAgents)) 1 (1 / 4)
    let C := meritGradRatio Lp 1 (1 / 4)
    1 / 3100 ≤ μ' ∧ μ' ≤ 1 ∧
      pcaAlpha ≤ safeStepSize 3 σW 16 1 (1 / 4) Lp ∧
      pcaAlpha < ergodicMaxStep σW Lp ρ C ∧
      pcaAlpha ≤ localLinearStepBound σW Lp ρ μ' C := by
  intro σW Lp ρ μ' C
  obtain ⟨hLp_ge, hLp_le⟩ := pca_combinedLip_bounds
  have hLp_nn : 0 ≤ Lp := by linarith
  have hα_pos : 0 < pcaAlpha := by norm_num [pcaAlpha]
  have hα_nn : 0 ≤ pcaAlpha := hα_pos.le
  have hσ : σW = 1 / 4 := pcaMixMat_sigma
  have hρ : ρ = 1 / 2 := pca_meritRho
  have hhatL : gradLipBound 10 (1 / 4) (globalObj pcaAgents) = 10 := pca_gradLipBound_eq
  have hμ'_ge : 1 / 3100 ≤ μ' := by
    rw [show μ' = plMeritFactor 1 Lp (gradLipBound 10 (1 / 4) (globalObj pcaAgents)) 1 (1 / 4)
      from rfl, plMeritFactor_def, hhatL]
    have hnum_eq : 2 * (3 + 2 * (1 / 4 : ℝ)) ^ 2 * 10 ^ 2 + 1 * Lp = 2450 + Lp := by ring
    have hden_eq : 2 * 1 * 1 ^ 2 * (1 - (1 / 4 : ℝ)) ^ 2 = 9 / 8 := by norm_num
    have hfrac_le : (2450 + Lp) / (9 / 8 : ℝ) ≤ 3100 :=
      (div_le_iff₀ (by norm_num)).mpr (by linarith)
    have hmax : max (1 / 1 : ℝ) ((2 * (3 + 2 * (1 / 4 : ℝ)) ^ 2 * 10 ^ 2 + 1 * Lp) /
        (2 * 1 * 1 ^ 2 * (1 - (1 / 4 : ℝ)) ^ 2)) ≤ 3100 := by
      rw [hnum_eq, hden_eq]; exact max_le (by norm_num) hfrac_le
    have hden_pos : 0 < max (1 / 1 : ℝ) ((2 * (3 + 2 * (1 / 4 : ℝ)) ^ 2 * 10 ^ 2 + 1 * Lp) /
        (2 * 1 * 1 ^ 2 * (1 - (1 / 4 : ℝ)) ^ 2)) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    exact (inv_anti₀ hden_pos hmax).trans_eq' (by norm_num)
  have hμ'_pos : 0 < μ' := by linarith
  have hμ'_le : μ' ≤ 1 :=
    plMeritFactor_le_mu (by norm_num) (by linarith) (by norm_num) (by norm_num)
  have hsafe : pcaAlpha ≤ safeStepSize 3 σW 16 1 (1 / 4) Lp := by
    rw [safeStepSize_def, hσ]
    have hsqrt3 : Real.sqrt (3 : ℝ) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    have ht1 : pcaAlpha ≤ (1 - (1 / 4 : ℝ)) ^ 2 * (1 / 4) /
        (20 * Real.sqrt 3 * (16 + 1 * (1 / 4) * (1 + 1 / 4))) := by
      rw [le_div_iff₀ (by positivity)]
      calc pcaAlpha * (20 * Real.sqrt 3 * (16 + 1 * (1 / 4) * (1 + 1 / 4)))
          ≤ pcaAlpha * (20 * 2 * (16 + 1 * (1 / 4) * (1 + 1 / 4))) := by gcongr
        _ ≤ (1 - (1 / 4 : ℝ)) ^ 2 * (1 / 4) := by norm_num [pcaAlpha]
    have ht2 : pcaAlpha ≤ 1 * (1 / 4 : ℝ) ^ 2 * (1 - 1 / 4) ^ 2 /
        (16 * Lp * (16 + 1 * (1 / 4) * (1 + 1 / 4))) := by
      rw [le_div_iff₀ (by positivity)]
      calc pcaAlpha * (16 * Lp * (16 + 1 * (1 / 4) * (1 + 1 / 4)))
          ≤ pcaAlpha * (16 * 950 * (16 + 1 * (1 / 4) * (1 + 1 / 4))) := by gcongr
        _ ≤ 1 * (1 / 4 : ℝ) ^ 2 * (1 - 1 / 4) ^ 2 := by norm_num [pcaAlpha]
    exact le_min (le_min ht1 ht2) (le_min (by norm_num [pcaAlpha]) (by norm_num [pcaAlpha]))
  have hC_eq : C = 4 * Lp + 2 := by
    rw [show C = meritGradRatio Lp 1 (1 / 4) from rfl, meritGradRatio_def]; ring
  have hC_le : C ≤ 3802 := by linarith
  have hC_pos : 0 < C := by linarith
  have herg : pcaAlpha < ergodicMaxStep σW Lp ρ C := by
    rw [ergodicMaxStep_def, hσ, hρ]
    have ht1 :
        pcaAlpha < (1 - (1 / 4 : ℝ) ^ 2) ^ 2 / (1 + (1 / 4 : ℝ) ^ 2) * (1 / (16 * Lp)) := by
      rw [← div_eq_mul_one_div, div_div, lt_div_iff₀ (by positivity)]
      calc pcaAlpha * ((1 + (1 / 4 : ℝ) ^ 2) * (16 * Lp))
          ≤ pcaAlpha * ((1 + (1 / 4 : ℝ) ^ 2) * (16 * 950)) := by gcongr
        _ < (1 - (1 / 4 : ℝ) ^ 2) ^ 2 := by norm_num [pcaAlpha]
    have ht2 : pcaAlpha < ((1 / 2 : ℝ) * (1 - (1 / 4 : ℝ) ^ 2) ^ 4 /
        ((1 + (1 / 4 : ℝ) ^ 2) ^ 2 * C ^ 2)) ^ (1 / 3 : ℝ) * (1 / (4 * Lp)) := by
      have hlt_rad : (4 * Lp * pcaAlpha) ^ 3 < (1 / 2 : ℝ) * (1 - (1 / 4 : ℝ) ^ 2) ^ 4 /
          ((1 + (1 / 4 : ℝ) ^ 2) ^ 2 * C ^ 2) := by
        have hden_pos : 0 < (1 + (1 / 4 : ℝ) ^ 2) ^ 2 * C ^ 2 := by positivity
        rw [lt_div_iff₀ hden_pos]
        calc (4 * Lp * pcaAlpha) ^ 3 * ((1 + (1 / 4 : ℝ) ^ 2) ^ 2 * C ^ 2)
            ≤ (4 * 950 * pcaAlpha) ^ 3 * ((1 + (1 / 4 : ℝ) ^ 2) ^ 2 * 3802 ^ 2) := by gcongr
          _ < (1 / 2 : ℝ) * (1 - (1 / 4 : ℝ) ^ 2) ^ 4 := by norm_num [pcaAlpha]
      have hrp : 4 * Lp * pcaAlpha < ((1 / 2 : ℝ) * (1 - (1 / 4 : ℝ) ^ 2) ^ 4 /
          ((1 + (1 / 4 : ℝ) ^ 2) ^ 2 * C ^ 2)) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 3),
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num at hlt_rad ⊢; exact hlt_rad
      calc pcaAlpha = (4 * Lp * pcaAlpha) * (1 / (4 * Lp)) := by
            field_simp [show Lp ≠ 0 by linarith]
        _ < _ := mul_lt_mul_of_pos_right hrp (by positivity)
    have ht3 : pcaAlpha < (1 / 2 : ℝ) / (8 * Lp) := by
      rw [lt_div_iff₀ (by positivity)]
      calc pcaAlpha * (8 * Lp) ≤ pcaAlpha * (8 * 950) := by gcongr
        _ < 1 / 2 := by norm_num [pcaAlpha]
    exact lt_min ht1 (lt_min ht2 ht3)
  have hlin : pcaAlpha ≤ localLinearStepBound σW Lp ρ μ' C := by
    rw [localLinearStepBound_def, hσ, hρ]
    have ht1 : pcaAlpha ≤ (1 / 2 : ℝ) / (2 * Lp) := by
      rw [le_div_iff₀ (by positivity)]
      calc pcaAlpha * (2 * Lp) ≤ pcaAlpha * (2 * 950) := by gcongr
        _ ≤ 1 / 2 := by norm_num [pcaAlpha]
    have ht2 : pcaAlpha ≤ (1 - (1 / 4 : ℝ) ^ 2) / ((1 / 2 : ℝ) * μ') := by
      rw [le_div_iff₀ (by positivity)]
      calc pcaAlpha * ((1 / 2 : ℝ) * μ') ≤ pcaAlpha * ((1 / 2 : ℝ) * 1) := by gcongr
        _ ≤ 1 - (1 / 4 : ℝ) ^ 2 := by norm_num [pcaAlpha]
    have hΦ_le : plCouplingConst Lp (1 / 2) μ' C ≤ 2 * 10 ^ 15 := by
      rw [plCouplingConst_def]
      have h1 : 4 * Lp / ((1 / 2 : ℝ) * μ') ≤ 4 * 950 / ((1 / 2 : ℝ) * (1 / 3100)) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) (by nlinarith)
      have h2 : 8 * Lp * C ^ 2 / ((1 / 2 : ℝ) ^ 2 * μ') ≤
          8 * 950 * 3802 ^ 2 / ((1 / 2 : ℝ) ^ 2 * (1 / 3100)) :=
        div_le_div₀ (by positivity) (by gcongr) (by positivity) (by nlinarith)
      norm_num at h1 h2; linarith
    have hΦ_nn : 0 ≤ plCouplingConst Lp (1 / 2) μ' C :=
      (plCouplingConst_pos (by linarith) (by norm_num) hμ'_pos C).le
    have hpow4 : (1 + 12 * plCouplingConst Lp (1 / 2) μ' C / (1 / 2 : ℝ) ^ 2) ^ (1 / 4 : ℝ) ≤
        10 ^ 5 := by
      have hle_b : 1 + 12 * plCouplingConst Lp (1 / 2) μ' C / (1 / 2 : ℝ) ^ 2 ≤ (10 ^ 5) ^ 4 := by
        norm_num at hΦ_le ⊢; linarith
      exact (Real.rpow_le_rpow (by positivity) hle_b (by norm_num)).trans_eq (by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num)
    have hsqrt_num : (1 / 2 : ℝ) ≤ Real.sqrt (1 - (1 / 4 : ℝ) ^ 2) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hsqrt_Θ : Real.sqrt (mixingRatio (1 / 4)) ≤ 2 := by
      rw [mixingRatio_def]; exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    have ht3 : pcaAlpha ≤ Real.sqrt (1 - (1 / 4 : ℝ) ^ 2) /
        (4 * Lp * Real.sqrt (mixingRatio (1 / 4)) *
          (1 + 12 * plCouplingConst Lp (1 / 2) μ' C / (1 / 2 : ℝ) ^ 2) ^ (1 / 4 : ℝ)) := by
      have hΘ_pos : 0 < Real.sqrt (mixingRatio (1 / 4)) := by
        rw [mixingRatio_def]; positivity
      have hB_pos :
          0 < (1 + 12 * plCouplingConst Lp (1 / 2) μ' C / (1 / 2 : ℝ) ^ 2) ^ (1 / 4 : ℝ) :=
        Real.rpow_pos_of_pos (by positivity) _
      rw [le_div_iff₀ (by positivity)]
      have hm1 : 4 * Lp * Real.sqrt (mixingRatio (1 / 4)) *
          (1 + 12 * plCouplingConst Lp (1 / 2) μ' C / (1 / 2 : ℝ) ^ 2) ^ (1 / 4 : ℝ) ≤
          4 * 950 * 2 * 10 ^ 5 := by gcongr
      calc pcaAlpha * (4 * Lp * Real.sqrt (mixingRatio (1 / 4)) *
            (1 + 12 * plCouplingConst Lp (1 / 2) μ' C / (1 / 2 : ℝ) ^ 2) ^ (1 / 4 : ℝ))
        _ ≤ pcaAlpha * (4 * 950 * 2 * 10 ^ 5) := by gcongr
        _ ≤ 1 / 2 := by norm_num [pcaAlpha]
        _ ≤ Real.sqrt (1 - (1 / 4 : ℝ) ^ 2) := hsqrt_num
    have ht4 : pcaAlpha ≤ (1 - (1 / 4 : ℝ) ^ 2) / (16 * Lp * mixingRatio (1 / 4)) := by
      rw [mixingRatio_def, le_div_iff₀ (by positivity)]
      calc pcaAlpha * (16 * Lp * ((1 + (1 / 4 : ℝ) ^ 2) / (1 - (1 / 4 : ℝ) ^ 2)))
        _ ≤ pcaAlpha * (16 * 950 * ((1 + (1 / 4 : ℝ) ^ 2) / (1 - (1 / 4 : ℝ) ^ 2))) := by gcongr
        _ ≤ 1 - (1 / 4 : ℝ) ^ 2 := by norm_num [pcaAlpha]
    exact le_min (le_min ht1 ht2) (le_min ht3 ht4)
  exact ⟨hμ'_ge, hμ'_le, hsafe, herg, hlin⟩

private lemma pca_init_perron_le :
    let σW := mixingSecondSingularValue pcaMixMat
    let Lp := combinedLip 10 300 1 (1 / 4) pcaAgents
    let ρ := meritRho 300 1 (1 / 4)
    let μ' := plMeritFactor 1 Lp (gradLipBound 10 (1 / 4) (globalObj pcaAgents)) 1 (1 / 4)
    let C := meritGradRatio Lp 1 (1 / 4)
    let M := localLinearMatrix σW pcaAlpha Lp ρ μ' C
    ∀ v : Fin 3 → ℝ, (∀ i : Fin 3, 0 < v i) → (∑ i : Fin 3, v i = 1) →
      M *ᵥ v = Matrix.perronRoot M • v →
      ∀ i : Fin 3, localLinearState 300 Lp 1 pcaAgents
          (drfgtIter pcaMixMat pcaAlpha 1 pcaAgents pcaX0 0) i ≤
        ((3 : ℝ) * μ' * ρ ^ 2 * (1 / 4 : ℝ) ^ 2 / 8) * v i := by
  intro σW Lp ρ μ' C M v hv_pos hv_sum hv_eig i
  obtain ⟨hLp_ge, _⟩ := pca_combinedLip_bounds
  have hLp_nn : 0 ≤ Lp := by linarith
  have hα_pos : 0 < pcaAlpha := by norm_num [pcaAlpha]
  have hα_nn : 0 ≤ pcaAlpha := hα_pos.le
  obtain ⟨hμ'_ge, _, _, _, hα_lin⟩ := pca_step_bounds
  have hμ'_pos : 0 < μ' := by linarith
  have hσ : σW = 1 / 4 := pcaMixMat_sigma
  have hρ : ρ = 1 / 2 := pca_meritRho
  have hperron_le : Matrix.perronRoot M ≤ 1 - pcaAlpha * ρ * μ' / 8 :=
    perronRoot_localLinearMatrix_le (by rw [hσ]; norm_num) (by rw [hσ]; norm_num)
      (by linarith) (by rw [hρ]; norm_num) hρ.le (by linarith)
      hα_nn C hα_lin
  have hperron_le_one : Matrix.perronRoot M ≤ 1 := by
    have : 0 ≤ pcaAlpha * ρ * μ' / 8 := by rw [hρ]; positivity
    linarith
  have hrow0 : (M *ᵥ v) 0 ≤ 1 * v 0 := by
    rw [hv_eig, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hperron_le_one (hv_pos 0).le
  have hrow1 : (M *ᵥ v) 1 ≤ 1 * v 1 := by
    rw [hv_eig, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hperron_le_one (hv_pos 1).le
  have hrow2 : (M *ᵥ v) 2 ≤ (1 - pcaAlpha * ρ * μ' / 8) * v 2 := by
    rw [hv_eig, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hperron_le (hv_pos 2).le
  simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
    localLinearMatrix_00, localLinearMatrix_01, localLinearMatrix_02,
    localLinearMatrix_10, localLinearMatrix_11, localLinearMatrix_12,
    localLinearMatrix_20, localLinearMatrix_21, localLinearMatrix_22,
    zero_mul, add_zero, zero_add] at hrow0 hrow1 hrow2
  have hΘ_eq : mixingRatio σW = 17 / 15 := by rw [hσ, mixingRatio_def]; norm_num
  have hv0 := hv_pos 0
  have hv1 := hv_pos 1
  have hv2 := hv_pos 2
  have hΘ_pos : 0 < mixingRatio σW := by rw [hΘ_eq]; norm_num
  have hv1_le_v0 : v 1 ≤ v 0 := by
    have h00 : 0 ≤ ((1 + σW ^ 2) / 2 + 4 * Lp ^ 2 * pcaAlpha ^ 2 * mixingRatio σW) * v 0 := by
      rw [hΘ_eq]; positivity
    have h02 : 0 ≤ 96 * pcaAlpha ^ 2 * Lp ^ 2 * mixingRatio σW / ρ ^ 2 * v 2 := by
      rw [hΘ_eq, hρ]; positivity
    have h01 : 8 ≤ 8 * (1 + pcaAlpha ^ 2 * Lp ^ 2) * mixingRatio σW := by
      rw [hΘ_eq]; nlinarith [sq_nonneg (pcaAlpha * Lp)]
    have h01' : 8 * v 1 ≤ 8 * (1 + pcaAlpha ^ 2 * Lp ^ 2) * mixingRatio σW * v 1 :=
      mul_le_mul_of_nonneg_right h01 (hv_pos 1).le
    linarith
  have hv2_le_v0 : v 2 ≤ 10 ^ 16 * v 0 := by
    have h00 : 0 ≤ ((1 + σW ^ 2) / 2 + 4 * Lp ^ 2 * pcaAlpha ^ 2 * mixingRatio σW) * v 0 := by
      rw [hΘ_eq]; positivity
    have h01 : 0 ≤ 8 * (1 + pcaAlpha ^ 2 * Lp ^ 2) * mixingRatio σW * v 1 := by
      rw [hΘ_eq]; positivity
    have h02_ge : 1 / 10 ^ 16 ≤ 96 * pcaAlpha ^ 2 * Lp ^ 2 * mixingRatio σW / ρ ^ 2 := by
      rw [hΘ_eq, hρ]
      calc (1 / 10 ^ 16 : ℝ) ≤ 96 * pcaAlpha ^ 2 * 10 ^ 2 * (17 / 15) / (1 / 2) ^ 2 := by
            norm_num [pcaAlpha]
        _ ≤ 96 * pcaAlpha ^ 2 * Lp ^ 2 * (17 / 15) / (1 / 2) ^ 2 := by gcongr
    have hmul : 1 / 10 ^ 16 * v 2 ≤ v 0 := by
      have h02' : 1 / 10 ^ 16 * v 2 ≤
          96 * pcaAlpha ^ 2 * Lp ^ 2 * mixingRatio σW / ρ ^ 2 * v 2 :=
        mul_le_mul_of_nonneg_right h02_ge (hv_pos 2).le
      linarith
    linarith
  have hv0_ge : 1 / (2 * 10 ^ 16 : ℝ) ≤ v 0 := by
    have hsum : v 0 + v 1 + v 2 = 1 := by simpa [Fin.sum_univ_three] using hv_sum
    linarith
  have hv1_ge : 1 / (2 * 10 ^ 34 : ℝ) ≤ v 1 := by
    have h11 : (1 + σW ^ 2) / 2 = 17 / 32 := by rw [hσ]; norm_num
    rw [h11] at hrow1
    have h10_ge : 1 / 10 ^ 18 ≤ pcaAlpha ^ 2 * Lp ^ 2 * mixingRatio σW := by
      rw [hΘ_eq]
      calc (1 / 10 ^ 18 : ℝ) ≤ pcaAlpha ^ 2 * 10 ^ 2 * (17 / 15) := by norm_num [pcaAlpha]
        _ ≤ pcaAlpha ^ 2 * Lp ^ 2 * (17 / 15) := by gcongr
    have hmul : 1 / 10 ^ 18 * v 0 ≤ (15 / 32 : ℝ) * v 1 := by
      have h10' : 1 / 10 ^ 18 * v 0 ≤ pcaAlpha ^ 2 * Lp ^ 2 * mixingRatio σW * v 0 :=
        mul_le_mul_of_nonneg_right h10_ge (hv_pos 0).le
      linarith
    linarith
  have hv2_ge : 1 / (2 * 10 ^ 34 : ℝ) ≤ v 2 := by
    have hC_eq : C = 4 * Lp + 2 := by
      rw [show C = meritGradRatio Lp 1 (1 / 4) from rfl, meritGradRatio_def]; ring
    have hC_ge : 42 ≤ C := by linarith
    have h21_ge : pcaAlpha * ρ * μ' / 8 ≤ pcaAlpha ^ 2 * Lp ^ 2 + pcaAlpha * Lp * C ^ 2 / ρ := by
      rw [hρ]
      have h1 : 0 ≤ pcaAlpha ^ 2 * Lp ^ 2 := by positivity
      have h2 : pcaAlpha * (1 / 2) * μ' / 8 ≤ pcaAlpha * 10 * 42 ^ 2 / (1 / 2) := by
        norm_num [pcaAlpha]; linarith
      have h3 : pcaAlpha * 10 * 42 ^ 2 / (1 / 2) ≤ pcaAlpha * Lp * C ^ 2 / (1 / 2) := by gcongr
      linarith
    have hmul : (pcaAlpha * ρ * μ' / 8) * v 1 ≤ (pcaAlpha * ρ * μ' / 8) * v 2 := by
      have h21' : (pcaAlpha * ρ * μ' / 8) * v 1 ≤
          (pcaAlpha ^ 2 * Lp ^ 2 + pcaAlpha * Lp * C ^ 2 / ρ) * v 1 :=
        mul_le_mul_of_nonneg_right h21_ge (hv_pos 1).le
      linarith
    exact hv1_ge.trans (le_of_mul_le_mul_left hmul (by rw [hρ]; positivity))
  have hc₀_ge : (1 / 10 ^ 6 : ℝ) ≤ (3 : ℝ) * μ' * ρ ^ 2 * (1 / 4 : ℝ) ^ 2 / 8 := by
    rw [hρ]; linarith
  fin_cases i
  · dsimp only; change localLinearState 300 Lp 1 pcaAgents _ 0 ≤ _
    rw [localLinearState_zero]
    have hy0_eq : (drfgtIter pcaMixMat pcaAlpha 1 pcaAgents pcaX0 0).y =
        fun j ↦ landingField 1 (pcaAgents j) pcaX0 := by ext j a b; simp
    have hnetAvg_y0 : netAvg (drfgtIter pcaMixMat pcaAlpha 1 pcaAgents pcaX0 0).y =
        landingField 1 (globalObj pcaAgents) pcaX0 := by
      rw [hy0_eq]; ext a b
      simp only [netAvg_def, landingField_def, relGrad_def, quarticPenaltyGrad_def,
        Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Fin.sum_univ_three,
        globalObj_pcaAgents_eq, pcaAgents_eq_0, pcaAgents_eq_1, pcaAgents_eq_2, gradient_pcaQuad,
        pcaQuadGrad, Matrix.mul_apply, Matrix.skewPart_apply, Matrix.transpose_apply, eCol2_apply,
        Fin.sum_univ_two, Fin.sum_univ_one, pcaC]
      ring
    have hdiff_j : ∀ j : Fin 3,
        ‖landingField 1 (pcaAgents j) pcaX0 -
          landingField 1 (globalObj pcaAgents) pcaX0‖ ^ 2 ≤ 20 * pcaEta ^ 2 := by
      have hq : ∀ b : ℝ, b = pcaEta ∨ b = -pcaEta ∨ b = 0 →
          ‖relGrad (pcaQuad 1 b 4) pcaX0 - relGrad (pcaQuad 1 0 pcaC) pcaX0‖ ^ 2 ≤
            20 * pcaEta ^ 2 := by
        rintro b (rfl | rfl | rfl) <;>
        · rw [relGrad_def, relGrad_def, gradient_pcaQuad, gradient_pcaQuad, frob_norm_sq_eq,
            Fin.sum_univ_two]
          simp only [Fin.sum_univ_one, Matrix.sub_apply, Matrix.mul_apply, Matrix.skewPart_apply,
            Matrix.transpose_apply, Fin.sum_univ_two, pcaQuadGrad, Matrix.add_apply,
            Matrix.smul_apply, eCol2_apply, pcaX0, Matrix.of_apply, smul_eq_mul, Fin.isValue,
            ↓reduceIte, Fin.reduceEq, pcaC]
          norm_num [pcaEta, pcaZeta]
      intro j
      rw [landingField_def, landingField_def, add_sub_add_right_eq_sub, globalObj_pcaAgents_eq]
      fin_cases j
      · change ‖relGrad (pcaAgents 0) pcaX0 - relGrad (pcaQuad 1 0 pcaC) pcaX0‖ ^ 2 ≤ _
        rw [pcaAgents_eq_0]; exact hq _ (Or.inl rfl)
      · change ‖relGrad (pcaAgents 1) pcaX0 - relGrad (pcaQuad 1 0 pcaC) pcaX0‖ ^ 2 ≤ _
        rw [pcaAgents_eq_1]; exact hq _ (Or.inr (Or.inl rfl))
      · change ‖relGrad (pcaAgents 2) pcaX0 - relGrad (pcaQuad 1 0 pcaC) pcaX0‖ ^ 2 ≤ _
        rw [pcaAgents_eq_2]; exact hq _ (Or.inr (Or.inr rfl))
    have hnorm_sq : ‖stackMat (drfgtIter pcaMixMat pcaAlpha 1 pcaAgents pcaX0 0).y -
        stackAvg (drfgtIter pcaMixMat pcaAlpha 1 pcaAgents pcaX0 0).y‖ ^ 2 ≤ 60 * pcaEta ^ 2 := by
      rw [frob_norm_sq_eq, Fintype.sum_prod_type]
      simp only [Matrix.sub_apply, stackAvg_def, stackMat_apply]
      rw [hnetAvg_y0, hy0_eq]
      have hterm : ∀ j : Fin 3, ∑ a : Fin 2, ∑ b : Fin 1,
          (landingField 1 (pcaAgents j) pcaX0 a b -
            landingField 1 (globalObj pcaAgents) pcaX0 a b) ^ 2 =
          ‖landingField 1 (pcaAgents j) pcaX0 -
            landingField 1 (globalObj pcaAgents) pcaX0‖ ^ 2 := fun j ↦ by
        rw [frob_norm_sq_eq]; rfl
      simp_rw [hterm, Fin.sum_univ_three]
      linarith [hdiff_j 0, hdiff_j 1, hdiff_j 2]
    have hlhs_le : ‖stackMat (drfgtIter pcaMixMat pcaAlpha 1 pcaAgents pcaX0 0).y -
        stackAvg (drfgtIter pcaMixMat pcaAlpha 1 pcaAgents pcaX0 0).y‖ ^ 2 / Lp ≤
        6 * pcaEta ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith [show 60 * pcaEta ^ 2 ≤ 6 * pcaEta ^ 2 * Lp by nlinarith [sq_nonneg pcaEta]]
    have hrhs_ge : 6 * pcaEta ^ 2 ≤ ((3 : ℝ) * μ' * ρ ^ 2 * (1 / 4 : ℝ) ^ 2 / 8) * v 0 := by
      have hmul : (1 / 10 ^ 6 : ℝ) * (1 / (2 * 10 ^ 16 : ℝ)) ≤
          ((3 : ℝ) * μ' * ρ ^ 2 * (1 / 4 : ℝ) ^ 2 / 8) * v 0 :=
        mul_le_mul hc₀_ge hv0_ge (by positivity) (by rw [hρ]; positivity)
      linarith [show 6 * pcaEta ^ 2 ≤ (1 / 10 ^ 6 : ℝ) * (1 / (2 * 10 ^ 16 : ℝ)) by
        norm_num [pcaEta]]
    exact hlhs_le.trans hrhs_ge
  · dsimp only; change localLinearState 300 Lp 1 pcaAgents _ 1 ≤ _
    rw [localLinearState_one]
    have hx0_diff : stackMat (drfgtIter pcaMixMat pcaAlpha 1 pcaAgents pcaX0 0).x -
        stackAvg (drfgtIter pcaMixMat pcaAlpha 1 pcaAgents pcaX0 0).x = 0 := by
      ext ⟨j, a⟩ b; simp [stackAvg_def, netAvg_def]
    rw [hx0_diff, norm_zero, zero_pow two_ne_zero, mul_zero]
    change 0 ≤ ((3 : ℝ) * μ' * ρ ^ 2 * (1 / 4 : ℝ) ^ 2 / 8) * v 1
    rw [hρ]; positivity
  · change localLinearState 300 Lp 1 pcaAgents _ 2 ≤
        ((3 : ℝ) * μ' * ρ ^ 2 * (1 / 4 : ℝ) ^ 2 / 8) * v 2
    rw [localLinearState_two, show ((3 : ℕ) : ℝ) = 3 by norm_num]
    have havg_x0 : netAvg (drfgtIter pcaMixMat pcaAlpha 1 pcaAgents pcaX0 0).x = pcaX0 := by
      ext a b; simp [netAvg_def]
    rw [havg_x0, meritFunc_def, globalObj_pcaAgents_eq, pcaQuad, meritAux_def, quarticPenalty_def,
      gradient_pcaQuad]
    have hcalc : (1 * pcaX0 0 0 + 0 * pcaX0 1 0) ^ 2 + pcaC * (pcaX0 1 0) ^ 2 +
        -(1 / 2 : ℝ) * ⟪(pcaX0ᵀ * pcaQuadGrad 1 0 pcaC pcaX0).symPart, pcaX0ᵀ * pcaX0 - 1⟫_ℝ +
        300 * ((1 / 4 : ℝ) * ‖pcaX0ᵀ * pcaX0 - 1‖ ^ 2) - 1 ≤ 80 * pcaZeta ^ 2 := by
      have hC_le : pcaC ≤ 5 := by rw [pcaC]; norm_num [pcaEta]
      have hζ0 : 0 ≤ pcaZeta := by norm_num [pcaZeta]
      have hζ1 : pcaZeta ≤ 1 := by norm_num [pcaZeta]
      have hnorm : ‖pcaX0ᵀ * pcaX0 - 1‖ ^ 2 = pcaZeta ^ 4 := by
        rw [norm_gram_sub_one_col2]; simp [pcaX0]; ring
      have hinner : ⟪(pcaX0ᵀ * pcaQuadGrad 1 0 pcaC pcaX0).symPart, pcaX0ᵀ * pcaX0 - 1⟫_ℝ =
          (2 + 2 * pcaC * pcaZeta ^ 2) * pcaZeta ^ 2 := by
        rw [frob_inner_eq, Fin.sum_univ_one, Fin.sum_univ_one]
        simp [Matrix.symPart_apply, Matrix.mul_apply, Fin.sum_univ_two, pcaQuadGrad, eCol2_apply,
          pcaX0, Function.swap]; ring
      rw [hnorm, hinner]
      simp only [pcaX0, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      have hid : (1 * 1 + 0 * pcaZeta) ^ 2 + pcaC * pcaZeta ^ 2 +
          -(1 / 2 : ℝ) * ((2 + 2 * pcaC * pcaZeta ^ 2) * pcaZeta ^ 2) +
          300 * ((1 / 4 : ℝ) * pcaZeta ^ 4) - 1 =
          (pcaC - 1) * pcaZeta ^ 2 + (75 - pcaC) * pcaZeta ^ 4 := by ring
      have hz2_1 : pcaZeta ^ 2 ≤ 1 := pow_le_one₀ hζ0 hζ1
      have hz4 : pcaZeta ^ 4 ≤ pcaZeta ^ 2 := by
        calc pcaZeta ^ 4 = pcaZeta ^ 2 * pcaZeta ^ 2 := by ring
          _ ≤ 1 * pcaZeta ^ 2 := mul_le_mul_of_nonneg_right hz2_1 (sq_nonneg _)
          _ = pcaZeta ^ 2 := one_mul _
      have hle4 : (75 - pcaC) * pcaZeta ^ 4 ≤ (75 - pcaC) * pcaZeta ^ 2 :=
        mul_le_mul_of_nonneg_left hz4 (by linarith only [hC_le])
      linarith only [hid, hle4, sq_nonneg pcaZeta]
    have hrhs_ge : 3 * (80 * pcaZeta ^ 2) ≤ ((3 : ℝ) * μ' * ρ ^ 2 * (1 / 4 : ℝ) ^ 2 / 8) * v 2 := by
      have hmul : (1 / 10 ^ 6 : ℝ) * (1 / (2 * 10 ^ 34 : ℝ)) ≤
          ((3 : ℝ) * μ' * ρ ^ 2 * (1 / 4 : ℝ) ^ 2 / 8) * v 2 :=
        mul_le_mul hc₀_ge hv2_ge (by positivity) (by rw [hρ]; positivity)
      have hz_le : 3 * (80 * pcaZeta ^ 2) ≤ (1 / 10 ^ 6 : ℝ) * (1 / (2 * 10 ^ 34 : ℝ)) := by
        norm_num [pcaZeta]
      linarith only [hmul, hz_le]
    linarith only [hcalc, hrhs_ge]

/-- Intended-domain joint non-vacuity witness for Section 5.1 decentralized PCA
(`\eqref{eq:numerical}`, `root.tex:742-750`): exhibits a connected 3-agent mixing network
(`σ_W = 1 / 4`), diagonal matrix `D = 1` with `D 0 0 > 0`, heterogeneous local PCA objectives
`f i x = pcaObj (A i) D x`, safety and regularity parameters `L = 10`, `G = 16`, `lam = 1`,
`ε = 1 / 4`, `γ = 300`, `μ = 1`, `δ = 1 / 4`, `fStar = 1`, step size `α = 1 / 10 ^ 10`,
minimizer set `S ⊆ St(2, 1)`, and initial iterate `x₀ ∈ St(2, 1)^{ε/2} ∩ D(S, δ)` strictly outside
`St(2, 1)` and `S`, simultaneously satisfying all assumptions and trajectory guarantees of safety,
global ergodic `O(1 / tol)` convergence, and local linear convergence for both `drfgtIter` and
warm-started `drfgtWarmIter` under standard Lean axioms. -/
theorem pcaSection5_joint_witness :
    ∃ (G_net : SimpleGraph (Fin 3)) (W : Matrix (Fin 3) (Fin 3) ℝ)
      (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ)
      (L G lam ε γ μ δ fStar α : ℝ)
      (S : Set (Matrix (Fin 2) (Fin 1) ℝ)) (x₀ : Matrix (Fin 2) (Fin 1) ℝ),
      let f := fun i x ↦ pcaObj (A i) D x
      let Lp := combinedLip L γ lam ε f
      let ρ := meritRho γ lam ε
      let μ' := plMeritFactor μ Lp (gradLipBound L ε (globalObj f)) lam ε
      let C := meritGradRatio Lp lam ε
      let M := localLinearMatrix (mixingSecondSingularValue W) α Lp ρ μ' C
      let st := drfgtIter W α lam f x₀
      let wt := drfgtWarmIter W α lam f x₀
      0 < D 0 0 ∧
      IsConnectedMixingNetwork G_net W ∧
      0 < mixingSecondSingularValue W ∧ mixingSecondSingularValue W < 1 ∧
      HasSmoothLocalObjectives L G ε f ∧
      HasLocallyLipschitzHessian (globalObj f) ∧
      gammaLowerBound L lam ε (globalObj f) ≤ γ ∧
      HasLocalRiemannianPL μ δ fStar S (globalObj f) ∧
      HasLocalBasinMinOn δ fStar S (globalObj f) ∧
      0 < ε ∧ ε < 3 / 4 ∧ 0 < lam ∧ δ ≤ 1 ∧ 0 < α ∧
      α ≤ safeStepSize 3 (mixingSecondSingularValue W) G lam ε Lp ∧
      α < ergodicMaxStep (mixingSecondSingularValue W) Lp ρ C ∧
      α ≤ localLinearStepBound (mixingSecondSingularValue W) Lp ρ μ' C ∧
      x₀ ∈ safetyRegion 2 1 (ε / 2) ∩ Metric.cthickening δ S ∧
      x₀ ∉ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
      x₀ ∉ S ∧
      landingField lam (f 0) x₀ ≠ landingField lam (f 1) x₀ ∧
      (st 1).x 0 ≠ (st 1).x 1 ∧
      (0 < 1 - α * ρ * μ' / 8 ∧ 1 - α * ρ * μ' / 8 < 1) ∧
      Matrix.perronRoot M ≤ 1 - α * ρ * μ' / 8 ∧
      (∀ k : ℕ, netAvg (st k).x ∈ safetyRegion 2 1 (ε / 2) ∧
        ‖stackMat (st k).x - stackAvg (st k).x‖ ≤ ε / 10 ∧
        ∀ i : Fin 3, (st k).x i ∈ safetyRegion 2 1 ε) ∧
      (∀ k : ℕ, netAvg (wt (k + 1)).x ∈ safetyRegion 2 1 (ε / 2) ∧
        ‖stackMat (wt (k + 1)).x - stackAvg (wt (k + 1)).x‖ ≤ ε / 10 ∧
        ∀ i : Fin 3, (wt (k + 1)).x i ∈ safetyRegion 2 1 ε) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ {tol : ℝ}, 0 < tol → ∀ {K : ℕ}, 0 < K → B / tol ≤ (K : ℝ) →
        (∑ k ∈ Finset.Icc 1 K, ‖landingField lam (globalObj f) (netAvg (st (k - 1)).x)‖ ^ 2) /
            (K : ℝ) ≤ tol ∧
        (∑ k ∈ Finset.Icc 1 K, ‖stackMat (st k).x - stackAvg (st k).x‖ ^ 2) / (K : ℝ) ≤ tol ∧
        ∃ k < K,
          ‖landingField lam (globalObj f) (netAvg (st k).x)‖ ^ 2 ≤ tol ∧
          ‖stackMat (st (k + 1)).x - stackAvg (st (k + 1)).x‖ ^ 2 ≤ tol) ∧
      (∀ k : ℕ, meritFunc γ (globalObj f) (netAvg (st k).x) - fStar ≤
        (1 - α * ρ * μ' / 8) ^ k * (μ' * ρ ^ 2 * δ ^ 2 / 8)) ∧
      (∀ k : ℕ, Metric.infDist (netAvg (st k).x) S ^ 2 ≤
        (1 - α * ρ * μ' / 8) ^ k * (δ ^ 2 / 2)) ∧
      (∀ k : ℕ, meritFunc γ (globalObj f) (netAvg (wt (k + 1)).x) - fStar ≤
        (1 - α * ρ * μ' / 8) ^ k * (μ' * ρ ^ 2 * δ ^ 2 / 8)) ∧
      (∀ k : ℕ, Metric.infDist (netAvg (wt (k + 1)).x) S ^ 2 ≤
        (1 - α * ρ * μ' / 8) ^ k * (δ ^ 2 / 2)) := by
  refine ⟨⊤, pcaMixMat, pcaMat, 1, 10, 16, 1, 1 / 4, 300, 1, 1 / 4, 1, pcaAlpha,
    pcaMinSet, pcaX0, ?_⟩
  dsimp only
  obtain ⟨hμ'_ge, hμ'_le, hsafe, herg, hlin⟩ := pca_step_bounds
  have hσ : mixingSecondSingularValue pcaMixMat = 1 / 4 := pcaMixMat_sigma
  have hρ : meritRho 300 1 (1 / 4) = 1 / 2 := pca_meritRho
  have hLp_pos : 0 < combinedLip 10 300 1 (1 / 4) pcaAgents := by
    linarith [pca_combinedLip_bounds.1]
  have hst_safe := drfgtIter_safe_all pcaMixMat_connected pcaAgents_smooth (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [pcaAlpha]) hsafe pcaX0_mem_safety_cthickening.1
  have hwt_safe := drfgtWarmIter_safe_all pcaMixMat_connected pcaAgents_smooth (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [pcaAlpha]) hsafe pcaX0_mem_safety_cthickening.1
  have hcomp := drfgtIter_ergodic_complexity pcaMixMat_connected pcaAgents_smooth pcaAgents_hess
    (by norm_num) (by norm_num) (by norm_num) pca_gammaLowerBound_le (by norm_num [pcaAlpha]) hsafe
    herg pcaX0_mem_safety_cthickening.1
  have hlin_st := drfgtIter_localLinear_convergence_of_init pcaMixMat_connected pcaAgents_smooth
    pcaAgents_hess pca_localRiemannianPL pca_localBasinMin (by norm_num) (by norm_num) (by norm_num)
    pca_gammaLowerBound_le (by norm_num) (by norm_num [pcaAlpha]) hsafe hlin
    pcaX0_mem_safety_cthickening pca_init_perron_le
  obtain ⟨v, hv_pos, hv_sum, hv_eig⟩ := exists_perronEigenvector_localLinearMatrix
    (by rw [hσ]; norm_num) (by rw [hσ]; norm_num) (by norm_num [pcaAlpha]) hLp_pos
    (by rw [hρ]; norm_num) (by linarith) (meritGradRatio _ 1 (1 / 4))
    (hlin.trans (localLinearStepBound_le_gap_div _ _ _ _ _))
  have hξ₁ : ∀ i : Fin 3,
      localLinearState 300 (combinedLip 10 300 1 (1 / 4) pcaAgents) 1 pcaAgents
          (drfgtWarmIter pcaMixMat pcaAlpha 1 pcaAgents pcaX0 1).toState i ≤
        ((3 : ℝ) * plMeritFactor 1 (combinedLip 10 300 1 (1 / 4) pcaAgents)
            (gradLipBound 10 (1 / 4) (globalObj pcaAgents)) 1 (1 / 4) *
          meritRho 300 1 (1 / 4) ^ 2 * (1 / 4 : ℝ) ^ 2 / 8) * v i := by
    rw [drfgtWarmIter_succ_toState_eq_drfgtIter pcaMixMat_ds]
    exact pca_init_perron_le v hv_pos hv_sum hv_eig
  have hlin_wt := drfgtWarmIter_localLinear_convergence pcaMixMat_connected pcaAgents_smooth
    pcaAgents_hess pca_localRiemannianPL pca_localBasinMin (by norm_num) (by norm_num) (by norm_num)
    pca_gammaLowerBound_le (by norm_num) (by norm_num [pcaAlpha]) hsafe hlin
    pcaX0_mem_safety_cthickening hv_pos hv_sum hv_eig hξ₁
  have hrate_pos : 0 < 1 - pcaAlpha * meritRho 300 1 (1 / 4) *
      plMeritFactor 1 (combinedLip 10 300 1 (1 / 4) pcaAgents)
        (gradLipBound 10 (1 / 4) (globalObj pcaAgents)) 1 (1 / 4) / 8 := by
    rw [hρ]; norm_num [pcaAlpha]; linarith
  have hrate_lt : 1 - pcaAlpha * meritRho 300 1 (1 / 4) *
      plMeritFactor 1 (combinedLip 10 300 1 (1 / 4) pcaAgents)
        (gradLipBound 10 (1 / 4) (globalObj pcaAgents)) 1 (1 / 4) / 8 < 1 := by
    rw [hρ]; norm_num [pcaAlpha]; linarith
  have hperron_le := perronRoot_localLinearMatrix_le (by rw [hσ]; norm_num) (by rw [hσ]; norm_num)
    hLp_pos (by rw [hρ]; norm_num) hρ.le (by linarith) (by norm_num [pcaAlpha])
    (meritGradRatio _ 1 (1 / 4)) hlin
  have hx1_het : (drfgtIter pcaMixMat pcaAlpha 1 pcaAgents pcaX0 1).x 0 ≠
      (drfgtIter pcaMixMat pcaAlpha 1 pcaAgents pcaX0 1).x 1 := by
    intro heq
    have hstep1 : ∀ k : Fin 3, (drfgtIter pcaMixMat pcaAlpha 1 pcaAgents pcaX0 1).x k =
        pcaX0 - pcaAlpha • landingField 1 (pcaAgents k) pcaX0 := fun k ↦ by
      ext a b
      simp only [drfgtIter_succ, drfgtStep_x, drfgtIter_zero, drfgtInit_x, drfgtInit_y,
        Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hsum : (∑ j : Fin 3, pcaMixMat k j * pcaX0 a b) = pcaX0 a b := by
        fin_cases k <;> simp [pcaMixMat, Fin.sum_univ_three] <;> ring
      linarith
    rw [hstep1 0, hstep1 1] at heq
    exact pca_landingField_het (smul_right_injective _ (by norm_num [pcaAlpha] : pcaAlpha ≠ 0)
      (sub_right_inj.mp heq))
  exact ⟨by simp, pcaMixMat_connected, by rw [hσ]; norm_num, by rw [hσ]; norm_num,
    pcaAgents_smooth, pcaAgents_hess, pca_gammaLowerBound_le, pca_localRiemannianPL,
    pca_localBasinMin, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num [pcaAlpha],
    hsafe, herg, hlin, pcaX0_mem_safety_cthickening, pcaX0_not_mem_stiefel, pcaX0_not_mem_minSet,
    pca_landingField_het, hx1_het, ⟨hrate_pos, hrate_lt⟩, hperron_le, hst_safe, hwt_safe,
    hcomp, hlin_st.2.2.2.2.1, hlin_st.2.2.2.2.2, hlin_wt.2.2.2.2.2.2.1, hlin_wt.2.2.2.2.2.2.2⟩

end Papers.arxiv_2405_11590

end

end
