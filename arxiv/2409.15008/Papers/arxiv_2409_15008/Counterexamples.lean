module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Miani, Lorenzo Beretta, Søren
   Hauberg, "Sketched Lanczos uncertainty score: a low-memory summary of the Fisher
   information", arXiv:2409.15008 (v1), https://arxiv.org/abs/2409.15008. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_15008.UncertaintyScore

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Shared-Carrier Counterexamples for Statement Notes in `arXiv:2409.15008v1`

Counterexamples on shared paper, `Mathlib`, `TauCeti`, and `PaperLib` carriers accompanying the
six statement clarifications documented in `Papers/arxiv_2409_15008/README.md` (`## Formalization
Notes`) for Marco Miani, Lorenzo Beretta, and Søren Hauberg, *"Sketched Lanczos uncertainty score:
a low-memory summary of the Fisher information"* (`arXiv:2409.15008v1`), proved under standard
Lean axioms.

## Main declarations

- `not_variance_literal_linearizedPred_eq_uncertaintyScore`,
  `not_range_eq_krylovSubspace_of_breakdown`.
- `not_isL2SubspaceEmbedding_inv_sqrt_sp_hartley`, `probReal_inv_sqrt_sp_unnormalizedDFT_lt`,
  `exists_counterexample_woodruff_without_log_delta`.
- `not_uniform_all_V_orthonormalize_sketch_of_lt`,
  `not_uniform_all_V_orthonormalize_sketch_matrix_of_lt`,
  `probReal_realSRFT_uniform_all_V_orthonormalize_sketch_eq_zero`,
  `not_uniform_all_v_fixed_V_realSRFT`,
  `probReal_sketchedLanczosScore_mul_rel_err_eq_zero_of_odd`.

## Source correspondence

- `sections/02background.tex:40`: §1 Unanchored vs. anchored first-order Taylor predictor.
- `sections/02background.tex:108`: §2 Non-breakdown hypothesis for $\mathrm{range}(V) =
  \mathcal{K}_k(G, V e_0)$.
- `sections/02background.tex:184`: §3 SRFT prefactor $(s p)^{-1/2} P H D$ vs. $s^{-1/2}$.
- `sections/02background.tex:189-192`: §4 Necessity of
  $\log(p / \delta)$ (or $\delta \ge p^{-\gamma}$) for unrestricted $\delta \in (0, 1 / 2)$.
- `sections/03method.tex:35-43` &
  `sections/appendix/dimensionality_reduction.tex:76-85`: §5 Oblivious vs. inside-event
  quantifier order over $(V, v)$ and $(V, J)$ when $s < p$.
- `sections/03method.tex:117` vs. `sections/appendix/dimensionality_reduction.tex:83`: §6 Additive
  $\pm \varepsilon \|J_x\|_F^2$ score error vs. literal multiplicative score factor.

## Formalization notes

- §§1–6 witness on the shared paper carriers why the sharp hypotheses and formulations documented in
  `Papers/arxiv_2409_15008/README.md` (`## Formalization Notes`) are required.
-/

public section
noncomputable section

namespace Papers.arxiv_2409_15008

open MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

/-! ### 1. Unanchored vs. Anchored First-Order Taylor Linearization -/

/-- At $p = t = 1$, $f(\theta, x) = \theta$, $\theta^* = 0$, and positive-definite $M = I_1$,
$J_x = I_1$ and $\theta \mapsto f_\theta(x) + J_x(\theta^* - \theta) = 0$ has Gaussian variance
$0$ under `multivariateGaussian θStar M`, whereas `uncertaintyScore Jx M = 1 ≠ 0`. -/
theorem not_variance_literal_linearizedPred_eq_uncertaintyScore {α : Type*} (x : α) :
    let θStar : EuclideanSpace ℝ (Fin 1) := 0
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Jx : Matrix (Fin 1) (Fin 1) ℝ := paramJacobian (fun θ (_ : α) ↦ θ) θStar x
    M.PosDef ∧ Jx = 1 ∧ (∀ θ, θ + Jx.toEuclideanLin (θStar - θ) = 0) ∧
      (∑ j : Fin 1, variance (fun θ ↦ (θ + Jx.toEuclideanLin (θStar - θ)) j)
        (multivariateGaussian θStar M)) = 0 ∧ uncertaintyScore Jx M = 1 ∧
      (∑ j : Fin 1, variance (fun θ ↦ (θ + Jx.toEuclideanLin (θStar - θ)) j)
        (multivariateGaussian θStar M)) ≠ uncertaintyScore Jx M := by
  intro θStar M Jx
  have hJ : Jx = 1 := by
    ext i j
    dsimp only [Jx]
    rw [paramJacobian_apply, Matrix.one_apply, fderiv_fun_id, ContinuousLinearMap.id_apply]
    simp [EuclideanSpace.single]
  have hzero : ∀ θ, θ + Jx.toEuclideanLin (θStar - θ) = 0 := fun θ ↦ by
    rw [hJ]
    simp [θStar, Matrix.toEuclideanLin]
  have hvar : (∑ j : Fin 1, variance (fun θ ↦ (θ + Jx.toEuclideanLin (θStar - θ)) j)
      (multivariateGaussian θStar M)) = 0 := Finset.sum_eq_zero fun j _ ↦ by
    have hfun : (fun θ ↦ (θ + Jx.toEuclideanLin (θStar - θ)) j) = 0 := funext fun θ ↦ by
      rw [hzero θ]
      rfl
    rw [hfun, variance_zero]
  have hscore : uncertaintyScore Jx M = 1 := by
    rw [uncertaintyScore_def, hJ]
    simp [M]
  exact ⟨Matrix.PosDef.one, hJ, hzero, hvar, hscore, by linarith⟩

/-! ### 2. Non-Breakdown Hypothesis in Krylov Subspace Equality -/

/-- When $v_0 = V e_0$ is an eigenvector of $G = \mathrm{diag}(2, 1)$ ($p = k = 2$, breakdown
subdiagonal $T_{1, 0} = 0$), $(G, I_2, G)$ satisfies both `G.IsArnoldiDecomp 1 G 0 0` and
`IsLanczosTridiagDecomp G 1 G`, yet $\mathrm{range}(I_2) \ne \mathcal{K}_2(G, e_0)$. -/
theorem not_range_eq_krylovSubspace_of_breakdown :
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    G.IsArnoldiDecomp V G 0 0 ∧ IsLanczosTridiagDecomp G V G ∧
      LinearMap.range V.toEuclideanLin ≠
        Module.End.krylovSubspace (G.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 2)))
          (V.toEuclideanLin (EuclideanSpace.single 0 1)) 2 := by
  intro G V
  have hGsymm : G.IsSymm := Matrix.isSymm_diagonal _
  have hArn : G.IsArnoldiDecomp V G 0 0 := by
    rw [Matrix.isArnoldiDecomp_iff]
    refine ⟨by simp [V], by simp, Or.inl (by simp), ?_, ?_⟩
    · rw [Matrix.isUpperHessenberg_fin_iff]
      intro i j hij
      have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
      simp [G, Matrix.diagonal_apply_ne _ hne]
    · dsimp only [V]
      rw [Matrix.mul_one, Matrix.one_mul]
      ext i j
      simp
  have hLan : IsLanczosTridiagDecomp G V G := IsArnoldiDecomp.toIsLanczosTridiagDecomp hGsymm hArn
  refine ⟨hArn, hLan, fun heq ↦ ?_⟩
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hmem_range : e1 ∈ LinearMap.range V.toEuclideanLin :=
    ⟨e1, by simp [V, Matrix.toEuclideanLin]⟩
  rw [heq] at hmem_range
  have hle : Module.End.krylovSubspace
      (G.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin 2)))
      (V.toEuclideanLin (EuclideanSpace.single 0 1)) 2 ≤
        Submodule.span ℝ ({EuclideanSpace.single 0 1} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Module.End.krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    simp only [Set.mem_Iio] at hj
    have hv0 : V.toEuclideanLin (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
      simp [V, Matrix.toEuclideanLin]
    rw [hv0]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simp
    · have hGe0 : G.toEuclideanLin (EuclideanSpace.single 0 1) =
          (2 : ℝ) • EuclideanSpace.single 0 1 := by
        ext i
        fin_cases i
        · simp [G, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]
        · simp [G, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]
      simp [pow_one, hGe0]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hle hmem_range)
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hc
  simp [e1, EuclideanSpace.single] at h1

/-! ### 3. SRFT Normalization Prefactor $(s p)^{-1/2}$ vs. $s^{-1/2}$ -/

private lemma norm_toEuclideanLin_single_zero {𝕜 : Type*} [RCLike 𝕜] {p : ℕ}
    {U : Matrix (Fin p) (Fin 1) 𝕜} (hU : Uᴴ * U = 1) :
    ‖U.toEuclideanLin (EuclideanSpace.single 0 1)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq]
  have hentry : ∀ i : Fin p, ‖(U.toEuclideanLin (EuclideanSpace.single 0 1)) i‖ ^ 2 =
      RCLike.re (Uᴴ 0 i * U i 0) := fun i ↦ by
    have hi : (U.toEuclideanLin (EuclideanSpace.single 0 1)) i = U i 0 := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.ofLp_single]
    rw [hi, Matrix.conjTranspose_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
  simp_rw [hentry, ← map_sum, ← Matrix.mul_apply, hU]
  simp

private lemma norm_toEuclideanLin_isometry {𝕜 : Type*} [RCLike 𝕜] {p : ℕ}
    {Q : Matrix (Fin p) (Fin p) 𝕜} (hQ : Qᴴ * Q = 1) (x : EuclideanSpace 𝕜 (Fin p)) :
    ‖Q.toEuclideanLin x‖ = ‖x‖ := by
  have hsq : (‖Q.toEuclideanLin x‖ : 𝕜) ^ 2 = (‖x‖ : 𝕜) ^ 2 := by
    rw [← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K]
    simpa only [Matrix.mul_one, hQ, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply] using Q.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin p) _ 𝕜) x
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (RCLike.ofReal_injective (by simpa only [RCLike.ofReal_pow] using hsq))

private lemma conjTranspose_mul_rademacher {𝕜 : Type*} [RCLike 𝕜] {p : ℕ}
    {F : Matrix (Fin p) (Fin p) 𝕜} (hF : Fᴴ * F = 1) (σ : Fin p → Bool) :
    (F * Matrix.rademacherDiag σ)ᴴ * (F * Matrix.rademacherDiag σ) = 1 := by
  simpa only [Matrix.mul_one] using Matrix.conjTranspose_mul_rademacherDiag_orthonormal hF σ
    (by simp : (1 : Matrix (Fin p) (Fin p) 𝕜)ᴴ * 1 = 1)

/-- With orthogonal `Matrix.hartleyMatrix p`, $0$–$1$ `rowSelector ℝ ω.1`, and prefactor
$(s p)^{-1/2}$, for every $p \ge 4$, $s \ge 1$, $\varepsilon < 1 / 2$, unit-column $U$
($U^\top U = I_1$), and draw $\omega$, the matrix fails `IsL2SubspaceEmbedding`. -/
theorem not_isL2SubspaceEmbedding_inv_sqrt_sp_hartley {p s : ℕ} (hp : 4 ≤ p) (hs : 1 ≤ s)
    {ε : ℝ} (hε : ε < 1 / 2) {U : Matrix (Fin p) (Fin 1) ℝ} (hU : Uᵀ * U = 1)
    (ω : (Fin s → Fin p) × (Fin p → Bool)) :
    ¬ IsL2SubspaceEmbedding ((Real.sqrt ((s : ℝ) * (p : ℝ)))⁻¹ •
      (rowSelector ℝ ω.1 * Matrix.hartleyMatrix p * Matrix.rademacherDiag ω.2)) U ε := by
  have : NeZero p := ⟨by omega⟩
  intro hEmb
  let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let x := U.toEuclideanLin y
  let z := (Matrix.hartleyMatrix p * Matrix.rademacherDiag ω.2).toEuclideanLin x
  have hU_conj : Uᴴ * U = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hU
  have hx : ‖x‖ = 1 := norm_toEuclideanLin_single_zero hU_conj
  have hH : (Matrix.hartleyMatrix p)ᴴ * Matrix.hartleyMatrix p = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul_hartleyMatrix p]
  have hz : ‖z‖ = 1 :=
    (norm_toEuclideanLin_isometry (conjTranspose_mul_rademacher hH ω.2) x).trans hx
  have hrow_sq : ‖(rowSelector ℝ ω.1).toEuclideanLin z‖ ^ 2 ≤ (s : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_sum (g := fun _ : Fin s ↦ (1 : ℝ)) fun t _ ↦ ?_).trans_eq (by simp)
    have hsel : ((rowSelector ℝ ω.1).toEuclideanLin z) t = z (ω.1 t) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hsel]
    have hle := Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖z i‖) (Finset.mem_univ (ω.1 t))
    rwa [← EuclideanSpace.norm_sq_eq, hz, one_pow] at hle
  let S_lit := (Real.sqrt ((s : ℝ) * (p : ℝ)))⁻¹ •
    (rowSelector ℝ ω.1 * Matrix.hartleyMatrix p * Matrix.rademacherDiag ω.2)
  have hSUy : (S_lit * U).toEuclideanLin y =
      (Real.sqrt ((s : ℝ) * (p : ℝ)))⁻¹ • (rowSelector ℝ ω.1).toEuclideanLin z := by
    apply WithLp.ofLp_injective 2
    simp [S_lit, z, x, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hprod_pos : 0 < (s : ℝ) * p := mul_pos hs_pos hp_pos
  have hnorm_sq : ‖(S_lit * U).toEuclideanLin y‖ ^ 2 ≤ 1 / 4 := by
    rw [hSUy, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow,
      inv_pow, Real.sq_sqrt hprod_pos.le]
    refine (mul_le_mul_of_nonneg_left hrow_sq (inv_nonneg.mpr hprod_pos.le)).trans ?_
    have hsp : ((s : ℝ) * p)⁻¹ * s = (p : ℝ)⁻¹ := by
      field_simp [hs_pos.ne', hp_pos.ne']
    rw [hsp, one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hp)
  have hlo := (isL2SubspaceEmbedding_iff.mp hEmb y).1
  change (1 - ε) * ‖x‖ ≤ ‖(S_lit * U).toEuclideanLin y‖ at hlo
  rw [hx, mul_one] at hlo
  nlinarith [pow_le_pow_left₀ (by linarith) hlo 2]

/-- With `unnormalizedDFT p` and prefactor $(s p)^{-1/2}$, the matrix equals
$p^{-1/2} \cdot \mathrm{complexSRFT}\; p\; s\; \omega$; for $p \ge 8$, $s \ge 1$,
$\varepsilon, \delta < 1 / 2$, $U^H U = I_1$, its probability is $\le 4 / p < 1 - \delta$. -/
theorem probReal_inv_sqrt_sp_unnormalizedDFT_lt {p s : ℕ} (hp : 8 ≤ p) (hs : 1 ≤ s)
    {ε δ : ℝ} (hε : ε < 1 / 2) (hδ : δ < 1 / 2) {U : Matrix (Fin p) (Fin 1) ℂ} (hU : Uᴴ * U = 1) :
    let S_unnorm : (Fin s → Fin p) × (Fin p → Bool) → Matrix (Fin s) (Fin p) ℂ := fun ω ↦
      ((Real.sqrt ((s : ℝ) * (p : ℝ)) : ℂ)⁻¹) •
        (rowSelector ℂ ω.1 * unnormalizedDFT p * Matrix.rademacherDiag ω.2)
    (∀ ω, S_unnorm ω = ((Real.sqrt (p : ℝ) : ℂ)⁻¹) • Matrix.complexSRFT p s ω) ∧
      (Matrix.srftMeasure (Fin p) s).real {ω | IsL2SubspaceEmbeddingRCLike (S_unnorm ω) U ε} ≤
        4 / (p : ℝ) ∧
      (Matrix.srftMeasure (Fin p) s).real {ω | IsL2SubspaceEmbeddingRCLike (S_unnorm ω) U ε} <
        1 - δ := by
  intro S_unnorm
  have : NeZero p := ⟨by omega⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hsmul : ∀ ω, S_unnorm ω = ((Real.sqrt (p : ℝ) : ℂ)⁻¹) • Matrix.complexSRFT p s ω :=
    fun ω ↦ by
      dsimp only [S_unnorm]
      rw [complexSRFT_eq_inv_sqrt_smul_unnormalizedDFT, smul_smul,
        Real.sqrt_mul (Nat.cast_nonneg s) (p : ℝ), Complex.ofReal_mul, mul_inv_rev]
  let y : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
  let x := U.toEuclideanLin y
  have hx : ‖x‖ = 1 := norm_toEuclideanLin_single_zero hU
  let v := fun σ : Fin p → Bool ↦ (Matrix.dftMatrix p * Matrix.rademacherDiag σ).toEuclideanLin x
  have hv_sq : ∀ σ : Fin p → Bool, ∑ i : Fin p, ‖v σ i‖ ^ 2 = 1 := fun σ ↦ by
    rw [← EuclideanSpace.norm_sq_eq, (norm_toEuclideanLin_isometry
      (conjTranspose_mul_rademacher (Matrix.dftMatrix_conjTranspose_mul_self p) σ) x).trans hx,
      one_pow]
  have hpoint : ∀ ω, ‖(S_unnorm ω).toEuclideanLin x‖ ^ 2 =
      ∑ t : Fin s, (s : ℝ)⁻¹ * ‖v ω.2 (ω.1 t)‖ ^ 2 := fun ⟨idx, σ⟩ ↦ by
    have hvec : (S_unnorm (idx, σ)).toEuclideanLin x = ((Real.sqrt (p : ℝ) : ℂ)⁻¹) •
        (Matrix.uniformRowSketch (𝕜 := ℂ) idx).toEuclideanLin (v σ) := by
      apply WithLp.ofLp_injective 2
      rw [hsmul (idx, σ), Matrix.complexSRFT_def, Matrix.srftFromUnitary_def, Matrix.mul_assoc]
      simp [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hvec, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, inv_pow, Real.sq_sqrt hp_pos.le, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hrow : ((Matrix.uniformRowSketch (𝕜 := ℂ) idx).toEuclideanLin (v σ)) t =
        (Real.sqrt ((p : ℝ) / s) : ℂ) * v σ (idx t) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hrow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (div_nonneg hp_pos.le hs_pos.le)]
    field_simp [hp_pos.ne', hs_pos.ne']
  have hexp : (∫ ω, ‖(S_unnorm ω).toEuclideanLin x‖ ^ 2 ∂Matrix.srftMeasure (Fin p) s) =
      1 / (p : ℝ) := by
    simp_rw [hpoint]
    rw [Matrix.srftMeasure_def, integral_prod_symm _ Integrable.of_finite]
    set ν : Measure (Fin p) := Measure.uniformOfFinset (Finset.univ : Finset (Fin p))
    let μIdx : Measure (Fin s → Fin p) := Measure.pi fun _ : Fin s ↦ ν
    have hinner : ∀ σ, (∫ idx, (∑ t : Fin s, (s : ℝ)⁻¹ * ‖v σ (idx t)‖ ^ 2) ∂μIdx) =
        1 / (p : ℝ) := fun σ ↦ by
      let g : Fin p → ℝ := fun i ↦ ‖v σ i‖ ^ 2
      rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      have hterm : ∀ t : Fin s, (∫ idx, (s : ℝ)⁻¹ * g (idx t) ∂μIdx) =
          (s : ℝ)⁻¹ * (1 / (p : ℝ)) := fun t ↦ by
        rw [integral_const_mul]
        congr 1
        have hmp := measurePreserving_eval (fun _ : Fin s ↦ ν) t
        have hmap : (∫ idx, g (idx t) ∂μIdx) = ∫ i, g i ∂ν := by
          rw [← hmp.map_eq]
          exact (integral_map (measurable_pi_apply t).aemeasurable
            (measurable_of_finite g).aestronglyMeasurable).symm
        rw [hmap]
        dsimp only [ν, g]
        rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
          Finset.integral_uniformOn_finset, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          hv_sq σ, mul_one, one_div]
      simp_rw [show ∀ (t : Fin s) (idx : Fin s → Fin p), ‖v σ (idx t)‖ ^ 2 = g (idx t)
        from fun _ _ ↦ rfl, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hs_pos.ne']
    simp_rw [show (Measure.pi fun _ : Fin s ↦ ν) = μIdx from rfl, hinner]
    rw [integral_const, probReal_univ, one_smul]
  let E := {ω | IsL2SubspaceEmbeddingRCLike (S_unnorm ω) U ε}
  have hint := integral_mono (μ := Matrix.srftMeasure (Fin p) s) Integrable.of_finite
    Integrable.of_finite fun ω ↦ show (1 / 4 : ℝ) * E.indicator 1 ω ≤
      ‖(S_unnorm ω).toEuclideanLin x‖ ^ 2 by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      have hlo := (isL2SubspaceEmbeddingRCLike_iff.mp hω y).1
      have hSUy : (S_unnorm ω * U).toEuclideanLin y = (S_unnorm ω).toEuclideanLin x := by
        simp [x, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      change (1 - ε) * ‖x‖ ≤ ‖(S_unnorm ω * U).toEuclideanLin y‖ at hlo
      rw [hSUy, hx, mul_one] at hlo
      nlinarith [pow_le_pow_left₀ (by linarith) hlo 2]
    · rw [Set.indicator_of_notMem hω, mul_zero]
      exact sq_nonneg _
  rw [integral_const_mul, integral_indicator_one MeasurableSet.of_discrete, hexp] at hint
  have hp8 : (8 : ℝ) ≤ p := by exact_mod_cast hp
  have hle : (Matrix.srftMeasure (Fin p) s).real E ≤ 4 / (p : ℝ) := by
    simpa only [mul_one_div] using
      (show (Matrix.srftMeasure (Fin p) s).real E ≤ 4 * (1 / (p : ℝ)) by linarith)
  have h4p : 4 / (p : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  exact ⟨hsmul, hle, by linarith⟩

/-! ### 4. Necessity of $\log(p / \delta)$ for Unrestricted $\delta \in (0, 1 / 2)$ -/

/-- For every $C > 0$, there exist $p \ge 2$, $s \ge 1$, $\delta \in (0, 1 / 2)$, and
column-orthonormal $U \in \mathbb{R}^{p \times 1}$ with
$C (1 + \log p) (1 / 2)^{-2} \log(1 / \delta) \le s$ whose `Matrix.realSRFT p s`
$(1 \pm 1 / 2)$-subspace embedding probability is strictly less than $1 - \delta$. -/
theorem exists_counterexample_woodruff_without_log_delta {C : ℝ} (hC : 0 < C) :
    ∃ (p s : ℕ) (δ : ℝ) (U : Matrix (Fin p) (Fin 1) ℝ),
      2 ≤ p ∧ 1 ≤ s ∧ 0 < δ ∧ δ < 1 / 2 ∧ Uᵀ * U = 1 ∧
        C * ((1 : ℝ) + Real.log (p : ℝ)) * (1 / 2 : ℝ)⁻¹ ^ 2 * Real.log ((1 : ℝ) / δ) ≤ (s : ℝ) ∧
        (Matrix.srftMeasure (Fin p) s).real
          {ω | IsL2SubspaceEmbedding (Matrix.realSRFT p s ω) U (1 / 2)} < 1 - δ := by
  let p : ℕ := max 4 ⌈(64 * C + 4) ^ 2⌉₊
  have hp4 : 4 ≤ p := le_max_left _ _
  have : NeZero p := ⟨by omega⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp_ge4 : (4 : ℝ) ≤ p := by exact_mod_cast hp4
  have hsqrt_ge : 64 * C + 4 ≤ Real.sqrt (p : ℝ) := (Real.le_sqrt (by positivity) hp_pos.le).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 4 _)))
  let δ : ℝ := Real.exp (-2 * (p : ℝ))
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    simpa only [(by norm_num : (1 : ℝ) + 1 = 2)] using
      Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  have hδ_lt : δ < 1 / 2 := by
    have hδ_inv : δ = (Real.exp (2 * (p : ℝ)))⁻¹ := by
      simp only [δ, neg_mul, Real.exp_neg]
    rw [hδ_inv, one_div]
    exact inv_strictAnti₀ (by norm_num) (hexp1.trans_le (Real.exp_le_exp.mpr (by linarith)))
  let B : ℝ := 8 * C * (p : ℝ) * (1 + Real.log (p : ℝ))
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  have hB_pos : 0 < B := by positivity
  let s : ℕ := max 1 ⌈B⌉₊
  have hs_ge : C * ((1 : ℝ) + Real.log (p : ℝ)) * (1 / 2 : ℝ)⁻¹ ^ 2 *
      Real.log ((1 : ℝ) / δ) ≤ s := by
    have hinv : δ⁻¹ = Real.exp (2 * (p : ℝ)) := by
      simp only [δ, neg_mul, Real.exp_neg, inv_inv]
    have hB_eq : C * ((1 : ℝ) + Real.log (p : ℝ)) * (1 / 2 : ℝ)⁻¹ ^ 2 * (2 * (p : ℝ)) = B := by
      dsimp only [B]
      ring
    rw [one_div δ, hinv, Real.log_exp, hB_eq]
    exact (Nat.le_ceil B).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have h1_log_le : 1 + Real.log (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
    have hlog_eq : Real.log (p : ℝ) = 2 * Real.log (Real.sqrt (p : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt hp_pos.le]
      rw [Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp_pos)]
  have h2s_le_p2 : -(p : ℝ) ≤ -2 * (s : ℝ) / (p : ℝ) := by
    have hs_upper : (s : ℝ) ≤ B + 1 := by
      dsimp only [s]
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith) (Nat.ceil_lt_add_one hB_pos.le).le
    have hB_le : B ≤ 16 * C * (p : ℝ) * Real.sqrt (p : ℝ) :=
      (mul_le_mul_of_nonneg_left h1_log_le (by positivity)).trans_eq (by ring)
    have hmul_sqrt : (64 * C + 4) * ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ (p : ℝ) * p :=
      (mul_le_mul_of_nonneg_right hsqrt_ge (by positivity)).trans_eq (by
        rw [← mul_assoc, mul_comm (Real.sqrt (p : ℝ)) (p : ℝ), mul_assoc,
          Real.mul_self_sqrt hp_pos.le])
    have hdiv : (2 * (s : ℝ)) / p ≤ p := (div_le_iff₀ hp_pos).mpr (by nlinarith)
    have hneg : -2 * (s : ℝ) / p = -((2 * (s : ℝ)) / p) := by ring
    linarith [hneg]
  let U : Matrix (Fin p) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (Real.sqrt (p : ℝ))⁻¹
  have hUTU : Uᵀ * U = 1 := by
    ext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, Matrix.mul_apply]
    simp [U, ← mul_inv, Real.mul_self_sqrt hp_pos.le, mul_inv_cancel₀ hp_pos.ne']
  let i0 : Fin p := ⟨0, by omega⟩
  let S_idx : Finset (Fin p) := Finset.univ.erase i0
  have hHU : ∀ a : Fin p, (Matrix.hartleyMatrix p * U) a 0 = if a = i0 then 1 else 0 := fun a ↦ by
    have hrow0 : ∀ b : Fin p, U b 0 = (Matrix.hartleyMatrix p)ᵀ b i0 := fun b ↦ by
      simp [U, i0]
    have hmul_eq : (Matrix.hartleyMatrix p * U) a 0 =
        (Matrix.hartleyMatrix p * (Matrix.hartleyMatrix p)ᵀ) a i0 := by
      simp [Matrix.mul_apply, hrow0]
    rw [hmul_eq, Matrix.mul_transpose_hartleyMatrix p, Matrix.one_apply]
  let F : Set ((Fin s → Fin p) × (Fin p → Bool)) :=
    (Set.univ.pi fun _ : Fin s ↦ (S_idx : Set (Fin p))) ×ˢ
      (Set.univ.pi fun _ : Fin p ↦ ({true} : Set Bool))
  let E := {ω | IsL2SubspaceEmbedding (Matrix.realSRFT p s ω) U (1 / 2)}
  have hdisj : Disjoint E F := Set.disjoint_left.mpr fun ⟨idx, σ⟩ hE ⟨hidx, hσ⟩ ↦ by
    have hrad : Matrix.rademacherDiag (𝕜 := ℝ) σ = 1 := by
      ext a b
      have hσa : σ a = true := mem_singleton_iff.mp (hσ a (mem_univ a))
      simp [Matrix.rademacherDiag_apply, Matrix.one_apply, hσa]
    have hzero_mat : Matrix.realSRFT p s (idx, σ) * U = 0 := by
      rw [Matrix.realSRFT_def, Matrix.srftFromUnitary_def, hrad, Matrix.mul_one, Matrix.mul_assoc]
      ext t j
      rw [Subsingleton.elim j 0, Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [Matrix.uniformRowSketch_apply, hHU a]
      have hne : idx t ≠ i0 := (Finset.mem_erase.mp (hidx t (mem_univ t))).1
      by_cases ha : a = idx t
      · simp [ha, hne]
      · simp [ha]
    let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hlo := (isL2SubspaceEmbedding_iff.mp hE y).1
    have hUc : Uᴴ * U = 1 := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hUTU
    have h0 : (0 : Matrix (Fin s) (Fin 1) ℝ).toEuclideanLin y = 0 := by
      simp [Matrix.toEuclideanLin]
    rw [hzero_mat, norm_toEuclideanLin_single_zero hUc, mul_one, h0, norm_zero] at hlo
    linarith
  let ν : Measure (Fin p) := Measure.uniformOfFinset (Finset.univ : Finset (Fin p))
  have hprobF : (Matrix.srftMeasure (Fin p) s).real F =
      (((p : ℝ) - 1) / p) ^ s * (1 / 2 : ℝ) ^ p := by
    have hprobA : (Measure.pi fun _ : Fin s ↦ ν).real
        (Set.univ.pi fun _ : Fin s ↦ (S_idx : Set (Fin p))) = (((p : ℝ) - 1) / p) ^ s := by
      rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [← measureReal_def]
      dsimp only [ν]
      have hcard : S_idx.card = p - 1 := by
        simp [S_idx, Finset.card_erase_of_mem]
      rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ,
        Finset.uniformOn_univ_real_finset, Fintype.card_fin, hcard, Nat.cast_sub (by omega),
        Nat.cast_one]
    have hprobB : (rademacherPiMeasure (Fin p)).real
        (Set.univ.pi fun _ : Fin p ↦ ({true} : Set Bool)) = (1 / 2 : ℝ) ^ p := by
      rw [rademacherPiMeasure_def, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
      simp [Measure.fairCoinBool_def]
    rw [Matrix.srftMeasure_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, hprobA, hprobB]
  have hp1_pos : (0 : ℝ) < p - 1 := by linarith
  have hA_lb : Real.exp (-2 * (s : ℝ) / p) ≤ (((p : ℝ) - 1) / p) ^ s := by
    have hrat_eq : (p : ℝ) / (p - 1) = 1 / ((p : ℝ) - 1) + 1 := by
      field_simp [hp1_pos.ne']
      ring
    have hrat_le : (p : ℝ) / (p - 1) ≤ Real.exp (2 / (p : ℝ)) :=
      hrat_eq.trans_le ((Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr (by
        rw [div_le_div_iff₀ hp1_pos hp_pos]
        linarith)))
    have hinv_le : Real.exp (-(2 / (p : ℝ))) ≤ ((p : ℝ) - 1) / p := by
      rw [Real.exp_neg, show ((p : ℝ) - 1) / p = ((p : ℝ) / (p - 1))⁻¹ by rw [inv_div]]
      exact inv_anti₀ (div_pos hp_pos hp1_pos) hrat_le
    have hexp_pow : Real.exp (-2 * (s : ℝ) / p) = (Real.exp (-(2 / (p : ℝ)))) ^ s := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    exact hexp_pow.trans_le (pow_le_pow_left₀ (Real.exp_nonneg _) hinv_le s)
  have hB_lb : Real.exp (-(p : ℝ)) < (1 / 2 : ℝ) ^ p := by
    have hexp_neg1 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (by norm_num) hexp1
    have hexp_p : Real.exp (-(p : ℝ)) = (Real.exp (-1)) ^ p := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    exact hexp_p.trans_lt (pow_lt_pow_left₀ hexp_neg1 (Real.exp_nonneg _) (by omega))
  have hδ_lt_F : δ < (Matrix.srftMeasure (Fin p) s).real F := by
    rw [hprobF]
    have h1 : δ = Real.exp (-(p : ℝ)) * Real.exp (-(p : ℝ)) := by
      rw [← Real.exp_add]
      dsimp only [δ]
      congr 1
      ring
    exact (h1.trans_le (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h2s_le_p2)
      (Real.exp_nonneg _))).trans_lt
      (mul_lt_mul_of_pos_of_nonneg hA_lb hB_lb (Real.exp_pos _) (by positivity))
  have hsum_le : (Matrix.srftMeasure (Fin p) s).real E +
      (Matrix.srftMeasure (Fin p) s).real F ≤ 1 := by
    rw [← measureReal_union hdisj MeasurableSet.of_discrete]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  exact ⟨p, s, δ, U, by omega, le_max_left _ _, Real.exp_pos _, hδ_lt, hUTU, hs_ge, by linarith⟩

/-! ### 5. Oblivious vs. Inside-Event Quantifier Order in Sketched Orthonormalization -/

/-- Whenever $1 \le k \le p$, $s < p$, and $\varepsilon < 1$, for every sketch
$S \in \mathbb{R}^{s \times p}$ there exist column-orthonormal $V \in \mathbb{R}^{p \times k}$ and
unit $v \in \mathbb{R}^p$ with $S v = 0$, $S V$ non-injective, and error $1 > \varepsilon$. -/
theorem not_uniform_all_V_orthonormalize_sketch_of_lt {p k s : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p)
    (hsp : s < p) {ε : ℝ} (hε : ε < 1) (S : Matrix (Fin s) (Fin p) ℝ) :
    ∃ (V : Matrix (Fin p) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin p)),
      Function.Injective V.mulVec ∧ IsOrthonormalFactorization V V 1 ∧
        ‖v‖ = 1 ∧ S *ᵥ v.ofLp = 0 ∧ ¬ Function.Injective (S * V).mulVec ∧
        ∀ U_S : Matrix (Fin s) (Fin k) ℝ,
          ε < |‖U_Sᵀ.toEuclideanLin (S.toEuclideanLin v)‖ - ‖Vᵀ.toEuclideanLin v‖| ∧
            |‖U_Sᵀ.toEuclideanLin (S.toEuclideanLin v)‖ - ‖Vᵀ.toEuclideanLin v‖| = 1 := by
  have hp1 : 1 ≤ p := hk1.trans hkp
  have hker_ne : LinearMap.ker S.toEuclideanLin ≠ ⊥ := fun hbot ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    simp only [finrank_euclideanSpace, Fintype.card_fin] at hle
    omega
  obtain ⟨w₀, hw₀_ker, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let v : EuclideanSpace ℝ (Fin p) := ‖w₀‖⁻¹ • w₀
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]
  have hSv_lin : S.toEuclideanLin v = 0 := LinearMap.mem_ker.mp (Submodule.smul_mem _ _ hw₀_ker)
  have hSv : S *ᵥ v.ofLp = 0 := by
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.toLp_eq_zero] using hSv_lin
  let i0 : Fin p := ⟨0, hp1⟩
  let s₀ : Set (Fin p) := {i0}
  have horth₀ : Orthonormal ℝ (s₀.domRestrict (fun _ : Fin p ↦ v)) :=
    ⟨fun _ ↦ hv_norm, fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ False.elim (hab (Subtype.ext
      ((mem_singleton_iff.mp ha).trans (mem_singleton_iff.mp hb).symm)))⟩
  obtain ⟨b, hb⟩ := horth₀.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  have hbi0 : b i0 = v := hb i0 (mem_singleton i0)
  let V : Matrix (Fin p) (Fin k) ℝ := Matrix.of fun i j ↦ (b (Fin.castLE hkp j)).ofLp i
  have hVTV : Vᵀ * V = 1 := by
    ext j₁ j₂
    have hi := orthonormal_iff_ite.mp b.orthonormal (Fin.castLE hkp j₁) (Fin.castLE hkp j₂)
    simp only [PiLp.inner_apply, Fin.castLE_inj] at hi
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, V, Matrix.of_apply,
      RCLike.inner_apply, conj_trivial, mul_comm] using hi
  have hV_inj : Function.Injective V.mulVec := fun x y hxy ↦ by
    calc x = Vᵀ *ᵥ (V *ᵥ x) := by
          rw [Matrix.mulVec_mulVec, hVTV, Matrix.one_mulVec]
      _ = y := by
          rw [hxy, Matrix.mulVec_mulVec, hVTV, Matrix.one_mulVec]
  let j0 : Fin k := ⟨0, hk1⟩
  have hVj0 : V *ᵥ Pi.single j0 1 = v.ofLp := by
    ext i
    simp only [V, j0, Matrix.mulVec_single_one]
    exact congrArg (fun u : EuclideanSpace ℝ (Fin p) ↦ u.ofLp i) hbi0
  have hSV_not_inj : ¬ Function.Injective (S * V).mulVec := fun hinj ↦ by
    have heq := hinj (show (S * V) *ᵥ Pi.single j0 (1 : ℝ) = (S * V) *ᵥ 0 by
      rw [Matrix.mulVec_zero, ← Matrix.mulVec_mulVec, hVj0, hSv])
    simpa using congrFun heq j0
  have hVTv : ‖Vᵀ.toEuclideanLin v‖ = 1 := by
    have hcoord : ∀ j : Fin k, (Vᵀ.toEuclideanLin v) j = if j = j0 then 1 else 0 := fun j ↦ by
      have hi := orthonormal_iff_ite.mp b.orthonormal (Fin.castLE hkp j) i0
      have heq : (Fin.castLE hkp j = i0) ↔ (j = j0) := by
        simp [Fin.ext_iff, i0, j0]
      rw [hbi0] at hi
      simp only [PiLp.inner_apply, heq] at hi
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, V, Matrix.of_apply, RCLike.inner_apply, conj_trivial,
        mul_comm] using hi
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [hcoord]
    simp [j0]
  refine ⟨V, v, hV_inj,
    isOrthonormalFactorization_iff_transpose.mpr ⟨(Matrix.mul_one V).symm, hVTV⟩,
    hv_norm, hSv, hSV_not_inj, fun U_S ↦ ?_⟩
  have hdiff : |‖U_Sᵀ.toEuclideanLin (S.toEuclideanLin v)‖ - ‖Vᵀ.toEuclideanLin v‖| = 1 := by
    rw [hSv_lin, map_zero, norm_zero, hVTv, zero_sub, abs_neg, abs_one]
  exact ⟨by linarith, hdiff⟩

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_single_col {m t : ℕ} (c0 : Fin t) (u : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin t) ℝ) (hA : ∀ r c, A r c = if c = c0 then u r else 0) :
    ‖A‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single c0 (fun c _ hc ↦ by simp [hA r c, hc])
    (fun h ↦ absurd (Finset.mem_univ c0) h)]
  simp [hA r c0]

open scoped Matrix.Norms.Frobenius in
/-- Matrix-query counterpart of `not_uniform_all_V_orthonormalize_sketch_of_lt` for $1 \le t$ and
$J \in \mathbb{R}^{p \times t}$ with $\|J\|_F = 1$ and $S J = 0$. -/
theorem not_uniform_all_V_orthonormalize_sketch_matrix_of_lt {p k s t : ℕ} (hk1 : 1 ≤ k)
    (hkp : k ≤ p) (hsp : s < p) (ht : 1 ≤ t) {ε : ℝ} (hε : ε < 1)
    (S : Matrix (Fin s) (Fin p) ℝ) :
    ∃ (V : Matrix (Fin p) (Fin k) ℝ) (J : Matrix (Fin p) (Fin t) ℝ),
      Function.Injective V.mulVec ∧ IsOrthonormalFactorization V V 1 ∧
        ‖J‖ = 1 ∧ S * J = 0 ∧ ¬ Function.Injective (S * V).mulVec ∧
        ∀ U_S : Matrix (Fin s) (Fin k) ℝ,
          ε * ‖J‖ ^ 2 < |‖U_Sᵀ * (S * J)‖ ^ 2 - ‖Vᵀ * J‖ ^ 2| ∧
            |‖U_Sᵀ * (S * J)‖ ^ 2 - ‖Vᵀ * J‖ ^ 2| = 1 := by
  obtain ⟨V, v, hV_inj, hVF, hv_norm, hSv, hSV_not_inj, hv_err⟩ :=
    not_uniform_all_V_orthonormalize_sketch_of_lt hk1 hkp hsp hε S
  let c0 : Fin t := ⟨0, ht⟩
  let J : Matrix (Fin p) (Fin t) ℝ := Matrix.of fun i c ↦ if c = c0 then v i else 0
  have hJ_norm : ‖J‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [frobenius_norm_sq_single_col c0 v J (fun _ _ ↦ rfl), hv_norm])
  have hSJ : S * J = 0 := by
    ext r c
    rw [Matrix.mul_apply, Matrix.zero_apply]
    by_cases hc : c = c0
    · subst hc
      simpa only [J, Matrix.of_apply, ↓reduceIte, Matrix.mulVec, dotProduct, Pi.zero_apply] using
        congrFun hSv r
    · simp [J, hc]
  have h0 : (0 : Matrix (Fin s) (Fin k) ℝ)ᵀ.toEuclideanLin (S.toEuclideanLin v) = 0 := by
    simp [Matrix.toEuclideanLin]
  have hVTv_one : ‖Vᵀ.toEuclideanLin v‖ = 1 := by
    have h := (hv_err 0).2
    rwa [h0, norm_zero, zero_sub, abs_neg, abs_of_nonneg (norm_nonneg _)] at h
  have hVTJ_sq : ‖Vᵀ * J‖ ^ 2 = 1 := by
    have hcol : ∀ r c, (Vᵀ * J) r c = if c = c0 then (Vᵀ.toEuclideanLin v) r else 0 := fun r c ↦ by
      by_cases hc : c = c0
      · subst hc
        simp [J, Matrix.mul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct]
      · simp [J, Matrix.mul_apply, hc]
    rw [frobenius_norm_sq_single_col c0 (Vᵀ.toEuclideanLin v) (Vᵀ * J) hcol, hVTv_one, one_pow]
  refine ⟨V, J, hV_inj, hVF, hJ_norm, hSJ, hSV_not_inj, fun U_S ↦ ?_⟩
  have hdiff : |‖U_Sᵀ * (S * J)‖ ^ 2 - ‖Vᵀ * J‖ ^ 2| = 1 := by
    rw [hSJ, Matrix.mul_zero, norm_zero, zero_pow two_ne_zero, hVTJ_sq]
    norm_num
  rw [hJ_norm, one_pow, mul_one]
  exact ⟨by linarith, hdiff⟩

/-- When $1 \le k \le p$, $s < p$, and $\varepsilon < 1$, the inside-event uniform-over-$(V, v)$
sketched orthonormalization event has `Matrix.srftMeasure (Fin p) s` probability $0$. -/
theorem probReal_realSRFT_uniform_all_V_orthonormalize_sketch_eq_zero {p k s : ℕ} (hk1 : 1 ≤ k)
    (hkp : k ≤ p) (hsp : s < p) {ε : ℝ} (hε : ε < 1) :
    (Matrix.srftMeasure (Fin p) s).real
      {ω | ∀ (V U : Matrix (Fin p) (Fin k) ℝ) (R : Matrix (Fin k) (Fin k) ℝ),
        Function.Injective V.mulVec → IsOrthonormalFactorization V U R →
          ∃ (U_S : Matrix (Fin s) (Fin k) ℝ) (R_S : Matrix (Fin k) (Fin k) ℝ),
            IsOrthonormalFactorization (Matrix.realSRFT p s ω * V) U_S R_S ∧
              ∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 →
                |‖U_Sᵀ.toEuclideanLin ((Matrix.realSRFT p s ω).toEuclideanLin v)‖ -
                  ‖Uᵀ.toEuclideanLin v‖| ≤ ε} = 0 := by
  refine (congrArg (Matrix.srftMeasure (Fin p) s).real
    (Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_)).trans measureReal_empty
  obtain ⟨V, v, hV_inj, hVF, hv_norm, -, -, hv_err⟩ :=
    not_uniform_all_V_orthonormalize_sketch_of_lt hk1 hkp hsp hε (Matrix.realSRFT p s ω)
  obtain ⟨U_S, -, -, hall⟩ := hω V V 1 hV_inj hVF
  linarith [hall v hv_norm, (hv_err U_S).1]

/-- Even for fixed full-column-rank $U = e_0 \in \mathbb{R}^{9 \times 1}$ ($p = 9$, $s = k = 1$),
for every draw $\omega$, `Matrix.realSRFT 9 1 ω * U` has full column rank and for every
$(U_S, R_S)$ with `IsOrthonormalFactorization (Matrix.realSRFT 9 1 ω * U) U_S R_S` and
$\varepsilon < 1 / 2$, some unit $v \in \mathbb{R}^9$ has error $\ge 2 > \varepsilon$. -/
theorem not_uniform_all_v_fixed_V_realSRFT {ε : ℝ} (hε : ε < 1 / 2)
    (ω : (Fin 1 → Fin 9) × (Fin 9 → Bool)) :
    let U : Matrix (Fin 9) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    Function.Injective (Matrix.realSRFT 9 1 ω * U).mulVec ∧
      ∀ (U_S R_S : Matrix (Fin 1) (Fin 1) ℝ),
        IsOrthonormalFactorization (Matrix.realSRFT 9 1 ω * U) U_S R_S →
          ∃ v : EuclideanSpace ℝ (Fin 9), ‖v‖ = 1 ∧
            2 ≤ |‖U_Sᵀ.toEuclideanLin ((Matrix.realSRFT 9 1 ω).toEuclideanLin v)‖ -
              ‖Uᵀ.toEuclideanLin v‖| ∧
            ε < |‖U_Sᵀ.toEuclideanLin ((Matrix.realSRFT 9 1 ω).toEuclideanLin v)‖ -
              ‖Uᵀ.toEuclideanLin v‖| := by
  intro U
  let S : Matrix (Fin 1) (Fin 9) ℝ := Matrix.realSRFT 9 1 ω
  have hsqrt9 : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hS_def : S = Matrix.uniformRowSketch ω.1 * Matrix.hartleyMatrix 9 *
      Matrix.rademacherDiag ω.2 := by
    dsimp only [S]
    rw [Matrix.realSRFT_def, Matrix.srftFromUnitary_def]
  have hSU00 : (S * U) 0 0 = if ω.2 0 then 1 else -1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun b _ hb ↦ by simp [U, hb])
      (fun h ↦ absurd (Finset.mem_univ _) h), hS_def, Matrix.mul_apply,
      Finset.sum_eq_single 0 (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Matrix.mul_apply]
    simp [U, Matrix.uniformRowSketch_apply, hsqrt9]
  have hSU_inj : Function.Injective (S * U).mulVec := fun x y hxy ↦ by
    ext j
    rw [Subsingleton.elim j 0]
    have h0 := congrFun hxy 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, hSU00] at h0
    rcases Bool.dichotomy (ω.2 0) with h | h
    · simp [h] at h0
      linarith
    · simp [h] at h0
      linarith
  refine ⟨hSU_inj, fun U_S R_S hFS ↦ ?_⟩
  obtain ⟨-, hUS⟩ := isOrthonormalFactorization_iff_transpose.mp hFS
  have hSST : S * Sᵀ = (9 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    let Q : Matrix (Fin 9) (Fin 9) ℝ := Matrix.hartleyMatrix 9 * Matrix.rademacherDiag ω.2
    have hH9 : (Matrix.hartleyMatrix 9)ᴴ * Matrix.hartleyMatrix 9 = 1 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul_hartleyMatrix 9]
    have hQQT : Q * Qᵀ = 1 := mul_eq_one_comm.mp (by
      simpa only [Q, Matrix.conjTranspose_eq_transpose_of_trivial] using
        conjTranspose_mul_rademacher hH9 ω.2)
    have hrow : Matrix.uniformRowSketch (𝕜 := ℝ) ω.1 * (Matrix.uniformRowSketch ω.1)ᵀ =
        (9 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext a b
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0, Matrix.mul_apply]
      simp only [Matrix.transpose_apply, Matrix.uniformRowSketch_apply, Fintype.card_fin,
        Nat.cast_ofNat, Nat.cast_one, div_one, hsqrt9, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      norm_num
    have hS_factor : S * Sᵀ = Matrix.uniformRowSketch ω.1 * (Q * Qᵀ) *
        (Matrix.uniformRowSketch ω.1)ᵀ := by
      rw [hS_def]
      simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hS_factor, hQQT, Matrix.mul_one, hrow]
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let B : Matrix (Fin 9) (Fin 1) ℝ := (3 : ℝ)⁻¹ • (Sᵀ * U_S)
  have hmul : U_Sᵀ * S * B = (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hB_eq : U_Sᵀ * S * B = (3 : ℝ)⁻¹ • (U_Sᵀ * (S * Sᵀ) * U_S) := by
      simp only [B, Matrix.mul_smul, Matrix.mul_assoc]
    rw [hB_eq, hSST, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUS, smul_smul]
    norm_num
  have hBTB : Bᴴ * B = 1 := by
    have hB_tr : Bᵀ * B = (3 : ℝ)⁻¹ • (U_Sᵀ * S * B) := by
      simp only [B, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.smul_mul, Matrix.mul_assoc]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hB_tr, hmul, smul_smul]
    norm_num
  let v : EuclideanSpace ℝ (Fin 9) := B.toEuclideanLin e0
  have hv_norm : ‖v‖ = 1 := norm_toEuclideanLin_single_zero hBTB
  have hUS_Sv : ‖U_Sᵀ.toEuclideanLin (S.toEuclideanLin v)‖ = 3 := by
    have hlin : U_Sᵀ.toEuclideanLin (S.toEuclideanLin v) = (3 : ℝ) • e0 := by
      apply WithLp.ofLp_injective 2
      have hofLp : (U_Sᵀ.toEuclideanLin (S.toEuclideanLin v)).ofLp =
          (U_Sᵀ * S * B) *ᵥ e0.ofLp := by
        simp [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
          Matrix.mul_assoc]
      rw [hofLp, hmul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [hlin, norm_smul, Real.norm_of_nonneg (by norm_num), show ‖e0‖ = 1 by simp [e0], mul_one]
  have hUTv_le : ‖Uᵀ.toEuclideanLin v‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by
    have h0 : (Uᵀ.toEuclideanLin v) 0 = v 0 := by
      simp [U, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, h0]
    have hle := Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖v i‖) (Finset.mem_univ (0 : Fin 9))
    rwa [← EuclideanSpace.norm_sq_eq, hv_norm] at hle)
  have hge2 : 2 ≤ |‖U_Sᵀ.toEuclideanLin (S.toEuclideanLin v)‖ - ‖Uᵀ.toEuclideanLin v‖| :=
    (by linarith : 2 ≤ ‖U_Sᵀ.toEuclideanLin (S.toEuclideanLin v)‖ - ‖Uᵀ.toEuclideanLin v‖).trans
      (le_abs_self _)
  exact ⟨v, hv_norm, hge2, lt_of_lt_of_le (by linarith) hge2⟩

/-! ### 6. Additive $\pm \varepsilon \|J_x\|_F^2$ Error vs. Literal Multiplicative Score Factor -/

open scoped Matrix.Norms.Frobenius in
/-- For $p = 2$, $k = t = 1$, $U = 2^{-1/2} (1, 1)^\top$, $J_x = U^\top$ (so
`lowRankUncertaintyScore Jx U = 0`), and *every* odd sketch size $s = 2 r + 1$, the event that
`sketchedLanczosScore` satisfies a literal multiplicative bound
$|\mathrm{SLU}(x) - \mathrm{score}(x)| \le \varepsilon \cdot \mathrm{score}(x)$ has `srftMeasure`
probability $0$ — confirming that `"up to a factor 1 ± ε"` in `sections/03method.tex:117` refers to
the additive $\pm \varepsilon \|J_x\|_F^2$ formula $(1 \pm \varepsilon)\|J_x\|_F^2 - \|U^\top
J_x^\top\|_F^2$ proved in Lemma A.1 eq. `(13)`. -/
theorem probReal_sketchedLanczosScore_mul_rel_err_eq_zero_of_odd (r : ℕ) (ε : ℝ) :
    let s : ℕ := 2 * r + 1
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (Real.sqrt 2)⁻¹
    let Jx : Matrix (Fin 1) (Fin 2) ℝ := Uᵀ
    Uᵀ * U = 1 ∧ ‖Jx‖ = 1 ∧ lowRankUncertaintyScore Jx U = 0 ∧
      (Matrix.srftMeasure (Fin 2) s).real
        {ω | ∃ U_S R_S, IsOrthonormalFactorization (Matrix.realSRFT 2 s ω * U) U_S R_S ∧
          |sketchedLanczosScore Jx (Matrix.realSRFT 2 s ω) U_S -
            lowRankUncertaintyScore Jx U| ≤ ε * lowRankUncertaintyScore Jx U} = 0 := by
  intro s U Jx
  have hUTU : Uᵀ * U = 1 := by
    ext a b
    fin_cases a
    fin_cases b
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [U, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hJx_sq : ‖Jx‖ ^ 2 = 1 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [Jx, U, Matrix.transpose_apply, Matrix.of_apply, Real.norm_eq_abs, Real.rpow_two,
      sq_abs, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hJx_norm : ‖Jx‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hJx_sq, one_pow])
  have hLow0 : lowRankUncertaintyScore Jx U = 0 := by
    rw [lowRankUncertaintyScore_eq_frobenius_sub, hJx_sq]
    dsimp [Jx]
    rw [hUTU]
    have hone : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ^ 2 = 1 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
      simp
    rw [hone, sub_self]
  refine ⟨hUTU, hJx_norm, hLow0, ?_⟩
  suffices hempty : {ω |
      ∃ U_S R_S, IsOrthonormalFactorization (Matrix.realSRFT 2 s ω * U) U_S R_S ∧
        |sketchedLanczosScore Jx (Matrix.realSRFT 2 s ω) U_S -
          lowRankUncertaintyScore Jx U| ≤ ε * lowRankUncertaintyScore Jx U} = ∅ by
    rw [hempty, measureReal_empty]
  refine Set.eq_empty_of_forall_notMem fun ω hmem ↦ ?_
  obtain ⟨U_S, R_S, hFS, hle⟩ := hmem
  obtain ⟨hSU_eq, hUS_orth⟩ := isOrthonormalFactorization_iff_transpose.mp hFS
  rw [hLow0, mul_zero, sub_zero] at hle
  have hSLU_zero : sketchedLanczosScore Jx (Matrix.realSRFT 2 s ω) U_S = 0 :=
    abs_nonpos_iff.mp hle
  rw [sketchedLanczosScore_def, hJx_sq] at hSLU_zero
  have hJxT : Jxᵀ = U := Matrix.transpose_transpose U
  rw [hJxT, hSU_eq, ← Matrix.mul_assoc, hUS_orth, Matrix.one_mul] at hSLU_zero
  have hRS_sq : ‖R_S‖ ^ 2 = (R_S 0 0) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp
  have hSU_gram : ((Matrix.realSRFT 2 s ω * U)ᵀ * (Matrix.realSRFT 2 s ω * U)) 0 0 =
      (R_S 0 0) ^ 2 := by
    rw [hSU_eq, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_Sᵀ, hUS_orth,
      Matrix.one_mul, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, sq]
  let w : Matrix (Fin 2) (Fin 1) ℝ := Matrix.hartleyMatrix 2 * Matrix.rademacherDiag ω.2 * U
  have hw_sq_01 : ∀ i : Fin 2, (w i 0) ^ 2 = 0 ∨ (w i 0) ^ 2 = 1 := fun i ↦ by
    have hH00 : Matrix.hartleyMatrix 2 0 0 = (Real.sqrt 2)⁻¹ := by
      rw [Matrix.hartleyMatrix_apply]
      simp
    have hH01 : Matrix.hartleyMatrix 2 0 1 = (Real.sqrt 2)⁻¹ := by
      rw [Matrix.hartleyMatrix_apply]
      simp
    have hH10 : Matrix.hartleyMatrix 2 1 0 = (Real.sqrt 2)⁻¹ := by
      rw [Matrix.hartleyMatrix_apply]
      simp
    have hH11 : Matrix.hartleyMatrix 2 1 1 = -(Real.sqrt 2)⁻¹ := by
      rw [Matrix.hartleyMatrix_apply]
      simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
      have harg : 2 * Real.pi * 1 * 1 / 2 = Real.pi := by ring
      rw [harg, Real.cos_pi, Real.sin_pi]
      ring
    let rVec : Matrix (Fin 2) (Fin 1) ℝ := Matrix.rademacherDiag ω.2 * U
    have hr0 : rVec 0 0 = (if ω.2 0 then (1 : ℝ) else -1) * (Real.sqrt 2)⁻¹ := by
      dsimp only [rVec]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp [U, Matrix.rademacherDiag_apply]
    have hr1 : rVec 1 0 = (if ω.2 1 then (1 : ℝ) else -1) * (Real.sqrt 2)⁻¹ := by
      dsimp only [rVec]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp [U, Matrix.rademacherDiag_apply]
    have hinv2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hpair (x : ℝ) : (Real.sqrt 2)⁻¹ * (x * (Real.sqrt 2)⁻¹) = (1 / 2 : ℝ) * x := by
      linear_combination x * hinv2
    have hpair_neg (x : ℝ) : -(Real.sqrt 2)⁻¹ * (x * (Real.sqrt 2)⁻¹) = -(1 / 2 : ℝ) * x := by
      linear_combination -x * hinv2
    have hw_eq : w = Matrix.hartleyMatrix 2 * rVec := Matrix.mul_assoc _ _ _
    fin_cases i
    · change (w 0 0) ^ 2 = 0 ∨ (w 0 0) ^ 2 = 1
      rw [hw_eq, Matrix.mul_apply, Fin.sum_univ_two, hH00, hH01, hr0, hr1, hpair, hpair]
      rcases Bool.dichotomy (ω.2 0) with h0 | h0
      · rcases Bool.dichotomy (ω.2 1) with h1 | h1
        · rw [h0, h1]
          norm_num
        · rw [h0, h1]
          norm_num
      · rcases Bool.dichotomy (ω.2 1) with h1 | h1
        · rw [h0, h1]
          norm_num
        · rw [h0, h1]
          norm_num
    · change (w 1 0) ^ 2 = 0 ∨ (w 1 0) ^ 2 = 1
      rw [hw_eq, Matrix.mul_apply, Fin.sum_univ_two, hH10, hH11, hr0, hr1, hpair, hpair_neg]
      rcases Bool.dichotomy (ω.2 0) with h0 | h0
      · rcases Bool.dichotomy (ω.2 1) with h1 | h1
        · rw [h0, h1]
          norm_num
        · rw [h0, h1]
          norm_num
      · rcases Bool.dichotomy (ω.2 1) with h1 | h1
        · rw [h0, h1]
          norm_num
        · rw [h0, h1]
          norm_num
  have hs_pos : (0 : ℝ) < s := by
    dsimp [s]
    positivity
  let m : ℕ := ∑ t : Fin s, if w (ω.1 t) 0 = 0 then 0 else 1
  have hgram_eq : ((Matrix.realSRFT 2 s ω * U)ᵀ * (Matrix.realSRFT 2 s ω * U)) 0 0 =
      (2 * (m : ℝ)) / (s : ℝ) := by
    have hSU_w : Matrix.realSRFT 2 s ω * U = Matrix.uniformRowSketch ω.1 * w := by
      dsimp [w]
      rw [Matrix.realSRFT_def, Matrix.srftFromUnitary_def]
      simp only [Matrix.mul_assoc]
    rw [hSU_w, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.conjTranspose_uniformRowSketch_mul_self]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, conj_trivial, smul_eq_mul]
    have hterm (t : Fin s) : (2 / (s : ℝ)) * (w (ω.1 t) 0 * w (ω.1 t) 0) =
        (2 / (s : ℝ)) * ((if w (ω.1 t) 0 = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) := by
      congr 1
      rw [← sq]
      rcases hw_sq_01 (ω.1 t) with h0 | h1
      · have hw0 : w (ω.1 t) 0 = 0 := sq_eq_zero_iff.mp h0
        simp [hw0]
      · have hw_ne : w (ω.1 t) 0 ≠ 0 := fun hz ↦ by
          rw [hz, zero_pow two_ne_zero] at h1
          norm_num at h1
        simp [hw_ne, h1]
    simp_rw [hterm, ← Finset.mul_sum, ← Nat.cast_sum]
    dsimp [m]
    ring
  have h1_eq : (2 * (m : ℝ)) / (s : ℝ) = 1 := by
    linarith [hSLU_zero, hRS_sq, hSU_gram, hgram_eq]
  have hmul_nat : (2 * m : ℕ) = s := by
    have hreal : (2 : ℝ) * (m : ℝ) = (s : ℝ) := by
      have h := (div_eq_iff hs_pos.ne').mp h1_eq
      linarith
    exact_mod_cast hreal
  dsimp [s] at hmul_nat
  omega

end Papers.arxiv_2409_15008
