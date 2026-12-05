module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Lutz Kämmerer,
   Kateryna Pozharska, Martin Schäfer, Tino Ullrich, "Exact discretization, tight
   frames and recovery via D-optimal designs", arXiv:2412.02489 (v1),
   https://arxiv.org/abs/2412.02489, DOI: https://doi.org/10.5802/smai-jcm.136.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.EqualNormFrame
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2412_02489.AuxiliaryTools
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Equal-Norm Tight Frames with Respect to a Probability Measure

This module formalizes Section 3.1 ("Equal norm tight frames with respect to a probability
measure") of Bartel, Kämmerer, Pozharska, Schäfer, and Ullrich
(`arXiv:2412.02489v1`), covering matrix whitening of discrete Gramians, positive definiteness of
complex $D$-optimal Gramians, a self-contained proof under standard Lean axioms of the global
`√n` norm bound (`[KPUU24, Prop. 9]`), $D$-optimal equal-norm Parseval frames with respect to a
discrete probability measure (unfiltered and positive-weight filtered), finite-domain adaptations,
the discrete sup-norm Nikolskii/Christoffel inequality, and coefficient-space invariance under
`A^{-1/2}` whitening.

## Main declarations

* `Papers.arxiv_2412_02489.rankOneHermitian_mulVec`,
  `Papers.arxiv_2412_02489.det_one_add_smul_rankOneHermitian`,
  `Papers.arxiv_2412_02489.discreteGramian_whitened_eq_one`,
  `Papers.arxiv_2412_02489.sum_mul_norm_inner_whitened_sq`.
* `Papers.arxiv_2412_02489.exists_posDef_discreteGramian_of_linearIndependent`,
  `Papers.arxiv_2412_02489.exists_posDef_isMaxOn_det_discreteGramian`,
  `Papers.arxiv_2412_02489.norm_whitened_le_sqrt_of_isMaxOn_det`.
* `Papers.arxiv_2412_02489.exists_dOptimal_equalNorm_parseval_frame`,
  `Papers.arxiv_2412_02489.exists_pos_dOptimal_equalNorm_parseval_frame`,
  `Papers.arxiv_2412_02489.isEqualNormParseval_sqrt_smul_of_const_weights`,
  `Papers.arxiv_2412_02489.exists_dOptimal_equalNorm_parseval_frame_of_finite`.
* `Papers.arxiv_2412_02489.sup_le_sqrt_dim_mul_l2_of_whitened_frame`,
  `Papers.arxiv_2412_02489.exists_discrete_sup_le_sqrt_dim_mul_l2`.
* `Papers.arxiv_2412_02489.whitenedContinuousMap`,
  `Papers.arxiv_2412_02489.span_whitenedContinuousMap_eq`,
  `Papers.arxiv_2412_02489.span_whitened_ofLp_eq`,
  `Papers.arxiv_2412_02489.range_analysisMap_whitened_eq`,
  `Papers.arxiv_2412_02489.range_inner_whitened_eq`,
  `Papers.arxiv_2412_02489.exists_rowNormalized_range_analysisMap_ne`.

## Source correspondence

* Section 3.1:
  * Equation (3.8) and Remark 3.7:
    `Papers.arxiv_2412_02489.sup_le_sqrt_dim_mul_l2_of_whitened_frame`,
    `Papers.arxiv_2412_02489.exists_discrete_sup_le_sqrt_dim_mul_l2`.
  * Equation (3.9):
    `Papers.arxiv_2412_02489.exists_posDef_isMaxOn_det_discreteGramian`,
    `Papers.arxiv_2412_02489.exists_posDef_discreteGramian_of_linearIndependent`.
  * Cited `[KPUU24, Prop. 9]` ($\varepsilon = 0$ case):
    `Papers.arxiv_2412_02489.det_one_add_smul_rankOneHermitian`,
    `Papers.arxiv_2412_02489.norm_whitened_le_sqrt_of_isMaxOn_det`.
  * Theorem 3.5:
    `Papers.arxiv_2412_02489.discreteGramian_whitened_eq_one`,
    `Papers.arxiv_2412_02489.sum_mul_norm_inner_whitened_sq`,
    `Papers.arxiv_2412_02489.exists_dOptimal_equalNorm_parseval_frame`.
  * Algorithm 3:
    `Papers.arxiv_2412_02489.exists_pos_dOptimal_equalNorm_parseval_frame`,
    `Papers.arxiv_2412_02489.isEqualNormParseval_sqrt_smul_of_const_weights`.
  * Remark 3.6 (finite domain $\Omega$):
    `Papers.arxiv_2412_02489.exists_dOptimal_equalNorm_parseval_frame_of_finite`.
  * Remark 3.8:
    `Papers.arxiv_2412_02489.whitenedContinuousMap`,
    `Papers.arxiv_2412_02489.span_whitenedContinuousMap_eq`,
    `Papers.arxiv_2412_02489.span_whitened_ofLp_eq`,
    `Papers.arxiv_2412_02489.range_analysisMap_whitened_eq`,
    `Papers.arxiv_2412_02489.range_inner_whitened_eq`,
    `Papers.arxiv_2412_02489.exists_rowNormalized_range_analysisMap_ne`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2412_02489

/-! ### Rank-one outer-product congruence, determinant identity, and Gramian whitening -/

section WhiteningAndDeterminant

/-- Congruence transformation of `rankOneHermitian` under matrix-vector multiplication:
`rankOneHermitian (B *ᵥ v) = B * rankOneHermitian v * Bᴴ`. -/
theorem rankOneHermitian_mulVec {ι κ : Type*} [Fintype κ] (B : Matrix ι κ ℂ) (v : κ → ℂ) :
    rankOneHermitian (B *ᵥ v) = B * rankOneHermitian v * Bᴴ := by
  ext i j
  simp only [rankOneHermitian_apply, mulVec, dotProduct, star_sum, star_mul',
    Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Matrix determinant formula for a rank-one Hermitian perturbation of the identity:
`(1 + s • rankOneHermitian v).det = 1 + s * ∑ k, (‖v k‖ ^ 2 : ℂ)`. -/
theorem det_one_add_smul_rankOneHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℂ) (v : ι → ℂ) :
    (1 + s • rankOneHermitian v).det = 1 + s * ∑ k : ι, (‖v k‖ ^ 2 : ℂ) := by
  have hsmul : s • rankOneHermitian v =
      Matrix.replicateCol Unit (s • v) * Matrix.replicateRow Unit (star v) := by
    ext i j; simp [rankOneHermitian_apply, Matrix.mul_apply, mul_assoc]
  rw [hsmul, Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [mul_left_comm, Complex.star_def, mul_comm (starRingEnd ℂ (v k)), Complex.mul_conj']

private lemma posDef_cfcSqrt_props {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    (CFC.sqrt A).IsHermitian ∧ ((CFC.sqrt A)⁻¹).IsHermitian ∧ CFC.sqrt A * CFC.sqrt A = A ∧
      CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 ∧ (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 ∧
      (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ = 1 := by
  have hR_herm : (CFC.sqrt A).IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hRinv_herm : ((CFC.sqrt A)⁻¹).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hR_herm.eq]
  have hR_sq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hdet : IsUnit (CFC.sqrt A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  have hmul_inv : CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hinv_mul : (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 := Matrix.nonsing_inv_mul _ hdet
  have hconj : (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ = 1 := by
    nth_rewrite 2 [← hR_sq]
    rw [show (CFC.sqrt A)⁻¹ * (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A)⁻¹ =
      ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * (CFC.sqrt A * (CFC.sqrt A)⁻¹) by simp [Matrix.mul_assoc],
      hinv_mul, hmul_inv, Matrix.mul_one]
  exact ⟨hR_herm, hRinv_herm, hR_sq, hmul_inv, hinv_mul, hconj⟩

/-- Whitening a positive definite discrete Gramian `A = discreteGramian ψ w x` by `(CFC.sqrt A)⁻¹`
yields the identity discrete Gramian. -/
theorem discreteGramian_whitened_eq_one {Ω ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (ψ : ι → Ω → ℂ) (w : σ → ℝ) (x : σ → Ω) (hA : (discreteGramian ψ w x).PosDef) :
    let A := discreteGramian ψ w x
    discreteGramian (fun k y ↦ ((CFC.sqrt A)⁻¹ *ᵥ fun l ↦ ψ l y) k) w x = 1 := by
  intro A; obtain ⟨_, hRinv_herm, _, _, _, hconj⟩ := posDef_cfcSqrt_props hA
  rw [discreteGramian_def]
  have hterm : ∀ i : σ,
      (w i : ℂ) • rankOneHermitian (fun k ↦ ((CFC.sqrt A)⁻¹ *ᵥ fun l ↦ ψ l (x i)) k) =
        (CFC.sqrt A)⁻¹ * ((w i : ℂ) • rankOneHermitian (fun l ↦ ψ l (x i))) * (CFC.sqrt A)⁻¹ :=
    fun i ↦ by
      change (w i : ℂ) • rankOneHermitian ((CFC.sqrt A)⁻¹ *ᵥ fun l ↦ ψ l (x i)) = _
      rw [rankOneHermitian_mulVec, hRinv_herm.eq, Matrix.mul_smul, Matrix.smul_mul]
  simp_rw [hterm]; rw [← Finset.sum_mul, ← Finset.mul_sum, ← discreteGramian_def]; exact hconj

/-- **Discrete Parseval identity for whitened Gramians**: whenever `A = discreteGramian ψ w x` is
positive definite, `ψ_w y = WithLp.toLp 2 ((CFC.sqrt A)⁻¹ *ᵥ fun k ↦ ψ k y)` satisfies
`∑ i, w i * ‖⟪a, ψ_w (x i)⟫_ℂ‖ ^ 2 = ‖a‖ ^ 2` for every `a : EuclideanSpace ℂ ι`. -/
theorem sum_mul_norm_inner_whitened_sq {Ω ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
    (ψ : ι → Ω → ℂ) (w : σ → ℝ) (x : σ → Ω)
    (hA : (discreteGramian ψ w x).PosDef) (a : EuclideanSpace ℂ ι) :
    let A := discreteGramian ψ w x
    let ψ_w : Ω → EuclideanSpace ℂ ι := fun y ↦ WithLp.toLp 2 ((CFC.sqrt A)⁻¹ *ᵥ fun k ↦ ψ k y)
    ∑ i : σ, w i * ‖⟪a, ψ_w (x i)⟫_ℂ‖ ^ 2 = ‖a‖ ^ 2 := by
  intro A ψ_w
  let ψ_fn : ι → Ω → ℂ := fun k y ↦ ((CFC.sqrt A)⁻¹ *ᵥ fun l ↦ ψ l y) k
  have hquad := star_dotProduct_discreteGramian_mulVec ψ_fn w x a.ofLp
  rw [discreteGramian_whitened_eq_one ψ w x hA, one_mulVec] at hquad
  have hlhs : (star a.ofLp ⬝ᵥ a.ofLp).re = ‖a‖ ^ 2 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct a a, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hrhs : (∑ i : σ, (w i : ℂ) * (‖∑ k : ι, star (a.ofLp k) * ψ_fn k (x i)‖ ^ 2 : ℂ)).re =
      ∑ i : σ, w i * ‖⟪a, ψ_w (x i)⟫_ℂ‖ ^ 2 := by
    simp_rw [show ∀ i : σ, ∑ k : ι, star (a.ofLp k) * ψ_fn k (x i) = ⟪a, ψ_w (x i)⟫_ℂ from
      fun i ↦ by rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl]
    norm_cast
  have hre := congrArg Complex.re hquad; rwa [hlhs, hrhs, eq_comm] at hre

end WhiteningAndDeterminant

/-! ### Existence and positive definiteness of $D$-optimal Gramians -/

section DOptimalGramian

private lemma isHermitian_det_eq_ofReal_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A.det = ((∏ i : ι, hA.eigenvalues i : ℝ) : ℂ) := by
  rw [hA.det_eq_prod_eigenvalues]; push_cast; rfl

private lemma posDef_det_re_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) : 0 < A.det.re := by
  rw [isHermitian_det_eq_ofReal_prod hA.1, Complex.ofReal_re]
  exact Finset.prod_pos fun i _ ↦ hA.eigenvalues_pos i

private lemma posDef_of_posSemidef_of_det_re_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (hdet : 0 < A.det.re) : A.PosDef := by
  rw [isHermitian_det_eq_ofReal_prod hA.1, Complex.ofReal_re] at hdet
  rw [hA.1.posDef_iff_eigenvalues_pos]
  exact fun i ↦ lt_of_le_of_ne (hA.eigenvalues_nonneg i) fun hzero ↦ by
    linarith [Finset.prod_eq_zero (Finset.mem_univ i) hzero.symm]

/-- **Existence of a strictly positive definite uniform discrete Gramian**: for `0 < n` and any
`ℂ`-linearly independent family `ψ : Fin n → Ω → ℂ`, there exist `n` sample points
`y : Fin n → Ω` whose uniform discrete Gramian belongs to `convexHull ℝ (gramianRange ψ)` and is
strictly positive definite. -/
theorem exists_posDef_discreteGramian_of_linearIndependent {Ω : Type*} {n : ℕ} (hn : 0 < n)
    {ψ : Fin n → Ω → ℂ} (hψ : LinearIndependent ℂ ψ) :
    ∃ y : Fin n → Ω,
      discreteGramian ψ (fun _ : Fin n ↦ (1 : ℝ) / n) y ∈ convexHull ℝ (gramianRange ψ) ∧
      (discreteGramian ψ (fun _ : Fin n ↦ (1 : ℝ) / n) y).PosDef := by
  classical
  let eval : Ω → (Fin n → ℂ) := fun z k ↦ ψ k z
  obtain ⟨κ, y₀, _, hsp, hli⟩ := exists_linearIndependent' (K := ℂ) eval
  rw [(span_eval_eq_top_iff_linearIndependent ψ).mpr hψ] at hsp
  have : Finite κ := hli.finite
  cases nonempty_fintype κ
  let B : Module.Basis κ ℂ (Fin n → ℂ) := Module.Basis.mk hli hsp.ge
  have hcard : Fintype.card κ = Fintype.card (Fin n) := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_pi, Fintype.card_fin]
  let e : Fin n ≃ κ := (Fintype.equivOfCardEq hcard).symm
  let y : Fin n → Ω := y₀ ∘ e
  have hrange_eq : Set.range (eval ∘ y) = Set.range (eval ∘ y₀) := by
    ext v; simp only [Set.mem_range, Function.comp_apply, y]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨e j, hj⟩, fun ⟨k, hk⟩ ↦ ⟨e.symm k, by simpa using hk⟩⟩
  have hspan_y : Submodule.span ℂ (Set.range (eval ∘ y)) = ⊤ := hrange_eq ▸ hsp
  let w : Fin n → ℝ := fun _ ↦ (1 : ℝ) / n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hw_pos : ∀ j : Fin n, 0 < w j := fun _ ↦ by positivity
  have hw_sum : ∑ j : Fin n, w j = 1 := by simp [w, div_eq_inv_mul, hn_pos.ne']
  refine ⟨y, ?_, Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_discreteGramian ψ w y)
    fun a ha ↦ ?_⟩
  · rw [discreteGramian_def]
    simpa only [Complex.coe_smul] using
      (convex_convexHull ℝ (gramianRange ψ)).sum_mem (fun j _ ↦ (hw_pos j).le) hw_sum
        fun j _ ↦ subset_convexHull ℝ (gramianRange ψ) ⟨y j, rfl⟩
  · rw [star_dotProduct_discreteGramian_mulVec]
    have hcast : (∑ j : Fin n, (w j : ℂ) * (‖∑ k : Fin n, star (a k) * ψ k (y j)‖ ^ 2 : ℂ)) =
        ((∑ j : Fin n, w j * ‖∑ k : Fin n, star (a k) * ψ k (y j)‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.zero_lt_real]
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ w j * ‖∑ k : Fin n, star (a k) * ψ k (y j)‖ ^ 2 :=
      fun j _ ↦ mul_nonneg (hw_pos j).le (sq_nonneg _)
    refine lt_of_le_of_ne (Finset.sum_nonneg hnonneg) fun hzero ↦ ?_
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero.symm
    let φ_a : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun v ↦ ∑ k : Fin n, star (a k) * v k
        map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by simp [Finset.mul_sum, mul_left_comm] }
    have hvanish : ∀ v ∈ Set.range (eval ∘ y), φ_a v = 0 := fun _ ⟨j, hj⟩ ↦ hj ▸
      norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp (hall j (Finset.mem_univ j))).resolve_left (hw_pos j).ne'))
    have haa : φ_a a = 0 := Submodule.span_induction (p := fun v _ ↦ φ_a v = 0) hvanish (map_zero _)
      (fun _ _ _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
      (fun _ _ _ hu ↦ by rw [map_smul, hu, smul_zero]) (by rw [hspan_y]; trivial)
    have hre := congrArg Complex.re haa
    simp only [φ_a, LinearMap.coe_mk, AddHom.coe_mk, Complex.star_def, mul_comm,
      Complex.mul_conj'] at hre
    have hnorm_sum : ∑ k : Fin n, ‖a k‖ ^ 2 = 0 := by exact_mod_cast hre
    exact ha (funext fun k ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hnorm_sum k
        (Finset.mem_univ k))))

private lemma linearIndependent_coe_continuousMap {Ω ι : Type*} [TopologicalSpace Ω]
    {φ : ι → C(Ω, ℂ)} :
    LinearIndependent ℂ (fun k (y : Ω) ↦ φ k y) ↔ LinearIndependent ℂ φ := by
  simp only [linearIndependent_iff']
  refine forall₂_congr fun s c ↦ ⟨fun h hc ↦ h ?_, fun h hc ↦ h ?_⟩
  · funext y; simpa [ContinuousMap.coe_sum] using DFunLike.congr_fun hc y
  · ext y; simpa [ContinuousMap.coe_sum] using congrFun hc y

/-- **Existence and positive definiteness of a complex $D$-optimal discrete Gramian**: on a compact
topological space `Ω`, for `0 < n` and linearly independent `φ : Fin n → C(Ω, ℂ)`, there exist
`x : Fin (N + 1) → Ω` and nonnegative weights `w : Fin (N + 1) → ℝ` summing to `1` whose discrete
Gramian `A` is strictly positive definite and maximizes `M ↦ M.det.re` over
`convexHull ℝ (gramianRange fun k y ↦ φ k y)`. -/
theorem exists_posDef_isMaxOn_det_discreteGramian {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {n : ℕ} (hn : 0 < n) {φ : Fin n → C(Ω, ℂ)} (hφ : LinearIndependent ℂ φ) :
    let N := Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun p : Fin n × Fin n ↦ fun y : Ω ↦ φ p.1 y * star (φ p.2 y)))
    ∃ (x : Fin (N + 1) → Ω) (w : Fin (N + 1) → ℝ),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      let A := discreteGramian (fun k y ↦ φ k y) w x
      A ∈ convexHull ℝ (gramianRange fun k y ↦ φ k y) ∧ A.PosDef ∧
      IsMaxOn (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.det.re)
        (convexHull ℝ (gramianRange fun k y ↦ φ k y)) A := by
  intro N
  let ψ : Fin n → Ω → ℂ := fun k y ↦ φ k y
  obtain ⟨_, hM₀_mem, hM₀_pos⟩ := exists_posDef_discreteGramian_of_linearIndependent hn
    (linearIndependent_coe_continuousMap.mpr hφ)
  have hK_compact : IsCompact (convexHull ℝ (gramianRange ψ)) :=
    isCompact_convexHull_gramianRange fun k ↦ (φ k).continuous
  obtain ⟨A₀, hA₀_mem, hA₀_max⟩ := hK_compact.exists_isMaxOn ⟨_, hM₀_mem⟩
    (Complex.continuous_re.comp continuous_id.matrix_det).continuousOn
  obtain ⟨x, w, hw_nonneg, hw_sum, hA₀_eq⟩ :=
    exists_convex_caratheodory_mem_convexHull_gramianRange ψ hA₀_mem
  refine ⟨x, w, hw_nonneg, hw_sum, ?_⟩
  dsimp only; rw [← hA₀_eq]
  exact ⟨hA₀_mem, posDef_of_posSemidef_of_det_re_pos
    (hA₀_eq ▸ posSemidef_discreteGramian ψ hw_nonneg x)
    ((posDef_det_re_pos hM₀_pos).trans_le (hA₀_max hM₀_mem)), hA₀_max⟩

end DOptimalGramian

/-! ### Global `√n` norm bound for $D$-optimal Gramians (`[KPUU24, Prop. 9]`) -/

section GlobalNormBound

private lemma le_of_pow_mul_one_add_le_one {n : ℕ} (hn : 0 < n) {S : ℝ}
    (h : ∀ t : ℝ, 0 < t → t < 1 → (1 - t) ^ (n - 1) * (1 + t * (S - 1)) ≤ 1) : S ≤ n := by
  by_contra hlt; push Not at hlt
  let m : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm_nonneg : 0 ≤ m := Nat.cast_nonneg _
  have hm_add : m + 1 = (n : ℝ) := by dsimp only [m]; exact_mod_cast Nat.sub_add_cancel hn
  have hSn_pos : 0 < S - (n : ℝ) := sub_pos.mpr hlt
  have hS1_nonneg : 0 ≤ S - 1 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let D : ℝ := 2 * (m * (S - 1) + 1)
  have hD_pos : 0 < D := by positivity
  let t : ℝ := min (1 / 2) ((S - (n : ℝ)) / D)
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hSn_pos hD_pos)
  have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hbern : 1 - m * t ≤ (1 - t) ^ (n - 1) := by
    simpa [m, sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (a := -t) (by linarith) (n - 1)
  have hprod_le : (1 - m * t) * (1 + t * (S - 1)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hbern (by positivity)).trans (h t ht_pos ht_lt_one)
  have hexpand : (1 - m * t) * (1 + t * (S - 1)) =
      1 + t * ((S - (m + 1)) - m * (S - 1) * t) := by ring
  rw [hexpand, hm_add] at hprod_le
  have hDt : D * t ≤ S - (n : ℝ) := by
    rw [mul_comm]; exact (le_div_iff₀ hD_pos).mp (min_le_right _ _)
  have hle : 2 * (m * (S - 1) * t) ≤ D * t := by dsimp only [D]; nlinarith [ht_pos]
  nlinarith [mul_pos ht_pos (by linarith : 0 < (S - (n : ℝ)) - m * (S - 1) * t)]

/-- **Global Christoffel/norm bound for $D$-optimal Gramians**: if `A : Matrix (Fin n) (Fin n) ℂ`
is positive definite, belongs to `convexHull ℝ (gramianRange ψ)`, and maximizes `M ↦ M.det.re` on
`convexHull ℝ (gramianRange ψ)`, then for every `y : Ω`, the whitened vector
`v = (CFC.sqrt A)⁻¹ *ᵥ (fun k ↦ ψ k y)` satisfies `∑ k, ‖v k‖ ^ 2 ≤ n` and
`‖WithLp.toLp 2 v‖ ≤ Real.sqrt n`. -/
theorem norm_whitened_le_sqrt_of_isMaxOn_det {Ω : Type*} {n : ℕ} {ψ : Fin n → Ω → ℂ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA_pos : A.PosDef)
    (hA_mem : A ∈ convexHull ℝ (gramianRange ψ))
    (hA_max : IsMaxOn (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.det.re)
      (convexHull ℝ (gramianRange ψ)) A) (y : Ω) :
    (∑ k : Fin n, ‖((CFC.sqrt A)⁻¹ *ᵥ fun l ↦ ψ l y) k‖ ^ 2 ≤ n) ∧
      ‖(WithLp.toLp 2 ((CFC.sqrt A)⁻¹ *ᵥ fun l ↦ ψ l y) : EuclideanSpace ℂ (Fin n))‖ ≤
        Real.sqrt n := by
  let v : Fin n → ℂ := (CFC.sqrt A)⁻¹ *ᵥ fun l ↦ ψ l y
  let S : ℝ := ∑ k : Fin n, ‖v k‖ ^ 2
  suffices hS : S ≤ n from ⟨hS, by rw [EuclideanSpace.norm_eq]; exact Real.sqrt_le_sqrt hS⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [S]
  · obtain ⟨hR_herm, _, hR_sq, hmul_inv, _, _⟩ := posDef_cfcSqrt_props hA_pos
    have hRv : CFC.sqrt A *ᵥ v = fun l ↦ ψ l y := by
      dsimp only [v]; rw [mulVec_mulVec, hmul_inv, one_mulVec]
    have hR_rankOne : CFC.sqrt A * rankOneHermitian v * CFC.sqrt A =
        rankOneHermitian (fun l ↦ ψ l y) := by
      nth_rewrite 2 [← hR_herm.eq]; rw [← rankOneHermitian_mulVec, hRv]
    have hAdet_real : A.det = (A.det.re : ℂ) := by
      rw [isHermitian_det_eq_ofReal_prod hA_pos.1, Complex.ofReal_re]
    refine le_of_pow_mul_one_add_le_one hn fun t ht0 ht1 ↦ ?_
    have hc_pos : 0 < 1 - t := sub_pos.mpr ht1
    let M : Matrix (Fin n) (Fin n) ℂ := (1 - t) • A + t • rankOneHermitian (fun l ↦ ψ l y)
    have hM_le : M.det.re ≤ A.det.re := hA_max
      ((convex_convexHull ℝ (gramianRange ψ)) hA_mem
        (subset_convexHull ℝ (gramianRange ψ) ⟨y, rfl⟩) hc_pos.le ht0.le (sub_add_cancel 1 t))
    let P : Matrix (Fin n) (Fin n) ℂ :=
      ((1 - t : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • rankOneHermitian v
    have hfac : M = CFC.sqrt A * P * CFC.sqrt A := by
      dsimp only [M, P]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hR_sq,
        Matrix.mul_smul, Matrix.smul_mul, hR_rankOne, Complex.coe_smul, Complex.coe_smul]
    have hP_det : P.det = (((1 - t) ^ (n - 1) * (1 + t * (S - 1)) : ℝ) : ℂ) := by
      let s : ℝ := t / (1 - t)
      have hP_eq : P = ((1 - t : ℝ) : ℂ) • (1 + (s : ℂ) • rankOneHermitian v) := by
        ext i j; simp only [P, s, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have hts : ((1 - t : ℝ) : ℂ) * ((t / (1 - t) : ℝ) : ℂ) = (t : ℂ) := by
          exact_mod_cast mul_div_cancel₀ t hc_pos.ne'
        linear_combination -hts * rankOneHermitian v i j
      rw [hP_eq, Matrix.det_smul, Fintype.card_fin, det_one_add_smul_rankOneHermitian]
      have hS_cast : (∑ k : Fin n, (‖v k‖ ^ 2 : ℂ)) = (S : ℂ) := by
        dsimp only [S]; push_cast; rfl
      rw [hS_cast]; norm_cast
      have hn_eq : (1 - t) ^ n = (1 - t) ^ (n - 1) * (1 - t) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
      rw [hn_eq, mul_assoc]; congr 1
      calc (1 - t) * (1 + s * S) = (1 - t) + ((1 - t) * s) * S := by ring
        _ = (1 - t) + t * S := by rw [mul_div_cancel₀ t hc_pos.ne']
        _ = 1 + t * (S - 1) := by ring
    let r : ℝ := A.det.re
    have hr : A.det = (r : ℂ) := hAdet_real
    have hdet_mul : M.det = (((r * ((1 - t) ^ (n - 1) * (1 + t * (S - 1))) : ℝ) : ℂ)) := by
      rw [hfac, Matrix.det_mul, Matrix.det_mul,
        show (CFC.sqrt A).det * P.det * (CFC.sqrt A).det =
          ((CFC.sqrt A).det * (CFC.sqrt A).det) * P.det by ring,
        ← Matrix.det_mul, hR_sq, hr, hP_det, ← Complex.ofReal_mul]
    rw [hdet_mul, Complex.ofReal_re] at hM_le
    exact le_of_mul_le_mul_left (by dsimp only [r] at hM_le; linarith) (posDef_det_re_pos hA_pos)

end GlobalNormBound

/-! ### Equal-norm tight frames via $D$-optimal designs and finite-frame bridges -/

section EqualNormTightFrames

private lemma norm_whitened_eq_sqrt_of_pos_weight {Ω : Type*} {n M : ℕ}
    {ψ : Fin n → Ω → ℂ} {w : Fin M → ℝ} (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    {x : Fin M → Ω} (hA : (discreteGramian ψ w x).PosDef)
    (hbound : ∀ y : Ω,
      ‖(WithLp.toLp 2 ((CFC.sqrt (discreteGramian ψ w x))⁻¹ *ᵥ fun k ↦ ψ k y) :
        EuclideanSpace ℂ (Fin n))‖ ≤ Real.sqrt n)
    {i : Fin M} (hi : 0 < w i) :
    ‖(WithLp.toLp 2 ((CFC.sqrt (discreteGramian ψ w x))⁻¹ *ᵥ fun k ↦ ψ k (x i)) :
      EuclideanSpace ℂ (Fin n))‖ = Real.sqrt n := by
  let A := discreteGramian ψ w x
  let ψ_fn : Fin n → Ω → ℂ := fun k y ↦ ((CFC.sqrt A)⁻¹ *ᵥ fun l ↦ ψ l y) k
  let ψ_E : Ω → EuclideanSpace ℂ (Fin n) := fun y ↦ WithLp.toLp 2 (fun k ↦ ψ_fn k y)
  have htr : (discreteGramian ψ_fn w x).trace.re = (n : ℝ) := by
    rw [discreteGramian_whitened_eq_one ψ w x hA, Matrix.trace_one, Fintype.card_fin,
      Complex.natCast_re]
  rw [trace_discreteGramian_re] at htr
  simp_rw [show ∀ j : Fin M, ∑ k : Fin n, ‖ψ_fn k (x j)‖ ^ 2 = ‖ψ_E (x j)‖ ^ 2 from
    fun j ↦ (EuclideanSpace.norm_sq_eq (ψ_E (x j))).symm] at htr
  have hdiff_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin M)),
      0 ≤ w j * ((n : ℝ) - ‖ψ_E (x j)‖ ^ 2) := fun j _ ↦
    mul_nonneg (hw j) (sub_nonneg.mpr ((pow_le_pow_left₀ (norm_nonneg _) (hbound (x j)) 2).trans_eq
      (Real.sq_sqrt (Nat.cast_nonneg n))))
  have hdiff_sum : ∑ j : Fin M, w j * ((n : ℝ) - ‖ψ_E (x j)‖ ^ 2) = 0 := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul, htr, sub_self]
  have hi_zero :=
    (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hdiff_sum i (Finset.mem_univ i)
  have hsq_n : ‖ψ_E (x i)‖ ^ 2 = (n : ℝ) := by
    linarith [(mul_eq_zero.mp hi_zero).resolve_left hi.ne']
  rw [← Real.sqrt_sq (norm_nonneg (ψ_E (x i))), hsq_n]

private lemma isParseval_sqrt_smul_of_weighted_parseval {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {Φ : ι → E}
    (hP : ∀ a : E, ∑ i : ι, w i * ‖⟪a, Φ i⟫_ℂ‖ ^ 2 = ‖a‖ ^ 2) :
    FiniteFrame.IsParseval ℂ (fun i : ι ↦ Real.sqrt (w i) • Φ i) := by
  rw [FiniteFrame.isParseval_iff]; intro a; rw [← hP a]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Complex.coe_smul, inner_smul_left, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw i), norm_inner_symm]

/-- **$D$-optimal equal-norm Parseval frame with respect to a discrete probability measure**: on a
compact topological space `Ω` with Borel-measurable open sets (`[OpensMeasurableSpace Ω]`), for
`0 < n` and linearly independent `φ : Fin n → C(Ω, ℂ)`, there exist `N + 1` nodes `x` and
nonnegative weights `w` summing to `1` such that `μ = ∑ i, ENNReal.ofReal (w i) • dirac (x i)` is
a probability measure, the $D$-optimal Gramian `A` is positive definite, and the whitened system
`ψ y = WithLp.toLp 2 ((CFC.sqrt A)⁻¹ *ᵥ fun k ↦ φ k y)` satisfies the discrete Parseval identity,
`‖ψ y‖ ≤ √n` on `Ω`, and `‖ψ y‖ = √n` both at every positive-weight node and on `μ.support`. -/
theorem exists_dOptimal_equalNorm_parseval_frame {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {n : ℕ} (hn : 0 < n) {φ : Fin n → C(Ω, ℂ)}
    (hφ : LinearIndependent ℂ φ) :
    let N := Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun p : Fin n × Fin n ↦ fun y : Ω ↦ φ p.1 y * star (φ p.2 y)))
    ∃ (x : Fin (N + 1) → Ω) (w : Fin (N + 1) → ℝ),
      let A := discreteGramian (fun k y ↦ φ k y) w x
      let ψ : Ω → EuclideanSpace ℂ (Fin n) :=
        fun y ↦ WithLp.toLp 2 ((CFC.sqrt A)⁻¹ *ᵥ fun k ↦ φ k y)
      let μ : Measure Ω := ∑ i : Fin (N + 1), ENNReal.ofReal (w i) • Measure.dirac (x i)
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ IsProbabilityMeasure μ ∧ A.PosDef ∧
      IsMaxOn (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.det.re)
        (convexHull ℝ (gramianRange fun k y ↦ φ k y)) A ∧
      (∀ a : EuclideanSpace ℂ (Fin n), ∑ i : Fin (N + 1), w i * ‖⟪a, ψ (x i)⟫_ℂ‖ ^ 2 = ‖a‖ ^ 2) ∧
      (∀ y : Ω, ‖ψ y‖ ≤ Real.sqrt n) ∧ (∀ i : Fin (N + 1), 0 < w i → ‖ψ (x i)‖ = Real.sqrt n) ∧
      (∀ y ∈ μ.support, ‖ψ y‖ = Real.sqrt n) := by
  intro N
  obtain ⟨x, w, hw_nonneg, hw_sum, hA_mem, hA_pos, hA_max⟩ :=
    exists_posDef_isMaxOn_det_discreteGramian hn hφ
  let A := discreteGramian (fun k y ↦ φ k y) w x
  let ψ : Ω → EuclideanSpace ℂ (Fin n) := fun y ↦ WithLp.toLp 2 ((CFC.sqrt A)⁻¹ *ᵥ fun k ↦ φ k y)
  let μ : Measure Ω := ∑ i : Fin (N + 1), ENNReal.ofReal (w i) • Measure.dirac (x i)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩; dsimp only [μ]; rw [sum_apply]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (N + 1))),
        (ENNReal.ofReal (w i) • Measure.dirac (x i)) Set.univ = ENNReal.ofReal (w i) := fun i _ ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw_nonneg i,
      hw_sum, ENNReal.ofReal_one]
  have hparseval := sum_mul_norm_inner_whitened_sq (fun k y ↦ φ k y) w x hA_pos
  have hbound : ∀ y : Ω, ‖ψ y‖ ≤ Real.sqrt n :=
    fun y ↦ (norm_whitened_le_sqrt_of_isMaxOn_det hA_pos hA_mem hA_max y).2
  have heq_pos : ∀ i : Fin (N + 1), 0 < w i → ‖ψ (x i)‖ = Real.sqrt n :=
    fun i hi ↦ norm_whitened_eq_sqrt_of_pos_weight hw_nonneg hw_sum hA_pos hbound hi
  have hcont_ψ : Continuous ψ := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
    have hcoord : (fun y : Ω ↦ ((CFC.sqrt A)⁻¹ *ᵥ fun l ↦ φ l y) k) =
        fun y : Ω ↦ (∑ l : Fin n, ((CFC.sqrt A)⁻¹ k l) • φ l) y := by
      funext y; simp [mulVec, dotProduct, ContinuousMap.coe_sum]
    rw [hcoord]; exact (∑ l : Fin n, ((CFC.sqrt A)⁻¹ k l) • φ l).continuous
  let t : Set Ω := {z : Ω | ‖ψ z‖ = Real.sqrt n}
  have ht_closed : IsClosed t := isClosed_eq (continuous_norm.comp hcont_ψ) continuous_const
  have ht_ae : t ∈ ae μ := by
    rw [mem_ae_iff]; dsimp only [μ]; rw [sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ ht_closed.isOpen_compl.measurableSet]
    by_cases hi : 0 < w i
    · rw [Set.indicator_of_notMem (fun hc : x i ∈ tᶜ ↦ hc (heq_pos i hi)), mul_zero]
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_gt hi), zero_mul]
  exact ⟨x, w, hw_nonneg, hw_sum, hprob, hA_pos, hA_max, hparseval, hbound, heq_pos,
    fun y hy ↦ Measure.support_subset_of_isClosed ht_closed ht_ae hy⟩

/-- **Filtered positive-weight $D$-optimal equal-norm Parseval frame**: filtering out zero-weight
indices yields `K` nodes (`n ≤ K`, `K ≤ N + 1`, `K ≤ n ^ 2 + 1`) and strictly positive weights
`w : Fin K → ℝ` summing to `1` such that `‖ψ (x i)‖ = Real.sqrt n` for every `i : Fin K`,
`FiniteFrame.IsEqualNorm (ψ ∘ x)` holds, and `fun i ↦ Real.sqrt (w i) • ψ (x i)` satisfies
`FiniteFrame.IsParseval ℂ`. -/
theorem exists_pos_dOptimal_equalNorm_parseval_frame {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] {n : ℕ} (hn : 0 < n) {φ : Fin n → C(Ω, ℂ)} (hφ : LinearIndependent ℂ φ) :
    let N := Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun p : Fin n × Fin n ↦ fun y : Ω ↦ φ p.1 y * star (φ p.2 y)))
    ∃ (K : ℕ) (_ : n ≤ K) (_ : K ≤ N + 1) (_ : K ≤ n ^ 2 + 1) (x : Fin K → Ω) (w : Fin K → ℝ),
      let A := discreteGramian (fun k y ↦ φ k y) w x
      let ψ : Ω → EuclideanSpace ℂ (Fin n) :=
        fun y ↦ WithLp.toLp 2 ((CFC.sqrt A)⁻¹ *ᵥ fun k ↦ φ k y)
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ A.PosDef ∧
      IsMaxOn (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.det.re)
        (convexHull ℝ (gramianRange fun k y ↦ φ k y)) A ∧
      (∀ a : EuclideanSpace ℂ (Fin n), ∑ i : Fin K, w i * ‖⟪a, ψ (x i)⟫_ℂ‖ ^ 2 = ‖a‖ ^ 2) ∧
      (∀ y : Ω, ‖ψ y‖ ≤ Real.sqrt n) ∧ (∀ i : Fin K, ‖ψ (x i)‖ = Real.sqrt n) ∧
      FiniteFrame.IsEqualNorm (ψ ∘ x) ∧
      FiniteFrame.IsParseval ℂ (fun i : Fin K ↦ Real.sqrt (w i) • ψ (x i)) := by
  classical
  intro N
  obtain ⟨x₀, w₀, hw₀_nonneg, hw₀_sum, hA₀_mem, hA₀_pos, hA₀_max⟩ :=
    exists_posDef_isMaxOn_det_discreteGramian hn hφ
  let S_pos : Finset (Fin (N + 1)) := Finset.univ.filter fun i ↦ 0 < w₀ i
  let K : ℕ := S_pos.card
  let e : Fin K ≃ S_pos := S_pos.equivFin.symm
  let x : Fin K → Ω := fun j ↦ x₀ (e j)
  let w : Fin K → ℝ := fun j ↦ w₀ (e j)
  have hKN : K ≤ N + 1 := (Finset.card_le_univ S_pos).trans (Fintype.card_fin (N + 1)).le
  have hNn2 : N ≤ n ^ 2 := by
    have hdim := finrank_pairConjSpan_eq_finrank_gramianRange (fun k y ↦ φ k y)
    dsimp only [N]; rw [hdim.1, hdim.2.1]; simpa [Fintype.card_fin] using hdim.2.2
  have hw_pos : ∀ j : Fin K, 0 < w j := fun j ↦ (Finset.mem_filter.mp (e j).2).2
  have hw₀_zero : ∀ i ∉ S_pos, w₀ i = 0 := fun i hi ↦ by
    rw [Finset.mem_filter] at hi
    exact le_antisymm (le_of_not_gt fun hp ↦ hi ⟨Finset.mem_univ i, hp⟩) (hw₀_nonneg i)
  have hw_sum : ∑ j : Fin K, w j = 1 :=
    (Equiv.sum_comp e fun s : S_pos ↦ w₀ s).trans <| (Finset.sum_coe_sort S_pos w₀).trans <|
      (Finset.sum_subset (Finset.subset_univ S_pos) fun i _ hi ↦ hw₀_zero i hi).trans hw₀_sum
  have hgram_eq : discreteGramian (fun k y ↦ φ k y) w x =
      discreteGramian (fun k y ↦ φ k y) w₀ x₀ := by
    rw [discreteGramian_def, discreteGramian_def]
    let g : Fin (N + 1) → Matrix (Fin n) (Fin n) ℂ :=
      fun i ↦ (w₀ i : ℂ) • rankOneHermitian (fun k ↦ φ k (x₀ i))
    exact (Equiv.sum_comp e fun s : S_pos ↦ g s).trans <| (Finset.sum_coe_sort S_pos g).trans <|
      Finset.sum_subset (Finset.subset_univ S_pos) fun i _ hi ↦ by simp [g, hw₀_zero i hi]
  let A := discreteGramian (fun k y ↦ φ k y) w x
  have hA_pos : A.PosDef := by dsimp only [A]; rwa [hgram_eq]
  have hA_mem : A ∈ convexHull ℝ (gramianRange fun k y ↦ φ k y) := by
    dsimp only [A]; rwa [hgram_eq]
  have hA_max : IsMaxOn (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.det.re)
      (convexHull ℝ (gramianRange fun k y ↦ φ k y)) A := by dsimp only [A]; rwa [hgram_eq]
  let ψ : Ω → EuclideanSpace ℂ (Fin n) := fun y ↦ WithLp.toLp 2 ((CFC.sqrt A)⁻¹ *ᵥ fun k ↦ φ k y)
  have hparseval := sum_mul_norm_inner_whitened_sq (fun k y ↦ φ k y) w x hA_pos
  have hbound : ∀ y : Ω, ‖ψ y‖ ≤ Real.sqrt n :=
    fun y ↦ (norm_whitened_le_sqrt_of_isMaxOn_det hA_pos hA_mem hA_max y).2
  have heq_all : ∀ i : Fin K, ‖ψ (x i)‖ = Real.sqrt n :=
    fun i ↦ norm_whitened_eq_sqrt_of_pos_weight (fun j ↦ (hw_pos j).le) hw_sum hA_pos hbound
      (hw_pos i)
  have hisEq : FiniteFrame.IsEqualNorm (ψ ∘ x) :=
    FiniteFrame.isEqualNorm_iff.mpr fun i j ↦ (heq_all i).trans (heq_all j).symm
  have hisP : FiniteFrame.IsParseval ℂ (fun i : Fin K ↦ Real.sqrt (w i) • ψ (x i)) :=
    isParseval_sqrt_smul_of_weighted_parseval (fun i ↦ (hw_pos i).le) hparseval
  have hnK : n ≤ K := by
    simpa [finrank_euclideanSpace_fin] using LinearMap.finrank_le_finrank_of_injective (R := ℂ)
      (f := hisP.analysisIsometry.toLinearMap) hisP.analysisIsometry.injective
  exact ⟨K, hnK, hKN, hKN.trans (Nat.add_le_add_right hNn2 1), x, w, hw_pos, hw_sum, hA_pos,
    hA_max, hparseval, hbound, heq_all, hisEq, hisP⟩

/-- When the weights `w : ι → ℝ` are constant and `fun i ↦ Real.sqrt (w i) • Φ i` is a Parseval
frame over `ℂ` with `FiniteFrame.IsEqualNorm Φ`, the weighted family is an equal-norm Parseval
frame (`FiniteFrame.IsEqualNormParseval ℂ`). -/
theorem isEqualNormParseval_sqrt_smul_of_const_weights {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]
    {w : ι → ℝ} (hw_const : ∀ i j : ι, w i = w j) {Φ : ι → E}
    (hP : FiniteFrame.IsParseval ℂ (fun i : ι ↦ Real.sqrt (w i) • Φ i))
    (hEq : FiniteFrame.IsEqualNorm Φ) :
    FiniteFrame.IsEqualNormParseval ℂ (fun i : ι ↦ Real.sqrt (w i) • Φ i) := by
  rw [FiniteFrame.isEqualNormParseval_iff]
  refine ⟨hP, FiniteFrame.isEqualNorm_iff.mpr fun i j ↦ ?_⟩
  rw [norm_smul, norm_smul, hw_const i j, hEq.norm_eq i j]

/-- **Finite-domain specialization of $D$-optimal equal-norm Parseval frames**: on a finite
discrete topological measurable space `Ω` with `[OpensMeasurableSpace Ω]`, any linearly independent
`φ : Fin n → Ω → ℂ` (`0 < n`) admits an `(N + 1)`-atom $D$-optimal discrete probability measure
and equal-norm whitened Parseval frame. -/
theorem exists_dOptimal_equalNorm_parseval_frame_of_finite {Ω : Type*} [Finite Ω]
    [TopologicalSpace Ω] [DiscreteTopology Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {n : ℕ} (hn : 0 < n) {φ : Fin n → Ω → ℂ} (hφ : LinearIndependent ℂ φ) :
    let N := Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun p : Fin n × Fin n ↦ fun y : Ω ↦ φ p.1 y * star (φ p.2 y)))
    ∃ (x : Fin (N + 1) → Ω) (w : Fin (N + 1) → ℝ),
      let A := discreteGramian φ w x
      let ψ : Ω → EuclideanSpace ℂ (Fin n) :=
        fun y ↦ WithLp.toLp 2 ((CFC.sqrt A)⁻¹ *ᵥ fun k ↦ φ k y)
      let μ : Measure Ω := ∑ i : Fin (N + 1), ENNReal.ofReal (w i) • Measure.dirac (x i)
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ IsProbabilityMeasure μ ∧ A.PosDef ∧
      IsMaxOn (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.det.re) (convexHull ℝ (gramianRange φ)) A ∧
      (∀ a : EuclideanSpace ℂ (Fin n), ∑ i : Fin (N + 1), w i * ‖⟪a, ψ (x i)⟫_ℂ‖ ^ 2 = ‖a‖ ^ 2) ∧
      (∀ y : Ω, ‖ψ y‖ ≤ Real.sqrt n) ∧ (∀ i : Fin (N + 1), 0 < w i → ‖ψ (x i)‖ = Real.sqrt n) ∧
      (∀ y ∈ μ.support, ‖ψ y‖ = Real.sqrt n) := by
  let φ_C : Fin n → C(Ω, ℂ) := fun k ↦ ⟨φ k, continuous_of_discreteTopology⟩
  have hφ_C : LinearIndependent ℂ φ_C := linearIndependent_coe_continuousMap.mp hφ
  have hset : (Set.range fun p : Fin n × Fin n ↦ fun y : Ω ↦ φ_C p.1 y * star (φ_C p.2 y)) =
      Set.range fun p : Fin n × Fin n ↦ fun y : Ω ↦ φ p.1 y * star (φ p.2 y) := rfl
  have hfn : (fun k (y : Ω) ↦ φ_C k y) = φ := rfl
  have hres := exists_dOptimal_equalNorm_parseval_frame hn hφ_C
  dsimp only at hres ⊢; rwa [hset, hfn] at hres

end EqualNormTightFrames

/-! ### Discrete sup-norm Nikolskii/Christoffel inequality -/

section SupNormEstimate

/-- **Pointwise and uniform sup-norm bound from a whitened frame**: if `A = discreteGramian φ w x`
is positive definite and the whitened system `ψ` satisfies `‖ψ y‖ ≤ Real.sqrt n` for all `y : Ω`,
then every `f ∈ Submodule.span ℂ (Set.range φ)` satisfies
`‖f y‖ ^ 2 ≤ n * ∑ i, w i * ‖f (x i)‖ ^ 2` for all `y : Ω`. -/
theorem sup_le_sqrt_dim_mul_l2_of_whitened_frame {Ω σ : Type*} [Fintype σ] {n : ℕ}
    (φ : Fin n → Ω → ℂ) (w : σ → ℝ) (x : σ → Ω) (hA : (discreteGramian φ w x).PosDef)
    (hbound : ∀ y : Ω,
      ‖(WithLp.toLp 2 ((CFC.sqrt (discreteGramian φ w x))⁻¹ *ᵥ fun k ↦ φ k y) :
        EuclideanSpace ℂ (Fin n))‖ ≤ Real.sqrt n)
    {f : Ω → ℂ} (hf : f ∈ Submodule.span ℂ (Set.range φ)) (y : Ω) :
    ‖f y‖ ^ 2 ≤ (n : ℝ) * ∑ i : σ, w i * ‖f (x i)‖ ^ 2 := by
  rw [← Fintype.range_linearCombination ℂ φ] at hf
  rcases hf with ⟨c, rfl⟩
  let A := discreteGramian φ w x
  let ψ : Ω → EuclideanSpace ℂ (Fin n) := fun z ↦ WithLp.toLp 2 ((CFC.sqrt A)⁻¹ *ᵥ fun k ↦ φ k z)
  obtain ⟨_, _, _, hmul_inv, _, _⟩ := posDef_cfcSqrt_props hA
  let a : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (star (c ᵥ* CFC.sqrt A))
  have hrep : ∀ z : Ω, (Fintype.linearCombination ℂ φ c) z = ⟪a, ψ z⟫_ℂ := fun z ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (Fintype.linearCombination ℂ φ c) z =
      ((CFC.sqrt A)⁻¹ *ᵥ fun k ↦ φ k z) ⬝ᵥ star (star (c ᵥ* CFC.sqrt A))
    rw [star_star, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec, hmul_inv, one_mulVec]
    simp [Fintype.linearCombination_apply, dotProduct]
  have hpsi_sq : ‖ψ y‖ ^ 2 ≤ (n : ℝ) :=
    (pow_le_pow_left₀ (norm_nonneg _) (hbound y) 2).trans_eq (Real.sq_sqrt (Nat.cast_nonneg n))
  calc ‖(Fintype.linearCombination ℂ φ c) y‖ ^ 2
      = ‖⟪a, ψ y⟫_ℂ‖ ^ 2 := by rw [hrep y]
    _ ≤ (‖a‖ * ‖ψ y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm a (ψ y)) 2
    _ = ‖a‖ ^ 2 * ‖ψ y‖ ^ 2 := mul_pow _ _ 2
    _ ≤ ‖a‖ ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hpsi_sq (sq_nonneg _)
    _ = (n : ℝ) * ∑ i : σ, w i * ‖⟪a, ψ (x i)⟫_ℂ‖ ^ 2 := by
          rw [← sum_mul_norm_inner_whitened_sq φ w x hA a, mul_comm]
    _ = (n : ℝ) * ∑ i : σ, w i * ‖(Fintype.linearCombination ℂ φ c) (x i)‖ ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hrep (x i)]

/-- **Discrete sup-norm Nikolskii/Christoffel inequality on finite-dimensional subspaces**: on a
nonempty compact topological space `Ω`, for any finite-dimensional subspace
`V : Submodule ℂ C(Ω, ℂ)`, there exist `K` nodes (`1 ≤ K ≤ (finrank ℂ V)^2 + 1`), `x : Fin K → Ω`,
and nonnegative weights `w : Fin K → ℝ` summing to `1` such that
`‖f‖ ≤ √(finrank ℂ V) * (∑ i, w i * ‖f (x i)‖^2)^(1/2)` for all `f ∈ V`. -/
theorem exists_discrete_sup_le_sqrt_dim_mul_l2 {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [Nonempty Ω] (V : Submodule ℂ C(Ω, ℂ)) [FiniteDimensional ℂ V] :
    let n := Module.finrank ℂ V
    ∃ (K : ℕ), (1 ≤ K ∧ K ≤ n ^ 2 + 1) ∧
      ∃ (x : Fin K → Ω) (w : Fin K → ℝ), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        ∀ f ∈ V, ‖f‖ ≤ Real.sqrt n * Real.sqrt (∑ i : Fin K, w i * ‖f (x i)‖ ^ 2) := by
  intro n
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · have hV_bot : V = ⊥ := Submodule.finrank_eq_zero.mp hn0
    refine ⟨1, ⟨le_rfl, by simp [hn0]⟩, fun _ ↦ Classical.arbitrary Ω, fun _ ↦ 1,
      fun _ ↦ zero_le_one, by simp, fun f hf ↦ ?_⟩
    rw [hV_bot, Submodule.mem_bot] at hf; subst hf; simp [hn0]
  · let b : Module.Basis (Fin n) ℂ V := Module.finBasis ℂ V
    let φ : Fin n → C(Ω, ℂ) := fun k ↦ (b k : C(Ω, ℂ))
    have hφ_li : LinearIndependent ℂ φ := b.linearIndependent.map' V.subtype V.ker_subtype
    have hspan_φ : Submodule.span ℂ (Set.range φ) = V := by
      have hrng : Set.range φ = V.subtype '' Set.range b := by ext g; simp [φ]
      rw [hrng, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    obtain ⟨K, hnK, _, hKn2, x, w, hw_pos, hw_sum, hA_pos, _, _, hbound, _, _, _⟩ :=
      exists_pos_dOptimal_equalNorm_parseval_frame hnpos hφ_li
    refine ⟨K, ⟨hnpos.trans_le hnK, hKn2⟩, x, w, fun i ↦ (hw_pos i).le, hw_sum, fun f hf ↦ ?_⟩
    have hf_coe : (f : Ω → ℂ) ∈ Submodule.span ℂ (Set.range fun k (y : Ω) ↦ φ k y) := by
      rw [← hspan_φ, ← Fintype.range_linearCombination] at hf; rcases hf with ⟨c, rfl⟩
      rw [← Fintype.range_linearCombination]
      exact ⟨c, funext fun y ↦ by simp [Fintype.linearCombination_apply]⟩
    have hnonneg_sum : 0 ≤ ∑ i : Fin K, w i * ‖f (x i)‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_pos i).le (sq_nonneg _)
    refine (ContinuousMap.norm_le f (by positivity)).mpr fun y ↦ ?_
    have hy := sup_le_sqrt_dim_mul_l2_of_whitened_frame (fun k z ↦ φ k z) w x hA_pos hbound hf_coe y
    calc ‖f y‖ = Real.sqrt (‖f y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((n : ℝ) * ∑ i : Fin K, w i * ‖f (x i)‖ ^ 2) := Real.sqrt_le_sqrt hy
      _ = Real.sqrt n * Real.sqrt (∑ i : Fin K, w i * ‖f (x i)‖ ^ 2) :=
            Real.sqrt_mul (Nat.cast_nonneg n) _

end SupNormEstimate

/-! ### Coefficient-space and span invariance under whitening, plus concrete witnesses -/

section InvarianceAndWitnesses

/-- The `k`-th whitened continuous function `y ↦ ((CFC.sqrt A)⁻¹ *ᵥ fun l ↦ φ l y) k` associated
to a matrix `A : Matrix ι ι ℂ` and continuous family `φ : ι → C(Ω, ℂ)`. -/
def whitenedContinuousMap {Ω ι : Type*} [TopologicalSpace Ω] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (φ : ι → C(Ω, ℂ)) (k : ι) : C(Ω, ℂ) :=
  ∑ l : ι, ((CFC.sqrt A)⁻¹ k l) • φ l

/-- Definitional equation for `Papers.arxiv_2412_02489.whitenedContinuousMap`. -/
theorem whitenedContinuousMap_def {Ω ι : Type*} [TopologicalSpace Ω] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (φ : ι → C(Ω, ℂ)) (k : ι) :
    whitenedContinuousMap A φ k = ∑ l : ι, ((CFC.sqrt A)⁻¹ k l) • φ l := rfl

@[simp, grind =]
theorem whitenedContinuousMap_apply {Ω ι : Type*} [TopologicalSpace Ω] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (φ : ι → C(Ω, ℂ)) (k : ι) (y : Ω) :
    whitenedContinuousMap A φ k y = ((CFC.sqrt A)⁻¹ *ᵥ fun l ↦ φ l y) k := by
  simp [whitenedContinuousMap_def, mulVec, dotProduct]

/-- **Function-space span invariance under whitening**: for any positive definite matrix
`A : Matrix ι ι ℂ` and continuous family `φ : ι → C(Ω, ℂ)`, the complex span of
`whitenedContinuousMap A φ` equals `Submodule.span ℂ (Set.range φ)`. -/
theorem span_whitenedContinuousMap_eq {Ω ι : Type*} [TopologicalSpace Ω] [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.PosDef) (φ : ι → C(Ω, ℂ)) :
    Submodule.span ℂ (Set.range (whitenedContinuousMap A φ)) = Submodule.span ℂ (Set.range φ) := by
  obtain ⟨_, _, _, hmul_inv, _, _⟩ := posDef_cfcSqrt_props hA
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨k, rfl⟩; rw [whitenedContinuousMap_def]
    exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · rintro _ ⟨m, rfl⟩
    have hrec : φ m = ∑ k : ι, (CFC.sqrt A m k) • whitenedContinuousMap A φ k := by
      ext y
      simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
        smul_eq_mul, whitenedContinuousMap_apply]
      change φ m y = (CFC.sqrt A *ᵥ ((CFC.sqrt A)⁻¹ *ᵥ fun l ↦ φ l y)) m
      rw [mulVec_mulVec, hmul_inv, one_mulVec]
    rw [hrec]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Coordinatewise `EuclideanSpace` formulation of
`Papers.arxiv_2412_02489.span_whitenedContinuousMap_eq` for
`ψ y = WithLp.toLp 2 ((CFC.sqrt A)⁻¹ *ᵥ fun l ↦ φ l y)`. -/
theorem span_whitened_ofLp_eq {Ω ι : Type*} [TopologicalSpace Ω] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) (φ : ι → C(Ω, ℂ))
    (hcont : ∀ k : ι, Continuous fun y : Ω ↦
      (WithLp.toLp 2 ((CFC.sqrt A)⁻¹ *ᵥ fun l ↦ φ l y) : EuclideanSpace ℂ ι).ofLp k) :
    let ψ : Ω → EuclideanSpace ℂ ι := fun y ↦ WithLp.toLp 2 ((CFC.sqrt A)⁻¹ *ᵥ fun l ↦ φ l y)
    Submodule.span ℂ (Set.range fun k : ι ↦ (⟨fun y ↦ (ψ y).ofLp k, hcont k⟩ : C(Ω, ℂ))) =
      Submodule.span ℂ (Set.range φ) := by
  intro ψ
  have heq : (fun k : ι ↦ (⟨fun y ↦ (ψ y).ofLp k, hcont k⟩ : C(Ω, ℂ))) =
      whitenedContinuousMap A φ := by
    funext k; ext y; simp [ψ]
  rw [heq, span_whitenedContinuousMap_eq hA φ]

private lemma toEuclideanLin_inv_cfcSqrt_props {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) :
    (Matrix.toEuclideanLin ((CFC.sqrt A)⁻¹)).adjoint = Matrix.toEuclideanLin ((CFC.sqrt A)⁻¹) ∧
      ∀ a : EuclideanSpace ℂ (Fin n),
        Matrix.toEuclideanLin ((CFC.sqrt A)⁻¹) (Matrix.toEuclideanLin (CFC.sqrt A) a) = a := by
  obtain ⟨_, hRinv_herm, _, _, hinv_mul, _⟩ := posDef_cfcSqrt_props hA
  refine ⟨by rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hRinv_herm.eq], fun a ↦ ?_⟩
  apply PiLp.ext; intro k
  change ((CFC.sqrt A)⁻¹ *ᵥ (CFC.sqrt A *ᵥ a.ofLp)) k = a.ofLp k
  rw [mulVec_mulVec, hinv_mul, one_mulVec]

/-- **Analysis-operator range invariance under whitening**: for any positive definite matrix
`A : Matrix (Fin n) (Fin n) ℂ`, family `φ : Fin n → Ω → ℂ`, and sample `x : κ → Ω`, the range of
`TauCeti.analysisMap ℂ` on the whitened sample vectors equals its range on the original sample
vectors. -/
theorem range_analysisMap_whitened_eq {Ω κ : Type*} {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) (φ : Fin n → Ω → ℂ) (x : κ → Ω) :
    let Φ : κ → EuclideanSpace ℂ (Fin n) := fun i ↦ WithLp.toLp 2 (fun k ↦ φ k (x i))
    let Ψ : κ → EuclideanSpace ℂ (Fin n) :=
      fun i ↦ WithLp.toLp 2 ((CFC.sqrt A)⁻¹ *ᵥ fun k ↦ φ k (x i))
    LinearMap.range (TauCeti.analysisMap ℂ Ψ) = LinearMap.range (TauCeti.analysisMap ℂ Φ) := by
  intro Φ Ψ; obtain ⟨hT_adj, hTS⟩ := toEuclideanLin_inv_cfcSqrt_props hA
  let T := Matrix.toEuclideanLin ((CFC.sqrt A)⁻¹); let S := Matrix.toEuclideanLin (CFC.sqrt A)
  have hinner : ∀ (i : κ) (a : EuclideanSpace ℂ (Fin n)), ⟪Ψ i, a⟫_ℂ = ⟪Φ i, T a⟫_ℂ := fun i a ↦ by
    change ⟪Matrix.toEuclideanLin ((CFC.sqrt A)⁻¹) (Φ i), a⟫_ℂ =
      ⟪Φ i, Matrix.toEuclideanLin ((CFC.sqrt A)⁻¹) a⟫_ℂ
    rw [← hT_adj, LinearMap.adjoint_inner_left, hT_adj]
  ext v; simp only [LinearMap.mem_range]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨T a, ?_⟩, fun ⟨b, hb⟩ ↦ ⟨S b, ?_⟩⟩
  · ext i; rw [TauCeti.analysisMap_apply, ← hinner i a, ← TauCeti.analysisMap_apply, ha]
  · ext i; rw [TauCeti.analysisMap_apply, hinner i (S b), hTS b, ← TauCeti.analysisMap_apply, hb]

/-- Companion coefficient-space invariance in the `a ↦ fun i ↦ ⟪a, ψ (x i)⟫_ℂ` inner-product
order: whitening by `(CFC.sqrt A)⁻¹` preserves the set of sample inner-product vectors. -/
theorem range_inner_whitened_eq {Ω κ : Type*} {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) (φ : Fin n → Ω → ℂ) (x : κ → Ω) :
    let Φ : κ → EuclideanSpace ℂ (Fin n) := fun i ↦ WithLp.toLp 2 (fun k ↦ φ k (x i))
    let Ψ : κ → EuclideanSpace ℂ (Fin n) :=
      fun i ↦ WithLp.toLp 2 ((CFC.sqrt A)⁻¹ *ᵥ fun k ↦ φ k (x i))
    Set.range (fun a : EuclideanSpace ℂ (Fin n) ↦ fun i : κ ↦ ⟪a, Ψ i⟫_ℂ) =
      Set.range (fun a : EuclideanSpace ℂ (Fin n) ↦ fun i : κ ↦ ⟪a, Φ i⟫_ℂ) := by
  intro Φ Ψ; obtain ⟨hT_adj, hTS⟩ := toEuclideanLin_inv_cfcSqrt_props hA
  let T := Matrix.toEuclideanLin ((CFC.sqrt A)⁻¹); let S := Matrix.toEuclideanLin (CFC.sqrt A)
  have hinner : ∀ (i : κ) (a : EuclideanSpace ℂ (Fin n)), ⟪a, Ψ i⟫_ℂ = ⟪T a, Φ i⟫_ℂ := fun i a ↦ by
    change ⟪a, Matrix.toEuclideanLin ((CFC.sqrt A)⁻¹) (Φ i)⟫_ℂ =
      ⟪Matrix.toEuclideanLin ((CFC.sqrt A)⁻¹) a, Φ i⟫_ℂ
    rw [← hT_adj, LinearMap.adjoint_inner_right, hT_adj]
  ext f; simp only [Set.mem_range]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨T a, funext fun i ↦ by rw [← hinner i a, ← ha]⟩,
    fun ⟨b, hb⟩ ↦ ⟨S b, funext fun i ↦ by rw [hinner i (S b), hTS b, ← hb]⟩⟩

/-- **Separation witness against naive row normalization**: there exists a `3`-element Parseval
frame `Φ : Fin 3 → EuclideanSpace ℂ (Fin 2)` whose vectorwise unit-normalization `Ψ` is equal-norm
yet has `LinearMap.range (TauCeti.analysisMap ℂ Ψ) ≠ LinearMap.range (TauCeti.analysisMap ℂ Φ)`. -/
theorem exists_rowNormalized_range_analysisMap_ne :
    ∃ (Φ Ψ : Fin 3 → EuclideanSpace ℂ (Fin 2)),
      FiniteFrame.IsParseval ℂ Φ ∧ (∀ i, Ψ i = ((‖Φ i‖⁻¹ : ℝ) : ℂ) • Φ i) ∧
      FiniteFrame.IsEqualNorm Ψ ∧
      LinearMap.range (TauCeti.analysisMap ℂ Ψ) ≠ LinearMap.range (TauCeti.analysisMap ℂ Φ) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let Φ : Fin 3 → EuclideanSpace ℂ (Fin 2)
    | 0 => ((3 / 5 : ℝ) : ℂ) • e₀ | 1 => ((4 / 5 : ℝ) : ℂ) • e₀ | 2 => e₁
  let Ψ : Fin 3 → EuclideanSpace ℂ (Fin 2) := fun i ↦ ((‖Φ i‖⁻¹ : ℝ) : ℂ) • Φ i
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₁]
  have hnorm0 : ‖Φ 0‖ = 3 / 5 := by rw [norm_smul, he₀_norm]; norm_num
  have hnorm1 : ‖Φ 1‖ = 4 / 5 := by rw [norm_smul, he₀_norm]; norm_num
  have hΨ_unit : ∀ i : Fin 3, ‖Ψ i‖ = 1 := fun i ↦ by
    have hnpos : 0 < ‖Φ i‖ := by
      fin_cases i <;> [rw [hnorm0]; rw [hnorm1]; rw [show ‖Φ 2‖ = 1 from he₁_norm]] <;> norm_num
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le),
      inv_mul_cancel₀ hnpos.ne']
  have he₀_in : ∀ a : EuclideanSpace ℂ (Fin 2), ⟪e₀, a⟫_ℂ = a 0 := fun a ↦ by
    simp [e₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have he₁_in : ∀ a : EuclideanSpace ℂ (Fin 2), ⟪e₁, a⟫_ℂ = a 1 := fun a ↦ by
    simp [e₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hP : FiniteFrame.IsParseval ℂ Φ := by
    rw [FiniteFrame.isParseval_iff]; intro a
    rw [Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : ⟪Φ 0, a⟫_ℂ = (3 / 5 : ℂ) * a 0 := by
      dsimp only [Φ]; rw [inner_smul_left, Complex.conj_ofReal, he₀_in]; push_cast; rfl
    have h1 : ⟪Φ 1, a⟫_ℂ = (4 / 5 : ℂ) * a 0 := by
      dsimp only [Φ]; rw [inner_smul_left, Complex.conj_ofReal, he₀_in]; push_cast; rfl
    rw [h0, h1, show ⟪Φ 2, a⟫_ℂ = a 1 from he₁_in a, norm_mul, norm_mul]; norm_num; ring
  refine ⟨Φ, Ψ, hP, fun _ ↦ rfl,
    FiniteFrame.isEqualNorm_iff.mpr fun i j ↦ (hΨ_unit i).trans (hΨ_unit j).symm, fun heq ↦ ?_⟩
  rcases (heq ▸ ⟨e₀, rfl⟩ : TauCeti.analysisMap ℂ Ψ e₀ ∈ LinearMap.range (TauCeti.analysisMap ℂ Φ))
    with ⟨b, hb⟩
  have hb0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) hb
  have hb1 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 1) hb
  simp only [TauCeti.analysisMap_apply] at hb0 hb1
  have hΨ0 : Ψ 0 = e₀ := by dsimp only [Ψ, Φ]; rw [hnorm0, smul_smul]; norm_num
  have hΨ1 : Ψ 1 = e₀ := by dsimp only [Ψ, Φ]; rw [hnorm1, smul_smul]; norm_num
  rw [hΨ0, he₀_in e₀] at hb0; rw [hΨ1, he₀_in e₀] at hb1; dsimp only [Φ] at hb0 hb1
  rw [inner_smul_left, Complex.conj_ofReal, he₀_in b] at hb0 hb1
  have hb0' : (3 / 5 : ℂ) * b 0 = 1 := by push_cast at hb0; simpa [e₀] using hb0
  have hb1' : (4 / 5 : ℂ) * b 0 = 1 := by push_cast at hb1; simpa [e₀] using hb1
  exact one_ne_zero (by linear_combination 3 * hb1' - 4 * hb0' : (1 : ℂ) = 0)

end InvarianceAndWitnesses

end Papers.arxiv_2412_02489
