module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Lidard, Haimin Hu, Asher Hancock,
   Zixu Zhang, Albert Gimó Contreras, Vikash Modi, Jonathan DeCastro, Deepak Gopinath, Guy
   Rosman, Naomi Ehrich Leonard, María Santos, Jaime Fernández Fisac, "Blending Data-Driven
   Priors in Dynamic Games", arXiv:2402.14174 (v3), https://arxiv.org/abs/2402.14174. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Papers.arxiv_2402_14174.Riccati
public import TauCeti.Probability.Distributions.Gaussian.Continuity

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Order.Field

/-!
# Shared Linear-Operator Inversion Limits, Singular-Value Decay, and Gaussian Convergence

Reusable finite-dimensional block-operator inversion continuity, singular-value matrix-inverse
decay, Euclidean linear-map convergence, and multivariate Gaussian weak-convergence lemmas shared by
the asymptotic reductions in `MaxEntReduction` (Corollary 1) and `Reductions` (Corollaries 2–3) for
Lidard et al., *Blending Data-Driven Priors in Dynamic Games* (`arXiv:2402.14174v3`).

## Main declarations

* `Papers.arxiv_2402_14174.tendsto_matrix_inv_of_det_ne_zero`: continuity of matrix inversion on
  `Matrix d d ℝ` along convergent nonsingular limits.
* `Papers.arxiv_2402_14174.tendsto_blockOp_eventually_bijective`,
  `Papers.arxiv_2402_14174.tendsto_blockOp_solve`: eventual bijectivity and solution convergence
  for families of block linear operators on $\prod_j \mathbb{R}^{m_j}$ converging pointwise to a
  bijective limit operator.
* `Papers.arxiv_2402_14174.inv_tendsto_zero_of_tendsto_minSingularValue`: entrywise matrix-inverse
  decay $(M_k)^{-1} \to 0$ when $\sigma_{\min}(M_k) \to \infty$.
* `Papers.arxiv_2402_14174.tendsto_toEuclideanLin_apply`,
  `Papers.arxiv_2402_14174.tendsto_toEuclideanLin_mul`,
  `Papers.arxiv_2402_14174.tendsto_matrix_of_toEuclideanLin_single`: convergence of Euclidean
  matrix-vector actions and matrix recovery from basis actions.
* `Papers.arxiv_2402_14174.tendsto_probMeasure_gaussian`,
  `Papers.arxiv_2402_14174.tendsto_stepz_core`: weak convergence of multivariate Gaussian
  measures in `ProbabilityMeasure` and convergence of the unregularized core of `stepz`.

## Source correspondence

* Supports `subtex/formulation.tex` lines 522–540 (Corollaries 1–3).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2402_14174

local postfix:1024 "ᴸ" => Matrix.toEuclideanLin
local prefix:max "𝔼 " => EuclideanSpace ℝ

/-! ### 1. Matrix Inversion Continuity and Block Linear-Operator Limits -/

section BlockOperators

private lemma tendsto_matrix_mul {α a b c : Type*} [Fintype b] {F : Filter α}
    {A : α → Matrix a b ℝ} {Alim : Matrix a b ℝ} {B : α → Matrix b c ℝ} {Blim : Matrix b c ℝ}
    (hA : Tendsto A F (𝓝 Alim)) (hB : Tendsto B F (𝓝 Blim)) :
    Tendsto (fun k ↦ A k * B k) F (𝓝 (Alim * Blim)) :=
  ((continuous_fst.matrix_mul continuous_snd).tendsto _).comp (hA.prodMk_nhds hB)

/-- Matrix inversion is continuous along filters converging to an invertible real matrix. -/
theorem tendsto_matrix_inv_of_det_ne_zero {α d : Type*} [Fintype d] [DecidableEq d]
    {F : Filter α} {M : α → Matrix d d ℝ} {Mlim : Matrix d d ℝ}
    (hM : Tendsto M F (𝓝 Mlim)) (hdet : Mlim.det ≠ 0) :
    Tendsto (fun k ↦ (M k)⁻¹) F (𝓝 Mlim⁻¹) := by
  have hinv_ring : ContinuousAt Ring.inverse Mlim.det := by
    have hcont := continuousAt_inv₀ hdet
    rwa [show (Inv.inv : ℝ → ℝ) = Ring.inverse from
      funext (fun x ↦ (Ring.inverse_eq_inv x).symm)] at hcont
  exact (continuousAt_matrix_inv Mlim hinv_ring).tendsto.comp hM

private noncomputable def prodVecEquiv {ι : Type*} {m : ι → Type*} :
    ((∀ i, 𝔼 (m i)) ≃ₗ[ℝ] ((Σ i, m i) → ℝ)) where
  toFun v p := v p.1 p.2
  invFun f i := (WithLp.equiv 2 (m i → ℝ)).symm fun k ↦ f ⟨i, k⟩
  left_inv v := by funext i; ext k; rfl
  right_inv f := by funext ⟨i, k⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma continuous_prodVecEquiv_symm {ι : Type*} {m : ι → Type*}
    [∀ i, Finite (m i)] : Continuous (prodVecEquiv (ι := ι) (m := m)).symm := by
  let _ := fun i ↦ Fintype.ofFinite (m i)
  refine continuous_pi fun i ↦ ?_
  change Continuous (fun f : (Σ i, m i) → ℝ ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : m i ↦ ℝ)).symm fun k ↦ f ⟨i, k⟩)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : m i ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun k ↦ continuous_apply (Sigma.mk i k))

private lemma continuous_prodVecEquiv {ι : Type*} {m : ι → Type*}
    [∀ i, Finite (m i)] : Continuous (prodVecEquiv (ι := ι) (m := m)) := by
  let _ := fun i ↦ Fintype.ofFinite (m i)
  refine continuous_pi fun ⟨i, k⟩ ↦ ?_
  have h1 : Continuous (fun v : ∀ j, 𝔼 (m j) ↦ v i) := continuous_apply i
  have h2 : Continuous (fun w : 𝔼 (m i) ↦ w k) := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  exact h2.comp h1

private noncomputable def blockOpToMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (L : (∀ j, 𝔼 (m j)) →ₗ[ℝ] (∀ i, 𝔼 (m i))) : Matrix (Σ i, m i) (Σ i, m i) ℝ :=
  LinearMap.toMatrix'
    (((prodVecEquiv (ι := ι) (m := m)).toLinearMap.comp L).comp
      (prodVecEquiv (ι := ι) (m := m)).symm.toLinearMap)

private lemma blockOpToMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (L : (∀ j, 𝔼 (m j)) →ₗ[ℝ] (∀ i, 𝔼 (m i))) (p q : Σ i, m i) :
    blockOpToMatrix L p q =
      (L (fun j ↦ if h : j = q.1 then h ▸ EuclideanSpace.single q.2 1 else 0) p.1) p.2 := by
  rw [blockOpToMatrix, LinearMap.toMatrix'_apply]
  rcases q with ⟨qi, qk⟩
  let s : (Σ i, m i) → ℝ := Pi.single (⟨qi, qk⟩ : Σ i, m i) (1 : ℝ)
  have harg : (prodVecEquiv (ι := ι) (m := m)).symm s =
      fun j ↦ if h : j = qi then h ▸ EuclideanSpace.single qk 1 else 0 := by
    funext j; ext k
    change s ⟨j, k⟩ = (if h : j = qi then h ▸ EuclideanSpace.single qk 1 else 0) k
    by_cases h : j = qi
    · subst h
      simp [s, Pi.single_apply, PiLp.single_apply]
    · have hne : (⟨j, k⟩ : Σ i, m i) ≠ ⟨qi, qk⟩ := by simp [h]
      simp [s, h, hne]
  change (L ((prodVecEquiv (ι := ι) (m := m)).symm s) p.1) p.2 = _
  rw [harg]

private lemma bijective_iff_det_blockOpToMatrix_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (L : (∀ j, 𝔼 (m j)) →ₗ[ℝ] (∀ i, 𝔼 (m i))) :
    Function.Bijective L ↔ (blockOpToMatrix L).det ≠ 0 := by
  let e := prodVecEquiv (ι := ι) (m := m)
  let L' : ((Σ i, m i) → ℝ) →ₗ[ℝ] ((Σ i, m i) → ℝ) :=
    (e.toLinearMap.comp L).comp e.symm.toLinearMap
  have hbij : Function.Bijective L ↔ Function.Bijective L' := by
    refine ⟨fun h ↦ (e.bijective.comp h).comp e.symm.bijective, fun h ↦ ?_⟩
    have hL : L = (e.symm.toLinearMap.comp L').comp e.toLinearMap := by
      ext v i k; simp [L', e]
    rw [hL]
    exact (e.symm.bijective.comp h).comp e.bijective
  have hinj_iff : Function.Injective L' ↔ Function.Bijective L' :=
    LinearMap.injective_iff_surjective.trans
      ⟨fun hs ↦ ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩, fun hb ↦ hb.2⟩
  have hmulvec : Function.Injective L' ↔ Function.Injective (blockOpToMatrix L).mulVec := by
    refine iff_of_eq (congrArg Function.Injective (funext fun v ↦ ?_))
    exact (LinearMap.toMatrix'_mulVec L' v).symm
  rw [hbij, ← hinj_iff, hmulvec, Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

private lemma blockOpToMatrix_solve_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (L : (∀ j, 𝔼 (m j)) →ₗ[ℝ] (∀ i, 𝔼 (m i))) (hbij : Function.Bijective L)
    (b : ∀ i, 𝔼 (m i)) :
    (LinearEquiv.ofBijective L hbij).symm b =
      (prodVecEquiv (ι := ι) (m := m)).symm ((blockOpToMatrix L)⁻¹ *ᵥ prodVecEquiv b) := by
  apply hbij.injective
  have h_app : L ((LinearEquiv.ofBijective L hbij).symm b) = b :=
    (LinearEquiv.ofBijective L hbij).apply_symm_apply b
  rw [h_app]
  let e := prodVecEquiv (ι := ι) (m := m)
  apply e.injective
  have hdet : IsUnit (blockOpToMatrix L).det :=
    isUnit_iff_ne_zero.mpr ((bijective_iff_det_blockOpToMatrix_ne_zero L).mp hbij)
  have h1 : e (L (e.symm ((blockOpToMatrix L)⁻¹ *ᵥ e b))) =
      ((e.toLinearMap.comp L).comp e.symm.toLinearMap) ((blockOpToMatrix L)⁻¹ *ᵥ e b) := rfl
  rw [h1, ← LinearMap.toMatrix'_mulVec, ← blockOpToMatrix, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma tendsto_blockOpToMatrix {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {F : Filter α} {L : α → (∀ j, 𝔼 (m j)) →ₗ[ℝ] (∀ i, 𝔼 (m i))}
    {Llim : (∀ j, 𝔼 (m j)) →ₗ[ℝ] (∀ i, 𝔼 (m i))}
    (hL : ∀ v i, Tendsto (fun a ↦ L a v i) F (𝓝 (Llim v i))) :
    Tendsto (fun a ↦ blockOpToMatrix (L a)) F (𝓝 (blockOpToMatrix Llim)) := by
  refine tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ ?_
  simp_rw [blockOpToMatrix_apply]
  have hpt := hL (fun j ↦ if h : j = q.1 then h ▸ EuclideanSpace.single q.2 1 else 0) p.1
  exact ((EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous.tendsto _).comp hpt

/-- Eventual bijectivity of a family of block linear operators `L a` converging pointwise to a
bijective limit operator `Llim`. -/
theorem tendsto_blockOp_eventually_bijective {α ι : Type*} [Finite ι]
    {m : ι → Type*} [∀ i, Finite (m i)]
    {F : Filter α} {L : α → (∀ j, 𝔼 (m j)) →ₗ[ℝ] (∀ i, 𝔼 (m i))}
    {Llim : (∀ j, 𝔼 (m j)) →ₗ[ℝ] (∀ i, 𝔼 (m i))}
    (hL : ∀ v i, Tendsto (fun a ↦ L a v i) F (𝓝 (Llim v i)))
    (hbij : Function.Bijective Llim) :
    ∀ᶠ a in F, Function.Bijective (L a) := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := fun i ↦ Fintype.ofFinite (m i)
  have hM := tendsto_blockOpToMatrix hL
  have hdet0 : (blockOpToMatrix Llim).det ≠ 0 :=
    (bijective_iff_det_blockOpToMatrix_ne_zero Llim).mp hbij
  have hev_det : ∀ᶠ a in F, (blockOpToMatrix (L a)).det ≠ 0 :=
    ((Continuous.matrix_det continuous_id).continuousAt.tendsto.comp hM).eventually
      (isOpen_ne.mem_nhds hdet0)
  exact hev_det.mono fun a ha ↦ (bijective_iff_det_blockOpToMatrix_ne_zero (L a)).mpr ha

/-- Solution convergence for a family of block linear systems `L a (sol a) = b a` whose
operators converge pointwise to a bijective operator `Llim` and right-hand sides converge to
`blim`. -/
theorem tendsto_blockOp_solve {α ι : Type*} [Finite ι]
    {m : ι → Type*} [∀ i, Finite (m i)]
    {F : Filter α} {L : α → (∀ j, 𝔼 (m j)) →ₗ[ℝ] (∀ i, 𝔼 (m i))}
    {Llim : (∀ j, 𝔼 (m j)) →ₗ[ℝ] (∀ i, 𝔼 (m i))}
    {b : α → ∀ i, 𝔼 (m i)} {blim : ∀ i, 𝔼 (m i)} {sol : α → ∀ i, 𝔼 (m i)}
    (hL : ∀ v i, Tendsto (fun a ↦ L a v i) F (𝓝 (Llim v i)))
    (hb : ∀ i, Tendsto (fun a ↦ b a i) F (𝓝 (blim i)))
    (hbij : Function.Bijective Llim)
    (hsol_eq : ∀ᶠ a in F, L a (sol a) = b a) :
    Tendsto sol F (𝓝 ((LinearEquiv.ofBijective Llim hbij).symm blim)) := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := fun i ↦ Fintype.ofFinite (m i)
  have hM := tendsto_blockOpToMatrix hL
  have hdet0 : (blockOpToMatrix Llim).det ≠ 0 :=
    (bijective_iff_det_blockOpToMatrix_ne_zero Llim).mp hbij
  have hev_bij : ∀ᶠ a in F, Function.Bijective (L a) :=
    tendsto_blockOp_eventually_bijective hL hbij
  have hinvM : Tendsto (fun a ↦ (blockOpToMatrix (L a))⁻¹) F (𝓝 (blockOpToMatrix Llim)⁻¹) :=
    tendsto_matrix_inv_of_det_ne_zero hM hdet0
  have hb' : Tendsto (fun a ↦ prodVecEquiv (ι := ι) (m := m) (b a)) F (𝓝 (prodVecEquiv blim)) :=
    (continuous_prodVecEquiv.tendsto _).comp (tendsto_pi_nhds.mpr hb)
  have hmul : Tendsto (fun a ↦ (blockOpToMatrix (L a))⁻¹ *ᵥ prodVecEquiv (b a)) F
      (𝓝 ((blockOpToMatrix Llim)⁻¹ *ᵥ prodVecEquiv blim)) := by
    refine tendsto_pi_nhds.mpr fun p ↦ ?_
    simp_rw [Matrix.mulVec, dotProduct]
    refine tendsto_finsetSum Finset.univ fun q _ ↦ ?_
    have h1 : Tendsto (fun a ↦ (blockOpToMatrix (L a))⁻¹ p q) F
        (𝓝 ((blockOpToMatrix Llim)⁻¹ p q)) :=
      (continuous_apply_apply p q).tendsto _ |>.comp hinvM
    have h2 : Tendsto (fun a ↦ prodVecEquiv (b a) q) F (𝓝 (prodVecEquiv blim q)) :=
      (continuous_apply q).tendsto _ |>.comp hb'
    exact h1.mul h2
  have hlim : Tendsto (fun a ↦ (prodVecEquiv (ι := ι) (m := m)).symm
      ((blockOpToMatrix (L a))⁻¹ *ᵥ prodVecEquiv (b a))) F
      (𝓝 ((LinearEquiv.ofBijective Llim hbij).symm blim)) := by
    rw [blockOpToMatrix_solve_eq Llim hbij blim]
    exact (continuous_prodVecEquiv_symm.tendsto _).comp hmul
  refine hlim.congr' ((hev_bij.and hsol_eq).mono fun a ⟨ha_bij, ha_eq⟩ ↦ ?_)
  have hsol_a : sol a = (LinearEquiv.ofBijective (L a) ha_bij).symm (b a) :=
    ((LinearEquiv.ofBijective (L a) ha_bij).symm_apply_eq.mpr ha_eq.symm).symm
  rw [hsol_a, blockOpToMatrix_solve_eq (L a) ha_bij (b a)]

end BlockOperators

/-! ### 2. Singular-Value Inverse Decay and Euclidean Linear-Map Convergence -/

section MatrixAndGaussianLimits

/-- Matrix-inverse decay from diverging minimum singular value: if the minimum singular value of
`M a : Matrix d d ℝ` tends to `+∞` along `F`, then `(M a)⁻¹` tends entrywise to `0` along `F`
(for both nonempty and empty index types `d`). -/
theorem inv_tendsto_zero_of_tendsto_minSingularValue {α d : Type*} [Fintype d] [DecidableEq d]
    {F : Filter α} {M : α → Matrix d d ℝ}
    (hσ : Tendsto (fun a ↦ (M a).minSingularValue) F atTop) :
    Tendsto (fun a ↦ (M a)⁻¹) F (𝓝 (0 : Matrix d d ℝ)) := by
  refine tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun s ↦ ?_
  by_cases hd : IsEmpty d
  · exact isEmptyElim r
  · rw [not_isEmpty_iff] at hd
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev_pos : ∀ᶠ a in F, 1 / ε < (M a).minSingularValue :=
      hσ.eventually (eventually_gt_atTop (1 / ε))
    refine hev_pos.mono fun a ha ↦ ?_
    have hσ_pos : 0 < (M a).minSingularValue := lt_trans (by positivity) ha
    have hinj : Function.Injective (M a).toEuclideanLin :=
      ((Matrix.minSingularValue_pos_iff (M a)).mp hσ_pos).2
    have hunit : IsUnit (M a).det := by
      rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
      intro u v huv
      have hu : (M a)ᴸ ((WithLp.equiv 2 (d → ℝ)).symm u) =
          (M a)ᴸ ((WithLp.equiv 2 (d → ℝ)).symm v) := by
        ext k
        change ((M a).toLpLin 2 2 (WithLp.toLp 2 u)).ofLp k =
          ((M a).toLpLin 2 2 (WithLp.toLp 2 v)).ofLp k
        rw [Matrix.ofLp_toLpLin, Matrix.ofLp_toLpLin]
        exact congr_fun huv k
      exact congrArg (fun x : 𝔼 d ↦ x.ofLp) (hinj hu)
    let y : 𝔼 d := (M a)⁻¹ᴸ (EuclideanSpace.single s 1)
    have hMy : (M a)ᴸ y = EuclideanSpace.single s 1 := by
      have hmul : (M a)ᴸ ((M a)⁻¹ᴸ (EuclideanSpace.single s 1)) =
          ((M a) * (M a)⁻¹)ᴸ (EuclideanSpace.single s 1) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      change (M a)ᴸ ((M a)⁻¹ᴸ (EuclideanSpace.single s 1)) = _
      rw [hmul, Matrix.mul_nonsing_inv (M a) hunit]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    have hnorm_y : (M a).minSingularValue * ‖y‖ ≤ 1 := by
      have hle := Matrix.minSingularValue_mul_norm_le (M a) y
      rw [hMy] at hle
      simpa using hle
    have h_entry : |(M a)⁻¹ r s| = |y r| := by
      have hyr : y r = (M a)⁻¹ r s := by
        change ((M a)⁻¹.toLpLin 2 2 (PiLp.single 2 s 1)).ofLp r = _
        rw [Matrix.ofLp_toLpLin]
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hyr]
    have hy_le : |y r| ≤ ‖y‖ := PiLp.norm_apply_le y r
    simp only [Real.dist_eq, Matrix.zero_apply, sub_zero, h_entry]
    calc |y r| ≤ ‖y‖ := hy_le
      _ < ε := by
        rw [one_div] at ha
        have : (M a).minSingularValue * ‖y‖ < (M a).minSingularValue * ε := by
          calc (M a).minSingularValue * ‖y‖ ≤ 1 := hnorm_y
            _ = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
            _ < (M a).minSingularValue * ε := mul_lt_mul_of_pos_right ha hε
        exact lt_of_mul_lt_mul_left this hσ_pos.le

/-- Pointwise convergence of the linear map `(M k)ᴸ x` when `M k → Mlim` entrywise. -/
lemma tendsto_toEuclideanLin_apply {α a b : Type*} [Fintype b] [DecidableEq b]
    {F : Filter α} {M : α → Matrix a b ℝ} {Mlim : Matrix a b ℝ} {x : 𝔼 b}
    (hM : Tendsto M F (𝓝 Mlim)) : Tendsto (fun k ↦ (M k)ᴸ x) F (𝓝 (Mlimᴸ x)) := by
  have hcont : Continuous (fun A : Matrix a b ℝ ↦ Aᴸ x) := by
    change Continuous (fun A : Matrix a b ℝ ↦
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : a ↦ ℝ)).symm (A *ᵥ x.ofLp))
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : a ↦ ℝ)).symm.continuous.comp
      (continuous_id.matrix_mulVec continuous_const)
  exact (hcont.tendsto _).comp hM

/-- Joint convergence of matrix-vector products `(M k)ᴸ (v k)` when `M k → Mlim` entrywise and
`v k → vlim` in `EuclideanSpace ℝ b`. -/
lemma tendsto_toEuclideanLin_mul {α a b : Type*} [Fintype b] [DecidableEq b]
    {F : Filter α} {M : α → Matrix a b ℝ} {Mlim : Matrix a b ℝ}
    {v : α → 𝔼 b} {vlim : 𝔼 b}
    (hM : Tendsto M F (𝓝 Mlim)) (hv : Tendsto v F (𝓝 vlim)) :
    Tendsto (fun k ↦ (M k)ᴸ (v k)) F (𝓝 (Mlimᴸ vlim)) := by
  let ea := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : a ↦ ℝ)).symm
  have hpi : Tendsto (fun k r ↦ (M k *ᵥ (v k).ofLp) r) F
      (𝓝 (fun r ↦ (Mlim *ᵥ vlim.ofLp) r)) := by
    refine tendsto_pi_nhds.mpr fun r ↦ ?_
    simp_rw [Matrix.mulVec, dotProduct]
    refine tendsto_finsetSum Finset.univ fun q _ ↦ ?_
    have hA : Tendsto (fun k ↦ M k r q) F (𝓝 (Mlim r q)) :=
      (continuous_apply_apply r q).tendsto _ |>.comp hM
    have hw : Tendsto (fun k ↦ (v k).ofLp q) F (𝓝 (vlim.ofLp q)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) q).continuous.tendsto _ |>.comp hv
    exact hA.mul hw
  have heq : (fun k ↦ (M k)ᴸ (v k)) = fun k ↦ ea (fun r ↦ (M k *ᵥ (v k).ofLp) r) := by
    funext k; ext r
    change ((M k).toLpLin 2 2 (v k)).ofLp r = _
    rw [Matrix.ofLp_toLpLin]; rfl
  have heq_lim : Mlimᴸ vlim = ea (fun r ↦ (Mlim *ᵥ vlim.ofLp) r) := by
    ext r
    change (Mlim.toLpLin 2 2 vlim).ofLp r = _
    rw [Matrix.ofLp_toLpLin]; rfl
  rw [heq, heq_lim]
  exact (ea.continuous.tendsto _).comp hpi

/-- Convergence of matrices `M k → Mlim` deduced from convergence on standard Euclidean basis
vectors `EuclideanSpace.single r 1`. -/
lemma tendsto_matrix_of_toEuclideanLin_single {α : Type*} {F : Filter α} {a b : Type*}
    [Fintype b] [DecidableEq b] {M : α → Matrix a b ℝ} {Mlim : Matrix a b ℝ}
    (h : ∀ r : b, Tendsto (fun k ↦ (M k)ᴸ (EuclideanSpace.single r 1)) F
      (𝓝 (Mlimᴸ (EuclideanSpace.single r 1)))) :
    Tendsto M F (𝓝 Mlim) := by
  refine tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ ?_
  have hcoord : ∀ N : Matrix a b ℝ, N p q = (Nᴸ (EuclideanSpace.single q 1)) p := fun N ↦ by
    change N p q = ((N.toLpLin 2 2 (PiLp.single 2 q 1)).ofLp p)
    rw [Matrix.ofLp_toLpLin]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  simp_rw [hcoord]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) p).continuous.tendsto _).comp (h q)

/-- Weak convergence of multivariate Gaussian distributions in `ProbabilityMeasure` along
convergent means and positive-semidefinite covariance matrices. -/
theorem tendsto_probMeasure_gaussian {α : Type*} {F : Filter α} {d : Type*} [Fintype d]
    [DecidableEq d] {μ : α → 𝔼 d} {μlim : 𝔼 d} {S : α → Matrix d d ℝ} {Slim : Matrix d d ℝ}
    (hμ : Tendsto μ F (𝓝 μlim)) (hS : Tendsto S F (𝓝 Slim))
    (hS_psd : ∀ k, (S k).PosSemidef) (hSlim_psd : Slim.PosSemidef) :
    Tendsto (fun k ↦ (multivariateGaussian (μ k) (S k)).toProbabilityMeasure) F
      (𝓝 ((multivariateGaussian μlim Slim).toProbabilityMeasure)) := by
  let Ssub : α → {M : Matrix d d ℝ // M.PosSemidef} := fun k ↦ ⟨S k, hS_psd k⟩
  let Slim_sub : {M : Matrix d d ℝ // M.PosSemidef} := ⟨Slim, hSlim_psd⟩
  have hSsub : Tendsto Ssub F (𝓝 Slim_sub) := tendsto_subtype_rng.mpr hS
  have hpair : Tendsto (fun k ↦ (μ k, Ssub k)) F (𝓝 (μlim, Slim_sub)) := hμ.prodMk_nhds hSsub
  simpa only [Function.comp_def] using
    (TauCeti.Probability.continuous_multivariateGaussian.tendsto (μlim, Slim_sub)).comp hpair

/-- Convergence of the unregularized stage linear value recursion core appearing in `stepz` when
the value terms `(Znext, znext)` and feedback controls `(K, κ)` converge. -/
theorem tendsto_stepz_core {α ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*} [Fintype nx]
    [DecidableEq nx] {m : ι → Type*} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    {F : Filter α} (G : ClosedLoopKLLQGGame ι T nx m) (i : ι) (t : Fin (T + 1))
    {Znext : α → Matrix nx nx ℝ} {Zlim : Matrix nx nx ℝ}
    {znext : α → 𝔼 nx} {zlim : 𝔼 nx}
    {K : α → ∀ j, Matrix (m j) nx ℝ} {Klim : ∀ j, Matrix (m j) nx ℝ}
    {κ : α → ∀ j, 𝔼 (m j)} {κlim : ∀ j, 𝔼 (m j)}
    (hZ : Tendsto Znext F (𝓝 Zlim)) (hz : Tendsto znext F (𝓝 zlim))
    (hK : ∀ j, Tendsto (fun k ↦ K k j) F (𝓝 (Klim j)))
    (hκ : ∀ j, Tendsto (fun k ↦ κ k j) F (𝓝 (κlim j))) :
    Tendsto (fun k ↦ ∑ j, ((K k j)ᵀ * G.R i j t)ᴸ (κ k j) +
        (closedLoopA G t (K k))ᵀᴸ (znext k + (Znext k)ᴸ (closedLoopDrift G t (κ k)))) F
      (𝓝 (∑ j, ((Klim j)ᵀ * G.R i j t)ᴸ (κlim j) +
        (closedLoopA G t Klim)ᵀᴸ (zlim + Zlimᴸ (closedLoopDrift G t κlim)))) := by
  have hF : Tendsto (fun k ↦ closedLoopA G t (K k)) F (𝓝 (closedLoopA G t Klim)) := by
    simp_rw [closedLoopA_def]
    exact tendsto_const_nhds.sub (tendsto_finsetSum Finset.univ fun j _ ↦
      tendsto_matrix_mul tendsto_const_nhds (hK j))
  have hDrift : Tendsto (fun k ↦ closedLoopDrift G t (κ k)) F (𝓝 (closedLoopDrift G t κlim)) := by
    simp_rw [closedLoopDrift_def]
    exact (tendsto_finsetSum Finset.univ fun j _ ↦
      ((G.B j t)ᴸ.toContinuousLinearMap.continuous.tendsto _).comp (hκ j)).neg
  have hRsum : Tendsto (fun k ↦ ∑ j, ((K k j)ᵀ * G.R i j t)ᴸ (κ k j)) F
      (𝓝 (∑ j, ((Klim j)ᵀ * G.R i j t)ᴸ (κlim j))) :=
    tendsto_finsetSum Finset.univ fun j _ ↦
      tendsto_toEuclideanLin_mul
        (tendsto_matrix_mul ((continuous_id.matrix_transpose.tendsto _).comp (hK j))
          tendsto_const_nhds)
        (hκ j)
  have hFz : Tendsto (fun k ↦ (closedLoopA G t (K k))ᵀᴸ
      (znext k + (Znext k)ᴸ (closedLoopDrift G t (κ k)))) F
      (𝓝 ((closedLoopA G t Klim)ᵀᴸ (zlim + Zlimᴸ (closedLoopDrift G t κlim)))) :=
    tendsto_toEuclideanLin_mul ((continuous_id.matrix_transpose.tendsto _).comp hF)
      (hz.add (tendsto_toEuclideanLin_mul hZ hDrift))
  exact hRsum.add hFz

end MatrixAndGaussianLimits

end Papers.arxiv_2402_14174
