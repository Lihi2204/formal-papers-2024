module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. B. Aleksandrov, V. V. Peller,
   "Triangular projection on $\boldsymbol{S}_p,~0<p<1$, as $\boldsymbol{p}$ approaches 1",
   arXiv:2402.08045, https://arxiv.org/abs/2402.08045. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.08045/README.md.
-/

public import Papers.arxiv_2402_08045.SchattenQuasiNorm
public import TauCeti.Analysis.Fourier.Hardy.Hankel.Classical

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Infinite-Dimensional Schatten $p$-Quasinorms, Infinite Schur Multipliers, and Block Projections

This module extends the finite-dimensional Schatten–von Neumann framework of
`Papers.«arxiv-2402.08045».SchattenQuasiNorm` to Hilbert-space operators, infinite Schur
multipliers on $\ell^2(\mathbb{N}, \mathbb{C})$, finite-rank classical Hankel operators on
Hardy space, and operator-valued block triangular projections $\mathcal{P}_n^{\mathcal{K}}$.

## Main declarations

* `Papers.«arxiv-2402.08045».schattenQuasiGauge_rpow_add_le`,
  `Papers.«arxiv-2402.08045».schattenQuasiGauge_rpow_sum_le`:
  Infinite-dimensional Rotfel'd $p$-triangle inequality
  $\|S + T\|_{\mathbf{S}_p}^p \le \|S\|_{\mathbf{S}_p}^p + \|T\|_{\mathbf{S}_p}^p$ for
  $0 < p \le 1$ on `ContinuousLinearMap.schattenQuasiGauge`.
* `Papers.«arxiv-2402.08045».finToLp2`, `Papers.«arxiv-2402.08045».lp2ToFin`,
  `Papers.«arxiv-2402.08045».embedMatrixCLM`,
  `Papers.«arxiv-2402.08045».schattenQuasiGauge_embedMatrixCLM`,
  `Papers.«arxiv-2402.08045».schattenQuasiGauge_classicalHankel_eq_of_fourierCoeff_eq_zero`:
  Isometric embedding of $M_n(\mathbb{C})$ into $\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$
  preserving `schattenQuasiGauge`, and bridge to `TauCeti.classicalHankel`.
* `Papers.«arxiv-2402.08045».HasMatrixSchurProduct`,
  `Papers.«arxiv-2402.08045».IsInfSchurMultiplier`,
  `Papers.«arxiv-2402.08045».infSchurMultiplierPNorm`,
  `Papers.«arxiv-2402.08045».infAntiTriangularMask`,
  `Papers.«arxiv-2402.08045».infSchurMultiplierPNorm_infAntiTriangularMask`:
  Infinite Schur multipliers on $\mathbf{S}_p(\ell^2(\mathbb{N}, \mathbb{C}))$ and the
  identification $\|\Delta_n\|_{\mathfrak{M}_p} = \|\chi_n\|_{\mathfrak{M}_p}$.
* `Papers.«arxiv-2402.08045».blockSingle`, `Papers.«arxiv-2402.08045».blockProj`,
  `Papers.«arxiv-2402.08045».blockUpperTriangularProj`,
  `Papers.«arxiv-2402.08045».blockTransformerPNorm`,
  `Papers.«arxiv-2402.08045».blockTransformerPNorm_blockUpperTriangularProj_eq`:
  Block upper triangular projection $\mathcal{P}_n^{\mathcal{K}}$ on
  $\bigoplus_{j=1}^n \mathcal{K}$ and the Section 7 Remark identity
  $\|\mathcal{P}_n^{\mathcal{K}}\|_{\mathbf{S}_p \to \mathbf{S}_p} =
  \|\mathcal{P}_n\|_{\mathbf{S}_p \to \mathbf{S}_p}$ for $0 < p \le 1$.

## Source correspondence

Corresponds to `treugol_proektor_p-1.tex`, Section 1
(`\label{In}`, lines 139–196), Section 4 (`\label{Gankeli}`, lines 398–405), and the Remark at
the end of Section 7 (`\label{Osnova}`, lines 842–847).

## Formalization notes

None.
-/

namespace Papers.arxiv_2402_08045

public section
noncomputable section

open Filter Set Topology InnerProductSpace
open scoped Matrix ENNReal NNReal InnerProductSpace BigOperators

/-! ### Part 1: Infinite-Dimensional Rotfel'd $p$-Triangle Inequality ($0 < p \le 1$) -/

section InfiniteRotfeld

/-- The $p$-th power of `ContinuousLinearMap.schattenQuasiGauge p T` equals the $p$-power sum of
the singular values of `T` for all $p > 0$. -/
theorem schattenQuasiGauge_rpow_eq_tsum {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    {p : ℝ} (hp : 0 < p) (T : E →L[ℂ] F) :
    T.schattenQuasiGauge p ^ p = ∑' n : ℕ, (T.singularValue n : ℝ≥0∞) ^ p := by
  rw [ContinuousLinearMap.schattenQuasiGauge_of_pos hp, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one]

private lemma norm_le_one_enorm {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] {A : E →L[ℂ] F} (hA : ‖A‖ ≤ 1) :
    ‖A‖ₑ ≤ 1 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hA

private lemma schattenQuasiGauge_comp_comp_le_of_norm_le_one {E F G H : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    [SeminormedAddCommGroup G] [NormedSpace ℂ G]
    [SeminormedAddCommGroup H] [NormedSpace ℂ H]
    {p : ℝ} (hp : 0 < p) {A : G →L[ℂ] H} {T : F →L[ℂ] G} {B : E →L[ℂ] F}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    (A ∘L T ∘L B).schattenQuasiGauge p ≤ T.schattenQuasiGauge p := by
  refine (ContinuousLinearMap.schattenQuasiGauge_comp_comp_le hp A T B).trans ?_
  calc ‖A‖ₑ * T.schattenQuasiGauge p * ‖B‖ₑ
      ≤ 1 * T.schattenQuasiGauge p * 1 := by
        gcongr
        · exact norm_le_one_enorm hA
        · exact norm_le_one_enorm hB
    _ = T.schattenQuasiGauge p := by simp

private def eucCastLE {d m : ℕ} (h : d ≤ m) :
    EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m) where
  toLinearMap :=
    { toFun := fun x ↦ WithLp.toLp 2
        (fun j : Fin m ↦ if hj : (j : ℕ) < d then x.ofLp ⟨j, hj⟩ else 0)
      map_add' := fun x y ↦ by
        ext j; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext j; simp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  norm_map' := fun x ↦ by
    have hsq : ‖WithLp.toLp 2 (fun j : Fin m ↦
        if hj : (j : ℕ) < d then x.ofLp ⟨j, hj⟩ else 0)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hzero : ∀ j ∈ (Finset.univ : Finset (Fin m)),
          j ∉ Finset.univ.image (Fin.castLE h) →
          ‖if hj : (j : ℕ) < d then x.ofLp ⟨j, hj⟩ else 0‖ ^ 2 = 0 := fun j _ hj ↦ by
        have hnd : ¬ (j : ℕ) < d := fun hlt ↦
          hj (Finset.mem_image.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hnd]
      change (∑ j : Fin m, ‖if hj : (j : ℕ) < d then x.ofLp ⟨j, hj⟩ else 0‖ ^ 2) = _
      rw [← Finset.sum_subset (Finset.subset_univ _) hzero,
        Finset.sum_image (f := fun j : Fin m ↦
            ‖if hj : (j : ℕ) < d then x.ofLp ⟨j, hj⟩ else 0‖ ^ 2)
          (fun a _ b _ hab ↦ Fin.castLE_injective h hab)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.isLt]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def eucTruncLE {d m : ℕ} (h : d ≤ m) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 2 (fun i : Fin d ↦ y.ofLp (Fin.castLE h i))
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
    1 (fun y ↦ by
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (fun i : Fin d ↦ y.ofLp (Fin.castLE h i))‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        change (∑ i : Fin d, ‖y.ofLp (Fin.castLE h i)‖ ^ 2) ≤ _
        calc ∑ i : Fin d, ‖y.ofLp (Fin.castLE h i)‖ ^ 2
            = ∑ j ∈ Finset.univ.image (Fin.castLE h), ‖y.ofLp j‖ ^ 2 :=
              (Finset.sum_image (f := fun j : Fin m ↦ ‖y.ofLp j‖ ^ 2)
                (fun a _ b _ hab ↦ Fin.castLE_injective h hab)).symm
          _ ≤ ∑ j : Fin m, ‖y.ofLp j‖ ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)

private lemma norm_eucTruncLE_le {d m : ℕ} (h : d ≤ m) : ‖eucTruncLE h‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma eucTruncLE_comp_eucCastLE {d m : ℕ} (h : d ≤ m) :
    eucTruncLE h ∘L (eucCastLE h).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d)) := by
  ext x i
  simp [eucTruncLE, eucCastLE]

private lemma schattenQuasiGauge_rpow_add_le_of_finiteDimensional {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (A B : U →L[ℂ] V) :
    (A + B).schattenQuasiGauge p ^ p ≤
      A.schattenQuasiGauge p ^ p + B.schattenQuasiGauge p ^ p := by
  set dU := Module.finrank ℂ U
  set dV := Module.finrank ℂ V
  set m := max dU dV
  have hU : dU ≤ m := le_max_left _ _
  have hV : dV ≤ m := le_max_right _ _
  let bU := stdOrthonormalBasis ℂ U
  let bV := stdOrthonormalBasis ℂ V
  let mid : (U →L[ℂ] V) → (EuclideanSpace ℂ (Fin dU) →L[ℂ] EuclideanSpace ℂ (Fin dV)) :=
    fun X ↦ bV.repr.toLinearIsometry.toContinuousLinearMap ∘L X ∘L
      bU.repr.symm.toLinearIsometry.toContinuousLinearMap
  let emb : (U →L[ℂ] V) → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) :=
    fun X ↦ (eucCastLE hV).toContinuousLinearMap ∘L (mid X ∘L eucTruncLE hU)
  have hemb_gauge : ∀ X : U →L[ℂ] V, (emb X).schattenQuasiGauge p = X.schattenQuasiGauge p := by
    intro X
    have hmid : (mid X).schattenQuasiGauge p = X.schattenQuasiGauge p :=
      ContinuousLinearMap.schattenQuasiGauge_comp_linearIsometryEquiv p X bU.repr.symm bV.repr
    refine le_antisymm ?_ ?_
    · rw [← hmid]
      exact schattenQuasiGauge_comp_comp_le_of_norm_le_one hp0
        (eucCastLE hV).norm_toContinuousLinearMap_le (norm_eucTruncLE_le hU)
    · rw [← hmid]
      have hback : mid X = eucTruncLE hV ∘L emb X ∘L (eucCastLE hU).toContinuousLinearMap := by
        refine ContinuousLinearMap.ext fun x ↦ ?_
        have h1 : ∀ z, eucTruncLE hV ((eucCastLE hV) z) = z := fun z ↦
          ContinuousLinearMap.ext_iff.mp (eucTruncLE_comp_eucCastLE hV) z
        have h2 : ∀ z, eucTruncLE hU ((eucCastLE hU) z) = z := fun z ↦
          ContinuousLinearMap.ext_iff.mp (eucTruncLE_comp_eucCastLE hU) z
        simp only [emb, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          h1, h2]
      rw [hback]
      exact schattenQuasiGauge_comp_comp_le_of_norm_le_one hp0
        (norm_eucTruncLE_le hV) (eucCastLE hU).norm_toContinuousLinearMap_le
  let toMat : (U →L[ℂ] V) → Matrix (Fin m) (Fin m) ℂ :=
    fun X ↦ Matrix.toEuclideanLin.symm (emb X).toLinearMap
  have htoMat_add : toMat (A + B) = toMat A + toMat B := by
    have hemb_add : emb (A + B) = emb A + emb B := by
      ext x; simp [emb, mid]
    simp only [toMat, hemb_add, ContinuousLinearMap.toLinearMap_add, map_add]
  have htoMat_gauge : ∀ X : U →L[ℂ] V,
      X.schattenQuasiGauge p = ENNReal.ofReal (Matrix.schattenNorm p (toMat X)) := by
    intro X
    rw [← hemb_gauge X, ← schattenQuasiGauge_toEuclideanLin_eq hp0 (toMat X)]
    congr 1
    ext x
    simp [toMat]
  rw [htoMat_gauge (A + B), htoMat_gauge A, htoMat_gauge B, htoMat_add,
    ENNReal.ofReal_rpow_of_nonneg (Matrix.schattenNorm_nonneg p (toMat A + toMat B)) hp0.le,
    ENNReal.ofReal_rpow_of_nonneg (Matrix.schattenNorm_nonneg p (toMat A)) hp0.le,
    ENNReal.ofReal_rpow_of_nonneg (Matrix.schattenNorm_nonneg p (toMat B)) hp0.le,
    ← ENNReal.ofReal_add (Real.rpow_nonneg (Matrix.schattenNorm_nonneg p (toMat A)) p)
      (Real.rpow_nonneg (Matrix.schattenNorm_nonneg p (toMat B)) p)]
  exact ENNReal.ofReal_le_ofReal (schattenNorm_rpow_add_le hp0 hp1 (toMat A) (toMat B))

private lemma schattenQuasiGauge_rpow_add_le_of_factor {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (U : Submodule ℂ E) [FiniteDimensional ℂ U]
    (V : Submodule ℂ F) [FiniteDimensional ℂ V]
    {A B : E →L[ℂ] F}
    (hAU : ∀ x ∈ Uᗮ, A x = 0) (hAV : ∀ x, A x ∈ V)
    (hBU : ∀ x ∈ Uᗮ, B x = 0) (hBV : ∀ x, B x ∈ V) :
    (A + B).schattenQuasiGauge p ^ p ≤
      A.schattenQuasiGauge p ^ p + B.schattenQuasiGauge p ^ p := by
  have : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let comp : (E →L[ℂ] F) → (U →L[ℂ] V) :=
    fun X ↦ V.orthogonalProjectionOnto ∘L X ∘L U.subtypeL
  have hcomp_eq : ∀ {X : E →L[ℂ] F}, (∀ x ∈ Uᗮ, X x = 0) → (∀ x, X x ∈ V) →
      X = V.subtypeL ∘L comp X ∘L U.orthogonalProjectionOnto := by
    intro X hXU hXV
    ext x
    simp only [comp, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.subtype_apply]
    have hx_orth : x - (U.orthogonalProjectionOnto x : E) ∈ Uᗮ :=
      Submodule.sub_starProjection_mem_orthogonal x
    have hXsub : X x = X (U.orthogonalProjectionOnto x : E) := by
      have h0 : X (x - (U.orthogonalProjectionOnto x : E)) = 0 := hXU _ hx_orth
      rw [map_sub, sub_eq_zero] at h0; exact h0
    rw [hXsub]
    have hmem : X (U.orthogonalProjectionOnto x : E) ∈ V := hXV _
    exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      ⟨X (U.orthogonalProjectionOnto x : E), hmem⟩).symm
  have hgauge_eq : ∀ {X : E →L[ℂ] F}, (∀ x ∈ Uᗮ, X x = 0) → (∀ x, X x ∈ V) →
      X.schattenQuasiGauge p = (comp X).schattenQuasiGauge p := by
    intro X hXU hXV
    refine le_antisymm ?_ ?_
    · conv_lhs => rw [hcomp_eq hXU hXV]
      exact schattenQuasiGauge_comp_comp_le_of_norm_le_one hp0
        V.subtypeₗᵢ.norm_toContinuousLinearMap_le U.orthogonalProjectionOnto_norm_le
    · exact schattenQuasiGauge_comp_comp_le_of_norm_le_one hp0
        V.orthogonalProjectionOnto_norm_le U.subtypeₗᵢ.norm_toContinuousLinearMap_le
  have hABU : ∀ x ∈ Uᗮ, (A + B) x = 0 := fun x hx ↦ by simp [hAU x hx, hBU x hx]
  have hABV : ∀ x, (A + B) x ∈ V := fun x ↦ V.add_mem (hAV x) (hBV x)
  have hcomp_add : comp (A + B) = comp A + comp B := by
    ext x; simp [comp]
  rw [hgauge_eq hABU hABV, hgauge_eq hAU hAV, hgauge_eq hBU hBV, hcomp_add]
  exact schattenQuasiGauge_rpow_add_le_of_finiteDimensional hp0 hp1 (comp A) (comp B)

private lemma norm_sum_rankOne_orthonormal_le_one {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {e : ι → E} (he : Orthonormal ℂ e) (s : Finset ι) :
    ‖∑ i ∈ s, InnerProductSpace.rankOne ℂ (e i) (e i)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖(∑ i ∈ s, InnerProductSpace.rankOne ℂ (e i) (e i)) x‖ ^ 2 =
      ∑ i ∈ s, ‖⟪e i, x⟫_ℂ‖ ^ 2 := by
    simp only [sum_apply, InnerProductSpace.rankOne_apply]
    have hinner : ((‖∑ i ∈ s, ⟪e i, x⟫_ℂ • e i‖ ^ 2 : ℝ) : ℂ) =
        ∑ i ∈ s, ((‖⟪e i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      have hself : ((‖∑ i ∈ s, ⟪e i, x⟫_ℂ • e i‖ ^ 2 : ℝ) : ℂ) =
          ⟪∑ i ∈ s, ⟪e i, x⟫_ℂ • e i, ∑ i ∈ s, ⟪e i, x⟫_ℂ • e i⟫_ℂ := by
        simp [inner_self_eq_norm_sq_to_K]
      rw [hself, sum_inner]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · have hie : ⟪e i, e i⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, he.1 i]
        rw [inner_smul_left, inner_smul_right, hie, mul_one, Complex.conj_mul', Complex.ofReal_pow]
      · intro j _ hji
        rw [inner_smul_left, inner_smul_right, he.inner_eq_zero hji.symm, mul_zero, mul_zero]
      · intro hni; exact (hni hi).elim
    have hre := congrArg Complex.re hinner
    simpa only [Complex.ofReal_re, Complex.re_sum] using hre
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq.le.trans (he.sum_inner_products_le x))

private lemma partialSum_schattenQuasiGauge_le {E F ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {p : ℝ} (hp0 : 0 < p) {T : E →L[ℂ] F} {e : ι → E} {f : ι → F} {σ : ι → ℝ}
    (he : Orthonormal ℂ e)
    (hsum : HasSum (fun i ↦ (σ i : ℂ) • InnerProductSpace.rankOne ℂ (f i) (e i)) T)
    (s : Finset ι) :
    (∑ i ∈ s, (σ i : ℂ) • InnerProductSpace.rankOne ℂ (f i) (e i)).schattenQuasiGauge p ≤
      T.schattenQuasiGauge p := by
  classical
  have hTe : ∀ i : ι, T (e i) = (σ i : ℂ) • f i := by
    intro i
    have heval := (ContinuousLinearMap.apply ℂ F (e i)).hasSum hsum
    simp only [ContinuousLinearMap.apply_apply] at heval
    have hterm : (fun k : ι ↦ ((σ k : ℂ) • InnerProductSpace.rankOne ℂ (f k) (e k)) (e i)) =
        fun k : ι ↦ if k = i then (σ i : ℂ) • f i else 0 := by
      ext k
      by_cases hki : k = i
      · subst hki
        simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, he.1 k]
      · simp [hki, InnerProductSpace.rankOne_apply, he.inner_eq_zero hki]
    rw [hterm] at heval
    exact heval.unique (hasSum_ite_eq i ((σ i : ℂ) • f i))
  let Q : E →L[ℂ] E := ∑ i ∈ s, InnerProductSpace.rankOne ℂ (e i) (e i)
  have hcomp : ∑ i ∈ s, (σ i : ℂ) • InnerProductSpace.rankOne ℂ (f i) (e i) = T ∘L Q := by
    ext x
    simp only [Q, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
      InnerProductSpace.rankOne_apply, map_sum, map_smul, hTe]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_comm]
  rw [hcomp]
  refine (ContinuousLinearMap.schattenQuasiGauge_comp_le_right hp0 T Q).trans ?_
  calc T.schattenQuasiGauge p * ‖Q‖ₑ
      ≤ T.schattenQuasiGauge p * 1 := by
        gcongr
        exact norm_le_one_enorm (norm_sum_rankOne_orthonormal_le_one he s)
    _ = T.schattenQuasiGauge p := mul_one _

/-- **Infinite-dimensional Rotfel'd $p$-triangle inequality ($0 < p \le 1$).**
For any complex Hilbert spaces `E`, `F`, $0 < p \le 1$, and bounded linear operators
$S, T : E \to F$,
$$\|S + T\|_{\mathbf{S}_p}^p \le \|S\|_{\mathbf{S}_p}^p + \|T\|_{\mathbf{S}_p}^p$$
in `ℝ≥0∞`. -/
theorem schattenQuasiGauge_rpow_add_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (S T : E →L[ℂ] F) :
    (S + T).schattenQuasiGauge p ^ p ≤
      S.schattenQuasiGauge p ^ p + T.schattenQuasiGauge p ^ p := by
  by_cases hS : S.MemSchatten p
  · by_cases hT : T.MemSchatten p
    · obtain ⟨ιS, eS, fS, σS, _, heS, _, _, _, hsumS, _⟩ :=
        hS.isCompactOperator.exists_orthonormal_hasSum_rankOne
      obtain ⟨ιT, eT, fT, σT, _, heT, _, _, _, hsumT, _⟩ :=
        hT.isCompactOperator.exists_orthonormal_hasSum_rankOne
      let S_part : Finset ιS → E →L[ℂ] F :=
        fun s ↦ ∑ i ∈ s, (σS i : ℂ) • InnerProductSpace.rankOne ℂ (fS i) (eS i)
      let T_part : Finset ιT → E →L[ℂ] F :=
        fun t ↦ ∑ j ∈ t, (σT j : ℂ) • InnerProductSpace.rankOne ℂ (fT j) (eT j)
      set C : ℝ≥0∞ := (S.schattenQuasiGauge p ^ p + T.schattenQuasiGauge p ^ p) ^ (1 / p)
      have hpart_le : ∀ st : Finset ιS × Finset ιT,
          (S_part st.1 + T_part st.2).schattenQuasiGauge p ≤ C := by
        intro ⟨s, t⟩
        let U : Submodule ℂ E :=
          Submodule.span ℂ ((eS '' (s : Set ιS)) ∪ (eT '' (t : Set ιT)))
        let V : Submodule ℂ F :=
          Submodule.span ℂ ((fS '' (s : Set ιS)) ∪ (fT '' (t : Set ιT)))
        have : FiniteDimensional ℂ U :=
          FiniteDimensional.span_of_finite ℂ
            ((s.finite_toSet.image eS).union (t.finite_toSet.image eT))
        have : FiniteDimensional ℂ V :=
          FiniteDimensional.span_of_finite ℂ
            ((s.finite_toSet.image fS).union (t.finite_toSet.image fT))
        have hSU : ∀ x ∈ Uᗮ, S_part s x = 0 := fun x hx ↦ by
          simp only [S_part, sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hmem : eS i ∈ U :=
            Submodule.subset_span (Or.inl ⟨i, Finset.mem_coe.mpr hi, rfl⟩)
          rw [(Submodule.mem_orthogonal U x).mp hx (eS i) hmem, zero_smul, smul_zero]
        have hTU : ∀ x ∈ Uᗮ, T_part t x = 0 := fun x hx ↦ by
          simp only [T_part, sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hmem : eT j ∈ U :=
            Submodule.subset_span (Or.inr ⟨j, Finset.mem_coe.mpr hj, rfl⟩)
          rw [(Submodule.mem_orthogonal U x).mp hx (eT j) hmem, zero_smul, smul_zero]
        have hSV : ∀ x, S_part s x ∈ V := fun x ↦ by
          simp only [S_part, sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
          exact V.sum_mem fun i hi ↦ V.smul_mem _ (V.smul_mem _
            (Submodule.subset_span (Or.inl ⟨i, Finset.mem_coe.mpr hi, rfl⟩)))
        have hTV : ∀ x, T_part t x ∈ V := fun x ↦ by
          simp only [T_part, sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
          exact V.sum_mem fun j hj ↦ V.smul_mem _ (V.smul_mem _
            (Submodule.subset_span (Or.inr ⟨j, Finset.mem_coe.mpr hj, rfl⟩)))
        have hpow : (S_part s + T_part t).schattenQuasiGauge p ^ p ≤
            S.schattenQuasiGauge p ^ p + T.schattenQuasiGauge p ^ p := by
          refine (schattenQuasiGauge_rpow_add_le_of_factor hp0 hp1 U V hSU hSV hTU hTV).trans
            (add_le_add ?_ ?_)
          · exact ENNReal.rpow_le_rpow
              (partialSum_schattenQuasiGauge_le hp0 heS hsumS s) hp0.le
          · exact ENNReal.rpow_le_rpow
              (partialSum_schattenQuasiGauge_le hp0 heT hsumT t) hp0.le
        have hinv := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hp0.le)
        rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hinv
      have hS_tend : Tendsto S_part atTop (𝓝 S) := by
        simpa [HasSum, SummationFilter.unconditional_filter, S_part] using hsumS
      have hT_tend : Tendsto T_part atTop (𝓝 T) := by
        simpa [HasSum, SummationFilter.unconditional_filter, T_part] using hsumT
      have htend : Tendsto (fun st : Finset ιS × Finset ιT ↦ S_part st.1 + T_part st.2)
          ((atTop : Filter (Finset ιS)) ×ˢ (atTop : Filter (Finset ιT))) (𝓝 (S + T)) :=
        (hS_tend.comp tendsto_fst).add (hT_tend.comp tendsto_snd)
      have hle : (S + T).schattenQuasiGauge p ≤ C :=
        ((ContinuousLinearMap.lowerSemicontinuous_schattenQuasiGauge hp0).isClosed_preimage C
          |>.mem_of_tendsto htend (Eventually.of_forall hpart_le))
      have hback := ENNReal.rpow_le_rpow hle hp0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hback
    · have hT_top : T.schattenQuasiGauge p = ⊤ := by
        by_contra hne
        exact hT ((ContinuousLinearMap.memSchatten_iff_schattenQuasiGauge_lt_top p T).mpr
          (lt_top_iff_ne_top.mpr hne))
      rw [hT_top, ENNReal.top_rpow_of_pos hp0, add_top]; exact le_top
  · have hS_top : S.schattenQuasiGauge p = ⊤ := by
      by_contra hne
      exact hS ((ContinuousLinearMap.memSchatten_iff_schattenQuasiGauge_lt_top p S).mpr
        (lt_top_iff_ne_top.mpr hne))
    rw [hS_top, ENNReal.top_rpow_of_pos hp0, top_add]; exact le_top

/-- Finite-sum infinite-dimensional Rotfel'd $p$-triangle inequality for $0 < p \le 1$. -/
theorem schattenQuasiGauge_rpow_sum_le {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (s : Finset ι) (f : ι → E →L[ℂ] F) :
    (∑ i ∈ s, f i).schattenQuasiGauge p ^ p ≤ ∑ i ∈ s, (f i).schattenQuasiGauge p ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [ContinuousLinearMap.schattenQuasiGauge_zero hp0, ENNReal.zero_rpow_of_pos hp0]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (schattenQuasiGauge_rpow_add_le hp0 hp1 (f a) (∑ i ∈ s, f i)).trans
      (add_le_add_right ih _)

/-- Real-valued infinite-dimensional Rotfel'd $p$-triangle inequality for $S, T \in \mathbf{S}_p$
and $0 < p \le 1$. -/
theorem schattenQuasiGauge_toReal_rpow_add_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {S T : E →L[ℂ] F}
    (hS : S.MemSchatten p) (hT : T.MemSchatten p) :
    ((S + T).schattenQuasiGauge p).toReal ^ p ≤
      (S.schattenQuasiGauge p).toReal ^ p + (T.schattenQuasiGauge p).toReal ^ p := by
  have hS_ne : S.schattenQuasiGauge p ≠ ⊤ :=
    ((ContinuousLinearMap.memSchatten_iff_schattenQuasiGauge_lt_top p S).mp hS).ne
  have hT_ne : T.schattenQuasiGauge p ≠ ⊤ :=
    ((ContinuousLinearMap.memSchatten_iff_schattenQuasiGauge_lt_top p T).mp hT).ne
  have h1 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_nonneg hp0.le hS_ne,
      ENNReal.rpow_ne_top_of_nonneg hp0.le hT_ne⟩)
    (schattenQuasiGauge_rpow_add_le hp0 hp1 S T)
  rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg hp0.le hS_ne)
    (ENNReal.rpow_ne_top_of_nonneg hp0.le hT_ne)] at h1
  simpa only [ENNReal.toReal_rpow] using h1

end InfiniteRotfeld

/-! ### Part 2: Finite Matrix Embedding into $\ell^2(\mathbb{N}, \mathbb{C})$ and Classical Hankel
Bridge -/

section MatrixEmbeddingAndHankel

private lemma two_toReal_eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num

private lemma lp_two_norm_sq {α : Type*} {G : α → Type*} [∀ a, NormedAddCommGroup (G a)]
    (z : lp G 2) : ‖z‖ ^ 2 = ∑' a, ‖z a‖ ^ 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  simpa [two_toReal_eq, Real.rpow_two] using lp.norm_rpow_eq_tsum h2 z

private lemma finToLp2_memLp (n : ℕ) (x : EuclideanSpace ℂ (Fin n)) :
    Memℓp (fun k : ℕ ↦ if h : k < n then x.ofLp ⟨k, h⟩ else 0) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine summable_of_ne_finset_zero (s := Finset.range n) fun k hk ↦ ?_
  have hkn : ¬ k < n := by simpa using hk
  simp [hkn]

/-- Isometric embedding of `EuclideanSpace ℂ (Fin n)` into `lp (fun _ : ℕ ↦ ℂ) 2` extending a
finite vector by zero for indices $k \ge n$. -/
def finToLp2 (n : ℕ) : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toLinearMap :=
    { toFun := fun x ↦ ⟨fun k : ℕ ↦ if h : k < n then x.ofLp ⟨k, h⟩ else 0, finToLp2_memLp n x⟩
      map_add' := fun x y ↦ by
        ext k
        simp only [lp.coeFn_add, Pi.add_apply, PiLp.add_apply]
        change (if h : k < n then x.ofLp ⟨k, h⟩ + y.ofLp ⟨k, h⟩ else 0) =
          (if h : k < n then x.ofLp ⟨k, h⟩ else 0) + (if h : k < n then y.ofLp ⟨k, h⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext k
        simp only [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, RingHom.id_apply]
        change (if h : k < n then c • x.ofLp ⟨k, h⟩ else 0) =
          c • (if h : k < n then x.ofLp ⟨k, h⟩ else 0)
        split_ifs <;> simp }
  norm_map' := fun x ↦ by
    have hsq : ‖(⟨fun k : ℕ ↦ if h : k < n then x.ofLp ⟨k, h⟩ else 0,
        finToLp2_memLp n x⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [lp_two_norm_sq, EuclideanSpace.norm_sq_eq]
      rw [tsum_eq_sum (s := Finset.range n) (fun k hk ↦ by
        have hkn : ¬ k < n := by simpa using hk
        simp [hkn])]
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.isLt]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate formula for `finToLp2`. -/
@[simp]
theorem finToLp2_apply (n : ℕ) (x : EuclideanSpace ℂ (Fin n)) (k : ℕ) :
    finToLp2 n x k = if h : k < n then x.ofLp ⟨k, h⟩ else 0 := by
  rw [finToLp2]; rfl

/-- Coordinate projection from `lp (fun _ : ℕ ↦ ℂ) 2` onto its first $n$ coordinates in
`EuclideanSpace ℂ (Fin n)`. -/
def lp2ToFin (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 2 (fun i : Fin n ↦ y (i : ℕ))
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
    1 (fun y ↦ by
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (fun i : Fin n ↦ y (i : ℕ))‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, lp_two_norm_sq]
        have hs : Summable fun k : ℕ ↦ ‖y k‖ ^ 2 := by
          simpa [two_toReal_eq, Real.rpow_two] using
            (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp y)
        change (∑ i : Fin n, ‖y (i : ℕ)‖ ^ 2) ≤ _
        calc ∑ i : Fin n, ‖y (i : ℕ)‖ ^ 2
            = ∑ k ∈ Finset.range n, ‖y k‖ ^ 2 := (Finset.sum_range fun k ↦ ‖y k‖ ^ 2).symm
          _ ≤ ∑' k : ℕ, ‖y k‖ ^ 2 :=
              hs.sum_le_tsum (Finset.range n) fun _ _ ↦ sq_nonneg _
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)

/-- Coordinate formula for `lp2ToFin`. -/
@[simp]
theorem lp2ToFin_apply (n : ℕ) (y : lp (fun _ : ℕ ↦ ℂ) 2) (i : Fin n) :
    (lp2ToFin n y).ofLp i = y (i : ℕ) := by
  rw [lp2ToFin]; rfl

/-- The coordinate truncation `lp2ToFin n` is a contraction. -/
theorem norm_lp2ToFin_le (n : ℕ) : ‖lp2ToFin n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Left inverse identity `lp2ToFin n ∘L finToLp2 n = id`. -/
@[simp]
theorem lp2ToFin_comp_finToLp2 (n : ℕ) :
    lp2ToFin n ∘L (finToLp2 n).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) := by
  ext x i
  simp [i.isLt]

/-- Embedding of a finite $n \times n$ complex matrix into bounded operators on
$\ell^2(\mathbb{N}, \mathbb{C})$ by zero padding outside the top-left $n \times n$ block. -/
def embedMatrixCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (finToLp2 n).toContinuousLinearMap ∘L
    (Matrix.toEuclideanLin A).toContinuousLinearMap ∘L lp2ToFin n

/-- Definitional unfolding of `embedMatrixCLM`. -/
theorem embedMatrixCLM_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    embedMatrixCLM A = (finToLp2 n).toContinuousLinearMap ∘L
      (Matrix.toEuclideanLin A).toContinuousLinearMap ∘L lp2ToFin n := by
  rw [embedMatrixCLM]

/-- Matrix entries of `embedMatrixCLM A` in the standard basis `lp.single 2 i 1`. -/
theorem inner_single_embedMatrixCLM_single {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : ℕ) :
    ⟪lp.single 2 i (1 : ℂ), embedMatrixCLM A (lp.single 2 j (1 : ℂ))⟫_ℂ =
      if hi : i < n then if hj : j < n then A ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 := by
  rw [lp.inner_single_left]
  simp only [RCLike.inner_apply, map_one, mul_one, embedMatrixCLM_def,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, finToLp2_apply]
  split_ifs with hi hj
  · simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, lp2ToFin_apply, lp.single_apply,
      Pi.single_apply]
    rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin n)]
    · simp
    · intro k _ hkj
      have hne : (k : ℕ) ≠ j := fun h ↦ hkj (Fin.ext h)
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, lp2ToFin_apply, lp.single_apply,
      Pi.single_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : (k : ℕ) ≠ j := fun h ↦ hj (h ▸ k.isLt)
    simp [hne]
  · rfl

/-- The quasi-Schatten $p$-gauge of `embedMatrixCLM A` agrees with `Matrix.schattenNorm p A`
for every $p > 0$. -/
theorem schattenQuasiGauge_embedMatrixCLM {n : ℕ} {p : ℝ} (hp : 0 < p)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (embedMatrixCLM A).schattenQuasiGauge p = ENNReal.ofReal (Matrix.schattenNorm p A) := by
  rw [← schattenQuasiGauge_toEuclideanLin_eq hp A]
  refine le_antisymm ?_ ?_
  · rw [embedMatrixCLM_def]
    exact schattenQuasiGauge_comp_comp_le_of_norm_le_one hp
      (finToLp2 n).norm_toContinuousLinearMap_le (norm_lp2ToFin_le n)
  · have hback : (Matrix.toEuclideanLin A).toContinuousLinearMap =
        lp2ToFin n ∘L embedMatrixCLM A ∘L (finToLp2 n).toContinuousLinearMap := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      have h1 : ∀ z, lp2ToFin n (finToLp2 n z) = z := fun z ↦
        ContinuousLinearMap.ext_iff.mp (lp2ToFin_comp_finToLp2 n) z
      simp only [embedMatrixCLM_def, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, h1]
    rw [hback]
    exact schattenQuasiGauge_comp_comp_le_of_norm_le_one hp
      (norm_lp2ToFin_le n) (finToLp2 n).norm_toContinuousLinearMap_le

/-- Every embedded finite matrix `embedMatrixCLM A` belongs to $\mathbf{S}_p$ for all $p > 0$. -/
theorem memSchatten_embedMatrixCLM {n : ℕ} {p : ℝ} (hp : 0 < p) (A : Matrix (Fin n) (Fin n) ℂ) :
    (embedMatrixCLM A).MemSchatten p :=
  (ContinuousLinearMap.memSchatten_iff_schattenQuasiGauge_lt_top p _).mpr <| by
    rw [schattenQuasiGauge_embedMatrixCLM hp A]
    exact ENNReal.ofReal_lt_top

private def lp2StdBasis : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2))

private lemma lp2StdBasis_apply (i : ℕ) : lp2StdBasis i = lp.single 2 i (1 : ℂ) := by
  rw [← lp2StdBasis.repr_symm_single i]; rfl

/-- **Section 4 bridge to `TauCeti.classicalHankel`.**
If $a \in L^\infty(\mathbb{T})$ satisfies $\widehat{a}(k + 1) = 0$ for all $k \ge m$, then the
quasi-Schatten $p$-gauge of `TauCeti.classicalHankel a` equals the finite matrix Schatten $p$-norm
of the $m \times m$ Hankel matrix $\{\widehat{a}(i + j + 1)\}_{0 \le i, j < m}$ for all $p > 0$. -/
theorem schattenQuasiGauge_classicalHankel_eq_of_fourierCoeff_eq_zero
    (a : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (m : ℕ)
    (ha : ∀ k : ℕ, m ≤ k → fourierCoeff a ((k : ℤ) + 1) = 0) {p : ℝ} (hp : 0 < p) :
    (TauCeti.classicalHankel a).schattenQuasiGauge p =
      ENNReal.ofReal (Matrix.schattenNorm p
        (Matrix.of fun i j : Fin m ↦ fourierCoeff a ((i : ℤ) + (j : ℤ) + 1))) := by
  let e : TauCeti.HardySpace ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := TauCeti.hardyBasis.repr
  let H_lp : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    e.toLinearIsometry.toContinuousLinearMap ∘L TauCeti.classicalHankel a ∘L
      e.symm.toLinearIsometry.toContinuousLinearMap
  let M : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun i j : Fin m ↦ fourierCoeff a ((i : ℤ) + (j : ℤ) + 1)
  have hEq : H_lp = embedMatrixCLM M := by
    refine lp2StdBasis.ext_inner_apply lp2StdBasis fun i j ↦ ?_
    rw [lp2StdBasis_apply, lp2StdBasis_apply, inner_single_embedMatrixCLM_single M i j]
    have hL : ⟪lp.single 2 i (1 : ℂ), H_lp (lp.single 2 j (1 : ℂ))⟫_ℂ =
        fourierCoeff a ((i : ℤ) + (j : ℤ) + 1) := by
      have hi : lp.single 2 i (1 : ℂ) = e (TauCeti.hardyBasis i) :=
        (TauCeti.hardyBasis.repr_self i).symm
      have hj : e.symm (lp.single 2 j (1 : ℂ)) = TauCeti.hardyBasis j :=
        TauCeti.hardyBasis.repr_symm_single j
      simp only [H_lp, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, hj]
      rw [hi, e.inner_map_map, TauCeti.inner_hardyBasis_classicalHankel_hardyBasis]
    rw [hL]
    split_ifs with hi hj
    · rfl
    · have hge : m ≤ i + j := by omega
      have h0 := ha (i + j) hge
      push_cast at h0
      exact h0
    · have hge : m ≤ i + j := by omega
      have h0 := ha (i + j) hge
      push_cast at h0
      exact h0
  rw [← ContinuousLinearMap.schattenQuasiGauge_comp_linearIsometryEquiv p
    (TauCeti.classicalHankel a) e.symm e, show e.toLinearIsometry.toContinuousLinearMap ∘L
      TauCeti.classicalHankel a ∘L e.symm.toLinearIsometry.toContinuousLinearMap = H_lp from rfl,
    hEq, schattenQuasiGauge_embedMatrixCLM hp M]

/-- Every classical Hankel operator whose positive Fourier coefficients vanish from $m + 1$ onward
belongs to $\mathbf{S}_p$ for all $p > 0$. -/
theorem memSchatten_classicalHankel_of_fourierCoeff_eq_zero
    (a : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (m : ℕ)
    (ha : ∀ k : ℕ, m ≤ k → fourierCoeff a ((k : ℤ) + 1) = 0) {p : ℝ} (hp : 0 < p) :
    (TauCeti.classicalHankel a).MemSchatten p :=
  (ContinuousLinearMap.memSchatten_iff_schattenQuasiGauge_lt_top p _).mpr <| by
    rw [schattenQuasiGauge_classicalHankel_eq_of_fourierCoeff_eq_zero a m ha hp]
    exact ENNReal.ofReal_lt_top

end MatrixEmbeddingAndHankel

/-! ### Part 3: Infinite Schur Multipliers on $\mathbf{S}_p(\ell^2(\mathbb{N}, \mathbb{C}))$
and Infinite $\Delta_n$ -/

section InfiniteSchurMultipliers

/-- `HasMatrixSchurProduct M B T` holds when `T` is the bounded operator on
$\ell^2(\mathbb{N}, \mathbb{C})$ whose matrix entries in the standard basis are the entrywise
Schur–Hadamard product $M_{ij} B_{ij}$. -/
def HasMatrixSchurProduct (M : ℕ → ℕ → ℂ)
    (B T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) : Prop :=
  ∀ i j : ℕ,
    ⟪lp.single 2 i (1 : ℂ), T (lp.single 2 j (1 : ℂ))⟫_ℂ =
      M i j * ⟪lp.single 2 i (1 : ℂ), B (lp.single 2 j (1 : ℂ))⟫_ℂ

/-- Definitional unfolding of `HasMatrixSchurProduct`. -/
theorem hasMatrixSchurProduct_def (M : ℕ → ℕ → ℂ)
    (B T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
    HasMatrixSchurProduct M B T ↔
      ∀ i j : ℕ, ⟪lp.single 2 i (1 : ℂ), T (lp.single 2 j (1 : ℂ))⟫_ℂ =
        M i j * ⟪lp.single 2 i (1 : ℂ), B (lp.single 2 j (1 : ℂ))⟫_ℂ := Iff.rfl

/-- Uniqueness of the Schur–Hadamard product operator in `HasMatrixSchurProduct`. -/
theorem HasMatrixSchurProduct.unique {M : ℕ → ℕ → ℂ}
    {B T₁ T₂ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2}
    (h₁ : HasMatrixSchurProduct M B T₁) (h₂ : HasMatrixSchurProduct M B T₂) : T₁ = T₂ :=
  lp2StdBasis.ext_inner_apply lp2StdBasis fun i j ↦ by
    rw [lp2StdBasis_apply, lp2StdBasis_apply, h₁ i j, h₂ i j]

/-- An infinite matrix `M : ℕ → ℕ → ℂ` is a Schur multiplier of $\mathbf{S}_p$ ($p > 0$) if
$B \in \mathbf{S}_p \implies M \star B \in \mathbf{S}_p$. -/
def IsInfSchurMultiplier (p : ℝ) (M : ℕ → ℕ → ℂ) : Prop :=
  0 < p ∧ ∀ B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
    B.MemSchatten p →
      ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
        T.MemSchatten p ∧ HasMatrixSchurProduct M B T

/-- Definitional unfolding of `IsInfSchurMultiplier`. -/
theorem isInfSchurMultiplier_def (p : ℝ) (M : ℕ → ℕ → ℂ) :
    IsInfSchurMultiplier p M ↔
      0 < p ∧ ∀ B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
        B.MemSchatten p →
          ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
            T.MemSchatten p ∧ HasMatrixSchurProduct M B T := Iff.rfl

/-- The infinite Schur multiplier $p$-quasinorm
$\|M\|_{\mathfrak{M}_p} = \sup \{ \|M \star B\|_{\mathbf{S}_p} :
B \in \mathbf{S}_p,\; \|B\|_{\mathbf{S}_p} \le 1,\; M \star B \in \mathbf{S}_p \}$. -/
def infSchurMultiplierPNorm (p : ℝ) (M : ℕ → ℕ → ℂ) : ℝ :=
  sSup { r : ℝ | ∃ B T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
    B.MemSchatten p ∧ B.schattenQuasiGauge p ≤ 1 ∧ T.MemSchatten p ∧
      HasMatrixSchurProduct M B T ∧ r = (T.schattenQuasiGauge p).toReal }

/-- Definitional unfolding of `infSchurMultiplierPNorm`. -/
theorem infSchurMultiplierPNorm_def (p : ℝ) (M : ℕ → ℕ → ℂ) :
    infSchurMultiplierPNorm p M =
      sSup { r : ℝ | ∃ B T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
        B.MemSchatten p ∧ B.schattenQuasiGauge p ≤ 1 ∧ T.MemSchatten p ∧
          HasMatrixSchurProduct M B T ∧ r = (T.schattenQuasiGauge p).toReal } := by
  rw [infSchurMultiplierPNorm]

private def compressMatrix (n : ℕ)
    (B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j : Fin n ↦
    ⟪lp.single 2 (i : ℕ) (1 : ℂ), B (lp.single 2 (j : ℕ) (1 : ℂ))⟫_ℂ

private lemma toEuclideanLin_compressMatrix (n : ℕ)
    (B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
    (Matrix.toEuclideanLin (compressMatrix n B)).toContinuousLinearMap =
      lp2ToFin n ∘L B ∘L (finToLp2 n).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hx : x = ∑ j : Fin n, x.ofLp j • EuclideanSpace.single j (1 : ℂ) := by
    ext i
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  rw [hx, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  ext i
  have hsingle : finToLp2 n (EuclideanSpace.single j (1 : ℂ)) = lp.single 2 (j : ℕ) (1 : ℂ) := by
    ext k
    simp only [finToLp2_apply, lp.single_apply, Pi.single_apply]
    by_cases hkn : k < n
    · simp only [hkn, ↓reduceDIte]
      change (PiLp.single 2 j (1 : ℂ) : EuclideanSpace ℂ (Fin n)) ⟨k, hkn⟩ = _
      rw [PiLp.single_apply]
      by_cases hkj : k = (j : ℕ)
      · subst hkj; simp
      · have hne : (⟨k, hkn⟩ : Fin n) ≠ j := fun h ↦ hkj (congrArg Fin.val h)
        simp [hne, hkj]
    · have hkj : k ≠ (j : ℕ) := fun h ↦ hkn (h ▸ j.isLt)
      simp [hkn, hkj]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    hsingle, lp2ToFin_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    compressMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · change ⟪lp.single 2 (i : ℕ) (1 : ℂ), B (lp.single 2 (j : ℕ) (1 : ℂ))⟫_ℂ *
      (PiLp.single 2 j (1 : ℂ) : EuclideanSpace ℂ (Fin n)) j = _
    simp [lp.inner_single_left]
  · intro k _ hkj
    change ⟪lp.single 2 (i : ℕ) (1 : ℂ), B (lp.single 2 (k : ℕ) (1 : ℂ))⟫_ℂ *
      (PiLp.single 2 j (1 : ℂ) : EuclideanSpace ℂ (Fin n)) k = 0
    simp [hkj]
  · intro hmem; exact (hmem (Finset.mem_univ j)).elim

private lemma hasMatrixSchurProduct_embed_compress {n : ℕ} {M : ℕ → ℕ → ℂ}
    (hM : ∀ i j : ℕ, n ≤ i ∨ n ≤ j → M i j = 0)
    (B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
    HasMatrixSchurProduct M B
      (embedMatrixCLM ((Matrix.of fun i j : Fin n ↦ M i j) ⊙ compressMatrix n B)) := by
  intro i j
  rw [inner_single_embedMatrixCLM_single]
  split_ifs with hi hj
  · simp [Matrix.hadamard_apply, compressMatrix]
  · rw [hM i j (Or.inr (not_lt.mp hj)), zero_mul]
  · rw [hM i j (Or.inl (not_lt.mp hi)), zero_mul]

/-- Every infinite matrix supported in $[0, n) \times [0, n)$ is an infinite Schur multiplier of
$\mathbf{S}_p$ for all $p > 0$. -/
theorem isInfSchurMultiplier_of_support_lt {p : ℝ} (hp : 0 < p) {n : ℕ} {M : ℕ → ℕ → ℂ}
    (hM : ∀ i j : ℕ, n ≤ i ∨ n ≤ j → M i j = 0) :
    IsInfSchurMultiplier p M :=
  ⟨hp, fun B _ ↦
    ⟨embedMatrixCLM ((Matrix.of fun i j : Fin n ↦ M i j) ⊙ compressMatrix n B),
      memSchatten_embedMatrixCLM hp _, hasMatrixSchurProduct_embed_compress hM B⟩⟩

/-- For any infinite matrix `M` supported in $[0, n) \times [0, n)$ and any $p > 0$, the infinite
Schur multiplier $p$-quasinorm `infSchurMultiplierPNorm p M` coincides with the finite
$n \times n$ Schur multiplier $p$-quasinorm. -/
theorem infSchurMultiplierPNorm_eq_schurMultiplierPNorm {p : ℝ} (hp : 0 < p) {n : ℕ}
    {M : ℕ → ℕ → ℂ} (hM : ∀ i j : ℕ, n ≤ i ∨ n ≤ j → M i j = 0) :
    infSchurMultiplierPNorm p M =
      schurMultiplierPNorm p (Matrix.of fun i j : Fin n ↦ M i j) := by
  let M_fin : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j : Fin n ↦ M i j
  let S : Set ℝ := { r : ℝ | ∃ B T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
    B.MemSchatten p ∧ B.schattenQuasiGauge p ≤ 1 ∧ T.MemSchatten p ∧
      HasMatrixSchurProduct M B T ∧ r = (T.schattenQuasiGauge p).toReal }
  have hS_ne : S.Nonempty := by
    refine ⟨0, 0, 0, ContinuousLinearMap.memSchatten_zero hp, ?_,
      ContinuousLinearMap.memSchatten_zero hp, fun i j ↦ by simp, ?_⟩
    · rw [ContinuousLinearMap.schattenQuasiGauge_zero hp]; exact zero_le_one
    · simp [ContinuousLinearMap.schattenQuasiGauge_zero hp]
  have hS_upper : ∀ r ∈ S, r ≤ schurMultiplierPNorm p M_fin := by
    rintro r ⟨B, T, _, hB1, _, hMBT, rfl⟩
    have hT_eq : T = embedMatrixCLM (M_fin ⊙ compressMatrix n B) :=
      hMBT.unique (hasMatrixSchurProduct_embed_compress hM B)
    have hB_fin_le : Matrix.schattenNorm p (compressMatrix n B) ≤ 1 := by
      have hgauge : ENNReal.ofReal (Matrix.schattenNorm p (compressMatrix n B)) ≤
          ENNReal.ofReal 1 := by
        rw [ENNReal.ofReal_one, ← schattenQuasiGauge_toEuclideanLin_eq hp,
          toEuclideanLin_compressMatrix]
        exact (schattenQuasiGauge_comp_comp_le_of_norm_le_one hp (norm_lp2ToFin_le n)
          (finToLp2 n).norm_toContinuousLinearMap_le).trans hB1
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hgauge
    rw [hT_eq, schattenQuasiGauge_embedMatrixCLM hp,
      ENNReal.toReal_ofReal (Matrix.schattenNorm_nonneg p _), schurMultiplierPNorm_def]
    exact le_csSup (bddAbove_schurMultiplier_set hp M_fin) ⟨compressMatrix n B, hB_fin_le, rfl⟩
  have hS_bdd : BddAbove S := ⟨schurMultiplierPNorm p M_fin, hS_upper⟩
  rw [infSchurMultiplierPNorm_def]
  refine le_antisymm (csSup_le hS_ne hS_upper) ?_
  refine (schurMultiplierPNorm_le_iff hp M_fin).mpr fun B₀ hB₀ ↦ ?_
  have hprod : HasMatrixSchurProduct M (embedMatrixCLM B₀) (embedMatrixCLM (M_fin ⊙ B₀)) := by
    intro i j
    rw [inner_single_embedMatrixCLM_single, inner_single_embedMatrixCLM_single]
    split_ifs with hi hj
    · simp [M_fin, Matrix.hadamard_apply]
    · simp
    · simp
  have hmem : Matrix.schattenNorm p (M_fin ⊙ B₀) ∈ S := by
    refine ⟨embedMatrixCLM B₀, embedMatrixCLM (M_fin ⊙ B₀), memSchatten_embedMatrixCLM hp B₀, ?_,
      memSchatten_embedMatrixCLM hp _, hprod, ?_⟩
    · rw [schattenQuasiGauge_embedMatrixCLM hp B₀, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hB₀
    · rw [schattenQuasiGauge_embedMatrixCLM hp _,
        ENNReal.toReal_ofReal (Matrix.schattenNorm_nonneg p _)]
  exact le_csSup hS_bdd hmem

/-- The infinite anti-triangular Hankel mask $\Delta_n = \{(\Delta_n)_{jk}\}_{j,k \ge 0}$ with
$(\Delta_n)_{jk} = 1$ if $j + k < n$ and $0$ otherwise. -/
def infAntiTriangularMask (n : ℕ) : ℕ → ℕ → ℂ :=
  fun j k ↦ if j + k < n then 1 else 0

/-- Definitional unfolding of `infAntiTriangularMask`. -/
theorem infAntiTriangularMask_def (n : ℕ) :
    infAntiTriangularMask n = fun j k ↦ if j + k < n then 1 else 0 := by
  unfold infAntiTriangularMask; rfl

/-- Entry evaluation for `infAntiTriangularMask`. -/
@[simp]
theorem infAntiTriangularMask_apply (n j k : ℕ) :
    infAntiTriangularMask n j k = if j + k < n then 1 else 0 := by
  rw [infAntiTriangularMask_def]

private lemma infAntiTriangularMask_eq_zero_of_le (n : ℕ) :
    ∀ i j : ℕ, n ≤ i ∨ n ≤ j → infAntiTriangularMask n i j = 0 := by
  intro i j h
  have hge : ¬ i + j < n := by omega
  simp [hge]

/-- The infinite anti-triangular mask $\Delta_n$ is a Schur multiplier of $\mathbf{S}_p$ for all
$p > 0$. -/
theorem isInfSchurMultiplier_infAntiTriangularMask {p : ℝ} (hp : 0 < p) (n : ℕ) :
    IsInfSchurMultiplier p (infAntiTriangularMask n) :=
  isInfSchurMultiplier_of_support_lt hp (infAntiTriangularMask_eq_zero_of_le n)

/-- **Section 1 identification of infinite $\Delta_n$:**
$\|\Delta_n\|_{\mathfrak{M}_p}$ on $\ell^2(\mathbb{N}, \mathbb{C})$ equals the finite
$n \times n$ Schur multiplier $p$-quasinorm of `antiTriangularMask n` for all $p > 0$. -/
theorem infSchurMultiplierPNorm_infAntiTriangularMask {p : ℝ} (hp : 0 < p) (n : ℕ) :
    infSchurMultiplierPNorm p (infAntiTriangularMask n) =
      schurMultiplierPNorm p (antiTriangularMask n) := by
  rw [infSchurMultiplierPNorm_eq_schurMultiplierPNorm hp (infAntiTriangularMask_eq_zero_of_le n)]
  congr 1
  ext i j
  simp [antiTriangularMask_apply, infAntiTriangularMask_apply]

/-- Combined Section 1 identity:
$\|\Delta_n\|_{\mathfrak{M}_p} = \|\mathcal{P}_n\|_{\mathcal{B}(\mathbf{S}_p)}$ for all $p > 0$.
-/
theorem infSchurMultiplierPNorm_infAntiTriangularMask_eq_transformerPNorm {p : ℝ} (hp : 0 < p)
    (n : ℕ) :
    infSchurMultiplierPNorm p (infAntiTriangularMask n) =
      transformerPNorm p (upperTriangularProj n) := by
  rw [infSchurMultiplierPNorm_infAntiTriangularMask hp n,
    ← (transformerPNorm_upperTriangularProj_eq hp n).2,
    ← (transformerPNorm_upperTriangularProj_eq hp n).1]

end InfiniteSchurMultipliers

/-! ### Part 4: Section 7 Remark — Block Triangular Projection $\mathcal{P}_n^{\mathcal{K}}$ -/

section BlockTriangularProjection

/-- Isometric inclusion of the $i$-th block coordinate $\mathcal{K}$ into the Hilbert direct sum
`lp (fun _ : Fin n ↦ 𝒦) 2`. -/
def blockSingle (𝒦 : Type*) [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] (n : ℕ) (i : Fin n) :
    𝒦 →ₗᵢ[ℂ] lp (fun _ : Fin n ↦ 𝒦) 2 where
  toLinearMap := lp.lsingle (E := fun _ : Fin n ↦ 𝒦) (𝕜 := ℂ) 2 i
  norm_map' := fun v ↦
    lp.norm_single (E := fun _ : Fin n ↦ 𝒦) (p := (2 : ℝ≥0∞)) (by positivity) i v

/-- Coordinate evaluation of `blockSingle`. -/
@[simp]
theorem blockSingle_apply (𝒦 : Type*) [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]
    (n : ℕ) (i : Fin n) (v : 𝒦) (j : Fin n) :
    blockSingle 𝒦 n i v j = if j = i then v else 0 := by
  have h : blockSingle 𝒦 n i v = lp.single (E := fun _ : Fin n ↦ 𝒦) 2 i v := by
    rw [blockSingle]; rfl
  rw [h, lp.single_apply, Pi.single_apply]

/-- Coordinate projection from `lp (fun _ : Fin n ↦ 𝒦) 2` onto the $i$-th summand $\mathcal{K}$.
-/
def blockProj (𝒦 : Type*) [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] (n : ℕ) (i : Fin n) :
    lp (fun _ : Fin n ↦ 𝒦) 2 →L[ℂ] 𝒦 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) x i)

/-- Evaluation of `blockProj`. -/
@[simp]
theorem blockProj_apply (𝒦 : Type*) [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]
    (n : ℕ) (i : Fin n) (x : lp (fun _ : Fin n ↦ 𝒦) 2) :
    blockProj 𝒦 n i x = x i := by
  rw [blockProj]; rfl

/-- Each coordinate block projection `blockProj 𝒦 n i` is a contraction. -/
theorem norm_blockProj_le (𝒦 : Type*) [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]
    (n : ℕ) (i : Fin n) : ‖blockProj 𝒦 n i‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The block upper triangular projection $\mathcal{P}_n^{\mathcal{K}}$ on bounded operators on
$\bigoplus_{j=1}^n \mathcal{K}$, keeping precisely the $(i, j)$ operator blocks with $i \le j$. -/
def blockUpperTriangularProj (𝒦 : Type*) [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] (n : ℕ) :
    (lp (fun _ : Fin n ↦ 𝒦) 2 →L[ℂ] lp (fun _ : Fin n ↦ 𝒦) 2) →ₗ[ℂ]
      (lp (fun _ : Fin n ↦ 𝒦) 2 →L[ℂ] lp (fun _ : Fin n ↦ 𝒦) 2) where
  toFun T := ∑ i : Fin n, ∑ j : Fin n,
    if i ≤ j then
      ((blockSingle 𝒦 n i).toContinuousLinearMap ∘L blockProj 𝒦 n i) ∘L T ∘L
        ((blockSingle 𝒦 n j).toContinuousLinearMap ∘L blockProj 𝒦 n j)
    else 0
  map_add' S T := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · ext x k; simp
    · simp
  map_smul' c T := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · ext x k; simp
    · simp

/-- Definitional unfolding of `blockUpperTriangularProj`. -/
theorem blockUpperTriangularProj_def (𝒦 : Type*) [NormedAddCommGroup 𝒦]
    [InnerProductSpace ℂ 𝒦] (n : ℕ)
    (T : lp (fun _ : Fin n ↦ 𝒦) 2 →L[ℂ] lp (fun _ : Fin n ↦ 𝒦) 2) :
    blockUpperTriangularProj 𝒦 n T = ∑ i : Fin n, ∑ j : Fin n,
      if i ≤ j then
        ((blockSingle 𝒦 n i).toContinuousLinearMap ∘L blockProj 𝒦 n i) ∘L T ∘L
          ((blockSingle 𝒦 n j).toContinuousLinearMap ∘L blockProj 𝒦 n j)
      else 0 := by
  rw [blockUpperTriangularProj]; rfl

/-- Coordinate evaluation formula for `blockUpperTriangularProj 𝒦 n T`. -/
theorem blockUpperTriangularProj_apply_coord (𝒦 : Type*) [NormedAddCommGroup 𝒦]
    [InnerProductSpace ℂ 𝒦] (n : ℕ)
    (T : lp (fun _ : Fin n ↦ 𝒦) 2 →L[ℂ] lp (fun _ : Fin n ↦ 𝒦) 2)
    (x : lp (fun _ : Fin n ↦ 𝒦) 2) (i : Fin n) :
    blockUpperTriangularProj 𝒦 n T x i =
      ∑ j : Fin n, if i ≤ j then T (blockSingle 𝒦 n j (x j)) i else 0 := by
  rw [blockUpperTriangularProj_def]
  simp only [sum_apply, lp.coeFn_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs <;> simp [Ne.symm hi']
  · intro hmem; exact (hmem (Finset.mem_univ i)).elim

/-- `blockUpperTriangularProj 𝒦 n` is continuous in the operator-norm topology. -/
theorem continuous_blockUpperTriangularProj (𝒦 : Type*) [NormedAddCommGroup 𝒦]
    [InnerProductSpace ℂ 𝒦] (n : ℕ) :
    Continuous (blockUpperTriangularProj 𝒦 n) := by
  have heq : (blockUpperTriangularProj 𝒦 n : _ → _) =
      fun T : lp (fun _ : Fin n ↦ 𝒦) 2 →L[ℂ] lp (fun _ : Fin n ↦ 𝒦) 2 ↦
        ∑ i : Fin n, ∑ j : Fin n,
          if i ≤ j then
            ((blockSingle 𝒦 n i).toContinuousLinearMap ∘L blockProj 𝒦 n i) ∘L T ∘L
              ((blockSingle 𝒦 n j).toContinuousLinearMap ∘L blockProj 𝒦 n j)
          else 0 := funext (blockUpperTriangularProj_def 𝒦 n)
  rw [heq]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  split_ifs
  · let L := ContinuousLinearMap.compL ℂ
      (lp (fun _ : Fin n ↦ 𝒦) 2) (lp (fun _ : Fin n ↦ 𝒦) 2) (lp (fun _ : Fin n ↦ 𝒦) 2)
      ((blockSingle 𝒦 n i).toContinuousLinearMap ∘L blockProj 𝒦 n i)
    let R := (ContinuousLinearMap.compL ℂ
      (lp (fun _ : Fin n ↦ 𝒦) 2) (lp (fun _ : Fin n ↦ 𝒦) 2) (lp (fun _ : Fin n ↦ 𝒦) 2)).flip
      ((blockSingle 𝒦 n j).toContinuousLinearMap ∘L blockProj 𝒦 n j)
    exact (L.comp R).continuous
  · exact continuous_const

/-- `blockUpperTriangularProj 𝒦 n` preserves membership in $\mathbf{S}_p$ for every $p > 0$. -/
theorem memSchatten_blockUpperTriangularProj (𝒦 : Type*) [NormedAddCommGroup 𝒦]
    [InnerProductSpace ℂ 𝒦] (n : ℕ) {p : ℝ}
    {T : lp (fun _ : Fin n ↦ 𝒦) 2 →L[ℂ] lp (fun _ : Fin n ↦ 𝒦) 2} (hT : T.MemSchatten p) :
    (blockUpperTriangularProj 𝒦 n T).MemSchatten p := by
  rw [← ContinuousLinearMap.mem_schattenSubmodule_iff hT.pos, blockUpperTriangularProj_def]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  split_ifs
  · rw [ContinuousLinearMap.mem_schattenSubmodule_iff]
    exact hT.comp_comp _ _
  · exact Submodule.zero_mem _

/-- The Schatten-$p$ transformer $p$-quasinorm of a linear transformer $\Phi$ acting on bounded
operators on the block Hilbert direct sum $\bigoplus_{j=1}^n \mathcal{K}$. -/
def blockTransformerPNorm {𝒦 : Type*} [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] {n : ℕ}
    (p : ℝ)
    (Φ : (lp (fun _ : Fin n ↦ 𝒦) 2 →L[ℂ] lp (fun _ : Fin n ↦ 𝒦) 2) →ₗ[ℂ]
      (lp (fun _ : Fin n ↦ 𝒦) 2 →L[ℂ] lp (fun _ : Fin n ↦ 𝒦) 2)) : ℝ :=
  sSup { r : ℝ | ∃ T : lp (fun _ : Fin n ↦ 𝒦) 2 →L[ℂ] lp (fun _ : Fin n ↦ 𝒦) 2,
    T.MemSchatten p ∧ T.schattenQuasiGauge p ≤ 1 ∧ (Φ T).MemSchatten p ∧
      r = ((Φ T).schattenQuasiGauge p).toReal }

/-- Definitional unfolding of `blockTransformerPNorm`. -/
theorem blockTransformerPNorm_def {𝒦 : Type*} [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]
    {n : ℕ} (p : ℝ)
    (Φ : (lp (fun _ : Fin n ↦ 𝒦) 2 →L[ℂ] lp (fun _ : Fin n ↦ 𝒦) 2) →ₗ[ℂ]
      (lp (fun _ : Fin n ↦ 𝒦) 2 →L[ℂ] lp (fun _ : Fin n ↦ 𝒦) 2)) :
    blockTransformerPNorm p Φ =
      sSup { r : ℝ | ∃ T : lp (fun _ : Fin n ↦ 𝒦) 2 →L[ℂ] lp (fun _ : Fin n ↦ 𝒦) 2,
        T.MemSchatten p ∧ T.schattenQuasiGauge p ≤ 1 ∧ (Φ T).MemSchatten p ∧
          r = ((Φ T).schattenQuasiGauge p).toReal } := by
  rw [blockTransformerPNorm]

private lemma lp_fin_memLp2 {𝒦 : Type*} [NormedAddCommGroup 𝒦] {n : ℕ} (g : Fin n → 𝒦) :
    Memℓp g 2 :=
  (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (hasSum_fintype _).summable

private lemma schattenQuasiGauge_blockUpperTriangularProj_rankOne_le
    (𝒦 : Type*) [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] (n : ℕ)
    {p : ℝ} (hp0 : 0 < p) (e f : lp (fun _ : Fin n ↦ 𝒦) 2) :
    (blockUpperTriangularProj 𝒦 n (InnerProductSpace.rankOne ℂ f e)).schattenQuasiGauge p ≤
      ENNReal.ofReal (transformerPNorm p (upperTriangularProj n) * ‖f‖ * ‖e‖) := by
  classical
  let α : Fin n → ℂ := fun i ↦ (‖f i‖ : ℂ)
  let β : Fin n → ℂ := fun j ↦ (‖e j‖ : ℂ)
  let V₁ : EuclideanSpace ℂ (Fin n) →L[ℂ] lp (fun _ : Fin n ↦ 𝒦) 2 :=
    LinearMap.mkContinuous
      { toFun := fun x ↦
          ⟨fun i ↦ if f i = 0 then 0 else (x.ofLp i / (‖f i‖ : ℂ)) • f i, lp_fin_memLp2 _⟩
        map_add' := fun x y ↦ by
          ext i
          simp only [lp.coeFn_add, Pi.add_apply, PiLp.add_apply]
          change (if f i = 0 then 0 else ((x.ofLp i + y.ofLp i) / (‖f i‖ : ℂ)) • f i) =
            (if f i = 0 then 0 else (x.ofLp i / (‖f i‖ : ℂ)) • f i) +
            (if f i = 0 then 0 else (y.ofLp i / (‖f i‖ : ℂ)) • f i)
          split_ifs
          · simp
          · rw [add_div, add_smul]
        map_smul' := fun c x ↦ by
          ext i
          simp only [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, RingHom.id_apply]
          change (if f i = 0 then 0 else ((c * x.ofLp i) / (‖f i‖ : ℂ)) • f i) =
            c • (if f i = 0 then 0 else (x.ofLp i / (‖f i‖ : ℂ)) • f i)
          split_ifs
          · simp
          · rw [mul_div_assoc, mul_smul] }
      1 (fun x ↦ by
        rw [one_mul]
        have hsq : ‖(⟨fun i ↦ if f i = 0 then 0 else (x.ofLp i / (‖f i‖ : ℂ)) • f i,
            lp_fin_memLp2 _⟩ : lp (fun _ : Fin n ↦ 𝒦) 2)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [lp_two_norm_sq, tsum_fintype, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          change ‖if f i = 0 then (0 : 𝒦) else (x.ofLp i / (‖f i‖ : ℂ)) • f i‖ ^ 2 ≤ _
          split_ifs with hfi
          · simp
          · have hfn : ‖f i‖ ≠ 0 := norm_ne_zero_iff.mpr hfi
            rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
              div_mul_cancel₀ _ hfn]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)
  let V₂ : lp (fun _ : Fin n ↦ 𝒦) 2 →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    LinearMap.mkContinuous
      { toFun := fun y ↦
          WithLp.toLp 2 (fun j : Fin n ↦ if e j = 0 then 0 else ⟪e j, y j⟫_ℂ / (‖e j‖ : ℂ))
        map_add' := fun x y ↦ by
          ext j; simp only [PiLp.add_apply, lp.coeFn_add, Pi.add_apply]
          split_ifs
          · simp
          · rw [inner_add_right, add_div]
        map_smul' := fun c x ↦ by
          ext j; simp only [PiLp.smul_apply, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
          split_ifs
          · simp
          · rw [inner_smul_right, mul_div_assoc]; rfl }
      1 (fun y ↦ by
        rw [one_mul]
        have hsq : ‖WithLp.toLp 2 (fun j : Fin n ↦
            if e j = 0 then 0 else ⟪e j, y j⟫_ℂ / (‖e j‖ : ℂ))‖ ^ 2 ≤ ‖y‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, lp_two_norm_sq, tsum_fintype]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          change ‖if e j = 0 then (0 : ℂ) else ⟪e j, y j⟫_ℂ / (‖e j‖ : ℂ)‖ ^ 2 ≤ _
          split_ifs with hej
          · simp
          · have hen : 0 < ‖e j‖ := norm_pos_iff.mpr hej
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hen.le]
            have hle : ‖⟪e j, y j⟫_ℂ‖ / ‖e j‖ ≤ ‖y j‖ := by
              rw [div_le_iff₀ hen, mul_comm]
              exact norm_inner_le_norm (e j) (y j)
            exact pow_le_pow_left₀ (by positivity) hle 2
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)
  have hV₁ : ‖V₁‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hV₂ : ‖V₂‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  let M : Matrix (Fin n) (Fin n) ℂ := upperTriangularMask n ⊙ Matrix.vecMulVec α β
  have hfact : blockUpperTriangularProj 𝒦 n (InnerProductSpace.rankOne ℂ f e) =
      V₁ ∘L (Matrix.toEuclideanLin M).toContinuousLinearMap ∘L V₂ := by
    ext y i
    rw [blockUpperTriangularProj_apply_coord]
    have hL : (∑ j : Fin n, if i ≤ j then
        InnerProductSpace.rankOne ℂ f e (blockSingle 𝒦 n j (y j)) i else 0) =
        (∑ j : Fin n, if i ≤ j then ⟪e j, y j⟫_ℂ else 0) • f i := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · have hsing : blockSingle 𝒦 n j (y j) = lp.single 2 j (y j) := by rw [blockSingle]; rfl
        rw [hsing, InnerProductSpace.rankOne_apply, lp.inner_single_right]; rfl
      · simp
    rw [hL]
    change _ = if f i = 0 then (0 : 𝒦) else
      (((Matrix.toEuclideanLin M (V₂ y)).ofLp i) / (‖f i‖ : ℂ)) • f i
    split_ifs with hfi
    · simp [hfi]
    · congr 1
      have hfn : (‖f i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hfi)
      have hentry : (Matrix.toEuclideanLin M (V₂ y)).ofLp i =
          (‖f i‖ : ℂ) * ∑ j : Fin n, if i ≤ j then ⟪e j, y j⟫_ℂ else 0 := by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
          dotProduct, M, Matrix.hadamard_apply, upperTriangularMask_apply,
          Matrix.vecMulVec_apply, α, β, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (if i ≤ j then (1 : ℂ) else 0) * ((‖f i‖ : ℂ) * (‖e j‖ : ℂ)) *
          (if e j = 0 then 0 else ⟪e j, y j⟫_ℂ / (‖e j‖ : ℂ)) = _
        by_cases hej : e j = 0
        · simp [hej]
        · have hen : (‖e j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hej)
          split_ifs
          · field_simp [hen]
          · simp
      rw [hentry, mul_div_cancel_left₀ _ hfn]
  rw [hfact]
  refine (schattenQuasiGauge_comp_comp_le_of_norm_le_one hp0 hV₁ hV₂).trans ?_
  rw [schattenQuasiGauge_toEuclideanLin_eq hp0 M]
  refine ENNReal.ofReal_le_ofReal ?_
  have hnorm_f : (∑ i : Fin n, ‖α i‖ ^ 2) ^ (1 / 2 : ℝ) = ‖f‖ := by
    have hsq : ∑ i : Fin n, ‖α i‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [lp_two_norm_sq, tsum_fintype]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [α]
    rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg f)]
  have hnorm_e : (∑ j : Fin n, ‖β j‖ ^ 2) ^ (1 / 2 : ℝ) = ‖e‖ := by
    have hsq : ∑ j : Fin n, ‖β j‖ ^ 2 = ‖e‖ ^ 2 := by
      rw [lp_two_norm_sq, tsum_fintype]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [β]
    rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg e)]
  calc Matrix.schattenNorm p M
      ≤ schurMultiplierPNorm p (upperTriangularMask n) *
          Matrix.schattenNorm p (Matrix.vecMulVec α β) :=
        schattenNorm_hadamard_le_schurMultiplierPNorm_mul hp0 (upperTriangularMask n) _
    _ = transformerPNorm p (upperTriangularProj n) * (‖f‖ * ‖e‖) := by
        rw [(transformerPNorm_upperTriangularProj_eq hp0 n).1, schattenNorm_vecMulVec hp0,
          hnorm_f, hnorm_e]
    _ = transformerPNorm p (upperTriangularProj n) * ‖f‖ * ‖e‖ := by ring

private lemma sum_ofReal_rpow_le_tsum_decreasingRearrangement {ι : Type*} {σ : ι → ℝ}
    (hσ_bdd : BddAbove (Set.range σ)) {p : ℝ} (hp0 : 0 < p) (s : Finset ι) :
    ∑ i ∈ s, ENNReal.ofReal (σ i) ^ p ≤
      ∑' k : ℕ, ENNReal.ofReal (TauCeti.decreasingRearrangement σ k) ^ p := by
  classical
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let φ : Fin s.card → ℝ := fun k ↦ σ (e k)
  let π := Tuple.sortDesc φ
  let g : Fin s.card ↪ ι :=
    π.toEmbedding.trans (e.toEmbedding.trans (Function.Embedding.subtype _))
  have hgk : ∀ k : Fin s.card, g k = (e (π k) : ι) := fun k ↦ by simp [g]
  have hg : Antitone (σ ∘ g) := Tuple.antitone_sortDesc φ
  have hle : ∀ k : Fin s.card, σ (g k) ≤ TauCeti.decreasingRearrangement σ k := fun k ↦ by
    apply TauCeti.le_decreasingRearrangement hσ_bdd (s := (Finset.Iic k).map g)
    · simp
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact hg (Finset.mem_Iic.mp hj)
  calc ∑ i ∈ s, ENNReal.ofReal (σ i) ^ p
      = ∑ k : Fin s.card, ENNReal.ofReal (σ (g k)) ^ p := by
        rw [← Finset.sum_coe_sort s, ← e.sum_comp, ← Equiv.sum_comp π]
        simp only [hgk]
    _ ≤ ∑ k : Fin s.card, ENNReal.ofReal (TauCeti.decreasingRearrangement σ k) ^ p :=
        Finset.sum_le_sum fun k _ ↦
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hle k)) hp0.le
    _ = ∑ k ∈ Finset.range s.card,
          ENNReal.ofReal (TauCeti.decreasingRearrangement σ k) ^ p :=
        (Finset.sum_range fun k ↦ ENNReal.ofReal (TauCeti.decreasingRearrangement σ k) ^ p).symm
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (TauCeti.decreasingRearrangement σ k) ^ p :=
        sum_le_tsum (Finset.range s.card)

/-- For $0 < p \le 1$ and any bounded operator $T$ on $\bigoplus_{j=1}^n \mathcal{K}$ belonging to
$\mathbf{S}_p$, the quasi-Schatten $p$-gauge of $\mathcal{P}_n^{\mathcal{K}}(T)$ is bounded by
$\|\mathcal{P}_n\|_{\mathcal{B}(\mathbf{S}_p)} \cdot \|T\|_{\mathbf{S}_p}$. -/
theorem schattenQuasiGauge_blockUpperTriangularProj_le
    (𝒦 : Type*) [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ)
    {T : lp (fun _ : Fin n ↦ 𝒦) 2 →L[ℂ] lp (fun _ : Fin n ↦ 𝒦) 2}
    (hT : T.MemSchatten p) :
    (blockUpperTriangularProj 𝒦 n T).schattenQuasiGauge p ≤
      ENNReal.ofReal (transformerPNorm p (upperTriangularProj n)) * T.schattenQuasiGauge p := by
  set C : ℝ := transformerPNorm p (upperTriangularProj n)
  obtain ⟨ι, e, f, σ, _, he, hf, hσ_pos, hσ_tend, hsumT, hsv⟩ :=
    hT.isCompactOperator.exists_orthonormal_hasSum_rankOne
  let part : Finset ι → lp (fun _ : Fin n ↦ 𝒦) 2 →L[ℂ] lp (fun _ : Fin n ↦ 𝒦) 2 :=
    fun s ↦ ∑ i ∈ s, (σ i : ℂ) • InnerProductSpace.rankOne ℂ (f i) (e i)
  have hpart_le : ∀ s : Finset ι,
      (blockUpperTriangularProj 𝒦 n (part s)).schattenQuasiGauge p ≤
        ENNReal.ofReal C * T.schattenQuasiGauge p := by
    intro s
    have hpow : (blockUpperTriangularProj 𝒦 n (part s)).schattenQuasiGauge p ^ p ≤
        (ENNReal.ofReal C * T.schattenQuasiGauge p) ^ p := by
      have hexp : blockUpperTriangularProj 𝒦 n (part s) =
          ∑ i ∈ s, (σ i : ℂ) •
            blockUpperTriangularProj 𝒦 n (InnerProductSpace.rankOne ℂ (f i) (e i)) := by
        simp only [part, map_sum, map_smul]
      rw [hexp]
      calc (∑ i ∈ s, (σ i : ℂ) •
              blockUpperTriangularProj 𝒦 n
                (InnerProductSpace.rankOne ℂ (f i) (e i))).schattenQuasiGauge p ^ p
          ≤ ∑ i ∈ s, ((σ i : ℂ) •
              blockUpperTriangularProj 𝒦 n
                (InnerProductSpace.rankOne ℂ (f i) (e i))).schattenQuasiGauge p ^ p :=
            schattenQuasiGauge_rpow_sum_le hp0 hp1 s _
        _ ≤ ∑ i ∈ s, ENNReal.ofReal C ^ p * ENNReal.ofReal (σ i) ^ p := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [ContinuousLinearMap.schattenQuasiGauge_smul hp0, ← ofReal_norm,
              Complex.norm_real, Real.norm_of_nonneg (hσ_pos i).le]
            have hr1 := schattenQuasiGauge_blockUpperTriangularProj_rankOne_le 𝒦 n hp0 (e i) (f i)
            rw [hf.1 i, he.1 i, mul_one, mul_one] at hr1
            calc (ENNReal.ofReal (σ i) *
                    (blockUpperTriangularProj 𝒦 n
                      (InnerProductSpace.rankOne ℂ (f i) (e i))).schattenQuasiGauge p) ^ p
                ≤ (ENNReal.ofReal (σ i) * ENNReal.ofReal C) ^ p := by
                  gcongr
              _ = ENNReal.ofReal C ^ p * ENNReal.ofReal (σ i) ^ p := by
                  rw [mul_comm, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        _ = ENNReal.ofReal C ^ p * ∑ i ∈ s, ENNReal.ofReal (σ i) ^ p :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ENNReal.ofReal C ^ p * T.schattenQuasiGauge p ^ p := by
            gcongr
            rw [schattenQuasiGauge_rpow_eq_tsum hp0 T]
            have hsum_eq : (∑' k : ℕ, ENNReal.ofReal (TauCeti.decreasingRearrangement σ k) ^ p) =
                ∑' k : ℕ, (T.singularValue k : ℝ≥0∞) ^ p := by
              refine tsum_congr fun k ↦ ?_
              rw [← hsv k, ENNReal.ofReal_coe_nnreal]
            rw [← hsum_eq]
            exact sum_ofReal_rpow_le_tsum_decreasingRearrangement
              hσ_tend.bddAbove_range_of_cofinite hp0 s
        _ = (ENNReal.ofReal C * T.schattenQuasiGauge p) ^ p :=
            (ENNReal.mul_rpow_of_nonneg _ _ hp0.le).symm
    have hinv := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hp0.le)
    rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
      ENNReal.rpow_one, ENNReal.rpow_one] at hinv
  have hpart_tend : Tendsto part atTop (𝓝 T) := by
    simpa [HasSum, SummationFilter.unconditional_filter, part] using hsumT
  have htend : Tendsto (fun s : Finset ι ↦ blockUpperTriangularProj 𝒦 n (part s))
      atTop (𝓝 (blockUpperTriangularProj 𝒦 n T)) :=
    ((continuous_blockUpperTriangularProj 𝒦 n).tendsto T).comp hpart_tend
  exact (ContinuousLinearMap.lowerSemicontinuous_schattenQuasiGauge hp0).isClosed_preimage
    (ENNReal.ofReal C * T.schattenQuasiGauge p) |>.mem_of_tendsto htend
    (Eventually.of_forall hpart_le)

/-- **Section 7 Remark Theorem (`treugol_proektor_p-1.tex`, lines 842–847).**
For every nontrivial complex Hilbert space $\mathcal{K}$, $0 < p \le 1$, and $n \in \mathbb{N}$,
the block upper triangular projection $\mathcal{P}_n^{\mathcal{K}}$ on
$\bigoplus_{j=1}^n \mathcal{K}$ has the exact same $\mathbf{S}_p \to \mathbf{S}_p$ transformer
$p$-quasinorm as the scalar $n \times n$ upper triangular projection $\mathcal{P}_n$:
$$\|\mathcal{P}_n^{\mathcal{K}}\|_{\mathbf{S}_p \to \mathbf{S}_p} =
\|\mathcal{P}_n\|_{\mathbf{S}_p \to \mathbf{S}_p}.$$ -/
theorem blockTransformerPNorm_blockUpperTriangularProj_eq
    (𝒦 : Type*) [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦]
    [Nontrivial 𝒦] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    blockTransformerPNorm p (blockUpperTriangularProj 𝒦 n) =
      transformerPNorm p (upperTriangularProj n) := by
  let S : Set ℝ := { r : ℝ | ∃ T : lp (fun _ : Fin n ↦ 𝒦) 2 →L[ℂ] lp (fun _ : Fin n ↦ 𝒦) 2,
    T.MemSchatten p ∧ T.schattenQuasiGauge p ≤ 1 ∧
      (blockUpperTriangularProj 𝒦 n T).MemSchatten p ∧
      r = ((blockUpperTriangularProj 𝒦 n T).schattenQuasiGauge p).toReal }
  have hS_ne : S.Nonempty := by
    refine ⟨0, 0, ContinuousLinearMap.memSchatten_zero hp0, ?_, ?_, ?_⟩
    · rw [ContinuousLinearMap.schattenQuasiGauge_zero hp0]; exact zero_le_one
    · rw [map_zero]; exact ContinuousLinearMap.memSchatten_zero hp0
    · simp [ContinuousLinearMap.schattenQuasiGauge_zero hp0]
  have hS_upper : ∀ r ∈ S, r ≤ transformerPNorm p (upperTriangularProj n) := by
    rintro r ⟨T, hT, hT1, _, rfl⟩
    have hle : (blockUpperTriangularProj 𝒦 n T).schattenQuasiGauge p ≤
        ENNReal.ofReal (transformerPNorm p (upperTriangularProj n)) := by
      refine (schattenQuasiGauge_blockUpperTriangularProj_le 𝒦 hp0 hp1 n hT).trans ?_
      calc ENNReal.ofReal (transformerPNorm p (upperTriangularProj n)) * T.schattenQuasiGauge p
          ≤ ENNReal.ofReal (transformerPNorm p (upperTriangularProj n)) * 1 := by gcongr
        _ = ENNReal.ofReal (transformerPNorm p (upperTriangularProj n)) := mul_one _
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (transformerPNorm_nonneg hp0 _)] at hto
  have hS_bdd : BddAbove S := ⟨transformerPNorm p (upperTriangularProj n), hS_upper⟩
  rw [blockTransformerPNorm_def]
  refine le_antisymm (csSup_le hS_ne hS_upper) ?_
  -- Lower bound: embed scalar matrices via a unit vector `v₀ : 𝒦`.
  obtain ⟨w, hw⟩ := exists_ne (0 : 𝒦)
  let v₀ : 𝒦 := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have hv₀ : ‖v₀‖ = 1 := by
    simp [v₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hv₀_inner : ⟪v₀, v₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv₀]; simp
  let ι : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] lp (fun _ : Fin n ↦ 𝒦) 2 :=
    { toLinearMap :=
        { toFun := fun x ↦ ⟨fun i ↦ x.ofLp i • v₀, lp_fin_memLp2 _⟩
          map_add' := fun x y ↦ by
            ext i
            simp only [lp.coeFn_add, Pi.add_apply, PiLp.add_apply]
            exact add_smul (x.ofLp i) (y.ofLp i) v₀
          map_smul' := fun c x ↦ by
            ext i
            simp only [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, RingHom.id_apply]
            exact mul_smul c (x.ofLp i) v₀ }
      norm_map' := fun x ↦ by
        have hsq : ‖(⟨fun i ↦ x.ofLp i • v₀, lp_fin_memLp2 _⟩ :
            lp (fun _ : Fin n ↦ 𝒦) 2)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [lp_two_norm_sq, tsum_fintype, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change ‖x.ofLp i • v₀‖ ^ 2 = _
          rw [norm_smul, hv₀, mul_one]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let π : lp (fun _ : Fin n ↦ 𝒦) 2 →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ WithLp.toLp 2 (fun i : Fin n ↦ ⟪v₀, y i⟫_ℂ)
        map_add' := fun x y ↦ by ext i; simp [inner_add_right]
        map_smul' := fun c x ↦ by ext i; simp [inner_smul_right] }
      1 (fun y ↦ by
        rw [one_mul]
        have hsq : ‖WithLp.toLp 2 (fun i : Fin n ↦ ⟪v₀, y i⟫_ℂ)‖ ^ 2 ≤ ‖y‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, lp_two_norm_sq, tsum_fintype]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          change ‖⟪v₀, y i⟫_ℂ‖ ^ 2 ≤ _
          have hcs : ‖⟪v₀, y i⟫_ℂ‖ ≤ ‖y i‖ := by
            simpa [hv₀] using norm_inner_le_norm v₀ (y i)
          exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)
  have hπ_norm : ‖π‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hπι : ∀ z, π (ι z) = z := fun z ↦ by
    ext i
    change ⟪v₀, z.ofLp i • v₀⟫_ℂ = z.ofLp i
    rw [inner_smul_right, hv₀_inner, mul_one]
  let lift : Matrix (Fin n) (Fin n) ℂ →
      (lp (fun _ : Fin n ↦ 𝒦) 2 →L[ℂ] lp (fun _ : Fin n ↦ 𝒦) 2) :=
    fun B ↦ ι.toContinuousLinearMap ∘L (Matrix.toEuclideanLin B).toContinuousLinearMap ∘L π
  have hlift_gauge : ∀ B : Matrix (Fin n) (Fin n) ℂ,
      (lift B).schattenQuasiGauge p = ENNReal.ofReal (Matrix.schattenNorm p B) := by
    intro B
    rw [← schattenQuasiGauge_toEuclideanLin_eq hp0 B]
    refine le_antisymm ?_ ?_
    · exact schattenQuasiGauge_comp_comp_le_of_norm_le_one hp0
        ι.norm_toContinuousLinearMap_le hπ_norm
    · have hback : (Matrix.toEuclideanLin B).toContinuousLinearMap =
          π ∘L lift B ∘L ι.toContinuousLinearMap := by
        refine ContinuousLinearMap.ext fun x ↦ ?_
        simp only [lift, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          hπι]
      rw [hback]
      exact schattenQuasiGauge_comp_comp_le_of_norm_le_one hp0
        hπ_norm ι.norm_toContinuousLinearMap_le
  have hlift_proj : ∀ B : Matrix (Fin n) (Fin n) ℂ,
      blockUpperTriangularProj 𝒦 n (lift B) = lift (upperTriangularProj n B) := by
    intro B
    ext y i
    rw [blockUpperTriangularProj_apply_coord]
    have hL : ∀ j : Fin n, lift B (blockSingle 𝒦 n j (y j)) i =
        (B i j * ⟪v₀, y j⟫_ℂ) • v₀ := fun j ↦ by
      change (Matrix.toEuclideanLin B (π (blockSingle 𝒦 n j (y j)))).ofLp i • v₀ = _
      congr 1
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
        dotProduct]
      rw [Finset.sum_eq_single j]
      · change B i j * ⟪v₀, blockSingle 𝒦 n j (y j) j⟫_ℂ = _
        simp
      · intro k _ hkj
        change B i k * ⟪v₀, blockSingle 𝒦 n j (y j) k⟫_ℂ = 0
        simp [hkj]
      · intro hmem; exact (hmem (Finset.mem_univ j)).elim
    simp_rw [hL]
    change (∑ j : Fin n, if i ≤ j then (B i j * ⟪v₀, y j⟫_ℂ) • v₀ else 0) =
      (Matrix.toEuclideanLin (upperTriangularProj n B) (π y)).ofLp i • v₀
    have hsum_eq : (∑ j : Fin n, if i ≤ j then (B i j * ⟪v₀, y j⟫_ℂ) • v₀ else 0) =
        (∑ j : Fin n, if i ≤ j then B i j * ⟪v₀, y j⟫_ℂ else 0) • v₀ := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    rw [hsum_eq]
    congr 1
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
      dotProduct, upperTriangularProj_apply, Matrix.hadamard_apply, upperTriangularMask_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (if i ≤ j then B i j * ⟪v₀, y j⟫_ℂ else 0) =
      (if i ≤ j then (1 : ℂ) else 0) * B i j * ⟪v₀, y j⟫_ℂ
    split_ifs <;> simp
  refine (transformerPNorm_le_iff hp0 (upperTriangularProj n)).mpr fun B hB ↦ ?_
  have hmem : Matrix.schattenNorm p (upperTriangularProj n B) ∈ S := by
    refine ⟨lift B,
      (ContinuousLinearMap.memSchatten_iff_schattenQuasiGauge_lt_top p _).mpr
        (by rw [hlift_gauge]; exact ENNReal.ofReal_lt_top),
      by rw [hlift_gauge, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hB,
      (ContinuousLinearMap.memSchatten_iff_schattenQuasiGauge_lt_top p _).mpr
        (by rw [hlift_proj, hlift_gauge]; exact ENNReal.ofReal_lt_top),
      by rw [hlift_proj, hlift_gauge, ENNReal.toReal_ofReal (Matrix.schattenNorm_nonneg p _)]⟩
  exact le_csSup hS_bdd hmem

end BlockTriangularProjection

end
end
end Papers.arxiv_2402_08045
