module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott McCullough, Georgios Tsikalas, "The
   complete Pick property for pairs of kernels and Shimorin's factorization", arXiv:2405.16319,
   https://arxiv.org/abs/2405.16319v3, DOI: https://doi.org/10.1112/jlms.70325. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16319.Defs

import PaperLib.Analysis.InnerProductSpace.BlockOperator
import PaperLib.Analysis.ReproducingKernel.Leech
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Non-Diagonal Strong Shimorin Certificates for the Bergman Kernel

This module constructs the one-parameter family of rank-one non-diagonal complete Pick certificates
for `bergmanKernel` (`bergmanCertMap`, `bergmanCertDom`, `bergmanCertKernel`, `bergmanCertDefect`),
proves mutual non-inclusion with `(1 / √2)𝔻`, proves `not_isCompletePickKernel_bergman_ball` on
every disc `r𝔻` (`0 < r ≤ 1`), and proves the non-existence of a minimum strong Shimorin
certificate (`exists_bergman_certFamily_no_minimum`, `isCompletePickPair_bergman_szegoNine`,
`posSemidef_szegoNine_div_bergmanCertKernel`, and
`not_exists_min_strongShimorinCert_bergman_szegoNine`).

## Source correspondence

Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`: Example 8.1 (eg:0), Eq. (8.1) (e:eg0:1), Eq. (8.2) (anothereg), and
Corollary 8.4 (nonmin).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_16319

open Complex ContinuousLinearMap Filter InnerProductSpace Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Private Kernel and Algebraic Helpers -/

private lemma posSemidef_rankOne_conj {X : Type*} (f : X → ℂ) :
    Matrix.PosSemidef fun z w ↦ f z * conj (f w) := by
  have heq : (fun z w ↦ star (star (f z)) * star (f w)) = fun z w ↦ f z * conj (f w) := by
    ext z w; simp [RCLike.star_def]
  exact heq ▸ TauCeti.posSemidef_rankOne (fun z ↦ star (f z))

private lemma psd_diag_pos_im_zero {X : Type*} {k : X → X → ℂ} (hk : Matrix.PosSemidef k)
    {x : X} (hne : k x x ≠ 0) : 0 < (k x x).re ∧ (k x x).im = 0 :=
  ⟨lt_of_le_of_ne (RCLike.nonneg_iff.mp (hk.diag_nonneg (i := x))).1 fun h0 ↦
    hne (Complex.ext h0.symm (RCLike.nonneg_iff.mp (hk.diag_nonneg (i := x))).2),
    (RCLike.nonneg_iff.mp (hk.diag_nonneg (i := x))).2⟩

private lemma one_sub_mul_conj_ne_zero {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    1 - z * conj w ≠ 0 := by
  refine sub_ne_zero.mpr fun h ↦ lt_irrefl (1 : ℝ) ?_
  have hnorm : ‖z * conj w‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]; nlinarith [norm_nonneg z, norm_nonneg w]
  rwa [← h, norm_one] at hnorm

private lemma bergmanKernel_ne_zero_of_lt_one {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    bergmanKernel z w ≠ 0 := by
  rw [bergmanKernel_apply]; exact inv_ne_zero (pow_ne_zero 2 (one_sub_mul_conj_ne_zero hz hw))

private lemma posSemidef_inv_one_sub_conj_mul {X : Type*} {φ : X → ℂ} (hφ : ∀ x, ‖φ x‖ < 1) :
    Matrix.PosSemidef fun z w ↦ (1 - φ z * conj (φ w))⁻¹ := by
  let f : X → Metric.ball (0 : ℂ) 1 := fun x ↦
    ⟨conj (φ x), by rw [mem_ball_zero_iff, RCLike.norm_conj]; exact hφ x⟩
  have heq : (fun z w ↦ (1 - φ z * conj (φ w))⁻¹) =
      Matrix.submatrix (Matrix.of (TauCeti.druryArvesonKernel ℂ (E := ℂ))) f f := by
    ext z w; simp [TauCeti.druryArvesonKernel_def, f, mul_comm]
  exact heq ▸ (TauCeti.posSemidef_druryArvesonKernel ℂ (E := ℂ)).submatrix f

private lemma isCompletePickKernel_inv_one_sub_conj_mul {X : Type} [Nonempty X] {φ : X → ℂ}
    (hφ : ∀ x, ‖φ x‖ < 1) : IsCompletePickKernel fun z w ↦ (1 - φ z * conj (φ w))⁻¹ := by
  have hs_ne (z w : X) : (1 - φ z * conj (φ w))⁻¹ ≠ 0 :=
    inv_ne_zero (one_sub_mul_conj_ne_zero (hφ z) (hφ w))
  have hirr : IsIrreducibleKernel (fun z w ↦ (1 - φ z * conj (φ w))⁻¹) :=
    isIrreducibleKernel_iff.mpr ⟨inferInstance,
      fun ⟨_, _, ⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩, _, _, hzero⟩ ↦ hs_ne z₁ z₂ (hzero z₁ hz₁ z₂ hz₂)⟩
  refine ((isCompletePickKernel_irreducible_tfae (posSemidef_inv_one_sub_conj_mul hφ)
    (fun x ↦ hs_ne x x) hirr).out 3 1).mp ?_
  refine ⟨ℂ, inferInstance, inferInstance, inferInstance, fun _ ↦ 1, fun x ↦ conj (φ x),
    fun _ ↦ one_ne_zero, fun x ↦ by simpa [RCLike.norm_conj] using hφ x, fun z w ↦ ?_⟩
  simp [mul_comm]

private lemma posSemidef_bergman_of_lt_one {X : Type*} {φ : X → ℂ} (hφ : ∀ x, ‖φ x‖ < 1) :
    Matrix.PosSemidef fun z w ↦ bergmanKernel (φ z) (φ w) := by
  have heq : (fun z w ↦ bergmanKernel (φ z) (φ w)) =
      fun z w ↦ (1 - φ z * conj (φ w))⁻¹ * (1 - φ z * conj (φ w))⁻¹ := by
    ext z w; simp [bergmanKernel_apply, sq]
  exact heq ▸ posSemidef_mul' (posSemidef_inv_one_sub_conj_mul hφ)
    (posSemidef_inv_one_sub_conj_mul hφ)

private lemma isCompletePickKernel_const_mul {X : Type*} {s : X → X → ℂ} {c : ℝ}
    (hc : 0 < c) (hs : IsCompletePickKernel s) :
    IsCompletePickKernel fun z w ↦ (c : ℂ) * s z w := by
  let δ : X → ℂ := fun _ ↦ (Real.sqrt c : ℂ)
  have hδ_ne (x : X) : δ x ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'
  have hres : (fun z w ↦ (c : ℂ) * s z w) = rescaleKernel δ s := by
    ext z w; simp [rescaleKernel_apply, δ, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hc.le]
  rw [hres]; refine isCompletePickKernel_iff.mpr (isCompletePickPair_iff.mpr
    ⟨posSemidef_rescaleKernel δ hs.posSemidef, posSemidef_rescaleKernel δ hs.posSemidef,
      fun n N z W hP ↦ ?_⟩)
  have hP_orig : (pickMatrix s s z W).PosSemidef := by
    have heq : pickMatrix s s z W =
        (c⁻¹ : ℝ) • pickMatrix (rescaleKernel δ s) (rescaleKernel δ s) z W := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_inv, pickMatrix_apply, ← hres]
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'; field_simp [hc0]
    exact heq ▸ hP.smul (inv_nonneg.mpr hc.le)
  obtain ⟨Φ, hΦ_psd, hΦ_int⟩ :=
    (isCompletePickPair_iff.mp (isCompletePickKernel_iff.mp hs)).2.2 n N z W hP_orig
  exact ⟨Φ, (posSemidef_matrixMultiplierDefect_iff _ _ _).mpr <|
    (posSemidef_multiplierDefectKernel_rescaleKernel_iff hδ_ne s s _).mpr <|
      (posSemidef_matrixMultiplierDefect_iff _ _ _).mp hΦ_psd, hΦ_int⟩

private lemma posSemidef_opKernel_conjugate {X E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : X → (E →L[ℂ] F)) {K : Matrix X X (E →L[ℂ] E)} (hK : K.PosSemidef) :
    (Matrix.of fun x y ↦ T x ∘L K x y ∘L (T y).adjoint).PosSemidef := by
  classical
  rw [posSemidef_iff_re_sum_kernel']; refine ⟨?_, fun vv ↦ ?_⟩
  · ext x y; simp [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_assoc, show (K y x).adjoint = K x y from hK.isHermitian.apply x y]
  · let vv' : X →₀ E := Finsupp.onFinset vv.support (fun x ↦ (T x).adjoint (vv x))
      fun x hx ↦ Finsupp.mem_support_iff.mpr fun h0 ↦ hx (by simp [h0])
    have hsub : vv'.support ⊆ vv.support := Finsupp.support_onFinset_subset
    have hsum : (vv.sum fun w u ↦ vv.sum fun x u' ↦
          ⟪(Matrix.of fun a b ↦ T a ∘L K a b ∘L (T b).adjoint) x w u, u'⟫_ℂ) =
        vv'.sum fun w u ↦ vv'.sum fun x u' ↦ ⟪K x w u, u'⟫_ℂ := by
      rw [Finsupp.sum_of_support_subset vv' hsub _ (fun _ _ ↦ by simp)]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finsupp.sum_of_support_subset vv' hsub _ (fun _ _ ↦ by simp)]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [vv', ContinuousLinearMap.adjoint_inner_right]
    rw [hsum]; exact hK.re_sum_kernel' vv'

private lemma isCompletePickPair_of_one_sub_mul_self {X : Type*}
    {k ℓ h : X → X → ℂ} (hk_psd : Matrix.PosSemidef k) (hℓ_cp : IsCompletePickKernel ℓ)
    (hh_psd : Matrix.PosSemidef h) (hk_ne : ∀ z w, k z w ≠ 0) (hℓ_ne : ∀ z w, ℓ z w ≠ 0)
    (hirr : IsIrreducibleKernel ℓ) (hk_eq : ∀ z w, k z w = (1 - h z w) * ℓ z w) :
    IsCompletePickPair k ℓ := by
  classical
  refine isCompletePickPair_iff.mpr ⟨hk_psd, hℓ_cp.posSemidef, fun n N z W hP ↦ ?_⟩
  let L := hh_psd.KolmogorovSpace; let ψ : X → L := hh_psd.kolmogorovFeature
  have hk_diag (x : X) := psd_diag_pos_im_zero hk_psd (hk_ne x x)
  have hℓ_diag (x : X) := psd_diag_pos_im_zero hℓ_cp.posSemidef (hℓ_ne x x)
  have hψ_lt (x : X) : ‖ψ x‖ < 1 := by
    refine (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, Matrix.PosSemidef.norm_kolmogorovFeature_sq hh_psd]
    have hh_im : (h x x).im = 0 := (RCLike.nonneg_iff.mp (hh_psd.diag_nonneg (i := x))).2
    have hre := congrArg Complex.re (hk_eq x x)
    rw [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hh_im,
      (hℓ_diag x).2, sub_zero, mul_zero, sub_zero] at hre
    change (h x x).re < 1; nlinarith [(hk_diag x).1, (hℓ_diag x).1]
  let G := EuclideanSpace ℂ (Fin N); let E₁ := WithLp 2 (Fin N → L); let E := WithLp 2 (G × E₁)
  let OpΨ (x : X) : E₁ →L[ℂ] G := LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 fun a : Fin N ↦ ⟪ψ x, u.ofLp a⟫_ℂ
      map_add' := fun u₁ u₂ ↦ PiLp.ext fun a ↦ inner_add_right (ψ x) (u₁.ofLp a) (u₂.ofLp a)
      map_smul' := fun c u ↦ PiLp.ext fun a ↦ inner_smul_right (ψ x) (u.ofLp a) c }
    ‖ψ x‖ fun u ↦ (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp <| by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ ↦ by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  have hOpΨ_adj (x : X) (u : G) :
      (OpΨ x).adjoint u = WithLp.toLp 2 fun a : Fin N ↦ u.ofLp a • ψ x := by
    refine ext_inner_right ℂ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by
      simp [OpΨ, inner_smul_left, RCLike.inner_apply, mul_comm]
  have hOpΨ_comp_adj (x y : X) :
      OpΨ x ∘L (OpΨ y).adjoint = h x y • ContinuousLinearMap.id ℂ G := by
    refine ContinuousLinearMap.ext fun u ↦ PiLp.ext fun a ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, OpΨ, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, hOpΨ_adj, WithLp.ofLp_toLp, inner_smul_right,
      Matrix.PosSemidef.inner_kolmogorovFeature hh_psd, smul_apply, ContinuousLinearMap.id_apply,
      mul_comm, ψ]; rfl
  have hOpΨ_norm (x : X) : ‖OpΨ x‖ < 1 :=
    (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _).trans_lt (hψ_lt x)
  have hW_eq (i j : Fin n) (hij : z i = z j) : W i = W j := by
    refine sub_eq_zero.mp ?_; ext a b; let idx2 : Fin 2 → Fin n × Fin N := ![(i, a), (j, a)]
    have hquad : 0 ≤ (star (![(1 : ℂ), -1]) ⬝ᵥ
        ((pickMatrix k ℓ z W).submatrix idx2 idx2) *ᵥ ![(1 : ℂ), -1]).re :=
      (hP.submatrix idx2).re_dotProduct_nonneg ![(1 : ℂ), -1]
    have hval : star (![(1 : ℂ), -1]) ⬝ᵥ
        ((pickMatrix k ℓ z W).submatrix idx2 idx2) *ᵥ ![(1 : ℂ), -1] =
        -(k (z i) (z i) * (((W i - W j) * (W i - W j)ᴴ) a a)) := by
      simp only [idx2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.star_apply, star_one, star_neg, Matrix.submatrix_apply,
        pickMatrix_apply, Matrix.one_apply_eq, mul_one, hij, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.conjTranspose_sub, Matrix.sub_apply]; ring
    have hre : (((W i - W j) * (W i - W j)ᴴ) a a).re = ∑ r : Fin N, ‖(W i - W j) a r‖ ^ 2 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.re_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have him : (((W i - W j) * (W i - W j)ᴴ) a a).im = 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.im_sum]
      exact Finset.sum_eq_zero fun r _ ↦ by rw [Complex.mul_conj, Complex.ofReal_im]
    rw [hval, Complex.neg_re, Complex.mul_re, (hk_diag (z i)).2, him, mul_zero, sub_zero, hre]
      at hquad
    have hsum : ∑ r : Fin N, ‖(W i - W j) a r‖ ^ 2 ≤ 0 := by
      nlinarith [(hk_diag (z i)).1, Finset.sum_nonneg (s := (Finset.univ : Finset (Fin N)))
        (f := fun r ↦ ‖(W i - W j) a r‖ ^ 2) (fun r _ ↦ sq_nonneg _)]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      ((Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖(W i - W j) a r‖) (Finset.mem_univ b)).trans
        hsum) (sq_nonneg _)))
  let Y : Set X := Set.range z; let idx : Y → Fin n := fun y ↦ y.2.choose
  have hidx (y : Y) : z (idx y) = y.1 := y.2.choose_spec
  let H_of (x : X) (T : G →L[ℂ] G) : E →L[ℂ] G :=
    WithLp.fstL 2 ℂ G E₁ + (T ∘L OpΨ x) ∘L WithLp.sndL 2 ℂ G E₁
  have hH_comp_adj (x y : X) (Tx Ty : G →L[ℂ] G) : H_of x Tx ∘L (H_of y Ty).adjoint =
      ContinuousLinearMap.id ℂ G + h x y • (Tx ∘L Ty.adjoint) := by
    have hadj : (H_of y Ty).adjoint =
        WithLp.inlL 2 ℂ G E₁ + WithLp.inrL 2 ℂ G E₁ ∘L (OpΨ y).adjoint ∘L Ty.adjoint := by
      simp [H_of, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
        WithLp.adjoint_fstL ℂ G E₁, WithLp.adjoint_sndL ℂ G E₁]
    rw [hadj]
    calc H_of x Tx ∘L (WithLp.inlL 2 ℂ G E₁ + WithLp.inrL 2 ℂ G E₁ ∘L (OpΨ y).adjoint ∘L Ty.adjoint)
        = (WithLp.fstL 2 ℂ G E₁ ∘L WithLp.inlL 2 ℂ G E₁ +
            (WithLp.fstL 2 ℂ G E₁ ∘L WithLp.inrL 2 ℂ G E₁) ∘L (OpΨ y).adjoint ∘L Ty.adjoint) +
          ((Tx ∘L OpΨ x) ∘L (WithLp.sndL 2 ℂ G E₁ ∘L WithLp.inlL 2 ℂ G E₁) +
            (Tx ∘L OpΨ x) ∘L (WithLp.sndL 2 ℂ G E₁ ∘L WithLp.inrL 2 ℂ G E₁) ∘L
              (OpΨ y).adjoint ∘L Ty.adjoint) := by
          simp only [H_of, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
            ContinuousLinearMap.comp_assoc]; abel
      _ = ContinuousLinearMap.id ℂ G + h x y • (Tx ∘L Ty.adjoint) := by
          simp only [WithLp.fstL_comp_inlL, WithLp.fstL_comp_inrL, WithLp.sndL_comp_inlL,
            WithLp.sndL_comp_inrL, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
            ContinuousLinearMap.id_comp, add_zero, zero_add, ContinuousLinearMap.comp_assoc]
          rw [← ContinuousLinearMap.comp_assoc (OpΨ x) (OpΨ y).adjoint, hOpΨ_comp_adj x y]
          simp [ContinuousLinearMap.smul_comp]
  let B : Y → (G →L[ℂ] G) := fun y ↦ (W (idx y)).toEuclideanLin.toContinuousLinearMap
  let A : Y → (E →L[ℂ] G) := fun y ↦ H_of y.1 (B y)
  have hAB_psd : (Matrix.of fun y₁ y₂ : Y ↦
      ℓ y₁.1 y₂.1 • (A y₁ ∘L (A y₂).adjoint - B y₁ ∘L (B y₂).adjoint)).PosSemidef := by
    have heq : matrixMultiplierDefect (fun y₁ y₂ : Y ↦ k y₁.1 y₂.1) (fun y₁ y₂ : Y ↦ ℓ y₁.1 y₂.1)
        (fun y : Y ↦ W (idx y)) = (pickMatrix k ℓ z W).submatrix
          (fun p : Y × Fin N ↦ (idx p.1, p.2)) (fun p : Y × Fin N ↦ (idx p.1, p.2)) := by
      ext ⟨y₁, a⟩ ⟨y₂, b⟩; simp [hidx]
    have hop := (posSemidef_matrixMultiplierDefect_iff (fun y₁ y₂ : Y ↦ k y₁.1 y₂.1)
      (fun y₁ y₂ : Y ↦ ℓ y₁.1 y₂.1) (fun y : Y ↦ W (idx y))).mp (heq ▸ hP.submatrix _)
    have heq_op : (Matrix.of fun y₁ y₂ : Y ↦
          ℓ y₁.1 y₂.1 • (A y₁ ∘L (A y₂).adjoint - B y₁ ∘L (B y₂).adjoint)) =
        multiplierDefectKernel (fun y₁ y₂ : Y ↦ k y₁.1 y₂.1) (fun y₁ y₂ : Y ↦ ℓ y₁.1 y₂.1) B := by
      refine Matrix.ext fun y₁ y₂ ↦ ContinuousLinearMap.ext fun v ↦ ?_
      simp only [Matrix.of_apply, A, hH_comp_adj, multiplierDefectKernel_apply, smul_apply,
        sub_apply, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        hk_eq, smul_sub, smul_add, smul_smul]
      rw [show (1 - h y₁.1 y₂.1) * ℓ y₁.1 y₂.1 = ℓ y₁.1 y₂.1 - ℓ y₁.1 y₂.1 * h y₁.1 y₂.1 by ring,
        sub_smul]; abel
    exact heq_op ▸ hop
  obtain ⟨Φop, hΦop_psd, hΦop_int⟩ :=
    leech_of_isIrreducible_isCompletePickKernel hℓ_cp (fun x ↦ hℓ_ne x x) hirr Y A B hAB_psd
  have hΦop_norm (x : X) : ‖Φop x‖ ≤ 1 := by
    rw [← ContinuousLinearMap.adjoint.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]; have hre := hΦop_psd.re_sum_kernel' (Finsupp.single x v)
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      multiplierDefectKernel_apply, inner_sub_left, inner_smul_left, inner_smul_left,
      ← ContinuousLinearMap.adjoint_inner_right] at hre
    rw [show conj (ℓ x x) = ((ℓ x x).re : ℂ) from Complex.ext (by simp) (by simp [(hℓ_diag x).2]),
      map_sub, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hre
    simp [pow_two] at hre
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [pow_two, pow_two]; nlinarith [(hℓ_diag x).1])
  let Φ₁ (x : X) : G →L[ℂ] G := WithLp.fstL 2 ℂ G E₁ ∘L Φop x
  let Φ₂ (x : X) : G →L[ℂ] E₁ := WithLp.sndL 2 ℂ G E₁ ∘L Φop x
  have hΦ₂_norm (x : X) : ‖Φ₂ x‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, ContinuousLinearMap.comp_apply, WithLp.sndL_apply]
    have h1 : ‖(Φop x v).snd‖ ≤ ‖Φop x v‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖(Φop x v).fst‖]
    exact h1.trans (((Φop x).le_opNorm v).trans
      (by simpa using mul_le_mul_of_nonneg_right (hΦop_norm x) (norm_nonneg v)))
  have hΨΦ₂_lt (x : X) : ‖OpΨ x ∘L Φ₂ x‖ < 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt <|
    (mul_le_of_le_one_right (norm_nonneg _) (hΦ₂_norm x)).trans_lt (hOpΨ_norm x)
  let invTerm (x : X) : G →L[ℂ] G := ↑(Units.oneSub (OpΨ x ∘L Φ₂ x) (hΨΦ₂_lt x))⁻¹
  have hinv_left (x : X) : invTerm x ∘L (1 - OpΨ x ∘L Φ₂ x) = 1 :=
    (Units.oneSub (OpΨ x ∘L Φ₂ x) (hΨΦ₂_lt x)).inv_mul
  have hinv_right (x : X) : (1 - OpΨ x ∘L Φ₂ x) ∘L invTerm x = 1 :=
    (Units.oneSub (OpΨ x ∘L Φ₂ x) (hΨΦ₂_lt x)).mul_inv
  let Rop (x : X) : G →L[ℂ] G := Φ₁ x ∘L invTerm x
  have hRop_eq (x : X) : H_of x (Rop x) ∘L Φop x = Rop x := by
    have hsplit : Rop x - Rop x ∘L (OpΨ x ∘L Φ₂ x) = Φ₁ x := by
      calc Rop x - Rop x ∘L (OpΨ x ∘L Φ₂ x)
          = Φ₁ x ∘L (invTerm x ∘L (1 - OpΨ x ∘L Φ₂ x)) := by
            simp [Rop, ContinuousLinearMap.comp_sub, ContinuousLinearMap.one_def,
              ContinuousLinearMap.comp_assoc]
        _ = Φ₁ x := by rw [hinv_left x, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv := congrArg (fun T : G →L[ℂ] G ↦ T v) hsplit
    simp only [H_of, Φ₁, Φ₂, add_apply, sub_apply, ContinuousLinearMap.comp_apply] at hv ⊢
    exact eq_of_sub_eq_zero (by rw [← hv]; abel)
  let R : X → Matrix (Fin N) (Fin N) ℂ := fun x ↦ Matrix.toEuclideanLin.symm (Rop x).toLinearMap
  have hR_clm (x : X) : (R x).toEuclideanLin.toContinuousLinearMap = Rop x :=
    ContinuousLinearMap.ext fun v ↦ by
      change Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm (Rop x).toLinearMap) v = Rop x v
      simp
  refine ⟨R, ?_, fun i ↦ ?_⟩
  · rw [posSemidef_matrixMultiplierDefect_iff]; simp only [hR_clm]
    have hdef_eq : multiplierDefectKernel k ℓ Rop = Matrix.of fun x y ↦
        H_of x (Rop x) ∘L multiplierDefectKernel ℓ ℓ Φop x y ∘L (H_of y (Rop y)).adjoint := by
      refine Matrix.ext fun x y ↦ ContinuousLinearMap.ext fun v ↦ ?_
      have h1 := congrArg (fun T : G →L[ℂ] G ↦ T v) (hH_comp_adj x y (Rop x) (Rop y))
      have h2 := congrArg (fun T : G →L[ℂ] G ↦ T v)
        (show (H_of x (Rop x) ∘L Φop x) ∘L (H_of y (Rop y) ∘L Φop y).adjoint =
            Rop x ∘L (Rop y).adjoint by rw [hRop_eq x, hRop_eq y])
      simp only [multiplierDefectKernel_apply, Matrix.of_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_comp, add_apply, smul_apply, map_sub, map_smul,
        ContinuousLinearMap.id_apply, hk_eq] at h1 h2 ⊢
      rw [h1, h2, smul_add, smul_smul,
        show (1 - h x y) * ℓ x y = ℓ x y - ℓ x y * h x y by ring, sub_smul]; abel
    exact hdef_eq ▸ posSemidef_opKernel_conjugate (fun x ↦ H_of x (Rop x)) hΦop_psd
  · let y : Y := ⟨z i, ⟨i, rfl⟩⟩
    have hB_eq : B y ∘L (1 - OpΨ y.1 ∘L Φ₂ y.1) = Φ₁ y.1 := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hv := congrArg (fun T : G →L[ℂ] G ↦ T v) (hΦop_int y)
      simp only [A, H_of, Φ₁, Φ₂, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, map_sub] at hv ⊢
      exact eq_of_sub_eq_zero (by rw [← hv]; abel)
    have hRop_y : Rop y.1 = B y := by
      calc Rop y.1 = (B y ∘L (1 - OpΨ y.1 ∘L Φ₂ y.1)) ∘L invTerm y.1 := by simp only [Rop, hB_eq]
        _ = B y ∘L ((1 - OpΨ y.1 ∘L Φ₂ y.1) ∘L invTerm y.1) := ContinuousLinearMap.comp_assoc _ _ _
        _ = B y := by rw [hinv_right y.1, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
    have h1 : R (z i) = W (idx y) := Matrix.toEuclideanLin.injective <| LinearMap.ext fun v ↦
      congrArg (fun T : G →L[ℂ] G ↦ T v) ((hR_clm (z i)).trans hRop_y)
    exact h1.trans (hW_eq (idx y) i (hidx y))

/-! ### 2. One-Parameter Non-Diagonal Certificates for the Bergman Kernel -/

/-- Rational map `g_μ(z) = (conj μ * z / ‖μ‖) * ((2 - z * conj μ) / √(2 - ‖μ‖²))` generating the
rank-one non-diagonal complete Pick certificate `s_μ` for the Bergman kernel. -/
def bergmanCertMap (μ z : ℂ) : ℂ :=
  (conj μ * z / (‖μ‖ : ℂ)) * ((2 - z * conj μ) / (Real.sqrt (2 - ‖μ‖ ^ 2) : ℂ))
theorem bergmanCertMap_def (μ z : ℂ) : bergmanCertMap μ z =
    (conj μ * z / (‖μ‖ : ℂ)) * ((2 - z * conj μ) / (Real.sqrt (2 - ‖μ‖ ^ 2) : ℂ)) := by rfl

/-- Domain `D_μ = {z ∈ 𝔻 : ‖g_μ(z)‖ < 1}` on which both the Bergman kernel and `s_μ` are defined. -/
def bergmanCertDom (μ : ℂ) : Set ℂ := {z ∈ Metric.ball (0 : ℂ) 1 | ‖bergmanCertMap μ z‖ < 1}
theorem bergmanCertDom_def (μ : ℂ) :
    bergmanCertDom μ = {z ∈ Metric.ball (0 : ℂ) 1 | ‖bergmanCertMap μ z‖ < 1} := by rfl

@[simp, grind =] theorem mem_bergmanCertDom_iff (μ z : ℂ) :
    z ∈ bergmanCertDom μ ↔ z ∈ Metric.ball (0 : ℂ) 1 ∧ ‖bergmanCertMap μ z‖ < 1 := Iff.rfl

/-- Rank-one non-diagonal complete Pick certificate `s_μ(z, w) = (1 - g_μ(z) * conj (g_μ(w)))⁻¹`. -/
def bergmanCertKernel (μ z w : ℂ) : ℂ := (1 - bergmanCertMap μ z * conj (bergmanCertMap μ w))⁻¹
theorem bergmanCertKernel_def (μ z w : ℂ) :
    bergmanCertKernel μ z w = (1 - bergmanCertMap μ z * conj (bergmanCertMap μ w))⁻¹ := by rfl

/-- Defect kernel `h_μ(z, w) = 2 * z * conj w * (z - μ) * conj (w - μ) / ((1 - z * conj w)² *
(2 - ‖μ‖²))` associated with the Bergman kernel and `bergmanCertKernel μ`. -/
def bergmanCertDefect (μ z w : ℂ) : ℂ :=
  2 * z * conj w * (z - μ) * conj (w - μ) / ((1 - z * conj w) ^ 2 * (2 - (‖μ‖ : ℂ) ^ 2))
theorem bergmanCertDefect_def (μ z w : ℂ) : bergmanCertDefect μ z w =
    2 * z * conj w * (z - μ) * conj (w - μ) / ((1 - z * conj w) ^ 2 * (2 - (‖μ‖ : ℂ) ^ 2)) := by rfl

private lemma norm_bergmanCertMap {μ : ℂ} (hμ0 : 0 < ‖μ‖) (_hμ1 : ‖μ‖ < 1) (z : ℂ) :
    ‖bergmanCertMap μ z‖ = ‖z‖ * ‖2 - z * conj μ‖ / Real.sqrt (2 - ‖μ‖ ^ 2) := by
  rw [bergmanCertMap_def, norm_mul, norm_div, norm_div, norm_mul, RCLike.norm_conj,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg μ),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_div_cancel_left₀ _ hμ0.ne', mul_div_assoc]

private lemma bergmanCertMap_mul_conj {μ : ℂ} (hμ0 : 0 < ‖μ‖) (hμ1 : ‖μ‖ < 1) (z w : ℂ) :
    bergmanCertMap μ z * conj (bergmanCertMap μ w) =
      z * conj w * (2 - z * conj μ) * (2 - μ * conj w) / (2 - (‖μ‖ : ℂ) ^ 2) := by
  have h2pos : 0 < 2 - ‖μ‖ ^ 2 := by nlinarith [norm_nonneg μ]
  have hμ_ne : (‖μ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ0.ne'
  have hsq_ne : (Real.sqrt (2 - ‖μ‖ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h2pos).ne'
  have hμconj : conj μ * μ = (‖μ‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hsqrt_sq : (Real.sqrt (2 - ‖μ‖ ^ 2) : ℂ) ^ 2 = 2 - (‖μ‖ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h2pos.le]; push_cast; rfl
  have h2m_ne : (2 : ℂ) - (‖μ‖ : ℂ) ^ 2 ≠ 0 := by simpa using Complex.ofReal_ne_zero.mpr h2pos.ne'
  simp only [bergmanCertMap_def, map_mul, map_div₀, map_sub, map_ofNat, starRingEnd_self_apply,
    Complex.conj_ofReal]
  field_simp [hμ_ne, hsq_ne, h2m_ne]; rw [hsqrt_sq]
  linear_combination (z * conj w * (2 - z * conj μ) * (2 - μ * conj w) * (2 - (‖μ‖ : ℂ) ^ 2)) *
    hμconj

/-- For every `μ ∈ ℂ` with `0 < ‖μ‖ < 1`, the disc `(1 / 3)𝔻` is contained in `bergmanCertDom μ`. -/
theorem ball_one_third_subset_bergmanCertDom {μ : ℂ} (hμ0 : 0 < ‖μ‖) (hμ1 : ‖μ‖ < 1) :
    Metric.ball (0 : ℂ) (1 / 3) ⊆ bergmanCertDom μ := by
  intro z hz; rw [mem_ball_zero_iff] at hz; refine ⟨mem_ball_zero_iff.mpr (by linarith), ?_⟩
  rw [norm_bergmanCertMap hμ0 hμ1 z]
  have h2pos : 0 < 2 - ‖μ‖ ^ 2 := by nlinarith [norm_nonneg μ]
  have hsqrt_gt : (1 : ℝ) < Real.sqrt (2 - ‖μ‖ ^ 2) := by
    rw [Real.lt_sqrt zero_le_one]; nlinarith [norm_nonneg μ]
  have htri : ‖2 - z * conj μ‖ ≤ 2 + ‖z‖ * ‖μ‖ := (norm_sub_le _ _).trans (by simp)
  have hnum : ‖z‖ * ‖2 - z * conj μ‖ < 1 :=
    (mul_le_mul_of_nonneg_left htri (norm_nonneg z)).trans_lt (by
      have hzm : ‖z‖ * ‖μ‖ < 1 / 3 := by nlinarith [norm_nonneg z, norm_nonneg μ]
      nlinarith [norm_nonneg z])
  exact (div_lt_one (Real.sqrt_pos.mpr h2pos)).mpr (hnum.trans hsqrt_gt)

/-- For `0 < ‖μ‖ < 1`, `bergmanCertKernel μ` is a complete Pick kernel on `bergmanCertDom μ`. -/
theorem isCompletePickKernel_bergmanCertKernel {μ : ℂ} (hμ0 : 0 < ‖μ‖) (hμ1 : ‖μ‖ < 1) :
    IsCompletePickKernel fun z w : bergmanCertDom μ ↦ bergmanCertKernel μ z.1 w.1 := by
  have : Nonempty (bergmanCertDom μ) :=
    ⟨⟨0, ball_one_third_subset_bergmanCertDom hμ0 hμ1 (Metric.mem_ball_self (by norm_num))⟩⟩
  exact isCompletePickKernel_inv_one_sub_conj_mul (fun z : bergmanCertDom μ ↦ z.2.2)

/-- For `‖μ‖ < 1`, `bergmanCertDefect μ` is positive semidefinite on `Metric.ball (0 : ℂ) 1`. -/
theorem posSemidef_bergmanCertDefect_ball {μ : ℂ} (hμ1 : ‖μ‖ < 1) :
    Matrix.PosSemidef fun z w : Metric.ball (0 : ℂ) 1 ↦ bergmanCertDefect μ z.1 w.1 := by
  have h2pos : 0 < 2 - ‖μ‖ ^ 2 := by nlinarith [norm_nonneg μ]
  let f : Metric.ball (0 : ℂ) 1 → ℂ := fun z ↦ z.1 * (z.1 - μ)
  have hprod := (posSemidef_mul' (posSemidef_rankOne_conj f)
    (posSemidef_bergman_of_lt_one fun z : Metric.ball (0 : ℂ) 1 ↦ mem_ball_zero_iff.mp z.2)).smul
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) h2pos.le)
  have heq : (fun z w : Metric.ball (0 : ℂ) 1 ↦
      (2 / (2 - ‖μ‖ ^ 2) : ℝ) • (f z * conj (f w) * bergmanKernel z.1 w.1)) =
      fun z w : Metric.ball (0 : ℂ) 1 ↦ bergmanCertDefect μ z.1 w.1 := by
    ext z w; simp only [bergmanCertDefect_def, bergmanKernel_apply, f, Complex.real_smul, map_mul,
      div_eq_mul_inv, mul_inv]; push_cast; ring
  exact heq ▸ hprod

/-- For `0 < ‖μ‖ < 1`, `bergmanCertDefect μ` is positive semidefinite on `bergmanCertDom μ`. -/
theorem posSemidef_bergmanCertDefect {μ : ℂ} (_hμ0 : 0 < ‖μ‖) (hμ1 : ‖μ‖ < 1) :
    Matrix.PosSemidef fun z w : bergmanCertDom μ ↦ bergmanCertDefect μ z.1 w.1 := by
  let ι : bergmanCertDom μ → Metric.ball (0 : ℂ) 1 := fun z ↦ ⟨z.1, z.2.1⟩
  have heq : (fun z w : bergmanCertDom μ ↦ bergmanCertDefect μ z.1 w.1) =
      (Matrix.of fun z w : Metric.ball (0 : ℂ) 1 ↦ bergmanCertDefect μ z.1 w.1).submatrix ι ι := rfl
  exact heq ▸ (posSemidef_bergmanCertDefect_ball hμ1).submatrix ι

/-- Algebraic defect identity on `ball (0 : ℂ) 1` (`0 < ‖μ‖ < 1`): `(g_μ(z) conj(g_μ(w)) - 1) *
bergmanKernel z w + 1 = bergmanCertDefect μ z w`. -/
theorem bergmanCertMap_mul_conj_sub_one_mul_bergman_add_one {μ : ℂ} (hμ0 : 0 < ‖μ‖)
    (hμ1 : ‖μ‖ < 1) {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (bergmanCertMap μ z * conj (bergmanCertMap μ w) - 1) * bergmanKernel z w + 1 =
      bergmanCertDefect μ z w := by
  have h2pos : 0 < 2 - ‖μ‖ ^ 2 := by nlinarith [norm_nonneg μ]
  have h2m_ne : (2 : ℂ) - (‖μ‖ : ℂ) ^ 2 ≠ 0 := by simpa using Complex.ofReal_ne_zero.mpr h2pos.ne'
  have h1zw_ne := one_sub_mul_conj_ne_zero (mem_ball_zero_iff.mp hz) (mem_ball_zero_iff.mp hw)
  have hμconj : conj μ * μ = (‖μ‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [bergmanKernel_apply, bergmanCertDefect_def, bergmanCertMap_mul_conj hμ0 hμ1 z w]
  simp only [map_sub]; field_simp [h1zw_ne, h2m_ne]
  linear_combination (-2 * z * conj w + (z * conj w) ^ 2) * hμconj

/-- Shimorin factorization on `bergmanCertDom μ` (`0 < ‖μ‖ < 1`):
`bergmanKernel z w = (1 - bergmanCertDefect μ z w) * bergmanCertKernel μ z w`. -/
theorem bergman_eq_one_sub_defect_mul_certKernel {μ : ℂ} (hμ0 : 0 < ‖μ‖) (hμ1 : ‖μ‖ < 1)
    {z w : ℂ} (hz : z ∈ bergmanCertDom μ) (hw : w ∈ bergmanCertDom μ) :
    bergmanKernel z w = (1 - bergmanCertDefect μ z w) * bergmanCertKernel μ z w := by
  have h1g_ne := one_sub_mul_conj_ne_zero hz.2 hw.2
  rw [bergmanCertKernel_def,
    ← bergmanCertMap_mul_conj_sub_one_mul_bergman_add_one hμ0 hμ1 hz.1 hw.1]
  field_simp [h1g_ne]; ring

/-! ### 3. Mutual Non-Inclusion Between `D_μ` and `(1 / √2)𝔻` -/

/-- For real `0 < μ < 1`, the point `1 / √2` belongs to `bergmanCertDom (μ : ℂ)`. -/
theorem one_div_sqrt_two_mem_bergmanCertDom {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) ∈ bergmanCertDom (μ : ℂ) := by
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs2_gt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hμnorm : ‖(μ : ℂ)‖ = μ := by rw [Complex.norm_real, Real.norm_of_nonneg hμ0.le]
  have h2pos : 0 < 2 - μ ^ 2 := by nlinarith
  refine ⟨by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact
    (div_lt_one hs2).mpr hs2_gt, ?_⟩
  rw [norm_bergmanCertMap (by rwa [hμnorm]) (by rwa [hμnorm]), hμnorm]
  have h2sub_pos : 0 ≤ 2 - (1 / Real.sqrt 2) * μ := by
    have h1 : 1 / Real.sqrt 2 < 1 := (div_lt_one hs2).mpr hs2_gt; nlinarith
  have hnorm_z : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ = 1 / Real.sqrt 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnorm_2sub : ‖(2 : ℂ) - ((1 / Real.sqrt 2 : ℝ) : ℂ) * conj (μ : ℂ)‖ =
      2 - (1 / Real.sqrt 2) * μ := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg h2sub_pos]
  rw [hnorm_z, hnorm_2sub, div_lt_one (Real.sqrt_pos.mpr h2pos)]
  have hinv : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hs2_sq]
  have h1 : ((1 / Real.sqrt 2) * (2 - (1 / Real.sqrt 2) * μ)) ^ 2 =
      2 - 2 * (μ / Real.sqrt 2) + μ ^ 2 / 4 := by
    linear_combination (4 - 4 * (1 / Real.sqrt 2) * μ + ((1 / Real.sqrt 2) ^ 2 + 1 / 2) * μ ^ 2) *
      hinv
  have hlt : 5 / 4 < 2 / Real.sqrt 2 := by
    rw [lt_div_iff₀ hs2]
    have : (5 / 4 * Real.sqrt 2) ^ 2 < 2 ^ 2 := by rw [mul_pow, hs2_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hmul := mul_lt_mul_of_pos_left (show 5 / 4 * μ < 2 / Real.sqrt 2 by nlinarith) hμ0
  have hsq : ((1 / Real.sqrt 2) * (2 - (1 / Real.sqrt 2) * μ)) ^ 2 < 2 - μ ^ 2 := by
    rw [h1]; linarith [show μ * (2 / Real.sqrt 2) = 2 * (μ / Real.sqrt 2) by ring,
      show μ * (5 / 4 * μ) = 5 / 4 * μ ^ 2 by ring]
  exact (sq_lt_sq₀ (mul_nonneg (by positivity) h2sub_pos) (Real.sqrt_nonneg _)).mp
    (by rwa [Real.sq_sqrt h2pos.le])

/-- For real `0 < μ < 1`, `bergmanCertDom (μ : ℂ)` is not contained in `ball (0 : ℂ) (1 / √2)`. -/
theorem not_bergmanCertDom_subset_ball_inv_sqrt_two {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ¬ bergmanCertDom (μ : ℂ) ⊆ Metric.ball (0 : ℂ) (1 / Real.sqrt 2) := fun hsub ↦ by
  have hmem := hsub (one_div_sqrt_two_mem_bergmanCertDom hμ0 hμ1)
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hmem
  exact lt_irrefl _ hmem

/-- For `0 < ‖μ‖ < 1`, `Metric.ball (0 : ℂ) (1 / √2)` is not contained in `bergmanCertDom μ`. -/
theorem not_ball_inv_sqrt_two_subset_bergmanCertDom {μ : ℂ} (hμ0 : 0 < ‖μ‖) (hμ1 : ‖μ‖ < 1) :
    ¬ Metric.ball (0 : ℂ) (1 / Real.sqrt 2) ⊆ bergmanCertDom μ := by
  intro hsub; have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h2pos : 0 < 2 - ‖μ‖ ^ 2 := by nlinarith [norm_nonneg μ]
  let f : ℝ → ℝ := fun t ↦ t * (2 + t * ‖μ‖) / Real.sqrt (2 - ‖μ‖ ^ 2)
  have hf_val : 1 < f (1 / Real.sqrt 2) := by
    dsimp only [f]; rw [one_lt_div (Real.sqrt_pos.mpr h2pos)]
    have hinv : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hs2_sq]
    have h1 : ((1 / Real.sqrt 2) * (2 + (1 / Real.sqrt 2) * ‖μ‖)) ^ 2 =
        2 + 2 * (‖μ‖ / Real.sqrt 2) + ‖μ‖ ^ 2 / 4 := by
      linear_combination
        (4 + 4 * (1 / Real.sqrt 2) * ‖μ‖ + ((1 / Real.sqrt 2) ^ 2 + 1 / 2) * ‖μ‖ ^ 2) * hinv
    have hpos : 0 < 2 * (‖μ‖ / Real.sqrt 2) := by positivity
    have hsq : 2 - ‖μ‖ ^ 2 < ((1 / Real.sqrt 2) * (2 + (1 / Real.sqrt 2) * ‖μ‖)) ^ 2 := by
      rw [h1]; nlinarith [sq_nonneg ‖μ‖]
    exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp (by rwa [Real.sq_sqrt h2pos.le])
  obtain ⟨ε, hε0, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_Ioi.preimage (by fun_prop : Continuous f)) (1 / Real.sqrt 2) hf_val
  let t : ℝ := max (1 / Real.sqrt 2 - ε / 2) (1 / (2 * Real.sqrt 2))
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have ht_lt : t < 1 / Real.sqrt 2 := max_lt (by linarith)
    ((div_lt_div_iff₀ (by positivity) hs2).mpr (by linarith))
  have hft : 1 < f t := hball <| Metric.mem_ball.mpr <| by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt), neg_sub]
    linarith [le_max_left (1 / Real.sqrt 2 - ε / 2) (1 / (2 * Real.sqrt 2))]
  let z : ℂ := -((μ / (‖μ‖ : ℂ)) * (t : ℂ))
  have hnorm_z : ‖z‖ = t := by simp [z, Real.norm_of_nonneg ht_pos.le, div_self hμ0.ne']
  have hprod : z * conj μ = -((t * ‖μ‖ : ℝ) : ℂ) := by
    have hμ_ne : (‖μ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ0.ne'
    have hμconj : μ * conj μ = (‖μ‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp only [z, neg_mul, Complex.ofReal_mul]
    rw [show μ / (‖μ‖ : ℂ) * (t : ℂ) * conj μ = (μ * conj μ) / (‖μ‖ : ℂ) * (t : ℂ) by ring,
      hμconj, sq, mul_div_cancel_left₀ _ hμ_ne, mul_comm]
  have hnorm_g : ‖bergmanCertMap μ z‖ = f t := by
    rw [norm_bergmanCertMap hμ0 hμ1 z, hnorm_z, hprod, sub_neg_eq_add,
      show (2 : ℂ) + ((t * ‖μ‖ : ℝ) : ℂ) = ((2 + t * ‖μ‖ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith [(hsub (mem_ball_zero_iff.mpr (hnorm_z ▸ ht_lt))).2]

/-! ### 4. Non-Complete-Pick Property and Absence of a Minimum Certificate -/

/-- For `0 < r ≤ 1`, the Bergman kernel on `Metric.ball (0 : ℂ) r` is not a complete Pick kernel. -/
theorem not_isCompletePickKernel_bergman_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ¬ IsCompletePickKernel (fun z w : Metric.ball (0 : ℂ) r ↦ bergmanKernel z.1 w.1) := by
  let kB : Metric.ball (0 : ℂ) r → Metric.ball (0 : ℂ) r → ℂ := fun z w ↦ bergmanKernel z.1 w.1
  have hlt1 (z : Metric.ball (0 : ℂ) r) : ‖z.1‖ < 1 := (mem_ball_zero_iff.mp z.2).trans_le hr1
  have hkB_psd : Matrix.PosSemidef kB := posSemidef_bergman_of_lt_one hlt1
  have hkB_ne (z w : Metric.ball (0 : ℂ) r) : kB z w ≠ 0 :=
    bergmanKernel_ne_zero_of_lt_one (hlt1 z) (hlt1 w)
  intro hcp; let z₀ : Metric.ball (0 : ℂ) r := ⟨0, Metric.mem_ball_self hr0⟩
  obtain ⟨g, hg_psd, hg_eq⟩ := exists_posSemidef_mul_zeroKernel_of_isCompletePickKernel hcp
    (fun z ↦ hkB_ne z z) (Set.finite_singleton z₀)
  have hg_formula (w v : Metric.ball (0 : ℂ) r) :
      g w v = 2 * (w.1 * conj v.1) - (w.1 * conj v.1) ^ 2 := by
    have h := hg_eq w v
    rw [zeroKernel_singleton hkB_psd (hkB_ne z₀ z₀), schurKernel_apply,
      show kB z₀ z₀ = 1 by simp [kB, z₀], show kB w z₀ = 1 by simp [kB, z₀],
      show kB z₀ v = 1 by simp [kB, z₀], mul_one, div_one] at h
    have hdiv : g w v = (kB w v - 1) / kB w v :=
      (eq_div_iff (hkB_ne w v)).mpr (by rw [mul_comm, ← h])
    rw [hdiv]; simp only [kB, bergmanKernel_apply]
    have h1 := one_sub_mul_conj_ne_zero (hlt1 w) (hlt1 v); field_simp [h1]; ring
  let z₁ : Metric.ball (0 : ℂ) r := ⟨((r / 2 : ℝ) : ℂ), by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith⟩
  let z₂ : Metric.ball (0 : ℂ) r := ⟨(-((r / 2 : ℝ) : ℂ)), by
    rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith⟩
  have hnonneg : 0 ≤ (star (![(1 : ℂ), 1]) ⬝ᵥ
      ((Matrix.of g).submatrix ![z₁, z₂] ![z₁, z₂]) *ᵥ ![(1 : ℂ), 1]).re :=
    (hg_psd.submatrix ![z₁, z₂]).re_dotProduct_nonneg ![(1 : ℂ), 1]
  have hsum : star (![(1 : ℂ), 1]) ⬝ᵥ ((Matrix.of g).submatrix ![z₁, z₂] ![z₁, z₂]) *ᵥ
      ![(1 : ℂ), 1] = (-(r ^ 4 / 4 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.star_apply, star_one, one_mul, mul_one, Matrix.submatrix_apply,
      Matrix.of_apply, hg_formula, z₁, z₂, map_neg, Complex.conj_ofReal]; push_cast; ring
  rw [hsum, Complex.neg_re, Complex.ofReal_re] at hnonneg
  linarith [show 0 < r ^ 4 / 4 by positivity]

private lemma posSemidef_bergmanCertDefect_ball_one_third {μ : ℂ} (hμ1 : ‖μ‖ < 1) :
    Matrix.PosSemidef fun z w : Metric.ball (0 : ℂ) (1 / 3) ↦ bergmanCertDefect μ z.1 w.1 := by
  let ι : Metric.ball (0 : ℂ) (1 / 3) → Metric.ball (0 : ℂ) 1 :=
    fun z ↦ ⟨z.1, mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp z.2).trans (by norm_num))⟩
  have heq : (fun z w : Metric.ball (0 : ℂ) (1 / 3) ↦ bergmanCertDefect μ z.1 w.1) =
      (Matrix.of fun z w : Metric.ball (0 : ℂ) 1 ↦ bergmanCertDefect μ z.1 w.1).submatrix ι ι := rfl
  exact heq ▸ (posSemidef_bergmanCertDefect_ball hμ1).submatrix ι

private lemma no_common_factor_for_bergmanCertFamily :
    ¬ ∃ (s₀ h : Metric.ball (0 : ℂ) (1 / 3) → Metric.ball (0 : ℂ) (1 / 3) → ℂ)
        (f : {μ : ℂ // 0 < ‖μ‖ ∧ ‖μ‖ < 1 / 3} →
          Metric.ball (0 : ℂ) (1 / 3) → Metric.ball (0 : ℂ) (1 / 3) → ℂ),
      IsCompletePickKernel s₀ ∧ Matrix.PosSemidef h ∧
      (∀ z w, bergmanKernel z.1 w.1 = (1 - h z w) * s₀ z w) ∧ ∀ lam, Matrix.PosSemidef (f lam) ∧
        ∀ z w, bergmanCertKernel lam.1 z.1 w.1 = s₀ z w * f lam z w := by
  rintro ⟨s₀, h, f, hs₀_cp, hh_psd, hberg_eq, hf⟩
  let 𝔻₃ := Metric.ball (0 : ℂ) (1 / 3); let z₀ : 𝔻₃ := ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hlt1 (z : 𝔻₃) : ‖z.1‖ < 1 := (mem_ball_zero_iff.mp z.2).trans (by norm_num)
  have hs₀_ne (z w : 𝔻₃) : s₀ z w ≠ 0 := fun hs0 ↦
    bergmanKernel_ne_zero_of_lt_one (hlt1 z) (hlt1 w) (by rw [hberg_eq z w, hs0, mul_zero])
  let k := hh_psd.kolmogorovFeature
  have hk_eq_z₀ (z : 𝔻₃) : k z = k z₀ := by
    by_cases hz : z.1 = 0
    · exact congrArg k (Subtype.ext hz)
    · have hμ0 : 0 < ‖z.1‖ := norm_pos_iff.mpr hz
      have hμ1 : ‖z.1‖ < 1 / 3 := mem_ball_zero_iff.mp z.2
      have hμ1' : ‖z.1‖ < 1 := hμ1.trans (by norm_num)
      let lam : {μ : ℂ // 0 < ‖μ‖ ∧ ‖μ‖ < 1 / 3} := ⟨z.1, hμ0, hμ1⟩
      have hflam_val (u v : 𝔻₃) (hdef0 : bergmanCertDefect lam.1 u.1 v.1 = 0) :
          f lam u v = 1 - h u v := by
        have h2 := bergman_eq_one_sub_defect_mul_certKernel hμ0 hμ1'
          (ball_one_third_subset_bergmanCertDom hμ0 hμ1' u.2)
          (ball_one_third_subset_bergmanCertDom hμ0 hμ1' v.2)
        rw [hdef0, sub_zero, one_mul, (hf lam).2 u v] at h2
        exact (mul_right_cancel₀ (hs₀_ne u v) (by rw [← hberg_eq u v, h2, mul_comm])).symm
      have hq1 : 0 ≤ (star (![(1 : ℂ), -1]) ⬝ᵥ
          ((Matrix.of (f lam)).submatrix ![z₀, z] ![z₀, z]) *ᵥ ![(1 : ℂ), -1]).re :=
        ((hf lam).1.submatrix ![z₀, z]).re_dotProduct_nonneg ![(1 : ℂ), -1]
      have hq1_val : star (![(1 : ℂ), -1]) ⬝ᵥ
          ((Matrix.of (f lam)).submatrix ![z₀, z] ![z₀, z]) *ᵥ ![(1 : ℂ), -1] =
          -(h z₀ z₀ - h z₀ z - h z z₀ + h z z) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.star_apply, star_one, star_neg, Matrix.submatrix_apply,
          Matrix.of_apply, hflam_val z₀ z₀ (by simp [bergmanCertDefect_def, z₀]),
          hflam_val z₀ z (by simp [bergmanCertDefect_def, z₀]),
          hflam_val z z₀ (by simp [bergmanCertDefect_def, z₀]),
          hflam_val z z (by simp [bergmanCertDefect_def, lam])]; ring
      rw [hq1_val, Complex.neg_re] at hq1
      have hnorm_sq : ‖k z - k z₀‖ ^ 2 = (h z₀ z₀ - h z₀ z - h z z₀ + h z z).re := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right]
        simp only [k, Matrix.PosSemidef.inner_kolmogorovFeature hh_psd]
        rw [show h z z - h z z₀ - (h z₀ z - h z₀ z₀) = h z₀ z₀ - h z₀ z - h z z₀ + h z z by ring]
        rfl
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (by linarith) (sq_nonneg _))))
  have hh_const (z w : 𝔻₃) : h z w = h z₀ z₀ := by
    rw [← Matrix.PosSemidef.inner_kolmogorovFeature hh_psd,
      ← Matrix.PosSemidef.inner_kolmogorovFeature hh_psd]
    change ⟪k z, k w⟫_ℂ = ⟪k z₀, k z₀⟫_ℂ; rw [hk_eq_z₀ z, hk_eq_z₀ w]
  have hh_im : (h z₀ z₀).im = 0 := (RCLike.nonneg_iff.mp (hh_psd.diag_nonneg (i := z₀))).2
  have hs_diag := psd_diag_pos_im_zero hs₀_cp.posSemidef (hs₀_ne z₀ z₀)
  have h1c_pos : 0 < 1 - (h z₀ z₀).re := by
    have hre := congrArg Complex.re (hberg_eq z₀ z₀)
    rw [show (bergmanKernel z₀.1 z₀.1).re = 1 by simp [z₀], Complex.mul_re, Complex.sub_re,
      Complex.one_re, Complex.sub_im, Complex.one_im, hh_im, hs_diag.2, sub_zero, mul_zero,
      sub_zero] at hre
    nlinarith [hs_diag.1]
  have heq : (fun z w : 𝔻₃ ↦ bergmanKernel z.1 w.1) =
      fun z w : 𝔻₃ ↦ ((1 - (h z₀ z₀).re : ℝ) : ℂ) * s₀ z w := by
    ext z w; rw [hberg_eq z w, hh_const z w,
      show 1 - h z₀ z₀ = ((1 - (h z₀ z₀).re : ℝ) : ℂ) from Complex.ext (by simp) (by simp [hh_im])]
  exact not_isCompletePickKernel_bergman_ball (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
    (heq ▸ isCompletePickKernel_const_mul h1c_pos hs₀_cp)

/-- There exist `0 < r < 1` and a one-parameter family `{s_μ}_{μ ∈ Λ}` of complete Pick kernels on
`r𝔻` such that each `s_μ` satisfies `bergmanKernel = (1 - h_μ) * s_μ` for a positive-semidefinite
kernel `h_μ`, yet no complete Pick kernel `s₀` satisfying `bergmanKernel = (1 - h) * s₀` divides
every `s_μ` via a positive-semidefinite factor `f_μ`. -/
theorem exists_bergman_certFamily_no_minimum :
    ∃ (r : ℝ) (_ : 0 < r) (_ : r < 1) (Λ : Type)
      (s : Λ → Metric.ball (0 : ℂ) r → Metric.ball (0 : ℂ) r → ℂ),
      (∀ lam, IsCompletePickKernel (s lam)) ∧
      (∀ lam, ∃ h : Metric.ball (0 : ℂ) r → Metric.ball (0 : ℂ) r → ℂ, Matrix.PosSemidef h ∧
        ∀ z w, bergmanKernel z.1 w.1 = (1 - h z w) * s lam z w) ∧
      ¬ ∃ (s₀ h : Metric.ball (0 : ℂ) r → Metric.ball (0 : ℂ) r → ℂ)
          (f : Λ → Metric.ball (0 : ℂ) r → Metric.ball (0 : ℂ) r → ℂ),
        IsCompletePickKernel s₀ ∧ Matrix.PosSemidef h ∧
        (∀ z w, bergmanKernel z.1 w.1 = (1 - h z w) * s₀ z w) ∧
        ∀ lam, Matrix.PosSemidef (f lam) ∧ ∀ z w, s lam z w = s₀ z w * f lam z w := by
  refine ⟨1 / 3, by norm_num, by norm_num, {μ : ℂ // 0 < ‖μ‖ ∧ ‖μ‖ < 1 / 3},
    fun lam z w ↦ bergmanCertKernel lam.1 z.1 w.1, ?_, ?_, no_common_factor_for_bergmanCertFamily⟩
  · intro lam; have hμ1 : ‖lam.1‖ < 1 := lam.2.2.trans (by norm_num)
    have : Nonempty (Metric.ball (0 : ℂ) (1 / 3)) := ⟨⟨0, Metric.mem_ball_self (by norm_num)⟩⟩
    exact isCompletePickKernel_inv_one_sub_conj_mul fun z ↦
      (ball_one_third_subset_bergmanCertDom lam.2.1 hμ1 z.2).2
  · intro lam; have hμ1 : ‖lam.1‖ < 1 := lam.2.2.trans (by norm_num)
    exact ⟨fun z w ↦ bergmanCertDefect lam.1 z.1 w.1, posSemidef_bergmanCertDefect_ball_one_third
      hμ1, fun z w ↦ bergman_eq_one_sub_defect_mul_certKernel lam.2.1 hμ1
        (ball_one_third_subset_bergmanCertDom lam.2.1 hμ1 z.2)
        (ball_one_third_subset_bergmanCertDom lam.2.1 hμ1 w.2)⟩

/-! ### 5. Failure of a Minimum Certificate for `(𝔟, (1 - 9 z w̄)⁻¹)` -/

private lemma posSemidef_one_sub_quad_poly_div_szego {a b : ℂ} (ha0 : 0 < ‖a‖) (hb0 : 0 < ‖b‖)
    (hab : ‖a‖ + ‖b‖ ≤ 1) : Matrix.PosSemidef fun z w : Metric.ball (0 : ℂ) 1 ↦
      (1 - (a * z.1 + b * z.1 ^ 2) * conj (a * w.1 + b * w.1 ^ 2)) / (1 - z.1 * conj w.1) := by
  let 𝔻 := Metric.ball (0 : ℂ) 1
  have hkS := posSemidef_inv_one_sub_conj_mul (fun z : 𝔻 ↦ mem_ball_zero_iff.mp z.2)
  have hk1 := posSemidef_rankOne_conj (fun _ : 𝔻 ↦ (1 : ℂ))
  have hkz := posSemidef_rankOne_conj (fun z : 𝔻 ↦ z.1)
  have hc0 : 0 ≤ 1 - (‖a‖ + ‖b‖) ^ 2 := sub_nonneg.mpr (pow_le_one₀ (by positivity) hab)
  let g : 𝔻 → ℂ := fun z ↦ z.1 * ((‖b‖ : ℂ) * a - (‖a‖ : ℂ) * b * z.1)
  have hK := (((hkS.smul hc0).add (hk1.smul (by positivity : 0 ≤ ‖a‖ ^ 2 + ‖a‖ * ‖b‖))).add
    ((hk1.add hkz).smul (by positivity : 0 ≤ ‖b‖ ^ 2 + ‖a‖ * ‖b‖))).add
    ((posSemidef_mul' (posSemidef_rankOne_conj g) hkS).smul (by positivity : 0 ≤ (‖a‖ * ‖b‖)⁻¹))
  have ha2 : a * conj a = (‖a‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hb2 : b * conj b = (‖b‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  refine Eq.subst (motive := Matrix.PosSemidef) ?_ hK
  ext z w
  have hne := one_sub_mul_conj_ne_zero (mem_ball_zero_iff.mp z.2) (mem_ball_zero_iff.mp w.2)
  have ha_ne : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  have hb_ne : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0.ne'
  change ((1 - (‖a‖ + ‖b‖) ^ 2 : ℝ) : ℂ) * (1 - z.1 * conj w.1)⁻¹ +
      ((‖a‖ ^ 2 + ‖a‖ * ‖b‖ : ℝ) : ℂ) * (1 * conj 1) +
      ((‖b‖ ^ 2 + ‖a‖ * ‖b‖ : ℝ) : ℂ) * (1 * conj 1 + z.1 * conj w.1) +
      (((‖a‖ * ‖b‖)⁻¹ : ℝ) : ℂ) * (g z * conj (g w) * (1 - z.1 * conj w.1)⁻¹) = _
  simp only [g, map_mul, map_sub, map_one, Complex.conj_ofReal]
  push_cast
  have hnum1 : z.1 * ((‖b‖ : ℂ) * a - (‖a‖ : ℂ) * b * z.1) *
      (conj w.1 * ((‖b‖ : ℂ) * conj a - (‖a‖ : ℂ) * conj b * conj w.1)) =
      z.1 * conj w.1 * ((‖b‖ : ℂ) ^ 2 * (‖a‖ : ℂ) ^ 2 -
        (‖a‖ : ℂ) * (‖b‖ : ℂ) * (a * conj b * conj w.1 + conj a * b * z.1) +
        (‖a‖ : ℂ) ^ 2 * (‖b‖ : ℂ) ^ 2 * z.1 * conj w.1) := by
    linear_combination z.1 * conj w.1 * (‖b‖ : ℂ) ^ 2 * ha2 +
      z.1 ^ 2 * conj w.1 ^ 2 * (‖a‖ : ℂ) ^ 2 * hb2
  have hnum2 : (a * z.1 + b * z.1 ^ 2) * conj (a * w.1 + b * w.1 ^ 2) =
      (‖a‖ : ℂ) ^ 2 * z.1 * conj w.1 + a * conj b * z.1 * conj w.1 ^ 2 +
        conj a * b * z.1 ^ 2 * conj w.1 + (‖b‖ : ℂ) ^ 2 * z.1 ^ 2 * conj w.1 ^ 2 := by
    simp only [map_add, map_mul, map_pow]
    linear_combination z.1 * conj w.1 * ha2 + z.1 ^ 2 * conj w.1 ^ 2 * hb2
  rw [hnum1, hnum2]; field_simp [hne, ha_ne, hb_ne]; ring

/-- On `(1 / 3)𝔻`, `bergmanKernel` and `(1 - 9 * z * conj w)⁻¹` form a complete Pick pair. -/
theorem isCompletePickPair_bergman_szegoNine :
    let 𝔻₃ := Metric.ball (0 : ℂ) (1 / 3)
    IsCompletePickPair (fun z w : 𝔻₃ ↦ bergmanKernel z.1 w.1)
      (fun z w : 𝔻₃ ↦ (1 - 9 * z.1 * conj w.1)⁻¹) := by
  intro 𝔻₃; have hlt1 (z : 𝔻₃) : ‖z.1‖ < 1 := (mem_ball_zero_iff.mp z.2).trans (by norm_num)
  have h3lt1 (z : 𝔻₃) : ‖(3 : ℂ) * z.1‖ < 1 := by
    rw [norm_mul, Complex.norm_ofNat]; linarith [mem_ball_zero_iff.mp z.2]
  let kB : 𝔻₃ → 𝔻₃ → ℂ := fun z w ↦ bergmanKernel z.1 w.1
  let ℓ : 𝔻₃ → 𝔻₃ → ℂ := fun z w ↦ (1 - 9 * z.1 * conj w.1)⁻¹
  let h : 𝔻₃ → 𝔻₃ → ℂ := fun z w ↦ (7 * z.1 * conj w.1 + (z.1 * conj w.1) ^ 2) * kB z w
  have hℓ_eq : ℓ = fun z w : 𝔻₃ ↦ (1 - ((3 : ℂ) * z.1) * conj ((3 : ℂ) * w.1))⁻¹ := by
    ext z w; simp only [ℓ, map_mul, map_ofNat]; ring_nf
  have hkB_psd : Matrix.PosSemidef kB := posSemidef_bergman_of_lt_one hlt1
  have h1_9_ne (z w : 𝔻₃) : 1 - 9 * z.1 * conj w.1 ≠ 0 :=
    (show 1 - (3 : ℂ) * z.1 * conj ((3 : ℂ) * w.1) = 1 - 9 * z.1 * conj w.1 by
      simp only [map_mul, map_ofNat]; ring) ▸ one_sub_mul_conj_ne_zero (h3lt1 z) (h3lt1 w)
  have hkB_ne (z w : 𝔻₃) : kB z w ≠ 0 := bergmanKernel_ne_zero_of_lt_one (hlt1 z) (hlt1 w)
  have hℓ_ne (z w : 𝔻₃) : ℓ z w ≠ 0 := inv_ne_zero (h1_9_ne z w)
  have hℓ_cp : IsCompletePickKernel ℓ := by
    have : Nonempty 𝔻₃ := ⟨⟨0, Metric.mem_ball_self (by norm_num)⟩⟩
    exact hℓ_eq ▸ isCompletePickKernel_inv_one_sub_conj_mul h3lt1
  have hℓ_irr : IsIrreducibleKernel ℓ := isIrreducibleKernel_iff.mpr
    ⟨⟨⟨0, Metric.mem_ball_self (by norm_num)⟩⟩,
      fun ⟨_, _, ⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩, _, _, hzero⟩ ↦ hℓ_ne z₁ z₂ (hzero z₁ hz₁ z₂ hz₂)⟩
  have hh_psd : Matrix.PosSemidef h := by
    have heq : (fun z w : 𝔻₃ ↦ 7 * z.1 * conj w.1 + (z.1 * conj w.1) ^ 2) =
        (fun z w : 𝔻₃ ↦ (7 : ℝ) • (z.1 * conj w.1)) + fun z w : 𝔻₃ ↦ z.1 ^ 2 * conj (w.1 ^ 2) := by
      ext z w; simp only [Pi.add_apply, Complex.real_smul, Complex.ofReal_ofNat, map_pow,
        mul_pow]; ring
    exact posSemidef_mul' (heq ▸ ((posSemidef_rankOne_conj fun z : 𝔻₃ ↦ z.1).smul
      (by norm_num : (0 : ℝ) ≤ 7)).add (posSemidef_rankOne_conj fun z : 𝔻₃ ↦ z.1 ^ 2)) hkB_psd
  refine isCompletePickPair_of_one_sub_mul_self hkB_psd hℓ_cp hh_psd hkB_ne hℓ_ne hℓ_irr
    fun z w ↦ ?_
  simp only [kB, bergmanKernel_apply, h]
  have h1zw := one_sub_mul_conj_ne_zero (hlt1 z) (hlt1 w); have h19 := h1_9_ne z w
  field_simp [h1zw, h19]
  rw [show 1 - 9 * z.1 * conj w.1 = 1 - z.1 * conj w.1 * 9 by ring] at h19; field_simp [h19]; ring

/-- For `0 < ‖μ‖ < 1 / 3`, `(1 - 9 * z * conj w)⁻¹ / bergmanCertKernel μ z w` is positive
semidefinite on `(1 / 3)𝔻`. -/
theorem posSemidef_szegoNine_div_bergmanCertKernel {μ : ℂ} (hμ0 : 0 < ‖μ‖) (hμ1 : ‖μ‖ < 1 / 3) :
    let 𝔻₃ := Metric.ball (0 : ℂ) (1 / 3)
    Matrix.PosSemidef fun z w : 𝔻₃ ↦ (1 - 9 * z.1 * conj w.1)⁻¹ / bergmanCertKernel μ z.1 w.1 := by
  intro 𝔻₃; have h2pos : 0 < 2 - ‖μ‖ ^ 2 := by nlinarith [norm_nonneg μ]
  let a : ℂ := (2 / 3 : ℂ) * (conj μ / ((‖μ‖ : ℂ) * (Real.sqrt (2 - ‖μ‖ ^ 2) : ℂ)))
  let b : ℂ := -((1 / 9 : ℂ) * (conj μ ^ 2 / ((‖μ‖ : ℂ) * (Real.sqrt (2 - ‖μ‖ ^ 2) : ℂ))))
  have ha : ‖a‖ = (2 / 3 : ℝ) / Real.sqrt (2 - ‖μ‖ ^ 2) := by
    simp only [a, norm_mul, norm_div, Complex.norm_ofNat, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg μ), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    field_simp [hμ0.ne', (Real.sqrt_pos.mpr h2pos).ne']
  have hb : ‖b‖ = (1 / 9 : ℝ) * ‖μ‖ / Real.sqrt (2 - ‖μ‖ ^ 2) := by
    simp only [b, norm_neg, norm_mul, norm_div, norm_pow, Complex.norm_ofNat, norm_one,
      RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg μ),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    field_simp [hμ0.ne', (Real.sqrt_pos.mpr h2pos).ne']
  have hab : ‖a‖ + ‖b‖ ≤ 1 := by
    have hsqrt_gt : (1 : ℝ) < Real.sqrt (2 - ‖μ‖ ^ 2) := by
      rw [Real.lt_sqrt zero_le_one]; nlinarith [norm_nonneg μ]
    rw [ha, hb, ← add_div, div_le_one (Real.sqrt_pos.mpr h2pos)]; linarith
  let ι : 𝔻₃ → Metric.ball (0 : ℂ) 1 := fun z ↦ ⟨3 * z.1, by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]; linarith [mem_ball_zero_iff.mp z.2]⟩
  have hg_eq (z : 𝔻₃) : bergmanCertMap μ z.1 = a * (ι z).1 + b * (ι z).1 ^ 2 := by
    have hμ_ne : (‖μ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ0.ne'
    have hsq_ne : (Real.sqrt (2 - ‖μ‖ ^ 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h2pos).ne'
    simp only [bergmanCertMap_def, a, b, ι]; field_simp [hμ_ne, hsq_ne]; ring
  have heq : (fun z w : 𝔻₃ ↦ (1 - 9 * z.1 * conj w.1)⁻¹ / bergmanCertKernel μ z.1 w.1) =
      (Matrix.of fun z w : Metric.ball (0 : ℂ) 1 ↦
        (1 - (a * z.1 + b * z.1 ^ 2) * conj (a * w.1 + b * w.1 ^ 2)) /
          (1 - z.1 * conj w.1)).submatrix ι ι := by
    ext z w; simp only [Matrix.submatrix_apply, Matrix.of_apply, bergmanCertKernel_def,
      div_inv_eq_mul, ← hg_eq z, ← hg_eq w, ι, map_mul, map_ofNat]
    rw [div_eq_mul_inv, mul_comm]; congr 2; ring
  exact heq ▸ (posSemidef_one_sub_quad_poly_div_szego (by rw [ha]; positivity)
    (by rw [hb]; positivity) hab).submatrix ι

/-- For `bergmanKernel` and `ℓ(z, w) = (1 - 9 * z * conj w)⁻¹` on `(1 / 3)𝔻`, there does not exist
a strong Shimorin certificate `s` for `(bergmanKernel, ℓ)` dividing every strong Shimorin
certificate `s'` for `(bergmanKernel, ℓ)`. -/
theorem not_exists_min_strongShimorinCert_bergman_szegoNine :
    let 𝔻₃ := Metric.ball (0 : ℂ) (1 / 3)
    let kB : 𝔻₃ → 𝔻₃ → ℂ := fun z w ↦ bergmanKernel z.1 w.1
    let ℓ : 𝔻₃ → 𝔻₃ → ℂ := fun z w ↦ (1 - 9 * z.1 * conj w.1)⁻¹
    ¬ ∃ s : 𝔻₃ → 𝔻₃ → ℂ, IsStrongShimorinCertificate kB ℓ s ∧
        ∀ s' : 𝔻₃ → 𝔻₃ → ℂ, IsStrongShimorinCertificate kB ℓ s' →
          ∃ f : 𝔻₃ → 𝔻₃ → ℂ, Matrix.PosSemidef f ∧ ∀ z w, s' z w = s z w * f z w := by
  intro 𝔻₃ kB ℓ; rintro ⟨s, hs_cert, hmin⟩
  rcases isStrongShimorinCertificate_iff.mp hs_cert with ⟨hs_cp, ⟨h, hh_psd, hkh⟩, _⟩
  have hcert (lam : {μ : ℂ // 0 < ‖μ‖ ∧ ‖μ‖ < 1 / 3}) :
      ∃ f : 𝔻₃ → 𝔻₃ → ℂ, Matrix.PosSemidef f ∧
        ∀ z w, bergmanCertKernel lam.1 z.1 w.1 = s z w * f z w := by
    have hμ1 : ‖lam.1‖ < 1 := lam.2.2.trans (by norm_num)
    have : Nonempty 𝔻₃ := ⟨⟨0, Metric.mem_ball_self (by norm_num)⟩⟩
    have hs'_cp : IsCompletePickKernel (fun z w : 𝔻₃ ↦ bergmanCertKernel lam.1 z.1 w.1) :=
      isCompletePickKernel_inv_one_sub_conj_mul fun z ↦
        (ball_one_third_subset_bergmanCertDom lam.2.1 hμ1 z.2).2
    have hℓ_eq (z w : 𝔻₃) :
        ℓ z w = bergmanCertKernel lam.1 z.1 w.1 * (ℓ z w / bergmanCertKernel lam.1 z.1 w.1) := by
      have hne : bergmanCertKernel lam.1 z.1 w.1 ≠ 0 := by
        rw [bergmanCertKernel_def]; exact inv_ne_zero (one_sub_mul_conj_ne_zero
          (ball_one_third_subset_bergmanCertDom lam.2.1 hμ1 z.2).2
          (ball_one_third_subset_bergmanCertDom lam.2.1 hμ1 w.2).2)
      exact (mul_div_cancel₀ _ hne).symm
    exact hmin (fun z w ↦ bergmanCertKernel lam.1 z.1 w.1) (isStrongShimorinCertificate_iff.mpr
      ⟨hs'_cp, ⟨_, posSemidef_bergmanCertDefect_ball_one_third hμ1, fun z w ↦
        bergman_eq_one_sub_defect_mul_certKernel lam.2.1 hμ1
          (ball_one_third_subset_bergmanCertDom lam.2.1 hμ1 z.2)
          (ball_one_third_subset_bergmanCertDom lam.2.1 hμ1 w.2)⟩,
        ⟨_, posSemidef_szegoNine_div_bergmanCertKernel lam.2.1 lam.2.2, hℓ_eq⟩⟩)
  choose f hf_psd hf_eq using hcert
  exact no_common_factor_for_bergmanCertFamily
    ⟨s, h, f, hs_cp, hh_psd, hkh, fun lam ↦ ⟨hf_psd lam, hf_eq lam⟩⟩

end Papers.arxiv_2405_16319
