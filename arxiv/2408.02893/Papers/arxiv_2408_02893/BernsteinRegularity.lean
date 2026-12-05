/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenguo Liang, Zhengce Zhang, "A priori
   estimates and Liouville-type theorems for the semilinear parabolic equations involving the
   nonlinear gradient source", arXiv:2408.02893, https://arxiv.org/abs/2408.02893, DOI:
   https://doi.org/10.1007/s00526-024-02907-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2408_02893.BernsteinSchauder
public import Papers.arxiv_2408_02893.Defs
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperLib.Analysis.StokesOseenExterior.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Pointwise Bochner Identity and Lemma 2.1 (`lem:Lz`, `arXiv:2408.02893v1`)

This module proves the pointwise Bochner formula `laplacian_norm_sq_grad_eq`, the
Cauchy--Schwarz inequality `laplacian_sq_le_card_mul_hs` (`\eqref{1/N}`), and Lemma 2.1
(`lem_Lz`, `\eqref{Lz-0}`, `main.tex:419-528`) for `z = |∇ v|² η` with `v = f⁻¹(-u)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_02893

open Filter MeasureTheory Metric Set Topology
open InnerProductSpace Laplacian
open TauCeti
open scoped ContDiff Gradient InnerProductSpace Laplacian

section BochnerAndLz

private lemma hilbertSchmidtEnergy_ne_top {E F ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Fintype ι] (T : E →L[ℝ] F) (b : OrthonormalBasis ι ℝ E) :
    T.hilbertSchmidtEnergy b.toHilbertBasis ≠ ⊤ := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_fintype]
  exact ne_of_lt (ENNReal.sum_lt_top.2 fun i _ ↦ ENNReal.pow_lt_top eNorm_lt_top)

private lemma sq_hilbertSchmidtNorm_eq_sum {E F ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [Fintype ι] (T : E →L[ℝ] F) (b : OrthonormalBasis ι ℝ E) :
    T.hilbertSchmidtNorm ^ 2 = ∑ i, ‖T (b i)‖ ^ 2 := by
  rw [T.sq_hilbertSchmidtNorm b.toHilbertBasis, ContinuousLinearMap.hilbertSchmidtEnergy_def,
    tsum_fintype]
  simp only [OrthonormalBasis.coe_toHilbertBasis]
  rw [ENNReal.toReal_sum fun i _ ↦ by simp [ENNReal.pow_eq_top_iff] ]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [ENNReal.toReal_pow, toReal_eNorm]

/-- The Hilbert–Schmidt norm of `D(∇ v)(x)` is bounded by `√(dim E) * ‖D² v(x)‖`. -/
theorem hilbertSchmidtNorm_fderiv_gradient_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v : E → ℝ) (x : E) :
    (fderiv ℝ (gradient v) x).hilbertSchmidtNorm ≤
      √(Module.finrank ℝ E : ℝ) * ‖fderiv ℝ (fderiv ℝ v) x‖ := by
  let b := stdOrthonormalBasis ℝ E
  let R := (InnerProductSpace.toDual ℝ E).symm
  have hcomp : fderiv ℝ (gradient v) x = R.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ v) x) :=
    R.comp_fderiv
  have hT : ‖fderiv ℝ (gradient v) x‖ = ‖fderiv ℝ (fderiv ℝ v) x‖ := by
    rw [hcomp]
    refine le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (fderiv ℝ (fderiv ℝ v) x)) fun u ↦ by
        simpa [R.norm_map] using ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ v) x) u)
      (ContinuousLinearMap.opNorm_le_bound _
        (norm_nonneg (R.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ v) x))) fun u ↦ by
          simpa [R.norm_map] using ContinuousLinearMap.le_opNorm
            (R.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ v) x)) u)
  have hsq : (fderiv ℝ (gradient v) x).hilbertSchmidtNorm ^ 2 ≤
      (Module.finrank ℝ E : ℝ) * ‖fderiv ℝ (fderiv ℝ v) x‖ ^ 2 := by
    rw [sq_hilbertSchmidtNorm_eq_sum _ b, ← hT]
    calc ∑ i, ‖fderiv ℝ (gradient v) x (b i)‖ ^ 2
        ≤ ∑ i : Fin (Module.finrank ℝ E), (‖fderiv ℝ (gradient v) x‖ * ‖b i‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
            (ContinuousLinearMap.le_opNorm _ _) 2
      _ = (Module.finrank ℝ E : ℝ) * ‖fderiv ℝ (gradient v) x‖ ^ 2 := by simp [b.orthonormal.1]
  rw [← Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _),
    ← Real.sqrt_sq (norm_nonneg (fderiv ℝ (fderiv ℝ v) x)), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- Pointwise Bochner identity: `Δ (|∇ v|²) = 2 ⟪∇ v, ∇(Δ v)⟫ + 2 |D² v|²_HS`. -/
theorem laplacian_norm_sq_grad_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {v : E → ℝ} {x : E}
    (hv : ContDiffAt ℝ 3 v x) :
    Δ (fun y ↦ ‖gradient v y‖ ^ 2) x =
      2 * ⟪gradient v x, gradient (Δ v) x⟫_ℝ +
        2 * (fderiv ℝ (gradient v) x).hilbertSchmidtNorm ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [(hv.gradient_right (m := 2) (by norm_num)).laplacian_norm_sq b,
    sq_hilbertSchmidtNorm_eq_sum _ b, TauCeti.PDE.laplacian_gradient_of_contDiffAt hv]
  ring

/-- Cauchy–Schwarz inequality `\eqref{1/N}` (`main.tex:506-507`):
`(Δ v(x))² ≤ dim(E) * |D² v(x)|²_HS`. -/
theorem laplacian_sq_le_card_mul_hs {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v : E → ℝ) (x : E) :
    Δ v x ^ 2 ≤ (Module.finrank ℝ E : ℝ) * (fderiv ℝ (gradient v) x).hilbertSchmidtNorm ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  let R := (InnerProductSpace.toDual ℝ E).symm
  have hΔ : Δ v x = ∑ i, (1 : ℝ) * ⟪fderiv ℝ (gradient v) x (b i), b i⟫_ℝ := by
    rw [laplacian_eq_traceL, traceL_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomp : fderiv ℝ (gradient v) x = R.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ v) x) :=
      R.comp_fderiv
    rw [one_mul, hcomp]
    dsimp only [b, R]
    simp [InnerProductSpace.toDual_symm_apply]
  rw [hΔ, sq_hilbertSchmidtNorm_eq_sum _ b]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans ?_
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  simpa [b.orthonormal.1 i] using abs_real_inner_le_norm (fderiv ℝ (gradient v) x (b i)) (b i)

/-- Gradient bound for `w = |∇ v|²`: `‖∇(|∇ v|²)‖ ≤ 2 |D² v|_HS ‖∇ v‖`. -/
theorem norm_gradient_norm_sq_grad_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {v : E → ℝ} {x : E}
    (hv : ContDiffAt ℝ 2 v x) :
    ‖gradient (fun y ↦ ‖gradient v y‖ ^ 2) x‖ ≤
      2 * (fderiv ℝ (gradient v) x).hilbertSchmidtNorm * ‖gradient v x‖ := by
  have hg_diff : DifferentiableAt ℝ (gradient v) x :=
    (hv.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hhs_nn := ContinuousLinearMap.hilbertSchmidtNorm_nonneg (fderiv ℝ (gradient v) x)
  rw [gradient, LinearIsometryEquiv.norm_map, hg_diff.hasFDerivAt.norm_sq.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  simp only [Real.norm_eq_abs, nsmul_eq_mul, Nat.cast_ofNat]
  calc |2 * ⟪gradient v x, fderiv ℝ (gradient v) x h⟫_ℝ|
      = 2 * |⟪gradient v x, fderiv ℝ (gradient v) x h⟫_ℝ| := by rw [abs_mul, abs_of_pos two_pos]
    _ ≤ 2 * (‖gradient v x‖ * ‖fderiv ℝ (gradient v) x h‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) two_pos.le
    _ ≤ 2 * (‖gradient v x‖ * (‖fderiv ℝ (gradient v) x‖ * ‖h‖)) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ 2 * (‖gradient v x‖ * ((fderiv ℝ (gradient v) x).hilbertSchmidtNorm * ‖h‖)) := by
        gcongr; exact ContinuousLinearMap.norm_le_hilbertSchmidtNorm _
          (stdOrthonormalBasis ℝ E).toHilbertBasis
          (hilbertSchmidtEnergy_ne_top _ (stdOrthonormalBasis ℝ E))
    _ = 2 * (fderiv ℝ (gradient v) x).hilbertSchmidtNorm * ‖gradient v x‖ * ‖h‖ := by ring

private lemma mem_Ioo_self {t δ : ℝ} (hδ : 0 < δ) : t ∈ Ioo (t - δ) (t + δ) :=
  ⟨by linarith, by linarith⟩

private def mulCLE (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ where
  toFun s := c * s
  invFun s := c⁻¹ * s
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := by simp only [RingHom.id_apply, smul_eq_mul]; ring
  left_inv s := by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  right_inv s := by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

private lemma exists_contDiff3_localInverse {f : ℝ → ℝ} {a : ℝ}
    (hf_at : ContDiffAt ℝ 3 f a) (hf₁_pos : 0 < deriv f a) :
    ∃ g : ℝ → ℝ, deriv g (f a) = (deriv f a)⁻¹ ∧ ContDiffAt ℝ 3 g (f a) ∧
      ∀ᶠ y in 𝓝 a, g (f y) = y := by
  let f₁ : ℝ := deriv f a
  let e : ℝ ≃L[ℝ] ℝ := mulCLE f₁ hf₁_pos.ne'
  have he_fderiv : HasFDerivAt f (e : ℝ →L[ℝ] ℝ) a :=
    (hf_at.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun s ↦ by simp [e, mulCLE, f₁, mul_comm])
  have hn3 : (3 : WithTop ℕ∞) ≠ 0 := by decide
  refine ⟨hf_at.localInverse he_fderiv hn3, ?_, hf_at.to_localInverse he_fderiv hn3,
    (hf_at.hasStrictFDerivAt he_fderiv hn3).eventually_left_inverse⟩
  have hg_fderiv : HasFDerivAt (hf_at.localInverse he_fderiv hn3) (e.symm : ℝ →L[ℝ] ℝ) (f a) :=
    (hf_at.hasStrictFDerivAt he_fderiv hn3).to_localInverse.hasFDerivAt
  rw [hg_fderiv.hasDerivAt.deriv]; change f₁⁻¹ * 1 = f₁⁻¹; ring

private lemma local_inv_contDiff3 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I J : Set ℝ}
    (hJ : IsOpen J) {f : ℝ → ℝ} (hf_cd : ContDiffOn ℝ 3 f J) (hf_mono : StrictMonoOn f J)
    (hf_pos : ∀ s ∈ J, 0 < deriv f s) {u v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {t r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hbr : ball x r ⊆ Ω) (hid : Ioo (t - δ) (t + δ) ⊆ I)
    (hv_mem : ∀ y ∈ Ω, ∀ s ∈ I, v y s ∈ J) (hv_eq : ∀ y ∈ Ω, ∀ s ∈ I, -u y s = f (v y s))
    (hu_cont : ContinuousAt (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ -u p.1 p.2) (x, t)) :
    ∃ (r' δ' : ℝ) (g : ℝ → ℝ), 0 < r' ∧ r' ≤ r ∧ 0 < δ' ∧ δ' ≤ δ ∧
      deriv g (-u x t) = (deriv f (v x t))⁻¹ ∧
      ContDiffAt ℝ 3 g (-u x t) ∧
      (∀ y ∈ ball x r', ∀ s ∈ Ioo (t - δ') (t + δ'),
        ContDiffAt ℝ 3 g (-u y s) ∧ v y s = g (-u y s)) := by
  have hxΩ : x ∈ Ω := hbr (mem_ball_self hr)
  have htI : t ∈ I := hid (mem_Ioo_self hδ)
  have hvxt : v x t ∈ J := hv_mem x hxΩ t htI
  have hf_at : ContDiffAt ℝ 3 f (v x t) := hf_cd.contDiffAt (hJ.mem_nhds hvxt)
  obtain ⟨g, hgf_deriv_f, hg_cd3_f, hev_left⟩ := exists_contDiff3_localInverse hf_at (hf_pos _ hvxt)
  have hgf_deriv : deriv g (-u x t) = (deriv f (v x t))⁻¹ := by
    rw [hv_eq x hxΩ t htI]; exact hgf_deriv_f
  have hg_cd3 : ContDiffAt ℝ 3 g (-u x t) := by
    rw [hv_eq x hxΩ t htI]; exact hg_cd3_f
  have hg_ev : ∀ᶠ z in 𝓝 (-u x t), ContDiffAt ℝ 3 g z := hg_cd3.eventually (by decide)
  obtain ⟨ε, hε, hε_sub⟩ := Metric.nhds_basis_ball.mem_iff.1
    (Filter.inter_mem (hJ.mem_nhds hvxt) hev_left)
  have ha_mem : v x t - ε / 2 ∈ J := (hε_sub (mem_ball.2 (by simp [abs_of_pos hε]; linarith))).1
  have hb_mem : v x t + ε / 2 ∈ J := (hε_sub (mem_ball.2 (by simp [abs_of_pos hε]; linarith))).1
  have hIoo_mem : Ioo (f (v x t - ε / 2)) (f (v x t + ε / 2)) ∈ 𝓝 (-u x t) := by
    rw [hv_eq x hxΩ t htI]
    exact isOpen_Ioo.mem_nhds ⟨hf_mono ha_mem hvxt (by linarith), hf_mono hvxt hb_mem (by linarith)⟩
  have hev_u : (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ -u p.1 p.2) ⁻¹'
      ({z | ContDiffAt ℝ 3 g z} ∩ Ioo (f (v x t - ε / 2)) (f (v x t + ε / 2))) ∈
      𝓝 (x, t) :=
    hu_cont.preimage_mem_nhds (Filter.inter_mem hg_ev hIoo_mem)
  rw [nhds_prod_eq] at hev_u
  obtain ⟨U₁, hU₁, V₁, hV₁, hUV₁⟩ := Filter.mem_prod_iff.1 hev_u
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.nhds_basis_ball.mem_iff.1 hU₁
  obtain ⟨δ₁, hδ₁, hδ₁V⟩ := (nhds_basis_Ioo_pos t).mem_iff.1 hV₁
  refine ⟨min r r₁, min δ δ₁, g, lt_min hr hr₁, min_le_left _ _, lt_min hδ hδ₁, min_le_left _ _,
    hgf_deriv, hg_cd3, fun y hy s hs ↦ ?_⟩
  have hy_U₁ : y ∈ U₁ := hr₁U (ball_subset_ball (min_le_right r r₁) hy)
  have hs_V₁ : s ∈ V₁ := hδ₁V (Ioo_subset_Ioo (by linarith [min_le_right δ δ₁])
    (by linarith [min_le_right δ δ₁]) hs)
  have hmem_pair : -u y s ∈ {z | ContDiffAt ℝ 3 g z} ∩
      Ioo (f (v x t - ε / 2)) (f (v x t + ε / 2)) := hUV₁ (Set.mk_mem_prod hy_U₁ hs_V₁)
  refine ⟨hmem_pair.1, ?_⟩
  have hy0 : y ∈ Ω := hbr (ball_subset_ball (min_le_left r r₁) hy)
  have hs0 : s ∈ I := hid (Ioo_subset_Ioo (by linarith [min_le_left δ δ₁])
    (by linarith [min_le_left δ δ₁]) hs)
  have hmem : -u y s ∈ Ioo (f (v x t - ε / 2)) (f (v x t + ε / 2)) := hmem_pair.2
  rw [hv_eq y hy0 s hs0] at hmem
  have hvy := hv_mem y hy0 s hs0
  have hlt1 : v x t - ε / 2 < v y s := by
    by_contra! hle; exact absurd (hf_mono.monotoneOn hvy ha_mem hle) (not_le_of_gt hmem.1)
  have hlt2 : v y s < v x t + ε / 2 := by
    by_contra! hle; exact absurd (hf_mono.monotoneOn hb_mem hvy hle) (not_le_of_gt hmem.2)
  rw [hv_eq y hy0 s hs0]
  have hv_dist : v y s ∈ ball (v x t) ε :=
    mem_ball.2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  exact ((hε_sub hv_dist).2).symm

private lemma bochner_v_eq {N : ℕ} {p q M : ℝ} {f : ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hv_cd3 : ContDiffAt ℝ 3 (fun y ↦ v y t) x) (hux_pos : 0 < -f (v x t))
    (hf_at : ContDiffAt ℝ 3 f (v x t)) (hf₁_pos : 0 < deriv f (v x t))
    (hw_pos : 0 < ‖gradient (fun a ↦ v a t) x‖ ^ 2)
    (hdv_cd1 : ContDiffAt ℝ 1 (fun y ↦ deriv (v y) t) x)
    (hdt_gv : HasDerivAt (fun s ↦ gradient (fun a ↦ v a s) x)
      (gradient (fun y ↦ deriv (v y) t) x) t)
    (hv_pde_ev : (fun y ↦ deriv (v y) t - Δ (fun a ↦ v a t) y) =ᶠ[𝓝 x] fun y ↦
      -((-f (v y t)) ^ p / deriv f (v y t)) -
        M * deriv f (v y t) ^ (q - 1) * (‖gradient (fun a ↦ v a t) y‖ ^ 2) ^ (q / 2) +
        (deriv (deriv f) (v y t) / deriv f (v y t)) * ‖gradient (fun a ↦ v a t) y‖ ^ 2) :
    let f₀ := f (v x t)
    let f₁ := deriv f (v x t)
    let f₂ := deriv (deriv f) (v x t)
    let w₀ := ‖gradient (fun a ↦ v a t) x‖ ^ 2
    let H := (q * M * f₁ ^ (q - 1) * w₀ ^ ((q - 2) / 2) - 2 * (f₂ / f₁)) •
      gradient (fun a ↦ v a t) x
    deriv (fun s ↦ ‖gradient (fun a ↦ v a s) x‖ ^ 2) t -
      Δ (fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2) x +
      ⟪H, gradient (fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2) x⟫_ℝ =
      2 * p * (-f₀) ^ (p - 1) * w₀ + 2 * (f₂ / f₁ ^ 2) * (-f₀) ^ p * w₀ +
      2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x t) * w₀ ^ 2 -
      2 * (q - 1) * M * f₁ ^ (q - 2) * f₂ * w₀ ^ ((q + 2) / 2) -
      2 * (fderiv ℝ (gradient (fun y ↦ v y t)) x).hilbertSchmidtNorm ^ 2 := by
  dsimp only
  let f₁ := deriv f (v x t)
  let f₂ := deriv (deriv f) (v x t)
  have hf1_ne : f₁ ≠ 0 := hf₁_pos.ne'
  let wfn : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2
  have hw_cd2 : ContDiffAt ℝ 2 wfn x := (hv_cd3.gradient_right (m := 2) (by norm_num)).norm_sq ℝ
  have hw_dt : HasDerivAt (fun s ↦ ‖gradient (fun a ↦ v a s) x‖ ^ 2)
      (2 * ⟪gradient (fun a ↦ v a t) x, gradient (fun y ↦ deriv (v y) t) x⟫_ℝ) t := by
    refine hdt_gv.hasFDerivAt.norm_sq.hasDerivAt.congr_deriv ?_
    simp [two_mul, two_smul, gradient, InnerProductSpace.toDual_symm_apply]
  have hΔv_cd1 : ContDiffAt ℝ 1 (Δ fun y ↦ v y t) x := by
    rw [show (Δ fun y ↦ v y t) = fun y ↦ traceL (fderiv ℝ (fderiv ℝ (fun z ↦ v z t)) y) from
      funext (laplacian_eq_traceL _)]
    exact traceL.contDiff.contDiffAt.comp x
      ((hv_cd3.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num))
  have hv_diff : DifferentiableAt ℝ (fun y ↦ v y t) x := hv_cd3.differentiableAt (by norm_num)
  have hw_diff : DifferentiableAt ℝ wfn x := hw_cd2.differentiableAt (by norm_num)
  have hf1_at : ContDiffAt ℝ 2 (deriv f) (v x t) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp (v x t)
      (hf_at.fderiv_right (m := 2) (by norm_num))
  have hf2_at : ContDiffAt ℝ 1 (deriv (deriv f)) (v x t) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp (v x t)
      (hf1_at.fderiv_right (m := 1) (by norm_num))
  have hf_d := (hf_at.differentiableAt (by norm_num)).hasDerivAt
  have hf1_d := (hf1_at.differentiableAt (by norm_num)).hasDerivAt
  have hf2_d := hf2_at.differentiableAt (by simp)
  have h1_1d : HasDerivAt (fun s ↦ -((-f s) ^ p / deriv f s))
      (p * (-f (v x t)) ^ (p - 1) + (f₂ / f₁ ^ 2) * (-f (v x t)) ^ p) (v x t) := by
    have hnegf : HasDerivAt (fun s ↦ (-f s) ^ p) (-f₁ * p * (-f (v x t)) ^ (p - 1)) (v x t) :=
      hf_d.neg.rpow_const (Or.inl hux_pos.ne')
    refine (hnegf.div hf1_d hf1_ne).neg.congr_deriv ?_
    change -((-f₁ * p * (-f (v x t)) ^ (p - 1) * f₁ - (-f (v x t)) ^ p * f₂) / f₁ ^ 2) =
      p * (-f (v x t)) ^ (p - 1) + (f₂ / f₁ ^ 2) * (-f (v x t)) ^ p
    field_simp [hf1_ne]; ring
  have hf1_pow_1d : HasDerivAt (fun s ↦ deriv f s ^ (q - 1))
      ((q - 1) * f₁ ^ (q - 2) * f₂) (v x t) := by
    refine (hf1_d.rpow_const (p := q - 1) (Or.inl hf1_ne)).congr_deriv ?_
    rw [show q - 1 - 1 = q - 2 by ring]; ring
  have h2_fd := ((hf1_pow_1d.comp_hasFDerivAt x hv_diff.hasFDerivAt).const_mul M).fun_mul
    ((Real.hasDerivAt_rpow_const (p := q / 2) (Or.inl hw_pos.ne')).comp_hasFDerivAt x
      hw_diff.hasFDerivAt)
  have hfdf_d : HasDerivAt (fun s ↦ deriv (deriv f) s / deriv f s)
      (deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x t)) (v x t) :=
    (hf2_d.hasDerivAt.div hf1_d hf1_ne).differentiableAt.hasDerivAt
  have htot : HasFDerivAt (fun y ↦
      -((-f (v y t)) ^ p / deriv f (v y t)) -
        M * deriv f (v y t) ^ (q - 1) * (‖gradient (fun a ↦ v a t) y‖ ^ 2) ^ (q / 2) +
        (deriv (deriv f) (v y t) / deriv f (v y t)) * ‖gradient (fun a ↦ v a t) y‖ ^ 2)
      (((p * (-f (v x t)) ^ (p - 1) + (f₂ / f₁ ^ 2) * (-f (v x t)) ^ p) •
          fderiv ℝ (fun y ↦ v y t) x -
        ((q / 2 * wfn x ^ (q / 2 - 1) * (M * f₁ ^ (q - 1))) • fderiv ℝ wfn x +
          (M * ((q - 1) * f₁ ^ (q - 2) * f₂) * wfn x ^ (q / 2)) •
            fderiv ℝ (fun y ↦ v y t) x)) +
        (wfn x • ((deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x t)) •
            fderiv ℝ (fun y ↦ v y t) x) +
          (f₂ / f₁) • fderiv ℝ wfn x)) x := by
    refine (((h1_1d.comp_hasFDerivAt x hv_diff.hasFDerivAt).sub h2_fd).add
      ((hfdf_d.comp_hasFDerivAt x hv_diff.hasFDerivAt).fun_mul hw_diff.hasFDerivAt)
      ).congr_fderiv ?_
    ext u
    simp only [Function.comp_apply, add_apply, sub_apply, smul_apply, smul_eq_mul]
    change _ = (p * (-f (v x t)) ^ (p - 1) + f₂ / f₁ ^ 2 * (-f (v x t)) ^ p) *
        fderiv ℝ (fun y ↦ v y t) x u -
      (q / 2 * wfn x ^ (q / 2 - 1) * (M * f₁ ^ (q - 1)) * fderiv ℝ wfn x u +
        M * ((q - 1) * f₁ ^ (q - 2) * f₂) * wfn x ^ (q / 2) * fderiv ℝ (fun y ↦ v y t) x u) +
      (wfn x * (deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x t) *
          fderiv ℝ (fun y ↦ v y t) x u) +
        f₂ / f₁ * fderiv ℝ wfn x u)
    ring
  have hgrad_pde_v : gradient (fun y ↦ deriv (v y) t - Δ (fun a ↦ v a t) y) x =
      (p * (-f (v x t)) ^ (p - 1) + (f₂ / f₁ ^ 2) * (-f (v x t)) ^ p -
        M * (q - 1) * f₁ ^ (q - 2) * f₂ * wfn x ^ (q / 2) +
        deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x t) * wfn x) •
        gradient (fun a ↦ v a t) x +
      (-(q / 2 * M * f₁ ^ (q - 1) * wfn x ^ ((q - 2) / 2)) + f₂ / f₁) • gradient wfn x := by
    rw [gradient, hv_pde_ev.fderiv_eq, htot.fderiv]
    simp only [map_add, map_sub, map_smul]
    have hg_v : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm
        (fderiv ℝ (fun y ↦ v y t) x) = gradient (fun a ↦ v a t) x := rfl
    have hg_w : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ wfn x) =
        gradient wfn x := rfl
    rw [hg_v, hg_w, show q / 2 - 1 = (q - 2) / 2 by ring]; module
  have hgrad_sub : gradient (fun y ↦ deriv (v y) t - Δ (fun a ↦ v a t) y) x =
      gradient (fun y ↦ deriv (v y) t) x - gradient (Δ fun y ↦ v y t) x :=
    gradient_sub (hdv_cd1.differentiableAt (by simp)) (hΔv_cd1.differentiableAt (by simp))
  rw [hw_dt.deriv, laplacian_norm_sq_grad_eq hv_cd3,
    show 2 * ⟪gradient (fun a ↦ v a t) x, gradient (fun y ↦ deriv (v y) t) x⟫_ℝ -
      (2 * ⟪gradient (fun a ↦ v a t) x, gradient (Δ fun y ↦ v y t) x⟫_ℝ +
        2 * (fderiv ℝ (gradient (fun y ↦ v y t)) x).hilbertSchmidtNorm ^ 2) =
      2 * ⟪gradient (fun a ↦ v a t) x,
        gradient (fun y ↦ deriv (v y) t - Δ (fun a ↦ v a t) y) x⟫_ℝ -
        2 * (fderiv ℝ (gradient (fun y ↦ v y t)) x).hilbertSchmidtNorm ^ 2 from by
      rw [hgrad_sub, inner_sub_right]; ring,
    hgrad_pde_v, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
    inner_smul_left, RCLike.conj_to_real]
  have hpow_q2 : wfn x * wfn x ^ (q / 2) = wfn x ^ ((q + 2) / 2) := by
    nth_rw 1 [← Real.rpow_one (wfn x)]; rw [← Real.rpow_add hw_pos]; congr 1; ring
  have hcomm : ⟪gradient (fun a ↦ v a t) x, gradient wfn x⟫_ℝ =
      ⟪gradient wfn x, gradient (fun a ↦ v a t) x⟫_ℝ := real_inner_comm _ _
  change 2 * ((p * (-f (v x t)) ^ (p - 1) + f₂ / f₁ ^ 2 * (-f (v x t)) ^ p -
      M * (q - 1) * f₁ ^ (q - 2) * f₂ * wfn x ^ (q / 2) +
      deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x t) * wfn x) * wfn x +
    (-(q / 2 * M * f₁ ^ (q - 1) * wfn x ^ ((q - 2) / 2)) + f₂ / f₁) *
      ⟪gradient (fun a ↦ v a t) x, gradient wfn x⟫_ℝ) -
    2 * (fderiv ℝ (gradient (fun y ↦ v y t)) x).hilbertSchmidtNorm ^ 2 +
    (q * M * f₁ ^ (q - 1) * wfn x ^ ((q - 2) / 2) - 2 * (f₂ / f₁)) *
      ⟪gradient (fun a ↦ v a t) x, gradient wfn x⟫_ℝ =
    2 * p * (-f (v x t)) ^ (p - 1) * wfn x +
    2 * (f₂ / f₁ ^ 2) * (-f (v x t)) ^ p * wfn x +
    2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x t) * wfn x ^ 2 -
    2 * (q - 1) * M * f₁ ^ (q - 2) * f₂ * wfn x ^ ((q + 2) / 2) -
    2 * (fderiv ℝ (gradient (fun y ↦ v y t)) x).hilbertSchmidtNorm ^ 2
  rw [hcomm]
  linear_combination -2 * M * (q - 1) * f₁ ^ (q - 2) * f₂ * hpow_q2

/-- Lemma 2.1 (`lem:Lz`, `\eqref{Lz-0}`, `main.tex:419-528`): pointwise parabolic differential
inequality for `z = |∇ v|² η` with `v = f⁻¹(-u)` at any point in `B(x₀, R) × (0, T)` where
`η(x) > 0` and `∇ u(x, t) ≠ 0`, with explicit constant `C₁ = 4`. -/
theorem lem_Lz {N : ℕ} (hN : 0 < N) {p q M : ℝ} (_hp : 1 < p) (hq : 1 < q) (hM : 0 < M)
    {x₀ : EuclideanSpace ℝ (Fin N)} {R T : ℝ} (_hR : 0 < R) (_hT : 0 < T)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu : IsClassicalSemilinearGradientSolOn p q M (ball x₀ R) (Ioo 0 T) u)
    {J : Set ℝ} (hJ : IsOpen J) {f : ℝ → ℝ} (hf_cd : ContDiffOn ℝ 3 f J)
    (hf_mono : StrictMonoOn f J) (hf_pos : ∀ s ∈ J, 0 < deriv f s)
    {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hv_mem : ∀ y ∈ ball x₀ R, ∀ s ∈ Ioo 0 T, v y s ∈ J)
    (hv_eq : ∀ y ∈ ball x₀ R, ∀ s ∈ Ioo 0 T, -u y s = f (v y s))
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη_cd : ContDiff ℝ 2 η)
    {x : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : x ∈ ball x₀ R) (ht : t ∈ Ioo 0 T)
    (hηx : 0 < η x) (hg0 : gradient (fun y ↦ u y t) x ≠ 0) :
    let w : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun y s ↦ ‖gradient (fun a ↦ v a s) y‖ ^ 2
    let z : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun y s ↦ w y s * η y
    let f₀ : ℝ := f (v x t)
    let f₁ : ℝ := deriv f (v x t)
    let f₂ : ℝ := deriv (deriv f) (v x t)
    let f'df : ℝ := deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x t)
    let H : EuclideanSpace ℝ (Fin N) :=
      (q * M * f₁ ^ (q - 1) * w x t ^ ((q - 2) / 2) - 2 * (f₂ / f₁)) •
        gradient (fun a ↦ v a t) x
    0 < u x t ∧
    0 < w x t ∧
    ContDiffAt ℝ 3 (fun y ↦ v y t) x ∧
    DifferentiableAt ℝ (v x) t ∧
    ContDiffAt ℝ 2 (fun y ↦ z y t) x ∧
    DifferentiableAt ℝ (z x) t ∧
    gradient (fun a ↦ u a t) x = -f₁ • gradient (fun a ↦ v a t) x ∧
    deriv (u x) t = -f₁ * deriv (v x) t ∧
    deriv (v x) t - Δ (fun y ↦ v y t) x =
      -((-f₀) ^ p / f₁) - M * f₁ ^ (q - 1) * w x t ^ (q / 2) + (f₂ / f₁) * w x t ∧
    deriv (z x) t - Δ (fun y ↦ z y t) x + ⟪H, gradient (fun y ↦ z y t) x⟫_ℝ ≤
      2 * p * (-f₀) ^ (p - 1) * w x t * η x +
      2 * (f₂ / f₁ ^ 2) * (-f₀) ^ p * w x t * η x +
      2 * f'df * w x t ^ 2 * η x -
      2 * (q - 1) * M * f₁ ^ (q - 2) * f₂ * w x t ^ ((q + 2) / 2) * η x +
      √(N : ℝ) * (fderiv ℝ (gradient η) x).hilbertSchmidtNorm * w x t +
      q * M * f₁ ^ (q - 1) * ‖gradient η x‖ * w x t ^ ((q + 1) / 2) +
      2 * |f₂ / f₁| * ‖gradient η x‖ * w x t ^ ((3 : ℝ) / 2) +
      4 * ‖gradient η x‖ ^ 2 * (η x)⁻¹ * w x t -
      (fderiv ℝ (gradient (fun y ↦ v y t)) x).hilbertSchmidtNorm ^ 2 * η x := by
  dsimp only
  obtain ⟨r, hr, δ, hδ, hbr, hid, hpos_g, hu_cd3, hut_cd1, hdt_g⟩ :=
    c31_near_grad_ne_zero hN hu hx ht hg0
  have hc21 := isClassicalC21On_def.1 (isClassicalSemilinearGradientSolOn_iff.1 hu).1
  have hu_cont : ContinuousAt (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ -u p.1 p.2) (x, t) :=
    ContinuousAt.fun_neg
      (hc21.2.2.2.2.1.continuousAt ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hx, ht⟩))
  obtain ⟨r', δ', g, hr', hr'_le, hδ', hδ'_le, hgf_deriv, hg_cd3, hg_ys⟩ :=
    local_inv_contDiff3 hJ hf_cd hf_mono hf_pos hr hδ hbr hid hv_mem hv_eq hu_cont
  have hr'_sub : ball x r' ⊆ ball x r := ball_subset_ball hr'_le
  have hδ'_sub : Ioo (t - δ') (t + δ') ⊆ Ioo (t - δ) (t + δ) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hf_at : ContDiffAt ℝ 3 f (v x t) := hf_cd.contDiffAt (hJ.mem_nhds (hv_mem x hx t ht))
  have hf₁_pos : 0 < deriv f (v x t) := hf_pos _ (hv_mem x hx t ht)
  let f₁ := deriv f (v x t)
  have hv_cd3_all : ∀ y ∈ ball x r', ContDiffAt ℝ 3 (fun a ↦ v a t) y := fun y hy ↦ by
    have hsp : (fun a ↦ v a t) =ᶠ[𝓝 y] fun a ↦ g (-u a t) :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun a ha ↦
        (hg_ys a ha t (mem_Ioo_self hδ')).2
    have hu_at : ContDiffAt ℝ 3 (fun a ↦ -u a t) y :=
      ((hu_cd3 t (mem_Ioo_self hδ)).contDiffAt (Metric.isOpen_ball.mem_nhds (hr'_sub hy))).neg
    exact ((hg_ys y hy t (mem_Ioo_self hδ')).1.comp y hu_at).congr_of_eventuallyEq hsp
  have hv_cd3 : ContDiffAt ℝ 3 (fun y ↦ v y t) x := hv_cd3_all x (mem_ball_self hr')
  have hux_pos : 0 < u x t := (hpos_g x (mem_ball_self hr) t (mem_Ioo_self hδ)).1
  have hu_dt_all : ∀ y ∈ ball x r', DifferentiableAt ℝ (u y) t := fun y hy ↦
    ((hc21.2.2.2.1 y (hbr (hr'_sub hy))).differentiableOn one_ne_zero t ht).differentiableAt
      (isOpen_Ioo.mem_nhds ht)
  have hv_dt_all : ∀ y ∈ ball x r',
      HasDerivAt (v y) (-(deriv g (-u y t) * deriv (u y) t)) t := fun y hy ↦ by
    have htm : v y =ᶠ[𝓝 t] fun s ↦ g (-u y s) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds (mem_Ioo_self hδ')) fun s hs ↦ (hg_ys y hy s hs).2
    have hgd := ((hg_ys y hy t (mem_Ioo_self hδ')).1.differentiableAt (by norm_num)).hasDerivAt
    exact ((hgd.comp t (hu_dt_all y hy).hasDerivAt.neg).congr_of_eventuallyEq htm).congr_deriv
      (by ring)
  have hv_dt_at : HasDerivAt (v x) (-(f₁⁻¹ * deriv (u x) t)) t := by
    simpa [hgf_deriv] using hv_dt_all x (mem_ball_self hr')
  have hgu_eq_gv : ∀ y ∈ ball x r', ∀ s ∈ Ioo (t - δ') (t + δ'),
      gradient (fun a ↦ v a s) y = -(deriv g (-u y s)) • gradient (fun a ↦ u a s) y := by
    intro y hy s hs
    have hsp : (fun a ↦ v a s) =ᶠ[𝓝 y] fun a ↦ g (-u a s) :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun a ha ↦ (hg_ys a ha s hs).2
    have hus := ((hu_cd3 s (hδ'_sub hs)).contDiffAt (Metric.isOpen_ball.mem_nhds
      (hr'_sub hy))).differentiableAt (by norm_num)
    have hgd := ((hg_ys y hy s hs).1.differentiableAt (by norm_num)).hasDerivAt
    have hfd : fderiv ℝ (fun a ↦ g (-u a s)) y =
        deriv g (-u y s) • (-fderiv ℝ (fun a ↦ u a s) y) :=
      (hgd.comp_hasFDerivAt y hus.hasFDerivAt.fun_neg).fderiv
    rw [gradient, hsp.fderiv_eq, hfd, map_smul, map_neg, ← gradient, smul_neg, neg_smul]
  have hgrad_u_eq : gradient (fun a ↦ u a t) x = -f₁ • gradient (fun a ↦ v a t) x := by
    rw [hgu_eq_gv x (mem_ball_self hr') t (mem_Ioo_self hδ'), hgf_deriv, smul_smul, neg_mul_neg,
      mul_inv_cancel₀ hf₁_pos.ne', one_smul]
  have hdt_u_eq : deriv (u x) t = -f₁ * deriv (v x) t := by
    have hf1_ne : f₁ ≠ 0 := hf₁_pos.ne'
    rw [hv_dt_at.deriv]; field_simp [hf1_ne]
  have hw_pos : 0 < ‖gradient (fun a ↦ v a t) x‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 fun h0 ↦ hg0 (by rw [hgrad_u_eq, h0, smul_zero]))
  have hw_cd2 : ContDiffAt ℝ 2 (fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2) x :=
    (hv_cd3.gradient_right (m := 2) (by norm_num)).norm_sq ℝ
  have hz_cd2 : ContDiffAt ℝ 2 (fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2 * η y) x :=
    hw_cd2.mul hη_cd.contDiffAt
  have hdt_gv : HasDerivAt (fun s ↦ gradient (fun a ↦ v a s) x)
      (gradient (fun y ↦ deriv (v y) t) x) t := by
    have htm : (fun s ↦ gradient (fun a ↦ v a s) x) =ᶠ[𝓝 t]
        fun s ↦ (-(deriv g (-u x s))) • gradient (fun a ↦ u a s) x :=
      eventually_of_mem (isOpen_Ioo.mem_nhds (mem_Ioo_self hδ')) fun s hs ↦
        hgu_eq_gv x (mem_ball_self hr') s hs
    have hg'_cd : ContDiffAt ℝ 2 (deriv g) (-u x t) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp (-u x t)
        (hg_cd3.fderiv_right (m := 2) (by norm_num))
    have hs_coeff : HasDerivAt (fun s ↦ -(deriv g (-u x s)))
        (deriv (deriv g) (-u x t) * deriv (u x) t) t := by
      have h1 := ((hg'_cd.differentiableAt (by norm_num)).hasDerivAt.comp t
        (hu_dt_all x (mem_ball_self hr')).hasDerivAt.fun_neg).fun_neg
      exact h1.congr_deriv (by ring)
    have hderiv_s := (hs_coeff.smul (hdt_g x (mem_ball_self hr) t (mem_Ioo_self hδ)))
      |>.congr_of_eventuallyEq htm
    have hsp_dv : (fun y ↦ deriv (v y) t) =ᶠ[𝓝 x] fun y ↦ -(deriv g (-u y t)) * deriv (u y) t :=
      eventually_of_mem (Metric.ball_mem_nhds x hr') fun y hy ↦ by
        dsimp only; rw [(hv_dt_all y hy).deriv]; ring
    have hu_x_diff := ((hu_cd3 t (mem_Ioo_self hδ)).contDiffAt
      (Metric.ball_mem_nhds x hr)).differentiableAt (by norm_num)
    have hut_x_diff := ((hut_cd1 t (mem_Ioo_self hδ)).contDiffAt
      (Metric.ball_mem_nhds x hr)).differentiableAt (by simp)
    have hgrad_dv : gradient (fun y ↦ deriv (v y) t) x =
        (deriv (deriv g) (-u x t) * deriv (u x) t) • gradient (fun a ↦ u a t) x +
          (-(deriv g (-u x t))) • gradient (fun y ↦ deriv (u y) t) x := by
      have hy_coeff0 := ((hg'_cd.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt x
        hu_x_diff.hasFDerivAt.fun_neg).fun_neg
      have hy_coeff : HasFDerivAt (fun y ↦ -(deriv g (-u y t)))
          (deriv (deriv g) (-u x t) • fderiv ℝ (fun a ↦ u a t) x) x :=
        hy_coeff0.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
      rw [gradient, hsp_dv.fderiv_eq, (hy_coeff.fun_mul hut_x_diff.hasFDerivAt).fderiv,
        map_add, map_smul, map_smul, map_smul, smul_smul, ← gradient, ← gradient, add_comm,
        mul_comm (deriv (u x) t)]
    rw [hgrad_dv]
    exact hderiv_s.congr_deriv (by rw [add_comm])
  have hw_dt_at : HasDerivAt (fun s ↦ ‖gradient (fun a ↦ v a s) x‖ ^ 2)
      (2 * ⟪gradient (fun a ↦ v a t) x, gradient (fun y ↦ deriv (v y) t) x⟫_ℝ) t := by
    refine hdt_gv.hasFDerivAt.norm_sq.hasDerivAt.congr_deriv ?_
    simp [two_mul, two_smul, gradient, InnerProductSpace.toDual_symm_apply]
  have hz_dt_at : HasDerivAt (fun s ↦ ‖gradient (fun a ↦ v a s) x‖ ^ 2 * η x)
      (2 * ⟪gradient (fun a ↦ v a t) x, gradient (fun y ↦ deriv (v y) t) x⟫_ℝ * η x) t :=
    hw_dt_at.mul_const (η x)
  have hv_pde_ball : ∀ y ∈ ball x r', deriv (v y) t - Δ (fun a ↦ v a t) y =
      -((-f (v y t)) ^ p / deriv f (v y t)) -
        M * deriv f (v y t) ^ (q - 1) * (‖gradient (fun a ↦ v a t) y‖ ^ 2) ^ (q / 2) +
        (deriv (deriv f) (v y t) / deriv f (v y t)) * ‖gradient (fun a ↦ v a t) y‖ ^ 2 := by
    intro y hy
    have hy0 := hbr (hr'_sub hy); have hvy_mem := hv_mem y hy0 t ht
    have hfy_pos : 0 < deriv f (v y t) := hf_pos _ hvy_mem
    have hf_at_y : ContDiffAt ℝ 3 f (v y t) := hf_cd.contDiffAt (hJ.mem_nhds hvy_mem)
    have hv_at_y := hv_cd3_all y hy
    have hcomp_eq : f ∘ (fun a ↦ v a t) =ᶠ[𝓝 y] fun a ↦ -u a t :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds (hbr (hr'_sub hy))) fun a ha ↦ by
        simp [Function.comp_apply, hv_eq a ha t ht]
    have hgrad_u_y : gradient (fun a ↦ u a t) y =
        -(deriv f (v y t)) • gradient (fun a ↦ v a t) y := by
      have hfd := ((hf_at_y.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt y
        (hv_at_y.differentiableAt (by norm_num)).hasFDerivAt).fderiv
      have hg1 : gradient (fun a ↦ -u a t) y = deriv f (v y t) • gradient (fun a ↦ v a t) y := by
        rw [gradient, ← hcomp_eq.fderiv_eq, hfd, map_smul, ← gradient]
      rw [show (fun a ↦ -u a t) = -(fun a ↦ u a t) from rfl, gradient_neg] at hg1
      calc gradient (fun a ↦ u a t) y = - -gradient (fun a ↦ u a t) y := (neg_neg _).symm
        _ = -(deriv f (v y t) • gradient (fun a ↦ v a t) y) := by rw [hg1]
        _ = -(deriv f (v y t)) • gradient (fun a ↦ v a t) y := by rw [neg_smul]
    have hdt_u_y : deriv (u y) t = -(deriv f (v y t)) * deriv (v y) t := by
      have hcomp_t : f ∘ v y =ᶠ[𝓝 t] fun s ↦ -u y s :=
        eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ by
          simp [Function.comp_apply, hv_eq y hy0 s hs]
      have hd := ((hf_at_y.differentiableAt (by norm_num)).hasDerivAt.comp t
        (hv_dt_all y hy).differentiableAt.hasDerivAt).deriv
      rw [hcomp_t.deriv_eq, show (fun s ↦ -u y s) = -(u y) from rfl, deriv.neg] at hd
      linarith only [hd]
    have hlap_u_y : -Δ (fun a ↦ u a t) y =
        deriv (deriv f) (v y t) * ‖gradient (fun a ↦ v a t) y‖ ^ 2 +
          deriv f (v y t) * Δ (fun a ↦ v a t) y := by
      have hf2_y : ContDiffAt ℝ 2 f ((fun a ↦ v a t) y) := hf_at_y.of_le (by norm_num)
      have hv2_y : ContDiffAt ℝ 2 (fun a ↦ v a t) y := hv_at_y.of_le (by norm_num)
      have hL := ContDiffAt.laplacian_comp (E := EuclideanSpace ℝ (Fin N)) (q := fun a ↦ v a t)
        hf2_y hv2_y
      have hneg_lap : Δ (fun a ↦ -u a t) y = -Δ (fun a ↦ u a t) y := by
        have hf1 : fderiv ℝ (fun a ↦ -u a t) = fun a ↦ -fderiv ℝ (fun b ↦ u b t) a :=
          funext fun a ↦ fderiv_fun_neg
        rw [laplacian_eq_traceL, laplacian_eq_traceL, hf1, fderiv_fun_neg, map_neg]
      rwa [(laplacian_congr_nhds hcomp_eq).eq_of_nhds, hneg_lap] at hL
    have hpde := (isClassicalSemilinearGradientSolOn_iff.1 hu).2.2 y hy0 t ht
    have huy : u y t = -f (v y t) := by linarith [hv_eq y hy0 t ht]
    rw [hdt_u_y, hgrad_u_y, huy, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos hfy_pos, Real.mul_rpow hfy_pos.le (norm_nonneg _),
      show ‖gradient (fun a ↦ v a t) y‖ ^ q = (‖gradient (fun a ↦ v a t) y‖ ^ 2) ^ (q / 2) by
        rw [← Real.rpow_natCast ‖gradient (fun a ↦ v a t) y‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; ring] at hpde
    have hpow_q : deriv f (v y t) ^ q / deriv f (v y t) = deriv f (v y t) ^ (q - 1) := by
      nth_rw 2 [← Real.rpow_one (deriv f (v y t))]; exact (Real.rpow_sub hfy_pos q 1).symm
    have hkey : -(deriv f (v y t)) * (deriv (v y) t - Δ (fun a ↦ v a t) y) =
        (-f (v y t)) ^ p + M * (deriv f (v y t) ^ q *
          (‖gradient (fun a ↦ v a t) y‖ ^ 2) ^ (q / 2)) -
        deriv (deriv f) (v y t) * ‖gradient (fun a ↦ v a t) y‖ ^ 2 := by
      linear_combination hpde - hlap_u_y
    rw [← hpow_q]; field_simp [hfy_pos.ne']; linarith only [hkey]
  have hdv_cd1 : ContDiffAt ℝ 1 (fun y ↦ deriv (v y) t) x := by
    have hsp : (fun y ↦ deriv (v y) t) =ᶠ[𝓝 x] fun y ↦ -(deriv g (-u y t)) * deriv (u y) t :=
      eventually_of_mem (Metric.ball_mem_nhds x hr') fun y hy ↦ by
        dsimp only; rw [(hv_dt_all y hy).deriv]; ring
    refine ContDiffAt.congr_of_eventuallyEq ?_ hsp
    have hu_at : ContDiffAt ℝ 1 (fun y ↦ -u y t) x :=
      (((hu_cd3 t (mem_Ioo_self hδ)).contDiffAt (Metric.ball_mem_nhds x hr)).of_le
        (by norm_num)).neg
    have hg'_at : ContDiffAt ℝ 1 (deriv g) (-u x t) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp (-u x t)
        ((hg_cd3.of_le (by norm_num) : ContDiffAt ℝ 2 g (-u x t)).fderiv_right (m := 1)
          (by norm_num))
    exact (hg'_at.comp x hu_at).neg.mul
      ((hut_cd1 t (mem_Ioo_self hδ)).contDiffAt (Metric.ball_mem_nhds x hr))
  have hLw := bochner_v_eq (p := p) (q := q) (M := M) hv_cd3
    (by rw [← hv_eq x hx t ht, neg_neg]; exact hux_pos) hf_at hf₁_pos hw_pos hdv_cd1 hdt_gv
    (eventually_of_mem (Metric.ball_mem_nhds x hr') fun y hy ↦ hv_pde_ball y hy)
  dsimp only at hLw
  refine ⟨hux_pos, hw_pos, hv_cd3, hv_dt_at.differentiableAt, hz_cd2, hz_dt_at.differentiableAt,
    hgrad_u_eq, hdt_u_eq, hv_pde_ball x (mem_ball_self hr'), ?_⟩
  let w₀ := ‖gradient (fun a ↦ v a t) x‖ ^ 2
  let f₂ := deriv (deriv f) (v x t)
  let H := (q * M * f₁ ^ (q - 1) * w₀ ^ ((q - 2) / 2) - 2 * (f₂ / f₁)) •
    gradient (fun a ↦ v a t) x
  have hgrad_z : gradient (fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2 * η y) x =
      η x • gradient (fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2) x + w₀ • gradient η x := by
    have hfd := ((hw_cd2.differentiableAt (by norm_num)).hasFDerivAt.fun_mul
      (hη_cd.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [gradient, hfd, map_add, map_smul, map_smul, ← gradient, ← gradient, add_comm]
  have hlap_z : Δ (fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2 * η y) x =
      w₀ * Δ η x + 2 * ⟪gradient η x, gradient (fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2) x⟫_ℝ +
        η x * Δ (fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2) x := by
    rw [(hw_cd2.of_le (by norm_num)).laplacian_fun_mul hη_cd.contDiffAt, real_inner_comm]
  have hLz_eq : deriv (fun s ↦ ‖gradient (fun a ↦ v a s) x‖ ^ 2 * η x) t -
      Δ (fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2 * η y) x +
      ⟪H, gradient (fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2 * η y) x⟫_ℝ =
      η x * (deriv (fun s ↦ ‖gradient (fun a ↦ v a s) x‖ ^ 2) t -
        Δ (fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2) x +
        ⟪H, gradient (fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2) x⟫_ℝ) +
        w₀ * (-Δ η x + ⟪H, gradient η x⟫_ℝ) +
        (-2 * ⟪gradient η x, gradient (fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2) x⟫_ℝ) := by
    rw [hz_dt_at.deriv, hw_dt_at.deriv, hlap_z, hgrad_z, inner_add_right, inner_smul_right,
      inner_smul_right]; ring
  have hΔη_le : |Δ η x| ≤ √(N : ℝ) * (fderiv ℝ (gradient η) x).hilbertSchmidtNorm := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    have hsq : Δ η x ^ 2 ≤ (N : ℝ) * (fderiv ℝ (gradient η) x).hilbertSchmidtNorm ^ 2 := by
      simpa [finrank_euclideanSpace_fin] using laplacian_sq_le_card_mul_hs η x
    exact (Real.sqrt_le_sqrt hsq).trans_eq (by
      rw [Real.sqrt_mul (Nat.cast_nonneg N),
        Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)])
  have h12 : ‖gradient (fun a ↦ v a t) x‖ = w₀ ^ ((1 : ℝ) / 2) := by
    simp only [w₀, ← Real.rpow_natCast ‖gradient (fun a ↦ v a t) x‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hq1 : w₀ * w₀ ^ ((q - 2) / 2) * w₀ ^ ((1 : ℝ) / 2) = w₀ ^ ((q + 1) / 2) := by
    nth_rw 1 [← Real.rpow_one w₀]
    rw [← Real.rpow_add hw_pos, ← Real.rpow_add hw_pos]; congr 1; ring
  have h32 : w₀ * w₀ ^ ((1 : ℝ) / 2) = w₀ ^ ((3 : ℝ) / 2) := by
    nth_rw 1 [← Real.rpow_one w₀]; rw [← Real.rpow_add hw_pos]; congr 1; norm_num
  have hH_le : w₀ * (-Δ η x + ⟪H, gradient η x⟫_ℝ) ≤
      √(N : ℝ) * (fderiv ℝ (gradient η) x).hilbertSchmidtNorm * w₀ +
        q * M * f₁ ^ (q - 1) * ‖gradient η x‖ * w₀ ^ ((q + 1) / 2) +
        2 * |f₂ / f₁| * ‖gradient η x‖ * w₀ ^ ((3 : ℝ) / 2) := by
    have h2 : ⟪H, gradient η x⟫_ℝ ≤ (q * M * f₁ ^ (q - 1) * w₀ ^ ((q - 2) / 2) *
        w₀ ^ ((1 : ℝ) / 2) + 2 * |f₂ / f₁| * w₀ ^ ((1 : ℝ) / 2)) * ‖gradient η x‖ := by
      refine (abs_real_inner_le_norm H (gradient η x)).trans' (le_abs_self _) |>.trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      dsimp only [H]
      rw [sub_smul]
      exact (norm_sub_le _ _).trans (add_le_add
        (by rw [norm_smul, Real.norm_of_nonneg (by positivity), h12])
        (by rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos two_pos, h12]))
    have h3 := mul_le_mul_of_nonneg_left (add_le_add ((neg_le_abs _).trans hΔη_le) h2) hw_pos.le
    refine h3.trans_eq ?_
    linear_combination q * M * f₁ ^ (q - 1) * ‖gradient η x‖ * hq1 +
      2 * |f₂ / f₁| * ‖gradient η x‖ * h32
  have hgrad_w_le : -2 * ⟪gradient η x, gradient (fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2) x⟫_ℝ ≤
      (fderiv ℝ (gradient (fun y ↦ v y t)) x).hilbertSchmidtNorm ^ 2 * η x +
        4 * ‖gradient η x‖ ^ 2 * (η x)⁻¹ * w₀ := by
    let D2v := (fderiv ℝ (gradient (fun y ↦ v y t)) x).hilbertSchmidtNorm
    have hgw := norm_gradient_norm_sq_grad_le (hv_cd3.of_le (by norm_num))
    have hcs : -2 * ⟪gradient η x, gradient (fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2) x⟫_ℝ ≤
        4 * D2v * ‖gradient η x‖ * √w₀ := by
      calc -2 * ⟪gradient η x, gradient (fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2) x⟫_ℝ
          ≤ 2 * (‖gradient η x‖ *
              ‖gradient (fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2) x‖) := by
            nlinarith only [abs_real_inner_le_norm (gradient η x)
              (gradient (fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2) x),
              neg_le_abs ⟪gradient η x, gradient (fun y ↦ ‖gradient (fun a ↦ v a t) y‖ ^ 2) x⟫_ℝ]
        _ ≤ 2 * (‖gradient η x‖ * (2 * D2v * ‖gradient (fun a ↦ v a t) x‖)) := by gcongr
        _ = 4 * D2v * ‖gradient η x‖ * √w₀ := by rw [Real.sqrt_sq (norm_nonneg _)]; ring
    have h4 : 4 * D2v * ‖gradient η x‖ * √w₀ ≤ D2v ^ 2 * η x +
        4 * ‖gradient η x‖ ^ 2 * (η x)⁻¹ * w₀ := by
      have hsqrt_η : √(η x) ≠ 0 := (Real.sqrt_pos.2 hηx).ne'
      calc 4 * D2v * ‖gradient η x‖ * √w₀
          = 2 * (D2v * √(η x)) * (2 * (‖gradient η x‖ * √w₀ / √(η x))) := by
            field_simp [hsqrt_η]; ring
        _ ≤ (D2v * √(η x)) ^ 2 + (2 * (‖gradient η x‖ * √w₀ / √(η x))) ^ 2 := by
            nlinarith only [sq_nonneg (D2v * √(η x) - 2 * (‖gradient η x‖ * √w₀ / √(η x)))]
        _ = D2v ^ 2 * η x + 4 * ‖gradient η x‖ ^ 2 * (η x)⁻¹ * w₀ := by
            rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt hηx.le, Real.sq_sqrt hw_pos.le]
            field_simp [hηx.ne']; dsimp only [w₀]; ring
    exact hcs.trans h4
  have hfinal := mul_le_mul_of_nonneg_left (le_of_eq hLw) hηx.le
  rw [hLz_eq]
  refine (add_le_add (add_le_add hfinal hH_le) hgrad_w_le).trans_eq ?_
  dsimp only [w₀, f₁, f₂]
  ring

end BochnerAndLz

end Papers.arxiv_2408_02893
