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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2408_02893.Defs
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2408_02893.IntegralBernstein
import Papers.arxiv_2408_02893.IntegralBernsteinIdentities
import Papers.arxiv_2408_02893.IntegralVtBounds

/-!
# Perturbed `L^{2p}` Integral Bounds for Section 3 (`arXiv:2408.02893v1`)

This module proves the fixed-`θ > 0` integral estimate `lem_u2p_nabu_theta` combining the
integral Bernstein identity (`est_u2p_repaired`), the `v_t²` estimate (`bound_vt_integral`), and
the pointwise Young bounds for Lemma `u^2p+nabu` (`main.tex:905-1061`).

## Main declarations

* `Papers.arxiv_2408_02893.lem_u2p_nabu_theta`: `δ / 4` lower bound on the weighted `v^{2p}`
  integral in terms of `R^{-4p/(p-1) + N + 2}` and the `θ`-perturbation error integral `F₂`.

## Source correspondence

* `main.tex` (`arXiv:2408.02893v1`):
  * Lemma `u^2p+nabu` Steps 2–3 (`main.tex:921-1048`): `lem_u2p_nabu_theta`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian Pointwise

namespace Papers.arxiv_2408_02893

section CutoffsAndMVT

private lemma il_ev_zero_t {E : Type*} [TopologicalSpace E] {φ : E → ℝ → ℝ}
    (x : E) (t : ℝ) (h : (x, t) ∉ tsupport (Function.uncurry φ)) :
    φ x =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
  Filter.eventually_of_mem ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
    ((isClosed_tsupport (Function.uncurry φ)).isOpen_compl.mem_nhds h))
    fun s hs ↦ φ_eq_zero_of_notMem x s hs

private lemma il_ev_zero_x {E : Type*} [TopologicalSpace E] {φ : E → ℝ → ℝ}
    (x : E) (t : ℝ) (h : (x, t) ∉ tsupport (Function.uncurry φ)) :
    (fun y ↦ φ y t) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
  Filter.eventually_of_mem ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
    ((isClosed_tsupport (Function.uncurry φ)).isOpen_compl.mem_nhds h))
    fun y hy ↦ φ_eq_zero_of_notMem y t hy

private lemma il_deriv_φ_zero {E : Type*} [TopologicalSpace E] {φ : E → ℝ → ℝ}
    (x : E) (t : ℝ) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : deriv (φ x) t = 0 := by
  simpa using (il_ev_zero_t x t h).deriv_eq

private lemma il_gradient_φ_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ → ℝ}
    (x : E) (t : ℝ) (h : (x, t) ∉ tsupport (Function.uncurry φ)) :
    gradient (fun y ↦ φ y t) x = 0 := by
  simp [gradient, (il_ev_zero_x x t h).fderiv_eq]

private lemma mul_rpow_nonneg_of_φ {E : Type*} [TopologicalSpace E] {Ω : Set E} {I₀ : Set ℝ}
    {φ g : E → ℝ → ℝ} (hφ_supp : tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I₀)
    (hφ0 : ∀ x t, 0 ≤ φ x t) (hg : ∀ x ∈ Ω, ∀ t ∈ I₀, 0 ≤ g x t)
    {r c : ℝ} (hc : 0 ≤ c) (x : E) (t : ℝ) :
    0 ≤ φ x t * g x t ^ r * c := by
  by_cases hmem : (x, t) ∈ tsupport (Function.uncurry φ)
  · exact mul_nonneg (mul_nonneg (hφ0 x t)
      (Real.rpow_nonneg (hg x (hφ_supp hmem).1 t (hφ_supp hmem).2) r)) hc
  · rw [φ_eq_zero_of_notMem x t hmem, zero_mul, zero_mul]

private lemma bT5_pt_ineq {p M R C_φ ε_out Cgc_out Cvtg_out Cgv_out φxt φg vxt g vt : ℝ}
    (hp : 1 < p) (hM : 0 ≤ M) (hM1 : M ≤ 1) (hR : 0 ≤ R) (hC_φ : 0 ≤ C_φ)
    (hφ0 : 0 ≤ φxt) (hφg0 : 0 ≤ φg) (hv : 0 < vxt) (hg : 0 ≤ g)
    (hφg : φg ≤ C_φ * R⁻¹ * φxt ^ ((3 * p + 1) / (4 * p)))
    (hgc : ∀ {φ v g cR : ℝ}, 0 ≤ φ → 0 < v → 0 ≤ g → 0 ≤ cR →
      cR * φ ^ ((3 * p + 1) / (4 * p)) * v ^ (-1 : ℝ) * g ^ 3 ≤
        ε_out * (φ * v ^ (-2 : ℝ) * g ^ 4) + ε_out * (φ * v ^ (2 * p)) +
          Cgc_out * cR ^ (4 * p / (p - 1)))
    (hvtg : ∀ {φ v g vt cR : ℝ}, 0 ≤ φ → 0 < v → 0 ≤ g → 0 ≤ cR →
      cR * φ ^ ((3 * p + 1) / (4 * p)) * |vt| * g ≤
        ε_out * (φ * vt ^ 2) + ε_out * (φ * v ^ (-2 : ℝ) * g ^ 4) +
          ε_out * (φ * v ^ (2 * p)) + Cvtg_out * cR ^ (4 * p / (p - 1)))
    (hgv : ∀ {φ v g cR : ℝ}, 0 ≤ φ → 0 < v → 0 ≤ g → 0 ≤ cR →
      cR * φ ^ ((3 * p + 1) / (4 * p)) * v ^ p * g ≤
        ε_out * (φ * v ^ (-2 : ℝ) * g ^ 4) + ε_out * (φ * v ^ (2 * p)) +
          Cgv_out * cR ^ (4 * p / (p - 1))) :
    φg * (vxt ^ (-1 : ℝ) * g ^ 3 + |vt - vxt ^ p - M * g ^ (2 * p / (p + 1))| * g +
        vxt ^ p * g) ≤
      (ε_out * (φxt * vt ^ 2) +
        6 * ε_out * (φxt * vxt ^ (-2 : ℝ) * g ^ 4) + 6 * ε_out * (φxt * vxt ^ (2 * p))) +
        (2 * Cgc_out + Cvtg_out + 3 * Cgv_out) * (C_φ * R⁻¹) ^ (4 * p / (p - 1)) := by
  have hD_le : |vt - vxt ^ p - M * g ^ (2 * p / (p + 1))| ≤
      |vt| + vxt ^ p + M * g ^ (2 * p / (p + 1)) := by
    calc |vt - vxt ^ p - M * g ^ (2 * p / (p + 1))|
        ≤ |vt - vxt ^ p| + |M * g ^ (2 * p / (p + 1))| := abs_sub _ _
      _ ≤ |vt| + |vxt ^ p| + M * g ^ (2 * p / (p + 1)) := by
          rw [abs_of_nonneg (mul_nonneg hM (Real.rpow_nonneg hg (2 * p / (p + 1))))]
          linarith [abs_sub vt (vxt ^ p)]
      _ = |vt| + vxt ^ p + M * g ^ (2 * p / (p + 1)) := by
          rw [abs_of_nonneg (Real.rpow_nonneg hv.le p)]
  have hMg := pt_M_gq1 hp hv hg hM hM1
  have hq1 : M * g ^ (2 * p / (p + 1)) * g = M * g ^ (2 * p / (p + 1) + 1) := by
    rw [mul_assoc, Real.rpow_add' hg (by positivity), Real.rpow_one]
  have hsum : vxt ^ (-1 : ℝ) * g ^ 3 +
        |vt - vxt ^ p - M * g ^ (2 * p / (p + 1))| * g + vxt ^ p * g ≤
      2 * vxt ^ (-1 : ℝ) * g ^ 3 + |vt| * g + 3 * vxt ^ p * g := by
    have hm1 : |vt - vxt ^ p - M * g ^ (2 * p / (p + 1))| * g ≤
        |vt| * g + vxt ^ p * g + vxt ^ (-1 : ℝ) * g ^ 3 + vxt ^ p * g := by
      refine (mul_le_mul_of_nonneg_right hD_le hg).trans ?_
      rw [add_mul, add_mul, hq1]; linarith [hMg]
    linarith [hm1]
  have hT5_1 := mul_le_mul_of_nonneg_left hsum hφg0
  have hT5_2 := (mul_le_mul_of_nonneg_right hφg
    (by positivity : 0 ≤ 2 * vxt ^ (-1 : ℝ) * g ^ 3 + |vt| * g + 3 * vxt ^ p * g)).trans_eq
    (by ring : C_φ * R⁻¹ * φxt ^ ((3 * p + 1) / (4 * p)) *
        (2 * vxt ^ (-1 : ℝ) * g ^ 3 + |vt| * g + 3 * vxt ^ p * g) =
      2 * ((C_φ * R⁻¹) * φxt ^ ((3 * p + 1) / (4 * p)) * vxt ^ (-1 : ℝ) * g ^ 3) +
        (C_φ * R⁻¹) * φxt ^ ((3 * p + 1) / (4 * p)) * |vt| * g +
        3 * ((C_φ * R⁻¹) * φxt ^ ((3 * p + 1) / (4 * p)) * vxt ^ p * g))
  have hcR : 0 ≤ C_φ * R⁻¹ := mul_nonneg hC_φ (inv_nonneg.mpr hR)
  have h1 := mul_le_mul_of_nonneg_left (hgc hφ0 hv hg hcR) zero_le_two
  have h2 := hvtg (vt := vt) hφ0 hv hg hcR
  have h3 := mul_le_mul_of_nonneg_left (hgv hφ0 hv hg hcR) (by norm_num : (0 : ℝ) ≤ 3)
  linarith [hT5_1, hT5_2, h1, h2, h3]

end CutoffsAndMVT

section MainProof

private lemma il_mkP {N : ℕ} {R : ℝ} {φ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hφ_cpt : HasCompactSupport (Function.uncurry φ))
    (hφ_supp : tsupport (Function.uncurry φ) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2))
    (F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (hF : ContinuousOn (Function.uncurry F)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2)))
    (hF0 : ∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → F x t = 0) :
    ∫ t in Set.Ioo (-(R ^ 2)) (R ^ 2),
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, F x t =
      ∫ z, Function.uncurry F z :=
  setIntegral_time_space_eq_prod Metric.isOpen_ball isOpen_Ioo hφ_cpt hφ_supp hF hF0

private lemma il_mkI {N : ℕ} {R : ℝ} {φ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hφ_cpt : HasCompactSupport (Function.uncurry φ))
    (hφ_supp : tsupport (Function.uncurry φ) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2))
    (F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (hF : ContinuousOn (Function.uncurry F)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2)))
    (hF0 : ∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → F x t = 0) :
    Integrable (Function.uncurry F) volume :=
  (Measure.volume_eq_prod (α := EuclideanSpace ℝ (Fin N)) (β := ℝ)) ▸
    integrable_of_φ Metric.isOpen_ball isOpen_Ioo hφ_cpt hφ_supp hF hF0

private lemma il_base_c_z {N : ℕ} (p R : ℝ) {φ v fI fL fVt : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hfI : fI = fun x t ↦ φ x t * v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4)
    (hfL : fL = fun x t ↦ φ x t * v x t ^ (2 * p))
    (hfVt : fVt = fun x t ↦ φ x t * deriv (v x) t ^ 2)
    (hφ_c0 : ContinuousOn (Function.uncurry φ)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2)))
    (hv_rpow : ∀ r : ℝ, ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ v z.1 z.2 ^ r)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2)))
    (hv_grad : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      gradient (fun y ↦ v y z.2) z.1)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2)))
    (hv_dt : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (v z.1) z.2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2))) :
    let Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R
    let I₀ := Set.Ioo (-(R ^ 2)) (R ^ 2)
    ContinuousOn (Function.uncurry fI) (Ω ×ˢ I₀) ∧
    (∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → fI x t = 0) ∧
    ContinuousOn (Function.uncurry fL) (Ω ×ˢ I₀) ∧
    (∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → fL x t = 0) ∧
    ContinuousOn (Function.uncurry fVt) (Ω ×ˢ I₀) ∧
    (∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → fVt x t = 0) := by
  subst hfI hfL hfVt
  exact ⟨(hφ_c0.fun_mul (hv_rpow (-2))).fun_mul (hv_grad.norm.fun_pow 4),
   fun x t h ↦ by simp [φ_eq_zero_of_notMem x t h],
   hφ_c0.fun_mul (hv_rpow (2 * p)),
   fun x t h ↦ by simp [φ_eq_zero_of_notMem x t h],
   hφ_c0.fun_mul (hv_dt.fun_pow 2),
   fun x t h ↦ by simp [φ_eq_zero_of_notMem x t h]⟩

private lemma lem_u2p_bM2_bT1 {N : ℕ} {p M R ε_out ε_M2 Cm_out : ℝ}
    (hp : 1 < p) (hM : 0 < M) (hε_out : 0 < ε_out)
    {φ v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hφ_cpt : HasCompactSupport (Function.uncurry φ))
    (hφ_supp : tsupport (Function.uncurry φ) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2))
    (hφ_rng : ∀ x t, 0 ≤ φ x t)
    (hφ_c0 : ContinuousOn (Function.uncurry φ)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2)))
    (hv_pos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
      ∀ t ∈ Set.Ioo (-(R ^ 2)) (R ^ 2), 0 < v x t)
    (hv_rpow : ∀ r : ℝ, ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ v z.1 z.2 ^ r)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2)))
    (hv_grad : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      gradient (fun y ↦ v y z.2) z.1)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2)))
    (hv_dt : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (v z.1) z.2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2)))
    (hpt_M_out : ∀ {v g M : ℝ}, 0 < v → 0 ≤ g → 0 ≤ M →
      M ^ 2 * g ^ (2 * (2 * p / (p + 1))) ≤
        ε_M2 * v ^ (2 * p) + Cm_out * M ^ (2 * (p + 1) / p) * (v ^ (-2 : ℝ) * g ^ 4)) :
    let q := 2 * p / (p + 1)
    let Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R
    let I₀ := Set.Ioo (-(R ^ 2)) (R ^ 2)
    let M2 := ∫ t in I₀, ∫ x in Ω, φ x t * (M ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * q))
    let I := ∫ t in I₀, ∫ x in Ω, φ x t * v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4
    let L := ∫ t in I₀, ∫ x in Ω, φ x t * v x t ^ (2 * p)
    let Vt := ∫ t in I₀, ∫ x in Ω, φ x t * deriv (v x) t ^ 2
    M2 ≤ ε_M2 * L + Cm_out * M ^ (2 * (p + 1) / p) * I ∧
    (∫ t in I₀, ∫ x in Ω, φ x t *
      (M ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * q) +
        M * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ q +
        v x t ^ (-1 : ℝ) * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ 2 +
        v x t ^ p * |deriv (v x) t| + M * v x t ^ p * ‖gradient (fun y ↦ v y t) x‖ ^ q)) ≤
      (1 + 1 / 4 + 1 / (4 * ε_out) + 1) * M2 +
        (1 + 1 / (4 * ε_out) + 1 / (4 * ε_out)) * Vt + ε_out * I + 2 * ε_out * L := by
  let q : ℝ := 2 * p / (p + 1)
  have hq : 0 < q := by dsimp [q]; positivity
  have h2q : 0 < 2 * q := mul_pos two_pos hq
  let Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R
  let I₀ := Set.Ioo (-(R ^ 2)) (R ^ 2)
  have hg_rpow {r : ℝ} (hr : 0 < r) : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      ‖gradient (fun y ↦ v y z.2) z.1‖ ^ r) (Ω ×ˢ I₀) :=
    hv_grad.norm.rpow_const fun _ _ ↦ Or.inr hr.le
  let fI := fun x t ↦ φ x t * v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4
  let fL := fun x t ↦ φ x t * v x t ^ (2 * p)
  let fVt := fun x t ↦ φ x t * deriv (v x) t ^ 2
  let fM2 := fun x t ↦ φ x t * (M ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * q))
  let T1 := fun x t ↦ φ x t *
    (M ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * q) +
      M * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ q +
      v x t ^ (-1 : ℝ) * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ 2 +
      v x t ^ p * |deriv (v x) t| + M * v x t ^ p * ‖gradient (fun y ↦ v y t) x‖ ^ q)
  obtain ⟨cI, zI, cL, zL, cVt, zVt⟩ := il_base_c_z p R (fI := fI) (fL := fL) (fVt := fVt)
    rfl rfl rfl hφ_c0 hv_rpow hv_grad hv_dt
  let mkP := il_mkP hφ_cpt hφ_supp
  let mkI := il_mkI hφ_cpt hφ_supp
  have cM2 : ContinuousOn (Function.uncurry fM2) (Ω ×ˢ I₀) :=
    hφ_c0.fun_mul (continuousOn_const.fun_mul (hg_rpow h2q))
  have zM2 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : fM2 x t = 0 := by
    simp [fM2, φ_eq_zero_of_notMem x t h]
  have hM2_int : (∫ t in I₀, ∫ x in Ω, fM2 x t) ≤
      ε_M2 * (∫ t in I₀, ∫ x in Ω, fL x t) +
        Cm_out * M ^ (2 * (p + 1) / p) * (∫ t in I₀, ∫ x in Ω, fI x t) := by
    let Gm := fun x t ↦ ε_M2 * fL x t + Cm_out * M ^ (2 * (p + 1) / p) * fI x t
    have cGm : ContinuousOn (Function.uncurry Gm) (Ω ×ˢ I₀) :=
      (continuousOn_const.fun_mul cL).fun_add (continuousOn_const.fun_mul cI)
    have zGm (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : Gm x t = 0 := by
      simp [Gm, zL x t h, zI x t h]
    have hm := setIntegral_time_space_mono Metric.isOpen_ball isOpen_Ioo hφ_cpt hφ_supp cM2 cGm
      zM2 zGm fun x hx t ht ↦ by
        have h1 := mul_le_mul_of_nonneg_left
          (hpt_M_out (hv_pos x hx t ht) (norm_nonneg (gradient (fun y ↦ v y t) x)) hM.le)
          (hφ_rng x t)
        dsimp only [fM2, Gm, fL, fI, q]; nlinarith [h1]
    rw [mkP Gm cGm zGm] at hm
    have iL := mkI fL cL zL; have iI := mkI fI cI zI
    rw [show (∫ z, Function.uncurry Gm z) = ∫ z, ε_M2 * Function.uncurry fL z +
          Cm_out * M ^ (2 * (p + 1) / p) * Function.uncurry fI z from rfl,
      integral_add (iL.const_mul _) (iI.const_mul _),
      integral_const_mul, integral_const_mul, ← mkP fL cL zL, ← mkP fI cI zI] at hm
    exact hm
  have cT1 : ContinuousOn (Function.uncurry T1) (Ω ×ˢ I₀) := (hφ_c0.fun_mul
    ((((((continuousOn_const.fun_mul (hg_rpow h2q)).fun_add
      ((continuousOn_const.fun_mul hv_dt.abs).fun_mul (hg_rpow hq))).fun_add
      (((hv_rpow (-1)).fun_mul hv_dt.abs).fun_mul (hv_grad.norm.fun_pow 2))).fun_add
      ((hv_rpow p).fun_mul hv_dt.abs)).fun_add
      ((continuousOn_const.fun_mul (hv_rpow p)).fun_mul (hg_rpow hq))))).congr fun _ _ ↦ rfl
  have zT1 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : T1 x t = 0 := by
    simp [T1, φ_eq_zero_of_notMem x t h]
  have bT1 : (∫ t in I₀, ∫ x in Ω, T1 x t) ≤
      (1 + 1 / 4 + 1 / (4 * ε_out) + 1) * (∫ t in I₀, ∫ x in Ω, fM2 x t) +
        (1 + 1 / (4 * ε_out) + 1 / (4 * ε_out)) * (∫ t in I₀, ∫ x in Ω, fVt x t) +
        ε_out * (∫ t in I₀, ∫ x in Ω, fI x t) + 2 * ε_out * (∫ t in I₀, ∫ x in Ω, fL x t) := by
    let G1 := fun x t ↦ (1 + 1 / 4 + 1 / (4 * ε_out) + 1) * fM2 x t +
      (1 + 1 / (4 * ε_out) + 1 / (4 * ε_out)) * fVt x t + ε_out * fI x t + 2 * ε_out * fL x t
    have cG1 : ContinuousOn (Function.uncurry G1) (Ω ×ˢ I₀) :=
      (((continuousOn_const.fun_mul cM2).fun_add
        (continuousOn_const.fun_mul cVt)).fun_add
        (continuousOn_const.fun_mul cI)).fun_add (continuousOn_const.fun_mul cL)
    have zG1 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : G1 x t = 0 := by
      simp [G1, zM2 x t h, zVt x t h, zI x t h, zL x t h]
    have hm := setIntegral_time_space_mono Metric.isOpen_ball isOpen_Ioo hφ_cpt hφ_supp cT1 cG1
      zT1 zG1 fun x hx t ht ↦ by
        have y1 := young_two (a := M * ‖gradient (fun y ↦ v y t) x‖ ^ q) (b := |deriv (v x) t|)
          (by norm_num : (0 : ℝ) < 1 / 4)
        have y2 := young_two (a := v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2)
          (b := |deriv (v x) t|) hε_out
        have y3 := young_two (a := v x t ^ p) (b := |deriv (v x) t|) hε_out
        have y4 := young_two (a := v x t ^ p) (b := M * ‖gradient (fun y ↦ v y t) x‖ ^ q) hε_out
        have m1 : (v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2) ^ 2 =
            v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4 := by
          rw [mul_pow, ← Real.rpow_natCast (v x t ^ (-1 : ℝ)) 2,
            ← Real.rpow_mul (hv_pos x hx t ht).le, ← pow_mul]; norm_num
        have m2 : (v x t ^ p) ^ 2 = v x t ^ (2 * p) := by
          rw [← Real.rpow_natCast (v x t ^ p) 2, ← Real.rpow_mul (hv_pos x hx t ht).le]
          congr 1; push_cast; ring
        have m3 : (M * ‖gradient (fun y ↦ v y t) x‖ ^ q) ^ 2 =
            M ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * q) := by
          rw [mul_pow, ← Real.rpow_natCast (‖gradient (fun y ↦ v y t) x‖ ^ q) 2,
            ← Real.rpow_mul (norm_nonneg _)]; congr 2; push_cast; ring
        have m4 : |deriv (v x) t| ^ 2 = deriv (v x) t ^ 2 := sq_abs _
        rw [m3, m4] at y1; norm_num at y1
        rw [m1, m4] at y2; rw [m2, m4] at y3; rw [m2, m3] at y4
        have y1' : M * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ q ≤
            (1 / 4 : ℝ) * (M ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * q)) + deriv (v x) t ^ 2 := by
          linarith [y1, show M * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ q =
            M * ‖gradient (fun y ↦ v y t) x‖ ^ q * |deriv (v x) t| by ring]
        have y2' : v x t ^ (-1 : ℝ) * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ 2 ≤
            ε_out * (v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4) +
              1 / (4 * ε_out) * deriv (v x) t ^ 2 := by
          linarith [y2, show v x t ^ (-1 : ℝ) * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ 2 =
            v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 * |deriv (v x) t| by ring]
        have y4' : M * v x t ^ p * ‖gradient (fun y ↦ v y t) x‖ ^ q ≤
            ε_out * v x t ^ (2 * p) +
              1 / (4 * ε_out) * (M ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * q)) := by
          linarith [y4, show M * v x t ^ p * ‖gradient (fun y ↦ v y t) x‖ ^ q =
            v x t ^ p * (M * ‖gradient (fun y ↦ v y t) x‖ ^ q) by ring]
        have hadd : M ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * q) +
            M * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ q +
            v x t ^ (-1 : ℝ) * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ 2 +
            v x t ^ p * |deriv (v x) t| + M * v x t ^ p * ‖gradient (fun y ↦ v y t) x‖ ^ q ≤
            (1 + 1 / 4 + 1 / (4 * ε_out) + 1) *
              (M ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * q)) +
            (1 + 1 / (4 * ε_out) + 1 / (4 * ε_out)) * deriv (v x) t ^ 2 +
            ε_out * (v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4) +
            2 * ε_out * v x t ^ (2 * p) := by
          have hM2_nn : 0 ≤ M ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * q) :=
            mul_nonneg (sq_nonneg M) (Real.rpow_nonneg (norm_nonneg _) _)
          linarith [y1', y2', y3, y4', hM2_nn]
        exact (mul_le_mul_of_nonneg_left hadd (hφ_rng x t)).trans_eq
          (by dsimp only [G1, fM2, fVt, fI, fL]; ring)
    rw [mkP G1 cG1 zG1] at hm
    have iM2 := mkI fM2 cM2 zM2; have iVt := mkI fVt cVt zVt
    have iI := mkI fI cI zI; have iL := mkI fL cL zL
    have i12 : Integrable (fun z ↦ (1 + 1 / 4 + 1 / (4 * ε_out) + 1) * Function.uncurry fM2 z +
        (1 + 1 / (4 * ε_out) + 1 / (4 * ε_out)) * Function.uncurry fVt z) volume :=
      (iM2.const_mul _).add (iVt.const_mul _)
    have i123 : Integrable (fun z ↦ ((1 + 1 / 4 + 1 / (4 * ε_out) + 1) * Function.uncurry fM2 z +
        (1 + 1 / (4 * ε_out) + 1 / (4 * ε_out)) * Function.uncurry fVt z) +
        ε_out * Function.uncurry fI z) volume := i12.add (iI.const_mul _)
    have hG1_eq : (∫ z, Function.uncurry G1 z) =
        ∫ z, (((1 + 1 / 4 + 1 / (4 * ε_out) + 1) * Function.uncurry fM2 z +
          (1 + 1 / (4 * ε_out) + 1 / (4 * ε_out)) * Function.uncurry fVt z) +
          ε_out * Function.uncurry fI z) + 2 * ε_out * Function.uncurry fL z := rfl
    rw [hG1_eq, integral_add i123 (iL.const_mul _), integral_add i12 (iI.const_mul _),
      integral_add (iM2.const_mul _) (iVt.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      ← mkP fM2 cM2 zM2, ← mkP fVt cVt zVt, ← mkP fI cI zI, ← mkP fL cL zL] at hm
    exact hm
  exact ⟨hM2_int, bT1⟩

private lemma lem_u2p_bT6_bFθ {N : ℕ} (hN : 0 < N) {p M R C_φ ε_out Cf1_out Cf2_out : ℝ}
    (hp : 1 < p) (hM : 0 < M) (hR : 0 < R) (hC_φ : 0 < C_φ) (hε_out : 0 < ε_out)
    {φ v f_θ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hφ_cpt : HasCompactSupport (Function.uncurry φ))
    (hφ_supp : tsupport (Function.uncurry φ) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2))
    (hφ_rng : ∀ x t, 0 ≤ φ x t ∧ φ x t ≤ 1)
    (hφ_grad : ∀ x t,
      ‖gradient (fun y ↦ φ y t) x‖ ≤ C_φ * R⁻¹ * φ x t ^ ((3 * p + 1) / (4 * p)))
    (hφ_c0 : ContinuousOn (Function.uncurry φ)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2)))
    (hφg_c0 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      gradient (fun y ↦ φ y z.2) z.1)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2)))
    (hv_pos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R,
      ∀ t ∈ Set.Ioo (-(R ^ 2)) (R ^ 2), 0 < v x t)
    (hv_rpow : ∀ r : ℝ, ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ v z.1 z.2 ^ r)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2)))
    (hv_grad : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      gradient (fun y ↦ v y z.2) z.1)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2)))
    (hv_dt : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (v z.1) z.2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2)))
    (hfθ_cont : ContinuousOn (Function.uncurry f_θ)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2)))
    (hpt_fθ_out : ∀ {φ v g fθ cR : ℝ}, 0 ≤ φ → φ ≤ 1 → 0 < v → 0 ≤ g → 0 ≤ cR →
      cR * φ ^ ((3 * p + 1) / (4 * p)) * g * |fθ| ≤
        ε_out * (φ * v ^ (-2 : ℝ) * g ^ 4) + ε_out * (φ * v ^ (2 * p)) +
          Cf1_out * (φ * fθ ^ 2) + Cf2_out * cR ^ (4 * p / (p - 1))) :
    let q := 2 * p / (p + 1)
    let Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R
    let I₀ := Set.Ioo (-(R ^ 2)) (R ^ 2)
    let M2 := ∫ t in I₀, ∫ x in Ω, φ x t * (M ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * q))
    let I := ∫ t in I₀, ∫ x in Ω, φ x t * v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4
    let L := ∫ t in I₀, ∫ x in Ω, φ x t * v x t ^ (2 * p)
    let Vt := ∫ t in I₀, ∫ x in Ω, φ x t * deriv (v x) t ^ 2
    let F2 := ∫ t in I₀, ∫ x in Ω, φ x t * f_θ x t ^ 2
    (∫ t in I₀, ∫ x in Ω, (φ x t * v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 +
        φ x t * v x t ^ p + ‖gradient (fun y ↦ φ y t) x‖ * ‖gradient (fun y ↦ v y t) x‖) *
        |f_θ x t|) ≤
      2 * ε_out * I + 2 * ε_out * L + (1 / (4 * ε_out) + 1 / (4 * ε_out) + Cf1_out) * F2 +
        (Cf2_out * C_φ ^ (4 * p / (p - 1))) * (volume I₀).toReal * (volume Ω).toReal *
          R ^ (-(4 * p) / (p - 1)) ∧
    |∫ t in I₀, ∫ x in Ω, φ x t * (f_θ x t ^ 2 -
        2 * (deriv (v x) t - v x t ^ p - M * ‖gradient (fun y ↦ v y t) x‖ ^ q) * f_θ x t)| ≤
      ε_out * Vt + ε_out * L + ε_out * M2 + (1 + 3 / ε_out) * F2 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let q : ℝ := 2 * p / (p + 1)
  have hq : 0 < q := by dsimp [q]; positivity
  have h2q : 0 < 2 * q := mul_pos two_pos hq
  let Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R
  let I₀ := Set.Ioo (-(R ^ 2)) (R ^ 2)
  have hΩ_lt : volume Ω < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hI₀_lt : volume I₀ < ⊤ := (Metric.isBounded_Ioo _ _).measure_lt_top
  have hR1_eq : R⁻¹ ^ (4 * p / (p - 1)) = R ^ (-(4 * p) / (p - 1)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_mul hR.le]; congr 1; ring
  have hg_rpow {r : ℝ} (hr : 0 < r) : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      ‖gradient (fun y ↦ v y z.2) z.1‖ ^ r) (Ω ×ˢ I₀) :=
    hv_grad.norm.rpow_const fun _ _ ↦ Or.inr hr.le
  have hD_c0 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      deriv (v z.1) z.2 - v z.1 z.2 ^ p - M * ‖gradient (fun y ↦ v y z.2) z.1‖ ^ q)
      (Ω ×ˢ I₀) :=
    (hv_dt.fun_sub (hv_rpow p)).fun_sub (continuousOn_const.fun_mul (hg_rpow hq))
  let mkP := il_mkP hφ_cpt hφ_supp
  let mkI := il_mkI hφ_cpt hφ_supp
  let fI := fun x t ↦ φ x t * v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4
  let fL := fun x t ↦ φ x t * v x t ^ (2 * p)
  let fF2 := fun x t ↦ φ x t * f_θ x t ^ 2
  let fVt := fun x t ↦ φ x t * deriv (v x) t ^ 2
  obtain ⟨cI, zI, cL, zL, cVt, zVt⟩ := il_base_c_z p R (fI := fI) (fL := fL) (fVt := fVt)
    rfl rfl rfl hφ_c0 hv_rpow hv_grad hv_dt
  let fM2 := fun x t ↦ φ x t * (M ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * q))
  let T6 := fun x t ↦ (φ x t * v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 +
    φ x t * v x t ^ p + ‖gradient (fun y ↦ φ y t) x‖ * ‖gradient (fun y ↦ v y t) x‖) * |f_θ x t|
  have cF2 : ContinuousOn (Function.uncurry fF2) (Ω ×ˢ I₀) := hφ_c0.fun_mul (hfθ_cont.fun_pow 2)
  have zF2 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : fF2 x t = 0 := by
    simp [fF2, φ_eq_zero_of_notMem x t h]
  have cM2 : ContinuousOn (Function.uncurry fM2) (Ω ×ˢ I₀) :=
    hφ_c0.fun_mul (continuousOn_const.fun_mul (hg_rpow h2q))
  have zM2 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : fM2 x t = 0 := by
    simp [fM2, φ_eq_zero_of_notMem x t h]
  have cT6 : ContinuousOn (Function.uncurry T6) (Ω ×ˢ I₀) :=
    ((((hφ_c0.fun_mul (hv_rpow (-1))).fun_mul (hv_grad.norm.fun_pow 2)).fun_add
      (hφ_c0.fun_mul (hv_rpow p))).fun_add
      (hφg_c0.norm.fun_mul hv_grad.norm)).fun_mul hfθ_cont.abs
  have zT6 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : T6 x t = 0 := by
    dsimp only [T6]
    rw [φ_eq_zero_of_notMem x t h, il_gradient_φ_zero x t h]
    norm_num
  have bT6 : (∫ t in I₀, ∫ x in Ω, T6 x t) ≤
      2 * ε_out * (∫ t in I₀, ∫ x in Ω, fI x t) + 2 * ε_out * (∫ t in I₀, ∫ x in Ω, fL x t) +
        (1 / (4 * ε_out) + 1 / (4 * ε_out) + Cf1_out) * (∫ t in I₀, ∫ x in Ω, fF2 x t) +
        (Cf2_out * C_φ ^ (4 * p / (p - 1))) * (volume I₀).toReal * (volume Ω).toReal *
          R ^ (-(4 * p) / (p - 1)) := by
    let G6 := fun x t ↦ 2 * ε_out * fI x t + 2 * ε_out * fL x t +
      (1 / (4 * ε_out) + 1 / (4 * ε_out) + Cf1_out) * fF2 x t
    have cG6 : ContinuousOn (Function.uncurry G6) (Ω ×ˢ I₀) :=
      ((continuousOn_const.fun_mul cI).fun_add
        (continuousOn_const.fun_mul cL)).fun_add (continuousOn_const.fun_mul cF2)
    have zG6 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : G6 x t = 0 := by
      simp [G6, zI x t h, zL x t h, zF2 x t h]
    have hm := setIntegral_time_space_le_add_const Metric.isOpen_ball hΩ_lt isOpen_Ioo hI₀_lt
      hφ_cpt hφ_supp (Cf2_out * (C_φ * R⁻¹) ^ (4 * p / (p - 1))) cT6 cG6 zT6 zG6
      fun x hx t ht ↦ by
        have hvxt := hv_pos x hx t ht
        have hgr_nn : 0 ≤ ‖gradient (fun y ↦ v y t) x‖ := norm_nonneg _
        have y1 := young_two (a := v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2)
          (b := |f_θ x t|) hε_out
        have m1 : (v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2) ^ 2 =
            v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4 := by
          rw [mul_pow, ← Real.rpow_natCast (v x t ^ (-1 : ℝ)) 2,
            ← Real.rpow_mul hvxt.le, ← pow_mul]; norm_num
        rw [m1, sq_abs] at y1
        have y2 := young_two (a := v x t ^ p) (b := |f_θ x t|) hε_out
        have m2 : (v x t ^ p) ^ 2 = v x t ^ (2 * p) := by
          rw [← Real.rpow_natCast (v x t ^ p) 2, ← Real.rpow_mul hvxt.le]; congr 1; push_cast; ring
        rw [m2, sq_abs] at y2
        have h3a : ‖gradient (fun y ↦ φ y t) x‖ * ‖gradient (fun y ↦ v y t) x‖ * |f_θ x t| ≤
            C_φ * R⁻¹ * φ x t ^ ((3 * p + 1) / (4 * p)) *
              ‖gradient (fun y ↦ v y t) x‖ * |f_θ x t| := by
          calc ‖gradient (fun y ↦ φ y t) x‖ * ‖gradient (fun y ↦ v y t) x‖ * |f_θ x t|
              = ‖gradient (fun y ↦ φ y t) x‖ * (‖gradient (fun y ↦ v y t) x‖ * |f_θ x t|) :=
                mul_assoc _ _ _
            _ ≤ (C_φ * R⁻¹ * φ x t ^ ((3 * p + 1) / (4 * p))) *
                  (‖gradient (fun y ↦ v y t) x‖ * |f_θ x t|) :=
                mul_le_mul_of_nonneg_right (hφ_grad x t) (mul_nonneg hgr_nn (abs_nonneg (f_θ x t)))
            _ = C_φ * R⁻¹ * φ x t ^ ((3 * p + 1) / (4 * p)) *
                  ‖gradient (fun y ↦ v y t) x‖ * |f_θ x t| := by ring
        have h3b := hpt_fθ_out (φ := φ x t) (v := v x t) (g := ‖gradient (fun y ↦ v y t) x‖)
          (fθ := f_θ x t) (cR := C_φ * R⁻¹) (hφ_rng x t).1 (hφ_rng x t).2 hvxt hgr_nn
          (by positivity : 0 ≤ C_φ * R⁻¹)
        have h3 : ‖gradient (fun y ↦ φ y t) x‖ * ‖gradient (fun y ↦ v y t) x‖ * |f_θ x t| ≤
            ε_out * fI x t + ε_out * fL x t + Cf1_out * fF2 x t +
              Cf2_out * (C_φ * R⁻¹) ^ (4 * p / (p - 1)) := by
          dsimp only [fI, fL, fF2]; exact h3a.trans h3b
        have h12 := mul_le_mul_of_nonneg_left (add_le_add y1 y2) (hφ_rng x t).1
        calc T6 x t
            = φ x t *
                (v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 * |f_θ x t| +
                  v x t ^ p * |f_θ x t|) +
                ‖gradient (fun y ↦ φ y t) x‖ * ‖gradient (fun y ↦ v y t) x‖ * |f_θ x t| := by
              dsimp only [T6]; ring
          _ ≤ φ x t * ((ε_out * (v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4) +
                1 / (4 * ε_out) * f_θ x t ^ 2) +
                (ε_out * v x t ^ (2 * p) + 1 / (4 * ε_out) * f_θ x t ^ 2)) +
              (ε_out * fI x t + ε_out * fL x t + Cf1_out * fF2 x t +
                Cf2_out * (C_φ * R⁻¹) ^ (4 * p / (p - 1))) := add_le_add h12 h3
          _ = G6 x t + Cf2_out * (C_φ * R⁻¹) ^ (4 * p / (p - 1)) := by
            dsimp only [G6, fI, fL, fF2]; ring
    rw [mkP G6 cG6 zG6] at hm
    have iI := mkI fI cI zI; have iL := mkI fL cL zL; have iF2 := mkI fF2 cF2 zF2
    have i12 : Integrable (fun z ↦ 2 * ε_out * Function.uncurry fI z +
        2 * ε_out * Function.uncurry fL z) volume := (iI.const_mul _).add (iL.const_mul _)
    have hG6_eq : (∫ z, Function.uncurry G6 z) =
        ∫ z, (2 * ε_out * Function.uncurry fI z + 2 * ε_out * Function.uncurry fL z) +
          (1 / (4 * ε_out) + 1 / (4 * ε_out) + Cf1_out) * Function.uncurry fF2 z := rfl
    rw [hG6_eq, integral_add i12 (iF2.const_mul _),
      integral_add (iI.const_mul _) (iL.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      ← mkP fI cI zI, ← mkP fL cL zL, ← mkP fF2 cF2 zF2,
      Real.mul_rpow hC_φ.le (inv_nonneg.mpr hR.le), hR1_eq] at hm
    refine hm.trans_eq ?_; ring
  have bFθ : |∫ t in I₀, ∫ x in Ω, φ x t * (f_θ x t ^ 2 -
        2 * (deriv (v x) t - v x t ^ p - M * ‖gradient (fun y ↦ v y t) x‖ ^ q) * f_θ x t)| ≤
      ε_out * (∫ t in I₀, ∫ x in Ω, fVt x t) + ε_out * (∫ t in I₀, ∫ x in Ω, fL x t) +
        ε_out * (∫ t in I₀, ∫ x in Ω, fM2 x t) +
        (1 + 3 / ε_out) * (∫ t in I₀, ∫ x in Ω, fF2 x t) := by
    let F_in := fun x t ↦ φ x t * (f_θ x t ^ 2 -
      2 * (deriv (v x) t - v x t ^ p - M * ‖gradient (fun y ↦ v y t) x‖ ^ q) * f_θ x t)
    let G_in := fun x t ↦ ε_out * fVt x t + ε_out * fL x t + ε_out * fM2 x t +
      (1 + 3 / ε_out) * fF2 x t
    have cFin : ContinuousOn (Function.uncurry F_in) (Ω ×ˢ I₀) :=
      hφ_c0.fun_mul ((hfθ_cont.fun_pow 2).fun_sub ((continuousOn_const.fun_mul hD_c0).fun_mul
        hfθ_cont))
    have zFin (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : F_in x t = 0 := by
      simp [F_in, φ_eq_zero_of_notMem x t h]
    have cGin : ContinuousOn (Function.uncurry G_in) (Ω ×ˢ I₀) :=
      (((continuousOn_const.fun_mul cVt).fun_add (continuousOn_const.fun_mul cL)).fun_add
        (continuousOn_const.fun_mul cM2)).fun_add (continuousOn_const.fun_mul cF2)
    have zGin (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : G_in x t = 0 := by
      simp [G_in, zVt x t h, zL x t h, zM2 x t h, zF2 x t h]
    have hm := abs_setIntegral_time_space_le Metric.isOpen_ball isOpen_Ioo hφ_cpt hφ_supp
      cFin cGin zFin zGin fun x hx t ht ↦ by
        have hvxt := hv_pos x hx t ht
        have hgr_nn : 0 ≤ ‖gradient (fun y ↦ v y t) x‖ := norm_nonneg _
        have habs : |f_θ x t ^ 2 - 2 * (deriv (v x) t - v x t ^ p -
              M * ‖gradient (fun y ↦ v y t) x‖ ^ q) * f_θ x t| ≤
            f_θ x t ^ 2 + 2 * |deriv (v x) t| * |f_θ x t| + 2 * v x t ^ p * |f_θ x t| +
              2 * (M * ‖gradient (fun y ↦ v y t) x‖ ^ q) * |f_θ x t| := by
          calc |f_θ x t ^ 2 - 2 * (deriv (v x) t - v x t ^ p -
                  M * ‖gradient (fun y ↦ v y t) x‖ ^ q) * f_θ x t|
              ≤ |f_θ x t ^ 2| + |2 * (deriv (v x) t - v x t ^ p -
                  M * ‖gradient (fun y ↦ v y t) x‖ ^ q) * f_θ x t| := abs_sub _ _
            _ = f_θ x t ^ 2 + 2 * |deriv (v x) t - v x t ^ p -
                  M * ‖gradient (fun y ↦ v y t) x‖ ^ q| * |f_θ x t| := by
                rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul,
                  abs_of_pos two_pos, mul_assoc]
            _ ≤ f_θ x t ^ 2 + 2 * (|deriv (v x) t| + v x t ^ p +
                  M * ‖gradient (fun y ↦ v y t) x‖ ^ q) * |f_θ x t| := by
                gcongr
                calc |deriv (v x) t - v x t ^ p - M * ‖gradient (fun y ↦ v y t) x‖ ^ q|
                    ≤ |deriv (v x) t - v x t ^ p| + |M * ‖gradient (fun y ↦ v y t) x‖ ^ q| :=
                      abs_sub _ _
                  _ ≤ |deriv (v x) t| + v x t ^ p + M * ‖gradient (fun y ↦ v y t) x‖ ^ q := by
                      rw [abs_of_nonneg (mul_nonneg hM.le (Real.rpow_nonneg hgr_nn _))]
                      gcongr
                      exact (abs_sub _ _).trans_eq (by
                        rw [abs_of_nonneg (Real.rpow_nonneg hvxt.le _)])
            _ = _ := by ring
        have y1 := young_two (a := |deriv (v x) t|) (b := |f_θ x t|) (ε := ε_out / 2)
          (half_pos hε_out)
        have y2 := young_two (a := v x t ^ p) (b := |f_θ x t|) (ε := ε_out / 2) (half_pos hε_out)
        have y3 := young_two (a := M * ‖gradient (fun y ↦ v y t) x‖ ^ q) (b := |f_θ x t|)
          (ε := ε_out / 2) (half_pos hε_out)
        have m2 : (v x t ^ p) ^ 2 = v x t ^ (2 * p) := by
          rw [← Real.rpow_natCast (v x t ^ p) 2, ← Real.rpow_mul hvxt.le]; congr 1; push_cast; ring
        have m3 : (M * ‖gradient (fun y ↦ v y t) x‖ ^ q) ^ 2 =
            M ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * q) := by
          rw [mul_pow, ← Real.rpow_natCast (‖gradient (fun y ↦ v y t) x‖ ^ q) 2,
            ← Real.rpow_mul hgr_nn]; congr 2; push_cast; ring
        rw [sq_abs, sq_abs] at y1; rw [m2, sq_abs] at y2; rw [m3, sq_abs] at y3
        have h1 : |F_in x t| = φ x t * |f_θ x t ^ 2 - 2 * (deriv (v x) t - v x t ^ p -
              M * ‖gradient (fun y ↦ v y t) x‖ ^ q) * f_θ x t| := by
          dsimp [F_in]; rw [abs_mul, abs_of_nonneg (hφ_rng x t).1]
        have h2 : f_θ x t ^ 2 + 2 * |deriv (v x) t| * |f_θ x t| + 2 * v x t ^ p * |f_θ x t| +
            2 * (M * ‖gradient (fun y ↦ v y t) x‖ ^ q) * |f_θ x t| ≤
            ε_out * deriv (v x) t ^ 2 + ε_out * v x t ^ (2 * p) +
              ε_out * (M ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * q)) +
              (1 + 3 / ε_out) * f_θ x t ^ 2 := by
          rw [show 1 / (4 * (ε_out / 2)) = 1 / (2 * ε_out) by
            field_simp [hε_out.ne']; ring] at y1 y2 y3
          have hsum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add y1 y2) y3) two_pos.le
          have hc : 2 * (1 / (2 * ε_out) * f_θ x t ^ 2 + 1 / (2 * ε_out) * f_θ x t ^ 2 +
              1 / (2 * ε_out) * f_θ x t ^ 2) = (3 / ε_out) * f_θ x t ^ 2 := by
            field_simp [hε_out.ne']; ring
          linarith [hsum, hc]
        rw [h1]
        exact (mul_le_mul_of_nonneg_left (habs.trans h2) (hφ_rng x t).1).trans_eq
          (by dsimp [G_in, fVt, fL, fM2, fF2]; ring)
    rw [mkP G_in cGin zGin] at hm
    have iVt := mkI fVt cVt zVt; have iL := mkI fL cL zL
    have iM2 := mkI fM2 cM2 zM2; have iF2 := mkI fF2 cF2 zF2
    have i12 : Integrable (fun z ↦ ε_out * Function.uncurry fVt z +
        ε_out * Function.uncurry fL z) volume := (iVt.const_mul _).add (iL.const_mul _)
    have i123 : Integrable (fun z ↦ (ε_out * Function.uncurry fVt z +
        ε_out * Function.uncurry fL z) + ε_out * Function.uncurry fM2 z) volume :=
      i12.add (iM2.const_mul _)
    have hGin_eq : (∫ z, Function.uncurry G_in z) =
        ∫ z, ((ε_out * Function.uncurry fVt z + ε_out * Function.uncurry fL z) +
          ε_out * Function.uncurry fM2 z) +
          (1 + 3 / ε_out) * Function.uncurry fF2 z := rfl
    rw [hGin_eq, integral_add i123 (iF2.const_mul _), integral_add i12 (iM2.const_mul _),
      integral_add (iVt.const_mul _) (iL.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      ← mkP fVt cVt zVt, ← mkP fL cL zL, ← mkP fM2 cM2 zM2, ← mkP fF2 cF2 zF2] at hm
    exact hm
  exact ⟨bT6, bFθ⟩

private lemma lem_u2p_combine_scalar
    {α δ β C_est ε_out K_fM2 ε_M2 Cm_out Cd_out Cs_out Cgc_out Cgv_out Cvtg_out : ℝ}
    {Cf1_out Cf2_out K_vt ε_vt C_M_vt C_R_vt C_f_vt K_M C_R_out V₁ C_final : ℝ}
    {c2 c4 M_pow Rvol1 Rvol2 R_pow1 R_pow2 C_I I L Vt F2 M2 G T1 T3 T4 T5 T6 Fθ : ℝ}
    (hα_pos : 0 < α) (hC_est : 0 < C_est) (hδ_pos : 0 < δ) (hβ_neg : β < 0)
    (hε_out : 0 < ε_out) (hK_fM2 : 0 < K_fM2) (hK_vt : 0 < K_vt)
    (hI_nn : 0 ≤ I) (hL_nn : 0 ≤ L) (hG_nn : 0 ≤ G)
    (hε_out_bd : C_est * (13 * ε_out) ≤ min (α / 8) (δ / 4))
    (hε_M2_eq : K_fM2 * ε_M2 = min (α / 8) (δ / 4))
    (hε_vt_bd : K_vt * (ε_vt * C_I) ≤ min (α / 8) (δ / 4))
    (hM_exp : K_M * M_pow ≤ α / 4)
    (hK_fM2_eq : K_fM2 = C_est * (1 + 1 / 4 + 1 / (4 * ε_out) + 1 + ε_out))
    (hK_vt_eq : K_vt = C_est * (1 + 1 / (4 * ε_out) + 1 / (4 * ε_out) + 1 + 2 * ε_out))
    (hK_M_eq : K_M = K_fM2 * Cm_out + K_vt * C_M_vt)
    (hC_R_eq : C_R_out = C_est * (Cd_out * c2 + Cs_out * c2 + 2 * Cgc_out * c4 +
      Cvtg_out * c4 + 3 * Cgv_out * c4 + Cf2_out * c4) + K_vt * C_R_vt)
    (hC_fin_eq : C_final = (4 / δ) * (2 * V₁ * C_R_out))
    (hVol_R : Rvol1 * Rvol2 * R_pow1 = 2 * V₁ * R_pow2)
    (hMain : α * I + δ * L - β * G ≤
      C_est * T1 + C_est * Vt + C_est * T3 + C_est * T4 + C_est * T5 + C_est * T6 + C_est * Fθ)
    (hM2 : M2 ≤ ε_M2 * L + Cm_out * M_pow * I)
    (hT1 : T1 ≤ (1 + 1 / 4 + 1 / (4 * ε_out) + 1) * M2 +
      (1 + 1 / (4 * ε_out) + 1 / (4 * ε_out)) * Vt + ε_out * I + 2 * ε_out * L)
    (hT3 : T3 ≤ ε_out * L + (Cd_out * c2) * Rvol1 * Rvol2 * R_pow1)
    (hT4 : T4 ≤ ε_out * I + ε_out * L + (Cs_out * c2) * Rvol1 * Rvol2 * R_pow1)
    (hT5 : T5 ≤ ε_out * Vt + 6 * ε_out * I + 6 * ε_out * L +
      ((2 * Cgc_out + Cvtg_out + 3 * Cgv_out) * c4) * Rvol1 * Rvol2 * R_pow1)
    (hT6 : T6 ≤ 2 * ε_out * I + 2 * ε_out * L +
      (1 / (4 * ε_out) + 1 / (4 * ε_out) + Cf1_out) * F2 + (Cf2_out * c4) * Rvol1 * Rvol2 * R_pow1)
    (hFθ : Fθ ≤ ε_out * Vt + ε_out * L + ε_out * M2 + (1 + 3 / ε_out) * F2)
    (hVt : Vt ≤ ε_vt * C_I * I + ε_vt * C_I * L + C_M_vt * M_pow * I +
      C_R_vt * Rvol1 * Rvol2 * R_pow1 + C_f_vt * F2) :
    (δ / 4) * L ≤ C_final * (δ / 4) * R_pow2 +
      (C_est * (1 / (4 * ε_out) + 1 / (4 * ε_out) + Cf1_out + 1 + 3 / ε_out) +
        K_vt * C_f_vt) * F2 := by
  let Rvol := Rvol1 * Rvol2 * R_pow1
  let cF := C_est * (1 / (4 * ε_out) + 1 / (4 * ε_out) + Cf1_out + 1 + 3 / ε_out)
  have hVt_bound : K_vt * Vt ≤
      min (α / 8) (δ / 4) * I + min (α / 8) (δ / 4) * L +
        K_vt * C_M_vt * M_pow * I + K_vt * C_R_vt * Rvol + K_vt * C_f_vt * F2 := by
    have hm := mul_le_mul_of_nonneg_left hVt hK_vt.le
    have h1 : K_vt * (ε_vt * C_I) * I ≤ min (α / 8) (δ / 4) * I :=
      mul_le_mul_of_nonneg_right hε_vt_bd hI_nn
    have h2 : K_vt * (ε_vt * C_I) * L ≤ min (α / 8) (δ / 4) * L :=
      mul_le_mul_of_nonneg_right hε_vt_bd hL_nn
    have hhm : K_vt * Vt ≤
        K_vt * (ε_vt * C_I) * I + K_vt * (ε_vt * C_I) * L +
          K_vt * C_M_vt * M_pow * I + K_vt * C_R_vt * Rvol + K_vt * C_f_vt * F2 :=
      hm.trans_eq (by dsimp only [Rvol]; ring)
    linarith [hhm, h1, h2]
  have hM2_comb : K_fM2 * M2 ≤
      min (α / 8) (δ / 4) * L + K_fM2 * Cm_out * M_pow * I := by
    have hm := mul_le_mul_of_nonneg_left hM2 hK_fM2.le
    refine hm.trans_eq ?_; rw [mul_add, ← mul_assoc, hε_M2_eq]; ring
  have hI10 : C_est * (10 * ε_out) * I ≤ (α / 8) * I :=
    mul_le_mul_of_nonneg_right (le_trans (by nlinarith [hC_est.le, hε_out.le])
      (hε_out_bd.trans (min_le_left _ _))) hI_nn
  have hL13 : C_est * (13 * ε_out) * L ≤ (δ / 4) * L :=
    mul_le_mul_of_nonneg_right (hε_out_bd.trans (min_le_right _ _)) hL_nn
  have hVtI : min (α / 8) (δ / 4) * I ≤ (α / 8) * I :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hI_nn
  have hVtL : min (α / 8) (δ / 4) * L ≤ (δ / 4) * L :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hL_nn
  have hM_I : K_M * M_pow * I ≤ (α / 4) * I :=
    mul_le_mul_of_nonneg_right hM_exp hI_nn
  have hT1m := mul_le_mul_of_nonneg_left hT1 hC_est.le
  have hT3m := mul_le_mul_of_nonneg_left hT3 hC_est.le
  have hT4m := mul_le_mul_of_nonneg_left hT4 hC_est.le
  have hT5m := mul_le_mul_of_nonneg_left hT5 hC_est.le
  have hT6m := mul_le_mul_of_nonneg_left hT6 hC_est.le
  have hFθm := mul_le_mul_of_nonneg_left hFθ hC_est.le
  have hβG : 0 ≤ -(β * G) := neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hβ_neg.le hG_nn)
  have hα_half : (α / 2) * I ≤ α * I := mul_le_mul_of_nonneg_right (by linarith) hI_nn
  have hC_eq : C_final * (δ / 4) = C_R_out * (2 * V₁) := by
    rw [hC_fin_eq]; field_simp [hδ_pos.ne']
  have h_id : C_est * ((1 + 1 / 4 + 1 / (4 * ε_out) + 1) * M2 +
        (1 + 1 / (4 * ε_out) + 1 / (4 * ε_out)) * Vt + ε_out * I + 2 * ε_out * L) +
        C_est * Vt + C_est * (ε_out * L) + C_est * (ε_out * I + ε_out * L) +
        C_est * (ε_out * Vt + 6 * ε_out * I + 6 * ε_out * L) +
        C_est * (2 * ε_out * I + 2 * ε_out * L) + C_est * (ε_out * Vt + ε_out * L + ε_out * M2) =
      K_fM2 * M2 + K_vt * Vt + C_est * (10 * ε_out) * I + C_est * (13 * ε_out) * L := by
    rw [hK_fM2_eq, hK_vt_eq]; ring
  have hCR_id : C_est * (Cd_out * c2 * Rvol) + C_est * (Cs_out * c2 * Rvol) +
      C_est * ((2 * Cgc_out + Cvtg_out + 3 * Cgv_out) * c4 * Rvol) +
      C_est * (Cf2_out * c4 * Rvol) + K_vt * C_R_vt * Rvol = C_R_out * Rvol := by
    rw [hC_R_eq]; ring
  have hKM_id : K_fM2 * Cm_out * M_pow * I + K_vt * C_M_vt * M_pow * I =
      K_M * M_pow * I := by
    rw [hK_M_eq]; ring
  have h1 := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add hT1m (le_refl (C_est * Vt))) hT3m) hT4m) hT5m) hT6m) hFθm
  have h1' : (α / 2) * I + δ * L ≤
      K_fM2 * M2 + K_vt * Vt + C_est * (10 * ε_out) * I + C_est * (13 * ε_out) * L +
        (C_est * (Cd_out * c2 * Rvol) + C_est * (Cs_out * c2 * Rvol) +
          C_est * ((2 * Cgc_out + Cvtg_out + 3 * Cgv_out) * c4 * Rvol) +
          C_est * (Cf2_out * c4 * Rvol)) + cF * F2 := by
    have h1a : (α / 2) * I + δ * L ≤
        C_est * T1 + C_est * Vt + C_est * T3 + C_est * T4 +
          C_est * T5 + C_est * T6 + C_est * Fθ := by
      linarith [hMain, hα_half, hβG]
    refine h1a.trans (h1.trans_eq ?_)
    dsimp only [Rvol, cF]; rw [← h_id]; ring
  have h2 : K_fM2 * M2 + K_vt * Vt + C_est * (10 * ε_out) * I + C_est * (13 * ε_out) * L ≤
      (α / 2) * I + (3 * δ / 4) * L + K_M * M_pow * I + K_vt * C_R_vt * Rvol +
        K_vt * C_f_vt * F2 := by
    linarith [hM2_comb, hVt_bound, hI10, hL13, hVtI, hVtL, hKM_id]
  have h3 : (α / 2) * I + δ * L ≤
      (α / 2) * I + (3 * δ / 4) * L + C_R_out * Rvol + (cF + K_vt * C_f_vt) * F2 := by
    linarith [h1', h2, hCR_id, hM_I]
  have h4 : C_R_out * Rvol = C_final * (δ / 4) * R_pow2 := by
    calc C_R_out * Rvol = C_R_out * (2 * V₁ * R_pow2) := by dsimp [Rvol]; rw [hVol_R]
      _ = (C_R_out * (2 * V₁)) * R_pow2 := by ring
      _ = C_final * (δ / 4) * R_pow2 := by rw [hC_eq]
  rw [h4] at h3
  dsimp only [cF] at h3
  linarith

/-- Fixed-`θ > 0` weighted `L^{2p}` integral bound combining `est_u2p_repaired`,
`bound_vt_integral`, and the pointwise Young estimates (`main.tex:921-1048`). -/
theorem lem_u2p_nabu_theta {N : ℕ} (hN : 0 < N) {p M R α δ β C_est C_φ αbar : ℝ}
    {ε_out K_fM2 ε_M2 Cm_out Cd_out Cs_out Cgc_out Cgv_out Cvtg_out Cf1_out Cf2_out : ℝ}
    {K_vt ε_vt C_M_vt C_R_vt C_f_vt K_M C_R_out V₁ C_final : ℝ}
    (hp : 1 < p) (hM : 0 < M) (hM1 : M ≤ 1) (hR : 0 < R)
    (hα_pos : 0 < α) (hδ_pos : 0 < δ) (hβ_neg : β < 0)
    (hα_lo : (3 * p + 1) / (4 * p) < αbar) (hp12 : (p + 1) / (2 * p) ≤ αbar)
    (hC_est : 0 < C_est) (hC_φ : 0 < C_φ) (hε_out : 0 < ε_out) (hK_fM2 : 0 < K_fM2)
    (hK_vt : 0 < K_vt) (_hK_M : 0 < K_M)
    (hε_out_bd : C_est * (13 * ε_out) ≤ min (α / 8) (δ / 4))
    (hε_M2_eq : K_fM2 * ε_M2 = min (α / 8) (δ / 4))
    (hε_vt_bd : K_vt * (ε_vt * (2 * (1 / (p + 1) + 4))) ≤ min (α / 8) (δ / 4))
    (hM_exp : K_M * M ^ (2 * (p + 1) / p) ≤ α / 4)
    (hK_fM2_eq : K_fM2 = C_est * (1 + 1 / 4 + 1 / (4 * ε_out) + 1 + ε_out))
    (hK_vt_eq : K_vt = C_est * (1 + 1 / (4 * ε_out) + 1 / (4 * ε_out) + 1 + 2 * ε_out))
    (hK_M_eq : K_M = K_fM2 * Cm_out + K_vt * C_M_vt)
    (hC_R_eq : C_R_out = C_est * (Cd_out * C_φ ^ (2 * p / (p - 1)) +
      Cs_out * C_φ ^ (2 * p / (p - 1)) + 2 * Cgc_out * C_φ ^ (4 * p / (p - 1)) +
      Cvtg_out * C_φ ^ (4 * p / (p - 1)) + 3 * Cgv_out * C_φ ^ (4 * p / (p - 1)) +
      Cf2_out * C_φ ^ (4 * p / (p - 1))) + K_vt * C_R_vt)
    (hC_fin_eq : C_final = (4 / δ) * (2 * V₁ * C_R_out))
    (hVol_R : (volume (Set.Ioo (-(R ^ 2)) (R ^ 2))).toReal *
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)).toReal *
      R ^ (-(4 * p) / (p - 1)) = 2 * V₁ * R ^ (-(4 * p) / (p - 1) + (N : ℝ) + 2))
    (hest : ∀ {T : ℝ}, 0 < T → ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))}, IsOpen Ω →
      ∀ {u φ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ},
      IsClassicalSemilinearGradientSolOn p (2 * p / (p + 1)) M Ω (Set.Ioo (-T) T) u →
      ContDiff ℝ 2 (Function.uncurry φ) → HasCompactSupport (Function.uncurry φ) →
      tsupport (Function.uncurry φ) ⊆ Ω ×ˢ Set.Ioo (-T) T → (∀ x t, 0 ≤ φ x t) →
      ∀ {θ : ℝ}, 0 < θ →
      let v := fun x t ↦ u x t + θ
      let f_θ := fun x t ↦ u x t ^ p - v x t ^ p
      let I := ∫ t in Set.Ioo (-T) T, ∫ x in Ω,
        φ x t * v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4
      let L := ∫ t in Set.Ioo (-T) T, ∫ x in Ω, φ x t * v x t ^ (2 * p)
      let G := M * ∫ t in Set.Ioo (-T) T, ∫ x in Ω,
        φ x t * v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ (2 + 2 * p / (p + 1))
      let F_θ := ∫ t in Set.Ioo (-T) T, ∫ x in Ω,
        φ x t * (f_θ x t ^ 2 - 2 * (deriv (v x) t - v x t ^ p -
          M * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * p / (p + 1))) * f_θ x t)
      α * I + δ * L - β * G ≤
        C_est * (∫ t in Set.Ioo (-T) T, ∫ x in Ω, φ x t *
          (M ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * (2 * p / (p + 1))) +
            M * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * p / (p + 1)) +
            v x t ^ (-1 : ℝ) * |deriv (v x) t| * ‖gradient (fun y ↦ v y t) x‖ ^ 2 +
            v x t ^ p * |deriv (v x) t| +
            M * v x t ^ p * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * p / (p + 1)))) +
        C_est * (∫ t in Set.Ioo (-T) T, ∫ x in Ω, φ x t * deriv (v x) t ^ 2) +
        C_est * (∫ t in Set.Ioo (-T) T, ∫ x in Ω, |deriv (φ x) t| * v x t ^ (p + 1)) +
        C_est * (∫ t in Set.Ioo (-T) T, ∫ x in Ω,
          |Δ (fun y ↦ φ y t) x| * ‖gradient (fun y ↦ v y t) x‖ ^ 2) +
        C_est * (∫ t in Set.Ioo (-T) T, ∫ x in Ω, ‖gradient (fun y ↦ φ y t) x‖ *
          (v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 3 +
            |deriv (v x) t - v x t ^ p - M * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * p / (p + 1))| *
              ‖gradient (fun y ↦ v y t) x‖ +
            v x t ^ p * ‖gradient (fun y ↦ v y t) x‖)) +
        C_est * (∫ t in Set.Ioo (-T) T, ∫ x in Ω,
          (φ x t * v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 2 +
            φ x t * v x t ^ p +
            ‖gradient (fun y ↦ φ y t) x‖ * ‖gradient (fun y ↦ v y t) x‖) * |f_θ x t|) +
        C_est * |F_θ|)
    (hpt_M_out : ∀ {v g M : ℝ}, 0 < v → 0 ≤ g → 0 ≤ M →
      M ^ 2 * g ^ (2 * (2 * p / (p + 1))) ≤
        ε_M2 * v ^ (2 * p) + Cm_out * M ^ (2 * (p + 1) / p) * (v ^ (-2 : ℝ) * g ^ 4))
    (hpt_dt_out : ∀ {φ v cR2 : ℝ}, 0 ≤ φ → 0 < v → 0 ≤ cR2 →
      cR2 * φ ^ ((p + 1) / (2 * p)) * v ^ (p + 1) ≤
        ε_out * (φ * v ^ (2 * p)) + Cd_out * cR2 ^ (2 * p / (p - 1)))
    (hpt_sq_out : ∀ {φ v g cR2 : ℝ}, 0 ≤ φ → 0 < v → 0 ≤ g → 0 ≤ cR2 →
      cR2 * φ ^ ((p + 1) / (2 * p)) * g ^ 2 ≤
        ε_out * (φ * v ^ (-2 : ℝ) * g ^ 4) + ε_out * (φ * v ^ (2 * p)) +
          Cs_out * cR2 ^ (2 * p / (p - 1)))
    (hpt_gc_out : ∀ {φ v g cR : ℝ}, 0 ≤ φ → 0 < v → 0 ≤ g → 0 ≤ cR →
      cR * φ ^ ((3 * p + 1) / (4 * p)) * v ^ (-1 : ℝ) * g ^ 3 ≤
        ε_out * (φ * v ^ (-2 : ℝ) * g ^ 4) + ε_out * (φ * v ^ (2 * p)) +
          Cgc_out * cR ^ (4 * p / (p - 1)))
    (hpt_gv_out : ∀ {φ v g cR : ℝ}, 0 ≤ φ → 0 < v → 0 ≤ g → 0 ≤ cR →
      cR * φ ^ ((3 * p + 1) / (4 * p)) * v ^ p * g ≤
        ε_out * (φ * v ^ (-2 : ℝ) * g ^ 4) + ε_out * (φ * v ^ (2 * p)) +
          Cgv_out * cR ^ (4 * p / (p - 1)))
    (hpt_vtg_out : ∀ {φ v g vt cR : ℝ}, 0 ≤ φ → 0 < v → 0 ≤ g → 0 ≤ cR →
      cR * φ ^ ((3 * p + 1) / (4 * p)) * |vt| * g ≤
        ε_out * (φ * vt ^ 2) + ε_out * (φ * v ^ (-2 : ℝ) * g ^ 4) +
          ε_out * (φ * v ^ (2 * p)) + Cvtg_out * cR ^ (4 * p / (p - 1)))
    (hpt_fθ_out : ∀ {φ v g fθ cR : ℝ}, 0 ≤ φ → φ ≤ 1 → 0 < v → 0 ≤ g → 0 ≤ cR →
      cR * φ ^ ((3 * p + 1) / (4 * p)) * g * |fθ| ≤
        ε_out * (φ * v ^ (-2 : ℝ) * g ^ 4) + ε_out * (φ * v ^ (2 * p)) +
          Cf1_out * (φ * fθ ^ 2) + Cf2_out * cR ^ (4 * p / (p - 1)))
    (hvt : ∀ {θ : ℝ}, 0 < θ → ∀ {u φ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ},
      IsClassicalSemilinearGradientSolOn p (2 * p / (p + 1)) M (Metric.ball 0 R)
        (Set.Ioo (-(R ^ 2)) (R ^ 2)) u →
      ContDiff ℝ 2 (Function.uncurry φ) → HasCompactSupport (Function.uncurry φ) →
      tsupport (Function.uncurry φ) ⊆ Metric.ball 0 R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2) →
      (∀ x t, 0 ≤ φ x t ∧ φ x t ≤ 1) →
      (∀ x t, φ x t = 0 →
        gradient (fun y ↦ φ y t) x = 0 ∧ Δ (fun y ↦ φ y t) x = 0 ∧ deriv (φ x) t = 0) →
      (∀ x t, ‖gradient (fun y ↦ φ y t) x‖ ≤ C_φ * R⁻¹ * φ x t ^ ((3 * p + 1) / (4 * p))) →
      (∀ x t, |deriv (φ x) t| ≤ C_φ * R ^ (-2 : ℝ) * φ x t ^ ((p + 1) / (2 * p))) →
      let Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R
      let I₀ := Set.Ioo (-(R ^ 2)) (R ^ 2)
      let v := fun x t ↦ u x t + θ
      let f_θ := fun x t ↦ u x t ^ p - v x t ^ p
      let C_I := 2 * (1 / (p + 1) + 4)
      ∫ t in I₀, ∫ x in Ω, φ x t * deriv (v x) t ^ 2 ≤
        ε_vt * C_I * (∫ t in I₀, ∫ x in Ω,
          φ x t * v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4) +
        ε_vt * C_I * (∫ t in I₀, ∫ x in Ω, φ x t * v x t ^ (2 * p)) +
        C_M_vt * M ^ (2 * (p + 1) / p) * (∫ t in I₀, ∫ x in Ω,
          φ x t * v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4) +
        C_R_vt * (volume I₀).toReal * (volume Ω).toReal * R ^ (-(4 * p) / (p - 1)) +
        C_f_vt * ∫ t in I₀, ∫ x in Ω, φ x t * f_θ x t ^ 2)
    {u φ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu : IsClassicalSemilinearGradientSolOn p (2 * p / (p + 1)) M (Metric.ball 0 R)
      (Set.Ioo (-(R ^ 2)) (R ^ 2)) u)
    (hφ_cd : ContDiff ℝ 2 (Function.uncurry φ)) (hφ_cpt : HasCompactSupport (Function.uncurry φ))
    (hφ_supp : tsupport (Function.uncurry φ) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2))
    (hφ_rng : ∀ x t, 0 ≤ φ x t ∧ φ x t ≤ 1)
    (hφ_zero : ∀ x t, φ x t = 0 →
      gradient (fun y ↦ φ y t) x = 0 ∧ Δ (fun y ↦ φ y t) x = 0 ∧ deriv (φ x) t = 0)
    (hφ_grad0 : ∀ x t, ‖gradient (fun y ↦ φ y t) x‖ ≤ C_φ * R⁻¹ * φ x t ^ αbar)
    (hφ_Δ0 : ∀ x t, |Δ (fun y ↦ φ y t) x| ≤ C_φ * R ^ (-2 : ℝ) * φ x t ^ αbar)
    (hφ_dt0 : ∀ x t, |deriv (φ x) t| ≤ C_φ * R ^ (-2 : ℝ) * φ x t ^ αbar)
    {θ : ℝ} (hθ : 0 < θ) :
    let v := fun x t ↦ u x t + θ
    let f_θ := fun x t ↦ u x t ^ p - v x t ^ p
    (δ / 4) * (∫ t in Set.Ioo (-(R ^ 2)) (R ^ 2),
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, φ x t * v x t ^ (2 * p)) ≤
      C_final * (δ / 4) * R ^ (-(4 * p) / (p - 1) + (N : ℝ) + 2) +
        (C_est * (1 / (4 * ε_out) + 1 / (4 * ε_out) + Cf1_out + 1 + 3 / ε_out) +
          K_vt * C_f_vt) *
          ∫ t in Set.Ioo (-(R ^ 2)) (R ^ 2),
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R, φ x t * f_θ x t ^ 2 := by
  let q : ℝ := 2 * p / (p + 1)
  have hq : 0 < q := by dsimp [q]; positivity
  let Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R
  let I₀ := Set.Ioo (-(R ^ 2)) (R ^ 2)
  have hΩ_lt : volume Ω < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hI₀_lt : volume I₀ < ⊤ := (Metric.isBounded_Ioo _ _).measure_lt_top
  have hφ_grad :
      ∀ x t, ‖gradient (fun y ↦ φ y t) x‖ ≤ C_φ * R⁻¹ * φ x t ^ ((3 * p + 1) / (4 * p)) :=
    fun x t ↦ (hφ_grad0 x t).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_le_one (hφ_rng x t).1 (hφ_rng x t).2 (by positivity) hα_lo.le)
      (by positivity))
  have hφ_Δ : ∀ x t, |Δ (fun y ↦ φ y t) x| ≤ C_φ * R ^ (-2 : ℝ) * φ x t ^ ((p + 1) / (2 * p)) :=
    fun x t ↦ (hφ_Δ0 x t).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_le_one (hφ_rng x t).1 (hφ_rng x t).2 (by positivity) hp12)
      (by positivity))
  have hφ_dt : ∀ x t, |deriv (φ x) t| ≤ C_φ * R ^ (-2 : ℝ) * φ x t ^ ((p + 1) / (2 * p)) :=
    fun x t ↦ (hφ_dt0 x t).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_le_one (hφ_rng x t).1 (hφ_rng x t).2 (by positivity) hp12)
      (by positivity))
  have hR2_eq : (R ^ (-2 : ℝ)) ^ (2 * p / (p - 1)) = R ^ (-(4 * p) / (p - 1)) := by
    rw [← Real.rpow_mul hR.le]; congr 1; ring
  have hR1_eq : R⁻¹ ^ (4 * p / (p - 1)) = R ^ (-(4 * p) / (p - 1)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_mul hR.le]; congr 1; ring
  rcases isClassicalSemilinearGradientSolOn_iff.mp hu with ⟨hu_c21, hu_nn, _⟩
  have hv_c21 := isClassicalC21On_add_const hu_c21 θ
  rcases isClassicalC21On_def.mp hv_c21 with ⟨_, _, _, _, hv_cont0, hv_grad, _, hv_dt⟩
  have hvc_u := isClassicalC21On_def.mp hu_c21
  let v := fun x t ↦ u x t + θ
  let f_θ := fun x t ↦ u x t ^ p - v x t ^ p
  have hv_cont : ContinuousOn (Function.uncurry v) (Ω ×ˢ I₀) :=
    hvc_u.2.2.2.2.1.add continuousOn_const
  have hv_pos : ∀ x ∈ Ω, ∀ t ∈ I₀, 0 < v x t := fun x hx t ht ↦
    add_pos_of_nonneg_of_pos (hu_nn x hx t ht) hθ
  have hv_rpow (r : ℝ) : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ v z.1 z.2 ^ r)
      (Ω ×ˢ I₀) := hv_cont.rpow_const fun z hz ↦ Or.inl (hv_pos z.1 hz.1 z.2 hz.2).ne'
  have hg_rpow {r : ℝ} (hr : 0 < r) : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      ‖gradient (fun y ↦ v y z.2) z.1‖ ^ r) (Ω ×ˢ I₀) :=
    hv_grad.norm.rpow_const fun _ _ ↦ Or.inr hr.le
  have hfθ_cont : ContinuousOn (Function.uncurry f_θ) (Ω ×ˢ I₀) :=
    (hvc_u.2.2.2.2.1.rpow_const fun _ _ ↦ Or.inr (zero_lt_one.trans hp).le).fun_sub (hv_rpow p)
  have hφ_c0 : ContinuousOn (Function.uncurry φ) (Ω ×ˢ I₀) := hφ_cd.continuous.continuousOn
  have hφdt_c0 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (φ z.1) z.2)
      (Ω ×ˢ I₀) := (continuous_deriv_φ (hφ_cd.of_le (by norm_num))).continuousOn
  have hφg_c0 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      gradient (fun y ↦ φ y z.2) z.1) (Ω ×ˢ I₀) :=
    (continuous_gradient_φ (hφ_cd.of_le (by norm_num))).continuousOn
  have hφΔ_c0 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      Δ (fun y ↦ φ y z.2) z.1) (Ω ×ˢ I₀) := (continuous_laplacian_φ hφ_cd).continuousOn
  have hD_c0 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      deriv (v z.1) z.2 - v z.1 z.2 ^ p - M * ‖gradient (fun y ↦ v y z.2) z.1‖ ^ q)
      (Ω ×ˢ I₀) :=
    (hv_dt.fun_sub (hv_rpow p)).fun_sub (continuousOn_const.fun_mul (hg_rpow hq))
  let fI := fun x t ↦ φ x t * v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4
  let fL := fun x t ↦ φ x t * v x t ^ (2 * p)
  let fVt := fun x t ↦ φ x t * deriv (v x) t ^ 2
  let mkP := il_mkP hφ_cpt hφ_supp
  let mkI := il_mkI hφ_cpt hφ_supp
  obtain ⟨cI, zI, cL, zL, cVt, zVt⟩ := il_base_c_z p R (fI := fI) (fL := fL) (fVt := fVt)
    rfl rfl rfl hφ_c0 hv_rpow hv_grad hv_dt
  let I := ∫ t in I₀, ∫ x in Ω, fI x t
  let L := ∫ t in I₀, ∫ x in Ω, fL x t
  let Vt := ∫ t in I₀, ∫ x in Ω, fVt x t
  let F2 := ∫ t in I₀, ∫ x in Ω, φ x t * f_θ x t ^ 2
  let M2 := ∫ t in I₀, ∫ x in Ω, φ x t * (M ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * q))
  have hI_nn : 0 ≤ I := integral_nonneg fun t ↦ integral_nonneg fun x ↦
    mul_rpow_nonneg_of_φ hφ_supp (fun a b ↦ (hφ_rng a b).1) (fun a ha b hb ↦ (hv_pos a ha b hb).le)
      (pow_nonneg (norm_nonneg (gradient (fun y ↦ v y t) x)) 4) x t
  have hL_nn : 0 ≤ L := integral_nonneg fun t ↦ integral_nonneg fun x ↦ by
    simpa [mul_one] using mul_rpow_nonneg_of_φ hφ_supp (fun a b ↦ (hφ_rng a b).1)
      (fun a ha b hb ↦ (hv_pos a ha b hb).le) zero_le_one x t
  have hG_nn : 0 ≤ M * ∫ t in I₀, ∫ x in Ω,
      φ x t * v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ (2 + q) :=
    mul_nonneg hM.le (integral_nonneg fun t ↦ integral_nonneg fun x ↦
      mul_rpow_nonneg_of_φ hφ_supp (fun a b ↦ (hφ_rng a b).1)
        (fun a ha b hb ↦ (hv_pos a ha b hb).le)
        (Real.rpow_nonneg (norm_nonneg (gradient (fun y ↦ v y t) x)) _) x t)
  have hMain := hest (pow_pos hR 2) Metric.isOpen_ball hu hφ_cd hφ_cpt hφ_supp
    (fun x t ↦ (hφ_rng x t).1) hθ
  dsimp only at hMain
  obtain ⟨hM2_int, bT1⟩ := lem_u2p_bM2_bT1 hp hM hε_out hφ_cpt hφ_supp (fun x t ↦ (hφ_rng x t).1)
    hφ_c0 hv_pos hv_rpow hv_grad hv_dt hpt_M_out
  obtain ⟨bT6, bFθ⟩ := lem_u2p_bT6_bFθ hN hp hM hR hC_φ hε_out hφ_cpt hφ_supp hφ_rng
    hφ_grad hφ_c0 hφg_c0 hv_pos hv_rpow hv_grad hv_dt hfθ_cont hpt_fθ_out
  let T3 := fun x t ↦ |deriv (φ x) t| * v x t ^ (p + 1)
  let T4 := fun x t ↦ |Δ (fun y ↦ φ y t) x| * ‖gradient (fun y ↦ v y t) x‖ ^ 2
  let T5 := fun x t ↦ ‖gradient (fun y ↦ φ y t) x‖ *
    (v x t ^ (-1 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 3 +
      |deriv (v x) t - v x t ^ p - M * ‖gradient (fun y ↦ v y t) x‖ ^ q| *
        ‖gradient (fun y ↦ v y t) x‖ + v x t ^ p * ‖gradient (fun y ↦ v y t) x‖)
  have cT3 : ContinuousOn (Function.uncurry T3) (Ω ×ˢ I₀) := hφdt_c0.abs.fun_mul (hv_rpow (p + 1))
  have zT3 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : T3 x t = 0 := by
    simp [T3, il_deriv_φ_zero x t h]
  have bT3 : (∫ t in I₀, ∫ x in Ω, T3 x t) ≤
      ε_out * L + (Cd_out * C_φ ^ (2 * p / (p - 1))) * (volume I₀).toReal * (volume Ω).toReal *
        R ^ (-(4 * p) / (p - 1)) := by
    let G3 := fun x t ↦ ε_out * fL x t
    have cG3 : ContinuousOn (Function.uncurry G3) (Ω ×ˢ I₀) := continuousOn_const.fun_mul cL
    have zG3 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : G3 x t = 0 := by
      simp [G3, zL x t h]
    have hm := setIntegral_time_space_le_add_const Metric.isOpen_ball hΩ_lt isOpen_Ioo hI₀_lt
      hφ_cpt hφ_supp (Cd_out * (C_φ * R ^ (-2 : ℝ)) ^ (2 * p / (p - 1))) cT3 cG3 zT3 zG3
      fun x hx t ht ↦ (mul_le_mul_of_nonneg_right (hφ_dt x t)
        (Real.rpow_nonneg (hv_pos x hx t ht).le (p + 1))).trans
        (hpt_dt_out (hφ_rng x t).1 (hv_pos x hx t ht) (by positivity : 0 ≤ C_φ * R ^ (-2 : ℝ)))
    have hrhs : ∫ z, Function.uncurry G3 z = ε_out * L := by
      change ∫ z, ε_out * Function.uncurry fL z = _
      rw [integral_const_mul, ← mkP fL cL zL]
    rw [mkP G3 cG3 zG3, hrhs, Real.mul_rpow hC_φ.le (Real.rpow_nonneg hR.le _), hR2_eq] at hm
    refine hm.trans_eq ?_; ring
  have cT4 : ContinuousOn (Function.uncurry T4) (Ω ×ˢ I₀) :=
    hφΔ_c0.abs.fun_mul (hv_grad.norm.fun_pow 2)
  have zT4 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : T4 x t = 0 := by
    simp [T4, laplacian_φ_eq_zero_of_notMem x t h]
  have bT4 : (∫ t in I₀, ∫ x in Ω, T4 x t) ≤
      ε_out * I + ε_out * L + (Cs_out * C_φ ^ (2 * p / (p - 1))) * (volume I₀).toReal *
        (volume Ω).toReal * R ^ (-(4 * p) / (p - 1)) := by
    let G4 := fun x t ↦ ε_out * fI x t + ε_out * fL x t
    have cG4 : ContinuousOn (Function.uncurry G4) (Ω ×ˢ I₀) :=
      (continuousOn_const.fun_mul cI).fun_add (continuousOn_const.fun_mul cL)
    have zG4 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : G4 x t = 0 := by
      simp [G4, zI x t h, zL x t h]
    have hm := setIntegral_time_space_le_add_const Metric.isOpen_ball hΩ_lt isOpen_Ioo hI₀_lt
      hφ_cpt hφ_supp (Cs_out * (C_φ * R ^ (-2 : ℝ)) ^ (2 * p / (p - 1))) cT4 cG4 zT4 zG4
      fun x hx t ht ↦ (mul_le_mul_of_nonneg_right (hφ_Δ x t)
        (sq_nonneg ‖gradient (fun y ↦ v y t) x‖)).trans
        (hpt_sq_out (hφ_rng x t).1 (hv_pos x hx t ht)
          (norm_nonneg (gradient (fun y ↦ v y t) x)) (by positivity : 0 ≤ C_φ * R ^ (-2 : ℝ)))
    rw [mkP G4 cG4 zG4] at hm
    have iI := mkI fI cI zI; have iL := mkI fL cL zL
    have hG4_eq : (∫ z, Function.uncurry G4 z) =
        ∫ z, ε_out * Function.uncurry fI z + ε_out * Function.uncurry fL z := rfl
    rw [hG4_eq, integral_add (iI.const_mul _) (iL.const_mul _),
      integral_const_mul, integral_const_mul, ← mkP fI cI zI, ← mkP fL cL zL,
      Real.mul_rpow hC_φ.le (Real.rpow_nonneg hR.le _), hR2_eq] at hm
    refine hm.trans_eq ?_; ring
  have cT5 : ContinuousOn (Function.uncurry T5) (Ω ×ˢ I₀) := hφg_c0.norm.fun_mul
    ((((hv_rpow (-1)).fun_mul (hv_grad.norm.fun_pow 3)).fun_add
      (hD_c0.abs.fun_mul hv_grad.norm)).fun_add ((hv_rpow p).fun_mul hv_grad.norm))
  have zT5 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : T5 x t = 0 := by
    dsimp [T5]; rw [il_gradient_φ_zero x t h, norm_zero, zero_mul]
  have bT5 : (∫ t in I₀, ∫ x in Ω, T5 x t) ≤
      ε_out * Vt + 6 * ε_out * I + 6 * ε_out * L +
        ((2 * Cgc_out + Cvtg_out + 3 * Cgv_out) * C_φ ^ (4 * p / (p - 1))) *
          (volume I₀).toReal * (volume Ω).toReal * R ^ (-(4 * p) / (p - 1)) := by
    let G5 := fun x t ↦ ε_out * fVt x t + 6 * ε_out * fI x t + 6 * ε_out * fL x t
    have cG5 : ContinuousOn (Function.uncurry G5) (Ω ×ˢ I₀) :=
      ((continuousOn_const.fun_mul cVt).fun_add
        (continuousOn_const.fun_mul cI)).fun_add (continuousOn_const.fun_mul cL)
    have zG5 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : G5 x t = 0 := by
      simp [G5, zVt x t h, zI x t h, zL x t h]
    have hpt5 : ∀ x ∈ Ω, ∀ t ∈ I₀, T5 x t ≤
        G5 x t + (2 * Cgc_out + Cvtg_out + 3 * Cgv_out) * (C_φ * R⁻¹) ^ (4 * p / (p - 1)) :=
      fun x hx t ht ↦ by
        dsimp only [T5, G5, fVt, fI, fL, q]
        exact (bT5_pt_ineq hp hM.le hM1 hR.le hC_φ.le (hφ_rng x t).1 (norm_nonneg _)
          (hv_pos x hx t ht) (norm_nonneg _) (hφ_grad x t) hpt_gc_out hpt_vtg_out hpt_gv_out
          ).trans_eq (by ring)
    have hm := setIntegral_time_space_le_add_const Metric.isOpen_ball hΩ_lt isOpen_Ioo hI₀_lt
      hφ_cpt hφ_supp ((2 * Cgc_out + Cvtg_out + 3 * Cgv_out) * (C_φ * R⁻¹) ^ (4 * p / (p - 1)))
      cT5 cG5 zT5 zG5 hpt5
    rw [mkP G5 cG5 zG5] at hm
    have iVt := mkI fVt cVt zVt; have iI := mkI fI cI zI; have iL := mkI fL cL zL
    have i12 : Integrable (fun z ↦ ε_out * Function.uncurry fVt z +
        6 * ε_out * Function.uncurry fI z) volume := (iVt.const_mul _).add (iI.const_mul _)
    have hG5_eq : (∫ z, Function.uncurry G5 z) =
        ∫ z, (ε_out * Function.uncurry fVt z + 6 * ε_out * Function.uncurry fI z) +
          6 * ε_out * Function.uncurry fL z := rfl
    rw [hG5_eq, integral_add i12 (iL.const_mul _),
      integral_add (iVt.const_mul _) (iI.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      ← mkP fVt cVt zVt, ← mkP fI cI zI, ← mkP fL cL zL,
      Real.mul_rpow hC_φ.le (inv_nonneg.mpr hR.le), hR1_eq] at hm
    refine hm.trans_eq ?_; ring
  have bVt := hvt hθ hu hφ_cd hφ_cpt hφ_supp hφ_rng hφ_zero hφ_grad hφ_dt
  dsimp only [v, f_θ]
  exact lem_u2p_combine_scalar (c2 := C_φ ^ (2 * p / (p - 1))) (c4 := C_φ ^ (4 * p / (p - 1)))
    (M_pow := M ^ (2 * (p + 1) / p)) (Rvol1 := (volume I₀).toReal) (Rvol2 := (volume Ω).toReal)
    (R_pow1 := R ^ (-(4 * p) / (p - 1))) (R_pow2 := R ^ (-(4 * p) / (p - 1) + (N : ℝ) + 2))
    (C_I := 2 * (1 / (p + 1) + 4)) (I := I) (L := L) (Vt := Vt) (F2 := F2) (M2 := M2)
    hα_pos hC_est hδ_pos hβ_neg hε_out hK_fM2 hK_vt hI_nn hL_nn hG_nn
    hε_out_bd hε_M2_eq hε_vt_bd hM_exp hK_fM2_eq hK_vt_eq hK_M_eq hC_R_eq hC_fin_eq hVol_R
    hMain hM2_int bT1 bT3 bT4 bT5 bT6 bFθ bVt

end MainProof

end Papers.arxiv_2408_02893
