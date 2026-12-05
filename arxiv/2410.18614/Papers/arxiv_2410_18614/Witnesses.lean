module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Hou, Xicheng Zhang, "Heat kernel
   estimates for nonlocal kinetic operators", arXiv:2410.18614,
   https://arxiv.org/abs/2410.18614. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_18614/README.md.
-/

public import Papers.arxiv_2410_18614.Defs

import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Stable-Like Kernel Witnesses (Isotropic and Non-Symmetric 2D)

Concrete intended-domain witnesses satisfying `IsStableLikeKernel` for Haojie Hou and Xicheng
Zhang, *"Heat kernel estimates for nonlocal kinetic operators"* (`arXiv:2410.18614`), proved in
Lean with standard Lean axioms.

## Main declarations

* `isStableLikeKernel_const`: positive constant kernel $\kappa(w) = c > 0$ with
  $\kappa_0 = \kappa_1 = c$.
* `isStableLikeKernel_const_one`: canonical isotropic kernel $\kappa(w) \equiv 1$.
* `nonSymmKernel2D`, `isStableLikeKernel_nonSymmKernel2D`: smooth 2D polar kernel
  $\kappa(x) = 2 + \cos(3\theta)$ ($1 \le \kappa \le 3$, balanced on every circle via $120^\circ$
  rotation invariance).
* `exists_nonSymmKernel2D_asym`: explicit asymmetry witness
  $\kappa(-1, 0) = 1 \ne 3 = \kappa(1, 0)$.

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 1.1: standing assumption `(1.7)`, non-symmetric examples.
-/

public section
noncomputable section

open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2410_18614

open scoped Papers.arxiv_2410_18614

private lemma measurePreserving_sphere_of_linearIsometryEquiv {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving
      (fun θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        (⟨T θ.1, by simp⟩ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
      (sphereSurfaceMeasure d) (sphereSurfaceMeasure d) := by
  let e : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun θ ↦ ⟨T θ.1, by simp⟩
  have he_meas : Measurable e :=
    (T.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable
  refine ⟨he_meas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply he_meas hs, sphereSurfaceMeasure_def,
    Measure.toSphere_apply' _ (hs.preimage he_meas),
    Measure.toSphere_apply' _ hs]
  congr 1
  have hT_mp : MeasurePreserving T (volume : Measure (EuclideanSpace ℝ (Fin d))) volume :=
    T.measurePreserving
  have hcone_s : Ioo (0 : ℝ) 1 • (Subtype.val '' s) =
      Subtype.val '' (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)) ⁻¹'
        (s ×ˢ Iio ⟨1, mem_Ioi.2 one_pos⟩)) := by
    ext x; constructor
    · rintro ⟨t, ht, y, ⟨θ, hθ, rfl⟩, rfl⟩
      have hx0 : t • θ.1 ≠ 0 := smul_ne_zero ht.1.ne' (by
        intro h0
        have hθ := θ.2
        rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hθ
        norm_num at hθ)
      refine ⟨⟨t • θ.1, hx0⟩, ?_, rfl⟩
      have hnorm : ‖t • θ.1‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, show ‖θ.1‖ = 1 by simp, mul_one]
      have hdir : ‖t • θ.1‖⁻¹ • (t • θ.1) = θ.1 := by
        rw [hnorm, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]
      have hf : ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)) ⟨t • θ.1, hx0⟩).1) = θ := by
        ext1; simpa [homeomorphUnitSphereProd_apply_fst_coe] using hdir
      have hs_val : ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)) ⟨t • θ.1, hx0⟩).2 : ℝ)
          = t := by
        simpa [homeomorphUnitSphereProd_apply_snd_coe] using hnorm
      exact ⟨by simpa [hf] using hθ, show _ < (⟨1, _⟩ : Ioi (0 : ℝ)) from by
        change ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)) ⟨t • θ.1, hx0⟩).2 : ℝ) < 1
        rw [hs_val]; exact ht.2⟩
    · rintro ⟨⟨x, hx0⟩, hmem, rfl⟩
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have hx_lt : ‖x‖ < 1 := by
        have h2 : ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)) ⟨x, hx0⟩).2 : ℝ) < 1 :=
          hmem.2
        simpa [homeomorphUnitSphereProd_apply_snd_coe] using h2
      have hx_mem : (⟨‖x‖⁻¹ • x, by
          simp [norm_smul, inv_mul_cancel₀ hx_pos.ne']⟩ :
          sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∈ s := by
        have h1 : (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)) ⟨x, hx0⟩).1 ∈ s := hmem.1
        convert h1 using 1
        ext1
        simp [homeomorphUnitSphereProd_apply_fst_coe]
      refine ⟨‖x‖, ⟨hx_pos, hx_lt⟩, ‖x‖⁻¹ • x, ⟨_, hx_mem, rfl⟩, ?_⟩
      change ‖x‖ • (‖x‖⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
  have hpre : Ioo (0 : ℝ) 1 • (Subtype.val '' (e ⁻¹' s)) =
      T ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x; constructor
    · rintro ⟨t, ht, y, ⟨θ, hθ, rfl⟩, rfl⟩
      refine ⟨t, ht, T θ.1, ⟨e θ, hθ, rfl⟩, ?_⟩
      simp [map_smul]
    · rintro ⟨t, ht, y, ⟨θ, hθ, rfl⟩, hxy⟩
      have hxt : x = t • T.symm θ.1 := by
        simpa [map_smul] using congrArg T.symm hxy.symm
      refine ⟨t, ht, T.symm θ.1, ⟨⟨T.symm θ.1, by simp⟩, ?_, rfl⟩, hxt.symm⟩
      simpa [e] using hθ
  have hm_pre : MeasurableSet (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    rw [hcone_s]
    exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).measurableSet_image.2
      ((hs.prod measurableSet_Iio).preimage
        (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))).continuous.measurable)
  rw [hpre, hT_mp.measure_preimage hm_pre.nullMeasurableSet]

/-- Every positive constant kernel $\kappa(w) = c > 0$ satisfies `IsStableLikeKernel` with
$\kappa_0 = \kappa_1 = c$. -/
@[expose] def isStableLikeKernel_const {d : ℕ} (_hd : 1 ≤ d) {c : ℝ} (hc : 0 < c) :
    IsStableLikeKernel (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) where
  κ₀ := c
  κ₁ := c
  κ₀_pos := hc
  κ₀_le_κ₁ := le_rfl
  measurable_κ := measurable_const
  lower _ := le_rfl
  upper _ := le_rfl
  balance _ _ := by
    rw [integral_smul, smul_eq_zero]
    right
    have hmp := measurePreserving_sphere_of_linearIsometryEquiv
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d)))
    have hneg : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, (-θ.1) ∂sphereSurfaceMeasure d =
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, θ.1 ∂sphereSurfaceMeasure d := by
      let e : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
          sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
        fun θ ↦ ⟨(LinearIsometryEquiv.neg ℝ) θ.1, by simp⟩
      have hae : AEStronglyMeasurable
          (fun θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ θ.1)
          ((sphereSurfaceMeasure d).map e) := by
        rw [hmp.map_eq]
        exact continuous_subtype_val.measurable.aestronglyMeasurable
      calc ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, (-θ.1) ∂sphereSurfaceMeasure d
          = ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, (e θ).1 ∂sphereSurfaceMeasure d := by
              congr 1
        _ = ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, θ.1
              ∂((sphereSurfaceMeasure d).map e) :=
              (integral_map hmp.measurable.aemeasurable hae).symm
        _ = ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, θ.1 ∂sphereSurfaceMeasure d := by
              rw [hmp.map_eq]
    have hneg2 : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, (-θ.1) ∂sphereSurfaceMeasure d =
        -∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, θ.1 ∂sphereSurfaceMeasure d := by
      simpa using integral_neg (fun θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ θ.1)
    have hsum : (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, θ.1 ∂sphereSurfaceMeasure d) +
        (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, θ.1 ∂sphereSurfaceMeasure d) = 0 := by
      calc (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, θ.1 ∂sphereSurfaceMeasure d) +
              (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, θ.1 ∂sphereSurfaceMeasure d)
          = (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, θ.1 ∂sphereSurfaceMeasure d) +
              (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, (-θ.1) ∂sphereSurfaceMeasure d) := by
              rw [hneg]
        _ = (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, θ.1 ∂sphereSurfaceMeasure d) +
              -(∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, θ.1 ∂sphereSurfaceMeasure d) := by
              rw [hneg2]
        _ = 0 := add_neg_cancel _
    have h2 : (2 : ℝ) • ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, θ.1
        ∂sphereSurfaceMeasure d = 0 := by
      rw [two_smul, hsum]
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Canonical isotropic fractional Laplacian kernel $\kappa(w) \equiv 1$ satisfies
`IsStableLikeKernel` with $\kappa_0 = \kappa_1 = 1$. -/
@[expose] def isStableLikeKernel_const_one {d : ℕ} (hd : 1 ≤ d) :
    IsStableLikeKernel (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) :=
  isStableLikeKernel_const hd one_pos

/-- Non-symmetric smooth 2D kernel $\kappa(x) = 2 + \cos(3\theta)$ in polar angle ($d = 2$):
bounded between $1$ and $3$, balanced on every circle, and non-symmetric
($\kappa(-x) \ne \kappa(x)$). -/
@[expose] def nonSymmKernel2D : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun w ↦ if w = 0 then 2 else
    2 + (4 * (w 0 / ‖w‖) ^ 3 - 3 * (w 0 / ‖w‖))

/-- Rotation by $2\pi/3$ on $\mathbb{R}^2$ as a linear isometric equivalence. -/
private def rot120LIE : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let c : ℝ := -(1 / 2 : ℝ)
  let s : ℝ := Real.sqrt 3 / 2
  let M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun w := WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then c * w 0 - s * w 1 else s * w 0 + c * w 1)
      map_add' u v := by ext i; fin_cases i <;> simp <;> ring
      map_smul' a u := by ext i; fin_cases i <;> simp <;> ring }
  let Minv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun w := WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then c * w 0 + s * w 1 else -s * w 0 + c * w 1)
      map_add' u v := by ext i; fin_cases i <;> simp <;> ring
      map_smul' a u := by ext i; fin_cases i <;> simp <;> ring }
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]; ring_nf; rw [hsq3]; norm_num
  { toLinearEquiv :=
      { toFun := M
        invFun := Minv
        left_inv w := by
          ext i; fin_cases i
          · change c * (c * w 0 - s * w 1) + s * (s * w 0 + c * w 1) = w 0
            calc c * (c * w 0 - s * w 1) + s * (s * w 0 + c * w 1)
                = (c ^ 2 + s ^ 2) * w 0 := by ring
              _ = w 0 := by rw [hcs, one_mul]
          · change -s * (c * w 0 - s * w 1) + c * (s * w 0 + c * w 1) = w 1
            calc -s * (c * w 0 - s * w 1) + c * (s * w 0 + c * w 1)
                = (c ^ 2 + s ^ 2) * w 1 := by ring
              _ = w 1 := by rw [hcs, one_mul]
        right_inv w := by
          ext i; fin_cases i
          · change c * (c * w 0 + s * w 1) - s * (-s * w 0 + c * w 1) = w 0
            calc c * (c * w 0 + s * w 1) - s * (-s * w 0 + c * w 1)
                = (c ^ 2 + s ^ 2) * w 0 := by ring
              _ = w 0 := by rw [hcs, one_mul]
          · change s * (c * w 0 + s * w 1) + c * (-s * w 0 + c * w 1) = w 1
            calc s * (c * w 0 + s * w 1) + c * (-s * w 0 + c * w 1)
                = (c ^ 2 + s ^ 2) * w 1 := by ring
              _ = w 1 := by rw [hcs, one_mul]
        map_add' := M.map_add
        map_smul' := M.map_smul }
    norm_map' w := by
      have hsq : ‖M w‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [M, Real.norm_eq_abs, sq_abs, LinearMap.coe_mk, AddHom.coe_mk,
          PiLp.toLp_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
        change (c * w 0 - s * w 1) ^ 2 + (s * w 0 + c * w 1) ^ 2 = w 0 ^ 2 + w 1 ^ 2
        calc (c * w 0 - s * w 1) ^ 2 + (s * w 0 + c * w 1) ^ 2
            = (c ^ 2 + s ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by ring
          _ = w 0 ^ 2 + w 1 ^ 2 := by rw [hcs, one_mul]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq }

/-- Pointwise two-sided bounds $1 \le \kappa(w) \le 3$ for `nonSymmKernel2D` on $\mathbb{R}^2$. -/
lemma nonSymmKernel2D_bounds (w : EuclideanSpace ℝ (Fin 2)) :
    1 ≤ nonSymmKernel2D w ∧ nonSymmKernel2D w ≤ 3 := by
  dsimp [nonSymmKernel2D]
  split_ifs with hw
  · norm_num
  · have hle : |w 0 / ‖w‖| ≤ 1 := by
      rw [abs_div, abs_norm, div_le_one (norm_pos_iff.2 hw)]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 0
    set u := w 0 / ‖w‖
    obtain ⟨h1, h2⟩ := abs_le.1 hle
    have hlow : -1 ≤ 4 * u ^ 3 - 3 * u := by
      nlinarith [sq_nonneg (2 * u - 1), mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (2 * u - 1))]
    have hhigh : 4 * u ^ 3 - 3 * u ≤ 1 := by
      nlinarith [sq_nonneg (2 * u + 1), mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (2 * u + 1))]
    exact ⟨by linarith, by linarith⟩

/-- `nonSymmKernel2D` satisfies all standing assumptions of `IsStableLikeKernel` with
$\kappa_0 = 1$ and $\kappa_1 = 3$. -/
@[expose] def isStableLikeKernel_nonSymmKernel2D : IsStableLikeKernel nonSymmKernel2D where
  κ₀ := 1
  κ₁ := 3
  κ₀_pos := one_pos
  κ₀_le_κ₁ := by norm_num
  measurable_κ := by
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    refine measurable_const.add ?_
    have hq : Measurable fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 / ‖w‖ :=
      (PiLp.continuous_apply 2 _ 0).measurable.div continuous_norm.measurable
    exact (measurable_const.mul (hq.pow_const 3)).sub (measurable_const.mul hq)
  lower w := (nonSymmKernel2D_bounds w).1
  upper w := (nonSymmKernel2D_bounds w).2
  balance r _hr := by
    have hrot_inv : ∀ w : EuclideanSpace ℝ (Fin 2),
        nonSymmKernel2D (rot120LIE w) = nonSymmKernel2D w := by
      intro w
      by_cases hw : w = 0
      · simp [hw]
      · have hrw : rot120LIE w ≠ 0 := fun h ↦ hw (rot120LIE.injective (by simpa using h))
        have hnorm : ‖rot120LIE w‖ = ‖w‖ := rot120LIE.norm_map w
        have hw_sq : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]
        have hcoord : (rot120LIE w) 0 = -(1 / 2 : ℝ) * w 0 - (Real.sqrt 3 / 2) * w 1 := rfl
        have hcheb : 4 * ((rot120LIE w) 0 / ‖w‖) ^ 3 - 3 * ((rot120LIE w) 0 / ‖w‖) =
            4 * (w 0 / ‖w‖) ^ 3 - 3 * (w 0 / ‖w‖) := by
          have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
          have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have hpow3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
            rw [pow_succ, hs3, mul_comm]
          rw [hcoord]
          field_simp [hn]
          calc (-w 0 - Real.sqrt 3 * w 1) *
                  (4 * (-w 0 - Real.sqrt 3 * w 1) ^ 2 - 2 ^ 2 * ‖w‖ ^ 2 * 3)
              = 4 * (-w 0 - Real.sqrt 3 * w 1) ^ 3 -
                  12 * (-w 0 - Real.sqrt 3 * w 1) * ‖w‖ ^ 2 := by ring
            _ = -4 * w 0 ^ 3 - 12 * Real.sqrt 3 * w 0 ^ 2 * w 1 -
                  12 * Real.sqrt 3 ^ 2 * w 0 * w 1 ^ 2 - 4 * Real.sqrt 3 ^ 3 * w 1 ^ 3 +
                  12 * w 0 * ‖w‖ ^ 2 + 12 * Real.sqrt 3 * w 1 * ‖w‖ ^ 2 := by ring
            _ = -4 * w 0 ^ 3 - 12 * Real.sqrt 3 * w 0 ^ 2 * w 1 -
                  36 * w 0 * w 1 ^ 2 - 12 * Real.sqrt 3 * w 1 ^ 3 +
                  12 * w 0 * ‖w‖ ^ 2 + 12 * Real.sqrt 3 * w 1 * ‖w‖ ^ 2 := by
                  rw [hs3, hpow3]; ring
            _ = -4 * w 0 ^ 3 - 36 * w 0 * w 1 ^ 2 + 12 * w 0 * ‖w‖ ^ 2 := by
                  have hc1 : -12 * Real.sqrt 3 * w 0 ^ 2 * w 1 - 12 * Real.sqrt 3 * w 1 ^ 3 +
                      12 * Real.sqrt 3 * w 1 * ‖w‖ ^ 2 = 0 := by
                    rw [← hw_sq]; ring
                  linarith
            _ = 2 ^ 3 * w 0 * (4 * w 0 ^ 2 - ‖w‖ ^ 2 * 3) := by
                  rw [← hw_sq]; ring
        simp only [nonSymmKernel2D, ite_eq_right hrw, ite_eq_right hw, hnorm]
        linarith
    have hsum_id : ∀ w : EuclideanSpace ℝ (Fin 2),
        w + rot120LIE w + rot120LIE (rot120LIE w) = 0 := by
      intro w
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hc0 : ∀ u : EuclideanSpace ℝ (Fin 2),
          (rot120LIE u) 0 = -(1 / 2 : ℝ) * u 0 - (Real.sqrt 3 / 2) * u 1 := fun _ ↦ rfl
      have hc1 : ∀ u : EuclideanSpace ℝ (Fin 2),
          (rot120LIE u) 1 = (Real.sqrt 3 / 2) * u 0 + -(1 / 2 : ℝ) * u 1 := fun _ ↦ rfl
      ext i
      fin_cases i
      · change w 0 + (rot120LIE w) 0 + (rot120LIE (rot120LIE w)) 0 = 0
        rw [hc0 (rot120LIE w), hc0 w, hc1 w]
        ring_nf; rw [hs3]; ring
      · change w 1 + (rot120LIE w) 1 + (rot120LIE (rot120LIE w)) 1 = 0
        rw [hc1 (rot120LIE w), hc1 w, hc0 w]
        ring_nf; rw [hs3]; ring
    have hmp := measurePreserving_sphere_of_linearIsometryEquiv rot120LIE
    let f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2) :=
      fun θ ↦ nonSymmKernel2D (r • θ.1) • θ.1
    let I : EuclideanSpace ℝ (Fin 2) := ∫ θ, f θ ∂sphereSurfaceMeasure 2
    have hf_int : Integrable f (sphereSurfaceMeasure 2) := by
      refine (integrable_const (3 : ℝ)).mono' ?_ (ae_of_all _ fun θ ↦ ?_)
      · have hm : Measurable nonSymmKernel2D := by
          refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
          refine measurable_const.add ?_
          have hq : Measurable fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 / ‖w‖ :=
            (PiLp.continuous_apply 2 _ 0).measurable.div continuous_norm.measurable
          exact (measurable_const.mul (hq.pow_const 3)).sub (measurable_const.mul hq)
        have hm2 : Measurable fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            nonSymmKernel2D (r • θ.1) :=
          hm.comp ((measurable_id.const_smul r).comp measurable_subtype_coe)
        have hcomp : Measurable fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            nonSymmKernel2D (r • θ.1) • θ.1 :=
          hm2.smul measurable_subtype_coe
        exact hcomp.aestronglyMeasurable
      · dsimp [f]
        rw [norm_smul, Real.norm_eq_abs, show ‖θ.1‖ = 1 by simp, mul_one,
          abs_of_nonneg (by linarith [(nonSymmKernel2D_bounds (r • θ.1)).1])]
        exact (nonSymmKernel2D_bounds (r • θ.1)).2
    have hI_rot : rot120LIE I = I := by
      let e : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        fun θ ↦ ⟨rot120LIE θ.1, by simp⟩
      have hae : AEStronglyMeasurable f ((sphereSurfaceMeasure 2).map e) := by
        rw [hmp.map_eq]; exact hf_int.aestronglyMeasurable
      calc rot120LIE I
          = ∫ θ, rot120LIE (f θ) ∂sphereSurfaceMeasure 2 :=
            (rot120LIE.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
              hf_int).symm
        _ = ∫ θ, nonSymmKernel2D (r • (rot120LIE θ.1)) • (rot120LIE θ.1)
              ∂sphereSurfaceMeasure 2 := by
            refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
            dsimp [f]
            rw [map_smul, ← map_smul rot120LIE r θ.1, hrot_inv]
        _ = ∫ θ, f (e θ) ∂sphereSurfaceMeasure 2 := rfl
        _ = ∫ θ, f θ ∂((sphereSurfaceMeasure 2).map e) :=
            (integral_map hmp.measurable.aemeasurable hae).symm
        _ = I := by rw [hmp.map_eq]
    have hsum0 : I + rot120LIE I + rot120LIE (rot120LIE I) = 0 := hsum_id I
    have h3 : (3 : ℝ) • I = 0 := by
      calc (3 : ℝ) • I = I + I + I := by module
        _ = I + rot120LIE I + rot120LIE (rot120LIE I) := by rw [hI_rot, hI_rot]
        _ = 0 := hsum0
    exact (smul_eq_zero.1 h3).resolve_left (by norm_num)

/-- Explicit asymmetry witness for `nonSymmKernel2D` at $w = (1, 0)$:
$\kappa(1, 0) = 3 \ne 1 = \kappa(-1, 0)$. -/
theorem exists_nonSymmKernel2D_asym :
    ∃ w : EuclideanSpace ℝ (Fin 2), nonSymmKernel2D (-w) ≠ nonSymmKernel2D w := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_ne : e₀ ≠ 0 := by simp [e₀]
  have hneg_ne : -e₀ ≠ 0 := neg_ne_zero.mpr he₀_ne
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hneg_norm : ‖-e₀‖ = 1 := by rw [norm_neg, he₀_norm]
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have hneg_0 : (-e₀) 0 = -1 := by simp [e₀]
  refine ⟨e₀, ?_⟩
  rw [nonSymmKernel2D, ite_eq_right hneg_ne, nonSymmKernel2D, ite_eq_right he₀_ne, hneg_norm,
    he₀_norm, hneg_0, he₀_0]
  norm_num

end Papers.arxiv_2410_18614
