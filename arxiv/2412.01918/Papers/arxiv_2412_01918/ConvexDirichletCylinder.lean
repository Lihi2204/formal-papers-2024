module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph W. Jerome, "Linear Reduction and
   Homotopy Control for Steady Drift-Diffusion Systems in Narrow Convex Domains",
   arXiv:2412.01918 (v1), https://arxiv.org/abs/2412.01918. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01918.ConvexDirichletRegularity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Sobolev.W1p.CompactSupport

/-!
# Two-Dimensional Convex Dirichlet Poisson $H^2$ Regularity and Laplacian Isomorphism

This module completes the global $W^{2,2}(\Omega) \cap H^1_0(\Omega)$ regularity theory for
$-\Delta W = f \in L^2(\Omega)$ on nonempty bounded open convex domains $\Omega \subset
\mathbb{R}^N$ ($N \in \{2, 3\}$):

* `exists_convex_dirichlet_poisson_h2_two`: Grisvard global $H^2$ solvability and estimate in
  $N = 2$, proved by lifting $g = f + u$ to $g(y)\sin t$ on the bounded open convex cylinder
  $\Omega \times (0, \pi) \subset \mathbb{R}^3$, invoking
  `exists_convex_dirichlet_poisson_h2_three`, projecting back via the Fourier sine mode
  $w(y) = \frac{2}{\pi}\int_0^\pi \widetilde{W}(y, t)\sin t\,dt$ to solve
  $(-\Delta_2 + 1)w = f + u$ in $W^{2,2}(\Omega) \cap H^1_0(\Omega)$, and subtracting the weak
  Poisson solution $-\Delta_2 u = f$.
* `exists_convex_dirichlet_poisson_h2`: unified $N = 2 \lor N = 3$ $H^2$ solvability and bound.
* `convexDirichletLaplacianCLE`: the continuous linear isomorphism
  $-\Delta : W^{2,2}(\Omega) \cap H^1_0(\Omega) \simeqL[ℝ] L^2(\Omega)$ with explicit inverse
  norm bound.

All declarations are proved unconditionally under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Real TopologicalSpace

namespace Papers.arxiv_2412_01918

section CylinderGeometry

/-- Embed `(y, t) ∈ ℝ^2 × ℝ` into `ℝ^3` via `(y₀, y₁, t)`. -/
def cylPoint (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![y 0, y 1, t]

/-- Project `x ∈ ℝ^3` onto its first two coordinates `(x₀, x₁) ∈ ℝ^2`. -/
def cylProj (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, x 1]

/-- Left-inverse identity `cylProj (cylPoint y t) = y`. -/
lemma cylProj_cylPoint (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    cylProj (cylPoint y t) = y := by
  ext i
  fin_cases i <;> rfl

/-- Right-inverse reconstruction identity `cylPoint (cylProj x) (x 2) = x`. -/
lemma cylPoint_cylProj (x : EuclideanSpace ℝ (Fin 3)) :
    cylPoint (cylProj x) (x 2) = x := by
  ext i
  fin_cases i <;> rfl

/-- Continuous linear map realizing the two-dimensional projection `cylProj`. -/
def cylProjCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := cylProj
      map_add' := fun x₁ x₂ ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [cylProj]
      map_smul' := fun c x ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [cylProj] }
    1
    fun x ↦ by
      change ‖cylProj x‖ ≤ 1 * ‖x‖
      rw [one_mul]
      have hsq : ‖cylProj x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_three]
        dsimp only [cylProj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith [sq_nonneg (x 2)]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Continuous linear map realizing `(y, t) ↦ cylPoint y t`. -/
def cylPointCLM : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ cylPoint p.1 p.2
      map_add' := fun p₁ p₂ ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [cylPoint]
      map_smul' := fun c p ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [cylPoint] }
    (Real.sqrt 2)
    fun p ↦ by
      change ‖cylPoint p.1 p.2‖ ≤ Real.sqrt 2 * ‖p‖
      have hsq : ‖cylPoint p.1 p.2‖ ^ 2 ≤ (Real.sqrt 2 * ‖p‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
          mul_pow, Real.sq_sqrt (by norm_num)]
        have h1 : ‖p.1‖ ^ 2 = ‖p.1 0‖ ^ 2 + ‖p.1 1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have h1_le : ‖p.1‖ ^ 2 ≤ ‖p‖ ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_fst_le p)
        have h2_le : ‖p.2‖ ^ 2 ≤ ‖p‖ ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_snd_le p)
        have hval2 : ![p.1 0, p.1 1, p.2] 2 = p.2 := rfl
        dsimp only [cylPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hval2]
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- Linear isometry equivalence between `WithLp 2 (ℝ^2 × ℝ)` and `ℝ^3`. -/
def cylLIE : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { toFun := fun p ↦ cylPoint p.ofLp.1 p.ofLp.2
    invFun := fun x ↦ WithLp.toLp 2 (cylProj x, x 2)
    left_inv := fun p ↦ by
      apply WithLp.ofLp_injective
      exact Prod.ext (cylProj_cylPoint p.ofLp.1 p.ofLp.2) rfl
    right_inv := fun x ↦ cylPoint_cylProj x
    map_add' := fun p₁ p₂ ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [cylPoint]
    map_smul' := fun c p ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [cylPoint]
    norm_map' := fun p ↦ by
      change ‖cylPoint p.ofLp.1 p.ofLp.2‖ = ‖p‖
      have hsq : ‖cylPoint p.ofLp.1 p.ofLp.2‖ ^ 2 = ‖p‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three, Fin.sum_univ_two]
        have hval2 : ![p.ofLp.1 0, p.ofLp.1 1, p.ofLp.2] 2 = p.ofLp.2 := rfl
        dsimp only [cylPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hval2]
        rfl
      nlinarith [norm_nonneg (cylPoint p.ofLp.1 p.ofLp.2), norm_nonneg p] }

private lemma measurePreserving_cylPoint :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ cylPoint p.1 p.2)
      (volume.prod volume) volume := by
  have h1 : MeasurePreserving (WithLp.toLp 2 : EuclideanSpace ℝ (Fin 2) × ℝ →
      WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) (volume.prod volume) volume :=
    WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin 2)) ℝ
  have h2 : MeasurePreserving cylLIE volume volume :=
    cylLIE.measurePreserving
  exact h2.comp h1

/-- Open cylinder `Omega × (0, π) ⊂ ℝ^3` over `Omega ⊂ ℝ^2`. -/
def cylOpens (Omega : Opens (EuclideanSpace ℝ (Fin 2))) :
    Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨{ x : EuclideanSpace ℝ (Fin 3) |
      cylProj x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))) ∧ x 2 ∈ Ioo (0 : ℝ) Real.pi },
    (Omega.isOpen.preimage cylProjCLM.continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous)⟩

/-- Membership characterization for `cylOpens Omega`. -/
lemma mem_cylOpens_iff {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))) ↔
      cylProj x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))) ∧ x 2 ∈ Ioo (0 : ℝ) Real.pi :=
  Iff.rfl

/-- Inclusion of `cylPoint y t` in `cylOpens Omega` for `y ∈ Omega` and `t ∈ (0, π)`. -/
lemma cylPoint_mem_cylOpens {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {y : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hy : y ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2)))) (ht : t ∈ Ioo (0 : ℝ) Real.pi) :
    cylPoint y t ∈ (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨?_, ht⟩
  rw [cylProj_cylPoint]
  exact hy

/-- Nonemptiness of the lifted cylinder `cylOpens Omega`. -/
lemma cylOpens_nonempty {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) :
    (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))).Nonempty := by
  obtain ⟨y₀, hy₀⟩ := hne
  exact ⟨cylPoint y₀ (Real.pi / 2),
    cylPoint_mem_cylOpens hy₀ ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩⟩

/-- Boundedness of the lifted cylinder `cylOpens Omega`. -/
lemma cylOpens_isBounded {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :
    Bornology.IsBounded (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨y₀, _hy₀⟩ := hne
  obtain ⟨R, _hR, hsub⟩ := hbdd.subset_ball_lt 0 y₀
  refine isBounded_iff_forall_norm_le.2 ⟨‖y₀‖ + R + Real.pi, fun x hx ↦ ?_⟩
  have hy : cylProj x ∈ Metric.ball y₀ R := hsub hx.1
  have hy_norm : ‖cylProj x‖ ≤ ‖y₀‖ + R := by
    have := norm_sub_norm_le (cylProj x) y₀
    have hd : ‖cylProj x - y₀‖ < R := Metric.mem_ball.1 hy
    linarith
  have hsq : ‖x‖ ^ 2 ≤ (‖y₀‖ + R + Real.pi) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hxy : ‖cylProj x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      rfl
    have hx2 : ‖x 2‖ ≤ Real.pi := by
      rw [Real.norm_eq_abs, abs_of_pos hx.2.1]
      exact hx.2.2.le
    have hy_sq : ‖cylProj x‖ ^ 2 ≤ (‖y₀‖ + R) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hy_norm
    have hx2_sq : ‖x 2‖ ^ 2 ≤ Real.pi ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) Real.pi_pos.le).2 hx2
    nlinarith [norm_nonneg (cylProj x), Real.pi_pos, norm_nonneg y₀]
  nlinarith [norm_nonneg x, Real.pi_pos, norm_nonneg y₀]

/-- Convexity of the lifted cylinder `cylOpens Omega`. -/
lemma cylOpens_convex {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :
    Convex ℝ (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  refine ⟨?_, (convex_Ioo (0 : ℝ) Real.pi) hx₁.2 hx₂.2 ha hb hab⟩
  have hproj : cylProj (a • x₁ + b • x₂) = a • cylProj x₁ + b • cylProj x₂ :=
    PiLp.ext fun i ↦ by fin_cases i <;> simp [cylProj]
  rw [hproj]
  exact hconv hx₁.1 hx₂.1 ha hb hab

end CylinderGeometry

section TwoDimensionalRegularity

/-- Normalization integral `∫_0^π sin^2 t dt = π / 2`. -/
lemma integral_sin_sq_Ioo :
    ∫ t in Ioo (0 : ℝ) Real.pi, Real.sin t * Real.sin t = Real.pi / 2 := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun s : ℝ ↦ s / 2 - Real.sin (2 * s) / 4) (Real.sin t * Real.sin t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t :=
      (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s) / 4)
        (Real.cos (2 * t) * 2 / 4) t := by
      have hc := (Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
      simpa [mul_comm] using hc.div_const 4
    refine (h1.sub h2).congr_deriv ?_
    have hcos : Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 := Real.cos_two_mul t
    have hpyth : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
    linarith [show Real.sin t * Real.sin t = Real.sin t ^ 2 by ring]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_sin.mul Real.continuous_sin).intervalIntegrable _ _)]
  simp only [zero_div, mul_zero, Real.sin_zero, sub_self, sub_zero]
  have h2pi : Real.sin (2 * Real.pi) = 0 := by
    simp [two_mul]
  rw [h2pi]
  ring

private lemma exists_weak_dirichlet_poisson_two_of_cle
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (D_cle : TauCeti.W1p0 volume Omega 2 ≃L[ℝ] StrongDual ℝ (TauCeti.W1p0 volume Omega 2))
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hD_apply : ∀ u v : TauCeti.W1p0 volume Omega 2, D_cle u v =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ)
    (hD_coer : ∀ u : TauCeti.W1p0 volume Omega 2, c₀ * ‖u‖ ^ 2 ≤ D_cle u u)
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (Tf : StrongDual ℝ (TauCeti.W1p0 volume Omega 2))
    (hTf_apply : ∀ v : TauCeti.W1p0 volume Omega 2, Tf v =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x)
    (hTf_norm : ‖Tf‖ ≤ ‖f‖) :
    ∃ u : TauCeti.W1p0 volume Omega 2,
      (∀ v : TauCeti.W1p0 volume Omega 2,
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) x,
            TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x) ∧
      ‖(u : TauCeti.W1p volume Omega 2)‖ ≤ c₀⁻¹ * ‖f‖ := by
  refine ⟨D_cle.symm Tf, fun v ↦ ?_, ?_⟩
  · have hD : D_cle (D_cle.symm Tf) v = Tf v :=
      congrArg (fun g : StrongDual ℝ (TauCeti.W1p0 volume Omega 2) ↦ g v)
        (D_cle.apply_symm_apply Tf)
    exact (hD_apply _ v).symm.trans (hD.trans (hTf_apply v))
  · have hcoer := hD_coer (D_cle.symm Tf)
    have hD : D_cle (D_cle.symm Tf) (D_cle.symm Tf) = Tf (D_cle.symm Tf) :=
      congrArg (fun g : StrongDual ℝ (TauCeti.W1p0 volume Omega 2) ↦ g (D_cle.symm Tf))
        (D_cle.apply_symm_apply Tf)
    have hsq : c₀ * ‖D_cle.symm Tf‖ ^ 2 ≤ ‖f‖ * ‖D_cle.symm Tf‖ := by
      calc c₀ * ‖D_cle.symm Tf‖ ^ 2
          ≤ D_cle (D_cle.symm Tf) (D_cle.symm Tf) := hcoer
        _ = Tf (D_cle.symm Tf) := hD
        _ ≤ |Tf (D_cle.symm Tf)| := le_abs_self _
        _ = ‖Tf (D_cle.symm Tf)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖Tf‖ * ‖D_cle.symm Tf‖ := Tf.le_opNorm _
        _ ≤ ‖f‖ * ‖D_cle.symm Tf‖ := mul_le_mul_of_nonneg_right hTf_norm (norm_nonneg _)
    by_cases hu0 : ‖((D_cle.symm Tf : TauCeti.W1p0 volume Omega 2) :
        TauCeti.W1p volume Omega 2)‖ = 0
    · rw [hu0]
      exact mul_nonneg (inv_nonneg.2 hc₀.le) (norm_nonneg f)
    · have hupos : 0 < ‖((D_cle.symm Tf : TauCeti.W1p0 volume Omega 2) :
          TauCeti.W1p volume Omega 2)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
      have hsq' : c₀ * ‖((D_cle.symm Tf : TauCeti.W1p0 volume Omega 2) :
          TauCeti.W1p volume Omega 2)‖ ^ 2 ≤
          ‖f‖ * ‖((D_cle.symm Tf : TauCeti.W1p0 volume Omega 2) :
            TauCeti.W1p volume Omega 2)‖ := hsq
      have h1 : c₀ * ‖((D_cle.symm Tf : TauCeti.W1p0 volume Omega 2) :
          TauCeti.W1p volume Omega 2)‖ ≤ ‖f‖ :=
        le_of_mul_le_mul_right (by linarith [show (c₀ * ‖((D_cle.symm Tf :
          TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2)‖) *
          ‖((D_cle.symm Tf : TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2)‖ =
          c₀ * ‖((D_cle.symm Tf : TauCeti.W1p0 volume Omega 2) :
            TauCeti.W1p volume Omega 2)‖ ^ 2 by ring]) hupos
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hc₀.le)
      rwa [inv_mul_cancel_left₀ hc₀.ne'] at h2

/-- Weak Dirichlet Poisson solvability in `H^1_0(Omega)` on nonempty bounded open `Omega ⊂ ℝ^2`.
-/
lemma exists_weak_dirichlet_poisson_two
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))),
        ∃ u : TauCeti.W1p0 volume Omega 2,
          (∀ v : TauCeti.W1p0 volume Omega 2,
            ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
              ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) x,
                TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) x⟫_ℝ =
            ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
              f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x) ∧
          ‖(u : TauCeti.W1p volume Omega 2)‖ ≤ c₀⁻¹ * ‖f‖ := by
  obtain ⟨x₀, _hx₀⟩ := hne
  obtain ⟨R, _hR, hsub⟩ := hbdd.subset_ball_lt 0 x₀
  have hΩ_slab : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      x (0 : Fin 2) ∈ Icc (x₀ 0 - R) (x₀ 0 + R) := by
    intro x hx
    rw [← Real.closedBall_eq_Icc, Metric.mem_closedBall]
    exact (PiLp.dist_apply_le x x₀ 0).trans (Metric.mem_ball.1 (hsub hx)).le
  let c₀ : ℝ := (1 + max (x₀ 0 + R - (x₀ 0 - R)) 0 ^ 2)⁻¹
  have hc₀ : 0 < c₀ := by positivity
  refine ⟨c₀, hc₀, fun f ↦ ?_⟩
  let Tf : StrongDual ℝ (TauCeti.W1p0 volume Omega 2) :=
    (innerSL ℝ f).comp (TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2))
  refine exists_weak_dirichlet_poisson_two_of_cle
    (TauCeti.W1p0.dirichletLaplacianCLE (Omega := Omega) hΩ_slab) hc₀
    (TauCeti.W1p0.dirichletLaplacianCLE_apply hΩ_slab)
    (fun u ↦ TauCeti.W1p0.mul_norm_sq_le_dirichletLaplacianCLE_self
      (Omega := Omega) hΩ_slab u)
    f Tf
    (fun v ↦ by
      dsimp only [Tf, ContinuousLinearMap.comp_apply]
      rw [TauCeti.W1p0.valueL_apply, innerSL_apply_apply, L2.inner_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _))
    ?_
  calc ‖(innerSL ℝ f).comp (TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2))‖
      ≤ ‖innerSL ℝ f‖ *
          ‖TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖f‖ * 1 := by
        gcongr
        · rw [innerSL_apply_norm]
        · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
            simpa [TauCeti.W1p0.valueL_apply] using
              TauCeti.W1p.norm_value_le (w : TauCeti.W1p volume Omega 2)
    _ = ‖f‖ := mul_one _

/-- Isometric embedding `v ↦ (v₀, v₁, 0)` from `ℝ^2` into `ℝ^3`. -/
def cylPointFstCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ cylPoint v 0
      map_add' := fun v₁ v₂ ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [cylPoint]
      map_smul' := fun c v ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [cylPoint] }
    1
    fun v ↦ by
      change ‖cylPoint v 0‖ ≤ 1 * ‖v‖
      rw [one_mul]
      have hsq : ‖cylPoint v 0‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
          Fin.sum_univ_two]
        have hval2 : ![v 0, v 1, (0 : ℝ)] 2 = 0 := rfl
        dsimp only [cylPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hval2]
        simp
      nlinarith [norm_nonneg (cylPoint v 0), norm_nonneg v]

private def restrictHessianCLM :
    (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ cylProjCLM.comp (T.comp cylPointFstCLM)
      map_add' := fun T₁ T₂ ↦ ContinuousLinearMap.ext fun v ↦ by simp
      map_smul' := fun c T ↦ ContinuousLinearMap.ext fun v ↦ by simp }
    1
    fun T ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_
      calc ‖cylProjCLM (T (cylPointFstCLM v))‖
          ≤ ‖cylProjCLM‖ * ‖T (cylPointFstCLM v)‖ := cylProjCLM.le_opNorm _
        _ ≤ 1 * (‖T‖ * ‖cylPointFstCLM v‖) :=
            mul_le_mul (LinearMap.mkContinuous_norm_le _ zero_le_one _)
              (T.le_opNorm _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖T‖ * (1 * ‖v‖)) := by
            gcongr
            exact (cylPointFstCLM.le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _)
                (norm_nonneg v))
        _ = ‖T‖ * ‖v‖ := by ring

/-- Measure-preserving identification between `Omega × (0, π)` and `cylOpens Omega`. -/
lemma measurePreserving_cylOpens {Omega : Opens (EuclideanSpace ℝ (Fin 2))} :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ cylPoint p.1 p.2)
      ((volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))).prod
        (volume.restrict (Ioo (0 : ℝ) Real.pi)))
      (volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))) := by
  let e : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)).trans cylLIE.toMeasurableEquiv
  have he : (e : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)) =
      fun p ↦ cylPoint p.1 p.2 := rfl
  have hmp : MeasurePreserving e (volume.prod volume) volume := measurePreserving_cylPoint
  have hpre : e ⁻¹' (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))) =
      (Omega : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ Ioo (0 : ℝ) Real.pi := by
    ext ⟨y, t⟩
    rw [mem_preimage, he]
    change cylProj (cylPoint y t) ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))) ∧
        (cylPoint y t) 2 ∈ Ioo (0 : ℝ) Real.pi ↔
      y ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))) ∧ t ∈ Ioo (0 : ℝ) Real.pi
    rw [cylProj_cylPoint]
    rfl
  have hres := hmp.restrict_preimage
    (s := (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))))
    (cylOpens Omega).isOpen.measurableSet
  rw [hpre, ← Measure.prod_restrict] at hres
  simpa only [he] using hres

/-- Lifted $L^2(\Omega \times (0, \pi))$ function `g(cylProj x) sin(x_2)` with norm bound. -/
lemma exists_liftSinLp {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (g : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃ gLift : Lp ℝ 2 (volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))),
      (gLift : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
        volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))]
        (fun x ↦ g (cylProj x) * Real.sin (x 2)) ∧
      ‖gLift‖ ≤ Real.sqrt Real.pi * ‖g‖ := by
  have hmp := measurePreserving_cylOpens (Omega := Omega)
  let μ₂ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  let μ₁ := volume.restrict (Ioo (0 : ℝ) Real.pi)
  let μ₃ := volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))
  have hmeas_g : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ g (cylProj x)) μ₃ :=
    (Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
      (QuasiMeasurePreserving.mk (cylProjCLM.measurable.aemeasurable : AEMeasurable cylProj μ₃)
        (Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
          change (Measure.map cylProjCLM μ₃) s = 0
          rw [Measure.map_apply cylProjCLM.measurable hs]
          have hm_pre : MeasurableSet (cylProjCLM ⁻¹' s) := hs.preimage cylProjCLM.measurable
          rw [← hmp.measure_preimage hm_pre.nullMeasurableSet]
          have hpre : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ cylPoint p.1 p.2) ⁻¹'
              (cylProjCLM ⁻¹' s) = s ×ˢ univ := by
            ext ⟨y, t⟩
            simp [cylProjCLM, cylProj_cylPoint]
          rw [hpre, Measure.prod_prod, h0, zero_mul]))
  have hmeas_fn : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ g (cylProj x) * Real.sin (x 2)) μ₃ :=
    hmeas_g.mul
      (Real.continuous_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous).aestronglyMeasurable
  have hlint : ∫⁻ x, ‖g (cylProj x) * Real.sin (x 2)‖ₑ ^ (2 : ℝ) ∂μ₃ ≤
      (ENNReal.ofReal (Real.sqrt Real.pi * ‖g‖)) ^ (2 : ℝ) := by
    let homeo := (WithLp.homeomorphProd 2 (EuclideanSpace ℝ (Fin 2)) ℝ).symm.trans
      cylLIE.toHomeomorph
    have hcomp := hmp.lintegral_comp_emb
      (f := fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖g (cylProj x) * Real.sin (x 2)‖ₑ ^ (2 : ℝ))
      ⟨homeo.injective, homeo.measurableEmbedding.measurable,
        fun _ hs ↦ homeo.measurableEmbedding.measurableSet_image.2 hs⟩
    rw [← hcomp]
    have hpt : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ,
        ‖g (cylProj (cylPoint p.1 p.2)) * Real.sin (cylPoint p.1 p.2 2)‖ₑ ^ (2 : ℝ) ≤
          ‖g p.1‖ₑ ^ (2 : ℝ) * 1 := by
      intro ⟨y, t⟩
      rw [cylProj_cylPoint, mul_one, eNorm_mul]
      have hsin : ‖Real.sin t‖ₑ ≤ 1 := by
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_one.2 (Real.abs_sin_le_one t)
      calc (‖g y‖ₑ * ‖Real.sin t‖ₑ) ^ (2 : ℝ)
          = ‖g y‖ₑ ^ (2 : ℝ) * ‖Real.sin t‖ₑ ^ (2 : ℝ) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        _ ≤ ‖g y‖ₑ ^ (2 : ℝ) * (1 : ℝ≥0∞) ^ (2 : ℝ) := by gcongr
        _ = ‖g y‖ₑ ^ (2 : ℝ) := by simp
    calc ∫⁻ p, ‖g (cylProj (cylPoint p.1 p.2)) * Real.sin (cylPoint p.1 p.2 2)‖ₑ ^ (2 : ℝ)
          ∂(μ₂.prod μ₁)
        ≤ ∫⁻ p : EuclideanSpace ℝ (Fin 2) × ℝ, ‖g p.1‖ₑ ^ (2 : ℝ) * 1 ∂(μ₂.prod μ₁) :=
          lintegral_mono hpt
      _ = (∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μ₂) * (∫⁻ _t : ℝ, 1 ∂μ₁) := by
          rw [MeasureTheory.lintegral_prod _ (by fun_prop)]
          simp [lintegral_mul_const']
      _ = (∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μ₂) * ENNReal.ofReal Real.pi := by
          simp [μ₁, Real.volume_Ioo]
      _ ≤ (ENNReal.ofReal (Real.sqrt Real.pi * ‖g‖)) ^ (2 : ℝ) := by
          have hg2 : ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μ₂ = ENNReal.ofReal (‖g‖ ^ 2) := by
            have hn : ‖g‖ = ((∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μ₂) ^ ((1 : ℝ) / 2)).toReal := by
              have hn0 := Lp.norm_def g
              rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
                (Lp.aestronglyMeasurable g)] at hn0
              simpa [μ₂] using hn0
            have hlt : eLpNorm g 2 μ₂ < ⊤ := Lp.eLpNorm_lt_top g
            have hfin : (∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μ₂) ≠ ⊤ := by
              rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
                (Lp.aestronglyMeasurable g)] at hlt
              exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 hlt |>.ne
            have h1 : (∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μ₂) =
                ((∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μ₂) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) := by
              rw [← ENNReal.rpow_mul]
              norm_num
            have h2 : ENNReal.ofReal (((∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μ₂) ^ ((1 : ℝ) / 2)).toReal) =
                (∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μ₂) ^ ((1 : ℝ) / 2) :=
              ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)
            rw [h1, ← h2, ← hn, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg g)]
          rw [hg2, ← ENNReal.ofReal_mul (sq_nonneg _), ENNReal.rpow_two,
            ← ENNReal.ofReal_pow (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
          ring_nf
          exact le_rfl
  have hmem : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ g (cylProj x) * Real.sin (x 2)) 2 μ₃ := by
    change eLpNorm (fun x : EuclideanSpace ℝ (Fin 3) ↦ g (cylProj x) * Real.sin (x 2)) 2 μ₃ < ⊤
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas_fn]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (hlint.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)).ne
  refine ⟨hmem.toLp _, MemLp.coeFn_toLp hmem, ?_⟩
  rw [Lp.norm_toLp,
    MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas_fn]
  have hle : ((∫⁻ x, ‖g (cylProj x) * Real.sin (x 2)‖ₑ ^ (2 : ℝ) ∂μ₃) ^ ((1 : ℝ) / 2)) ≤
      ENNReal.ofReal (Real.sqrt Real.pi * ‖g‖) := by
    calc ((∫⁻ x, ‖g (cylProj x) * Real.sin (x 2)‖ₑ ^ (2 : ℝ) ∂μ₃) ^ ((1 : ℝ) / 2))
        ≤ (((ENNReal.ofReal (Real.sqrt Real.pi * ‖g‖)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) :=
          ENNReal.rpow_le_rpow hlint (by norm_num)
      _ = ENNReal.ofReal (Real.sqrt Real.pi * ‖g‖) := by
          rw [← ENNReal.rpow_mul]
          norm_num
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Smooth compactly supported cutoff approximations of `sin` on `(0, π)`. -/
lemma exists_smooth_sin_cutoff_seq :
    ∃ (c : ℝ) (η : ℕ → ℝ → ℝ), 0 ≤ c ∧
      (∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (η k)) ∧
      (∀ k : ℕ, HasCompactSupport (η k)) ∧
      (∀ k : ℕ, tsupport (η k) ⊆ Ioo (0 : ℝ) Real.pi) ∧
      (∀ k : ℕ, ∀ t : ℝ, |η k t| ≤ 1) ∧
      (∀ k : ℕ, ∀ t : ℝ, |deriv (η k) t| ≤ 2 * c + 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) Real.pi, Tendsto (fun k ↦ η k t) atTop (nhds (Real.sin t))) ∧
      (∀ t ∈ Ioo (0 : ℝ) Real.pi, Tendsto (fun k ↦ deriv (η k) t) atTop (nhds (Real.cos t))) := by
  obtain ⟨c, hc0, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := ℝ)
  let ε : ℕ → ℝ := fun k ↦ Real.pi / ((k : ℝ) + 4)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by
    dsimp only [ε]
    positivity [Real.pi_pos]
  have hε_lt : ∀ k : ℕ, ε k < Real.pi / 2 := fun k ↦ by
    dsimp only [ε]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hcut_k : ∀ k : ℕ, ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ range χ ⊆ Icc 0 1 ∧
      EqOn χ 1 (Metric.closedBall (Real.pi / 2) (Real.pi / 2 - ε k)) ∧
      tsupport χ ⊆ Metric.closedBall (Real.pi / 2) (Real.pi / 2 - ε k / 2) ∧
      ∀ t : ℝ, ‖gradient χ t‖ ≤ c / (ε k / 2) := fun k ↦ by
    have hr : 0 ≤ Real.pi / 2 - ε k := sub_nonneg.2 (hε_lt k).le
    have hrR : Real.pi / 2 - ε k < Real.pi / 2 - ε k / 2 := by linarith [hε_pos k]
    obtain ⟨χ, h1, h2, h3, h4, h5, _⟩ := hcut (Real.pi / 2) hr hrR
    have hdiff : (Real.pi / 2 - ε k / 2) - (Real.pi / 2 - ε k) = ε k / 2 := by ring
    rw [hdiff] at h5
    exact ⟨χ, h1, h2, h3, h4, h5⟩
  choose χ hχ_cd hχ_rng hχ_one hχ_ts hχ_grad using hcut_k
  refine ⟨c, fun k t ↦ χ k t * Real.sin t, hc0,
    fun k ↦ (hχ_cd k).mul Real.contDiff_sin,
    fun k ↦ ?_,
    fun k ↦ ?_,
    fun k t ↦ ?_,
    fun k t ↦ ?_,
    fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩
  · have hcomp : IsCompact (Metric.closedBall (Real.pi / 2) (Real.pi / 2 - ε k / 2)) :=
      isCompact_closedBall _ _
    have hsub : Function.support (fun t ↦ χ k t * Real.sin t) ⊆
        Metric.closedBall (Real.pi / 2) (Real.pi / 2 - ε k / 2) := fun t ht ↦ by
      have hχt : χ k t ≠ 0 := left_ne_zero_of_mul ht
      exact hχ_ts k (subset_tsupport _ hχt)
    exact HasCompactSupport.of_support_subset_isCompact hcomp hsub
  · refine (tsupport_mul_subset_left (f := χ k) (g := Real.sin)).trans ((hχ_ts k).trans ?_)
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    refine ⟨?_, ?_⟩ <;> linarith [hε_pos k]
  · have hmem : χ k t ∈ Icc (0 : ℝ) 1 := hχ_rng k ⟨t, rfl⟩
    rw [abs_mul, abs_of_nonneg hmem.1]
    calc χ k t * |Real.sin t|
        ≤ 1 * 1 := mul_le_mul hmem.2 (Real.abs_sin_le_one t) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · have hd : HasDerivAt (fun s ↦ χ k s * Real.sin s)
        (deriv (χ k) t * Real.sin t + χ k t * Real.cos t) t :=
      (((hχ_cd k).differentiable (by simp) t).hasDerivAt).mul (Real.hasDerivAt_sin t)
    rw [hd.deriv]
    have hgrad_norm : |deriv (χ k) t| ≤ c / (ε k / 2) := by
      have hg := hχ_grad k t
      simpa [Real.norm_eq_abs, gradient_eq_deriv] using hg
    have hmem : χ k t ∈ Icc (0 : ℝ) 1 := hχ_rng k ⟨t, rfl⟩
    by_cases hzero : deriv (χ k) t = 0
    · rw [hzero, zero_mul, zero_add, abs_mul, abs_of_nonneg hmem.1]
      calc χ k t * |Real.cos t|
          ≤ 1 * 1 := mul_le_mul hmem.2 (Real.abs_cos_le_one t) (abs_nonneg _) zero_le_one
        _ ≤ 2 * c + 1 := by linarith
    · have hsupp_d : t ∈ tsupport (χ k) := by
        by_contra hnot
        have hev : χ k =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
        exact hzero (hev.deriv_eq.trans (congrFun deriv_zero t))
      have hnot_int : t ∉ interior (Metric.closedBall (Real.pi / 2) (Real.pi / 2 - ε k)) := by
        intro hint
        have hev : χ k =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
          Filter.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 hint) fun s hs ↦ hχ_one k hs
        exact hzero (hev.deriv_eq.trans (deriv_const t 1))
      have hts_b : t ∈ Metric.closedBall (Real.pi / 2) (Real.pi / 2 - ε k / 2) := hχ_ts k hsupp_d
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hts_b
      rw [interior_closedBall _ (by linarith [hε_pos k, hε_lt k]),
        Metric.mem_ball, Real.dist_eq, not_lt, le_abs] at hnot_int
      have hsin_abs : ∀ s : ℝ, |Real.sin s| ≤ |s| := fun s ↦ by
        have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := Real.sin) (f' := Real.cos)
          (fun x _ ↦ (Real.hasDerivAt_sin x).hasDerivWithinAt)
          (fun x _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one x)
          (mem_univ (0 : ℝ)) (mem_univ s)
        simpa [Real.norm_eq_abs] using h
      have hsin_le : |Real.sin t| ≤ ε k := by
        rcases hnot_int with hge | hle
        · have ht_hi : Real.pi - ε k ≤ t := by linarith
          have ht_le_pi : t ≤ Real.pi := by linarith [hε_pos k]
          have hsin_eq : Real.sin t = Real.sin (Real.pi - t) := (Real.sin_pi_sub t).symm
          rw [hsin_eq]
          exact (hsin_abs (Real.pi - t)).trans (by rw [abs_of_nonneg (by linarith)]; linarith)
        · have ht_lo : t ≤ ε k := by linarith
          have ht_ge_0 : 0 ≤ t := by linarith [hε_pos k]
          exact (hsin_abs t).trans (by rw [abs_of_nonneg ht_ge_0]; linarith)
      have hterm1 : |deriv (χ k) t * Real.sin t| ≤ 2 * c := by
        rw [abs_mul]
        calc |deriv (χ k) t| * |Real.sin t|
            ≤ (c / (ε k / 2)) * ε k :=
              mul_le_mul hgrad_norm hsin_le (abs_nonneg _) (by positivity)
          _ = 2 * c := by
              have hεne : ε k ≠ 0 := (hε_pos k).ne'
              field_simp
      have hterm2 : |χ k t * Real.cos t| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hmem.1]
        exact (mul_le_mul hmem.2 (Real.abs_cos_le_one t) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 1)
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  · have hev : ∀ᶠ k in atTop, χ k t * Real.sin t = Real.sin t := by
      have hlim_ε : Tendsto ε atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hmin : 0 < min t (Real.pi - t) := lt_min ht.1 (sub_pos.2 ht.2)
      filter_upwards [Metric.tendsto_nhds.1 hlim_ε (min t (Real.pi - t)) hmin] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos k)] at hk
      have hlt := lt_min_iff.1 hk
      have hball : t ∈ Metric.closedBall (Real.pi / 2) (Real.pi / 2 - ε k) := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> linarith [hlt.1, hlt.2]
      rw [hχ_one k hball, Pi.one_apply, one_mul]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · have hev : ∀ᶠ k in atTop, deriv (fun s ↦ χ k s * Real.sin s) t = Real.cos t := by
      have hlim_ε : Tendsto ε atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hmin : 0 < min t (Real.pi - t) := lt_min ht.1 (sub_pos.2 ht.2)
      filter_upwards [Metric.tendsto_nhds.1 hlim_ε (min t (Real.pi - t)) hmin] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos k)] at hk
      have hlt := lt_min_iff.1 hk
      have hball : t ∈ Metric.ball (Real.pi / 2) (Real.pi / 2 - ε k) := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hlt.1, hlt.2]
      have hev1 : χ k =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hball) fun s hs ↦
          hχ_one k (Metric.ball_subset_closedBall hs)
      have hev2 : (fun s ↦ χ k s * Real.sin s) =ᶠ[𝓝 t] Real.sin :=
        hev1.mono fun s hs ↦ by simp [hs]
      exact hev2.deriv_eq.trans (Real.hasDerivAt_sin t).deriv
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- $L^2(\Omega)$ construction and norm bound for the first Fourier sine average on a cylinder. -/
lemma memLp_avgSin {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : EuclideanSpace ℝ (Fin 3) → F}
    (hh : MemLp h 2 (volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))))) :
    ∃ w : Lp F 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))),
      (w : EuclideanSpace ℝ (Fin 2) → F) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))]
        (fun y ↦ (2 / Real.pi) • ∫ t in Ioo (0 : ℝ) Real.pi, Real.sin t • h (cylPoint y t)) ∧
      ‖w‖ ≤ Real.sqrt (2 / Real.pi) *
        (eLpNorm h 2
          (volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3))))).toReal := by
  let μ₂ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  let μ₁ := volume.restrict (Ioo (0 : ℝ) Real.pi)
  let μ₃ := volume.restrict (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))
  have hmp := measurePreserving_cylOpens (Omega := Omega)
  have hh_prod : MemLp (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ h (cylPoint p.1 p.2)) 2
      (μ₂.prod μ₁) := by
    change eLpNorm (h ∘ fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ cylPoint p.1 p.2) 2
      (μ₂.prod μ₁) < ⊤
    rw [eLpNorm_comp_measurePreserving hh.aestronglyMeasurable hmp]
    exact hh
  have hint_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖h (cylPoint p.1 p.2)‖ ^ 2) (μ₂.prod μ₁) := by
    simpa using hh_prod.integrable_norm_rpow (by norm_num) (by norm_num)
  have hslice_int : ∀ᵐ y ∂μ₂,
      Integrable (fun t : ℝ ↦ ‖h (cylPoint y t)‖ ^ 2) μ₁ :=
    hint_prod.prod_right_ae
  have hslice_meas : ∀ᵐ y ∂μ₂,
      AEStronglyMeasurable (fun t : ℝ ↦ h (cylPoint y t)) μ₁ :=
    hh_prod.aestronglyMeasurable.prodMk_left
  let wFn : EuclideanSpace ℝ (Fin 2) → F :=
    fun y ↦ (2 / Real.pi) • ∫ t in Ioo (0 : ℝ) Real.pi, Real.sin t • h (cylPoint y t)
  have hw_meas : AEStronglyMeasurable wFn μ₂ := by
    refine AEStronglyMeasurable.const_smul ?_ (2 / Real.pi)
    refine AEStronglyMeasurable.integral_prod_right' (f := fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      Real.sin p.2 • h (cylPoint p.1 p.2)) ?_
    have hsnd : QuasiMeasurePreserving (Prod.snd : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
        (μ₂.prod μ₁) μ₁ :=
      (QuasiMeasurePreserving.id (μ := μ₂.prod μ₁)).snd
    exact (Real.continuous_sin.aestronglyMeasurable.comp_quasiMeasurePreserving hsnd).smul
      hh_prod.aestronglyMeasurable
  have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁, Real.volume_Ioo]⟩
  have hsin_sq_int : Integrable (fun t : ℝ ↦ |Real.sin t| ^ 2) μ₁ :=
    (Real.continuous_sin.norm.pow 2).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hw_pt_sq : ∀ᵐ y ∂μ₂,
      ‖wFn y‖ ^ 2 ≤ (2 / Real.pi) * ∫ t in Ioo (0 : ℝ) Real.pi, ‖h (cylPoint y t)‖ ^ 2 := by
    filter_upwards [hslice_int, hslice_meas] with y hy_int hy_meas
    have hnorm_boch : ‖∫ t in Ioo (0 : ℝ) Real.pi, Real.sin t • h (cylPoint y t)‖ ≤
        ∫ t in Ioo (0 : ℝ) Real.pi, |Real.sin t| * ‖h (cylPoint y t)‖ := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [norm_smul, Real.norm_eq_abs]
    have hsin_l2_sq : (∫ t in Ioo (0 : ℝ) Real.pi, |Real.sin t| ^ 2) = Real.pi / 2 := by
      simpa [sq_abs, sq] using integral_sin_sq_Ioo
    have hprod_int : Integrable (fun t : ℝ ↦ |Real.sin t| * ‖h (cylPoint y t)‖) μ₁ := by
      refine Integrable.mono' (hsin_sq_int.add hy_int)
        (Real.continuous_sin.aestronglyMeasurable.norm.mul hy_meas.norm) ?_
      filter_upwards with t
      simp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
      nlinarith [sq_nonneg (|Real.sin t| - ‖h (cylPoint y t)‖)]
    set I_h : ℝ := ∫ t in Ioo (0 : ℝ) Real.pi, ‖h (cylPoint y t)‖ ^ 2
    have hIh_nonneg : 0 ≤ I_h := integral_nonneg fun _ ↦ sq_nonneg _
    have hcs_sq : (∫ t in Ioo (0 : ℝ) Real.pi, |Real.sin t| * ‖h (cylPoint y t)‖) ^ 2 ≤
        (Real.pi / 2) * I_h := by
      by_cases hIh0 : I_h = 0
      · have hae0 : (fun t : ℝ ↦ ‖h (cylPoint y t)‖ ^ 2) =ᵐ[μ₁] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hy_int).1 hIh0
        have hint0 : (∫ t in Ioo (0 : ℝ) Real.pi, |Real.sin t| * ‖h (cylPoint y t)‖) = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hae0] with t ht
          have hn0 : ‖h (cylPoint y t)‖ = 0 := sq_eq_zero_iff.1 ht
          simp [hn0]
        rw [hint0, hIh0]
        norm_num
      · have hIh_pos : 0 < I_h := lt_of_le_of_ne hIh_nonneg (Ne.symm hIh0)
        set A : ℝ := Real.sqrt I_h
        set B : ℝ := Real.sqrt (Real.pi / 2)
        have hA_pos : 0 < A := Real.sqrt_pos.2 hIh_pos
        have hB_pos : 0 < B := Real.sqrt_pos.2 (by positivity [Real.pi_pos])
        have hpt_amgm : ∀ t : ℝ, 2 * (A * B) * (|Real.sin t| * ‖h (cylPoint y t)‖) ≤
            A ^ 2 * |Real.sin t| ^ 2 + B ^ 2 * ‖h (cylPoint y t)‖ ^ 2 := fun t ↦ by
          nlinarith [sq_nonneg (A * |Real.sin t| - B * ‖h (cylPoint y t)‖)]
        have hint_amgm := integral_mono (hprod_int.const_mul (2 * (A * B)))
          ((hsin_sq_int.const_mul (A ^ 2)).add (hy_int.const_mul (B ^ 2))) hpt_amgm
        simp only [Pi.add_apply] at hint_amgm
        rw [integral_const_mul, integral_add (hsin_sq_int.const_mul _) (hy_int.const_mul _),
          integral_const_mul, integral_const_mul, hsin_l2_sq] at hint_amgm
        have hA2 : A ^ 2 = I_h := Real.sq_sqrt hIh_nonneg
        have hB2 : B ^ 2 = Real.pi / 2 := Real.sq_sqrt (by positivity [Real.pi_pos])
        rw [hA2, hB2] at hint_amgm
        have hlin : (A * B) * (∫ t in Ioo (0 : ℝ) Real.pi, |Real.sin t| * ‖h (cylPoint y t)‖) ≤
            (A * B) ^ 2 := by
          have : (A * B) ^ 2 = I_h * (Real.pi / 2) := by
            rw [mul_pow, hA2, hB2]
          linarith
        have hdiv : (∫ t in Ioo (0 : ℝ) Real.pi, |Real.sin t| * ‖h (cylPoint y t)‖) ≤ A * B :=
          le_of_mul_le_mul_left (by linarith) (mul_pos hA_pos hB_pos)
        calc (∫ t in Ioo (0 : ℝ) Real.pi, |Real.sin t| * ‖h (cylPoint y t)‖) ^ 2
            ≤ (A * B) ^ 2 :=
              (sq_le_sq₀ (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
                (mul_nonneg hA_pos.le hB_pos.le)).2 hdiv
          _ = (Real.pi / 2) * I_h := by rw [mul_pow, hA2, hB2]; ring
    dsimp only [wFn]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity [Real.pi_pos]), mul_pow]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    calc (2 / Real.pi) ^ 2 * ‖∫ t in Ioo (0 : ℝ) Real.pi, Real.sin t • h (cylPoint y t)‖ ^ 2
        ≤ (2 / Real.pi) ^ 2 *
            (∫ t in Ioo (0 : ℝ) Real.pi, |Real.sin t| * ‖h (cylPoint y t)‖) ^ 2 := by
          gcongr
      _ ≤ (2 / Real.pi) ^ 2 * ((Real.pi / 2) * I_h) := by gcongr
      _ = (2 / Real.pi) * I_h := by field_simp
  have hw_sq_int : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖wFn y‖ ^ 2) μ₂ := by
    refine Integrable.mono' (hint_prod.integral_prod_left.const_mul (2 / Real.pi))
      (hw_meas.norm.pow 2) ?_
    filter_upwards [hw_pt_sq] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hy
  have hw_mem : MemLp wFn 2 μ₂ :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hw_meas).2 hw_sq_int
  refine ⟨hw_mem.toLp wFn, MemLp.coeFn_toLp hw_mem, ?_⟩
  have hnorm_sq : ‖hw_mem.toLp wFn‖ ^ 2 ≤
      (Real.sqrt (2 / Real.pi) * (eLpNorm h 2 μ₃).toReal) ^ 2 := by
    have h1 := Lp.norm_toLp wFn hw_mem
    have h2 : (eLpNorm wFn 2 μ₂).toReal ^ 2 = ∫ y, ‖wFn y‖ ^ 2 ∂μ₂ := by
      rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hw_meas,
        ← ENNReal.toReal_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul ENNReal.toReal_nonneg]
      norm_num
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hw_meas.norm.pow 2)]
      congr 1
      refine lintegral_congr fun y ↦ ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have h3 : (eLpNorm h 2 μ₃).toReal ^ 2 =
        ∫ p : EuclideanSpace ℝ (Fin 2) × ℝ, ‖h (cylPoint p.1 p.2)‖ ^ 2 ∂(μ₂.prod μ₁) := by
      have heq : eLpNorm h 2 μ₃ =
          eLpNorm (h ∘ fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ cylPoint p.1 p.2) 2 (μ₂.prod μ₁) :=
        (eLpNorm_comp_measurePreserving hh.aestronglyMeasurable hmp).symm
      have hmeas_comp : AEStronglyMeasurable
          (h ∘ fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ cylPoint p.1 p.2) (μ₂.prod μ₁) :=
        hh_prod.aestronglyMeasurable
      rw [heq, MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hmeas_comp, ← ENNReal.toReal_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul ENNReal.toReal_nonneg]
      norm_num
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hh_prod.aestronglyMeasurable.norm.pow 2)]
      congr 1
      refine lintegral_congr fun p ↦ ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [h1, h2, mul_pow, Real.sq_sqrt (by positivity [Real.pi_pos]), h3,
      MeasureTheory.integral_prod _ hint_prod]
    calc ∫ y : EuclideanSpace ℝ (Fin 2), ‖wFn y‖ ^ 2 ∂μ₂
        ≤ ∫ y : EuclideanSpace ℝ (Fin 2),
            (2 / Real.pi) * (∫ (t : ℝ) in Ioo (0 : ℝ) Real.pi, ‖h (cylPoint y t)‖ ^ 2) ∂μ₂ :=
          integral_mono_ae hw_sq_int (hint_prod.integral_prod_left.const_mul (2 / Real.pi))
            hw_pt_sq
      _ = (2 / Real.pi) * ∫ y : EuclideanSpace ℝ (Fin 2),
            ∫ (t : ℝ), ‖h (cylPoint y t)‖ ^ 2 ∂μ₁ ∂μ₂ :=
          integral_const_mul _ _
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity [Real.pi_pos])).1 hnorm_sq


/-- Measurable embedding `(y, t) ↦ cylPoint y t` from `ℝ^2 × ℝ` to `ℝ^3`. -/
lemma measurableEmbedding_cylPoint :
    MeasurableEmbedding (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ cylPoint p.1 p.2) := by
  let homeo := (WithLp.homeomorphProd 2 (EuclideanSpace ℝ (Fin 2)) ℝ).symm.trans
    cylLIE.toHomeomorph
  exact ⟨homeo.injective, homeo.measurableEmbedding.measurable,
    fun _ hs ↦ homeo.measurableEmbedding.measurableSet_image.2 hs⟩

/-- Continuity of the classical gradient of a smooth test function. -/
lemma continuous_gradient_testFunction {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} (φ : 𝓓(Omega, ℝ)) :
    Continuous (gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ)) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
    (φ.contDiff.continuous_fderiv (by simp))

/-- Continuous linear map embedding `y ∈ ℝ^2` as `(y₀, y₁, 0) ∈ ℝ^3`. -/
def cylEmbedCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ cylPoint y 0
      map_add' := fun y₁ y₂ ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [cylPoint]
      map_smul' := fun c y ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [cylPoint] }
    1
    fun y ↦ by
      change ‖cylPoint y 0‖ ≤ 1 * ‖y‖
      rw [one_mul]
      have hsq : ‖cylPoint y 0‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
          Fin.sum_univ_two]
        dsimp only [cylPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        simp
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Operator norm bound `‖cylEmbedCLM‖ ≤ 1`. -/
lemma cylEmbedCLM_opNorm_le_one : ‖cylEmbedCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Third standard basis vector `(0, 0, 1) ∈ ℝ^3`. -/
def cylThirdVec : EuclideanSpace ℝ (Fin 3) := cylPoint 0 1

/-- Decomposition `cylPoint y t = cylEmbedCLM y + t • cylThirdVec`. -/
lemma cylPoint_eq_embed_add_third (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    cylPoint y t = cylEmbedCLM y + t • cylThirdVec :=
  PiLp.ext fun i ↦ by fin_cases i <;> simp [cylEmbedCLM, cylThirdVec, cylPoint]

/-- Open interval `(0, π)` as an element of `Opens ℝ`. -/
def intervalPiOpens : Opens ℝ := ⟨Ioo (0 : ℝ) Real.pi, isOpen_Ioo⟩

/-- Underlying set `(0, π)` of `intervalPiOpens`. -/
@[simp]
lemma coe_intervalPiOpens : (intervalPiOpens : Set ℝ) = Ioo (0 : ℝ) Real.pi := by
  rfl

/-- Tensor-product test function `φ(cylProj x) * ψ(x₂)` on `cylOpens Omega`. -/
def cylTestFunction {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (φ : 𝓓(Omega, ℝ)) (ψ : 𝓓(intervalPiOpens, ℝ)) : 𝓓(cylOpens Omega, ℝ) where
  toFun x := φ (cylProj x) * ψ (x 2)
  contDiff' :=
    (φ.contDiff.comp cylProjCLM.contDiff).mul
      (ψ.contDiff.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff)
  hasCompactSupport' := by
    have hcomp : IsCompact (cylPointCLM '' (tsupport φ ×ˢ tsupport ψ)) :=
      (φ.hasCompactSupport.isCompact.prod ψ.hasCompactSupport.isCompact).image
        cylPointCLM.continuous
    refine HasCompactSupport.of_support_subset_isCompact hcomp fun x hx ↦ ?_
    have h1 : φ (cylProj x) ≠ 0 := left_ne_zero_of_mul hx
    have h2 : ψ (x 2) ≠ 0 := right_ne_zero_of_mul hx
    exact ⟨(cylProj x, x 2), ⟨subset_tsupport _ h1, subset_tsupport _ h2⟩, cylPoint_cylProj x⟩
  tsupport_subset' := by
    have hcomp : IsCompact (cylPointCLM '' (tsupport φ ×ˢ tsupport ψ)) :=
      (φ.hasCompactSupport.isCompact.prod ψ.hasCompactSupport.isCompact).image
        cylPointCLM.continuous
    refine (closure_minimal (fun x hx ↦ ?_) hcomp.isClosed).trans ?_
    · have h1 : φ (cylProj x) ≠ 0 := left_ne_zero_of_mul hx
      have h2 : ψ (x 2) ≠ 0 := right_ne_zero_of_mul hx
      exact ⟨(cylProj x, x 2), ⟨subset_tsupport _ h1, subset_tsupport _ h2⟩, cylPoint_cylProj x⟩
    · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      change cylPoint y t ∈ (cylOpens Omega : Set (EuclideanSpace ℝ (Fin 3)))
      exact cylPoint_mem_cylOpens (φ.tsupport_subset hy) (ψ.tsupport_subset ht)

/-- Directional derivative of `cylTestFunction φ ψ` along an embedded 2D direction. -/
lemma lineDeriv_cylTestFunction_embed {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (φ : 𝓓(Omega, ℝ)) (ψ : 𝓓(intervalPiOpens, ℝ))
    (v : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 3)) :
    lineDeriv ℝ (cylTestFunction φ ψ) x (cylEmbedCLM v) =
      lineDeriv ℝ φ (cylProj x) v * ψ (x 2) := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ φ (cylProj z))
      ((fderiv ℝ φ (cylProj x)).comp cylProjCLM) x :=
    (φ.contDiff.differentiable (by simp) (cylProj x)).hasFDerivAt.comp x
      cylProjCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ ψ (z 2))
      ((fderiv ℝ ψ (x 2)).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x :=
    (ψ.contDiff.differentiable (by simp) (x 2)).hasFDerivAt.comp x
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hmul : HasLineDerivAt ℝ (cylTestFunction φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ)
      ((φ (cylProj x) • ((fderiv ℝ ψ (x 2)).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) +
        ψ (x 2) • ((fderiv ℝ φ (cylProj x)).comp cylProjCLM)) (cylEmbedCLM v))
      x (cylEmbedCLM v) :=
    (h1.mul h2).hasLineDerivAt (cylEmbedCLM v)
  have hproj_emb : cylProjCLM (cylEmbedCLM v) = v := cylProj_cylPoint v 0
  have hthird_emb : (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (cylEmbedCLM v) = 0 := rfl
  have hφ : HasLineDerivAt ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (fderiv ℝ φ (cylProj x) v) (cylProj x) v :=
    (φ.contDiff.differentiable (by simp) (cylProj x)).hasFDerivAt.hasLineDerivAt v
  rw [hmul.lineDeriv, hφ.lineDeriv]
  simp [ContinuousLinearMap.comp_apply, hproj_emb, hthird_emb, mul_comm]

/-- Zeroth coordinate of `cylPoint y t`. -/
@[simp] lemma cylPoint_zero (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : cylPoint y t 0 = y 0 := by rfl

/-- First coordinate of `cylPoint y t`. -/
@[simp] lemma cylPoint_one (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : cylPoint y t 1 = y 1 := by rfl

/-- Second coordinate of `cylPoint y t`. -/
@[simp] lemma cylPoint_two (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : cylPoint y t 2 = t := by rfl

/-- Evaluation of `cylProjCLM` as `cylProj`. -/
@[simp] lemma cylProjCLM_apply (x : EuclideanSpace ℝ (Fin 3)) : cylProjCLM x = cylProj x := by rfl

/-- Zeroth coordinate of `cylProj x`. -/
@[simp] lemma cylProj_zero (x : EuclideanSpace ℝ (Fin 3)) : cylProj x 0 = x 0 := by rfl

/-- First coordinate of `cylProj x`. -/
@[simp] lemma cylProj_one (x : EuclideanSpace ℝ (Fin 3)) : cylProj x 1 = x 1 := by rfl

/-- Evaluation of `cylEmbedCLM` as `cylPoint y 0`. -/
@[simp] lemma cylEmbedCLM_apply (y : EuclideanSpace ℝ (Fin 2)) :
    cylEmbedCLM y = cylPoint y 0 := by rfl

/-- Coordinate evaluation of `cylThirdVec`. -/
@[simp] lemma cylThirdVec_apply (i : Fin 3) : cylThirdVec i = cylPoint 0 1 i := by rfl

/-- Pointwise evaluation of `cylTestFunction φ ψ`. -/
@[simp] lemma cylTestFunction_apply {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (φ : 𝓓(Omega, ℝ)) (ψ : 𝓓(intervalPiOpens, ℝ)) (x : EuclideanSpace ℝ (Fin 3)) :
    cylTestFunction φ ψ x = φ (cylProj x) * ψ (x 2) := by rfl

end TwoDimensionalRegularity

end Papers.arxiv_2412_01918
