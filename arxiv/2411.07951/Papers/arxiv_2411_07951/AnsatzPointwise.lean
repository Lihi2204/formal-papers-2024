module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07951.PremoselliVetois

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Pointwise `t`-Derivatives and Uniform Bounds for the Multi-Bubble Ansatz

Weak Poisson formulas `VD1p0 = (-Δ)⁻¹(∑ U_{t,j}⁵)` and
`ZktD1p0 = (-Δ)⁻¹(5 ∑ U_{t,j}⁴ Z^{(0)}_{t,j})`, explicit pointwise `t`-derivatives `dUtj_dt`,
`dZ0tj_dt`, `dV_dt`, `dZkt_dt`, and uniform `t`-interval dominance bounds for
Fernández–Medina–Pistoia (*Blowing-up solutions to competitive critical systems in dimension 3*,
`arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.memLp_Utj_pow_five`, `memLp_five_Utj4_Z0tj`,
  `VD1p0_eq_rieszInv`, `ZktD1p0_eq_rieszInv`:
  `L^{6/5}(ℝ³)` regularity and weak Poisson representations of `V` and `Z_{k,t}`.
* `dUtj_dt`, `dZ0tj_dt`, `dV_dt`, `dZkt_dt`:
  explicit pointwise `t`-derivatives of `U_{t,j}`, `Z^{(0)}_{t,j}`, `V`, and `Z_{k,t}`.
* `hasDerivAt_Utj`, `hasDerivAt_Z0tj`, `abs_dUtj_dt_le`, `abs_dZ0tj_dt_le`,
  `Utj_le_mul_Utj_of_mem_Icc`, `memLp_five_Utj4_dUtj`, `memLp_five_dZkt_rhs`:
  pointwise differentiability and `L^{6/5}` domination bounds on compact `t`-intervals.

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * Proposition `\ref{P.nonlinear}` & Section `\ref{S.proofTh21}` (L1377–1405).

## Formalization Notes

None in this module (see `SymmetryAndProjections.lean` and `Errata.lean` for `\eqref{E.Kk}`,
`\ref{T.mainResultIntro}`, and `\ref{P.reduction3}`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

/-! ### 1. Riesz-Inverse Representations and Pointwise `t`-Derivatives -/

/-- `U_{t,j}⁵` lies in `L^{6/5}(ℝ³)` for `t > 0`, `β < -√2`. -/
theorem memLp_Utj_pow_five {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (j : Fin k) :
    MemLp (fun x ↦ Utj k t β j x ^ 5) (Sobolev.sobolevDualExp 3) volume := by
  have htd : 0 < t * deltaBeta β := mul_pos ht (deltaBeta_pos hβ)
  have hu := memLp_bubble htd (xi k t β j)
  exact (memLp_dual_of_five_memLp_six hu hu hu hu hu).ae_eq
    (ae_of_all _ fun x ↦ by dsimp only; rw [Utj_def]; ring)

/-- `5 U_{t,j}⁴ Z^{(0)}_{t,j}` lies in `L^{6/5}(ℝ³)` for `t > 0`, `β < -√2`. -/
theorem memLp_five_Utj4_Z0tj {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (j : Fin k) :
    MemLp (fun x ↦ 5 * Utj k t β j x ^ 4 * Z0tj k t β j x)
      (Sobolev.sobolevDualExp 3) volume := by
  have htd : 0 < t * deltaBeta β := mul_pos ht (deltaBeta_pos hβ)
  have hu := memLp_bubble htd (xi k t β j)
  have hz := memLp_Z0Bubble htd (xi k t β j)
  exact ((memLp_dual_of_five_memLp_six hu hu hu hu hz).const_mul 5).ae_eq
    (ae_of_all _ fun x ↦ by dsimp only; rw [Utj_def, Z0tj_def]; ring)

/-- Weak Poisson representation `VD1p0 k t β = ∑ j, (-Δ)⁻¹(U_{t,j}⁵)`. -/
theorem VD1p0_eq_rieszInv {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) :
    VD1p0 k t β =
      ∑ j : Fin k, rieszInv ((memLp_Utj_pow_five ht hβ j).toLp _) := by
  have htd : 0 < t * deltaBeta β := mul_pos ht (deltaBeta_pos hβ)
  rw [VD1p0_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [UtjD1p0_def, eq_rieszInv_toLp_iff (memLp_Utj_pow_five ht hβ j)]
  intro v
  rw [inner_bubbleD1p0 htd (xi k t β j) v]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [Utj_def])

/-- Weak Poisson representation `ZktD1p0 k t β = ∑ j, (-Δ)⁻¹(5 U_{t,j}⁴ Z^{(0)}_{t,j})`. -/
theorem ZktD1p0_eq_rieszInv {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) :
    ZktD1p0 k t β =
      ∑ j : Fin k, rieszInv ((memLp_five_Utj4_Z0tj ht hβ j).toLp _) := by
  have htd : 0 < t * deltaBeta β := mul_pos ht (deltaBeta_pos hβ)
  rw [ZktD1p0_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Z0tjD1p0_def, eq_rieszInv_toLp_iff (memLp_five_Utj4_Z0tj ht hβ j)]
  intro v
  rw [inner_Z0BubbleD1p0 htd (xi k t β j) v, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [Utj_def, Z0tj_def]; ring)

/-- Radial factor `√(1 - t² δ_β²)` in polygon centers. -/
def rScale (t β : ℝ) : ℝ :=
  Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2)

/-- Unfolding lemma for `rScale`. -/
theorem rScale_def (t β : ℝ) :
    rScale t β = Real.sqrt (1 - t ^ 2 * deltaBeta β ^ 2) := by rfl

/-- Positivity `0 < rScale t β` for `t > 0`, `β < -√2`, `t δ_β < 1`. -/
theorem rScale_pos {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β < 1) : 0 < rScale t β := by
  rw [rScale_def, Real.sqrt_pos]
  nlinarith [mul_pos ht (deltaBeta_pos hβ)]

/-- Unit polygon direction `eDir k j` in `ℝ³`. -/
def eDir (k : ℕ) (j : Fin k) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ match i with
    | 0 => Real.cos (2 * Real.pi * (j : ℕ) / k)
    | 1 => Real.sin (2 * Real.pi * (j : ℕ) / k)
    | 2 => 0

private lemma eDir_apply_zero (k : ℕ) (j : Fin k) :
    eDir k j 0 = Real.cos (2 * Real.pi * (j : ℕ) / k) := rfl

private lemma eDir_apply_one (k : ℕ) (j : Fin k) :
    eDir k j 1 = Real.sin (2 * Real.pi * (j : ℕ) / k) := rfl

private lemma eDir_apply_two (k : ℕ) (j : Fin k) :
    eDir k j 2 = 0 := rfl

/-- `‖eDir k j‖ = 1`. -/
theorem norm_eDir (k : ℕ) (j : Fin k) : ‖eDir k j‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, eDir_apply_zero, eDir_apply_one, eDir_apply_two,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_pow]
  exact Real.cos_sq_add_sin_sq _

/-- Product decomposition `xi k t β j = rScale t β • eDir k j`. -/
theorem xi_eq_rScale_smul_eDir (k : ℕ) (t β : ℝ) (j : Fin k) :
    xi k t β j = rScale t β • eDir k j := by
  ext i
  fin_cases i
  · simp [PiLp.smul_apply, smul_eq_mul, rScale_def, eDir_apply_zero]
  · simp [PiLp.smul_apply, smul_eq_mul, rScale_def, eDir_apply_one]
  · simp [PiLp.smul_apply, smul_eq_mul, eDir_apply_two]

/-- Strict positivity `0 < t² δ_β² + ‖x - ξ_{t,j}‖²`. -/
theorem sDistSq_pos {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) (j : Fin k)
    (x : EuclideanSpace ℝ (Fin 3)) :
    0 < t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2 := by
  have := pow_pos (mul_pos ht (deltaBeta_pos hβ)) 2
  linarith [sq_nonneg ‖x - xi k t β j‖]

private lemma Utj_eq_sDistSq {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) (j : Fin k)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Utj k t β j x =
      (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (deltaBeta β) * t ^ (1 / 2 : ℝ) *
        (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rw [Utj_def, bubble_eq_sqrt_div (mul_pos ht (deltaBeta_pos hβ)),
    Real.sqrt_mul ht.le, Real.sqrt_eq_rpow t, mul_pow]
  ring

private lemma Z0tj_eq_sDistSq {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2) (j : Fin k)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Z0tj k t β j x =
      (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (deltaBeta β) / 2 * t ^ (1 / 2 : ℝ) *
        ((t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) - 2 * t ^ 2 * deltaBeta β ^ 2) *
        (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(3 / 2 : ℝ)) := by
  rw [Z0tj_def, Z0Bubble_eq_sqrt_div (mul_pos ht (deltaBeta_pos hβ)),
    Real.sqrt_mul ht.le, Real.sqrt_eq_rpow t, Real.rpow_neg (sDistSq_pos ht hβ j x).le, mul_pow]
  ring

private lemma hasDerivAt_sDistSq (k : ℕ) {t₀ β : ℝ} (ht₀ : 0 < t₀) (hβ : β < -Real.sqrt 2)
    (htδ : t₀ * deltaBeta β < 1) (j : Fin k) (x : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t ↦ t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2)
      (2 * t₀ * deltaBeta β ^ 2 *
        (1 + ⟪x - xi k t₀ β j, xi k t₀ β j⟫_ℝ / (1 - t₀ ^ 2 * deltaBeta β ^ 2))) t₀ := by
  have hr := rScale_pos ht₀ hβ htδ
  have hd_r : HasDerivAt (fun t ↦ rScale t β) (-t₀ * deltaBeta β ^ 2 / rScale t₀ β) t₀ := by
    have h1 : HasDerivAt (fun t ↦ 1 - t ^ 2 * deltaBeta β ^ 2)
        (-2 * t₀ * deltaBeta β ^ 2) t₀ := by
      simpa using ((hasDerivAt_pow 2 t₀).mul_const (deltaBeta β ^ 2)).const_sub 1
    have hpos_r : 1 - t₀ ^ 2 * deltaBeta β ^ 2 ≠ 0 := by
      have := mul_pos ht₀ (deltaBeta_pos hβ); nlinarith
    have hsq := h1.sqrt hpos_r
    simp_rw [← rScale_def] at hsq
    convert hsq using 1
    rw [rScale_def]; ring
  have hd_xi : HasDerivAt (fun t ↦ x - xi k t β j)
      ((t₀ * deltaBeta β ^ 2 / rScale t₀ β) • eDir k j) t₀ := by
    simp_rw [xi_eq_rScale_smul_eDir]
    simpa only [neg_smul, neg_div, neg_mul, neg_neg] using
      (hd_r.smul_const (eDir k j)).const_sub x
  have hd_norm : HasDerivAt (fun t ↦ ‖x - xi k t β j‖ ^ 2)
      (2 * ⟪x - xi k t₀ β j, (t₀ * deltaBeta β ^ 2 / rScale t₀ β) • eDir k j⟫_ℝ) t₀ :=
    hd_xi.norm_sq
  have hd_t2 : HasDerivAt (fun t ↦ t ^ 2 * deltaBeta β ^ 2) (2 * t₀ * deltaBeta β ^ 2) t₀ := by
    simpa using (hasDerivAt_pow 2 t₀).mul_const (deltaBeta β ^ 2)
  have hsq_r : rScale t₀ β ^ 2 = 1 - t₀ ^ 2 * deltaBeta β ^ 2 := by
    rw [rScale_def, Real.sq_sqrt]; nlinarith [mul_pos ht₀ (deltaBeta_pos hβ)]
  refine (hd_t2.add hd_norm).congr_deriv ?_
  rw [real_inner_smul_right, xi_eq_rScale_smul_eDir k t₀ β j, real_inner_smul_right]
  have hr_ne : rScale t₀ β ≠ 0 := hr.ne'
  have h1_ne : 1 - t₀ ^ 2 * deltaBeta β ^ 2 ≠ 0 := by rw [← hsq_r]; exact pow_ne_zero 2 hr_ne
  field_simp [hr_ne, h1_ne]
  rw [← hsq_r]; ring

/-- Explicit pointwise `t`-derivative formula for `Utj`. -/
def dUtj_dt (k : ℕ) (t β : ℝ) (j : Fin k) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  t⁻¹ * Z0tj k t β j x -
    (3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β /
      (1 - t ^ 2 * deltaBeta β ^ 2) *
      ⟪x - xi k t β j, xi k t β j⟫_ℝ /
      (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (3 / 2 : ℝ)

/-- Unfolding lemma for `dUtj_dt`. -/
theorem dUtj_dt_def (k : ℕ) (t β : ℝ) (j : Fin k) (x : EuclideanSpace ℝ (Fin 3)) :
    dUtj_dt k t β j x =
      t⁻¹ * Z0tj k t β j x -
        (3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β /
          (1 - t ^ 2 * deltaBeta β ^ 2) *
          ⟪x - xi k t β j, xi k t β j⟫_ℝ /
          (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (3 / 2 : ℝ) := by rfl

/-- Explicit pointwise `t`-derivative of `Z0tj` (`d/dt Z^{(0)}_{t,j}(x)`). -/
def dZ0tj_dt (k : ℕ) (t β : ℝ) (j : Fin k) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (deltaBeta β) / 2 *
    (1 / 2 * t ^ (-(1 / 2 : ℝ)) *
        ((t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) - 2 * t ^ 2 * deltaBeta β ^ 2) *
        (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(3 / 2 : ℝ)) +
      t ^ (1 / 2 : ℝ) *
        (2 * t * deltaBeta β ^ 2 *
          (1 + ⟪x - xi k t β j, xi k t β j⟫_ℝ / (1 - t ^ 2 * deltaBeta β ^ 2)) -
          4 * t * deltaBeta β ^ 2) *
        (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(3 / 2 : ℝ)) +
      t ^ (1 / 2 : ℝ) *
        ((t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) - 2 * t ^ 2 * deltaBeta β ^ 2) *
        (-(3 / 2 : ℝ) * (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(5 / 2 : ℝ)) *
          (2 * t * deltaBeta β ^ 2 *
            (1 + ⟪x - xi k t β j, xi k t β j⟫_ℝ / (1 - t ^ 2 * deltaBeta β ^ 2)))))

/-- Unfolding lemma for `dZ0tj_dt`. -/
theorem dZ0tj_dt_def (k : ℕ) (t β : ℝ) (j : Fin k) (x : EuclideanSpace ℝ (Fin 3)) :
    dZ0tj_dt k t β j x =
      (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (deltaBeta β) / 2 *
        (1 / 2 * t ^ (-(1 / 2 : ℝ)) *
            ((t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) - 2 * t ^ 2 * deltaBeta β ^ 2) *
            (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(3 / 2 : ℝ)) +
          t ^ (1 / 2 : ℝ) *
            (2 * t * deltaBeta β ^ 2 *
              (1 + ⟪x - xi k t β j, xi k t β j⟫_ℝ / (1 - t ^ 2 * deltaBeta β ^ 2)) -
              4 * t * deltaBeta β ^ 2) *
            (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(3 / 2 : ℝ)) +
          t ^ (1 / 2 : ℝ) *
            ((t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) - 2 * t ^ 2 * deltaBeta β ^ 2) *
            (-(3 / 2 : ℝ) * (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(5 / 2 : ℝ)) *
              (2 * t * deltaBeta β ^ 2 *
                (1 + ⟪x - xi k t β j, xi k t β j⟫_ℝ / (1 - t ^ 2 * deltaBeta β ^ 2))))) := by rfl

/-- Explicit pointwise `t`-derivative of `V` (`d/dt V(x) = ∑ j, dUtj_dt`). -/
def dV_dt (k : ℕ) (t β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j : Fin k, dUtj_dt k t β j x

/-- Unfolding lemma for `dV_dt`. -/
theorem dV_dt_def (k : ℕ) (t β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    dV_dt k t β x = ∑ j : Fin k, dUtj_dt k t β j x := by rfl

/-- Explicit pointwise `t`-derivative of `Zkt` (`d/dt Z_{k,t}(x) = ∑ j, dZ0tj_dt`). -/
def dZkt_dt (k : ℕ) (t β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j : Fin k, dZ0tj_dt k t β j x

/-- Unfolding lemma for `dZkt_dt`. -/
theorem dZkt_dt_def (k : ℕ) (t β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    dZkt_dt k t β x = ∑ j : Fin k, dZ0tj_dt k t β j x := by rfl

/-- Pointwise `HasDerivAt` for `t ↦ Utj k t β j x`. -/
theorem hasDerivAt_Utj (k : ℕ) {t₀ β : ℝ} (ht₀ : 0 < t₀) (hβ : β < -Real.sqrt 2)
    (htδ : t₀ * deltaBeta β < 1) (j : Fin k) (x : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t ↦ Utj k t β j x) (dUtj_dt k t₀ β j x) t₀ := by
  have hs := sDistSq_pos ht₀ hβ j x
  have h1 : ∀ᶠ t in 𝓝 t₀, Utj k t β j x =
      (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (deltaBeta β) * t ^ (1 / 2 : ℝ) *
        (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [eventually_gt_nhds ht₀] with t ht
    exact Utj_eq_sDistSq ht hβ j x
  refine HasDerivAt.congr_of_eventuallyEq ?_ h1
  have h_t : HasDerivAt (fun t ↦ t ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * t₀ ^ (-(1 / 2 : ℝ))) t₀ := by
    convert Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl ht₀.ne') using 2
    norm_num
  have h_s : HasDerivAt
      (fun t ↦ (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * (t₀ ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t₀ β j‖ ^ 2) ^ (-(3 / 2 : ℝ)) *
        (2 * t₀ * deltaBeta β ^ 2 *
          (1 + ⟪x - xi k t₀ β j, xi k t₀ β j⟫_ℝ / (1 - t₀ ^ 2 * deltaBeta β ^ 2)))) t₀ := by
    have hrp := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hs.ne')).comp t₀
      (hasDerivAt_sDistSq k ht₀ hβ htδ j x)
    refine hrp.congr_deriv ?_
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
  have hmul := (h_t.mul h_s).const_mul ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (deltaBeta β))
  have hmul' : HasDerivAt
      (fun t ↦ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (deltaBeta β) * t ^ (1 / 2 : ℝ) *
        (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(1 / 2 : ℝ)))
      ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (deltaBeta β) *
        ((1 / 2 : ℝ) * t₀ ^ (-(1 / 2 : ℝ)) *
          (t₀ ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t₀ β j‖ ^ 2) ^ (-(1 / 2 : ℝ)) +
        t₀ ^ (1 / 2 : ℝ) * (-(1 / 2 : ℝ) *
          (t₀ ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t₀ β j‖ ^ 2) ^ (-(3 / 2 : ℝ)) *
          (2 * t₀ * deltaBeta β ^ 2 *
            (1 + ⟪x - xi k t₀ β j, xi k t₀ β j⟫_ℝ / (1 - t₀ ^ 2 * deltaBeta β ^ 2)))))) t₀ := by
    refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Pi.mul_apply]; ring
  refine hmul'.congr_deriv ?_
  rw [dUtj_dt_def, Z0tj_eq_sDistSq ht₀ hβ j x]
  set s₀ := t₀ ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t₀ β j‖ ^ 2
  have h_pow : s₀ ^ (-(1 / 2 : ℝ)) = s₀ * s₀ ^ (-(3 / 2 : ℝ)) := by
    conv_lhs =>
      rw [show -(1 / 2 : ℝ) = 1 + -(3 / 2 : ℝ) by norm_num, Real.rpow_add hs, Real.rpow_one]
  have h_tinv : t₀⁻¹ * t₀ ^ (1 / 2 : ℝ) = t₀ ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht₀]; norm_num
  have h_t32 : (t₀ * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β =
      Real.sqrt (deltaBeta β) * (t₀ ^ (1 / 2 : ℝ) * t₀ * deltaBeta β ^ 2) := by
    have hδ := deltaBeta_pos hβ
    rw [Real.mul_rpow ht₀.le hδ.le, Real.sqrt_eq_rpow,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht₀, Real.rpow_add hδ,
      Real.rpow_one, Real.rpow_one]
    ring
  have h_1ne : 1 - t₀ ^ 2 * deltaBeta β ^ 2 ≠ 0 := by
    have := mul_pos ht₀ (deltaBeta_pos hβ); nlinarith
  have h_thalf : t₀ ^ (-(1 / 2 : ℝ)) * t₀ = t₀ ^ (1 / 2 : ℝ) := by
    conv_rhs => rw [show (1 / 2 : ℝ) = -(1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add ht₀,
      Real.rpow_one]
  rw [h_pow,
    show (3 : ℝ) ^ (1 / 4 : ℝ) * (t₀ * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β =
      (3 : ℝ) ^ (1 / 4 : ℝ) * ((t₀ * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β) by ring,
    h_t32,
    show t₀⁻¹ * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (deltaBeta β) / 2 * t₀ ^ (1 / 2 : ℝ) *
      (s₀ - 2 * t₀ ^ 2 * deltaBeta β ^ 2) * s₀ ^ (-(3 / 2 : ℝ))) =
      (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (deltaBeta β) / 2 * (t₀⁻¹ * t₀ ^ (1 / 2 : ℝ)) *
        (s₀ - 2 * t₀ ^ 2 * deltaBeta β ^ 2) * s₀ ^ (-(3 / 2 : ℝ)) by ring,
    h_tinv, Real.rpow_neg hs.le]
  field_simp [h_1ne, hs.ne']
  rw [← h_thalf]
  ring

/-- Pointwise `HasDerivAt` for `t ↦ Z0tj k t β j x`. -/
theorem hasDerivAt_Z0tj (k : ℕ) {t₀ β : ℝ} (ht₀ : 0 < t₀) (hβ : β < -Real.sqrt 2)
    (htδ : t₀ * deltaBeta β < 1) (j : Fin k) (x : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t ↦ Z0tj k t β j x) (dZ0tj_dt k t₀ β j x) t₀ := by
  have hs := sDistSq_pos ht₀ hβ j x
  have h1 : ∀ᶠ t in 𝓝 t₀, Z0tj k t β j x =
      (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (deltaBeta β) / 2 * t ^ (1 / 2 : ℝ) *
        ((t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) - 2 * t ^ 2 * deltaBeta β ^ 2) *
        (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(3 / 2 : ℝ)) := by
    filter_upwards [eventually_gt_nhds ht₀] with t ht
    exact Z0tj_eq_sDistSq ht hβ j x
  refine HasDerivAt.congr_of_eventuallyEq ?_ h1
  have h_t : HasDerivAt (fun t ↦ t ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * t₀ ^ (-(1 / 2 : ℝ))) t₀ := by
    convert Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl ht₀.ne') using 2
    norm_num
  have h_sd := hasDerivAt_sDistSq k ht₀ hβ htδ j x
  have h_t2 : HasDerivAt (fun t ↦ 2 * t ^ 2 * deltaBeta β ^ 2)
      (4 * t₀ * deltaBeta β ^ 2) t₀ := by
    have hpow := (hasDerivAt_pow 2 t₀).const_mul 2
    have hmul := hpow.mul_const (deltaBeta β ^ 2)
    refine hmul.congr_deriv ?_; ring
  have h_num := h_sd.sub h_t2
  have h_den : HasDerivAt
      (fun t ↦ (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(3 / 2 : ℝ)))
      (-(3 / 2 : ℝ) * (t₀ ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t₀ β j‖ ^ 2) ^ (-(5 / 2 : ℝ)) *
        (2 * t₀ * deltaBeta β ^ 2 *
          (1 + ⟪x - xi k t₀ β j, xi k t₀ β j⟫_ℝ / (1 - t₀ ^ 2 * deltaBeta β ^ 2)))) t₀ := by
    have hrp := (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hs.ne')).comp t₀ h_sd
    refine hrp.congr_deriv ?_
    rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]
  have hprod := ((h_t.mul h_num).mul h_den).const_mul
    ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (deltaBeta β) / 2)
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.mul_apply, Pi.sub_apply]; ring
  · dsimp only [Pi.mul_apply, Pi.sub_apply]; rw [dZ0tj_dt_def]; ring

/-! ### 2. Uniform Pointwise Bounds and `L^{6/5}` Domination -/

/-- Shared remainder bound `|r_j(x)| ≤ 4 / 3 * δ_β * U_{t,j}(x)` where
`r_j(x) = t⁻¹ Z0tj - dUtj_dt`. -/
theorem abs_dUtj_dt_rem_le {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1 / 2) (j : Fin k) (x : EuclideanSpace ℝ (Fin 3)) :
    |(3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β /
        (1 - t ^ 2 * deltaBeta β ^ 2) *
        ⟪x - xi k t β j, xi k t β j⟫_ℝ /
        (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (3 / 2 : ℝ)| ≤
      4 / 3 * deltaBeta β * Utj k t β j x := by
  have hδ := deltaBeta_pos hβ
  have htd : 0 < t * deltaBeta β := mul_pos ht hδ
  have htd2 : t ^ 2 * deltaBeta β ^ 2 ≤ 1 / 4 := by
    have h1 := pow_le_pow_left₀ htd.le htδ 2; rw [mul_pow] at h1; norm_num at h1; exact h1
  have hs := sDistSq_pos ht hβ j x
  set s := t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2
  have h_1ge : 3 / 4 ≤ 1 - t ^ 2 * deltaBeta β ^ 2 := by linarith
  have h_inv_1 : (1 - t ^ 2 * deltaBeta β ^ 2)⁻¹ ≤ 4 / 3 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
  have h_xi_le : ‖xi k t β j‖ ≤ 1 := norm_xi_le_one (by linarith) j
  have h_inner_le : |⟪x - xi k t β j, xi k t β j⟫_ℝ| ≤ s ^ (1 / 2 : ℝ) := by
    calc |⟪x - xi k t β j, xi k t β j⟫_ℝ|
        ≤ ‖x - xi k t β j‖ * ‖xi k t β j‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x - xi k t β j‖ * 1 := mul_le_mul_of_nonneg_left h_xi_le (norm_nonneg _)
      _ = Real.sqrt (‖x - xi k t β j‖ ^ 2) := by rw [mul_one, Real.sqrt_sq (norm_nonneg _)]
      _ ≤ Real.sqrt s := Real.sqrt_le_sqrt (by linarith [sq_nonneg (t * deltaBeta β)])
      _ = s ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow s
  have h_pow_s : s ^ (1 / 2 : ℝ) / s ^ (3 / 2 : ℝ) = s⁻¹ := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hs.le, ← Real.rpow_add hs,
      show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have h_s_inv_le : s⁻¹ ≤ (t * deltaBeta β)⁻¹ * s ^ (-(1 / 2 : ℝ)) := by
    have h_s_half : t * deltaBeta β ≤ s ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq htd.le]
      exact Real.sqrt_le_sqrt (by rw [mul_pow]; linarith [sq_nonneg ‖x - xi k t β j‖])
    rw [← Real.rpow_neg_one s, show (-1 : ℝ) = -(1 / 2 : ℝ) + -(1 / 2 : ℝ) by norm_num,
      Real.rpow_add hs]
    exact mul_le_mul_of_nonneg_right
      (by
        rw [Real.rpow_neg hs.le]
        exact inv_anti₀ htd h_s_half)
      (Real.rpow_nonneg hs.le _)
  have h_pos1 : 0 ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β /
      (1 - t ^ 2 * deltaBeta β ^ 2) := by positivity
  have h_pos2 : 0 ≤ s ^ (3 / 2 : ℝ) := by positivity
  have hstep1 :
      (3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β /
        (1 - t ^ 2 * deltaBeta β ^ 2) * |⟪x - xi k t β j, xi k t β j⟫_ℝ| / s ^ (3 / 2 : ℝ) ≤
      (4 / 3 : ℝ) * ((3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β) *
        s⁻¹ := by
    calc (3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β /
          (1 - t ^ 2 * deltaBeta β ^ 2) * |⟪x - xi k t β j, xi k t β j⟫_ℝ| / s ^ (3 / 2 : ℝ)
        ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β *
            (4 / 3 : ℝ) * s ^ (1 / 2 : ℝ) / s ^ (3 / 2 : ℝ) := by
          rw [div_eq_mul_inv (a := (3 : ℝ) ^ (1 / 4 : ℝ) * _ * _)]
          gcongr
      _ = (4 / 3 : ℝ) * ((3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β) *
            (s ^ (1 / 2 : ℝ) / s ^ (3 / 2 : ℝ)) := by ring
      _ = _ := by rw [h_pow_s]
  have h_pow32 : (t * deltaBeta β) ^ (3 / 2 : ℝ) * (t * deltaBeta β)⁻¹ =
      (t * deltaBeta β) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one (t * deltaBeta β), ← Real.rpow_add htd]
    norm_num
  have h_eq :
      ((3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β) *
        ((t * deltaBeta β)⁻¹ * s ^ (-(1 / 2 : ℝ))) =
      deltaBeta β * Utj k t β j x := by
    rw [Utj_def, bubble_eq_sqrt_div htd, Real.sqrt_eq_rpow]
    calc (3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β *
          ((t * deltaBeta β)⁻¹ * s ^ (-(1 / 2 : ℝ)))
        = (3 : ℝ) ^ (1 / 4 : ℝ) * ((t * deltaBeta β) ^ (3 / 2 : ℝ) * (t * deltaBeta β)⁻¹) *
            deltaBeta β * s ^ (-(1 / 2 : ℝ)) := by ring
      _ = (3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (1 / 2 : ℝ) * deltaBeta β *
            ((t * deltaBeta β) ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
          rw [h_pow32]; dsimp only [s]; rw [mul_pow]
      _ = _ := by ring
  rw [abs_div, abs_mul, abs_of_nonneg h_pos1, abs_of_nonneg h_pos2]
  calc (3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β /
        (1 - t ^ 2 * deltaBeta β ^ 2) * |⟪x - xi k t β j, xi k t β j⟫_ℝ| / s ^ (3 / 2 : ℝ)
      ≤ (4 / 3 : ℝ) * ((3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) *
          deltaBeta β) * s⁻¹ := hstep1
    _ ≤ (4 / 3 : ℝ) * (((3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) *
          deltaBeta β) * ((t * deltaBeta β)⁻¹ * s ^ (-(1 / 2 : ℝ)))) := by
        rw [mul_assoc (4 / 3 : ℝ)]; gcongr
    _ = _ := by rw [h_eq]; ring

/-- Uniform pointwise bound `|dUtj_dt| ≤ (1/2 t⁻¹ + 4/3 δ_β) U_{t,j}`. -/
theorem abs_dUtj_dt_le {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1 / 2) (j : Fin k) (x : EuclideanSpace ℝ (Fin 3)) :
    |dUtj_dt k t β j x| ≤ (1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β) * Utj k t β j x := by
  have htd : 0 < t * deltaBeta β := mul_pos ht (deltaBeta_pos hβ)
  have h_term1_le : |t⁻¹ * Z0tj k t β j x| ≤ 1 / 2 * t⁻¹ * Utj k t β j x := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr ht), Z0tj_def, Utj_def]
    have hz := abs_Z0Bubble_le_half_bubble htd.le (xi k t β j) x
    calc t⁻¹ * |Z0Bubble (t * deltaBeta β) (xi k t β j) x|
        ≤ t⁻¹ * ((1 / 2 : ℝ) * bubble (t * deltaBeta β) (xi k t β j) x) := by gcongr
      _ = _ := by ring
  have h_term2_le := abs_dUtj_dt_rem_le ht hβ htδ j x
  rw [dUtj_dt_def]
  have htri : |t⁻¹ * Z0tj k t β j x -
      (3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β /
        (1 - t ^ 2 * deltaBeta β ^ 2) * ⟪x - xi k t β j, xi k t β j⟫_ℝ /
        (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (3 / 2 : ℝ)| ≤
      |t⁻¹ * Z0tj k t β j x| +
        |(3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β /
          (1 - t ^ 2 * deltaBeta β ^ 2) * ⟪x - xi k t β j, xi k t β j⟫_ℝ /
          (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (3 / 2 : ℝ)| := abs_sub _ _
  linarith

/-- Uniform pointwise bound `|dZ0tj_dt| ≤ (5 t⁻¹ + 4 δ_β) U_{t,j}`. -/
theorem abs_dZ0tj_dt_le {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1 / 2) (j : Fin k) (x : EuclideanSpace ℝ (Fin 3)) :
    |dZ0tj_dt k t β j x| ≤ (5 * t⁻¹ + 4 * deltaBeta β) * Utj k t β j x := by
  have hδ := deltaBeta_pos hβ
  have htd : 0 < t * deltaBeta β := mul_pos ht hδ
  have htd2 : t ^ 2 * deltaBeta β ^ 2 ≤ 1 / 4 := by
    have h1 := pow_le_pow_left₀ htd.le htδ 2; rw [mul_pow] at h1; norm_num at h1; exact h1
  have hs := sDistSq_pos ht hβ j x
  set s := t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2
  have h_1ge : 3 / 4 ≤ 1 - t ^ 2 * deltaBeta β ^ 2 := by linarith
  have h_xi_le : ‖xi k t β j‖ ≤ 1 := norm_xi_le_one (by linarith) j
  have h_inner_le : |⟪x - xi k t β j, xi k t β j⟫_ℝ| ≤ s ^ (1 / 2 : ℝ) := by
    calc |⟪x - xi k t β j, xi k t β j⟫_ℝ|
        ≤ ‖x - xi k t β j‖ * ‖xi k t β j‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x - xi k t β j‖ * 1 := mul_le_mul_of_nonneg_left h_xi_le (norm_nonneg _)
      _ = Real.sqrt (‖x - xi k t β j‖ ^ 2) := by rw [mul_one, Real.sqrt_sq (norm_nonneg _)]
      _ ≤ Real.sqrt s := Real.sqrt_le_sqrt (by linarith [sq_nonneg (t * deltaBeta β)])
      _ = s ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow s
  have h_inv1_le : (1 - t ^ 2 * deltaBeta β ^ 2)⁻¹ ≤ 4 / 3 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
  have h_s_half : t * deltaBeta β ≤ s ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq htd.le]
    exact Real.sqrt_le_sqrt (by rw [mul_pow]; linarith [sq_nonneg ‖x - xi k t β j‖])
  have h_td_s : (t * deltaBeta β) * s ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hs _)]
    exact h_s_half
  have h_num_le : |s - 2 * t ^ 2 * deltaBeta β ^ 2| ≤ s := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have : t ^ 2 * deltaBeta β ^ 2 ≤ s := by linarith [sq_nonneg ‖x - xi k t β j‖]
      linarith
    · linarith [sq_nonneg (t * deltaBeta β)]
  have h_ds_le : |2 * t * deltaBeta β ^ 2 *
      (1 + ⟪x - xi k t β j, xi k t β j⟫_ℝ / (1 - t ^ 2 * deltaBeta β ^ 2))| ≤
      2 * (t * deltaBeta β) * deltaBeta β * (1 + 4 / 3 * s ^ (1 / 2 : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * t * deltaBeta β ^ 2)]
    have hpar : |1 + ⟪x - xi k t β j, xi k t β j⟫_ℝ / (1 - t ^ 2 * deltaBeta β ^ 2)| ≤
        1 + 4 / 3 * s ^ (1 / 2 : ℝ) := by
      have h1sub : 0 < 1 - t ^ 2 * deltaBeta β ^ 2 := by linarith
      calc |1 + ⟪x - xi k t β j, xi k t β j⟫_ℝ / (1 - t ^ 2 * deltaBeta β ^ 2)|
          ≤ |1| + |⟪x - xi k t β j, xi k t β j⟫_ℝ / (1 - t ^ 2 * deltaBeta β ^ 2)| :=
            abs_add_le _ _
        _ = 1 + |⟪x - xi k t β j, xi k t β j⟫_ℝ| * (1 - t ^ 2 * deltaBeta β ^ 2)⁻¹ := by
            rw [abs_one, abs_div, div_eq_mul_inv, abs_of_pos h1sub]
        _ ≤ 1 + s ^ (1 / 2 : ℝ) * (4 / 3 : ℝ) := by gcongr
        _ = 1 + 4 / 3 * s ^ (1 / 2 : ℝ) := by ring
    calc 2 * t * deltaBeta β ^ 2 *
          |1 + ⟪x - xi k t β j, xi k t β j⟫_ℝ / (1 - t ^ 2 * deltaBeta β ^ 2)|
        ≤ 2 * t * deltaBeta β ^ 2 * (1 + 4 / 3 * s ^ (1 / 2 : ℝ)) := by gcongr
      _ = _ := by ring
  have h_t_half : t ^ (-(1 / 2 : ℝ)) = t⁻¹ * t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; norm_num
  have h_s1 : s * s ^ (-(3 / 2 : ℝ)) = s ^ (-(1 / 2 : ℝ)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hs]; norm_num
  have h_s2 : s ^ (-(3 / 2 : ℝ)) = s⁻¹ * s ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one s, ← Real.rpow_add hs]; norm_num
  have h_s3 : s ^ (1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ)) = s ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hs, ← Real.rpow_add hs]; norm_num
  have h_s5 : s * s ^ (-(5 / 2 : ℝ)) = s ^ (-(3 / 2 : ℝ)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hs]; norm_num
  have h_s_inv_td : s ^ (-(3 / 2 : ℝ)) ≤ (t * deltaBeta β)⁻¹ ^ 2 * s ^ (-(1 / 2 : ℝ)) := by
    have h_le_sq : s⁻¹ ≤ ((t * deltaBeta β) ^ 2)⁻¹ :=
      inv_anti₀ (pow_pos htd 2) (by rw [mul_pow]; linarith [sq_nonneg ‖x - xi k t β j‖])
    rw [h_s2, inv_pow]
    exact mul_le_mul_of_nonneg_right h_le_sq (Real.rpow_nonneg hs.le _)
  have h_td_s_inv : (t * deltaBeta β) * deltaBeta β * s ^ (-(3 / 2 : ℝ)) ≤
      t⁻¹ * s ^ (-(1 / 2 : ℝ)) := by
    calc (t * deltaBeta β) * deltaBeta β * s ^ (-(3 / 2 : ℝ))
        ≤ (t * deltaBeta β) * deltaBeta β * ((t * deltaBeta β)⁻¹ ^ 2 * s ^ (-(1 / 2 : ℝ))) := by
          gcongr
      _ = t⁻¹ * s ^ (-(1 / 2 : ℝ)) := by field_simp [ht.ne', hδ.ne']
  have h_td_s12 : (t * deltaBeta β) * deltaBeta β * (s ^ (1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ))) ≤
      deltaBeta β * s ^ (-(1 / 2 : ℝ)) := by
    rw [h_s3]
    calc (t * deltaBeta β) * deltaBeta β * (s ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)))
        = deltaBeta β * ((t * deltaBeta β) * s ^ (-(1 / 2 : ℝ))) * s ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ deltaBeta β * 1 * s ^ (-(1 / 2 : ℝ)) := by gcongr
      _ = _ := by ring
  have h_term1 : |(1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) *
      (s - 2 * t ^ 2 * deltaBeta β ^ 2) * s ^ (-(3 / 2 : ℝ))| ≤
      1 / 2 * t⁻¹ * (t ^ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ))) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (Real.rpow_pos_of_pos ht _), abs_of_pos (Real.rpow_pos_of_pos hs _)]
    calc 1 / 2 * t ^ (-(1 / 2 : ℝ)) * |s - 2 * t ^ 2 * deltaBeta β ^ 2| * s ^ (-(3 / 2 : ℝ))
        ≤ 1 / 2 * t ^ (-(1 / 2 : ℝ)) * s * s ^ (-(3 / 2 : ℝ)) := by gcongr
      _ = 1 / 2 * (t⁻¹ * t ^ (1 / 2 : ℝ)) * (s * s ^ (-(3 / 2 : ℝ))) := by rw [h_t_half]; ring
      _ = 1 / 2 * t⁻¹ * (t ^ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ))) := by rw [h_s1]; ring
  have h_term2 : |t ^ (1 / 2 : ℝ) *
      (2 * t * deltaBeta β ^ 2 *
        (1 + ⟪x - xi k t β j, xi k t β j⟫_ℝ / (1 - t ^ 2 * deltaBeta β ^ 2)) -
        4 * t * deltaBeta β ^ 2) * s ^ (-(3 / 2 : ℝ))| ≤
      (6 * t⁻¹ + 8 / 3 * deltaBeta β) * (t ^ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ))) := by
    have h_diff_le : |2 * t * deltaBeta β ^ 2 *
        (1 + ⟪x - xi k t β j, xi k t β j⟫_ℝ / (1 - t ^ 2 * deltaBeta β ^ 2)) -
        4 * t * deltaBeta β ^ 2| ≤
        6 * (t * deltaBeta β) * deltaBeta β +
          8 / 3 * (t * deltaBeta β) * deltaBeta β * s ^ (1 / 2 : ℝ) := by
      calc |2 * t * deltaBeta β ^ 2 *
            (1 + ⟪x - xi k t β j, xi k t β j⟫_ℝ / (1 - t ^ 2 * deltaBeta β ^ 2)) -
            4 * t * deltaBeta β ^ 2|
          ≤ |2 * t * deltaBeta β ^ 2 *
              (1 + ⟪x - xi k t β j, xi k t β j⟫_ℝ / (1 - t ^ 2 * deltaBeta β ^ 2))| +
              |4 * t * deltaBeta β ^ 2| := abs_sub _ _
        _ ≤ 2 * (t * deltaBeta β) * deltaBeta β * (1 + 4 / 3 * s ^ (1 / 2 : ℝ)) +
              4 * (t * deltaBeta β) * deltaBeta β := by
            rw [abs_of_nonneg (by positivity : 0 ≤ 4 * t * deltaBeta β ^ 2)]
            linarith [h_ds_le]
        _ = _ := by ring
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _),
      abs_of_pos (Real.rpow_pos_of_pos hs _)]
    calc t ^ (1 / 2 : ℝ) *
          |2 * t * deltaBeta β ^ 2 *
            (1 + ⟪x - xi k t β j, xi k t β j⟫_ℝ / (1 - t ^ 2 * deltaBeta β ^ 2)) -
            4 * t * deltaBeta β ^ 2| * s ^ (-(3 / 2 : ℝ))
        ≤ t ^ (1 / 2 : ℝ) *
            (6 * (t * deltaBeta β) * deltaBeta β +
              8 / 3 * (t * deltaBeta β) * deltaBeta β * s ^ (1 / 2 : ℝ)) *
            s ^ (-(3 / 2 : ℝ)) := by gcongr
      _ = t ^ (1 / 2 : ℝ) *
            (6 * ((t * deltaBeta β) * deltaBeta β * s ^ (-(3 / 2 : ℝ))) +
              8 / 3 * ((t * deltaBeta β) * deltaBeta β *
                (s ^ (1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ))))) := by
            ring
      _ ≤ t ^ (1 / 2 : ℝ) * (6 * (t⁻¹ * s ^ (-(1 / 2 : ℝ))) +
            8 / 3 * (deltaBeta β * s ^ (-(1 / 2 : ℝ)))) := by gcongr
      _ = (6 * t⁻¹ + 8 / 3 * deltaBeta β) * (t ^ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ))) := by ring
  have h_term3 : |t ^ (1 / 2 : ℝ) * (s - 2 * t ^ 2 * deltaBeta β ^ 2) *
      (-(3 / 2 : ℝ) * s ^ (-(5 / 2 : ℝ)) * (2 * t * deltaBeta β ^ 2 *
        (1 + ⟪x - xi k t β j, xi k t β j⟫_ℝ / (1 - t ^ 2 * deltaBeta β ^ 2))))| ≤
      (3 * t⁻¹ + 4 * deltaBeta β) * (t ^ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ))) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      abs_of_pos (Real.rpow_pos_of_pos ht _),
      abs_of_pos (Real.rpow_pos_of_pos hs _)]
    have h_mid : s * s ^ (-(5 / 2 : ℝ)) *
        (2 * (t * deltaBeta β) * deltaBeta β * (1 + 4 / 3 * s ^ (1 / 2 : ℝ))) =
        2 * ((t * deltaBeta β) * deltaBeta β * s ^ (-(3 / 2 : ℝ))) +
          8 / 3 * ((t * deltaBeta β) * deltaBeta β * (s ^ (1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ)))) := by
      calc s * s ^ (-(5 / 2 : ℝ)) *
            (2 * (t * deltaBeta β) * deltaBeta β * (1 + 4 / 3 * s ^ (1 / 2 : ℝ)))
          = s ^ (-(3 / 2 : ℝ)) *
              (2 * (t * deltaBeta β) * deltaBeta β * (1 + 4 / 3 * s ^ (1 / 2 : ℝ))) := by
              rw [h_s5]
        _ = _ := by ring
    calc t ^ (1 / 2 : ℝ) *
          |s - 2 * t ^ 2 * deltaBeta β ^ 2| *
          ((3 / 2 : ℝ) * s ^ (-(5 / 2 : ℝ)) * |2 * t * deltaBeta β ^ 2 *
            (1 + ⟪x - xi k t β j, xi k t β j⟫_ℝ / (1 - t ^ 2 * deltaBeta β ^ 2))|)
        ≤ t ^ (1 / 2 : ℝ) * s *
            ((3 / 2 : ℝ) * s ^ (-(5 / 2 : ℝ)) *
              (2 * (t * deltaBeta β) * deltaBeta β * (1 + 4 / 3 * s ^ (1 / 2 : ℝ)))) := by gcongr
      _ = (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) * (s * s ^ (-(5 / 2 : ℝ)) *
            (2 * (t * deltaBeta β) * deltaBeta β * (1 + 4 / 3 * s ^ (1 / 2 : ℝ)))) := by ring
      _ = (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) *
            (2 * ((t * deltaBeta β) * deltaBeta β * s ^ (-(3 / 2 : ℝ))) +
              8 / 3 * ((t * deltaBeta β) * deltaBeta β *
                (s ^ (1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ))))) := by
            rw [h_mid]
      _ ≤ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) * (2 * (t⁻¹ * s ^ (-(1 / 2 : ℝ))) +
            8 / 3 * (deltaBeta β * s ^ (-(1 / 2 : ℝ)))) := by gcongr
      _ = (3 * t⁻¹ + 4 * deltaBeta β) * (t ^ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ))) := by ring
  have h_pref_nn : 0 ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (deltaBeta β) / 2 := by positivity
  have h_comb : |dZ0tj_dt k t β j x| ≤
      (19 / 4 * t⁻¹ + 10 / 3 * deltaBeta β) * Utj k t β j x := by
    rw [dZ0tj_dt_def, abs_mul, abs_of_nonneg h_pref_nn]
    set T1 := (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) *
      (s - 2 * t ^ 2 * deltaBeta β ^ 2) * s ^ (-(3 / 2 : ℝ))
    set T2 := t ^ (1 / 2 : ℝ) *
      (2 * t * deltaBeta β ^ 2 *
        (1 + ⟪x - xi k t β j, xi k t β j⟫_ℝ / (1 - t ^ 2 * deltaBeta β ^ 2)) -
        4 * t * deltaBeta β ^ 2) * s ^ (-(3 / 2 : ℝ))
    set T3 := t ^ (1 / 2 : ℝ) * (s - 2 * t ^ 2 * deltaBeta β ^ 2) *
      (-(3 / 2 : ℝ) * s ^ (-(5 / 2 : ℝ)) * (2 * t * deltaBeta β ^ 2 *
        (1 + ⟪x - xi k t β j, xi k t β j⟫_ℝ / (1 - t ^ 2 * deltaBeta β ^ 2))))
    have htri : |T1 + T2 + T3| ≤ |T1| + |T2| + |T3| := by
      calc |T1 + T2 + T3| ≤ |T1 + T2| + |T3| := abs_add_le _ _
        _ ≤ (|T1| + |T2|) + |T3| := by gcongr; exact abs_add_le _ _
        _ = _ := by ring
    calc (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (deltaBeta β) / 2 * |T1 + T2 + T3|
        ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (deltaBeta β) / 2 * (|T1| + |T2| + |T3|) := by gcongr
      _ ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (deltaBeta β) / 2 *
            ((1 / 2 * t⁻¹ + (6 * t⁻¹ + 8 / 3 * deltaBeta β) + (3 * t⁻¹ + 4 * deltaBeta β)) *
              (t ^ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ)))) := by
            gcongr; linarith [h_term1, h_term2, h_term3]
      _ = (19 / 4 * t⁻¹ + 10 / 3 * deltaBeta β) *
            ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (deltaBeta β) * t ^ (1 / 2 : ℝ) *
              s ^ (-(1 / 2 : ℝ))) := by
            ring
      _ = (19 / 4 * t⁻¹ + 10 / 3 * deltaBeta β) * Utj k t β j x := by
            rw [← Utj_eq_sDistSq ht hβ j x]
  refine h_comb.trans ?_
  have hU_nn := Utj_nonneg ht.le hβ j x
  gcongr <;> linarith [inv_nonneg.mpr ht.le, hδ.le]

private lemma norm_xi_sub_le_of_mem_Icc {k : ℕ} {β c d t₁ t₂ : ℝ} (hc : 0 < c)
    (hβ : β < -Real.sqrt 2) (hdδ : d * deltaBeta β ≤ 1 / 2)
    (ht₁ : t₁ ∈ Icc c d) (ht₂ : t₂ ∈ Icc c d) (j : Fin k) :
    ‖xi k t₁ β j - xi k t₂ β j‖ ≤ 4 / Real.sqrt 3 * d * deltaBeta β ^ 2 * |t₁ - t₂| := by
  have hδ := deltaBeta_pos hβ
  have hd : 0 < d := hc.trans_le (ht₁.1.trans ht₁.2)
  have hdiff_r : |rScale t₁ β - rScale t₂ β| ≤
      2 / Real.sqrt 3 * d * deltaBeta β ^ 2 * |t₁ - t₂| := by
    have h_sum_ge : Real.sqrt 3 ≤ rScale t₁ β + rScale t₂ β := by
      have h_ge (t : ℝ) (ht : t ∈ Icc c d) : Real.sqrt 3 / 2 ≤ rScale t β := by
        have htd : t * deltaBeta β ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_right ht.2 hδ.le).trans hdδ
        have htd_nn : 0 ≤ t * deltaBeta β := mul_nonneg (hc.trans_le ht.1).le hδ.le
        have hsq : t ^ 2 * deltaBeta β ^ 2 ≤ 1 / 4 := by
          have := pow_le_pow_left₀ htd_nn htd 2
          rw [mul_pow] at this; norm_num at this; exact this
        rw [rScale_def, show Real.sqrt 3 / 2 = Real.sqrt (3 / 4) by
          rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith [h_ge t₁ ht₁, h_ge t₂ ht₂]
    have h_sum_pos : 0 < rScale t₁ β + rScale t₂ β := lt_of_lt_of_le (by positivity) h_sum_ge
    have h_sq_diff : (rScale t₁ β - rScale t₂ β) * (rScale t₁ β + rScale t₂ β) =
        -(t₁ + t₂) * (t₁ - t₂) * deltaBeta β ^ 2 := by
      have hsq (t : ℝ) (ht : t ∈ Icc c d) : rScale t β ^ 2 = 1 - t ^ 2 * deltaBeta β ^ 2 := by
        have htd : t * deltaBeta β ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_right ht.2 hδ.le).trans hdδ
        have htd_nn : 0 ≤ t * deltaBeta β := mul_nonneg (hc.trans_le ht.1).le hδ.le
        have hsq' : t ^ 2 * deltaBeta β ^ 2 ≤ 1 / 4 := by
          have := pow_le_pow_left₀ htd_nn htd 2
          rw [mul_pow] at this; norm_num at this; exact this
        rw [rScale_def, Real.sq_sqrt (by linarith)]
      nlinarith [hsq t₁ ht₁, hsq t₂ ht₂]
    have h_eq : |rScale t₁ β - rScale t₂ β| =
        |t₁ + t₂| * deltaBeta β ^ 2 * |t₁ - t₂| / (rScale t₁ β + rScale t₂ β) := by
      have h1 := congrArg abs h_sq_diff
      rw [abs_mul, abs_of_pos h_sum_pos, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg (sq_nonneg (deltaBeta β))] at h1
      rw [eq_div_iff h_sum_pos.ne']; linarith
    rw [h_eq]
    have ht12 : |t₁ + t₂| ≤ 2 * d := by
      rw [abs_of_pos (by linarith [hc.trans_le ht₁.1, hc.trans_le ht₂.1])]
      linarith [ht₁.2, ht₂.2]
    have hinv : (rScale t₁ β + rScale t₂ β)⁻¹ ≤ (Real.sqrt 3)⁻¹ :=
      inv_anti₀ (by positivity) h_sum_ge
    rw [div_eq_mul_inv]
    calc |t₁ + t₂| * deltaBeta β ^ 2 * |t₁ - t₂| * (rScale t₁ β + rScale t₂ β)⁻¹
        ≤ (2 * d) * deltaBeta β ^ 2 * |t₁ - t₂| * (Real.sqrt 3)⁻¹ := by gcongr
      _ = _ := by ring
  rw [xi_eq_rScale_smul_eDir, xi_eq_rScale_smul_eDir, ← sub_smul, norm_smul, norm_eDir, mul_one,
    Real.norm_eq_abs]
  have h1 : 2 / Real.sqrt 3 ≤ 4 / Real.sqrt 3 := by gcongr; norm_num
  have h2 : 0 ≤ d * deltaBeta β ^ 2 * |t₁ - t₂| := by positivity
  calc |rScale t₁ β - rScale t₂ β|
      ≤ 2 / Real.sqrt 3 * d * deltaBeta β ^ 2 * |t₁ - t₂| := hdiff_r
    _ ≤ 4 / Real.sqrt 3 * d * deltaBeta β ^ 2 * |t₁ - t₂| := by nlinarith

/-- Uniform Harnack/domination estimate `U_{t,j}(x) ≤ 2 (d / c)^{3/2} U_{t₀,j}(x)`
for `t, t₀ ∈ [c, d]`. -/
theorem Utj_le_mul_Utj_of_mem_Icc {k : ℕ} {β c d t t₀ : ℝ} (hc : 0 < c)
    (hβ : β < -Real.sqrt 2) (hdδ : d * deltaBeta β ≤ 1 / 2)
    (ht : t ∈ Icc c d) (ht₀ : t₀ ∈ Icc c d) (j : Fin k) (x : EuclideanSpace ℝ (Fin 3)) :
    Utj k t β j x ≤ 2 * (d / c) ^ (3 / 2 : ℝ) * Utj k t₀ β j x := by
  have hδ := deltaBeta_pos hβ
  have htpos : 0 < t := hc.trans_le ht.1
  have ht0pos : 0 < t₀ := hc.trans_le ht₀.1
  have hd : 0 < d := htpos.trans_le ht.2
  have hs := sDistSq_pos htpos hβ j x
  have hs0 := sDistSq_pos ht0pos hβ j x
  set s := t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2
  set s₀ := t₀ ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t₀ β j‖ ^ 2
  have h_dc : 1 ≤ d / c := (one_le_div hc).mpr (ht.1.trans ht.2)
  have h_xi_diff : ‖xi k t₀ β j - xi k t β j‖ ≤ 4 / Real.sqrt 3 * d * deltaBeta β ^ 2 * d := by
    have htdiff : |t₀ - t| ≤ d :=
      abs_le.mpr ⟨by linarith [ht₀.1, ht.2], by linarith [ht₀.2, ht.1]⟩
    calc ‖xi k t₀ β j - xi k t β j‖
        ≤ 4 / Real.sqrt 3 * d * deltaBeta β ^ 2 * |t₀ - t| :=
          norm_xi_sub_le_of_mem_Icc hc hβ hdδ ht₀ ht j
      _ ≤ 4 / Real.sqrt 3 * d * deltaBeta β ^ 2 * d := by gcongr
  have h_norm_x : ‖x - xi k t₀ β j‖ ^ 2 ≤
      2 * ‖x - xi k t β j‖ ^ 2 + 2 * (4 / Real.sqrt 3 * d * deltaBeta β ^ 2 * d) ^ 2 := by
    have htri : ‖x - xi k t₀ β j‖ ≤ ‖x - xi k t β j‖ + ‖xi k t β j - xi k t₀ β j‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_sub_le_norm_sub_add_norm_sub x (xi k t β j) (xi k t₀ β j)
    rw [norm_sub_rev (xi k t β j) (xi k t₀ β j)] at htri
    have hsq1 : ‖x - xi k t₀ β j‖ ^ 2 ≤
        (‖x - xi k t β j‖ + 4 / Real.sqrt 3 * d * deltaBeta β ^ 2 * d) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    linarith [sq_nonneg (‖x - xi k t β j‖ - 4 / Real.sqrt 3 * d * deltaBeta β ^ 2 * d)]
  have h_s0_le : s₀ ≤ 4 * (d / c) ^ 2 * s := by
    have h_t_le : t₀ ^ 2 ≤ (d / c) ^ 2 * t ^ 2 := by
      have : t₀ ≤ (d / c) * t := by
        calc t₀ ≤ d := ht₀.2
          _ = (d / c) * c := by field_simp [hc.ne']
          _ ≤ (d / c) * t := by gcongr; exact ht.1
      nlinarith [pow_le_pow_left₀ ht0pos.le this 2]
    have h_d_le : d ^ 2 ≤ (d / c) ^ 2 * t ^ 2 := by
      have : d ≤ (d / c) * t := by
        calc d = (d / c) * c := by field_simp [hc.ne']
          _ ≤ (d / c) * t := by gcongr; exact ht.1
      nlinarith [pow_le_pow_left₀ hd.le this 2]
    have hdδ2 : d ^ 2 * deltaBeta β ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ (mul_pos hd hδ).le hdδ 2; rw [mul_pow] at this; norm_num at this
      exact this
    have h_const : 2 * (4 / Real.sqrt 3 * d * deltaBeta β ^ 2 * d) ^ 2 ≤
        3 * d ^ 2 * deltaBeta β ^ 2 := by
      have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h_eq : 2 * (4 / Real.sqrt 3 * d * deltaBeta β ^ 2 * d) ^ 2 =
          32 / 3 * (d ^ 2 * deltaBeta β ^ 2) * (d ^ 2 * deltaBeta β ^ 2) := by
        rw [mul_pow, mul_pow, mul_pow, div_pow, h3sq]; ring
      rw [h_eq]
      nlinarith [mul_nonneg (sq_nonneg d) (sq_nonneg (deltaBeta β))]
    have h_t_part :
        t₀ ^ 2 * deltaBeta β ^ 2 + 2 * (4 / Real.sqrt 3 * d * deltaBeta β ^ 2 * d) ^ 2 ≤
          4 * (d / c) ^ 2 * (t ^ 2 * deltaBeta β ^ 2) := by
      nlinarith [sq_nonneg (deltaBeta β)]
    have h_x_part : 2 * ‖x - xi k t β j‖ ^ 2 ≤ 4 * (d / c) ^ 2 * ‖x - xi k t β j‖ ^ 2 := by
      have hdc2 : 1 ≤ (d / c) ^ 2 := one_le_pow₀ h_dc
      nlinarith [sq_nonneg ‖x - xi k t β j‖]
    dsimp only [s₀, s]
    linarith
  have h_s_inv : s ^ (-(1 / 2 : ℝ)) ≤ 2 * (d / c) * s₀ ^ (-(1 / 2 : ℝ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hs0 h_s0_le (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    rw [Real.mul_rpow (by positivity) (by positivity),
      show (4 * (d / c) ^ 2) ^ (-(1 / 2 : ℝ)) = (2 * (d / c))⁻¹ by
        rw [show (4 : ℝ) * (d / c) ^ 2 = (2 * (d / c)) ^ 2 by ring, Real.rpow_neg (by positivity),
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num] at h1
    have hpos2 : 0 < 2 * (d / c) := by positivity
    calc s ^ (-(1 / 2 : ℝ)) = (2 * (d / c)) * ((2 * (d / c))⁻¹ * s ^ (-(1 / 2 : ℝ))) := by
          field_simp [hpos2.ne']
      _ ≤ (2 * (d / c)) * s₀ ^ (-(1 / 2 : ℝ)) := by gcongr
  have h_t_half : t ^ (1 / 2 : ℝ) ≤ (d / c) ^ (1 / 2 : ℝ) * t₀ ^ (1 / 2 : ℝ) := by
    have h1 : t ≤ (d / c) * t₀ := by
      calc t ≤ d := ht.2
        _ = (d / c) * c := by field_simp [hc.ne']
        _ ≤ (d / c) * t₀ := by gcongr; exact ht₀.1
    calc t ^ (1 / 2 : ℝ) ≤ ((d / c) * t₀) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow htpos.le h1 (by norm_num)
      _ = (d / c) ^ (1 / 2 : ℝ) * t₀ ^ (1 / 2 : ℝ) := Real.mul_rpow (by positivity) ht0pos.le
  rw [Utj_eq_sDistSq htpos hβ j x, Utj_eq_sDistSq ht0pos hβ j x]
  have hdc_pow : (d / c) ^ (1 / 2 : ℝ) * (d / c) = (d / c) ^ (3 / 2 : ℝ) := by
    conv_rhs => rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one]
  calc (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (deltaBeta β) * t ^ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ))
      ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (deltaBeta β) *
          ((d / c) ^ (1 / 2 : ℝ) * t₀ ^ (1 / 2 : ℝ)) *
          (2 * (d / c) * s₀ ^ (-(1 / 2 : ℝ))) := by gcongr
    _ = 2 * ((d / c) ^ (1 / 2 : ℝ) * (d / c)) *
          ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (deltaBeta β) * t₀ ^ (1 / 2 : ℝ) *
            s₀ ^ (-(1 / 2 : ℝ))) := by ring
    _ = _ := by rw [hdc_pow]

/-- `5 U_{t,j}⁴ dUtj_dt` belongs to `L^{6/5}(ℝ³)` for `0 < t` and `t δ_β ≤ 1 / 2`. -/
theorem memLp_five_Utj4_dUtj {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1 / 2) (j : Fin k) :
    MemLp (fun x ↦ 5 * Utj k t β j x ^ 4 * dUtj_dt k t β j x)
      (Sobolev.sobolevDualExp 3) volume := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ 5 * Utj k t β j x ^ 4 * dUtj_dt k t β j x) volume := by
    have hU := measurable_Utj k t β j
    have hZ : Measurable (Z0tj k t β j) := by
      have : Z0tj k t β j = fun x ↦ (t * deltaBeta β) ^ (-(1 / 2 : ℝ)) *
          Z0 ((t * deltaBeta β)⁻¹ • (x - xi k t β j)) := by
        funext x; rw [Z0tj_def, Z0Bubble_def]
      rw [this]; simp_rw [Z0_def]; fun_prop
    have hd : Measurable (dUtj_dt k t β j) := by
      have : dUtj_dt k t β j = fun x ↦
          t⁻¹ * Z0tj k t β j x -
            (3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β /
              (1 - t ^ 2 * deltaBeta β ^ 2) *
              ⟪x - xi k t β j, xi k t β j⟫_ℝ /
              (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (3 / 2 : ℝ) := rfl
      rw [this]
      have hinner : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦
          ⟪x - xi k t β j, xi k t β j⟫_ℝ :=
        ((continuous_id.sub continuous_const).inner continuous_const).measurable
      fun_prop
    exact ((measurable_const.mul (hU.pow_const 4)).mul hd).aestronglyMeasurable
  have hdom := (memLp_Utj_pow_five ht hβ j).const_mul (5 * (1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β))
  refine memLp_dual_of_le_abs hdom hmeas (ae_of_all _ fun x ↦ ?_)
  have hU_nn := Utj_nonneg ht.le hβ j x
  have hδ := deltaBeta_pos hβ
  have hC_nn : 0 ≤ 5 * (1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β) := by positivity
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5),
    abs_of_nonneg (pow_nonneg hU_nn 4), abs_mul, abs_of_nonneg hC_nn,
    abs_of_nonneg (pow_nonneg hU_nn 5)]
  calc 5 * Utj k t β j x ^ 4 * |dUtj_dt k t β j x|
      ≤ 5 * Utj k t β j x ^ 4 * ((1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β) * Utj k t β j x) := by
        gcongr; exact abs_dUtj_dt_le ht hβ htδ j x
    _ = 5 * (1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β) * Utj k t β j x ^ 5 := by ring

/-- `5 (4 U_{t,j}³ dUtj_dt Z0tj + U_{t,j}⁴ dZ0tj_dt)` belongs to `L^{6/5}(ℝ³)`. -/
theorem memLp_five_dZkt_rhs {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1 / 2) (j : Fin k) :
    MemLp (fun x ↦ 5 * (4 * Utj k t β j x ^ 3 * dUtj_dt k t β j x * Z0tj k t β j x +
        Utj k t β j x ^ 4 * dZ0tj_dt k t β j x))
      (Sobolev.sobolevDualExp 3) volume := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ 5 * (4 * Utj k t β j x ^ 3 * dUtj_dt k t β j x * Z0tj k t β j x +
        Utj k t β j x ^ 4 * dZ0tj_dt k t β j x)) volume := by
    have hU := measurable_Utj k t β j
    have hZ : Measurable (Z0tj k t β j) := by
      have : Z0tj k t β j = fun x ↦ (t * deltaBeta β) ^ (-(1 / 2 : ℝ)) *
          Z0 ((t * deltaBeta β)⁻¹ • (x - xi k t β j)) := by
        funext x; rw [Z0tj_def, Z0Bubble_def]
      rw [this]; simp_rw [Z0_def]; fun_prop
    have hinner : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦
        ⟪x - xi k t β j, xi k t β j⟫_ℝ :=
      ((continuous_id.sub continuous_const).inner continuous_const).measurable
    have hdU : Measurable (dUtj_dt k t β j) := by
      have : dUtj_dt k t β j = fun x ↦
          t⁻¹ * Z0tj k t β j x -
            (3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β /
              (1 - t ^ 2 * deltaBeta β ^ 2) *
              ⟪x - xi k t β j, xi k t β j⟫_ℝ /
              (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (3 / 2 : ℝ) := rfl
      rw [this]; fun_prop
    have hdZ : Measurable (dZ0tj_dt k t β j) := by
      have : dZ0tj_dt k t β j = fun x ↦
          (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (deltaBeta β) / 2 *
            (1 / 2 * t ^ (-(1 / 2 : ℝ)) *
                ((t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) - 2 * t ^ 2 * deltaBeta β ^ 2) *
                (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(3 / 2 : ℝ)) +
              t ^ (1 / 2 : ℝ) *
                (2 * t * deltaBeta β ^ 2 *
                  (1 + ⟪x - xi k t β j, xi k t β j⟫_ℝ / (1 - t ^ 2 * deltaBeta β ^ 2)) -
                  4 * t * deltaBeta β ^ 2) *
                (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(3 / 2 : ℝ)) +
              t ^ (1 / 2 : ℝ) *
                ((t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) - 2 * t ^ 2 * deltaBeta β ^ 2) *
                (-(3 / 2 : ℝ) *
                  (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(5 / 2 : ℝ)) *
                  (2 * t * deltaBeta β ^ 2 *
                    (1 + ⟪x - xi k t β j, xi k t β j⟫_ℝ / (1 - t ^ 2 * deltaBeta β ^ 2))))) := rfl
      rw [this]; fun_prop
    fun_prop
  have hδ := deltaBeta_pos hβ
  let C := 5 * (2 * (1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β) + (5 * t⁻¹ + 4 * deltaBeta β))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine memLp_dual_of_le_abs ((memLp_Utj_pow_five ht hβ j).const_mul C) hmeas
    (ae_of_all _ fun x ↦ ?_)
  have hU_nn := Utj_nonneg ht.le hβ j x
  have htd := mul_pos ht hδ
  have hz : |Z0tj k t β j x| ≤ (1 / 2 : ℝ) * Utj k t β j x := by
    rw [Z0tj_def, Utj_def]; exact abs_Z0Bubble_le_half_bubble htd.le _ x
  have hdu := abs_dUtj_dt_le ht hβ htδ j x
  have hdz := abs_dZ0tj_dt_le ht hβ htδ j x
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_mul, abs_of_nonneg hC,
    abs_of_nonneg (pow_nonneg hU_nn 5)]
  have h1 : |4 * Utj k t β j x ^ 3 * dUtj_dt k t β j x * Z0tj k t β j x| ≤
      2 * (1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β) * Utj k t β j x ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_nonneg (pow_nonneg hU_nn 3)]
    calc 4 * Utj k t β j x ^ 3 * |dUtj_dt k t β j x| * |Z0tj k t β j x|
        ≤ 4 * Utj k t β j x ^ 3 * ((1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β) * Utj k t β j x) *
            ((1 / 2 : ℝ) * Utj k t β j x) := by gcongr
      _ = 2 * (1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β) * Utj k t β j x ^ 5 := by ring
  have h2 : |Utj k t β j x ^ 4 * dZ0tj_dt k t β j x| ≤
      (5 * t⁻¹ + 4 * deltaBeta β) * Utj k t β j x ^ 5 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hU_nn 4)]
    calc Utj k t β j x ^ 4 * |dZ0tj_dt k t β j x|
        ≤ Utj k t β j x ^ 4 * ((5 * t⁻¹ + 4 * deltaBeta β) * Utj k t β j x) := by gcongr
      _ = (5 * t⁻¹ + 4 * deltaBeta β) * Utj k t β j x ^ 5 := by ring
  calc 5 * |4 * Utj k t β j x ^ 3 * dUtj_dt k t β j x * Z0tj k t β j x +
          Utj k t β j x ^ 4 * dZ0tj_dt k t β j x|
      ≤ 5 * (|4 * Utj k t β j x ^ 3 * dUtj_dt k t β j x * Z0tj k t β j x| +
          |Utj k t β j x ^ 4 * dZ0tj_dt k t β j x|) := by gcongr; exact abs_add_le _ _
    _ ≤ 5 * (2 * (1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β) * Utj k t β j x ^ 5 +
          (5 * t⁻¹ + 4 * deltaBeta β) * Utj k t β j x ^ 5) := by gcongr
    _ = C * Utj k t β j x ^ 5 := by dsimp only [C]; ring

end Papers.arxiv_2411_07951
