module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruderman, Denis Efimov,
   "Non-overshooting continuous in convergence sliding mode control of second-order systems",
   arXiv:2406.14000 (v1), https://arxiv.org/abs/2406.14000. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14000.Lyapunov

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.SqrtDissipation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Auxiliary System \eqref{eq:aux}: Well-Posedness, Invariance, and Appendix Lemma (`lem:aux`)

Global Carathéodory well-posedness, forward invariance of $\mathcal{X}$ and $\mathbb{X}$, and
uniform global asymptotic stability (Appendix Lemma `lem:aux`) of the time-scaled auxiliary system
\eqref{eq:aux} for `arXiv:2406.14000v1` (Section 3.1 Properties 1–3, L356–368; Appendix
`eq:aux`/`lem:aux`/`eq:cond_gamma`, L829–917).

## Main declarations

- `axisAuxSol`, `isAuxSol_axisAuxSol`: exact closed-form solution on $\mathcal{X} = \{x_1 = 0\}$.
- `auxSol_unique`, `auxSol_mem_axisZeroSet`, `auxSol_eq_axisAuxSol`, `auxSol_coord0_ne_zero`,
  `auxSol_coord0_pos`, `auxSol_coord0_neg`, `auxSol_mem_stateDomain`: uniqueness and invariance.
- `exists_auxSol`, `aux_wellPosed`: global existence on $[0, \infty)$ for $0 \le D < \gamma$.
- `auxDecayRate`, `lyapV_aux_le_decay`, `auxUGASBound`, `isClassKL_auxUGASBound`,
  `auxSol_norm_le_auxUGASBound`, `aux_origin_ugas`: Appendix Lemma `lem:aux` UGAS.

## Source correspondence

- `LAST_version_for_Arxiv.tex` (`arXiv:2406.14000v1`):
  Section 3.1 Properties 1–3 (L356–368); Appendix eq. \eqref{eq:aux}, Lemma `lem:aux`, and
  eq. \eqref{eq:cond_gamma} (L829–917).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped Topology

namespace Papers.arxiv_2406_14000

/-! ## 1. Clamped Carathéodory Auxiliary Field and Global Gluing -/

section ClampedCaratheodory

private def clampCoord (R u : ℝ) : ℝ := max (-R) (min R u)

private lemma abs_clampCoord_le {R : ℝ} (hR : 0 ≤ R) (u : ℝ) : |clampCoord R u| ≤ R := by
  rw [clampCoord, abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampCoord_eq_self {R u : ℝ} (hu : |u| ≤ R) : clampCoord R u = u := by
  rw [abs_le] at hu; rw [clampCoord, min_eq_right hu.2, max_eq_right hu.1]

private lemma abs_clampCoord_sub_le (R u v : ℝ) :
    |clampCoord R u - clampCoord R v| ≤ |u - v| := by
  have h1 : |max (-R) (min R u) - max (-R) (min R v)| ≤ |min R u - min R v| := by
    simpa [max_comm] using abs_max_sub_max_le_abs (min R u) (min R v) (-R)
  have hmin : ∀ x : ℝ, min R x = -max (-R) (-x) := fun x ↦ by
    simp only [min_def, max_def]; split_ifs <;> linarith
  have h2 : |min R u - min R v| ≤ |u - v| := by
    rw [hmin u, hmin v, neg_sub_neg, abs_sub_comm]
    have h := abs_max_sub_max_le_abs (-u) (-v) (-R)
    rw [max_comm (-u), max_comm (-v)] at h
    exact h.trans_eq (by rw [show -u - -v = -(u - v) by ring, abs_neg])
  exact h1.trans h2

private lemma abs_abs_mul_sub_le (a b c d : ℝ) {R : ℝ} (hb : |b| ≤ R) (hc : |c| ≤ R) :
    |(|a|) * b - (|c|) * d| ≤ R * (|a - c| + |b - d|) := by
  rw [show |a| * b - |c| * d = (|a| - |c|) * b + |c| * (b - d) by ring]
  calc |(|a| - |c|) * b + |c| * (b - d)|
      ≤ |(|a| - |c|) * b| + |(|c|) * (b - d)| := abs_add_le _ _
    _ = |(|a|) - (|c|)| * |b| + |c| * |b - d| := by rw [abs_mul, abs_mul, abs_abs]
    _ ≤ |a - c| * R + R * |b - d| := add_le_add
        (mul_le_mul (abs_abs_sub_abs_le_abs_sub a c) hb (abs_nonneg _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
    _ = R * (|a - c| + |b - d|) := by ring

private def clampedAuxField (R γ D : ℝ) (d : ℝ → ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  auxField γ (clampDist D d) τ (vec2 (clampCoord R (x 0)) (clampCoord R (x 1)))

private lemma clampedAuxField_eq_auxField {R γ D : ℝ} {d : ℝ → ℝ} {τ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (h0 : |x 0| ≤ R) (h1 : |x 1| ≤ R) :
    clampedAuxField R γ D d τ x = auxField γ (clampDist D d) τ x := by
  rw [clampedAuxField, clampCoord_eq_self h0, clampCoord_eq_self h1, vec2_eta]

private lemma norm_clampedAuxField_sub_le {R γ D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D)
    (d : ℝ → ℝ) (τ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖clampedAuxField R γ D d τ x - clampedAuxField R γ D d τ y‖ ≤
      (4 * R + |γ| + D) * ‖x - y‖ := by
  set u₁ := clampCoord R (x 0); set u₂ := clampCoord R (x 1)
  set v₁ := clampCoord R (y 0); set v₂ := clampCoord R (y 1); set c := clampDist D d τ
  have hd0 : |u₁ - v₁| ≤ ‖x - y‖ :=
    (abs_clampCoord_sub_le R (x 0) (y 0)).trans (by simpa using abs_coord0_le_norm (x - y))
  have hd1 : |u₂ - v₂| ≤ ‖x - y‖ :=
    (abs_clampCoord_sub_le R (x 1) (y 1)).trans (by simpa using abs_coord1_le_norm (x - y))
  have hp0 : |(|u₁|) * u₂ - (|v₁|) * v₂| ≤ 2 * R * ‖x - y‖ := by
    have h := abs_abs_mul_sub_le u₁ u₂ v₁ v₂
      (abs_clampCoord_le hR (x 1)) (abs_clampCoord_le hR (y 0))
    linarith [mul_le_mul_of_nonneg_left (add_le_add hd0 hd1) hR]
  have hp1 : |(|u₂|) * u₂ - (|v₂|) * v₂| ≤ 2 * R * ‖x - y‖ := by
    have h := abs_abs_mul_sub_le u₂ u₂ v₂ v₂
      (abs_clampCoord_le hR (x 1)) (abs_clampCoord_le hR (y 1))
    linarith [mul_le_mul_of_nonneg_left (add_le_add hd1 hd1) hR]
  have hc0 : |(clampedAuxField R γ D d τ x - clampedAuxField R γ D d τ y) 0| ≤
      2 * R * ‖x - y‖ := by
    simpa only [PiLp.sub_apply, clampedAuxField, auxField_coord0, vec2_coord0, vec2_coord1]
      using hp0
  have hc1 : |(clampedAuxField R γ D d τ x - clampedAuxField R γ D d τ y) 1| ≤
      (|γ| + 2 * R + D) * ‖x - y‖ := by
    rw [show (clampedAuxField R γ D d τ x - clampedAuxField R γ D d τ y) 1 =
        (-γ * (u₁ - v₁) - (|u₂| * u₂ - |v₂| * v₂)) + (|u₁| - |v₁|) * c by
      simp only [PiLp.sub_apply, clampedAuxField, auxField_coord1, vec2_coord0, vec2_coord1]; ring]
    have habs0 : |(|u₁|) - (|v₁|)| ≤ ‖x - y‖ := (abs_abs_sub_abs_le_abs_sub u₁ v₁).trans hd0
    have h1 := abs_add_le (-γ * (u₁ - v₁) - (|u₂| * u₂ - |v₂| * v₂)) ((|u₁| - |v₁|) * c)
    have h2 := abs_sub (-γ * (u₁ - v₁)) (|u₂| * u₂ - |v₂| * v₂)
    rw [abs_mul, abs_neg] at h2; rw [abs_mul] at h1
    have hγm := mul_le_mul_of_nonneg_left hd0 (abs_nonneg γ)
    have hcm := mul_le_mul habs0 (abs_clampDist_le hD d τ) (abs_nonneg _) (norm_nonneg _)
    linarith
  linarith [norm_le_abs_add_abs (clampedAuxField R γ D d τ x - clampedAuxField R γ D d τ y)]

private lemma clampedAuxField_isCaratheodoryLipschitzOn (γ : ℝ) {R D T : ℝ} {d : ℝ → ℝ}
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hT : 0 ≤ T) (hd : IsBoundedDisturbance D d) :
    ODE.IsCaratheodoryLipschitzOn (clampedAuxField R γ D d) 0 T (fun _ ↦ 4 * R + |γ| + D) := by
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  refine ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ by positivity, fun x ↦ ?_, ?_,
    Eventually.of_forall fun τ z y ↦ norm_clampedAuxField_sub_le hR hD d τ z y⟩
  · set a := clampCoord R (x 0); set b := clampCoord R (x 1)
    let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ vec2 (|a| * b) (-γ * a - |b| * b + |a| * r)
    have hg_cont : Continuous g := by
      rw [← continuousOn_univ, continuousOn_euclidean2_iff]
      refine ⟨continuousOn_const, ?_⟩
      rw [show (fun r : ℝ ↦ g r 1) = fun r ↦ -γ * a - |b| * b + |a| * r by ext r; simp [g]]
      exact Continuous.continuousOn (by fun_prop)
    rw [show (fun τ ↦ clampedAuxField R γ D d τ x) = g ∘ clampDist D d by
      ext τ i; fin_cases i <;> simp [clampedAuxField, auxField_def, g, a, b]]
    exact hg_cont.comp_aestronglyMeasurable ((hd.clampDist hD).1.mono_set Icc_subset_Ici_self)
  · rw [show (fun τ ↦ clampedAuxField R γ D d τ 0) = fun _ ↦ 0 from funext fun τ ↦ by
      rw [clampedAuxField_eq_auxField (by simpa using hR) (by simpa using hR), auxField_zero]]
    exact integrableOn_zero

private noncomputable def clampedAuxSol (γ : ℝ) {R D : ℝ} {d : ℝ → ℝ}
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hd : IsBoundedDisturbance D d)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (clampedAuxField_isCaratheodoryLipschitzOn γ hR hD
    (Nat.cast_nonneg (Nat.ceil (max τ 0) + 1)) hd).forwardSol x₀ τ

private lemma clampedAuxSol_eq_forwardSol (γ : ℝ) {R D : ℝ} {d : ℝ → ℝ}
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hd : IsBoundedDisturbance D d)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {T : ℝ} (hT : 0 ≤ T) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    clampedAuxSol γ hR hD hd x₀ τ =
      (clampedAuxField_isCaratheodoryLipschitzOn γ hR hD hT hd).forwardSol x₀ τ := by
  set N : ℕ := Nat.ceil (max τ 0) + 1
  have hτN : τ ≤ (N : ℝ) := by
    have := (le_max_left τ 0).trans (Nat.le_ceil (max τ 0)); push_cast [N]; linarith
  have hagree : ∀ {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B),
      EqOn ((clampedAuxField_isCaratheodoryLipschitzOn γ hR hD (hA.trans hAB) hd).forwardSol x₀)
        ((clampedAuxField_isCaratheodoryLipschitzOn γ hR hD hA hd).forwardSol x₀) (Icc 0 A) := by
    intro A B hA hAB
    have hfB := clampedAuxField_isCaratheodoryLipschitzOn γ hR hD (hA.trans hAB) hd
    exact (clampedAuxField_isCaratheodoryLipschitzOn γ hR hD hA
      hd).eqOn_forwardSol_of_eq_add_intervalIntegral
      ((hfB.continuousOn_forwardSol x₀).mono (Icc_subset_Icc_right hAB))
      (fun t ht ↦ hfB.forwardSol_eq_add_intervalIntegral x₀ t ⟨ht.1, ht.2.trans hAB⟩)
  change (clampedAuxField_isCaratheodoryLipschitzOn γ hR hD (Nat.cast_nonneg N) hd).forwardSol
    x₀ τ = _
  rcases le_total (N : ℝ) T with hle | hle
  · exact (hagree (Nat.cast_nonneg N) hle ⟨hτ.1, hτN⟩).symm
  · exact hagree hT hle hτ

private lemma continuousOn_clampedAuxSol (γ : ℝ) {R D : ℝ} {d : ℝ → ℝ}
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hd : IsBoundedDisturbance D d)
    (x₀ : EuclideanSpace ℝ (Fin 2)) : ContinuousOn (clampedAuxSol γ hR hD hd x₀) (Ici 0) := by
  intro τ hτ
  have hT : 0 ≤ τ + 1 := by linarith [mem_Ici.mp hτ]
  have hf := clampedAuxField_isCaratheodoryLipschitzOn γ hR hD hT hd
  have heq : EqOn (clampedAuxSol γ hR hD hd x₀) (hf.forwardSol x₀) (Icc 0 (τ + 1)) :=
    fun s hs ↦ clampedAuxSol_eq_forwardSol γ hR hD hd x₀ hT hs
  have hcont := (hf.continuousOn_forwardSol x₀ τ ⟨mem_Ici.mp hτ, by linarith⟩).congr heq
    (heq ⟨mem_Ici.mp hτ, by linarith⟩)
  have hnhds : Icc 0 (τ + 1) ∈ 𝓝[Ici 0] τ :=
    mem_nhdsWithin.mpr ⟨Iio (τ + 1), isOpen_Iio, by simp, fun _ ⟨h1, h2⟩ ↦ ⟨h2, le_of_lt h1⟩⟩
  exact (continuousWithinAt_inter' hnhds).mp (hcont.mono inter_subset_right)

end ClampedCaratheodory

/-! ## 2. Exact Axis Solution on $\mathcal{X} = \{x_1 = 0\}$ -/

section AxisSolution

/-- Exact closed-form solution of \eqref{eq:aux} on the invariant axis
$\mathcal{X} = \{x_1 = 0\}$ starting from `(0, x₂₀)ᵀ`. -/
noncomputable def axisAuxSol (x₂₀ τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 0 (x₂₀ / (1 + |x₂₀| * τ))

/-- Definitional unfolding of `axisAuxSol`. -/
theorem axisAuxSol_def (x₂₀ τ : ℝ) :
    axisAuxSol x₂₀ τ = vec2 0 (x₂₀ / (1 + |x₂₀| * τ)) := rfl

/-- Initial value of `axisAuxSol`. -/
@[simp, grind =]
theorem axisAuxSol_zero (x₂₀ : ℝ) : axisAuxSol x₂₀ 0 = vec2 0 x₂₀ := by simp [axisAuxSol_def]

/-- First coordinate of `axisAuxSol` vanishes identically. -/
@[simp, grind =]
theorem axisAuxSol_coord0 (x₂₀ τ : ℝ) : axisAuxSol x₂₀ τ 0 = 0 := by simp [axisAuxSol_def]

/-- Second coordinate of `axisAuxSol`. -/
@[simp, grind =]
theorem axisAuxSol_coord1 (x₂₀ τ : ℝ) : axisAuxSol x₂₀ τ 1 = x₂₀ / (1 + |x₂₀| * τ) := by
  simp [axisAuxSol_def]

/-- For any gain `γ`, disturbance `d`, and initial velocity `x₂₀`, `axisAuxSol x₂₀` is a global
solution of \eqref{eq:aux} starting at `vec2 0 x₂₀`. -/
theorem isAuxSol_axisAuxSol (γ : ℝ) (d : ℝ → ℝ) (x₂₀ : ℝ) :
    IsAuxSol γ d (vec2 0 x₂₀) (axisAuxSol x₂₀) := by
  have hden : ∀ τ ≥ (0 : ℝ), 0 < 1 + |x₂₀| * τ := fun τ hτ ↦ by positivity
  have hc1 : ContinuousOn (fun τ : ℝ ↦ x₂₀ / (1 + |x₂₀| * τ)) (Ici 0) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun τ hτ ↦ (hden τ hτ).ne'
  have hderiv : ∀ τ ≥ (0 : ℝ),
      HasDerivAt (axisAuxSol x₂₀) (auxField γ d τ (axisAuxSol x₂₀ τ)) τ := fun τ hτ ↦ by
    have hpos := hden τ hτ
    rw [hasDerivAt_euclidean2_iff]
    refine ⟨by simpa using hasDerivAt_const τ (0 : ℝ), ?_⟩
    have hd_den : HasDerivAt (fun s : ℝ ↦ 1 + |x₂₀| * s) |x₂₀| τ := by
      simpa only [mul_one, id_eq] using ((hasDerivAt_id τ).const_mul |x₂₀|).const_add 1
    have hd_div : HasDerivAt (fun s : ℝ ↦ x₂₀ / (1 + |x₂₀| * s))
        (x₂₀ * (-|x₂₀| / (1 + |x₂₀| * τ) ^ 2)) τ := by
      simpa only [div_eq_mul_inv] using (hd_den.fun_inv hpos.ne').const_mul x₂₀
    refine hd_div.congr_deriv ?_
    simp only [auxField_coord1, axisAuxSol_coord0, axisAuxSol_coord1, mul_zero, abs_zero,
      zero_mul, zero_sub, add_zero, abs_div, abs_of_pos hpos]
    field_simp [hpos.ne']
  rw [isAuxSol_iff, ODE.isNonautDiffInclusionSolFrom_iff]
  refine ⟨axisAuxSol_zero x₂₀, continuousOn_euclidean2_iff.mpr ⟨continuousOn_const, hc1⟩,
    fun T hT ↦ ?_⟩
  rw [ODE.isNonautDiffInclusionSolOn_iff]
  have hv_cont : ContinuousOn (fun τ ↦ auxField γ d τ (axisAuxSol x₂₀ τ)) (Icc 0 T) := by
    rw [continuousOn_euclidean2_iff]
    refine ⟨by simpa [auxField_coord0] using continuousOn_const, ?_⟩
    have h1 : ContinuousOn (fun τ ↦ x₂₀ / (1 + |x₂₀| * τ)) (Icc 0 T) := hc1.mono Icc_subset_Ici_self
    exact (h1.abs.mul h1).neg.congr fun τ _ ↦ by simp [auxField_coord1]
  refine ⟨_, hv_cont.intervalIntegrable_of_Icc hT.le, fun τ hτ ↦ ?_,
    Eventually.of_forall fun _ ↦ mem_singleton _⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hderiv s (uIcc_of_le hτ.1 ▸ hs).1)
    ((hv_cont.mono (Icc_subset_Icc_right hτ.2)).intervalIntegrable_of_Icc hτ.1), add_sub_cancel]

end AxisSolution

/-! ## 3. Global Uniqueness and Forward Invariance of $\mathcal{X}$ and $\mathbb{X}$ -/

section UniquenessAndInvariance

private lemma isAuxSol_eq_add_intervalIntegral_clamped {γ D R T : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hT : 0 < T) (hd : IsBoundedDisturbance D d) (hx : IsAuxSol γ d x₀ x)
    (hbdd : ∀ τ ∈ Icc 0 T, ‖x τ‖ ≤ R) :
    ∀ τ ∈ Icc 0 T, x τ = x₀ + ∫ s in (0 : ℝ)..τ, clampedAuxField R γ D d s (x s) := by
  obtain ⟨v, _, hrep, hae⟩ := ODE.isNonautDiffInclusionSolOn_iff.mp
    ((ODE.isNonautDiffInclusionSolFrom_iff.mp (isAuxSol_iff.mp hx).2).2 T hT)
  have hd_eq : d =ᵐ[volume.restrict (Icc 0 T)] clampDist D d :=
    ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self (hd.ae_eq_clampDist hD)
  have hae_eq : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), v s = clampedAuxField R γ D d s (x s) := by
    filter_upwards [hae, hd_eq, ae_restrict_mem measurableSet_Icc] with s hsv hsd hs
    rw [mem_singleton_iff.mp hsv,
      clampedAuxField_eq_auxField ((abs_coord0_le_norm (x s)).trans (hbdd s hs))
        ((abs_coord1_le_norm (x s)).trans (hbdd s hs))]
    ext i; fin_cases i <;> simp [auxField_def, hsd]
  intro τ hτ
  rw [hrep τ hτ, hx.init]
  congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_eq] with s hs hsu
  rw [uIoc_of_le hτ.1] at hsu; exact hs ⟨hsu.1.le, hsu.2.trans hτ.2⟩

/-- Global uniqueness of Carathéodory solutions of \eqref{eq:aux} on `[0, ∞)` for any bounded
disturbance `IsBoundedDisturbance D d` (`0 ≤ D`). -/
theorem auxSol_unique {γ D : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x y : ℝ → EuclideanSpace ℝ (Fin 2)} (hD : 0 ≤ D) (hd : IsBoundedDisturbance D d)
    (hx : IsAuxSol γ d x₀ x) (hy : IsAuxSol γ d x₀ y) : ∀ τ ≥ 0, x τ = y τ := by
  intro τ hτ
  set T : ℝ := τ + 1
  have hT : 0 < T := by linarith
  have hxc : ContinuousOn x (Icc 0 T) := hx.continuousOn.mono Icc_subset_Ici_self
  have hyc : ContinuousOn y (Icc 0 T) := hy.continuousOn.mono Icc_subset_Ici_self
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hyc
  set R : ℝ := max 0 (max Mx My)
  have hf := clampedAuxField_isCaratheodoryLipschitzOn γ (le_max_left 0 (max Mx My)) hD hT.le hd
  have hxeq := hf.eqOn_forwardSol_of_eq_add_intervalIntegral hxc
    (isAuxSol_eq_add_intervalIntegral_clamped hD hT hd hx
      fun s hs ↦ (hMx s hs).trans ((le_max_left Mx My).trans (le_max_right 0 _)))
  have hyeq := hf.eqOn_forwardSol_of_eq_add_intervalIntegral hyc
    (isAuxSol_eq_add_intervalIntegral_clamped hD hT hd hy
      fun s hs ↦ (hMy s hs).trans ((le_max_right Mx My).trans (le_max_right 0 _)))
  exact (hxeq ⟨hτ, by linarith⟩).trans (hyeq ⟨hτ, by linarith⟩).symm

private lemma coord0_integral_of_eq_add_integral {T : ℝ} {x v : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hT : 0 ≤ T) (hv : IntervalIntegrable v volume 0 T)
    (hrep : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, v s)
    (hae : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), v s 0 = |x s 0| * x s 1) :
    ∀ t ∈ Icc 0 T, x t 0 = x 0 0 + ∫ s in (0 : ℝ)..t, |x s 0| * x s 1 := fun t ht ↦ by
  have hv_t := hv.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
  have hproj := ContinuousLinearMap.intervalIntegral_comp_comm
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) hv_t
  have happly := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (hrep t ht)
  simp only [PiLp.add_apply] at happly; rw [happly]
  change x 0 0 + EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) (∫ s in (0 : ℝ)..t, v s) = _
  rw [← hproj]; congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hsu
  rw [uIoc_of_le ht.1] at hsu; exact hs ⟨hsu.1.le, hsu.2.trans ht.2⟩

private lemma coord0_integral_eq_of_isAuxSol {γ T : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsAuxSol γ d x₀ x) (hT : 0 < T) :
    ∀ t ∈ Icc 0 T, x t 0 = x 0 0 + ∫ s in (0 : ℝ)..t, |x s 0| * x s 1 := by
  obtain ⟨v, hv, hrep, hae⟩ := ODE.isNonautDiffInclusionSolOn_iff.mp
    ((ODE.isNonautDiffInclusionSolFrom_iff.mp (isAuxSol_iff.mp hx).2).2 T hT)
  refine coord0_integral_of_eq_add_integral hT.le hv hrep ?_
  filter_upwards [hae] with s hs; rw [mem_singleton_iff.mp hs, auxField_coord0]

private lemma coord0_eq_zero_of_integral_Icc {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx_cont : ContinuousOn x (Icc 0 T)) (hx0 : x 0 0 = 0)
    (hrep : ∀ t ∈ Icc 0 T, x t 0 = x 0 0 + ∫ s in (0 : ℝ)..t, |x s 0| * x s 1) :
    ∀ t ∈ Icc 0 T, x t 0 = 0 := fun t ht ↦ by
  have hc0 := (continuousOn_euclidean2_iff.mp hx_cont).1.abs
  have hc1 := (continuousOn_euclidean2_iff.mp hx_cont).2.abs
  have hgr : ∀ s ∈ Icc 0 T, |x s 0| ≤ 0 + ∫ r in (0 : ℝ)..s, |x r 1| * |x r 0| := fun s hs ↦ by
    rw [zero_add, hrep s hs, hx0, zero_add]
    exact (intervalIntegral.abs_integral_le_integral_abs hs.1).trans_eq
      (intervalIntegral.integral_congr fun r _ ↦ by rw [abs_mul, abs_abs, mul_comm])
  have hle := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hc0
    (hc1.integrableOn_Icc (μ := volume)) (Eventually.of_forall fun _ ↦ abs_nonneg _) hgr t ht
  rw [zero_mul] at hle; exact abs_nonpos_iff.mp hle

private lemma coord0_ne_zero_of_integral_Icc {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx_cont : ContinuousOn x (Icc 0 T)) (hx0 : x 0 0 ≠ 0)
    (hrep : ∀ t ∈ Icc 0 T, x t 0 = x 0 0 + ∫ s in (0 : ℝ)..t, |x s 0| * x s 1) :
    ∀ t ∈ Icc 0 T, x t 0 ≠ 0 := fun t ht hzt ↦ by
  have hc0 := ((continuousOn_euclidean2_iff.mp hx_cont).1.mono (Icc_subset_Icc_right ht.2)).abs
  have hc1 := ((continuousOn_euclidean2_iff.mp hx_cont).2.mono (Icc_subset_Icc_right ht.2)).abs
  have hpc := (continuousOn_euclidean2_iff.mp hx_cont).1.abs.mul
    (continuousOn_euclidean2_iff.mp hx_cont).2
  have hgr : ∀ s ∈ Icc 0 t, |x s 0| ≤ 0 + ∫ r in s..t, |x r 1| * |x r 0| := fun s hs ↦ by
    have hsplit : (∫ r in (0 : ℝ)..s, |x r 0| * x r 1) +
        (∫ r in s..t, |x r 0| * x r 1) = ∫ r in (0 : ℝ)..t, |x r 0| * x r 1 :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hpc.mono (Icc_subset_Icc_right (hs.2.trans ht.2))).intervalIntegrable_of_Icc hs.1)
        ((hpc.mono (Icc_subset_Icc hs.1 ht.2)).intervalIntegrable_of_Icc hs.2)
    have hsub : x s 0 = -∫ r in s..t, |x r 0| * x r 1 := by
      linarith [hrep s ⟨hs.1, hs.2.trans ht.2⟩, hrep t ht]
    rw [zero_add, hsub, abs_neg]
    exact (intervalIntegral.abs_integral_le_integral_abs hs.2).trans_eq
      (intervalIntegral.integral_congr fun r _ ↦ by rw [abs_mul, abs_abs, mul_comm])
  have hle := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hc0
    (hc1.integrableOn_Icc (μ := volume)) (Eventually.of_forall fun _ ↦ abs_nonneg _) hgr 0
    ⟨le_rfl, ht.1⟩
  rw [zero_mul] at hle; exact hx0 (abs_nonpos_iff.mp hle)

private lemma coord0_pos_of_integral_Icc {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx_cont : ContinuousOn x (Icc 0 T)) (hx0 : 0 < x 0 0)
    (hrep : ∀ t ∈ Icc 0 T, x t 0 = x 0 0 + ∫ s in (0 : ℝ)..t, |x s 0| * x s 1) :
    ∀ t ∈ Icc 0 T, 0 < x t 0 := by
  have hne := coord0_ne_zero_of_integral_Icc hx_cont hx0.ne' hrep
  intro t ht; by_contra hle
  have hc0 := (continuousOn_euclidean2_iff.mp hx_cont).1.mono (Icc_subset_Icc_right ht.2)
  obtain ⟨r, hr, hzr⟩ := intermediate_value_Icc' ht.1 hc0
    ⟨(lt_of_le_of_ne (not_lt.mp hle) (hne t ht)).le, hx0.le⟩
  exact hne r ⟨hr.1, hr.2.trans ht.2⟩ hzr

/-- Every solution of \eqref{eq:aux} starting on $\mathcal{X} = \{x_1 = 0\}$ stays on $\mathcal{X}$
for all $\tau \ge 0$. -/
theorem auxSol_mem_axisZeroSet {γ : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ axisZeroSet) (hx : IsAuxSol γ d x₀ x) :
    ∀ τ ≥ 0, x τ ∈ axisZeroSet := fun τ hτ ↦ by
  rw [mem_axisZeroSet_iff] at hx₀ ⊢
  exact coord0_eq_zero_of_integral_Icc (hx.continuousOn.mono Icc_subset_Ici_self)
    (by rw [hx.init]; exact hx₀) (coord0_integral_eq_of_isAuxSol hx (by linarith : (0 : ℝ) < τ + 1))
    τ ⟨hτ, by linarith⟩

/-- Every solution of \eqref{eq:aux} starting on $\mathcal{X} = \{x_1 = 0\}$ coincides with the
exact closed-form solution `axisAuxSol (x₀ 1)` on `[0, ∞)`. -/
theorem auxSol_eq_axisAuxSol {γ : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ axisZeroSet) (hx : IsAuxSol γ d x₀ x) :
    ∀ τ ≥ 0, x τ = axisAuxSol (x₀ 1) τ := by
  have hzero : ∀ τ ≥ 0, x τ 0 = 0 := fun τ hτ ↦
    mem_axisZeroSet_iff.mp (auxSol_mem_axisZeroSet hx₀ hx τ hτ)
  have hx_zero : IsAuxSol γ (fun _ ↦ 0) x₀ x := by
    rw [isAuxSol_iff, ODE.isNonautDiffInclusionSolFrom_iff]
    refine ⟨hx.init, hx.continuousOn, fun T hT ↦ ?_⟩
    obtain ⟨v, hv, hrep, hae⟩ := ODE.isNonautDiffInclusionSolOn_iff.mp
      ((ODE.isNonautDiffInclusionSolFrom_iff.mp (isAuxSol_iff.mp hx).2).2 T hT)
    refine ODE.isNonautDiffInclusionSolOn_iff.mpr ⟨v, hv, hrep, ?_⟩
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hs hsmem
    rw [mem_singleton_iff] at hs ⊢
    rw [hs]; ext i; fin_cases i <;> simp [auxField_def, hzero s hsmem.1]
  have hx₀_eq : vec2 0 (x₀ 1) = x₀ := by rw [← mem_axisZeroSet_iff.mp hx₀, vec2_eta]
  exact auxSol_unique le_rfl (isBoundedDisturbance_zero le_rfl) hx_zero
    (hx₀_eq ▸ isAuxSol_axisAuxSol γ (fun _ ↦ 0) (x₀ 1))

/-- If a solution of \eqref{eq:aux} starts off $\mathcal{X}$ (`x₀ 0 ≠ 0`), then `x τ 0 ≠ 0` for
all $\tau \ge 0$. -/
theorem auxSol_coord0_ne_zero {γ : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ 0 ≠ 0) (hx : IsAuxSol γ d x₀ x) :
    ∀ τ ≥ 0, x τ 0 ≠ 0 := fun τ hτ ↦
  coord0_ne_zero_of_integral_Icc (hx.continuousOn.mono Icc_subset_Ici_self)
    (by rw [hx.init]; exact hx₀) (coord0_integral_eq_of_isAuxSol hx (by linarith : (0 : ℝ) < τ + 1))
    τ ⟨hτ, by linarith⟩

/-- Strict positivity of `x₁(τ)` is preserved along \eqref{eq:aux}. -/
theorem auxSol_coord0_pos {γ : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hx₀ : 0 < x₀ 0) (hx : IsAuxSol γ d x₀ x) :
    ∀ τ ≥ 0, 0 < x τ 0 := fun τ hτ ↦
  coord0_pos_of_integral_Icc (hx.continuousOn.mono Icc_subset_Ici_self)
    (by rw [hx.init]; exact hx₀) (coord0_integral_eq_of_isAuxSol hx (by linarith : (0 : ℝ) < τ + 1))
    τ ⟨hτ, by linarith⟩

/-- Strict negativity of `x₁(τ)` is preserved along \eqref{eq:aux}. -/
theorem auxSol_coord0_neg {γ : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ 0 < 0) (hx : IsAuxSol γ d x₀ x) :
    ∀ τ ≥ 0, x τ 0 < 0 := fun τ hτ ↦ by
  simpa using auxSol_coord0_pos (by simpa using neg_pos.mpr hx₀) hx.neg τ hτ

/-- Forward invariance of $\mathbb{X} = (\mathbb{R}^2 \setminus \mathcal{X}) \cup \{0\}$ along
\eqref{eq:aux}. -/
theorem auxSol_mem_stateDomain {γ : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ stateDomain) (hx : IsAuxSol γ d x₀ x) :
    ∀ τ ≥ 0, x τ ∈ stateDomain := fun τ hτ ↦ by
  rw [mem_stateDomain_iff] at hx₀ ⊢
  rcases hx₀ with hne | rfl
  · exact Or.inl (auxSol_coord0_ne_zero hne hx τ hτ)
  · right
    rw [auxSol_eq_axisAuxSol (mem_axisZeroSet_iff.mpr rfl) hx τ hτ]
    ext i; fin_cases i <;> simp [axisAuxSol_def]

end UniquenessAndInvariance

/-! ## 4. A Priori $W_+/W_-$ Energy Bound and Global Existence -/

section GlobalExistence

private lemma exists_first_ge {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a < c) (hb : c ≤ f b) :
    ∃ T ∈ Ioc a b, f T = c ∧ ∀ s ∈ Icc a T, f s ≤ c := by
  let S : Set ℝ := {s ∈ Icc a b | c ≤ f s}
  have hS_cl : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_bdd : BddBelow S := ⟨a, fun _ hs ↦ hs.1.1⟩
  set T : ℝ := sInf S
  have hT : T ∈ S := hS_cl.csInf_mem ⟨b, ⟨hab, le_rfl⟩, hb⟩ hS_bdd
  have hTa : a < T := lt_of_le_of_ne hT.1.1 fun h ↦ by linarith [h ▸ hT.2]
  have hlt : ∀ s ∈ Ico a T, f s < c := fun s hs ↦ by
    by_contra h
    exact not_le_of_gt hs.2 (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans hT.1.2⟩, not_lt.mp h⟩)
  have hne : (𝓝[Ico a T] T).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hTa]; infer_instance
  have hleT : f T ≤ c := le_of_tendsto
    ((hf T hT.1).mono fun s (hs : s ∈ Ico a T) ↦ ⟨hs.1, hs.2.le.trans hT.1.2⟩)
    (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt s hs).le)
  exact ⟨T, ⟨hTa, hT.1.2⟩, le_antisymm hleT hT.2,
    fun s hs ↦ hs.2.eq_or_lt.elim (fun h ↦ h ▸ hleT) fun h ↦ (hlt s ⟨hs.1, h⟩).le⟩

private lemma exists_last_le {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ c) (hb : c < f b) :
    ∃ s₀ ∈ Ico a b, f s₀ = c ∧ ∀ s ∈ Icc s₀ b, c ≤ f s := by
  have hmap : MapsTo (fun s ↦ a + b - s) (Icc a b) (Icc a b) :=
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hg : ContinuousOn (fun s ↦ -f (a + b - s)) (Icc a b) :=
    (hf.comp (continuous_const.sub continuous_id).continuousOn hmap).neg
  obtain ⟨T, hT, hTeq, hTle⟩ := exists_first_ge hab hg (c := -c)
    (by simpa [add_sub_cancel_left] using neg_lt_neg hb)
    (by simpa [add_sub_cancel_right] using neg_le_neg ha)
  refine ⟨a + b - T, ⟨by linarith [hT.2], by linarith [hT.1]⟩, by linarith, fun s hs ↦ ?_⟩
  have := hTle (a + b - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simp only [sub_sub_cancel] at this; linarith

private noncomputable def energyW (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  c * x 0 + (1 / 2) * (x 1) ^ 2

private lemma energyW_isAbsolutelyContinuousOn {c a b : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hab : a ≤ b) (hx : ODE.IsAbsolutelyContinuousOn x a b) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ energyW c (x t)) a b := by
  have hsmooth : ContDiff ℝ 1 (energyW c) :=
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))
  exact ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hab
    ((hx.absolutelyContinuousOnInterval hab).comp_of_contDiffAt fun _ _ ↦ hsmooth.contDiffAt)

private lemma hasDerivAt_energyW {c t : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} (hx : HasDerivAt x v t) :
    HasDerivAt (fun s ↦ energyW c (x s)) (c * v 0 + x t 1 * v 1) t := by
  obtain ⟨hd0, hd1⟩ := hasDerivAt_euclidean2_iff.mp hx
  exact ((hd0.const_mul c).add ((hd1.pow 2).const_mul (1 / 2))).congr_deriv (by ring)

private lemma energyW_antitone_pos_vel {γ D T a b : ℝ} {d : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hD : 0 ≤ D) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hx_ac : ODE.IsAbsolutelyContinuousOn x 0 T)
    (hderiv : ∀ᵐ s ∂(volume.restrict (Icc 0 T)),
      HasDerivAt x (auxField γ (clampDist D d) s (x s)) s)
    (hpos : ∀ s ∈ Icc a b, 0 < x s 0) (hvel : ∀ s ∈ Icc a b, 0 ≤ x s 1) :
    energyW (γ - D) (x b) ≤ energyW (γ - D) (x a) := by
  refine ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hab
    (energyW_isAbsolutelyContinuousOn hab (hx_ac.mono ha hab hb)) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha hb) hderiv,
    ae_restrict_mem measurableSet_Icc] with s hds hs
  rw [(hasDerivAt_energyW (c := γ - D) hds).deriv, auxField_coord0, auxField_coord1,
    abs_of_pos (hpos s hs), abs_of_nonneg (hvel s hs)]
  have hc := (abs_le.mp (abs_clampDist_le hD d s)).2
  nlinarith [mul_nonneg (hpos s hs).le (hvel s hs), pow_nonneg (hvel s hs) 3]

private lemma energyW_antitone_neg_vel {γ D T a b : ℝ} {d : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hD : 0 ≤ D) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hx_ac : ODE.IsAbsolutelyContinuousOn x 0 T)
    (hderiv : ∀ᵐ s ∂(volume.restrict (Icc 0 T)),
      HasDerivAt x (auxField γ (clampDist D d) s (x s)) s)
    (hpos : ∀ s ∈ Icc a b, 0 < x s 0) (hvel : ∀ s ∈ Icc a b, x s 1 ≤ 0) :
    energyW (γ + D) (x b) ≤ energyW (γ + D) (x a) := by
  refine ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hab
    (energyW_isAbsolutelyContinuousOn hab (hx_ac.mono ha hab hb)) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha hb) hderiv,
    ae_restrict_mem measurableSet_Icc] with s hds hs
  rw [(hasDerivAt_energyW (c := γ + D) hds).deriv, auxField_coord0, auxField_coord1,
    abs_of_pos (hpos s hs), abs_of_nonpos (hvel s hs)]
  have hc := (abs_le.mp (abs_clampDist_le hD d s)).1
  have h1 := mul_nonpos_of_nonneg_of_nonpos (hpos s hs).le (hvel s hs)
  have h2 : (x s 1) ^ 3 ≤ 0 := by nlinarith [hvel s hs, sq_nonneg (x s 1)]
  nlinarith

private lemma vel_nonpos_of_nonpos {γ D T a b : ℝ} {d : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hD : 0 ≤ D) (hγ : D < γ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hx_cont : ContinuousOn x (Icc 0 T)) (hx_ac : ODE.IsAbsolutelyContinuousOn x 0 T)
    (hderiv : ∀ᵐ s ∂(volume.restrict (Icc 0 T)),
      HasDerivAt x (auxField γ (clampDist D d) s (x s)) s)
    (hpos : ∀ s ∈ Icc 0 T, 0 < x s 0) (hva : x a 1 ≤ 0) : x b 1 ≤ 0 := by
  by_contra hlt
  have hc1 := (continuousOn_euclidean2_iff.mp hx_cont).2.mono (Icc_subset_Icc ha hb)
  obtain ⟨s₀, hs₀, hs₀_zero, hvel_nn⟩ := exists_last_le hab hc1 hva (not_le.mp hlt)
  have hsub : Icc s₀ b ⊆ Icc 0 T := Icc_subset_Icc (ha.trans hs₀.1) hb
  have hc1_ac : ODE.IsAbsolutelyContinuousOn (fun s ↦ x s 1) s₀ b :=
    ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hs₀.2.le
      (((hx_ac.mono (ha.trans hs₀.1) hs₀.2.le hb).absolutelyContinuousOnInterval
        hs₀.2.le).comp_of_contDiffAt
        fun _ _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt)
  have hle_zero : x b 1 ≤ x s₀ 1 := by
    refine ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hs₀.2.le hc1_ac ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hderiv,
      ae_restrict_mem measurableSet_Icc] with s hds hs
    rw [(hasDerivAt_euclidean2_iff.mp hds).2.deriv, auxField_coord1,
      abs_of_pos (hpos s (hsub hs)), abs_of_nonneg (hvel_nn s hs)]
    have hc := (abs_le.mp (abs_clampDist_le hD d s)).2
    nlinarith [hpos s (hsub hs), sq_nonneg (x s 1)]
  linarith [not_le.mp hlt]

private lemma energyW_apriori_bound {γ D T : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : D < γ) (hT : 0 ≤ T) (hx₀ : 0 < x₀ 0) (hinit : x 0 = x₀)
    (hx_cont : ContinuousOn x (Icc 0 T)) (hx_ac : ODE.IsAbsolutelyContinuousOn x 0 T)
    (hderiv : ∀ᵐ s ∂(volume.restrict (Icc 0 T)),
      HasDerivAt x (auxField γ (clampDist D d) s (x s)) s)
    (hpos : ∀ s ∈ Icc 0 T, 0 < x s 0) :
    energyW (γ - D) (x T) ≤ ((γ + D) / (γ - D)) * energyW (γ - D) x₀ := by
  have hγD : 0 < γ - D := sub_pos.mpr hγ
  have hratio : 1 ≤ (γ + D) / (γ - D) := (one_le_div hγD).mpr (by linarith)
  have hWp_le_Wm : ∀ z : EuclideanSpace ℝ (Fin 2), 0 < z 0 →
      energyW (γ - D) z ≤ energyW (γ + D) z := fun z hz ↦ by dsimp only [energyW]; nlinarith
  have hWm_le : ∀ z : EuclideanSpace ℝ (Fin 2),
      energyW (γ + D) z ≤ ((γ + D) / (γ - D)) * energyW (γ - D) z := fun z ↦ by
    dsimp only [energyW]
    have hcancel : ((γ + D) / (γ - D)) * ((γ - D) * z 0) = (γ + D) * z 0 := by
      field_simp [hγD.ne']
    nlinarith [sq_nonneg (z 1)]
  have hWp₀_nn : 0 ≤ energyW (γ - D) x₀ := by
    dsimp only [energyW]; nlinarith [mul_nonneg hγD.le hx₀.le, sq_nonneg (x₀ 1)]
  by_cases hv0 : x₀ 1 ≤ 0
  · have hvel := fun s (hs : s ∈ Icc 0 T) ↦
      vel_nonpos_of_nonpos hD hγ le_rfl hs.1 hs.2 hx_cont hx_ac hderiv hpos (hinit.symm ▸ hv0)
    have hdec := energyW_antitone_neg_vel hD le_rfl hT le_rfl hx_ac hderiv hpos hvel
    rw [hinit] at hdec
    exact (hWp_le_Wm (x T) (hpos T ⟨hT, le_rfl⟩)).trans (hdec.trans (hWm_le x₀))
  · by_cases hall : ∀ s ∈ Icc 0 T, 0 ≤ x s 1
    · have hdec := energyW_antitone_pos_vel hD le_rfl hT le_rfl hx_ac hderiv hpos hall
      rw [hinit] at hdec; exact hdec.trans (by nlinarith)
    · push Not at hall; obtain ⟨t₁, ht₁, hvt₁⟩ := hall
      have hneg_c1 : ContinuousOn (fun s ↦ -x s 1) (Icc 0 t₁) :=
        ((continuousOn_euclidean2_iff.mp hx_cont).2.mono (Icc_subset_Icc_right ht₁.2)).neg
      obtain ⟨sStar, hs, hs0, hsle⟩ := exists_first_ge ht₁.1 hneg_c1 (c := 0)
        (by rw [hinit]; linarith [not_le.mp hv0]) (by linarith)
      have hsT : sStar ≤ T := hs.2.trans ht₁.2
      have hvel1 : ∀ s ∈ Icc 0 sStar, 0 ≤ x s 1 := fun s hsm ↦ by linarith [hsle s hsm]
      have hvel2 : ∀ s ∈ Icc sStar T, x s 1 ≤ 0 := fun s hsm ↦
        vel_nonpos_of_nonpos hD hγ hs.1.le hsm.1 hsm.2 hx_cont hx_ac hderiv hpos (by linarith)
      have hdec1 := energyW_antitone_pos_vel hD le_rfl hs.1.le hsT hx_ac hderiv
        (fun s hsm ↦ hpos s ⟨hsm.1, hsm.2.trans hsT⟩) hvel1
      rw [hinit] at hdec1
      have hdec2 := energyW_antitone_neg_vel hD hs.1.le hsT le_rfl hx_ac hderiv
        (fun s hsm ↦ hpos s ⟨hs.1.le.trans hsm.1, hsm.2⟩) hvel2
      have hstep := mul_le_mul_of_nonneg_left hdec1 (div_nonneg (by linarith : 0 ≤ γ + D) hγD.le)
      exact (hWp_le_Wm (x T) (hpos T ⟨hT, le_rfl⟩)).trans
        (hdec2.trans ((hWm_le (x sStar)).trans hstep))

private lemma exists_auxSol_pos {γ D : ℝ} {d : ℝ → ℝ} (hD : 0 ≤ D) (hγ : D < γ)
    (hd : IsBoundedDisturbance D d) {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : 0 < x₀ 0) :
    ∃ x, IsAuxSol γ d x₀ x := by
  have hγD : 0 < γ - D := sub_pos.mpr hγ
  have hWp₀_nn : 0 ≤ energyW (γ - D) x₀ := by
    dsimp only [energyW]; nlinarith [mul_nonneg hγD.le hx₀.le, sq_nonneg (x₀ 1)]
  set C : ℝ := ((γ + D) / (γ - D)) * energyW (γ - D) x₀
  have hC_nn : 0 ≤ C := mul_nonneg (div_nonneg (by linarith) hγD.le) hWp₀_nn
  set R₀ : ℝ := max (C / (γ - D)) (Real.sqrt (2 * C))
  set R : ℝ := R₀ + 1
  have hR₀_nn : 0 ≤ R₀ := (div_nonneg hC_nn hγD.le).trans (le_max_left _ _)
  have hR_nn : 0 ≤ R := by linarith
  have hratio : 1 ≤ (γ + D) / (γ - D) := (one_le_div hγD).mpr (by linarith)
  have hcoord : ∀ z : EuclideanSpace ℝ (Fin 2), 0 < z 0 → energyW (γ - D) z ≤ C →
      max |z 0| |z 1| ≤ R₀ := fun z hz hWz ↦ max_le
    ((by rw [abs_of_pos hz, le_div_iff₀ hγD]; dsimp only [energyW] at hWz
         nlinarith [sq_nonneg (z 1)] : |z 0| ≤ C / (γ - D)).trans (le_max_left _ _))
    (((Real.le_sqrt (abs_nonneg _) (by positivity)).mpr (by
      rw [sq_abs]; dsimp only [energyW] at hWz; nlinarith [mul_pos hγD hz])).trans
      (le_max_right _ _))
  set x : ℝ → EuclideanSpace ℝ (Fin 2) := clampedAuxSol γ hR_nn hD hd x₀
  have hx_init : x 0 = x₀ := by
    dsimp only [x]
    rw [clampedAuxSol_eq_forwardSol γ hR_nn hD hd x₀ le_rfl ⟨le_rfl, le_rfl⟩,
      ODE.IsCaratheodoryLipschitzOn.forwardSol_initial]
  have hx_cont : ContinuousOn x (Ici 0) := continuousOn_clampedAuxSol γ hR_nn hD hd x₀
  have hUnclamped : ∀ {T : ℝ} (hT : 0 ≤ T), (∀ s ∈ Icc 0 T, max |x s 0| |x s 1| ≤ R) →
      IntegrableOn (fun s ↦ auxField γ (clampDist D d) s (x s)) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, auxField γ (clampDist D d) s (x s) := by
    intro T hT hle
    have hfeq : ∀ s ∈ Icc 0 T,
        clampedAuxField R γ D d s (x s) = auxField γ (clampDist D d) s (x s) := fun s hs ↦
      clampedAuxField_eq_auxField ((le_max_left _ _).trans (hle s hs))
        ((le_max_right _ _).trans (hle s hs))
    have hf := clampedAuxField_isCaratheodoryLipschitzOn γ hR_nn hD hT hd
    refine ⟨(hf.integrableOn_comp (hx_cont.mono Icc_subset_Ici_self)).congr_fun hfeq
      measurableSet_Icc, fun t ht ↦ ?_⟩
    dsimp only [x]
    rw [clampedAuxSol_eq_forwardSol γ hR_nn hD hd x₀ hT ht,
      hf.forwardSol_eq_add_intervalIntegral x₀ t ht]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs' : s ∈ Icc 0 T := ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
    rw [← clampedAuxSol_eq_forwardSol γ hR_nn hD hd x₀ hT hs']; exact hfeq s hs'
  have hstay : ∀ t ≥ 0, max |x t 0| |x t 1| < R := by
    by_contra hnot; push Not at hnot; obtain ⟨t₁, ht₁, hge⟩ := hnot
    have hmax_cont : ContinuousOn (fun s ↦ max |x s 0| |x s 1|) (Icc 0 t₁) :=
      ((continuousOn_euclidean2_iff.mp (hx_cont.mono Icc_subset_Ici_self)).1.abs).sup
        ((continuousOn_euclidean2_iff.mp (hx_cont.mono Icc_subset_Ici_self)).2.abs)
    have h0_lt : max |x 0 0| |x 0 1| < R := by
      rw [hx_init]; exact (hcoord x₀ hx₀ (by dsimp only [C]; nlinarith)).trans_lt (by linarith)
    obtain ⟨T, hT, hTeq, hTle⟩ := exists_first_ge ht₁ hmax_cont h0_lt hge
    obtain ⟨hx_int, hx_rep⟩ := hUnclamped hT.1.le hTle
    have hx_ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.1.le).mpr hx_int
    have hx_rep0 : ∀ t ∈ Icc 0 T,
        x t = x 0 + ∫ s in (0 : ℝ)..t, auxField γ (clampDist D d) s (x s) :=
      fun t ht ↦ by rw [hx_init]; exact hx_rep t ht
    have hx_ac : ODE.IsAbsolutelyContinuousOn x 0 T := ⟨_, hx_ii, hx_rep0⟩
    have hx_deriv :=
      ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := x) hT.1.le hx_int).mpr hx_rep0).2
    have hrep0 := coord0_integral_of_eq_add_integral hT.1.le hx_ii hx_rep0
      (Eventually.of_forall fun s ↦ auxField_coord0 γ (clampDist D d) s (x s))
    have hpos := coord0_pos_of_integral_Icc (hx_cont.mono Icc_subset_Ici_self)
      (by rw [hx_init]; exact hx₀) hrep0
    have hW := energyW_apriori_bound hD hγ hT.1.le hx₀ hx_init
      (hx_cont.mono Icc_subset_Ici_self) hx_ac hx_deriv hpos
    linarith [hcoord (x T) (hpos T ⟨hT.1.le, le_rfl⟩) hW]
  have hx_cl : IsAuxSol γ (clampDist D d) x₀ x := by
    rw [isAuxSol_iff, ODE.isNonautDiffInclusionSolFrom_iff]
    refine ⟨hx_init, hx_cont, fun T hT ↦ ?_⟩
    obtain ⟨hint, hrep⟩ := hUnclamped hT.le fun s hs ↦ (hstay s hs.1).le
    exact ODE.isNonautDiffInclusionSolOn_iff.mpr
      ⟨_, (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hint,
        fun τ hτ ↦ by rw [hx_init]; exact hrep τ hτ, Eventually.of_forall fun _ ↦ mem_singleton _⟩
  exact ⟨x, hx_cl.congr_disturbance_ae (hd.ae_eq_clampDist hD).symm⟩

/-- Global existence of Carathéodory solutions of \eqref{eq:aux} on `[0, ∞)` for every
`0 ≤ D < γ`, `IsBoundedDisturbance D d`, and `x₀ ∈ ℝ²` (Section 3.1 Property 1). -/
theorem exists_auxSol {γ D : ℝ} {d : ℝ → ℝ} (hD : 0 ≤ D) (hγ : D < γ)
    (hd : IsBoundedDisturbance D d) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ x, IsAuxSol γ d x₀ x := by
  rcases lt_trichotomy (x₀ 0) 0 with hlt | heq | hgt
  · obtain ⟨y, hy⟩ := exists_auxSol_pos hD hγ hd.neg (x₀ := -x₀) (by simpa using neg_pos.mpr hlt)
    exact ⟨fun τ ↦ -y τ, by simpa only [neg_neg] using hy.neg⟩
  · exact ⟨axisAuxSol (x₀ 1), by
      have hx₀ : vec2 0 (x₀ 1) = x₀ := by rw [← heq, vec2_eta]
      exact hx₀ ▸ isAuxSol_axisAuxSol γ d (x₀ 1)⟩
  · exact exists_auxSol_pos hD hγ hd hgt

/-- Combined Properties 1 and 2 of Section 3.1 (L360–365) for \eqref{eq:aux}: global existence,
uniqueness on `[0, ∞)`, and forward invariance of $\mathcal{X}$ and $\mathbb{X}$. -/
theorem aux_wellPosed {γ D : ℝ} {d : ℝ → ℝ} (hD : 0 ≤ D) (hγ : D < γ)
    (hd : IsBoundedDisturbance D d) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ x, IsAuxSol γ d x₀ x ∧
      (∀ y, IsAuxSol γ d x₀ y → ∀ τ ≥ 0, y τ = x τ) ∧
      (x₀ ∈ axisZeroSet → ∀ τ ≥ 0, x τ ∈ axisZeroSet) ∧
      (x₀ ∈ stateDomain → ∀ τ ≥ 0, x τ ∈ stateDomain) := by
  obtain ⟨x, hx⟩ := exists_auxSol hD hγ hd x₀
  exact ⟨x, hx, fun y hy ↦ auxSol_unique hD hd hy hx,
    fun hx₀ ↦ auxSol_mem_axisZeroSet hx₀ hx, fun hx₀ ↦ auxSol_mem_stateDomain hx₀ hx⟩

end GlobalExistence

/-! ## 5. Appendix Lemma (`lem:aux`): Uniform Global Asymptotic Stability of the Origin -/

section AppendixLemmaUGAS

/-- Explicit positive dissipation rate $\kappa(\gamma, D)$ in the differential inequality
$\dot V \le -\kappa V^{3/2}$ along \eqref{eq:aux} under `GainCond γ D`. -/
noncomputable def auxDecayRate (γ D : ℝ) : ℝ :=
  let ε := lyapEps γ D
  let M := 1 + ε / Real.sqrt (2 * γ)
  min ((ε * (γ - 1 / 2 - D) - (2 / 3) * D ^ ((3 : ℝ) / 2)) /
        (2 * M * Real.sqrt M * γ * Real.sqrt γ))
      ((2 / 3 - ε) / (M * Real.sqrt M))

/-- Definitional unfolding of `auxDecayRate`. -/
theorem auxDecayRate_def (γ D : ℝ) :
    auxDecayRate γ D =
      let ε := lyapEps γ D
      let M := 1 + ε / Real.sqrt (2 * γ)
      min ((ε * (γ - 1 / 2 - D) - (2 / 3) * D ^ ((3 : ℝ) / 2)) /
            (2 * M * Real.sqrt M * γ * Real.sqrt γ))
          ((2 / 3 - ε) / (M * Real.sqrt M)) := rfl

/-- Positivity of `auxDecayRate γ D` under `0 ≤ D` and `GainCond γ D`. -/
theorem auxDecayRate_pos {γ D : ℝ} (hD : 0 ≤ D) (hγ : GainCond γ D) :
    0 < auxDecayRate γ D := by
  rw [auxDecayRate_def]
  have hγpos := hγ.pos hD; have hεpos := lyapEps_pos hD hγ
  have hsq2γ : 0 < Real.sqrt (2 * γ) := Real.sqrt_pos.mpr (by positivity)
  have hsqγ : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγpos
  have hM : 0 < 1 + lyapEps γ D / Real.sqrt (2 * γ) := by positivity
  have hsqM : 0 < Real.sqrt (1 + lyapEps γ D / Real.sqrt (2 * γ)) := Real.sqrt_pos.mpr hM
  exact lt_min (div_pos (lyapEps_coeff1_pos hD hγ) (by positivity))
    (div_pos (lyapEps_coeff2_pos hD hγ) (by positivity))

private lemma contDiffAt_lyapV_of_coord0_ne_zero {γ ε : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z 0 ≠ 0) : ContDiffAt ℝ 1 (lyapV γ ε) z := by
  rw [show lyapV γ ε = fun y : EuclideanSpace ℝ (Fin 2) ↦
      γ * |y 0| + ε * lyapZ1 (y 0) * y 1 + (1 / 2) * (y 1) ^ 2 from funext (lyapV_def γ ε)]
  have hp0 : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
  have h1d : ContDiffAt ℝ 1 (fun r : ℝ ↦ |r|) (z 0) ∧ ContDiffAt ℝ 1 lyapZ1 (z 0) := by
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · refine ⟨contDiffAt_id.neg.congr_of_eventuallyEq <| by
        filter_upwards [gt_mem_nhds hlt] with u hu; exact abs_of_neg hu,
      (((Real.contDiffAt_sqrt (neg_pos.mpr hlt).ne').comp (z 0)
        contDiffAt_id.neg).neg).congr_of_eventuallyEq <| by
          filter_upwards [gt_mem_nhds hlt] with u hu
          rw [lyapZ1_def, ODE.scalarSgn_of_neg hu, abs_of_neg hu, mul_neg_one]; rfl⟩
    · refine ⟨contDiffAt_id.congr_of_eventuallyEq <| by
        filter_upwards [lt_mem_nhds hgt] with u hu; exact abs_of_pos hu,
      (Real.contDiffAt_sqrt hgt.ne').congr_of_eventuallyEq <| by
        filter_upwards [lt_mem_nhds hgt] with u hu
        rw [lyapZ1_def, ODE.scalarSgn_of_pos hu, abs_of_pos hu, mul_one]⟩
  exact ((contDiffAt_const.mul (h1d.1.comp z hp0)).add
    ((contDiffAt_const.mul (h1d.2.comp z hp0)).mul hp1)).add
    (contDiffAt_const.mul (hp1.pow 2))

private lemma auxDecayRate_mul_lyapV_sqrt_le {γ D : ℝ} (hD : 0 ≤ D) (hγ : GainCond γ D)
    (x : EuclideanSpace ℝ (Fin 2)) :
    auxDecayRate γ D * (lyapV γ (lyapEps γ D) x * Real.sqrt (lyapV γ (lyapEps γ D) x)) ≤
      (lyapEps γ D * (γ - 1 / 2 - D) - (2 / 3) * D ^ ((3 : ℝ) / 2)) *
        (Real.sqrt |x 0| * |x 0|) + (2 / 3 - lyapEps γ D) * |x 1| ^ 3 := by
  set ε := lyapEps γ D; set M := 1 + ε / Real.sqrt (2 * γ)
  set V := lyapV γ ε x; set a := γ * |x 0|; set b := (1 / 2) * (x 1) ^ 2
  have hγpos := hγ.pos hD; have hεpos := lyapEps_pos hD hγ
  have hsq2γ : 0 < Real.sqrt (2 * γ) := Real.sqrt_pos.mpr (by positivity)
  have hM : 0 < M := by positivity
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hV_le : V ≤ M * (a + b) := (lyapV_sandwich hγpos hεpos.le x).2
  have hab_cube : (a + b) * Real.sqrt (a + b) ≤ 2 * (Real.sqrt a * a + Real.sqrt b * b) := by
    set u := Real.sqrt a; set w := Real.sqrt b
    have hu2 : u ^ 2 = a := Real.sq_sqrt ha; have hw2 : w ^ 2 = b := Real.sq_sqrt hb
    have hsqrt_add : Real.sqrt (a + b) ≤ u + w :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩
    refine (mul_le_mul_of_nonneg_left hsqrt_add (add_nonneg ha hb)).trans ?_
    rw [← hu2, ← hw2]
    have hnn : 0 ≤ (u - w) ^ 2 * (u + w) := by positivity
    linarith [show 2 * (u * u ^ 2 + w * w ^ 2) - (u ^ 2 + w ^ 2) * (u + w) =
      (u - w) ^ 2 * (u + w) by ring]
  have ha_eq : Real.sqrt a * a = (γ * Real.sqrt γ) * (Real.sqrt |x 0| * |x 0|) := by
    dsimp only [a]; rw [Real.sqrt_mul hγpos.le]; ring
  have hb_le : Real.sqrt b * b ≤ (1 / 2) * |x 1| ^ 3 :=
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr
      ⟨abs_nonneg (x 1), by dsimp only [b]; rw [sq_abs]; linarith [sq_nonneg (x 1)]⟩) hb).trans_eq
      (by dsimp only [b]; rw [← sq_abs (x 1)]; ring)
  have hV_cube : V * Real.sqrt V ≤
      (2 * M * Real.sqrt M * γ * Real.sqrt γ) * (Real.sqrt |x 0| * |x 0|) +
        (M * Real.sqrt M) * |x 1| ^ 3 :=
    calc V * Real.sqrt V ≤ (M * (a + b)) * Real.sqrt (M * (a + b)) :=
          mul_le_mul hV_le (Real.sqrt_le_sqrt hV_le) (Real.sqrt_nonneg _) (by positivity)
      _ = (M * Real.sqrt M) * ((a + b) * Real.sqrt (a + b)) := by rw [Real.sqrt_mul hM.le]; ring
      _ ≤ (M * Real.sqrt M) * (2 * (Real.sqrt a * a + Real.sqrt b * b)) :=
          mul_le_mul_of_nonneg_left hab_cube (by positivity)
      _ ≤ (M * Real.sqrt M) * (2 * ((γ * Real.sqrt γ) * (Real.sqrt |x 0| * |x 0|) +
            (1 / 2) * |x 1| ^ 3)) := by rw [ha_eq]; gcongr
      _ = _ := by ring
  have hsqM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hsqγ : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγpos
  have hκ1 : auxDecayRate γ D * (2 * M * Real.sqrt M * γ * Real.sqrt γ) ≤
      ε * (γ - 1 / 2 - D) - (2 / 3) * D ^ ((3 : ℝ) / 2) :=
    (le_div_iff₀ (by positivity)).mp (by rw [auxDecayRate_def]; exact min_le_left _ _)
  have hκ2 : auxDecayRate γ D * (M * Real.sqrt M) ≤ 2 / 3 - ε :=
    (le_div_iff₀ (by positivity)).mp (by rw [auxDecayRate_def]; exact min_le_right _ _)
  calc auxDecayRate γ D * (V * Real.sqrt V)
      ≤ auxDecayRate γ D * ((2 * M * Real.sqrt M * γ * Real.sqrt γ) * (Real.sqrt |x 0| * |x 0|) +
          (M * Real.sqrt M) * |x 1| ^ 3) :=
        mul_le_mul_of_nonneg_left hV_cube (auxDecayRate_pos hD hγ).le
    _ = (auxDecayRate γ D * (2 * M * Real.sqrt M * γ * Real.sqrt γ)) * (Real.sqrt |x 0| * |x 0|) +
          (auxDecayRate γ D * (M * Real.sqrt M)) * |x 1| ^ 3 := by ring
    _ ≤ _ := by gcongr

/-- Explicit algebraic Lyapunov decay bound along every solution of \eqref{eq:aux} under
`GainCond γ D` (core estimate for Appendix Lemma `lem:aux`). -/
theorem lyapV_aux_le_decay {γ D : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hD : 0 ≤ D) (hγ : GainCond γ D)
    (hd : IsBoundedDisturbance D d) (hx : IsAuxSol γ d x₀ x) :
    ∀ τ ≥ 0, lyapV γ (lyapEps γ D) (x τ) ≤
      lyapV γ (lyapEps γ D) x₀ /
        (1 + (auxDecayRate γ D / 2) * Real.sqrt (lyapV γ (lyapEps γ D) x₀) * τ) ^ 2 := by
  set ε := lyapEps γ D; set κ := auxDecayRate γ D
  have hγpos := hγ.pos hD; have hεpos := lyapEps_pos hD hγ
  have hεlt := lyapEps_lt_sqrt_two_mul hD hγ; have hκpos := auxDecayRate_pos hD hγ
  intro τ hτ
  rcases hτ.eq_or_lt with rfl | hτpos
  · simp [hx.init]
  by_cases h0 : x₀ 0 = 0
  · have hmem0 : x₀ ∈ axisZeroSet := mem_axisZeroSet_iff.mpr h0
    rw [lyapV_of_axisZero (auxSol_mem_axisZeroSet hmem0 hx τ hτpos.le),
      lyapV_of_axisZero hmem0, auxSol_eq_axisAuxSol hmem0 hx τ hτpos.le, axisAuxSol_coord1]
    set M := 1 + ε / Real.sqrt (2 * γ)
    have hMge : 1 ≤ M := by
      have : 0 < Real.sqrt (2 * γ) := Real.sqrt_pos.mpr (by positivity)
      linarith [div_nonneg hεpos.le this.le]
    have hMsq : 1 ≤ M * Real.sqrt M := by
      nlinarith [show 1 ≤ Real.sqrt M by simpa using Real.sqrt_le_sqrt hMge]
    have hκ_le : κ ≤ 2 / 3 := by
      have h1 : κ ≤ (2 / 3 - ε) / (M * Real.sqrt M) := by
        dsimp only [κ]; rw [auxDecayRate_def]; exact min_le_right _ _
      linarith [h1.trans (div_le_self (lyapEps_coeff2_pos hD hγ).le hMsq)]
    have hsqV0 : Real.sqrt ((1 / 2) * (x₀ 1) ^ 2) ≤ |x₀ 1| := Real.sqrt_le_iff.mpr
      ⟨abs_nonneg (x₀ 1), by rw [sq_abs]; linarith [sq_nonneg (x₀ 1)]⟩
    have hden_le : 1 + (κ / 2) * Real.sqrt ((1 / 2) * (x₀ 1) ^ 2) * τ ≤ 1 + |x₀ 1| * τ := by
      have h1 : (κ / 2) * Real.sqrt ((1 / 2) * (x₀ 1) ^ 2) ≤ (1 / 3) * |x₀ 1| :=
        mul_le_mul (by linarith) hsqV0 (Real.sqrt_nonneg _) (by norm_num)
      nlinarith [abs_nonneg (x₀ 1)]
    have hden2 : 0 < 1 + (κ / 2) * Real.sqrt ((1 / 2) * (x₀ 1) ^ 2) * τ := by positivity
    rw [show (1 / 2 : ℝ) * (x₀ 1 / (1 + |x₀ 1| * τ)) ^ 2 =
        ((1 / 2) * (x₀ 1) ^ 2) / (1 + |x₀ 1| * τ) ^ 2 by rw [div_pow]; ring]
    exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hden2)
      (pow_le_pow_left₀ hden2.le hden_le 2)
  · have hne := auxSol_coord0_ne_zero h0 hx
    have hV_pos : ∀ s ≥ 0, 0 < lyapV γ ε (x s) := fun s hs ↦
      (isLyapunovPosDef_lyapV hγpos hεpos.le hεlt).2 (x s) fun hz ↦ hne s hs (by simp [hz])
    let V : ℝ → ℝ := fun s ↦ lyapV γ ε (x s)
    let Φ : ℝ → ℝ := (fun v : ℝ ↦ (Real.sqrt v)⁻¹) ∘ V
    have hV_ac : AbsolutelyContinuousOnInterval V 0 τ :=
      ((hx.isAbsolutelyContinuousOn hτpos.le).absolutelyContinuousOnInterval
        hτpos.le).comp_of_contDiffAt (φ := lyapV γ ε) fun _ ⟨s, hs, hEq⟩ ↦
          hEq ▸ contDiffAt_lyapV_of_coord0_ne_zero (hne s (uIcc_of_le hτpos.le ▸ hs).1)
    have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 τ :=
      hV_ac.comp_of_contDiffAt (φ := fun v : ℝ ↦ (Real.sqrt v)⁻¹) fun _ ⟨s, hs, hEq⟩ ↦ by
        have hv : 0 < V s := hV_pos s (uIcc_of_le hτpos.le ▸ hs).1
        exact hEq ▸ (Real.contDiffAt_sqrt hv.ne').inv (Real.sqrt_pos.mpr hv).ne'
    have hΦ_deriv : ∀ᵐ s ∂(volume.restrict (Icc 0 τ)), κ / 2 ≤ deriv Φ s := by
      filter_upwards [hx.ae_hasDerivAt hτpos.le, hd.ae_abs_le_Icc hD le_rfl,
        ae_restrict_mem measurableSet_Icc] with s hds hdb hs
      have hVs := hV_pos s hs.1; have hsqVs := Real.sqrt_pos.mpr hVs
      have hdV := hasDerivAt_lyapV_of_coord0_ne_zero (γ := γ) (ε := ε) hds (hne s hs.1)
      set dv := (γ * ODE.scalarSgn (x s 0) + ε * x s 1 / (2 * Real.sqrt |x s 0|)) *
          (auxField γ d s (x s) 0) +
        (ε * lyapZ1 (x s 0) + x s 1) * (auxField γ d s (x s) 1)
      have hv'_le : dv ≤ -κ * (V s * Real.sqrt (V s)) := by
        dsimp only [dv]; simp only [auxField_coord0, auxField_coord1]
        linarith [lyapV_aux_deriv_le (γ := γ) hD hεpos.le hdb (hne s hs.1),
          auxDecayRate_mul_lyapV_sqrt_le hD hγ (x s)]
      have hdΦ : HasDerivAt Φ (-dv / (2 * (V s * Real.sqrt (V s)))) s :=
        (((Real.hasDerivAt_sqrt hVs.ne').fun_inv hsqVs.ne').comp s hdV).congr_deriv
          (by dsimp only [V]; rw [Real.sq_sqrt hVs.le]; field_simp [hVs.ne', hsqVs.ne'])
      rw [hdΦ.deriv, le_div_iff₀ (by positivity)]; linarith
    have hint_ge : (κ / 2) * τ ≤ Φ τ - Φ 0 := by
      rw [← hΦ_ac.integral_deriv_eq_sub]
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using
        intervalIntegral.integral_mono_ae_restrict hτpos.le intervalIntegrable_const
          hΦ_ac.intervalIntegrable_deriv hΦ_deriv
    have hV0 := hV_pos 0 le_rfl; have hVτ := hV_pos τ hτpos.le
    have hsqV0 := Real.sqrt_pos.mpr hV0; have hsqVτ := Real.sqrt_pos.mpr hVτ
    have hmul : 1 + (κ / 2) * Real.sqrt (V 0) * τ ≤ Real.sqrt (V 0) / Real.sqrt (V τ) := by
      have h1 := mul_le_mul_of_nonneg_left hint_ge hsqV0.le
      dsimp only [Φ, comp_apply] at h1
      rw [mul_sub, mul_inv_cancel₀ hsqV0.ne', ← div_eq_mul_inv] at h1; linarith
    have hden_pos : 0 < 1 + (κ / 2) * Real.sqrt (V 0) * τ := by positivity
    have hsq_le : Real.sqrt (V τ) ≤ Real.sqrt (V 0) / (1 + (κ / 2) * Real.sqrt (V 0) * τ) := by
      rw [le_div_iff₀ hden_pos]; linarith [(le_div_iff₀ hsqVτ).mp hmul]
    have hpow := pow_le_pow_left₀ hsqVτ.le hsq_le 2
    rw [Real.sq_sqrt hVτ.le, div_pow, Real.sq_sqrt hV0.le] at hpow
    simpa only [V, hx.init] using hpow

/-- Explicit class-$\mathcal{KL}$ decay envelope for \eqref{eq:aux} under `GainCond γ D`. -/
noncomputable def auxUGASBound (γ D r τ : ℝ) : ℝ :=
  let ε := lyapEps γ D
  let v := lyapUpperKInf γ ε r
  lyapNormOfVal γ ε (v / (1 + (auxDecayRate γ D / 2) * Real.sqrt v * τ) ^ 2)

/-- Definitional unfolding of `auxUGASBound`. -/
theorem auxUGASBound_def (γ D r τ : ℝ) :
    auxUGASBound γ D r τ =
      let ε := lyapEps γ D
      let v := lyapUpperKInf γ ε r
      lyapNormOfVal γ ε (v / (1 + (auxDecayRate γ D / 2) * Real.sqrt v * τ) ^ 2) := rfl

private lemma isClassKL_rational_sqrt_decay {c : ℝ} (hc : 0 < c) :
    ODE.IsClassKL (fun v τ ↦ v / (1 + c * Real.sqrt v * τ) ^ 2) := by
  refine ⟨fun τ hτ ↦ ⟨?_, by simp, fun v₁ hv₁ v₂ hv₂ hlt ↦ ?_⟩, fun v hv ↦ ⟨?_, ?_⟩⟩
  · refine continuousOn_id.div ?_ fun v hv ↦ by
      have : 0 ≤ v := hv; exact ne_of_gt (by positivity)
    exact (continuousOn_const.add
      ((continuousOn_const.mul Real.continuous_sqrt.continuousOn).mul continuousOn_const)).pow 2
  · have hult := Real.sqrt_lt_sqrt hv₁ hlt
    have hd₁ : 0 < 1 + c * Real.sqrt v₁ * τ := by positivity
    have hd₂ : 0 < 1 + c * Real.sqrt v₂ * τ := by positivity
    have hfrac : Real.sqrt v₁ / (1 + c * Real.sqrt v₁ * τ) <
        Real.sqrt v₂ / (1 + c * Real.sqrt v₂ * τ) := by
      rw [div_lt_div_iff₀ hd₁ hd₂]; nlinarith [mul_nonneg hc.le hτ]
    have hsq := pow_lt_pow_left₀ hfrac (div_nonneg (Real.sqrt_nonneg _) hd₁.le)
      (by norm_num : 2 ≠ 0)
    rwa [div_pow, div_pow, Real.sq_sqrt hv₁, Real.sq_sqrt hv₂] at hsq
  · intro τ₁ hτ₁ τ₂ _ hle
    have : 0 ≤ τ₁ := hτ₁
    have hd₁ : 0 < 1 + c * Real.sqrt v * τ₁ := by positivity
    exact div_le_div_of_nonneg_left hv (sq_pos_of_pos hd₁)
      (pow_le_pow_left₀ hd₁.le (by gcongr) 2)
  · rcases eq_or_lt_of_le hv with rfl | hvpos
    · simp
    · have hlin : Tendsto (fun τ : ℝ ↦ 1 + c * Real.sqrt v * τ) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1
          (Tendsto.const_mul_atTop (mul_pos hc (Real.sqrt_pos.mpr hvpos)) tendsto_id)
      exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin)

/-- `auxUGASBound γ D` belongs to class $\mathcal{KL}$ whenever `0 ≤ D` and `GainCond γ D`. -/
theorem isClassKL_auxUGASBound {γ D : ℝ} (hD : 0 ≤ D) (hγ : GainCond γ D) :
    ODE.IsClassKL (auxUGASBound γ D) :=
  ((isClassKL_rational_sqrt_decay (half_pos (auxDecayRate_pos hD hγ))).comp_left
    (isClassKInf_lyapUpperKInf (hγ.pos hD) (lyapEps_pos hD hγ).le).isClassK).comp_outer
    (isClassKInf_lyapNormOfVal (hγ.pos hD) (lyapEps_lt_sqrt_two_mul hD hγ)).isClassK

/-- Explicit class-$\mathcal{KL}$ state-norm decay bound along every solution of \eqref{eq:aux}
under `GainCond γ D`. -/
theorem auxSol_norm_le_auxUGASBound {γ D : ℝ} {d : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} (hD : 0 ≤ D) (hγ : GainCond γ D)
    (hd : IsBoundedDisturbance D d) (hx : IsAuxSol γ d x₀ x) :
    ∀ τ ≥ 0, ‖x τ‖ ≤ auxUGASBound γ D ‖x₀‖ τ := by
  have hγpos := hγ.pos hD; have hεpos := lyapEps_pos hD hγ
  have hεlt := lyapEps_lt_sqrt_two_mul hD hγ
  have hbase := isClassKL_rational_sqrt_decay (half_pos (auxDecayRate_pos hD hγ))
  have hnormK := (isClassKInf_lyapNormOfVal hγpos hεlt).isClassK
  intro τ hτ
  have hVτ := (isLyapunovPosDef_lyapV hγpos hεpos.le hεlt).nonneg (x τ)
  have hV0 := (isLyapunovPosDef_lyapV hγpos hεpos.le hεlt).nonneg x₀
  have hV0_le := lyapV_le_lyapUpperKInf hγpos hεpos.le x₀
  have hstep := (lyapV_aux_le_decay hD hγ hd hx τ hτ).trans
    ((hbase.isClassK_left hτ).monotoneOn hV0 (hV0.trans hV0_le) hV0_le)
  rw [auxUGASBound_def]
  exact (norm_le_lyapNormOfVal hγpos hεpos.le hεlt (x τ)).trans
    (hnormK.monotoneOn hVτ (hVτ.trans hstep) hstep)

/-- **Appendix Lemma (`lem:aux`)**: under the gain condition \eqref{eq:cond_gamma} (`GainCond γ D`),
the origin of the auxiliary system \eqref{eq:aux} is uniformly globally asymptotically stable over
all disturbances `IsBoundedDisturbance D d`. -/
theorem aux_origin_ugas {γ D : ℝ} (hD : 0 ≤ D) (hγ : GainCond γ D) :
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      ∀ d : ℝ → ℝ, IsBoundedDisturbance D d →
        ∀ x₀ : EuclideanSpace ℝ (Fin 2), ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
          IsAuxSol γ d x₀ x → ∀ τ ≥ 0, ‖x τ‖ ≤ β ‖x₀‖ τ :=
  ⟨auxUGASBound γ D, isClassKL_auxUGASBound hD hγ,
    fun _ hd _ _ hx ↦ auxSol_norm_le_auxUGASBound hD hγ hd hx⟩

end AppendixLemmaUGAS

end Papers.arxiv_2406_14000
