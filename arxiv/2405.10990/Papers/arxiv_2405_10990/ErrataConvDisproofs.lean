module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Qiao Xu, Bing-Zhao Li, "Linear canonical
   space-time transform and convolution theorems", arXiv:2405.10990 (v1),
   https://arxiv.org/abs/2405.10990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10990.TwoSidedGaussBridge
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Explicit Counterexamples for One-Sided Convolution Errata 4–5 in `arXiv:2405.10990v1`

This module constructs compiling counterexamples on genuine non-degenerate $C\ell_{3,1}$ Gaussian
signals and $SL(2, \mathbb{R})$ transform parameters refuting the one-sided LCST convolution and
spectral-product discrepancies (Errata 4–5) in `20240509.tex`:

* **Erratum 4** (`\label{df4.1}`, eqs. `\ref{eq4.7}`–`\ref{eq4.10}`,
  lines 500–527): `paperLcstConv` places the inverse quadratic chirp on the left instead of the
  right and commutes $\exp(i_3 \frac{d}{2b}\underline{w}^2)$ past $C\ell_{3,1}$-valued spectra.
  Proven by `counterexample_df4_1_chirp_commutation`, `counterexample_paperLcstConv_ne_lcstConv`,
  and the signal-level Gaussian disproof `counterexample_thm4_2_left_chirp_gaussian`.
* **Erratum 5** (`\label{df4.2}`, eqs. `\ref{eq4.12}`–`\ref{eq4.15}`,
  lines 537–569): `counterexample_thm4_3_temporal_scaling` refutes scaling $g(\boldsymbol{x}/b)$
  instead of $g(x_t, \underline{x}/b)$ (corrected in `lcst_mul_spatial_scale`), and
  `counterexample_df4_2_left_chirp_noncomm` refutes the left-chirp `paperLcstProdConv` formula on
  non-commuting $e_t$-valued signals even after fixing temporal scaling.
-/

public section

namespace Papers.arxiv_2405_10990

open MeasureTheory Complex
open scoped RealInnerProductSpace FourierTransform MatrixGroups

/-! ### Paper formulas under test -/

/-- Left-chirp convolution operator from Definition `\ref{df4.1}` (eq. `\ref{eq4.7}`),
which omits the right-chirp conjugation required in non-commutative $C\ell_{3,1}$. -/
noncomputable def paperLcstConv (A : SL(2, ℝ)) (f g : SpaceTime → STA)
    (x : SpaceTime) : STA :=
  expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2) *
    mustardConv (fun y ↦ f y * expI3 (A 0 0 / (2 * A 0 1) * ‖y.2‖ ^ 2)) g x

theorem paperLcstConv_apply (A : SL(2, ℝ)) (f g : SpaceTime → STA) (x : SpaceTime) :
    paperLcstConv A f g x =
      expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2) *
        mustardConv (fun y ↦ f y * expI3 (A 0 0 / (2 * A 0 1) * ‖y.2‖ ^ 2)) g x := by rfl

/-- Left-chirp product convolution operator from Definition `\ref{df4.2}` (eq. `\ref{eq4.12}`),
which places $\exp(i_3 \frac{d}{2b} \underline{w}^2)$ on the left instead of the right. -/
noncomputable def paperLcstProdConv (A : SL(2, ℝ)) (F G : SpaceTime → STA)
    (w : SpaceTime) : STA :=
  expI3 (A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2) *
    stConv (fun u ↦ F u * expI3 (-(A 1 1 / (2 * A 0 1) * ‖u.2‖ ^ 2))) G w

theorem paperLcstProdConv_apply (A : SL(2, ℝ)) (F G : SpaceTime → STA) (w : SpaceTime) :
    paperLcstProdConv A F G w =
      expI3 (A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2) *
        stConv (fun u ↦ F u * expI3 (-(A 1 1 / (2 * A 0 1) * ‖u.2‖ ^ 2))) G w := by rfl

/-! ### Private Continuity Instance on $C\ell_{3,1}$ -/

private noncomputable instance instContinuousMulSTA : ContinuousMul STA := by
  let _ : NormedSpace ℝ STA := instInnerProductSpaceSTA.toNormedSpace
  have _ : FiniteDimensional ℝ STA := Module.finite_of_finrank_pos (by simp [finrank_sta])
  let m : STA →L[ℝ] STA →L[ℝ] STA := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (LinearMap.mul ℝ STA x).toContinuousLinearMap
      map_add' := fun x y ↦ by ext z; simp
      map_smul' := fun r x ↦ by ext z; simp }
  exact ⟨m.continuous₂⟩

/-! ### 4. Definition 4.1 & Theorem 4.2: chirp placement and non-commutation -/

/-- **Erratum 4 (`\label{df4.1}`, eqs. `\ref{eq4.7}`–`\ref{eq4.10}`,
lines 500–527)**: algebraic witnesses at $\theta = \pi / 4$ showing non-cancellation of
same-sign chirps, non-invariance of $e_t$ under conjugation, and non-commutation of $e_t$ and
$\exp(i_3 \pi / 4)$. -/
theorem counterexample_df4_1_chirp_commutation :
    expI3 (-(Real.pi / 4)) * eₜ * expI3 (Real.pi / 4) ≠ eₜ ∧
      expI3 (Real.pi / 4) * (1 : STA) * expI3 (Real.pi / 4) ≠ 1 ∧
      eₜ * expI3 (Real.pi / 4) ≠ expI3 (Real.pi / 4) * eₜ := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : expI3 (-(Real.pi / 4)) * eₜ * expI3 (Real.pi / 4) =
        expI3 (-(Real.pi / 2)) * eₜ := by
      calc expI3 (-(Real.pi / 4)) * eₜ * expI3 (Real.pi / 4)
          = expI3 (-(Real.pi / 4)) * (eₜ * expI3 (Real.pi / 4)) := by rw [mul_assoc]
        _ = expI3 (-(Real.pi / 4)) * (expI3 (-(Real.pi / 4)) * eₜ) := by rw [eₜ_mul_expI3]
        _ = (expI3 (-(Real.pi / 4)) * expI3 (-(Real.pi / 4))) * eₜ := by rw [mul_assoc]
        _ = expI3 (-(Real.pi / 4) + -(Real.pi / 4)) * eₜ := by rw [← expI3_add]
        _ = expI3 (-(Real.pi / 2)) * eₜ := by congr 2; ring
    have h2 : expI3 (-(Real.pi / 2)) * eₜ = -(i₃ * eₜ) := by
      simp [expI3_def, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [h1, h2]
    intro heq
    have htr := congrArg (fun x ↦ staTrace (x * (i₃ * eₜ))) heq
    have hlhs : staTrace (-(i₃ * eₜ) * (i₃ * eₜ)) = 1 := by
      calc staTrace (-(i₃ * eₜ) * (i₃ * eₜ))
          = -staTrace (i₃ * (eₜ * i₃) * eₜ) := by simp only [neg_mul, map_neg, mul_assoc]
        _ = staTrace ((i₃ * i₃) * (eₜ * eₜ)) := by
              rw [eₜ_mul_i₃]; simp only [mul_neg, neg_mul, map_neg, neg_neg, mul_assoc]
        _ = 1 := by rw [i₃_mul_i₃, eₜ_mul_eₜ]; simp
    have hrhs : staTrace (eₜ * (i₃ * eₜ)) = 0 := by
      calc staTrace (eₜ * (i₃ * eₜ))
          = staTrace ((eₜ * i₃) * eₜ) := by rw [mul_assoc]
        _ = -staTrace (i₃ * (eₜ * eₜ)) := by rw [eₜ_mul_i₃, neg_mul, map_neg, mul_assoc]
        _ = staTrace i₃ := by rw [eₜ_mul_eₜ]; simp
        _ = 0 := staTrace_i₃
    linarith
  · have h1 : expI3 (Real.pi / 4) * (1 : STA) * expI3 (Real.pi / 4) = i₃ := by
      calc expI3 (Real.pi / 4) * (1 : STA) * expI3 (Real.pi / 4)
          = expI3 (Real.pi / 4 + Real.pi / 4) := by rw [mul_one, ← expI3_add]
        _ = expI3 (Real.pi / 2) := by congr 1; ring
        _ = i₃ := by simp [expI3_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [h1]
    intro heq
    have htr := congrArg staTrace heq
    rw [staTrace_i₃, staTrace_one] at htr
    norm_num at htr
  · rw [eₜ_mul_expI3]
    intro heq
    have hcancel : expI3 (-(Real.pi / 4)) = expI3 (Real.pi / 4) := by
      have h1 := congrArg (fun x ↦ x * (-eₜ)) heq
      simp only [mul_assoc, mul_neg, eₜ_mul_eₜ, neg_neg, mul_one] at h1
      exact h1
    have hsin := congrArg (fun x ↦ staTrace (x * (-i₃))) hcancel
    simp only [staTrace_expI3_mul_neg_i₃, Real.sin_neg, Real.sin_pi_div_four] at hsin
    have hpos : 0 < Real.sqrt 2 / 2 := by positivity
    linarith

/-- Direct comparison of `paperLcstConv` (eq. `\ref{eq4.7}`) against the repaired `lcstConv` on
$A = \begin{pmatrix} \pi/2 & 1 \\ 0 & 2/\pi \end{pmatrix}$. -/
theorem counterexample_paperLcstConv_ne_lcstConv :
    let A : SL(2, ℝ) := ⟨!![Real.pi / 2, 1; 0, 2 / Real.pi], by
      rw [Matrix.det_fin_two]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
      norm_num⟩
    let x : SpaceTime := (0, EuclideanSpace.single 0 1)
    ∀ (f g : SpaceTime → STA),
      mustardConv (fun y ↦ f y * expI3 (A 0 0 / (2 * A 0 1) * ‖y.2‖ ^ 2)) g x = 1 →
        paperLcstConv A f g x ≠ lcstConv A f g x := by
  intro A x f g hm
  have hang : A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2 = Real.pi / 4 := by
    simp only [A, x, PiLp.norm_single, Real.norm_eq_abs, abs_one]
    norm_num; ring
  rw [paperLcstConv_apply, lcstConv_apply, hm, mul_one, one_mul, hang]
  intro heq
  have hsin := congrArg (fun z ↦ staTrace (z * (-i₃))) heq
  simp only [staTrace_expI3_mul_neg_i₃, Real.sin_neg, Real.sin_pi_div_four] at hsin
  have hpos : 0 < Real.sqrt 2 / 2 := by positivity
  linarith

/-- **Erratum 4 (`\label{df4.1}`, eqs. `\ref{eq4.7}`–`\ref{eq4.8}`)**:
explicit Gaussian signal-level disproof on $A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$
($a = b = d = 1$) with $f(\boldsymbol{x}) = e^{-x_t^2 - \underline{x}^2} e_t
e^{-i_3 \frac{1}{2} \underline{x}^2}$ and $g(\boldsymbol{z}) = -e^{-z_t^2 - \underline{z}^2} e_t$,
showing both `paperLcstConv A f g x₀ ≠ lcstConv A f g x₀` and literal failure of Theorem
`\ref{thm4.2}` (`eq4.8`):
$\mathcal{L}_A[\mathrm{paperLcstConv}_A(f, g)](0) \neq \mathcal{L}_A[f](0)
\mathcal{F}_{\mathrm{SFT}}[g](0)$. -/
theorem counterexample_thm4_2_left_chirp_gaussian :
    let A : SL(2, ℝ) := ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two]; norm_num⟩
    let f : SpaceTime → STA := fun x ↦
      (gaussReal 1 1 x • eₜ) * expI3 (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2))
    let g : SpaceTime → STA := fun z ↦ gaussReal 1 1 z • (-eₜ)
    let x₀ : SpaceTime := (0, EuclideanSpace.single 0 1)
    Integrable f ∧ Integrable g ∧ ¬Commute (f 0) i₃ ∧ ¬Commute (g 0) i₃ ∧
      Integrable (paperLcstConv A f g) ∧
      paperLcstConv A f g x₀ ≠ lcstConv A f g x₀ ∧
      lcst A (paperLcstConv A f g) 0 ≠ lcst A f 0 * sft g (0, (1 / A 0 1) • 0) := by
  intro A f g x₀
  have hb : A 0 1 ≠ 0 := by simp [A]
  have hf_int : Integrable f := by
    refine (integrable_gaussReal_smul one_pos one_pos eₜ).norm.mono' ?_ (.of_forall fun x ↦ ?_)
    · have hc1 : Continuous (fun x : SpaceTime ↦ gaussReal 1 1 x • eₜ) :=
        (continuous_gaussReal 1 1).smul continuous_const
      have hc2 : Continuous (fun x : SpaceTime ↦
          expI3 (-(A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2))) :=
        continuous_expI3.comp (by fun_prop)
      exact (hc1.mul hc2).aestronglyMeasurable
    · exact le_of_eq (norm_mul_expI3 _ _)
  have hg_int : Integrable g := integrable_gaussReal_smul one_pos one_pos (-eₜ)
  have hf_cancel : (fun y : SpaceTime ↦ f y * expI3 (A 0 0 / (2 * A 0 1) * ‖y.2‖ ^ 2)) =
      fun y : SpaceTime ↦ gaussReal 1 1 y • eₜ := by
    funext y
    dsimp only [f]
    rw [mul_assoc, expI3_neg_mul, mul_one]
  have hf_et_int : Integrable (fun y : SpaceTime ↦ gaussReal 1 1 y • eₜ) :=
    integrable_gaussReal_smul one_pos one_pos eₜ
  have hm_eq : ∀ x : SpaceTime,
      mustardConv (fun y ↦ f y * expI3 (A 0 0 / (2 * A 0 1) * ‖y.2‖ ^ 2)) g x =
        (Real.pi ^ 2 / 4 * gaussReal (1 / 2) (1 / 2) x) • (1 : STA) := by
    intro x
    rw [hf_cancel]
    have h8 : eightTermSplitConv (fun y ↦ gaussReal 1 1 y • eₜ) g = fun z : SpaceTime ↦
        (Real.pi ^ 2 / 4 * gaussReal (1 / 2) (1 / 2) z) • (1 : STA) := by
      funext z
      rw [show g = fun u ↦ gaussReal 1 1 u • (-eₜ) from rfl, eightTermSplitConv_gaussReal_one,
        mul_neg, eₜ_mul_eₜ, neg_neg]
    have h8_cont : Continuous
        (eightTermSplitConv (fun y ↦ gaussReal 1 1 y • eₜ) g) := by
      rw [h8]
      exact (continuous_const.mul (continuous_gaussReal (1 / 2) (1 / 2))).smul
        (continuous_const : Continuous fun _ : SpaceTime ↦ (1 : STA))
    have hsft8 : Integrable
        (sft (eightTermSplitConv (fun y ↦ gaussReal 1 1 y • eₜ) g)) := by
      rw [h8]
      have hrew : (fun z : SpaceTime ↦
            (Real.pi ^ 2 / 4 * gaussReal (1 / 2) (1 / 2) z) • (1 : STA)) =
          fun z : SpaceTime ↦
            (Real.pi ^ 2 / 4 : ℝ) • (gaussReal (1 / 2) (1 / 2) z • (1 : STA)) := by
        funext z; rw [smul_smul]
      rw [hrew]
      have hs : sft (fun z : SpaceTime ↦
            (Real.pi ^ 2 / 4 : ℝ) • (gaussReal (1 / 2) (1 / 2) z • (1 : STA))) =
          fun w : SpaceTime ↦
            (Real.pi ^ 2 / 4 : ℝ) • sft (fun z ↦ gaussReal (1 / 2) (1 / 2) z • (1 : STA)) w := by
        funext w
        rw [sft_apply, sft_apply]
        have hi : Integrable (fun z : SpaceTime ↦
            expEt (-w.1 * z.1) * (gaussReal (1 / 2) (1 / 2) z • (1 : STA)) *
              expI3 (-⟪z.2, w.2⟫)) := by
          refine (integrable_gaussReal_smul (by norm_num) (by norm_num) (1 : STA)).norm.mono' ?_
            (.of_forall fun z ↦ le_of_eq (norm_expEt_mul_mul_expI3 _ _ _))
          have hc1 : Continuous (fun z : SpaceTime ↦ expEt (-w.1 * z.1)) :=
            continuous_expEt.comp (continuous_const.mul continuous_fst)
          have hc2 : Continuous (fun z : SpaceTime ↦ expI3 (-⟪z.2, w.2⟫)) :=
            continuous_expI3.comp (continuous_snd.inner continuous_const).neg
          have hg0 :
              Continuous (fun z : SpaceTime ↦ gaussReal (1 / 2) (1 / 2) z • (1 : STA)) :=
            (continuous_gaussReal (1 / 2) (1 / 2)).smul
              (continuous_const : Continuous fun _ : SpaceTime ↦ (1 : STA))
          exact (hc1.aestronglyMeasurable.mul hg0.aestronglyMeasurable).mul
            hc2.aestronglyMeasurable
        have hrw : (fun z : SpaceTime ↦
              expEt (-w.1 * z.1) *
                ((Real.pi ^ 2 / 4 : ℝ) • (gaussReal (1 / 2) (1 / 2) z • (1 : STA))) *
                expI3 (-⟪z.2, w.2⟫)) =
            fun z : SpaceTime ↦ (Real.pi ^ 2 / 4 : ℝ) •
              (expEt (-w.1 * z.1) * (gaussReal (1 / 2) (1 / 2) z • (1 : STA)) *
                expI3 (-⟪z.2, w.2⟫)) := by
          funext z; simp only [mul_smul_comm, smul_mul_assoc]
        rw [hrw, integral_smul]
      rw [hs]
      exact (integrable_sft_gaussReal (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (1 : STA)).smul (Real.pi ^ 2 / 4 : ℝ)
    rw [mustardConv_eq_eight_stConv hf_et_int hg_int h8_cont hsft8 x, h8]
  have hp_int : Integrable (paperLcstConv A f g) := by
    have hdom : Integrable (fun x : SpaceTime ↦
        (Real.pi ^ 2 / 4) * gaussReal (1 / 2) (1 / 2) x) :=
      (integrable_gaussReal (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
    refine hdom.mono' ?_ (.of_forall fun x ↦ ?_)
    · have hrew : paperLcstConv A f g = fun x : SpaceTime ↦
          expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2) *
            ((Real.pi ^ 2 / 4 * gaussReal (1 / 2) (1 / 2) x) • (1 : STA)) := by
        funext x; rw [paperLcstConv_apply, hm_eq x]
      rw [hrew]
      have hc1 : Continuous (fun x : SpaceTime ↦
          expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) :=
        continuous_expI3.comp (by fun_prop)
      have hc2 : Continuous (fun x : SpaceTime ↦
          (Real.pi ^ 2 / 4 * gaussReal (1 / 2) (1 / 2) x) • (1 : STA)) :=
        (continuous_const.mul (continuous_gaussReal (1 / 2) (1 / 2))).smul
          (continuous_const : Continuous fun _ : SpaceTime ↦ (1 : STA))
      exact (hc1.mul hc2).aestronglyMeasurable
    · rw [paperLcstConv_apply, hm_eq x, Algebra.mul_smul_comm, mul_one, norm_smul]
      have hpos_sc : 0 ≤ Real.pi ^ 2 / 4 * gaussReal (1 / 2) (1 / 2) x :=
        mul_nonneg (by positivity) (by rw [gaussReal_apply]; exact (Real.exp_pos _).le)
      have hn1 : ‖expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)‖ = 1 := by
        have h1 := norm_mul_expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2) (1 : STA)
        rw [one_mul] at h1
        exact h1.trans norm_one_sta
      rw [Real.norm_of_nonneg hpos_sc, hn1, mul_one]
  have hnc_f0 : ¬Commute (f 0) i₃ := by
    have hf0 : f 0 = eₜ := by simp [f, gaussReal_apply]
    rw [hf0]
    exact not_commute_eₜ_i₃
  have hnc_g0 : ¬Commute (g 0) i₃ := by
    have hg0 : g 0 = -eₜ := by simp [g, gaussReal_apply]
    rw [hg0]
    intro h
    apply not_commute_eₜ_i₃
    exact neg_inj.mp (by simpa [Commute, SemiconjBy] using h.eq)
  have hne_pt : paperLcstConv A f g x₀ ≠ lcstConv A f g x₀ := by
    rw [paperLcstConv_apply, lcstConv_apply, hm_eq x₀]
    have hx0_norm : ‖x₀.2‖ = 1 := by simp [x₀]
    have hang : A 0 0 / (2 * A 0 1) * ‖x₀.2‖ ^ 2 = 1 / 2 := by simp [A, hx0_norm]
    rw [hang, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    have hcoeff_pos : 0 < Real.pi ^ 2 / 4 * gaussReal (1 / 2) (1 / 2) x₀ := by
      have hg_pos : 0 < gaussReal (1 / 2) (1 / 2) x₀ := by
        rw [gaussReal_apply]; exact Real.exp_pos _
      positivity
    intro heq
    have hsin := congrArg (fun z ↦ staTrace (z * (-i₃))) heq
    rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      staTrace_expI3_mul_neg_i₃, staTrace_expI3_mul_neg_i₃, Real.sin_neg] at hsin
    have hsin_pos : 0 < Real.sin (1 / 2 : ℝ) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by have := Real.pi_gt_three; linarith)
    nlinarith
  have hne_spec : lcst A (paperLcstConv A f g) 0 ≠ lcst A f 0 * sft g (0, (1 / A 0 1) • 0) := by
    have hlhs : lcst A (paperLcstConv A f g) 0 =
        (lcstScale 1 * (Real.pi ^ 2 / 4)) •
          ∫ x : SpaceTime, gaussReal (1 / 2) (1 / 2) x • expI3 (‖x.2‖ ^ 2) := by
      rw [lcst_apply_of_b_ne_zero hb]
      have hrew : (fun x : SpaceTime ↦
            expEt (-((0 : SpaceTime).1) * x.1) * paperLcstConv A f g x *
              lcstKernel A x.2 (0 : SpaceTime).2) =
          fun x : SpaceTime ↦
            (lcstScale 1 * (Real.pi ^ 2 / 4)) •
              (gaussReal (1 / 2) (1 / 2) x • expI3 (‖x.2‖ ^ 2)) := by
        funext x
        rw [paperLcstConv_apply, hm_eq x, lcstKernel_apply]
        have ha0 : A 0 0 = 1 := by simp [A]
        have ha1 : A 0 1 = 1 := by simp [A]
        have hd1 : A 1 1 = 1 := by simp [A]
        rw [ha0, ha1, hd1]
        simp only [Prod.fst_zero, Prod.snd_zero, neg_zero, zero_mul, expEt_zero, one_mul,
          norm_zero, zero_pow two_ne_zero, mul_zero, inner_zero_right, add_zero]
        simp only [mul_smul_comm, smul_mul_assoc, mul_one, smul_smul, ← expI3_add]
        congr 1
        · ring
        · congr 1; ring
      rw [hrew, integral_smul]
    have hrhs : lcst A f 0 * sft g (0, (1 / A 0 1) • 0) =
        (lcstScale 1 * Real.pi ^ 4) • (1 : STA) := by
      rw [lcst_eq_sft_chirp hb, hf_cancel]
      have ha1 : A 0 1 = 1 := by simp [A]
      have hf0 : sft (fun y ↦ gaussReal 1 1 y • eₜ) 0 = (Real.pi ^ 2) • eₜ := by
        rw [sft_gaussReal_one]; simp [gaussReal_apply]
      have hg0 : sft g 0 = (Real.pi ^ 2) • (-eₜ) := by
        dsimp only [g]; rw [sft_gaussReal_one]; simp [gaussReal_apply]
      have h0eq : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) = (0 : SpaceTime) := rfl
      simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, norm_zero, zero_pow two_ne_zero,
        mul_zero, expI3_zero, mul_one, ha1]
      rw [h0eq, hf0, hg0]
      simp only [smul_mul_assoc, mul_smul_comm, smul_neg, mul_neg, eₜ_mul_eₜ, neg_neg,
        smul_smul]
      congr 1; ring
    have hint_lhs : Integrable
        (fun x : SpaceTime ↦ gaussReal (1 / 2) (1 / 2) x • expI3 (‖x.2‖ ^ 2)) := by
      refine (integrable_gaussReal (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2)).mono' ?_ (.of_forall fun x ↦ ?_)
      · exact ((continuous_gaussReal (1 / 2) (1 / 2)).smul
          (continuous_expI3.comp (continuous_snd.norm.pow 2))).aestronglyMeasurable
      · have hg_nn : 0 ≤ gaussReal (1 / 2) (1 / 2) x := by
          rw [gaussReal_apply]; exact (Real.exp_pos _).le
        have hn : ‖expI3 (‖x.2‖ ^ 2)‖ = 1 := by
          have h := norm_expEt_mul_mul_expI3 0 (‖x.2‖ ^ 2) (1 : STA)
          simp only [expEt_zero, one_mul, norm_one_sta] at h
          exact h
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hg_nn, hn, mul_one]
    let trCLM : STA →L[ℝ] ℝ := staTrace.toContinuousLinearMap
    have htr_lhs : staTrace (lcst A (paperLcstConv A f g) 0) =
        (lcstScale 1 * (Real.pi ^ 2 / 4)) *
          ∫ x : SpaceTime, gaussReal (1 / 2) (1 / 2) x * Real.cos (‖x.2‖ ^ 2) := by
      rw [hlhs, map_smul, smul_eq_mul]
      congr 1
      change trCLM (∫ x : SpaceTime, gaussReal (1 / 2) (1 / 2) x • expI3 (‖x.2‖ ^ 2)) = _
      rw [← trCLM.integral_comp_comm hint_lhs]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [trCLM, LinearMap.coe_toContinuousLinearMap']
      rw [map_smul, smul_eq_mul, staTrace_expI3]
    have hint_gauss : ∫ x : SpaceTime, gaussReal (1 / 2) (1 / 2) x = 4 * Real.pi ^ 2 := by
      have hs := sft_gaussReal (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
        (1 : STA) 0
      have hleft : sft (fun x : SpaceTime ↦ gaussReal (1 / 2) (1 / 2) x • (1 : STA)) 0 =
          (∫ x : SpaceTime, gaussReal (1 / 2) (1 / 2) x) • (1 : STA) := by
        rw [sft_apply]
        have hrew : (fun x : SpaceTime ↦ expEt (-((0 : SpaceTime).1) * x.1) *
            (gaussReal (1 / 2) (1 / 2) x • (1 : STA)) * expI3 (-⟪x.2, (0 : SpaceTime).2⟫)) =
            fun x ↦ gaussReal (1 / 2) (1 / 2) x • (1 : STA) := by funext x; simp
        rw [hrew, integral_smul_const]
      have h0 : gaussReal (1 / (4 * (1 / 2))) (1 / (4 * (1 / 2))) 0 = 1 := by
        simp [gaussReal_apply]
      rw [hleft, h0, mul_one] at hs
      have htr := congrArg staTrace hs
      simp only [map_smul, smul_eq_mul, staTrace_one, mul_one] at htr
      rw [htr, ← Real.rpow_add (by positivity)]
      norm_num
      ring
    have htr_rhs : staTrace (lcst A f 0 * sft g (0, (1 / A 0 1) • 0)) =
        (lcstScale 1 * (Real.pi ^ 2 / 4)) * ∫ x : SpaceTime, gaussReal (1 / 2) (1 / 2) x := by
      rw [hrhs, hint_gauss, map_smul, smul_eq_mul, staTrace_one, mul_one]
      ring
    have hint_cos :
        Integrable (fun x : SpaceTime ↦ gaussReal (1 / 2) (1 / 2) x * Real.cos (‖x.2‖ ^ 2)) := by
      have h := trCLM.integrable_comp hint_lhs
      refine h.congr (.of_forall fun x ↦ ?_)
      dsimp only [trCLM, LinearMap.coe_toContinuousLinearMap']
      rw [map_smul, smul_eq_mul, staTrace_expI3]
    have hpos_int :
        0 < ∫ x : SpaceTime, gaussReal (1 / 2) (1 / 2) x * (1 - Real.cos (‖x.2‖ ^ 2)) := by
      let S : Set (EuclideanSpace ℝ (Fin 3)) :=
        {u | ∀ k : Fin 3, u k ∈ Set.Icc (1 / 2 : ℝ) 1}
      let B : Set SpaceTime := Set.Icc (0 : ℝ) 1 ×ˢ S
      have hS_meas : MeasurableSet S := by
        have heq : S =
            ⋂ k : Fin 3, {u : EuclideanSpace ℝ (Fin 3) | u k ∈ Set.Icc (1 / 2 : ℝ) 1} := by
          ext u; simp [S]
        rw [heq]
        exact MeasurableSet.iInter fun k ↦
          (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).measurable measurableSet_Icc
      have hB_meas : MeasurableSet B := measurableSet_Icc.prod hS_meas
      have hS_vol : volume S = ENNReal.ofReal ((1 / 2 : ℝ) ^ 3) := by
        have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ)) volume volume :=
          PiLp.volume_preserving_ofLp (Fin 3)
        have hpre : (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹'
            (Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (1 / 2 : ℝ) 1)) = S := by
          ext u
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, S,
            Set.mem_ofPred_eq]
        rw [← hpre, hmp.measure_preimage
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
        simp only [volume_pi_pi, Real.volume_Icc, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)]
        congr 2; norm_num
      have hB_vol : volume B = ENNReal.ofReal (1 / 8 : ℝ) := by
        dsimp only [B]
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
          ENNReal.ofReal_one, one_mul, hS_vol]
        congr 1; norm_num
      let φ : SpaceTime → ℝ := fun x ↦ gaussReal (1 / 2) (1 / 2) x * (1 - Real.cos (‖x.2‖ ^ 2))
      have hφ_int : Integrable φ := by
        refine ((integrable_gaussReal (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2).mono' ?_ (.of_forall fun x ↦ ?_)
        · exact ((continuous_gaussReal (1 / 2) (1 / 2)).mul
            (continuous_const.sub
              (Real.continuous_cos.comp (continuous_snd.norm.pow 2)))).aestronglyMeasurable
        · have hg_nn : 0 ≤ gaussReal (1 / 2) (1 / 2) x := by
            rw [gaussReal_apply]; exact (Real.exp_pos _).le
          have hc : |1 - Real.cos (‖x.2‖ ^ 2)| ≤ 2 := by
            have := Real.abs_cos_le_one (‖x.2‖ ^ 2)
            rw [abs_le] at this ⊢
            constructor <;> linarith
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg_nn]
          nlinarith
      have hφ_nonneg : ∀ x : SpaceTime, 0 ≤ φ x := fun x ↦ by
        have hg_nn : 0 ≤ gaussReal (1 / 2) (1 / 2) x := by
          rw [gaussReal_apply]; exact (Real.exp_pos _).le
        exact mul_nonneg hg_nn (sub_nonneg.mpr (Real.cos_le_one _))
      let c : ℝ := Real.exp (-2) * (1 - Real.cos (3 / 4 : ℝ))
      have hc_pos : 0 < c := by
        have hlt : Real.cos (3 / 4 : ℝ) < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
            ⟨by norm_num, by have := Real.pi_gt_three; linarith⟩ (by norm_num)
        rw [Real.cos_zero] at hlt
        exact mul_pos (Real.exp_pos _) (sub_pos.mpr hlt)
      have hB_le : ∀ x ∈ B, c ≤ φ x := by
        rintro x ⟨⟨ht0, ht1⟩, hu⟩
        have htsq : x.1 ^ 2 ≤ 1 := by nlinarith
        have hu0 : 1 / 2 ≤ x.2 0 ∧ x.2 0 ≤ 1 := hu 0
        have hu1 : 1 / 2 ≤ x.2 1 ∧ x.2 1 ≤ 1 := hu 1
        have hu2 : 1 / 2 ≤ x.2 2 ∧ x.2 2 ≤ 1 := hu 2
        have husq : ‖x.2‖ ^ 2 = x.2 0 ^ 2 + x.2 1 ^ 2 + x.2 2 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have hu_lo : (3 / 4 : ℝ) ≤ ‖x.2‖ ^ 2 := by rw [husq]; nlinarith
        have hu_hi : ‖x.2‖ ^ 2 ≤ 3 := by rw [husq]; nlinarith
        have hg_lb : Real.exp (-2) ≤ gaussReal (1 / 2) (1 / 2) x := by
          rw [gaussReal_apply]
          apply Real.exp_le_exp.mpr
          nlinarith
        have hcos_ub : Real.cos (‖x.2‖ ^ 2) ≤ Real.cos (3 / 4 : ℝ) := by
          refine Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) ?_ hu_lo
          have := Real.pi_gt_three; linarith
        exact mul_le_mul hg_lb (by linarith) (by linarith [Real.cos_le_one (3 / 4 : ℝ)])
          (by rw [gaussReal_apply]; exact (Real.exp_pos _).le)
      have hc_int : IntegrableOn (fun _ : SpaceTime ↦ c) B :=
        integrableOn_const (by rw [hB_vol]; exact ENNReal.ofReal_ne_top)
      have hB_mono : (1 / 8 : ℝ) * c ≤ ∫ x in B, φ x := by
        have hm := setIntegral_mono_on hc_int hφ_int.integrableOn hB_meas hB_le
        rw [setIntegral_const, Measure.real, hB_vol, ENNReal.toReal_ofReal (by norm_num),
          smul_eq_mul] at hm
        exact hm
      have h_full : ∫ x in B, φ x ≤ ∫ x : SpaceTime, φ x := by
        rw [← integral_indicator hB_meas]
        refine integral_mono (hφ_int.indicator hB_meas) hφ_int fun x ↦ ?_
        by_cases hx : x ∈ B
        · simp [hx]
        · simp [hx, hφ_nonneg x]
      have hpos : 0 < (1 / 8 : ℝ) * c := by positivity
      linarith
    have hdiff : 0 < staTrace (lcst A f 0 * sft g (0, (1 / A 0 1) • 0)) -
        staTrace (lcst A (paperLcstConv A f g) 0) := by
      rw [htr_rhs, htr_lhs, ← mul_sub, ← integral_sub
        (integrable_gaussReal (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2))
        hint_cos]
      have hrew : (fun x : SpaceTime ↦
            gaussReal (1 / 2) (1 / 2) x - gaussReal (1 / 2) (1 / 2) x * Real.cos (‖x.2‖ ^ 2)) =
          fun x : SpaceTime ↦ gaussReal (1 / 2) (1 / 2) x * (1 - Real.cos (‖x.2‖ ^ 2)) := by
        funext x; ring
      rw [hrew]
      have hsc_pos : 0 < lcstScale 1 * (Real.pi ^ 2 / 4) := by
        have := lcstScale_pos (one_ne_zero : (1 : ℝ) ≠ 0)
        positivity
      exact mul_pos hsc_pos hpos_int
    intro heq
    have htr := congrArg staTrace heq
    linarith
  exact ⟨hf_int, hg_int, hnc_f0, hnc_g0, hp_int, hne_pt, hne_spec⟩

/-! ### 5. Definition 4.2 & Theorem 4.3: temporal scaling and left chirp -/

/-- **Erratum 5a (`\label{thm4.3}`, eq. `\ref{eq4.13}`, line 548)**:
in `arXiv:2405.10990v1`, Theorem 4.3 scales both temporal and spatial coordinates as
$g(\boldsymbol{x}/b) = g(x_t/b, \underline{x}/b)$ instead of $g(x_t, \underline{x}/b)$.
On $A = \begin{pmatrix} 0 & 2 \\ -1/2 & 0 \end{pmatrix} \in SL(2, \mathbb{R})$ ($b = 2$,
$a = d = 0$) and unit Gaussians $f = g = e^{-x_t^2 - \underline{x}^2}$, every hypothesis of
`lcst_mul_spatial_scale` holds while
$\mathcal{L}_A[f(\boldsymbol{x}) g(\boldsymbol{x}/b)](0) \neq
\frac{1}{(2\pi)^4}(\mathcal{L}_A[f] \otimes_{\mathrm{paper}} \mathcal{F}_{\mathrm{SFT}}[g])(0)$. -/
theorem counterexample_thm4_3_temporal_scaling :
    let A : SL(2, ℝ) := ⟨!![0, 2; -1 / 2, 0], by rw [Matrix.det_fin_two]; norm_num⟩
    let f : SpaceTime → STA := fun y ↦ gaussReal 1 1 y • (1 : STA)
    let g : SpaceTime → STA := fun z ↦ gaussReal 1 1 z • (1 : STA)
    let y₀ : SpaceTime := (1, 0)
    A 0 1 ≠ 0 ∧ Continuous g ∧ Integrable f ∧ Integrable g ∧ Integrable (sft g) ∧
      Integrable (fun y ↦ f y * g ((1 / A 0 1) • y.1, (1 / A 0 1) • y.2)) ∧
      Integrable (lcst A f) ∧
      g (y₀.1, (1 / A 0 1) • y₀.2) ≠ g ((1 / A 0 1) • y₀.1, (1 / A 0 1) • y₀.2) ∧
      lcst A (fun y ↦ f y * g ((1 / A 0 1) • y.1, (1 / A 0 1) • y.2)) 0 ≠
        ((1 / (2 * Real.pi)) ^ (4 : ℕ)) • paperLcstProdConv A (lcst A f) (sft g) 0 := by
  intro A f g y₀
  have hb : A 0 1 ≠ 0 := by simp [A]
  have ha0 : A 0 0 = 0 := by simp [A]
  have hd0 : A 1 1 = 0 := by simp [A]
  have hb2 : A 0 1 = 2 := by simp [A]
  have hg_cont : Continuous g :=
    (continuous_gaussReal 1 1).smul (continuous_const : Continuous fun _ : SpaceTime ↦ (1 : STA))
  have hf : Integrable f := integrable_gaussReal_smul one_pos one_pos (1 : STA)
  have hg : Integrable g := integrable_gaussReal_smul one_pos one_pos (1 : STA)
  have hsg : Integrable (sft g) := integrable_sft_gaussReal one_pos one_pos (1 : STA)
  have hfg_int : Integrable (fun y : SpaceTime ↦
      f y * g ((1 / A 0 1) • y.1, (1 / A 0 1) • y.2)) := by
    have hrew : (fun y : SpaceTime ↦ f y * g ((1 / A 0 1) • y.1, (1 / A 0 1) • y.2)) =
        fun y : SpaceTime ↦ gaussReal (5 / 4) (5 / 4) y • (1 : STA) := by
      funext y
      dsimp only [f, g]
      rw [smul_mul_smul_comm, mul_one, gaussReal_apply, gaussReal_apply, gaussReal_apply,
        ← Real.exp_add, hb2]
      congr 2
      simp only [smul_eq_mul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    rw [hrew]
    exact integrable_gaussReal_smul (by norm_num) (by norm_num) (1 : STA)
  have hLf_int : Integrable (lcst A f) := by
    have hrew : lcst A f = fun w : SpaceTime ↦
        (lcstScale 2 * Real.pi ^ 2) • (gaussReal (1 / 4) (1 / 16) w • (1 : STA)) := by
      funext w
      rw [lcst_apply_of_b_ne_zero hb]
      have hint : (fun y : SpaceTime ↦ expEt (-w.1 * y.1) * f y * lcstKernel A y.2 w.2) =
          fun y : SpaceTime ↦ lcstScale 2 •
            (expEt (-w.1 * y.1) * (gaussReal 1 1 y • (1 : STA)) *
              expI3 (-⟪y.2, (1 / 2 : ℝ) • w.2⟫)) := by
        funext y
        dsimp only [f]
        rw [lcstKernel_apply, ha0, hd0, hb2]
        simp only [zero_div, zero_mul, add_zero, zero_sub, real_inner_smul_right,
          Algebra.mul_smul_comm]
        congr 3
        ring
      have hsft_w :
          (∫ a : SpaceTime, expEt (-w.1 * a.1) * (gaussReal 1 1 a • (1 : STA)) *
            expI3 (-⟪a.2, (1 / 2 : ℝ) • w.2⟫)) =
            sft (fun y ↦ gaussReal 1 1 y • (1 : STA)) (w.1, (1 / 2 : ℝ) • w.2) :=
        (sft_apply (fun y : SpaceTime ↦ gaussReal 1 1 y • (1 : STA))
          (w.1, (1 / 2 : ℝ) • w.2)).symm
      rw [hint, integral_smul, hsft_w, sft_gaussReal_one, smul_smul, smul_smul]
      congr 1
      rw [gaussReal_apply, gaussReal_apply, mul_assoc]
      congr 2
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    rw [hrew]
    have hsm : Integrable ((lcstScale 2 * Real.pi ^ 2) •
        fun x : SpaceTime ↦ gaussReal (1 / 4) (1 / 16) x • (1 : STA)) :=
      (integrable_gaussReal_smul (by norm_num : (0 : ℝ) < 1 / 4)
        (by norm_num : (0 : ℝ) < 1 / 16) (1 : STA)).smul (lcstScale 2 * Real.pi ^ 2)
    exact hsm.congr (.of_forall fun w ↦ Pi.smul_apply _ _ w)
  have hf_comm : ∀ x : SpaceTime,
      Commute (f x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) eₜ := fun x ↦ by
    dsimp only [f]
    simp only [ha0, zero_div, zero_mul, expI3_zero, mul_one]
    exact (Commute.one_left eₜ).smul_left _
  have hsg_comm : ∀ v : SpaceTime, Commute (sft g v) i₃ := fun v ↦ by
    dsimp only [g]
    rw [sft_gaussReal_one]
    exact (Commute.one_left i₃).smul_left _
  have hg_comm : ∀ x : SpaceTime, Commute (g x) i₃ := fun x ↦
    (Commute.one_left i₃).smul_left _
  have hpt_ne : g (y₀.1, (1 / A 0 1) • y₀.2) ≠ g ((1 / A 0 1) • y₀.1, (1 / A 0 1) • y₀.2) := by
    dsimp only [g, y₀]
    rw [hb2, smul_zero, gaussReal_apply, gaussReal_apply]
    intro heq
    have htr := congrArg staTrace heq
    simp only [norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero, smul_eq_mul, mul_one,
      map_smul, staTrace_one, Real.exp_eq_exp] at htr
    norm_num at htr
  have hpaper_eq : paperLcstProdConv A (lcst A f) (sft g) 0 =
      lcstProdConv A (lcst A f) (sft g) 0 := by
    rw [paperLcstProdConv_apply, lcstProdConv_apply, stConv_apply]
    simp only [hd0, zero_div, zero_mul, expI3_zero, one_mul, mul_one]
  have hrhs_eq := lcst_mul_spatial_scale hb hg_cont hf hg hsg hf_comm hsg_comm hg_comm 0
  have hL1 : lcst A (fun y ↦ f y * g ((1 / A 0 1) • y.1, (1 / A 0 1) • y.2)) 0 =
      (lcstScale 2 * (Real.pi / (5 / 4 : ℝ)) ^ (1 / 2 : ℝ) *
        (Real.pi / (5 / 4 : ℝ)) ^ (3 / 2 : ℝ)) • (1 : STA) := by
    rw [lcst_apply_of_b_ne_zero hb]
    have hrew : (fun y : SpaceTime ↦ expEt (-((0 : SpaceTime).1) * y.1) *
          (f y * g ((1 / A 0 1) • y.1, (1 / A 0 1) • y.2)) * lcstKernel A y.2 (0 : SpaceTime).2) =
        fun y : SpaceTime ↦ lcstScale 2 • (gaussReal (5 / 4) (5 / 4) y • (1 : STA)) := by
      funext y
      dsimp only [f, g]
      rw [lcstKernel_apply, ha0, hd0, hb2]
      simp only [Prod.fst_zero, Prod.snd_zero, neg_zero, zero_mul, expEt_zero,
        zero_div, norm_zero, zero_pow two_ne_zero, mul_zero, inner_zero_right, add_zero, sub_self,
        expI3_zero, mul_one, mul_smul_comm, smul_smul]
      congr 1
      rw [gaussReal_apply, gaussReal_apply, gaussReal_apply, ← Real.exp_add, smul_eq_mul,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      congr 2; dsimp only; ring
    rw [hrew, integral_smul]
    have hs := sft_gaussReal (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num : (0 : ℝ) < 5 / 4)
      (1 : STA) 0
    have hlhs_s : sft (fun y : SpaceTime ↦ gaussReal (5 / 4) (5 / 4) y • (1 : STA)) 0 =
        ∫ y : SpaceTime, gaussReal (5 / 4) (5 / 4) y • (1 : STA) := by
      rw [sft_apply]; simp
    have h0 : gaussReal (1 / (4 * (5 / 4))) (1 / (4 * (5 / 4))) 0 = 1 := by simp [gaussReal_apply]
    rw [hlhs_s, h0, mul_one] at hs
    rw [hs, smul_smul]
    congr 1; ring
  have hL2 : lcst A (fun y ↦ f y * g (y.1, (1 / A 0 1) • y.2)) 0 =
      (lcstScale 2 * (Real.pi / 2) ^ (1 / 2 : ℝ) *
        (Real.pi / (5 / 4 : ℝ)) ^ (3 / 2 : ℝ)) • (1 : STA) := by
    rw [lcst_apply_of_b_ne_zero hb]
    have hrew : (fun y : SpaceTime ↦ expEt (-((0 : SpaceTime).1) * y.1) *
          (f y * g (y.1, (1 / A 0 1) • y.2)) * lcstKernel A y.2 (0 : SpaceTime).2) =
        fun y : SpaceTime ↦ lcstScale 2 • (gaussReal 2 (5 / 4) y • (1 : STA)) := by
      funext y
      dsimp only [f, g]
      rw [lcstKernel_apply, ha0, hd0, hb2]
      simp only [Prod.fst_zero, Prod.snd_zero, neg_zero, zero_mul, expEt_zero,
        zero_div, norm_zero, zero_pow two_ne_zero, mul_zero, inner_zero_right, add_zero, sub_self,
        expI3_zero, mul_one, mul_smul_comm, smul_smul]
      congr 1
      rw [gaussReal_apply, gaussReal_apply, gaussReal_apply, ← Real.exp_add, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      congr 2; dsimp only; ring
    rw [hrew, integral_smul]
    have hs := sft_gaussReal (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 5 / 4)
      (1 : STA) 0
    have hlhs_s : sft (fun y : SpaceTime ↦ gaussReal 2 (5 / 4) y • (1 : STA)) 0 =
        ∫ y : SpaceTime, gaussReal 2 (5 / 4) y • (1 : STA) := by
      rw [sft_apply]; simp
    have h0 : gaussReal (1 / (4 * 2)) (1 / (4 * (5 / 4))) 0 = 1 := by simp [gaussReal_apply]
    rw [hlhs_s, h0, mul_one] at hs
    rw [hs, smul_smul]
    congr 1; ring
  have hne : lcst A (fun y ↦ f y * g ((1 / A 0 1) • y.1, (1 / A 0 1) • y.2)) 0 ≠
      ((1 / (2 * Real.pi)) ^ (4 : ℕ)) • paperLcstProdConv A (lcst A f) (sft g) 0 := by
    rw [hpaper_eq, ← hrhs_eq, hL1, hL2]
    intro heq
    have htr := congrArg staTrace heq
    simp only [map_smul, smul_eq_mul, staTrace_one, mul_one] at htr
    have hsc_pos : 0 < lcstScale 2 := lcstScale_pos (by norm_num)
    have hsp_pos : 0 < (Real.pi / (5 / 4 : ℝ)) ^ (3 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hlt_base : Real.pi / 2 < Real.pi / (5 / 4 : ℝ) := by
      have hpi := Real.pi_pos; linarith
    have hlt_pow : (Real.pi / 2) ^ (1 / 2 : ℝ) < (Real.pi / (5 / 4 : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) hlt_base (by norm_num)
    have hmul_lt : lcstScale 2 * (Real.pi / 2) ^ (1 / 2 : ℝ) *
          (Real.pi / (5 / 4 : ℝ)) ^ (3 / 2 : ℝ) <
        lcstScale 2 * (Real.pi / (5 / 4 : ℝ)) ^ (1 / 2 : ℝ) *
          (Real.pi / (5 / 4 : ℝ)) ^ (3 / 2 : ℝ) := by
      have h1 : lcstScale 2 * (Real.pi / 2) ^ (1 / 2 : ℝ) <
          lcstScale 2 * (Real.pi / (5 / 4 : ℝ)) ^ (1 / 2 : ℝ) :=
        mul_lt_mul_of_pos_left hlt_pow hsc_pos
      exact mul_lt_mul_of_pos_right h1 hsp_pos
    linarith
  exact ⟨hb, hg_cont, hf, hg, hsg, hfg_int, hLf_int, hpt_ne, hne⟩

/-- **Erratum 5b (`\label{df4.2}`, eqs. `\ref{eq4.12}`–`\ref{eq4.15}`,
lines 537–569)**: even after correcting $g(\boldsymbol{x}/b)$ to $g(x_t, \underline{x}/b)$,
the left-chirp formula `paperLcstProdConv` from Definition `\ref{df4.2}` (`eq4.12`) fails for
non-commuting $e_t$-valued signals when $d \neq 0$. On
$A = \begin{pmatrix} 0 & 1 \\ -1 & 1 \end{pmatrix}$ ($a = 0, b = d = 1$),
$f(\boldsymbol{y}) = e^{-y_t^2 - \underline{y}^2} e_t$,
$g(\boldsymbol{z}) = e^{-z_t^2 - \underline{z}^2}$, and $\boldsymbol{w}_0 = (0, e_1)$, every
hypothesis of `lcst_mul_spatial_scale` holds while
$\frac{1}{(2\pi)^4} (\mathcal{L}_A[f] \otimes_{\mathrm{paper}} \mathcal{F}_{\mathrm{SFT}}[g])
(\boldsymbol{w}_0) \neq \mathcal{L}_A[f(y_t, \underline{y}) g(y_t, \underline{y}/b)]
(\boldsymbol{w}_0)$. -/
theorem counterexample_df4_2_left_chirp_noncomm :
    let A : SL(2, ℝ) := ⟨!![0, 1; -1, 1], by rw [Matrix.det_fin_two]; norm_num⟩
    let f : SpaceTime → STA := fun y ↦ gaussReal 1 1 y • eₜ
    let g : SpaceTime → STA := fun z ↦ gaussReal 1 1 z • (1 : STA)
    let w₀ : SpaceTime := (0, EuclideanSpace.single 0 1)
    A 0 1 ≠ 0 ∧ A 1 1 ≠ 0 ∧ Continuous g ∧ Integrable f ∧ Integrable g ∧ Integrable (sft g) ∧
      (∀ x : SpaceTime, Commute (f x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) eₜ) ∧
      (∀ v : SpaceTime, Commute (sft g v) i₃) ∧
      (∀ x : SpaceTime, Commute (g x) i₃) ∧
      ((1 / (2 * Real.pi)) ^ (4 : ℕ)) • paperLcstProdConv A (lcst A f) (sft g) w₀ ≠
        lcst A (fun y ↦ f y * g (y.1, (1 / A 0 1) • y.2)) w₀ ∧
      eₜ * expI3 (Real.pi / 4) ≠ expI3 (Real.pi / 4) * eₜ := by
  intro A f g w₀
  have hb : A 0 1 ≠ 0 := by simp [A]
  have hd : A 1 1 ≠ 0 := by simp [A]
  have ha0 : A 0 0 = 0 := by simp [A]
  have hb1 : A 0 1 = 1 := by simp [A]
  have hd1 : A 1 1 = 1 := by simp [A]
  have hg_cont : Continuous g :=
    (continuous_gaussReal 1 1).smul (continuous_const : Continuous fun _ : SpaceTime ↦ (1 : STA))
  have hf : Integrable f := integrable_gaussReal_smul one_pos one_pos eₜ
  have hg : Integrable g := integrable_gaussReal_smul one_pos one_pos (1 : STA)
  have hsg : Integrable (sft g) := integrable_sft_gaussReal one_pos one_pos (1 : STA)
  have hf_comm : ∀ x : SpaceTime,
      Commute (f x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) eₜ := fun x ↦ by
    dsimp only [f]
    simp only [ha0, zero_div, zero_mul, expI3_zero, mul_one]
    exact (Commute.refl eₜ).smul_left _
  have hsg_comm : ∀ v : SpaceTime, Commute (sft g v) i₃ := fun v ↦ by
    dsimp only [g]
    rw [sft_gaussReal_one]
    exact (Commute.one_left i₃).smul_left _
  have hg_comm : ∀ x : SpaceTime, Commute (g x) i₃ := fun x ↦
    (Commute.one_left i₃).smul_left _
  have hst_eval : ∀ u : SpaceTime,
      (lcst A f u * expI3 (-(A 1 1 / (2 * A 0 1) * ‖u.2‖ ^ 2))) * sft g (w₀ - u) =
        (lcstScale 1 * Real.pi ^ 4 *
          (gaussReal (1 / 4) (1 / 4) u * gaussReal (1 / 4) (1 / 4) (w₀ - u))) • eₜ := by
    intro u
    rw [lcst_eq_sft_chirp hb, hb1, hd1, ha0]
    simp only [zero_div, zero_mul, expI3_zero, mul_one, one_div, inv_one, one_smul]
    have hf_u : sft f u = (Real.pi ^ 2 * gaussReal (1 / 4) (1 / 4) u) • eₜ := by
      dsimp only [f]; exact sft_gaussReal_one eₜ u
    have hg_u : sft g (w₀ - u) = (Real.pi ^ 2 * gaussReal (1 / 4) (1 / 4) (w₀ - u)) • (1 : STA) :=
      sft_gaussReal_one (1 : STA) (w₀ - u)
    change lcstScale 1 • (sft f u * expI3 (2⁻¹ * ‖u.2‖ ^ 2)) *
        expI3 (-(2⁻¹ * ‖u.2‖ ^ 2)) * sft g (w₀ - u) = _
    rw [smul_mul_assoc, mul_assoc (sft f u), expI3_mul_neg, mul_one, hf_u, hg_u]
    simp only [one_div, mul_smul_comm, mul_one, smul_smul]
    congr 1; ring
  let I : ℝ := ∫ u : SpaceTime,
    gaussReal (1 / 4) (1 / 4) u * gaussReal (1 / 4) (1 / 4) (w₀ - u)
  have hI_pos : 0 < I := by
    let S : Set (EuclideanSpace ℝ (Fin 3)) := {u | ∀ k : Fin 3, u k ∈ Set.Icc (0 : ℝ) 1}
    let B : Set SpaceTime := Set.Icc (0 : ℝ) 1 ×ˢ S
    have hS_meas : MeasurableSet S := by
      have heq : S = ⋂ k : Fin 3, {u : EuclideanSpace ℝ (Fin 3) | u k ∈ Set.Icc (0 : ℝ) 1} := by
        ext u; simp [S]
      rw [heq]
      exact MeasurableSet.iInter fun k ↦
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).measurable measurableSet_Icc
    have hB_meas : MeasurableSet B := measurableSet_Icc.prod hS_meas
    have hS_vol : volume S = 1 := by
      have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ)) volume volume :=
        PiLp.volume_preserving_ofLp (Fin 3)
      have hpre : (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹'
          (Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1)) = S := by
        ext u
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, S,
          Set.mem_ofPred_eq]
      rw [← hpre, hmp.measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
      simp only [volume_pi_pi, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one]
    have hB_vol : volume B = 1 := by
      dsimp only [B]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one, hS_vol, one_mul]
    let φ : SpaceTime → ℝ := fun u ↦
      gaussReal (1 / 4) (1 / 4) u * gaussReal (1 / 4) (1 / 4) (w₀ - u)
    have hφ_int : Integrable φ := by
      refine (integrable_gaussReal (by norm_num : (0 : ℝ) < 1 / 4)
        (by norm_num : (0 : ℝ) < 1 / 4)).mono' ?_ (.of_forall fun u ↦ ?_)
      · exact ((continuous_gaussReal (1 / 4) (1 / 4)).mul
          ((continuous_gaussReal (1 / 4) (1 / 4)).comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable
      · have hg1_nn : 0 ≤ gaussReal (1 / 4) (1 / 4) u := by
          rw [gaussReal_apply]; exact (Real.exp_pos _).le
        have hg2_nn : 0 ≤ gaussReal (1 / 4) (1 / 4) (w₀ - u) := by
          rw [gaussReal_apply]; exact (Real.exp_pos _).le
        have hg2_le : gaussReal (1 / 4) (1 / 4) (w₀ - u) ≤ 1 := by
          rw [gaussReal_apply]
          exact Real.exp_le_one_iff.mpr
            (by nlinarith [sq_nonneg (w₀ - u).1, sq_nonneg ‖(w₀ - u).2‖])
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg1_nn hg2_nn)]
        exact mul_le_of_le_one_right hg1_nn hg2_le
    have hφ_nonneg : ∀ u : SpaceTime, 0 ≤ φ u := fun u ↦ by
      dsimp only [φ]
      rw [gaussReal_apply, gaussReal_apply]
      exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    let c : ℝ := Real.exp (-2)
    have hc_pos : 0 < c := Real.exp_pos _
    have hB_le : ∀ u ∈ B, c ≤ φ u := by
      rintro u ⟨⟨ht0, ht1⟩, hu⟩
      have htsq : u.1 ^ 2 ≤ 1 := by nlinarith
      have hu0 : 0 ≤ u.2 0 ∧ u.2 0 ≤ 1 := hu 0
      have hu1 : 0 ≤ u.2 1 ∧ u.2 1 ≤ 1 := hu 1
      have hu2 : 0 ≤ u.2 2 ∧ u.2 2 ≤ 1 := hu 2
      have husq : ‖u.2‖ ^ 2 ≤ 3 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        nlinarith
      have hwsq : ‖w₀.2 - u.2‖ ^ 2 ≤ 3 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, w₀,
          EuclideanSpace.single, PiLp.single_apply]
        norm_num
        nlinarith
      have h1 : -(1 / 4 : ℝ) * u.1 ^ 2 - (1 / 4 : ℝ) * ‖u.2‖ ^ 2 ≥ -1 := by linarith
      have h2 : -(1 / 4 : ℝ) * (w₀.1 - u.1) ^ 2 - (1 / 4 : ℝ) * ‖w₀.2 - u.2‖ ^ 2 ≥ -1 := by
        have hw0 : w₀.1 = 0 := rfl
        rw [hw0, zero_sub, neg_sq]
        linarith
      dsimp only [φ, c]
      rw [gaussReal_apply, gaussReal_apply, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      simp only [Prod.fst_sub, Prod.snd_sub]
      linarith
    have hc_int : IntegrableOn (fun _ : SpaceTime ↦ c) B :=
      integrableOn_const (by rw [hB_vol]; exact ENNReal.one_ne_top)
    have hB_mono : c ≤ ∫ u in B, φ u := by
      have hm := setIntegral_mono_on hc_int hφ_int.integrableOn hB_meas hB_le
      rw [setIntegral_const, Measure.real, hB_vol, ENNReal.toReal_one, one_smul] at hm
      exact hm
    have h_full : ∫ u in B, φ u ≤ I := by
      change ∫ u in B, φ u ≤ ∫ u : SpaceTime, φ u
      rw [← integral_indicator hB_meas]
      refine integral_mono (hφ_int.indicator hB_meas) hφ_int fun u ↦ ?_
      by_cases hu : u ∈ B
      · simp [hu]
      · simp [hu, hφ_nonneg u]
    linarith
  have hw0_norm : ‖w₀.2‖ = 1 := by simp [w₀]
  have hst_int : (∫ u : SpaceTime,
        (lcst A f u * expI3 (-(A 1 1 / (2 * A 0 1) * ‖u.2‖ ^ 2))) * sft g (w₀ - u)) =
      (lcstScale 1 * Real.pi ^ 4 * I) • eₜ := by
    simp_rw [hst_eval]
    rw [integral_smul_const, integral_const_mul]
  have hleft_val : ((1 / (2 * Real.pi)) ^ (4 : ℕ)) • paperLcstProdConv A (lcst A f) (sft g) w₀ =
      ((1 / (2 * Real.pi)) ^ (4 : ℕ) * (lcstScale 1 * Real.pi ^ 4 * I)) •
        (expI3 (1 / 2) * eₜ) := by
    rw [paperLcstProdConv_apply, stConv_apply, hst_int, hd1, hb1, hw0_norm]
    simp only [one_pow, mul_one, mul_smul_comm, smul_smul]
  have hright_val : lcst A (fun y ↦ f y * g (y.1, (1 / A 0 1) • y.2)) w₀ =
      ((1 / (2 * Real.pi)) ^ (4 : ℕ) * (lcstScale 1 * Real.pi ^ 4 * I)) •
        (eₜ * expI3 (1 / 2)) := by
    rw [lcst_mul_spatial_scale hb hg_cont hf hg hsg hf_comm hsg_comm hg_comm w₀,
      lcstProdConv_apply, stConv_apply, hst_int, hd1, hb1, hw0_norm]
    simp only [one_pow, mul_one, smul_mul_assoc, smul_smul]
  have hne : ((1 / (2 * Real.pi)) ^ (4 : ℕ)) • paperLcstProdConv A (lcst A f) (sft g) w₀ ≠
      lcst A (fun y ↦ f y * g (y.1, (1 / A 0 1) • y.2)) w₀ := by
    rw [hleft_val, hright_val]
    intro heq
    have htr := congrArg (fun z ↦ staTrace (z * (-iₛₜ))) heq
    have het_ist : eₜ * (-iₛₜ) = i₃ := by
      calc eₜ * (-iₛₜ) = -(eₜ * (eₜ * i₃)) := by rw [mul_neg, iₛₜ_def]
        _ = -((eₜ * eₜ) * i₃) := by rw [mul_assoc]
        _ = i₃ := by rw [eₜ_mul_eₜ, neg_one_mul, neg_neg]
    have h1 : staTrace ((expI3 (1 / 2) * eₜ) * (-iₛₜ)) = -Real.sin (1 / 2 : ℝ) := by
      have hid : (expI3 (1 / 2) * eₜ) * (-iₛₜ) =
          Real.cos (1 / 2) • i₃ - Real.sin (1 / 2) • (1 : STA) := by
        simp only [expI3_def, add_mul, smul_mul_assoc, mul_assoc, het_ist, one_mul, i₃_mul_i₃]
        module
      rw [hid, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, staTrace_i₃, staTrace_one]
      ring
    have h2 : staTrace ((eₜ * expI3 (1 / 2)) * (-iₛₜ)) = Real.sin (1 / 2 : ℝ) := by
      rw [eₜ_mul_expI3]
      have hid : (expI3 (-(1 / 2)) * eₜ) * (-iₛₜ) =
          Real.cos (1 / 2) • i₃ + Real.sin (1 / 2) • (1 : STA) := by
        simp only [expI3_def, Real.cos_neg, Real.sin_neg, add_mul, smul_mul_assoc, mul_assoc,
          het_ist, one_mul, neg_smul, neg_mul, i₃_mul_i₃]
        module
      rw [hid, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, staTrace_i₃, staTrace_one]
      ring
    simp only [smul_mul_assoc, map_smul, smul_eq_mul, h1, h2] at htr
    have hcoeff_pos : 0 < (1 / (2 * Real.pi)) ^ (4 : ℕ) * (lcstScale 1 * Real.pi ^ 4 * I) := by
      have := lcstScale_pos (one_ne_zero : (1 : ℝ) ≠ 0)
      positivity
    have hsin_pos : 0 < Real.sin (1 / 2 : ℝ) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by have := Real.pi_gt_three; linarith)
    nlinarith
  exact ⟨hb, hd, hg_cont, hf, hg, hsg, hf_comm, hsg_comm, hg_comm, hne,
    (counterexample_df4_1_chirp_commutation).2.2⟩

end Papers.arxiv_2405_10990
