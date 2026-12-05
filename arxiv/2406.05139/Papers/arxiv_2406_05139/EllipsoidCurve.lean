module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Kazan, Mustafa Altın, "A Geometric
   Application of Soliton Surfaces associated with the Betchov-Da Rios Equation using an
   Extended Darboux Frame Field in $E^{4}$", arXiv:2406.05139 (v1),
   https://arxiv.org/abs/2406.05139. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.TripleCross
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Non-Degenerate 4D Ellipsoid Betchov–Da Rios Soliton Family and Wintgen Ideal Witnesses

This module constructs and proves under standard Lean axioms a global two-frequency family of
smooth Betchov–Da Rios soliton surfaces in $\mathbb{R}^4$ lying on smooth 3-ellipsoid
hypersurfaces ($0 < w_1 < w_2$), together with its extended Darboux frame field of the second kind
$\{T, E, D, N\}$, regular ambient hypersurface geometry (non-vanishing gradient and Fréchet
derivative positively aligned with $\langle \cdot, N \rangle$), nowhere-vanishing curvatures
$\kappa_n < 0$, $\kappa_g^2 < 0$, $\tau_g^1 > 0$ depending solely on $v$, and closed-form Wintgen
ideal witnesses on `ellipsoidSoliton 1 4` for both negative and positive Gaussian torsion.

## Main declarations

* `Papers.arxiv_2406_05139.ellipsoidRate`, `Papers.arxiv_2406_05139.ellipsoidCos`,
  `Papers.arxiv_2406_05139.ellipsoidSin`, `Papers.arxiv_2406_05139.ellipsoidNormalLen`,
  `Papers.arxiv_2406_05139.ellipsoidSoliton`.
* `Papers.arxiv_2406_05139.ellipsoidHypersurfaceFun`,
  `Papers.arxiv_2406_05139.ellipsoidHypersurfaceGrad`,
  `Papers.arxiv_2406_05139.ellipsoidHypersurfaceNormal`,
  `Papers.arxiv_2406_05139.surjective_fderiv_ellipsoidHypersurfaceFun_of_mem`,
  `Papers.arxiv_2406_05139.fderiv_ellipsoidHypersurfaceFun_ellipsoidSoliton`.
* `Papers.arxiv_2406_05139.ellipsoidT`, `Papers.arxiv_2406_05139.ellipsoidE`,
  `Papers.arxiv_2406_05139.ellipsoidD`, `Papers.arxiv_2406_05139.ellipsoidN`,
  `Papers.arxiv_2406_05139.ellipsoidNNeg`, `Papers.arxiv_2406_05139.orthonormal_ellipsoidFrame`,
  `Papers.arxiv_2406_05139.ellipsoidSoliton_betchovDaRios`.
* `Papers.arxiv_2406_05139.ellipsoidKappaN`, `Papers.arxiv_2406_05139.ellipsoidKappaG2`,
  `Papers.arxiv_2406_05139.ellipsoidTauG1`.
* `Papers.arxiv_2406_05139.wintgenNegTorsionPoint`,
  `Papers.arxiv_2406_05139.ellipsoid_wintgen_neg_torsion_counterexample`,
  `Papers.arxiv_2406_05139.wintgenPosTorsionPoint`,
  `Papers.arxiv_2406_05139.ellipsoid_wintgen_pos_torsion_witness`.

## Source correspondence

* Non-degenerate intended-domain witness for Sections 1–5 of arXiv:2406.05139v1
  (`Geometric_Appl._of_Soliton_Surf_with_Betchov-Da_Rios_Eq...tex`): `ellipsoidSoliton`,
  `ellipsoidHypersurfaceFun`, `ellipsoidHypersurfaceNormal`, extended Darboux frame
  `{ellipsoidT, ellipsoidE, ellipsoidD, ellipsoidN}`, and curvatures `ellipsoidKappaN`,
  `ellipsoidKappaG2`, `ellipsoidTauG1`.
* Section 5 Wintgen ideal characterization (`Theorem 10`, lines 1537–1555): positive-torsion (`-`
  branch) witness `wintgenPosTorsionPoint` and negative-torsion (`+` branch) counterexample witness
  `wintgenNegTorsionPoint`.

## Formalization Notes

See `README.md#formalization-notes` for the sign branch on $a_{34}$ in the Wintgen ideal
characterization when $K_N < 0$, witnessed at `wintgenNegTorsionPoint` on `ellipsoidSoliton 1 4`.
-/

@[expose] public section

open WithLp
open scoped ContDiff Matrix Real RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2406_05139

/-! ### Private four-dimensional Euclidean calculus and linear algebra helpers -/

private lemma sq_sqrt_two : (√2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
private lemma eq_sum_single_fin4 (x₀ x₁ x₂ x₃ : ℝ) :
    (toLp 2 ![x₀, x₁, x₂, x₃] : EuclideanSpace ℝ (Fin 4)) =
      x₀ • PiLp.single 2 0 1 + x₁ • PiLp.single 2 1 1 +
        x₂ • PiLp.single 2 2 1 + x₃ • PiLp.single 2 3 1 := by ext i; fin_cases i <;> simp

private lemma hasDerivAt_toLp_fin4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {d₀ d₁ d₂ d₃ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t)
    (h₂ : HasDerivAt f₂ d₂ t) (h₃ : HasDerivAt f₃ d₃ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s, f₃ s] : EuclideanSpace ℝ (Fin 4)))
      (toLp 2 ![d₀, d₁, d₂, d₃]) t := by
  have hfun : (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s, f₃ s] : EuclideanSpace ℝ (Fin 4))) =
      fun s ↦ f₀ s • PiLp.single 2 0 1 + f₁ s • PiLp.single 2 1 1 +
        f₂ s • PiLp.single 2 2 1 + f₃ s • PiLp.single 2 3 1 :=
    funext fun s ↦ eq_sum_single_fin4 (f₀ s) (f₁ s) (f₂ s) (f₃ s)
  rw [hfun, eq_sum_single_fin4 d₀ d₁ d₂ d₃]
  exact (((h₀.smul_const _).add (h₁.smul_const _)).add (h₂.smul_const _)).add (h₃.smul_const _)

private lemma contDiff_toLp_fin4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ f₂ f₃ : E → ℝ} (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁)
    (h₂ : ContDiff ℝ ∞ f₂) (h₃ : ContDiff ℝ ∞ f₃) :
    ContDiff ℝ ∞ (fun x ↦ (toLp 2 ![f₀ x, f₁ x, f₂ x, f₃ x] : EuclideanSpace ℝ (Fin 4))) := by
  have hfun : (fun x ↦ (toLp 2 ![f₀ x, f₁ x, f₂ x, f₃ x] : EuclideanSpace ℝ (Fin 4))) =
      fun x ↦ f₀ x • PiLp.single 2 0 1 + f₁ x • PiLp.single 2 1 1 +
        f₂ x • PiLp.single 2 2 1 + f₃ x • PiLp.single 2 3 1 :=
    funext fun x ↦ eq_sum_single_fin4 (f₀ x) (f₁ x) (f₂ x) (f₃ x)
  rw [hfun]
  exact (((h₀.smul contDiff_const).add (h₁.smul contDiff_const)).add
    (h₂.smul contDiff_const)).add (h₃.smul contDiff_const)

private lemma contDiff_coord_fin2 (i : Fin 2) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).contDiff
private lemma contDiff_coord_fin4 (i : Fin 4) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x i) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 4 ↦ ℝ) i).contDiff
private lemma inner_fin4_eq (x y : EuclideanSpace ℝ (Fin 4)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]; simp only [RCLike.inner_apply, conj_trivial]; ring
private lemma norm_sq_fin4_eq (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
private lemma norm_eq_one_of_sq_eq_one {x : EuclideanSpace ℝ (Fin 4)}
    (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1) : ‖x‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp (by rw [norm_sq_fin4_eq, h, one_pow])

private lemma orthonormal_fin4_of_norm_and_inner {e₀ e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 4)}
    (hn₀ : ‖e₀‖ = 1) (hn₁ : ‖e₁‖ = 1) (hn₂ : ‖e₂‖ = 1) (hn₃ : ‖e₃‖ = 1)
    (h01 : ⟪e₀, e₁⟫ = 0) (h02 : ⟪e₀, e₂⟫ = 0) (h03 : ⟪e₀, e₃⟫ = 0)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0) :
    Orthonormal ℝ ![e₀, e₁, e₂, e₃] := by
  refine ⟨fun i ↦ by fin_cases i <;> simp [hn₀, hn₁, hn₂, hn₃], fun {i j} hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]

private lemma det3_fn (a b c : Fin 3 → ℝ) :
    Matrix.det ![a, b, c] = a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 +
      a 1 * b 2 * c 0 + a 2 * b 0 * c 1 - a 2 * b 1 * c 0 :=
  Matrix.det_fin_three (Matrix.of ![a, b, c])

private lemma toLp_tripleCross_eq_of_coords (u v w y : EuclideanSpace ℝ (Fin 4))
    (h0 : u 1 * v 2 * w 3 - u 1 * v 3 * w 2 - u 2 * v 1 * w 3 +
      u 2 * v 3 * w 1 + u 3 * v 1 * w 2 - u 3 * v 2 * w 1 = y 0)
    (h1 : -(u 0 * v 2 * w 3 - u 0 * v 3 * w 2 - u 2 * v 0 * w 3 +
      u 2 * v 3 * w 0 + u 3 * v 0 * w 2 - u 3 * v 2 * w 0) = y 1)
    (h2 : u 0 * v 1 * w 3 - u 0 * v 3 * w 1 - u 1 * v 0 * w 3 +
      u 1 * v 3 * w 0 + u 3 * v 0 * w 1 - u 3 * v 1 * w 0 = y 2)
    (h3 : -(u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 +
      u 1 * v 2 * w 0 + u 2 * v 0 * w 1 - u 2 * v 1 * w 0) = y 3) :
    toLp 2 (Matrix.tripleCross (ofLp u) (ofLp v) (ofLp w)) = y := by
  ext i; fin_cases i
  · change Matrix.tripleCross (ofLp u) (ofLp v) (ofLp w) 0 = y 0
    rw [Matrix.tripleCross_zero, det3_fn]; simpa using h0
  · change Matrix.tripleCross (ofLp u) (ofLp v) (ofLp w) 1 = y 1
    rw [Matrix.tripleCross_one, det3_fn]; simpa using h1
  · change Matrix.tripleCross (ofLp u) (ofLp v) (ofLp w) 2 = y 2
    rw [Matrix.tripleCross_two, det3_fn]; simpa using h2
  · change Matrix.tripleCross (ofLp u) (ofLp v) (ofLp w) 3 = y 3
    rw [Matrix.tripleCross_three, det3_fn]; simpa using h3

/-! ### Part 1: Two-frequency 4D ellipsoid Betchov–Da Rios soliton family -/

/-- Frequency-interaction rate $k(w_1, w_2) = w_1 w_2 (w_2^2 - w_1^2)$ governing the $v$-evolution
of the two-frequency 4D ellipsoid soliton surface. -/
def ellipsoidRate (w₁ w₂ : ℝ) : ℝ := w₁ * w₂ * (w₂ ^ 2 - w₁ ^ 2)
@[simp, grind =] theorem ellipsoidRate_def (w₁ w₂ : ℝ) :
    ellipsoidRate w₁ w₂ = w₁ * w₂ * (w₂ ^ 2 - w₁ ^ 2) := rfl

/-- For frequencies $0 < w_1 < w_2$, `ellipsoidRate w₁ w₂` is strictly positive. -/
theorem ellipsoidRate_pos {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂) :
    0 < ellipsoidRate w₁ w₂ := by
  rw [ellipsoidRate_def]
  have hsq : 0 < w₂ ^ 2 - w₁ ^ 2 := by nlinarith
  have hw₂ : 0 < w₂ := hw₁.trans hw
  positivity

/-- First amplitude profile $c(v) = 1 / \sqrt{1 + \exp(-2 k v)}$ of the 4D ellipsoid soliton. -/
def ellipsoidCos (w₁ w₂ v : ℝ) : ℝ :=
  1 / √(1 + Real.exp (-2 * (w₁ * w₂ * (w₂ ^ 2 - w₁ ^ 2)) * v))

/-- Second amplitude profile $s(v) = \exp(-k v) / \sqrt{1 + \exp(-2 k v)}$ of the 4D ellipsoid
soliton. -/
def ellipsoidSin (w₁ w₂ v : ℝ) : ℝ :=
  Real.exp (-(w₁ * w₂ * (w₂ ^ 2 - w₁ ^ 2)) * v) /
    √(1 + Real.exp (-2 * (w₁ * w₂ * (w₂ ^ 2 - w₁ ^ 2)) * v))

theorem ellipsoidCos_def (w₁ w₂ v : ℝ) :
    ellipsoidCos w₁ w₂ v = 1 / √(1 + Real.exp (-2 * (w₁ * w₂ * (w₂ ^ 2 - w₁ ^ 2)) * v)) := rfl
theorem ellipsoidSin_def (w₁ w₂ v : ℝ) :
    ellipsoidSin w₁ w₂ v = Real.exp (-(w₁ * w₂ * (w₂ ^ 2 - w₁ ^ 2)) * v) /
      √(1 + Real.exp (-2 * (w₁ * w₂ * (w₂ ^ 2 - w₁ ^ 2)) * v)) := rfl

private lemma one_add_exp_pos (x : ℝ) : 0 < 1 + Real.exp x := by positivity
private lemma exp_neg_two_eq_sq (k v : ℝ) : Real.exp (-2 * k * v) = Real.exp (-k * v) ^ 2 := by
  rw [← Real.exp_nat_mul]; congr 1; ring

/-- Strict positivity of `ellipsoidCos`. -/
theorem ellipsoidCos_pos (w₁ w₂ v : ℝ) : 0 < ellipsoidCos w₁ w₂ v := by
  rw [ellipsoidCos_def]; positivity

/-- Strict positivity of `ellipsoidSin`. -/
theorem ellipsoidSin_pos (w₁ w₂ v : ℝ) : 0 < ellipsoidSin w₁ w₂ v := by
  rw [ellipsoidSin_def]; positivity

/-- Pythagorean identity $c(v)^2 + s(v)^2 = 1$ for the amplitude profiles. -/
@[simp] theorem ellipsoidCos_sq_add_sin_sq (w₁ w₂ v : ℝ) :
    ellipsoidCos w₁ w₂ v ^ 2 + ellipsoidSin w₁ w₂ v ^ 2 = 1 := by
  rw [ellipsoidCos_def, ellipsoidSin_def, div_pow, div_pow, one_pow]
  set k := w₁ * w₂ * (w₂ ^ 2 - w₁ ^ 2)
  have hpos : 0 < 1 + Real.exp (-2 * k * v) := one_add_exp_pos _
  rw [Real.sq_sqrt hpos.le, exp_neg_two_eq_sq k v]; field_simp [hpos.ne']

/-- Smoothness (`ContDiff ℝ ∞`) of `ellipsoidCos`. -/
theorem contDiff_ellipsoidCos (w₁ w₂ : ℝ) : ContDiff ℝ ∞ (ellipsoidCos w₁ w₂) := by
  set k := w₁ * w₂ * (w₂ ^ 2 - w₁ ^ 2)
  have hexp : ContDiff ℝ ∞ (fun v : ℝ ↦ 1 + Real.exp (-2 * k * v)) :=
    contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  exact contDiff_const.div (hexp.sqrt fun _ ↦ (one_add_exp_pos _).ne')
    fun _ ↦ (Real.sqrt_pos.mpr (one_add_exp_pos _)).ne'

/-- Smoothness (`ContDiff ℝ ∞`) of `ellipsoidSin`. -/
theorem contDiff_ellipsoidSin (w₁ w₂ : ℝ) : ContDiff ℝ ∞ (ellipsoidSin w₁ w₂) := by
  set k := w₁ * w₂ * (w₂ ^ 2 - w₁ ^ 2)
  have hnum : ContDiff ℝ ∞ (fun v : ℝ ↦ Real.exp (-k * v)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hexp : ContDiff ℝ ∞ (fun v : ℝ ↦ 1 + Real.exp (-2 * k * v)) :=
    contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  exact hnum.div (hexp.sqrt fun _ ↦ (one_add_exp_pos _).ne')
    fun _ ↦ (Real.sqrt_pos.mpr (one_add_exp_pos _)).ne'

/-- Exact derivative $c'(v) = k c(v) s(v)^2$ of `ellipsoidCos`. -/
theorem hasDerivAt_ellipsoidCos (w₁ w₂ v : ℝ) :
    HasDerivAt (ellipsoidCos w₁ w₂)
      (ellipsoidRate w₁ w₂ * ellipsoidCos w₁ w₂ v * ellipsoidSin w₁ w₂ v ^ 2) v := by
  set k := w₁ * w₂ * (w₂ ^ 2 - w₁ ^ 2)
  have hpos : 0 < 1 + Real.exp (-2 * k * v) := one_add_exp_pos _
  have hsq_ne : √(1 + Real.exp (-2 * k * v)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ -2 * k * t) (-2 * k) v := by
    simpa using (hasDerivAt_id' v).const_mul (-2 * k)
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-2 * k * t))
      (Real.exp (-2 * k * v) * (-2 * k)) v := by simpa using hlin.exp.const_add 1
  convert (hasDerivAt_const v (1 : ℝ)).div (hexp.sqrt hpos.ne') hsq_ne using 1
  · funext t; rfl
  · rw [ellipsoidRate_def, ellipsoidCos_def, ellipsoidSin_def, div_pow]
    change k * (1 / √(1 + Real.exp (-2 * k * v))) *
        (Real.exp (-k * v) ^ 2 / √(1 + Real.exp (-2 * k * v)) ^ 2) =
      (0 * √(1 + Real.exp (-2 * k * v)) -
        1 * (Real.exp (-2 * k * v) * (-2 * k) / (2 * √(1 + Real.exp (-2 * k * v))))) /
        √(1 + Real.exp (-2 * k * v)) ^ 2
    rw [exp_neg_two_eq_sq k v]; field_simp [hsq_ne]; ring

/-- Exact derivative $s'(v) = -k c(v)^2 s(v)$ of `ellipsoidSin`. -/
theorem hasDerivAt_ellipsoidSin (w₁ w₂ v : ℝ) :
    HasDerivAt (ellipsoidSin w₁ w₂)
      (-ellipsoidRate w₁ w₂ * ellipsoidCos w₁ w₂ v ^ 2 * ellipsoidSin w₁ w₂ v) v := by
  set k := w₁ * w₂ * (w₂ ^ 2 - w₁ ^ 2)
  have hpos : 0 < 1 + Real.exp (-2 * k * v) := one_add_exp_pos _
  have hsq_ne : √(1 + Real.exp (-2 * k * v)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hlin1 : HasDerivAt (fun t : ℝ ↦ -k * t) (-k) v := by
    simpa using (hasDerivAt_id' v).const_mul (-k)
  have hlin2 : HasDerivAt (fun t : ℝ ↦ -2 * k * t) (-2 * k) v := by
    simpa using (hasDerivAt_id' v).const_mul (-2 * k)
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-2 * k * t))
      (Real.exp (-2 * k * v) * (-2 * k)) v := by simpa using hlin2.exp.const_add 1
  convert hlin1.exp.div (hexp.sqrt hpos.ne') hsq_ne using 1
  · funext t; rfl
  · rw [ellipsoidRate_def, ellipsoidCos_def, ellipsoidSin_def, div_pow, one_pow]
    change -k * (1 / √(1 + Real.exp (-2 * k * v)) ^ 2) *
        (Real.exp (-k * v) / √(1 + Real.exp (-2 * k * v))) =
      (Real.exp (-k * v) * (-k) * √(1 + Real.exp (-2 * k * v)) -
        Real.exp (-k * v) * (Real.exp (-2 * k * v) * (-2 * k) /
          (2 * √(1 + Real.exp (-2 * k * v))))) / √(1 + Real.exp (-2 * k * v)) ^ 2
    field_simp [hsq_ne]; ring_nf; rw [Real.sq_sqrt (one_add_exp_pos _).le]; ring

/-- Normal-length factor $L(v) = \sqrt{w_1^2 c(v)^2 + w_2^2 s(v)^2}$ of the 4D ellipsoid soliton. -/
def ellipsoidNormalLen (w₁ w₂ v : ℝ) : ℝ :=
  √(w₁ ^ 2 * ellipsoidCos w₁ w₂ v ^ 2 + w₂ ^ 2 * ellipsoidSin w₁ w₂ v ^ 2)

/-- Definitional unfolding of `ellipsoidNormalLen`. -/
theorem ellipsoidNormalLen_def (w₁ w₂ v : ℝ) :
    ellipsoidNormalLen w₁ w₂ v =
      √(w₁ ^ 2 * ellipsoidCos w₁ w₂ v ^ 2 + w₂ ^ 2 * ellipsoidSin w₁ w₂ v ^ 2) := rfl

/-- Squared normal-length identity $L(v)^2 = w_1^2 c(v)^2 + w_2^2 s(v)^2$ for $0 < w_1 < w_2$. -/
theorem ellipsoidNormalLen_sq {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂) (v : ℝ) :
    ellipsoidNormalLen w₁ w₂ v ^ 2 =
      w₁ ^ 2 * ellipsoidCos w₁ w₂ v ^ 2 + w₂ ^ 2 * ellipsoidSin w₁ w₂ v ^ 2 := by
  have hw₂ : 0 < w₂ := hw₁.trans hw
  exact Real.sq_sqrt (by positivity)

/-- Strict positivity of `ellipsoidNormalLen` for $0 < w_1 < w_2$. -/
theorem ellipsoidNormalLen_pos {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂) (v : ℝ) :
    0 < ellipsoidNormalLen w₁ w₂ v := by
  rw [ellipsoidNormalLen_def]
  have hw₂ : 0 < w₂ := hw₁.trans hw
  have hc : 0 < ellipsoidCos w₁ w₂ v := ellipsoidCos_pos w₁ w₂ v
  exact Real.sqrt_pos.mpr (by positivity)

/-- Smoothness (`ContDiff ℝ ∞`) of `ellipsoidNormalLen` for $0 < w_1 < w_2$. -/
theorem contDiff_ellipsoidNormalLen {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂) :
    ContDiff ℝ ∞ (ellipsoidNormalLen w₁ w₂) := by
  have hw₂ : 0 < w₂ := hw₁.trans hw
  have hsum : ContDiff ℝ ∞
      (fun v ↦ w₁ ^ 2 * ellipsoidCos w₁ w₂ v ^ 2 + w₂ ^ 2 * ellipsoidSin w₁ w₂ v ^ 2) :=
    (contDiff_const.mul ((contDiff_ellipsoidCos w₁ w₂).pow 2)).add
      (contDiff_const.mul ((contDiff_ellipsoidSin w₁ w₂).pow 2))
  refine hsum.sqrt fun v ↦ ?_
  have hc := ellipsoidCos_pos w₁ w₂ v; positivity

/-! #### Planar polar basis vectors in $\mathbb{R}^4$ -/

private def er₁ (w₁ u : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  toLp 2 ![Real.cos (w₁ * u), Real.sin (w₁ * u), 0, 0]
private def et₁ (w₁ u : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  toLp 2 ![-Real.sin (w₁ * u), Real.cos (w₁ * u), 0, 0]
private def er₂ (w₂ u : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  toLp 2 ![0, 0, Real.cos (w₂ * u), Real.sin (w₂ * u)]
private def et₂ (w₂ u : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  toLp 2 ![0, 0, -Real.sin (w₂ * u), Real.cos (w₂ * u)]

private lemma hasDerivAt_cos_mul (w u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (w * s)) (-w * Real.sin (w * u)) u := by
  have hlin : HasDerivAt (fun s : ℝ ↦ w * s) w u := by simpa using (hasDerivAt_id' u).const_mul w
  convert hlin.cos using 1; ring

private lemma hasDerivAt_sin_mul (w u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (w * s)) (w * Real.cos (w * u)) u := by
  have hlin : HasDerivAt (fun s : ℝ ↦ w * s) w u := by simpa using (hasDerivAt_id' u).const_mul w
  convert hlin.sin using 1; ring

private lemma hasDerivAt_er₁ (w₁ u : ℝ) : HasDerivAt (er₁ w₁) (w₁ • et₁ w₁ u) u := by
  have hvec : w₁ • et₁ w₁ u = toLp 2 ![-w₁ * Real.sin (w₁ * u), w₁ * Real.cos (w₁ * u), 0, 0] := by
    ext i; fin_cases i <;> simp [et₁]
  rw [hvec]; exact hasDerivAt_toLp_fin4 (hasDerivAt_cos_mul w₁ u) (hasDerivAt_sin_mul w₁ u)
    (hasDerivAt_const u 0) (hasDerivAt_const u 0)

private lemma hasDerivAt_et₁ (w₁ u : ℝ) : HasDerivAt (et₁ w₁) ((-w₁) • er₁ w₁ u) u := by
  have hvec : (-w₁) • er₁ w₁ u =
      toLp 2 ![-w₁ * Real.cos (w₁ * u), -w₁ * Real.sin (w₁ * u), 0, 0] := by
    ext i; fin_cases i <;> simp [er₁]
  rw [hvec]; refine hasDerivAt_toLp_fin4 ?_ (hasDerivAt_cos_mul w₁ u)
    (hasDerivAt_const u 0) (hasDerivAt_const u 0)
  convert (hasDerivAt_sin_mul w₁ u).neg using 1; ring

private lemma hasDerivAt_er₂ (w₂ u : ℝ) : HasDerivAt (er₂ w₂) (w₂ • et₂ w₂ u) u := by
  have hvec : w₂ • et₂ w₂ u = toLp 2 ![0, 0, -w₂ * Real.sin (w₂ * u), w₂ * Real.cos (w₂ * u)] := by
    ext i; fin_cases i <;> simp [et₂]
  rw [hvec]; exact hasDerivAt_toLp_fin4 (hasDerivAt_const u 0) (hasDerivAt_const u 0)
    (hasDerivAt_cos_mul w₂ u) (hasDerivAt_sin_mul w₂ u)

private lemma hasDerivAt_et₂ (w₂ u : ℝ) : HasDerivAt (et₂ w₂) ((-w₂) • er₂ w₂ u) u := by
  have hvec : (-w₂) • er₂ w₂ u =
      toLp 2 ![0, 0, -w₂ * Real.cos (w₂ * u), -w₂ * Real.sin (w₂ * u)] := by
    ext i; fin_cases i <;> simp [er₂]
  rw [hvec]; refine hasDerivAt_toLp_fin4 (hasDerivAt_const u 0) (hasDerivAt_const u 0)
    ?_ (hasDerivAt_cos_mul w₂ u)
  convert (hasDerivAt_sin_mul w₂ u).neg using 1; ring

/-! #### Soliton surface, ambient 3-ellipsoid hypersurface, and extended Darboux frame -/

/-- The two-frequency 4D ellipsoid Betchov–Da Rios soliton surface in $\mathbb{R}^4$:
$$\Omega(u, v) = \left(\frac{c(v)}{w_1}\cos(w_1 u), \frac{c(v)}{w_1}\sin(w_1 u),
\frac{s(v)}{w_2}\cos(w_2 u), \frac{s(v)}{w_2}\sin(w_2 u)\right).$$ -/
def ellipsoidSoliton (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  toLp 2 ![(ellipsoidCos w₁ w₂ (p 1) / w₁) * Real.cos (w₁ * p 0),
    (ellipsoidCos w₁ w₂ (p 1) / w₁) * Real.sin (w₁ * p 0),
    (ellipsoidSin w₁ w₂ (p 1) / w₂) * Real.cos (w₂ * p 0),
    (ellipsoidSin w₁ w₂ (p 1) / w₂) * Real.sin (w₂ * p 0)]

theorem ellipsoidSoliton_def (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidSoliton w₁ w₂ p = toLp 2 ![(ellipsoidCos w₁ w₂ (p 1) / w₁) * Real.cos (w₁ * p 0),
      (ellipsoidCos w₁ w₂ (p 1) / w₁) * Real.sin (w₁ * p 0),
      (ellipsoidSin w₁ w₂ (p 1) / w₂) * Real.cos (w₂ * p 0),
      (ellipsoidSin w₁ w₂ (p 1) / w₂) * Real.sin (w₂ * p 0)] := rfl

private lemma ellipsoidSoliton_eq_polar (w₁ w₂ u v : ℝ) :
    ellipsoidSoliton w₁ w₂ (toLp 2 ![u, v]) =
      (ellipsoidCos w₁ w₂ v / w₁) • er₁ w₁ u + (ellipsoidSin w₁ w₂ v / w₂) • er₂ w₂ u := by
  ext i; fin_cases i <;> simp [ellipsoidSoliton_def, er₁, er₂]

/-- Smooth 3-ellipsoid ambient hypersurface level function
$F(x) = w_1^2 (x_0^2 + x_1^2) + w_2^2 (x_2^2 + x_3^2) - 1$ in $\mathbb{R}^4$. -/
def ellipsoidHypersurfaceFun (w₁ w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  w₁ ^ 2 * (x 0 ^ 2 + x 1 ^ 2) + w₂ ^ 2 * (x 2 ^ 2 + x 3 ^ 2) - 1

@[simp, grind =] theorem ellipsoidHypersurfaceFun_def (w₁ w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ellipsoidHypersurfaceFun w₁ w₂ x =
      w₁ ^ 2 * (x 0 ^ 2 + x 1 ^ 2) + w₂ ^ 2 * (x 2 ^ 2 + x 3 ^ 2) - 1 := rfl

/-- Ambient Euclidean gradient vector field
$\nabla F(x) = (2 w_1^2 x_0, 2 w_1^2 x_1, 2 w_2^2 x_2, 2 w_2^2 x_3)$ of
`ellipsoidHypersurfaceFun`. -/
def ellipsoidHypersurfaceGrad (w₁ w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  toLp 2 ![2 * w₁ ^ 2 * x 0, 2 * w₁ ^ 2 * x 1, 2 * w₂ ^ 2 * x 2, 2 * w₂ ^ 2 * x 3]

theorem ellipsoidHypersurfaceGrad_def (w₁ w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ellipsoidHypersurfaceGrad w₁ w₂ x =
      toLp 2 ![2 * w₁ ^ 2 * x 0, 2 * w₁ ^ 2 * x 1, 2 * w₂ ^ 2 * x 2, 2 * w₂ ^ 2 * x 3] := rfl

/-- Ambient outward unit normal vector field of the 3-ellipsoid hypersurface in $\mathbb{R}^4$. -/
def ellipsoidHypersurfaceNormal (w₁ w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  let g := toLp 2 ![w₁ ^ 2 * x 0, w₁ ^ 2 * x 1, w₂ ^ 2 * x 2, w₂ ^ 2 * x 3]
  ‖g‖⁻¹ • g

theorem ellipsoidHypersurfaceNormal_def (w₁ w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ellipsoidHypersurfaceNormal w₁ w₂ x =
      let g : EuclideanSpace ℝ (Fin 4) :=
        toLp 2 ![w₁ ^ 2 * x 0, w₁ ^ 2 * x 1, w₂ ^ 2 * x 2, w₂ ^ 2 * x 3]
      ‖g‖⁻¹ • g := rfl

/-- Unit tangent vector field $T(u, v) = c(v) e_{t,1}(u) + s(v) e_{t,2}(u)$ along
`ellipsoidSoliton`. -/
def ellipsoidT (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  toLp 2 ![-ellipsoidCos w₁ w₂ (p 1) * Real.sin (w₁ * p 0),
    ellipsoidCos w₁ w₂ (p 1) * Real.cos (w₁ * p 0),
    -ellipsoidSin w₁ w₂ (p 1) * Real.sin (w₂ * p 0),
    ellipsoidSin w₁ w₂ (p 1) * Real.cos (w₂ * p 0)]

theorem ellipsoidT_def (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidT w₁ w₂ p = toLp 2 ![-ellipsoidCos w₁ w₂ (p 1) * Real.sin (w₁ * p 0),
      ellipsoidCos w₁ w₂ (p 1) * Real.cos (w₁ * p 0),
      -ellipsoidSin w₁ w₂ (p 1) * Real.sin (w₂ * p 0),
      ellipsoidSin w₁ w₂ (p 1) * Real.cos (w₂ * p 0)] := rfl

private lemma ellipsoidT_eq_polar (w₁ w₂ u v : ℝ) :
    ellipsoidT w₁ w₂ (toLp 2 ![u, v]) =
      ellipsoidCos w₁ w₂ v • et₁ w₁ u + ellipsoidSin w₁ w₂ v • et₂ w₂ u := by
  ext i; fin_cases i <;> simp [ellipsoidT_def, et₁, et₂]

/-- Outward hypersurface unit normal vector field
$N(u, v) = L(v)^{-1} (w_1 c(v) e_{r,1}(u) + w_2 s(v) e_{r,2}(u))$ along `ellipsoidSoliton`. -/
def ellipsoidN (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  (ellipsoidNormalLen w₁ w₂ (p 1))⁻¹ • toLp 2 ![w₁ * ellipsoidCos w₁ w₂ (p 1) * Real.cos (w₁ * p 0),
    w₁ * ellipsoidCos w₁ w₂ (p 1) * Real.sin (w₁ * p 0),
    w₂ * ellipsoidSin w₁ w₂ (p 1) * Real.cos (w₂ * p 0),
    w₂ * ellipsoidSin w₁ w₂ (p 1) * Real.sin (w₂ * p 0)]

/-- Inward hypersurface unit normal vector field $N^-(u, v) = -N(u, v)$ along `ellipsoidSoliton`. -/
def ellipsoidNNeg (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  -ellipsoidN w₁ w₂ p

theorem ellipsoidN_def (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidN w₁ w₂ p = (ellipsoidNormalLen w₁ w₂ (p 1))⁻¹ •
      toLp 2 ![w₁ * ellipsoidCos w₁ w₂ (p 1) * Real.cos (w₁ * p 0),
        w₁ * ellipsoidCos w₁ w₂ (p 1) * Real.sin (w₁ * p 0),
        w₂ * ellipsoidSin w₁ w₂ (p 1) * Real.cos (w₂ * p 0),
        w₂ * ellipsoidSin w₁ w₂ (p 1) * Real.sin (w₂ * p 0)] := rfl

theorem ellipsoidNNeg_def (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidNNeg w₁ w₂ p = -ellipsoidN w₁ w₂ p := rfl

private lemma ellipsoidN_eq_polar (w₁ w₂ u v : ℝ) :
    ellipsoidN w₁ w₂ (toLp 2 ![u, v]) = (ellipsoidNormalLen w₁ w₂ v)⁻¹ •
      ((w₁ * ellipsoidCos w₁ w₂ v) • er₁ w₁ u + (w₂ * ellipsoidSin w₁ w₂ v) • er₂ w₂ u) := by
  ext i; fin_cases i <;> simp [ellipsoidN_def, er₁, er₂]

/-- First normal-plane extended Darboux vector field
$E(u, v) = s(v) e_{t,1}(u) - c(v) e_{t,2}(u)$ along `ellipsoidSoliton`. -/
def ellipsoidE (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  toLp 2 ![-ellipsoidSin w₁ w₂ (p 1) * Real.sin (w₁ * p 0),
    ellipsoidSin w₁ w₂ (p 1) * Real.cos (w₁ * p 0),
    ellipsoidCos w₁ w₂ (p 1) * Real.sin (w₂ * p 0),
    -ellipsoidCos w₁ w₂ (p 1) * Real.cos (w₂ * p 0)]

theorem ellipsoidE_def (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidE w₁ w₂ p = toLp 2 ![-ellipsoidSin w₁ w₂ (p 1) * Real.sin (w₁ * p 0),
      ellipsoidSin w₁ w₂ (p 1) * Real.cos (w₁ * p 0),
      ellipsoidCos w₁ w₂ (p 1) * Real.sin (w₂ * p 0),
      -ellipsoidCos w₁ w₂ (p 1) * Real.cos (w₂ * p 0)] := rfl

private lemma ellipsoidE_eq_polar (w₁ w₂ u v : ℝ) :
    ellipsoidE w₁ w₂ (toLp 2 ![u, v]) =
      ellipsoidSin w₁ w₂ v • et₁ w₁ u - ellipsoidCos w₁ w₂ v • et₂ w₂ u := by
  ext i; fin_cases i <;> simp [ellipsoidE_def, et₁, et₂]

/-- Ternary-cross-product extended Darboux vector field
$D(u, v) = L(v)^{-1} (w_2 s(v) e_{r,1}(u) - w_1 c(v) e_{r,2}(u))$ along `ellipsoidSoliton`. -/
def ellipsoidD (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  (ellipsoidNormalLen w₁ w₂ (p 1))⁻¹ • toLp 2 ![w₂ * ellipsoidSin w₁ w₂ (p 1) * Real.cos (w₁ * p 0),
    w₂ * ellipsoidSin w₁ w₂ (p 1) * Real.sin (w₁ * p 0),
    -w₁ * ellipsoidCos w₁ w₂ (p 1) * Real.cos (w₂ * p 0),
    -w₁ * ellipsoidCos w₁ w₂ (p 1) * Real.sin (w₂ * p 0)]

theorem ellipsoidD_def (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidD w₁ w₂ p = (ellipsoidNormalLen w₁ w₂ (p 1))⁻¹ •
      toLp 2 ![w₂ * ellipsoidSin w₁ w₂ (p 1) * Real.cos (w₁ * p 0),
        w₂ * ellipsoidSin w₁ w₂ (p 1) * Real.sin (w₁ * p 0),
        -w₁ * ellipsoidCos w₁ w₂ (p 1) * Real.cos (w₂ * p 0),
        -w₁ * ellipsoidCos w₁ w₂ (p 1) * Real.sin (w₂ * p 0)] := rfl

private lemma ellipsoidD_eq_polar (w₁ w₂ u v : ℝ) :
    ellipsoidD w₁ w₂ (toLp 2 ![u, v]) = (ellipsoidNormalLen w₁ w₂ v)⁻¹ •
      ((w₂ * ellipsoidSin w₁ w₂ v) • er₁ w₁ u - (w₁ * ellipsoidCos w₁ w₂ v) • er₂ w₂ u) := by
  ext i; fin_cases i <;> simp [ellipsoidD_def, er₁, er₂]

/-- Normal curvature $\kappa_n(u, v) = -L(v) < 0$ of `ellipsoidSoliton`. -/
def ellipsoidKappaN (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -ellipsoidNormalLen w₁ w₂ (p 1)

/-- Second-order geodesic curvature $\kappa_g^2(u, v) = -w_1 w_2 / L(v) < 0$ of `ellipsoidSoliton`.
-/
def ellipsoidKappaG2 (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -w₁ * w₂ / ellipsoidNormalLen w₁ w₂ (p 1)

/-- First-order geodesic torsion $\tau_g^1(u, v) = c(v) s(v) (w_2^2 - w_1^2) / L(v) > 0$ of
`ellipsoidSoliton`. -/
def ellipsoidTauG1 (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ellipsoidCos w₁ w₂ (p 1) * ellipsoidSin w₁ w₂ (p 1) * (w₂ ^ 2 - w₁ ^ 2) /
    ellipsoidNormalLen w₁ w₂ (p 1)

@[simp, grind =] theorem ellipsoidKappaN_apply (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidKappaN w₁ w₂ p = -ellipsoidNormalLen w₁ w₂ (p 1) := rfl
@[simp, grind =] theorem ellipsoidKappaG2_apply (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidKappaG2 w₁ w₂ p = -w₁ * w₂ / ellipsoidNormalLen w₁ w₂ (p 1) := rfl
@[simp, grind =] theorem ellipsoidTauG1_apply (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidTauG1 w₁ w₂ p = ellipsoidCos w₁ w₂ (p 1) * ellipsoidSin w₁ w₂ (p 1) *
      (w₂ ^ 2 - w₁ ^ 2) / ellipsoidNormalLen w₁ w₂ (p 1) := rfl

/-- Strict negativity of $\kappa_n$ on `ellipsoidSoliton` for $0 < w_1 < w_2$. -/
theorem ellipsoidKappaN_neg {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) : ellipsoidKappaN w₁ w₂ p < 0 := by
  rw [ellipsoidKappaN_apply]; linarith [ellipsoidNormalLen_pos hw₁ hw (p 1)]

/-- Strict negativity of $\kappa_g^2$ on `ellipsoidSoliton` for $0 < w_1 < w_2$. -/
theorem ellipsoidKappaG2_neg {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) : ellipsoidKappaG2 w₁ w₂ p < 0 := by
  rw [ellipsoidKappaG2_apply]
  have hw₂ : 0 < w₂ := hw₁.trans hw
  exact div_neg_of_neg_of_pos (by nlinarith) (ellipsoidNormalLen_pos hw₁ hw (p 1))

/-- Strict positivity of $\tau_g^1$ on `ellipsoidSoliton` for $0 < w_1 < w_2$. -/
theorem ellipsoidTauG1_pos {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) : 0 < ellipsoidTauG1 w₁ w₂ p := by
  rw [ellipsoidTauG1_apply]
  have hc := ellipsoidCos_pos w₁ w₂ (p 1); have hs := ellipsoidSin_pos w₁ w₂ (p 1)
  have hwsq : 0 < w₂ ^ 2 - w₁ ^ 2 := by nlinarith
  have hL := ellipsoidNormalLen_pos hw₁ hw (p 1)
  positivity

/-- Non-vanishing of $\kappa_n$, $\kappa_g^2$, and $\tau_g^1$ on $\mathbb{R}^2$ for $0 < w_1 < w_2$.
-/
theorem ellipsoidCurvatures_ne_zero {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidKappaN w₁ w₂ p ≠ 0 ∧ ellipsoidKappaG2 w₁ w₂ p ≠ 0 ∧ ellipsoidTauG1 w₁ w₂ p ≠ 0 :=
  ⟨(ellipsoidKappaN_neg hw₁ hw p).ne, (ellipsoidKappaG2_neg hw₁ hw p).ne,
    (ellipsoidTauG1_pos hw₁ hw p).ne'⟩

/-- Vanishing of the first $u$-derivative of `ellipsoidKappaN` along a fixed-$v$ slice. -/
theorem deriv_ellipsoidKappaN_u_at (w₁ w₂ u v : ℝ) :
    deriv (fun s ↦ ellipsoidKappaN w₁ w₂ (toLp 2 ![s, v])) u = 0 :=
  deriv_const u (-ellipsoidNormalLen w₁ w₂ v)
/-- Vanishing of the first $u$-derivative of `ellipsoidKappaG2` along a fixed-$v$ slice. -/
theorem deriv_ellipsoidKappaG2_u_at (w₁ w₂ u v : ℝ) :
    deriv (fun s ↦ ellipsoidKappaG2 w₁ w₂ (toLp 2 ![s, v])) u = 0 :=
  deriv_const u (-w₁ * w₂ / ellipsoidNormalLen w₁ w₂ v)
/-- Vanishing of the first $u$-derivative of `ellipsoidTauG1` along a fixed-$v$ slice. -/
theorem deriv_ellipsoidTauG1_u_at (w₁ w₂ u v : ℝ) :
    deriv (fun s ↦ ellipsoidTauG1 w₁ w₂ (toLp 2 ![s, v])) u = 0 :=
  deriv_const u (ellipsoidCos w₁ w₂ v * ellipsoidSin w₁ w₂ v *
    (w₂ ^ 2 - w₁ ^ 2) / ellipsoidNormalLen w₁ w₂ v)

/-- Vanishing of the first $u$-derivative of `ellipsoidKappaN` at any parameter point $p$. -/
theorem deriv_ellipsoidKappaN_u (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun s ↦ ellipsoidKappaN w₁ w₂ (toLp 2 ![s, p 1])) (p 0) = 0 :=
  deriv_ellipsoidKappaN_u_at w₁ w₂ (p 0) (p 1)

/-- Vanishing of the first $u$-derivative of `ellipsoidKappaG2` at any parameter point $p$. -/
theorem deriv_ellipsoidKappaG2_u (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun s ↦ ellipsoidKappaG2 w₁ w₂ (toLp 2 ![s, p 1])) (p 0) = 0 :=
  deriv_ellipsoidKappaG2_u_at w₁ w₂ (p 0) (p 1)

/-- Vanishing of the first $u$-derivative of `ellipsoidTauG1` at any parameter point $p$. -/
theorem deriv_ellipsoidTauG1_u (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun s ↦ ellipsoidTauG1 w₁ w₂ (toLp 2 ![s, p 1])) (p 0) = 0 :=
  deriv_ellipsoidTauG1_u_at w₁ w₂ (p 0) (p 1)

/-- Vanishing of the second $u$-derivatives of `ellipsoidKappaN`, `ellipsoidKappaG2`, and
`ellipsoidTauG1`. -/
theorem deriv2_ellipsoidCurvatures_u (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun u ↦ deriv (fun s ↦ ellipsoidKappaN w₁ w₂ (toLp 2 ![s, p 1])) u) (p 0) = 0 ∧
    deriv (fun u ↦ deriv (fun s ↦ ellipsoidKappaG2 w₁ w₂ (toLp 2 ![s, p 1])) u) (p 0) = 0 ∧
    deriv (fun u ↦ deriv (fun s ↦ ellipsoidTauG1 w₁ w₂ (toLp 2 ![s, p 1])) u) (p 0) = 0 := by simp

/-- Vanishing of the third $u$-derivatives of `ellipsoidKappaN`, `ellipsoidKappaG2`, and
`ellipsoidTauG1`. -/
theorem deriv3_ellipsoidCurvatures_u (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun u ↦ deriv (fun w ↦ deriv
      (fun s ↦ ellipsoidKappaN w₁ w₂ (toLp 2 ![s, p 1])) w) u) (p 0) = 0 ∧
    deriv (fun u ↦ deriv (fun w ↦ deriv
      (fun s ↦ ellipsoidKappaG2 w₁ w₂ (toLp 2 ![s, p 1])) w) u) (p 0) = 0 ∧
    deriv (fun u ↦ deriv (fun w ↦ deriv
      (fun s ↦ ellipsoidTauG1 w₁ w₂ (toLp 2 ![s, p 1])) w) u) (p 0) = 0 := by simp

/-! #### Smoothness, regular 3-ellipsoid hypersurface geometry, and outward normal alignment -/

/-- Smoothness (`ContDiff ℝ ∞`) of `ellipsoidSoliton`. -/
theorem contDiff_ellipsoidSoliton (w₁ w₂ : ℝ) : ContDiff ℝ ∞ (ellipsoidSoliton w₁ w₂) := by
  have hu := contDiff_coord_fin2 0; have hv := contDiff_coord_fin2 1
  have hc := (contDiff_ellipsoidCos w₁ w₂).comp hv; have hs := (contDiff_ellipsoidSin w₁ w₂).comp hv
  exact contDiff_toLp_fin4
    ((hc.div_const w₁).mul (Real.contDiff_cos.comp (contDiff_const.mul hu)))
    ((hc.div_const w₁).mul (Real.contDiff_sin.comp (contDiff_const.mul hu)))
    ((hs.div_const w₂).mul (Real.contDiff_cos.comp (contDiff_const.mul hu)))
    ((hs.div_const w₂).mul (Real.contDiff_sin.comp (contDiff_const.mul hu)))

/-- Smoothness (`ContDiff ℝ ∞`) of `ellipsoidHypersurfaceFun`. -/
theorem contDiff_ellipsoidHypersurfaceFun (w₁ w₂ : ℝ) :
    ContDiff ℝ ∞ (ellipsoidHypersurfaceFun w₁ w₂) := by
  have h0 := contDiff_coord_fin4 0; have h1 := contDiff_coord_fin4 1
  have h2 := contDiff_coord_fin4 2; have h3 := contDiff_coord_fin4 3
  exact ((contDiff_const.mul ((h0.pow 2).add (h1.pow 2))).add
    (contDiff_const.mul ((h2.pow 2).add (h3.pow 2)))).sub contDiff_const

/-- Smoothness (`ContDiff ℝ ∞`) of the extended Darboux frame fields for $0 < w_1 < w_2$. -/
theorem contDiff_ellipsoidFrame {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂) :
    ContDiff ℝ ∞ (ellipsoidT w₁ w₂) ∧ ContDiff ℝ ∞ (ellipsoidE w₁ w₂) ∧
      ContDiff ℝ ∞ (ellipsoidD w₁ w₂) ∧ ContDiff ℝ ∞ (ellipsoidN w₁ w₂) := by
  have hu := contDiff_coord_fin2 0; have hv := contDiff_coord_fin2 1
  have hc := (contDiff_ellipsoidCos w₁ w₂).comp hv; have hs := (contDiff_ellipsoidSin w₁ w₂).comp hv
  have hLinv : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (ellipsoidNormalLen w₁ w₂ (p 1))⁻¹) :=
    ((contDiff_ellipsoidNormalLen hw₁ hw).comp hv).inv fun p ↦
      (ellipsoidNormalLen_pos hw₁ hw (p 1)).ne'
  have hcos1 := Real.contDiff_cos.comp ((contDiff_const (c := w₁)).mul hu)
  have hsin1 := Real.contDiff_sin.comp ((contDiff_const (c := w₁)).mul hu)
  have hcos2 := Real.contDiff_cos.comp ((contDiff_const (c := w₂)).mul hu)
  have hsin2 := Real.contDiff_sin.comp ((contDiff_const (c := w₂)).mul hu)
  exact ⟨contDiff_toLp_fin4 (hc.neg.mul hsin1) (hc.mul hcos1) (hs.neg.mul hsin2) (hs.mul hcos2),
    contDiff_toLp_fin4 (hs.neg.mul hsin1) (hs.mul hcos1) (hc.mul hsin2) (hc.neg.mul hcos2),
    hLinv.smul (contDiff_toLp_fin4 ((contDiff_const.mul hs).mul hcos1)
      ((contDiff_const.mul hs).mul hsin1) ((contDiff_const.mul hc).mul hcos2)
      ((contDiff_const.mul hc).mul hsin2)),
    hLinv.smul (contDiff_toLp_fin4 ((contDiff_const.mul hc).mul hcos1)
      ((contDiff_const.mul hc).mul hsin1) ((contDiff_const.mul hs).mul hcos2)
      ((contDiff_const.mul hs).mul hsin2))⟩

/-- Smoothness (`ContDiff ℝ ∞`) of `ellipsoidNNeg` for $0 < w_1 < w_2$. -/
theorem contDiff_ellipsoidNNeg {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂) :
    ContDiff ℝ ∞ (ellipsoidNNeg w₁ w₂) := (contDiff_ellipsoidFrame hw₁ hw).2.2.2.neg

/-- Smoothness (`ContDiff ℝ ∞`) of `ellipsoidKappaN`, `ellipsoidKappaG2`, and `ellipsoidTauG1` for
$0 < w_1 < w_2$. -/
theorem contDiff_ellipsoidCurvatures {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂) :
    ContDiff ℝ ∞ (ellipsoidKappaN w₁ w₂) ∧ ContDiff ℝ ∞ (ellipsoidKappaG2 w₁ w₂) ∧
      ContDiff ℝ ∞ (ellipsoidTauG1 w₁ w₂) := by
  have hv := contDiff_coord_fin2 1
  have hc := (contDiff_ellipsoidCos w₁ w₂).comp hv; have hs := (contDiff_ellipsoidSin w₁ w₂).comp hv
  have hL := (contDiff_ellipsoidNormalLen hw₁ hw).comp hv
  have hLne : ∀ p : EuclideanSpace ℝ (Fin 2), ellipsoidNormalLen w₁ w₂ (p 1) ≠ 0 := fun p ↦
    (ellipsoidNormalLen_pos hw₁ hw (p 1)).ne'
  exact ⟨hL.neg, contDiff_const.div hL hLne, ((hc.mul hs).mul contDiff_const).div hL hLne⟩

/-- Exact Fréchet derivative of `ellipsoidHypersurfaceFun`:
$DF(x) = \langle \nabla F(x), \cdot \rangle$. -/
theorem hasFDerivAt_ellipsoidHypersurfaceFun (w₁ w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (ellipsoidHypersurfaceFun w₁ w₂)
      (innerSL ℝ (ellipsoidHypersurfaceGrad w₁ w₂ x)) x := by
  let proj (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 4 ↦ ℝ) i
  have hsq (i : Fin 4) : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z i * z i)
      (x i • proj i + x i • proj i) x :=
    ((proj i).hasFDerivAt (x := x)).mul ((proj i).hasFDerivAt (x := x))
  have hF := ((((hsq 0).add (hsq 1)).const_mul (w₁ ^ 2)).add
    (((hsq 2).add (hsq 3)).const_mul (w₂ ^ 2))).sub_const 1
  convert hF using 1
  · funext z; simp only [ellipsoidHypersurfaceFun_def, Pi.add_apply, sq]
  · ext y
    change ⟪ellipsoidHypersurfaceGrad w₁ w₂ x, y⟫ =
      w₁ ^ 2 * (x 0 * y 0 + x 0 * y 0 + (x 1 * y 1 + x 1 * y 1)) +
        w₂ ^ 2 * (x 2 * y 2 + x 2 * y 2 + (x 3 * y 3 + x 3 * y 3))
    rw [inner_fin4_eq]
    change 2 * w₁ ^ 2 * x 0 * y 0 + 2 * w₁ ^ 2 * x 1 * y 1 +
      2 * w₂ ^ 2 * x 2 * y 2 + 2 * w₂ ^ 2 * x 3 * y 3 = _
    ring

/-- Closed-form `fderiv` of `ellipsoidHypersurfaceFun` as `innerSL ℝ (∇F(x))`. -/
theorem fderiv_ellipsoidHypersurfaceFun (w₁ w₂ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (ellipsoidHypersurfaceFun w₁ w₂) x =
      innerSL ℝ (ellipsoidHypersurfaceGrad w₁ w₂ x) :=
  (hasFDerivAt_ellipsoidHypersurfaceFun w₁ w₂ x).fderiv

/-- Applying `fderiv ℝ (ellipsoidHypersurfaceFun w₁ w₂) x` to `y` computes
$\langle y, \nabla F(x) \rangle$. -/
theorem fderiv_ellipsoidHypersurfaceFun_apply (w₁ w₂ : ℝ) (x y : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (ellipsoidHypersurfaceFun w₁ w₂) x y = ⟪y, ellipsoidHypersurfaceGrad w₁ w₂ x⟫ := by
  rw [fderiv_ellipsoidHypersurfaceFun, innerSL_apply_apply, real_inner_comm]

/-- Euler homogeneity identity on the 3-ellipsoid: at every point $F(x) = 0$,
$\langle x, \nabla F(x) \rangle = 2$. -/
theorem inner_self_ellipsoidHypersurfaceGrad_of_mem {w₁ w₂ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ellipsoidHypersurfaceFun w₁ w₂ x = 0) :
    ⟪x, ellipsoidHypersurfaceGrad w₁ w₂ x⟫ = 2 := by
  rw [inner_fin4_eq]
  change x 0 * (2 * w₁ ^ 2 * x 0) + x 1 * (2 * w₁ ^ 2 * x 1) +
    x 2 * (2 * w₂ ^ 2 * x 2) + x 3 * (2 * w₂ ^ 2 * x 3) = 2
  rw [ellipsoidHypersurfaceFun_def] at hx; linarith

/-- Non-vanishing Euclidean gradient of `ellipsoidHypersurfaceFun` on the 3-ellipsoid $F(x) = 0$. -/
theorem ellipsoidHypersurfaceGrad_ne_zero_of_mem {w₁ w₂ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ellipsoidHypersurfaceFun w₁ w₂ x = 0) : ellipsoidHypersurfaceGrad w₁ w₂ x ≠ 0 := by
  intro h0; have h2 := inner_self_ellipsoidHypersurfaceGrad_of_mem hx
  rw [h0, inner_zero_right] at h2; norm_num at h2

/-- Non-vanishing Fréchet derivative of `ellipsoidHypersurfaceFun` on the 3-ellipsoid $F(x) = 0$. -/
theorem fderiv_ellipsoidHypersurfaceFun_ne_zero_of_mem {w₁ w₂ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ellipsoidHypersurfaceFun w₁ w₂ x = 0) :
    fderiv ℝ (ellipsoidHypersurfaceFun w₁ w₂) x ≠ 0 := by
  intro h0
  have h2 : fderiv ℝ (ellipsoidHypersurfaceFun w₁ w₂) x x = 2 := by
    rw [fderiv_ellipsoidHypersurfaceFun_apply, inner_self_ellipsoidHypersurfaceGrad_of_mem hx]
  rw [h0, zero_apply] at h2; norm_num at h2

/-- Regular level-set (submersion) property of the 3-ellipsoid: at every $x$ with $F(x) = 0$,
`fderiv ℝ (ellipsoidHypersurfaceFun w₁ w₂) x` is surjective onto $\mathbb{R}$. -/
theorem surjective_fderiv_ellipsoidHypersurfaceFun_of_mem {w₁ w₂ : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : ellipsoidHypersurfaceFun w₁ w₂ x = 0) :
    Function.Surjective (fderiv ℝ (ellipsoidHypersurfaceFun w₁ w₂) x) := fun c ↦
  ⟨(c / 2) • x, by
    rw [ContinuousLinearMap.map_smul, fderiv_ellipsoidHypersurfaceFun_apply,
      inner_self_ellipsoidHypersurfaceGrad_of_mem hx, smul_eq_mul]; ring⟩

/-- Unit Euclidean norm of `ellipsoidHypersurfaceNormal` on the 3-ellipsoid $F(x) = 0$. -/
theorem norm_ellipsoidHypersurfaceNormal_of_mem {w₁ w₂ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ellipsoidHypersurfaceFun w₁ w₂ x = 0) :
    ‖ellipsoidHypersurfaceNormal w₁ w₂ x‖ = 1 := by
  rw [ellipsoidHypersurfaceNormal_def]
  set g : EuclideanSpace ℝ (Fin 4) :=
    toLp 2 ![w₁ ^ 2 * x 0, w₁ ^ 2 * x 1, w₂ ^ 2 * x 2, w₂ ^ 2 * x 3]
  have hgrad : ellipsoidHypersurfaceGrad w₁ w₂ x = (2 : ℝ) • g := by
    ext i; fin_cases i
    · change 2 * w₁ ^ 2 * x 0 = 2 * (w₁ ^ 2 * x 0); ring
    · change 2 * w₁ ^ 2 * x 1 = 2 * (w₁ ^ 2 * x 1); ring
    · change 2 * w₂ ^ 2 * x 2 = 2 * (w₂ ^ 2 * x 2); ring
    · change 2 * w₂ ^ 2 * x 3 = 2 * (w₂ ^ 2 * x 3); ring
  have hg_ne : g ≠ 0 := fun hg0 ↦
    ellipsoidHypersurfaceGrad_ne_zero_of_mem hx (by rw [hgrad, hg0, smul_zero])
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg_ne)]

/-- `ellipsoidSoliton w₁ w₂` lies identically on the smooth 3-ellipsoid
$w_1^2 (x_0^2 + x_1^2) + w_2^2 (x_2^2 + x_3^2) - 1 = 0$ for $0 < w_1 < w_2$. -/
theorem ellipsoidSoliton_mem_hypersurface {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidHypersurfaceFun w₁ w₂ (ellipsoidSoliton w₁ w₂ p) = 0 := by
  have hw₂ : 0 < w₂ := hw₁.trans hw
  rw [ellipsoidHypersurfaceFun_def]
  simp only [ellipsoidSoliton_def, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have h1 : w₁ ^ 2 * (((ellipsoidCos w₁ w₂ (p 1) / w₁) * Real.cos (w₁ * p 0)) ^ 2 +
      ((ellipsoidCos w₁ w₂ (p 1) / w₁) * Real.sin (w₁ * p 0)) ^ 2) =
      ellipsoidCos w₁ w₂ (p 1) ^ 2 * (Real.cos (w₁ * p 0) ^ 2 + Real.sin (w₁ * p 0) ^ 2) := by
    field_simp [hw₁.ne']
  have h2 : w₂ ^ 2 * (((ellipsoidSin w₁ w₂ (p 1) / w₂) * Real.cos (w₂ * p 0)) ^ 2 +
      ((ellipsoidSin w₁ w₂ (p 1) / w₂) * Real.sin (w₂ * p 0)) ^ 2) =
      ellipsoidSin w₁ w₂ (p 1) ^ 2 * (Real.cos (w₂ * p 0) ^ 2 + Real.sin (w₂ * p 0) ^ 2) := by
    field_simp [hw₂.ne']
  rw [h1, h2, Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, mul_one, mul_one,
    ellipsoidCos_sq_add_sin_sq, sub_self]

/-- Restricting the ambient outward unit normal `ellipsoidHypersurfaceNormal` to `ellipsoidSoliton`
recovers `ellipsoidN`. -/
theorem ellipsoidN_eq_hypersurfaceNormal {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidN w₁ w₂ p = ellipsoidHypersurfaceNormal w₁ w₂ (ellipsoidSoliton w₁ w₂ p) := by
  have hw₂ : 0 < w₂ := hw₁.trans hw; dsimp [ellipsoidHypersurfaceNormal]
  set g : EuclideanSpace ℝ (Fin 4) := toLp 2 ![w₁ * ellipsoidCos w₁ w₂ (p 1) * Real.cos (w₁ * p 0),
    w₁ * ellipsoidCos w₁ w₂ (p 1) * Real.sin (w₁ * p 0),
    w₂ * ellipsoidSin w₁ w₂ (p 1) * Real.cos (w₂ * p 0),
    w₂ * ellipsoidSin w₁ w₂ (p 1) * Real.sin (w₂ * p 0)]
  have hg : toLp 2 ![w₁ ^ 2 * ellipsoidSoliton w₁ w₂ p 0, w₁ ^ 2 * ellipsoidSoliton w₁ w₂ p 1,
      w₂ ^ 2 * ellipsoidSoliton w₁ w₂ p 2, w₂ ^ 2 * ellipsoidSoliton w₁ w₂ p 3] = g := by
    ext i; fin_cases i
    · change w₁ ^ 2 * ((ellipsoidCos w₁ w₂ (p 1) / w₁) * Real.cos (w₁ * p 0)) =
        w₁ * ellipsoidCos w₁ w₂ (p 1) * Real.cos (w₁ * p 0); field_simp [hw₁.ne']
    · change w₁ ^ 2 * ((ellipsoidCos w₁ w₂ (p 1) / w₁) * Real.sin (w₁ * p 0)) =
        w₁ * ellipsoidCos w₁ w₂ (p 1) * Real.sin (w₁ * p 0); field_simp [hw₁.ne']
    · change w₂ ^ 2 * ((ellipsoidSin w₁ w₂ (p 1) / w₂) * Real.cos (w₂ * p 0)) =
        w₂ * ellipsoidSin w₁ w₂ (p 1) * Real.cos (w₂ * p 0); field_simp [hw₂.ne']
    · change w₂ ^ 2 * ((ellipsoidSin w₁ w₂ (p 1) / w₂) * Real.sin (w₂ * p 0)) =
        w₂ * ellipsoidSin w₁ w₂ (p 1) * Real.sin (w₂ * p 0); field_simp [hw₂.ne']
  have hnorm : ‖g‖ = ellipsoidNormalLen w₁ w₂ (p 1) := by
    refine (sq_eq_sq₀ (norm_nonneg g) (ellipsoidNormalLen_pos hw₁ hw (p 1)).le).mp ?_
    rw [norm_sq_fin4_eq, ellipsoidNormalLen_sq hw₁ hw]
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination w₁ ^ 2 * ellipsoidCos w₁ w₂ (p 1) ^ 2 * Real.cos_sq_add_sin_sq (w₁ * p 0) +
      w₂ ^ 2 * ellipsoidSin w₁ w₂ (p 1) ^ 2 * Real.cos_sq_add_sin_sq (w₂ * p 0)
  rw [hg, hnorm, ellipsoidN_def]

/-- Along `ellipsoidSoliton`, the ambient 3-ellipsoid gradient equals the positive scalar multiple
$(2 L(v)) N(u, v)$ of `ellipsoidN`. -/
theorem ellipsoidHypersurfaceGrad_ellipsoidSoliton {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidHypersurfaceGrad w₁ w₂ (ellipsoidSoliton w₁ w₂ p) =
      (2 * ellipsoidNormalLen w₁ w₂ (p 1)) • ellipsoidN w₁ w₂ p := by
  have hw₂ : 0 < w₂ := hw₁.trans hw
  rw [ellipsoidN_def, smul_smul, mul_inv_cancel_right₀ (ellipsoidNormalLen_pos hw₁ hw (p 1)).ne']
  ext i; fin_cases i
  · change 2 * w₁ ^ 2 * ((ellipsoidCos w₁ w₂ (p 1) / w₁) * Real.cos (w₁ * p 0)) =
      2 * (w₁ * ellipsoidCos w₁ w₂ (p 1) * Real.cos (w₁ * p 0)); field_simp [hw₁.ne']
  · change 2 * w₁ ^ 2 * ((ellipsoidCos w₁ w₂ (p 1) / w₁) * Real.sin (w₁ * p 0)) =
      2 * (w₁ * ellipsoidCos w₁ w₂ (p 1) * Real.sin (w₁ * p 0)); field_simp [hw₁.ne']
  · change 2 * w₂ ^ 2 * ((ellipsoidSin w₁ w₂ (p 1) / w₂) * Real.cos (w₂ * p 0)) =
      2 * (w₂ * ellipsoidSin w₁ w₂ (p 1) * Real.cos (w₂ * p 0)); field_simp [hw₂.ne']
  · change 2 * w₂ ^ 2 * ((ellipsoidSin w₁ w₂ (p 1) / w₂) * Real.sin (w₂ * p 0)) =
      2 * (w₂ * ellipsoidSin w₁ w₂ (p 1) * Real.sin (w₂ * p 0)); field_simp [hw₂.ne']

/-- Along `ellipsoidSoliton`, `fderiv ℝ (ellipsoidHypersurfaceFun w₁ w₂)` equals the positive
scalar multiple $(2 L(v)) \langle N(u, v), \cdot \rangle$ (with $2 L(v) > 0$), confirming that
`ellipsoidN` is the geometric outward unit normal of the smooth 3-ellipsoid hypersurface. -/
theorem fderiv_ellipsoidHypersurfaceFun_ellipsoidSoliton {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (ellipsoidHypersurfaceFun w₁ w₂) (ellipsoidSoliton w₁ w₂ p) =
      (2 * ellipsoidNormalLen w₁ w₂ (p 1)) • innerSL ℝ (ellipsoidN w₁ w₂ p) := by
  ext y
  rw [fderiv_ellipsoidHypersurfaceFun_apply, ellipsoidHypersurfaceGrad_ellipsoidSoliton hw₁ hw,
    real_inner_smul_right, smul_apply, innerSL_apply_apply, real_inner_comm, smul_eq_mul]

/-- Pointwise evaluation of `fderiv ℝ (ellipsoidHypersurfaceFun w₁ w₂)` along `ellipsoidSoliton`:
$DF(\Omega(p))(y) = 2 L(p_1) \langle y, N(p) \rangle$ with $2 L(p_1) > 0$. -/
theorem fderiv_ellipsoidHypersurfaceFun_ellipsoidSoliton_apply {w₁ w₂ : ℝ} (hw₁ : 0 < w₁)
    (hw : w₁ < w₂) (p : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (ellipsoidHypersurfaceFun w₁ w₂) (ellipsoidSoliton w₁ w₂ p) y =
      (2 * ellipsoidNormalLen w₁ w₂ (p 1)) * ⟪y, ellipsoidN w₁ w₂ p⟫ := by
  rw [fderiv_ellipsoidHypersurfaceFun_ellipsoidSoliton hw₁ hw, smul_apply,
    innerSL_apply_apply, real_inner_comm, smul_eq_mul]

/-! #### Unit-norm and orthogonality identities for the extended Darboux frame -/

@[simp] theorem norm_ellipsoidT (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖ellipsoidT w₁ w₂ p‖ = 1 := by
  apply norm_eq_one_of_sq_eq_one
  simp only [ellipsoidT_def, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination ellipsoidCos w₁ w₂ (p 1) ^ 2 * Real.cos_sq_add_sin_sq (w₁ * p 0) +
    ellipsoidSin w₁ w₂ (p 1) ^ 2 * Real.cos_sq_add_sin_sq (w₂ * p 0) +
    ellipsoidCos_sq_add_sin_sq w₁ w₂ (p 1)

@[simp] theorem norm_ellipsoidE (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖ellipsoidE w₁ w₂ p‖ = 1 := by
  apply norm_eq_one_of_sq_eq_one
  simp only [ellipsoidE_def, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination ellipsoidSin w₁ w₂ (p 1) ^ 2 * Real.cos_sq_add_sin_sq (w₁ * p 0) +
    ellipsoidCos w₁ w₂ (p 1) ^ 2 * Real.cos_sq_add_sin_sq (w₂ * p 0) +
    ellipsoidCos_sq_add_sin_sq w₁ w₂ (p 1)

/-- Unit Euclidean norm of `ellipsoidD` for $0 < w_1 < w_2$. -/
theorem norm_ellipsoidD {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) : ‖ellipsoidD w₁ w₂ p‖ = 1 := by
  have hL := ellipsoidNormalLen_pos hw₁ hw (p 1)
  rw [ellipsoidD_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
  suffices h : ‖(toLp 2 ![w₂ * ellipsoidSin w₁ w₂ (p 1) * Real.cos (w₁ * p 0),
      w₂ * ellipsoidSin w₁ w₂ (p 1) * Real.sin (w₁ * p 0),
      -w₁ * ellipsoidCos w₁ w₂ (p 1) * Real.cos (w₂ * p 0),
      -w₁ * ellipsoidCos w₁ w₂ (p 1) * Real.sin (w₂ * p 0)] : EuclideanSpace ℝ (Fin 4))‖ =
      ellipsoidNormalLen w₁ w₂ (p 1) by rw [h, inv_mul_cancel₀ hL.ne']
  refine (sq_eq_sq₀ (norm_nonneg _) hL.le).mp ?_
  rw [norm_sq_fin4_eq, ellipsoidNormalLen_sq hw₁ hw]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination w₂ ^ 2 * ellipsoidSin w₁ w₂ (p 1) ^ 2 * Real.cos_sq_add_sin_sq (w₁ * p 0) +
    w₁ ^ 2 * ellipsoidCos w₁ w₂ (p 1) ^ 2 * Real.cos_sq_add_sin_sq (w₂ * p 0)

/-- Unit Euclidean norm of `ellipsoidN` for $0 < w_1 < w_2$. -/
theorem norm_ellipsoidN {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) : ‖ellipsoidN w₁ w₂ p‖ = 1 := by
  rw [ellipsoidN_eq_hypersurfaceNormal hw₁ hw]
  exact norm_ellipsoidHypersurfaceNormal_of_mem (ellipsoidSoliton_mem_hypersurface hw₁ hw p)

/-- Unit Euclidean norm of `ellipsoidNNeg` for $0 < w_1 < w_2$. -/
theorem norm_ellipsoidNNeg {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) : ‖ellipsoidNNeg w₁ w₂ p‖ = 1 := by
  rw [ellipsoidNNeg_def, norm_neg, norm_ellipsoidN hw₁ hw]

@[simp] theorem inner_ellipsoidT_ellipsoidE (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪ellipsoidT w₁ w₂ p, ellipsoidE w₁ w₂ p⟫ = 0 := by
  rw [inner_fin4_eq]
  simp only [ellipsoidT_def, ellipsoidE_def, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination ellipsoidCos w₁ w₂ (p 1) * ellipsoidSin w₁ w₂ (p 1) *
    (Real.cos_sq_add_sin_sq (w₁ * p 0) - Real.cos_sq_add_sin_sq (w₂ * p 0))
@[simp] theorem inner_ellipsoidT_ellipsoidD (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪ellipsoidT w₁ w₂ p, ellipsoidD w₁ w₂ p⟫ = 0 := by
  rw [ellipsoidD_def, real_inner_smul_right, inner_fin4_eq]
  simp only [ellipsoidT_def, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring
@[simp] theorem inner_ellipsoidT_ellipsoidN (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪ellipsoidT w₁ w₂ p, ellipsoidN w₁ w₂ p⟫ = 0 := by
  rw [ellipsoidN_def, real_inner_smul_right, inner_fin4_eq]
  simp only [ellipsoidT_def, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring
@[simp] theorem inner_ellipsoidE_ellipsoidD (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪ellipsoidE w₁ w₂ p, ellipsoidD w₁ w₂ p⟫ = 0 := by
  rw [ellipsoidD_def, real_inner_smul_right, inner_fin4_eq]
  simp only [ellipsoidE_def, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring
@[simp] theorem inner_ellipsoidE_ellipsoidN (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪ellipsoidE w₁ w₂ p, ellipsoidN w₁ w₂ p⟫ = 0 := by
  rw [ellipsoidN_def, real_inner_smul_right, inner_fin4_eq]
  simp only [ellipsoidE_def, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring
@[simp] theorem inner_ellipsoidD_ellipsoidN (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪ellipsoidD w₁ w₂ p, ellipsoidN w₁ w₂ p⟫ = 0 := by
  rw [ellipsoidD_def, ellipsoidN_def, real_inner_smul_left, real_inner_smul_right, inner_fin4_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (ellipsoidNormalLen w₁ w₂ (p 1))⁻¹ ^ 2 * w₁ * w₂ *
    ellipsoidCos w₁ w₂ (p 1) * ellipsoidSin w₁ w₂ (p 1) *
    (Real.cos_sq_add_sin_sq (w₁ * p 0) - Real.cos_sq_add_sin_sq (w₂ * p 0))

/-- Full `Orthonormal` predicate for `![ellipsoidT, ellipsoidE, ellipsoidD, ellipsoidN]`. -/
theorem orthonormal_ellipsoidFrame {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Orthonormal ℝ
      ![ellipsoidT w₁ w₂ p, ellipsoidE w₁ w₂ p, ellipsoidD w₁ w₂ p, ellipsoidN w₁ w₂ p] :=
  orthonormal_fin4_of_norm_and_inner (norm_ellipsoidT w₁ w₂ p) (norm_ellipsoidE w₁ w₂ p)
    (norm_ellipsoidD hw₁ hw p) (norm_ellipsoidN hw₁ hw p)
    (inner_ellipsoidT_ellipsoidE w₁ w₂ p) (inner_ellipsoidT_ellipsoidD w₁ w₂ p)
    (inner_ellipsoidT_ellipsoidN w₁ w₂ p) (inner_ellipsoidE_ellipsoidD w₁ w₂ p)
    (inner_ellipsoidE_ellipsoidN w₁ w₂ p) (inner_ellipsoidD_ellipsoidN w₁ w₂ p)

/-! #### Directional derivatives, Gram–Schmidt identity, and Betchov–Da Rios equation -/

private lemma toLp_fin2_eta (p : EuclideanSpace ℝ (Fin 2)) : toLp 2 ![p 0, p 1] = p := by
  ext i; fin_cases i <;> rfl

/-- Exact `HasDerivAt` of `ellipsoidSoliton` in $u$: $\Omega_u = T$ (unit-speed $u$-curves). -/
theorem hasDerivAt_ellipsoidSoliton_u {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂) (u v : ℝ) :
    HasDerivAt (fun s ↦ ellipsoidSoliton w₁ w₂ (toLp 2 ![s, v]))
      (ellipsoidT w₁ w₂ (toLp 2 ![u, v])) u := by
  have hw₂ : 0 < w₂ := hw₁.trans hw
  have hfun : (fun s ↦ ellipsoidSoliton w₁ w₂ (toLp 2 ![s, v])) =
      fun s ↦ (ellipsoidCos w₁ w₂ v / w₁) • er₁ w₁ s +
        (ellipsoidSin w₁ w₂ v / w₂) • er₂ w₂ s :=
    funext fun s ↦ ellipsoidSoliton_eq_polar w₁ w₂ s v
  rw [hfun, ellipsoidT_eq_polar]
  convert ((hasDerivAt_er₁ w₁ u).const_smul (ellipsoidCos w₁ w₂ v / w₁)).add
    ((hasDerivAt_er₂ w₂ u).const_smul (ellipsoidSin w₁ w₂ v / w₂)) using 1
  rw [smul_smul, smul_smul, div_mul_cancel₀ _ hw₁.ne', div_mul_cancel₀ _ hw₂.ne']

/-- First $u$-derivative of `ellipsoidSoliton`: $\Omega_u = T$. -/
theorem deriv_ellipsoidSoliton_u {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun s ↦ ellipsoidSoliton w₁ w₂ (toLp 2 ![s, p 1])) (p 0) = ellipsoidT w₁ w₂ p := by
  simpa only [toLp_fin2_eta] using (hasDerivAt_ellipsoidSoliton_u hw₁ hw (p 0) (p 1)).deriv

/-- Unit-speed property $\|\Omega_u\| = 1$ along `ellipsoidSoliton`. -/
theorem norm_deriv_ellipsoidSoliton_u {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ‖deriv (fun s ↦ ellipsoidSoliton w₁ w₂ (toLp 2 ![s, p 1])) (p 0)‖ = 1 := by
  rw [deriv_ellipsoidSoliton_u hw₁ hw, norm_ellipsoidT]

/-- Exact `HasDerivAt` of `ellipsoidT` in $u$: $T_u = \kappa_n N = -L(v) N$. -/
theorem hasDerivAt_ellipsoidT_u {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂) (u v : ℝ) :
    HasDerivAt (fun s ↦ ellipsoidT w₁ w₂ (toLp 2 ![s, v]))
      (ellipsoidKappaN w₁ w₂ (toLp 2 ![u, v]) • ellipsoidN w₁ w₂ (toLp 2 ![u, v])) u := by
  have hL := (ellipsoidNormalLen_pos hw₁ hw v).ne'
  have hfun : (fun s ↦ ellipsoidT w₁ w₂ (toLp 2 ![s, v])) =
      fun s ↦ ellipsoidCos w₁ w₂ v • et₁ w₁ s + ellipsoidSin w₁ w₂ v • et₂ w₂ s :=
    funext fun s ↦ ellipsoidT_eq_polar w₁ w₂ s v
  rw [hfun]
  convert ((hasDerivAt_et₁ w₁ u).const_smul (ellipsoidCos w₁ w₂ v)).add
    ((hasDerivAt_et₂ w₂ u).const_smul (ellipsoidSin w₁ w₂ v)) using 1
  rw [ellipsoidKappaN_apply, ellipsoidN_eq_polar]
  change (-ellipsoidNormalLen w₁ w₂ v) • (ellipsoidNormalLen w₁ w₂ v)⁻¹ • _ = _
  rw [smul_smul, neg_mul, mul_inv_cancel₀ hL]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Extended Darboux first $u$-derivative equation $T_u = \kappa_n N$ on `ellipsoidSoliton`. -/
theorem deriv_ellipsoidT_u {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun s ↦ ellipsoidT w₁ w₂ (toLp 2 ![s, p 1])) (p 0) =
      ellipsoidKappaN w₁ w₂ p • ellipsoidN w₁ w₂ p := by
  simpa only [toLp_fin2_eta] using (hasDerivAt_ellipsoidT_u hw₁ hw (p 0) (p 1)).deriv

/-- Second $u$-derivative of `ellipsoidSoliton`: $\Omega_{uu} = \kappa_n N$ (collinear with $N$). -/
theorem deriv2_ellipsoidSoliton_u {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun u ↦ deriv (fun s ↦ ellipsoidSoliton w₁ w₂ (toLp 2 ![s, p 1])) u) (p 0) =
      ellipsoidKappaN w₁ w₂ p • ellipsoidN w₁ w₂ p := by
  have hfun : (fun u ↦ deriv (fun s ↦ ellipsoidSoliton w₁ w₂ (toLp 2 ![s, p 1])) u) =
      fun u ↦ ellipsoidT w₁ w₂ (toLp 2 ![u, p 1]) :=
    funext fun u ↦ (hasDerivAt_ellipsoidSoliton_u hw₁ hw u (p 1)).deriv
  rw [hfun, deriv_ellipsoidT_u hw₁ hw]

/-- Exact `HasDerivAt` of `ellipsoidE` in $u$: $E_u = \kappa_g^2 D + \tau_g^1 N$. -/
theorem hasDerivAt_ellipsoidE_u {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂) (u v : ℝ) :
    HasDerivAt (fun s ↦ ellipsoidE w₁ w₂ (toLp 2 ![s, v]))
      (ellipsoidKappaG2 w₁ w₂ (toLp 2 ![u, v]) • ellipsoidD w₁ w₂ (toLp 2 ![u, v]) +
        ellipsoidTauG1 w₁ w₂ (toLp 2 ![u, v]) • ellipsoidN w₁ w₂ (toLp 2 ![u, v])) u := by
  have hLsq := ellipsoidNormalLen_sq hw₁ hw v; have hLne := (ellipsoidNormalLen_pos hw₁ hw v).ne'
  have hfun : (fun s ↦ ellipsoidE w₁ w₂ (toLp 2 ![s, v])) =
      fun s ↦ ellipsoidSin w₁ w₂ v • et₁ w₁ s - ellipsoidCos w₁ w₂ v • et₂ w₂ s :=
    funext fun s ↦ ellipsoidE_eq_polar w₁ w₂ s v
  rw [hfun]
  convert ((hasDerivAt_et₁ w₁ u).const_smul (ellipsoidSin w₁ w₂ v)).sub
    ((hasDerivAt_et₂ w₂ u).const_smul (ellipsoidCos w₁ w₂ v)) using 1
  rw [ellipsoidKappaG2_apply, ellipsoidTauG1_apply, ellipsoidD_eq_polar, ellipsoidN_eq_polar]
  set c := ellipsoidCos w₁ w₂ v; set s := ellipsoidSin w₁ w₂ v; set L := ellipsoidNormalLen w₁ w₂ v
  have hs2 : s ^ 2 = 1 - c ^ 2 := by
    have hcs : c ^ 2 + s ^ 2 = 1 := ellipsoidCos_sq_add_sin_sq w₁ w₂ v; linarith
  have hc1 : (-w₁ * w₂ / L) * (L⁻¹ * (w₂ * s)) + (c * s * (w₂ ^ 2 - w₁ ^ 2) / L) *
      (L⁻¹ * (w₁ * c)) = -(w₁ * s) := by field_simp [hLne]; rw [hLsq, hs2]; ring
  have hc2 : -((-w₁ * w₂ / L) * (L⁻¹ * (w₁ * c))) + (c * s * (w₂ ^ 2 - w₁ ^ 2) / L) *
      (L⁻¹ * (w₂ * s)) = w₂ * c := by field_simp [hLne]; rw [hLsq, hs2]; ring
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  change (-w₁ * w₂ / L) * (L⁻¹ * (w₂ * s * er₁ w₁ u i - w₁ * c * er₂ w₂ u i)) +
      (c * s * (w₂ ^ 2 - w₁ ^ 2) / L) * (L⁻¹ * (w₁ * c * er₁ w₁ u i + w₂ * s * er₂ w₂ u i)) =
    s * (-w₁ * er₁ w₁ u i) - c * (-w₂ * er₂ w₂ u i)
  linear_combination er₁ w₁ u i * hc1 + er₂ w₂ u i * hc2

/-- Extended Darboux second $u$-derivative equation $E_u = \kappa_g^2 D + \tau_g^1 N$ on
`ellipsoidSoliton`. -/
theorem deriv_ellipsoidE_u {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun s ↦ ellipsoidE w₁ w₂ (toLp 2 ![s, p 1])) (p 0) =
      ellipsoidKappaG2 w₁ w₂ p • ellipsoidD w₁ w₂ p +
        ellipsoidTauG1 w₁ w₂ p • ellipsoidN w₁ w₂ p := by
  simpa only [toLp_fin2_eta] using (hasDerivAt_ellipsoidE_u hw₁ hw (p 0) (p 1)).deriv

/-- Exact `HasDerivAt` of `ellipsoidD` in $u$: $D_u = -\kappa_g^2 E$. -/
theorem hasDerivAt_ellipsoidD_u (w₁ w₂ u v : ℝ) :
    HasDerivAt (fun s ↦ ellipsoidD w₁ w₂ (toLp 2 ![s, v]))
      (-ellipsoidKappaG2 w₁ w₂ (toLp 2 ![u, v]) • ellipsoidE w₁ w₂ (toLp 2 ![u, v])) u := by
  have hfun : (fun s ↦ ellipsoidD w₁ w₂ (toLp 2 ![s, v])) =
      fun s ↦ (ellipsoidNormalLen w₁ w₂ v)⁻¹ •
        ((w₂ * ellipsoidSin w₁ w₂ v) • er₁ w₁ s - (w₁ * ellipsoidCos w₁ w₂ v) • er₂ w₂ s) :=
    funext fun s ↦ ellipsoidD_eq_polar w₁ w₂ s v
  rw [hfun]
  convert (((hasDerivAt_er₁ w₁ u).const_smul (w₂ * ellipsoidSin w₁ w₂ v)).sub
    ((hasDerivAt_er₂ w₂ u).const_smul (w₁ * ellipsoidCos w₁ w₂ v))).const_smul
      (ellipsoidNormalLen w₁ w₂ v)⁻¹ using 1
  rw [ellipsoidKappaG2_apply, ellipsoidE_eq_polar]
  ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  change -(-w₁ * w₂ / ellipsoidNormalLen w₁ w₂ v) *
      (ellipsoidSin w₁ w₂ v * et₁ w₁ u i - ellipsoidCos w₁ w₂ v * et₂ w₂ u i) =
    (ellipsoidNormalLen w₁ w₂ v)⁻¹ *
      (w₂ * ellipsoidSin w₁ w₂ v * (w₁ * et₁ w₁ u i) -
        w₁ * ellipsoidCos w₁ w₂ v * (w₂ * et₂ w₂ u i))
  rw [div_eq_mul_inv]; ring

/-- Extended Darboux third $u$-derivative equation $D_u = -\kappa_g^2 E$ on `ellipsoidSoliton`. -/
theorem deriv_ellipsoidD_u (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun s ↦ ellipsoidD w₁ w₂ (toLp 2 ![s, p 1])) (p 0) =
      -ellipsoidKappaG2 w₁ w₂ p • ellipsoidE w₁ w₂ p := by
  simpa only [toLp_fin2_eta] using (hasDerivAt_ellipsoidD_u w₁ w₂ (p 0) (p 1)).deriv

/-- Exact `HasDerivAt` of `ellipsoidN` in $u$: $N_u = -\kappa_n T - \tau_g^1 E$. -/
theorem hasDerivAt_ellipsoidN_u {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂) (u v : ℝ) :
    HasDerivAt (fun s ↦ ellipsoidN w₁ w₂ (toLp 2 ![s, v]))
      (-ellipsoidKappaN w₁ w₂ (toLp 2 ![u, v]) • ellipsoidT w₁ w₂ (toLp 2 ![u, v]) -
        ellipsoidTauG1 w₁ w₂ (toLp 2 ![u, v]) • ellipsoidE w₁ w₂ (toLp 2 ![u, v])) u := by
  have hLsq := ellipsoidNormalLen_sq hw₁ hw v; have hLne := (ellipsoidNormalLen_pos hw₁ hw v).ne'
  have hfun : (fun s ↦ ellipsoidN w₁ w₂ (toLp 2 ![s, v])) =
      fun s ↦ (ellipsoidNormalLen w₁ w₂ v)⁻¹ •
        ((w₁ * ellipsoidCos w₁ w₂ v) • er₁ w₁ s + (w₂ * ellipsoidSin w₁ w₂ v) • er₂ w₂ s) :=
    funext fun s ↦ ellipsoidN_eq_polar w₁ w₂ s v
  rw [hfun]
  convert (((hasDerivAt_er₁ w₁ u).const_smul (w₁ * ellipsoidCos w₁ w₂ v)).add
    ((hasDerivAt_er₂ w₂ u).const_smul (w₂ * ellipsoidSin w₁ w₂ v))).const_smul
      (ellipsoidNormalLen w₁ w₂ v)⁻¹ using 1
  rw [ellipsoidKappaN_apply, ellipsoidTauG1_apply, ellipsoidT_eq_polar, ellipsoidE_eq_polar]
  set c := ellipsoidCos w₁ w₂ v; set s := ellipsoidSin w₁ w₂ v; set L := ellipsoidNormalLen w₁ w₂ v
  have hs2 : s ^ 2 = 1 - c ^ 2 := by
    have hcs : c ^ 2 + s ^ 2 = 1 := ellipsoidCos_sq_add_sin_sq w₁ w₂ v; linarith
  have hc1 : -(-L) * c - (c * s * (w₂ ^ 2 - w₁ ^ 2) / L) * s = L⁻¹ * (w₁ ^ 2 * c) := by
    field_simp [hLne]; rw [hLsq, hs2]; ring
  have hc2 : -(-L) * s + (c * s * (w₂ ^ 2 - w₁ ^ 2) / L) * c = L⁻¹ * (w₂ ^ 2 * s) := by
    field_simp [hLne]; rw [hLsq, hs2]; ring
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  change -(-L) * (c * et₁ w₁ u i + s * et₂ w₂ u i) -
      (c * s * (w₂ ^ 2 - w₁ ^ 2) / L) * (s * et₁ w₁ u i - c * et₂ w₂ u i) =
    L⁻¹ * (w₁ * c * (w₁ * et₁ w₁ u i) + w₂ * s * (w₂ * et₂ w₂ u i))
  linear_combination et₁ w₁ u i * hc1 + et₂ w₂ u i * hc2

/-- Extended Darboux fourth $u$-derivative equation $N_u = -\kappa_n T - \tau_g^1 E$ on
`ellipsoidSoliton`. -/
theorem deriv_ellipsoidN_u {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun s ↦ ellipsoidN w₁ w₂ (toLp 2 ![s, p 1])) (p 0) =
      -ellipsoidKappaN w₁ w₂ p • ellipsoidT w₁ w₂ p -
        ellipsoidTauG1 w₁ w₂ p • ellipsoidE w₁ w₂ p := by
  simpa only [toLp_fin2_eta] using (hasDerivAt_ellipsoidN_u hw₁ hw (p 0) (p 1)).deriv

/-- Third $u$-derivative of `ellipsoidSoliton`:
$\Omega_{uuu} = -\kappa_n^2 T - \kappa_n \tau_g^1 E$. -/
theorem deriv3_ellipsoidSoliton_u {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun u ↦ deriv (fun w ↦ deriv
        (fun s ↦ ellipsoidSoliton w₁ w₂ (toLp 2 ![s, p 1])) w) u) (p 0) =
      -(ellipsoidKappaN w₁ w₂ p ^ 2) • ellipsoidT w₁ w₂ p -
        (ellipsoidKappaN w₁ w₂ p * ellipsoidTauG1 w₁ w₂ p) • ellipsoidE w₁ w₂ p := by
  have hfun : (fun u ↦ deriv (fun w ↦ deriv
        (fun s ↦ ellipsoidSoliton w₁ w₂ (toLp 2 ![s, p 1])) w) u) =
      fun u ↦ (-ellipsoidNormalLen w₁ w₂ (p 1)) • ellipsoidN w₁ w₂ (toLp 2 ![u, p 1]) := by
    funext u
    simpa [ellipsoidKappaN_apply] using deriv2_ellipsoidSoliton_u hw₁ hw (toLp 2 ![u, p 1])
  have hd : deriv (fun u ↦ (-ellipsoidNormalLen w₁ w₂ (p 1)) •
        ellipsoidN w₁ w₂ (toLp 2 ![u, p 1])) (p 0) =
      (-ellipsoidNormalLen w₁ w₂ (p 1)) •
        (-ellipsoidKappaN w₁ w₂ (toLp 2 ![p 0, p 1]) • ellipsoidT w₁ w₂ (toLp 2 ![p 0, p 1]) -
          ellipsoidTauG1 w₁ w₂ (toLp 2 ![p 0, p 1]) • ellipsoidE w₁ w₂ (toLp 2 ![p 0, p 1])) :=
    ((hasDerivAt_ellipsoidN_u hw₁ hw (p 0) (p 1)).const_smul
      (-ellipsoidNormalLen w₁ w₂ (p 1))).deriv
  rw [hfun, hd, toLp_fin2_eta]
  ext i; simp only [ellipsoidKappaN_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

@[simp] theorem inner_deriv3_ellipsoidSoliton_u_ellipsoidD {w₁ w₂ : ℝ} (hw₁ : 0 < w₁)
    (hw : w₁ < w₂) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪deriv (fun u ↦ deriv (fun w ↦ deriv
        (fun s ↦ ellipsoidSoliton w₁ w₂ (toLp 2 ![s, p 1])) w) u) (p 0),
      ellipsoidD w₁ w₂ p⟫ = 0 := by
  rw [deriv3_ellipsoidSoliton_u hw₁ hw, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inner_ellipsoidT_ellipsoidD, inner_ellipsoidE_ellipsoidD]; ring

/-- Exact Gram–Schmidt identity for `ellipsoidE`: since $-\kappa_n \tau_g^1 > 0$ for
$0 < w_1 < w_2$, normalizing the component of $\Omega_{uuu}$ orthogonal to $N$ and $T$ yields $E$.
-/
theorem ellipsoidE_eq_gramSchmidt {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    let d3 := deriv (fun u ↦ deriv (fun w ↦ deriv
      (fun s ↦ ellipsoidSoliton w₁ w₂ (toLp 2 ![s, p 1])) w) u) (p 0)
    let proj := d3 - ⟪d3, ellipsoidN w₁ w₂ p⟫ • ellipsoidN w₁ w₂ p -
      ⟪d3, ellipsoidT w₁ w₂ p⟫ • ellipsoidT w₁ w₂ p
    ‖proj‖⁻¹ • proj = ellipsoidE w₁ w₂ p := by
  dsimp only; rw [deriv3_ellipsoidSoliton_u hw₁ hw]
  set κn := ellipsoidKappaN w₁ w₂ p; set τg := ellipsoidTauG1 w₁ w₂ p
  have hpos : 0 < -κn * τg :=
    mul_pos (neg_pos.mpr (ellipsoidKappaN_neg hw₁ hw p)) (ellipsoidTauG1_pos hw₁ hw p)
  have hNT : ⟪-(κn ^ 2) • ellipsoidT w₁ w₂ p - (κn * τg) • ellipsoidE w₁ w₂ p,
      ellipsoidN w₁ w₂ p⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_ellipsoidT_ellipsoidN,
      inner_ellipsoidE_ellipsoidN]; ring
  have hTT : ⟪-(κn ^ 2) • ellipsoidT w₁ w₂ p - (κn * τg) • ellipsoidE w₁ w₂ p,
      ellipsoidT w₁ w₂ p⟫ = -(κn ^ 2) := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_ellipsoidT, real_inner_comm (ellipsoidT w₁ w₂ p) (ellipsoidE w₁ w₂ p),
      inner_ellipsoidT_ellipsoidE]; ring
  rw [hNT, hTT, zero_smul, sub_zero]
  have hproj : -(κn ^ 2) • ellipsoidT w₁ w₂ p - (κn * τg) • ellipsoidE w₁ w₂ p -
      -(κn ^ 2) • ellipsoidT w₁ w₂ p = (-κn * τg) • ellipsoidE w₁ w₂ p := by
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hproj, norm_smul, norm_ellipsoidE, mul_one, Real.norm_of_nonneg hpos.le, smul_smul,
    inv_mul_cancel₀ hpos.ne', one_smul]

@[simp] theorem ellipsoidD_eq_tripleCross (w₁ w₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    toLp 2 (Matrix.tripleCross (ofLp (ellipsoidN w₁ w₂ p)) (ofLp (ellipsoidT w₁ w₂ p))
      (ofLp (ellipsoidE w₁ w₂ p))) = ellipsoidD w₁ w₂ p := by
  have hprod1 : (ellipsoidCos w₁ w₂ (p 1) ^ 2 + ellipsoidSin w₁ w₂ (p 1) ^ 2) *
      (Real.cos (w₁ * p 0) ^ 2 + Real.sin (w₁ * p 0) ^ 2) = 1 := by
    rw [ellipsoidCos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, mul_one]
  have hprod2 : (ellipsoidCos w₁ w₂ (p 1) ^ 2 + ellipsoidSin w₁ w₂ (p 1) ^ 2) *
      (Real.cos (w₂ * p 0) ^ 2 + Real.sin (w₂ * p 0) ^ 2) = 1 := by
    rw [ellipsoidCos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, mul_one]
  apply toLp_tripleCross_eq_of_coords
  · simp only [ellipsoidN_def, ellipsoidT_def, ellipsoidE_def, ellipsoidD_def, PiLp.smul_apply,
      smul_eq_mul, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (ellipsoidNormalLen w₁ w₂ (p 1))⁻¹ *
      (w₂ * ellipsoidSin w₁ w₂ (p 1) * Real.cos (w₁ * p 0)) * hprod2
  · simp only [ellipsoidN_def, ellipsoidT_def, ellipsoidE_def, ellipsoidD_def, PiLp.smul_apply,
      smul_eq_mul, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (ellipsoidNormalLen w₁ w₂ (p 1))⁻¹ *
      (w₂ * ellipsoidSin w₁ w₂ (p 1) * Real.sin (w₁ * p 0)) * hprod2
  · simp only [ellipsoidN_def, ellipsoidT_def, ellipsoidE_def, ellipsoidD_def, PiLp.smul_apply,
      smul_eq_mul, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (ellipsoidNormalLen w₁ w₂ (p 1))⁻¹ *
      (-w₁ * ellipsoidCos w₁ w₂ (p 1) * Real.cos (w₂ * p 0)) * hprod1
  · simp only [ellipsoidN_def, ellipsoidT_def, ellipsoidE_def, ellipsoidD_def, PiLp.smul_apply,
      smul_eq_mul, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (ellipsoidNormalLen w₁ w₂ (p 1))⁻¹ *
      (-w₁ * ellipsoidCos w₁ w₂ (p 1) * Real.sin (w₂ * p 0)) * hprod1

/-- Exact `HasDerivAt` of `ellipsoidSoliton` in $v$: $\Omega_v = \kappa_n^2 \tau_g^1 D$. -/
theorem hasDerivAt_ellipsoidSoliton_v {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂) (u v : ℝ) :
    HasDerivAt (fun t ↦ ellipsoidSoliton w₁ w₂ (toLp 2 ![u, t]))
      ((ellipsoidKappaN w₁ w₂ (toLp 2 ![u, v]) ^ 2 *
        ellipsoidTauG1 w₁ w₂ (toLp 2 ![u, v])) • ellipsoidD w₁ w₂ (toLp 2 ![u, v])) v := by
  have hw₂ : 0 < w₂ := hw₁.trans hw; have hLne := (ellipsoidNormalLen_pos hw₁ hw v).ne'
  have hfun : (fun t ↦ ellipsoidSoliton w₁ w₂ (toLp 2 ![u, t])) =
      fun t ↦ (ellipsoidCos w₁ w₂ t / w₁) • er₁ w₁ u +
        (ellipsoidSin w₁ w₂ t / w₂) • er₂ w₂ u :=
    funext fun t ↦ ellipsoidSoliton_eq_polar w₁ w₂ u t
  rw [hfun]
  have hc := ((hasDerivAt_ellipsoidCos w₁ w₂ v).div_const w₁).smul_const (er₁ w₁ u)
  have hs := ((hasDerivAt_ellipsoidSin w₁ w₂ v).div_const w₂).smul_const (er₂ w₂ u)
  convert hc.add hs using 1
  rw [ellipsoidKappaN_apply, ellipsoidTauG1_apply, ellipsoidD_eq_polar, ellipsoidRate_def]
  set c := ellipsoidCos w₁ w₂ v; set s := ellipsoidSin w₁ w₂ v; set L := ellipsoidNormalLen w₁ w₂ v
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  change ((-L) ^ 2 * (c * s * (w₂ ^ 2 - w₁ ^ 2) / L)) *
      (L⁻¹ * (w₂ * s * er₁ w₁ u i - w₁ * c * er₂ w₂ u i)) =
    (w₁ * w₂ * (w₂ ^ 2 - w₁ ^ 2) * c * s ^ 2 / w₁) * er₁ w₁ u i +
      (-(w₁ * w₂ * (w₂ ^ 2 - w₁ ^ 2)) * c ^ 2 * s / w₂) * er₂ w₂ u i
  field_simp [hw₁.ne', hw₂.ne', hLne]; ring

/-- First $v$-derivative of `ellipsoidSoliton`: $\Omega_v = \kappa_n^2 \tau_g^1 D$. -/
theorem deriv_ellipsoidSoliton_v {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun t ↦ ellipsoidSoliton w₁ w₂ (toLp 2 ![p 0, t])) (p 1) =
      (ellipsoidKappaN w₁ w₂ p ^ 2 * ellipsoidTauG1 w₁ w₂ p) • ellipsoidD w₁ w₂ p := by
  simpa only [toLp_fin2_eta] using (hasDerivAt_ellipsoidSoliton_v hw₁ hw (p 0) (p 1)).deriv

/-- **Betchov–Da Rios equation for `ellipsoidSoliton`**:
for every $0 < w_1 < w_2$ and every $p \in \mathbb{R}^2$,
$\Omega_v = \Omega_u \times \Omega_{uu} \times \Omega_{uuu}$. -/
theorem ellipsoidSoliton_betchovDaRios {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (p : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun t ↦ ellipsoidSoliton w₁ w₂ (toLp 2 ![p 0, t])) (p 1) =
      toLp 2 (Matrix.tripleCross
        (ofLp (deriv (fun s ↦ ellipsoidSoliton w₁ w₂ (toLp 2 ![s, p 1])) (p 0)))
        (ofLp (deriv (fun u ↦ deriv (fun s ↦ ellipsoidSoliton w₁ w₂ (toLp 2 ![s, p 1])) u) (p 0)))
        (ofLp (deriv (fun u ↦ deriv (fun w ↦
          deriv (fun s ↦ ellipsoidSoliton w₁ w₂ (toLp 2 ![s, p 1])) w) u) (p 0)))) := by
  rw [deriv_ellipsoidSoliton_v hw₁ hw, deriv_ellipsoidSoliton_u hw₁ hw,
    deriv2_ellipsoidSoliton_u hw₁ hw, deriv3_ellipsoidSoliton_u hw₁ hw]
  set κn := ellipsoidKappaN w₁ w₂ p; set τg := ellipsoidTauG1 w₁ w₂ p
  have hcr : Matrix.tripleCross (ofLp (ellipsoidT w₁ w₂ p)) (ofLp (κn • ellipsoidN w₁ w₂ p))
      (ofLp (-(κn ^ 2) • ellipsoidT w₁ w₂ p - (κn * τg) • ellipsoidE w₁ w₂ p)) =
      (κn ^ 2 * τg) • Matrix.tripleCross (ofLp (ellipsoidN w₁ w₂ p))
        (ofLp (ellipsoidT w₁ w₂ p)) (ofLp (ellipsoidE w₁ w₂ p)) := by
    change Matrix.tripleCross (ofLp (ellipsoidT w₁ w₂ p)) (κn • ofLp (ellipsoidN w₁ w₂ p))
      (-(κn ^ 2) • ofLp (ellipsoidT w₁ w₂ p) - (κn * τg) • ofLp (ellipsoidE w₁ w₂ p)) = _
    rw [Matrix.tripleCross_sub_right, Matrix.tripleCross_smul_mid, Matrix.tripleCross_smul_right,
      Matrix.tripleCross_self_outer, smul_zero, smul_zero, zero_sub,
      Matrix.tripleCross_smul_mid, Matrix.tripleCross_smul_right,
      Matrix.tripleCross_swap_left (ofLp (ellipsoidT w₁ w₂ p))]
    ext i; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  have htoLp : toLp 2 ((κn ^ 2 * τg) • Matrix.tripleCross (ofLp (ellipsoidN w₁ w₂ p))
      (ofLp (ellipsoidT w₁ w₂ p)) (ofLp (ellipsoidE w₁ w₂ p))) =
      (κn ^ 2 * τg) • toLp 2 (Matrix.tripleCross (ofLp (ellipsoidN w₁ w₂ p))
        (ofLp (ellipsoidT w₁ w₂ p)) (ofLp (ellipsoidE w₁ w₂ p))) := rfl
  rw [hcr, htoLp, ellipsoidD_eq_tripleCross]

/-! ### Part 2: Closed-form Wintgen ideal witnesses (negative and positive Gaussian torsion) -/

private lemma sqrt_two_bounds : (141 : ℝ) / 100 < √2 ∧ √2 < 3 / 2 :=
  ⟨(Real.lt_sqrt (by positivity)).mpr (by norm_num),
    (Real.sqrt_lt' (by positivity)).mpr (by norm_num)⟩

private lemma ellipsoidNormalLen_sq_one_four_neg_log_div {X : ℝ} (hX : 0 < X) :
    ellipsoidNormalLen 1 4 (-Real.log X / 120) ^ 2 = (1 + 16 * X) / (1 + X) := by
  have hw₁ : (0 : ℝ) < 1 := by norm_num
  have hw : (1 : ℝ) < 4 := by norm_num
  set v := -Real.log X / 120
  rw [ellipsoidNormalLen_sq hw₁ hw, ellipsoidCos_def, ellipsoidSin_def, div_pow, div_pow, one_pow]
  have hexp2 : Real.exp (-2 * ((1 : ℝ) * 4 * (4 ^ 2 - 1)) * v) = X := by
    have harg : -2 * ((1 : ℝ) * 4 * (4 ^ 2 - 1)) * v = Real.log X := by simp only [v]; ring
    rw [harg, Real.exp_log hX]
  have hexp1 : Real.exp (-((1 : ℝ) * 4 * (4 ^ 2 - 1)) * v) ^ 2 = X := by
    rw [← exp_neg_two_eq_sq, hexp2]
  rw [Real.sq_sqrt (one_add_exp_pos _).le, hexp1, hexp2]
  have hden : 1 + X ≠ 0 := by linarith
  field_simp [hden]; ring

/-! #### Negative-Gaussian-torsion Wintgen ideal witness (`K_N < 0`, `+` sign branch) -/

/-- Closed-form positive exponential ratio $X_0 = (4(\sqrt{2} - 1) - 1) / (16 - 4(\sqrt{2} - 1))$
solving $L(v_0)^2 = 4(\sqrt{2} - 1)$ on the $(w_1, w_2) = (1, 4)$ ellipsoid soliton. -/
def wintgenNegTorsionExpRatio : ℝ := (4 * (√2 - 1) - 1) / (16 - 4 * (√2 - 1))
theorem wintgenNegTorsionExpRatio_def :
    wintgenNegTorsionExpRatio = (4 * (√2 - 1) - 1) / (16 - 4 * (√2 - 1)) := rfl

/-- Explicit $v$-coordinate $v_0 = -(\log X_0) / 120$ on the $(1, 4)$ ellipsoid soliton. -/
def wintgenNegTorsionV : ℝ := -Real.log wintgenNegTorsionExpRatio / 120
theorem wintgenNegTorsionV_def :
    wintgenNegTorsionV = -Real.log wintgenNegTorsionExpRatio / 120 := rfl

/-- Explicit parameter point $p_0 = (0, v_0) \in \mathbb{R}^2$ on `ellipsoidSoliton 1 4` realizing
strictly negative Gaussian torsion and the Wintgen ideal equality. -/
def wintgenNegTorsionPoint : EuclideanSpace ℝ (Fin 2) := toLp 2 ![0, wintgenNegTorsionV]
theorem wintgenNegTorsionPoint_def : wintgenNegTorsionPoint = toLp 2 ![0, wintgenNegTorsionV] := rfl
@[simp, grind =] theorem wintgenNegTorsionPoint_zero : wintgenNegTorsionPoint 0 = 0 := rfl
@[simp, grind =] theorem wintgenNegTorsionPoint_one :
    wintgenNegTorsionPoint 1 = wintgenNegTorsionV := rfl

/-- Strict positivity of `wintgenNegTorsionExpRatio`. -/
theorem wintgenNegTorsionExpRatio_pos : 0 < wintgenNegTorsionExpRatio := by
  rw [wintgenNegTorsionExpRatio_def]; obtain ⟨hlo, hhi⟩ := sqrt_two_bounds
  exact div_pos (by linarith) (by linarith)

/-- Exact closed-form normal-length evaluation $L(v_0)^2 = 4(\sqrt{2} - 1)$ on the $(1, 4)$
ellipsoid soliton. -/
theorem ellipsoidNormalLen_sq_wintgenNegTorsionV :
    ellipsoidNormalLen 1 4 wintgenNegTorsionV ^ 2 = 4 * (√2 - 1) := by
  rw [wintgenNegTorsionV_def,
    ellipsoidNormalLen_sq_one_four_neg_log_div wintgenNegTorsionExpRatio_pos]
  obtain ⟨_, hhi⟩ := sqrt_two_bounds
  have hden1 : 1 + wintgenNegTorsionExpRatio ≠ 0 := by linarith [wintgenNegTorsionExpRatio_pos]
  have hden2 : 16 - 4 * (√2 - 1) ≠ 0 := by linarith
  rw [wintgenNegTorsionExpRatio_def] at hden1 ⊢; field_simp [hden1, hden2]; ring

/-- Exact quadratic curvature relation $(\kappa_g^2)^2 = \kappa_n (\kappa_n + 2 \kappa_g^2)$ at
`wintgenNegTorsionPoint` on `ellipsoidSoliton 1 4`. -/
theorem ellipsoid_wintgen_quadratic_at_point :
    let κn := ellipsoidKappaN 1 4 wintgenNegTorsionPoint
    let κg := ellipsoidKappaG2 1 4 wintgenNegTorsionPoint
    κg ^ 2 = κn * (κn + 2 * κg) := by
  dsimp only; rw [ellipsoidKappaN_apply, ellipsoidKappaG2_apply, wintgenNegTorsionPoint_one]
  set L := ellipsoidNormalLen 1 4 wintgenNegTorsionV
  have hLpos : 0 < L := ellipsoidNormalLen_pos (by norm_num) (by norm_num) wintgenNegTorsionV
  have hLsq : L ^ 2 = 4 * (√2 - 1) := ellipsoidNormalLen_sq_wintgenNegTorsionV
  have h16 : L ^ 4 + 8 * L ^ 2 = 16 := by
    calc L ^ 4 + 8 * L ^ 2 = (L ^ 2) ^ 2 + 8 * L ^ 2 := by ring
      _ = (4 * (√2 - 1)) ^ 2 + 8 * (4 * (√2 - 1)) := by rw [hLsq]
      _ = 16 * (√2) ^ 2 - 16 := by ring
      _ = 16 := by rw [sq_sqrt_two]; norm_num
  field_simp [hLpos.ne']; linear_combination -h16

/-- Closed-form Gaussian torsion identity $K_N = -2 (\kappa_g^2)^2$ at `wintgenNegTorsionPoint`. -/
theorem ellipsoid_wintgen_neg_torsion_KN_eq :
    let κn := ellipsoidKappaN 1 4 wintgenNegTorsionPoint
    let κg := ellipsoidKappaG2 1 4 wintgenNegTorsionPoint
    κg * (κn ^ 2 - κg ^ 2) / κn = -2 * κg ^ 2 := by
  dsimp only
  set κn := ellipsoidKappaN 1 4 wintgenNegTorsionPoint
  set κg := ellipsoidKappaG2 1 4 wintgenNegTorsionPoint
  have hκn : κn < 0 := ellipsoidKappaN_neg (by norm_num) (by norm_num) wintgenNegTorsionPoint
  have hquad : κg ^ 2 = κn * (κn + 2 * κg) := ellipsoid_wintgen_quadratic_at_point
  field_simp [hκn.ne]; linear_combination -κg * hquad

/-- At `wintgenNegTorsionPoint` on `ellipsoidSoliton 1 4`: $K_N < 0$, the Wintgen ideal equality
$K + |K_N| = \|\vec{H}\|^2$ holds, and
$a_{34} = \kappa_n^2 \tau_g^1 (\kappa_n + 2 \kappa_g^2) \neq
\kappa_n^2 \tau_g^1 (\kappa_n - 2 \kappa_g^2)$. -/
theorem ellipsoid_wintgen_neg_torsion_counterexample :
    let κn := ellipsoidKappaN 1 4 wintgenNegTorsionPoint
    let κg := ellipsoidKappaG2 1 4 wintgenNegTorsionPoint
    let τg := ellipsoidTauG1 1 4 wintgenNegTorsionPoint
    let a34 := κn * τg * κg ^ 2
    let K : ℝ := 0
    let KN := κg * (κn ^ 2 - κg ^ 2) / κn
    let Hsq := (a34 + κn ^ 3 * τg) ^ 2 / (4 * κn ^ 4 * τg ^ 2)
    KN < 0 ∧ K + |KN| = Hsq ∧ a34 = κn ^ 2 * τg * (κn + 2 * κg) ∧
      a34 ≠ κn ^ 2 * τg * (κn - 2 * κg) := by
  dsimp only
  set κn := ellipsoidKappaN 1 4 wintgenNegTorsionPoint
  set κg := ellipsoidKappaG2 1 4 wintgenNegTorsionPoint
  set τg := ellipsoidTauG1 1 4 wintgenNegTorsionPoint
  have hκn : κn < 0 := ellipsoidKappaN_neg (by norm_num) (by norm_num) wintgenNegTorsionPoint
  have hκg : κg < 0 := ellipsoidKappaG2_neg (by norm_num) (by norm_num) wintgenNegTorsionPoint
  have hτg : 0 < τg := ellipsoidTauG1_pos (by norm_num) (by norm_num) wintgenNegTorsionPoint
  have hquad : κg ^ 2 = κn * (κn + 2 * κg) := ellipsoid_wintgen_quadratic_at_point
  have hq : κg ^ 2 = κn ^ 2 + 2 * κn * κg := by linear_combination hquad
  have hKN_eq : κg * (κn ^ 2 - κg ^ 2) / κn = -2 * κg ^ 2 := ellipsoid_wintgen_neg_torsion_KN_eq
  have hKN_neg : κg * (κn ^ 2 - κg ^ 2) / κn < 0 := by
    rw [hKN_eq]; linarith [sq_pos_of_ne_zero hκg.ne]
  refine ⟨hKN_neg, ?_, by rw [hquad]; ring, ?_⟩
  · rw [zero_add, abs_of_neg hKN_neg, hKN_eq]
    have ha34 : κn * τg * κg ^ 2 + κn ^ 3 * τg = 2 * κn ^ 2 * τg * (κn + κg) := by
      rw [hquad]; ring
    rw [ha34]; field_simp [hκn.ne, hτg.ne']; ring_nf; rw [hq]; ring
  · rw [hquad]; intro heq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hκn.ne)) hτg.ne')
      hκg.ne (by linarith : 4 * κn ^ 2 * τg * κg = 0)

/-! #### Positive-Gaussian-torsion Wintgen ideal witness (`K_N > 0`, `-` sign branch) -/

/-- Closed-form positive exponential ratio $X_1 = (4(\sqrt{2} + 1) - 1) / (16 - 4(\sqrt{2} + 1))$
solving $L(v_1)^2 = 4(\sqrt{2} + 1)$ on the $(w_1, w_2) = (1, 4)$ ellipsoid soliton. -/
def wintgenPosTorsionExpRatio : ℝ := (4 * (√2 + 1) - 1) / (16 - 4 * (√2 + 1))
theorem wintgenPosTorsionExpRatio_def :
    wintgenPosTorsionExpRatio = (4 * (√2 + 1) - 1) / (16 - 4 * (√2 + 1)) := rfl

/-- Explicit $v$-coordinate $v_1 = -(\log X_1) / 120$ on the $(1, 4)$ ellipsoid soliton. -/
def wintgenPosTorsionV : ℝ := -Real.log wintgenPosTorsionExpRatio / 120
theorem wintgenPosTorsionV_def :
    wintgenPosTorsionV = -Real.log wintgenPosTorsionExpRatio / 120 := rfl

/-- Explicit parameter point $p_1 = (0, v_1) \in \mathbb{R}^2$ on `ellipsoidSoliton 1 4` realizing
strictly positive Gaussian torsion and the Wintgen ideal equality. -/
def wintgenPosTorsionPoint : EuclideanSpace ℝ (Fin 2) := toLp 2 ![0, wintgenPosTorsionV]
theorem wintgenPosTorsionPoint_def : wintgenPosTorsionPoint = toLp 2 ![0, wintgenPosTorsionV] := rfl
@[simp, grind =] theorem wintgenPosTorsionPoint_zero : wintgenPosTorsionPoint 0 = 0 := rfl
@[simp, grind =] theorem wintgenPosTorsionPoint_one :
    wintgenPosTorsionPoint 1 = wintgenPosTorsionV := rfl

/-- Strict positivity of `wintgenPosTorsionExpRatio`. -/
theorem wintgenPosTorsionExpRatio_pos : 0 < wintgenPosTorsionExpRatio := by
  rw [wintgenPosTorsionExpRatio_def]; obtain ⟨hlo, hhi⟩ := sqrt_two_bounds
  exact div_pos (by linarith) (by linarith)

/-- Exact closed-form normal-length evaluation $L(v_1)^2 = 4(\sqrt{2} + 1)$ on the $(1, 4)$
ellipsoid soliton. -/
theorem ellipsoidNormalLen_sq_wintgenPosTorsionV :
    ellipsoidNormalLen 1 4 wintgenPosTorsionV ^ 2 = 4 * (√2 + 1) := by
  rw [wintgenPosTorsionV_def,
    ellipsoidNormalLen_sq_one_four_neg_log_div wintgenPosTorsionExpRatio_pos]
  obtain ⟨_, hhi⟩ := sqrt_two_bounds
  have hden1 : 1 + wintgenPosTorsionExpRatio ≠ 0 := by linarith [wintgenPosTorsionExpRatio_pos]
  have hden2 : 16 - 4 * (√2 + 1) ≠ 0 := by linarith
  rw [wintgenPosTorsionExpRatio_def] at hden1 ⊢; field_simp [hden1, hden2]; ring

/-- Exact quadratic curvature relation $(\kappa_g^2)^2 = \kappa_n (\kappa_n - 2 \kappa_g^2)$ at
`wintgenPosTorsionPoint` on `ellipsoidSoliton 1 4`. -/
theorem ellipsoid_wintgen_pos_quadratic_at_point :
    let κn := ellipsoidKappaN 1 4 wintgenPosTorsionPoint
    let κg := ellipsoidKappaG2 1 4 wintgenPosTorsionPoint
    κg ^ 2 = κn * (κn - 2 * κg) := by
  dsimp only; rw [ellipsoidKappaN_apply, ellipsoidKappaG2_apply, wintgenPosTorsionPoint_one]
  set L := ellipsoidNormalLen 1 4 wintgenPosTorsionV
  have hLpos : 0 < L := ellipsoidNormalLen_pos (by norm_num) (by norm_num) wintgenPosTorsionV
  have hLsq : L ^ 2 = 4 * (√2 + 1) := ellipsoidNormalLen_sq_wintgenPosTorsionV
  have h16 : L ^ 4 - 8 * L ^ 2 = 16 := by
    calc L ^ 4 - 8 * L ^ 2 = (L ^ 2) ^ 2 - 8 * L ^ 2 := by ring
      _ = (4 * (√2 + 1)) ^ 2 - 8 * (4 * (√2 + 1)) := by rw [hLsq]
      _ = 16 * (√2) ^ 2 - 16 := by ring
      _ = 16 := by rw [sq_sqrt_two]; norm_num
  field_simp [hLpos.ne']; linear_combination -h16

/-- At `wintgenPosTorsionPoint` on `ellipsoidSoliton 1 4`: $K_N = 2 (\kappa_g^2)^2 > 0$, the
Wintgen ideal equality $K + |K_N| = \|\vec{H}\|^2$ holds, and
$a_{34} = \kappa_n^2 \tau_g^1 (\kappa_n - 2 \kappa_g^2) \neq
\kappa_n^2 \tau_g^1 (\kappa_n + 2 \kappa_g^2)$. -/
theorem ellipsoid_wintgen_pos_torsion_witness :
    let κn := ellipsoidKappaN 1 4 wintgenPosTorsionPoint
    let κg := ellipsoidKappaG2 1 4 wintgenPosTorsionPoint
    let τg := ellipsoidTauG1 1 4 wintgenPosTorsionPoint
    let a34 := κn * τg * κg ^ 2
    let K : ℝ := 0
    let KN := κg * (κn ^ 2 - κg ^ 2) / κn
    let Hsq := (a34 + κn ^ 3 * τg) ^ 2 / (4 * κn ^ 4 * τg ^ 2)
    KN = 2 * κg ^ 2 ∧ 0 < KN ∧ K + |KN| = Hsq ∧
      a34 = κn ^ 2 * τg * (κn - 2 * κg) ∧
      a34 ≠ κn ^ 2 * τg * (κn + 2 * κg) := by
  dsimp only
  set κn := ellipsoidKappaN 1 4 wintgenPosTorsionPoint
  set κg := ellipsoidKappaG2 1 4 wintgenPosTorsionPoint
  set τg := ellipsoidTauG1 1 4 wintgenPosTorsionPoint
  have hκn : κn < 0 := ellipsoidKappaN_neg (by norm_num) (by norm_num) wintgenPosTorsionPoint
  have hκg : κg < 0 := ellipsoidKappaG2_neg (by norm_num) (by norm_num) wintgenPosTorsionPoint
  have hτg : 0 < τg := ellipsoidTauG1_pos (by norm_num) (by norm_num) wintgenPosTorsionPoint
  have hquad : κg ^ 2 = κn * (κn - 2 * κg) := ellipsoid_wintgen_pos_quadratic_at_point
  have hq : κg ^ 2 = κn ^ 2 - 2 * κn * κg := by linear_combination hquad
  have hKN_eq : κg * (κn ^ 2 - κg ^ 2) / κn = 2 * κg ^ 2 := by
    field_simp [hκn.ne]; linear_combination -κg * hquad
  have hKN_pos : 0 < κg * (κn ^ 2 - κg ^ 2) / κn := by
    rw [hKN_eq]; linarith [sq_pos_of_ne_zero hκg.ne]
  refine ⟨hKN_eq, hKN_pos, ?_, by rw [hquad]; ring, ?_⟩
  · rw [zero_add, abs_of_pos hKN_pos, hKN_eq]
    have ha34 : κn * τg * κg ^ 2 + κn ^ 3 * τg = 2 * κn ^ 2 * τg * (κn - κg) := by
      rw [hquad]; ring
    rw [ha34]; field_simp [hκn.ne, hτg.ne']; ring_nf; rw [hq]; ring
  · rw [hquad]; intro heq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hκn.ne)) hτg.ne')
      hκg.ne (by linarith : 4 * κn ^ 2 * τg * κg = 0)

end Papers.arxiv_2406_05139

end
