module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. V. Kaptsov, "Representation of Linear
   Waves in Inhomogeneous Media", arXiv:2410.13197 (v1), https://arxiv.org/abs/2410.13197v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13197/README.md.
-/

public import Papers.arxiv_2410_13197.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# First-Rank Wave Solutions and Generalized Euler Equations

Formalization of Section 3 (first-rank solutions) of O. V. Kaptsov, *Representation of Linear
Waves in Inhomogeneous Media* (`arXiv:2410.13197v1`, lines 69–77 and 179–247): characteristic
coordinates, equation `\label{ua}`, rank-1 ansatz and ODE systems, integration, explicit
$m = m_1 = 0$ solutions, and generalized Euler wave equations
including Euler's $x^{8/3}$ and $x^{4/3}$ cases.

## Main declarations

* `Papers.arxiv_2410_13197.IsRankOneForwardSystemOn`,
  `Papers.arxiv_2410_13197.IsRankOneBackwardSystemOn`,
  `rankOneAnsatz_isOneDimWaveSolutionOn_iff`: rank-1 ODE systems and bidirectional wave-solution
  equivalence.
* `Papers.arxiv_2410_13197.rankOneMZeroSpeedSq`,
  `Papers.arxiv_2410_13197.line232PrintedSpeedSq`,
  `Papers.arxiv_2410_13197.inv_deriv_sq_rankOne_m_zero`,
  `Papers.arxiv_2410_13197.rankOneMZero_isOneDimWaveSolutionOn`,
  `Papers.arxiv_2410_13197.not_isOneDimWaveSolutionOn_line232Printed`: $m = m_1 = 0$ wave speed,
  general rank-1 solution, and counterexample to the printed exponent on line 232.
* `Papers.arxiv_2410_13197.line237PrintedCoord`,
  `Papers.arxiv_2410_13197.genEulerCoord`, `Papers.arxiv_2410_13197.genEulerSpeedSq`,
  `Papers.arxiv_2410_13197.genEuler_rankOne_solution`,
  `Papers.arxiv_2410_13197.euler83_rankOne_solution`,
  `Papers.arxiv_2410_13197.euler43_rankOne_solution`: repaired characteristic coordinate,
  squared wave speed, rank-1 general solution for `\label{GenEuler}`, and Euler's $x^{8/3}$ and
  $x^{4/3}$ specializations.

## Source correspondence

* `main.tex`, lines 69–77 and 179–247: `\label{I12}`, `\label{GenEuler}` (`arXiv:2410.13197v1`).

## Formalization Notes

* Line 70 writes $+ A_1(T'_t + X'_t)$ instead of $+ A_1(T'_t - X'_t)$ (`B_1 = -A_1` on line 221);
  $B_1 = +A_1$ forces $A_1'' = 0$ (`not_isRankOneBackwardSystemOn_same_sign_euler43`).
* Line 232 prints $A^{8/3}/r^2$ instead of $A^4/r^2$ (`line232PrintedSpeedSq_ne_inv_deriv_sq`,
  `not_isOneDimWaveSolutionOn_line232Printed`; repaired in `inv_deriv_sq_rankOne_m_zero`).
* `\label{B=A}` (line 237) inverts the ratio inside the cube root as
  $((c_1 x + c_2)/(s_1 x + s_2))^{1/3}$ (`line237PrintedCoord_inv_deriv_sq_ne`,
  `not_isOneDimWaveSolutionOn_line237Printed`; repaired in `genEulerCoord`).
-/

public section

namespace Papers.arxiv_2410_13197

open Set

/-! ### 1. Characteristic Coordinates and Transformed Wave Equation -/

section CharacteristicCoords

private lemma diffAt2 {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ f x :=
  hf.differentiableAt (by norm_num)

private lemma diffAt2_deriv {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (deriv f) x :=
  (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)

/-- Along $\frac{dx}{dt} = -K(x)$, $I_1(t, x) = t + a(x)$ is invariant when
$a'(x) = 1 / K(x)$ and $K(x) \neq 0$. -/
theorem charDeriv_neg_charCoordPlus {K a : ℝ → ℝ} {t x : ℝ}
    (ha : DifferentiableAt ℝ a x) (ha' : deriv a x = 1 / K x) (hK : K x ≠ 0) :
    charDeriv (fun _ y ↦ -K y) (charCoordPlus a) t x = 0 := by
  have ht : HasDerivAt (fun τ ↦ charCoordPlus a τ x) 1 t := by
    simp only [charCoordPlus_apply]; exact (hasDerivAt_id t).add_const (a x)
  have hx : HasDerivAt (fun y ↦ charCoordPlus a t y) (deriv a x) x := by
    simp only [charCoordPlus_apply]; exact ha.hasDerivAt.const_add t
  rw [charDeriv_apply, timeDeriv_apply, spaceDeriv_apply, ht.deriv, hx.deriv, ha']
  field_simp; ring

/-- Along $\frac{dx}{dt} = K(x)$, $I_2(t, x) = t - a(x)$ is invariant when
$a'(x) = 1 / K(x)$ and $K(x) \neq 0$. -/
theorem charDeriv_pos_charCoordMinus {K a : ℝ → ℝ} {t x : ℝ}
    (ha : DifferentiableAt ℝ a x) (ha' : deriv a x = 1 / K x) (hK : K x ≠ 0) :
    charDeriv (fun _ y ↦ K y) (charCoordMinus a) t x = 0 := by
  have ht : HasDerivAt (fun τ ↦ charCoordMinus a τ x) 1 t := by
    simp only [charCoordMinus_apply]; exact (hasDerivAt_id t).sub_const (a x)
  have hx : HasDerivAt (fun y ↦ charCoordMinus a t y) (-deriv a x) x := by
    simp only [charCoordMinus_apply]; exact ha.hasDerivAt.const_sub t
  rw [charDeriv_apply, timeDeriv_apply, spaceDeriv_apply, ht.deriv, hx.deriv, ha']
  field_simp; ring

/-- Equivalence between $u_{tt} = K^2(x) u_{xx}$ and
$u_{tt} = u_{xx} / (a'(x))^2$ whenever $K(x)^2 = 1 / (a'(x))^2$ on $\Omega$. -/
theorem isOneDimWaveSolutionOn_eq_inv_deriv_sq_iff {K a : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (hKa : ∀ q ∈ Ω, K q.2 ^ 2 = 1 / deriv a q.2 ^ 2) :
    IsOneDimWaveSolutionOn (fun x ↦ K x ^ 2) u Ω ↔
      IsOneDimWaveSolutionOn (fun x ↦ 1 / deriv a x ^ 2) u Ω := by
  simp only [isOneDimWaveSolutionOn_iff]
  exact and_congr_right' (forall₂_congr fun q hq ↦ by rw [hKa q hq])

/-- Specialization of `isOneDimWaveSolutionOn_eq_inv_deriv_sq_iff` when $a'(x) = 1 / K(x)$ and
$K(x) \neq 0$ along $\Omega$. -/
theorem isOneDimWaveSolutionOn_of_deriv_eq_inv {K a : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (ha' : ∀ q ∈ Ω, deriv a q.2 = 1 / K q.2) (hK : ∀ q ∈ Ω, K q.2 ≠ 0) :
    IsOneDimWaveSolutionOn (fun x ↦ K x ^ 2) u Ω ↔
      IsOneDimWaveSolutionOn (fun x ↦ 1 / deriv a x ^ 2) u Ω :=
  isOneDimWaveSolutionOn_eq_inv_deriv_sq_iff fun q hq ↦ by
    have hKq := hK q hq; rw [ha' q hq]; field_simp

end CharacteristicCoords

/-! ### 2. Rank-One Cascade Ansatz and ODE Systems -/

section RankOneSystem

/-- Forward-wave ODE system: $A'' = 0$, $A a'' + 2 A' a' + A_1'' = 0$, and
$A_1 a'' + 2 A_1' a' = 0$ on $U$. -/
def IsRankOneForwardSystemOn (a A A₁ : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ x ∈ U, deriv (deriv A) x = 0 ∧
    A x * deriv (deriv a) x + 2 * deriv A x * deriv a x + deriv (deriv A₁) x = 0 ∧
    A₁ x * deriv (deriv a) x + 2 * deriv A₁ x * deriv a x = 0

lemma isRankOneForwardSystemOn_def (a A A₁ : ℝ → ℝ) (U : Set ℝ) :
    IsRankOneForwardSystemOn a A A₁ U =
      (∀ x ∈ U, deriv (deriv A) x = 0 ∧
        A x * deriv (deriv a) x + 2 * deriv A x * deriv a x + deriv (deriv A₁) x = 0 ∧
        A₁ x * deriv (deriv a) x + 2 * deriv A₁ x * deriv a x = 0) := by rfl

@[simp]
theorem isRankOneForwardSystemOn_iff {a A A₁ : ℝ → ℝ} {U : Set ℝ} :
    IsRankOneForwardSystemOn a A A₁ U ↔
      ∀ x ∈ U, deriv (deriv A) x = 0 ∧
        A x * deriv (deriv a) x + 2 * deriv A x * deriv a x + deriv (deriv A₁) x = 0 ∧
        A₁ x * deriv (deriv a) x + 2 * deriv A₁ x * deriv a x = 0 := by rfl

/-- Backward-wave ODE system: $B'' = 0$, $B a'' + 2 B' a' - B_1'' = 0$, and
$B_1 a'' + 2 B_1' a' = 0$ on $U$. -/
def IsRankOneBackwardSystemOn (a B B₁ : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ x ∈ U, deriv (deriv B) x = 0 ∧
    B x * deriv (deriv a) x + 2 * deriv B x * deriv a x - deriv (deriv B₁) x = 0 ∧
    B₁ x * deriv (deriv a) x + 2 * deriv B₁ x * deriv a x = 0

lemma isRankOneBackwardSystemOn_def (a B B₁ : ℝ → ℝ) (U : Set ℝ) :
    IsRankOneBackwardSystemOn a B B₁ U =
      (∀ x ∈ U, deriv (deriv B) x = 0 ∧
        B x * deriv (deriv a) x + 2 * deriv B x * deriv a x - deriv (deriv B₁) x = 0 ∧
        B₁ x * deriv (deriv a) x + 2 * deriv B₁ x * deriv a x = 0) := by rfl

@[simp]
theorem isRankOneBackwardSystemOn_iff {a B B₁ : ℝ → ℝ} {U : Set ℝ} :
    IsRankOneBackwardSystemOn a B B₁ U ↔
      ∀ x ∈ U, deriv (deriv B) x = 0 ∧
        B x * deriv (deriv a) x + 2 * deriv B x * deriv a x - deriv (deriv B₁) x = 0 ∧
        B₁ x * deriv (deriv a) x + 2 * deriv B₁ x * deriv a x = 0 := by rfl

private lemma hasDerivAt_mul_shift (c s : ℝ) {P a F : ℝ → ℝ} {x : ℝ}
    (hP : DifferentiableAt ℝ P x) (ha : DifferentiableAt ℝ a x) (hF : Differentiable ℝ F) :
    HasDerivAt (fun y ↦ P y * F (c + s * a y))
      (deriv P x * F (c + s * a x) + s * P x * deriv a x * deriv F (c + s * a x)) x := by
  have hdF : HasDerivAt (fun y ↦ F (c + s * a y)) (deriv F (c + s * a x) * (s * deriv a x)) x :=
    (hF (c + s * a x)).hasDerivAt.comp x ((ha.hasDerivAt.const_mul s).const_add c)
  exact (hP.hasDerivAt.mul hdF).congr_deriv (by ring)

private lemma second_deriv_mul_shift (c s : ℝ) {P a F : ℝ → ℝ} {x : ℝ}
    (hP : ContDiffAt ℝ 2 P x) (ha : ContDiffAt ℝ 2 a x) (hF : ContDiff ℝ 2 F) :
    HasDerivAt (deriv (fun y ↦ P y * F (c + s * a y)))
      (deriv (deriv P) x * F (c + s * a x) +
        s * (P x * deriv (deriv a) x + 2 * deriv P x * deriv a x) * deriv F (c + s * a x) +
        s ^ 2 * P x * deriv a x ^ 2 * deriv (deriv F) (c + s * a x)) x := by
  have hdF := hF.differentiable (by norm_num)
  have hd1 : deriv (fun z ↦ P z * F (c + s * a z)) =ᶠ[nhds x]
      fun y ↦ deriv P y * F (c + s * a y) + s * P y * deriv a y * deriv F (c + s * a y) := by
    filter_upwards [hP.eventually (by simp), ha.eventually (by simp)] with y hyP hya
    exact (hasDerivAt_mul_shift c s (diffAt2 hyP) (diffAt2 hya) hdF).deriv
  have ht1 := hasDerivAt_mul_shift c s (diffAt2_deriv hP) (diffAt2 ha) hdF
  have hprod_at : HasDerivAt (fun y ↦ s * P y * deriv a y)
      (s * deriv P x * deriv a x + s * P x * deriv (deriv a) x) x :=
    (((diffAt2 hP).hasDerivAt.const_mul s).mul (diffAt2_deriv ha).hasDerivAt).congr_deriv
      (by ring)
  have ht2 := hasDerivAt_mul_shift c s hprod_at.differentiableAt (diffAt2 ha)
    ((hF.deriv' (n := 1)).differentiable (by norm_num))
  rw [hprod_at.deriv] at ht2
  exact ((ht1.add ht2).congr_of_eventuallyEq hd1).congr_deriv (by ring)

private lemma hasDerivAt_time_shift (c s t : ℝ) {F : ℝ → ℝ} (hF : Differentiable ℝ F) :
    HasDerivAt (fun τ ↦ c * F (τ + s)) (c * deriv F (t + s)) t :=
  (((hF (t + s)).hasDerivAt.comp t ((hasDerivAt_id t).add_const s)).const_mul c).congr_deriv
    (by ring)

private lemma second_time_shift (c s t : ℝ) {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    HasDerivAt (fun τ ↦ deriv (fun r ↦ c * F (r + s)) τ) (c * deriv (deriv F) (t + s)) t := by
  have h1 : (fun τ ↦ deriv (fun r ↦ c * F (r + s)) τ) = fun τ ↦ c * deriv F (τ + s) :=
    funext fun τ ↦ (hasDerivAt_time_shift c s τ (hF.differentiable (by norm_num))).deriv
  rw [h1]; exact hasDerivAt_time_shift c s t ((hF.deriv' (n := 1)).differentiable (by norm_num))

private lemma waveResidual_term (s : ℝ) {P a F : ℝ → ℝ} {t x : ℝ}
    (hP : ContDiffAt ℝ 2 P x) (ha : ContDiffAt ℝ 2 a x) (hF : ContDiff ℝ 2 F) :
    spaceDeriv2 (fun τ y ↦ P y * F (τ + s * a y)) t x -
        deriv a x ^ 2 * timeDeriv2 (fun τ y ↦ P y * F (τ + s * a y)) t x =
      deriv (deriv P) x * F (t + s * a x) +
        s * (P x * deriv (deriv a) x + 2 * deriv P x * deriv a x) * deriv F (t + s * a x) +
        (s ^ 2 - 1) * P x * deriv a x ^ 2 * deriv (deriv F) (t + s * a x) := by
  rw [spaceDeriv2_apply, timeDeriv2_apply,
    (second_deriv_mul_shift t s hP ha hF).deriv,
    (second_time_shift (P x) (s * a x) t hF).deriv]
  ring

private lemma waveResidual_add (u v : ℝ → ℝ → ℝ) {a : ℝ → ℝ} {t x : ℝ}
    (hu_s : ContDiffAt ℝ 2 (u t) x) (hv_s : ContDiffAt ℝ 2 (v t) x)
    (hu_t : ContDiff ℝ 2 (fun τ ↦ u τ x)) (hv_t : ContDiff ℝ 2 (fun τ ↦ v τ x)) :
    spaceDeriv2 (fun τ y ↦ u τ y + v τ y) t x -
        deriv a x ^ 2 * timeDeriv2 (fun τ y ↦ u τ y + v τ y) t x =
      (spaceDeriv2 u t x - deriv a x ^ 2 * timeDeriv2 u t x) +
        (spaceDeriv2 v t x - deriv a x ^ 2 * timeDeriv2 v t x) := by
  have hds : deriv (fun y ↦ u t y + v t y) =ᶠ[nhds x] fun y ↦ deriv (u t) y + deriv (v t) y := by
    filter_upwards [hu_s.eventually (by simp), hv_s.eventually (by simp)] with y hyu hyv
    exact ((diffAt2 hyu).hasDerivAt.add (diffAt2 hyv).hasDerivAt).deriv
  have hs2 :
      spaceDeriv2 (fun τ y ↦ u τ y + v τ y) t x = spaceDeriv2 u t x + spaceDeriv2 v t x := by
    rw [spaceDeriv2_apply, spaceDeriv2_apply, spaceDeriv2_apply]
    exact (((diffAt2_deriv hu_s).hasDerivAt.add
      (diffAt2_deriv hv_s).hasDerivAt).congr_of_eventuallyEq hds).deriv
  have hdt : (fun s ↦ deriv (fun τ ↦ u τ x + v τ x) s) =
      fun s ↦ deriv (fun τ ↦ u τ x) s + deriv (fun τ ↦ v τ x) s :=
    funext fun s ↦ (((hu_t.differentiable (by norm_num) s).hasDerivAt).add
      ((hv_t.differentiable (by norm_num) s).hasDerivAt)).deriv
  have ht2 : timeDeriv2 (fun τ y ↦ u τ y + v τ y) t x = timeDeriv2 u t x + timeDeriv2 v t x := by
    rw [timeDeriv2_apply, timeDeriv2_apply, timeDeriv2_apply, hdt]
    exact (((hu_t.deriv' (n := 1)).differentiable (by norm_num) t).hasDerivAt.add
      ((hv_t.deriv' (n := 1)).differentiable (by norm_num) t).hasDerivAt).deriv
  rw [hs2, ht2]; ring

private lemma cdAt_space_term (s : ℝ) {P a F : ℝ → ℝ} {t x : ℝ}
    (hP : ContDiffAt ℝ 2 P x) (ha : ContDiffAt ℝ 2 a x) (hF : ContDiff ℝ 2 F) :
    ContDiffAt ℝ 2 (fun y ↦ P y * F (t + s * a y)) x :=
  hP.mul ((hF.contDiffAt).comp x (contDiffAt_const.add (contDiffAt_const.mul ha)))

private lemma cd_time_term (s : ℝ) (P a : ℝ → ℝ) {F : ℝ → ℝ} (x : ℝ)
    (hF : ContDiff ℝ 2 F) : ContDiff ℝ 2 (fun τ ↦ P x * F (τ + s * a x)) :=
  contDiff_const.mul (hF.comp (contDiff_id.add contDiff_const))

private lemma contDiffOn_mul_shift {I U : Set ℝ} {P a F : ℝ → ℝ} (s : ℝ)
    (hP : ContDiffOn ℝ 2 P U) (ha : ContDiffOn ℝ 2 a U) (hF : ContDiff ℝ 2 F) :
    ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ P q.2 * F (q.1 + s * a q.2)) (I ×ˢ U) :=
  (hP.comp contDiffOn_snd fun _ hq ↦ (mem_prod.mp hq).2).mul
    (hF.comp_contDiffOn (contDiffOn_fst.add
      (contDiffOn_const.mul (ha.comp contDiffOn_snd fun _ hq ↦ (mem_prod.mp hq).2))))

private lemma coeffs_zero_of_test {c₀ c₁ c₂ c₃ z : ℝ}
    (h : ∀ F : ℝ → ℝ, ContDiff ℝ 4 F →
      c₀ * F z + c₁ * deriv F z + c₂ * deriv (deriv F) z +
        c₃ * deriv (deriv (deriv F)) z = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have hd1 : deriv (fun τ : ℝ ↦ τ - z) = fun _ ↦ 1 :=
    funext fun τ ↦ ((hasDerivAt_id' τ).sub_const z).deriv
  have hd2 : deriv (fun τ : ℝ ↦ (τ - z) ^ 2 / 2) = fun τ ↦ τ - z := funext fun τ ↦
    ((((hasDerivAt_id' τ).sub_const z).pow 2).div_const 2 |>.congr_deriv (by ring)).deriv
  have hd3 : deriv (fun τ : ℝ ↦ (τ - z) ^ 3 / 6) = fun τ ↦ (τ - z) ^ 2 / 2 := funext fun τ ↦
    ((((hasDerivAt_id' τ).sub_const z).pow 3).div_const 6 |>.congr_deriv (by ring)).deriv
  have h0 := h (fun _ ↦ 1) contDiff_const
  simp only [deriv_const', mul_zero, add_zero, mul_one] at h0
  have h1 := h (fun τ ↦ τ - z) (by fun_prop)
  simp only [hd1, deriv_const', sub_self, mul_zero, zero_add, add_zero, mul_one] at h1
  have h2 := h (fun τ ↦ (τ - z) ^ 2 / 2) (by fun_prop)
  simp only [hd2, hd1, deriv_const', sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, mul_zero, zero_add, add_zero, mul_one] at h2
  have h3 := h (fun τ ↦ (τ - z) ^ 3 / 6) (by fun_prop)
  simp only [hd3, hd2, hd1, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, mul_zero, zero_add, mul_one] at h3
  exact ⟨h0, h1, h2, h3⟩

/-- Exact pointwise wave-operator residual for the rank-1 cascade representation,
expressing $u_{xx} - (a'(x))^2 u_{tt}$ via $T, T', T''$ at $t + a(x)$ and $X, X', X''$ at
$t - a(x)$. -/
theorem spaceDeriv2_sub_rankOneAnsatz {a A B A₁ B₁ T X : ℝ → ℝ} {t x : ℝ}
    (ha : ContDiffAt ℝ 2 a x) (hA : ContDiffAt ℝ 2 A x) (hB : ContDiffAt ℝ 2 B x)
    (hA₁ : ContDiffAt ℝ 2 A₁ x) (hB₁ : ContDiffAt ℝ 2 B₁ x)
    (hT : ContDiff ℝ 3 T) (hX : ContDiff ℝ 3 X) :
    spaceDeriv2 (rankOneAnsatz a A B A₁ B₁ T X) t x -
        deriv a x ^ 2 * timeDeriv2 (rankOneAnsatz a A B A₁ B₁ T X) t x =
      deriv (deriv A) x * T (t + a x) +
        (A x * deriv (deriv a) x + 2 * deriv A x * deriv a x + deriv (deriv A₁) x) *
          deriv T (t + a x) +
        (A₁ x * deriv (deriv a) x + 2 * deriv A₁ x * deriv a x) *
          deriv (deriv T) (t + a x) +
        deriv (deriv B) x * X (t - a x) -
        (B x * deriv (deriv a) x + 2 * deriv B x * deriv a x - deriv (deriv B₁) x) *
          deriv X (t - a x) -
        (B₁ x * deriv (deriv a) x + 2 * deriv B₁ x * deriv a x) *
          deriv (deriv X) (t - a x) := by
  have hT2 : ContDiff ℝ 2 T := hT.of_le (by norm_num)
  have hX2 : ContDiff ℝ 2 X := hX.of_le (by norm_num)
  have hT'2 := hT.deriv' (n := 2); have hX'2 := hX.deriv' (n := 2)
  set u₁ : ℝ → ℝ → ℝ := fun τ y ↦ A y * T (τ + 1 * a y)
  set u₂ : ℝ → ℝ → ℝ := fun τ y ↦ B y * X (τ + (-1) * a y)
  set u₃ : ℝ → ℝ → ℝ := fun τ y ↦ A₁ y * deriv T (τ + 1 * a y)
  set u₄ : ℝ → ℝ → ℝ := fun τ y ↦ B₁ y * deriv X (τ + (-1) * a y)
  have hs1 := cdAt_space_term (t := t) 1 hA ha hT2
  have hs2 := cdAt_space_term (t := t) (-1) hB ha hX2
  have hs3 := cdAt_space_term (t := t) 1 hA₁ ha hT'2
  have hs4 := cdAt_space_term (t := t) (-1) hB₁ ha hX'2
  have ht1 := cd_time_term 1 A a x hT2; have ht2 := cd_time_term (-1) B a x hX2
  have ht3 := cd_time_term 1 A₁ a x hT'2; have ht4 := cd_time_term (-1) B₁ a x hX'2
  have heq : rankOneAnsatz a A B A₁ B₁ T X = fun τ y ↦ ((u₁ τ y + u₂ τ y) + u₃ τ y) + u₄ τ y := by
    ext τ y; simp [u₁, u₂, u₃, u₄, sub_eq_add_neg]
  rw [heq,
    waveResidual_add (fun τ y ↦ (u₁ τ y + u₂ τ y) + u₃ τ y) u₄
      ((hs1.add hs2).add hs3) hs4 ((ht1.add ht2).add ht3) ht4,
    waveResidual_add (fun τ y ↦ u₁ τ y + u₂ τ y) u₃ (hs1.add hs2) hs3 (ht1.add ht2) ht3,
    waveResidual_add u₁ u₂ hs1 hs2 ht1 ht2,
    waveResidual_term 1 hA ha hT2, waveResidual_term (-1) hB ha hX2,
    waveResidual_term 1 hA₁ ha hT'2, waveResidual_term (-1) hB₁ ha hX'2]
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg]; ring

/-- Bidirectional characterization of rank-1 general wave solutions: the ansatz solves $u_{tt} =
u_{xx} / (a'(x))^2$ for all $C^3$ profiles $T, X$ on
$I \times U$ iff $(A, A_1)$ and $(B, B_1)$ satisfy the forward and backward ODE systems on $U$. -/
theorem rankOneAnsatz_isOneDimWaveSolutionOn_iff {I U : Set ℝ} {a A B A₁ B₁ : ℝ → ℝ}
    (hInonempty : I.Nonempty) (hU : IsOpen U)
    (ha : ContDiffOn ℝ 2 a U) (hA : ContDiffOn ℝ 2 A U) (hB : ContDiffOn ℝ 2 B U)
    (hA₁ : ContDiffOn ℝ 2 A₁ U) (hB₁ : ContDiffOn ℝ 2 B₁ U) (ha' : ∀ x ∈ U, deriv a x ≠ 0) :
    (∀ T X : ℝ → ℝ, ContDiff ℝ 3 T → ContDiff ℝ 3 X →
        IsOneDimWaveSolutionOn (fun x ↦ 1 / deriv a x ^ 2)
          (rankOneAnsatz a A B A₁ B₁ T X) (I ×ˢ U)) ↔
      IsRankOneForwardSystemOn a A A₁ U ∧ IsRankOneBackwardSystemOn a B B₁ U := by
  constructor
  · intro hsol; rcases hInonempty with ⟨t₀, ht₀⟩
    have hres0 : ∀ x ∈ U, ∀ T X : ℝ → ℝ, ContDiff ℝ 3 T → ContDiff ℝ 3 X →
        spaceDeriv2 (rankOneAnsatz a A B A₁ B₁ T X) t₀ x -
          deriv a x ^ 2 * timeDeriv2 (rankOneAnsatz a A B A₁ B₁ T X) t₀ x = 0 := by
      intro x hx T X hT hX
      have hw := (isOneDimWaveSolutionOn_iff.mp (hsol T X hT hX)).2 (t₀, x) ⟨ht₀, hx⟩
      have hax := ha' x hx; rw [hw]; field_simp; ring
    rw [isRankOneForwardSystemOn_iff, isRankOneBackwardSystemOn_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hca := ha.contDiffAt (hU.mem_nhds hx); have hcA := hA.contDiffAt (hU.mem_nhds hx)
      have hcB := hB.contDiffAt (hU.mem_nhds hx); have hcA₁ := hA₁.contDiffAt (hU.mem_nhds hx)
      have hcB₁ := hB₁.contDiffAt (hU.mem_nhds hx)
      obtain ⟨h1, h2, h3, _⟩ := coeffs_zero_of_test (c₃ := 0) (z := t₀ + a x) fun F hF ↦ by
        have hr := hres0 x hx F (fun _ ↦ 0) (hF.of_le (by norm_num)) contDiff_const
        rw [spaceDeriv2_sub_rankOneAnsatz hca hcA hcB hcA₁ hcB₁
          (hF.of_le (by norm_num)) contDiff_const] at hr
        simp only [deriv_const', mul_zero, zero_mul, add_zero, sub_zero] at hr ⊢; exact hr
      exact ⟨h1, h2, h3⟩
    · have hca := ha.contDiffAt (hU.mem_nhds hx); have hcA := hA.contDiffAt (hU.mem_nhds hx)
      have hcB := hB.contDiffAt (hU.mem_nhds hx); have hcA₁ := hA₁.contDiffAt (hU.mem_nhds hx)
      have hcB₁ := hB₁.contDiffAt (hU.mem_nhds hx)
      obtain ⟨h1, h2, h3, _⟩ := coeffs_zero_of_test
        (c₀ := deriv (deriv B) x)
        (c₁ := -(B x * deriv (deriv a) x + 2 * deriv B x * deriv a x - deriv (deriv B₁) x))
        (c₂ := -(B₁ x * deriv (deriv a) x + 2 * deriv B₁ x * deriv a x))
        (c₃ := 0) (z := t₀ - a x) fun F hF ↦ by
          have hr := hres0 x hx (fun _ ↦ 0) F contDiff_const (hF.of_le (by norm_num))
          rw [spaceDeriv2_sub_rankOneAnsatz hca hcA hcB hcA₁ hcB₁
            contDiff_const (hF.of_le (by norm_num))] at hr
          simp only [deriv_const', mul_zero, zero_mul, add_zero, zero_add] at hr ⊢
          linarith
      exact ⟨h1, neg_eq_zero.mp h2, neg_eq_zero.mp h3⟩
  · rintro ⟨hfwd, hbwd⟩ T X hT hX
    rw [isOneDimWaveSolutionOn_iff]
    refine ⟨?_, fun q hq ↦ ?_⟩
    · have h1 := contDiffOn_mul_shift (I := I) 1 hA ha (hT.of_le (by norm_num))
      have h2 := contDiffOn_mul_shift (I := I) (-1) hB ha (hX.of_le (by norm_num))
      have h3 := contDiffOn_mul_shift (I := I) 1 hA₁ ha (hT.deriv' (n := 2))
      have h4 := contDiffOn_mul_shift (I := I) (-1) hB₁ ha (hX.deriv' (n := 2))
      exact (((h1.add h2).add h3).add h4).congr fun _ _ ↦ by
        simp [Function.uncurry, sub_eq_add_neg]
    · rcases hq with ⟨_, hx⟩
      obtain ⟨hA'', hAA₁, hA₁'⟩ := isRankOneForwardSystemOn_iff.mp hfwd q.2 hx
      obtain ⟨hB'', hBB₁, hB₁'⟩ := isRankOneBackwardSystemOn_iff.mp hbwd q.2 hx
      have hres := spaceDeriv2_sub_rankOneAnsatz (t := q.1) (T := T) (X := X)
        (ha.contDiffAt (hU.mem_nhds hx)) (hA.contDiffAt (hU.mem_nhds hx))
        (hB.contDiffAt (hU.mem_nhds hx)) (hA₁.contDiffAt (hU.mem_nhds hx))
        (hB₁.contDiffAt (hU.mem_nhds hx)) hT hX
      rw [hA'', hAA₁, hA₁', hB'', hBB₁, hB₁'] at hres
      simp only [zero_mul, add_zero, sub_zero] at hres
      have hax := ha' q.2 hx; rw [sub_eq_zero.mp hres]; field_simp

/-- If $B = A$ and $B_1 = +A_1$ (introduction line 70) simultaneously satisfy `\label{T T1}` and
`\label{X X1}`, then necessarily $A_1''(x) = 0$ on $U$. -/
theorem deriv2_eq_zero_of_rankOne_same_sign {a A A₁ : ℝ → ℝ} {U : Set ℝ}
    (hfwd : IsRankOneForwardSystemOn a A A₁ U) (hbwd : IsRankOneBackwardSystemOn a A A₁ U) :
    ∀ x ∈ U, deriv (deriv A₁) x = 0 := fun x hx ↦ by
  linarith [(isRankOneForwardSystemOn_iff.mp hfwd x hx).2.1,
    (isRankOneBackwardSystemOn_iff.mp hbwd x hx).2.1]

private lemma hasDerivAt_const_rpow (k p : ℝ) {x : ℝ} (hx : (0 : ℝ) < x) :
    HasDerivAt (fun y : ℝ ↦ k * y ^ p) (k * p * x ^ (p - 1)) x := by
  have hp : HasDerivAt (fun y : ℝ ↦ y ^ p) (1 * p * x ^ (p - 1)) x :=
    (hasDerivAt_id x).rpow_const (Or.inl hx.ne')
  exact (hp.const_mul k).congr_deriv (by ring)

private lemma secondDeriv_const_rpow (k p : ℝ) {x : ℝ} (hx : (0 : ℝ) < x) :
    deriv (deriv (fun y : ℝ ↦ k * y ^ p)) x = k * p * (p - 1) * x ^ (p - 2) := by
  have heq : deriv (fun y : ℝ ↦ k * y ^ p) =ᶠ[nhds x] fun y ↦ (k * p) * y ^ (p - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using (hasDerivAt_const_rpow k p hy).deriv
  rw [((hasDerivAt_const_rpow (k * p) (p - 1) hx).congr_of_eventuallyEq heq).deriv,
    show p - 1 - 1 = p - 2 by ring]

/-- Witness refuting $B_1 = +A_1$ (line 70) on Euler's $u_{tt} = x^{4/3} u_{xx}$: with
$a(x) = 3 x^{1/3}$, $A = 1$, $A_1(x) = -3 x^{1/3}$ on $(0, \infty)$, `\label{T T1}` holds and
$B_1 = -A_1$ satisfies `\label{X X1}`, whereas $B_1 = +A_1$ fails since $A_1''(1) \neq 0$. -/
theorem not_isRankOneBackwardSystemOn_same_sign_euler43 :
    let a : ℝ → ℝ := fun x ↦ 3 * x ^ ((1 : ℝ) / 3)
    let A : ℝ → ℝ := fun _ ↦ 1
    let A₁ : ℝ → ℝ := fun x ↦ -3 * x ^ ((1 : ℝ) / 3)
    IsRankOneForwardSystemOn a A A₁ (Ioi 0) ∧
      IsRankOneBackwardSystemOn a A (-A₁) (Ioi 0) ∧
      ¬ IsRankOneBackwardSystemOn a A A₁ (Ioi 0) := by
  dsimp only
  have hpow : ∀ x > (0 : ℝ), x ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 3 - 2) =
      x ^ ((1 : ℝ) / 3 - 1) * x ^ ((1 : ℝ) / 3 - 1) := fun x hx ↦ by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num
  have hfwd : IsRankOneForwardSystemOn (fun x ↦ 3 * x ^ ((1 : ℝ) / 3)) (fun _ ↦ 1)
      (fun x ↦ -3 * x ^ ((1 : ℝ) / 3)) (Ioi 0) := by
    rw [isRankOneForwardSystemOn_iff]; intro x hx
    rw [(hasDerivAt_const_rpow 3 ((1 : ℝ) / 3) hx).deriv,
      secondDeriv_const_rpow 3 ((1 : ℝ) / 3) hx,
      (hasDerivAt_const_rpow (-3) ((1 : ℝ) / 3) hx).deriv,
      secondDeriv_const_rpow (-3) ((1 : ℝ) / 3) hx]
    simp only [deriv_const', mul_zero, zero_mul, add_zero]
    exact ⟨trivial, by ring, by linear_combination (2 : ℝ) * hpow x hx⟩
  refine ⟨hfwd, ?_, fun hbwd ↦ ?_⟩
  · rw [isRankOneBackwardSystemOn_iff]; intro x hx
    have hneg : -((fun x ↦ -3 * x ^ ((1 : ℝ) / 3)) : ℝ → ℝ) = fun x ↦ 3 * x ^ ((1 : ℝ) / 3) :=
      funext fun y ↦ by simp
    rw [hneg, (hasDerivAt_const_rpow 3 ((1 : ℝ) / 3) hx).deriv,
      secondDeriv_const_rpow 3 ((1 : ℝ) / 3) hx]
    simp only [deriv_const', mul_zero, zero_mul, add_zero]
    exact ⟨trivial, by ring, by linear_combination -(2 : ℝ) * hpow x hx⟩
  · have hz := deriv2_eq_zero_of_rankOne_same_sign hfwd hbwd 1 (by simp)
    rw [secondDeriv_const_rpow (-3) ((1 : ℝ) / 3) zero_lt_one, Real.one_rpow] at hz
    norm_num at hz

end RankOneSystem

/-! ### 3. Integration of the Rank-One ODE Systems -/

section RankOneIntegration

private lemma deriv2_eq_zero_iff_affine {U : Set ℝ} {f : ℝ → ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hf : ContDiffOn ℝ 2 f U) :
    (∀ x ∈ U, deriv (deriv f) x = 0) ↔ ∃ c₁ c₂ : ℝ, ∀ x ∈ U, f x = c₁ * x + c₂ := by
  constructor
  · intro hf''
    have hdf' := (hf.deriv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn (by norm_num)
    obtain ⟨c₁, hc₁⟩ := hU.exists_is_const_of_deriv_eq_zero hconv.isPreconnected hdf' hf''
    have hdf := hf.differentiableOn (by norm_num)
    have hdg : ∀ x ∈ U, deriv (fun y ↦ f y - c₁ * y) x = 0 := fun x hx ↦ by
      have hd : HasDerivAt (fun y ↦ f y - c₁ * y) (deriv f x - c₁) x :=
        ((hdf.differentiableAt (hU.mem_nhds hx)).hasDerivAt.sub
          (((hasDerivAt_id x).const_mul c₁).congr_deriv (by ring))).congr_of_eventuallyEq
          (Filter.EventuallyEq.of_eq rfl)
      rw [hd.deriv, hc₁ x hx, sub_self]
    obtain ⟨c₂, hc₂⟩ := hU.exists_is_const_of_deriv_eq_zero hconv.isPreconnected
      (hdf.sub (differentiableOn_id.const_mul c₁)) hdg
    exact ⟨c₁, c₂, fun x hx ↦ by
      have h : f x - c₁ * x = c₂ := hc₂ x hx
      linarith⟩
  · rintro ⟨c₁, c₂, hfc⟩ x hx
    have heq' : deriv f =ᶠ[nhds x] fun _ ↦ c₁ := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hd : HasDerivAt (fun z ↦ c₁ * z + c₂) c₁ y :=
        (((hasDerivAt_id y).const_mul c₁).add_const c₂).congr_deriv (by ring)
      exact (hd.congr_of_eventuallyEq (by
        filter_upwards [hU.mem_nhds hy] with z hz using hfc z hz)).deriv
    rw [heq'.deriv_eq, deriv_const]

private lemma deriv2_mul_add_at {a A A₁ : ℝ → ℝ} {x : ℝ}
    (ha : ContDiffAt ℝ 2 a x) (hA : ContDiffAt ℝ 2 A x) (hA₁ : ContDiffAt ℝ 2 A₁ x) :
    deriv (deriv (fun y ↦ a y * A y + A₁ y)) x =
      A x * deriv (deriv a) x + 2 * deriv A x * deriv a x +
        a x * deriv (deriv A) x + deriv (deriv A₁) x := by
  have hd1 : deriv (fun z ↦ a z * A z + A₁ z) =ᶠ[nhds x]
      fun y ↦ deriv a y * A y + a y * deriv A y + deriv A₁ y := by
    filter_upwards [ha.eventually (by simp), hA.eventually (by simp),
      hA₁.eventually (by simp)] with y hya hyA hyA₁
    exact (((diffAt2 hya).hasDerivAt.mul (diffAt2 hyA).hasDerivAt).add
      (diffAt2 hyA₁).hasDerivAt).deriv
  have ht := (((diffAt2_deriv ha).hasDerivAt.mul (diffAt2 hA).hasDerivAt).add
    ((diffAt2 ha).hasDerivAt.mul (diffAt2_deriv hA).hasDerivAt)).add
    (diffAt2_deriv hA₁).hasDerivAt
  rw [(ht.congr_of_eventuallyEq hd1).deriv]; ring

/-- Integration of the first two equations of `\label{T T1}` on open convex $U$:
$A'' = 0$ and $A a'' + 2 A' a' + A_1'' = 0$ iff $A(x) = c_1 x + c_2$ and
$A_1(x) = m x + m_1 - a(x) A(x)$. -/
theorem rankOneForward_first_two_iff {U : Set ℝ} {a A A₁ : ℝ → ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U)
    (ha : ContDiffOn ℝ 2 a U) (hA : ContDiffOn ℝ 2 A U) (hA₁ : ContDiffOn ℝ 2 A₁ U) :
    (∀ x ∈ U, deriv (deriv A) x = 0 ∧
        A x * deriv (deriv a) x + 2 * deriv A x * deriv a x + deriv (deriv A₁) x = 0) ↔
      ∃ c₁ c₂ m m₁ : ℝ, ∀ x ∈ U, A x = c₁ * x + c₂ ∧ A₁ x = m * x + m₁ - a x * A x := by
  have hsum_cd : ContDiffOn ℝ 2 (fun x ↦ a x * A x + A₁ x) U := (ha.mul hA).add hA₁
  constructor
  · intro h
    obtain ⟨c₁, c₂, hAc⟩ := (deriv2_eq_zero_iff_affine hU hconv hA).mp fun x hx ↦ (h x hx).1
    obtain ⟨m, m₁, hmc⟩ := (deriv2_eq_zero_iff_affine hU hconv hsum_cd).mp fun x hx ↦ by
      rw [deriv2_mul_add_at (ha.contDiffAt (hU.mem_nhds hx)) (hA.contDiffAt (hU.mem_nhds hx))
        (hA₁.contDiffAt (hU.mem_nhds hx)), (h x hx).1]; linarith [(h x hx).2]
    exact ⟨c₁, c₂, m, m₁, fun x hx ↦ ⟨hAc x hx, by linarith [hmc x hx]⟩⟩
  · rintro ⟨c₁, c₂, m, m₁, hform⟩
    have hA'' := (deriv2_eq_zero_iff_affine hU hconv hA).mpr ⟨c₁, c₂, fun x hx ↦ (hform x hx).1⟩
    have hsum'' := (deriv2_eq_zero_iff_affine hU hconv hsum_cd).mpr
      ⟨m, m₁, fun x hx ↦ by linarith [(hform x hx).2]⟩
    refine fun x hx ↦ ⟨hA'' x hx, ?_⟩
    have hs := deriv2_mul_add_at (ha.contDiffAt (hU.mem_nhds hx)) (hA.contDiffAt (hU.mem_nhds hx))
      (hA₁.contDiffAt (hU.mem_nhds hx))
    rw [hsum'' x hx, hA'' x hx] at hs; linarith

/-- Integration of the first two equations of `\label{X X1}` on open convex $U$:
$B'' = 0$ and $B a'' + 2 B' a' - B_1'' = 0$ iff $B(x) = b_1 x + b_2$ and
$B_1(x) = n x + n_1 + a(x) B(x)$. -/
theorem rankOneBackward_first_two_iff {U : Set ℝ} {a B B₁ : ℝ → ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U)
    (ha : ContDiffOn ℝ 2 a U) (hB : ContDiffOn ℝ 2 B U) (hB₁ : ContDiffOn ℝ 2 B₁ U) :
    (∀ x ∈ U, deriv (deriv B) x = 0 ∧
        B x * deriv (deriv a) x + 2 * deriv B x * deriv a x - deriv (deriv B₁) x = 0) ↔
      ∃ b₁ b₂ n n₁ : ℝ, ∀ x ∈ U, B x = b₁ * x + b₂ ∧ B₁ x = n * x + n₁ + a x * B x := by
  have hneg_d2 : ∀ x ∈ U, deriv (deriv (fun y ↦ -B₁ y)) x = -deriv (deriv B₁) x := fun x hx ↦ by
    have hc := hB₁.contDiffAt (hU.mem_nhds hx)
    have hd1 : deriv (fun y ↦ -B₁ y) =ᶠ[nhds x] fun y ↦ -deriv B₁ y := by
      filter_upwards [hc.eventually (by simp)] with y hy using (diffAt2 hy).hasDerivAt.neg.deriv
    exact (((diffAt2_deriv hc).hasDerivAt.neg).congr_of_eventuallyEq hd1).deriv
  have hlhs : (∀ x ∈ U, deriv (deriv B) x = 0 ∧
        B x * deriv (deriv a) x + 2 * deriv B x * deriv a x - deriv (deriv B₁) x = 0) ↔
      (∀ x ∈ U, deriv (deriv B) x = 0 ∧
        B x * deriv (deriv a) x + 2 * deriv B x * deriv a x +
          deriv (deriv (fun y ↦ -B₁ y)) x = 0) :=
    forall₂_congr fun x hx ↦ and_congr_right' (by rw [hneg_d2 x hx, sub_eq_add_neg])
  rw [hlhs, rankOneForward_first_two_iff hU hconv ha hB hB₁.neg]
  exact ⟨fun ⟨b₁, b₂, m, m₁, h⟩ ↦ ⟨b₁, b₂, -m, -m₁, fun x hx ↦
      ⟨(h x hx).1, by have h2 : -B₁ x = m * x + m₁ - a x * B x := (h x hx).2; linarith⟩⟩,
    fun ⟨b₁, b₂, n, n₁, h⟩ ↦ ⟨b₁, b₂, -n, -n₁, fun x hx ↦
      ⟨(h x hx).1, by change -B₁ x = -n * x + -n₁ - a x * B x; linarith [(h x hx).2]⟩⟩⟩

private lemma hasDerivAt_sq_mul_deriv {a P : ℝ → ℝ} {x : ℝ}
    (ha : ContDiffAt ℝ 2 a x) (hP : ContDiffAt ℝ 2 P x) :
    HasDerivAt (fun y ↦ P y ^ 2 * deriv a y)
      (P x * (P x * deriv (deriv a) x + 2 * deriv P x * deriv a x)) x := by
  have hdP2 : HasDerivAt (fun y ↦ P y ^ 2) (2 * P x * deriv P x) x := by
    have h := (diffAt2 hP).hasDerivAt.pow 2
    exact h.congr_deriv (by ring)
  exact (hdP2.mul (diffAt2_deriv ha).hasDerivAt).congr_deriv (by ring)

/-- Integration of $P a'' + 2 P' a' = 0$ (lines 205, 209, 219) on open convex $U$ where
$P(x) \neq 0$: equivalent to $a'(x) = r / P(x)^2$ for a constant $r \in \mathbb{R}$. -/
theorem third_ode_iff_deriv_eq_div_sq {U : Set ℝ} {a P : ℝ → ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U)
    (ha : ContDiffOn ℝ 2 a U) (hP : ContDiffOn ℝ 2 P U) (hP_ne : ∀ x ∈ U, P x ≠ 0) :
    (∀ x ∈ U, P x * deriv (deriv a) x + 2 * deriv P x * deriv a x = 0) ↔
      ∃ r : ℝ, ∀ x ∈ U, deriv a x = r / P x ^ 2 := by
  have hd : ∀ x ∈ U, HasDerivAt (fun y ↦ P y ^ 2 * deriv a y)
      (P x * (P x * deriv (deriv a) x + 2 * deriv P x * deriv a x)) x :=
    fun x hx ↦ hasDerivAt_sq_mul_deriv (ha.contDiffAt (hU.mem_nhds hx))
      (hP.contDiffAt (hU.mem_nhds hx))
  constructor
  · intro hode
    have hdz : ∀ x ∈ U, deriv (fun y ↦ P y ^ 2 * deriv a y) x = 0 := fun x hx ↦ by
      rw [(hd x hx).deriv, hode x hx, mul_zero]
    obtain ⟨r, hr⟩ := hU.exists_is_const_of_deriv_eq_zero hconv.isPreconnected
      (fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt) hdz
    exact ⟨r, fun x hx ↦ by
      have hrx : P x ^ 2 * deriv a x = r := hr x hx
      rw [eq_div_iff (pow_ne_zero 2 (hP_ne x hx))]; linarith⟩
  · rintro ⟨r, hr⟩ x hx
    have heq : (fun y ↦ P y ^ 2 * deriv a y) =ᶠ[nhds x] fun _ ↦ r := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hPy := hP_ne y hy; rw [hr y hy]; field_simp [hPy]
    have hdz : deriv (fun y ↦ P y ^ 2 * deriv a y) x = 0 := by rw [heq.deriv_eq, deriv_const]
    rw [(hd x hx).deriv] at hdz; exact (mul_eq_zero.mp hdz).resolve_left (hP_ne x hx)

private lemma rankOneSystem_of_firstOrderODE {U : Set ℝ} {a : ℝ → ℝ} {c₁ c₂ m m₁ r : ℝ}
    (hU : IsOpen U) (ha : ContDiffOn ℝ 2 a U)
    (hA₁_ne : ∀ x ∈ U, m * x + m₁ - (c₁ * x + c₂) * a x ≠ 0)
    (hode : ∀ x ∈ U, deriv a x = r / (m * x + m₁ - (c₁ * x + c₂) * a x) ^ 2) :
    let A : ℝ → ℝ := fun x ↦ c₁ * x + c₂
    let A₁ : ℝ → ℝ := fun x ↦ m * x + m₁ - (c₁ * x + c₂) * a x
    IsRankOneForwardSystemOn a A A₁ U ∧ IsRankOneBackwardSystemOn a A (fun x ↦ -A₁ x) U := by
  dsimp only
  set A : ℝ → ℝ := fun x ↦ c₁ * x + c₂
  set A₁ : ℝ → ℝ := fun x ↦ m * x + m₁ - (c₁ * x + c₂) * a x
  have hA : ContDiffOn ℝ 2 A U := by fun_prop
  have hA₁ : ContDiffOn ℝ 2 A₁ U :=
    ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).sub (hA.mul ha)
  have hA'' : ∀ x, deriv (deriv A) x = 0 := fun x ↦ by
    have hd : deriv A = fun _ ↦ c₁ := funext fun y ↦
      (((hasDerivAt_id' y).const_mul c₁).add_const c₂).congr_deriv (by ring) |>.deriv
    rw [hd, deriv_const]
  have hsum'' : ∀ x ∈ U, deriv (deriv (fun y ↦ a y * A y + A₁ y)) x = 0 := fun x _ ↦ by
    have heq : (fun y ↦ a y * A y + A₁ y) = fun y ↦ m * y + m₁ :=
      funext fun y ↦ by dsimp [A, A₁]; ring
    have hd : deriv (fun y ↦ m * y + m₁) = fun _ ↦ m := funext fun y ↦
      (((hasDerivAt_id' y).const_mul m).add_const m₁).congr_deriv (by ring) |>.deriv
    rw [heq, hd, deriv_const]
  have hf2 : ∀ x ∈ U, A x * deriv (deriv a) x + 2 * deriv A x * deriv a x +
      deriv (deriv A₁) x = 0 := fun x hx ↦ by
    have hs := deriv2_mul_add_at (ha.contDiffAt (hU.mem_nhds hx))
      (hA.contDiffAt (hU.mem_nhds hx)) (hA₁.contDiffAt (hU.mem_nhds hx))
    rw [hsum'' x hx, hA'' x] at hs; linarith
  have hf3 : ∀ x ∈ U, A₁ x * deriv (deriv a) x + 2 * deriv A₁ x * deriv a x = 0 := fun x hx ↦ by
    have hd := hasDerivAt_sq_mul_deriv (ha.contDiffAt (hU.mem_nhds hx))
      (hA₁.contDiffAt (hU.mem_nhds hx))
    have heq : (fun y ↦ A₁ y ^ 2 * deriv a y) =ᶠ[nhds x] fun _ ↦ r := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hne : A₁ y ≠ 0 := hA₁_ne y hy
      have hode_y : deriv a y = r / A₁ y ^ 2 := hode y hy
      rw [hode_y, mul_div_cancel₀ _ (pow_ne_zero 2 hne)]
    have hdz : deriv (fun y ↦ A₁ y ^ 2 * deriv a y) x = 0 := by rw [heq.deriv_eq, deriv_const]
    rw [hd.deriv] at hdz; exact (mul_eq_zero.mp hdz).resolve_left (hA₁_ne x hx)
  refine ⟨isRankOneForwardSystemOn_iff.mpr fun x hx ↦ ⟨hA'' x, hf2 x hx, hf3 x hx⟩,
    isRankOneBackwardSystemOn_iff.mpr fun x hx ↦ ?_⟩
  have hcA₁ := hA₁.contDiffAt (hU.mem_nhds hx)
  have hd1 : deriv (fun y ↦ -A₁ y) =ᶠ[nhds x] fun y ↦ -deriv A₁ y := by
    filter_upwards [hcA₁.eventually (by simp)] with y hy using (diffAt2 hy).hasDerivAt.neg.deriv
  have hd1x : deriv (fun y ↦ -A₁ y) x = -deriv A₁ x := (diffAt2 hcA₁).hasDerivAt.neg.deriv
  have hd2x : deriv (deriv (fun y ↦ -A₁ y)) x = -deriv (deriv A₁) x :=
    (((diffAt2_deriv hcA₁).hasDerivAt.neg).congr_of_eventuallyEq hd1).deriv
  rw [hd1x, hd2x]; exact ⟨hA'' x, by linarith [hf2 x hx], by linarith [hf3 x hx]⟩

/-- Symmetric specialization $B = A$, $B_1 = -A_1$ (`\label{a'=}`, lines 220–226): on open convex
$U$ where $A_1 \neq 0$, both rank-1 ODE systems hold iff $A(x) = c_1 x + c_2$,
$A_1(x) = m x + m_1 - (c_1 x + c_2) a(x)$, and
$a'(x) = r / (m x + m_1 - (c_1 x + c_2) a(x))^2$. -/
theorem rankOneSymmetric_iff_firstOrderODE {U : Set ℝ} {a A A₁ : ℝ → ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U)
    (ha : ContDiffOn ℝ 2 a U) (hA : ContDiffOn ℝ 2 A U) (hA₁ : ContDiffOn ℝ 2 A₁ U)
    (hA₁_ne : ∀ x ∈ U, A₁ x ≠ 0) :
    (IsRankOneForwardSystemOn a A A₁ U ∧ IsRankOneBackwardSystemOn a A (-A₁) U) ↔
      ∃ c₁ c₂ m m₁ r : ℝ, ∀ x ∈ U,
        A x = c₁ * x + c₂ ∧
        A₁ x = m * x + m₁ - (c₁ * x + c₂) * a x ∧
        deriv a x = r / (m * x + m₁ - (c₁ * x + c₂) * a x) ^ 2 := by
  constructor
  · rintro ⟨hfwd, _⟩
    obtain ⟨c₁, c₂, m, m₁, hform⟩ := (rankOneForward_first_two_iff hU hconv ha hA hA₁).mp
      fun x hx ↦ ⟨(isRankOneForwardSystemOn_iff.mp hfwd x hx).1,
        (isRankOneForwardSystemOn_iff.mp hfwd x hx).2.1⟩
    obtain ⟨r, hr⟩ := (third_ode_iff_deriv_eq_div_sq hU hconv ha hA₁ hA₁_ne).mp
      fun x hx ↦ (isRankOneForwardSystemOn_iff.mp hfwd x hx).2.2
    refine ⟨c₁, c₂, m, m₁, r, fun x hx ↦ ?_⟩
    obtain ⟨hAx, hA₁x⟩ := hform x hx
    have hA₁x' : A₁ x = m * x + m₁ - (c₁ * x + c₂) * a x := by rw [hA₁x, hAx]; ring
    exact ⟨hAx, hA₁x', by rw [hr x hx, hA₁x']⟩
  · rintro ⟨c₁, c₂, m, m₁, r, h⟩
    have hf12 := (rankOneForward_first_two_iff hU hconv ha hA hA₁).mpr ⟨c₁, c₂, m, m₁, fun x hx ↦
      ⟨(h x hx).1, by rw [(h x hx).2.1, (h x hx).1]; ring⟩⟩
    have hf3 := (third_ode_iff_deriv_eq_div_sq hU hconv ha hA₁ hA₁_ne).mpr ⟨r, fun x hx ↦ by
      rw [(h x hx).2.2, ← (h x hx).2.1]⟩
    refine ⟨isRankOneForwardSystemOn_iff.mpr fun x hx ↦ ⟨(hf12 x hx).1, (hf12 x hx).2, hf3 x hx⟩,
      isRankOneBackwardSystemOn_iff.mpr fun x hx ↦ ?_⟩
    have hcA₁ := hA₁.contDiffAt (hU.mem_nhds hx)
    have hd1 : deriv (-A₁) =ᶠ[nhds x] fun y ↦ -deriv A₁ y := by
      filter_upwards [hcA₁.eventually (by simp)] with y hy using (diffAt2 hy).hasDerivAt.neg.deriv
    have hd1x : deriv (-A₁) x = -deriv A₁ x := (diffAt2 hcA₁).hasDerivAt.neg.deriv
    have hd2x : deriv (deriv (-A₁)) x = -deriv (deriv A₁) x :=
      (((diffAt2_deriv hcA₁).hasDerivAt.neg).congr_of_eventuallyEq hd1).deriv
    simp only [Pi.neg_apply, hd1x, hd2x]
    exact ⟨(hf12 x hx).1, by linarith [(hf12 x hx).2], by linarith [hf3 x hx]⟩

end RankOneIntegration

/-! ### 4. Explicit $m = m_1 = 0$ Solutions and Generalized Euler Equations -/

section GeneralizedEuler

private lemma hasDerivAt_linearRatio_cbrt (k p₁ p₂ q₁ q₂ x : ℝ)
    (hq : q₁ * x + q₂ ≠ 0) (hrat : 0 < (p₁ * x + p₂) / (q₁ * x + q₂)) :
    HasDerivAt (fun y ↦ k * ((p₁ * y + p₂) / (q₁ * y + q₂)) ^ ((1 : ℝ) / 3))
      (k * (p₁ * q₂ - p₂ * q₁) / (3 * (q₁ * x + q₂) ^ 2) *
        ((p₁ * x + p₂) / (q₁ * x + q₂)) ^ (-(2 : ℝ) / 3)) x := by
  have hp : HasDerivAt (fun y ↦ p₁ * y + p₂) p₁ x :=
    (((hasDerivAt_id' x).const_mul p₁).add_const p₂).congr_deriv (by ring)
  have hq' : HasDerivAt (fun y ↦ q₁ * y + q₂) q₁ x :=
    (((hasDerivAt_id' x).const_mul q₁).add_const q₂).congr_deriv (by ring)
  have hdiv : HasDerivAt (fun y ↦ ((p₁ * y + p₂) / (q₁ * y + q₂)) ^ ((1 : ℝ) / 3))
      ((p₁ * (q₁ * x + q₂) - (p₁ * x + p₂) * q₁) / (q₁ * x + q₂) ^ 2 * ((1 : ℝ) / 3) *
        ((p₁ * x + p₂) / (q₁ * x + q₂)) ^ ((1 : ℝ) / 3 - 1)) x :=
    (hp.div hq' hq).rpow_const (p := (1 : ℝ) / 3) (Or.inl hrat.ne')
  refine (hdiv.const_mul k).congr_deriv ?_
  rw [show (1 : ℝ) / 3 - 1 = -(2 : ℝ) / 3 by ring]; field_simp; ring

private lemma contDiffAt_linearRatio_cbrt {n : WithTop ℕ∞} (k p₁ p₂ q₁ q₂ x : ℝ)
    (hq : q₁ * x + q₂ ≠ 0) (hrat : (p₁ * x + p₂) / (q₁ * x + q₂) ≠ 0) :
    ContDiffAt ℝ n (fun y ↦ k * ((p₁ * y + p₂) / (q₁ * y + q₂)) ^ ((1 : ℝ) / 3)) x := by
  have hp : ContDiffAt ℝ n (fun y : ℝ ↦ p₁ * y + p₂) x := by fun_prop
  have hqc : ContDiffAt ℝ n (fun y : ℝ ↦ q₁ * y + q₂) x := by fun_prop
  have hdiv : ContDiffAt ℝ n (fun y : ℝ ↦ (p₁ * y + p₂) / (q₁ * y + q₂)) x := hp.div hqc hq
  exact contDiffAt_const.mul
    (ContDiffAt.comp (g := fun z : ℝ ↦ z ^ ((1 : ℝ) / 3)) x
      (Real.contDiffAt_rpow_const_of_ne hrat) hdiv)

/-- Characteristic coordinate $a(x) = ((b c_1 (c_1 x + c_2) - 3 r) / (c_1 (c_1 x + c_2)))^{1/3}$
for the $m = m_1 = 0$ solution of `\label{a'=}` (line 229). -/
noncomputable def rankOneMZeroCoord (b c₁ c₂ r x : ℝ) : ℝ :=
  ((b * c₁ * (c₁ * x + c₂) - 3 * r) / (c₁ * (c₁ * x + c₂))) ^ ((1 : ℝ) / 3)

lemma rankOneMZeroCoord_def (b c₁ c₂ r : ℝ) :
    rankOneMZeroCoord b c₁ c₂ r = fun x ↦
      ((b * c₁ * (c₁ * x + c₂) - 3 * r) / (c₁ * (c₁ * x + c₂))) ^ ((1 : ℝ) / 3) := by rfl

@[simp]
theorem rankOneMZeroCoord_apply (b c₁ c₂ r x : ℝ) :
    rankOneMZeroCoord b c₁ c₂ r x =
      ((b * c₁ * (c₁ * x + c₂) - 3 * r) / (c₁ * (c₁ * x + c₂))) ^ ((1 : ℝ) / 3) := by rfl

/-- Repaired squared wave speed $K^2(x) = ((b c_1 A - 3 r) / (c_1 A))^{4/3} A^4 / r^2$ for the
$m = m_1 = 0$ rank-1 wave family (repairing line 232). -/
noncomputable def rankOneMZeroSpeedSq (b c₁ c₂ r x : ℝ) : ℝ :=
  ((b * c₁ * (c₁ * x + c₂) - 3 * r) / (c₁ * (c₁ * x + c₂))) ^ ((4 : ℝ) / 3) *
    (c₁ * x + c₂) ^ 4 / r ^ 2

lemma rankOneMZeroSpeedSq_def (b c₁ c₂ r : ℝ) :
    rankOneMZeroSpeedSq b c₁ c₂ r = fun x ↦
      ((b * c₁ * (c₁ * x + c₂) - 3 * r) / (c₁ * (c₁ * x + c₂))) ^ ((4 : ℝ) / 3) *
        (c₁ * x + c₂) ^ 4 / r ^ 2 := by rfl

@[simp]
theorem rankOneMZeroSpeedSq_apply (b c₁ c₂ r x : ℝ) :
    rankOneMZeroSpeedSq b c₁ c₂ r x =
      ((b * c₁ * (c₁ * x + c₂) - 3 * r) / (c₁ * (c₁ * x + c₂))) ^ ((4 : ℝ) / 3) *
        (c₁ * x + c₂) ^ 4 / r ^ 2 := by rfl

/-- Printed squared wave speed $K_{\mathrm{print}}^2(x) = ((b c_1 A - 3 r) / (c_1 A))^{4/3}
A^{8/3} / r^2$ from Section 3, line 232. -/
noncomputable def line232PrintedSpeedSq (b c₁ c₂ r x : ℝ) : ℝ :=
  ((b * c₁ * (c₁ * x + c₂) - 3 * r) / (c₁ * (c₁ * x + c₂))) ^ ((4 : ℝ) / 3) *
    (c₁ * x + c₂) ^ ((8 : ℝ) / 3) / r ^ 2

lemma line232PrintedSpeedSq_def (b c₁ c₂ r : ℝ) :
    line232PrintedSpeedSq b c₁ c₂ r = fun x ↦
      ((b * c₁ * (c₁ * x + c₂) - 3 * r) / (c₁ * (c₁ * x + c₂))) ^ ((4 : ℝ) / 3) *
        (c₁ * x + c₂) ^ ((8 : ℝ) / 3) / r ^ 2 := by rfl

@[simp]
theorem line232PrintedSpeedSq_apply (b c₁ c₂ r x : ℝ) :
    line232PrintedSpeedSq b c₁ c₂ r x =
      ((b * c₁ * (c₁ * x + c₂) - 3 * r) / (c₁ * (c₁ * x + c₂))) ^ ((4 : ℝ) / 3) *
        (c₁ * x + c₂) ^ ((8 : ℝ) / 3) / r ^ 2 := by rfl

/-- Integration of `\label{a'=}` for $m = m_1 = 0$ (line 229): with $c_1 \neq 0$ and
$A(x) = c_1 x + c_2 \neq 0$, `rankOneMZeroCoord b c₁ c₂ r` satisfies
$a'(x) = r / (-(c_1 x + c_2) a(x))^2$. -/
theorem deriv_rankOne_m_zero {b c₁ c₂ r x : ℝ} (hc₁ : c₁ ≠ 0) (hA : c₁ * x + c₂ ≠ 0)
    (hu : 0 < (b * c₁ * (c₁ * x + c₂) - 3 * r) / (c₁ * (c₁ * x + c₂))) :
    let a := rankOneMZeroCoord b c₁ c₂ r
    deriv a x = r / (-(c₁ * x + c₂) * a x) ^ 2 := by
  dsimp only
  set u := (b * c₁ * (c₁ * x + c₂) - 3 * r) / (c₁ * (c₁ * x + c₂))
  have hden : c₁ ^ 2 * x + c₁ * c₂ ≠ 0 := by
    rw [show c₁ ^ 2 * x + c₁ * c₂ = c₁ * (c₁ * x + c₂) by ring]; exact mul_ne_zero hc₁ hA
  have hd := hasDerivAt_linearRatio_cbrt 1 (b * c₁ ^ 2) (b * c₁ * c₂ - 3 * r) (c₁ ^ 2) (c₁ * c₂)
    x hden (by convert hu using 1; ring)
  have heq : rankOneMZeroCoord b c₁ c₂ r =
      fun y ↦ 1 * ((b * c₁ ^ 2 * y + (b * c₁ * c₂ - 3 * r)) / (c₁ ^ 2 * y + c₁ * c₂)) ^
        ((1 : ℝ) / 3) := funext fun y ↦ by rw [rankOneMZeroCoord_apply, one_mul]; congr 1; ring
  have hderiv : deriv (rankOneMZeroCoord b c₁ c₂ r) x =
      1 * (b * c₁ ^ 2 * (c₁ * c₂) - (b * c₁ * c₂ - 3 * r) * c₁ ^ 2) /
        (3 * (c₁ ^ 2 * x + c₁ * c₂) ^ 2) *
        ((b * c₁ ^ 2 * x + (b * c₁ * c₂ - 3 * r)) / (c₁ ^ 2 * x + c₁ * c₂)) ^ (-(2 : ℝ) / 3) := by
    rw [heq, hd.deriv]
  rw [hderiv, rankOneMZeroCoord_apply]
  have hu_eq : (b * c₁ ^ 2 * x + (b * c₁ * c₂ - 3 * r)) / (c₁ ^ 2 * x + c₁ * c₂) = u := by
    dsimp [u]; ring
  rw [hu_eq, show c₁ ^ 2 * x + c₁ * c₂ = c₁ * (c₁ * x + c₂) by ring]
  have hpow : u ^ (-(2 : ℝ) / 3) * (u ^ ((1 : ℝ) / 3)) ^ 2 = 1 := by
    rw [← Real.rpow_natCast (u ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul hu.le, ← Real.rpow_add hu]
    norm_num
  have hne : u ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
  have hnum : 1 * (b * c₁ ^ 2 * (c₁ * c₂) - (b * c₁ * c₂ - 3 * r) * c₁ ^ 2) /
      (3 * (c₁ * (c₁ * x + c₂)) ^ 2) = r / (c₁ * x + c₂) ^ 2 := by
    field_simp [hc₁, hA]; ring
  rw [hnum, neg_mul, neg_sq, mul_pow,
    eq_div_iff (mul_ne_zero (pow_ne_zero 2 hA) (pow_ne_zero 2 hne))]
  calc r / (c₁ * x + c₂) ^ 2 * u ^ (-(2 : ℝ) / 3) * ((c₁ * x + c₂) ^ 2 * (u ^ ((1 : ℝ) / 3)) ^ 2)
      = (r / (c₁ * x + c₂) ^ 2 * (c₁ * x + c₂) ^ 2) *
          (u ^ (-(2 : ℝ) / 3) * (u ^ ((1 : ℝ) / 3)) ^ 2) := by ring
    _ = r * 1 := by rw [div_mul_cancel₀ _ (pow_ne_zero 2 hA), hpow]
    _ = r := mul_one r

/-- Repaired squared wave speed identity $1 / (a'(x))^2 = K^2(x)$ for $m = m_1 = 0$ (repairing
line 232). -/
theorem inv_deriv_sq_rankOne_m_zero {b c₁ c₂ r x : ℝ} (hc₁ : c₁ ≠ 0) (hr : r ≠ 0)
    (hA : c₁ * x + c₂ ≠ 0)
    (hu : 0 < (b * c₁ * (c₁ * x + c₂) - 3 * r) / (c₁ * (c₁ * x + c₂))) :
    1 / deriv (rankOneMZeroCoord b c₁ c₂ r) x ^ 2 = rankOneMZeroSpeedSq b c₁ c₂ r x := by
  have hd := deriv_rankOne_m_zero hc₁ hA hu
  dsimp only at hd
  set u := (b * c₁ * (c₁ * x + c₂) - 3 * r) / (c₁ * (c₁ * x + c₂))
  have hu_ne : u ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
  have hpow4 : (u ^ ((1 : ℝ) / 3)) ^ 4 = u ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast (u ^ ((1 : ℝ) / 3)) 4, ← Real.rpow_mul hu.le]; norm_num
  rw [hd, rankOneMZeroCoord_apply, rankOneMZeroSpeedSq_apply]
  change 1 / (r / (-(c₁ * x + c₂) * u ^ ((1 : ℝ) / 3)) ^ 2) ^ 2 =
    u ^ ((4 : ℝ) / 3) * (c₁ * x + c₂) ^ 4 / r ^ 2
  rw [← hpow4]
  field_simp [hr, hA, hu_ne]

private lemma symmetricRankOne_m_zero_waveSolutionOn {I U : Set ℝ} {a cSq : ℝ → ℝ} {c₁ c₂ r : ℝ}
    (hU : IsOpen U) (hr : r ≠ 0) (ha_cd : ContDiffOn ℝ 2 a U)
    (hAa_ne : ∀ x ∈ U, (c₁ * x + c₂) * a x ≠ 0)
    (hode : ∀ x ∈ U, deriv a x = r / (-(c₁ * x + c₂) * a x) ^ 2)
    (hcSq : ∀ x ∈ U, 1 / deriv a x ^ 2 = cSq x)
    (T X : ℝ → ℝ) (hT : ContDiff ℝ 3 T) (hX : ContDiff ℝ 3 X) :
    let A : ℝ → ℝ := fun x ↦ c₁ * x + c₂
    let A₁ : ℝ → ℝ := fun x ↦ -a x * A x
    IsOneDimWaveSolutionOn cSq (rankOneAnsatz a A A A₁ (fun x ↦ -A₁ x) T X) (I ×ˢ U) := by
  dsimp only
  rcases I.eq_empty_or_nonempty with rfl | hInonempty
  · rw [empty_prod, isOneDimWaveSolutionOn_iff]
    exact ⟨contDiffOn_empty, fun _ hq ↦ False.elim hq⟩
  set A : ℝ → ℝ := fun x ↦ c₁ * x + c₂
  set A₁ : ℝ → ℝ := fun x ↦ 0 * x + 0 - (c₁ * x + c₂) * a x
  have hA_cd : ContDiffOn ℝ 2 A U := by fun_prop
  have hA₁_cd : ContDiffOn ℝ 2 A₁ U :=
    ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).sub (hA_cd.mul ha_cd)
  have hA₁_ne : ∀ x ∈ U, 0 * x + 0 - (c₁ * x + c₂) * a x ≠ 0 := fun x hx ↦ by
    simpa only [zero_mul, add_zero, zero_sub, neg_ne_zero] using hAa_ne x hx
  have hode0 : ∀ x ∈ U, deriv a x = r / (0 * x + 0 - (c₁ * x + c₂) * a x) ^ 2 := fun x hx ↦ by
    rw [hode x hx]; congr 2; ring
  have ha'_ne : ∀ x ∈ U, deriv a x ≠ 0 := fun x hx ↦ by
    rw [hode0 x hx]; exact div_ne_zero hr (pow_ne_zero 2 (hA₁_ne x hx))
  obtain ⟨hfwd, hbwd⟩ := rankOneSystem_of_firstOrderODE hU ha_cd hA₁_ne hode0
  have hsol := (rankOneAnsatz_isOneDimWaveSolutionOn_iff hInonempty hU ha_cd hA_cd hA_cd
    hA₁_cd hA₁_cd.neg ha'_ne).mpr ⟨hfwd, hbwd⟩ T X hT hX
  have heq : rankOneAnsatz a A A (fun x ↦ -a x * (c₁ * x + c₂))
      (fun x ↦ -(-a x * (c₁ * x + c₂))) T X = rankOneAnsatz a A A A₁ (fun x ↦ -A₁ x) T X := by
    ext t x; simp only [rankOneAnsatz_apply, A₁, A]; ring
  rw [heq]; rw [isOneDimWaveSolutionOn_iff] at hsol ⊢
  exact ⟨hsol.1, fun q hq ↦ by rw [← hcSq q.2 hq.2]; exact hsol.2 q hq⟩

/-- General rank-1 wave solution for the $m = m_1 = 0$ family (lines 228–234): on any open $U$
where $c_1 x + c_2 \neq 0$ and $(b c_1 A - 3 r) / (c_1 A) > 0$, the ansatz `\label{U=}` with
$A(x) = c_1 x + c_2$, $B = A$, $A_1 = -a A$, $B_1 = -A_1$ solves
$u_{tt} = K^2(x) u_{xx}$ (`rankOneMZeroSpeedSq`) for all $C^3$ profiles $T, X$. -/
theorem rankOneMZero_isOneDimWaveSolutionOn {I U : Set ℝ} {b c₁ c₂ r : ℝ}
    (hU : IsOpen U) (hc₁ : c₁ ≠ 0) (hr : r ≠ 0)
    (hA_ne : ∀ x ∈ U, c₁ * x + c₂ ≠ 0)
    (hu_pos : ∀ x ∈ U, 0 < (b * c₁ * (c₁ * x + c₂) - 3 * r) / (c₁ * (c₁ * x + c₂)))
    (T X : ℝ → ℝ) (hT : ContDiff ℝ 3 T) (hX : ContDiff ℝ 3 X) :
    let a := rankOneMZeroCoord b c₁ c₂ r
    let A : ℝ → ℝ := fun x ↦ c₁ * x + c₂
    let A₁ : ℝ → ℝ := fun x ↦ -a x * A x
    IsOneDimWaveSolutionOn (rankOneMZeroSpeedSq b c₁ c₂ r)
      (rankOneAnsatz a A A A₁ (fun x ↦ -A₁ x) T X) (I ×ˢ U) := by
  have ha_cd : ContDiffOn ℝ 2 (rankOneMZeroCoord b c₁ c₂ r) U := fun x hx ↦ by
    have heq : rankOneMZeroCoord b c₁ c₂ r = fun y ↦ 1 *
        ((b * c₁ ^ 2 * y + (b * c₁ * c₂ - 3 * r)) / (c₁ ^ 2 * y + c₁ * c₂)) ^ ((1 : ℝ) / 3) :=
      funext fun y ↦ by rw [rankOneMZeroCoord_apply, one_mul]; congr 1; ring
    have hden : c₁ ^ 2 * x + c₁ * c₂ ≠ 0 := by
      rw [show c₁ ^ 2 * x + c₁ * c₂ = c₁ * (c₁ * x + c₂) by ring]
      exact mul_ne_zero hc₁ (hA_ne x hx)
    have hrat : (b * c₁ ^ 2 * x + (b * c₁ * c₂ - 3 * r)) / (c₁ ^ 2 * x + c₁ * c₂) ≠ 0 := by
      rw [show (b * c₁ ^ 2 * x + (b * c₁ * c₂ - 3 * r)) / (c₁ ^ 2 * x + c₁ * c₂) =
        (b * c₁ * (c₁ * x + c₂) - 3 * r) / (c₁ * (c₁ * x + c₂)) by ring]
      exact (hu_pos x hx).ne'
    rw [heq]
    exact (contDiffAt_linearRatio_cbrt 1 (b * c₁ ^ 2) (b * c₁ * c₂ - 3 * r) (c₁ ^ 2) (c₁ * c₂)
      x hden hrat).contDiffWithinAt
  exact symmetricRankOne_m_zero_waveSolutionOn hU hr ha_cd
    (fun x hx ↦ mul_ne_zero (hA_ne x hx) (Real.rpow_pos_of_pos (hu_pos x hx) _).ne')
    (fun x hx ↦ deriv_rankOne_m_zero hc₁ (hA_ne x hx) (hu_pos x hx))
    (fun x hx ↦ inv_deriv_sq_rankOne_m_zero hc₁ hr (hA_ne x hx) (hu_pos x hx)) T X hT hX

/-- Counterexample to the printed exponent $A^{8/3}$ on line 232: at $b = 1, c_1 = 1, c_2 = 0,
r = 1, x = 4$ (where $A = 4 > 0$ and $(b c_1 A - 3 r) / (c_1 A) = 1/4 > 0$),
`line232PrintedSpeedSq 1 1 0 1 4 ≠ 1 / deriv (rankOneMZeroCoord 1 1 0 1) 4 ^ 2`. -/
theorem line232PrintedSpeedSq_ne_inv_deriv_sq :
    line232PrintedSpeedSq 1 1 0 1 4 ≠ 1 / deriv (rankOneMZeroCoord 1 1 0 1) 4 ^ 2 := by
  have hu : (0 : ℝ) < (1 * 1 * (1 * 4 + 0) - 3 * 1) / (1 * (1 * 4 + 0)) := by norm_num
  rw [inv_deriv_sq_rankOne_m_zero one_ne_zero one_ne_zero (by norm_num) hu,
    line232PrintedSpeedSq_apply, rankOneMZeroSpeedSq_apply]
  intro heq
  have hpos : (0 : ℝ) < ((1 * 1 * 4 - 3 * 1) / (1 * 4)) ^ ((4 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (by norm_num) _
  rw [show (1 : ℝ) * 4 + 0 = 4 by norm_num, one_pow, div_one, div_one] at heq
  have hpow_eq : (4 : ℝ) ^ ((8 : ℝ) / 3) = (4 : ℝ) ^ (4 : ℕ) := mul_left_cancel₀ hpos.ne' heq
  rw [← Real.rpow_natCast (4 : ℝ) 4] at hpow_eq
  linarith [Real.rpow_lt_rpow_of_exponent_lt (x := (4 : ℝ)) (y := (8 : ℝ) / 3)
    (z := ((4 : ℕ) : ℝ)) (by norm_num) (by norm_num)]

/-- PDE-level counterexample to line 232: for $b = 1, c_1 = 1, c_2 = 0, r = 1$ on
$\mathbb{R} \times (3, \infty)$ with profile $T(z) = z^2 / 2$, $X = 0$, the rank-1 ansatz fails
to solve $u_{tt} = K_{\mathrm{print}}^2(x) u_{xx}$. -/
theorem not_isOneDimWaveSolutionOn_line232Printed :
    let a := rankOneMZeroCoord 1 1 0 1
    let A : ℝ → ℝ := fun x ↦ 1 * x + 0
    let A₁ : ℝ → ℝ := fun x ↦ -a x * A x
    let T : ℝ → ℝ := fun z ↦ z ^ 2 / 2
    ¬ IsOneDimWaveSolutionOn (line232PrintedSpeedSq 1 1 0 1)
        (rankOneAnsatz a A A A₁ (fun x ↦ -A₁ x) T (fun _ ↦ 0)) (univ ×ˢ Ioi 3) := by
  dsimp only
  set a := rankOneMZeroCoord 1 1 0 1; set A : ℝ → ℝ := fun x ↦ 1 * x + 0
  set A₁ : ℝ → ℝ := fun x ↦ -a x * A x; set T : ℝ → ℝ := fun z ↦ z ^ 2 / 2
  set u := rankOneAnsatz a A A A₁ (fun x ↦ -A₁ x) T (fun _ ↦ 0)
  intro hprint
  have hT : ContDiff ℝ 3 T := by fun_prop
  have hu_pos : ∀ x ∈ Ioi (3 : ℝ),
      0 < (1 * 1 * (1 * x + 0) - 3 * 1) / (1 * (1 * x + 0)) := fun x (hx : 3 < x) ↦
    div_pos (by linarith) (by linarith)
  have htrue := rankOneMZero_isOneDimWaveSolutionOn (I := univ) isOpen_Ioi one_ne_zero one_ne_zero
    (fun x (hx : 3 < x) ↦ by linarith) hu_pos T (fun _ ↦ 0) hT contDiff_const
  dsimp only at htrue
  have hq : ((0 : ℝ), (4 : ℝ)) ∈ (univ : Set ℝ) ×ˢ Ioi (3 : ℝ) := ⟨trivial, by norm_num⟩
  have eq1 : timeDeriv2 u 0 4 = line232PrintedSpeedSq 1 1 0 1 4 * spaceDeriv2 u 0 4 :=
    (isOneDimWaveSolutionOn_iff.mp hprint).2 (0, 4) hq
  have eq2 : timeDeriv2 u 0 4 = rankOneMZeroSpeedSq 1 1 0 1 4 * spaceDeriv2 u 0 4 :=
    (isOneDimWaveSolutionOn_iff.mp htrue).2 (0, 4) hq
  have hdT : deriv T = fun z ↦ z := funext fun z ↦
    ((((hasDerivAt_id' z).pow 2).div_const 2).congr_deriv (by ring)).deriv
  have hut : (fun τ ↦ u τ 4) = fun τ ↦ 2 * τ ^ 2 - 2 * a 4 ^ 2 := funext fun τ ↦ by
    simp only [u, rankOneAnsatz_apply, A, A₁, T, hdT, deriv_const']; ring
  have hutt_val : timeDeriv2 u 0 4 = 4 := by
    rw [timeDeriv2_apply]
    have hd1 : (fun s ↦ deriv (fun τ ↦ u τ 4) s) = fun s ↦ 4 * s := funext fun s ↦ by
      rw [hut]
      exact (((((hasDerivAt_id' s).pow 2).const_mul 2).sub_const
        (2 * a 4 ^ 2)).congr_deriv (by ring)).deriv
    rw [hd1]; exact (((hasDerivAt_id' 0).const_mul 4).congr_deriv (by ring)).deriv
  have huxx_ne : spaceDeriv2 u 0 4 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, hutt_val] at eq2; norm_num at eq2
  have hspd_eq : line232PrintedSpeedSq 1 1 0 1 4 = rankOneMZeroSpeedSq 1 1 0 1 4 :=
    mul_right_cancel₀ huxx_ne (eq1.symm.trans eq2)
  rw [← inv_deriv_sq_rankOne_m_zero one_ne_zero one_ne_zero (by norm_num)
    (hu_pos 4 (by norm_num))] at hspd_eq
  exact line232PrintedSpeedSq_ne_inv_deriv_sq hspd_eq

/-- Printed characteristic coordinate $a_{\mathrm{print}}(x) = \frac{3}{c_1 s_2 - c_2 s_1}
\left(\frac{c_1 x + c_2}{s_1 x + s_2}\right)^{1/3}$ from `\label{B=A}` (line 237). -/
noncomputable def line237PrintedCoord (c₁ c₂ s₁ s₂ x : ℝ) : ℝ :=
  (3 / (c₁ * s₂ - c₂ * s₁)) * ((c₁ * x + c₂) / (s₁ * x + s₂)) ^ ((1 : ℝ) / 3)

lemma line237PrintedCoord_def (c₁ c₂ s₁ s₂ : ℝ) :
    line237PrintedCoord c₁ c₂ s₁ s₂ = fun x ↦
      (3 / (c₁ * s₂ - c₂ * s₁)) * ((c₁ * x + c₂) / (s₁ * x + s₂)) ^ ((1 : ℝ) / 3) := by rfl

@[simp]
theorem line237PrintedCoord_apply (c₁ c₂ s₁ s₂ x : ℝ) :
    line237PrintedCoord c₁ c₂ s₁ s₂ x =
      (3 / (c₁ * s₂ - c₂ * s₁)) * ((c₁ * x + c₂) / (s₁ * x + s₂)) ^ ((1 : ℝ) / 3) := by rfl

/-- Repaired characteristic coordinate $a(x) = \frac{3}{c_1 s_2 - c_2 s_1}
\left(\frac{s_1 x + s_2}{c_1 x + c_2}\right)^{1/3}$ for the generalized Euler equation
`\label{GenEuler}` (repairing `\label{B=A}`, line 237). -/
noncomputable def genEulerCoord (s₁ s₂ c₁ c₂ x : ℝ) : ℝ :=
  (3 / (c₁ * s₂ - c₂ * s₁)) * ((s₁ * x + s₂) / (c₁ * x + c₂)) ^ ((1 : ℝ) / 3)

lemma genEulerCoord_def (s₁ s₂ c₁ c₂ : ℝ) :
    genEulerCoord s₁ s₂ c₁ c₂ = fun x ↦
      (3 / (c₁ * s₂ - c₂ * s₁)) * ((s₁ * x + s₂) / (c₁ * x + c₂)) ^ ((1 : ℝ) / 3) := by rfl

@[simp]
theorem genEulerCoord_apply (s₁ s₂ c₁ c₂ x : ℝ) :
    genEulerCoord s₁ s₂ c₁ c₂ x =
      (3 / (c₁ * s₂ - c₂ * s₁)) * ((s₁ * x + s₂) / (c₁ * x + c₂)) ^ ((1 : ℝ) / 3) := by rfl

/-- Squared wave speed $K^2(x) = ((s_1 x + s_2)(c_1 x + c_2)^2)^{4/3}$ of the generalized Euler
wave equation `\label{GenEuler}` (lines 76, 237, 242). -/
noncomputable def genEulerSpeedSq (s₁ s₂ c₁ c₂ x : ℝ) : ℝ :=
  ((s₁ * x + s₂) * (c₁ * x + c₂) ^ 2) ^ ((4 : ℝ) / 3)

lemma genEulerSpeedSq_def (s₁ s₂ c₁ c₂ : ℝ) :
    genEulerSpeedSq s₁ s₂ c₁ c₂ = fun x ↦
      ((s₁ * x + s₂) * (c₁ * x + c₂) ^ 2) ^ ((4 : ℝ) / 3) := by rfl

@[simp]
theorem genEulerSpeedSq_apply (s₁ s₂ c₁ c₂ x : ℝ) :
    genEulerSpeedSq s₁ s₂ c₁ c₂ x =
      ((s₁ * x + s₂) * (c₁ * x + c₂) ^ 2) ^ ((4 : ℝ) / 3) := by rfl

/-- Smoothness of `genEulerCoord` on any set where $s_1 x + s_2 > 0$ and $c_1 x + c_2 > 0$. -/
theorem contDiffOn_genEulerCoord {n : WithTop ℕ∞} {s₁ s₂ c₁ c₂ : ℝ} {U : Set ℝ}
    (hpos : ∀ x ∈ U, 0 < s₁ * x + s₂ ∧ 0 < c₁ * x + c₂) :
    ContDiffOn ℝ n (genEulerCoord s₁ s₂ c₁ c₂) U := fun x hx ↦ by
  rw [genEulerCoord_def]
  exact (contDiffAt_linearRatio_cbrt (3 / (c₁ * s₂ - c₂ * s₁)) s₁ s₂ c₁ c₂ x
    (hpos x hx).2.ne' (div_pos (hpos x hx).1 (hpos x hx).2).ne').contDiffWithinAt

/-- Derivative of `genEulerCoord`: $a'(x) = -(s_1 x + s_2)^{-2/3} (c_1 x + c_2)^{-4/3}$, solving
`\label{a'=}` with $m = m_1 = 0$ and $r = -9 / (c_1 s_2 - c_2 s_1)^2$. -/
theorem deriv_genEulerCoord {s₁ s₂ c₁ c₂ x : ℝ} (hdet : c₁ * s₂ - c₂ * s₁ ≠ 0)
    (hs : 0 < s₁ * x + s₂) (hc : 0 < c₁ * x + c₂) :
    deriv (genEulerCoord s₁ s₂ c₁ c₂) x =
      -(s₁ * x + s₂) ^ (-(2 : ℝ) / 3) * (c₁ * x + c₂) ^ (-(4 : ℝ) / 3) ∧
    deriv (genEulerCoord s₁ s₂ c₁ c₂) x =
      (-9 / (c₁ * s₂ - c₂ * s₁) ^ 2) /
        (-(c₁ * x + c₂) * genEulerCoord s₁ s₂ c₁ c₂ x) ^ 2 := by
  have hd := hasDerivAt_linearRatio_cbrt (3 / (c₁ * s₂ - c₂ * s₁)) s₁ s₂ c₁ c₂ x hc.ne'
    (div_pos hs hc)
  have hderiv : deriv (genEulerCoord s₁ s₂ c₁ c₂) x =
      3 / (c₁ * s₂ - c₂ * s₁) * (s₁ * c₂ - s₂ * c₁) / (3 * (c₁ * x + c₂) ^ 2) *
        ((s₁ * x + s₂) / (c₁ * x + c₂)) ^ (-(2 : ℝ) / 3) := by
    rw [genEulerCoord_def]; exact hd.deriv
  have hcoef : 3 / (c₁ * s₂ - c₂ * s₁) * (s₁ * c₂ - s₂ * c₁) / (3 * (c₁ * x + c₂) ^ 2) =
      -1 / (c₁ * x + c₂) ^ 2 := by
    rw [show s₁ * c₂ - s₂ * c₁ = -(c₁ * s₂ - c₂ * s₁) by ring]; field_simp [hdet, hc.ne']
  have hdiv_rpow : ((s₁ * x + s₂) / (c₁ * x + c₂)) ^ (-(2 : ℝ) / 3) =
      (s₁ * x + s₂) ^ (-(2 : ℝ) / 3) / (c₁ * x + c₂) ^ (-(2 : ℝ) / 3) :=
    Real.div_rpow hs.le hc.le _
  have hc_pow : (c₁ * x + c₂) ^ 2 * (c₁ * x + c₂) ^ (-(2 : ℝ) / 3) =
      (c₁ * x + c₂) ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast (c₁ * x + c₂) 2, ← Real.rpow_add hc]; norm_num
  have hc_inv : 1 / (c₁ * x + c₂) ^ ((4 : ℝ) / 3) = (c₁ * x + c₂) ^ (-(4 : ℝ) / 3) := by
    rw [one_div, ← Real.rpow_neg hc.le]; ring_nf
  have hpart1 : deriv (genEulerCoord s₁ s₂ c₁ c₂) x =
      -(s₁ * x + s₂) ^ (-(2 : ℝ) / 3) * (c₁ * x + c₂) ^ (-(4 : ℝ) / 3) := by
    rw [hderiv, hcoef, hdiv_rpow]
    have hc_ne : (c₁ * x + c₂) ^ (-(2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    have hc2_ne : (c₁ * x + c₂) ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    calc -1 / (c₁ * x + c₂) ^ 2 *
          ((s₁ * x + s₂) ^ (-(2 : ℝ) / 3) / (c₁ * x + c₂) ^ (-(2 : ℝ) / 3))
        = -(s₁ * x + s₂) ^ (-(2 : ℝ) / 3) *
            (1 / ((c₁ * x + c₂) ^ 2 * (c₁ * x + c₂) ^ (-(2 : ℝ) / 3))) := by
          field_simp [hc2_ne, hc_ne]
      _ = -(s₁ * x + s₂) ^ (-(2 : ℝ) / 3) * (c₁ * x + c₂) ^ (-(4 : ℝ) / 3) := by
          rw [hc_pow, hc_inv]
  refine ⟨hpart1, ?_⟩
  rw [hpart1, genEulerCoord_apply, Real.div_rpow hs.le hc.le]
  have hs1 : (s₁ * x + s₂) ^ (-(2 : ℝ) / 3) * ((s₁ * x + s₂) ^ ((1 : ℝ) / 3)) ^ 2 = 1 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]; norm_num
  have hc1 : (c₁ * x + c₂) ^ (-(4 : ℝ) / 3) * (c₁ * x + c₂) ^ 2 =
      ((c₁ * x + c₂) ^ ((1 : ℝ) / 3)) ^ 2 := by
    rw [← Real.rpow_natCast (c₁ * x + c₂) 2, ← Real.rpow_add hc,
      ← Real.rpow_natCast ((c₁ * x + c₂) ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul hc.le]; norm_num
  have hs_ne : (s₁ * x + s₂) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  have hc_ne : (c₁ * x + c₂) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  have hden_sq : (-(c₁ * x + c₂) * (3 / (c₁ * s₂ - c₂ * s₁) *
      ((s₁ * x + s₂) ^ ((1 : ℝ) / 3) / (c₁ * x + c₂) ^ ((1 : ℝ) / 3)))) ^ 2 =
      9 / (c₁ * s₂ - c₂ * s₁) ^ 2 * (c₁ * x + c₂) ^ 2 *
        ((s₁ * x + s₂) ^ ((1 : ℝ) / 3)) ^ 2 / ((c₁ * x + c₂) ^ ((1 : ℝ) / 3)) ^ 2 := by
    field_simp [hdet, hc_ne]; ring
  have hden_ne : (-(c₁ * x + c₂) * (3 / (c₁ * s₂ - c₂ * s₁) *
      ((s₁ * x + s₂) ^ ((1 : ℝ) / 3) / (c₁ * x + c₂) ^ ((1 : ℝ) / 3)))) ^ 2 ≠ 0 := by
    rw [hden_sq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero 2 hdet))
      (pow_ne_zero 2 hc.ne')) (pow_ne_zero 2 hs_ne)) (pow_ne_zero 2 hc_ne)
  rw [eq_div_iff hden_ne, hden_sq]
  calc -(s₁ * x + s₂) ^ (-(2 : ℝ) / 3) * (c₁ * x + c₂) ^ (-(4 : ℝ) / 3) *
        (9 / (c₁ * s₂ - c₂ * s₁) ^ 2 * (c₁ * x + c₂) ^ 2 *
          ((s₁ * x + s₂) ^ ((1 : ℝ) / 3)) ^ 2 / ((c₁ * x + c₂) ^ ((1 : ℝ) / 3)) ^ 2)
      = (-9 / (c₁ * s₂ - c₂ * s₁) ^ 2) *
          ((s₁ * x + s₂) ^ (-(2 : ℝ) / 3) * ((s₁ * x + s₂) ^ ((1 : ℝ) / 3)) ^ 2) *
          (((c₁ * x + c₂) ^ (-(4 : ℝ) / 3) * (c₁ * x + c₂) ^ 2) /
            ((c₁ * x + c₂) ^ ((1 : ℝ) / 3)) ^ 2) := by ring
    _ = -9 / (c₁ * s₂ - c₂ * s₁) ^ 2 := by
          rw [hs1, hc1, div_self (pow_ne_zero 2 hc_ne), mul_one, mul_one]

/-- Squared wave speed identity $1 / (a'(x))^2 = ((s_1 x + s_2)(c_1 x + c_2)^2)^{4/3}$ for
`genEulerCoord`. -/
theorem inv_deriv_sq_genEulerCoord {s₁ s₂ c₁ c₂ x : ℝ} (hdet : c₁ * s₂ - c₂ * s₁ ≠ 0)
    (hs : 0 < s₁ * x + s₂) (hc : 0 < c₁ * x + c₂) :
    1 / deriv (genEulerCoord s₁ s₂ c₁ c₂) x ^ 2 = genEulerSpeedSq s₁ s₂ c₁ c₂ x := by
  rw [(deriv_genEulerCoord hdet hs hc).1, genEulerSpeedSq_apply]
  have hs_pow : ((s₁ * x + s₂) ^ (-(2 : ℝ) / 3)) ^ 2 = (s₁ * x + s₂) ^ (-(4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hs.le]; norm_num
  have hc_pow : ((c₁ * x + c₂) ^ (-(4 : ℝ) / 3)) ^ 2 = ((c₁ * x + c₂) ^ 2) ^ (-(4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hc.le,
      ← Real.rpow_natCast (c₁ * x + c₂) 2, ← Real.rpow_mul hc.le]; norm_num
  have hmul : (s₁ * x + s₂) ^ (-(4 : ℝ) / 3) * ((c₁ * x + c₂) ^ 2) ^ (-(4 : ℝ) / 3) =
      ((s₁ * x + s₂) * (c₁ * x + c₂) ^ 2) ^ (-(4 : ℝ) / 3) :=
    (Real.mul_rpow hs.le (sq_nonneg _)).symm
  rw [neg_mul, neg_sq, mul_pow, hs_pow, hc_pow, hmul, one_div,
    ← Real.rpow_neg (mul_nonneg hs.le (sq_nonneg _))]
  norm_num

/-- Counterexample to the printed ratio in `\label{B=A}` (line 237): at Euler's $x^{4/3}$
parameters $s_1 = 1, s_2 = 0, c_1 = 0, c_2 = 1$ and $x = 8$, the printed coordinate gives
$1 / (a_{\mathrm{print}}'(8))^2 = 256 \neq 16 = \mathrm{genEulerSpeedSq}\ 1\ 0\ 0\ 1\ 8$. -/
theorem line237PrintedCoord_inv_deriv_sq_ne :
    1 / deriv (line237PrintedCoord 0 1 1 0) 8 ^ 2 ≠ genEulerSpeedSq 1 0 0 1 8 := by
  have heq : line237PrintedCoord 0 1 1 0 = fun x ↦ -genEulerCoord 0 1 1 0 x := funext fun x ↦ by
    rw [line237PrintedCoord_apply, genEulerCoord_apply]; ring
  have hd : deriv (line237PrintedCoord 0 1 1 0) 8 = -deriv (genEulerCoord 0 1 1 0) 8 := by
    rw [heq]; exact deriv.neg
  rw [hd, neg_sq, inv_deriv_sq_genEulerCoord (by norm_num) (by norm_num) (by norm_num),
    genEulerSpeedSq_apply, genEulerSpeedSq_apply]
  simp only [zero_mul, zero_add, one_mul, add_zero, one_pow, mul_one]
  rw [show (8 : ℝ) ^ 2 = (2 : ℝ) ^ (6 : ℕ) by norm_num,
    show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
    ← Real.rpow_natCast (2 : ℝ) 6, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Rank-1 general wave solution for the generalized Euler equation `\label{GenEuler}`
(lines 236–243): on any open $U$ where $s_1 x + s_2 > 0$, $c_1 x + c_2 > 0$, and
$c_1 s_2 - c_2 s_1 \neq 0$, the ansatz `\label{U=}` with $a = \mathrm{genEulerCoord}\ s_1\ s_2\
c_1\ c_2$, $A(x) = c_1 x + c_2$, $B = A$, $A_1 = -a A$, $B_1 = -A_1$ solves
$u_{tt} = ((s_1 x + s_2)(c_1 x + c_2)^2)^{4/3} u_{xx}$ for all $C^3$ profiles $T, X$. -/
theorem genEuler_rankOne_solution {I U : Set ℝ} {s₁ s₂ c₁ c₂ : ℝ}
    (hU : IsOpen U) (hdet : c₁ * s₂ - c₂ * s₁ ≠ 0)
    (hpos : ∀ x ∈ U, 0 < s₁ * x + s₂ ∧ 0 < c₁ * x + c₂)
    (T X : ℝ → ℝ) (hT : ContDiff ℝ 3 T) (hX : ContDiff ℝ 3 X) :
    let a := genEulerCoord s₁ s₂ c₁ c₂
    let A : ℝ → ℝ := fun x ↦ c₁ * x + c₂
    let A₁ : ℝ → ℝ := fun x ↦ -a x * A x
    IsOneDimWaveSolutionOn (genEulerSpeedSq s₁ s₂ c₁ c₂)
      (rankOneAnsatz a A A A₁ (fun x ↦ -A₁ x) T X) (I ×ˢ U) :=
  symmetricRankOne_m_zero_waveSolutionOn hU
    (div_ne_zero (by norm_num) (pow_ne_zero 2 hdet)) (contDiffOn_genEulerCoord hpos)
    (fun x hx ↦ mul_ne_zero (hpos x hx).2.ne' (mul_ne_zero (div_ne_zero (by norm_num) hdet)
      (Real.rpow_pos_of_pos (div_pos (hpos x hx).1 (hpos x hx).2) _).ne'))
    (fun x hx ↦ (deriv_genEulerCoord hdet (hpos x hx).1 (hpos x hx).2).2)
    (fun x hx ↦ inv_deriv_sq_genEulerCoord hdet (hpos x hx).1 (hpos x hx).2) T X hT hX

/-- PDE-level counterexample to `\label{B=A}` (line 237): at $s_1 = 1, s_2 = 0, c_1 = 0, c_2 = 1$
on $\mathbb{R} \times (0, \infty)$ with profile $T(z) = z^2 / 2$, $X = 0$, the rank-1 ansatz built
from `line237PrintedCoord` fails to solve `\label{GenEuler}` ($u_{tt} = x^{4/3} u_{xx}$). -/
theorem not_isOneDimWaveSolutionOn_line237Printed :
    let a := line237PrintedCoord 0 1 1 0
    let A : ℝ → ℝ := fun x ↦ 0 * x + 1
    let A₁ : ℝ → ℝ := fun x ↦ -a x * A x
    let T : ℝ → ℝ := fun z ↦ z ^ 2 / 2
    ¬ IsOneDimWaveSolutionOn (genEulerSpeedSq 1 0 0 1)
        (rankOneAnsatz a A A A₁ (fun x ↦ -A₁ x) T (fun _ ↦ 0)) (univ ×ˢ Ioi 0) := by
  dsimp only
  set a := line237PrintedCoord 0 1 1 0
  set A : ℝ → ℝ := fun x ↦ 0 * x + 1
  set A₁ : ℝ → ℝ := fun x ↦ -a x * A x
  set T : ℝ → ℝ := fun z ↦ z ^ 2 / 2
  set u := rankOneAnsatz a A A A₁ (fun x ↦ -A₁ x) T (fun _ ↦ 0)
  intro hsol
  have hq : ((0 : ℝ), (1 : ℝ)) ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := ⟨trivial, zero_lt_one⟩
  have hpde := (isOneDimWaveSolutionOn_iff.mp hsol).2 (0, 1) hq
  have hdT : deriv T = fun z ↦ z := funext fun z ↦
    ((((hasDerivAt_id' z).pow 2).div_const 2).congr_deriv (by ring)).deriv
  have hut : (fun τ ↦ u τ 1) = fun τ ↦ τ ^ 2 / 2 - a 1 ^ 2 / 2 := funext fun τ ↦ by
    simp only [u, rankOneAnsatz_apply, A, A₁, T, hdT, deriv_const']; ring
  have hutt : timeDeriv2 u 0 1 = 1 := by
    rw [timeDeriv2_apply]
    have hd1 : (fun s ↦ deriv (fun τ ↦ u τ 1) s) = fun s ↦ s := funext fun s ↦ by
      rw [hut]
      exact ((((hasDerivAt_id' s).pow 2).div_const 2).sub_const
        (a 1 ^ 2 / 2) |>.congr_deriv (by ring)).deriv
    rw [hd1]; exact (hasDerivAt_id' 0).deriv
  have ha_eq : ∀ y ∈ Ioi (0 : ℝ), a y = -3 * y ^ (-(1 : ℝ) / 3) := fun y hy ↦ by
    have hy0 : 0 < y := hy
    rw [show a y = line237PrintedCoord 0 1 1 0 y from rfl, line237PrintedCoord_apply]
    simp only [zero_mul, one_mul, zero_add, add_zero, zero_sub]
    rw [one_div, ← Real.rpow_neg_one y, ← Real.rpow_mul hy0.le]; norm_num
  have hux_eq : u 0 =ᶠ[nhds (1 : ℝ)] fun y ↦ -(9 / 2) * y ^ (-(2 : ℝ) / 3) := by
    filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with y hy
    have hy0 : 0 < y := hy
    have hpow : (y ^ (-(1 : ℝ) / 3)) ^ 2 = y ^ (-(2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hy0.le]; norm_num
    simp only [u, rankOneAnsatz_apply, A, A₁, T, hdT, deriv_const', zero_add, mul_zero, zero_mul]
    rw [ha_eq y hy]
    linear_combination -(9 / 2) * hpow
  have huxx : spaceDeriv2 u 0 1 = -5 := by
    rw [spaceDeriv2_apply, hux_eq.deriv.deriv_eq,
      secondDeriv_const_rpow (-(9 / 2)) (-(2 : ℝ) / 3) zero_lt_one, Real.one_rpow]
    norm_num
  have hspd : genEulerSpeedSq 1 0 0 1 1 = 1 := by
    rw [genEulerSpeedSq_apply]; simp
  rw [hutt, huxx, hspd] at hpde; norm_num at hpde

/-- Non-vacuity witness for `genEuler_rankOne_solution`: concrete non-constant rank-1 wave
solution on $\mathbb{R} \times (0, \infty)$ for $s_1 = 1, s_2 = 1, c_1 = 1, c_2 = 2$. -/
theorem genEuler_rankOne_nonvacuous :
    let a := genEulerCoord 1 1 1 2
    let A : ℝ → ℝ := fun x ↦ 1 * x + 2
    let A₁ : ℝ → ℝ := fun x ↦ -a x * A x
    let T : ℝ → ℝ := fun z ↦ z ^ 2
    let u := rankOneAnsatz a A A A₁ (fun x ↦ -A₁ x) T (fun _ ↦ 0)
    IsOneDimWaveSolutionOn (genEulerSpeedSq 1 1 1 2) u (univ ×ˢ Ioi 0) ∧
      u 0 1 ≠ u 1 1 := by
  dsimp only
  have hT : ContDiff ℝ 3 (fun z : ℝ ↦ z ^ 2) := by fun_prop
  refine ⟨genEuler_rankOne_solution isOpen_Ioi (by norm_num)
    (fun x hx ↦ ⟨by linarith [mem_Ioi.mp hx], by linarith [mem_Ioi.mp hx]⟩)
    (fun z ↦ z ^ 2) (fun _ ↦ 0) hT contDiff_const, ?_⟩
  have hdT : ∀ z : ℝ, deriv (fun w : ℝ ↦ w ^ 2) z = 2 * z := fun z ↦
    (((hasDerivAt_id' z).pow 2).congr_deriv (by ring)).deriv
  simp only [rankOneAnsatz_apply, hdT, deriv_const']
  intro heq; linarith

/-- Specialization of `genEulerSpeedSq` at $s_1 = 0, s_2 = 1, c_1 = 1, c_2 = 0$ (`main.tex` line
244): for $x > 0$, `genEulerSpeedSq 0 1 1 0 x = x ^ (8 / 3)`. -/
theorem genEulerSpeedSq_euler83 {x : ℝ} (hx : 0 < x) :
    genEulerSpeedSq 0 1 1 0 x = x ^ ((8 : ℝ) / 3) := by
  rw [genEulerSpeedSq_apply]
  simp only [zero_mul, zero_add, one_mul, add_zero]
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]; norm_num

/-- Specialization of `genEulerSpeedSq` at $s_1 = 1, s_2 = 0, c_1 = 0, c_2 = 1$ (`main.tex` line
245): for $x > 0$, `genEulerSpeedSq 1 0 0 1 x = x ^ (4 / 3)`. -/
theorem genEulerSpeedSq_euler43 (x : ℝ) :
    genEulerSpeedSq 1 0 0 1 x = x ^ ((4 : ℝ) / 3) := by
  rw [genEulerSpeedSq_apply]
  simp only [one_mul, add_zero, zero_mul, zero_add, one_pow, mul_one]

/-- Euler's $x^{8/3}$ rank-1 general wave solution (`main.tex` lines 244–245): for all $C^3$
profiles $T, X$, the `genEulerCoord 0 1 1 0` rank-1 ansatz solves $u_{tt} = x^{8/3} u_{xx}$ on
$I \times (0, \infty)$. -/
theorem euler83_rankOne_solution {I : Set ℝ} (T X : ℝ → ℝ)
    (hT : ContDiff ℝ 3 T) (hX : ContDiff ℝ 3 X) :
    let a := genEulerCoord 0 1 1 0
    let A : ℝ → ℝ := fun x ↦ 1 * x + 0
    let A₁ : ℝ → ℝ := fun x ↦ -a x * A x
    IsOneDimWaveSolutionOn (fun x ↦ x ^ ((8 : ℝ) / 3))
      (rankOneAnsatz a A A A₁ (fun x ↦ -A₁ x) T X) (I ×ˢ Ioi 0) := by
  dsimp only
  have hsol := genEuler_rankOne_solution (I := I) (U := Ioi 0) (s₁ := 0) (s₂ := 1) (c₁ := 1)
    (c₂ := 0) isOpen_Ioi (by norm_num) (fun x hx ↦ ⟨by norm_num, by linarith [mem_Ioi.mp hx]⟩)
    T X hT hX
  rw [isOneDimWaveSolutionOn_iff] at hsol ⊢
  exact ⟨hsol.1, fun q hq ↦ by rw [← genEulerSpeedSq_euler83 hq.2]; exact hsol.2 q hq⟩

/-- Euler's $x^{4/3}$ rank-1 general wave solution (`main.tex` lines 244–245): for all $C^3$
profiles $T, X$, the `genEulerCoord 1 0 0 1` rank-1 ansatz solves $u_{tt} = x^{4/3} u_{xx}$ on
$I \times (0, \infty)$. -/
theorem euler43_rankOne_solution {I : Set ℝ} (T X : ℝ → ℝ)
    (hT : ContDiff ℝ 3 T) (hX : ContDiff ℝ 3 X) :
    let a := genEulerCoord 1 0 0 1
    let A : ℝ → ℝ := fun x ↦ 0 * x + 1
    let A₁ : ℝ → ℝ := fun x ↦ -a x * A x
    IsOneDimWaveSolutionOn (fun x ↦ x ^ ((4 : ℝ) / 3))
      (rankOneAnsatz a A A A₁ (fun x ↦ -A₁ x) T X) (I ×ˢ Ioi 0) := by
  dsimp only
  have hsol := genEuler_rankOne_solution (I := I) (U := Ioi 0) (s₁ := 1) (s₂ := 0) (c₁ := 0)
    (c₂ := 1) isOpen_Ioi (by norm_num) (fun x hx ↦ ⟨by linarith [mem_Ioi.mp hx], by norm_num⟩)
    T X hT hX
  rw [isOneDimWaveSolutionOn_iff] at hsol ⊢
  exact ⟨hsol.1, fun q hq ↦ by rw [← genEulerSpeedSq_euler43 q.2]; exact hsol.2 q hq⟩

end GeneralizedEuler

end Papers.arxiv_2410_13197
