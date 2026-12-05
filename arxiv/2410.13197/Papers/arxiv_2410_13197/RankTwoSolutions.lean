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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2410_13197.FirstRankSolutions
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Second-Rank Wave Solutions and Euler's $x^{8/5}$ Equation

Formalization of the second-rank cascade ansatz in Section 3 of O. V. Kaptsov,
*Representation of Linear Waves in Inhomogeneous Media* (`arXiv:2410.13197v1`, lines 285–297),
using standard Lean axioms: exact spacetime wave residual, bidirectional characterization on
$I \times U$ via the repaired four-equation ODE system, refutation of the five printed ODEs on
lines 292–293, partial integration (`a' = r / A_2^2`), and Euler's $u_{tt} = x^{8/5} u_{xx}$
general rank-2 solution.

## Main declarations

* `Papers.arxiv_2410_13197.IsRankTwoSystemOn`: repaired four-equation ODE system for the
  second-rank wave representation.
* `Papers.arxiv_2410_13197.spaceDeriv2_sub_rankTwoAnsatz`,
  `Papers.arxiv_2410_13197.rankTwoAnsatz_isOneDimWaveSolutionOn_iff`: exact wave-operator
  residual and bidirectional characterization of rank-2 solutions of `\label{ua}`.
* `Papers.arxiv_2410_13197.IsRankTwoPrintedSystemOn`,
  `Papers.arxiv_2410_13197.eulerRankTwo_refutes_line292_printed`: five printed equations on
  lines 292–293 and their refutation by Euler's $x^{8/5}$ rank-2 data on $(0, \infty)$.
* `Papers.arxiv_2410_13197.rankTwoSystem_integrated_iff`: partial integration of the first,
  second, and fourth equations of the rank-2 ODE system on open convex domains (`line 295`).
* `Papers.arxiv_2410_13197.eulerRankTwo_isRankTwoSystemOn`,
  `Papers.arxiv_2410_13197.eulerRankTwo_isOneDimWaveSolutionOn`,
  `Papers.arxiv_2410_13197.eulerRankTwo_nonvacuous`: rank-2 general wave solution for Euler's
  $u_{tt} = x^{8/5} u_{xx}$ and a concrete non-constant witness.

## Source correspondence

* `main.tex`, Section 3, lines 285–297: `\label{ua}`,
  `\label{2rang}` (`arXiv:2410.13197v1`).

## Formalization Notes

* **Section 3, lines 292–293 (rank-2 ODE system)**: The text announces four ODEs, then prints
  five mangled equations ($A' = 0$, spurious $A a' = 0$, dropped second derivatives in
  $A a' + 2 A' a' + A_1' = 0$ and $A_1 a' + 2 A_1' a' + A_2' = 0$, and an extra $a'$ factor in
  $A_2 a'' + 2 A_2' a' a' = 0$). The true system (`IsRankTwoSystemOn`) is $A'' = 0$,
  $A a'' + 2 A' a' + A_1'' = 0$, $A_1 a'' + 2 A_1' a' + A_2'' = 0$, and $A_2 a'' + 2 A_2' a' = 0$,
  which matches the partial integration on line 295 and is satisfied by Euler's $x^{8/5}$ solution
  while refuting `IsRankTwoPrintedSystemOn` (`eulerRankTwo_refutes_line292_printed`).
-/

public section

namespace Papers.arxiv_2410_13197

open Set

/-! ### 1. Second-Rank Cascade Ansatz and ODE System -/

section RankTwoSystem

/-- Repaired four-equation ODE system for the second-rank wave ansatz `\label{2rang}`
(`main.tex` lines 285–293): $A'' = 0$, $A a'' + 2 A' a' + A_1'' = 0$,
$A_1 a'' + 2 A_1' a' + A_2'' = 0$, and $A_2 a'' + 2 A_2' a' = 0$ on $U$. -/
def IsRankTwoSystemOn (a A A₁ A₂ : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ x ∈ U, deriv (deriv A) x = 0 ∧
    A x * deriv (deriv a) x + 2 * deriv A x * deriv a x + deriv (deriv A₁) x = 0 ∧
    A₁ x * deriv (deriv a) x + 2 * deriv A₁ x * deriv a x + deriv (deriv A₂) x = 0 ∧
    A₂ x * deriv (deriv a) x + 2 * deriv A₂ x * deriv a x = 0

lemma isRankTwoSystemOn_def (a A A₁ A₂ : ℝ → ℝ) (U : Set ℝ) :
    IsRankTwoSystemOn a A A₁ A₂ U =
      (∀ x ∈ U, deriv (deriv A) x = 0 ∧
        A x * deriv (deriv a) x + 2 * deriv A x * deriv a x + deriv (deriv A₁) x = 0 ∧
        A₁ x * deriv (deriv a) x + 2 * deriv A₁ x * deriv a x + deriv (deriv A₂) x = 0 ∧
        A₂ x * deriv (deriv a) x + 2 * deriv A₂ x * deriv a x = 0) := by
  rfl

@[simp]
theorem isRankTwoSystemOn_iff {a A A₁ A₂ : ℝ → ℝ} {U : Set ℝ} :
    IsRankTwoSystemOn a A A₁ A₂ U ↔
      ∀ x ∈ U, deriv (deriv A) x = 0 ∧
        A x * deriv (deriv a) x + 2 * deriv A x * deriv a x + deriv (deriv A₁) x = 0 ∧
        A₁ x * deriv (deriv a) x + 2 * deriv A₁ x * deriv a x + deriv (deriv A₂) x = 0 ∧
        A₂ x * deriv (deriv a) x + 2 * deriv A₂ x * deriv a x = 0 := by
  rfl

private lemma diffAt2 {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ f x :=
  hf.differentiableAt (by norm_num)

private lemma diffAt2_deriv {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (deriv f) x :=
  (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)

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

private lemma deriv2_neg_at {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    deriv (deriv (fun y ↦ -f y)) x = -deriv (deriv f) x := by
  have hd1 : deriv (fun y ↦ -f y) =ᶠ[nhds x] fun y ↦ -deriv f y := by
    filter_upwards [hf.eventually (by simp)] with y hy using (diffAt2 hy).hasDerivAt.neg.deriv
  exact (((diffAt2_deriv hf).hasDerivAt.neg).congr_of_eventuallyEq hd1).deriv

/-- Exact pointwise wave-operator residual for the rank-2 cascade representation, expressing
$u_{xx} - (a'(x))^2 u_{tt}$ via $T, T', T'', T'''$ at
$t + a(x)$ and $X, X', X'', X'''$ at $t - a(x)$. -/
theorem spaceDeriv2_sub_rankTwoAnsatz {a A A₁ A₂ T X : ℝ → ℝ} {t x : ℝ}
    (ha : ContDiffAt ℝ 2 a x) (hA : ContDiffAt ℝ 2 A x) (hA₁ : ContDiffAt ℝ 2 A₁ x)
    (hA₂ : ContDiffAt ℝ 2 A₂ x) (hT : ContDiff ℝ 4 T) (hX : ContDiff ℝ 4 X) :
    spaceDeriv2 (rankTwoAnsatz a A A₁ A₂ T X) t x -
        deriv a x ^ 2 * timeDeriv2 (rankTwoAnsatz a A A₁ A₂ T X) t x =
      deriv (deriv A) x * T (t + a x) +
        (A x * deriv (deriv a) x + 2 * deriv A x * deriv a x + deriv (deriv A₁) x) *
          deriv T (t + a x) +
        (A₁ x * deriv (deriv a) x + 2 * deriv A₁ x * deriv a x + deriv (deriv A₂) x) *
          deriv (deriv T) (t + a x) +
        (A₂ x * deriv (deriv a) x + 2 * deriv A₂ x * deriv a x) *
          deriv (deriv (deriv T)) (t + a x) +
        deriv (deriv A) x * X (t - a x) -
        (A x * deriv (deriv a) x + 2 * deriv A x * deriv a x + deriv (deriv A₁) x) *
          deriv X (t - a x) +
        (A₁ x * deriv (deriv a) x + 2 * deriv A₁ x * deriv a x + deriv (deriv A₂) x) *
          deriv (deriv X) (t - a x) -
        (A₂ x * deriv (deriv a) x + 2 * deriv A₂ x * deriv a x) *
          deriv (deriv (deriv X)) (t - a x) := by
  have hT2 : ContDiff ℝ 2 T := hT.of_le (by norm_num)
  have hX2 : ContDiff ℝ 2 X := hX.of_le (by norm_num)
  have hT'3 : ContDiff ℝ 3 (deriv T) := hT.deriv' (n := 3)
  have hX'3 : ContDiff ℝ 3 (deriv X) := hX.deriv' (n := 3)
  have hT'2 : ContDiff ℝ 2 (deriv T) := hT'3.of_le (by norm_num)
  have hX'2 : ContDiff ℝ 2 (deriv X) := hX'3.of_le (by norm_num)
  have hT''2 : ContDiff ℝ 2 (deriv (deriv T)) := hT'3.deriv' (n := 2)
  have hX''2 : ContDiff ℝ 2 (deriv (deriv X)) := hX'3.deriv' (n := 2)
  set u₁ : ℝ → ℝ → ℝ := fun τ y ↦ A y * T (τ + 1 * a y)
  set u₂ : ℝ → ℝ → ℝ := fun τ y ↦ A y * X (τ + (-1) * a y)
  set u₃ : ℝ → ℝ → ℝ := fun τ y ↦ A₁ y * deriv T (τ + 1 * a y)
  set u₄ : ℝ → ℝ → ℝ := fun τ y ↦ (-A₁ y) * deriv X (τ + (-1) * a y)
  set u₅ : ℝ → ℝ → ℝ := fun τ y ↦ A₂ y * deriv (deriv T) (τ + 1 * a y)
  set u₆ : ℝ → ℝ → ℝ := fun τ y ↦ A₂ y * deriv (deriv X) (τ + (-1) * a y)
  have hs1 := cdAt_space_term (t := t) 1 hA ha hT2
  have hs2 := cdAt_space_term (t := t) (-1) hA ha hX2
  have hs3 := cdAt_space_term (t := t) 1 hA₁ ha hT'2
  have hs4 := cdAt_space_term (t := t) (-1) hA₁.neg ha hX'2
  have hs5 := cdAt_space_term (t := t) 1 hA₂ ha hT''2
  have hs6 := cdAt_space_term (t := t) (-1) hA₂ ha hX''2
  have ht1 := cd_time_term 1 A a x hT2
  have ht2 := cd_time_term (-1) A a x hX2
  have ht3 := cd_time_term 1 A₁ a x hT'2
  have ht4 := cd_time_term (-1) (fun y ↦ -A₁ y) a x hX'2
  have ht5 := cd_time_term 1 A₂ a x hT''2
  have ht6 := cd_time_term (-1) A₂ a x hX''2
  have heq : rankTwoAnsatz a A A₁ A₂ T X =
      fun τ y ↦ ((((u₁ τ y + u₂ τ y) + u₃ τ y) + u₄ τ y) + u₅ τ y) + u₆ τ y := by
    ext τ y
    simp only [rankTwoAnsatz_apply, u₁, u₂, u₃, u₄, u₅, u₆, one_mul, neg_one_mul,
      ← sub_eq_add_neg]
    ring
  rw [heq,
    waveResidual_add (fun τ y ↦ (((u₁ τ y + u₂ τ y) + u₃ τ y) + u₄ τ y) + u₅ τ y) u₆
      ((((hs1.add hs2).add hs3).add hs4).add hs5) hs6
      ((((ht1.add ht2).add ht3).add ht4).add ht5) ht6,
    waveResidual_add (fun τ y ↦ ((u₁ τ y + u₂ τ y) + u₃ τ y) + u₄ τ y) u₅
      (((hs1.add hs2).add hs3).add hs4) hs5 (((ht1.add ht2).add ht3).add ht4) ht5,
    waveResidual_add (fun τ y ↦ (u₁ τ y + u₂ τ y) + u₃ τ y) u₄
      ((hs1.add hs2).add hs3) hs4 ((ht1.add ht2).add ht3) ht4,
    waveResidual_add (fun τ y ↦ u₁ τ y + u₂ τ y) u₃ (hs1.add hs2) hs3 (ht1.add ht2) ht3,
    waveResidual_add u₁ u₂ hs1 hs2 ht1 ht2,
    waveResidual_term 1 hA ha hT2, waveResidual_term (-1) hA ha hX2,
    waveResidual_term 1 hA₁ ha hT'2, waveResidual_term (-1) hA₁.neg ha hX'2,
    waveResidual_term 1 hA₂ ha hT''2, waveResidual_term (-1) hA₂ ha hX''2]
  have hd1 : deriv (fun y ↦ -A₁ y) x = -deriv A₁ x := (diffAt2 hA₁).hasDerivAt.neg.deriv
  have hd2 : deriv (deriv (fun y ↦ -A₁ y)) x = -deriv (deriv A₁) x := deriv2_neg_at hA₁
  simp only [hd1, hd2, one_mul, neg_one_mul, ← sub_eq_add_neg]
  ring

/-- Bidirectional characterization of rank-2 general wave solutions: the ansatz
solves $u_{tt} = u_{xx} / (a'(x))^2$ for all $C^4$ profiles $T, X$ on $I \times U$ iff
$(a, A, A_1, A_2)$ satisfies the repaired four-equation ODE system `IsRankTwoSystemOn` on $U$. -/
theorem rankTwoAnsatz_isOneDimWaveSolutionOn_iff {I U : Set ℝ} {a A A₁ A₂ : ℝ → ℝ}
    (hInonempty : I.Nonempty) (hU : IsOpen U)
    (ha : ContDiffOn ℝ 2 a U) (hA : ContDiffOn ℝ 2 A U) (hA₁ : ContDiffOn ℝ 2 A₁ U)
    (hA₂ : ContDiffOn ℝ 2 A₂ U) (ha' : ∀ x ∈ U, deriv a x ≠ 0) :
    (∀ T X : ℝ → ℝ, ContDiff ℝ 4 T → ContDiff ℝ 4 X →
        IsOneDimWaveSolutionOn (fun x ↦ 1 / deriv a x ^ 2)
          (rankTwoAnsatz a A A₁ A₂ T X) (I ×ˢ U)) ↔
      IsRankTwoSystemOn a A A₁ A₂ U := by
  constructor
  · intro hsol
    rcases hInonempty with ⟨t₀, ht₀⟩
    have hres0 : ∀ x ∈ U, ∀ T X : ℝ → ℝ, ContDiff ℝ 4 T → ContDiff ℝ 4 X →
        spaceDeriv2 (rankTwoAnsatz a A A₁ A₂ T X) t₀ x -
          deriv a x ^ 2 * timeDeriv2 (rankTwoAnsatz a A A₁ A₂ T X) t₀ x = 0 := by
      intro x hx T X hT hX
      have hw := (isOneDimWaveSolutionOn_iff.mp (hsol T X hT hX)).2 (t₀, x) ⟨ht₀, hx⟩
      have hax := ha' x hx
      rw [hw]; field_simp; ring
    rw [isRankTwoSystemOn_iff]
    intro x hx
    have hca := ha.contDiffAt (hU.mem_nhds hx)
    have hcA := hA.contDiffAt (hU.mem_nhds hx)
    have hcA₁ := hA₁.contDiffAt (hU.mem_nhds hx)
    have hcA₂ := hA₂.contDiffAt (hU.mem_nhds hx)
    exact coeffs_zero_of_test (z := t₀ + a x) fun F hF ↦ by
      have hr := hres0 x hx F (fun _ ↦ 0) hF contDiff_const
      rw [spaceDeriv2_sub_rankTwoAnsatz hca hcA hcA₁ hcA₂ hF contDiff_const] at hr
      simp only [deriv_const', mul_zero, add_zero, sub_zero] at hr ⊢
      exact hr
  · intro hsys T X hT hX
    rw [isOneDimWaveSolutionOn_iff]
    refine ⟨?_, fun q hq ↦ ?_⟩
    · have hT2 : ContDiff ℝ 2 T := hT.of_le (by norm_num)
      have hX2 : ContDiff ℝ 2 X := hX.of_le (by norm_num)
      have hT'3 : ContDiff ℝ 3 (deriv T) := hT.deriv' (n := 3)
      have hX'3 : ContDiff ℝ 3 (deriv X) := hX.deriv' (n := 3)
      have hT'2 : ContDiff ℝ 2 (deriv T) := hT'3.of_le (by norm_num)
      have hX'2 : ContDiff ℝ 2 (deriv X) := hX'3.of_le (by norm_num)
      have hT''2 : ContDiff ℝ 2 (deriv (deriv T)) := hT'3.deriv' (n := 2)
      have hX''2 : ContDiff ℝ 2 (deriv (deriv X)) := hX'3.deriv' (n := 2)
      have h1 := contDiffOn_mul_shift (I := I) 1 hA ha hT2
      have h2 := contDiffOn_mul_shift (I := I) (-1) hA ha hX2
      have h3 := contDiffOn_mul_shift (I := I) 1 hA₁ ha hT'2
      have h4 := contDiffOn_mul_shift (I := I) (-1) hA₁.neg ha hX'2
      have h5 := contDiffOn_mul_shift (I := I) 1 hA₂ ha hT''2
      have h6 := contDiffOn_mul_shift (I := I) (-1) hA₂ ha hX''2
      exact (((((h1.add h2).add h3).add h4).add h5).add h6).congr fun _ _ ↦ by
        simp only [Function.uncurry, rankTwoAnsatz_apply, one_mul, neg_one_mul, ← sub_eq_add_neg]
        ring
    · rcases hq with ⟨_, hx⟩
      obtain ⟨hA'', hAA₁, hA₁A₂, hA₂'⟩ := isRankTwoSystemOn_iff.mp hsys q.2 hx
      have hres := spaceDeriv2_sub_rankTwoAnsatz (t := q.1) (T := T) (X := X)
        (ha.contDiffAt (hU.mem_nhds hx)) (hA.contDiffAt (hU.mem_nhds hx))
        (hA₁.contDiffAt (hU.mem_nhds hx)) (hA₂.contDiffAt (hU.mem_nhds hx)) hT hX
      rw [hA'', hAA₁, hA₁A₂, hA₂'] at hres
      simp only [zero_mul, add_zero, sub_zero] at hres
      have hax := ha' q.2 hx
      rw [sub_eq_zero.mp hres]; field_simp

end RankTwoSystem

/-! ### 2. Printed Line 292–293 ODE System Erratum -/

section RankTwoPrintedErratum

/-- Five mangled printed ODEs from Section 3, lines 292–293 (`main.tex`): $A' = 0$, $A a' = 0$,
$A a' + 2 A' a' + A_1' = 0$, $A_1 a' + 2 A_1' a' + A_2' = 0$, and $A_2 a'' + 2 A_2' (a')^2 = 0$
on $U$. -/
def IsRankTwoPrintedSystemOn (a A A₁ A₂ : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ x ∈ U, deriv A x = 0 ∧
    A x * deriv a x = 0 ∧
    A x * deriv a x + 2 * deriv A x * deriv a x + deriv A₁ x = 0 ∧
    A₁ x * deriv a x + 2 * deriv A₁ x * deriv a x + deriv A₂ x = 0 ∧
    A₂ x * deriv (deriv a) x + 2 * deriv A₂ x * deriv a x * deriv a x = 0

lemma isRankTwoPrintedSystemOn_def (a A A₁ A₂ : ℝ → ℝ) (U : Set ℝ) :
    IsRankTwoPrintedSystemOn a A A₁ A₂ U =
      (∀ x ∈ U, deriv A x = 0 ∧
        A x * deriv a x = 0 ∧
        A x * deriv a x + 2 * deriv A x * deriv a x + deriv A₁ x = 0 ∧
        A₁ x * deriv a x + 2 * deriv A₁ x * deriv a x + deriv A₂ x = 0 ∧
        A₂ x * deriv (deriv a) x + 2 * deriv A₂ x * deriv a x * deriv a x = 0) := by
  rfl

@[simp]
theorem isRankTwoPrintedSystemOn_iff {a A A₁ A₂ : ℝ → ℝ} {U : Set ℝ} :
    IsRankTwoPrintedSystemOn a A A₁ A₂ U ↔
      ∀ x ∈ U, deriv A x = 0 ∧
        A x * deriv a x = 0 ∧
        A x * deriv a x + 2 * deriv A x * deriv a x + deriv A₁ x = 0 ∧
        A₁ x * deriv a x + 2 * deriv A₁ x * deriv a x + deriv A₂ x = 0 ∧
        A₂ x * deriv (deriv a) x + 2 * deriv A₂ x * deriv a x * deriv a x = 0 := by
  rfl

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

private lemma contDiffOn_const_rpow (k p : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun y : ℝ ↦ k * y ^ p) (Ioi 0) := fun x (hx : 0 < x) ↦
  (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx.ne')).contDiffWithinAt

/-- Euler's $x^{8/5}$ rank-2 coefficient functions $a(x) = 5 x^{1/5}$, $A(x) = 3$,
$A_1(x) = -15 x^{1/5}$, $A_2(x) = 25 x^{2/5}$ satisfy the repaired four-equation ODE system
`IsRankTwoSystemOn` on $(0, \infty)$. -/
theorem eulerRankTwo_isRankTwoSystemOn :
    let a : ℝ → ℝ := fun x ↦ 5 * x ^ ((1 : ℝ) / 5)
    let A : ℝ → ℝ := fun _ ↦ 3
    let A₁ : ℝ → ℝ := fun x ↦ -15 * x ^ ((1 : ℝ) / 5)
    let A₂ : ℝ → ℝ := fun x ↦ 25 * x ^ ((2 : ℝ) / 5)
    IsRankTwoSystemOn a A A₁ A₂ (Ioi 0) := by
  dsimp only
  rw [isRankTwoSystemOn_iff]
  intro x (hx : 0 < x)
  rw [(hasDerivAt_const_rpow 5 ((1 : ℝ) / 5) hx).deriv,
    secondDeriv_const_rpow 5 ((1 : ℝ) / 5) hx,
    (hasDerivAt_const_rpow (-15) ((1 : ℝ) / 5) hx).deriv,
    secondDeriv_const_rpow (-15) ((1 : ℝ) / 5) hx,
    (hasDerivAt_const_rpow 25 ((2 : ℝ) / 5) hx).deriv,
    secondDeriv_const_rpow 25 ((2 : ℝ) / 5) hx]
  simp only [deriv_const', mul_zero, zero_mul, add_zero]
  have hpow9 : x ^ ((1 : ℝ) / 5 - 2) = x ^ (-(9 : ℝ) / 5) := by ring_nf
  have hpow4 : x ^ ((1 : ℝ) / 5 - 1) = x ^ (-(4 : ℝ) / 5) := by ring_nf
  have hpow3 : x ^ ((2 : ℝ) / 5 - 1) = x ^ (-(3 : ℝ) / 5) := by ring_nf
  have hpow8 : x ^ ((2 : ℝ) / 5 - 2) = x ^ (-(8 : ℝ) / 5) := by ring_nf
  have h1 : x ^ ((1 : ℝ) / 5) * x ^ (-(9 : ℝ) / 5) = x ^ (-(8 : ℝ) / 5) := by
    rw [← Real.rpow_add hx]; ring_nf
  have h2 : x ^ (-(4 : ℝ) / 5) * x ^ (-(4 : ℝ) / 5) = x ^ (-(8 : ℝ) / 5) := by
    rw [← Real.rpow_add hx]; ring_nf
  have h3 : x ^ ((2 : ℝ) / 5) * x ^ (-(9 : ℝ) / 5) = x ^ (-(7 : ℝ) / 5) := by
    rw [← Real.rpow_add hx]; ring_nf
  have h4 : x ^ (-(3 : ℝ) / 5) * x ^ (-(4 : ℝ) / 5) = x ^ (-(7 : ℝ) / 5) := by
    rw [← Real.rpow_add hx]; ring_nf
  rw [hpow9, hpow4, hpow3, hpow8]
  refine ⟨trivial, by ring, ?_, ?_⟩
  · linear_combination 12 * h1 - 6 * h2
  · linear_combination -20 * h3 + 20 * h4

/-- Counterexample refuting the five printed ODEs on lines 292–293 (`IsRankTwoPrintedSystemOn`):
Euler's $x^{8/5}$ rank-2 data satisfies `IsRankTwoSystemOn` on $(0, \infty)$ while violating
`IsRankTwoPrintedSystemOn` (at $x = 1$, $A(1) a'(1) = 3 \neq 0$). -/
theorem eulerRankTwo_refutes_line292_printed :
    let a : ℝ → ℝ := fun x ↦ 5 * x ^ ((1 : ℝ) / 5)
    let A : ℝ → ℝ := fun _ ↦ 3
    let A₁ : ℝ → ℝ := fun x ↦ -15 * x ^ ((1 : ℝ) / 5)
    let A₂ : ℝ → ℝ := fun x ↦ 25 * x ^ ((2 : ℝ) / 5)
    IsRankTwoSystemOn a A A₁ A₂ (Ioi 0) ∧
      ¬ IsRankTwoPrintedSystemOn a A A₁ A₂ (Ioi 0) := by
  refine ⟨eulerRankTwo_isRankTwoSystemOn, fun hprint ↦ ?_⟩
  have h1 := (isRankTwoPrintedSystemOn_iff.mp hprint 1 zero_lt_one).2.1
  rw [(hasDerivAt_const_rpow 5 ((1 : ℝ) / 5) zero_lt_one).deriv, Real.one_rpow] at h1
  norm_num at h1

end RankTwoPrintedErratum

/-! ### 3. Partial Integration of the Rank-Two System -/

section RankTwoIntegration

/-- Partial integration of the rank-2 ODE system on an open convex set $U$ where $A_2 \neq 0$
(`main.tex` line 295): integrating the first, second, and fourth equations gives
$A(x) = c_1 x + c_2$, $A_1(x) = m x + m_1 - a(x) A(x)$, and $a'(x) = r / A_2(x)^2$, while the
third equation $A_1 a'' + 2 A_1' a' + A_2'' = 0$ remains unsimplified. -/
theorem rankTwoSystem_integrated_iff {U : Set ℝ} {a A A₁ A₂ : ℝ → ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U)
    (ha : ContDiffOn ℝ 2 a U) (hA : ContDiffOn ℝ 2 A U) (hA₁ : ContDiffOn ℝ 2 A₁ U)
    (hA₂ : ContDiffOn ℝ 2 A₂ U) (hA₂_ne : ∀ x ∈ U, A₂ x ≠ 0) :
    IsRankTwoSystemOn a A A₁ A₂ U ↔
      ∃ c₁ c₂ m m₁ r : ℝ, ∀ x ∈ U,
        A x = c₁ * x + c₂ ∧
        A₁ x = m * x + m₁ - a x * A x ∧
        deriv a x = r / A₂ x ^ 2 ∧
        A₁ x * deriv (deriv a) x + 2 * deriv A₁ x * deriv a x + deriv (deriv A₂) x = 0 := by
  constructor
  · intro hsys
    rw [isRankTwoSystemOn_iff] at hsys
    obtain ⟨c₁, c₂, m, m₁, h12⟩ := (rankOneForward_first_two_iff hU hconv ha hA hA₁).mp
      fun x hx ↦ ⟨(hsys x hx).1, (hsys x hx).2.1⟩
    obtain ⟨r, hr⟩ := (third_ode_iff_deriv_eq_div_sq hU hconv ha hA₂ hA₂_ne).mp
      fun x hx ↦ (hsys x hx).2.2.2
    exact ⟨c₁, c₂, m, m₁, r, fun x hx ↦
      ⟨(h12 x hx).1, (h12 x hx).2, hr x hx, (hsys x hx).2.2.1⟩⟩
  · rintro ⟨c₁, c₂, m, m₁, r, h⟩
    have h12 := (rankOneForward_first_two_iff hU hconv ha hA hA₁).mpr
      ⟨c₁, c₂, m, m₁, fun x hx ↦ ⟨(h x hx).1, (h x hx).2.1⟩⟩
    have h4 := (third_ode_iff_deriv_eq_div_sq hU hconv ha hA₂ hA₂_ne).mpr
      ⟨r, fun x hx ↦ (h x hx).2.2.1⟩
    rw [isRankTwoSystemOn_iff]
    exact fun x hx ↦ ⟨(h12 x hx).1, (h12 x hx).2, (h x hx).2.2.2, h4 x hx⟩

end RankTwoIntegration

/-! ### 4. Euler's $x^{8/5}$ Rank-Two General Solution and Non-Vacuity -/

section EulerRankTwoSolution

/-- Euler's $u_{tt} = x^{8/5} u_{xx}$ rank-2 general wave solution ($m = -2$ in Euler's exponent
sequence): for all $C^4$ profiles $T, X : \mathbb{R} \to \mathbb{R}$, `rankTwoAnsatz` with
$a(x) = 5 x^{1/5}$, $A(x) = 3$, $A_1(x) = -15 x^{1/5}$, $A_2(x) = 25 x^{2/5}$ solves
$u_{tt} = x^{8/5} u_{xx}$ on $I \times (0, \infty)$. -/
theorem eulerRankTwo_isOneDimWaveSolutionOn {I : Set ℝ} (T X : ℝ → ℝ)
    (hT : ContDiff ℝ 4 T) (hX : ContDiff ℝ 4 X) :
    let a : ℝ → ℝ := fun x ↦ 5 * x ^ ((1 : ℝ) / 5)
    let A : ℝ → ℝ := fun _ ↦ 3
    let A₁ : ℝ → ℝ := fun x ↦ -15 * x ^ ((1 : ℝ) / 5)
    let A₂ : ℝ → ℝ := fun x ↦ 25 * x ^ ((2 : ℝ) / 5)
    IsOneDimWaveSolutionOn (fun x ↦ x ^ ((8 : ℝ) / 5))
      (rankTwoAnsatz a A A₁ A₂ T X) (I ×ˢ Ioi 0) := by
  dsimp only
  rcases I.eq_empty_or_nonempty with rfl | hInonempty
  · rw [empty_prod, isOneDimWaveSolutionOn_iff]
    exact ⟨contDiffOn_empty, fun _ hq ↦ False.elim hq⟩
  set a : ℝ → ℝ := fun x ↦ 5 * x ^ ((1 : ℝ) / 5)
  set A : ℝ → ℝ := fun _ ↦ 3
  set A₁ : ℝ → ℝ := fun x ↦ -15 * x ^ ((1 : ℝ) / 5)
  set A₂ : ℝ → ℝ := fun x ↦ 25 * x ^ ((2 : ℝ) / 5)
  have ha_cd : ContDiffOn ℝ 2 a (Ioi 0) := contDiffOn_const_rpow 5 ((1 : ℝ) / 5)
  have hA_cd : ContDiffOn ℝ 2 A (Ioi 0) := contDiffOn_const
  have hA₁_cd : ContDiffOn ℝ 2 A₁ (Ioi 0) := contDiffOn_const_rpow (-15) ((1 : ℝ) / 5)
  have hA₂_cd : ContDiffOn ℝ 2 A₂ (Ioi 0) := contDiffOn_const_rpow 25 ((2 : ℝ) / 5)
  have ha'_eq : ∀ x ∈ Ioi (0 : ℝ), deriv a x = x ^ (-(4 : ℝ) / 5) := fun x (hx : 0 < x) ↦ by
    rw [(hasDerivAt_const_rpow 5 ((1 : ℝ) / 5) hx).deriv]
    ring_nf
  have ha'_ne : ∀ x ∈ Ioi (0 : ℝ), deriv a x ≠ 0 := fun x hx ↦ by
    rw [ha'_eq x hx]
    exact (Real.rpow_pos_of_pos hx _).ne'
  have hsol := (rankTwoAnsatz_isOneDimWaveSolutionOn_iff hInonempty isOpen_Ioi
    ha_cd hA_cd hA₁_cd hA₂_cd ha'_ne).mpr eulerRankTwo_isRankTwoSystemOn T X hT hX
  rw [isOneDimWaveSolutionOn_iff] at hsol ⊢
  refine ⟨hsol.1, fun q hq ↦ ?_⟩
  have hx : 0 < q.2 := hq.2
  have hspd : 1 / deriv a q.2 ^ 2 = q.2 ^ ((8 : ℝ) / 5) := by
    rw [ha'_eq q.2 hx, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le, one_div,
      ← Real.rpow_neg hx.le]
    norm_num
  rw [← hspd]
  exact hsol.2 q hq

/-- Non-vacuity witness for `eulerRankTwo_isOneDimWaveSolutionOn`: concrete non-constant rank-2
solution for $u_{tt} = x^{8/5} u_{xx}$ on $\mathbb{R} \times (0, \infty)$ built from
$T(z) = z^3$, $X(z) = 0$. -/
theorem eulerRankTwo_nonvacuous :
    let a : ℝ → ℝ := fun x ↦ 5 * x ^ ((1 : ℝ) / 5)
    let A : ℝ → ℝ := fun _ ↦ 3
    let A₁ : ℝ → ℝ := fun x ↦ -15 * x ^ ((1 : ℝ) / 5)
    let A₂ : ℝ → ℝ := fun x ↦ 25 * x ^ ((2 : ℝ) / 5)
    let T : ℝ → ℝ := fun z ↦ z ^ 3
    let u := rankTwoAnsatz a A A₁ A₂ T (fun _ ↦ 0)
    IsOneDimWaveSolutionOn (fun x ↦ x ^ ((8 : ℝ) / 5)) u (univ ×ˢ Ioi 0) ∧
      u 0 1 ≠ u 1 1 := by
  dsimp only
  have hT : ContDiff ℝ 4 (fun z : ℝ ↦ z ^ 3) := by fun_prop
  refine ⟨eulerRankTwo_isOneDimWaveSolutionOn _ _ hT contDiff_const, ?_⟩
  have hd1 : deriv (fun z : ℝ ↦ z ^ 3) = fun z ↦ 3 * z ^ 2 := funext fun z ↦
    (((hasDerivAt_id' z).pow 3).congr_deriv (by ring)).deriv
  have hd2 : deriv (fun z : ℝ ↦ 3 * z ^ 2) = fun z ↦ 6 * z := funext fun z ↦
    ((((hasDerivAt_id' z).pow 2).const_mul 3).congr_deriv (by ring)).deriv
  simp only [rankTwoAnsatz_apply, hd1, hd2, deriv_const', Real.one_rpow]
  norm_num

end EulerRankTwoSolution

end Papers.arxiv_2410_13197
