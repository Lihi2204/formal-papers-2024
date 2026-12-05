module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prachi Prajna Dash, Jugal Kishore Prajapat,
   Naveen Kumari, "Radii for sections of functions convex in one direction", arXiv:2406.13328,
   https://arxiv.org/abs/2406.13328. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2406_13328.Defs

import PaperLib.Analysis.UnivalentFunctions.Rogosinski
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp Coefficient Bounds for the Class $\mathcal{G}(\alpha)$

Sharp Taylor coefficient bounds for normalized locally univalent functions in the class
$\mathcal{G}(\alpha)$ (`InClassGAlpha α f`) via Clunie's jacking method, together with the
radial-integral extremal family $f_{n,\alpha}$ attaining equality for every $n \ge 2$ and
$\alpha > 0$, and an explicit counterexample showing that the bound fails when $\alpha > 2$.

## Main declarations

- `Papers.arxiv_2406_13328.norm_taylorCoeffZero_le`: for `f ∈ InClassGAlpha α` with `α ≤ 2`
  and `2 ≤ n`, `‖Complex.taylorCoeffZero f n‖ ≤ α / (n * (n - 1))`.
- `Papers.arxiv_2406_13328.norm_taylorCoeffZero_le_inClassG`: specialization to `InClassG`
  (`α = 1`), giving `‖Complex.taylorCoeffZero f n‖ ≤ 1 / (n * (n - 1))` for `2 ≤ n`.
- `Papers.arxiv_2406_13328.extremalN`, `Papers.arxiv_2406_13328.deriv_extremalN`,
  `Papers.arxiv_2406_13328.inClassGAlpha_extremalN`,
  `Papers.arxiv_2406_13328.taylorCoeffZero_extremalN`,
  `Papers.arxiv_2406_13328.norm_taylorCoeffZero_extremalN`,
  `Papers.arxiv_2406_13328.exists_inClassGAlpha_norm_taylorCoeffZero_eq`: the extremal
  function $f_{n,\alpha}(z) = \int_0^1 z (1 - (tz)^{n-1})^{\alpha/(n-1)}\,\mathrm{d}t$ in
  $\mathcal{G}(\alpha)$ with $f_{n,\alpha}'(z) = (1 - z^{n-1})^{\alpha/(n-1)}$ and
  $|a_n(f_{n,\alpha})| = \alpha / (n(n-1))$.
- `Papers.arxiv_2406_13328.taylorCoeffZero_extremalTwo_three`,
  `Papers.arxiv_2406_13328.not_norm_taylorCoeffZero_le_extremalTwo_three`: for `α = 3 > 2`,
  `extremalTwo 3 ∈ InClassGAlpha 3` has `a_3 = 1 > 3 / (3 * 2) = 1 / 2`.

## Source correspondence

In `maing.tex`:
- Section 2, Lemma 2.1 (`\label{lemma2.1}`, `maing.tex:100-105`):
  `norm_taylorCoeffZero_le`, `norm_taylorCoeffZero_le_inClassG`, `extremalN`,
  `deriv_extremalN`, `inClassGAlpha_extremalN`, `taylorCoeffZero_extremalN`,
  `norm_taylorCoeffZero_extremalN`, `exists_inClassGAlpha_norm_taylorCoeffZero_eq`.

## Formalization Notes

In `maing.tex` (`arXiv:2406.13328v1`, Lemma 2.1), the coefficient inequality
$|a_n| \le \alpha / (n(n-1))$ ($n \ge 2$) is stated for $f \in \mathcal{G}(\alpha)$ without
restricting $\alpha \le 2$ (whereas the original
theorem of Obradović, Ponnusamy, and Wirths requires $0 < \alpha \le 2$, and all section-radius
theorems in Section 3 of `arXiv:2406.13328v1` restrict to $\alpha \in (0, 1]$). For $\alpha = 3$
and $n = 3$, the function $f_{2,3}(z) = (1 - (1 - z)^4)/4 = z - \frac{3}{2}z^2 + z^3 -
\frac{1}{4}z^4$ belongs to $\mathcal{G}(3)$ (`inClassGAlpha_extremalTwo`), yet $|a_3| = 1 >
3/(3 \cdot 2) = 1/2$ (`not_norm_taylorCoeffZero_le_extremalTwo_three`). The sharp inequality is
proved under its exact validity hypothesis `α ≤ 2` (`norm_taylorCoeffZero_le`).
-/

public section

open Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2406_13328

/-! ### 1. Internal Taylor-series and Clunie-method helpers -/

section Helpers

private lemma taylorCoeffZero_deriv (f : ℂ → ℂ) (m : ℕ) :
    Complex.taylorCoeffZero (deriv f) m =
      ((m + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (m + 1) := by
  have hm : ((m + 1).factorial : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, iteratedDeriv_succ', hm,
    ← mul_div_assoc, mul_div_mul_left _ _ hne]

private lemma taylorCoeffZero_deriv_deriv (f : ℂ → ℂ) (m : ℕ) :
    Complex.taylorCoeffZero (deriv (deriv f)) m =
      ((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (m + 2) := by
  rw [taylorCoeffZero_deriv (deriv f) m, taylorCoeffZero_deriv f (m + 1)]; ring

private lemma taylorCoeffZero_id_mul_succ {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (m : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ z * g z) (m + 1) = Complex.taylorCoeffZero g m := by
  let a : ℕ → ℂ := fun k ↦ match k with | 0 => 0 | j + 1 => Complex.taylorCoeffZero g j
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * z ^ k) (z * g z) := fun z hz ↦ by
    rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, a, zero_mul, sub_zero]
    exact ((Complex.hasSum_taylorCoeffZero_mul_pow hg hz).mul_left z).congr_fun fun j ↦ by
      rw [pow_succ']; ring
  simpa [a] using Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum (m + 1)

private lemma taylorCoeffZero_mul_deriv_deriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (m : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ z * deriv (deriv f) z) m =
      ((m + 1 : ℕ) : ℂ) * (m : ℂ) * Complex.taylorCoeffZero f (m + 1) := by
  rcases m with _ | j
  · simp [Complex.taylorCoeffZero_zero]
  · rw [taylorCoeffZero_id_mul_succ ((hf.deriv isOpen_ball).deriv isOpen_ball) j,
      taylorCoeffZero_deriv_deriv f j]

private lemma taylorCoeffZero_sub_on_ball {f₁ f₂ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1))
    (hf₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1)) (m : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ f₁ z - f₂ z) m =
      Complex.taylorCoeffZero f₁ m - Complex.taylorCoeffZero f₂ m :=
  Complex.taylorCoeffZero_eq_of_hasSum_on_ball (f := fun z ↦ f₁ z - f₂ z)
    (a := fun k ↦ Complex.taylorCoeffZero f₁ k - Complex.taylorCoeffZero f₂ k)
    (fun _ hz ↦ ((Complex.hasSum_taylorCoeffZero_mul_pow hf₁ hz).sub
      (Complex.hasSum_taylorCoeffZero_mul_pow hf₂ hz)).congr_fun fun _ ↦ by ring) m

private lemma taylorCoeffZero_const_mul_on_ball (c : ℂ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (m : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ c * g z) m = c * Complex.taylorCoeffZero g m :=
  Complex.taylorCoeffZero_eq_of_hasSum_on_ball (f := fun z ↦ c * g z)
    (a := fun k ↦ c * Complex.taylorCoeffZero g k)
    (fun _ hz ↦ ((Complex.hasSum_taylorCoeffZero_mul_pow hg hz).mul_left c).congr_fun
      fun _ ↦ by ring) m

private lemma taylorCoeffZero_clunieRhs {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (α : ℝ) (m : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ z * deriv (deriv f) z - (α : ℂ) * deriv f z) m =
      ((m + 1 : ℕ) : ℂ) * ((m : ℂ) - (α : ℂ)) * Complex.taylorCoeffZero f (m + 1) := by
  have hd1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) := hf.deriv isOpen_ball
  have hdL : DifferentiableOn ℂ (fun z ↦ z * deriv (deriv f) z) (Metric.ball 0 1) :=
    differentiableOn_id.mul (hd1.deriv isOpen_ball)
  have hdR : DifferentiableOn ℂ (fun z ↦ (α : ℂ) * deriv f z) (Metric.ball 0 1) :=
    hd1.const_mul (α : ℂ)
  rw [taylorCoeffZero_sub_on_ball hdL hdR m, taylorCoeffZero_mul_deriv_deriv hf m,
    taylorCoeffZero_const_mul_on_ball (α : ℂ) hd1 m, taylorCoeffZero_deriv f m]; ring

private lemma differentiableOn_dslope_ball_one {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    DifferentiableOn ℂ (dslope g 0) (Metric.ball 0 1) :=
  (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hg

private lemma eq_add_mul_dslope_zero_aux (g : ℂ → ℂ) (z : ℂ) :
    g z = g 0 + z * dslope g 0 z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [dslope_of_ne _ hz, slope_def_field, sub_zero, mul_div_cancel₀ _ hz, add_sub_cancel]

private lemma taylorCoeffZero_dslope_zero_aux {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (k : ℕ) :
    Complex.taylorCoeffZero (dslope g 0) k = Complex.taylorCoeffZero g (k + 1) := by
  let a : ℕ → ℂ := fun n ↦ match n with
    | 0 => g 0
    | m + 1 => Complex.taylorCoeffZero (dslope g 0) m
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ a n * z ^ n) (g z) := fun z hz ↦ by
    rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, a, pow_zero, mul_one]
    rw [← eq_sub_of_add_eq' (eq_add_mul_dslope_zero_aux g z).symm]
    exact ((Complex.hasSum_taylorCoeffZero_mul_pow
      (differentiableOn_dslope_ball_one hg) hz).mul_left z).congr_fun fun m ↦ by
      rw [pow_succ']; ring
  exact (Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum (k + 1)).symm

private lemma exists_differentiableOn_taylor_remainder_aux {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (M : ℕ) :
    ∃ R : ℂ → ℂ, DifferentiableOn ℂ R (Metric.ball 0 1) ∧
      ∀ w : ℂ, g w =
        (∑ k ∈ Finset.range (M + 1), Complex.taylorCoeffZero g k * w ^ k) +
          w ^ (M + 1) * R w := by
  induction M generalizing g with
  | zero =>
    exact ⟨dslope g 0, differentiableOn_dslope_ball_one hg,
      fun w ↦ by simpa using eq_add_mul_dslope_zero_aux g w⟩
  | succ m ih =>
    obtain ⟨Rm, hRm, hdecomp⟩ := ih (differentiableOn_dslope_ball_one hg)
    refine ⟨Rm, hRm, fun w ↦ ?_⟩
    rw [eq_add_mul_dslope_zero_aux g w, hdecomp w, Finset.sum_range_succ' _ (m + 1), pow_zero,
      mul_one, Complex.taylorCoeffZero_zero, mul_add, Finset.mul_sum]
    have hsum_eq :
        (∑ x ∈ Finset.range (m + 1), w * (Complex.taylorCoeffZero (dslope g 0) x * w ^ x)) =
          ∑ k ∈ Finset.range (m + 1), Complex.taylorCoeffZero g (k + 1) * w ^ (k + 1) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [taylorCoeffZero_dslope_zero_aux hg k, pow_succ']; ring
    rw [hsum_eq, pow_succ']; ring

private lemma taylorCoeffZero_eq_of_eqOn_add_pow_mul_aux {f₁ f₂ H : ℂ → ℂ}
    (hf₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1))
    (hH : DifferentiableOn ℂ H (Metric.ball 0 1))
    {m : ℕ} (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, f₁ z = f₂ z + z ^ m * H z) :
    ∀ k < m, Complex.taylorCoeffZero f₁ k = Complex.taylorCoeffZero f₂ k := by
  intro k hk
  let b : ℕ → ℂ := fun j ↦ if j < m then 0 else Complex.taylorCoeffZero H (j - m)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun j : ℕ ↦ (Complex.taylorCoeffZero f₂ j + b j) * z ^ j) (f₁ z) := fun z hz ↦ by
    have hb : HasSum (fun j : ℕ ↦ b j * z ^ j) (z ^ m * H z) := by
      rw [← hasSum_nat_add_iff' m]
      have hvan : ∑ j ∈ Finset.range m, b j * z ^ j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [b, Finset.mem_range.mp hj]
      rw [hvan, sub_zero]
      exact ((Complex.hasSum_taylorCoeffZero_mul_pow hH hz).mul_left (z ^ m)).congr_fun fun j ↦ by
        have hlt : ¬ j + m < m := by omega
        have hsub : j + m - m = j := by omega
        simp only [b, hlt, ↓reduceIte, hsub, pow_add]; ring
    rw [heq z hz]
    exact ((Complex.hasSum_taylorCoeffZero_mul_pow hf₂ hz).add hb).congr_fun fun _ ↦ by ring
  simpa [b, hk] using Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum k

private lemma taylorCoeffZero_sum_mul_pow_aux (c : ℕ → ℂ) (M k : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ ∑ j ∈ Finset.range (M + 1), c j * z ^ j) k =
      if k ≤ M then c k else 0 := by
  let a : ℕ → ℂ := fun j ↦ if j ≤ M then c j else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun j : ℕ ↦ a j * z ^ j) (∑ j ∈ Finset.range (M + 1), c j * z ^ j) := fun z _ ↦ by
    have hsum_eq : (∑ j ∈ Finset.range (M + 1), a j * z ^ j) =
        ∑ j ∈ Finset.range (M + 1), c j * z ^ j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [a, Nat.le_of_lt_succ (Finset.mem_range.mp hj)]
    rw [← hsum_eq]
    refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
    have hgt : ¬ j ≤ M := fun hle ↦ hj (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    simp [a, hgt]
  exact Complex.taylorCoeffZero_eq_of_hasSum_on_ball
    (f := fun z ↦ ∑ j ∈ Finset.range (M + 1), c j * z ^ j) (a := a) hsum k

private lemma circleSquareMean_mono_on_ball {f g : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hle : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖f z‖ ≤ ‖g z‖) :
    Complex.circleSquareMean f r ≤ Complex.circleSquareMean g r := by
  have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0]; exact hr1
  have hcont_f : Continuous (fun θ : ℝ ↦ ‖f (circleMap 0 r θ)‖ ^ 2) :=
    ((hf.continuousOn.comp_continuous (continuous_circleMap 0 r) hmem).norm).pow 2
  have hcont_g : Continuous (fun θ : ℝ ↦ ‖g (circleMap 0 r θ)‖ ^ 2) :=
    ((hg.continuousOn.comp_continuous (continuous_circleMap 0 r) hmem).norm).pow 2
  rw [Complex.circleSquareMean_def, Complex.circleSquareMean_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
  refine intervalIntegral.integral_mono_on (by positivity)
    (hcont_f.intervalIntegrable 0 (2 * Real.pi))
    (hcont_g.intervalIntegrable 0 (2 * Real.pi)) fun θ _ ↦ ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (hle _ (circleMap_mem_sphere 0 hr0 θ)) 2

private lemma isNormalizedCaratheodory_clunieAux {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f) :
    Complex.IsNormalizedCaratheodory
      (fun z ↦ 1 - (2 / (α : ℂ)) * (z * deriv (deriv f) z / deriv f z)) := by
  have hα : 0 < α := hf.alpha_pos
  have hdf : DifferentiableOn ℂ f (Metric.ball 0 1) := hf.isNormalizedAnalytic.differentiableOn
  have hd1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) := hdf.deriv isOpen_ball
  have hd2 : DifferentiableOn ℂ (deriv (deriv f)) (Metric.ball 0 1) := hd1.deriv isOpen_ball
  have hdiff : DifferentiableOn ℂ
      (fun z ↦ 1 - (2 / (α : ℂ)) * (z * deriv (deriv f) z / deriv f z)) (Metric.ball 0 1) :=
    (differentiableOn_const 1).sub
      (((differentiableOn_id.mul hd2).div hd1 fun _ hz ↦ hf.deriv_ne_zero hz).const_mul
        (2 / (α : ℂ)))
  rw [Complex.isNormalizedCaratheodory_iff, Complex.isCaratheodoryOnDisc_iff]
  refine ⟨⟨hdiff, fun z hz ↦ ?_⟩, by simp⟩
  have hlt := hf.re_one_add_mul_deriv_div_lt hz
  have hre_q : (z * deriv (deriv f) z / deriv f z).re < α / 2 := by
    simp only [Complex.add_re, Complex.one_re] at hlt; linarith
  have h2α : (2 : ℂ) / (α : ℂ) = (((2 / α : ℝ) : ℂ)) := by push_cast; rfl
  rw [h2α]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hmul : (2 / α) * (z * deriv (deriv f) z / deriv f z).re < (2 / α) * (α / 2) :=
    mul_lt_mul_of_pos_left hre_q (div_pos zero_lt_two hα)
  have hcancel : (2 / α) * (α / 2) = 1 := by field_simp [hα.ne']
  linarith

end Helpers

/-! ### 2. Sharp coefficient bound for $\mathcal{G}(\alpha)$ (`α ≤ 2`) -/

section CoeffBound

/-- **Sharp Taylor coefficient bound for $\mathcal{G}(\alpha)$**: if `f ∈ InClassGAlpha α` with
`α ≤ 2`, then for every `n ≥ 2`, `‖Complex.taylorCoeffZero f n‖ ≤ α / (n * (n - 1))`. -/
theorem norm_taylorCoeffZero_le {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f) (hα : α ≤ 2)
    {n : ℕ} (hn : 2 ≤ n) :
    ‖Complex.taylorCoeffZero f n‖ ≤ α / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hα_pos : 0 < α := hf.alpha_pos
  have hdf : DifferentiableOn ℂ f (Metric.ball 0 1) := hf.isNormalizedAnalytic.differentiableOn
  have hd1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) := hdf.deriv isOpen_ball
  let P : ℂ → ℂ := fun z ↦ 1 - (2 / (α : ℂ)) * (z * deriv (deriv f) z / deriv f z)
  obtain ⟨hω_diff, hω0, hω_norm, hP_eq⟩ :=
    (isNormalizedCaratheodory_clunieAux hf).cayleySchwarzMap_spec
  let ω : ℂ → ℂ := Complex.cayleySchwarzMap P
  let L : ℂ → ℂ := fun z ↦ z * deriv (deriv f) z
  let F : ℂ → ℂ := fun z ↦ z * deriv (deriv f) z - (α : ℂ) * deriv f z
  have hL_diff : DifferentiableOn ℂ L (Metric.ball 0 1) :=
    differentiableOn_id.mul (hd1.deriv isOpen_ball)
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) := hL_diff.sub (hd1.const_mul (α : ℂ))
  have hclunie : ∀ z ∈ Metric.ball (0 : ℂ) 1, L z = ω z * F z := fun z hz ↦ by
    have hω_lt : ‖ω z‖ < 1 := (hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)
    have h1ω : 1 - ω z ≠ 0 := fun h0 ↦ by
      rw [(sub_eq_zero.mp h0).symm, norm_one] at hω_lt; exact lt_irrefl 1 hω_lt
    have hdfz : deriv f z ≠ 0 := hf.deriv_ne_zero hz
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
    have hPz : P z = (1 + ω z) / (1 - ω z) := hP_eq z hz
    dsimp only [P, L, F] at hPz ⊢; field_simp [h1ω, hdfz, hαc] at hPz
    linear_combination -hPz / 2
  let M : ℕ := n - 2
  have hnM : M + 2 = n := by omega
  let c : ℕ → ℂ := Complex.taylorCoeffZero F
  let H : ℂ → ℂ := fun z ↦ ∑ m ∈ Finset.range (M + 1), c m * z ^ m
  have hH_diff : Differentiable ℂ H := fun _ ↦
    DifferentiableAt.fun_sum fun m _ ↦ (differentiableAt_id.pow m).const_mul (c m)
  obtain ⟨R, hR_diff, hF_decomp⟩ := exists_differentiableOn_taylor_remainder_aux hF_diff M
  let G : ℂ → ℂ := fun z ↦ ω z * H z
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) := hω_diff.mul hH_diff.differentiableOn
  have hLG_decomp : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      L z = G z + z ^ (M + 2) * (dslope ω 0 z * R z) := fun z hz ↦ by
    have hωz : ω z = z * dslope ω 0 z := by
      have h := eq_add_mul_dslope_zero_aux ω z
      have h0 : ω 0 = 0 := hω0
      rw [h0, zero_add] at h; exact h
    rw [hclunie z hz, hF_decomp z]; dsimp only [G]; rw [mul_add, hωz, pow_succ']; ring
  have hcoeff_eq : ∀ m ∈ Finset.range (M + 2),
      Complex.taylorCoeffZero L m = Complex.taylorCoeffZero G m := fun m hm ↦
    taylorCoeffZero_eq_of_eqOn_add_pow_mul_aux hG_diff
      ((differentiableOn_dslope_ball_one hω_diff).mul hR_diff) hLG_decomp m
      (Finset.mem_range.mp hm)
  have hc0_norm : ‖c 0‖ ^ 2 = α ^ 2 := by
    have hc0 : c 0 = -(α : ℂ) := by
      dsimp only [c, F]
      rw [taylorCoeffZero_clunieRhs hdf α 0, Complex.taylorCoeffZero_one,
        hf.isNormalizedAnalytic.deriv_zero]; simp
    rw [hc0, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hterm_le : ∀ j : ℕ, ‖c (j + 1)‖ ^ 2 ≤ ‖Complex.taylorCoeffZero L (j + 1)‖ ^ 2 := fun j ↦ by
    have hc_eq : c (j + 1) =
        ((j + 2 : ℕ) : ℂ) * (((j + 1 : ℕ) : ℂ) - (α : ℂ)) *
          Complex.taylorCoeffZero f (j + 2) := by
      simpa [c, F, Nat.add_assoc] using taylorCoeffZero_clunieRhs hdf α (j + 1)
    have hL_eq : Complex.taylorCoeffZero L (j + 1) =
        ((j + 2 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (j + 2) := by
      simpa [L, Nat.add_assoc] using taylorCoeffZero_mul_deriv_deriv hdf (j + 1)
    have hsub_real : (((j + 1 : ℕ) : ℂ) - (α : ℂ)) = ((((j + 1 : ℕ) : ℝ) - α : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hc_eq, hL_eq, hsub_real]
    simp only [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs]
    have hm_ge : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    have hsq_le : (((j + 1 : ℕ) : ℝ) - α) ^ 2 ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)) (sq_nonneg _)
  have hrad_bound : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ‖Complex.taylorCoeffZero L (M + 1)‖ ^ 2 * r ^ (2 * (M + 1)) ≤ α ^ 2 := by
    intro r ⟨hr0, hr1⟩
    have hparseval :=
      Complex.sum_norm_taylorCoeffZero_sq_mul_pow_le_circleSquareMean hG_diff hr0.le hr1 (M + 1)
    have hsum_L : (∑ m ∈ Finset.range (M + 2), ‖Complex.taylorCoeffZero L m‖ ^ 2 * r ^ (2 * m)) =
        ∑ m ∈ Finset.range (M + 2), ‖Complex.taylorCoeffZero G m‖ ^ 2 * r ^ (2 * m) :=
      Finset.sum_congr rfl fun m hm ↦ by rw [hcoeff_eq m hm]
    have hG_le_H : Complex.circleSquareMean G r ≤ Complex.circleSquareMean H r := by
      refine circleSquareMean_mono_on_ball hG_diff hH_diff.differentiableOn hr0.le hr1
        fun z hz ↦ ?_
      have hzb : z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hr1
      have hω1 : ‖ω z‖ ≤ 1 :=
        (hω_norm z hzb).trans ((mem_sphere_zero_iff_norm.mp hz).le.trans hr1.le)
      dsimp only [G]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hω1
    have hH_eq : Complex.circleSquareMean H r =
        ∑ m ∈ Finset.range (M + 1), ‖c m‖ ^ 2 * r ^ (2 * m) :=
      Complex.circleSquareMean_sum_mul_pow c M hr0.le
    have hineq : (∑ m ∈ Finset.range (M + 2), ‖Complex.taylorCoeffZero L m‖ ^ 2 * r ^ (2 * m)) ≤
        ∑ m ∈ Finset.range (M + 1), ‖c m‖ ^ 2 * r ^ (2 * m) := by linarith [hparseval, hG_le_H]
    rw [Finset.sum_range_succ _ (M + 1), Finset.sum_range_succ' _ M,
      Finset.sum_range_succ' _ M] at hineq
    have hL0 : ‖Complex.taylorCoeffZero L 0‖ ^ 2 * r ^ (2 * 0) = 0 := by
      simp [L, Complex.taylorCoeffZero_zero]
    have hc0_r : ‖c 0‖ ^ 2 * r ^ (2 * 0) = α ^ 2 := by simp [hc0_norm]
    have hrest : (∑ j ∈ Finset.range M, ‖c (j + 1)‖ ^ 2 * r ^ (2 * (j + 1))) ≤
        ∑ j ∈ Finset.range M, ‖Complex.taylorCoeffZero L (j + 1)‖ ^ 2 * r ^ (2 * (j + 1)) :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (hterm_le j) (pow_nonneg hr0.le _)
    linarith
  have htend : Tendsto
      (fun r : ℝ ↦ ‖Complex.taylorCoeffZero L (M + 1)‖ ^ 2 * r ^ (2 * (M + 1)))
      (𝓝[<] (1 : ℝ)) (𝓝 (‖Complex.taylorCoeffZero L (M + 1)‖ ^ 2)) := by
    have hcont : Continuous
        (fun r : ℝ ↦ ‖Complex.taylorCoeffZero L (M + 1)‖ ^ 2 * r ^ (2 * (M + 1))) :=
      continuous_const.mul (continuous_pow (2 * (M + 1)))
    simpa using (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hsq_top : ‖Complex.taylorCoeffZero L (M + 1)‖ ^ 2 ≤ α ^ 2 :=
    le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hrad_bound)
  have hnorm_top : ‖Complex.taylorCoeffZero L (M + 1)‖ ≤ α := by
    have h1 := Real.sqrt_le_sqrt hsq_top
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hα_pos.le] at h1; exact h1
  have htop_eq : ‖Complex.taylorCoeffZero L (M + 1)‖ =
      ((n : ℝ) * ((n : ℝ) - 1)) * ‖Complex.taylorCoeffZero f n‖ := by
    have hLM : Complex.taylorCoeffZero L (M + 1) =
        (n : ℂ) * (((M + 1 : ℕ) : ℂ)) * Complex.taylorCoeffZero f n := by
      simpa [L, hnM] using taylorCoeffZero_mul_deriv_deriv hdf (M + 1)
    have hM_real : ((M + 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have hsub : M + 1 = n - 1 := by omega
      rw [hsub, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hLM, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, hM_real]
  rw [htop_eq] at hnorm_top
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (le_div_iff₀' (by nlinarith)).mpr hnorm_top

/-- Specialization of the sharp coefficient bound to $\mathcal{G} = \mathcal{G}(1)$: for
`f ∈ InClassG` and `2 ≤ n`, `‖Complex.taylorCoeffZero f n‖ ≤ 1 / (n * (n - 1))`. -/
theorem norm_taylorCoeffZero_le_inClassG {f : ℂ → ℂ} (hf : InClassG f) {n : ℕ} (hn : 2 ≤ n) :
    ‖Complex.taylorCoeffZero f n‖ ≤ 1 / ((n : ℝ) * ((n : ℝ) - 1)) :=
  norm_taylorCoeffZero_le hf (by norm_num) hn

end CoeffBound

/-! ### 3. Extremal functions $f_{n,\alpha}$ attaining the bound -/

section ExtremalN

/-- The radial-integral extremal function
$f_{n,\alpha}(z) = \int_0^1 z (1 - (tz)^{n-1})^{\alpha/(n-1)}\,\mathrm{d}t$ in
$\mathcal{G}(\alpha)$, satisfying $f_{n,\alpha}'(z) = (1 - z^{n-1})^{\alpha/(n-1)}$ and
$|a_n(f_{n,\alpha})| = \alpha / (n(n-1))$ for `n ≥ 2` and `α > 0`. -/
noncomputable def extremalN (n : ℕ) (α : ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1,
    z * (1 - ((t : ℂ) * z) ^ (n - 1)) ^ (((α / ((n : ℝ) - 1) : ℝ) : ℂ))

theorem extremalN_def (n : ℕ) (α : ℝ) :
    extremalN n α = fun z ↦
      ∫ t in (0 : ℝ)..1,
        z * (1 - ((t : ℂ) * z) ^ (n - 1)) ^ (((α / ((n : ℝ) - 1) : ℝ) : ℂ)) := by
  rfl

@[simp, grind =]
theorem extremalN_apply (n : ℕ) (α : ℝ) (z : ℂ) :
    extremalN n α z =
      ∫ t in (0 : ℝ)..1,
        z * (1 - ((t : ℂ) * z) ^ (n - 1)) ^ (((α / ((n : ℝ) - 1) : ℝ) : ℂ)) := by
  rfl

private lemma extremalN_zero (n : ℕ) (α : ℝ) : extremalN n α 0 = 0 := by simp [extremalN_apply]

private lemma hasDerivAt_integral_radial {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun w ↦ ∫ t in (0 : ℝ)..1, w * g ((t : ℂ) * w)) (g z) z := by
  obtain ⟨F₀, hF₀⟩ := hg.isExactOn_ball
  have heq : Set.EqOn (fun w ↦ ∫ t in (0 : ℝ)..1, w * g ((t : ℂ) * w))
      (fun w ↦ F₀ w - F₀ 0) (Metric.ball 0 1) := fun w hw ↦ by
    have hmem : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (t : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt (mem_ball_zero_iff.mp hw)
    have hderiv_t : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ F₀ ((s : ℂ) * w)) (w * g ((t : ℂ) * w)) t := fun t ht ↦ by
      have hγ : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t :=
        (((hasDerivAt_id t).ofReal_comp).mul_const w).congr_deriv (one_mul w)
      exact ((hF₀ _ (hmem t ht)).scomp t hγ).congr_deriv (Complex.real_smul .. ▸ rfl)
    have hmap : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * w) (Set.uIcc 0 1) :=
      Complex.continuous_ofReal.continuousOn.mul continuousOn_const
    have hcont : ContinuousOn (fun t : ℝ ↦ w * g ((t : ℂ) * w)) (Set.uIcc 0 1) :=
      continuousOn_const.mul (hg.continuousOn.comp hmap hmem)
    dsimp only
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t hcont.intervalIntegrable]; simp
  exact ((hF₀ z hz).sub_const (F₀ 0)).congr_of_eventuallyEq
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz))

private lemma pow_mem_ball_zero_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {m : ℕ}
    (hm : 1 ≤ m) : z ^ m ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega)

private lemma differentiableOn_extremalN_kernel (n : ℕ) (hn : 2 ≤ n) (α : ℝ) :
    DifferentiableOn ℂ
      (fun w : ℂ ↦ (1 - w ^ (n - 1)) ^ (((α / ((n : ℝ) - 1) : ℝ) : ℂ)))
      (Metric.ball 0 1) := fun w hw ↦ by
  have hslit : 1 - w ^ (n - 1) ∈ Complex.slitPlane :=
    Complex.one_sub_mem_slitPlane_iff.mpr
      (Complex.ball_zero_one_subset_slitPlaneOne (pow_mem_ball_zero_one hw (by omega)))
  exact (((hasDerivAt_pow (n - 1) w).const_sub (1 : ℂ)).cpow_const
    hslit).differentiableAt.differentiableWithinAt

private lemma hasDerivAt_extremalN (α : ℝ) {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (extremalN n α)
      ((1 - z ^ (n - 1)) ^ (((α / ((n : ℝ) - 1) : ℝ) : ℂ))) z :=
  hasDerivAt_integral_radial (differentiableOn_extremalN_kernel n hn α) hz

/-- First derivative of `extremalN n α` on `Metric.ball (0 : ℂ) 1` for `2 ≤ n`. -/
theorem deriv_extremalN (α : ℝ) {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (extremalN n α) z =
      (1 - z ^ (n - 1)) ^ (((α / ((n : ℝ) - 1) : ℝ) : ℂ)) :=
  (hasDerivAt_extremalN α hn hz).deriv

private lemma differentiableOn_extremalN (α : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    DifferentiableOn ℂ (extremalN n α) (Metric.ball 0 1) :=
  fun _ hz ↦ (hasDerivAt_extremalN α hn hz).differentiableAt.differentiableWithinAt

private lemma re_div_one_sub_gt_neg_half {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    -(1 / 2 : ℝ) < (w / (1 - w)).re := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1w : 1 - w ≠ 0 := by rw [sub_ne_zero]; rintro rfl; simp at hw1
  have hhalf : (1 / 2 : ℝ) < ((1 - w)⁻¹).re := by
    rw [Complex.inv_re, lt_div_iff₀ (Complex.normSq_pos.mpr h1w)]
    have hnsq_w : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    have hw_sq : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, zero_sub]
    nlinarith
  have hdecomp : w / (1 - w) = (1 - w)⁻¹ - 1 := by field_simp [h1w]; ring
  rw [hdecomp]; simp only [Complex.sub_re, Complex.one_re]; linarith

/-- For every `0 < α` and `2 ≤ n`, the extremal function `extremalN n α` belongs to
`InClassGAlpha α`. -/
theorem inClassGAlpha_extremalN {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) :
    InClassGAlpha α (extremalN n α) := by
  let m : ℕ := n - 1
  have hm : 1 ≤ m := by omega
  let β : ℝ := α / ((n : ℝ) - 1)
  have hd0 : deriv (extremalN n α) 0 = 1 := by
    rw [deriv_extremalN α hn (mem_ball_self one_pos), zero_pow (by omega), sub_zero,
      Complex.one_cpow]
  rw [inClassGAlpha_iff]
  refine ⟨Complex.isNormalizedAnalytic_iff.mpr
    ⟨differentiableOn_extremalN α hn, extremalN_zero n α, hd0⟩, ?_, ?_⟩
  · intro z hz
    rw [deriv_extremalN α hn hz]
    have h1zm : 1 - z ^ m ≠ 0 := by
      rw [sub_ne_zero]; intro heq
      have hlt := mem_ball_zero_iff.mp (pow_mem_ball_zero_one hz hm)
      rw [← heq, norm_one] at hlt; exact lt_irrefl 1 hlt
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl h1zm)
  · intro z hz
    have hzm_ball : z ^ m ∈ Metric.ball (0 : ℂ) 1 := pow_mem_ball_zero_one hz hm
    have h1zm : 1 - z ^ m ≠ 0 := by
      rw [sub_ne_zero]; intro heq
      have hlt := mem_ball_zero_iff.mp hzm_ball
      rw [← heq, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hslit : 1 - z ^ m ∈ Complex.slitPlane :=
      Complex.one_sub_mem_slitPlane_iff.mpr (Complex.ball_zero_one_subset_slitPlaneOne hzm_ball)
    have hev : deriv (extremalN n α) =ᶠ[𝓝 z] fun w ↦ (1 - w ^ m) ^ (β : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact deriv_extremalN α hn hw
    have hd2 : deriv (deriv (extremalN n α)) z =
        (β : ℂ) * (1 - z ^ m) ^ ((β : ℂ) - 1) * (-((m : ℂ) * z ^ (m - 1))) := by
      rw [hev.deriv_eq]
      have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w ^ m) (-((m : ℂ) * z ^ (m - 1))) z := by
        simpa using (hasDerivAt_pow m z).const_sub (1 : ℂ)
      exact (hsub.cpow_const hslit).deriv
    rw [deriv_extremalN α hn hz, hd2]
    change (1 + z * ((β : ℂ) * (1 - z ^ m) ^ ((β : ℂ) - 1) * (-((m : ℂ) * z ^ (m - 1)))) /
        (1 - z ^ m) ^ (β : ℂ)).re < 1 + α / 2
    have hpow_ne : (1 - z ^ m) ^ (β : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h1zm)
    have hpow_split : (1 - z ^ m) ^ ((β : ℂ) - 1) = (1 - z ^ m) ^ (β : ℂ) * (1 - z ^ m)⁻¹ := by
      rw [sub_eq_add_neg (β : ℂ) 1, Complex.cpow_add _ _ h1zm, Complex.cpow_neg_one]
    have hβm : (β : ℂ) * (m : ℂ) = (α : ℂ) := by
      have hm_real : (m : ℝ) = (n : ℝ) - 1 := by
        dsimp only [m]; rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact_mod_cast (show β * (m : ℝ) = α by
        dsimp only [β]; rw [hm_real, div_mul_cancel₀ _ hn1_ne])
    have hz_pow : z * z ^ (m - 1) = z ^ m := by
      conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    have hrat : (1 : ℂ) +
        z * ((β : ℂ) * (1 - z ^ m) ^ ((β : ℂ) - 1) * (-((m : ℂ) * z ^ (m - 1)))) /
          (1 - z ^ m) ^ (β : ℂ) = 1 - (α : ℂ) * (z ^ m / (1 - z ^ m)) := by
      rw [hpow_split]
      calc (1 : ℂ) +
            z * ((β : ℂ) * ((1 - z ^ m) ^ (β : ℂ) * (1 - z ^ m)⁻¹) *
              (-((m : ℂ) * z ^ (m - 1)))) / (1 - z ^ m) ^ (β : ℂ)
          = 1 - ((β : ℂ) * (m : ℂ)) * ((z * z ^ (m - 1)) * (1 - z ^ m)⁻¹) *
              ((1 - z ^ m) ^ (β : ℂ) / (1 - z ^ m) ^ (β : ℂ)) := by ring
        _ = 1 - (α : ℂ) * (z ^ m / (1 - z ^ m)) := by
            rw [hβm, hz_pow, div_self hpow_ne, mul_one, div_eq_mul_inv]
    rw [hrat]
    have hre_div := re_div_one_sub_gt_neg_half hzm_ball
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith

/-- Exact `n`-th Taylor coefficient of `extremalN n α` for `2 ≤ n`:
`Complex.taylorCoeffZero (extremalN n α) n = -(α / (n * (n - 1)))`. -/
theorem taylorCoeffZero_extremalN (α : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    Complex.taylorCoeffZero (extremalN n α) n =
      -((α / ((n : ℝ) * ((n : ℝ) - 1)) : ℝ) : ℂ) := by
  let m : ℕ := n - 1
  have hm : 1 ≤ m := by omega
  have hmn : m + 1 = n := by omega
  let β : ℝ := α / ((n : ℝ) - 1)
  let h : ℂ → ℂ := fun w ↦ (1 - w) ^ (β : ℂ)
  have hh_deriv : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt h (-(β : ℂ) * (1 - w) ^ ((β : ℂ) - 1)) w := fun w hw ↦ by
    have hslit : 1 - w ∈ Complex.slitPlane :=
      Complex.one_sub_mem_slitPlane_iff.mpr (Complex.ball_zero_one_subset_slitPlaneOne hw)
    exact (((hasDerivAt_id' w).const_sub (1 : ℂ)).cpow_const hslit).congr_deriv (by ring)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    fun w hw ↦ (hh_deriv w hw).differentiableAt.differentiableWithinAt
  have hh0 : h 0 = 1 := by simp [h]
  have hhd0 : deriv h 0 = -(β : ℂ) := by simpa using (hh_deriv 0 (mem_ball_self one_pos)).deriv
  obtain ⟨R₁, hR₁_diff, hh_decomp⟩ := exists_differentiableOn_taylor_remainder_aux hh_diff 1
  let Q : ℂ → ℂ := fun z ↦ 1 - (β : ℂ) * z ^ m
  have hQ_diff : DifferentiableOn ℂ Q (Metric.ball 0 1) :=
    (differentiableOn_const 1).sub ((differentiableOn_id.pow m).const_mul (β : ℂ))
  have hRcomp_diff : DifferentiableOn ℂ (fun z ↦ R₁ (z ^ m)) (Metric.ball 0 1) :=
    hR₁_diff.comp (differentiableOn_id.pow m) fun _ hz ↦ pow_mem_ball_zero_one hz hm
  have hd_decomp : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (extremalN n α) z = Q z + z ^ (2 * m) * R₁ (z ^ m) := fun z hz ↦ by
    rw [deriv_extremalN α hn hz]
    change h (z ^ m) = Q z + z ^ (2 * m) * R₁ (z ^ m)
    rw [hh_decomp (z ^ m), Finset.sum_range_succ, Finset.sum_range_one,
      Complex.taylorCoeffZero_zero, Complex.taylorCoeffZero_one, hh0, hhd0]
    dsimp only [Q]; rw [pow_zero, pow_one, ← pow_mul, Nat.mul_comm m 2]; ring
  have hcoeff_m : Complex.taylorCoeffZero (deriv (extremalN n α)) m = -(β : ℂ) := by
    rw [taylorCoeffZero_eq_of_eqOn_add_pow_mul_aux hQ_diff hRcomp_diff hd_decomp m (by omega)]
    let q : ℕ → ℂ := fun k ↦ if k = 0 then 1 else if k = m then -(β : ℂ) else 0
    have hQ_eq : Q = fun z ↦ ∑ k ∈ Finset.range (m + 1), q k * z ^ k := by
      ext z; rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (by omega)]
      have hmid : ∑ k ∈ Finset.Ico 1 m, q k * z ^ k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
          have hkm : k ≠ m := by have := (Finset.mem_Ico.mp hk).2; omega
          simp [q, hk0, hkm]
      have hm0 : m ≠ 0 := by omega
      simp only [q, ↓reduceIte, pow_zero, mul_one, hmid, add_zero, hm0]; ring
    have hm0 : m ≠ 0 := by omega
    rw [hQ_eq, taylorCoeffZero_sum_mul_pow_aux q m m]; simp [q, hm0]
  have hrel := taylorCoeffZero_deriv (extremalN n α) m
  rw [hmn] at hrel; rw [hrel] at hcoeff_m
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : Complex.taylorCoeffZero (extremalN n α) n = -(β : ℂ) / (n : ℂ) :=
    eq_div_of_mul_eq hn_ne (by rw [mul_comm]; exact hcoeff_m)
  have hreal : (-β) / (n : ℝ) = -(α / ((n : ℝ) * ((n : ℝ) - 1))) := by
    dsimp only [β]; rw [neg_div, div_div, mul_comm]
  rw [hdiv, ← Complex.ofReal_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_div, hreal,
    Complex.ofReal_neg]

/-- Equality in the coefficient bound for `extremalN n α` (`0 < α`, `2 ≤ n`):
`‖Complex.taylorCoeffZero (extremalN n α) n‖ = α / (n * (n - 1))`. -/
theorem norm_taylorCoeffZero_extremalN {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) :
    ‖Complex.taylorCoeffZero (extremalN n α) n‖ = α / ((n : ℝ) * ((n : ℝ) - 1)) := by
  rw [taylorCoeffZero_extremalN α hn, norm_neg, Complex.norm_real]
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact abs_of_pos (div_pos hα (by nlinarith))

/-- Sharpness of `norm_taylorCoeffZero_le`: for every `α > 0` and `n ≥ 2`, there exists a
function `f ∈ InClassGAlpha α` attaining `‖Complex.taylorCoeffZero f n‖ = α / (n * (n - 1))`. -/
theorem exists_inClassGAlpha_norm_taylorCoeffZero_eq {α : ℝ} (hα : 0 < α) {n : ℕ}
    (hn : 2 ≤ n) :
    ∃ f : ℂ → ℂ, InClassGAlpha α f ∧
      ‖Complex.taylorCoeffZero f n‖ = α / ((n : ℝ) * ((n : ℝ) - 1)) :=
  ⟨extremalN n α, inClassGAlpha_extremalN hα hn, norm_taylorCoeffZero_extremalN hα hn⟩

end ExtremalN

/-! ### 4. Counterexample to the coefficient bound when $\alpha > 2$ -/

section CounterexampleAlphaGtTwo

private lemma extremalTwo_three_eq (z : ℂ) :
    extremalTwo 3 z = z - (3 / 2 : ℂ) * z ^ 2 + z ^ 3 - (1 / 4 : ℂ) * z ^ 4 := by
  rw [extremalTwo_apply]
  have hexp : (1 : ℂ) + ((3 : ℝ) : ℂ) = ((4 : ℕ) : ℂ) := by norm_num
  rw [hexp, Complex.cpow_natCast]; ring

/-- Third Taylor coefficient of `extremalTwo 3`:
`Complex.taylorCoeffZero (extremalTwo 3) 3 = 1`. -/
theorem taylorCoeffZero_extremalTwo_three :
    Complex.taylorCoeffZero (extremalTwo 3) 3 = 1 := by
  let c : ℕ → ℂ := fun k ↦ match k with
    | 1 => 1 | 2 => -(3 / 2 : ℂ) | 3 => 1 | 4 => -(1 / 4 : ℂ) | _ => 0
  have heq : extremalTwo 3 = fun z ↦ ∑ k ∈ Finset.range 5, c k * z ^ k := by
    ext z; rw [extremalTwo_three_eq z]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c]; ring
  rw [heq, taylorCoeffZero_sum_mul_pow_aux c 4 3]; simp [c]

/-- Disproof of the unrestricted coefficient bound for `α = 3 > 2` and `n = 3`:
`extremalTwo 3 ∈ InClassGAlpha 3`, yet `‖a_3(extremalTwo 3)‖ = 1 > 3 / (3 * 2) = 1 / 2`. -/
theorem not_norm_taylorCoeffZero_le_extremalTwo_three :
    InClassGAlpha 3 (extremalTwo 3) ∧
      ¬ (‖Complex.taylorCoeffZero (extremalTwo 3) 3‖ ≤ 3 / ((3 : ℝ) * ((3 : ℝ) - 1))) := by
  refine ⟨inClassGAlpha_extremalTwo (by norm_num), ?_⟩
  rw [taylorCoeffZero_extremalTwo_three, norm_one]; norm_num

end CounterexampleAlphaGtTwo

end Papers.arxiv_2406_13328
