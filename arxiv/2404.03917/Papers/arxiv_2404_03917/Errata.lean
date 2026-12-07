module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Yu. Osipenko, "Recovery of
   differential operators from a noisy Fourier transform", arXiv:2404.03917,
   https://arxiv.org/abs/2404.03917. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03917.FractionalDerivativeL2

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2404_03917.Defs
import Papers.arxiv_2404_03917.FractionalDerivativeLp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Formal Counterexamples to Source Discrepancies in `arXiv:2404.03917`

Machine-checked counterexamples on canonical carriers demonstrating the three mathematical
discrepancies in Section 4 of K. Yu. Osipenko,
*Recovery of differential operators from a noisy Fourier transform* (`arXiv:2404.03917v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Printed admissibility condition Eq. (20) (`main.tex` lines 534 and 697)**:
   Theorem 3 and Corollary 4 print the copy-paste weight
   $\psi_\theta^\eta(\xi)$ from Section 3 instead of
   $\prod_{j=1}^d |\xi_j|^{2\alpha_j} = \|(i\xi)^\alpha\|^2$ used in the proof (`S(\xi)` on
   line 646). `errata_theorem_3_printed_condition_no_multiplier` shows that at $d = 2$,
   $\alpha = (1, 1)$, $\mu = \theta = 2$, $\eta = 2$, $\nu = 3$, $\delta = 1$, and
   $\xi = (1, 1)$, **no** complex value $z = a(\xi) \in \mathbb{C}$ satisfies the printed
   inequality, and `errata_theorem_3_printed_condition_counterexample` exhibits the explicit
   violation for the canonical multiplier.
2. **Printed extremal test function $x_\varepsilon$ (`main.tex` lines 580–604)**:
   In the proof of Theorem 3, the normalizing factor
   $(1 + d\varepsilon^\nu (\delta^2/(2\pi)^d)^{\mu/(2\nu)})^{-1/2}$ uses $\varepsilon^\nu$ and
   exponent $-1/2$ instead of $(1 + d\varepsilon^\mu (\delta^2/(2\pi)^d)^{\mu/(2\nu)})^{-\nu/\mu}$.
   `errata_theorem_3_printed_xEps_fails_admissibility` constructs the printed $x_\varepsilon$
   at $d = 2$, $\alpha = (1, 0)$, $\mu = 1/4$, $\nu = 4$, $\delta = 2\pi$, $\varepsilon = 1/64$
   (satisfying all standing hypotheses $2\nu \ge \mu > 0$, $0 < |\alpha| < \nu$, and the
   line 568 bound on $\varepsilon$) and proves $\|\Lambda_{1/4}^{4/2} x_\varepsilon\|_{L^2}^2 > 1$,
   while `errata_theorem_3_printed_line_594_identity_false` refutes the printed algebraic
   equality on line 594.
3. **Printed $\lambda_2$ formula in Corollary 4 (`main.tex` line 705)**:
   Corollary 4 prints an extraneous factor of $|\alpha|$ in the numerator of $\lambda_2$
   compared to the specialization of Theorem 3 at $\mu = 2\nu$.
   `errata_corollary_4_printed_lambda2_ne` exhibits this discrepancy at $d = 2$,
   $\alpha = (1/2, 0)$, $\nu = 1$, $\delta = 2\pi$, and
   `errata_corollary_4_printed_lambda2_no_multiplier` proves that at $\xi = (1, 0)$, even with
   the repaired symbol weight $\prod_{j=1}^d |\xi_j|^{2\alpha_j}$, **no** complex value
   $z = a(\xi) \in \mathbb{C}$ satisfies the printed admissibility condition with the printed
   $\lambda_2$.

## Main declarations

- `Papers.arxiv_2404_03917.errata_theorem_3_printed_condition_no_multiplier`,
  `Papers.arxiv_2404_03917.errata_theorem_3_printed_condition_counterexample`,
  `Papers.arxiv_2404_03917.printedFracDiffExtremalFourier`,
  `Papers.arxiv_2404_03917.errata_theorem_3_printed_xEps_fails_admissibility`,
  `Papers.arxiv_2404_03917.errata_theorem_3_printed_line_594_identity_false`,
  `Papers.arxiv_2404_03917.printedCor4Lambda2`,
  `Papers.arxiv_2404_03917.errata_corollary_4_printed_lambda2_ne`,
  `Papers.arxiv_2404_03917.errata_corollary_4_printed_lambda2_no_multiplier`.

## Source correspondence

- `main.tex` (`arXiv:2404.03917v1`, Section 4, lines 534 and 697):
  `errata_theorem_3_printed_condition_no_multiplier`,
  `errata_theorem_3_printed_condition_counterexample`.
- `main.tex` (`arXiv:2404.03917v1`, Section 4, lines 580–604):
  `printedFracDiffExtremalFourier`, `errata_theorem_3_printed_xEps_fails_admissibility`,
  `errata_theorem_3_printed_line_594_identity_false`.
- `main.tex` (`arXiv:2404.03917v1`, Section 4, line 705):
  `printedCor4Lambda2`, `errata_corollary_4_printed_lambda2_ne`,
  `errata_corollary_4_printed_lambda2_no_multiplier`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2404_03917

/-! ### Discrepancy 1: Printed Weight $\psi_\theta^\eta(\xi)$ in Eq. (20) (`main.tex` 534, 697) -/

section ErratumPrintedMultiplierCondition

private lemma one_div_add_le_complex_bracket {L1 L2 : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2)
    (z : ℂ) :
    1 / (L1 + L2) ≤ ‖1 - z‖ ^ 2 / L2 + ‖z‖ ^ 2 / L1 := by
  have hden : 0 < L1 + L2 := add_pos hL1 hL2
  have hprod : 0 < L1 * L2 * (L1 + L2) := mul_pos (mul_pos hL1 hL2) hden
  rw [← sub_nonneg]
  have hrew :
      ‖1 - z‖ ^ 2 / L2 + ‖z‖ ^ 2 / L1 - 1 / (L1 + L2) =
      (((L1 + L2) * z.re - L1) ^ 2 + (L1 + L2) ^ 2 * z.im ^ 2) / (L1 * L2 * (L1 + L2)) := by
    have hz1 : ‖1 - z‖ ^ 2 = (1 - z.re) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
        neg_mul]
      ring
    have hz0 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hz1, hz0]
    field_simp [hL1.ne', hL2.ne', hden.ne']
    ring
  rw [hrew]
  exact div_nonneg (by positivity) hprod.le

/-- **Counterexample to Eq. (20) (`main.tex` lines 534 and 697)**: at $d = 2$,
$\alpha = (1, 1)$, $\mu = \theta = 2$, $\eta = 2$, $\nu = 3$, $\delta = 1$ (which satisfy all
hypotheses $2\nu \ge \mu > 0$ and $0 < |\alpha| < \nu$), at $\xi = (1, 1)$ **every** complex
number $z \in \mathbb{C}$ strictly violates the printed inequality ($> 1$). Hence the set of
multipliers $a : \mathbb{R}^2 \to \mathbb{C}$ satisfying the printed Eq. (20) is empty. -/
theorem errata_theorem_3_printed_condition_no_multiplier :
    let d := 2
    let α : Fin 2 → ℝ := ![1, 1]
    let μ : ℝ := 2
    let ν : ℝ := 3
    let δ : ℝ := 1
    let ξ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
    ∀ z : ℂ, 1 < (psiTheta 2 2 ξ) ^ 2 *
      (‖1 - z‖ ^ 2 / (lambda2FracDiff d α μ ν δ * (psiTheta d μ ξ) ^ ν) +
        ‖z‖ ^ 2 / ((2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ)) := by
  intro d α μ ν δ ξ z
  have habs : absAlpha α = 2 := by simp [absAlpha_def, α, Fin.sum_univ_two]; norm_num
  have hψ : psiTheta 2 2 ξ = 2 := by
    have h0 : ξ 0 = 1 := rfl
    have h1 : ξ 1 = 1 := rfl
    change (∑ j : Fin 2, |ξ j| ^ (2 : ℝ)) ^ ((2 : ℝ) / 2) = 2
    simp only [Fin.sum_univ_two, h0, h1, abs_one, Real.one_rpow,
      div_self (two_ne_zero (α := ℝ)), Real.rpow_one]; norm_num
  have hP : alphaProdPow α μ = 1 := by
    have hsub : Finset.univ.filter (fun j : Fin 2 ↦ α j ≠ 0) = Finset.univ := by
      ext j; fin_cases j <;> simp [α]
    rw [alphaProdPow_def, hsub, Fin.prod_univ_two]; norm_num [α]
  have hB : 0 < (2 * Real.pi) ^ d := pow_pos Real.two_pi_pos d
  have hL1_pos : 0 < (2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ := by
    dsimp [d, μ, ν, δ]; rw [lambda1FracDiff_def, habs, hP]; have := Real.two_pi_pos; positivity
  have hL2_base : 0 < lambda2FracDiff d α μ ν δ := by
    dsimp [d, μ, ν, δ]; rw [lambda2FracDiff_def, habs, hP]; have := Real.two_pi_pos; positivity
  set L1 := (2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ
  set L2 := lambda2FracDiff d α μ ν δ * (psiTheta d μ ξ) ^ ν
  have hL2_pos : 0 < L2 := mul_pos hL2_base (by dsimp [d, μ, ν]; rw [hψ]; positivity)
  have hden_pos : 0 < L1 + L2 := add_pos hL1_pos hL2_pos
  have hL1_val : L1 = (1 / 12 : ℝ) * (2 * Real.pi) ^ (4 / 3 : ℝ) := by
    dsimp [L1, d, μ, ν, δ]; rw [lambda1FracDiff_def, habs, hP]
    have hbase : ((2 * Real.pi) ^ (2 : ℕ) / (1 : ℝ) ^ 2) ^ ((2 : ℝ) / 3) =
        (2 * Real.pi) ^ (4 / 3 : ℝ) := by
      rw [one_pow, div_one, ← Real.rpow_natCast (2 * Real.pi) 2, Nat.cast_ofNat,
        ← Real.rpow_mul Real.two_pi_pos.le]; congr 1; norm_num
    have h2pow : (2 : ℝ) ^ (-2 * 2 / 2 : ℝ) = 1 / 4 := by
      rw [show (-2 * 2 / 2 : ℝ) = (-2 : ℤ) by norm_num, Real.rpow_intCast]; norm_num
    rw [hbase, h2pow]; field_simp [Real.two_pi_pos.ne']; norm_num
  have hL2_val : L2 = (4 / 3 : ℝ) * (2 * Real.pi) ^ (-2 / 3 : ℝ) := by
    dsimp [L2, d, μ, ν, δ]; rw [lambda2FracDiff_def, habs, hP, hψ]
    have hbase : ((2 * Real.pi) ^ (2 : ℕ) / (1 : ℝ) ^ 2) ^ ((2 : ℝ) / 3 - 1) =
        (2 * Real.pi) ^ (-2 / 3 : ℝ) := by
      rw [one_pow, div_one, ← Real.rpow_natCast (2 * Real.pi) 2, Nat.cast_ofNat,
        ← Real.rpow_mul Real.two_pi_pos.le]; congr 1; norm_num
    have h2pow : (2 : ℝ) ^ (-2 * 2 / 2 + 1 : ℝ) = 1 / 2 := by
      rw [show (-2 * 2 / 2 + 1 : ℝ) = (-1 : ℤ) by norm_num, Real.rpow_intCast]; norm_num
    rw [hbase, h2pow]; ring
  have hL1_lt : L1 < 4 / 3 := by
    rw [hL1_val]
    have hrpow_lt := Real.rpow_lt_rpow Real.two_pi_pos.le
      (show 2 * Real.pi < 8 by linarith [Real.pi_lt_four]) (by norm_num : (0 : ℝ) < 4 / 3)
    have h8_val : (8 : ℝ) ^ (4 / 3 : ℝ) = 16 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
        Nat.cast_ofNat, ← Real.rpow_mul (by norm_num),
        show (3 : ℝ) * (4 / 3 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    linarith
  have hL2_lt : L2 < 4 / 3 := by
    rw [hL2_val]
    have hrpow_lt := Real.rpow_lt_one_of_one_lt_of_neg
      (show 1 < 2 * Real.pi by linarith [Real.two_le_pi]) (by norm_num : (-2 / 3 : ℝ) < 0)
    linarith
  have hmin : 4 / (L1 + L2) ≤ (psiTheta 2 2 ξ) ^ 2 * (‖1 - z‖ ^ 2 / L2 + ‖z‖ ^ 2 / L1) := by
    rw [hψ]
    calc
      4 / (L1 + L2) = (2 : ℝ) ^ 2 * (1 / (L1 + L2)) := by ring
      _ ≤ (2 : ℝ) ^ 2 * (‖1 - z‖ ^ 2 / L2 + ‖z‖ ^ 2 / L1) :=
            mul_le_mul_of_nonneg_left (one_div_add_le_complex_bracket hL1_pos hL2_pos z)
              (by positivity)
  have h1_lt : 1 < 4 / (L1 + L2) := by
    rw [one_lt_div hden_pos]; linarith
  exact h1_lt.trans_le hmin

/-- Specialization of `errata_theorem_3_printed_condition_no_multiplier` to the canonical
optimal multiplier `canonicalFracDiffMultiplier`. -/
theorem errata_theorem_3_printed_condition_counterexample :
    let d := 2
    let α : Fin 2 → ℝ := ![1, 1]
    let μ : ℝ := 2
    let ν : ℝ := 3
    let δ : ℝ := 1
    let ξ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
    let a := canonicalFracDiffMultiplier d α μ ν δ
    1 < (psiTheta 2 2 ξ) ^ 2 *
      (‖1 - a ξ‖ ^ 2 / (lambda2FracDiff d α μ ν δ * (psiTheta d μ ξ) ^ ν) +
        ‖a ξ‖ ^ 2 / ((2 * Real.pi) ^ d * lambda1FracDiff d α μ ν δ)) :=
  errata_theorem_3_printed_condition_no_multiplier _

end ErratumPrintedMultiplierCondition

/-! ### Discrepancy 2: Printed Extremal $x_\varepsilon$ in Theorem 3 (`main.tex` lines 580–604) -/

section ErratumPrintedExtremalTestFunction

/-- The printed Fourier transform $F x_\varepsilon^{\text{printed}}$ from `main.tex` lines 580–582:
indicator of $B_\varepsilon = B(\widehat{\xi}_\varepsilon, \varepsilon)$ scaled by
$\frac{\delta}{\sqrt{\mathrm{mes}\, B_\varepsilon}}
(1 + d\varepsilon^\nu (\delta^2 / (2\pi)^d)^{\mu / (2\nu)})^{-1/2}$. -/
@[expose] noncomputable def printedFracDiffExtremalFourier (d : ℕ) (α : Fin d → ℝ)
    (μ ν δ ε : ℝ) : EuclideanSpace ℝ (Fin d) → ℂ :=
  let ξhat : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦
    (absAlpha α) ^ (-1 / μ) * ((2 * Real.pi) ^ d / δ ^ 2) ^ (1 / (2 * ν)) * (α j) ^ (1 / μ) -
      if 0 < α j then ε else 0
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball ξhat ε
  let normFactor : ℝ :=
    (δ / Real.sqrt (volume.real B)) *
      (1 + (d : ℝ) * ε ^ ν * (δ ^ 2 / (2 * Real.pi) ^ d) ^ (μ / (2 * ν))) ^ (-(1 / 2 : ℝ))
  B.indicator (fun _ ↦ (normFactor : ℂ))

private lemma rpow_one_fourth_gt_of_pow_four_gt {x a : ℝ} (ha : 0 ≤ a) (hx : a ^ 4 < x) :
    a < x ^ (1 / 4 : ℝ) := by
  have hx_pos : 0 < x := lt_of_le_of_lt (pow_nonneg ha 4) hx
  have h1 : (a ^ 4) ^ (1 / 4 : ℝ) = a := by
    rw [← Real.rpow_natCast a 4, ← Real.rpow_mul ha, Nat.cast_ofNat]
    norm_num
  rw [← h1]
  exact Real.rpow_lt_rpow (pow_nonneg ha 4) hx (by norm_num)

private lemma rpow_four_gt_of_gt {x a : ℝ} (ha : 0 ≤ a) (hx : a < x) :
    a ^ (4 : ℝ) < x ^ (4 : ℝ) :=
  Real.rpow_lt_rpow ha hx (by norm_num)

/-- **Counterexample to `main.tex` lines 580–604**: at $d = 2$, $\alpha = (1, 0)$, $\mu = 1/4$,
$\nu = 4$, $\delta = 2\pi$, and $\varepsilon = 1/64$ (satisfying $2\nu = 8 \ge \mu = 1/4 > 0$,
$0 < |\alpha| = 1 < \nu = 4$, and $0 < \varepsilon < 1$), the printed test function
$x_\varepsilon = F^{-1}(F x_\varepsilon^{\text{printed}})$ violates the unit-ball constraint
$\|\Lambda_\mu^{\nu/2} x_\varepsilon\|_{L^2(\mathbb{R}^d)}^2 \le 1$ (indeed
$\|\Lambda_{1/4}^{4/2} x_\varepsilon\|_{L^2}^2 > 4 > 1$), so $x_\varepsilon \notin W_2$. -/
theorem errata_theorem_3_printed_xEps_fails_admissibility :
    let d := 2
    let α : Fin 2 → ℝ := ![1, 0]
    let μ : ℝ := 1 / 4
    let ν : ℝ := 4
    let δ : ℝ := 2 * Real.pi
    let ε : ℝ := 1 / 64
    let fxFn := printedFracDiffExtremalFourier d α μ ν δ ε
    ∃ (hfx : MemLp fxFn 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))),
      AdmissiblePoint (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2
        (mkOfFourierRep (hfx.toLp fxFn)) ∧
      1 < ‖opD (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2
        (mkOfFourierRep (hfx.toLp fxFn))‖ ^ 2 := by
  intro d α μ ν δ ε fxFn
  have habs : absAlpha α = 1 := by simp [absAlpha_def, α, Fin.sum_univ_two]
  have hpi_pos : 0 < (2 * Real.pi) ^ 2 := pow_pos Real.two_pi_pos 2
  have hpi_ne : (2 * Real.pi) ^ 2 ≠ 0 := hpi_pos.ne'
  have hratio_one : (2 * Real.pi) ^ d / δ ^ 2 = 1 := by
    dsimp [d, δ]; exact div_self hpi_ne
  have hratio_inv_one : δ ^ 2 / (2 * Real.pi) ^ d = 1 := by
    dsimp [d, δ]; exact div_self hpi_ne
  let ξhat : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun j ↦
    (absAlpha α) ^ (-1 / μ) * ((2 * Real.pi) ^ d / δ ^ 2) ^ (1 / (2 * ν)) * (α j) ^ (1 / μ) -
      if 0 < α j then ε else 0
  have hξhat_0 : ξhat 0 = 1 - ε := by
    change (absAlpha α) ^ (-1 / μ) * ((2 * Real.pi) ^ d / δ ^ 2) ^ (1 / (2 * ν)) *
      (α 0) ^ (1 / μ) - (if 0 < α 0 then ε else 0) = 1 - ε
    rw [habs, hratio_one]
    have hα0 : α 0 = 1 := rfl
    rw [hα0]
    simp only [Real.one_rpow, one_mul, zero_lt_one, ↓reduceIte]
  have hξhat_1 : ξhat 1 = 0 := by
    change (absAlpha α) ^ (-1 / μ) * ((2 * Real.pi) ^ d / δ ^ 2) ^ (1 / (2 * ν)) *
      (α 1) ^ (1 / μ) - (if 0 < α 1 then ε else 0) = 0
    have hα1 : α 1 = 0 := rfl
    have hpow_ne : (1 / μ : ℝ) ≠ 0 := by dsimp [μ]; norm_num
    rw [hα1, Real.zero_rpow hpow_ne]
    simp
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball ξhat ε
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hB_lt_top : (volume : Measure (EuclideanSpace ℝ (Fin 2))) B < ∞ := measure_ball_lt_top
  have hB_pos : 0 < volume.real B :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume
        (Metric.nonempty_ball.mpr (by dsimp [ε]; norm_num))).ne'
      hB_lt_top.ne
  let K : ℝ := 1 + (d : ℝ) * ε ^ ν * (δ ^ 2 / (2 * Real.pi) ^ d) ^ (μ / (2 * ν))
  have hK_val : K = 1 + 2 * (1 / 64 : ℝ) ^ (4 : ℕ) := by
    dsimp [K, d, ε, ν, μ]; rw [hratio_inv_one, Real.one_rpow, mul_one]; norm_num
  have hK_pos : 0 < K := by rw [hK_val]; norm_num
  let normFactor : ℝ := (δ / Real.sqrt (volume.real B)) * K ^ (-(1 / 2 : ℝ))
  have hnf_pos : 0 < normFactor := by
    dsimp [normFactor]; have : 0 < δ := Real.two_pi_pos; positivity
  have hfx_eq : fxFn = B.indicator (fun _ ↦ (normFactor : ℂ)) := rfl
  have hfx_mem : MemLp fxFn 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    rw [hfx_eq]
    exact memLp_indicator_const 2 hB_meas.nullMeasurableSet (normFactor : ℂ) (Or.inr hB_lt_top.ne)
  let fxLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := hfx_mem.toLp fxFn
  have hφ_cont : Continuous (genLaplaceSymbol d μ ν) := by
    have hpsi_cont : Continuous (psiTheta d μ) := by
      have hpsi_eq : psiTheta d μ = fun ξ ↦ (∑ j : Fin 2, |ξ j| ^ μ) ^ (2 / μ) :=
        funext fun ξ ↦ psiTheta_def d μ ξ
      rw [hpsi_eq]
      refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr (by dsimp [μ]; norm_num))
      have hsum_fn : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ∑ j : Fin 2, |ξ j| ^ μ) =
          fun ξ ↦ |ξ 0| ^ μ + |ξ 1| ^ μ := funext fun ξ ↦ Fin.sum_univ_two _
      rw [hsum_fn]
      exact ((continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).rpow_const
        (fun _ ↦ Or.inr (by dsimp [μ]; norm_num))).add
        ((continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).rpow_const
        (fun _ ↦ Or.inr (by dsimp [μ]; norm_num)))
    have hgen_eq : genLaplaceSymbol d μ ν = fun ξ ↦ (((psiTheta d μ ξ) ^ (ν / 2) : ℝ) : ℂ) :=
      funext fun ξ ↦ genLaplaceSymbol_def d μ ν ξ
    rw [hgen_eq]
    exact Complex.continuous_ofReal.comp
      (hpsi_cont.rpow_const (fun _ ↦ Or.inr (by dsimp [μ, ν]; norm_num)))
  obtain ⟨M, hM⟩ := (isCompact_closedBall ξhat ε).exists_bound_of_continuousOn hφ_cont.continuousOn
  have hφ_mem : MemLp (fun ξ ↦ genLaplaceSymbol d μ ν ξ * fxLp ξ) 2 volume := by
    refine hfx_mem.of_le_mul (c := max M 0)
      (hφ_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable fxLp)) ?_
    filter_upwards [hfx_mem.coeFn_toLp] with ξ hξ
    rw [norm_mul, hξ, hfx_eq]
    by_cases hξB : ξ ∈ B
    · rw [Set.indicator_of_mem hξB]
      exact mul_le_mul_of_nonneg_right
        ((hM ξ (Metric.ball_subset_closedBall hξB)).trans (le_max_left M 0)) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hξB]; simp
  have hadm : AdmissiblePoint (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) 2
      (mkOfFourierRep fxLp) := by
    have hα_nonneg : ∀ j : Fin 2, 0 ≤ α j := fun j ↦ by fin_cases j <;> norm_num [α]
    have hαν : ∑ j : Fin 2, α j < ν := by
      change absAlpha α < ν; rw [habs]; dsimp [ν]; norm_num
    exact (admissiblePoint_fracDiff_iff (by norm_num : 1 ≤ d) le_rfl hα_nonneg hαν
      (by dsimp [μ]; norm_num : 0 < μ) (mkOfFourierRep fxLp)).mpr
      ⟨fxLp, hφ_mem.toLp _, hasFourierRepLp_mkOfFourierRep fxLp, hφ_mem.coeFn_toLp⟩
  refine ⟨hfx_mem, hadm, ?_⟩
  obtain ⟨fx₀, _, ψfx, hfx₀, _, hψ₀⟩ := hadm
  have hfx_uniq : fx₀ = fxLp := hfx₀.unique (hasFourierRepLp_mkOfFourierRep fxLp)
  subst hfx_uniq
  rw [norm_opD_sq_eq (hasFourierRepLp_mkOfFourierRep fxLp) hφ_mem.coeFn_toLp hψ₀,
    ← Lp.integral_norm_sq_eq_norm_sq]
  -- Define the sub-ball B'' = ball (1 - ε, ε / 2) (ε / 4) ⊆ B
  let c : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 - ε, ε / 2]
  let B'' : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball c (ε / 4)
  have hB''_meas : MeasurableSet B'' := measurableSet_ball
  have hB''_sub : B'' ⊆ B := by
    intro ξ hξ
    rw [Metric.mem_ball, dist_eq_norm] at hξ ⊢
    have hdist_c : ‖c - ξhat‖ = ε / 2 := by
      have h0 : (c - ξhat) 0 = 0 := by
        change c 0 - ξhat 0 = 0
        have hc0 : c 0 = 1 - ε := rfl
        rw [hc0, hξhat_0, sub_self]
      have h1 : (c - ξhat) 1 = ε / 2 := by
        change c 1 - ξhat 1 = ε / 2
        have hc1 : c 1 = ε / 2 := rfl
        rw [hc1, hξhat_1, sub_zero]
      have hsq : ‖c - ξhat‖ ^ 2 = (ε / 2) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h0, h1]; ring
      have hε2 : 0 ≤ ε / 2 := by dsimp [ε]; norm_num
      nlinarith [norm_nonneg (c - ξhat)]
    calc
      ‖ξ - ξhat‖ = ‖(ξ - c) + (c - ξhat)‖ := by abel_nf
      _ ≤ ‖ξ - c‖ + ‖c - ξhat‖ := norm_add_le _ _
      _ < ε / 4 + ε / 2 := add_lt_add_of_lt_of_le hξ hdist_c.le
      _ < ε := by dsimp [ε]; norm_num
  have hvol_unit_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
      measure_ball_lt_top.ne
  have hvol_B :
      volume.real B = ε ^ 2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    have h1 := Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin 2))) ξhat
      (by dsimp [ε]; norm_num : 0 < ε)
    rw [finrank_euclideanSpace_fin] at h1
    change (volume (Metric.ball ξhat ε)).toReal = _
    rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by dsimp [ε]; norm_num)]
    rfl
  have hvol_B'' :
      volume.real B'' =
        (ε / 4) ^ 2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    have h1 := Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin 2))) c
      (by dsimp [ε]; norm_num : 0 < ε / 4)
    rw [finrank_euclideanSpace_fin] at h1
    change (volume (Metric.ball c (ε / 4))).toReal = _
    rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by dsimp [ε]; norm_num)]
    rfl
  have hvol_ratio : volume.real B'' / volume.real B = 1 / 16 := by
    rw [hvol_B'', hvol_B, mul_div_mul_right _ _ hvol_unit_pos.ne']
    dsimp [ε]; norm_num
  -- Lower bound on ‖genLaplaceSymbol d μ ν ξ‖^2 on B''
  have hsym_low : ∀ ξ ∈ B'', (128 : ℝ) ≤ ‖genLaplaceSymbol d μ ν ξ‖ ^ 2 := by
    intro ξ hξ
    rw [Metric.mem_ball, dist_eq_norm] at hξ
    have h0_diff : |ξ 0 - (1 - ε)| < ε / 4 :=
      lt_of_le_of_lt (by simpa [c] using PiLp.norm_apply_le (ξ - c) 0) hξ
    have h1_diff : |ξ 1 - ε / 2| < ε / 4 :=
      lt_of_le_of_lt (by simpa [c] using PiLp.norm_apply_le (ξ - c) 1) hξ
    rw [abs_lt] at h0_diff h1_diff
    have hξ0_gt : (15 / 16 : ℝ) ^ (4 : ℕ) < |ξ 0| := by
      have : (15 / 16 : ℝ) ^ (4 : ℕ) < ξ 0 := by dsimp [ε] at h0_diff ⊢; linarith
      exact lt_of_lt_of_le this (le_abs_self _)
    have hξ1_gt : (1 / 4 : ℝ) ^ (4 : ℕ) < |ξ 1| := by
      have : (1 / 4 : ℝ) ^ (4 : ℕ) < ξ 1 := by dsimp [ε] at h1_diff ⊢; linarith
      exact lt_of_lt_of_le this (le_abs_self _)
    have hr0 : (15 / 16 : ℝ) < |ξ 0| ^ (1 / 4 : ℝ) :=
      rpow_one_fourth_gt_of_pow_four_gt (by norm_num) hξ0_gt
    have hr1 : (1 / 4 : ℝ) < |ξ 1| ^ (1 / 4 : ℝ) :=
      rpow_one_fourth_gt_of_pow_four_gt (by norm_num) hξ1_gt
    have hsum_gt : (19 / 16 : ℝ) < ∑ j : Fin 2, |ξ j| ^ μ := by
      rw [Fin.sum_univ_two]
      dsimp [μ]
      linarith
    have hpow8 : (7 / 2 : ℝ) < (∑ j : Fin 2, |ξ j| ^ μ) ^ (8 : ℝ) := by
      have h1 : (19 / 16 : ℝ) ^ (8 : ℝ) < (∑ j : Fin 2, |ξ j| ^ μ) ^ (8 : ℝ) :=
        Real.rpow_lt_rpow (by norm_num) hsum_gt (by norm_num)
      have h2 : (7 / 2 : ℝ) < (19 / 16 : ℝ) ^ (8 : ℝ) := by
        rw [show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
      linarith
    have hpow32 : (128 : ℝ) < (∑ j : Fin 2, |ξ j| ^ μ) ^ (32 : ℝ) := by
      have h1 : (7 / 2 : ℝ) ^ (4 : ℝ) < ((∑ j : Fin 2, |ξ j| ^ μ) ^ (8 : ℝ)) ^ (4 : ℝ) :=
        rpow_four_gt_of_gt (by norm_num) hpow8
      rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)] at h1
      have h2 : (128 : ℝ) < (7 / 2 : ℝ) ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
      linarith
    have hnorm_eq : ‖genLaplaceSymbol d μ ν ξ‖ ^ 2 = (∑ j : Fin 2, |ξ j| ^ μ) ^ (32 : ℝ) := by
      rw [norm_genLaplaceSymbol, psiTheta_def,
        ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (Real.rpow_nonneg
          (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _),
        ← Real.rpow_mul (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      congr 1; dsimp [μ, ν]; norm_num
    rw [hnorm_eq]
    exact hpow32.le
  -- Integral lower bound over B''
  have hint_eq : ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖(hφ_mem.toLp _) ξ‖ ^ 2 =
      ∫ ξ : EuclideanSpace ℝ (Fin 2),
        B.indicator (fun ξ ↦ ‖genLaplaceSymbol d μ ν ξ‖ ^ 2 * normFactor ^ 2) ξ := by
    refine integral_congr_ae ?_
    filter_upwards [hφ_mem.coeFn_toLp, hfx_mem.coeFn_toLp] with ξ h1 h2
    rw [h1, h2, hfx_eq, norm_mul, mul_pow]
    by_cases hξB : ξ ∈ B
    · rw [Set.indicator_of_mem hξB, Set.indicator_of_mem hξB, Complex.norm_real,
        Real.norm_of_nonneg hnf_pos.le]
    · simp [hξB]
  rw [hint_eq, integral_indicator hB_meas]
  have hint_int : IntegrableOn
      (fun ξ ↦ ‖genLaplaceSymbol d μ ν ξ‖ ^ 2 * normFactor ^ 2) B volume :=
    (((continuous_norm.comp hφ_cont).pow 2).mul continuous_const).continuousOn.integrableOn_compact
      (isCompact_closedBall ξhat ε) |>.mono_set Metric.ball_subset_closedBall
  have hmono1 :
      (∫ ξ in B'', ‖genLaplaceSymbol d μ ν ξ‖ ^ 2 * normFactor ^ 2) ≤
      ∫ ξ in B, ‖genLaplaceSymbol d μ ν ξ‖ ^ 2 * normFactor ^ 2 :=
    setIntegral_mono_set hint_int (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (Filter.Eventually.of_forall fun ξ hξ ↦ hB''_sub hξ)
  have hmono2 :
      (128 * normFactor ^ 2) * volume.real B'' ≤
      ∫ ξ in B'', ‖genLaplaceSymbol d μ ν ξ‖ ^ 2 * normFactor ^ 2 := by
    have hconst : (∫ _ in B'', (128 * normFactor ^ 2 : ℝ)) =
        (128 * normFactor ^ 2) * volume.real B'' := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      (hint_int.mono_set hB''_sub) hB''_meas
      fun ξ hξ ↦ mul_le_mul_of_nonneg_right (hsym_low ξ hξ) (sq_nonneg _)
  have hnf_sq : normFactor ^ 2 = ((2 * Real.pi) ^ d / volume.real B) * K⁻¹ := by
    dsimp [normFactor, d, δ]
    rw [mul_pow, div_pow, Real.sq_sqrt hB_pos.le, ← Real.rpow_natCast (K ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul hK_pos.le, Nat.cast_ofNat,
      show -(1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one]
  have hprod_val :
      ((2 * Real.pi) ^ d)⁻¹ * ((128 * normFactor ^ 2) * volume.real B'') = 8 / K := by
    rw [hnf_sq]
    have hcancel : ((2 * Real.pi) ^ d)⁻¹ * ((2 * Real.pi) ^ d) = 1 :=
      inv_mul_cancel₀ (by dsimp [d]; exact hpi_ne)
    have h1 : ((2 * Real.pi) ^ d)⁻¹ *
        ((128 * (((2 * Real.pi) ^ d / volume.real B) * K⁻¹)) * volume.real B'') =
        128 * (volume.real B'' / volume.real B) *
          (((2 * Real.pi) ^ d)⁻¹ * (2 * Real.pi) ^ d) * K⁻¹ := by ring
    rw [h1, hcancel, hvol_ratio]
    ring
  have h8_gt : 1 < 8 / K := by
    rw [one_lt_div hK_pos, hK_val]
    norm_num
  have hge : 8 / K ≤
      ((2 * Real.pi) ^ d)⁻¹ * ∫ ξ in B, ‖genLaplaceSymbol d μ ν ξ‖ ^ 2 * normFactor ^ 2 := by
    rw [← hprod_val]
    exact mul_le_mul_of_nonneg_left (hmono2.trans hmono1) (by positivity)
  exact lt_of_lt_of_le h8_gt hge

/-- **Counterexample to the algebraic equality on `main.tex` line 594**: at $d = 2$,
$\alpha = (1, 0)$, $\mu = 1$, $\nu = 2$, $\delta = 2\pi$, and $\varepsilon = 1/4$ (which satisfy
$2\nu = 4 \ge \mu = 1 > 0$, $0 < |\alpha| = 1 < \nu = 2$, and $0 < \varepsilon < 1$), the printed
RHS of line 594 evaluates to $9/2 \ne 1$. -/
theorem errata_theorem_3_printed_line_594_identity_false :
    let d : ℕ := 2
    let α : Fin 2 → ℝ := ![1, 0]
    let μ : ℝ := 1
    let ν : ℝ := 2
    let δ : ℝ := 2 * Real.pi
    let ε : ℝ := 1 / 4
    (δ ^ 2 / (2 * Real.pi) ^ d) *
      (1 + (d : ℝ) * ε ^ ν * (δ ^ 2 / (2 * Real.pi) ^ d) ^ (μ / (2 * ν))) ^ (-(1 : ℝ)) *
      (((2 * Real.pi) ^ d / δ ^ 2) ^ (μ / (2 * ν)) *
        (absAlpha α)⁻¹ * (∑ j : Fin d, α j) + (d : ℝ) * ε ^ μ) ^ (2 * ν / μ) = 9 / 2 := by
  intro d α μ ν δ ε
  have habs : absAlpha α = 1 := by simp [absAlpha_def, α, Fin.sum_univ_two]
  have hsum : (∑ j : Fin d, α j) = 1 := by dsimp [d]; simp [α, Fin.sum_univ_two]
  have hpi_ne : (2 * Real.pi) ^ 2 ≠ 0 := (pow_pos Real.two_pi_pos 2).ne'
  have hratio1 : δ ^ 2 / (2 * Real.pi) ^ d = 1 := by dsimp [d, δ]; exact div_self hpi_ne
  have hratio2 : (2 * Real.pi) ^ d / δ ^ 2 = 1 := by dsimp [d, δ]; exact div_self hpi_ne
  rw [hratio1, habs, hsum]
  dsimp [d, μ, ν, ε]
  norm_num

end ErratumPrintedExtremalTestFunction

/-! ### Discrepancy 3: Printed $\lambda_2$ Formula in Corollary 4 (`main.tex` line 705) -/

section ErratumPrintedCorollary4Lambda2

/-- The printed Lagrange parameter $\lambda_2$ in Corollary 4 (`main.tex` line 705),
which carries an extraneous factor of $|\alpha|$ compared to `lambda2FracDiff d α (2 * ν) ν δ`. -/
@[expose] noncomputable def printedCor4Lambda2 (d : ℕ) (α : Fin d → ℝ) (ν δ : ℝ) : ℝ :=
  (absAlpha α / ν) * ((2 * Real.pi) ^ d / (absAlpha α * δ ^ 2)) ^ (absAlpha α / ν - 1) *
    ∏ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0), (α j) ^ (α j / ν)

/-- **Counterexample to the printed $\lambda_2$ in Corollary 4 (`main.tex` line 705)**:
at $d = 2$, $\alpha = (1/2, 0)$, $\nu = 1$, $\delta = 2\pi$ (satisfying $0 < |\alpha| = 1/2 < \nu$),
the printed formula evaluates to $1/4$, whereas the specialization of Theorem 3 at $\mu = 2\nu$
(`lambda2FracDiff`) evaluates to $1/2$. -/
theorem errata_corollary_4_printed_lambda2_ne :
    let d := 2
    let α : Fin 2 → ℝ := ![1 / 2, 0]
    let ν : ℝ := 1
    let δ : ℝ := 2 * Real.pi
    printedCor4Lambda2 d α ν δ = 1 / 4 ∧
      lambda2FracDiff d α (2 * ν) ν δ = 1 / 2 ∧
      printedCor4Lambda2 d α ν δ ≠ lambda2FracDiff d α (2 * ν) ν δ := by
  intro d α ν δ
  have hα : ∀ j : Fin 2, 0 ≤ α j := fun j ↦ by fin_cases j <;> norm_num [α]
  have habs : absAlpha α = 1 / 2 := by simp [absAlpha_def, α, Fin.sum_univ_two]
  have hfilter : Finset.univ.filter (fun j : Fin 2 ↦ α j ≠ 0) = {0} := by
    ext j; fin_cases j <;> simp [α]
  have hprod : (∏ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ α j ≠ 0), (α j) ^ (α j / ν)) =
      (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [hfilter, Finset.prod_singleton]; simp [α, ν]
  have hratio : (2 * Real.pi) ^ d / (absAlpha α * δ ^ 2) = 2 := by
    have hpi : (2 * Real.pi) ^ 2 ≠ 0 := (pow_pos Real.two_pi_pos 2).ne'
    dsimp [d, δ]; rw [habs]; field_simp [hpi]
  have hrpow_mul : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
    norm_num
  have hprinted : printedCor4Lambda2 d α ν δ = 1 / 4 := by
    rw [printedCor4Lambda2, hprod, hratio, habs]
    dsimp [ν]
    rw [show (1 / 2 : ℝ) / 1 - 1 = -(1 / 2 : ℝ) by norm_num, mul_assoc, hrpow_mul]
    norm_num
  have htrue : lambda2FracDiff d α (2 * ν) ν δ = 1 / 2 := by
    rw [lambda2FracDiff_two_mul_eq hα (by rw [habs]; norm_num) (by norm_num [ν])
      (by dsimp [δ]; exact Real.two_pi_pos), hprod, hratio, habs]
    dsimp [ν]
    rw [show (1 / 2 : ℝ) / 1 - 1 = -(1 / 2 : ℝ) by norm_num, mul_assoc, hrpow_mul]
    norm_num
  refine ⟨hprinted, htrue, ?_⟩
  rw [hprinted, htrue]; norm_num

/-- **Unsatisfiability of Corollary 4's admissibility inequality under the printed $\lambda_2$
(`main.tex` line 705)**: at $d = 2$, $\alpha = (1/2, 0)$, $\nu = 1$, $\delta = 2\pi$, and
$\xi = (1, 0)$, even with the repaired symbol weight $\prod_{j=1}^d |\xi_j|^{2\alpha_j}$,
**every** $z \in \mathbb{C}$ strictly violates the inequality ($> 1$) when $\lambda_2$ is taken
as `printedCor4Lambda2`. -/
theorem errata_corollary_4_printed_lambda2_no_multiplier :
    let d := 2
    let α : Fin 2 → ℝ := ![1 / 2, 0]
    let ν : ℝ := 1
    let δ : ℝ := 2 * Real.pi
    let ξ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
    ∀ z : ℂ, 1 < (∏ j : Fin d, |ξ j| ^ (2 * α j)) *
      (‖1 - z‖ ^ 2 / (printedCor4Lambda2 d α ν δ * (psiTheta d (2 * ν) ξ) ^ ν) +
        ‖z‖ ^ 2 / ((2 * Real.pi) ^ d * lambda1FracDiff d α (2 * ν) ν δ)) := by
  intro d α ν δ ξ z
  have hα : ∀ j : Fin 2, 0 ≤ α j := fun j ↦ by fin_cases j <;> norm_num [α]
  have habs : absAlpha α = 1 / 2 := by simp [absAlpha_def, α, Fin.sum_univ_two]
  have hfilter : Finset.univ.filter (fun j : Fin 2 ↦ α j ≠ 0) = {0} := by
    ext j; fin_cases j <;> simp [α]
  have hprod_alpha : (∏ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ α j ≠ 0), (α j) ^ (α j / ν)) =
      (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [hfilter, Finset.prod_singleton]; simp [α, ν]
  have hratio : (2 * Real.pi) ^ d / (absAlpha α * δ ^ 2) = 2 := by
    have hpi : (2 * Real.pi) ^ 2 ≠ 0 := (pow_pos Real.two_pi_pos 2).ne'
    dsimp [d, δ]; rw [habs]; field_simp [hpi]
  have hL1 : (2 * Real.pi) ^ d * lambda1FracDiff d α (2 * ν) ν δ = 1 / 2 := by
    have hpi : (2 * Real.pi) ^ d ≠ 0 := (pow_pos Real.two_pi_pos d).ne'
    rw [lambda1FracDiff_two_mul_eq hα (by rw [habs]; norm_num) (by norm_num [ν])
      (by dsimp [δ]; exact Real.two_pi_pos), hprod_alpha, hratio, habs]
    dsimp [ν]
    have hpow1 : (2 : ℝ) ^ (1 / 2 / 1 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = 1 := by
      rw [show (1 / 2 / 1 : ℝ) = 1 / 2 by norm_num, ← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    calc
      (2 * Real.pi) ^ d *
          (1 / (2 * Real.pi) ^ d * (1 - 1 / 2 / 1) * (2 : ℝ) ^ (1 / 2 / 1 : ℝ) *
            (1 / 2 : ℝ) ^ (1 / 2 : ℝ))
        = (1 - 1 / 2 / 1) * ((2 : ℝ) ^ (1 / 2 / 1 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) := by
            field_simp [hpi]
      _ = 1 / 2 := by rw [hpow1]; norm_num
  have hψ : (psiTheta d (2 * ν) ξ) ^ ν = 1 := by
    have h0 : ξ 0 = 1 := rfl
    have h1 : ξ 1 = 0 := rfl
    change ((∑ j : Fin 2, |ξ j| ^ (2 * (1 : ℝ))) ^ (2 / (2 * (1 : ℝ)))) ^ (1 : ℝ) = 1
    simp [Fin.sum_univ_two, h0, h1]
  have hL2 : printedCor4Lambda2 d α ν δ * (psiTheta d (2 * ν) ξ) ^ ν = 1 / 4 := by
    rw [errata_corollary_4_printed_lambda2_ne.1, hψ, mul_one]
  have hweight : (∏ j : Fin d, |ξ j| ^ (2 * α j)) = 1 := by
    have h0 : ξ 0 = 1 := rfl
    have h1 : ξ 1 = 0 := rfl
    dsimp [d]
    simp [Fin.prod_univ_two, h0, h1, α]
  rw [hweight, hL1, hL2, one_mul]
  have hbr := one_div_add_le_complex_bracket (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 4) z
  linarith

end ErratumPrintedCorollary4Lambda2

end Papers.arxiv_2404_03917
