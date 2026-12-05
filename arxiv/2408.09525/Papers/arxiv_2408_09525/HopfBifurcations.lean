module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idan Sorin, Michael Tulchinsky, "Infinite
   Bifurcations in Thomas system", arXiv:2408.09525 (v1), https://arxiv.org/abs/2408.09525v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Bifurcation.HopfNormalFormExt
public import Papers.arxiv_2408_09525.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Infinite Supercritical Andronov–Hopf Bifurcations in the Thomas System

Formalization of the infinite sequence of diagonal Andronov–Hopf bifurcations in §2.2
(`main.tex:131–139`) of Sorin and Tulchinsky, `arXiv:2408.09525v1`, wired directly to
`PaperLib.Analysis.Bifurcation.HopfNormalForm`:

1. **Hopf root characterization and infinite sequence (`main.tex:138`, Figure 2)**:
   - Diagonal equilibria `thomasDiag x*` (`x* ≠ 0`, `b > 0`) have purely imaginary conjugate
     eigenvalues `Re λ₁,₂ = 0` iff `b = -cos(x*) / 2`, `cos(x*) < 0`, and
     `-(1 / 2) * x* * cos(x*) = sin(x*)`.
   - In every negative-cosine band `(2nπ + π/2, 2nπ + 3π/2)` (`n : ℕ`), there is a unique root
     `hopfRoot n ∈ (2nπ + π/2, 2nπ + π)` with `StrictMono hopfRoot`, `hopfRoot n → +∞`, strictly
     decreasing critical parameters `hopfParam n = 1 / (2 * √(1 + hopfRoot n ^ 2 / 4)) → 0`,
     positive frequencies `hopfFreq n = √3 * hopfParam n > 0`, and transverse real eigenvalue
     `λ₀ = -3 * hopfParam n < 0`.
2. **Fourier eigenbasis, transversality, and Kuznetsov's first Lyapunov coefficient**:
   - Explicit complexified Fourier decomposition on `TauCeti.Complexification (Fin 3 → ℝ)`, proving
     `Bifurcation.IsSimpleRelativeEigenpair` and characterizing the complex spectrum at every
     symmetric Hopf equilibrium `± thomasDiag (hopfRoot n)`.
   - Exact moving-equilibrium transversality coefficient
     `Bifurcation.hopfTransversalityCoeff = -1 - x₀ ^ 2 / 6 < 0`.
   - Exact closed-form evaluation of `Bifurcation.hopfZeroHarmonic`,
     `Bifurcation.hopfSecondHarmonic`, `Bifurcation.hopfG21`, and Kuznetsov's first Lyapunov
     coefficient `Bifurcation.firstLyapunovCoeff = -(3 + x₀ ^ 2) / (6 * √3) < 0`, certifying
     `Bifurcation.IsHopfBifurcationAt` and supercriticality at every `± thomasDiag (hopfRoot n)`
     for all `n : ℕ`.

## Main declarations

- `Papers.arxiv_2408_09525.hopfScalarEq`, `Papers.arxiv_2408_09525.thomasDiag_hopf_iff`
- `Papers.arxiv_2408_09525.hopfRoot`, `Papers.arxiv_2408_09525.hopfParam`,
  `Papers.arxiv_2408_09525.hopfFreq`, `Papers.arxiv_2408_09525.strictMono_hopfRoot`,
  `Papers.arxiv_2408_09525.tendsto_hopfRoot_atTop`,
  `Papers.arxiv_2408_09525.strictAnti_hopfParam`,
  `Papers.arxiv_2408_09525.tendsto_hopfParam_atTop`
- `Papers.arxiv_2408_09525.hopfRightEigvec`, `Papers.arxiv_2408_09525.hopfLeftDual`
- `Papers.arxiv_2408_09525.firstLyapunovCoeff_thomasField_eq`,
  `Papers.arxiv_2408_09525.firstLyapunovCoeff_thomasField_neg`
- `Papers.arxiv_2408_09525.exists_hopfBranch_and_isHopfBifurcationAt`,
  `Papers.arxiv_2408_09525.infinite_supercritical_hopf_bifurcations`

## Source correspondence

- `main.tex` (`arXiv:2408.09525v1`):
  - `§2.2` & Figure 2 (`main.tex:131–139`): `hopfScalarEq`, `thomasDiag_hopf_iff`, `hopfRoot`,
    `hopfParam`, `hopfFreq`, `thomasEig0_hopfRoot`, `firstLyapunovCoeff_thomasField_eq`,
    `infinite_supercritical_hopf_bifurcations`.

## Formalization Notes

None in this module (in `main.tex:138`, supercritical stability of the bifurcating limit cycles is
inferred from `λ₀ = -3 b < 0` alone; `firstLyapunovCoeff_thomasField_eq` supplies the companion
nonlinear normal-form identity `l₁ = -(3 + x₀²) / (6 √3) < 0` confirming supercriticality at every
diagonal Hopf root).
-/

public section

open Bifurcation Filter Metric Set TauCeti Topology
open scoped ContDiff

namespace Papers.arxiv_2408_09525

/-! ### 1. Scalar Hopf Equation and Infinite Sequence of Positive Hopf Roots (`main.tex:138`) -/

/-- Scalar Hopf condition `h(x) = -(1 / 2) * x * cos x - sin x` (`main.tex:138`). -/
noncomputable def hopfScalarEq (x : ℝ) : ℝ :=
  -(1 / 2) * x * Real.cos x - Real.sin x

theorem hopfScalarEq_def (x : ℝ) :
    hopfScalarEq x = -(1 / 2) * x * Real.cos x - Real.sin x := by rfl

@[simp, grind =]
theorem hopfScalarEq_apply (x : ℝ) :
    hopfScalarEq x = -(1 / 2) * x * Real.cos x - Real.sin x := by rfl

theorem hopfScalarEq_neg (x : ℝ) : hopfScalarEq (-x) = -hopfScalarEq x := by
  simp [Real.cos_neg, Real.sin_neg]; ring

/-- Characterization of diagonal equilibria with purely imaginary complex eigenvalues for `b > 0`
(`main.tex:138`): for `b > 0`, `thomasDiag x` is an equilibrium of `thomasField b` with `Re λ₁ = 0`
iff `b = -cos x / 2`, `cos x < 0`, and `hopfScalarEq x = 0`. -/
theorem thomasDiag_hopf_iff {b x : ℝ} (hb : 0 < b) :
    thomasField b (thomasDiag x) = 0 ∧ (thomasEig1 b (Real.cos x)).re = 0 ↔
      b = -Real.cos x / 2 ∧ Real.cos x < 0 ∧ hopfScalarEq x = 0 := by
  rw [thomasField_thomasDiag_eq_zero_iff, thomasEig1_re, hopfScalarEq_def]
  constructor
  · rintro ⟨hbx, hre⟩
    have hb_eq : b = -Real.cos x / 2 := by linarith
    refine ⟨hb_eq, by linarith, ?_⟩
    rw [← hbx, hb_eq]
    ring
  · rintro ⟨hb_eq, hcos, hhopf⟩
    refine ⟨?_, by linarith⟩
    rw [hb_eq]
    linarith

private lemma hasDerivAt_hopfScalarEq (x : ℝ) :
    HasDerivAt hopfScalarEq (-(3 / 2) * Real.cos x + (1 / 2) * x * Real.sin x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -(1 / 2) * y) (-(1 / 2)) x := by
    simpa using (hasDerivAt_id x).const_mul (-(1 / 2 : ℝ))
  have h2 := h1.mul (Real.hasDerivAt_cos x)
  have h3 := h2.sub (Real.hasDerivAt_sin x)
  exact h3.congr_deriv (by ring)

private lemma sin_cos_band_signs (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (2 * (n : ℝ) * Real.pi + Real.pi / 2) (2 * (n : ℝ) * Real.pi + Real.pi)) :
    0 < x ∧ Real.cos x < 0 ∧ 0 < Real.sin x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2n_nn : 0 ≤ 2 * (n : ℝ) * Real.pi := by positivity
  have hx_pos : 0 < x := by linarith [hx.1]
  let y : ℝ := x - 2 * (n : ℝ) * Real.pi
  have hy : y ∈ Ioo (Real.pi / 2) Real.pi := ⟨by dsimp [y]; linarith [hx.1],
    by dsimp [y]; linarith [hx.2]⟩
  have hshift : x = y + (n : ℝ) * (2 * Real.pi) := by dsimp [y]; ring
  have hcos : Real.cos x = Real.cos y := by
    rw [hshift]; simp
  have hsin : Real.sin x = Real.sin y := by
    rw [hshift]; simp
  have hcos_neg : Real.cos y < 0 := by
    let d : ℝ := y - Real.pi / 2
    have hpos : 0 < Real.sin d :=
      Real.sin_pos_of_pos_of_lt_pi (by dsimp [d]; linarith [hy.1]) (by dsimp [d]; linarith [hy.2])
    have heq : Real.cos y = -Real.sin d := by
      rw [show y = d + Real.pi / 2 by dsimp [d]; ring, Real.cos_add_pi_div_two]
    linarith
  have hsin_pos : 0 < Real.sin y :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) hy.2
  exact ⟨hx_pos, hcos ▸ hcos_neg, hsin ▸ hsin_pos⟩

/-- In each interval `(2nπ + π/2, 2nπ + 3π/2)` (`n : ℕ`), there exists a unique root of
`hopfScalarEq`, and it lies in the first half `(2nπ + π/2, 2nπ + π)`. -/
theorem existsUnique_hopfRoot_in_band (n : ℕ) :
    ∃! x : ℝ,
      x ∈ Ioo (2 * (n : ℝ) * Real.pi + Real.pi / 2)
        (2 * (n : ℝ) * Real.pi + 3 * Real.pi / 2) ∧ hopfScalarEq x = 0 := by
  let a : ℝ := 2 * (n : ℝ) * Real.pi + Real.pi / 2
  let b : ℝ := 2 * (n : ℝ) * Real.pi + Real.pi
  let c : ℝ := 2 * (n : ℝ) * Real.pi + 3 * Real.pi / 2
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2n_nn : 0 ≤ 2 * (n : ℝ) * Real.pi := by positivity
  have hab : a < b := by dsimp [a, b]; linarith
  have hbc : b < c := by dsimp [b, c]; linarith
  have ha_val : hopfScalarEq a = -1 := by
    have h1 : a = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) := by dsimp [a]; ring
    have hcos : Real.cos a = 0 := by
      rw [h1, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
    have hsin : Real.sin a = 1 := by
      rw [h1, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    simp [hcos, hsin]
  have hb_val : hopfScalarEq b = b / 2 := by
    have h1 : b = Real.pi + (n : ℝ) * (2 * Real.pi) := by dsimp [b]; ring
    have hcos : Real.cos b = -1 := by
      rw [h1, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    have hsin : Real.sin b = 0 := by
      rw [h1, Real.sin_add_nat_mul_two_pi, Real.sin_pi]
    simp [hcos, hsin]; ring
  have hb_pos : 0 < hopfScalarEq b := by rw [hb_val]; dsimp [b]; linarith
  have hcont : ContinuousOn hopfScalarEq (Icc a b) := by
    rw [show hopfScalarEq = fun x ↦ -(1 / 2) * x * Real.cos x - Real.sin x from
      funext hopfScalarEq_def]
    fun_prop
  have hmono : StrictMonoOn hopfScalarEq (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hcont fun x hx ↦ by
      rw [interior_Icc] at hx
      obtain ⟨hx_pos, hcos_neg, hsin_pos⟩ := sin_cos_band_signs n hx
      rw [(hasDerivAt_hopfScalarEq x).deriv]
      nlinarith
  have hmem : (0 : ℝ) ∈ hopfScalarEq '' Icc a b :=
    intermediate_value_Icc hab.le hcont ⟨by linarith [ha_val], hb_pos.le⟩
  obtain ⟨x₀, hx₀_Icc, hx₀_eq⟩ := hmem
  have hx₀_Ioo : x₀ ∈ Ioo a b := ⟨lt_of_le_of_ne hx₀_Icc.1 fun h ↦ by
      rw [← h, ha_val] at hx₀_eq; norm_num at hx₀_eq,
    lt_of_le_of_ne hx₀_Icc.2 fun h ↦ by rw [h] at hx₀_eq; linarith⟩
  refine ⟨x₀, ⟨⟨hx₀_Ioo.1, hx₀_Ioo.2.trans hbc⟩, hx₀_eq⟩, fun y ⟨hy_band, hy_eq⟩ ↦ ?_⟩
  rcases le_or_gt y b with hy_le | hy_gt
  · exact hmono.injOn ⟨hy_band.1.le, hy_le⟩ hx₀_Icc (hy_eq.trans hx₀_eq.symm)
  · exfalso
    let z : ℝ := y - 2 * (n : ℝ) * Real.pi
    have hz : z ∈ Ioo Real.pi (3 * Real.pi / 2) :=
      ⟨by dsimp [z, b] at hy_gt ⊢; linarith, by dsimp [z, c] at hy_band ⊢; linarith [hy_band.2]⟩
    have hshift : y = z + (n : ℝ) * (2 * Real.pi) := by dsimp [z]; ring
    let dz : ℝ := z - Real.pi
    have hcos_y : Real.cos y < 0 := by
      rw [hshift, Real.cos_add_nat_mul_two_pi]
      have h1 : Real.cos z = -Real.cos dz := by
        rw [show z = dz + Real.pi by dsimp [dz]; ring, Real.cos_add_pi]
      have hpos : 0 < Real.cos dz :=
        Real.cos_pos_of_mem_Ioo ⟨by dsimp [dz]; linarith [hz.1], by dsimp [dz]; linarith [hz.2]⟩
      linarith
    have hsin_y : Real.sin y < 0 := by
      rw [hshift, Real.sin_add_nat_mul_two_pi]
      have h1 : Real.sin z = -Real.sin dz := by
        rw [show z = dz + Real.pi by dsimp [dz]; ring, Real.sin_add_pi]
      have hpos : 0 < Real.sin dz :=
        Real.sin_pos_of_pos_of_lt_pi (by dsimp [dz]; linarith [hz.1])
          (by dsimp [dz]; linarith [hz.2])
      linarith
    have hy_pos : 0 < y := by dsimp [b] at hy_gt; linarith
    have hval_pos : 0 < hopfScalarEq y := by
      rw [hopfScalarEq_def]; nlinarith
    linarith

/-- The `n`-th positive diagonal Hopf equilibrium coordinate `x*_n ∈ (2nπ + π/2, 2nπ + π)`
(`n : ℕ`, `main.tex:134, 138`). -/
noncomputable def hopfRoot (n : ℕ) : ℝ :=
  Classical.choose (existsUnique_hopfRoot_in_band n)

theorem hopfRoot_def (n : ℕ) :
    hopfRoot n = Classical.choose (existsUnique_hopfRoot_in_band n) := by rfl

theorem hopfRoot_mem_band (n : ℕ) :
    hopfRoot n ∈ Ioo (2 * (n : ℝ) * Real.pi + Real.pi / 2)
      (2 * (n : ℝ) * Real.pi + 3 * Real.pi / 2) ∧
      hopfScalarEq (hopfRoot n) = 0 :=
  (Classical.choose_spec (existsUnique_hopfRoot_in_band n)).1

theorem hopfScalarEq_hopfRoot (n : ℕ) : hopfScalarEq (hopfRoot n) = 0 :=
  (hopfRoot_mem_band n).2

/-- Sharp localization: `hopfRoot n ∈ (2nπ + π/2, 2nπ + π)` for every `n : ℕ`. -/
theorem hopfRoot_mem_Ioo (n : ℕ) :
    hopfRoot n ∈ Ioo (2 * (n : ℝ) * Real.pi + Real.pi / 2) (2 * (n : ℝ) * Real.pi + Real.pi) := by
  obtain ⟨hband, heq⟩ := hopfRoot_mem_band n
  refine ⟨hband.1, ?_⟩
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with h_eq | hgt
  · have h1 : 2 * (n : ℝ) * Real.pi + Real.pi = Real.pi + (n : ℝ) * (2 * Real.pi) := by ring
    rw [← h_eq, hopfScalarEq_def, h1, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi,
      Real.cos_pi, Real.sin_pi] at heq
    have : 0 < Real.pi + (n : ℝ) * (2 * Real.pi) := by positivity
    linarith
  · have hpi : 0 < Real.pi := Real.pi_pos
    have h2n_nn : 0 ≤ 2 * (n : ℝ) * Real.pi := by positivity
    let z : ℝ := hopfRoot n - 2 * (n : ℝ) * Real.pi
    have hz : z ∈ Ioo Real.pi (3 * Real.pi / 2) :=
      ⟨by dsimp [z]; linarith, by dsimp [z]; linarith [hband.2]⟩
    have hshift : hopfRoot n = z + (n : ℝ) * (2 * Real.pi) := by dsimp [z]; ring
    let dz : ℝ := z - Real.pi
    have hcos : Real.cos (hopfRoot n) < 0 := by
      rw [hshift, Real.cos_add_nat_mul_two_pi]
      have h1 : Real.cos z = -Real.cos dz := by
        rw [show z = dz + Real.pi by dsimp [dz]; ring, Real.cos_add_pi]
      have hpos : 0 < Real.cos dz :=
        Real.cos_pos_of_mem_Ioo ⟨by dsimp [dz]; linarith [hz.1], by dsimp [dz]; linarith [hz.2]⟩
      linarith
    have hsin : Real.sin (hopfRoot n) < 0 := by
      rw [hshift, Real.sin_add_nat_mul_two_pi]
      have h1 : Real.sin z = -Real.sin dz := by
        rw [show z = dz + Real.pi by dsimp [dz]; ring, Real.sin_add_pi]
      have hpos : 0 < Real.sin dz :=
        Real.sin_pos_of_pos_of_lt_pi (by dsimp [dz]; linarith [hz.1])
          (by dsimp [dz]; linarith [hz.2])
      linarith
    have hpos : 0 < hopfRoot n := by linarith
    rw [hopfScalarEq_def] at heq
    nlinarith

theorem hopfRoot_pos (n : ℕ) : 0 < hopfRoot n :=
  (sin_cos_band_signs n (hopfRoot_mem_Ioo n)).1

theorem cos_hopfRoot_neg (n : ℕ) : Real.cos (hopfRoot n) < 0 :=
  (sin_cos_band_signs n (hopfRoot_mem_Ioo n)).2.1

theorem sin_hopfRoot_pos (n : ℕ) : 0 < Real.sin (hopfRoot n) :=
  (sin_cos_band_signs n (hopfRoot_mem_Ioo n)).2.2

/-- `hopfScalarEq` is strictly increasing on `[2nπ + π/2, 2nπ + π]` for every `n : ℕ`. -/
theorem strictMonoOn_hopfScalarEq_band (n : ℕ) :
    StrictMonoOn hopfScalarEq
      (Icc (2 * (n : ℝ) * Real.pi + Real.pi / 2) (2 * (n : ℝ) * Real.pi + Real.pi)) := by
  have hcont : ContinuousOn hopfScalarEq
      (Icc (2 * (n : ℝ) * Real.pi + Real.pi / 2) (2 * (n : ℝ) * Real.pi + Real.pi)) := by
    rw [show hopfScalarEq = fun x ↦ -(1 / 2) * x * Real.cos x - Real.sin x from
      funext hopfScalarEq_def]
    fun_prop
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun x hx ↦ ?_
  rw [interior_Icc] at hx
  obtain ⟨hx_pos, hcos_neg, hsin_pos⟩ := sin_cos_band_signs n hx
  rw [(hasDerivAt_hopfScalarEq x).deriv]
  nlinarith

/-- On `(2nπ, hopfRoot n)`, `hopfScalarEq` is strictly negative (ensuring `Re λ₁,₂ < 0` before the
`n`-th Hopf bifurcation). -/
theorem hopfScalarEq_neg_of_mem_Ioo (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (2 * (n : ℝ) * Real.pi) (hopfRoot n)) :
    hopfScalarEq x < 0 := by
  rcases le_or_gt x (2 * (n : ℝ) * Real.pi + Real.pi / 2) with hx_le | hx_gt
  · have hpi : 0 < Real.pi := Real.pi_pos
    have h2n_nn : 0 ≤ 2 * (n : ℝ) * Real.pi := by positivity
    have hx_pos : 0 < x := by linarith [hx.1]
    let y : ℝ := x - 2 * (n : ℝ) * Real.pi
    have hshift : x = y + (n : ℝ) * (2 * Real.pi) := by dsimp [y]; ring
    have hy_pos : 0 < y := by dsimp [y]; linarith [hx.1]
    have hy_le : y ≤ Real.pi / 2 := by dsimp [y]; linarith
    have hcos_nn : 0 ≤ Real.cos x := by
      rw [hshift, Real.cos_add_nat_mul_two_pi]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, hy_le⟩
    have hsin_pos : 0 < Real.sin x := by
      rw [hshift, Real.sin_add_nat_mul_two_pi]
      exact Real.sin_pos_of_pos_of_lt_pi hy_pos (by linarith)
    rw [hopfScalarEq_def]
    nlinarith
  · have hroot := hopfRoot_mem_Ioo n
    have hlt := strictMonoOn_hopfScalarEq_band n ⟨hx_gt.le, hx.2.le.trans hroot.2.le⟩
      ⟨hroot.1.le, hroot.2.le⟩ hx.2
    rwa [hopfScalarEq_hopfRoot] at hlt

/-- On `(hopfRoot n, 2nπ + π)`, `hopfScalarEq` is strictly positive (ensuring `Re λ₁,₂ > 0` past
the `n`-th Hopf bifurcation). -/
theorem hopfScalarEq_pos_of_mem_Ioo (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (hopfRoot n) (2 * (n : ℝ) * Real.pi + Real.pi)) :
    0 < hopfScalarEq x := by
  have hroot := hopfRoot_mem_Ioo n
  have hlt := strictMonoOn_hopfScalarEq_band n ⟨hroot.1.le, hroot.2.le⟩
    ⟨(hroot.1.trans hx.1).le, hx.2.le⟩ hx.1
  rwa [hopfScalarEq_hopfRoot] at hlt

/-- Sharp analytical enclosure of the primary Hopf root `hopfRoot 0 ∈ (π/2, 3π/4)`
(`hopfRoot 0 ≈ 2.289`, `main.tex:134, 138`). -/
theorem hopfRoot_zero_mem_Ioo :
    hopfRoot 0 ∈ Ioo (Real.pi / 2) (3 * Real.pi / 4) := by
  have hroot := hopfRoot_mem_Ioo 0
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add] at hroot
  refine ⟨hroot.1, ?_⟩
  by_contra hge
  push Not at hge
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hval : 0 < hopfScalarEq (3 * Real.pi / 4) := by
    have hsub : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [hopfScalarEq_def, hsub, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    have hs2 : 0 < Real.sqrt 2 := by positivity
    nlinarith
  have hle : hopfScalarEq (3 * Real.pi / 4) ≤ hopfScalarEq (hopfRoot 0) := by
    have hmono := (strictMonoOn_hopfScalarEq_band 0).monotoneOn
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add] at hmono
    exact hmono ⟨by linarith, by linarith⟩ ⟨hroot.1.le, hroot.2.le⟩ hge
  rw [hopfScalarEq_hopfRoot] at hle
  linarith

/-- Strict monotonicity of the positive Hopf root sequence `hopfRoot`. -/
theorem strictMono_hopfRoot : StrictMono hopfRoot := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have h1 := (hopfRoot_mem_Ioo n).2
  have h2 := (hopfRoot_mem_Ioo (n + 1)).1
  push_cast at h2
  linarith [Real.pi_pos]

/-- `hopfRoot n → +∞` as `n → ∞`. -/
theorem tendsto_hopfRoot_atTop : Tendsto hopfRoot atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ (hopfRoot_mem_Ioo n).1.le) ?_
  exact (((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
    zero_lt_two).atTop_mul_const Real.pi_pos).atTop_add tendsto_const_nhds

/-- The `n`-th Hopf bifurcation damping parameter `hopfParam n = -cos(hopfRoot n) / 2 > 0`. -/
noncomputable def hopfParam (n : ℕ) : ℝ :=
  -Real.cos (hopfRoot n) / 2

theorem hopfParam_def (n : ℕ) : hopfParam n = -Real.cos (hopfRoot n) / 2 := by rfl

theorem hopfParam_pos (n : ℕ) : 0 < hopfParam n := by
  dsimp [hopfParam]; linarith [cos_hopfRoot_neg n]

theorem cos_hopfRoot_eq (n : ℕ) : Real.cos (hopfRoot n) = -2 * hopfParam n := by
  dsimp [hopfParam]; ring

theorem sin_hopfRoot_eq (n : ℕ) : Real.sin (hopfRoot n) = hopfParam n * hopfRoot n := by
  have h := hopfScalarEq_hopfRoot n
  rw [hopfScalarEq_def] at h
  dsimp [hopfParam]
  linarith

/-- Closed-form algebraic expression `hopfParam n = 1 / (2 * √(1 + hopfRoot n ^ 2 / 4))`. -/
theorem hopfParam_eq_inv_sqrt (n : ℕ) :
    hopfParam n = 1 / (2 * Real.sqrt (1 + hopfRoot n ^ 2 / 4)) := by
  have hsq : Real.cos (hopfRoot n) ^ 2 + Real.sin (hopfRoot n) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (hopfRoot n)
  rw [cos_hopfRoot_eq, sin_hopfRoot_eq] at hsq
  have hfac : (2 * hopfParam n) ^ 2 * (1 + hopfRoot n ^ 2 / 4) = 1 := by linarith
  have hpos_rad : 0 < 1 + hopfRoot n ^ 2 / 4 := by positivity
  have hbp : 0 ≤ 2 * hopfParam n := by linarith [hopfParam_pos n]
  have hprod : 2 * hopfParam n * Real.sqrt (1 + hopfRoot n ^ 2 / 4) = 1 := by
    calc 2 * hopfParam n * Real.sqrt (1 + hopfRoot n ^ 2 / 4)
        = Real.sqrt ((2 * hopfParam n) ^ 2 * (1 + hopfRoot n ^ 2 / 4)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hbp]
      _ = Real.sqrt 1 := by rw [hfac]
      _ = 1 := Real.sqrt_one
  rw [eq_div_iff (by positivity)]
  linarith

/-- Strict decrease of the Hopf parameter sequence `hopfParam`. -/
theorem strictAnti_hopfParam : StrictAnti hopfParam := fun m n hmn ↦ by
  rw [hopfParam_eq_inv_sqrt m, hopfParam_eq_inv_sqrt n]
  have hlt : hopfRoot m < hopfRoot n := strictMono_hopfRoot hmn
  have hm_pos : 0 < hopfRoot m := hopfRoot_pos m
  have hsq_lt : 1 + hopfRoot m ^ 2 / 4 < 1 + hopfRoot n ^ 2 / 4 := by nlinarith
  have hsqrt_lt : Real.sqrt (1 + hopfRoot m ^ 2 / 4) < Real.sqrt (1 + hopfRoot n ^ 2 / 4) :=
    Real.sqrt_lt_sqrt (by positivity) hsq_lt
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- `hopfParam n → 0` as `n → ∞`. -/
theorem tendsto_hopfParam_atTop : Tendsto hopfParam atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ (hopfParam_pos n).le) (fun n ↦ ?_)
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_hopfRoot_atTop)
  rw [hopfParam_eq_inv_sqrt]
  have hr : 0 < hopfRoot n := hopfRoot_pos n
  have hle : hopfRoot n / 2 ≤ Real.sqrt (1 + hopfRoot n ^ 2 / 4) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ hopfRoot n / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  exact one_div_le_one_div_of_le hr (by linarith)

/-- The `n`-th Hopf angular frequency `hopfFreq n = √3 * hopfParam n > 0`. -/
noncomputable def hopfFreq (n : ℕ) : ℝ :=
  Real.sqrt 3 * hopfParam n

theorem hopfFreq_def (n : ℕ) : hopfFreq n = Real.sqrt 3 * hopfParam n := by rfl

theorem hopfFreq_pos (n : ℕ) : 0 < hopfFreq n :=
  mul_pos (by positivity) (hopfParam_pos n)

/-- At `b = hopfParam n` and `x* = ± hopfRoot n`, the real eigenvalue is `λ₀ = -3 * hopfParam n < 0`
(`main.tex:138`), while the complex conjugate pair is `± i * hopfFreq n`. -/
theorem thomasEig0_hopfRoot (n : ℕ) :
    thomasEig0 (hopfParam n) (Real.cos (hopfRoot n)) = -3 * hopfParam n ∧
      thomasEig0 (hopfParam n) (Real.cos (hopfRoot n)) < 0 ∧
      thomasEig1 (hopfParam n) (Real.cos (hopfRoot n)) = -(hopfFreq n : ℂ) * Complex.I ∧
      thomasEig2 (hopfParam n) (Real.cos (hopfRoot n)) = (hopfFreq n : ℂ) * Complex.I := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [thomasEig0_apply, cos_hopfRoot_eq]; ring
  · rw [thomasEig0_apply, cos_hopfRoot_eq]; linarith [hopfParam_pos n]
  · apply Complex.ext <;> simp [thomasEig1_def, cos_hopfRoot_eq, hopfFreq_def] <;> ring
  · apply Complex.ext <;> simp [thomasEig2_def, cos_hopfRoot_eq, hopfFreq_def] <;> ring

/-! ### 2. Complexified Fourier Basis, Simple Eigenpair, and Kuznetsov `l₁ < 0` -/

/-- Cube root of unity `ζ = -1 / 2 + i √3 / 2` (`ζ³ = 1`). -/
noncomputable def hopfZeta : ℂ :=
  ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem hopfZeta_def : hopfZeta = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by rfl

/-- Conjugate cube root of unity `ζ² = -1 / 2 - i √3 / 2`. -/
noncomputable def hopfZetaSq : ℂ :=
  ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩

theorem hopfZetaSq_def : hopfZetaSq = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by rfl

/-- Real-mode eigenvector `(1, 1, 1)` in `TauCeti.Complexification (Fin 3 → ℝ)`. -/
noncomputable def hopfZeroVec : Complexification (Fin 3 → ℝ) :=
  Complexification.ofReal (thomasDiag 1)

theorem hopfZeroVec_def : hopfZeroVec = Complexification.ofReal (thomasDiag 1) := by rfl

@[simp]
private lemma hopfZeroVec_re (i : Fin 3) : hopfZeroVec.re i = 1 := by
  simp [hopfZeroVec_def]

@[simp]
private lemma hopfZeroVec_im (i : Fin 3) : hopfZeroVec.im i = 0 := by
  simp [hopfZeroVec_def]

private lemma hopfZeroVec_eq : hopfZeroVec = ⟨![1, 1, 1], ![0, 0, 0]⟩ := by
  ext i <;> fin_cases i <;> simp

/-- Right eigenvector `q = (1, ζ², ζ)` in `TauCeti.Complexification (Fin 3 → ℝ)` for eigenvalue
`+i * ω₀` when `cos x₀ = -2 * b < 0`. -/
noncomputable def hopfRightEigvec : Complexification (Fin 3 → ℝ) :=
  ⟨![1, -1 / 2, -1 / 2], ![0, -(Real.sqrt 3 / 2), Real.sqrt 3 / 2]⟩

theorem hopfRightEigvec_def :
    hopfRightEigvec = ⟨![1, -1 / 2, -1 / 2], ![0, -(Real.sqrt 3 / 2), Real.sqrt 3 / 2]⟩ := by rfl

/-- Complex coordinate functional `w ↦ w.re j + i * w.im j` on `Complexification (Fin 3 → ℝ)`. -/
noncomputable def coordComplexCLM (j : Fin 3) : Complexification (Fin 3 → ℝ) →L[ℂ] ℂ where
  toFun w := (w.re j : ℂ) + (w.im j : ℂ) * Complex.I
  map_add' u v := by apply Complex.ext <;> simp
  map_smul' c w := by apply Complex.ext <;> simp; ring
  cont := by
    have hre_fn : (fun w : Complexification (Fin 3 → ℝ) ↦ (w.re j : ℂ)) =
        Complex.ofReal ∘ (fun v : Fin 3 → ℝ ↦ v j) ∘ Complexification.reCLM (Fin 3 → ℝ) :=
      funext fun w ↦ by simp
    have him_fn : (fun w : Complexification (Fin 3 → ℝ) ↦ (w.im j : ℂ)) =
        Complex.ofReal ∘ (fun v : Fin 3 → ℝ ↦ v j) ∘ Complexification.imCLM (Fin 3 → ℝ) :=
      funext fun w ↦ by simp
    have hre : Continuous fun w : Complexification (Fin 3 → ℝ) ↦ (w.re j : ℂ) := by
      rw [hre_fn]
      exact Complex.continuous_ofReal.comp
        ((continuous_apply j).comp (Complexification.reCLM (Fin 3 → ℝ)).continuous)
    have him : Continuous fun w : Complexification (Fin 3 → ℝ) ↦ (w.im j : ℂ) * Complex.I := by
      have him0 : Continuous fun w : Complexification (Fin 3 → ℝ) ↦ (w.im j : ℂ) := by
        rw [him_fn]
        exact Complex.continuous_ofReal.comp
          ((continuous_apply j).comp (Complexification.imCLM (Fin 3 → ℝ)).continuous)
      exact him0.mul continuous_const
    exact hre.add him

theorem coordComplexCLM_def (j : Fin 3) (w : Complexification (Fin 3 → ℝ)) :
    coordComplexCLM j w = (w.re j : ℂ) + (w.im j : ℂ) * Complex.I := by rfl

@[simp]
theorem coordComplexCLM_re (j : Fin 3) (w : Complexification (Fin 3 → ℝ)) :
    (coordComplexCLM j w).re = w.re j := by
  simp [coordComplexCLM_def]

@[simp]
theorem coordComplexCLM_im (j : Fin 3) (w : Complexification (Fin 3 → ℝ)) :
    (coordComplexCLM j w).im = w.im j := by
  simp [coordComplexCLM_def]

private noncomputable def fourierDual0 : Complexification (Fin 3 → ℝ) →L[ℂ] ℂ :=
  (1 / 3 : ℂ) • (coordComplexCLM 0 + coordComplexCLM 1 + coordComplexCLM 2)

/-- Normalized left dual eigenvector `p(w) = (w₀ + ζ w₁ + ζ² w₂) / 3` satisfying `p(q) = 1`. -/
noncomputable def hopfLeftDual : Complexification (Fin 3 → ℝ) →L[ℂ] ℂ :=
  (1 / 3 : ℂ) • (coordComplexCLM 0 + hopfZeta • coordComplexCLM 1 +
    hopfZetaSq • coordComplexCLM 2)

theorem hopfLeftDual_def :
    hopfLeftDual = (1 / 3 : ℂ) • (coordComplexCLM 0 + hopfZeta • coordComplexCLM 1 +
      hopfZetaSq • coordComplexCLM 2) := by rfl

private noncomputable def fourierDualMinus : Complexification (Fin 3 → ℝ) →L[ℂ] ℂ :=
  (1 / 3 : ℂ) • (coordComplexCLM 0 + hopfZetaSq • coordComplexCLM 1 +
    hopfZeta • coordComplexCLM 2)

private lemma sqrt3_mul_self : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num)

private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt3_pow_three : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  rw [pow_succ, sqrt3_sq]

private lemma hopfZeta_mul_hopfZetaSq : hopfZeta * hopfZetaSq = 1 := by
  apply Complex.ext
  · simp [hopfZeta_def, hopfZetaSq_def]; ring_nf; rw [sqrt3_sq]; norm_num
  · simp [hopfZeta_def, hopfZetaSq_def]; ring

/-- Normalization `hopfLeftDual hopfRightEigvec = 1`. -/
@[simp]
theorem hopfLeftDual_hopfRightEigvec : hopfLeftDual hopfRightEigvec = 1 := by
  apply Complex.ext
  · simp [hopfLeftDual_def, hopfRightEigvec_def, hopfZeta_def, hopfZetaSq_def]
    ring_nf; rw [sqrt3_sq]; norm_num
  · simp [hopfLeftDual_def, hopfRightEigvec_def, hopfZeta_def, hopfZetaSq_def]; ring

private lemma fourier_duality :
    fourierDual0 hopfZeroVec = 1 ∧ fourierDual0 hopfRightEigvec = 0 ∧
      fourierDual0 (Complexification.conj (Fin 3 → ℝ) hopfRightEigvec) = 0 ∧
      hopfLeftDual hopfZeroVec = 0 ∧
      hopfLeftDual (Complexification.conj (Fin 3 → ℝ) hopfRightEigvec) = 0 ∧
      fourierDualMinus hopfZeroVec = 0 ∧ fourierDualMinus hopfRightEigvec = 0 ∧
      fourierDualMinus (Complexification.conj (Fin 3 → ℝ) hopfRightEigvec) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [fourierDual0]; ring
  · apply Complex.ext <;> simp [fourierDual0, hopfRightEigvec_def]; ring
  · apply Complex.ext <;> simp [fourierDual0, hopfRightEigvec_def]; ring
  · apply Complex.ext <;> simp [hopfLeftDual_def, hopfZeta_def, hopfZetaSq_def]; ring
  · apply Complex.ext
    · simp [hopfLeftDual_def, hopfRightEigvec_def, hopfZeta_def, hopfZetaSq_def]
      ring_nf; rw [sqrt3_sq]; norm_num
    · simp [hopfLeftDual_def, hopfRightEigvec_def, hopfZeta_def, hopfZetaSq_def]; ring
  · apply Complex.ext <;>
      simp [fourierDualMinus, hopfZeta_def, hopfZetaSq_def]; ring
  · apply Complex.ext
    · simp [fourierDualMinus, hopfRightEigvec_def, hopfZeta_def, hopfZetaSq_def]
      ring_nf; rw [sqrt3_sq]; norm_num
    · simp [fourierDualMinus, hopfRightEigvec_def, hopfZeta_def, hopfZetaSq_def]; ring
  · apply Complex.ext
    · simp [fourierDualMinus, hopfRightEigvec_def, hopfZeta_def, hopfZetaSq_def]
      ring_nf; rw [sqrt3_sq]; norm_num
    · simp [fourierDualMinus, hopfRightEigvec_def, hopfZeta_def, hopfZetaSq_def]; ring

private lemma fourier_decomp (w : Complexification (Fin 3 → ℝ)) :
    fourierDual0 w • hopfZeroVec + hopfLeftDual w • hopfRightEigvec +
      fourierDualMinus w • Complexification.conj (Fin 3 → ℝ) hopfRightEigvec = w := by
  ext i <;> fin_cases i <;>
    simp [fourierDual0, hopfLeftDual_def, fourierDualMinus, hopfZeroVec_eq, hopfRightEigvec_def,
      hopfZeta_def, hopfZetaSq_def] <;>
    ring_nf <;> rw [sqrt3_sq] <;> ring

private lemma complexify_fderiv_eigenbasis {b x₀ : ℝ} (hcos : Real.cos x₀ = -2 * b) :
    let A := (fderiv ℝ (thomasField b) (thomasDiag x₀)).complexify
    let ω₀ : ℝ := Real.sqrt 3 * b
    A hopfZeroVec = ((-3 * b : ℝ) : ℂ) • hopfZeroVec ∧
      A hopfRightEigvec = ((ω₀ : ℂ) * Complex.I) • hopfRightEigvec ∧
      A (Complexification.conj (Fin 3 → ℝ) hopfRightEigvec) =
        (-((ω₀ : ℂ) * Complex.I)) • Complexification.conj (Fin 3 → ℝ) hopfRightEigvec ∧
      hopfLeftDual.comp A = ((ω₀ : ℂ) * Complex.I) • hopfLeftDual := by
  intro A ω₀
  have heig0 : A hopfZeroVec = ((-3 * b : ℝ) : ℂ) • hopfZeroVec := by
    ext i <;> fin_cases i <;> simp [A, hopfZeroVec_def, hcos] <;> ring
  have heig1 : A hopfRightEigvec = ((ω₀ : ℂ) * Complex.I) • hopfRightEigvec := by
    ext i <;> fin_cases i <;> simp [A, hopfRightEigvec_def, hcos, ω₀]
    · ring
    · linear_combination -(b / 2) * sqrt3_mul_self
    · linear_combination (b / 2) * sqrt3_mul_self
    · ring
    · ring
    · ring
  have heig2 : A (Complexification.conj (Fin 3 → ℝ) hopfRightEigvec) =
      (-((ω₀ : ℂ) * Complex.I)) • Complexification.conj (Fin 3 → ℝ) hopfRightEigvec := by
    ext i <;> fin_cases i <;> simp [A, hopfRightEigvec_def, hcos, ω₀]
    · ring
    · linear_combination -(b / 2) * sqrt3_mul_self
    · linear_combination (b / 2) * sqrt3_mul_self
    · ring
    · ring
    · ring
  refine ⟨heig0, heig1, heig2, ?_⟩
  apply ContinuousLinearMap.ext
  intro w
  conv_lhs => rw [ContinuousLinearMap.comp_apply, ← fourier_decomp w]
  simp only [map_add, map_smul, heig0, heig1, heig2, fourier_duality.2.2.2.1,
    fourier_duality.2.2.2.2.1, hopfLeftDual_hopfRightEigvec,
    smul_apply, smul_eq_mul, mul_one]
  ring

private lemma sub_complexify_apply_decomp {b x₀ : ℝ} (hcos : Real.cos x₀ = -2 * b)
    (z : ℂ) (w : Complexification (Fin 3 → ℝ)) :
    let A := (fderiv ℝ (thomasField b) (thomasDiag x₀)).complexify
    let ω₀ : ℝ := Real.sqrt 3 * b
    (z • (1 : Complexification (Fin 3 → ℝ) →L[ℂ] Complexification (Fin 3 → ℝ)) - A) w =
      ((z + 3 * (b : ℂ)) * fourierDual0 w) • hopfZeroVec +
        ((z - (ω₀ : ℂ) * Complex.I) * hopfLeftDual w) • hopfRightEigvec +
        ((z + (ω₀ : ℂ) * Complex.I) * fourierDualMinus w) •
          Complexification.conj (Fin 3 → ℝ) hopfRightEigvec := by
  intro A ω₀
  obtain ⟨heig0, heig1, heig2, -⟩ := complexify_fderiv_eigenbasis hcos
  conv_lhs => rw [← fourier_decomp w]
  simp only [A, sub_apply, smul_apply, one_apply_eq_self, map_add, map_smul, heig0, heig1, heig2]
  have hb3 : ((-3 * b : ℝ) : ℂ) = -3 * (b : ℂ) := by push_cast; ring
  rw [hb3]
  dsimp [ω₀]
  push_cast
  module

private lemma isUnit_sub_complexify_of_ne {b x₀ : ℝ} (hcos : Real.cos x₀ = -2 * b) {z : ℂ}
    (hz0 : z + 3 * (b : ℂ) ≠ 0) (hz1 : z - (Real.sqrt 3 * b : ℝ) * Complex.I ≠ 0)
    (hz2 : z + (Real.sqrt 3 * b : ℝ) * Complex.I ≠ 0) :
    IsUnit (z • (1 : Complexification (Fin 3 → ℝ) →L[ℂ] Complexification (Fin 3 → ℝ)) -
      (fderiv ℝ (thomasField b) (thomasDiag x₀)).complexify) := by
  let A := (fderiv ℝ (thomasField b) (thomasDiag x₀)).complexify
  let ω₀ : ℝ := Real.sqrt 3 * b
  let invOp : Complexification (Fin 3 → ℝ) →L[ℂ] Complexification (Fin 3 → ℝ) :=
    ((z + 3 * (b : ℂ))⁻¹ • fourierDual0).smulRight hopfZeroVec +
      ((z - (ω₀ : ℂ) * Complex.I)⁻¹ • hopfLeftDual).smulRight hopfRightEigvec +
      ((z + (ω₀ : ℂ) * Complex.I)⁻¹ • fourierDualMinus).smulRight
        (Complexification.conj (Fin 3 → ℝ) hopfRightEigvec)
  obtain ⟨hd00, hd01, hd02, hd10, hd12, hd20, hd21, hd22⟩ := fourier_duality
  refine ⟨⟨z • 1 - A, invOp, ?_, ?_⟩, rfl⟩
  · apply ContinuousLinearMap.ext
    intro w
    change (z • 1 - A) (invOp w) = w
    have hin0 : fourierDual0 (invOp w) = (z + 3 * (b : ℂ))⁻¹ * fourierDual0 w := by
      simp [invOp, hd00, hd01, hd02]
    have hin1 : hopfLeftDual (invOp w) = (z - (ω₀ : ℂ) * Complex.I)⁻¹ * hopfLeftDual w := by
      simp [invOp, hd10, hd12, hopfLeftDual_hopfRightEigvec]
    have hin2 : fourierDualMinus (invOp w) = (z + (ω₀ : ℂ) * Complex.I)⁻¹ * fourierDualMinus w := by
      simp [invOp, hd20, hd21, hd22]
    rw [sub_complexify_apply_decomp hcos z (invOp w), hin0, hin1, hin2,
      ← mul_assoc, mul_inv_cancel₀ hz0, one_mul,
      ← mul_assoc, mul_inv_cancel₀ hz1, one_mul,
      ← mul_assoc, mul_inv_cancel₀ hz2, one_mul]
    exact fourier_decomp w
  · apply ContinuousLinearMap.ext
    intro w
    change invOp ((z • 1 - A) w) = w
    have hv0 : invOp hopfZeroVec = (z + 3 * (b : ℂ))⁻¹ • hopfZeroVec := by
      simp [invOp, hd00, hd10, hd20]
    have hv1 : invOp hopfRightEigvec = (z - (ω₀ : ℂ) * Complex.I)⁻¹ • hopfRightEigvec := by
      simp [invOp, hd01, hopfLeftDual_hopfRightEigvec, hd21]
    have hv2 : invOp (Complexification.conj (Fin 3 → ℝ) hopfRightEigvec) =
        (z + (ω₀ : ℂ) * Complex.I)⁻¹ • Complexification.conj (Fin 3 → ℝ) hopfRightEigvec := by
      simp [invOp, hd02, hd12, hd22]
    rw [sub_complexify_apply_decomp hcos z w, map_add, map_add, map_smul, map_smul, map_smul,
      hv0, hv1, hv2, smul_smul, smul_smul, smul_smul]
    dsimp [ω₀]
    rw [mul_right_comm _ _ (z + 3 * (b : ℂ))⁻¹, mul_inv_cancel₀ hz0, one_mul,
      mul_right_comm _ _ (z - ((Real.sqrt 3 * b : ℝ) : ℂ) * Complex.I)⁻¹,
      mul_inv_cancel₀ hz1, one_mul,
      mul_right_comm _ _ (z + ((Real.sqrt 3 * b : ℝ) : ℂ) * Complex.I)⁻¹,
      mul_inv_cancel₀ hz2, one_mul]
    exact fourier_decomp w

private lemma imag_spectrum_thomasField {b x₀ : ℝ} (hb : 0 < b) (hcos : Real.cos x₀ = -2 * b) :
    ∀ z ∈ spectrum ℂ (fderiv ℝ (thomasField b) (thomasDiag x₀)).complexify,
      z.re = 0 →
        z = (Real.sqrt 3 * b : ℝ) * Complex.I ∨ z = -((Real.sqrt 3 * b : ℝ) * Complex.I) := by
  intro z hz hre
  by_contra hnot
  push Not at hnot
  have hz0 : z + 3 * (b : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp [hre] at this
    linarith
  have hz1 : z - (Real.sqrt 3 * b : ℝ) * Complex.I ≠ 0 := sub_ne_zero.mpr hnot.1
  have hz2 : z + (Real.sqrt 3 * b : ℝ) * Complex.I ≠ 0 := fun h ↦
    hnot.2 (eq_neg_of_add_eq_zero_left h)
  exact (spectrum.mem_iff.mp hz) (isUnit_sub_complexify_of_ne hcos hz0 hz1 hz2)

private lemma isSimpleRelativeEigenpair_thomasField {b x₀ : ℝ} (hb : 0 < b)
    (hcos : Real.cos x₀ = -2 * b) :
    IsSimpleRelativeEigenpair 1 (fderiv ℝ (thomasField b) (thomasDiag x₀)).complexify
      ((Real.sqrt 3 * b : ℝ) * Complex.I) hopfRightEigvec := by
  let A := (fderiv ℝ (thomasField b) (thomasDiag x₀)).complexify
  let ω₀ : ℝ := Real.sqrt 3 * b
  have hω₀ : 0 < ω₀ := mul_pos (by positivity) hb
  obtain ⟨hd00, hd01, hd02, hd10, hd12, hd20, hd21, hd22⟩ := fourier_duality
  obtain ⟨-, heig1, -, hpA⟩ := complexify_fderiv_eigenbasis hcos
  rw [isSimpleRelativeEigenpair_iff_not_mem_range]
  have hq_ne : hopfRightEigvec ≠ 0 := fun h ↦ by
    have := congrArg (fun w : Complexification (Fin 3 → ℝ) ↦ w.re 0) h
    simp [hopfRightEigvec_def] at this
  have h0_ne : ((ω₀ : ℂ) * Complex.I) + 3 * (b : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp at this
    linarith
  have h2_ne : ((ω₀ : ℂ) * Complex.I) + ((ω₀ : ℂ) * Complex.I) ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h
    simp at this
    linarith
  refine ⟨hq_ne, by simpa [A, ω₀] using heig1, ?_, ?_, ?_⟩
  · ext w
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
    constructor
    · intro hw
      have hdecomp := sub_complexify_apply_decomp hcos ((ω₀ : ℂ) * Complex.I) w
      change (((ω₀ : ℂ) * Complex.I) • 1 - A) w = _ at hdecomp
      rw [hw, sub_self, zero_mul, zero_smul, add_zero] at hdecomp
      have hc0 : fourierDual0 w = 0 := by
        have h := congrArg fourierDual0 hdecomp.symm
        simp only [map_add, map_smul, hd00, hd02, smul_eq_mul, mul_one, mul_zero, add_zero,
          map_zero] at h
        exact (mul_eq_zero.mp h).resolve_left h0_ne
      have hc2 : fourierDualMinus w = 0 := by
        have h := congrArg fourierDualMinus hdecomp.symm
        simp only [map_add, map_smul, hd20, hd22, smul_eq_mul, mul_zero, mul_one, zero_add,
          map_zero] at h
        exact (mul_eq_zero.mp h).resolve_left h2_ne
      refine ⟨hopfLeftDual w, ?_⟩
      have hf := fourier_decomp w
      rwa [hc0, hc2, zero_smul, zero_smul, zero_add, add_zero] at hf
    · rintro ⟨c, rfl⟩
      change (((ω₀ : ℂ) * Complex.I) • 1 - A) (c • hopfRightEigvec) = 0
      rw [map_smul]
      simp [A, ω₀, heig1]
  · rintro ⟨u, hu⟩
    have hkill : hopfLeftDual ((((ω₀ : ℂ) * Complex.I) • 1 - A) u) = 0 := by
      have hpA' := congrArg (fun φ : Complexification (Fin 3 → ℝ) →L[ℂ] ℂ ↦ φ u) hpA
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        smul_eq_mul] at hpA'
      simp [A, ω₀, hpA']
    have h1 : hopfLeftDual ((1 : Complexification (Fin 3 → ℝ) →L[ℂ] _) hopfRightEigvec) = 1 := by
      simp
    rw [← hu] at h1
    exact zero_ne_one (hkill.symm.trans h1)
  · rw [eq_top_iff]
    intro w _
    rw [Submodule.mem_sup]
    let u : Complexification (Fin 3 → ℝ) :=
      ((((ω₀ : ℂ) * Complex.I + 3 * (b : ℂ))⁻¹ * fourierDual0 w) • hopfZeroVec) +
        ((((ω₀ : ℂ) * Complex.I + (ω₀ : ℂ) * Complex.I)⁻¹ * fourierDualMinus w) •
          Complexification.conj (Fin 3 → ℝ) hopfRightEigvec)
    refine ⟨(((ω₀ : ℂ) * Complex.I) • 1 - A) u, ⟨u, rfl⟩,
      hopfLeftDual w • hopfRightEigvec,
      Submodule.mem_span_singleton.mpr ⟨hopfLeftDual w, by simp⟩, ?_⟩
    have hu_apply := sub_complexify_apply_decomp hcos ((ω₀ : ℂ) * Complex.I) u
    change (((ω₀ : ℂ) * Complex.I) • 1 - A) u = _ at hu_apply
    have hu0 : fourierDual0 u = (((ω₀ : ℂ) * Complex.I + 3 * (b : ℂ))⁻¹ * fourierDual0 w) := by
      simp [u, hd00, hd02]
    have hu2 : fourierDualMinus u =
        ((((ω₀ : ℂ) * Complex.I + (ω₀ : ℂ) * Complex.I)⁻¹ * fourierDualMinus w)) := by
      simp [u, hd20, hd22]
    rw [hu_apply, sub_self, zero_mul, zero_smul, add_zero, hu0, hu2,
      ← mul_assoc, mul_inv_cancel₀ h0_ne, one_mul,
      ← mul_assoc, mul_inv_cancel₀ h2_ne, one_mul, add_right_comm]
    exact fourier_decomp w

/-- **Exact Kuznetsov First Lyapunov Coefficient Formula**: at any diagonal equilibrium
`thomasDiag x₀` of `thomasField b` satisfying `0 < b`, `Real.cos x₀ = -2 * b`, and
`Real.sin x₀ = b * x₀` (covering both `+hopfRoot n` and `-hopfRoot n`), Kuznetsov's first Lyapunov
coefficient equals `-(3 + x₀ ^ 2) / (6 * √3)`. -/
theorem firstLyapunovCoeff_thomasField_eq {b x₀ : ℝ} (hb : 0 < b)
    (hcos : Real.cos x₀ = -2 * b) (hsin : Real.sin x₀ = b * x₀) :
    firstLyapunovCoeff (thomasField b) (thomasDiag x₀) (Real.sqrt 3 * b)
        hopfRightEigvec hopfLeftDual =
      -(3 + x₀ ^ 2) / (6 * Real.sqrt 3) := by
  let ω₀ : ℝ := Real.sqrt 3 * b
  have hω₀ : 0 < ω₀ := mul_pos (by positivity) hb
  have hspec := imag_spectrum_thomasField hb hcos
  have hz₀ : IsUnit (-(fderiv ℝ (thomasField b) (thomasDiag x₀)).complexify) := by
    simpa using isUnit_zero_sub_of_imag_spectrum hω₀ hspec
  have hz₂ : IsUnit (((2 * ω₀ : ℝ) * Complex.I) •
      (1 : Complexification (Fin 3 → ℝ) →L[ℂ] Complexification (Fin 3 → ℝ)) -
      (fderiv ℝ (thomasField b) (thomasDiag x₀)).complexify) :=
    isUnit_two_mul_I_sub_of_imag_spectrum hω₀ hspec
  obtain ⟨heig0, -, heig2, -⟩ := complexify_fderiv_eigenbasis hcos
  let v₀ : Complexification (Fin 3 → ℝ) := (-(x₀ : ℂ) / 3) • hopfZeroVec
  let coeff₂ : ℂ := -((b * x₀ : ℝ) : ℂ) * hopfZeta / ((3 * ω₀ : ℝ) * Complex.I)
  let v₂ : Complexification (Fin 3 → ℝ) :=
    coeff₂ • Complexification.conj (Fin 3 → ℝ) hopfRightEigvec
  have hv₀ : -(fderiv ℝ (thomasField b) (thomasDiag x₀)).complexify v₀ =
      complexifyBilinear (iteratedFDeriv ℝ 2 (thomasField b) (thomasDiag x₀))
        ![hopfRightEigvec, Complexification.conj (Fin 3 → ℝ) hopfRightEigvec] := by
    have hlhs : -(fderiv ℝ (thomasField b) (thomasDiag x₀)).complexify v₀ =
        (-(b * x₀ : ℝ) : ℂ) • hopfZeroVec := by
      dsimp [v₀]
      rw [map_smul, heig0, ← neg_smul, smul_smul]
      congr 1
      push_cast
      ring
    rw [hlhs]
    ext i <;> fin_cases i <;>
      simp [hopfRightEigvec_def, hsin] <;>
      ring_nf <;> rw [sqrt3_sq] <;> ring
  have hv₂ : (((2 * ω₀ : ℝ) * Complex.I) •
      (1 : Complexification (Fin 3 → ℝ) →L[ℂ] Complexification (Fin 3 → ℝ)) -
      (fderiv ℝ (thomasField b) (thomasDiag x₀)).complexify) v₂ =
      complexifyBilinear (iteratedFDeriv ℝ 2 (thomasField b) (thomasDiag x₀))
        ![hopfRightEigvec, hopfRightEigvec] := by
    have h3ω_ne : ((3 * (Real.sqrt 3 * b) : ℝ) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
    have hlhs : (((2 * ω₀ : ℝ) * Complex.I) •
        (1 : Complexification (Fin 3 → ℝ) →L[ℂ] Complexification (Fin 3 → ℝ)) -
        (fderiv ℝ (thomasField b) (thomasDiag x₀)).complexify) v₂ =
        (-((b * x₀ : ℝ) : ℂ) * hopfZeta) •
          Complexification.conj (Fin 3 → ℝ) hopfRightEigvec := by
      dsimp [v₂]
      rw [map_smul, sub_apply, smul_apply, one_apply_eq_self, heig2, ← sub_smul, smul_smul]
      congr 1
      dsimp [coeff₂, ω₀]
      have hadd : ((2 * (Real.sqrt 3 * b) : ℝ) : ℂ) * Complex.I -
          -(((Real.sqrt 3 * b : ℝ) : ℂ) * Complex.I) =
          ((3 * (Real.sqrt 3 * b) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hadd, div_mul_cancel₀ _ h3ω_ne]
    rw [hlhs]
    ext i <;> fin_cases i <;>
      simp [hopfRightEigvec_def, hopfZeta_def, hsin] <;>
      ring_nf <;> rw [sqrt3_sq] <;> ring
  have hg21 := hopfG21_eq_of_solutions hz₀ hz₂ hv₀ hv₂ (p := hopfLeftDual)
  have hC : complexifyTrilinear (iteratedFDeriv ℝ 3 (thomasField b) (thomasDiag x₀))
      ![hopfRightEigvec, hopfRightEigvec, Complexification.conj (Fin 3 → ℝ) hopfRightEigvec] =
      (2 * (b : ℂ) * hopfZetaSq) • hopfRightEigvec := by
    ext i <;> fin_cases i <;>
      simp [hopfRightEigvec_def, hopfZetaSq_def, hcos] <;>
      ring_nf
    · rw [sqrt3_sq]; ring
    · rw [sqrt3_sq]; ring
    · rw [sqrt3_sq]; ring
    · rw [sqrt3_pow_three]; ring
    · rw [sqrt3_pow_three]; ring
  have hB1 : (2 : ℂ) • complexifyBilinear (iteratedFDeriv ℝ 2 (thomasField b) (thomasDiag x₀))
      ![hopfRightEigvec, v₀] =
      ((2 * (b : ℂ) * (x₀ : ℂ) ^ 2 / 3) * hopfZetaSq) • hopfRightEigvec := by
    dsimp [v₀]
    rw [complexifyBilinear_smul_right, smul_smul]
    have hBq0 : complexifyBilinear (iteratedFDeriv ℝ 2 (thomasField b) (thomasDiag x₀))
        ![hopfRightEigvec, hopfZeroVec] =
        (-((b * x₀ : ℝ) : ℂ) * hopfZetaSq) • hopfRightEigvec := by
      ext i <;> fin_cases i <;>
        simp [hopfRightEigvec_def, hopfZeroVec_def, hopfZetaSq_def, hsin] <;>
        ring_nf <;> rw [sqrt3_sq] <;> ring
    rw [hBq0, smul_smul]
    congr 1
    push_cast
    ring
  have hB2 : complexifyBilinear (iteratedFDeriv ℝ 2 (thomasField b) (thomasDiag x₀))
      ![Complexification.conj (Fin 3 → ℝ) hopfRightEigvec, v₂] =
      (-Complex.I * (((b * x₀ ^ 2 : ℝ) : ℂ) / (3 * (Real.sqrt 3 : ℂ)))) • hopfRightEigvec := by
    dsimp [v₂]
    rw [complexifyBilinear_smul_right]
    have hBqq : complexifyBilinear (iteratedFDeriv ℝ 2 (thomasField b) (thomasDiag x₀))
        ![Complexification.conj (Fin 3 → ℝ) hopfRightEigvec,
          Complexification.conj (Fin 3 → ℝ) hopfRightEigvec] =
        (-((b * x₀ : ℝ) : ℂ) * hopfZetaSq) • hopfRightEigvec := by
      ext i <;> fin_cases i <;>
        simp [hopfRightEigvec_def, hopfZetaSq_def, hsin] <;>
        ring_nf <;> rw [sqrt3_sq] <;> ring
    rw [hBqq, smul_smul]
    congr 1
    dsimp [coeff₂, ω₀]
    have hbc_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    have h3s_ne : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hzprod :
        (-((b * x₀ : ℝ) : ℂ) * hopfZeta / (((3 * (Real.sqrt 3 * b) : ℝ) : ℂ) * Complex.I)) *
          (-((b * x₀ : ℝ) : ℂ) * hopfZetaSq) =
        ((b * x₀ : ℝ) : ℂ) ^ 2 * (hopfZeta * hopfZetaSq) /
          (((3 * (Real.sqrt 3 * b) : ℝ) : ℂ) * Complex.I) := by ring
    rw [hzprod, hopfZeta_mul_hopfZetaSq, mul_one]
    push_cast
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero h3s_ne hbc_ne))
      Complex.I_ne_zero)]
    exact (calc -Complex.I * ((b : ℂ) * (x₀ : ℂ) ^ 2 / (3 * (Real.sqrt 3 : ℂ))) *
          (3 * ((Real.sqrt 3 : ℂ) * (b : ℂ)) * Complex.I)
        = -(Complex.I ^ 2) * (((b : ℂ) * (x₀ : ℂ) ^ 2 / (3 * (Real.sqrt 3 : ℂ))) *
            (3 * (Real.sqrt 3 : ℂ))) * (b : ℂ) := by ring
      _ = ((b : ℂ) * (x₀ : ℂ)) ^ 2 := by
          rw [Complex.I_sq, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) h3s_ne)]
          ring).symm
  rw [firstLyapunovCoeff_def, hg21, hC, hB1, hB2, ← add_smul, ← add_smul, map_smul,
    hopfLeftDual_hopfRightEigvec, smul_eq_mul, mul_one]
  have hre : (2 * (b : ℂ) * hopfZetaSq + 2 * (b : ℂ) * (x₀ : ℂ) ^ 2 / 3 * hopfZetaSq +
      -Complex.I * (((b * x₀ ^ 2 : ℝ) : ℂ) / (3 * (Real.sqrt 3 : ℂ)))).re =
      -b * (1 + x₀ ^ 2 / 3) := by
    let c₁ : ℝ := 2 * b + 2 * b * x₀ ^ 2 / 3
    let c₂ : ℝ := b * x₀ ^ 2 / (3 * Real.sqrt 3)
    have h_eq : 2 * (b : ℂ) * hopfZetaSq + 2 * (b : ℂ) * (x₀ : ℂ) ^ 2 / 3 * hopfZetaSq +
        -Complex.I * (((b * x₀ ^ 2 : ℝ) : ℂ) / (3 * (Real.sqrt 3 : ℂ))) =
        (c₁ : ℂ) * hopfZetaSq - Complex.I * (c₂ : ℂ) := by
      dsimp [c₁, c₂]; push_cast; ring
    rw [h_eq]
    simp only [hopfZetaSq_def, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    dsimp [c₁]
    ring
  rw [hre]
  have hs3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  field_simp [hb.ne', hs3.ne']
  ring

/-- Kuznetsov's first Lyapunov coefficient is strictly negative at every diagonal Hopf point
(`l₁ = -(3 + x₀²) / (6 √3) < 0`), confirming supercritical limit-cycle bifurcation. -/
theorem firstLyapunovCoeff_thomasField_neg {b x₀ : ℝ} (hb : 0 < b)
    (hcos : Real.cos x₀ = -2 * b) (hsin : Real.sin x₀ = b * x₀) :
    firstLyapunovCoeff (thomasField b) (thomasDiag x₀) (Real.sqrt 3 * b)
      hopfRightEigvec hopfLeftDual < 0 := by
  rw [firstLyapunovCoeff_thomasField_eq hb hcos hsin, neg_div]
  have hnum : 0 < 3 + x₀ ^ 2 := by positivity
  have hden : 0 < 6 * Real.sqrt 3 := by positivity
  linarith [div_pos hnum hden]

/-! ### 3. Moving Equilibrium Branch, Transversality, and `IsHopfBifurcationAt` -/

/-- At any diagonal Hopf point `(b₀, thomasDiag x₀)` (`0 < b₀`, `cos x₀ = -2 b₀`,
`sin x₀ = b₀ x₀`), there exists a smooth equilibrium curve `xStar : ℝ → Fin 3 → ℝ` through
`thomasDiag x₀` at `b₀` along which `Bifurcation.hopfTransversalityCoeff = -1 - x₀ ^ 2 / 6 < 0`,
`Bifurcation.firstLyapunovCoeff = -(3 + x₀ ^ 2) / (6 * √3) < 0`, and
`Bifurcation.IsHopfBifurcationAt` holds on `Set.univ`. -/
theorem exists_hopfBranch_and_isHopfBifurcationAt {b₀ x₀ : ℝ} (hb₀ : 0 < b₀)
    (hcos : Real.cos x₀ = -2 * b₀) (hsin : Real.sin x₀ = b₀ * x₀) :
    ∃ xStar : ℝ → Fin 3 → ℝ,
      xStar b₀ = thomasDiag x₀ ∧
      (∀ μ, ∃ x : ℝ, xStar μ = thomasDiag x) ∧
      hopfTransversalityCoeff thomasParamField xStar b₀ hopfRightEigvec hopfLeftDual =
        -1 - x₀ ^ 2 / 6 ∧
      hopfTransversalityCoeff thomasParamField xStar b₀ hopfRightEigvec hopfLeftDual < 0 ∧
      firstLyapunovCoeff (thomasField b₀) (xStar b₀) (Real.sqrt 3 * b₀)
        hopfRightEigvec hopfLeftDual = -(3 + x₀ ^ 2) / (6 * Real.sqrt 3) ∧
      firstLyapunovCoeff (thomasField b₀) (xStar b₀) (Real.sqrt 3 * b₀)
        hopfRightEigvec hopfLeftDual < 0 ∧
      IsHopfBifurcationAt thomasParamField Set.univ xStar b₀ (Real.sqrt 3 * b₀)
        hopfRightEigvec hopfLeftDual := by
  let F : ℝ × ℝ → ℝ := fun p ↦ Real.sin p.2 - p.1 * p.2
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞ω) F := by
    change ContDiff ℝ (⊤ : ℕ∞ω) fun p : ℝ × ℝ ↦ Real.sin p.2 - p.1 * p.2
    fun_prop
  have hF0 : F (b₀, x₀) = 0 := by dsimp [F]; linarith
  have hF_slice : HasDerivAt (fun x ↦ F (b₀, x)) (-3 * b₀) x₀ := by
    have h1 := (Real.hasDerivAt_sin x₀).sub ((hasDerivAt_id x₀).const_mul b₀)
    exact h1.congr_deriv (by rw [hcos]; ring)
  have hF_inr : fderiv ℝ F (b₀, x₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      (-3 * b₀) • ContinuousLinearMap.id ℝ ℝ := by
    have hcomp := ((hF_cd.contDiffAt (x := (b₀, x₀))).differentiableAt
      (by decide)).hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_right b₀ x₀)
    have heq := hcomp.unique hF_slice.hasFDerivAt
    apply ContinuousLinearMap.ext
    intro y
    have hy := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L y) heq
    simpa [mul_comm] using hy
  have h3b_ne : -3 * b₀ ≠ 0 := by linarith
  let eL : ℝ ≃L[ℝ] ℝ := Units.mk0 (-3 * b₀) h3b_ne • ContinuousLinearEquiv.refl ℝ ℝ
  have hi : (fderiv ℝ F (b₀, x₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    ⟨eL, by apply ContinuousLinearMap.ext; intro y; simp [eL, hF_inr]⟩
  have hn : (⊤ : ℕ∞ω) ≠ 0 := by decide
  let xCurve : ℝ → ℝ := (hF_cd.contDiffAt (x := (b₀, x₀))).implicitFunction hn hi
  have hxC0 : xCurve b₀ = x₀ :=
    ContDiffAt.implicitFunction_apply_self (hF_cd.contDiffAt (x := (b₀, x₀))) hn hi
  have hxC_cd : ContDiffAt ℝ (⊤ : ℕ∞ω) xCurve b₀ := by
    obtain ⟨U, hU_open, hbU, hcd⟩ := ContDiffOn.exists_isOpen_contDiffOn_implicitFunction
      hF_cd.contDiffOn isOpen_univ (mem_univ (b₀, x₀)) hn hi
    exact hcd.contDiffAt (hU_open.mem_nhds hbU)
  have hxC_sol : ∀ᶠ μ in 𝓝 b₀, F (μ, xCurve μ) = 0 := by
    simpa [hF0] using
      ContDiffAt.eventually_apply_implicitFunction (hF_cd.contDiffAt (x := (b₀, x₀))) hn hi
  have hxC_diff : DifferentiableAt ℝ xCurve b₀ := hxC_cd.differentiableAt hn
  have hdx : HasDerivAt xCurve (-x₀ / (3 * b₀)) b₀ := by
    have hdF : HasDerivAt (fun μ ↦ F (μ, xCurve μ))
        (Real.cos (xCurve b₀) * deriv xCurve b₀ - (1 * xCurve b₀ + b₀ * deriv xCurve b₀)) b₀ := by
      dsimp [F]
      exact (Real.hasDerivAt_sin (xCurve b₀) |>.comp b₀ hxC_diff.hasDerivAt).sub
        ((hasDerivAt_id b₀).mul hxC_diff.hasDerivAt)
    have hd0 : HasDerivAt (fun μ ↦ F (μ, xCurve μ)) 0 b₀ :=
      (hasDerivAt_const b₀ (0 : ℝ)).congr_of_eventuallyEq hxC_sol
    have hlin := hdF.unique hd0
    rw [hxC0, hcos] at hlin
    have hval : deriv xCurve b₀ = -x₀ / (3 * b₀) := by
      rw [eq_div_iff (by positivity)]
      linarith
    exact hval ▸ hxC_diff.hasDerivAt
  let diagCLM : ℝ →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun _ : Fin 3 ↦ ContinuousLinearMap.id ℝ ℝ
  let xStar : ℝ → Fin 3 → ℝ := fun μ ↦ thomasDiag (xCurve μ)
  have hxStar_eq : xStar = diagCLM ∘ xCurve := by ext μ i; simp [xStar, diagCLM]
  have hxStar0 : xStar b₀ = thomasDiag x₀ := by simp [xStar, hxC0]
  have hxStar_cd4 : ContDiffAt ℝ 4 xStar b₀ := by
    rw [hxStar_eq]
    exact diagCLM.contDiff.contDiffAt.comp b₀ (hxC_cd.of_le le_top)
  have hxStar_sol : ∀ᶠ μ in 𝓝 b₀, thomasParamField (μ, xStar μ) = 0 := by
    filter_upwards [hxC_sol] with μ hμ
    rw [thomasParamField_apply, thomasField_thomasDiag_eq_zero_iff]
    dsimp [F] at hμ
    linarith
  have hparam_eq : ∀ μ, (fun x ↦ thomasParamField (μ, x)) = thomasField μ :=
    fun μ ↦ funext fun x ↦ thomasParamField_apply μ x
  let shiftSum : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin 3 ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (i + 1)
  let A_fn : ℝ → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    fun μ ↦ Real.cos (xCurve μ) • shiftSum - μ • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)
  let A'_op : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    (x₀ ^ 2 / 3) • shiftSum - ContinuousLinearMap.id ℝ (Fin 3 → ℝ)
  have hA_eq : ∀ μ, fderiv ℝ (fun x ↦ thomasParamField (μ, x)) (xStar μ) = A_fn μ := fun μ ↦ by
    rw [hparam_eq]
    ext v i
    simp [fderiv_thomasField_apply, xStar, A_fn, shiftSum]
  have hA_deriv : HasDerivAt A_fn A'_op b₀ := by
    have hcos_d : HasDerivAt (fun μ ↦ Real.cos (xCurve μ)) (x₀ ^ 2 / 3) b₀ := by
      have hc := (Real.hasDerivAt_cos (xCurve b₀)).comp b₀ hdx
      refine hc.congr_deriv ?_
      rw [hxC0, hsin]
      field_simp [hb₀.ne']
    exact (hcos_d.smul_const shiftSum).sub
      (((hasDerivAt_id b₀).smul_const (ContinuousLinearMap.id ℝ (Fin 3 → ℝ))).congr_deriv
        (one_smul _ _))
  have htrans_eq : hopfTransversalityCoeff thomasParamField xStar b₀ hopfRightEigvec
      hopfLeftDual = -1 - x₀ ^ 2 / 6 := by
    rw [hopfTransversalityCoeff_of_deriv hA_deriv
      (Eventually.of_forall fun μ ↦ hA_eq μ) hopfRightEigvec hopfLeftDual]
    have hA'q : A'_op.complexify hopfRightEigvec =
        ((((x₀ ^ 2 / 3 : ℝ) : ℂ) * hopfZetaSq - 1)) • hopfRightEigvec := by
      ext i <;> fin_cases i <;>
        simp [A'_op, shiftSum, hopfRightEigvec_def, hopfZetaSq_def, sq] <;>
        ring_nf <;> rw [sqrt3_sq] <;> ring
    rw [hA'q, map_smul, hopfLeftDual_hopfRightEigvec, smul_eq_mul, mul_one]
    simp [hopfZetaSq_def, sq]
    ring
  have htrans_neg : hopfTransversalityCoeff thomasParamField xStar b₀ hopfRightEigvec
      hopfLeftDual < 0 := by
    rw [htrans_eq]; nlinarith [sq_nonneg x₀]
  have hl1_eq : firstLyapunovCoeff (thomasField b₀) (xStar b₀) (Real.sqrt 3 * b₀)
      hopfRightEigvec hopfLeftDual = -(3 + x₀ ^ 2) / (6 * Real.sqrt 3) := by
    rw [hxStar0]
    exact firstLyapunovCoeff_thomasField_eq hb₀ hcos hsin
  have hl1_neg : firstLyapunovCoeff (thomasField b₀) (xStar b₀) (Real.sqrt 3 * b₀)
      hopfRightEigvec hopfLeftDual < 0 := by
    rw [hxStar0]
    exact firstLyapunovCoeff_thomasField_neg hb₀ hcos hsin
  refine ⟨xStar, hxStar0, fun μ ↦ ⟨xCurve μ, rfl⟩, htrans_eq, htrans_neg, hl1_eq, hl1_neg, ?_⟩
  rw [isHopfBifurcationAt_iff, hparam_eq b₀]
  refine ⟨isOpen_univ, mem_univ _, (contDiff_thomasParamField (n := 5)).contDiffOn, hxStar_cd4,
    hxStar_sol, mul_pos (by positivity) hb₀, ?_, hopfLeftDual_hopfRightEigvec, ?_, ?_,
    htrans_neg.ne, hl1_neg.ne⟩
  · simpa [hxStar0] using isSimpleRelativeEigenpair_thomasField hb₀ hcos
  · simpa [hxStar0] using (complexify_fderiv_eigenbasis hcos).2.2.2
  · simpa [hxStar0] using imag_spectrum_thomasField hb₀ hcos

/-- **Infinite Supercritical Hopf Bifurcations in the Thomas System (`§2.2`, `main.tex:138`)**:
for every `n : ℕ`, at the critical parameter `b = hopfParam n > 0`, both symmetric diagonal
equilibria `+thomasDiag (hopfRoot n)` and `-thomasDiag (hopfRoot n)` undergo nondegenerate
supercritical Andronov–Hopf bifurcations (`IsHopfBifurcationAt` with `firstLyapunovCoeff < 0` and
`hopfTransversalityCoeff < 0`). -/
theorem infinite_supercritical_hopf_bifurcations (n : ℕ) :
    (∃ xStarPos : ℝ → Fin 3 → ℝ,
      xStarPos (hopfParam n) = thomasDiag (hopfRoot n) ∧
      hopfTransversalityCoeff thomasParamField xStarPos (hopfParam n)
        hopfRightEigvec hopfLeftDual < 0 ∧
      firstLyapunovCoeff (thomasField (hopfParam n)) (xStarPos (hopfParam n)) (hopfFreq n)
        hopfRightEigvec hopfLeftDual < 0 ∧
      IsHopfBifurcationAt thomasParamField Set.univ xStarPos (hopfParam n) (hopfFreq n)
        hopfRightEigvec hopfLeftDual) ∧
    (∃ xStarNeg : ℝ → Fin 3 → ℝ,
      xStarNeg (hopfParam n) = -thomasDiag (hopfRoot n) ∧
      hopfTransversalityCoeff thomasParamField xStarNeg (hopfParam n)
        hopfRightEigvec hopfLeftDual < 0 ∧
      firstLyapunovCoeff (thomasField (hopfParam n)) (xStarNeg (hopfParam n)) (hopfFreq n)
        hopfRightEigvec hopfLeftDual < 0 ∧
      IsHopfBifurcationAt thomasParamField Set.univ xStarNeg (hopfParam n) (hopfFreq n)
        hopfRightEigvec hopfLeftDual) := by
  constructor
  · obtain ⟨xStar, hx0, -, -, htr, -, hl1, hhopf⟩ :=
      exists_hopfBranch_and_isHopfBifurcationAt (hopfParam_pos n) (cos_hopfRoot_eq n)
        (sin_hopfRoot_eq n)
    exact ⟨xStar, hx0, htr, by simpa [hopfFreq_def] using hl1,
      by simpa [hopfFreq_def] using hhopf⟩
  · have hcos_neg : Real.cos (-hopfRoot n) = -2 * hopfParam n := by
      rw [Real.cos_neg]; exact cos_hopfRoot_eq n
    have hsin_neg : Real.sin (-hopfRoot n) = hopfParam n * (-hopfRoot n) := by
      rw [Real.sin_neg, sin_hopfRoot_eq]; ring
    obtain ⟨xStar, hx0, -, -, htr, -, hl1, hhopf⟩ :=
      exists_hopfBranch_and_isHopfBifurcationAt (hopfParam_pos n) hcos_neg hsin_neg
    rw [thomasDiag_neg] at hx0
    exact ⟨xStar, hx0, htr, by simpa [hopfFreq_def] using hl1,
      by simpa [hopfFreq_def] using hhopf⟩

end Papers.arxiv_2408_09525
