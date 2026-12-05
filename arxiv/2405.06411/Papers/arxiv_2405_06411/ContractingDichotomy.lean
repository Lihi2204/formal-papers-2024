module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Rodrigues Ferreira, Artur Nicolau,
   "Mixing and ergodicity of compositions of inner functions", arXiv:2405.06411,
   https://arxiv.org/abs/2405.06411, DOI: https://doi.org/10.3934/dcds.2024157. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06411.ErgodicCriterion

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.Vitali

/-!
# Contracting Dichotomy for Non-Autonomous Compositions of Inner Functions

Formalizes Theorem A (`\label{thm:limits}`, Benini–Evdoridou–Fagella–Rippon–Stallard 2022 and
Ferreira 2023) of *Mixing and ergodicity of compositions of inner functions* (`arXiv:2405.06411`):

- Quantitative Schwarz-type radial contraction bound
  $\|g(z)\| \le \|z\| \exp(-\frac{1 - \|z\|}{2}(1 - \|g'(0)\|))$ for holomorphic self-maps of
  $\mathbb{D}$ fixing $0$ (`norm_apply_le_norm_mul_exp_of_apply_zero`,
  `norm_innerCompSeq_le_exp_sum`).
- Characterization of contracting sequences of inner functions fixing $0$:
  `IsContractingInnerSeq g ↔ ¬ Summable (fun n ↦ 1 - ‖deriv (g n) 0‖)`
  (`isContractingInnerSeq_iff_not_summable_one_sub_norm_deriv`).
- Subsequential limit structure in the non-contracting regime: every pointwise limit function on
  $\mathbb{D}$ of a subsequence of $\{G_n\}$ is a non-constant inner function fixing $0$
  (`tendsto_subseq_innerCompSeq_isInnerFunction`), and any two subsequential limit functions
  $H_1, H_2$ satisfy $H_1 = \lambda H_2$ for some $\lambda \in \partial\mathbb{D}$
  (`tendsto_subseq_innerCompSeq_unit_mul`).

## Main declarations

- `Papers.«arxiv-2405.06411».norm_apply_le_norm_of_mapsTo_closedBall`,
  `Papers.«arxiv-2405.06411».norm_deriv_zero_le_one_of_mapsTo_closedBall`,
  `Papers.«arxiv-2405.06411».norm_apply_le_norm_mul_exp_of_apply_zero`,
  `Papers.«arxiv-2405.06411».norm_innerCompSeq_le_exp_sum`
- `Papers.«arxiv-2405.06411».isContractingInnerSeq_iff_not_summable_one_sub_norm_deriv`
- `Papers.«arxiv-2405.06411».tendsto_subseq_innerCompSeq_isInnerFunction`,
  `Papers.«arxiv-2405.06411».tendsto_subseq_innerCompSeq_unit_mul`

## Source correspondence

- `\label{thm:limits}` (part (a)): `isContractingInnerSeq_iff_not_summable_one_sub_norm_deriv`.
- `\label{thm:limits}` (part (b)): `tendsto_subseq_innerCompSeq_isInnerFunction`,
  `tendsto_subseq_innerCompSeq_unit_mul`.
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2405_06411

/-! ### Schwarz-Type Radial Contraction Bounds -/

section SchwarzBounds

private def divZeroAux (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 0 then deriv g 0 else g z / z

private lemma differentiableOn_divZeroAux {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hg0 : g 0 = 0) :
    DifferentiableOn ℂ (divZeroAux g) (ball (0 : ℂ) 1) := by
  have hd0 : HasDerivAt g (deriv g 0) 0 :=
    (hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
  have htend0 : Tendsto (fun z : ℂ ↦ g z / z) (𝓝[≠] 0) (𝓝 (deriv g 0)) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp hd0
    refine h.congr fun z ↦ ?_
    simp [hg0, div_eq_inv_mul]
  have hcat0 : ContinuousAt (divZeroAux g) 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend0 ε hε
    refine ⟨δ, hδ0, fun {w} hw ↦ ?_⟩
    by_cases hw0 : w = 0
    · subst hw0; simp [hε]
    · simp only [divZeroAux, hw0, ↓reduceIte]
      exact hδ hw0 hw
  have hdiff_off : DifferentiableOn ℂ (divZeroAux g) (ball (0 : ℂ) 1 \ {0}) := by
    have hcongr : EqOn (divZeroAux g) (fun z ↦ g z / z) (ball (0 : ℂ) 1 \ {0}) := fun z hz ↦ by
      simp only [divZeroAux, ite_eq_right_iff]
      intro h0
      exact False.elim (hz.2 h0)
    exact ((hg.mono sdiff_subset).div differentiableOn_id fun _ hz ↦ hz.2).congr hcongr
  exact (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mp ⟨hdiff_off, hcat0⟩

private lemma norm_divZeroAux_le_one {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hg0 : g 0 = 0)
    (hmaps : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖divZeroAux g z‖ ≤ 1 := by
  have hd_h := differentiableOn_divZeroAux hg hg0
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hle_inv : ∀ r : ℝ, ‖z‖ < r → r < 1 → ‖divZeroAux g z‖ ≤ r⁻¹ := by
    intro r hzr hr1
    have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
    have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
      rw [mem_ball_zero_iff]
      exact (mem_closedBall_zero_iff.mp hw).trans_lt hr1
    have hdiffcl : DiffContOnCl ℂ (divZeroAux g) (closedBall (0 : ℂ) r) :=
      ⟨hd_h.mono hsub,
        (closure_closedBall (x := (0 : ℂ)) (ε := r)).symm ▸ (hd_h.continuousOn.mono hsub)⟩
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (isCompact_closedBall 0 r).isBounded hdiffcl
      (fun w hw ↦ ?_) ((closure_closedBall (x := (0 : ℂ)) (ε := r)).symm ▸
        (mem_closedBall_zero_iff.mpr hzr.le))
    have hws : w ∈ sphere (0 : ℂ) r := frontier_closedBall_subset_sphere hw
    have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm] using hws
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (hwn ▸ hr0.ne')
    have hwb : w ∈ ball (0 : ℂ) 1 := hsub (sphere_subset_closedBall hws)
    simp only [divZeroAux, hw0, ↓reduceIte, norm_div, hwn, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (hmaps w hwb) hr0.le
  have htend : Tendsto (fun n : ℕ ↦ (1 - (1 - ‖z‖) / ((n : ℝ) + 2))⁻¹) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 - ‖z‖) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := 1 - ‖z‖)).mul
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
      rw [mul_zero] at h1
      refine h1.congr fun n ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (1 - ‖z‖) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      rwa [sub_zero] at h2
    have h3 := h1.inv₀ one_ne_zero
    rwa [inv_one] at h3
  refine ge_of_tendsto' htend fun n ↦ ?_
  have hpos1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfrac_pos : 0 < (1 - ‖z‖) / ((n : ℝ) + 2) := div_pos hpos1z (by linarith)
  have hfrac_lt : (1 - ‖z‖) / ((n : ℝ) + 2) < 1 - ‖z‖ :=
    div_lt_self hpos1z (by linarith)
  exact hle_inv _ (by linarith) (by linarith)

/-- Schwarz's lemma (`‖g(z)‖ ≤ ‖z‖`) for holomorphic maps `ball 0 1 → closedBall 0 1` fixing `0`. -/
theorem norm_apply_le_norm_of_mapsTo_closedBall {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hg0 : g 0 = 0)
    (hmaps : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖g z‖ ≤ ‖z‖ := by
  by_cases hz0 : z = 0
  · simp [hz0, hg0]
  · have h1 := norm_divZeroAux_le_one hg hg0 hmaps hz
    simp only [divZeroAux, hz0, ↓reduceIte, norm_div] at h1
    exact (div_le_one (norm_pos_iff.mpr hz0)).mp h1

/-- Derivative bound `‖g'(0)‖ ≤ 1` for holomorphic maps `ball 0 1 → closedBall 0 1` fixing `0`. -/
theorem norm_deriv_zero_le_one_of_mapsTo_closedBall {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hg0 : g 0 = 0)
    (hmaps : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1) :
    ‖deriv g 0‖ ≤ 1 := by
  simpa [divZeroAux] using norm_divZeroAux_le_one hg hg0 hmaps (mem_ball_self zero_lt_one)

private lemma norm_moebius_le_one {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    ‖(w - a) / (1 - star a * w)‖ ≤ 1 := by
  have hden_ne : 1 - star a * w ≠ 0 := by
    intro h0
    have heq : star a * w = 1 := (sub_eq_zero.mp h0).symm
    have h1 : ‖star a * w‖ = 1 := by rw [heq, norm_one]
    rw [norm_mul, norm_star] at h1
    nlinarith [norm_nonneg a, norm_nonneg w]
  rw [norm_div, div_le_one (norm_pos_iff.mpr hden_ne),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  have hid : Complex.normSq (1 - star a * w) - Complex.normSq (w - a) =
      (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, sub_re, sub_im, one_re, one_im, mul_re, mul_im,
      star_def, conj_re, conj_im]
    ring
  have ha2 : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a]
  have hw2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  nlinarith

private lemma norm_inv_moebius_le {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    ‖(w + a) / (1 + star a * w)‖ ≤ (‖w‖ + ‖a‖) / (1 + ‖a‖ * ‖w‖) := by
  have hden_ne : 1 + star a * w ≠ 0 := by
    intro h0
    have heq : star a * w = -1 := eq_neg_of_add_eq_zero_right h0
    have h1 : ‖star a * w‖ = 1 := by rw [heq, norm_neg, norm_one]
    rw [norm_mul, norm_star] at h1
    nlinarith [norm_nonneg a, norm_nonneg w]
  have hrhs_den : 0 < 1 + ‖a‖ * ‖w‖ := by positivity
  rw [norm_div, div_le_div_iff₀ (norm_pos_iff.mpr hden_ne) hrhs_den,
    ← sq_le_sq₀ (mul_nonneg (norm_nonneg _) (by positivity))
      (mul_nonneg (by positivity) (norm_nonneg _)),
    mul_pow, mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  have hid : Complex.normSq (1 + star a * w) - Complex.normSq (w + a) =
      (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, add_re, add_im, one_re, one_im, mul_re, mul_im,
      star_def, conj_re, conj_im]
    ring
  have hid2 : (1 + ‖a‖ * ‖w‖) ^ 2 - (‖w‖ + ‖a‖) ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) := by ring
  have htri : Complex.normSq (w + a) ≤ (‖w‖ + ‖a‖) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le w a)
  have ha2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hw2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hprod_pos : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) := mul_pos ha2 hw2
  nlinarith

/-- Quantitative Schwarz-type radial contraction estimate for holomorphic self-maps of `ball 0 1`
fixing `0`: `‖g(z)‖ ≤ ‖z‖ * exp(-(1 - ‖z‖)/2 * (1 - ‖g'(0)‖))`. -/
theorem norm_apply_le_norm_mul_exp_of_apply_zero {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hg0 : g 0 = 0)
    (hmaps : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖g z‖ ≤ ‖z‖ * Real.exp (-(1 - ‖z‖) / 2 * (1 - ‖deriv g 0‖)) := by
  have hd_le : ‖deriv g 0‖ ≤ 1 := norm_deriv_zero_le_one_of_mapsTo_closedBall hg hg0 hmaps
  have hgz_le : ‖g z‖ ≤ ‖z‖ := norm_apply_le_norm_of_mapsTo_closedBall hg hg0 hmaps hz
  rcases eq_or_lt_of_le hd_le with hd1 | hd_lt
  · simp [hd1, hgz_le]
  · by_cases hz0 : z = 0
    · simp [hz0, hg0]
    · set a : ℂ := deriv g 0
      set h : ℂ → ℂ := divZeroAux g
      have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := differentiableOn_divZeroAux hg hg0
      have hh_bd : ∀ w ∈ ball (0 : ℂ) 1, ‖h w‖ ≤ 1 := fun w hw ↦
        norm_divZeroAux_le_one hg hg0 hmaps hw
      let φ : ℂ → ℂ := fun u ↦ (u - a) / (1 - star a * u)
      let ψ : ℂ → ℂ := φ ∘ h
      have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) := by
        intro w hw
        have h1 : DifferentiableWithinAt ℂ h (ball (0 : ℂ) 1) w := hh_diff w hw
        have hden : 1 - star a * h w ≠ 0 := by
          intro h0
          have heq : star a * h w = 1 := (sub_eq_zero.mp h0).symm
          have hnorm : ‖star a * h w‖ = 1 := by rw [heq, norm_one]
          rw [norm_mul, norm_star] at hnorm
          nlinarith [norm_nonneg a, norm_nonneg (h w), hh_bd w hw]
        have h2 : DifferentiableAt ℂ φ (h w) :=
          ((differentiableAt_id.sub (differentiableAt_const a)).div
            ((differentiableAt_const 1).sub
              ((differentiableAt_const (star a)).mul differentiableAt_id))
            hden)
        exact h2.comp_differentiableWithinAt w h1
      have hψ0 : ψ 0 = 0 := by
        simp [ψ, φ, h, divZeroAux, a]
      have hψ_bd : ∀ w ∈ ball (0 : ℂ) 1, ‖ψ w‖ ≤ 1 := fun w hw ↦
        norm_moebius_le_one hd_lt (hh_bd w hw)
      have hψz : ‖ψ z‖ ≤ ‖z‖ := norm_apply_le_norm_of_mapsTo_closedBall hψ_diff hψ0 hψ_bd hz
      have hden_z : 1 - star a * h z ≠ 0 := by
        intro h0
        have heq : star a * h z = 1 := (sub_eq_zero.mp h0).symm
        have hnorm : ‖star a * h z‖ = 1 := by rw [heq, norm_one]
        rw [norm_mul, norm_star] at hnorm
        nlinarith [norm_nonneg a, norm_nonneg (h z), hh_bd z hz]
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hψz_lt : ‖ψ z‖ < 1 := hψz.trans_lt hz1
      have hden_inv : 1 + star a * ψ z ≠ 0 := by
        intro h0
        have heq : star a * ψ z = -1 := eq_neg_of_add_eq_zero_right h0
        have hnorm : ‖star a * ψ z‖ = 1 := by rw [heq, norm_neg, norm_one]
        rw [norm_mul, norm_star] at hnorm
        nlinarith [norm_nonneg a, norm_nonneg (ψ z)]
      have h_inv_eq : h z = (ψ z + a) / (1 + star a * ψ z) := by
        have hψ_def : ψ z = (h z - a) / (1 - star a * h z) := rfl
        rw [mul_comm (star a) (h z)] at hψ_def hden_z
        rw [eq_div_iff hden_inv, hψ_def]
        field_simp [hden_z, hden_inv]
        ring
      have hden_pos : 0 < 1 + ‖a‖ * ‖z‖ := by positivity
      have hhz_bound : ‖h z‖ ≤ (‖z‖ + ‖a‖) / (1 + ‖a‖ * ‖z‖) := by
        rw [h_inv_eq]
        refine (norm_inv_moebius_le hd_lt hψz_lt).trans ?_
        rw [div_le_div_iff₀ (by positivity) hden_pos]
        have ha2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
        nlinarith [norm_nonneg a]
      have hstep_exp : (‖z‖ + ‖a‖) / (1 + ‖a‖ * ‖z‖) ≤
          Real.exp (-(1 - ‖z‖) / 2 * (1 - ‖a‖)) := by
        have h1sub : (‖z‖ + ‖a‖) / (1 + ‖a‖ * ‖z‖) =
            1 - (1 - ‖z‖) * (1 - ‖a‖) / (1 + ‖a‖ * ‖z‖) := by
          field_simp [hden_pos.ne']
          ring
        have h2le : (1 - ‖z‖) * (1 - ‖a‖) / 2 ≤
            (1 - ‖z‖) * (1 - ‖a‖) / (1 + ‖a‖ * ‖z‖) := by
          apply div_le_div_of_nonneg_left
            (mul_nonneg (sub_nonneg.mpr hz1.le) (sub_nonneg.mpr hd_le)) hden_pos
          nlinarith [norm_nonneg a, norm_nonneg z]
        have hexp := Real.add_one_le_exp (-(1 - ‖z‖) / 2 * (1 - ‖a‖))
        linarith
      have hgz_eq : ‖g z‖ = ‖z‖ * ‖h z‖ := by
        simp only [h, divZeroAux, hz0, ↓reduceIte, norm_div]
        field_simp [norm_ne_zero_iff.mpr hz0]
      rw [hgz_eq]
      exact mul_le_mul_of_nonneg_left (hhz_bound.trans hstep_exp) (norm_nonneg z)

/-- Iterated radial contraction bound along forward compositions `G_n`:
`‖G_n(z)‖ ≤ ‖z‖ * exp(-(1 - ‖z‖)/2 * ∑_{k < n} (1 - ‖g_k'(0)‖))`. -/
theorem norm_innerCompSeq_le_exp_sum {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (n : ℕ) :
    ‖innerCompSeq g n z‖ ≤
      ‖z‖ * Real.exp (-(1 - ‖z‖) / 2 * ∑ k ∈ Finset.range n, (1 - ‖deriv (g k) 0‖)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hGn_mem : innerCompSeq g n z ∈ ball (0 : ℂ) 1 :=
        (isInnerFunction_innerCompSeq hg n).mapsTo hz
      have hGn_le : ‖innerCompSeq g n z‖ ≤ ‖z‖ :=
        norm_apply_le_norm_of_mapsTo_closedBall
          (isInnerFunction_innerCompSeq hg n).differentiableOn
          (innerCompSeq_apply_zero hg0 n)
          (fun w hw ↦ ((isInnerFunction_innerCompSeq hg n).norm_lt_one hw).le) hz
      have hstep := norm_apply_le_norm_mul_exp_of_apply_zero
        (hg n).differentiableOn (hg0 n) (fun w hw ↦ ((hg n).norm_lt_one hw).le) hGn_mem
      have hd_nonneg : 0 ≤ 1 - ‖deriv (g n) 0‖ :=
        sub_nonneg.mpr (norm_deriv_zero_le_one_of_mapsTo_closedBall
          (hg n).differentiableOn (hg0 n) (fun w hw ↦ ((hg n).norm_lt_one hw).le))
      have hexp_mono : Real.exp (-(1 - ‖innerCompSeq g n z‖) / 2 * (1 - ‖deriv (g n) 0‖)) ≤
          Real.exp (-(1 - ‖z‖) / 2 * (1 - ‖deriv (g n) 0‖)) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      rw [innerCompSeq_succ, Function.comp_apply, Finset.sum_range_succ, mul_add, Real.exp_add,
        ← mul_assoc]
      calc ‖g n (innerCompSeq g n z)‖
          ≤ ‖innerCompSeq g n z‖ *
              Real.exp (-(1 - ‖innerCompSeq g n z‖) / 2 * (1 - ‖deriv (g n) 0‖)) := hstep
        _ ≤ ‖innerCompSeq g n z‖ *
              Real.exp (-(1 - ‖z‖) / 2 * (1 - ‖deriv (g n) 0‖)) :=
            mul_le_mul_of_nonneg_left hexp_mono (norm_nonneg _)
        _ ≤ (‖z‖ * Real.exp (-(1 - ‖z‖) / 2 * ∑ k ∈ Finset.range n, (1 - ‖deriv (g k) 0‖))) *
              Real.exp (-(1 - ‖z‖) / 2 * (1 - ‖deriv (g n) 0‖)) :=
            mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le

end SchwarzBounds

/-! ### Theorem A: Contracting Dichotomy and Subsequential Limits -/

section TheoremA

private lemma tail_block_deriv_lower_bound {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0)
    (hsum : Summable (fun n ↦ 1 - ‖deriv (g n) 0‖)) :
    ∃ M : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, M ≤ n → c ≤ ‖deriv (innerCompBlock g M n) 0‖ := by
  have htend0 : Tendsto (fun n ↦ 1 - ‖deriv (g n) 0‖) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend0 (1 / 2) (by norm_num)
  refine ⟨M, Real.exp (-2 * ∑' k : ℕ, (1 - ‖deriv (g (k + M)) 0‖)), Real.exp_pos _, ?_⟩
  intro n hmn
  rw [deriv_innerCompBlock_zero hg hg0 hmn, norm_prod]
  have hpos_prod : ∀ k ∈ Finset.Ico M n, 1 / 2 ≤ ‖deriv (g k) 0‖ := by
    intro k hk
    have hkM : M ≤ k := (Finset.mem_Ico.mp hk).1
    have hdist := hM k hkM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr
      (norm_deriv_zero_le_one_of_mapsTo_closedBall (hg k).differentiableOn (hg0 k)
        (fun w hw ↦ ((hg k).norm_lt_one hw).le)))] at hdist
    linarith
  have hlog_sum : -2 * ∑ k ∈ Finset.Ico M n, (1 - ‖deriv (g k) 0‖) ≤
      ∑ k ∈ Finset.Ico M n, Real.log ‖deriv (g k) 0‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_pos : 0 < ‖deriv (g k) 0‖ := by linarith [hpos_prod k hk]
    have hk1 : ‖deriv (g k) 0‖ ≤ 1 := norm_deriv_zero_le_one_of_mapsTo_closedBall
      (hg k).differentiableOn (hg0 k) (fun w hw ↦ ((hg k).norm_lt_one hw).le)
    have hpos_k := hpos_prod k hk
    have hinv := Real.one_sub_inv_le_log_of_pos hk_pos
    have h2 : -2 * (1 - ‖deriv (g k) 0‖) ≤ 1 - ‖deriv (g k) 0‖⁻¹ := by
      rw [← one_div]
      field_simp [hk_pos.ne']
      nlinarith
    linarith [hinv, h2]
  have hsum_tail : ∑ k ∈ Finset.Ico M n, (1 - ‖deriv (g k) 0‖) ≤
      ∑' k : ℕ, (1 - ‖deriv (g (k + M)) 0‖) := by
    have hshift : ∑ k ∈ Finset.Ico M n, (1 - ‖deriv (g k) 0‖) =
        ∑ j ∈ Finset.range (n - M), (1 - ‖deriv (g (j + M)) 0‖) := by
      have h1 := Finset.sum_Ico_add' (fun j ↦ 1 - ‖deriv (g j) 0‖) 0 (n - M) M
      rw [zero_add, Nat.sub_add_cancel hmn] at h1
      rw [← h1, Nat.Ico_zero_eq_range]
    rw [hshift]
    have hsum_shift : Summable (fun j : ℕ ↦ 1 - ‖deriv (g (j + M)) 0‖) :=
      (summable_nat_add_iff M).mpr hsum
    exact hsum_shift.sum_le_tsum (Finset.range (n - M)) fun j _ ↦
      sub_nonneg.mpr (norm_deriv_zero_le_one_of_mapsTo_closedBall
        (hg (j + M)).differentiableOn (hg0 (j + M))
        (fun w hw ↦ ((hg (j + M)).norm_lt_one hw).le))
  calc Real.exp (-2 * ∑' k : ℕ, (1 - ‖deriv (g (k + M)) 0‖))
      ≤ Real.exp (-2 * ∑ k ∈ Finset.Ico M n, (1 - ‖deriv (g k) 0‖)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ ≤ Real.exp (∑ k ∈ Finset.Ico M n, Real.log ‖deriv (g k) 0‖) :=
        Real.exp_le_exp.mpr hlog_sum
    _ = ∏ k ∈ Finset.Ico M n, ‖deriv (g k) 0‖ := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        exact Real.exp_log (by linarith [hpos_prod k hk])

private lemma isOpen_image_ball_of_nonconst {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hnonconst : ¬ ∀ z ∈ ball (0 : ℂ) 1, f z = 0) :
    IsOpen (f '' ball (0 : ℂ) 1) := by
  refine ((hf.analyticOnNhd isOpen_ball).is_constant_or_isOpen
    (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left ?_ (ball (0 : ℂ) 1) Subset.rfl isOpen_ball
  rintro ⟨c, hc⟩
  have hc0 : c = 0 := (@hc 0 (mem_ball_self zero_lt_one)).symm.trans hf0
  exact hnonconst fun z hz ↦ (@hc z hz).trans hc0

private lemma accPt_zero_of_isOpen_mem {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) :
    AccPt (0 : ℂ) (𝓟 U) := by
  rw [accPt_iff_frequently_nhdsNE, Filter.frequently_iff]
  intro V hV
  obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hU 0 h0
  obtain ⟨s, hs0, hsV⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp hV
  have hmin : 0 < min r s := lt_min hr0 hs0
  let ρ : ℝ := min r s / 2
  have hρ0 : 0 < ρ := half_pos hmin
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  refine ⟨(ρ : ℂ), hsV ⟨?_, hρ_ne⟩, hrU ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_of_nonneg hρ0.le]
    dsimp only [ρ]
    linarith [min_le_right r s]
  · rw [mem_ball_zero_iff, Complex.norm_of_nonneg hρ0.le]
    dsimp only [ρ]
    linarith [min_le_left r s]

private lemma tendsto_apply_of_tendstoLocallyUniformlyOn
    {F : ℕ → ℂ → ℂ} {Φ : ℂ → ℂ} {u : ℕ → ℂ} {y : ℂ}
    (hloc : TendstoLocallyUniformlyOn F Φ atTop (ball (0 : ℂ) 1))
    (hΦ : ContinuousAt Φ y) (hy : y ∈ ball (0 : ℂ) 1)
    (hu : Tendsto u atTop (𝓝 y)) :
    Tendsto (fun k ↦ F k (u k)) atTop (𝓝 (Φ y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t, ht_nhds, ht_unif⟩ :=
    hloc _ (Metric.dist_mem_uniformity (half_pos hε)) y hy
  rw [nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds hy)] at ht_nhds
  have hev_u : ∀ᶠ k in atTop, u k ∈ t := hu.eventually ht_nhds
  have hev_Φ : ∀ᶠ k in atTop, dist (Φ (u k)) (Φ y) < ε / 2 :=
    (hΦ.tendsto.comp hu).eventually (Metric.ball_mem_nhds (Φ y) (half_pos hε))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht_unif.and (hev_u.and hev_Φ))
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN k hk
  calc dist (F k (u k)) (Φ y)
      ≤ dist (F k (u k)) (Φ (u k)) + dist (Φ (u k)) (Φ y) := dist_triangle _ _ _
    _ = dist (Φ (u k)) (F k (u k)) + dist (Φ (u k)) (Φ y) := by rw [dist_comm]
    _ < ε / 2 + ε / 2 := add_lt_add (h1 (u k) h2) h3
    _ = ε := add_halves ε

private lemma not_tendsto_zero_of_summable_one_sub {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0)
    (hsum : Summable (fun n ↦ 1 - ‖deriv (g n) 0‖))
    {sub : ℕ → ℕ} (hsub : StrictMono sub) :
    ¬ ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k ↦ innerCompSeq g (sub k) z) atTop (𝓝 0) := by
  intro hpt0
  obtain ⟨M, c, hc0, hM⟩ := tail_block_deriv_lower_bound hg hg0 hsum
  let GM := innerCompSeq g M
  have hGM_inner : Complex.IsInnerFunction GM := isInnerFunction_innerCompSeq hg M
  have hGM_nonconst : ¬ ∀ z ∈ ball (0 : ℂ) 1, GM z = 0 := by
    intro h0
    apply Complex.not_isInnerFunction_const 0
    exact hGM_inner.congr_ball fun z hz ↦ h0 z hz
  let U : Set ℂ := GM '' (ball (0 : ℂ) 1)
  have hU_open : IsOpen U :=
    isOpen_image_ball_of_nonconst hGM_inner.differentiableOn
      (innerCompSeq_apply_zero hg0 M) hGM_nonconst
  have hU_sub : U ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact hGM_inner.mapsTo hz
  have h0U : (0 : ℂ) ∈ U := ⟨0, mem_ball_self zero_lt_one, innerCompSeq_apply_zero hg0 M⟩
  let F : ℕ → ℂ → ℂ := fun k ↦ innerCompBlock g M (sub k)
  have hF_diff : ∀ k, DifferentiableOn ℂ (F k) (ball (0 : ℂ) 1) := fun k ↦
    (isInnerFunction_innerCompBlock hg M (sub k)).differentiableOn
  have hF_bdd : TauCeti.IsLocallyBoundedOn F (ball (0 : ℂ) 1) := by
    simp only [TauCeti.isLocallyBoundedOn_def]
    exact fun _ hK_sub _ ↦
      ⟨1, fun k w hw ↦ ((isInnerFunction_innerCompBlock hg M (sub k)).norm_lt_one (hK_sub hw)).le⟩
  have hF_pt : ∀ w ∈ U, ∃ L, Tendsto (fun k ↦ F k w) atTop (𝓝 L) := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨0, ?_⟩
    have hev : ∀ᶠ k in atTop, F k (GM z) = innerCompSeq g (sub k) z := by
      filter_upwards [Filter.eventually_ge_atTop M] with k hk
      have hmk : M ≤ sub k := hk.trans (hsub.id_le k)
      dsimp [F, GM]
      rw [← Function.comp_apply (f := innerCompBlock g M (sub k)),
        innerCompBlock_comp_innerCompSeq g hmk]
    rw [tendsto_congr' hev]
    exact hpt0 z hz
  obtain ⟨L, hL_diff, hL_loc⟩ := TauCeti.vitali isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
    hF_diff hF_bdd hU_sub (mem_ball_self zero_lt_one) (accPt_zero_of_isOpen_mem hU_open h0U) hF_pt
  have hL_zero_U : EqOn L 0 U := by
    rintro _ ⟨z, hz, rfl⟩
    have hev : ∀ᶠ k in atTop, F k (GM z) = innerCompSeq g (sub k) z := by
      filter_upwards [Filter.eventually_ge_atTop M] with k hk
      have hmk : M ≤ sub k := hk.trans (hsub.id_le k)
      dsimp [F, GM]
      rw [← Function.comp_apply (f := innerCompBlock g M (sub k)),
        innerCompBlock_comp_innerCompSeq g hmk]
    have hlim1 : Tendsto (fun k ↦ F k (GM z)) atTop (𝓝 (L (GM z))) :=
      hL_loc.tendsto_at (hU_sub ⟨z, hz, rfl⟩)
    have hlim2 : Tendsto (fun k ↦ F k (GM z)) atTop (𝓝 0) :=
      (tendsto_congr' hev).mpr (hpt0 z hz)
    exact tendsto_nhds_unique hlim1 hlim2
  have hL_zero : EqOn L 0 (ball (0 : ℂ) 1) :=
    (hL_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      analyticOnNhd_const (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one)
      ((accPt_iff_frequently_nhdsNE.mp (accPt_zero_of_isOpen_mem hU_open h0U)).mono
        fun _ hw ↦ hL_zero_U hw)
  have hderiv_tend : Tendsto (fun k ↦ deriv (F k) 0) atTop (𝓝 (deriv L 0)) :=
    (hL_loc.deriv (Eventually.of_forall hF_diff) isOpen_ball).tendsto_at (mem_ball_self zero_lt_one)
  have hderivL0 : deriv L 0 = 0 := by
    have hcongr : L =ᶠ[𝓝 0] (0 : ℂ → ℂ) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hL_zero
    rw [hcongr.deriv_eq]
    simp
  rw [hderivL0] at hderiv_tend
  have hnorm_tend := tendsto_zero_iff_norm_tendsto_zero.mp hderiv_tend
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hnorm_tend (c / 2) (half_pos hc0)
  let k0 := max K M
  have hk0M : M ≤ sub k0 := (le_max_right K M).trans (hsub.id_le k0)
  have h1 := hM (sub k0) hk0M
  have h2 := hK k0 (le_max_left K M)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h2
  linarith

/-- **Theorem A(a) (`\label{thm:limits}(a)`)**: a sequence `{g_n}` of inner functions fixing `0`
is contracting if and only if `∑_{n ≥ 0} (1 - |g_n'(0)|) = ∞`. -/
theorem isContractingInnerSeq_iff_not_summable_one_sub_norm_deriv {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0) :
    IsContractingInnerSeq g ↔ ¬ Summable (fun n ↦ 1 - ‖deriv (g n) 0‖) := by
  constructor
  · intro hcont hsum
    apply not_tendsto_zero_of_summable_one_sub hg hg0 hsum strictMono_id
    intro z hz
    exact hcont.tendsto_at hz
  · intro hnsum
    rw [isContractingInnerSeq_def, tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK_sub hK_comp
    rw [tendstoUniformlyOn_iff]
    intro ε hε
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact Eventually.of_forall fun _ _ hx ↦ False.elim hx
    · obtain ⟨z0, hz0K, hmax⟩ := hK_comp.exists_isMaxOn hKne continuous_norm.continuousOn
      set r : ℝ := ‖z0‖
      have hr1 : r < 1 := mem_ball_zero_iff.mp (hK_sub hz0K)
      have hr0 : 0 ≤ r := norm_nonneg z0
      have h1r : 0 < 1 - r := sub_pos.mpr hr1
      have hnonneg : ∀ n : ℕ, 0 ≤ 1 - ‖deriv (g n) 0‖ := fun n ↦
        sub_nonneg.mpr (norm_deriv_zero_le_one_of_mapsTo_closedBall (hg n).differentiableOn (hg0 n)
          (fun w hw ↦ ((hg n).norm_lt_one hw).le))
      have hsum_top : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (1 - ‖deriv (g k) 0‖))
          atTop atTop :=
        not_summable_iff_tendsto_nat_atTop_of_nonneg hnonneg |>.mp hnsum
      have hexp_zero : Tendsto (fun n : ℕ ↦
          Real.exp (-(1 - r) / 2 * ∑ k ∈ Finset.range n, (1 - ‖deriv (g k) 0‖)))
          atTop (𝓝 0) := by
        rw [Real.tendsto_exp_comp_nhds_zero]
        exact Tendsto.const_mul_atTop_of_neg (by linarith) hsum_top
      filter_upwards [(tendsto_order.mp hexp_zero).2 ε hε] with n hn z hzK
      rw [dist_zero_left]
      have hzr : ‖z‖ ≤ r := hmax hzK
      have hbd := norm_innerCompSeq_le_exp_sum hg hg0 (hK_sub hzK) n
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n, (1 - ‖deriv (g k) 0‖) :=
        Finset.sum_nonneg fun k _ ↦ hnonneg k
      have hexp_le : Real.exp (-(1 - ‖z‖) / 2 * ∑ k ∈ Finset.range n, (1 - ‖deriv (g k) 0‖)) ≤
          Real.exp (-(1 - r) / 2 * ∑ k ∈ Finset.range n, (1 - ‖deriv (g k) 0‖)) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      calc ‖innerCompSeq g n z‖
          ≤ ‖z‖ * Real.exp (-(1 - ‖z‖) / 2 * ∑ k ∈ Finset.range n, (1 - ‖deriv (g k) 0‖)) :=
            hbd
        _ ≤ 1 * Real.exp (-(1 - r) / 2 * ∑ k ∈ Finset.range n, (1 - ‖deriv (g k) 0‖)) :=
            mul_le_mul (hzr.trans hr1.le) hexp_le (Real.exp_pos _).le zero_le_one
        _ < ε := by linarith

private lemma exists_subseq_comp_factor {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0)
    {sub₁ sub₂ : ℕ → ℕ} (hsub₁ : StrictMono sub₁)
    {H₁ H₂ : ℂ → ℂ}
    (hlim₁ : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k ↦ innerCompSeq g (sub₁ k) z) atTop (𝓝 (H₁ z)))
    (hlim₂ : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k ↦ innerCompSeq g (sub₂ k) z) atTop (𝓝 (H₂ z))) :
    ∃ (φ idx : ℕ → ℕ) (Φ : ℂ → ℂ),
      StrictMono φ ∧ StrictMono idx ∧
      (∀ k, sub₂ (φ k) < sub₁ (idx (φ k))) ∧
      DifferentiableOn ℂ Φ (ball (0 : ℂ) 1) ∧
      Φ 0 = 0 ∧
      (∀ w ∈ ball (0 : ℂ) 1, ‖Φ w‖ ≤ 1) ∧
      TendstoLocallyUniformlyOn (fun k ↦ innerCompBlock g (sub₂ (φ k)) (sub₁ (idx (φ k))))
        Φ atTop (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, H₁ z = Φ (H₂ z)) := by
  have hex_idx : ∀ k : ℕ, ∃ j : ℕ, sub₂ k < sub₁ j := fun k ↦ by
    obtain ⟨j, hj⟩ := Filter.eventually_atTop.mp
      (hsub₁.tendsto_atTop.eventually (Filter.eventually_gt_atTop (sub₂ k)))
    exact ⟨j, hj j le_rfl⟩
  let idx : ℕ → ℕ := Nat.rec (hex_idx 0).choose fun k prev ↦
    max (prev + 1) (hex_idx (k + 1)).choose
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp [idx]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hidx_gt : ∀ k : ℕ, sub₂ k < sub₁ (idx k) := by
    intro k
    cases k with
    | zero => exact (hex_idx 0).choose_spec
    | succ k =>
        dsimp [idx]
        exact (hex_idx (k + 1)).choose_spec.trans_le
          (hsub₁.monotone (le_max_right _ _))
  let B : ℕ → ℂ → ℂ := fun k ↦ innerCompBlock g (sub₂ k) (sub₁ (idx k))
  have hB_diff : ∀ k, DifferentiableOn ℂ (B k) (ball (0 : ℂ) 1) := fun k ↦
    (isInnerFunction_innerCompBlock hg (sub₂ k) (sub₁ (idx k))).differentiableOn
  have hB_bdd : TauCeti.IsLocallyBoundedOn B (ball (0 : ℂ) 1) := by
    simp only [TauCeti.isLocallyBoundedOn_def]
    exact fun _ hK_sub _ ↦ ⟨1, fun k w hw ↦
      ((isInnerFunction_innerCompBlock hg (sub₂ k) (sub₁ (idx k))).norm_lt_one (hK_sub hw)).le⟩
  obtain ⟨φ, Φ, hφ_mono, hΦ_diff, hΦ_loc⟩ := TauCeti.montel isOpen_ball hB_diff hB_bdd
  have hΦ0 : Φ 0 = 0 := by
    have ht := hΦ_loc.tendsto_at (mem_ball_self zero_lt_one)
    have h0 : ∀ k, B (φ k) 0 = 0 := fun k ↦
      innerCompBlock_apply_zero hg0 (sub₂ (φ k)) (sub₁ (idx (φ k)))
    simp_rw [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hΦ_le : ∀ w ∈ ball (0 : ℂ) 1, ‖Φ w‖ ≤ 1 := by
    intro w hw
    have ht := (hΦ_loc.tendsto_at hw).norm
    exact le_of_tendsto' ht fun k ↦
      ((isInnerFunction_innerCompBlock hg (sub₂ (φ k)) (sub₁ (idx (φ k)))).norm_lt_one hw).le
  have hsub2_bdd :
      TauCeti.IsLocallyBoundedOn (fun k ↦ innerCompSeq g (sub₂ k)) (ball (0 : ℂ) 1) := by
    simp only [TauCeti.isLocallyBoundedOn_def]
    exact fun _ hK_sub _ ↦
      ⟨1, fun k w hw ↦ ((isInnerFunction_innerCompSeq hg (sub₂ k)).norm_lt_one (hK_sub hw)).le⟩
  have hH2_loc : TendstoLocallyUniformlyOn (fun k ↦ innerCompSeq g (sub₂ k)) H₂ atTop
      (ball (0 : ℂ) 1) :=
    TauCeti.tendstoLocallyUniformlyOn_of_isLocallyBoundedOn_of_forall_tendsto
      isOpen_ball
      (fun k ↦ (isInnerFunction_innerCompSeq hg (sub₂ k)).differentiableOn)
      hsub2_bdd hlim₂
  have hcomp_eq : ∀ z ∈ ball (0 : ℂ) 1, H₁ z = Φ (H₂ z) := by
    intro z hz
    have hH2z : H₂ z ∈ ball (0 : ℂ) 1 := by
      have hH2_diff : DifferentiableOn ℂ H₂ (ball (0 : ℂ) 1) :=
        hH2_loc.differentiableOn
          (Eventually.of_forall fun k ↦ (isInnerFunction_innerCompSeq hg (sub₂ k)).differentiableOn)
          isOpen_ball
      have hH2_le : ∀ w ∈ ball (0 : ℂ) 1, ‖H₂ w‖ ≤ 1 := fun w hw ↦
        le_of_tendsto' (hlim₂ w hw).norm fun k ↦
          ((isInnerFunction_innerCompSeq hg (sub₂ k)).norm_lt_one hw).le
      have hH20 : H₂ 0 = 0 := by
        have h0 := hlim₂ 0 (mem_ball_self zero_lt_one)
        simp_rw [innerCompSeq_apply_zero hg0] at h0
        exact tendsto_nhds_unique h0 tendsto_const_nhds
      rw [mem_ball_zero_iff]
      exact (norm_apply_le_norm_of_mapsTo_closedBall hH2_diff hH20 hH2_le hz).trans_lt
        (mem_ball_zero_iff.mp hz)
    have hlim_lhs : Tendsto (fun k ↦ innerCompSeq g (sub₁ (idx (φ k))) z) atTop (𝓝 (H₁ z)) :=
      (hlim₁ z hz).comp (hidx_mono.comp hφ_mono).tendsto_atTop
    have hlim_rhs : Tendsto (fun k ↦ B (φ k) (innerCompSeq g (sub₂ (φ k)) z)) atTop
        (𝓝 (Φ (H₂ z))) :=
      tendsto_apply_of_tendstoLocallyUniformlyOn hΦ_loc
        (hΦ_diff.differentiableAt (isOpen_ball.mem_nhds hH2z)).continuousAt hH2z
        ((hlim₂ z hz).comp hφ_mono.tendsto_atTop)
    have heq_seq : (fun k ↦ innerCompSeq g (sub₁ (idx (φ k))) z) =
        fun k ↦ B (φ k) (innerCompSeq g (sub₂ (φ k)) z) := by
      ext k
      dsimp [B]
      rw [← Function.comp_apply (f := innerCompBlock g (sub₂ (φ k)) (sub₁ (idx (φ k)))),
        innerCompBlock_comp_innerCompSeq g (hidx_gt (φ k)).le]
    rw [heq_seq] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  exact ⟨φ, idx, Φ, hφ_mono, hidx_mono, fun k ↦ hidx_gt (φ k), hΦ_diff, hΦ0, hΦ_le,
    hΦ_loc, hcomp_eq⟩

/-- **Theorem A(b), Part 1 (`\label{thm:limits}(b)`)**: if `{g_n}` is not contracting, any
pointwise limit function `H` on `ball (0 : ℂ) 1` of a subsequence of `{G_n}` is a non-constant
inner function fixing `0`. -/
theorem tendsto_subseq_innerCompSeq_isInnerFunction {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0)
    (hncont : ¬ IsContractingInnerSeq g)
    {sub : ℕ → ℕ} (hsub : StrictMono sub) {H : ℂ → ℂ}
    (hlim : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k ↦ innerCompSeq g (sub k) z) atTop (𝓝 (H z))) :
    Complex.IsInnerFunction H ∧ H 0 = 0 ∧ ¬ ∀ z ∈ ball (0 : ℂ) 1, H z = 0 := by
  have : IsProbabilityMeasure Complex.unitCircleMeasure :=
    Complex.isProbabilityMeasure_unitCircleMeasure
  have hsum : Summable (fun n ↦ 1 - ‖deriv (g n) 0‖) := by
    by_contra hnsum
    exact hncont ((isContractingInnerSeq_iff_not_summable_one_sub_norm_deriv hg hg0).mpr hnsum)
  have hsub_bdd : TauCeti.IsLocallyBoundedOn (fun k ↦ innerCompSeq g (sub k)) (ball (0 : ℂ) 1) := by
    simp only [TauCeti.isLocallyBoundedOn_def]
    exact fun _ hK_sub _ ↦
      ⟨1, fun k w hw ↦ ((isInnerFunction_innerCompSeq hg (sub k)).norm_lt_one (hK_sub hw)).le⟩
  have hH_loc : TendstoLocallyUniformlyOn (fun k ↦ innerCompSeq g (sub k)) H atTop
      (ball (0 : ℂ) 1) :=
    TauCeti.tendstoLocallyUniformlyOn_of_isLocallyBoundedOn_of_forall_tendsto
      isOpen_ball
      (fun k ↦ (isInnerFunction_innerCompSeq hg (sub k)).differentiableOn)
      hsub_bdd hlim
  have hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) 1) :=
    hH_loc.differentiableOn
      (Eventually.of_forall fun k ↦ (isInnerFunction_innerCompSeq hg (sub k)).differentiableOn)
      isOpen_ball
  have hH0 : H 0 = 0 := by
    have h0 := hlim 0 (mem_ball_self zero_lt_one)
    simp_rw [innerCompSeq_apply_zero hg0] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  have hH_le : ∀ z ∈ ball (0 : ℂ) 1, ‖H z‖ ≤ 1 := fun z hz ↦
    le_of_tendsto' (hlim z hz).norm fun k ↦
      ((isInnerFunction_innerCompSeq hg (sub k)).norm_lt_one hz).le
  have hH_nonconst : ¬ ∀ z ∈ ball (0 : ℂ) 1, H z = 0 := by
    intro h0
    apply not_tendsto_zero_of_summable_one_sub hg hg0 hsum hsub
    intro z hz
    simpa [h0 z hz] using hlim z hz
  have hH_maps : MapsTo H (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [mem_ball_zero_iff]
    exact (norm_apply_le_norm_of_mapsTo_closedBall hH_diff hH0 hH_le hz).trans_lt
      (mem_ball_zero_iff.mp hz)
  have hjump_zero : ∀ {a b : ℕ → ℕ}, StrictMono a → StrictMono b → (∀ k, a k < b k) →
      Tendsto (fun k ↦ ∫ ξ, ‖innerBoundarySeq g (sub (b k)) ξ -
        innerBoundarySeq g (sub (a k)) ξ‖ ^ 2 ∂Complex.unitCircleMeasure) atTop (𝓝 0) := by
    intro a b ha hb hab
    -- Every subsequence of `k ↦ ∫ ‖u_{b k} - u_{a k}‖^2` has a further subsequence tending to `0`.
    refine tendsto_of_subseq_tendsto fun σ hσ ↦ ?_
    have hlim_b : ∀ z ∈ ball (0 : ℂ) 1,
        Tendsto (fun k ↦ innerCompSeq g (sub (b (σ k))) z) atTop (𝓝 (H z)) := fun z hz ↦
      (hlim z hz).comp (hb.tendsto_atTop.comp hσ)
    have hlim_a : ∀ z ∈ ball (0 : ℂ) 1,
        Tendsto (fun k ↦ innerCompSeq g (sub (a (σ k))) z) atTop (𝓝 (H z)) := fun z hz ↦
      (hlim z hz).comp (ha.tendsto_atTop.comp hσ)
    let B : ℕ → ℂ → ℂ := fun k ↦ innerCompBlock g (sub (a (σ k))) (sub (b (σ k)))
    have hB_diff : ∀ k, DifferentiableOn ℂ (B k) (ball (0 : ℂ) 1) := fun k ↦
      (isInnerFunction_innerCompBlock hg _ _).differentiableOn
    have hB_bdd : TauCeti.IsLocallyBoundedOn B (ball (0 : ℂ) 1) := by
      simp only [TauCeti.isLocallyBoundedOn_def]
      exact fun _ hK_sub _ ↦
        ⟨1, fun k w hw ↦ ((isInnerFunction_innerCompBlock hg _ _).norm_lt_one (hK_sub hw)).le⟩
    obtain ⟨φ, Φ, hφ, hΦ_diff, hΦ_loc⟩ := TauCeti.montel isOpen_ball hB_diff hB_bdd
    have hH_open : IsOpen (H '' (ball (0 : ℂ) 1)) :=
      isOpen_image_ball_of_nonconst hH_diff hH0 hH_nonconst
    have hH_eq : ∀ z ∈ ball (0 : ℂ) 1, H z = Φ (H z) := by
      intro z hz
      have h1 : Tendsto (fun k ↦ innerCompSeq g (sub (b (σ (φ k)))) z) atTop (𝓝 (H z)) :=
        (hlim_b z hz).comp hφ.tendsto_atTop
      have h2 : Tendsto (fun k ↦ B (φ k) (innerCompSeq g (sub (a (σ (φ k)))) z)) atTop
          (𝓝 (Φ (H z))) :=
        tendsto_apply_of_tendstoLocallyUniformlyOn hΦ_loc
          (hΦ_diff.differentiableAt (isOpen_ball.mem_nhds (hH_maps hz))).continuousAt (hH_maps hz)
          ((hlim_a z hz).comp hφ.tendsto_atTop)
      have heq_s : (fun k ↦ innerCompSeq g (sub (b (σ (φ k)))) z) =
          fun k ↦ B (φ k) (innerCompSeq g (sub (a (σ (φ k)))) z) := by
        ext k
        dsimp [B]
        rw [← Function.comp_apply (f := innerCompBlock g _ _),
          innerCompBlock_comp_innerCompSeq g (hsub.monotone (hab (σ (φ k))).le)]
      rw [heq_s] at h1
      exact tendsto_nhds_unique h1 h2
    have hΦ_id : EqOn Φ id (ball (0 : ℂ) 1) := by
      refine (hΦ_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
        analyticOnNhd_id (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) ?_
      have h0_mem : (0 : ℂ) ∈ H '' (ball (0 : ℂ) 1) := ⟨0, mem_ball_self zero_lt_one, hH0⟩
      refine (accPt_iff_frequently_nhdsNE.mp (accPt_zero_of_isOpen_mem hH_open h0_mem)).mono ?_
      rintro _ ⟨z, hz, rfl⟩
      exact (hH_eq z hz).symm
    have hd_tend : Tendsto (fun k ↦ deriv (B (φ k)) 0) atTop (𝓝 1) := by
      have hd := (hΦ_loc.deriv (Eventually.of_forall fun k ↦ hB_diff (φ k)) isOpen_ball).tendsto_at
        (mem_ball_self zero_lt_one)
      have hΦd : deriv Φ 0 = 1 := by
        have hcongr : Φ =ᶠ[𝓝 0] id :=
          Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hΦ_id
        rw [hcongr.deriv_eq, deriv_id]
      rwa [hΦd] at hd
    refine ⟨φ, ?_⟩
    have hint_eq : ∀ k : ℕ,
        (∫ ξ, ‖innerBoundarySeq g (sub (b (σ (φ k)))) ξ -
          innerBoundarySeq g (sub (a (σ (φ k)))) ξ‖ ^ 2 ∂Complex.unitCircleMeasure) =
        2 - 2 * (deriv (B (φ k)) 0).re := by
      intro k
      let Bk := B (φ k)
      have hBk : Complex.IsInnerFunction Bk := isInnerFunction_innerCompBlock hg _ _
      have hae_c := ae_innerBoundarySeq_eq_comp hg (hsub.monotone (hab (σ (φ k))).le)
      have h1 :
          (∫ ξ, ‖innerBoundarySeq g (sub (b (σ (φ k)))) ξ -
            innerBoundarySeq g (sub (a (σ (φ k)))) ξ‖ ^ 2 ∂Complex.unitCircleMeasure) =
          ∫ ξ, ‖Complex.innerRadialMap Bk (innerBoundarySeq g (sub (a (σ (φ k)))) ξ) -
            innerBoundarySeq g (sub (a (σ (φ k)))) ξ‖ ^ 2 ∂Complex.unitCircleMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [hae_c] with ξ hξ
        rw [hξ, Function.comp_apply]
      have hmp := measurePreserving_innerBoundarySeq hg hg0 (sub (a (σ (φ k))))
      have haesm : AEStronglyMeasurable
          (fun ξ ↦ ‖Complex.innerRadialMap Bk ξ - ξ‖ ^ 2) Complex.unitCircleMeasure :=
        ((hBk.measurable_innerRadialMap.sub measurable_id).norm.pow_const 2).aestronglyMeasurable
      have h2 :
          (∫ ξ, ‖Complex.innerRadialMap Bk (innerBoundarySeq g (sub (a (σ (φ k)))) ξ) -
            innerBoundarySeq g (sub (a (σ (φ k)))) ξ‖ ^ 2 ∂Complex.unitCircleMeasure) =
          ∫ ξ, ‖Complex.innerRadialMap Bk ξ - ξ‖ ^ 2 ∂Complex.unitCircleMeasure := by
        conv_rhs => rw [← hmp.map_eq]
        exact (integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ haesm)).symm
      have hexp_pt : (fun ξ ↦ ‖Complex.innerRadialMap Bk ξ - ξ‖ ^ 2) =ᵐ[
          Complex.unitCircleMeasure]
          fun ξ ↦ (2 : ℝ) - 2 * (Complex.innerRadialMap Bk ξ * star ξ).re := by
        filter_upwards [Complex.ae_mem_unitCircleSet,
          hBk.ae_mem_unitCircleSet_innerRadialMap] with ξ hξ hBkξ
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_norm_sq, Complex.mem_unitCircleSet_iff.mp hξ,
          Complex.mem_unitCircleSet_iff.mp hBkξ, star_def]
        ring
      have hint_prod : Integrable (fun ξ ↦ Complex.innerRadialMap Bk ξ * star ξ)
          Complex.unitCircleMeasure := by
        refine Integrable.of_bound
          ((hBk.measurable_innerRadialMap.mul continuous_star.measurable).aestronglyMeasurable)
          1 ?_
        filter_upwards [Complex.ae_mem_unitCircleSet,
          hBk.ae_mem_unitCircleSet_innerRadialMap] with ξ hξ hBkξ
        rw [norm_mul, norm_star, Complex.mem_unitCircleSet_iff.mp hξ,
          Complex.mem_unitCircleSet_iff.mp hBkξ, mul_one]
      have hint_re : ∫ ξ, (Complex.innerRadialMap Bk ξ * star ξ).re ∂Complex.unitCircleMeasure =
          (deriv Bk 0).re := by
        have hre := Complex.reCLM.integral_comp_comm hint_prod
        have hf1 := integral_innerRadialMap_mul_star_pow_eq hBk 1
        simp only [pow_one, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one] at hf1
        simpa [Complex.reCLM_apply] using hre.trans (congrArg Complex.re hf1)
      have hint_re_int : Integrable (fun ξ ↦ 2 * (Complex.innerRadialMap Bk ξ * star ξ).re)
          Complex.unitCircleMeasure :=
        (Integrable.of_bound
          (Complex.continuous_re.comp_aestronglyMeasurable hint_prod.aestronglyMeasurable) 1 (by
            filter_upwards [Complex.ae_mem_unitCircleSet,
              hBk.ae_mem_unitCircleSet_innerRadialMap] with ξ hξ hBkξ
            rw [Real.norm_eq_abs]
            exact (Complex.abs_re_le_norm _).trans (by
              rw [norm_mul, norm_star, Complex.mem_unitCircleSet_iff.mp hξ,
                Complex.mem_unitCircleSet_iff.mp hBkξ, mul_one]))).const_mul 2
      rw [h1, h2, integral_congr_ae hexp_pt, integral_sub (integrable_const _) hint_re_int,
        integral_const, integral_const_mul, hint_re]
      simp [Bk]
    simp_rw [hint_eq]
    have hre_tend : Tendsto (fun k ↦ (deriv (B (φ k)) 0).re) atTop (𝓝 1) :=
      (Complex.continuous_re.continuousAt.tendsto.comp hd_tend)
    have hlim2 : Tendsto (fun k ↦ (2 : ℝ) - 2 * (deriv (B (φ k)) 0).re) atTop (𝓝 (2 - 2 * 1)) :=
      tendsto_const_nhds.sub (hre_tend.const_mul 2)
    simpa using hlim2
  -- Deduce `CauchySeq` in `Lp ℂ 2 Complex.unitCircleMeasure` for `k ↦ innerBoundarySeq g (sub k)`.
  let uLp : ℕ → Lp ℂ 2 Complex.unitCircleMeasure := fun k ↦
    (MemLp.of_bound
      (isInnerFunction_innerCompSeq hg (sub k)).measurable_innerRadialMap.aestronglyMeasurable
      1 ((isInnerFunction_innerCompSeq hg (sub k)).ae_mem_unitCircleSet_innerRadialMap.mono
        fun ξ hξ ↦ (Complex.mem_unitCircleSet_iff.mp hξ).le)).toLp (innerBoundarySeq g (sub k))
  have huLp_dist : ∀ m n : ℕ, ‖uLp n - uLp m‖ ^ 2 =
      ∫ ξ, ‖innerBoundarySeq g (sub n) ξ - innerBoundarySeq g (sub m) ξ‖ ^ 2
        ∂Complex.unitCircleMeasure := by
    intro m n
    have hmem_n : MemLp (innerBoundarySeq g (sub n)) 2 Complex.unitCircleMeasure := MemLp.of_bound
      (isInnerFunction_innerCompSeq hg (sub n)).measurable_innerRadialMap.aestronglyMeasurable
      1 ((isInnerFunction_innerCompSeq hg (sub n)).ae_mem_unitCircleSet_innerRadialMap.mono
        fun ξ hξ ↦ (Complex.mem_unitCircleSet_iff.mp hξ).le)
    have hmem_m : MemLp (innerBoundarySeq g (sub m)) 2 Complex.unitCircleMeasure := MemLp.of_bound
      (isInnerFunction_innerCompSeq hg (sub m)).measurable_innerRadialMap.aestronglyMeasurable
      1 ((isInnerFunction_innerCompSeq hg (sub m)).ae_mem_unitCircleSet_innerRadialMap.mono
        fun ξ hξ ↦ (Complex.mem_unitCircleSet_iff.mp hξ).le)
    have hnorm_sq : ‖uLp n - uLp m‖ ^ 2 =
        ∫ ξ, ‖(uLp n - uLp m) ξ‖ ^ 2 ∂Complex.unitCircleMeasure := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
      change (∫ a : ℂ, inner ℂ ((uLp n - uLp m) a) ((uLp n - uLp m) a)
          ∂Complex.unitCircleMeasure).re =
        ∫ ξ, ‖(uLp n - uLp m) ξ‖ ^ 2 ∂Complex.unitCircleMeasure
      rw [← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm
          (L2.integrable_inner (uLp n - uLp m) (uLp n - uLp m))]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [Complex.reCLM_apply]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) ((uLp n - uLp m) ξ)).symm
    rw [hnorm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (uLp n) (uLp m), hmem_n.coeFn_toLp, hmem_m.coeFn_toLp]
      with ξ h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have huLp_cauchy : CauchySeq uLp := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    by_contra hnot
    push Not at hnot
    have hex_pair : ∀ N : ℕ, ∃ m n : ℕ, N ≤ m ∧ m < n ∧ ε ≤ ‖uLp n - uLp m‖ := by
      intro N
      obtain ⟨m, hmN, n, hnN, hdist⟩ := hnot N
      rw [dist_eq_norm] at hdist
      rcases lt_trichotomy m n with hmn | rfl | hnm
      · exact ⟨m, n, hmN, hmn, by rwa [norm_sub_rev] at hdist⟩
      · simp at hdist; linarith
      · exact ⟨n, m, hnN, hnm, hdist⟩
    let pair : ℕ → ℕ × ℕ := Nat.rec
      ⟨(hex_pair 0).choose, (hex_pair 0).choose_spec.choose⟩
      fun k prev ↦
        let N := prev.2 + 1
        ⟨(hex_pair N).choose, (hex_pair N).choose_spec.choose⟩
    have hpair_prop : ∀ k : ℕ,
        (pair k).1 < (pair k).2 ∧ ε ≤ ‖uLp (pair k).2 - uLp (pair k).1‖ ∧
        (∀ j, j < k → (pair j).2 < (pair k).1) := by
      intro k
      induction k with
      | zero =>
          refine ⟨(hex_pair 0).choose_spec.choose_spec.2.1,
            (hex_pair 0).choose_spec.choose_spec.2.2, fun j hj ↦ by omega⟩
      | succ k ih =>
          let N := (pair k).2 + 1
          have h1 : N ≤ (pair (k + 1)).1 := (hex_pair N).choose_spec.choose_spec.1
          have h2 : (pair (k + 1)).1 < (pair (k + 1)).2 :=
            (hex_pair N).choose_spec.choose_spec.2.1
          have h3 : ε ≤ ‖uLp (pair (k + 1)).2 - uLp (pair (k + 1)).1‖ :=
            (hex_pair N).choose_spec.choose_spec.2.2
          refine ⟨h2, h3, fun j hj ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact (ih.2.2 j hlt).trans ((ih.1).trans (by dsimp [N] at h1; omega))
          · dsimp [N] at h1; omega
    have ha_mono : StrictMono (fun k ↦ (pair k).1) := strictMono_nat_of_lt_succ fun k ↦
      (hpair_prop k).1.trans ((hpair_prop (k + 1)).2.2 k (Nat.lt_succ_self k))
    have hb_mono : StrictMono (fun k ↦ (pair k).2) := strictMono_nat_of_lt_succ fun k ↦
      ((hpair_prop (k + 1)).2.2 k (Nat.lt_succ_self k)).trans (hpair_prop (k + 1)).1
    have hlim0 := hjump_zero ha_mono hb_mono (fun k ↦ (hpair_prop k).1)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim0 (ε ^ 2) (sq_pos_of_pos hε)
    have hK0 := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
      ← huLp_dist] at hK0
    have hge := pow_le_pow_left₀ hε.le (hpair_prop K).2.1 2
    linarith
  obtain ⟨ψLp, hψLp⟩ := cauchySeq_tendsto_of_complete huLp_cauchy
  have heLp_tend : Tendsto (fun n : ℕ ↦
      eLpNorm ((uLp n : ℂ → ℂ) - (ψLp : ℂ → ℂ)) 2 Complex.unitCircleMeasure) atTop (𝓝 0) := by
    have hnorm0 : Tendsto (fun n : ℕ ↦ ‖uLp n - ψLp‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hψLp)
    have hofReal : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ‖uLp n - ψLp‖) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hnorm0
    refine hofReal.congr fun n ↦ ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (uLp n - ψLp)),
      eLpNorm_congr_ae (Lp.coeFn_sub (uLp n) ψLp)]
  have htim : TendstoInMeasure Complex.unitCircleMeasure
      (fun n : ℕ ↦ (uLp n : ℂ → ℂ)) atTop (ψLp : ℂ → ℂ) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero heLp_tend
  obtain ⟨σ, hσ_mono, hσ_ae⟩ := htim.exists_seq_tendsto_ae
  have hae_eq : ∀ᵐ η ∂Complex.unitCircleMeasure, ∀ k : ℕ,
      (uLp (σ k) : ℂ → ℂ) η = innerBoundarySeq g (sub (σ k)) η := by
    rw [ae_all_iff]
    intro k
    have hk : MemLp (innerBoundarySeq g (sub (σ k))) 2 Complex.unitCircleMeasure := MemLp.of_bound
      (isInnerFunction_innerCompSeq hg (sub (σ k))).measurable_innerRadialMap.aestronglyMeasurable
      1 ((isInnerFunction_innerCompSeq hg (sub (σ k))).ae_mem_unitCircleSet_innerRadialMap.mono
        fun η hη ↦ (Complex.mem_unitCircleSet_iff.mp hη).le)
    exact hk.coeFn_toLp
  have hae_lim_bd : ∀ᵐ ξ ∂Complex.unitCircleMeasure,
      Tendsto (fun k ↦ innerBoundarySeq g (sub (σ k)) ξ) atTop (𝓝 ((ψLp : ℂ → ℂ) ξ)) := by
    filter_upwards [hσ_ae, hae_eq] with ξ h1 h2
    refine h1.congr fun k ↦ ?_
    exact h2 k
  have hψ_norm_ae : ∀ᵐ ξ ∂Complex.unitCircleMeasure, ‖(ψLp : ℂ → ℂ) ξ‖ = 1 := by
    have hall : ∀ᵐ ξ ∂Complex.unitCircleMeasure, ∀ k : ℕ,
        ‖innerBoundarySeq g (sub (σ k)) ξ‖ = 1 := by
      rw [ae_all_iff]
      intro k
      exact (isInnerFunction_innerCompSeq hg (sub (σ k))).ae_norm_innerRadialMap_eq_one
    filter_upwards [hae_lim_bd, hall] with ξ hlim_ξ hall_ξ
    have hnorm_lim := hlim_ξ.norm
    have h1 : (fun k ↦ ‖innerBoundarySeq g (sub (σ k)) ξ‖) = fun _ ↦ (1 : ℝ) := by
      ext k; exact hall_ξ k
    rw [h1] at hnorm_lim
    exact tendsto_nhds_unique hnorm_lim tendsto_const_nhds
  have hH_bh : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) H :=
    ⟨hH_diff, 1, zero_le_one, hH_le⟩
  have hH_rad_bd : ∀ ξ, ‖Complex.innerRadialMap H ξ‖ ≤ 1 := by
    intro ξ
    simp only [Complex.innerRadialMap_def]
    split_ifs with hξ hlimH
    · refine le_of_tendsto' hlimH.choose_spec.norm fun n ↦ hH_le _ ?_
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (by
        have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith), Complex.mem_unitCircleSet_iff.mp hξ, mul_one]
      exact sub_lt_self 1 (by positivity)
    · simp
    · simp
  have hpoisson_diff : ∀ w ∈ ball (0 : ℂ) 1,
      ∫ ξ, poissonKernel 0 w ξ •
        (Complex.innerRadialMap H ξ - (ψLp : ℂ → ℂ) ξ) ∂Complex.unitCircleMeasure = 0 := by
    intro w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hK_bd : ∀ ξ ∈ Complex.unitCircleSet,
        poissonKernel 0 w ξ ≤ (1 + ‖w‖) / (1 - ‖w‖) := by
      intro ξ hξ
      have hξn : ‖ξ‖ = 1 := Complex.mem_unitCircleSet_iff.mp hξ
      rw [poissonKernel_def, sub_zero, sub_zero, hξn, one_pow]
      have hden_ge : 1 - ‖w‖ ≤ ‖ξ - w‖ := by
        have h := norm_sub_norm_le ξ w; rwa [hξn] at h
      calc (1 - ‖w‖ ^ 2) / ‖ξ - w‖ ^ 2
          ≤ (1 - ‖w‖ ^ 2) / (1 - ‖w‖) ^ 2 :=
            div_le_div_of_nonneg_left (by nlinarith [norm_nonneg w])
              (sq_pos_of_pos (sub_pos.mpr hw1)) (pow_le_pow_left₀ (sub_nonneg.mpr hw1.le) hden_ge 2)
        _ = (1 + ‖w‖) / (1 - ‖w‖) := by
            have hne : 1 - ‖w‖ ≠ 0 := (sub_pos.mpr hw1).ne'
            field_simp [hne]; ring
    have hK_meas : Measurable (poissonKernel 0 w) := by
      have : poissonKernel 0 w =
          fun ξ ↦ (‖ξ - 0‖ ^ 2 - ‖w - 0‖ ^ 2) / ‖ξ - 0 - (w - 0)‖ ^ 2 :=
        funext (poissonKernel_def 0 w)
      rw [this]; fun_prop
    have hlim_poisson : Tendsto (fun k : ℕ ↦
        ∫ ξ, poissonKernel 0 w ξ • innerBoundarySeq g (sub (σ k)) ξ
          ∂Complex.unitCircleMeasure) atTop
        (𝓝 (∫ ξ, poissonKernel 0 w ξ • (ψLp : ℂ → ℂ) ξ ∂Complex.unitCircleMeasure)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun _ ↦ ((1 + ‖w‖) / (1 - ‖w‖)) * 1) ?_ (integrable_const _) ?_ ?_
      · intro k
        exact (hK_meas.aestronglyMeasurable).smul
          (isInnerFunction_innerCompSeq hg
            (sub (σ k))).measurable_innerRadialMap.aestronglyMeasurable
      · intro k
        filter_upwards [Complex.ae_mem_unitCircleSet,
          (isInnerFunction_innerCompSeq hg (sub (σ k))).ae_mem_unitCircleSet_innerRadialMap]
          with ξ hξ hbd
        have hKnn : 0 ≤ poissonKernel 0 w ξ := by
          rw [poissonKernel_def, sub_zero, sub_zero, Complex.mem_unitCircleSet_iff.mp hξ,
            one_pow]
          exact div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _)
        rw [innerBoundarySeq_apply, norm_smul, Real.norm_of_nonneg hKnn,
          Complex.mem_unitCircleSet_iff.mp hbd]
        exact mul_le_mul_of_nonneg_right (hK_bd ξ hξ) zero_le_one
      · filter_upwards [hae_lim_bd] with ξ hξ
        exact tendsto_const_nhds.smul hξ
    have hlim_poisson_lhs : Tendsto (fun k : ℕ ↦
        ∫ ξ, poissonKernel 0 w ξ • innerBoundarySeq g (sub (σ k)) ξ
          ∂Complex.unitCircleMeasure) atTop (𝓝 (H w)) := by
      have heval : ∀ k : ℕ,
          (∫ ξ, poissonKernel 0 w ξ • innerBoundarySeq g (sub (σ k)) ξ
            ∂Complex.unitCircleMeasure) = innerCompSeq g (sub (σ k)) w := fun k ↦
        (Complex.eq_integral_poissonKernel_innerRadialMap_of_isBoundedHolomorphicOn
          (isInnerFunction_innerCompSeq hg (sub (σ k))).isBoundedHolomorphicOn hw).symm
      simp_rw [heval]
      exact (hlim w hw).comp hσ_mono.tendsto_atTop
    have hHw_eq :
        ∫ ξ, poissonKernel 0 w ξ • (ψLp : ℂ → ℂ) ξ ∂Complex.unitCircleMeasure = H w :=
      tendsto_nhds_unique hlim_poisson hlim_poisson_lhs
    have hH_rep :
        ∫ ξ, poissonKernel 0 w ξ • Complex.innerRadialMap H ξ
          ∂Complex.unitCircleMeasure = H w :=
      (Complex.eq_integral_poissonKernel_innerRadialMap_of_isBoundedHolomorphicOn hH_bh hw).symm
    have hint1 : Integrable (fun ξ ↦ poissonKernel 0 w ξ • Complex.innerRadialMap H ξ)
        Complex.unitCircleMeasure := by
      refine Integrable.of_bound
        (hK_meas.aestronglyMeasurable.smul
          (Complex.measurable_innerRadialMap hH_diff.continuousOn).aestronglyMeasurable)
        ((1 + ‖w‖) / (1 - ‖w‖) * 1) ?_
      filter_upwards [Complex.ae_mem_unitCircleSet] with ξ hξ
      have hKnn : 0 ≤ poissonKernel 0 w ξ := by
        rw [poissonKernel_def, sub_zero, sub_zero, Complex.mem_unitCircleSet_iff.mp hξ,
          one_pow]
        exact div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _)
      rw [norm_smul, Real.norm_of_nonneg hKnn]
      exact mul_le_mul (hK_bd ξ hξ) (hH_rad_bd ξ) (norm_nonneg _)
        (div_nonneg (by linarith [norm_nonneg w]) (sub_nonneg.mpr hw1.le))
    have hint2 : Integrable (fun ξ ↦ poissonKernel 0 w ξ • (ψLp : ℂ → ℂ) ξ)
        Complex.unitCircleMeasure := by
      refine Integrable.of_bound
        (hK_meas.aestronglyMeasurable.smul (Lp.aestronglyMeasurable ψLp))
        ((1 + ‖w‖) / (1 - ‖w‖) * 1) ?_
      filter_upwards [Complex.ae_mem_unitCircleSet, hψ_norm_ae] with ξ hξ hψ1
      have hKnn : 0 ≤ poissonKernel 0 w ξ := by
        rw [poissonKernel_def, sub_zero, sub_zero, Complex.mem_unitCircleSet_iff.mp hξ,
          one_pow]
        exact div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _)
      rw [norm_smul, Real.norm_of_nonneg hKnn, hψ1]
      exact mul_le_mul_of_nonneg_right (hK_bd ξ hξ) zero_le_one
    simp_rw [smul_sub]
    rw [integral_sub hint1 hint2, hH_rep, hHw_eq, sub_self]
  let ψFun : ℂ → ℂ := fun ξ ↦ if ‖(ψLp : ℂ → ℂ) ξ‖ = 1 then (ψLp : ℂ → ℂ) ξ else 0
  have hψFun_meas : Measurable ψFun := by
    have hset : MeasurableSet {ξ : ℂ | ‖(ψLp : ℂ → ℂ) ξ‖ = 1} :=
      (isClosed_singleton (x := (1 : ℝ))).measurableSet.preimage
        (Lp.stronglyMeasurable ψLp).norm.measurable
    exact Measurable.ite hset (Lp.stronglyMeasurable ψLp).measurable measurable_const
  have hψFun_ae : ψFun =ᵐ[Complex.unitCircleMeasure] (ψLp : ℂ → ℂ) :=
    hψ_norm_ae.mono fun ξ hξ ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h hξ)
  have hψFun_bd : ∀ ξ, ‖ψFun ξ‖ ≤ 1 := fun ξ ↦ by
    dsimp [ψFun]
    split_ifs with h
    · exact h.le
    · simp
  have hmeas_diff : Measurable (fun ξ ↦ Complex.innerRadialMap H ξ - ψFun ξ) :=
    (Complex.measurable_innerRadialMap hH_diff.continuousOn).sub hψFun_meas
  have hbd_diff : ∀ ξ, ‖Complex.innerRadialMap H ξ - ψFun ξ‖ ≤ 2 := fun ξ ↦
    (norm_sub_le _ _).trans (by linarith [hH_rad_bd ξ, hψFun_bd ξ])
  have hzero_diff : ∀ w ∈ ball (0 : ℂ) 1,
      ∫ ξ, poissonKernel 0 w ξ •
        (Complex.innerRadialMap H ξ - ψFun ξ) ∂Complex.unitCircleMeasure = 0 := by
    intro w hw
    have hcongr :
        (∫ ξ, poissonKernel 0 w ξ •
          (Complex.innerRadialMap H ξ - ψFun ξ) ∂Complex.unitCircleMeasure) =
        ∫ ξ, poissonKernel 0 w ξ •
          (Complex.innerRadialMap H ξ - (ψLp : ℂ → ℂ) ξ) ∂Complex.unitCircleMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [hψFun_ae] with ξ hξ
      rw [hξ]
    exact hcongr.trans (hpoisson_diff w hw)
  have hae_diff0 := Complex.ae_eq_zero_of_forall_integral_poissonKernel_eq_zero
    hmeas_diff hbd_diff hzero_diff
  have hae_H_norm1 : ∀ᵐ ξ ∂Complex.unitCircleMeasure, ‖Complex.innerRadialMap H ξ‖ = 1 := by
    filter_upwards [hae_diff0, hψFun_ae, hψ_norm_ae] with ξ h1 h2 h3
    have hH_eq_ψ : Complex.innerRadialMap H ξ = (ψLp : ℂ → ℂ) ξ :=
      (sub_eq_zero.mp h1).trans h2
    rw [hH_eq_ψ, h3]
  refine ⟨⟨hH_diff, hH_maps, ?_⟩, hH0, hH_nonconst⟩
  filter_upwards [Complex.ae_exists_radial_limit_of_isBoundedHolomorphicOn hH_bh,
    hae_H_norm1] with ξ hrad hnorm1
  exact ⟨Complex.innerRadialMap H ξ, Complex.mem_unitCircleSet_iff.mpr hnorm1, hrad⟩

private lemma eq_mul_id_of_mapsTo_closedBall_of_norm_deriv_zero_eq_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hmaps : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) (hd1 : ‖deriv f 0‖ = 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f z = deriv f 0 * z := by
  have hq_diff : DifferentiableOn ℂ (divZeroAux f) (ball (0 : ℂ) 1) :=
    differentiableOn_divZeroAux hf hf0
  have hq_bd : ∀ w ∈ ball (0 : ℂ) 1, ‖divZeroAux f w‖ ≤ ‖divZeroAux f 0‖ := fun w hw ↦ by
    simpa [divZeroAux, hd1] using norm_divZeroAux_le_one hf hf0 hmaps hw
  have hq_const : EqOn (divZeroAux f) (fun _ ↦ divZeroAux f 0) (ball (0 : ℂ) 1) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
      isOpen_ball hq_diff (mem_ball_self zero_lt_one) hq_bd
  by_cases hz0 : z = 0
  · simp [hz0, hf0]
  · have hqz := hq_const hz
    simp only [divZeroAux, hz0, ↓reduceIte] at hqz
    exact (div_eq_iff hz0).mp hqz

/-- **Theorem A(b), Part 2 (`\label{thm:limits}(b)`)**: if `{g_n}` is a non-contracting sequence
of inner functions fixing `0`, any two pointwise limit functions `H₁, H₂` on `ball (0 : ℂ) 1` of
subsequences of `{G_n}` satisfy `H₁(z) = λ H₂(z)` for some unimodular constant `λ ∈ ∂𝔻`. -/
theorem tendsto_subseq_innerCompSeq_unit_mul {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0)
    (hncont : ¬ IsContractingInnerSeq g)
    {sub₁ sub₂ : ℕ → ℕ} (hsub₁ : StrictMono sub₁) (hsub₂ : StrictMono sub₂)
    {H₁ H₂ : ℂ → ℂ}
    (hlim₁ : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k ↦ innerCompSeq g (sub₁ k) z) atTop (𝓝 (H₁ z)))
    (hlim₂ : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k ↦ innerCompSeq g (sub₂ k) z) atTop (𝓝 (H₂ z))) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, H₁ z = α * H₂ z := by
  obtain ⟨_, _, Φ₁, _, _, _, hΦ₁_diff, hΦ₁0, hΦ₁_le, _, hH₁_eq⟩ :=
    exists_subseq_comp_factor hg hg0 hsub₁ hlim₁ hlim₂
  obtain ⟨_, _, Φ₂, _, _, _, hΦ₂_diff, hΦ₂0, hΦ₂_le, _, hH₂_eq⟩ :=
    exists_subseq_comp_factor hg hg0 hsub₂ hlim₂ hlim₁
  obtain ⟨hH₁_inner, hH₁0, hH₁_nonconst⟩ :=
    tendsto_subseq_innerCompSeq_isInnerFunction hg hg0 hncont hsub₁ hlim₁
  obtain ⟨hH₂_inner, _, _⟩ :=
    tendsto_subseq_innerCompSeq_isInnerFunction hg hg0 hncont hsub₂ hlim₂
  have hH₁_open : IsOpen (H₁ '' (ball (0 : ℂ) 1)) :=
    isOpen_image_ball_of_nonconst hH₁_inner.differentiableOn hH₁0 hH₁_nonconst
  have hΦ₂_maps : MapsTo Φ₂ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    exact (norm_apply_le_norm_of_mapsTo_closedBall hΦ₂_diff hΦ₂0 hΦ₂_le hw).trans_lt
      (mem_ball_zero_iff.mp hw)
  have hcomp_id : EqOn (Φ₁ ∘ Φ₂) id (ball (0 : ℂ) 1) := by
    have hcomp_an : AnalyticOnNhd ℂ (Φ₁ ∘ Φ₂) (ball (0 : ℂ) 1) :=
      (hΦ₁_diff.analyticOnNhd isOpen_ball).comp (hΦ₂_diff.analyticOnNhd isOpen_ball) hΦ₂_maps
    refine hcomp_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_id
      (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) ?_
    have h0_mem : (0 : ℂ) ∈ H₁ '' (ball (0 : ℂ) 1) := ⟨0, mem_ball_self zero_lt_one, hH₁0⟩
    refine (accPt_iff_frequently_nhdsNE.mp (accPt_zero_of_isOpen_mem hH₁_open h0_mem)).mono ?_
    rintro _ ⟨z, hz, rfl⟩
    change Φ₁ (Φ₂ (H₁ z)) = H₁ z
    rw [← hH₂_eq z hz, ← hH₁_eq z hz]
  have hderiv_prod : deriv Φ₁ 0 * deriv Φ₂ 0 = 1 := by
    have hcongr : (Φ₁ ∘ Φ₂) =ᶠ[𝓝 (0 : ℂ)] id :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hcomp_id
    have hd1 : DifferentiableAt ℂ Φ₁ (Φ₂ 0) :=
      hΦ₁_diff.differentiableAt (isOpen_ball.mem_nhds (hΦ₂_maps (mem_ball_self zero_lt_one)))
    have hd2 : DifferentiableAt ℂ Φ₂ 0 :=
      hΦ₂_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hchain := hcongr.deriv_eq
    rw [deriv_comp 0 hd1 hd2, hΦ₂0, deriv_id] at hchain
    exact hchain
  have hd₁_le : ‖deriv Φ₁ 0‖ ≤ 1 :=
    norm_deriv_zero_le_one_of_mapsTo_closedBall hΦ₁_diff hΦ₁0 hΦ₁_le
  have hd₂_le : ‖deriv Φ₂ 0‖ ≤ 1 :=
    norm_deriv_zero_le_one_of_mapsTo_closedBall hΦ₂_diff hΦ₂0 hΦ₂_le
  have hd₁_eq1 : ‖deriv Φ₁ 0‖ = 1 := by
    have hmul1 : ‖deriv Φ₁ 0‖ * ‖deriv Φ₂ 0‖ = 1 := by
      rw [← norm_mul, hderiv_prod, norm_one]
    nlinarith [norm_nonneg (deriv Φ₁ 0), norm_nonneg (deriv Φ₂ 0)]
  refine ⟨deriv Φ₁ 0, hd₁_eq1, fun z hz ↦ ?_⟩
  rw [hH₁_eq z hz]
  exact eq_mul_id_of_mapsTo_closedBall_of_norm_deriv_zero_eq_one hΦ₁_diff hΦ₁0 hΦ₁_le hd₁_eq1
    (hH₂_inner.mapsTo hz)

end TheoremA

end Papers.arxiv_2405_06411
