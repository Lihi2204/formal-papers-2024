module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Tsiamis, Mohamed Abdalmoaty, Roy
   S. Smith, John Lygeros, "Finite Sample Frequency Domain Identification", arXiv:2404.01100
   (v1), https://arxiv.org/abs/2404.01100. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Papers.arxiv_2404_01100.Defs

/-!
# Circular Nearest-Grid-Point Estimator and $\mathcal{H}_\infty$ Error Reduction

This module formalizes circular angular-frequency wrapping modulo $2\pi$, the circular
nearest-grid-point index on the $M$-point uniform frequency grid $\{2\pi\ell / M\}_{\ell=0}^{M-1}$,
distance bounds on $\mathbb{R} / 2\pi\mathbb{Z}$ (`AddCircle (2 * Real.pi)`), the circular
piecewise-constant Empirical Transfer Function Estimate (`naiveEstimator`), the $\mathcal{H}_\infty$
supremum norm (`hinfNorm`), and the deterministic Lipschitz discretization bound reducing
all-frequency estimation error to on-grid ETFE error.

## Main declarations

* `Papers.«arxiv-2404.01100».wrapAngle`, `Papers.«arxiv-2404.01100».wrapAngle_mem_Ico`,
  `Papers.«arxiv-2404.01100».wrapAngle_eq_of_mem_Ico`,
  `Papers.«arxiv-2404.01100».wrapAngle_add_two_pi`,
  `Papers.«arxiv-2404.01100».wrapAngle_sub_int_mul_two_pi`,
  `Papers.«arxiv-2404.01100».freqResp_wrapAngle`: reduction of angular frequencies modulo $2\pi$
  into $[0, 2\pi)$ and invariance of the LTI frequency response.
* `Papers.«arxiv-2404.01100».circularGridIndex`,
  `Papers.«arxiv-2404.01100».circularGridIndex_add_two_pi`,
  `Papers.«arxiv-2404.01100».circularGridIndex_eq_of_mem`,
  `Papers.«arxiv-2404.01100».circularGridIndex_eq_zero_of_mem_upper`,
  `Papers.«arxiv-2404.01100».exists_shift_abs_sub_grid_le`,
  `Papers.«arxiv-2404.01100».addCircle_norm_sub_grid_le`: circular nearest-grid-point index on
  $\mathrm{Fin}\,M$, half-open Voronoi cell characterization, and $\pi / M$ quotient-norm bound on
  `AddCircle (2 * Real.pi)`.
* `Papers.«arxiv-2404.01100».naiveEstimator`,
  `Papers.«arxiv-2404.01100».naiveEstimator_add_two_pi`,
  `Papers.«arxiv-2404.01100».hinfNorm`, `Papers.«arxiv-2404.01100».hinfNorm_nonneg`,
  `Papers.«arxiv-2404.01100».le_hinfNorm`, `Papers.«arxiv-2404.01100».hinfNorm_le`,
  `Papers.«arxiv-2404.01100».norm_freqResp_sub_naiveEstimator_le`,
  `Papers.«arxiv-2404.01100».hinfNorm_freqResp_sub_naiveEstimator_le`: circular piecewise-constant
  estimator, $\mathcal{H}_\infty$ norm, and Lipschitz discretization reduction to the $M$-point
  frequency grid.

## Source correspondence

From `arXiv:2404.01100v1` (`sections/analysis.tex`):

* `\label{eq:naive_estimator}`: `circularGridIndex`, `circularGridIndex_eq_of_mem`,
  `naiveEstimator`.
* `\label{sec:uniform_guarantees}` (`analysis.tex:115-119`): `exists_shift_abs_sub_grid_le`,
  `addCircle_norm_sub_grid_le`, `norm_freqResp_sub_naiveEstimator_le`,
  `hinfNorm_freqResp_sub_naiveEstimator_le`.
* `\label{thm:sup_norm_guarantees}`: `hinfNorm`, `hinfNorm_le`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_01100

/-! ### 1. Circular Angle Wrapping (`[0, 2π)`) -/

/-- Circular reduction of an angular frequency $\omega \in \mathbb{R}$ modulo $2\pi$ into the
canonical half-open interval $[0, 2\pi)$. -/
noncomputable def wrapAngle (ω : ℝ) : ℝ :=
  ω - 2 * Real.pi * (⌊ω / (2 * Real.pi)⌋ : ℝ)

/-- Definitional unfolding of `wrapAngle`. -/
theorem wrapAngle_def (ω : ℝ) :
    wrapAngle ω = ω - 2 * Real.pi * (⌊ω / (2 * Real.pi)⌋ : ℝ) := by
  rfl

/-- `wrapAngle ω` always lies in $[0, 2\pi)$. -/
theorem wrapAngle_mem_Ico (ω : ℝ) :
    0 ≤ wrapAngle ω ∧ wrapAngle ω < 2 * Real.pi := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlo : (⌊ω / (2 * Real.pi)⌋ : ℝ) ≤ ω / (2 * Real.pi) := Int.floor_le _
  have hhi : ω / (2 * Real.pi) < (⌊ω / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hmul : 2 * Real.pi * (ω / (2 * Real.pi)) = ω := mul_div_cancel₀ ω h2pi.ne'
  rw [wrapAngle_def]
  constructor
  · have h1 : 2 * Real.pi * (⌊ω / (2 * Real.pi)⌋ : ℝ) ≤ ω := by
      calc 2 * Real.pi * (⌊ω / (2 * Real.pi)⌋ : ℝ)
          ≤ 2 * Real.pi * (ω / (2 * Real.pi)) := mul_le_mul_of_nonneg_left hlo h2pi.le
        _ = ω := hmul
    linarith
  · have h2 : ω < 2 * Real.pi * ((⌊ω / (2 * Real.pi)⌋ : ℝ) + 1) := by
      calc ω = 2 * Real.pi * (ω / (2 * Real.pi)) := hmul.symm
        _ < 2 * Real.pi * ((⌊ω / (2 * Real.pi)⌋ : ℝ) + 1) :=
          mul_lt_mul_of_pos_left hhi h2pi
    linarith

/-- `wrapAngle` acts as the identity on $[0, 2\pi)$. -/
theorem wrapAngle_eq_of_mem_Ico {ω : ℝ} (h0 : 0 ≤ ω) (h2pi : ω < 2 * Real.pi) :
    wrapAngle ω = ω := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfloor : ⌊ω / (2 * Real.pi)⌋ = 0 := by
    rw [Int.floor_eq_iff, Int.cast_zero, zero_add]
    exact ⟨div_nonneg h0 hp.le, (div_lt_one hp).mpr h2pi⟩
  simp [wrapAngle_def, hfloor]

/-- $2\pi$-periodicity of `wrapAngle`. -/
theorem wrapAngle_add_two_pi (ω : ℝ) :
    wrapAngle (ω + 2 * Real.pi) = wrapAngle ω := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hdiv : (ω + 2 * Real.pi) / (2 * Real.pi) = ω / (2 * Real.pi) + 1 := by
    rw [add_div, div_self hp]
  rw [wrapAngle_def, wrapAngle_def, hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
  ring

/-- Invariance of `wrapAngle` under integer multiples of $2\pi$. -/
theorem wrapAngle_sub_int_mul_two_pi (ω : ℝ) (m : ℤ) :
    wrapAngle (ω - (m : ℝ) * (2 * Real.pi)) = wrapAngle ω := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hdiv : (ω - (m : ℝ) * (2 * Real.pi)) / (2 * Real.pi) = ω / (2 * Real.pi) - (m : ℤ) := by
    rw [sub_div, mul_div_cancel_right₀ _ hp]
  rw [wrapAngle_def, wrapAngle_def, hdiv, Int.floor_sub_intCast, Int.cast_sub]
  ring

private lemma freqResp_add_nat_mul_two_pi {d_y d_u : ℕ}
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ) (ω : ℝ) :
    ∀ k : ℕ, freqResp g (ω + 2 * Real.pi * (k : ℝ)) = freqResp g ω
  | 0 => by simp
  | k + 1 => by
    have hstep : ω + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) =
        (ω + 2 * Real.pi * (k : ℝ)) + 2 * Real.pi := by
      push_cast
      ring
    rw [hstep, freqResp_add_two_pi, freqResp_add_nat_mul_two_pi g ω k]

private lemma freqResp_add_int_mul_two_pi {d_y d_u : ℕ}
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ) (ω : ℝ) (m : ℤ) :
    freqResp g (ω + 2 * Real.pi * (m : ℝ)) = freqResp g ω := by
  cases m with
  | ofNat k =>
    simpa using freqResp_add_nat_mul_two_pi g ω k
  | negSucc k =>
    have hshift : (ω + 2 * Real.pi * ((Int.negSucc k : ℤ) : ℝ)) +
        2 * Real.pi * ((k + 1 : ℕ) : ℝ) = ω := by
      push_cast
      ring
    calc freqResp g (ω + 2 * Real.pi * ((Int.negSucc k : ℤ) : ℝ))
        = freqResp g ((ω + 2 * Real.pi * ((Int.negSucc k : ℤ) : ℝ)) +
            2 * Real.pi * ((k + 1 : ℕ) : ℝ)) :=
          (freqResp_add_nat_mul_two_pi g _ (k + 1)).symm
      _ = freqResp g ω := by rw [hshift]

/-- Evaluating `freqResp` at `wrapAngle ω` agrees with `freqResp g ω` at every real frequency. -/
theorem freqResp_wrapAngle {d_y d_u : ℕ}
    (g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ) (ω : ℝ) :
    freqResp g (wrapAngle ω) = freqResp g ω := by
  rw [wrapAngle_def,
    show ω - 2 * Real.pi * (⌊ω / (2 * Real.pi)⌋ : ℝ) =
      ω + 2 * Real.pi * ((-⌊ω / (2 * Real.pi)⌋ : ℤ) : ℝ) by push_cast; ring]
  exact freqResp_add_int_mul_two_pi g ω (-⌊ω / (2 * Real.pi)⌋)

/-! ### 2. Circular Nearest-Grid-Point Index -/

/-- Circular nearest-grid-point index on the uniform $M$-point frequency grid
$\{2\pi\ell / M\}_{\ell=0}^{M-1}$, wrapping frequencies in $[2\pi - \pi/M, 2\pi)$ back to grid
index $0$. -/
noncomputable def circularGridIndex (M : ℕ) [NeZero M] (ω : ℝ) : Fin M :=
  ⟨Int.toNat (⌊(M : ℝ) * wrapAngle ω / (2 * Real.pi) + 1 / 2⌋) % M,
    Nat.mod_lt _ (NeZero.pos M)⟩

/-- Definitional unfolding of `circularGridIndex`. -/
theorem circularGridIndex_def (M : ℕ) [NeZero M] (ω : ℝ) :
    circularGridIndex M ω =
      ⟨Int.toNat (⌊(M : ℝ) * wrapAngle ω / (2 * Real.pi) + 1 / 2⌋) % M,
        Nat.mod_lt _ (NeZero.pos M)⟩ := by
  rfl

/-- $2\pi$-periodicity of `circularGridIndex`. -/
theorem circularGridIndex_add_two_pi (M : ℕ) [NeZero M] (ω : ℝ) :
    circularGridIndex M (ω + 2 * Real.pi) = circularGridIndex M ω := by
  simp only [circularGridIndex_def, wrapAngle_add_two_pi]

/-- On each half-open Voronoi cell $[2\pi\ell/M - \pi/M, 2\pi\ell/M + \pi/M)$ with $\ell < M$,
`circularGridIndex M ω` selects grid index $\ell$. -/
theorem circularGridIndex_eq_of_mem {M l : ℕ} [NeZero M] (hl : l < M) {ω : ℝ}
    (hω : ω ∈ Set.Ico (2 * Real.pi * (l : ℝ) / (M : ℝ) - Real.pi / (M : ℝ))
      (2 * Real.pi * (l : ℝ) / (M : ℝ) + Real.pi / (M : ℝ))) :
    circularGridIndex M ω = ⟨l, hl⟩ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  rcases hω with ⟨hlo, hhi⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · simp only [Nat.cast_zero, mul_zero, zero_div, zero_sub, zero_add] at hlo hhi
    rcases lt_or_ge ω 0 with hω_neg | hω_nonneg
    · have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr (NeZero.pos M)
      have hpi_div : Real.pi / (M : ℝ) ≤ Real.pi := div_le_self Real.pi_pos.le hM1
      have hw : wrapAngle ω = ω + 2 * Real.pi := by
        have hw_shift : wrapAngle (ω + 2 * Real.pi) = ω + 2 * Real.pi :=
          wrapAngle_eq_of_mem_Ico (by linarith [Real.pi_pos]) (by linarith)
        rw [← wrapAngle_add_two_pi ω, hw_shift]
      have hscaled_lo : (M : ℝ) ≤ (M : ℝ) * wrapAngle ω / (2 * Real.pi) + 1 / 2 := by
        have hmul : -Real.pi ≤ (M : ℝ) * ω := by
          have := mul_le_mul_of_nonneg_left hlo hM_pos.le
          rwa [mul_neg, mul_div_cancel₀ _ hM_pos.ne'] at this
        have h1 : (M : ℝ) * wrapAngle ω = (M : ℝ) * ω + (M : ℝ) * (2 * Real.pi) := by
          rw [hw]; ring
        rw [h1, add_div, mul_div_cancel_right₀ _ h2pi_pos.ne']
        have h2 : -(1 / 2 : ℝ) ≤ (M : ℝ) * ω / (2 * Real.pi) := by
          rw [le_div_iff₀ h2pi_pos]
          linarith
        linarith
      have hscaled_hi : (M : ℝ) * wrapAngle ω / (2 * Real.pi) + 1 / 2 < (M : ℝ) + 1 := by
        have h1 : (M : ℝ) * wrapAngle ω < (M : ℝ) * (2 * Real.pi) :=
          mul_lt_mul_of_pos_left (by linarith) hM_pos
        have h2 : (M : ℝ) * wrapAngle ω / (2 * Real.pi) < (M : ℝ) :=
          (div_lt_iff₀ h2pi_pos).mpr h1
        linarith
      have hfloor : ⌊(M : ℝ) * wrapAngle ω / (2 * Real.pi) + 1 / 2⌋ = (M : ℤ) := by
        rw [Int.floor_eq_iff, Int.cast_natCast]
        exact ⟨hscaled_lo, hscaled_hi⟩
      ext
      rw [circularGridIndex_def]
      dsimp only
      rw [hfloor, Int.toNat_natCast, Nat.mod_self]
    · have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr (NeZero.pos M)
      have hpi_div : Real.pi / (M : ℝ) ≤ Real.pi := div_le_self Real.pi_pos.le hM1
      have hw : wrapAngle ω = ω :=
        wrapAngle_eq_of_mem_Ico hω_nonneg (by linarith [Real.pi_pos])
      have hfloor : ⌊(M : ℝ) * wrapAngle ω / (2 * Real.pi) + 1 / 2⌋ = 0 := by
        rw [hw, Int.floor_eq_iff, Int.cast_zero, zero_add]
        have hnonneg : (0 : ℝ) ≤ (M : ℝ) * ω / (2 * Real.pi) :=
          div_nonneg (mul_nonneg hM_pos.le hω_nonneg) h2pi_pos.le
        have hlt_half : (M : ℝ) * ω / (2 * Real.pi) < 1 / 2 := by
          rw [div_lt_iff₀ h2pi_pos]
          have := mul_lt_mul_of_pos_left hhi hM_pos
          rw [mul_div_cancel₀ _ hM_pos.ne'] at this
          linarith
        exact ⟨by linarith, by linarith⟩
      ext
      rw [circularGridIndex_def]
      dsimp only
      rw [hfloor, Int.toNat_zero, Nat.zero_mod]
  · have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl_pos
    have hlM : (l : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hl
    have hω0 : 0 ≤ ω := by
      have hnum : 0 ≤ (2 * (l : ℝ) - 1) * Real.pi := by nlinarith [Real.pi_pos]
      have hcell : 0 ≤ 2 * Real.pi * (l : ℝ) / (M : ℝ) - Real.pi / (M : ℝ) := by
        rw [show 2 * Real.pi * (l : ℝ) / (M : ℝ) - Real.pi / (M : ℝ) =
          ((2 * (l : ℝ) - 1) * Real.pi) / (M : ℝ) by ring]
        exact div_nonneg hnum hM_pos.le
      exact hcell.trans hlo
    have hω2pi : ω < 2 * Real.pi := by
      have hcell : 2 * Real.pi * (l : ℝ) / (M : ℝ) + Real.pi / (M : ℝ) < 2 * Real.pi := by
        rw [show 2 * Real.pi * (l : ℝ) / (M : ℝ) + Real.pi / (M : ℝ) =
          ((2 * (l : ℝ) + 1) * Real.pi) / (M : ℝ) by ring, div_lt_iff₀ hM_pos]
        nlinarith [Real.pi_pos]
      exact hhi.trans hcell
    have hw : wrapAngle ω = ω := wrapAngle_eq_of_mem_Ico hω0 hω2pi
    have hfloor : ⌊(M : ℝ) * wrapAngle ω / (2 * Real.pi) + 1 / 2⌋ = (l : ℤ) := by
      rw [hw, Int.floor_eq_iff, Int.cast_natCast]
      have hmul_lo : (2 * (l : ℝ) - 1) * Real.pi ≤ (M : ℝ) * ω := by
        have := mul_le_mul_of_nonneg_left hlo hM_pos.le
        rwa [show (M : ℝ) * (2 * Real.pi * (l : ℝ) / (M : ℝ) - Real.pi / (M : ℝ)) =
          (M : ℝ) * ((2 * (l : ℝ) - 1) * Real.pi / (M : ℝ)) by ring,
          mul_div_cancel₀ _ hM_pos.ne'] at this
      have hmul_hi : (M : ℝ) * ω < (2 * (l : ℝ) + 1) * Real.pi := by
        have := mul_lt_mul_of_pos_left hhi hM_pos
        rwa [show (M : ℝ) * (2 * Real.pi * (l : ℝ) / (M : ℝ) + Real.pi / (M : ℝ)) =
          (M : ℝ) * ((2 * (l : ℝ) + 1) * Real.pi / (M : ℝ)) by ring,
          mul_div_cancel₀ _ hM_pos.ne'] at this
      have hdiv_lo : (l : ℝ) - 1 / 2 ≤ (M : ℝ) * ω / (2 * Real.pi) := by
        rw [le_div_iff₀ h2pi_pos]
        linarith
      have hdiv_hi : (M : ℝ) * ω / (2 * Real.pi) < (l : ℝ) + 1 / 2 := by
        rw [div_lt_iff₀ h2pi_pos]
        linarith
      exact ⟨by linarith, by linarith⟩
    ext
    rw [circularGridIndex_def]
    dsimp only
    rw [hfloor, Int.toNat_natCast, Nat.mod_eq_of_lt hl]

/-- On the upper wraparound arc $[2\pi - \pi/M, 2\pi)$, `circularGridIndex M ω` wraps around
modulo $2\pi$ to grid index $0$. -/
theorem circularGridIndex_eq_zero_of_mem_upper {M : ℕ} [NeZero M] {ω : ℝ}
    (hω : ω ∈ Set.Ico (2 * Real.pi - Real.pi / (M : ℝ)) (2 * Real.pi)) :
    circularGridIndex M ω = ⟨0, NeZero.pos M⟩ := by
  have hshift : circularGridIndex M (ω - 2 * Real.pi) = ⟨0, NeZero.pos M⟩ := by
    refine circularGridIndex_eq_of_mem (NeZero.pos M) ⟨?_, ?_⟩
    · simp only [Nat.cast_zero, mul_zero, zero_div, zero_sub]
      linarith [hω.1]
    · simp only [Nat.cast_zero, mul_zero, zero_div, zero_add]
      have hpos : (0 : ℝ) < Real.pi / (M : ℝ) :=
        div_pos Real.pi_pos (Nat.cast_pos.mpr (NeZero.pos M))
      linarith [hω.2]
  calc circularGridIndex M ω
      = circularGridIndex M ((ω - 2 * Real.pi) + 2 * Real.pi) := by ring_nf
    _ = circularGridIndex M (ω - 2 * Real.pi) := circularGridIndex_add_two_pi M _
    _ = ⟨0, NeZero.pos M⟩ := hshift

/-- Every real frequency $\omega$ lies within distance $\pi / M$ of the circularly selected grid
frequency $2\pi \ell / M$ modulo an integer multiple of $2\pi$. -/
theorem exists_shift_abs_sub_grid_le (M : ℕ) [NeZero M] (ω : ℝ) :
    ∃ m : ℤ,
      |ω - 2 * Real.pi * ((circularGridIndex M ω).val : ℝ) / (M : ℝ) -
        2 * Real.pi * (m : ℝ)| ≤ Real.pi / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  set x : ℝ := (M : ℝ) * wrapAngle ω / (2 * Real.pi)
  set n : ℤ := ⌊x + 1 / 2⌋
  set k : ℤ := ⌊ω / (2 * Real.pi)⌋
  have hw := wrapAngle_mem_Ico ω
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg hM_pos.le hw.1) h2pi_pos.le
  have hxM : x < (M : ℝ) := by
    rw [div_lt_iff₀ h2pi_pos]
    exact mul_lt_mul_of_pos_left hw.2 hM_pos
  have hn0 : 0 ≤ n := Int.floor_nonneg.mpr (by linarith)
  have hnM : n ≤ (M : ℤ) := by
    have hlt : n < (M : ℤ) + 1 := by
      rw [Int.floor_lt, Int.cast_add, Int.cast_natCast, Int.cast_one]
      linarith
    omega
  have hx_sub : |x - (n : ℝ)| ≤ 1 / 2 := by
    have h1 : (n : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
    have h2 : x + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hx_eq : 2 * Real.pi * x / (M : ℝ) = wrapAngle ω := by
    dsimp only [x]
    field_simp [hM_pos.ne', h2pi_pos.ne']
  have hω_eq : ω = wrapAngle ω + 2 * Real.pi * (k : ℝ) := by
    rw [wrapAngle_def]
    ring
  have hscale_bound : |(2 * Real.pi / (M : ℝ)) * (x - (n : ℝ))| ≤ Real.pi / (M : ℝ) := by
    rw [abs_mul, abs_of_pos (div_pos h2pi_pos hM_pos)]
    calc (2 * Real.pi / (M : ℝ)) * |x - (n : ℝ)|
        ≤ (2 * Real.pi / (M : ℝ)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hx_sub (div_nonneg h2pi_pos.le hM_pos.le)
      _ = Real.pi / (M : ℝ) := by ring
  rcases lt_or_eq_of_le hnM with hn_lt | hn_eq
  · refine ⟨k, ?_⟩
    have htoNat_lt : n.toNat < M := (Int.toNat_lt hn0).mpr hn_lt
    have hval_nat : (circularGridIndex M ω).val = n.toNat := by
      rw [circularGridIndex_def]
      dsimp only
      exact Nat.mod_eq_of_lt htoNat_lt
    have hval : ((circularGridIndex M ω).val : ℝ) = (n : ℝ) := by
      rw [hval_nat]
      exact_mod_cast Int.toNat_of_nonneg hn0
    have hdiff : ω - 2 * Real.pi * ((circularGridIndex M ω).val : ℝ) / (M : ℝ) -
        2 * Real.pi * (k : ℝ) = (2 * Real.pi / (M : ℝ)) * (x - (n : ℝ)) := by
      rw [hval, hω_eq, ← hx_eq]
      ring
    rwa [hdiff]
  · refine ⟨k + 1, ?_⟩
    have hval_nat : (circularGridIndex M ω).val = 0 := by
      rw [circularGridIndex_def]
      dsimp only
      change n.toNat % M = 0
      rw [hn_eq, Int.toNat_natCast, Nat.mod_self]
    have hval : ((circularGridIndex M ω).val : ℝ) = 0 := by
      rw [hval_nat, Nat.cast_zero]
    have hdiff : ω - 2 * Real.pi * ((circularGridIndex M ω).val : ℝ) / (M : ℝ) -
        2 * Real.pi * ((k + 1 : ℤ) : ℝ) = (2 * Real.pi / (M : ℝ)) * (x - (n : ℝ)) := by
      rw [hval, hn_eq, Int.cast_natCast, Int.cast_add, Int.cast_one, hω_eq, ← hx_eq]
      field_simp [hM_pos.ne']
      ring
    rwa [hdiff]

/-- Quotient-norm bound on `AddCircle (2 * Real.pi)`: the distance modulo $2\pi$ between $\omega$
and its circular nearest grid point $2\pi\ell / M$ is at most $\pi / M$. -/
theorem addCircle_norm_sub_grid_le (M : ℕ) [NeZero M] (ω : ℝ) :
    ‖((ω - 2 * Real.pi * ((circularGridIndex M ω).val : ℝ) / (M : ℝ) : ℝ) :
      AddCircle (2 * Real.pi))‖ ≤ Real.pi / (M : ℝ) := by
  obtain ⟨m, hm⟩ := exists_shift_abs_sub_grid_le M ω
  set z : ℝ := ω - 2 * Real.pi * ((circularGridIndex M ω).val : ℝ) / (M : ℝ)
  set δ : ℝ := z - 2 * Real.pi * (m : ℝ)
  have hcoe : (δ : AddCircle (2 * Real.pi)) = (z : AddCircle (2 * Real.pi)) := by
    have hmul : 2 * Real.pi * (m : ℝ) = m • (2 * Real.pi) := by
      rw [zsmul_eq_mul, mul_comm]
    change ((z - 2 * Real.pi * (m : ℝ) : ℝ) : AddCircle (2 * Real.pi)) =
      (z : AddCircle (2 * Real.pi))
    rw [hmul, AddCircle.coe_sub (2 * Real.pi) z (m • (2 * Real.pi)),
      AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr (NeZero.pos M)
  have hpi_le : Real.pi / (M : ℝ) ≤ |2 * Real.pi| / 2 := by
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      show 2 * Real.pi / 2 = Real.pi by ring]
    exact div_le_self Real.pi_pos.le hM1
  have hnorm : ‖(δ : AddCircle (2 * Real.pi))‖ = |δ| :=
    (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (by positivity)).mpr (hm.trans hpi_le)
  rw [← hcoe, hnorm]
  exact hm

/-! ### 3. Circular Naive Piecewise-Constant Estimator and $\mathcal{H}_\infty$ Norm -/

/-- Circular piecewise-constant Empirical Transfer Function Estimate
$\hat{G}^N(e^{j\omega}) = \hat{G}_{\ell(\omega)(N/M)}$, evaluating the horizon-$N$ ETFE at the
DFT bin corresponding to the circular nearest grid frequency $2\pi\ell(\omega)/M$. -/
noncomputable def naiveEstimator {d_y d_u : ℕ}
    (u : Fin d_u → ℤ → Fin d_u → ℝ)
    (y : Fin d_u → ℤ → Fin d_y → ℝ)
    (M N : ℕ) [NeZero M] (ω : ℝ) : Matrix (Fin d_y) (Fin d_u) ℂ :=
  etfe u y N ((circularGridIndex M ω).val * (N / M))

/-- Definitional unfolding of `naiveEstimator`. -/
theorem naiveEstimator_def {d_y d_u : ℕ}
    (u : Fin d_u → ℤ → Fin d_u → ℝ)
    (y : Fin d_u → ℤ → Fin d_y → ℝ)
    (M N : ℕ) [NeZero M] (ω : ℝ) :
    naiveEstimator u y M N ω = etfe u y N ((circularGridIndex M ω).val * (N / M)) := by
  rfl

/-- $2\pi$-periodicity of `naiveEstimator`. -/
theorem naiveEstimator_add_two_pi {d_y d_u : ℕ}
    (u : Fin d_u → ℤ → Fin d_u → ℝ)
    (y : Fin d_u → ℤ → Fin d_y → ℝ)
    (M N : ℕ) [NeZero M] (ω : ℝ) :
    naiveEstimator u y M N (ω + 2 * Real.pi) = naiveEstimator u y M N ω := by
  simp only [naiveEstimator_def, circularGridIndex_add_two_pi]

/-- Frequency-domain $\mathcal{H}_\infty$ supremum norm
$\|F\|_{\mathcal{H}_\infty} = \sup_{\omega \in \mathbb{R}} \|F(\omega)\|_{\mathrm{op}}$ of a
matrix-valued frequency function. -/
noncomputable def hinfNorm {d_y d_u : ℕ} (F : ℝ → Matrix (Fin d_y) (Fin d_u) ℂ) : ℝ :=
  ⨆ ω : ℝ, ‖F ω‖

/-- Definitional unfolding of `hinfNorm`. -/
theorem hinfNorm_def {d_y d_u : ℕ} (F : ℝ → Matrix (Fin d_y) (Fin d_u) ℂ) :
    hinfNorm F = ⨆ ω : ℝ, ‖F ω‖ := by
  rfl

/-- Nonnegativity of `hinfNorm`. -/
theorem hinfNorm_nonneg {d_y d_u : ℕ} (F : ℝ → Matrix (Fin d_y) (Fin d_u) ℂ) :
    0 ≤ hinfNorm F :=
  Real.iSup_nonneg fun ω ↦ norm_nonneg (F ω)

/-- Pointwise operator-norm bound `‖F ω‖ ≤ hinfNorm F` when `ω ↦ ‖F ω‖` is bounded above. -/
theorem le_hinfNorm {d_y d_u : ℕ} {F : ℝ → Matrix (Fin d_y) (Fin d_u) ℂ}
    (hF : BddAbove (Set.range fun ω : ℝ ↦ ‖F ω‖)) (ω : ℝ) :
    ‖F ω‖ ≤ hinfNorm F :=
  le_ciSup hF ω

/-- Uniform pointwise operator-norm bounds imply the same bound on `hinfNorm`. -/
theorem hinfNorm_le {d_y d_u : ℕ} {F : ℝ → Matrix (Fin d_y) (Fin d_u) ℂ} {B : ℝ}
    (hF : ∀ ω : ℝ, ‖F ω‖ ≤ B) : hinfNorm F ≤ B :=
  ciSup_le hF

/-- Pointwise Lipschitz discretization bound reducing the error of `naiveEstimator` at any
frequency $\omega \in \mathbb{R}$ to $\frac{\pi}{M}\|G\|_\star$ plus the on-grid ETFE error at bin
$\ell(\omega)(N/M)$ when $0 < N$ and $M \mid N$. -/
theorem norm_freqResp_sub_naiveEstimator_le {d_y d_u : ℕ}
    {g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ} (hg : IsStrictlyStable g)
    (u : Fin d_u → ℤ → Fin d_u → ℝ) (y : Fin d_u → ℤ → Fin d_y → ℝ)
    {M N : ℕ} [NeZero M] (hN : 0 < N) (hMN : M ∣ N) (ω : ℝ) :
    ‖freqResp g ω - naiveEstimator u y M N ω‖ ≤
      (Real.pi / (M : ℝ)) * strictStabilityNorm g +
        ‖freqResp g (2 * Real.pi * (((circularGridIndex M ω).val * (N / M) : ℕ) : ℝ) /
          (N : ℝ)) - etfe u y N ((circularGridIndex M ω).val * (N / M))‖ := by
  obtain ⟨m, hm⟩ := exists_shift_abs_sub_grid_le M ω
  set l : ℕ := (circularGridIndex M ω).val
  set k : ℕ := l * (N / M)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmul_div : M * (N / M) = N := Nat.mul_div_cancel' hMN
  have hq_ne : ((N / M : ℕ) : ℝ) ≠ 0 := by
    intro hq
    have hq0 : N / M = 0 := Nat.cast_eq_zero.mp hq
    rw [hq0, mul_zero] at hmul_div
    exact hN.ne' hmul_div.symm
  have hgrid_freq : 2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) =
      2 * Real.pi * (l : ℝ) / (M : ℝ) := by
    have hN_cast : (N : ℝ) = (M : ℝ) * ((N / M : ℕ) : ℝ) := by
      exact_mod_cast hmul_div.symm
    dsimp only [k]
    rw [Nat.cast_mul, hN_cast]
    field_simp [hM_ne, hq_ne]
  have hper : freqResp g ω = freqResp g (ω - 2 * Real.pi * (m : ℝ)) := by
    rw [show ω - 2 * Real.pi * (m : ℝ) = ω + 2 * Real.pi * ((-m : ℤ) : ℝ) by push_cast; ring]
    exact (freqResp_add_int_mul_two_pi g ω (-m)).symm
  have hlip : ‖freqResp g (ω - 2 * Real.pi * (m : ℝ)) -
      freqResp g (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ))‖ ≤
      (Real.pi / (M : ℝ)) * strictStabilityNorm g := by
    calc ‖freqResp g (ω - 2 * Real.pi * (m : ℝ)) -
            freqResp g (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ))‖
        ≤ strictStabilityNorm g *
            |(ω - 2 * Real.pi * (m : ℝ)) - (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ))| :=
          norm_freqResp_sub_le hg _ _
      _ = strictStabilityNorm g *
            |ω - 2 * Real.pi * (l : ℝ) / (M : ℝ) - 2 * Real.pi * (m : ℝ)| := by
          rw [hgrid_freq, sub_right_comm]
      _ ≤ strictStabilityNorm g * (Real.pi / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hm (strictStabilityNorm_nonneg g)
      _ = (Real.pi / (M : ℝ)) * strictStabilityNorm g := mul_comm _ _
  rw [naiveEstimator_def, hper]
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (freqResp g (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ))) _).trans
    (add_le_add_left hlip _)

/-- Uniform $\mathcal{H}_\infty$ discretization bound reducing all-frequency error of
`naiveEstimator` to $\frac{\pi}{M}\|G\|_\star$ plus the maximum on-grid ETFE error across the $M$
excited frequencies. -/
theorem hinfNorm_freqResp_sub_naiveEstimator_le {d_y d_u : ℕ}
    {g : ℕ → Matrix (Fin d_y) (Fin d_u) ℝ} (hg : IsStrictlyStable g)
    (u : Fin d_u → ℤ → Fin d_u → ℝ) (y : Fin d_u → ℤ → Fin d_y → ℝ)
    {M N : ℕ} [NeZero M] (hN : 0 < N) (hMN : M ∣ N) :
    hinfNorm (fun ω ↦ freqResp g ω - naiveEstimator u y M N ω) ≤
      (Real.pi / (M : ℝ)) * strictStabilityNorm g +
        ⨆ l : Fin M,
          ‖freqResp g (2 * Real.pi * ((l.val * (N / M) : ℕ) : ℝ) / (N : ℝ)) -
            etfe u y N (l.val * (N / M))‖ := by
  refine hinfNorm_le fun ω ↦ (norm_freqResp_sub_naiveEstimator_le hg u y hN hMN ω).trans ?_
  refine add_le_add_right ?_ _
  exact le_ciSup
    (Finite.bddAbove_range fun l : Fin M ↦
      ‖freqResp g (2 * Real.pi * ((l.val * (N / M) : ℕ) : ℝ) / (N : ℝ)) -
        etfe u y N (l.val * (N / M))‖)
    (circularGridIndex M ω)

end Papers.arxiv_2404_01100
