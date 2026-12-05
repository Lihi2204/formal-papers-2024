module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Rajesh Hossain, "Sharp
   radius of concavity for certain classes of analytic functions", arXiv:2408.15544,
   https://arxiv.org/abs/2408.15544v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
public import PaperLib.Analysis.UnivalentFunctions.Dieudonne
public import PaperLib.Analysis.UnivalentFunctions.Starlike

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Missing-Coefficient Classes and Distortion Bounds for Starlike Functions

This module formalizes the higher-order Schwarz lemma, missing-coefficient Janowski,
Carathéodory, and starlike function classes, and disc and logarithmic-derivative distortion bounds
from Section 2 of Molla Basir Ahamed and Rajesh Hossain, *Sharp radius of concavity for certain
classes of analytic functions* (`arXiv:2408.15544v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_15544.janowskiMoebius`, `Papers.arxiv_2408_15544.IsMissingCoeffsFromOne`,
  `Papers.arxiv_2408_15544.IsJanowskiMissing`,
  `Papers.arxiv_2408_15544.IsCaratheodoryMissingOrder`,
  `Papers.arxiv_2408_15544.IsCaratheodoryMissing`,
  `Papers.arxiv_2408_15544.IsJanowskiStarlikeMissing`,
  `Papers.arxiv_2408_15544.IsStarlikeMissing`: Janowski map $(1 + Az)/(1 + Bz)$ and the
  missing-coefficient classes $P_n[A, B]$, $P_n(\alpha)$, $P_n$, $ST_n[A, B]$, and
  $\mathcal{S}_0^{(n)} = ST_n[1, -1]$.
- `Papers.arxiv_2408_15544.norm_sub_center_le_of_isJanowskiMissing`,
  `Papers.arxiv_2408_15544.norm_sub_center_le_of_isCaratheodoryMissingOrder`,
  `Papers.arxiv_2408_15544.norm_mul_deriv_div_le_of_isCaratheodoryMissing`: disc distortion
  bounds for $P_n[A, B]$ and $P_n(\alpha)$ and MacGregor's logarithmic-derivative bound for $P_n$.
- `Papers.arxiv_2408_15544.one_add_mul_deriv_deriv_div_eq_logDerivNormalized`,
  `Papers.arxiv_2408_15544.norm_mul_deriv_deriv_div_sub_le_of_isStarlikeMissing`,
  `Papers.arxiv_2408_15544.re_one_add_mul_deriv_deriv_div_le_of_isStarlikeMissing`,
  `Papers.arxiv_2408_15544.re_one_add_mul_deriv_deriv_div_ge_of_isStarlikeMissing`: pre-Schwarzian
  disc and real-part bounds on $\mathcal{S}_0^{(n)}$.

## Source correspondence

- Section 2, lines 176–180: `janowskiMoebius`, `IsMissingCoeffsFromOne`, `IsJanowskiMissing`,
  `IsCaratheodoryMissingOrder`, `IsCaratheodoryMissing`, `IsJanowskiStarlikeMissing`,
  `IsStarlikeMissing`.
- Section 2, Lemma A (lines 181–189): `norm_sub_center_le_of_isJanowskiMissing`,
  `norm_sub_center_le_of_isCaratheodoryMissingOrder`.
- Section 2, Lemma B (lines 191–196): `norm_mul_deriv_div_le_of_isCaratheodoryMissing`.
- Section 2, Eqs. (2.1)–(2.2) (lines 224–236):
  `one_add_mul_deriv_deriv_div_eq_logDerivNormalized`,
  `norm_mul_deriv_deriv_div_sub_le_of_isStarlikeMissing`,
  `re_one_add_mul_deriv_deriv_div_le_of_isStarlikeMissing`,
  `re_one_add_mul_deriv_deriv_div_ge_of_isStarlikeMissing`.

## Formalization Notes

- On line 180 of `arXiv:2408.15544v1`, the text writes $ST_n[1 - 2\alpha, -1] = P_n(\alpha)$,
  whereas Lemma A (line 186) and Lemma B (line 192) use $P_n(\alpha) = P_n[1 - 2\alpha, -1]$ and
  $P_n = P_n(0)$ for Carathéodory functions $p(z) = 1 + c_n z^n + \cdots$.
- In the proof of Theorem 2.1, line 224 writes $f'(z)/f(z)$ for $f''(z)/f'(z)$ in the identity
  $1 + z f''(z)/f'(z) = p(z) + z p'(z)/p(z)$, and line 232 writes $r^{2n}$ for $2 r^{2n}$ in the
  disc center of the pre-Schwarzian bound.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2408_15544

/-! ### Higher-order Schwarz lemma and vanishing Taylor coefficients -/

section HigherOrderSchwarz

private lemma taylorCoeffZero_succ_eq_dslope {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (k : ℕ) :
    Complex.taylorCoeffZero f (k + 1) = Complex.taylorCoeffZero (dslope f 0) k := by
  let g : ℂ → ℂ := dslope f 0
  have hg : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hf
  let a : ℕ → ℂ := fun | 0 => f 0 | j + 1 => Complex.taylorCoeffZero g j
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun m : ℕ ↦ a m * z ^ m) (f z) := fun z hz ↦ by
    have h1 := (Complex.hasSum_taylorCoeffZero_mul_pow hg hz).mul_left z
    have hzg : z * g z = f z - f 0 := by
      simpa [g, sub_zero, smul_eq_mul] using sub_smul_dslope f 0 z
    rw [hzg] at h1
    have hmul : HasSum (fun j : ℕ ↦ a (j + 1) * z ^ (j + 1)) (f z - f 0) :=
      h1.congr_fun fun j ↦ by
        dsimp [a]
        rw [pow_succ]
        ring
    exact (hasSum_nat_add_iff' (f := fun m : ℕ ↦ a m * z ^ m) 1).mp
      (by simpa [Finset.sum_range_one, a] using hmul)
  exact Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum (k + 1)

private lemma taylorCoeffZero_of_eqOn_pow_mul {f φ : ℂ → ℂ} {n : ℕ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = z ^ n * φ z) :
    (∀ k < n, Complex.taylorCoeffZero f k = 0) ∧ Complex.taylorCoeffZero f n = φ 0 := by
  let a : ℕ → ℂ := fun m ↦ if m < n then 0 else Complex.taylorCoeffZero φ (m - n)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun m : ℕ ↦ a m * z ^ m) (f z) := fun z hz ↦ by
    have h1 := (Complex.hasSum_taylorCoeffZero_mul_pow hφ hz).mul_left (z ^ n)
    rw [← heq z hz] at h1
    have hmul : HasSum (fun j : ℕ ↦ a (j + n) * z ^ (j + n)) (f z) := h1.congr_fun fun j ↦ by
      have hlt : ¬ j + n < n := by omega
      simp only [a, hlt, ↓reduceIte, Nat.add_sub_cancel]
      rw [pow_add]
      ring
    have hfin : ∑ i ∈ Finset.range n, a i * z ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [a, Finset.mem_range.mp hi]
    exact (hasSum_nat_add_iff' (f := fun m : ℕ ↦ a m * z ^ m) n).mp (by simpa [hfin] using hmul)
  have hcoeff := Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [hcoeff k]
    simp [a, hk]
  · rw [hcoeff n]
    simp [a]

private lemma forall_taylorCoeffZero_eq_zero_iff_exists_pow_mul {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) :
    (∀ k < n, Complex.taylorCoeffZero f k = 0) ↔
      ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = z ^ n * φ z := by
  refine ⟨?_, fun ⟨φ, hφ, heq⟩ ↦ (taylorCoeffZero_of_eqOn_pow_mul hφ heq).1⟩
  induction n generalizing f with
  | zero => exact fun _ ↦ ⟨f, hf, fun _ _ ↦ by simp⟩
  | succ n ih =>
    intro hzero
    have hf0 : f 0 = 0 := by simpa using hzero 0 (Nat.zero_lt_succ n)
    let g : ℂ → ℂ := dslope f 0
    have hg : DifferentiableOn ℂ g (Metric.ball 0 1) :=
      (_root_.Complex.differentiableOn_dslope
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hf
    obtain ⟨φ, hφ, hg_eq⟩ := ih hg fun k hk ↦ by
      rw [← taylorCoeffZero_succ_eq_dslope hf k]
      exact hzero (k + 1) (Nat.succ_lt_succ hk)
    refine ⟨φ, hφ, fun z hz ↦ ?_⟩
    have hmul : z * g z = f z := by
      simpa [g, sub_zero, smul_eq_mul, hf0] using sub_smul_dslope f 0 z
    rw [← hmul, hg_eq z hz, pow_succ']
    ring

private lemma exists_pow_mul_norm_le_one_of_mapsTo_closedBall {ω : ℂ → ℂ} {n : ℕ}
    (hω : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hle : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ω z‖ ≤ 1)
    (hzero : ∀ k < n, Complex.taylorCoeffZero ω k = 0) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ ≤ 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ω z = z ^ n * φ z := by
  induction n generalizing ω with
  | zero => exact ⟨ω, hω, hle, fun _ _ ↦ by simp⟩
  | succ n ih =>
    have hω0 : ω 0 = 0 := by simpa using hzero 0 (Nat.zero_lt_succ n)
    let ω₁ : ℂ → ℂ := dslope ω 0
    have hω₁_diff : DifferentiableOn ℂ ω₁ (Metric.ball 0 1) :=
      (_root_.Complex.differentiableOn_dslope
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω
    have hω₁_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ω₁ z‖ ≤ 1 := fun z hz ↦ by
      have hmaps : Set.MapsTo ω (Metric.ball 0 1) (Metric.closedBall (ω 0) 1) := by
        rw [hω0]
        exact fun w hw ↦ mem_closedBall_zero_iff.mpr (hle w hw)
      simpa [ω₁] using Complex.norm_dslope_le_div_of_mapsTo_ball hω hmaps hz
    obtain ⟨φ, hφ_diff, hφ_le, hω₁_eq⟩ := ih hω₁_diff hω₁_le fun k hk ↦ by
      rw [← taylorCoeffZero_succ_eq_dslope hω k]
      exact hzero (k + 1) (Nat.succ_lt_succ hk)
    refine ⟨φ, hφ_diff, hφ_le, fun z hz ↦ ?_⟩
    have hmul : z * ω₁ z = ω z := by
      simpa [ω₁, sub_zero, smul_eq_mul, hω0] using sub_smul_dslope ω 0 z
    rw [← hmul, hω₁_eq z hz, pow_succ']
    ring

private lemma norm_deriv_le_of_mapsTo_closedBall_one {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hle : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv φ z‖ ≤ (1 - ‖φ z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  by_cases hmax : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, ‖φ z₀‖ = 1
  · obtain ⟨z₀, hz₀, hnorm⟩ := hmax
    have hismax : IsMaxOn (norm ∘ φ) (Metric.ball 0 1) z₀ := fun w hw ↦ by
      simp only [Function.comp_apply, hnorm]
      exact hle w hw
    have hconst := Complex.eq_const_of_exists_max hφ hz₀ hismax
    have hderiv_zero : deriv φ z = 0 := by
      rw [(hconst.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
      exact deriv_const z (φ z₀)
    rw [hderiv_zero, norm_zero]
    have hφz_le : ‖φ z‖ ≤ 1 := hle z hz
    exact div_nonneg (by nlinarith [norm_nonneg (φ z)]) h1z2_pos.le
  · push Not at hmax
    have hmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw ↦
      mem_ball_zero_iff.mpr (lt_of_le_of_ne (hle w hw) (hmax w hw))
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hφ hmaps hz
    have hφz_lt : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (hmaps hz)
    have h1φ2_pos : 0 < 1 - ‖φ z‖ ^ 2 := by nlinarith [norm_nonneg (φ z)]
    rw [div_le_div_iff₀ h1φ2_pos h1z2_pos, one_mul] at hsp
    exact (le_div_iff₀ h1z2_pos).mpr hsp

end HigherOrderSchwarz

/-! ### Missing-coefficient Janowski, Carathéodory, and starlike classes -/

section MissingCoeffClasses

/-- The Janowski Möbius map $(1 + A z) / (1 + B z)$ on the complex plane. -/
noncomputable def janowskiMoebius (A B : ℝ) (z : ℂ) : ℂ :=
  (1 + (A : ℂ) * z) / (1 + (B : ℂ) * z)

/-- Definitional unfolding of `janowskiMoebius`. -/
theorem janowskiMoebius_def (A B : ℝ) :
    janowskiMoebius A B = fun z ↦ (1 + (A : ℂ) * z) / (1 + (B : ℂ) * z) := by rfl

/-- Evaluation of `janowskiMoebius A B` at `z`. -/
@[simp, grind =]
theorem janowskiMoebius_apply (A B : ℝ) (z : ℂ) :
    janowskiMoebius A B z = (1 + (A : ℂ) * z) / (1 + (B : ℂ) * z) := by rfl

/-- At the origin, `janowskiMoebius A B 0 = 1`. -/
theorem janowskiMoebius_zero (A B : ℝ) : janowskiMoebius A B 0 = 1 := by simp

private lemma one_add_mul_ne_zero_of_abs_le_one {B : ℝ} (hB : |B| ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 + (B : ℂ) * z ≠ 0 := by
  have hlt : ‖-(B : ℂ) * z‖ < 1 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg z) hB).trans_lt (mem_ball_zero_iff.mp hz)
  simpa [sub_eq_add_neg] using (isUnit_one_sub_of_norm_lt_one hlt).ne_zero

/-- For `|B| ≤ 1`, `janowskiMoebius A B` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_janowskiMoebius (A : ℝ) {B : ℝ} (hB : |B| ≤ 1) :
    DifferentiableOn ℂ (janowskiMoebius A B) (Metric.ball 0 1) :=
  ((differentiableOn_const 1).add ((differentiableOn_const (A : ℂ)).mul differentiableOn_id)).div
    ((differentiableOn_const 1).add ((differentiableOn_const (B : ℂ)).mul differentiableOn_id))
    fun _ hz ↦ one_add_mul_ne_zero_of_abs_le_one hB hz

/-- Analytic functions $p(z) = 1 + c_n z^n + c_{n+1} z^{n+1} + \cdots$ on `Metric.ball (0 : ℂ) 1`
normalized by $p(0) = 1$ with vanishing Taylor coefficients in degrees $1 \le k < n$. -/
def IsMissingCoeffsFromOne (n : ℕ) (p : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
    ∀ k : ℕ, 1 ≤ k → k < n → Complex.taylorCoeffZero p k = 0

/-- Definitional unfolding of `IsMissingCoeffsFromOne`. -/
theorem isMissingCoeffsFromOne_def (n : ℕ) (p : ℂ → ℂ) :
    IsMissingCoeffsFromOne n p ↔ DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
      ∀ k : ℕ, 1 ≤ k → k < n → Complex.taylorCoeffZero p k = 0 := Iff.rfl

/-- Definitional characterization of `IsMissingCoeffsFromOne`. -/
@[simp, grind =]
theorem isMissingCoeffsFromOne_iff {n : ℕ} {p : ℂ → ℂ} :
    IsMissingCoeffsFromOne n p ↔ DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
      ∀ k : ℕ, 1 ≤ k → k < n → Complex.taylorCoeffZero p k = 0 := Iff.rfl

/-- Power-factorization characterization of `IsMissingCoeffsFromOne` for `1 ≤ n`: $p$ belongs to
`IsMissingCoeffsFromOne n` if and only if $p(z) = 1 + z^n q(z)$ on `Metric.ball (0 : ℂ) 1` for
some complex-differentiable function $q$ on `Metric.ball (0 : ℂ) 1`. -/
theorem isMissingCoeffsFromOne_iff_exists_pow_mul {n : ℕ} (hn : 1 ≤ n) {p : ℂ → ℂ} :
    IsMissingCoeffsFromOne n p ↔
      ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (Metric.ball 0 1) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, p z = 1 + z ^ n * q z := by
  refine ⟨fun ⟨hp_diff, hp0, hzero⟩ ↦ ?_, fun ⟨q, hq_diff, heq⟩ ↦ ?_⟩
  · have hg_diff : DifferentiableOn ℂ (fun z ↦ p z - 1) (Metric.ball 0 1) :=
      hp_diff.sub (differentiableOn_const 1)
    have hg_zero : ∀ k < n, Complex.taylorCoeffZero (fun z ↦ p z - 1) k = 0 := fun k hk ↦ by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [hp0]
      · have heq_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
            HasSum (fun m : ℕ ↦ (if m = 0 then 0 else Complex.taylorCoeffZero p m) * z ^ m)
              (p z - 1) := fun z hz ↦ by
          have h1 := (hasSum_nat_add_iff' (f := fun m : ℕ ↦ Complex.taylorCoeffZero p m * z ^ m)
            1).mpr (Complex.hasSum_taylorCoeffZero_mul_pow hp_diff hz)
          rw [Finset.sum_range_one, Complex.taylorCoeffZero_zero, hp0, pow_zero, mul_one] at h1
          exact (hasSum_nat_add_iff'
            (f := fun m : ℕ ↦ (if m = 0 then 0 else Complex.taylorCoeffZero p m) * z ^ m) 1).mp
            (by simpa using h1)
        rw [Complex.taylorCoeffZero_eq_of_hasSum_on_ball heq_sum k]
        simp [hk0, hzero k (Nat.pos_of_ne_zero hk0) hk]
    obtain ⟨q, hq_diff, hq_eq⟩ :=
      (forall_taylorCoeffZero_eq_zero_iff_exists_pow_mul hg_diff n).mp hg_zero
    exact ⟨q, hq_diff, fun z hz ↦ eq_add_of_sub_eq' (hq_eq z hz)⟩
  · have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
      ((differentiableOn_const (1 : ℂ)).add ((differentiableOn_id.pow n).mul hq_diff)).congr
        fun z hz ↦ heq z hz
    have hp0 : p 0 = 1 := by
      rw [heq 0 (mem_ball_self one_pos), zero_pow (by omega), zero_mul, add_zero]
    have hg_zero := (taylorCoeffZero_of_eqOn_pow_mul hq_diff (fun z hz ↦ by
      rw [heq z hz, add_sub_cancel_left] : ∀ z ∈ Metric.ball (0 : ℂ) 1, p z - 1 = z ^ n * q z)).1
    refine ⟨hp_diff, hp0, fun k hk1 hkn ↦ ?_⟩
    have heq_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun m : ℕ ↦ (if m = 0 then (1 : ℂ)
          else Complex.taylorCoeffZero (fun w ↦ p w - 1) m) * z ^ m) (p z) := fun z hz ↦ by
      have h1 := (hasSum_nat_add_iff'
        (f := fun m : ℕ ↦ Complex.taylorCoeffZero (fun w ↦ p w - 1) m * z ^ m) 1).mpr
        (Complex.hasSum_taylorCoeffZero_mul_pow (hp_diff.sub (differentiableOn_const 1)) hz)
      rw [Finset.sum_range_one, Complex.taylorCoeffZero_zero, hp0, sub_self, zero_mul,
        sub_zero] at h1
      exact (hasSum_nat_add_iff'
        (f := fun m : ℕ ↦ (if m = 0 then (1 : ℂ)
          else Complex.taylorCoeffZero (fun w ↦ p w - 1) m) * z ^ m) 1).mp (by simpa using h1)
    rw [Complex.taylorCoeffZero_eq_of_hasSum_on_ball heq_sum k]
    simp [show k ≠ 0 by omega, hg_zero k hkn]

/-- The missing-coefficient Janowski class $P_n[A, B]$ on `Metric.ball (0 : ℂ) 1`: for $n \ge 1$
and $-1 \le B < A \le 1$, analytic functions $p(z) = 1 + c_n z^n + \cdots$ subordinate to
$(1 + Az)/(1 + Bz)$. -/
def IsJanowskiMissing (n : ℕ) (A B : ℝ) (p : ℂ → ℂ) : Prop :=
  1 ≤ n ∧ -1 ≤ B ∧ B < A ∧ A ≤ 1 ∧ IsMissingCoeffsFromOne n p ∧
    Complex.IsSubordinate p (janowskiMoebius A B)

/-- Definitional unfolding of `IsJanowskiMissing`. -/
theorem isJanowskiMissing_def (n : ℕ) (A B : ℝ) (p : ℂ → ℂ) :
    IsJanowskiMissing n A B p ↔ 1 ≤ n ∧ -1 ≤ B ∧ B < A ∧ A ≤ 1 ∧ IsMissingCoeffsFromOne n p ∧
      Complex.IsSubordinate p (janowskiMoebius A B) := Iff.rfl

/-- Definitional characterization of `IsJanowskiMissing`. -/
@[simp, grind =]
theorem isJanowskiMissing_iff {n : ℕ} {A B : ℝ} {p : ℂ → ℂ} :
    IsJanowskiMissing n A B p ↔ 1 ≤ n ∧ -1 ≤ B ∧ B < A ∧ A ≤ 1 ∧ IsMissingCoeffsFromOne n p ∧
      Complex.IsSubordinate p (janowskiMoebius A B) := Iff.rfl

/-- The missing-coefficient Carathéodory class $P_n(\alpha)$ of order $\alpha \in [0, 1)$:
analytic functions $p(z) = 1 + c_n z^n + \cdots$ (`1 ≤ n`) satisfying $\mathrm{Re}\,p(z) > \alpha$
on `Metric.ball (0 : ℂ) 1`. -/
def IsCaratheodoryMissingOrder (n : ℕ) (α : ℝ) (p : ℂ → ℂ) : Prop :=
  1 ≤ n ∧ 0 ≤ α ∧ α < 1 ∧ IsMissingCoeffsFromOne n p ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (p z).re

/-- Definitional unfolding of `IsCaratheodoryMissingOrder`. -/
theorem isCaratheodoryMissingOrder_def (n : ℕ) (α : ℝ) (p : ℂ → ℂ) :
    IsCaratheodoryMissingOrder n α p ↔ 1 ≤ n ∧ 0 ≤ α ∧ α < 1 ∧ IsMissingCoeffsFromOne n p ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (p z).re := Iff.rfl

/-- Definitional characterization of `IsCaratheodoryMissingOrder`. -/
@[simp, grind =]
theorem isCaratheodoryMissingOrder_iff {n : ℕ} {α : ℝ} {p : ℂ → ℂ} :
    IsCaratheodoryMissingOrder n α p ↔ 1 ≤ n ∧ 0 ≤ α ∧ α < 1 ∧ IsMissingCoeffsFromOne n p ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (p z).re := Iff.rfl

/-- The missing-coefficient Carathéodory class $P_n = P_n(0)$ of order zero. -/
def IsCaratheodoryMissing (n : ℕ) (p : ℂ → ℂ) : Prop := IsCaratheodoryMissingOrder n 0 p

/-- Definitional unfolding of `IsCaratheodoryMissing`. -/
theorem isCaratheodoryMissing_def (n : ℕ) (p : ℂ → ℂ) :
    IsCaratheodoryMissing n p ↔ IsCaratheodoryMissingOrder n 0 p := Iff.rfl

/-- Characterization of `IsCaratheodoryMissing`. -/
@[simp, grind =]
theorem isCaratheodoryMissing_iff {n : ℕ} {p : ℂ → ℂ} :
    IsCaratheodoryMissing n p ↔
      1 ≤ n ∧ IsMissingCoeffsFromOne n p ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re := by
  simp [IsCaratheodoryMissing]

/-- Equivalence between the Carathéodory missing-coefficient class $P_n(\alpha)$ (`0 ≤ α < 1`) and
the Janowski specialization $P_n[1 - 2\alpha, -1]$. -/
theorem isCaratheodoryMissingOrder_iff_isJanowskiMissing {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {p : ℂ → ℂ} :
    IsCaratheodoryMissingOrder n α p ↔ IsJanowskiMissing n (1 - 2 * α) (-1) p := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1α_ne : ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1α.ne'
  have hjan_eq : ∀ w : ℂ, 1 - w ≠ 0 → janowskiMoebius (1 - 2 * α) (-1) w =
      (α : ℂ) + ((1 - α : ℝ) : ℂ) * ((1 + w) / (1 - w)) := fun w h1w ↦ by
    have hneg1 : (1 : ℂ) + ((-1 : ℝ) : ℂ) * w = 1 - w := by
      push_cast
      ring
    rw [janowskiMoebius_apply, hneg1]
    push_cast
    field_simp [h1w]
    ring
  refine ⟨fun ⟨hn, _, _, hmiss, hre⟩ ↦ ?_, fun ⟨hn, _, _, _, hmiss, hsub⟩ ↦ ?_⟩
  · refine ⟨hn, le_rfl, by linarith, by linarith, hmiss, ?_⟩
    let q : ℂ → ℂ := fun z ↦ (p z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)
    let ω : ℂ → ℂ := fun z ↦ (q z - 1) / (q z + 1)
    have hq_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (q z).re := fun z hz ↦ by
      dsimp [q]
      rw [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
      exact div_pos (sub_pos.mpr (hre z hz)) h1α
    have hq1_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z + 1 ≠ 0 := fun z hz h0 ↦ by
      have hpos := hq_re z hz
      have h1 : (q z + 1).re = 0 := by rw [h0, Complex.zero_re]
      rw [Complex.add_re, Complex.one_re] at h1
      linarith
    have hω_lt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ω z‖ < 1 := fun z hz ↦ by
      dsimp [ω]
      rw [norm_div, div_lt_one (norm_pos_iff.mpr (hq1_ne z hz)),
        ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
        Complex.add_re, Complex.add_im, add_zero]
      linarith [hq_re z hz]
    have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
      (hmiss.1.sub (differentiableOn_const (α : ℂ))).div_const ((1 - α : ℝ) : ℂ)
    have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) :=
      (hq_diff.sub (differentiableOn_const 1)).div (hq_diff.add (differentiableOn_const 1)) hq1_ne
    have hq0 : q 0 = 1 := by
      dsimp [q]
      have hsub1 : (1 : ℂ) - (α : ℂ) = ((1 - α : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hmiss.2.1, hsub1, div_self h1α_ne]
    have hω_schwarz : Complex.IsSchwarzMap ω := Complex.isSchwarzMap_iff.mpr
      ⟨hω_diff, fun z hz ↦ mem_ball_zero_iff.mpr (hω_lt z hz), by simp [ω, hq0]⟩
    refine Complex.isSubordinate_iff.mpr ⟨ω, hω_schwarz, fun z hz ↦ ?_⟩
    have h1ω : 1 - ω z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (hω_lt z hz)).ne_zero
    have hq_inv : (1 + ω z) / (1 - ω z) = q z := by
      rw [div_eq_iff h1ω]
      dsimp [ω]
      have hq1 := hq1_ne z hz
      field_simp [hq1]
      ring
    simp only [Function.comp_apply, hjan_eq (ω z) h1ω, hq_inv]
    dsimp [q]
    field_simp [h1α_ne]
    ring
  · refine ⟨hn, hα0, hα1, hmiss, fun z hz ↦ ?_⟩
    obtain ⟨ω, hω, heq⟩ := Complex.isSubordinate_iff.mp hsub
    have hw : ω z ∈ Metric.ball (0 : ℂ) 1 := hω.mapsTo hz
    have h1w : 1 - ω z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hw)).ne_zero
    rw [heq hz, Function.comp_apply, hjan_eq (ω z) h1w, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul, ← Complex.cayleyCaratheodoryKernel_apply]
    nlinarith [Complex.isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hw]

/-- For $n \ge 1$, `IsCaratheodoryMissing n p` is equivalent to `IsJanowskiMissing n 1 (-1) p`. -/
theorem isCaratheodoryMissing_iff_isJanowskiMissing {n : ℕ} {p : ℂ → ℂ} :
    IsCaratheodoryMissing n p ↔ IsJanowskiMissing n 1 (-1) p := by
  simpa [IsCaratheodoryMissing] using
    isCaratheodoryMissingOrder_iff_isJanowskiMissing (n := n) (p := p) le_rfl zero_lt_one

/-- The constant function `1` belongs to `IsMissingCoeffsFromOne n` for every `n : ℕ`. -/
theorem isMissingCoeffsFromOne_const_one (n : ℕ) : IsMissingCoeffsFromOne n (fun _ ↦ 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨differentiableOn_const 1, rfl, fun _ _ hk ↦ by omega⟩
  · exact (isMissingCoeffsFromOne_iff_exists_pow_mul (Nat.pos_of_ne_zero hn0)).mpr
      ⟨fun _ ↦ 0, differentiableOn_const 0, fun _ _ ↦ by simp⟩

/-- For every `1 ≤ n` and `c : ℂ`, `z ↦ 1 + c * z ^ n` belongs to `IsMissingCoeffsFromOne n`. -/
theorem isMissingCoeffsFromOne_one_add_mul_pow {n : ℕ} (hn : 1 ≤ n) (c : ℂ) :
    IsMissingCoeffsFromOne n (fun z ↦ 1 + c * z ^ n) :=
  (isMissingCoeffsFromOne_iff_exists_pow_mul hn).mpr
    ⟨fun _ ↦ c, differentiableOn_const c, fun _ _ ↦ by ring⟩

/-- The constant function `1` belongs to `IsJanowskiMissing n A B` whenever `1 ≤ n` and
`-1 ≤ B < A ≤ 1`. -/
theorem isJanowskiMissing_const_one {n : ℕ} (hn : 1 ≤ n) {A B : ℝ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) :
    IsJanowskiMissing n A B (fun _ ↦ 1) := by
  refine ⟨hn, hB, hBA, hA, isMissingCoeffsFromOne_const_one n, ?_⟩
  refine Complex.isSubordinate_iff.mpr ⟨fun _ ↦ 0,
    Complex.isSchwarzMap_iff.mpr ⟨differentiableOn_const 0, fun _ _ ↦ mem_ball_self one_pos, rfl⟩,
    fun _ _ ↦ ?_⟩
  simp

/-- Extremal power witness for $P_n[A, B]$: for `1 ≤ n`, `-1 ≤ B < A ≤ 1`, and `‖ε‖ ≤ 1`,
`z ↦ janowskiMoebius A B (ε * z ^ n)` belongs to `IsJanowskiMissing n A B`. -/
theorem isJanowskiMissing_janowskiMoebius_mul_pow {n : ℕ} (hn : 1 ≤ n) {A B : ℝ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) {ε : ℂ} (hε : ‖ε‖ ≤ 1) :
    IsJanowskiMissing n A B (fun z ↦ janowskiMoebius A B (ε * z ^ n)) := by
  have hB_abs : |B| ≤ 1 := abs_le.mpr ⟨hB, hBA.le.trans hA⟩
  let ω : ℂ → ℂ := fun z ↦ ε * z ^ n
  have hω_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, ω z ∈ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    dsimp [ω]
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) n) hε).trans_lt
      (pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega))
  have hω_schwarz : Complex.IsSchwarzMap ω := Complex.isSchwarzMap_iff.mpr
    ⟨(differentiableOn_const ε).mul (differentiableOn_id.pow n), hω_ball,
      by simp [ω, zero_pow (by omega : n ≠ 0)]⟩
  have hmiss : IsMissingCoeffsFromOne n (fun z ↦ janowskiMoebius A B (ω z)) := by
    refine (isMissingCoeffsFromOne_iff_exists_pow_mul hn).mpr
      ⟨fun z ↦ ((A - B : ℝ) : ℂ) * ε / (1 + (B : ℂ) * ω z), ?_, fun z hz ↦ ?_⟩
    · exact (differentiableOn_const _).div
        ((differentiableOn_const 1).add
          ((differentiableOn_const (B : ℂ)).mul hω_schwarz.differentiableOn))
        fun z hz ↦ one_add_mul_ne_zero_of_abs_le_one hB_abs (hω_ball z hz)
    · have hden : 1 + (B : ℂ) * ω z ≠ 0 := one_add_mul_ne_zero_of_abs_le_one hB_abs (hω_ball z hz)
      rw [janowskiMoebius_apply, mul_div_assoc', one_add_div hden]
      congr 1
      dsimp [ω]
      push_cast
      ring
  exact ⟨hn, hB, hBA, hA, hmiss,
    Complex.isSubordinate_iff.mpr ⟨ω, hω_schwarz, fun _ _ ↦ rfl⟩⟩

/-- The constant function `1` belongs to `IsCaratheodoryMissingOrder n α` for `1 ≤ n` and
`0 ≤ α < 1`. -/
theorem isCaratheodoryMissingOrder_const_one {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsCaratheodoryMissingOrder n α (fun _ ↦ 1) :=
  (isCaratheodoryMissingOrder_iff_isJanowskiMissing hα0 hα1).mpr
    (isJanowskiMissing_const_one hn le_rfl (by linarith) (by linarith))

/-- Extremal power witness for $P_n(\alpha)$: for `1 ≤ n`, `0 ≤ α < 1`, and `‖ε‖ ≤ 1`,
`z ↦ janowskiMoebius (1 - 2 * α) (-1) (ε * z ^ n)` belongs to `IsCaratheodoryMissingOrder n α`. -/
theorem isCaratheodoryMissingOrder_janowskiMoebius_mul_pow {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) {ε : ℂ} (hε : ‖ε‖ ≤ 1) :
    IsCaratheodoryMissingOrder n α (fun z ↦ janowskiMoebius (1 - 2 * α) (-1) (ε * z ^ n)) :=
  (isCaratheodoryMissingOrder_iff_isJanowskiMissing hα0 hα1).mpr
    (isJanowskiMissing_janowskiMoebius_mul_pow hn le_rfl (by linarith) (by linarith) hε)

/-- The constant function `1` belongs to `IsCaratheodoryMissing n` for every `1 ≤ n`. -/
theorem isCaratheodoryMissing_const_one {n : ℕ} (hn : 1 ≤ n) :
    IsCaratheodoryMissing n (fun _ ↦ 1) :=
  isCaratheodoryMissingOrder_const_one hn le_rfl zero_lt_one

/-- Extremal power witness for $P_n$: for `1 ≤ n` and `‖ε‖ ≤ 1`,
`z ↦ janowskiMoebius 1 (-1) (ε * z ^ n)` belongs to `IsCaratheodoryMissing n`. -/
theorem isCaratheodoryMissing_janowskiMoebius_mul_pow {n : ℕ} (hn : 1 ≤ n) {ε : ℂ}
    (hε : ‖ε‖ ≤ 1) :
    IsCaratheodoryMissing n (fun z ↦ janowskiMoebius 1 (-1) (ε * z ^ n)) := by
  simpa [IsCaratheodoryMissing] using
    isCaratheodoryMissingOrder_janowskiMoebius_mul_pow hn (α := 0) le_rfl zero_lt_one hε

/-- The missing-coefficient Janowski starlike class $ST_n[A, B]$: normalized analytic functions
$f \in \mathcal{A}$ with nonvanishing `dslope f 0` whose normalized logarithmic derivative belongs
to $P_n[A, B]$. -/
def IsJanowskiStarlikeMissing (n : ℕ) (A B : ℝ) (f : ℂ → ℂ) : Prop :=
  Complex.IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    IsJanowskiMissing n A B (Complex.logDerivNormalized f)

/-- Definitional unfolding of `IsJanowskiStarlikeMissing`. -/
theorem isJanowskiStarlikeMissing_def (n : ℕ) (A B : ℝ) (f : ℂ → ℂ) :
    IsJanowskiStarlikeMissing n A B f ↔ Complex.IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
      IsJanowskiMissing n A B (Complex.logDerivNormalized f) := Iff.rfl

/-- Definitional characterization of `IsJanowskiStarlikeMissing`. -/
@[simp, grind =]
theorem isJanowskiStarlikeMissing_iff {n : ℕ} {A B : ℝ} {f : ℂ → ℂ} :
    IsJanowskiStarlikeMissing n A B f ↔ Complex.IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
      IsJanowskiMissing n A B (Complex.logDerivNormalized f) := Iff.rfl

/-- The missing-coefficient starlike class $\mathcal{S}_0^{(n)}$ (`1 ≤ n`): starlike functions
$f(z) = z + a_{n+1} z^{n+1} + \cdots$ of order $0$ on `Metric.ball (0 : ℂ) 1` whose Taylor
coefficients in degrees $2 \le k \le n$ vanish. -/
def IsStarlikeMissing (n : ℕ) (f : ℂ → ℂ) : Prop :=
  1 ≤ n ∧ Complex.IsStarlikeOfOrder 0 f ∧
    ∀ k : ℕ, 2 ≤ k → k ≤ n → Complex.taylorCoeffZero f k = 0

/-- Definitional unfolding of `IsStarlikeMissing`. -/
theorem isStarlikeMissing_def (n : ℕ) (f : ℂ → ℂ) :
    IsStarlikeMissing n f ↔ 1 ≤ n ∧ Complex.IsStarlikeOfOrder 0 f ∧
      ∀ k : ℕ, 2 ≤ k → k ≤ n → Complex.taylorCoeffZero f k = 0 := Iff.rfl

/-- Definitional characterization of `IsStarlikeMissing`. -/
@[simp, grind =]
theorem isStarlikeMissing_iff {n : ℕ} {f : ℂ → ℂ} :
    IsStarlikeMissing n f ↔ 1 ≤ n ∧ Complex.IsStarlikeOfOrder 0 f ∧
      ∀ k : ℕ, 2 ≤ k → k ≤ n → Complex.taylorCoeffZero f k = 0 := Iff.rfl

private lemma isMissingCoeffsFromOne_dslope_iff_logDerivNormalized {n : ℕ} (hn : 1 ≤ n)
    {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) :
    IsMissingCoeffsFromOne n (dslope f 0) ↔
      IsMissingCoeffsFromOne n (Complex.logDerivNormalized f) := by
  let g : ℂ → ℂ := dslope f 0
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hf.differentiableOn_dslope
  have hg0 : g 0 = 1 := hf.dslope_zero
  have hr_eq : ∀ {m : ℕ}, 1 ≤ m → ∀ q₁ : ℂ → ℂ, DifferentiableOn ℂ q₁ (Metric.ball 0 1) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, g z = 1 + z ^ m * q₁ z) →
      DifferentiableOn ℂ (fun z ↦ ((m : ℂ) * q₁ z + z * deriv q₁ z) / g z) (Metric.ball 0 1) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          Complex.logDerivNormalized f z - 1 =
            z ^ m * (((m : ℂ) * q₁ z + z * deriv q₁ z) / g z) := by
    intro m hm q₁ hq₁_diff hq₁_eq
    refine ⟨(((differentiableOn_const (m : ℂ)).mul hq₁_diff).add
      (differentiableOn_id.mul (hq₁_diff.deriv isOpen_ball))).div hg_diff hne, fun z hz ↦ ?_⟩
    have hq₁_at : HasDerivAt q₁ (deriv q₁ z) z :=
      (hq₁_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hpow_at : HasDerivAt (fun w : ℂ ↦ w ^ m) ((m : ℂ) * z ^ (m - 1)) z := by
      simpa using hasDerivAt_pow m z
    have hg_at : HasDerivAt g (((m : ℂ) * z ^ (m - 1)) * q₁ z + z ^ m * deriv q₁ z) z :=
      (((hasDerivAt_const z (1 : ℂ)).fun_add (hpow_at.fun_mul hq₁_at)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hq₁_eq w hw)).congr_deriv
        (by simp)
    have hzm : z * z ^ (m - 1) = z ^ m := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
      simp [pow_succ']
    rw [Complex.logDerivNormalized_def, show dslope f 0 = g from rfl, hg_at.deriv,
      add_sub_cancel_left, ← mul_div_assoc]
    congr 1
    linear_combination ((m : ℂ) * q₁ z) * hzm
  refine ⟨fun hmg ↦ ?_, fun hmlog ↦ ?_⟩
  · obtain ⟨q, hq_diff, hq_eq⟩ := (isMissingCoeffsFromOne_iff_exists_pow_mul hn).mp hmg
    obtain ⟨hr_diff, hr_sub⟩ := hr_eq hn q hq_diff hq_eq
    exact (isMissingCoeffsFromOne_iff_exists_pow_mul hn).mpr
      ⟨_, hr_diff, fun z hz ↦ eq_add_of_sub_eq' (hr_sub z hz)⟩
  · obtain ⟨r_all, hr_all_diff, hr_all_eq⟩ :=
      (isMissingCoeffsFromOne_iff_exists_pow_mul hn).mp hmlog
    have hlog_zero := (taylorCoeffZero_of_eqOn_pow_mul hr_all_diff (fun z hz ↦ by
      rw [hr_all_eq z hz, add_sub_cancel_left] :
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.logDerivNormalized f z - 1 = z ^ n * r_all z)).1
    have hind : ∀ m : ℕ, 1 ≤ m → m ≤ n → IsMissingCoeffsFromOne m g := by
      intro m hm1 hmn
      induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_ne m 0 with rfl | hm0
        · exact ⟨hg_diff, hg0, fun _ hk1 hk1' ↦ by omega⟩
        · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
          obtain ⟨q, hq_diff, hq_eq⟩ :=
            (isMissingCoeffsFromOne_iff_exists_pow_mul hm_pos).mp (ih hm_pos (by omega))
          obtain ⟨hr_diff, hr_sub⟩ := hr_eq hm_pos q hq_diff hq_eq
          have hmz := (taylorCoeffZero_of_eqOn_pow_mul hr_diff hr_sub).2
          rw [hlog_zero m (by omega), hg0] at hmz
          simp only [zero_mul, add_zero, div_one] at hmz
          have hq0 : q 0 = 0 :=
            (mul_eq_zero.mp hmz.symm).resolve_left (Nat.cast_ne_zero.mpr hm0)
          let q₁ : ℂ → ℂ := dslope q 0
          have hq₁_diff : DifferentiableOn ℂ q₁ (Metric.ball 0 1) :=
            (_root_.Complex.differentiableOn_dslope
              (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hq_diff
          refine (isMissingCoeffsFromOne_iff_exists_pow_mul (Nat.succ_pos m)).mpr ⟨q₁, hq₁_diff,
            fun z hz ↦ ?_⟩
          have hq_mul : z * q₁ z = q z := by
            simpa [q₁, sub_zero, smul_eq_mul, hq0] using sub_smul_dslope q 0 z
          rw [hq_eq z hz, ← hq_mul, pow_succ]
          ring
    exact hind n hn le_rfl

/-- Characterization of $\mathcal{S}_0^{(n)}$ (`IsStarlikeMissing n f`) via membership of
`Complex.logDerivNormalized f` in $P_n$ (`IsCaratheodoryMissing n`). -/
theorem isStarlikeMissing_iff_logDerivNormalized_mem {n : ℕ} {f : ℂ → ℂ} :
    IsStarlikeMissing n f ↔
      Complex.IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        IsCaratheodoryMissing n (Complex.logDerivNormalized f) := by
  rw [isStarlikeMissing_iff, Complex.isStarlikeOfOrder_zero_iff, isCaratheodoryMissing_iff]
  refine ⟨fun ⟨hn, ⟨hfA, hne, hre⟩, hzero⟩ ↦ ?_, fun ⟨hfA, hne, hn, hmlog, hre⟩ ↦ ?_⟩
  · have hmd : IsMissingCoeffsFromOne n (dslope f 0) :=
      ⟨hfA.differentiableOn_dslope, hfA.dslope_zero, fun k hk1 hkn ↦ by
        rw [← taylorCoeffZero_succ_eq_dslope hfA.differentiableOn k]
        exact hzero (k + 1) (by omega) (by omega)⟩
    exact ⟨hfA, hne, hn,
      (isMissingCoeffsFromOne_dslope_iff_logDerivNormalized hn hfA hne).mp hmd, hre⟩
  · have hmd := (isMissingCoeffsFromOne_dslope_iff_logDerivNormalized hn hfA hne).mpr hmlog
    refine ⟨hn, ⟨hfA, hne, hre⟩, fun k hk2 hkn ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [taylorCoeffZero_succ_eq_dslope hfA.differentiableOn j]
    exact hmd.2.2 j (by omega) (by omega)

/-- Equivalence between $\mathcal{S}_0^{(n)}$ (`IsStarlikeMissing n f`) and $ST_n[1, -1]$
(`IsJanowskiStarlikeMissing n 1 (-1) f`). -/
theorem isStarlikeMissing_iff_isJanowskiStarlikeMissing {n : ℕ} {f : ℂ → ℂ} :
    IsStarlikeMissing n f ↔ IsJanowskiStarlikeMissing n 1 (-1) f := by
  rw [isStarlikeMissing_iff_logDerivNormalized_mem, isJanowskiStarlikeMissing_iff,
    isCaratheodoryMissing_iff_isJanowskiMissing]

/-- Every $f \in \mathcal{S}_0^{(n)}$ belongs to $ST_n[1, -1]$
(`IsJanowskiStarlikeMissing n 1 (-1)`). -/
theorem IsStarlikeMissing.isJanowskiStarlikeMissing {n : ℕ} {f : ℂ → ℂ}
    (hf : IsStarlikeMissing n f) : IsJanowskiStarlikeMissing n 1 (-1) f :=
  isStarlikeMissing_iff_isJanowskiStarlikeMissing.mp hf

/-- Every $f \in \mathcal{S}_0^{(n)}$ belongs to `Complex.IsSchlicht`. -/
theorem IsStarlikeMissing.isSchlicht {n : ℕ} {f : ℂ → ℂ} (hf : IsStarlikeMissing n f) :
    Complex.IsSchlicht f := hf.2.1.isSchlicht le_rfl

/-- Every $f \in \mathcal{S}_0^{(n)}$ has nonvanishing derivative on `Metric.ball (0 : ℂ) 1`. -/
theorem IsStarlikeMissing.deriv_ne_zero {n : ℕ} {f : ℂ → ℂ} (hf : IsStarlikeMissing n f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 := hf.2.1.deriv_ne_zero le_rfl hz

/-- For every $n \ge 1$, the identity map belongs to `IsStarlikeMissing n`. -/
theorem isStarlikeMissing_id {n : ℕ} (hn : 1 ≤ n) : IsStarlikeMissing n id := by
  refine ⟨hn, Complex.isStarlikeOfOrder_id zero_lt_one, fun k hk2 _ ↦ ?_⟩
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ (if m = 1 then (1 : ℂ) else 0) * z ^ m) (id z) := fun z _ ↦ by
    have hs : HasSum (fun m : ℕ ↦ (if m = 1 then z ^ m else 0)) (id z) := by
      simpa using hasSum_single (f := fun m : ℕ ↦ (if m = 1 then z ^ m else 0)) 1
        fun m (hm : m ≠ 1) ↦ ite_eq_right hm
    refine hs.congr_fun fun m ↦ ?_
    split_ifs
    · ring
    · ring
  rw [Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum k]
  simp [show k ≠ 1 by omega]

/-- For `1 ≤ n` and `-1 ≤ B < A ≤ 1`, the identity map belongs to
`IsJanowskiStarlikeMissing n A B`. -/
theorem isJanowskiStarlikeMissing_id {n : ℕ} (hn : 1 ≤ n) {A B : ℝ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) :
    IsJanowskiStarlikeMissing n A B id := by
  have hd_id : dslope (id : ℂ → ℂ) 0 = fun _ ↦ 1 := by
    ext z
    by_cases hz0 : z = 0
    · subst hz0
      simp [dslope_same]
    · simp [dslope_of_ne _ hz0, slope_def_field, hz0]
  have hlog_id : Complex.logDerivNormalized (id : ℂ → ℂ) = fun _ ↦ 1 := by
    ext z
    rw [Complex.logDerivNormalized_def, hd_id]
    simp
  refine ⟨Complex.isNormalizedAnalytic_id, fun z _ ↦ ?_, ?_⟩
  · rw [hd_id]
    exact one_ne_zero
  · rw [hlog_id]
    exact isJanowskiMissing_const_one hn hB hBA hA

/-- Non-vacuity witness for `IsStarlikeMissing n` (`1 ≤ n`). -/
theorem exists_isStarlikeMissing {n : ℕ} (hn : 1 ≤ n) : ∃ f : ℂ → ℂ, IsStarlikeMissing n f :=
  ⟨id, isStarlikeMissing_id hn⟩

/-- Non-tautology witness for `IsStarlikeMissing n`. -/
theorem exists_not_isStarlikeMissing (n : ℕ) : ∃ f : ℂ → ℂ, ¬ IsStarlikeMissing n f :=
  ⟨fun _ ↦ 0, fun hf ↦
    Complex.not_isNormalizedAnalytic_const 0 (Complex.isStarlikeOfOrder_zero_iff.mp hf.2.1).1⟩

end MissingCoeffClasses

/-! ### Disc distortion and logarithmic-derivative bounds (Lemma A, Lemma B, Eqs. 2.1–2.2) -/

section DistortionAndLogDerivBounds

private lemma exists_schwarz_pow_mul_of_isJanowskiMissing {n : ℕ} {A B : ℝ} {p : ℂ → ℂ}
    (hp : IsJanowskiMissing n A B p) :
    ∃ (ω φ : ℂ → ℂ), Complex.IsSchwarzMap ω ∧ DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ ≤ 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ω z = z ^ n * φ z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, p z = janowskiMoebius A B (ω z) := by
  obtain ⟨hn, hB_lo, hBA, hA_hi, hmiss, hsub⟩ := hp
  obtain ⟨ω, hω, heq⟩ := Complex.isSubordinate_iff.mp hsub
  obtain ⟨q, hq_diff, hq_eq⟩ := (isMissingCoeffsFromOne_iff_exists_pow_mul hn).mp hmiss
  have hB_abs : |B| ≤ 1 := abs_le.mpr ⟨hB_lo, hBA.le.trans hA_hi⟩
  have hAB_ne : ((A - B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hBA).ne'
  let ψ : ℂ → ℂ := fun z ↦ q z * (1 + (B : ℂ) * ω z) / ((A - B : ℝ) : ℂ)
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (hq_diff.mul ((differentiableOn_const 1).add
      ((differentiableOn_const (B : ℂ)).mul hω.differentiableOn))).div_const _
  have hω_pow : ∀ z ∈ Metric.ball (0 : ℂ) 1, ω z = z ^ n * ψ z := fun z hz ↦ by
    have h1Bw : 1 + (B : ℂ) * ω z ≠ 0 := one_add_mul_ne_zero_of_abs_le_one hB_abs (hω.mapsTo hz)
    have h1wB : 1 + ω z * (B : ℂ) ≠ 0 := by
      rw [mul_comm]
      exact h1Bw
    have hp_sub : p z - 1 = ((A - B : ℝ) : ℂ) * ω z / (1 + (B : ℂ) * ω z) := by
      rw [heq hz, Function.comp_apply, janowskiMoebius_apply]
      push_cast
      field_simp [h1Bw, h1wB]
      ring
    have hpow : z ^ n * q z = ((A - B : ℝ) : ℂ) * ω z / (1 + (B : ℂ) * ω z) := by
      rw [← hp_sub, hq_eq z hz, add_sub_cancel_left]
    dsimp [ψ]
    field_simp [h1Bw, h1wB, hAB_ne] at hpow ⊢
    linear_combination -hpow
  have hω_zero := (taylorCoeffZero_of_eqOn_pow_mul hψ_diff hω_pow).1
  obtain ⟨φ, hφ_diff, hφ_le, hφ_eq⟩ := exists_pow_mul_norm_le_one_of_mapsTo_closedBall
    hω.differentiableOn (fun z hz ↦ (mem_ball_zero_iff.mp (hω.mapsTo hz)).le) hω_zero
  exact ⟨ω, φ, hω, hφ_diff, hφ_le, hφ_eq, fun z hz ↦ heq hz⟩

private lemma janowski_sub_center_algebra {a b c w : ℂ} (h1bw : 1 + b * w ≠ 0)
    (hden : 1 - b ^ 2 * c ≠ 0) :
    (1 + a * w) / (1 + b * w) - (1 - a * b * c) / (1 - b ^ 2 * c) =
      ((a - b) / (1 - b ^ 2 * c)) * ((w + b * c) / (1 + b * w)) := by
  have h1wb : 1 + w * b ≠ 0 := by
    rw [mul_comm]
    exact h1bw
  field_simp [h1bw, h1wb, hden]
  ring

/-- Sharp disc distortion bound for $p \in P_n[A, B]$: for every $z \in B(0, 1)$ with $\|z\| = r$,
$\|p(z) - (1 - A B r^{2n}) / (1 - B^2 r^{2n})\| \le (A - B) r^n / (1 - B^2 r^{2n})$. -/
theorem norm_sub_center_le_of_isJanowskiMissing {n : ℕ} {A B : ℝ} {p : ℂ → ℂ}
    (hp : IsJanowskiMissing n A B p) {z : ℂ} {r : ℝ} (hr : r < 1) (hz : ‖z‖ = r) :
    ‖p z - (((1 - A * B * r ^ (2 * n)) / (1 - B ^ 2 * r ^ (2 * n)) : ℝ) : ℂ)‖ ≤
      (A - B) * r ^ n / (1 - B ^ 2 * r ^ (2 * n)) := by
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz]
    exact hr
  have hr0 : 0 ≤ r := hz ▸ norm_nonneg z
  obtain ⟨ω, φ, hω, _, hφ_le, hφ_eq, hp_eq⟩ := exists_schwarz_pow_mul_of_isJanowskiMissing hp
  obtain ⟨hn, hB_lo, hBA, hA_hi, _, _⟩ := hp
  let ρ : ℝ := r ^ n
  have hρ0 : 0 ≤ ρ := pow_nonneg hr0 n
  have hρ1 : ρ < 1 := pow_lt_one₀ hr0 hr (by omega)
  have hB2 : B ^ 2 ≤ 1 := by
    have hB_abs : |B| ≤ 1 := abs_le.mpr ⟨hB_lo, hBA.le.trans hA_hi⟩
    nlinarith [sq_abs B]
  have hden_pos : 0 < 1 - B ^ 2 * ρ ^ 2 := by nlinarith [mul_le_of_le_one_left (sq_nonneg ρ) hB2]
  have hpow_2n : r ^ (2 * n) = ρ ^ 2 := by
    dsimp [ρ]
    rw [← pow_mul, mul_comm]
  let w : ℂ := ω z
  have hw_le : ‖w‖ ≤ ρ := by
    dsimp [w, ρ]
    rw [hφ_eq z hz_ball, norm_mul, norm_pow, hz]
    exact mul_le_of_le_one_right hρ0 (hφ_le z hz_ball)
  have h1Bw_ne : 1 + (B : ℂ) * w ≠ 0 :=
    one_add_mul_ne_zero_of_abs_le_one (abs_le.mpr ⟨hB_lo, hBA.le.trans hA_hi⟩) (hω.mapsTo hz_ball)
  have hdiff_eq : p z - (((1 - A * B * ρ ^ 2) / (1 - B ^ 2 * ρ ^ 2) : ℝ) : ℂ) =
      (((A - B) / (1 - B ^ 2 * ρ ^ 2) : ℝ) : ℂ) *
        ((w + ((B * ρ ^ 2 : ℝ) : ℂ)) / (1 + (B : ℂ) * w)) := by
    rw [hp_eq z hz_ball, janowskiMoebius_apply]
    have hden_ne : (1 : ℂ) - (B : ℂ) ^ 2 * ((ρ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    have halg := janowski_sub_center_algebra (a := (A : ℂ)) (b := (B : ℂ))
      (c := ((ρ ^ 2 : ℝ) : ℂ)) (w := w) h1Bw_ne hden_ne
    simpa [w] using halg
  have hmoeb_le : ‖(w + ((B * ρ ^ 2 : ℝ) : ℂ)) / (1 + (B : ℂ) * w)‖ ≤ ρ := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr h1Bw_ne),
      ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hρ0 (norm_nonneg _)), mul_pow,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have hns_w : w.re * w.re + w.im * w.im ≤ ρ ^ 2 := by
      have h1 : ‖w‖ ^ 2 ≤ ρ ^ 2 := (sq_le_sq₀ (norm_nonneg w) hρ0).mpr hw_le
      rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
    simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.add_im,
      Complex.ofReal_im, add_zero, Complex.mul_re, zero_mul, sub_zero, Complex.one_re,
      Complex.mul_im, Complex.one_im, zero_add]
    nlinarith
  rw [hpow_2n, hdiff_eq, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (sub_pos.mpr hBA).le hden_pos.le)]
  calc ((A - B) / (1 - B ^ 2 * ρ ^ 2)) * ‖(w + ((B * ρ ^ 2 : ℝ) : ℂ)) / (1 + (B : ℂ) * w)‖
      ≤ ((A - B) / (1 - B ^ 2 * ρ ^ 2)) * ρ :=
        mul_le_mul_of_nonneg_left hmoeb_le (div_nonneg (sub_pos.mpr hBA).le hden_pos.le)
    _ = (A - B) * ρ / (1 - B ^ 2 * ρ ^ 2) := div_mul_eq_mul_div _ _ _

/-- Sharp disc distortion bound for $p \in P_n(\alpha)$: for every $z \in B(0, 1)$ with $\|z\| = r$,
$\|p(z) - (1 + (1 - 2\alpha) r^{2n}) / (1 - r^{2n})\| \le 2(1 - \alpha) r^n / (1 - r^{2n})$. -/
theorem norm_sub_center_le_of_isCaratheodoryMissingOrder {n : ℕ} {α : ℝ} {p : ℂ → ℂ}
    (hp : IsCaratheodoryMissingOrder n α p) {z : ℂ} {r : ℝ} (hr : r < 1) (hz : ‖z‖ = r) :
    ‖p z - (((1 + (1 - 2 * α) * r ^ (2 * n)) / (1 - r ^ (2 * n)) : ℝ) : ℂ)‖ ≤
      2 * (1 - α) * r ^ n / (1 - r ^ (2 * n)) := by
  have hj := (isCaratheodoryMissingOrder_iff_isJanowskiMissing hp.2.1 hp.2.2.1).mp hp
  have h := norm_sub_center_le_of_isJanowskiMissing hj hr hz
  have hc : ((1 - (1 - 2 * α) * (-1) * r ^ (2 * n)) / (1 - (-1) ^ 2 * r ^ (2 * n)) : ℝ) =
      (1 + (1 - 2 * α) * r ^ (2 * n)) / (1 - r ^ (2 * n)) := by ring
  have hrhs : (1 - 2 * α - -1) * r ^ n / (1 - (-1) ^ 2 * r ^ (2 * n)) =
      2 * (1 - α) * r ^ n / (1 - r ^ (2 * n)) := by ring
  rwa [hc, hrhs] at h

private lemma macgregor_algebraic_bound {n : ℕ} (hn : 1 ≤ n) {r ρ : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ((n : ℝ) * ρ + r * (1 - ρ ^ 2) / (1 - r ^ 2)) / (1 - r ^ (2 * n) * ρ ^ 2) ≤
      (n : ℝ) / (1 - r ^ (2 * n)) := by
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have h1r2n : 0 < 1 - r ^ (2 * n) := sub_pos.mpr (pow_lt_one₀ hr0 hr1 (by omega))
  have h1r2nρ : 0 < 1 - r ^ (2 * n) * ρ ^ 2 := by
    nlinarith [mul_le_of_le_one_right (pow_nonneg hr0 (2 * n)) (show ρ ^ 2 ≤ 1 by nlinarith)]
  have hsum_geom : (1 - r ^ 2) * ∑ k ∈ Finset.range n, (r ^ 2) ^ k = 1 - r ^ (2 * n) := by
    have h := geom_sum_mul_neg (r ^ 2) n
    rw [← pow_mul, mul_comm] at h
    exact h
  have hsum_le_n : ∑ k ∈ Finset.range n, (r ^ 2) ^ k ≤ (n : ℝ) := by
    calc ∑ k ∈ Finset.range n, (r ^ 2) ^ k
        ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦
          pow_le_one₀ (sq_nonneg r) (by nlinarith)
      _ = (n : ℝ) := by simp
  have hB0 : 0 ≤ (n : ℝ) * (1 - r ^ 2) - r * (1 - r ^ (2 * n)) := by
    have h1 : 1 - r ^ (2 * n) ≤ (n : ℝ) * (1 - r ^ 2) := by
      rw [← hsum_geom, mul_comm]
      exact mul_le_mul_of_nonneg_right hsum_le_n h1r2.le
    linarith [mul_le_mul_of_nonneg_right hr1.le h1r2n.le]
  have hB1_sum : 2 * r * ∑ k ∈ Finset.range n, (r ^ 2) ^ k ≤ (n : ℝ) * (1 + r ^ (2 * n)) := by
    have hrefl := Finset.sum_range_reflect (fun k ↦ r ^ (2 * k + 1)) n
    have hterm : ∀ k : ℕ, r * (r ^ 2) ^ k = r ^ (2 * k + 1) := fun k ↦ by
      rw [← pow_mul, ← pow_succ']
    have h2sum : 2 * r * ∑ k ∈ Finset.range n, (r ^ 2) ^ k =
        ∑ k ∈ Finset.range n, (r ^ (2 * k + 1) + r ^ (2 * (n - 1 - k) + 1)) := by
      have hone_sum : r * ∑ k ∈ Finset.range n, (r ^ 2) ^ k =
          ∑ k ∈ Finset.range n, r ^ (2 * k + 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ hterm k
      calc 2 * r * ∑ k ∈ Finset.range n, (r ^ 2) ^ k
          = (∑ k ∈ Finset.range n, r ^ (2 * k + 1)) + ∑ k ∈ Finset.range n, r ^ (2 * k + 1) := by
            rw [two_mul, add_mul, hone_sum]
        _ = (∑ k ∈ Finset.range n, r ^ (2 * k + 1)) +
              ∑ k ∈ Finset.range n, r ^ (2 * (n - 1 - k) + 1) := by rw [← hrefl]
        _ = ∑ k ∈ Finset.range n, (r ^ (2 * k + 1) + r ^ (2 * (n - 1 - k) + 1)) :=
            Finset.sum_add_distrib.symm
    rw [h2sum]
    calc ∑ k ∈ Finset.range n, (r ^ (2 * k + 1) + r ^ (2 * (n - 1 - k) + 1))
        ≤ ∑ _k ∈ Finset.range n, (1 + r ^ (2 * n)) := Finset.sum_le_sum fun k hk ↦ by
          have hkn : k < n := Finset.mem_range.mp hk
          have hprod : r ^ (2 * k + 1) * r ^ (2 * (n - 1 - k) + 1) = r ^ (2 * n) := by
            rw [← pow_add, show (2 * k + 1) + (2 * (n - 1 - k) + 1) = 2 * n by omega]
          nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le : r ^ (2 * k + 1) ≤ 1))
            (sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le : r ^ (2 * (n - 1 - k) + 1) ≤ 1))]
      _ = (n : ℝ) * (1 + r ^ (2 * n)) := by simp [mul_add]
  have hB1 : 0 ≤ (n : ℝ) * (1 - r ^ 2) * (1 + r ^ (2 * n)) - 2 * r * (1 - r ^ (2 * n)) := by
    have hmul := mul_le_mul_of_nonneg_left hB1_sum h1r2.le
    have hlhs : (1 - r ^ 2) * (2 * r * ∑ k ∈ Finset.range n, (r ^ 2) ^ k) =
        2 * r * (1 - r ^ (2 * n)) := by
      rw [show (1 - r ^ 2) * (2 * r * ∑ k ∈ Finset.range n, (r ^ 2) ^ k) =
        2 * r * ((1 - r ^ 2) * ∑ k ∈ Finset.range n, (r ^ 2) ^ k) by ring, hsum_geom]
    linarith
  let B : ℝ := (n : ℝ) * (1 - r ^ 2) * (1 + r ^ (2 * n) * ρ) - r * (1 + ρ) * (1 - r ^ (2 * n))
  have hB_nonneg : 0 ≤ B := by
    have hB_eq : B = (1 - ρ) * ((n : ℝ) * (1 - r ^ 2) - r * (1 - r ^ (2 * n))) +
        ρ * ((n : ℝ) * (1 - r ^ 2) * (1 + r ^ (2 * n)) - 2 * r * (1 - r ^ (2 * n))) := by
      dsimp [B]
      ring
    rw [hB_eq]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hρ1) hB0) (mul_nonneg hρ0 hB1)
  rw [div_le_div_iff₀ h1r2nρ h1r2n,
    show (n : ℝ) * ρ + r * (1 - ρ ^ 2) / (1 - r ^ 2) =
      ((n : ℝ) * ρ * (1 - r ^ 2) + r * (1 - ρ ^ 2)) / (1 - r ^ 2) by field_simp [h1r2.ne'],
    div_mul_eq_mul_div, div_le_iff₀ h1r2]
  have hdiff : (n : ℝ) * (1 - r ^ (2 * n) * ρ ^ 2) * (1 - r ^ 2) -
      ((n : ℝ) * ρ * (1 - r ^ 2) + r * (1 - ρ ^ 2)) * (1 - r ^ (2 * n)) =
      (1 - ρ) * B := by
    dsimp [B]
    ring
  linarith [mul_nonneg (sub_nonneg.mpr hρ1) hB_nonneg]

/-- MacGregor's logarithmic-derivative bound for $p \in P_n$: for every $z \in B(0, 1)$ with
$\|z\| = r$, $\|z p'(z) / p(z)\| \le 2 n r^n / (1 - r^{2n})$. -/
theorem norm_mul_deriv_div_le_of_isCaratheodoryMissing {n : ℕ} {p : ℂ → ℂ}
    (hp : IsCaratheodoryMissing n p) {z : ℂ} {r : ℝ} (hr : r < 1) (hz : ‖z‖ = r) :
    ‖z * deriv p z / p z‖ ≤ 2 * (n : ℝ) * r ^ n / (1 - r ^ (2 * n)) := by
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz]
    exact hr
  have hr0 : 0 ≤ r := hz ▸ norm_nonneg z
  have hj : IsJanowskiMissing n 1 (-1) p := isCaratheodoryMissing_iff_isJanowskiMissing.mp hp
  obtain ⟨ω, φ, hω, hφ_diff, hφ_le, hφ_eq, hp_eq⟩ := exists_schwarz_pow_mul_of_isJanowskiMissing hj
  have hn : 1 ≤ n := hj.1
  by_cases hz0 : z = 0
  · subst hz0
    have hr_zero : r = 0 := by simpa using hz.symm
    subst hr_zero
    simp [zero_pow (by omega : n ≠ 0)]
  · have hωz_lt : ‖ω z‖ < 1 := mem_ball_zero_iff.mp (hω.mapsTo hz_ball)
    have h1ω_sub : 1 - ω z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hωz_lt).ne_zero
    have h1ω_add : 1 + ω z ≠ 0 := by
      have hlt : ‖-ω z‖ < 1 := by simpa using hωz_lt
      simpa [sub_eq_add_neg] using (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
    have hω_at : HasDerivAt ω (deriv ω z) z :=
      (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz_ball)).hasDerivAt
    have hp_at : HasDerivAt p (2 * deriv ω z / (1 - ω z) ^ 2) z := by
      have hnum : HasDerivAt (fun w ↦ 1 + ω w) (deriv ω z) z :=
        ((hasDerivAt_const z (1 : ℂ)).fun_add hω_at).congr_deriv (zero_add _)
      have hden : HasDerivAt (fun w ↦ 1 - ω w) (-deriv ω z) z :=
        ((hasDerivAt_const z (1 : ℂ)).fun_sub hω_at).congr_deriv (zero_sub _)
      refine ((hnum.fun_div hden h1ω_sub).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz_ball) fun w hw ↦ by
          simpa [janowskiMoebius_apply, sub_eq_add_neg] using hp_eq w hw)).congr_deriv ?_
      field_simp [h1ω_sub]
      ring
    have hpz_eq : p z = (1 + ω z) / (1 - ω z) := by
      simpa [janowskiMoebius_apply, sub_eq_add_neg] using hp_eq z hz_ball
    have hlog_eq : z * deriv p z / p z = 2 * (z * deriv ω z) / (1 - ω z ^ 2) := by
      rw [hp_at.deriv, hpz_eq, show 1 - ω z ^ 2 = (1 - ω z) * (1 + ω z) by ring]
      field_simp [h1ω_sub, h1ω_add]
    have hφ_at : HasDerivAt φ (deriv φ z) z :=
      (hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz_ball)).hasDerivAt
    have hpow_at : HasDerivAt (fun w : ℂ ↦ w ^ n) ((n : ℂ) * z ^ (n - 1)) z := by
      simpa using hasDerivAt_pow n z
    have hω_prod : HasDerivAt ω (((n : ℂ) * z ^ (n - 1)) * φ z + z ^ n * deriv φ z) z :=
      (hpow_at.fun_mul hφ_at).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz_ball) fun w hw ↦ hφ_eq w hw)
    have hzn : z * z ^ (n - 1) = z ^ n := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
      simp [pow_succ']
    have hzω_eq : z * deriv ω z = (n : ℂ) * z ^ n * φ z + z ^ (n + 1) * deriv φ z := by
      rw [hω_prod.deriv, pow_succ']
      linear_combination (n : ℂ) * φ z * hzn
    let ρ : ℝ := ‖φ z‖
    have hρ0 : 0 ≤ ρ := norm_nonneg _
    have hρ1 : ρ ≤ 1 := hφ_le z hz_ball
    have hdφ : ‖deriv φ z‖ ≤ (1 - ρ ^ 2) / (1 - r ^ 2) := by
      simpa [ρ, hz] using norm_deriv_le_of_mapsTo_closedBall_one hφ_diff hφ_le hz_ball
    have hzω_norm : ‖z * deriv ω z‖ ≤
        r ^ n * ((n : ℝ) * ρ + r * (1 - ρ ^ 2) / (1 - r ^ 2)) := by
      rw [hzω_eq]
      calc ‖(n : ℂ) * z ^ n * φ z + z ^ (n + 1) * deriv φ z‖
          ≤ ‖(n : ℂ) * z ^ n * φ z‖ + ‖z ^ (n + 1) * deriv φ z‖ := norm_add_le _ _
        _ = (n : ℝ) * r ^ n * ρ + r ^ (n + 1) * ‖deriv φ z‖ := by
            simp only [norm_mul, Complex.norm_natCast, norm_pow, hz, ρ]
        _ ≤ (n : ℝ) * r ^ n * ρ + r ^ (n + 1) * ((1 - ρ ^ 2) / (1 - r ^ 2)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hdφ (pow_nonneg hr0 (n + 1)))
        _ = r ^ n * ((n : ℝ) * ρ + r * (1 - ρ ^ 2) / (1 - r ^ 2)) := by
            rw [pow_succ]
            ring
    have hω_norm_sq : ‖ω z‖ ^ 2 = r ^ (2 * n) * ρ ^ 2 := by
      rw [hφ_eq z hz_ball, norm_mul, norm_pow, hz, mul_pow, ← pow_mul, mul_comm n 2]
    have hden_pos : 0 < 1 - r ^ (2 * n) * ρ ^ 2 := by
      rw [← hω_norm_sq]
      nlinarith [norm_nonneg (ω z)]
    have hden_norm : 1 - r ^ (2 * n) * ρ ^ 2 ≤ ‖1 - ω z ^ 2‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (ω z ^ 2)
      rwa [norm_one, norm_pow, hω_norm_sq] at h1
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hlog_eq, norm_div, norm_mul, hnorm2]
    calc 2 * ‖z * deriv ω z‖ / ‖1 - ω z ^ 2‖
        ≤ 2 * (r ^ n * ((n : ℝ) * ρ + r * (1 - ρ ^ 2) / (1 - r ^ 2))) /
            (1 - r ^ (2 * n) * ρ ^ 2) :=
          div_le_div₀ (mul_nonneg zero_le_two (mul_nonneg (pow_nonneg hr0 n)
            (add_nonneg (mul_nonneg (Nat.cast_nonneg n) hρ0)
              (div_nonneg (mul_nonneg hr0 (by nlinarith)) (by nlinarith)))))
            (mul_le_mul_of_nonneg_left hzω_norm zero_le_two) hden_pos hden_norm
      _ = 2 * r ^ n *
            (((n : ℝ) * ρ + r * (1 - ρ ^ 2) / (1 - r ^ 2)) / (1 - r ^ (2 * n) * ρ ^ 2)) := by ring
      _ ≤ 2 * r ^ n * ((n : ℝ) / (1 - r ^ (2 * n))) :=
          mul_le_mul_of_nonneg_left (macgregor_algebraic_bound hn hr0 hr hρ0 hρ1)
            (mul_nonneg zero_le_two (pow_nonneg hr0 n))
      _ = 2 * (n : ℝ) * r ^ n / (1 - r ^ (2 * n)) := by ring

/-- Logarithmic second-derivative identity for normalized analytic functions with nonvanishing
`dslope f 0` and derivative on `Metric.ball (0 : ℂ) 1`: with $p = \mathrm{logDerivNormalized}\,f$,
one has $1 + z f''(z) / f'(z) = p(z) + z p'(z) / p(z)$ throughout `Metric.ball (0 : ℂ) 1`. -/
theorem one_add_mul_deriv_deriv_div_eq_logDerivNormalized {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f)
    (hdslope : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hderiv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z * deriv (deriv f) z / deriv f z =
      Complex.logDerivNormalized f z +
        z * deriv (Complex.logDerivNormalized f) z / Complex.logDerivNormalized f z := by
  let g : ℂ → ℂ := dslope f 0
  let p : ℂ → ℂ := Complex.logDerivNormalized f
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hf.differentiableOn_dslope
  have hf1_diff : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  have hp_eq : Set.EqOn p (fun w ↦ deriv f w / g w) (Metric.ball 0 1) := fun w hw ↦
    hf.logDerivNormalized_eq_deriv_div_dslope hw (hdslope w hw)
  have hdf_eq : deriv f z = g z + z * deriv g z := by
    have hmul : (fun u ↦ u * g u) = f := funext fun u ↦ (hf.eq_mul_dslope u).symm
    have hg_at := (hg_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hprod := ((hasDerivAt_id' z).fun_mul hg_at).deriv
    rwa [hmul, one_mul] at hprod
  have hp_at : HasDerivAt p
      ((deriv (deriv f) z * g z - deriv f z * deriv g z) / g z ^ 2) z := by
    have hdf_at := (hf1_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hg_at := (hg_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (hdf_at.fun_div hg_at (hdslope z hz)).congr_of_eventuallyEq
      (hp_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz))
  have hgz : g z ≠ 0 := hdslope z hz
  have hdfz : deriv f z ≠ 0 := hderiv z hz
  change 1 + z * deriv (deriv f) z / deriv f z = p z + z * deriv p z / p z
  rw [hp_at.deriv, hp_eq hz]
  have hrel : z * deriv g z = deriv f z - g z := by linear_combination -hdf_eq
  field_simp [hdfz, hgz]
  linear_combination deriv f z * hrel

/-- Pre-Schwarzian disc distortion bound for $f \in \mathcal{S}_0^{(n)}$: for every $z \in B(0, 1)$
with $\|z\| = r$,
$\|z f''(z) / f'(z) - 2 r^{2n} / (1 - r^{2n})\| \le 2(n + 1) r^n / (1 - r^{2n})$. -/
theorem norm_mul_deriv_deriv_div_sub_le_of_isStarlikeMissing {n : ℕ} {f : ℂ → ℂ}
    (hf : IsStarlikeMissing n f) {z : ℂ} {r : ℝ} (hr : r < 1) (hz : ‖z‖ = r) :
    ‖z * deriv (deriv f) z / deriv f z - (((2 * r ^ (2 * n)) / (1 - r ^ (2 * n)) : ℝ) : ℂ)‖ ≤
      2 * ((n : ℝ) + 1) * r ^ n / (1 - r ^ (2 * n)) := by
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz]
    exact hr
  have hr0 : 0 ≤ r := hz ▸ norm_nonneg z
  obtain ⟨hfA, hdslope, hp⟩ := isStarlikeMissing_iff_logDerivNormalized_mem.mp hf
  let p : ℂ → ℂ := Complex.logDerivNormalized f
  have hid := one_add_mul_deriv_deriv_div_eq_logDerivNormalized hfA hdslope
    (fun _ hw ↦ hf.deriv_ne_zero hw) hz_ball
  have hlemA := norm_sub_center_le_of_isCaratheodoryMissingOrder hp hr hz
  have hlemB := norm_mul_deriv_div_le_of_isCaratheodoryMissing hp hr hz
  have hn1 : 1 ≤ n := hf.1
  have hr2n : 1 - r ^ (2 * n) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hr0 hr (by omega))).ne'
  have hsplit : z * deriv (deriv f) z / deriv f z -
      (((2 * r ^ (2 * n)) / (1 - r ^ (2 * n)) : ℝ) : ℂ) =
      (p z - (((1 + (1 - 2 * (0 : ℝ)) * r ^ (2 * n)) / (1 - r ^ (2 * n)) : ℝ) : ℂ)) +
        z * deriv p z / p z := by
    have h1 : (((1 + (1 - 2 * (0 : ℝ)) * r ^ (2 * n)) / (1 - r ^ (2 * n)) : ℝ) : ℂ) - 1 =
        (((2 * r ^ (2 * n)) / (1 - r ^ (2 * n)) : ℝ) : ℂ) := by
      have hreal : (1 + (1 - 2 * (0 : ℝ)) * r ^ (2 * n)) / (1 - r ^ (2 * n)) - 1 =
          (2 * r ^ (2 * n)) / (1 - r ^ (2 * n)) := by
        field_simp [hr2n]
        ring
      exact_mod_cast hreal
    dsimp [p] at hid ⊢
    linear_combination hid + h1
  rw [hsplit]
  calc ‖(p z - (((1 + (1 - 2 * (0 : ℝ)) * r ^ (2 * n)) / (1 - r ^ (2 * n)) : ℝ) : ℂ)) +
          z * deriv p z / p z‖
      ≤ ‖p z - (((1 + (1 - 2 * (0 : ℝ)) * r ^ (2 * n)) / (1 - r ^ (2 * n)) : ℝ) : ℂ)‖ +
          ‖z * deriv p z / p z‖ := norm_add_le _ _
    _ ≤ 2 * (1 - 0) * r ^ n / (1 - r ^ (2 * n)) +
          2 * (n : ℝ) * r ^ n / (1 - r ^ (2 * n)) := add_le_add hlemA hlemB
    _ = 2 * ((n : ℝ) + 1) * r ^ n / (1 - r ^ (2 * n)) := by ring

/-- Upper bound on $\mathrm{Re}(1 + z f''(z) / f'(z))$ for $f \in \mathcal{S}_0^{(n)}$: when
$\|z\| = r < 1$,
$\mathrm{Re}(1 + z f''(z) / f'(z)) \le (1 + 2(n + 1) r^n + r^{2n}) / (1 - r^{2n})$. -/
theorem re_one_add_mul_deriv_deriv_div_le_of_isStarlikeMissing {n : ℕ} {f : ℂ → ℂ}
    (hf : IsStarlikeMissing n f) {z : ℂ} {r : ℝ} (hr : r < 1) (hz : ‖z‖ = r) :
    (1 + z * deriv (deriv f) z / deriv f z).re ≤
      (1 + 2 * ((n : ℝ) + 1) * r ^ n + r ^ (2 * n)) / (1 - r ^ (2 * n)) := by
  have hr0 : 0 ≤ r := hz ▸ norm_nonneg z
  have hn1 : 1 ≤ n := hf.1
  have hr2n : 1 - r ^ (2 * n) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hr0 hr (by omega))).ne'
  have hre := (Complex.re_le_norm _).trans
    (norm_mul_deriv_deriv_div_sub_le_of_isStarlikeMissing hf hr hz)
  rw [Complex.sub_re, Complex.ofReal_re] at hre
  rw [Complex.add_re, Complex.one_re]
  have hcomb : 1 + (2 * r ^ (2 * n)) / (1 - r ^ (2 * n)) +
      2 * ((n : ℝ) + 1) * r ^ n / (1 - r ^ (2 * n)) =
      (1 + 2 * ((n : ℝ) + 1) * r ^ n + r ^ (2 * n)) / (1 - r ^ (2 * n)) := by
    field_simp [hr2n]
    ring
  linarith

/-- Lower bound on $\mathrm{Re}(1 + z f''(z) / f'(z))$ for $f \in \mathcal{S}_0^{(n)}$: when
$\|z\| = r < 1$,
$(1 - 2(n + 1) r^n + r^{2n}) / (1 - r^{2n}) \le \mathrm{Re}(1 + z f''(z) / f'(z))$. -/
theorem re_one_add_mul_deriv_deriv_div_ge_of_isStarlikeMissing {n : ℕ} {f : ℂ → ℂ}
    (hf : IsStarlikeMissing n f) {z : ℂ} {r : ℝ} (hr : r < 1) (hz : ‖z‖ = r) :
    (1 - 2 * ((n : ℝ) + 1) * r ^ n + r ^ (2 * n)) / (1 - r ^ (2 * n)) ≤
      (1 + z * deriv (deriv f) z / deriv f z).re := by
  have hr0 : 0 ≤ r := hz ▸ norm_nonneg z
  have hn1 : 1 ≤ n := hf.1
  have hr2n : 1 - r ^ (2 * n) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hr0 hr (by omega))).ne'
  have hdisc := norm_mul_deriv_deriv_div_sub_le_of_isStarlikeMissing hf hr hz
  have hre : ((((2 * r ^ (2 * n)) / (1 - r ^ (2 * n)) : ℝ) : ℂ) -
      z * deriv (deriv f) z / deriv f z).re ≤
      2 * ((n : ℝ) + 1) * r ^ n / (1 - r ^ (2 * n)) :=
    (Complex.re_le_norm _).trans (by rwa [norm_sub_rev])
  rw [Complex.sub_re, Complex.ofReal_re] at hre
  rw [Complex.add_re, Complex.one_re]
  have hcomb : 1 + (2 * r ^ (2 * n)) / (1 - r ^ (2 * n)) -
      2 * ((n : ℝ) + 1) * r ^ n / (1 - r ^ (2 * n)) =
      (1 - 2 * ((n : ℝ) + 1) * r ^ n + r ^ (2 * n)) / (1 - r ^ (2 * n)) := by
    field_simp [hr2n]
    ring
  linarith

end DistortionAndLogDerivBounds

end Papers.arxiv_2408_15544
