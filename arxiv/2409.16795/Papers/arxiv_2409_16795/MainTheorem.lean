module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Jörg Brüdern and Simon L. Rydin Myerson, "Expander estimates for cubes",
arXiv:2409.16795v2, https://arxiv.org/abs/2409.16795v2.
Original paper copyright (c) 2024-2025 Jörg Brüdern and Simon L. Rydin Myerson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv-2409.16795/README.md.
-/

public import Papers.arxiv_2409_16795.Density
public import Papers.arxiv_2409_16795.ElementaryExpander
public import Papers.arxiv_2409_16795.Pruning
public import Papers.arxiv_2409_16795.WeylSumBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Second-Moment Endgame and Exponential Density Expansion for Cubes

This module formalizes the unconditional prime-cube second-moment bound (Lemma 8.1), the finite
distinct shifted-cube sumset lower bound $\Theta(N) \gg P^{-\varepsilon} \min\{P Z, P^3\}$
(Theorem 8.2), the main exponential density expansion bounds for sums of cubes (Theorem 1.1), and
the deduction of Vaughan's $8/9$ exponential density lower bound for sums of three positive cubes
from Section 8 and Section 1 of Jörg Brüdern and Simon L. Rydin Myerson,
*"Expander estimates for cubes"* (`arXiv:2409.16795`).

## Main declarations

- `Papers.«arxiv-2409.16795».primeCubeMoment_two_le_rpow`: Lemma 8.1 (`\label{L91}`), proving the
  prime-cube second-moment bound $M_2(N) \ll P^{1 + \varepsilon} Z + P^{\varepsilon - 1} Z^2$.
- `Papers.«arxiv-2409.16795».distinctCubeSumCount_ge`: Theorem 8.2 (`\label{thm91}`), proving the
  finite expander lower bound $\Theta(N) \gg P^{-\varepsilon} \min\{P Z, P^3\}$.
- `Papers.«arxiv-2409.16795».expDensity_powerSumset_three_ge`,
  `Papers.«arxiv-2409.16795».expDensity_powerSumset_three_eq_one`: Theorem 1.1 (`\label{exp}`),
  proving $\delta(\mathscr{B}_3(\mathscr{A})) \ge \frac{1}{3} + \frac{5}{6}\delta(\mathscr{A})$ for
  nonempty $\mathscr{A}$ with $\delta(\mathscr{A}) \le \frac{4}{5}$ and
  $\delta(\mathscr{B}_3(\mathscr{A})) = 1$ for $\delta(\mathscr{A}) \ge \frac{4}{5}$.
- `Papers.«arxiv-2409.16795».expDensity_threeCubes_ge`: Vaughan's concrete application (Section 1,
  line 273), proving $\delta(\mathscr{B}_3(\mathscr{C})) \ge 8/9$ for the set $\mathscr{C}$ of sums
  of two positive cubes.
- `Papers.«arxiv-2409.16795».not_expDensity_powerSumset_three_ge_at_empty`: witness that the
  subcritical inequality $\delta(\mathscr{B}_3(\mathscr{A})) \ge \frac{1}{3} + \frac{5}{6}
  \delta(\mathscr{A})$ requires $\mathscr{A} \ne \emptyset$.

## Source correspondence

- `expander-accepted-arxiv.tex` (`\label{L91}`, lines 1030–1061):
  `primeCubeMoment_two_le_rpow`.
- `expander-accepted-arxiv.tex` (`\label{thm91}`, lines 1063–1073):
  `distinctCubeSumCount_ge`.
- `expander-accepted-arxiv.tex` (`\label{exp}`, lines 268–273,
  1075–1081): `expDensity_powerSumset_three_ge`, `expDensity_powerSumset_three_eq_one`,
  `expDensity_threeCubes_ge`.

## Formalization notes

- Theorem 1.1 (`\label{exp}`, line 268) states $\delta_3(\mathscr{A}) \ge \frac{1}{3} + \frac{5}{6}
  \delta$ when $\delta \le 4/5$ without repeating the ambient standing assumption (line 226) that
  $\mathscr{A}$ is nonempty/infinite; at $\mathscr{A} = \emptyset$ one has $\delta(\emptyset) = 0
  \le 4/5$ while $\delta(\mathscr{B}_3(\emptyset)) = 0 < 1/3$ (see
  `not_expDensity_powerSumset_three_ge_at_empty`).
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open CircleMethod Finset Filter MeasureTheory

/-! ### Auxiliary power and logarithmic bounds -/

private lemma rpow_two_fifths_pow_five_halves {N : ℕ} (hN : 1 ≤ N) :
    ((N : ℝ) ^ (2 / 5 : ℝ)) ^ (5 / 2 : ℝ) = (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; rw [← Real.rpow_mul hN_pos.le]; norm_num

private lemma one_le_rpow_two_fifths {N : ℕ} (hN : 1 ≤ N) : (1 : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) :=
  Real.one_le_rpow (Nat.one_le_cast.mpr hN) (by norm_num)

private lemma exists_nat_le_rpow_two_fifths (B : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, B ≤ (N : ℝ) ^ (2 / 5 : ℝ) :=
  Filter.eventually_atTop.mp (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop B)

private lemma sqrt_mul_sq_eq_rpow {P : ℝ} (hP : 0 < P) :
    Real.sqrt P * P ^ 2 = P ^ (5 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast P 2, ← Real.rpow_add hP]; congr 1; norm_num

private lemma le_rpow_two_fifths_of_M0_le {N : ℕ} (hN : 1296 ^ 3 ≤ N) :
    (1296 : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
  have h1 : (1296 : ℝ) = ((1296 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast (1296 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
  exact (h1.trans_le (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
    (by norm_num))).trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN) (by norm_num))

private lemma one_le_const_mul_rpow_sub_one {ε M x : ℝ} (hx1 : 1 ≤ x) (hxM : x ≤ M) :
    (1 : ℝ) ≤ max 1 (M ^ (1 - ε)) * x ^ (ε - 1) := by
  have hx_pos : 0 < x := by linarith
  by_cases hε1 : 1 ≤ ε
  · exact (by ring : (1 : ℝ) = 1 * 1).trans_le
      (mul_le_mul (le_max_left _ _) (Real.one_le_rpow hx1 (by linarith))
        zero_le_one (by positivity))
  · calc (1 : ℝ) = x ^ (1 - ε) * x ^ (ε - 1) := by rw [← Real.rpow_add hx_pos]; norm_num
      _ ≤ max 1 (M ^ (1 - ε)) * x ^ (ε - 1) := mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow hx_pos.le hxM (by linarith)).trans (le_max_right _ _)) (by positivity)

private lemma exists_log_pow_le_rpow {k : ℕ} {ε P₁ : ℝ} (hε : 0 < ε) (hP₁ : 1 ≤ P₁) :
    ∃ C ≥ (1 : ℝ), ∀ P ≥ P₁, (Real.log (P + 2)) ^ k ≤ C * P ^ ε := by
  by_cases hk : k = 0
  · subst hk; exact ⟨1, le_rfl, fun P hP ↦ by simpa using Real.one_le_rpow (hP₁.trans hP) hε.le⟩
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    have h1 : (fun x : ℝ ↦ Real.log (x + 2)) =o[Filter.atTop] (fun x : ℝ ↦ (x + 2) ^ (ε / k)) :=
      (isLittleO_log_rpow_atTop (r := ε / k) (by positivity)).comp_tendsto
        (tendsto_atTop_add_const_right Filter.atTop 2 tendsto_id)
    have h2 : (fun x : ℝ ↦ (x + 2) ^ (ε / k)) =O[Filter.atTop] (fun x : ℝ ↦ x ^ (ε / k)) := by
      refine Asymptotics.IsBigO.of_bound (2 ^ (ε / k)) ?_
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        ← Real.mul_rpow two_pos.le (by linarith)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have ho : (fun x : ℝ ↦ (Real.log (x + 2)) ^ k) =o[Filter.atTop] (fun x : ℝ ↦ x ^ ε) := by
      refine ((h1.trans_isBigO h2).pow hk_pos).congr' (Filter.Eventually.of_forall fun _ ↦ rfl) ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [← Real.rpow_natCast (x ^ (ε / k)) k, ← Real.rpow_mul hx.le,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hk)]
    obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.mp (ho.bound zero_lt_one)
    set C : ℝ := max 1 ((Real.log (max P₁ P₀ + 2)) ^ k); refine ⟨C, le_max_left _ _, fun P hP ↦ ?_⟩
    have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one (hP₁.trans hP)
    by_cases hP_ge : P₀ ≤ P
    · have hb := hP₀ P hP_ge
      rw [Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg (by linarith)) k),
        Real.norm_of_nonneg (by positivity), one_mul] at hb
      exact hb.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    · calc (Real.log (P + 2)) ^ k ≤ (Real.log (max P₁ P₀ + 2)) ^ k := pow_le_pow_left₀
            (Real.log_nonneg (by linarith))
            (Real.log_le_log (by linarith) (by linarith [le_max_right P₁ P₀])) k
        _ ≤ C * 1 := by linarith [le_max_right (1 : ℝ) ((Real.log (max P₁ P₀ + 2)) ^ k)]
        _ ≤ C * P ^ ε := mul_le_mul_of_nonneg_left (Real.one_le_rpow (hP₁.trans hP) hε.le)
            (le_trans zero_le_one (le_max_left _ _))

/-! ### Second-moment bound, finite sumset expansion, and exponential density bounds -/

/-- Lemma 8.1 (`\label{L91}`): for every $\varepsilon > 0$ there exists $C > 0$ such that for all
$N \ge 2$ and all finite subsets $Z \subseteq [1, N]$, with $P = N^{2/5}$,
$M_2(N) \le C (P^{1 + \varepsilon} (\# Z) + P^{\varepsilon - 1} (\# Z)^2)$. -/
theorem primeCubeMoment_two_le_rpow :
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ N ≥ 2, ∀ Z : Finset ℕ, Z ⊆ Finset.Icc 1 N →
      let P : ℝ := (N : ℝ) ^ (2 / 5 : ℝ)
      primeCubeMoment Z P 2 ≤
        C * (P ^ (1 + ε) * (Z.card : ℝ) + P ^ (ε - 1) * (Z.card : ℝ) ^ 2) := by
  intro ε hε
  obtain ⟨C₁, hC₁, hbound32⟩ := norm_cubicDiffWeylSum_primorial_le (ε / 2) (by positivity)
  obtain ⟨C₂, hC₂, hprune⟩ :=
    integral_xiWeight_mul_normSq_charPolySet_le (by positivity : 0 < ε / 5)
  obtain ⟨C_log, hC_log_ge1, hlog_all⟩ :=
    exists_log_pow_le_rpow (k := 1) (by positivity : 0 < ε / 2) le_rfl
  have hC_log_pos : 0 < C_log := lt_of_lt_of_le zero_lt_one hC_log_ge1
  set C_large : ℝ := 1 + 2 * C₁ * C₂ * C_log + 2 * C₁
  obtain ⟨M₀, hM₀_eq⟩ : ∃ M₀ : ℕ, M₀ = 1296 ^ 3 := ⟨1296 ^ 3, rfl⟩
  have hM0_pos : (0 : ℝ) < (M₀ : ℝ) := by rw [hM₀_eq]; positivity
  set C_small : ℝ := 4 * (M₀ : ℝ) ^ 2 * max 1 ((M₀ : ℝ) ^ (1 - ε))
  have hCs_pos : 0 < C_small := mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hM0_pos))
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨max C_large C_small, lt_of_lt_of_le hCs_pos (le_max_right _ _), fun N hN Z hZ ↦ ?_⟩
  intro P; set zR : ℝ := (Z.card : ℝ); have hP_ge1 : 1 ≤ P := one_le_rpow_two_fifths (by omega)
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP_ge1
  by_cases hN_large : M₀ ≤ N
  · have hP1296 : 1296 ≤ P := le_rpow_two_fifths_of_M0_le (hM₀_eq ▸ hN_large)
    let F : ℝ → ℝ := fun α ↦ (cubicDiffWeylSum P (Real.sqrt P) (cubePrimorial P) α *
      (Complex.normSq (charPolySet Z α) : ℂ)).re
    have hcontZ := continuous_normSq_charPolySet Z
    have hint_xi := intervalIntegrable_xiWeight_mul_normSq hP1296 Z
    have hint_F : IntervalIntegrable F volume 0 1 := by
      refine (Complex.continuous_re.comp
        (Continuous.mul ?_ (Complex.continuous_ofReal.comp hcontZ))).intervalIntegrable 0 1
      rw [show cubicDiffWeylSum P (Real.sqrt P) (cubePrimorial P) = fun α ↦
        ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊, ∑ x ∈ (dyadicNatInterval P).filter (fun x ↦
              Nat.gcd (Nat.gcd x h) (cubePrimorial P) = 1),
            stdExp (α * (h : ℝ) * (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))
        from funext (cubicDiffWeylSum_def P (Real.sqrt P) (cubePrimorial P))]; fun_prop
    have hint_bound : (∫ α in (0 : ℝ)..1, F α) ≤ C₁ * Real.sqrt P * P * Real.log P *
          (∫ α in (0 : ℝ)..1, xiWeight P (Real.sqrt P) α * Complex.normSq (charPolySet Z α)) +
        C₁ * P ^ (1 + ε / 2) * zR := by
      refine (intervalIntegral.integral_mono_on zero_le_one hint_F
        ((hint_xi.const_mul (C₁ * Real.sqrt P * P * Real.log P)).add
          ((hcontZ.intervalIntegrable 0 1).const_mul (C₁ * P ^ (1 + ε / 2))))
        fun α hα ↦ ?_).trans_eq ?_
      · exact ((Complex.re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Complex.normSq_nonneg _)]) |>.trans
          (mul_le_mul_of_nonneg_right (hbound32 P hP_ge1 α hα) (Complex.normSq_nonneg _))).trans_eq
          (by ring)
      · rw [intervalIntegral.integral_add (hint_xi.const_mul _)
          ((hcontZ.intervalIntegrable 0 1).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_normSq_charPolySet]
    have hHP_rpow2 : Real.sqrt P * P * (Real.sqrt P * P ^ 2) ^ (ε / 5 - 1) = P ^ (ε / 2 - 1) := by
      rw [sqrt_mul_sq_eq_rpow hP_pos, Real.sqrt_eq_rpow, ← Real.rpow_mul hP_pos.le,
        show P ^ (1 / 2 : ℝ) * P * P ^ (5 / 2 * (ε / 5 - 1)) =
          (P ^ (1 / 2 : ℝ) * P ^ (5 / 2 * (ε / 5 - 1))) * P by ring,
        ← Real.rpow_add hP_pos, ← Real.rpow_add_one hP_pos.ne']; congr 1; ring
    have hHP_rpow1 : Real.sqrt P * P * (Real.sqrt P * P ^ 2) ^ (ε / 5 - 1) * P = P ^ (ε / 2) := by
      rw [hHP_rpow2, ← Real.rpow_add_one hP_pos.ne']; congr 1; ring
    have hlogP : Real.log P ≤ C_log * P ^ (ε / 2) :=
      (Real.log_le_log hP_pos (le_add_of_nonneg_right zero_le_two)).trans
        (by simpa using hlog_all P hP_ge1)
    have hlog_mul1 : Real.log P * P ^ (ε / 2) ≤ C_log * P ^ (1 + ε) :=
      ((mul_le_mul_of_nonneg_right hlogP (by positivity)).trans_eq
        (by rw [mul_assoc, ← Real.rpow_add hP_pos])).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by linarith))
          (by positivity))
    have hlog_mul2 : Real.log P * P ^ (ε / 2 - 1) ≤ C_log * P ^ (ε - 1) :=
      (mul_le_mul_of_nonneg_right hlogP (by positivity)).trans_eq
        (by rw [mul_assoc, ← Real.rpow_add hP_pos]; congr 2; ring)
    have hprune_N := hprune N (by omega) Z hZ; dsimp only at hprune_N
    have hstep := hint_bound.trans (add_le_add (mul_le_mul_of_nonneg_left hprune_N
      (mul_nonneg (mul_nonneg (mul_nonneg hC₁.le (Real.sqrt_nonneg _)) hP_pos.le)
        (Real.log_nonneg hP_ge1))) le_rfl)
    have hcomb : primeCubeMoment Z P 2 ≤ P * zR + 2 * C₁ * C₂ * (Real.log P * P ^ (ε / 2)) * zR +
        2 * C₁ * C₂ * (Real.log P * P ^ (ε / 2 - 1)) * zR ^ 2 + 2 * C₁ * P ^ (1 + ε / 2) * zR := by
      have h1 := (primeCubeMoment_two_le (by linarith : 2 ≤ P) Z).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left
          ((envelopingCubeSolCount_le_integral (by omega : 1 ≤ N) Z hZ).trans hstep) zero_le_two))
      rw [show P * zR + 2 * (C₁ * Real.sqrt P * P * Real.log P *
          (C₂ * (Real.sqrt P * P ^ 2) ^ (ε / 5 - 1) * (P * zR + zR ^ 2)) +
          C₁ * P ^ (1 + ε / 2) * zR) = P * zR + 2 * C₁ * C₂ * (Real.log P *
            (Real.sqrt P * P * (Real.sqrt P * P ^ 2) ^ (ε / 5 - 1) * P)) * zR +
          2 * C₁ * C₂ * (Real.log P *
            (Real.sqrt P * P * (Real.sqrt P * P ^ 2) ^ (ε / 5 - 1))) * zR ^ 2 +
          2 * C₁ * P ^ (1 + ε / 2) * zR by ring, hHP_rpow1, hHP_rpow2] at h1; exact h1
    have hZ_nn : 0 ≤ zR := Nat.cast_nonneg _; have h12_nn : 0 ≤ 2 * C₁ * C₂ := by positivity
    have hP_le_1e : P ≤ P ^ (1 + ε) :=
      (Real.rpow_one P).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by linarith))
    have hP_le_half : P ^ (1 + ε / 2) ≤ P ^ (1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hP_ge1 (by linarith)
    have hsum : P * zR + 2 * C₁ * C₂ * (Real.log P * P ^ (ε / 2)) * zR +
        2 * C₁ * C₂ * (Real.log P * P ^ (ε / 2 - 1)) * zR ^ 2 + 2 * C₁ * P ^ (1 + ε / 2) * zR ≤
        C_large * (P ^ (1 + ε) * zR + P ^ (ε - 1) * zR ^ 2) := by
      rw [show C_large * (P ^ (1 + ε) * zR + P ^ (ε - 1) * zR ^ 2) =
        P ^ (1 + ε) * zR + 2 * C₁ * C₂ * (C_log * P ^ (1 + ε)) * zR +
        2 * C₁ * C₂ * (C_log * P ^ (ε - 1)) * zR ^ 2 + 2 * C₁ * P ^ (1 + ε) * zR +
        (1 + 2 * C₁) * P ^ (ε - 1) * zR ^ 2 by dsimp [C_large]; ring]
      exact (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hP_le_1e hZ_nn)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_mul1 h12_nn) hZ_nn))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_mul2 h12_nn) (sq_nonneg _)))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_le_half (by positivity))
          hZ_nn)).trans (le_add_of_nonneg_right (by positivity))
    exact (hcomb.trans hsum).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hP_le_M₀ : P ≤ (M₀ : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega))
        (by norm_num)).trans ((Real.rpow_one _).trans_le (Nat.cast_le.mpr (le_of_not_ge hN_large)))
    have hM2_sq : primeCubeMoment Z P 2 ≤ (primeCubeMoment Z P 1) ^ 2 := by
      rw [primeCubeMoment_def, primeCubeMoment_def]; simp_rw [pow_one]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hM1_le : primeCubeMoment Z P 1 ≤ 2 * (M₀ : ℝ) * zR := by
      rw [primeCubeMoment_one_eq_card_mul]
      have h1 : ((Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter Nat.Prime).card ≤ ⌊2 * P⌋₊ :=
        (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr h1).trans
        ((Nat.floor_le (by positivity)).trans (by linarith))) (Nat.cast_nonneg _)
    have hP_eps_ge := one_le_const_mul_rpow_sub_one (ε := ε) hP_ge1 hP_le_M₀
    have hsq_le : primeCubeMoment Z P 2 ≤ C_small * (P ^ (ε - 1) * zR ^ 2) :=
      ((hM2_sq.trans (pow_le_pow_left₀ (primeCubeMoment_nonneg Z P 1) hM1_le 2)).trans_eq
        (by ring : (2 * (M₀ : ℝ) * zR) ^ 2 = 4 * (M₀ : ℝ) ^ 2 * 1 * zR ^ 2)).trans
        ((by gcongr : 4 * (M₀ : ℝ) ^ 2 * 1 * zR ^ 2 ≤
          4 * (M₀ : ℝ) ^ 2 * (max 1 ((M₀ : ℝ) ^ (1 - ε)) * P ^ (ε - 1)) * zR ^ 2).trans_eq
          (by dsimp [C_small]; ring))
    exact (hsq_le.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
      hCs_pos.le)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Theorem 8.2 (`\label{thm91}`): for every $\varepsilon > 0$ there exist $c > 0$ and
$N_0 \in \mathbb{N}$ such that for all $N \ge N_0$ and all finite subsets $Z \subseteq [1, N]$,
with $P = N^{2/5}$,
$c P^{-\varepsilon} \min\{P (\# Z), P^3\} \le \Theta(N)$. -/
theorem distinctCubeSumCount_ge :
    ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ Z : Finset ℕ, Z ⊆ Finset.Icc 1 N →
      c * ((N : ℝ) ^ (2 / 5 : ℝ)) ^ (-ε) *
        min ((N : ℝ) ^ (2 / 5 : ℝ) * (Z.card : ℝ)) (((N : ℝ) ^ (2 / 5 : ℝ)) ^ 3) ≤
        (distinctCubeSumCount Z ((N : ℝ) ^ (2 / 5 : ℝ)) : ℝ) := by
  intro ε hε; obtain ⟨c₁, hc₁, N₁, hM1⟩ := primeCubeMoment_one_ge
  obtain ⟨C₂, hC₂, hM2⟩ := primeCubeMoment_two_le_rpow (ε / 2) (by positivity)
  obtain ⟨C_log, hC_log_ge1, hlog_all⟩ :=
    exists_log_pow_le_rpow (k := 2) (by positivity : 0 < ε / 2) (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨N₂, hN₂⟩ := exists_nat_le_rpow_two_fifths 2
  set c : ℝ := c₁ ^ 2 / (2 * (25 / 4) * C_log * C₂)
  refine ⟨c, by positivity, max (max 2 N₁) N₂, fun N hN Z hZ ↦ ?_⟩
  have hP_ge2 := hN₂ N ((le_max_right _ _).trans hN)
  have hN2 : 2 ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN1 : N₁ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set P : ℝ := (N : ℝ) ^ (2 / 5 : ℝ); set zR : ℝ := (Z.card : ℝ)
  have hP_pos : 0 < P := by dsimp [P]; positivity
  rcases Z.eq_empty_or_nonempty with rfl | hZ_ne
  · dsimp [zR]; simp [min_eq_left (by positivity : (0 : ℝ) ≤ P ^ 3)]
  · have hZ_pos : 0 < zR := by dsimp [zR]; exact Nat.cast_pos.mpr (Finset.card_pos.mpr hZ_ne)
    set I := Finset.Icc 1 (⌊2 * P⌋₊ ^ 3 + Z.sup id)
    set S := I.filter (fun n ↦ 1 ≤ primeCubeRepCount Z P n)
    have hM1_eq_S : primeCubeMoment Z P 1 = ∑ n ∈ S, (primeCubeRepCount Z P n : ℝ) := by
      rw [primeCubeMoment_def]; simp_rw [pow_one]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_; split_ifs with h1
      · rfl
      · have h0 : primeCubeRepCount Z P n = 0 := by omega
        simp [h0]
    have hCS : (primeCubeMoment Z P 1) ^ 2 ≤ (S.card : ℝ) * primeCubeMoment Z P 2 := by
      rw [hM1_eq_S, primeCubeMoment_def]; have h1 := Finset.sum_mul_sq_le_sq_mul_sq S
        (fun _ ↦ (1 : ℝ)) (fun n ↦ (primeCubeRepCount Z P n : ℝ))
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity)
          (Nat.cast_nonneg _))
    have hS_le_Theta : (S.card : ℝ) ≤ (distinctCubeSumCount Z P : ℝ) := by
      exact_mod_cast Finset.card_le_card fun n hn ↦ by
        simp only [S, primeCubeRepCount_def] at hn
        rcases Finset.card_pos.mp (Finset.mem_filter.mp hn).2 with ⟨p, hp⟩
        rcases Finset.mem_filter.mp hp with ⟨hpI, _, z, hz, rfl⟩
        exact Finset.mem_image.mpr ⟨(p, z), Finset.mem_product.mpr ⟨hpI, hz⟩, rfl⟩
    have hlog_sq : (Real.log (N : ℝ)) ^ 2 ≤ (25 / 4 : ℝ) * C_log * P ^ (ε / 2) := by
      have hlogN_eq : Real.log (N : ℝ) = (5 / 2 : ℝ) * Real.log P := by
        dsimp [P]; rw [Real.log_rpow hN_pos]; ring
      have hlp : (Real.log P) ^ 2 ≤ C_log * P ^ (ε / 2) :=
        (pow_le_pow_left₀ (Real.log_nonneg (by linarith))
          (Real.log_le_log hP_pos (by linarith)) 2).trans (hlog_all P hP_ge2)
      exact ((by rw [hlogN_eq]; ring : (Real.log (N : ℝ)) ^ 2 =
        (25 / 4 : ℝ) * (Real.log P) ^ 2).trans_le
        (mul_le_mul_of_nonneg_left hlp (by norm_num))).trans_eq (by ring)
    have hM2_bound : primeCubeMoment Z P 2 ≤ 2 * C₂ * P ^ (ε / 2 - 1) * zR * max (P ^ 2) zR := by
      have hP_split : P ^ (1 + ε / 2) = P ^ (ε / 2 - 1) * P ^ 2 := by
        rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP_pos]; congr 1; ring
      have hmax2 : P ^ 2 + zR ≤ 2 * max (P ^ 2) zR := by
        linarith [le_max_left (P ^ 2) zR, le_max_right (P ^ 2) zR]
      have hzR_eq : (Z.card : ℝ) = zR := rfl; have hP_eq : (N : ℝ) ^ (2 / 5 : ℝ) = P := rfl
      have h1 : primeCubeMoment Z P 2 ≤ C₂ * P ^ (ε / 2 - 1) * zR * (P ^ 2 + zR) :=
        (hM2 N hN2 Z hZ).trans_eq (by rw [hP_split, hzR_eq, hP_eq]; ring)
      exact (h1.trans (mul_le_mul_of_nonneg_left hmax2 (by positivity))).trans_eq (by ring)
    have hM1_sq_ge : c₁ ^ 2 * (P ^ 2 * zR ^ 2) / ((25 / 4 : ℝ) * C_log * P ^ (ε / 2)) ≤
        (primeCubeMoment Z P 1) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) (hM1 N hN1 Z) 2
      rw [show (c₁ * (P * zR / Real.log (N : ℝ))) ^ 2 =
        c₁ ^ 2 * (P ^ 2 * zR ^ 2) / (Real.log (N : ℝ)) ^ 2 by ring] at h1
      exact (div_le_div_of_nonneg_left (by positivity)
        (sq_pos_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N)))) hlog_sq).trans h1
    have hmax_pos : 0 < max (P ^ 2) zR := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hmin_eq : P ^ 3 / max (P ^ 2) zR * zR = min (P * zR) (P ^ 3) := by
      have := hP_pos.le; rcases le_total zR (P ^ 2) with hle | hge
      · rw [max_eq_left hle, min_eq_left (by nlinarith)]; field_simp [hP_pos.ne']
      · rw [max_eq_right hge, min_eq_right (by nlinarith)]; field_simp [hZ_pos.ne']
    have hP_exp : P ^ (-ε) = (P ^ (ε / 2) * P ^ (ε / 2 - 1))⁻¹ * P⁻¹ := by
      rw [← Real.rpow_add hP_pos, ← Real.rpow_neg hP_pos.le, ← Real.rpow_neg_one P,
        ← Real.rpow_add hP_pos]; congr 1; ring
    have hdiv_le : c₁ ^ 2 * (P ^ 2 * zR ^ 2) / ((25 / 4 : ℝ) * C_log * P ^ (ε / 2)) /
        (2 * C₂ * P ^ (ε / 2 - 1) * zR * max (P ^ 2) zR) ≤ (distinctCubeSumCount Z P : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; exact hM1_sq_ge.trans (hCS.trans
        (mul_le_mul hS_le_Theta hM2_bound (primeCubeMoment_nonneg Z P 2) (Nat.cast_nonneg _)))
    refine (by dsimp [c]; rw [hP_exp, ← hmin_eq]; field_simp [hP_pos.ne', hZ_pos.ne', hC₂.ne',
      hmax_pos.ne', (lt_of_lt_of_le zero_lt_one hC_log_ge1).ne'] :
      c * P ^ (-ε) * min (P * zR) (P ^ 3) =
        c₁ ^ 2 * (P ^ 2 * zR ^ 2) / ((25 / 4 : ℝ) * C_log * P ^ (ε / 2)) /
          (2 * C₂ * P ^ (ε / 2 - 1) * zR * max (P ^ 2) zR)).trans_le hdiv_le

private lemma min_one_third_add_five_sixth_le_expDensity_powerSumset_three
    {A : Set ℕ} (hA : A.Nonempty) :
    min (1 : ℝ) (1 / 3 + 5 / 6 * expDensity A) ≤ expDensity (powerSumset 3 A) := by
  obtain ⟨a₀, ha₀⟩ := hA; have h_one_third : (1 / 3 : ℝ) ≤ expDensity (powerSumset 3 A) := by
    refine le_expDensity_of_frequently (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) ?_
    refine (Filter.eventually_ge_atTop (64 * (a₀ + 1))).frequently.mono fun M hM ↦ ?_
    classical
    set X : ℕ := ⌊((M : ℝ) / 2) ^ (1 / 3 : ℝ)⌋₊
    have hsub : (Finset.Icc 1 X).image (fun x ↦ x ^ 3 + a₀) ⊆
        (Finset.Icc 1 M).filter (fun n ↦ n ∈ powerSumset 3 A) := by
      intro n hn; rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩; rw [Finset.mem_Icc] at hx
      have hx3_le : (x : ℝ) ^ 3 ≤ (M : ℝ) / 2 := (pow_le_pow_left₀ (Nat.cast_nonneg _)
        ((Nat.cast_le.mpr hx.2).trans (Nat.floor_le (by positivity))) 3).trans_eq
        (by rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num)
      have hx3_nat : x ^ 3 ≤ M / 2 := (Nat.le_div_iff_mul_le two_pos).mpr
        (by exact_mod_cast (by push_cast; linarith : ((x ^ 3 : ℕ) : ℝ) * 2 ≤ M))
      simp only [Finset.mem_filter, Finset.mem_Icc, mem_powerSumset_iff]
      exact ⟨⟨by have := Nat.one_le_pow 3 x hx.1; omega, by omega⟩, ⟨x, hx.1, a₀, ha₀, rfl⟩⟩
    have hcount_ge : (X : ℝ) ≤ (countUpTo (powerSumset 3 A) M : ℝ) := by
      rw [countUpTo_eq_card_filter]
      have hinj : Function.Injective (fun x : ℕ ↦ x ^ 3 + a₀) := fun _ _ h ↦
        (Nat.pow_left_inj (by omega : 3 ≠ 0)).mp (Nat.add_right_cancel h)
      exact (by rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc, Nat.add_sub_cancel] :
        (X : ℝ) = (((Finset.Icc 1 X).image (fun x ↦ x ^ 3 + a₀)).card : ℝ)).trans_le
        (by exact_mod_cast Finset.card_le_card hsub)
    have hX_lb : (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 3 : ℝ) ≤ (X : ℝ) := by
      have hlt : ((M : ℝ) / 2) ^ (1 / 3 : ℝ) - 1 ≤ (X : ℝ) := by
        linarith [Nat.lt_floor_add_one (((M : ℝ) / 2) ^ (1 / 3 : ℝ))]
      have h2_13 : (3 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 3 : ℝ) :=
        (by rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]; norm_num :
            (3 / 4 : ℝ) = (((3 / 4 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ))).trans_le
          (Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num))
      have hM13_ge4 : (4 : ℝ) ≤ (M : ℝ) ^ (1 / 3 : ℝ) :=
        (by rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast _ 3,
          ← Real.rpow_mul (by norm_num)]; norm_num : (4 : ℝ) = ((64 : ℝ)) ^ (1 / 3 : ℝ)).trans_le
          (Real.rpow_le_rpow (by norm_num) (Nat.cast_le.mpr (show 64 ≤ M by omega)) (by norm_num))
      have hprod :
          ((M : ℝ) / 2) ^ (1 / 3 : ℝ) = (1 / 2 : ℝ) ^ (1 / 3 : ℝ) * (M : ℝ) ^ (1 / 3 : ℝ) := by
        rw [div_eq_mul_inv, ← one_div, Real.mul_rpow (by positivity) (by positivity), mul_comm]
      have h34 := mul_le_mul_of_nonneg_right h2_13 (by positivity : 0 ≤ (M : ℝ) ^ (1 / 3 : ℝ))
      rw [hprod] at hlt; linarith
    exact hX_lb.trans hcount_ge
  rcases eq_or_lt_of_le (expDensity_nonneg A) with hδ0 | hδ_pos
  · rw [← hδ0, mul_zero, add_zero, min_eq_right (by norm_num)]; exact h_one_third
  · refine le_of_forall_pos_le_add fun η hη ↦ ?_
    set δ' : ℝ := max (expDensity A / 2) (expDensity A - η / 2)
    have hδ'_pos : 0 < δ' := lt_of_lt_of_le (half_pos hδ_pos) (le_max_left _ _)
    have hδ'_lt : δ' < expDensity A := max_lt (half_lt_self hδ_pos) (by linarith)
    set ε : ℝ := 3 * (η / 2)
    obtain ⟨c, hc, N₀, hTheta⟩ := distinctCubeSumCount_ge ε (by positivity)
    have hfreq_A := frequently_countUpTo_ge_rpow_of_lt hδ'_pos hδ'_lt
    set t : ℝ := min (1 : ℝ) (1 / 3 + 5 / 6 * δ') - η / 2
    have ht_le_exp : t ≤ expDensity (powerSumset 3 A) := by
      by_cases ht_nn : 0 ≤ t
      · refine le_expDensity_of_frequently ht_nn (by positivity : 0 < c * (1 / 9 : ℝ) ^ t) ?_
        rw [Filter.frequently_atTop]; intro M₀; obtain ⟨N, hN_ge, hN_count⟩ :=
          (Filter.frequently_atTop.mp hfreq_A) (max (max 2 N₀) (M₀ + 1))
        have hN2 : 2 ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN_ge)
        have hN_N₀ : N₀ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN_ge)
        have hN_M₀ : M₀ + 1 ≤ N := (le_max_right _ _).trans hN_ge
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        set P : ℝ := (N : ℝ) ^ (2 / 5 : ℝ); have hP_ge1 : 1 ≤ P := one_le_rpow_two_fifths (by omega)
        have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP_ge1
        have hN_eq : (N : ℝ) = P ^ (5 / 2 : ℝ) := (rpow_two_fifths_pow_five_halves (by omega)).symm
        have hN_le_P3 : (N : ℝ) ≤ P ^ 3 :=
          hN_eq.trans_le ((Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)).trans_eq
            (Real.rpow_natCast P 3))
        set M : ℕ := ⌊9 * P ^ 3⌋₊; have hM_ge : M₀ ≤ M := by
          have hN_le_M : N ≤ M := (Nat.le_floor_iff (by positivity)).mpr (by linarith); omega
        refine ⟨M, hM_ge, ?_⟩
        classical
        set Z : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ A); set zR : ℝ := (Z.card : ℝ)
        have hZ_sub : Z ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
        have hZ_card : zR = (countUpTo A N : ℝ) := by dsimp [zR]; rw [countUpTo_eq_card_filter]
        have hTheta_le_B : distinctCubeSumCount Z P ≤ countUpTo (powerSumset 3 A) M := by
          rw [distinctCubeSumCount_def, countUpTo_eq_card_filter]
          refine Finset.card_le_card fun y hy ↦ ?_
          rcases Finset.mem_image.mp hy with ⟨⟨x, z⟩, hxz, rfl⟩
          rw [Finset.mem_product, Finset.mem_Ioc] at hxz
          have hz_mem := Finset.mem_filter.mp hxz.2; have hz_icc := Finset.mem_Icc.mp hz_mem.1
          have hx1 : 1 ≤ x := by
            have : 1 ≤ ⌊P⌋₊ := (Nat.le_floor_iff hP_pos.le).mpr (by exact_mod_cast hP_ge1); omega
          have hx3_le : (x : ℝ) ^ 3 ≤ 8 * P ^ 3 := (pow_le_pow_left₀ (Nat.cast_nonneg _)
              ((Nat.cast_le.mpr hxz.1.2).trans (Nat.floor_le (by positivity))) 3).trans_eq (by ring)
          have hy_le_M : x ^ 3 + z ≤ M := by
            rw [Nat.le_floor_iff (by positivity)]; push_cast
            have hz_le_N : (z : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hz_icc.2; linarith
          simp only [Finset.mem_filter, Finset.mem_Icc, mem_powerSumset_iff]
          exact ⟨⟨by omega, hy_le_M⟩, ⟨x, hx1, z, hz_mem.2, rfl⟩⟩
        have hmin_ge : P ^ (3 * min (1 : ℝ) (1 / 3 + 5 / 6 * δ')) ≤ min (P * zR) (P ^ 3) := by
          refine le_min ?_ ?_
          · calc P ^ (3 * min (1 : ℝ) (1 / 3 + 5 / 6 * δ')) ≤ P ^ (3 * (1 / 3 + 5 / 6 * δ')) :=
                  Real.rpow_le_rpow_of_exponent_le hP_ge1
                    (by linarith [min_le_right (1 : ℝ) (1 / 3 + 5 / 6 * δ')])
              _ = P * (P ^ (5 / 2 : ℝ)) ^ δ' := by
                  rw [show 3 * (1 / 3 + 5 / 6 * δ') = 5 / 2 * δ' + 1 by ring,
                    Real.rpow_add_one hP_pos.ne', Real.rpow_mul hP_pos.le]; ring
              _ ≤ P * zR := by
                  rw [← hN_eq, hZ_card]; exact mul_le_mul_of_nonneg_left hN_count hP_pos.le
          · exact (Real.rpow_le_rpow_of_exponent_le hP_ge1
              (by linarith [min_le_left (1 : ℝ) (1 / 3 + 5 / 6 * δ')])).trans_eq
              (Real.rpow_natCast P 3)
        have hM_rpow : (1 / 9 : ℝ) ^ t * (M : ℝ) ^ t ≤ P ^ (3 * t) := by
          have hM_le : (1 / 9 : ℝ) * (M : ℝ) ≤ P ^ 3 := by
            linarith [Nat.floor_le (by positivity : 0 ≤ 9 * P ^ 3)]
          exact ((Real.mul_rpow (by positivity) (Nat.cast_nonneg _)).symm.trans_le
            (Real.rpow_le_rpow (by positivity) hM_le ht_nn)).trans_eq
            (by rw [← Real.rpow_natCast P 3, ← Real.rpow_mul hP_pos.le]; congr 1)
        have hP_3t : P ^ (3 * t) = P ^ (-ε) * P ^ (3 * min (1 : ℝ) (1 / 3 + 5 / 6 * δ')) := by
          rw [← Real.rpow_add hP_pos]; congr 1; dsimp [t, ε]; ring
        have h1 : c * (1 / 9 : ℝ) ^ t * (M : ℝ) ^ t ≤ c * P ^ (-ε) * min (P * zR) (P ^ 3) :=
          (by ring : c * (1 / 9 : ℝ) ^ t * (M : ℝ) ^ t =
            c * ((1 / 9 : ℝ) ^ t * (M : ℝ) ^ t)).trans_le
            ((mul_le_mul_of_nonneg_left (hM_rpow.trans
              (hP_3t ▸ mul_le_mul_of_nonneg_left hmin_ge (by positivity))) hc.le).trans_eq
              (by ring))
        exact h1.trans ((hTheta N hN_N₀ Z hZ_sub).trans (by exact_mod_cast hTheta_le_B))
      · linarith [expDensity_nonneg (powerSumset 3 A)]
    have hmin_diff : min (1 : ℝ) (1 / 3 + 5 / 6 * expDensity A) ≤ t + η := by
      have hδ_diff : expDensity A - δ' ≤ η / 2 := by
        linarith [le_max_right (expDensity A / 2) (expDensity A - η / 2)]
      dsimp [t]; rcases le_total 1 (1 / 3 + 5 / 6 * δ') with h1 | h1
      · rw [min_eq_left h1]; linarith [min_le_left (1 : ℝ) (1 / 3 + 5 / 6 * expDensity A)]
      · rw [min_eq_right h1]; linarith [min_le_right (1 : ℝ) (1 / 3 + 5 / 6 * expDensity A)]
    linarith

/-- Theorem 1.1 (`\label{exp}`), subcritical regime: for every nonempty set $A \subseteq \mathbb{N}$
with $\delta(A) \le 4/5$,
$\frac{1}{3} + \frac{5}{6}\delta(A) \le \delta(\mathscr{B}_3(A))$. -/
theorem expDensity_powerSumset_three_ge
    {A : Set ℕ} (hA : A.Nonempty) (hδ : expDensity A ≤ 4 / 5) :
    1 / 3 + 5 / 6 * expDensity A ≤ expDensity (powerSumset 3 A) := by
  have h := min_one_third_add_five_sixth_le_expDensity_powerSumset_three hA
  rwa [min_eq_right (by linarith)] at h

/-- Theorem 1.1 (`\label{exp}`), supercritical regime: for every set $A \subseteq \mathbb{N}$ with
$4/5 \le \delta(A)$, $\delta(\mathscr{B}_3(A)) = 1$. -/
theorem expDensity_powerSumset_three_eq_one
    {A : Set ℕ} (hδ : 4 / 5 ≤ expDensity A) : expDensity (powerSumset 3 A) = 1 := by
  have hA : A.Nonempty := by
    by_contra hnot; rw [Set.not_nonempty_iff_eq_empty] at hnot; subst hnot
    rw [expDensity_empty] at hδ; linarith
  have h := min_one_third_add_five_sixth_le_expDensity_powerSumset_three hA
  rw [min_eq_left (by linarith)] at h; exact le_antisymm (expDensity_le_one _) h

/-- Vaughan's concrete application (Section 1, line 273): for the set $\mathscr{C}$ (`twoCubesSet`)
of sums of two positive cubes, the set $\mathscr{B}_3(\mathscr{C})$ of sums of three positive cubes
has exponential density at least $8/9$. -/
theorem expDensity_threeCubes_ge :
    8 / 9 ≤ expDensity (powerSumset 3 twoCubesSet) := by
  have hne : twoCubesSet.Nonempty :=
    ⟨2, mem_twoCubesSet_iff.mpr ⟨1, le_rfl, 1, le_rfl, by norm_num⟩⟩
  have h := expDensity_powerSumset_three_ge hne (by rw [expDensity_twoCubesSet]; norm_num)
  rw [expDensity_twoCubesSet] at h
  linarith

/-- Witness that the subcritical inequality in Theorem 1.1 (`\label{exp}`, line 268) requires
$A \ne \emptyset$: at $A = \emptyset$, $\delta(\emptyset) = 0 \le 4/5$ whereas
$\delta(\mathscr{B}_3(\emptyset)) = 0 < 1/3$. -/
theorem not_expDensity_powerSumset_three_ge_at_empty :
    expDensity (∅ : Set ℕ) ≤ 4 / 5 ∧
      ¬ (1 / 3 + 5 / 6 * expDensity (∅ : Set ℕ) ≤ expDensity (powerSumset 3 (∅ : Set ℕ))) := by
  have hemp : powerSumset 3 (∅ : Set ℕ) = ∅ := by
    ext n; simp [mem_powerSumset_iff]
  rw [hemp, expDensity_empty]
  exact ⟨by norm_num, by norm_num⟩

end Papers.arxiv_2409_16795
