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

public import Papers.arxiv_2409_16795.WeylReduction
public import Papers.arxiv_2409_16795.MinorArcsEndgame
public import Papers.arxiv_2409_16795.QuadraticWeyl

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Minor-Arc Weyl Reduction and Minor-Arc Exponential Sum Bound

This module formalizes the minor-arc reduction lemma (Lemma 6.3) and completes the minor-arc
upper bound $\|F_w(\alpha)\| \ll P^{1 + \varepsilon}$ (Theorem 1.2) from Sections 6 and 7 of
Jörg Brüdern and Simon L. Rydin Myerson, *"Expander estimates for cubes"* (`arXiv:2409.16795`).

## Main declarations

- `Papers.«arxiv-2409.16795».norm_cubicDiffWeylSum_minorArcs_reduction`: minor-arc reduction
  bounding $\|F_w(\alpha)\|$ by $P^{1 + 2\eta} + \sqrt{P} P^{1 + \varepsilon}
  (\mathfrak{f}_w^\dagger + \mathfrak{f}_w^\ddagger)$ for $P$-smooth parameters $w$ (`\label{L73}`).
- `Papers.«arxiv-2409.16795».norm_cubicDiffWeylSum_minorArcs_le`: uniform minor-arc bound
  $\|F_w(\alpha)\| \ll P^{1 + \varepsilon}$ for $\alpha \in \mathfrak{m}$ at $H = \sqrt{P}$
  (`\label{thm31}`).

## Source correspondence

- `expander-accepted-arxiv.tex` (`\eqref{74}`–`\eqref{714b}`,
  `\label{L73}`, lines 819–910): `norm_cubicDiffWeylSum_minorArcs_reduction`.
- `expander-accepted-arxiv.tex` (`\label{thm31}`, lines 975–979):
  `norm_cubicDiffWeylSum_minorArcs_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2409_16795

open CircleMethod Finset
open scoped ArithmeticFunction.Moebius

/-! ### Differenced cubic sum and oscillatory integral identities -/

private lemma cubicDiffRawSum_eq_sum_quadWeylSum (Y α X : ℝ) :
    cubicDiffRawSum X Y α =
      ∑ h ∈ Finset.Icc 1 ⌊Y⌋₊,
        stdExp (α * (h : ℝ) ^ 3) *
          (quadWeylSum (3 * α * (h : ℝ) ^ 2) (3 * α * (h : ℝ)) (2 * X) -
           quadWeylSum (3 * α * (h : ℝ) ^ 2) (3 * α * (h : ℝ)) X) := by
  rw [cubicDiffRawSum_def]; refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [quadWeylSum_def, quadWeylSum_def, dyadicNatInterval_def]
  have hfl_le : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := by
    by_cases hX : 0 ≤ X
    · exact Nat.floor_mono (by linarith)
    · rw [Nat.floor_eq_zero.mpr (by linarith : X < 1)]
      exact Nat.zero_le _
  have hunion : Finset.Icc 1 ⌊2 * X⌋₊ = Finset.Icc 1 ⌊X⌋₊ ∪ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 ⌊X⌋₊) (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊) :=
    Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ by
      rw [Finset.mem_Icc] at hx1; rw [Finset.mem_Ioc] at hx2; omega
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← stdExp_add]; congr 1; ring

private lemma dyadicQuadOscIntegral_eq_sub_quadOscIntegral (β₁ β₂ X : ℝ) :
    dyadicQuadOscIntegral β₁ β₂ X = quadOscIntegral β₁ β₂ (2 * X) - quadOscIntegral β₁ β₂ X := by
  rw [dyadicQuadOscIntegral_def, quadOscIntegral_def, quadOscIntegral_def]
  have hcont : Continuous (fun u : ℝ ↦ stdExp (β₁ * u + β₂ * u ^ 2)) := by fun_prop
  exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 X : IntervalIntegrable _ MeasureTheory.volume 0 X)
    (hcont.intervalIntegrable X (2 * X) : IntervalIntegrable _ MeasureTheory.volume X (2 * X)))

private lemma norm_dyadic_quad_diff_sub_approx_le {X α : ℝ} (hX : 0 ≤ X) {d r h : ℕ}
    (hr : 1 ≤ r) {b : ℤ}
    (hγ : |3 * (h : ℝ) ^ 2 * (α * (d : ℝ) ^ 3 - (b : ℝ) / r)| ≤ 1 / (2 * (r : ℝ))) :
    ‖stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
        (quadWeylSum (3 * (α * (d : ℝ) ^ 3) * (h : ℝ) ^ 2)
          (3 * (α * (d : ℝ) ^ 3) * (h : ℝ)) (2 * X) -
         quadWeylSum (3 * (α * (d : ℝ) ^ 3) * (h : ℝ) ^ 2)
          (3 * (α * (d : ℝ) ^ 3) * (h : ℝ)) X) -
      stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
        ((r : ℂ)⁻¹ * quadGaussSum r (3 * b * (h : ℤ) ^ 2) (3 * b * (h : ℤ)) *
          dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (α * (d : ℝ) ^ 3 - (b : ℝ) / r))
            (3 * (h : ℝ) * (α * (d : ℝ) ^ 3 - (b : ℝ) / r)) X)‖ ≤
      2 * C_quadWeyl * (Nat.gcd (3 * b * (h : ℤ)).natAbs r : ℝ) ^ (1 / 2 : ℝ) *
        ((r : ℝ) + 4 * (r : ℝ) * X ^ 2 *
          |3 * (h : ℝ) * (α * (d : ℝ) ^ 3 - (b : ℝ) / r)|) ^ (1 / 2 : ℝ) *
        (Real.log (r : ℝ) + 1) := by
  let α₁ : ℝ := 3 * (α * (d : ℝ) ^ 3) * (h : ℝ) ^ 2
  let α₂ : ℝ := 3 * (α * (d : ℝ) ^ 3) * (h : ℝ)
  let a₁ : ℤ := 3 * b * (h : ℤ) ^ 2
  let a₂ : ℤ := 3 * b * (h : ℤ)
  have hβ₁_eq : α₁ - (a₁ : ℝ) / r = 3 * (h : ℝ) ^ 2 * (α * (d : ℝ) ^ 3 - (b : ℝ) / r) := by
    dsimp [α₁, a₁]; push_cast; ring
  have hβ₂_eq : α₂ - (a₂ : ℝ) / r = 3 * (h : ℝ) * (α * (d : ℝ) ^ 3 - (b : ℝ) / r) := by
    dsimp [α₂, a₂]; push_cast; ring
  have hβ₁_le : |α₁ - (a₁ : ℝ) / r| ≤ 1 / (2 * (r : ℝ)) := by rwa [hβ₁_eq]
  have h1 := norm_quadWeylSum_sub_approx_le (α₁ := α₁) (α₂ := α₂) (a₁ := a₁) (a₂ := a₂)
    (by positivity : 0 ≤ 2 * X) hr hβ₁_le
  have h2 := norm_quadWeylSum_sub_approx_le (α₁ := α₁) (α₂ := α₂) (a₁ := a₁) (a₂ := a₂)
    hX hr hβ₁_le
  have hrew :
      stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
          (quadWeylSum α₁ α₂ (2 * X) - quadWeylSum α₁ α₂ X) -
        stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
          ((r : ℂ)⁻¹ * quadGaussSum r a₁ a₂ *
            dyadicQuadOscIntegral (α₁ - (a₁ : ℝ) / r) (α₂ - (a₂ : ℝ) / r) X) =
        stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
          ((quadWeylSum α₁ α₂ (2 * X) -
              (r : ℂ)⁻¹ * quadGaussSum r a₁ a₂ *
                quadOscIntegral (α₁ - (a₁ : ℝ) / r) (α₂ - (a₂ : ℝ) / r) (2 * X)) -
           (quadWeylSum α₁ α₂ X -
              (r : ℂ)⁻¹ * quadGaussSum r a₁ a₂ *
                quadOscIntegral (α₁ - (a₁ : ℝ) / r) (α₂ - (a₂ : ℝ) / r) X)) := by
    rw [dyadicQuadOscIntegral_eq_sub_quadOscIntegral]; ring
  rw [← hβ₁_eq, ← hβ₂_eq]
  change ‖stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
      (quadWeylSum α₁ α₂ (2 * X) - quadWeylSum α₁ α₂ X) -
    stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
      ((r : ℂ)⁻¹ * quadGaussSum r a₁ a₂ *
        dyadicQuadOscIntegral (α₁ - (a₁ : ℝ) / r) (α₂ - (a₂ : ℝ) / r) X)‖ ≤ _
  rw [hrew, norm_mul, norm_stdExp, one_mul]
  have hC := C_quadWeyl_pos
  have hlog : 0 ≤ Real.log (r : ℝ) + 1 := by
    linarith [Real.log_nonneg (Nat.one_le_cast.mpr hr)]
  have hrad_le : ((r : ℝ) + (r : ℝ) * X ^ 2 * |α₂ - (a₂ : ℝ) / r|) ^ (1 / 2 : ℝ) ≤
      ((r : ℝ) + 4 * (r : ℝ) * X ^ 2 * |α₂ - (a₂ : ℝ) / r|) ^ (1 / 2 : ℝ) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    nlinarith [show 0 ≤ (r : ℝ) * X ^ 2 * |α₂ - (a₂ : ℝ) / r| by positivity]
  have h2X_eq : (r : ℝ) + (r : ℝ) * (2 * X) ^ 2 * |α₂ - (a₂ : ℝ) / r| =
      (r : ℝ) + 4 * (r : ℝ) * X ^ 2 * |α₂ - (a₂ : ℝ) / r| := by ring
  have h2' :
      ‖quadWeylSum α₁ α₂ X -
          (r : ℂ)⁻¹ * quadGaussSum r a₁ a₂ *
            quadOscIntegral (α₁ - (a₁ : ℝ) / r) (α₂ - (a₂ : ℝ) / r) X‖ ≤
        C_quadWeyl * (Nat.gcd a₂.natAbs r : ℝ) ^ (1 / 2 : ℝ) *
          ((r : ℝ) + 4 * (r : ℝ) * X ^ 2 * |α₂ - (a₂ : ℝ) / r|) ^ (1 / 2 : ℝ) *
          (Real.log (r : ℝ) + 1) :=
    h2.trans (by gcongr)
  have hsum :
      ‖(quadWeylSum α₁ α₂ (2 * X) -
          (r : ℂ)⁻¹ * quadGaussSum r a₁ a₂ *
            quadOscIntegral (α₁ - (a₁ : ℝ) / r) (α₂ - (a₂ : ℝ) / r) (2 * X)) -
        (quadWeylSum α₁ α₂ X -
          (r : ℂ)⁻¹ * quadGaussSum r a₁ a₂ *
            quadOscIntegral (α₁ - (a₁ : ℝ) / r) (α₂ - (a₂ : ℝ) / r) X)‖ ≤
      C_quadWeyl * (Nat.gcd a₂.natAbs r : ℝ) ^ (1 / 2 : ℝ) *
        ((r : ℝ) + 4 * (r : ℝ) * X ^ 2 * |α₂ - (a₂ : ℝ) / r|) ^ (1 / 2 : ℝ) *
        (Real.log (r : ℝ) + 1) +
      C_quadWeyl * (Nat.gcd a₂.natAbs r : ℝ) ^ (1 / 2 : ℝ) *
        ((r : ℝ) + 4 * (r : ℝ) * X ^ 2 * |α₂ - (a₂ : ℝ) / r|) ^ (1 / 2 : ℝ) *
        (Real.log (r : ℝ) + 1) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ h2')
    rwa [← h2X_eq]
  refine hsum.trans_eq ?_
  dsimp [a₂]; rw [hβ₂_eq]; ring

private lemma norm_cubicDiffWeylSum_le_trivial {P H : ℝ} (hP : 0 ≤ P) (hH : 0 ≤ H) (w : ℕ)
    (α : ℝ) : ‖cubicDiffWeylSum P H w α‖ ≤ 2 * H * P := by
  rw [cubicDiffWeylSum_def]
  have hinner : ∀ h ∈ Finset.Icc 1 ⌊H⌋₊,
      ‖∑ x ∈ (dyadicNatInterval P).filter (fun x ↦ Nat.gcd (Nat.gcd x h) w = 1),
          stdExp (α * (h : ℝ) * (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))‖ ≤
        2 * P := fun h _ ↦ (norm_sum_le _ _).trans (by
      simp only [norm_stdExp, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans
        (by rw [dyadicNatInterval_def, Nat.card_Ioc]; omega))).trans
        (Nat.floor_le (by positivity)))
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum hinner)).trans
    ((by simp [Nat.card_Icc] : ∑ _h ∈ Finset.Icc 1 ⌊H⌋₊, (2 * P) = (⌊H⌋₊ : ℝ) * (2 * P)).trans_le
      ((mul_le_mul_of_nonneg_right (Nat.floor_le hH) (by positivity)).trans_eq (by ring)))

/-! ### Minor-arc global approximation, divisor splitting, and Weyl threshold -/

private lemma exists_minorArc_global_approx {P α : ℝ} (hP : 1 ≤ P)
    (hα : α ∈ cubeMinorArcs P (Real.sqrt P)) :
    ∃ (q : ℕ), 1 ≤ q ∧ P < (q : ℝ) ∧ (q : ℝ) ≤ 6 * Real.sqrt P * P := by
  have hPp : 0 < P := zero_lt_one.trans_le hP
  have hH1 : 1 ≤ Real.sqrt P := Real.one_le_sqrt.mpr hP
  set N : ℕ := ⌊6 * Real.sqrt P * P⌋₊
  have hN_pos : 0 < N := Nat.floor_pos.mpr (by nlinarith)
  obtain ⟨rat, hrat_approx, hrat_den⟩ := Real.exists_rat_abs_sub_le_and_den_le α hN_pos
  set q : ℕ := rat.den; set aZ : ℤ := rat.num
  have hq1 : 1 ≤ q := rat.pos; have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hq_le : (q : ℝ) ≤ 6 * Real.sqrt P * P :=
    (Nat.cast_le.mpr hrat_den).trans (Nat.floor_le (by positivity))
  have hmul : |(q : ℝ) * α - (aZ : ℝ)| = (q : ℝ) * |α - (rat : ℝ)| := by
    rw [Rat.cast_def, show (q : ℝ) * α - (aZ : ℝ) =
        (q : ℝ) * (α - (aZ : ℝ) / (q : ℝ)) by field_simp [hqp.ne'], abs_mul, abs_of_pos hqp]
  have happrox1 : |(q : ℝ) * α - (aZ : ℝ)| ≤ 1 / (6 * Real.sqrt P * P) := by
    have hmul_le := mul_le_mul_of_nonneg_left hrat_approx hqp.le
    rw [← hmul] at hmul_le
    have h1 : |(q : ℝ) * α - (aZ : ℝ)| ≤ 1 / ((N : ℝ) + 1) :=
      hmul_le.trans_eq (by field_simp [hqp.ne'])
    exact h1.trans (one_div_le_one_div_of_le (by positivity) (Nat.lt_floor_add_one _).le)
  have happrox_lt1 : |(q : ℝ) * α - (aZ : ℝ)| < 1 :=
    happrox1.trans_lt (by rw [div_lt_one (by positivity)]; nlinarith)
  have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 := ((Set.mem_sdiff _).mp hα).1
  have ha0 : 0 ≤ aZ := by
    have ha_gt : (-1 : ℝ) < (aZ : ℝ) := by
      linarith [le_abs_self ((q : ℝ) * α - (aZ : ℝ)), mul_nonneg hqp.le hα_Icc.1]
    exact Int.lt_iff_add_one_le.mp (Int.cast_lt.mp (by simpa using ha_gt : ((-1 : ℤ) : ℝ) < _))
  have haq : aZ ≤ (q : ℤ) := by
    have h1 : (aZ : ℝ) - (q : ℝ) * α ≤ |(q : ℝ) * α - (aZ : ℝ)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have ha_lt : (aZ : ℝ) < ((q : ℤ) : ℝ) + 1 := by
      push_cast; linarith [mul_le_mul_of_nonneg_left hα_Icc.2 hqp.le]
    have ha_ltZ : aZ < (q : ℤ) + 1 := Int.cast_lt.mp (by simpa using ha_lt)
    omega
  refine ⟨q, hq1, ?_, hq_le⟩
  by_contra! hq_le_P
  set a : ℕ := aZ.toNat
  have ha_cast : (a : ℤ) = aZ := Int.toNat_of_nonneg ha0
  have ha_mem : a ∈ (Finset.Icc 0 q).filter (Nat.Coprime · q) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.zero_le a, Int.ofNat_le.mp (by rw [ha_cast]; exact haq)⟩, ?_⟩
    have hnatAbs : aZ.natAbs = a := by simpa using (congrArg Int.natAbs ha_cast).symm
    rw [← hnatAbs]; exact rat.reduced
  rw [cubeMinorArcs_def, Set.mem_sdiff, cubeMajorArcs_def] at hα
  refine hα.2 (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hq1, Nat.le_floor hq_le_P⟩)
    (Set.mem_biUnion ha_mem ?_))
  rw [mem_cubeMajorArc_iff]
  exact ⟨hα_Icc, by rwa [show (a : ℝ) = (aZ : ℝ) by exact_mod_cast ha_cast]⟩

private lemma coprimePart_pos_of_pos {d : ℕ} (hd : 1 ≤ d) (q : ℕ) : 1 ≤ coprimePart d q := by
  by_contra! h0; have hprod := coprimePart_mul_gcd d q
  rw [show coprimePart d q = 0 by omega, zero_mul] at hprod; omega

private lemma coprimePart_le_self (d q : ℕ) : coprimePart d q ≤ d := Nat.div_le_self d (Nat.gcd d q)

private lemma cubicDiffWeylSum_eq_sum_squarefree_le_sqrt {P : ℝ} (hP : 0 ≤ P) {w : ℕ}
    (hw : 1 ≤ w) (α : ℝ) :
    cubicDiffWeylSum P (Real.sqrt P) w α =
      ∑ d ∈ w.divisors.filter (fun d : ℕ ↦ Squarefree d ∧ (d : ℝ) ≤ Real.sqrt P),
        (μ d : ℂ) * cubicDiffRawSum (P / d) (Real.sqrt P / d) (α * (d : ℝ) ^ 3) := by
  rw [cubicDiffWeylSum_eq_sum_divisors hP (Real.sqrt_nonneg P) hw α]
  have hsplit := (Finset.sum_filter_add_sum_filter_not w.divisors
    (fun d : ℕ ↦ Squarefree d ∧ (d : ℝ) ≤ Real.sqrt P)
    (fun d : ℕ ↦ (μ d : ℂ) * cubicDiffRawSum (P / d) (Real.sqrt P / d) (α * (d : ℝ) ^ 3))).symm
  have hzero :
      (∑ d ∈ w.divisors.filter (fun d : ℕ ↦ ¬ (Squarefree d ∧ (d : ℝ) ≤ Real.sqrt P)),
        (μ d : ℂ) * cubicDiffRawSum (P / d) (Real.sqrt P / d) (α * (d : ℝ) ^ 3)) = 0 := by
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [Finset.mem_filter] at hd
    by_cases hsq : Squarefree d
    · have hgt : Real.sqrt P < (d : ℝ) := by by_contra! hle; exact hd.2 ⟨hsq, hle⟩
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd.1
      have hdiv_lt1 : Real.sqrt P / (d : ℝ) < 1 :=
        (div_lt_one (Nat.cast_pos.mpr hd_pos)).mpr hgt
      have hfl0 : ⌊Real.sqrt P / (d : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr hdiv_lt1
      rw [cubicDiffRawSum_def, hfl0, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
        Finset.sum_empty, mul_zero]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, zero_mul]
  rw [hsplit, hzero, add_zero]

private lemma log_add_one_le_mul_rpow {P δ : ℝ} (hP : 1 ≤ P) (hδ : 0 < δ) :
    Real.log P + 1 ≤ (1 + 2 / δ) * P ^ (δ / 2) := by
  have hPp : 0 < P := zero_lt_one.trans_le hP
  have h1 : Real.log P ≤ (2 / δ) * P ^ (δ / 2) := by
    have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hPp (δ / 2))
    rw [Real.log_rpow hPp] at hle
    calc Real.log P = (2 / δ) * ((δ / 2) * Real.log P) := by field_simp [hδ.ne']
      _ ≤ (2 / δ) * P ^ (δ / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hP_ge1 : 1 ≤ P ^ (δ / 2) := Real.one_le_rpow hP (by positivity)
  linarith [show (1 + 2 / δ) * P ^ (δ / 2) = P ^ (δ / 2) + (2 / δ) * P ^ (δ / 2) by ring]

private lemma sum_divisors_inv_coprimePart_le_rpow {P : ℝ} (hP : 1 ≤ P) {w q : ℕ} (hw : 1 ≤ w)
    (hq : 1 ≤ q) (hq_le : (q : ℝ) ≤ 6 * Real.sqrt P * P) {δ : ℝ} (hδ : 0 < δ) :
    ∑ d ∈ w.divisors.filter (fun d : ℕ ↦ Squarefree d ∧ (d : ℝ) ≤ Real.sqrt P),
        ((coprimePart d q : ℝ))⁻¹ ≤
      Nat.divisorRpowBoundConst δ * (6 : ℝ) ^ δ * (1 + 2 / δ) * P ^ (2 * δ) := by
  have hPp : 0 < P := zero_lt_one.trans_le hP
  have hdiv_pos := Nat.divisorRpowBoundConst_pos hδ
  have hbase := sum_divisors_inv_coprimePart_le hw hq hP hδ
  have hrew :
      (∑ d ∈ w.divisors.filter (fun d : ℕ ↦ Squarefree d ∧ (d : ℝ) ≤ Real.sqrt P),
          (Nat.gcd d q : ℝ) / (d : ℝ)) =
        ∑ d ∈ w.divisors.filter (fun d : ℕ ↦ Squarefree d ∧ (d : ℝ) ≤ Real.sqrt P),
          ((coprimePart d q : ℝ))⁻¹ := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
    have hg_pos : 0 < Nat.gcd d q := Nat.gcd_pos_of_pos_left q hd_pos
    have hm_pos : 0 < coprimePart d q := coprimePart_pos_of_pos hd_pos q
    have hd_cast : (d : ℝ) = (coprimePart d q : ℝ) * (Nat.gcd d q : ℝ) := by
      exact_mod_cast (coprimePart_mul_gcd d q).symm
    rw [hd_cast]
    have hg_ne : (Nat.gcd d q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hg_pos).ne'
    have hm_ne : (coprimePart d q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm_pos).ne'
    field_simp [hg_ne, hm_ne]
  rw [hrew] at hbase
  have hq_rpow : (q : ℝ) ^ δ ≤ (6 : ℝ) ^ δ * P ^ (3 / 2 * δ) := by
    have h6P : 6 * Real.sqrt P * P = 6 * P ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add_one hPp.ne']
      congr 2; norm_num
    calc (q : ℝ) ^ δ ≤ (6 * P ^ (3 / 2 : ℝ)) ^ δ :=
          Real.rpow_le_rpow (Nat.cast_nonneg q) (hq_le.trans_eq h6P) hδ.le
      _ = (6 : ℝ) ^ δ * (P ^ (3 / 2 : ℝ)) ^ δ := Real.mul_rpow (by norm_num) (by positivity)
      _ = (6 : ℝ) ^ δ * P ^ (3 / 2 * δ) := by rw [← Real.rpow_mul hPp.le]
  have hlogP := log_add_one_le_mul_rpow hP hδ
  have hlp_nn : 0 ≤ Real.log P + 1 := add_nonneg (Real.log_nonneg hP) zero_le_one
  have hP_exp : P ^ (3 / 2 * δ) * P ^ (δ / 2) = P ^ (2 * δ) := by
    rw [← Real.rpow_add hPp]; congr 1; ring
  calc ∑ d ∈ w.divisors.filter (fun d : ℕ ↦ Squarefree d ∧ (d : ℝ) ≤ Real.sqrt P),
          ((coprimePart d q : ℝ))⁻¹
      ≤ Nat.divisorRpowBoundConst δ * (q : ℝ) ^ δ * (Real.log P + 1) := hbase
    _ ≤ Nat.divisorRpowBoundConst δ * ((6 : ℝ) ^ δ * P ^ (3 / 2 * δ)) *
          ((1 + 2 / δ) * P ^ (δ / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hq_rpow hdiv_pos.le) hlogP hlp_nn (by positivity)
    _ = Nat.divisorRpowBoundConst δ * (6 : ℝ) ^ δ * (1 + 2 / δ) *
          (P ^ (3 / 2 * δ) * P ^ (δ / 2)) := by ring
    _ = Nat.divisorRpowBoundConst δ * (6 : ℝ) ^ δ * (1 + 2 / δ) * P ^ (2 * δ) := by rw [hP_exp]

private lemma rpow_le_P_of_weyl {P η ε₀ C_w : ℝ} {q d r : ℕ} (hP : 1 ≤ P) (hd1 : 1 ≤ d)
    (hP_eta_eps : (2 * C_w) ^ 2 * P ^ (8 * ε₀ - η) ≤ 1) (hη : 0 < η)
    (hr_weyl : (r : ℝ) ≤ (2 * C_w) ^ 2 * P ^ (1 - 2 * η + 8 * ε₀) * (d : ℝ) ^ (-4 : ℝ) *
      (coprimePart d q : ℝ) ^ 2) :
    (r : ℝ) ≤ P := by
  have hPp : 0 < P := zero_lt_one.trans_le hP
  have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hdR1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd1
  have hP_exp : P ^ (1 - 2 * η + 8 * ε₀) = P * P ^ (8 * ε₀ - 2 * η) := by
    calc P ^ (1 - 2 * η + 8 * ε₀) = P ^ (1 + (8 * ε₀ - 2 * η)) := by congr 1; ring
      _ = P * P ^ (8 * ε₀ - 2 * η) := by rw [Real.rpow_add hPp, Real.rpow_one]
  have h2 : (2 * C_w) ^ 2 * P ^ (8 * ε₀ - 2 * η) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP (by linarith))
      (by positivity)).trans hP_eta_eps
  have hd_pow : (d : ℝ) ^ (-4 : ℝ) * (coprimePart d q : ℝ) ^ 2 ≤ 1 := by
    have hdq_le_d : (coprimePart d q : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (coprimePart_le_self d q)
    calc (d : ℝ) ^ (-4 : ℝ) * (coprimePart d q : ℝ) ^ 2 ≤ (d : ℝ) ^ (-4 : ℝ) * (d : ℝ) ^ 2 := by
          gcongr
      _ = (d : ℝ) ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_add hdp]; congr 1; norm_num
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hdR1 (by norm_num)
  calc (r : ℝ) ≤ (2 * C_w) ^ 2 * P ^ (1 - 2 * η + 8 * ε₀) * (d : ℝ) ^ (-4 : ℝ) *
        (coprimePart d q : ℝ) ^ 2 := hr_weyl
    _ = ((2 * C_w) ^ 2 * P ^ (8 * ε₀ - 2 * η)) * P *
          ((d : ℝ) ^ (-4 : ℝ) * (coprimePart d q : ℝ) ^ 2) := by rw [hP_exp]; ring
    _ ≤ 1 * P * 1 := by gcongr
    _ = P := by ring

private lemma weyl_reduction_of_large_G {P η ε₀ C_w : ℝ} {q d r : ℕ}
    (hP : 1 ≤ P) (_hη : 0 < η) (hη_le : η ≤ 1) (hε₀ : 0 < ε₀) (hε₀_eta : ε₀ ≤ η / 16)
    (hC_w : 0 < C_w) (hd1 : 1 ≤ d) (hd_sqrt : (d : ℝ) ≤ Real.sqrt P) (hr1 : 1 ≤ r)
    (hr_le_R1 : (r : ℝ) ≤ P ^ (3 / 2 + η) * (Nat.gcd d q : ℝ) / (coprimePart d q : ℝ))
    (hP_thresh : 4 * C_w * P ^ (-η / 4) ≤ 1)
    (hG_gt : P ^ (1 + η) / (coprimePart d q : ℝ) <
      C_w * ((P / d) * (Real.sqrt P / d) * (r : ℝ) ^ (-(1 / 2 : ℝ)) +
        (P / d) ^ (1 / 2 : ℝ) * (Real.sqrt P / d) +
        (Real.sqrt P / d) ^ (1 / 2 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ)) *
        ((r : ℝ) * (P / d)) ^ ε₀) :
    (r : ℝ) ≤ (2 * C_w) ^ 2 * P ^ (1 - 2 * η + 8 * ε₀) * (d : ℝ) ^ (-4 : ℝ) *
      (coprimePart d q : ℝ) ^ 2 := by
  have hPp : 0 < P := zero_lt_one.trans_le hP
  have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hdR1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd1
  have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hdq1 : 1 ≤ coprimePart d q := coprimePart_pos_of_pos hd1 q
  have hdqp : (0 : ℝ) < coprimePart d q := Nat.cast_pos.mpr hdq1
  have hg1 : 1 ≤ Nat.gcd d q := Nat.gcd_pos_of_pos_left q hd1
  have hgp : (0 : ℝ) < Nat.gcd d q := Nat.cast_pos.mpr hg1
  have hdq_mul_g : (coprimePart d q : ℝ) * (Nat.gcd d q : ℝ) = (d : ℝ) := by
    exact_mod_cast coprimePart_mul_gcd d q
  have hR1_le_P2 :
      P ^ (3 / 2 + η) * (Nat.gcd d q : ℝ) / (coprimePart d q : ℝ) ≤ P ^ (2 + η) := by
    have hg_le_d : (Nat.gcd d q : ℝ) ≤ (d : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd hd1 (Nat.gcd_dvd_left d q))
    have hd_le_P12 : (d : ℝ) ≤ P ^ (1 / 2 : ℝ) := hd_sqrt.trans_eq (Real.sqrt_eq_rpow P)
    have hdq_ge1 : (1 : ℝ) ≤ (coprimePart d q : ℝ) := Nat.one_le_cast.mpr hdq1
    calc P ^ (3 / 2 + η) * (Nat.gcd d q : ℝ) / (coprimePart d q : ℝ)
        ≤ P ^ (3 / 2 + η) * P ^ (1 / 2 : ℝ) / 1 := by gcongr; exact hg_le_d.trans hd_le_P12
      _ = P ^ (2 + η) := by rw [div_one, ← Real.rpow_add hPp]; congr 1; ring
  have hrP_le : ((r : ℝ) * (P / d)) ^ ε₀ ≤ P ^ (4 * ε₀) := by
    have hr_le_P2η : (r : ℝ) ≤ P ^ (2 + η) := hr_le_R1.trans hR1_le_P2
    have hPdiv_le : P / (d : ℝ) ≤ P := div_le_self hPp.le hdR1
    have hprod_le : (r : ℝ) * (P / (d : ℝ)) ≤ P ^ 4 := by
      calc (r : ℝ) * (P / (d : ℝ)) ≤ P ^ (2 + η) * P :=
            mul_le_mul hr_le_P2η hPdiv_le (by positivity) (by positivity)
        _ = P ^ (3 + η) := by rw [← Real.rpow_add_one hPp.ne']; congr 1; ring
        _ ≤ P ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP (by linarith)
        _ = P ^ 4 := Real.rpow_natCast P 4
    calc ((r : ℝ) * (P / d)) ^ ε₀ ≤ (P ^ 4) ^ ε₀ :=
          Real.rpow_le_rpow (by positivity) hprod_le hε₀.le
      _ = P ^ (4 * ε₀) := by rw [← Real.rpow_natCast P 4, ← Real.rpow_mul hPp.le]; norm_num
  have hd_inv_le : (d : ℝ)⁻¹ ≤ (coprimePart d q : ℝ)⁻¹ :=
    inv_anti₀ hdqp (Nat.cast_le.mpr (coprimePart_le_self d q))
  have hterm2 :
      C_w * ((P / d) ^ (1 / 2 : ℝ) * (Real.sqrt P / d)) * ((r : ℝ) * (P / d)) ^ ε₀ ≤
        (1 / 4 : ℝ) * (P ^ (1 + η) / (coprimePart d q : ℝ)) := by
    have hpow2 : (P / d) ^ (1 / 2 : ℝ) * (Real.sqrt P / d) = P * (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.div_rpow hPp.le hdp.le, Real.sqrt_eq_rpow, div_mul_div_comm,
        ← Real.rpow_add hPp, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one,
        div_eq_mul_inv, show (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) ^ (3 / 2 : ℝ) by
          rw [← Real.rpow_add_one hdp.ne']; congr 1; norm_num,
        ← Real.rpow_neg hdp.le]
    have hd_split : (d : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (d : ℝ)⁻¹ :=
      (Real.rpow_le_rpow_of_exponent_le hdR1 (by norm_num)).trans_eq (Real.rpow_neg_one d)
    have hP_exp : P * P ^ (4 * ε₀) ≤ P ^ (1 + η) * P ^ (-η / 4) := by
      rw [← Real.rpow_one_add' hPp.le (by positivity), ← Real.rpow_add hPp]
      exact Real.rpow_le_rpow_of_exponent_le hP (by linarith)
    calc C_w * ((P / d) ^ (1 / 2 : ℝ) * (Real.sqrt P / d)) * ((r : ℝ) * (P / d)) ^ ε₀
        ≤ C_w * (P * (coprimePart d q : ℝ)⁻¹) * P ^ (4 * ε₀) := by
          rw [hpow2]; gcongr; exact hd_split.trans hd_inv_le
      _ = C_w * (P * P ^ (4 * ε₀)) * (coprimePart d q : ℝ)⁻¹ := by ring
      _ ≤ C_w * (P ^ (1 + η) * P ^ (-η / 4)) * (coprimePart d q : ℝ)⁻¹ := by gcongr
      _ = (C_w * P ^ (-η / 4)) * (P ^ (1 + η) / (coprimePart d q : ℝ)) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ (1 / 4 : ℝ) * (P ^ (1 + η) / (coprimePart d q : ℝ)) := by gcongr; linarith
  have hterm3 :
      C_w * ((Real.sqrt P / d) ^ (1 / 2 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ)) *
          ((r : ℝ) * (P / d)) ^ ε₀ ≤
        (1 / 4 : ℝ) * (P ^ (1 + η) / (coprimePart d q : ℝ)) := by
    have hR1_half : (r : ℝ) ^ (1 / 2 : ℝ) ≤
        P ^ (3 / 4 + η / 2) * (Nat.gcd d q : ℝ) ^ (1 / 2 : ℝ) *
          (coprimePart d q : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have h1 : (r : ℝ) ^ (1 / 2 : ℝ) ≤
          (P ^ (3 / 2 + η) * (Nat.gcd d q : ℝ) / (coprimePart d q : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hrp.le hr_le_R1 (by norm_num)
      refine h1.trans_eq ?_
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hPp.le,
        Real.inv_rpow (Nat.cast_nonneg _), ← Real.rpow_neg (Nat.cast_nonneg _)]
      congr 2; ring_nf
    have hsqrt_div : (Real.sqrt P / d) ^ (1 / 2 : ℝ) =
        P ^ (1 / 4 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.div_rpow (Real.sqrt_nonneg P) hdp.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hPp.le,
        div_eq_mul_inv, ← Real.rpow_neg hdp.le]
      congr 2; norm_num
    have hd_inv_dq : (d : ℝ) ^ (-(1 / 2 : ℝ)) * (Nat.gcd d q : ℝ) ^ (1 / 2 : ℝ) *
        (coprimePart d q : ℝ) ^ (-(1 / 2 : ℝ)) = (coprimePart d q : ℝ)⁻¹ := by
      have hd_half : (d : ℝ) ^ (-(1 / 2 : ℝ)) =
          (coprimePart d q : ℝ) ^ (-(1 / 2 : ℝ)) * (Nat.gcd d q : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← hdq_mul_g, Real.mul_rpow hdqp.le hgp.le]
      have hg_cancel :
          (Nat.gcd d q : ℝ) ^ (-(1 / 2 : ℝ)) * (Nat.gcd d q : ℝ) ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hgp]; norm_num
      have hdq_sq : (coprimePart d q : ℝ) ^ (-(1 / 2 : ℝ)) *
          (coprimePart d q : ℝ) ^ (-(1 / 2 : ℝ)) = (coprimePart d q : ℝ)⁻¹ := by
        rw [← Real.rpow_add hdqp]; norm_num [Real.rpow_neg_one]
      rw [hd_half]
      calc (coprimePart d q : ℝ) ^ (-(1 / 2 : ℝ)) * (Nat.gcd d q : ℝ) ^ (-(1 / 2 : ℝ)) *
            (Nat.gcd d q : ℝ) ^ (1 / 2 : ℝ) * (coprimePart d q : ℝ) ^ (-(1 / 2 : ℝ))
          = ((coprimePart d q : ℝ) ^ (-(1 / 2 : ℝ)) * (coprimePart d q : ℝ) ^ (-(1 / 2 : ℝ))) *
              ((Nat.gcd d q : ℝ) ^ (-(1 / 2 : ℝ)) * (Nat.gcd d q : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ = (coprimePart d q : ℝ)⁻¹ := by rw [hdq_sq, hg_cancel, mul_one]
    have hP_exp : P ^ (1 / 4 : ℝ) * P ^ (3 / 4 + η / 2) * P ^ (4 * ε₀) ≤
        P ^ (1 + η) * P ^ (-η / 4) := by
      rw [← Real.rpow_add hPp, ← Real.rpow_add hPp, ← Real.rpow_add hPp]
      refine Real.rpow_le_rpow_of_exponent_le hP ?_
      linarith
    calc C_w * ((Real.sqrt P / d) ^ (1 / 2 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ)) *
          ((r : ℝ) * (P / d)) ^ ε₀
        ≤ C_w * ((P ^ (1 / 4 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ))) *
            (P ^ (3 / 4 + η / 2) * (Nat.gcd d q : ℝ) ^ (1 / 2 : ℝ) *
              (coprimePart d q : ℝ) ^ (-(1 / 2 : ℝ)))) * P ^ (4 * ε₀) := by
          rw [hsqrt_div]; gcongr
      _ = C_w * (P ^ (1 / 4 : ℝ) * P ^ (3 / 4 + η / 2) * P ^ (4 * ε₀)) *
            ((d : ℝ) ^ (-(1 / 2 : ℝ)) * (Nat.gcd d q : ℝ) ^ (1 / 2 : ℝ) *
              (coprimePart d q : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ C_w * (P ^ (1 + η) * P ^ (-η / 4)) * (coprimePart d q : ℝ)⁻¹ := by
          rw [hd_inv_dq]; gcongr
      _ = (C_w * P ^ (-η / 4)) * (P ^ (1 + η) / (coprimePart d q : ℝ)) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ (1 / 4 : ℝ) * (P ^ (1 + η) / (coprimePart d q : ℝ)) := by gcongr; linarith
  have hterm1 : (1 / 2 : ℝ) * (P ^ (1 + η) / (coprimePart d q : ℝ)) ≤
      C_w * ((P / d) * (Real.sqrt P / d) * (r : ℝ) ^ (-(1 / 2 : ℝ))) * P ^ (4 * ε₀) := by
    have hsplit :
        C_w * ((P / d) * (Real.sqrt P / d) * (r : ℝ) ^ (-(1 / 2 : ℝ)) +
          (P / d) ^ (1 / 2 : ℝ) * (Real.sqrt P / d) +
          (Real.sqrt P / d) ^ (1 / 2 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ)) *
          ((r : ℝ) * (P / d)) ^ ε₀ =
        C_w * ((P / d) * (Real.sqrt P / d) * (r : ℝ) ^ (-(1 / 2 : ℝ))) *
            ((r : ℝ) * (P / d)) ^ ε₀ +
          C_w * ((P / d) ^ (1 / 2 : ℝ) * (Real.sqrt P / d)) * ((r : ℝ) * (P / d)) ^ ε₀ +
          C_w * ((Real.sqrt P / d) ^ (1 / 2 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ)) *
            ((r : ℝ) * (P / d)) ^ ε₀ := by ring
    have h1a : C_w * ((P / d) * (Real.sqrt P / d) * (r : ℝ) ^ (-(1 / 2 : ℝ))) *
          ((r : ℝ) * (P / d)) ^ ε₀ ≤
        C_w * ((P / d) * (Real.sqrt P / d) * (r : ℝ) ^ (-(1 / 2 : ℝ))) * P ^ (4 * ε₀) := by
      gcongr
    linarith
  have hmain_step : P ^ (1 + η) / (coprimePart d q : ℝ) ≤
      (2 * C_w) * P ^ (3 / 2 + 4 * ε₀) * (d : ℝ) ^ (-2 : ℝ) * (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hP32 : (P / d) * (Real.sqrt P / d) = P ^ (3 / 2 : ℝ) * (d : ℝ) ^ (-2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, div_mul_div_comm, ← Real.rpow_one_add' hPp.le (by norm_num),
        show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, ← sq, ← Real.rpow_natCast (d : ℝ) 2,
        div_eq_mul_inv, ← Real.rpow_neg hdp.le]
      congr 2
    have hP_comb : P ^ (3 / 2 : ℝ) * P ^ (4 * ε₀) = P ^ (3 / 2 + 4 * ε₀) := by
      rw [← Real.rpow_add hPp]
    have h2 : P ^ (1 + η) / (coprimePart d q : ℝ) ≤
        2 * (C_w * ((P / d) * (Real.sqrt P / d) * (r : ℝ) ^ (-(1 / 2 : ℝ))) *
          P ^ (4 * ε₀)) := by linarith
    refine h2.trans_eq ?_
    rw [hP32, ← hP_comb]; ring
  have hr_half : (r : ℝ) ^ (1 / 2 : ℝ) ≤
      (2 * C_w) * P ^ (1 / 2 - η + 4 * ε₀) * (d : ℝ) ^ (-2 : ℝ) * (coprimePart d q : ℝ) := by
    have hmul : (r : ℝ) ^ (1 / 2 : ℝ) * (P ^ (1 + η) / (coprimePart d q : ℝ)) ≤
        (2 * C_w) * P ^ (3 / 2 + 4 * ε₀) * (d : ℝ) ^ (-2 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hmain_step (by positivity : 0 ≤ (r : ℝ) ^ (1 / 2 : ℝ))
      have hrc : (r : ℝ) ^ (1 / 2 : ℝ) * (r : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hrp]; norm_num
      refine h1.trans_eq ?_
      calc (r : ℝ) ^ (1 / 2 : ℝ) *
            ((2 * C_w) * P ^ (3 / 2 + 4 * ε₀) * (d : ℝ) ^ (-2 : ℝ) * (r : ℝ) ^ (-(1 / 2 : ℝ)))
          = (2 * C_w) * P ^ (3 / 2 + 4 * ε₀) * (d : ℝ) ^ (-2 : ℝ) *
              ((r : ℝ) ^ (1 / 2 : ℝ) * (r : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        _ = (2 * C_w) * P ^ (3 / 2 + 4 * ε₀) * (d : ℝ) ^ (-2 : ℝ) := by rw [hrc, mul_one]
    have hmul2 := mul_le_mul_of_nonneg_right hmul
      (by positivity : 0 ≤ (coprimePart d q : ℝ) * P ^ (-(1 + η)))
    have hcancel : (P ^ (1 + η) / (coprimePart d q : ℝ)) *
        ((coprimePart d q : ℝ) * P ^ (-(1 + η))) = 1 := by
      have hP_cancel : P ^ (1 + η) * P ^ (-(1 + η)) = 1 := by
        rw [← Real.rpow_add hPp]; norm_num
      field_simp [hdqp.ne']; exact hP_cancel
    have hP_sub : P ^ (3 / 2 + 4 * ε₀) * P ^ (-(1 + η)) = P ^ (1 / 2 - η + 4 * ε₀) := by
      rw [← Real.rpow_add hPp]; congr 1; ring
    calc (r : ℝ) ^ (1 / 2 : ℝ)
        = (r : ℝ) ^ (1 / 2 : ℝ) * (P ^ (1 + η) / (coprimePart d q : ℝ)) *
            ((coprimePart d q : ℝ) * P ^ (-(1 + η))) := by rw [mul_assoc, hcancel, mul_one]
      _ ≤ ((2 * C_w) * P ^ (3 / 2 + 4 * ε₀) * (d : ℝ) ^ (-2 : ℝ)) *
            ((coprimePart d q : ℝ) * P ^ (-(1 + η))) := hmul2
      _ = (2 * C_w) * (P ^ (3 / 2 + 4 * ε₀) * P ^ (-(1 + η))) * (d : ℝ) ^ (-2 : ℝ) *
            (coprimePart d q : ℝ) := by ring
      _ = (2 * C_w) * P ^ (1 / 2 - η + 4 * ε₀) * (d : ℝ) ^ (-2 : ℝ) *
            (coprimePart d q : ℝ) := by rw [hP_sub]
  have hr_sq := pow_le_pow_left₀ (by positivity : 0 ≤ (r : ℝ) ^ (1 / 2 : ℝ)) hr_half 2
  rw [← Real.rpow_natCast ((r : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hrp.le,
    show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hr_sq
  refine hr_sq.trans_eq ?_
  have hP_sq : (P ^ (1 / 2 - η + 4 * ε₀)) ^ 2 = P ^ (1 - 2 * η + 8 * ε₀) := by
    rw [← Real.rpow_natCast (P ^ _) 2, ← Real.rpow_mul hPp.le]; congr 1; push_cast; ring
  have hd_sq : ((d : ℝ) ^ (-2 : ℝ)) ^ 2 = (d : ℝ) ^ (-4 : ℝ) := by
    rw [← Real.rpow_natCast ((d : ℝ) ^ _) 2, ← Real.rpow_mul hdp.le]; congr 1; push_cast; ring
  rw [mul_pow, mul_pow, mul_pow, hP_sq, hd_sq]

/-! ### Poisson approximation, main-term h-summation, and divisor pruning -/

private lemma sum_Icc_sqrt_gcd_le_card_divisors_mul {r : ℕ} (hr : 1 ≤ r) (M : ℕ) :
    ∑ h ∈ Finset.Icc 1 M, ((Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ)) ≤
      (r.divisors.card : ℝ) * (M : ℝ) := by
  have h1 : ∀ h ∈ Finset.Icc 1 M, (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ) ≤ (Nat.gcd r h : ℝ) :=
    fun h _ ↦ (Real.rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr (Nat.gcd_pos_of_pos_left h hr)) (by norm_num)).trans_eq
      (Real.rpow_one _)
  have hgcd_le : ∀ h : ℕ, (Nat.gcd r h : ℝ) ≤ ∑ d ∈ r.divisors, if d ∣ h then (d : ℝ) else 0 :=
    fun h ↦ by
      have hsingle := Finset.single_le_sum (f := fun d : ℕ ↦ if d ∣ h then (d : ℝ) else 0)
        (fun d _ ↦ by split_ifs <;> positivity)
        (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left r h, by omega⟩)
      simpa [Nat.gcd_dvd_right r h] using hsingle
  refine ((Finset.sum_le_sum h1).trans (Finset.sum_le_sum fun h _ ↦ hgcd_le h)).trans
    (Finset.sum_comm.trans_le ((Finset.sum_le_sum fun d hd ↦ ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])))
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hsub : (Finset.Icc 1 M).filter (d ∣ ·) = (Finset.Icc 1 (M / d)).image (d * ·) := by
    ext h; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    refine ⟨fun ⟨⟨hh1, hhM⟩, ⟨m, hm⟩⟩ ↦ ?_, fun ⟨m, ⟨hm1, hmM⟩, hm⟩ ↦ ?_⟩
    · subst hm; exact ⟨m, ⟨by rcases eq_or_ne m 0 with rfl | _ <;> [simp at hh1; omega],
        (Nat.le_div_iff_mul_le hd_pos).mpr (mul_comm d m ▸ hhM)⟩, rfl⟩
    · subst hm; exact ⟨⟨Nat.mul_pos hd_pos hm1,
        mul_comm d m ▸ (Nat.le_div_iff_mul_le hd_pos).mp hmM⟩, dvd_mul_right d m⟩
  rw [← Finset.sum_filter, hsub,
    Finset.sum_image (fun _ _ _ _ heq ↦ mul_right_injective₀ hd_pos.ne' heq),
    Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  exact_mod_cast Nat.div_mul_le_self M d

private lemma gcd_three_mul_le' {b : ℤ} {r : ℕ} (hr : 1 ≤ r) (hcop : Nat.Coprime b.natAbs r)
    (h : ℕ) : Nat.gcd (3 * b * (h : ℤ)).natAbs r ≤ 3 * Nat.gcd r h := by
  have habs : (3 * b * (h : ℤ)).natAbs = b.natAbs * (3 * h) := by
    rw [Int.natAbs_mul, Int.natAbs_mul]; simp; ring
  rw [habs, hcop.gcd_mul_left_cancel (3 * h), Nat.gcd_comm]
  refine Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.gcd_pos_of_pos_left h hr)) ?_
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left r (3 * h)) 3)
    (Nat.gcd_dvd_right r (3 * h))

private lemma gcd_three_sq_mul_le {b : ℤ} {r : ℕ} (hr : 1 ≤ r) (hcop : Nat.Coprime b.natAbs r)
    (h : ℕ) :
    Nat.gcd (3 * b * (h : ℤ) ^ 2).natAbs (Nat.gcd (3 * b * (h : ℤ)).natAbs r) ≤
      3 * Nat.gcd r h :=
  (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hr) (Nat.gcd_dvd_right _ _)).trans
    (gcd_three_mul_le' hr hcop h)

private lemma cubicDiffRawSum_approx_step {P η ε₀ C_w α : ℝ} {q d r : ℕ} {b : ℤ}
    (hP : 2 ≤ P) (hη : 0 < η) (hη_le : η ≤ 1) (hε₀ : 0 < ε₀) (hε₀_eta : ε₀ ≤ η / 16)
    (hd1 : 1 ≤ d) (hr1 : 1 ≤ r) (hcop : Nat.Coprime b.natAbs r)
    (hr_approx : |α * (d : ℝ) ^ 3 - (b : ℝ) / r| ≤
      (r : ℝ)⁻¹ * (P ^ (3 / 2 + η) * (Nat.gcd d q : ℝ) / (coprimePart d q : ℝ))⁻¹)
    (hr_weyl : (r : ℝ) ≤ (2 * C_w) ^ 2 * P ^ (1 - 2 * η + 8 * ε₀) * (d : ℝ) ^ (-4 : ℝ) *
      (coprimePart d q : ℝ) ^ 2)
    (hP_half : 6 ≤ P ^ η)
    (hP_eta_eps : (2 * C_w) ^ 2 * P ^ (8 * ε₀ - η) ≤ 1) :
    ‖cubicDiffRawSum (P / d) (Real.sqrt P / d) (α * (d : ℝ) ^ 3)‖ ≤
      4 * Real.sqrt 3 * (P / d) *
        (∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
          (r : ℝ) ^ (-(1 / 2 : ℝ)) * (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ) /
            (1 + (P / d) ^ 2 * (h : ℝ) * |α * (d : ℝ) ^ 3 - (b : ℝ) / r|)) +
      2 * C_quadWeyl * Real.sqrt 3 * (1 + 2 / ε₀) * Nat.divisorRpowBoundConst (ε₀ / 2) *
        Real.sqrt ((2 * C_w) ^ 2 + 12) * P ^ (1 - η / 2 + ε₀) * (d : ℝ) ^ (-(7 / 4 : ℝ)) := by
  have hPp : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hdR1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd1
  have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hdq1 : 1 ≤ coprimePart d q := coprimePart_pos_of_pos hd1 q
  have hdqp : (0 : ℝ) < coprimePart d q := Nat.cast_pos.mpr hdq1
  have hg1 : 1 ≤ Nat.gcd d q := Nat.gcd_pos_of_pos_left q hd1
  have hgp : (0 : ℝ) < Nat.gcd d q := Nat.cast_pos.mpr hg1
  have hX_nn : 0 ≤ P / d := by positivity
  set R₁ : ℝ := P ^ (3 / 2 + η) * (Nat.gcd d q : ℝ) / (coprimePart d q : ℝ)
  have hR₁_pos : 0 < R₁ := by positivity
  have hγ : ∀ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
      |3 * (h : ℝ) ^ 2 * (α * (d : ℝ) ^ 3 - (b : ℝ) / r)| ≤ 1 / (2 * (r : ℝ)) := by
    intro h hh
    have hh_le : (h : ℝ) ≤ Real.sqrt P / d :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hh).2).trans (Nat.floor_le (by positivity))
    have hh_sq : (h : ℝ) ^ 2 ≤ P / (d : ℝ) ^ 2 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg h) hh_le 2).trans_eq (by rw [div_pow, Real.sq_sqrt hPp.le])
    have h1 : |3 * (h : ℝ) ^ 2 * (α * (d : ℝ) ^ 3 - (b : ℝ) / r)| ≤
        3 * (P / (d : ℝ) ^ 2) * ((r : ℝ)⁻¹ * R₁⁻¹) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hh_sq (by norm_num)) hr_approx (abs_nonneg _)
        (by positivity)
    have hdq_le_d : (coprimePart d q : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (coprimePart_le_self d q)
    have hP_half_sq : 1 ≤ P ^ (1 / 2 : ℝ) := Real.one_le_rpow hP1 (by norm_num)
    have hR₁_inv_le : 3 * (P / (d : ℝ) ^ 2) * R₁⁻¹ ≤ 1 / 2 := by
      have hrew : 3 * (P / (d : ℝ) ^ 2) * R₁⁻¹ =
          3 * ((coprimePart d q : ℝ) / (d : ℝ)) /
            ((d : ℝ) * (Nat.gcd d q : ℝ) * P ^ (1 / 2 : ℝ) * P ^ η) := by
        dsimp [R₁]
        have hP32 : P ^ (3 / 2 + η) = P * P ^ (1 / 2 : ℝ) * P ^ η := by
          rw [← Real.rpow_one_add' hPp.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0),
            ← Real.rpow_add hPp]; congr 1; ring
        rw [hP32, inv_div]; field_simp [hdp.ne', hdqp.ne', hgp.ne']
      rw [hrew, div_le_iff₀ (by positivity)]
      have hc1 : (coprimePart d q : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hdp).mpr hdq_le_d
      have hd_g : 1 ≤ (d : ℝ) * (Nat.gcd d q : ℝ) :=
        one_le_mul_of_one_le_of_one_le hdR1 (Nat.one_le_cast.mpr hg1)
      have hden_ge : 6 ≤ (d : ℝ) * (Nat.gcd d q : ℝ) * P ^ (1 / 2 : ℝ) * P ^ η :=
        calc (6 : ℝ) = 1 * 1 * 6 := by norm_num
          _ ≤ ((d : ℝ) * (Nat.gcd d q : ℝ)) * P ^ (1 / 2 : ℝ) * P ^ η := by gcongr
          _ = (d : ℝ) * (Nat.gcd d q : ℝ) * P ^ (1 / 2 : ℝ) * P ^ η := by ring
      nlinarith
    calc |3 * (h : ℝ) ^ 2 * (α * (d : ℝ) ^ 3 - (b : ℝ) / r)|
        ≤ (3 * (P / (d : ℝ) ^ 2) * R₁⁻¹) * (r : ℝ)⁻¹ := by linarith
      _ ≤ (1 / 2 : ℝ) * (r : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hR₁_inv_le (by positivity)
      _ = 1 / (2 * (r : ℝ)) := by ring
  rw [cubicDiffRawSum_eq_sum_quadWeylSum]
  let main : ℕ → ℂ := fun h ↦
    stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
      ((r : ℂ)⁻¹ * quadGaussSum r (3 * b * (h : ℤ) ^ 2) (3 * b * (h : ℤ)) *
        dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (α * (d : ℝ) ^ 3 - (b : ℝ) / r))
          (3 * (h : ℝ) * (α * (d : ℝ) ^ 3 - (b : ℝ) / r)) (P / d))
  let orig : ℕ → ℂ := fun h ↦
    stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
      (quadWeylSum (3 * (α * (d : ℝ) ^ 3) * (h : ℝ) ^ 2)
        (3 * (α * (d : ℝ) ^ 3) * (h : ℝ)) (2 * (P / d)) -
       quadWeylSum (3 * (α * (d : ℝ) ^ 3) * (h : ℝ) ^ 2)
        (3 * (α * (d : ℝ) ^ 3) * (h : ℝ)) (P / d))
  have hsplit_norm :
      ‖∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊, orig h‖ ≤
        ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊, ‖main h‖ +
          ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊, ‖orig h - main h‖ := by
    have hadd : ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊, orig h =
        (∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊, main h) +
          (∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊, (orig h - main h)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun h _ ↦ by ring
    rw [hadd]
    exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
  have hmain_sum :
      ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊, ‖main h‖ ≤
        4 * Real.sqrt 3 * (P / d) *
          ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
            (r : ℝ) ^ (-(1 / 2 : ℝ)) * (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ) /
              (1 + (P / d) ^ 2 * (h : ℝ) * |α * (d : ℝ) ^ 3 - (b : ℝ) / r|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh ↦ ?_
    dsimp [main]
    rw [norm_mul, norm_stdExp, one_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have hgauss : (r : ℝ)⁻¹ * ‖quadGaussSum r (3 * b * (h : ℤ) ^ 2) (3 * b * (h : ℤ))‖ ≤
        2 * Real.sqrt 3 * (r : ℝ) ^ (-(1 / 2 : ℝ)) * (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ) := by
      have hg1 := norm_quadGaussSum_le r hr1 (3 * b * (h : ℤ) ^ 2) (3 * b * (h : ℤ))
      have hg_le : (Nat.gcd (3 * b * (h : ℤ) ^ 2).natAbs
            (Nat.gcd (3 * b * (h : ℤ)).natAbs r) : ℝ) ^ (1 / 2 : ℝ) ≤
          Real.sqrt 3 * (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : (Nat.gcd (3 * b * (h : ℤ) ^ 2).natAbs
            (Nat.gcd (3 * b * (h : ℤ)).natAbs r) : ℝ) ≤ 3 * (Nat.gcd r h : ℝ) := by
          exact_mod_cast gcd_three_sq_mul_le hr1 hcop h
        have h2 : (Nat.gcd (3 * b * (h : ℤ) ^ 2).natAbs
              (Nat.gcd (3 * b * (h : ℤ)).natAbs r) : ℝ) ^ (1 / 2 : ℝ) ≤
            (3 * (Nat.gcd r h : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by norm_num)
        rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow 3] at h2
        exact h2
      have hr_inv : (r : ℝ)⁻¹ * (r : ℝ) ^ (1 / 2 : ℝ) = (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hrp]; congr 1; norm_num
      calc (r : ℝ)⁻¹ * ‖quadGaussSum r (3 * b * (h : ℤ) ^ 2) (3 * b * (h : ℤ))‖
          ≤ (r : ℝ)⁻¹ * (2 * (r : ℝ) ^ (1 / 2 : ℝ) *
              (Real.sqrt 3 * (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ))) := by
            gcongr; exact hg1.trans (mul_le_mul_of_nonneg_left hg_le (by positivity))
        _ = 2 * Real.sqrt 3 * ((r : ℝ)⁻¹ * (r : ℝ) ^ (1 / 2 : ℝ)) *
              (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ) := by ring
        _ = 2 * Real.sqrt 3 * (r : ℝ) ^ (-(1 / 2 : ℝ)) * (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ) := by
            rw [hr_inv]
    have hint :
        ‖dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (α * (d : ℝ) ^ 3 - (b : ℝ) / r))
            (3 * (h : ℝ) * (α * (d : ℝ) ^ 3 - (b : ℝ) / r)) (P / d)‖ ≤
          2 * (P / d) / (1 + (P / d) ^ 2 * (h : ℝ) * |α * (d : ℝ) ^ 3 - (b : ℝ) / r|) := by
      have hosc := norm_dyadicQuadOscIntegral_cubicDiff_le (X := P / d) (h := (h : ℝ)) (d := 1)
        hX_nn (Nat.cast_nonneg h) zero_le_one (α * (d : ℝ) ^ 3 - (b : ℝ) / r)
      simpa only [one_pow, mul_one] using hosc
    calc (r : ℝ)⁻¹ * ‖quadGaussSum r (3 * b * (h : ℤ) ^ 2) (3 * b * (h : ℤ))‖ *
          ‖dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (α * (d : ℝ) ^ 3 - (b : ℝ) / r))
              (3 * (h : ℝ) * (α * (d : ℝ) ^ 3 - (b : ℝ) / r)) (P / d)‖
        ≤ (2 * Real.sqrt 3 * (r : ℝ) ^ (-(1 / 2 : ℝ)) * (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ)) *
            (2 * (P / d) / (1 + (P / d) ^ 2 * (h : ℝ) * |α * (d : ℝ) ^ 3 - (b : ℝ) / r|)) :=
          mul_le_mul hgauss hint (norm_nonneg _) (by positivity)
      _ = 4 * Real.sqrt 3 * (P / d) *
            ((r : ℝ) ^ (-(1 / 2 : ℝ)) * (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ) /
              (1 + (P / d) ^ 2 * (h : ℝ) * |α * (d : ℝ) ^ 3 - (b : ℝ) / r|)) := by ring
  have herr_sum :
      ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊, ‖orig h - main h‖ ≤
        2 * C_quadWeyl * Real.sqrt 3 * (1 + 2 / ε₀) * Nat.divisorRpowBoundConst (ε₀ / 2) *
          Real.sqrt ((2 * C_w) ^ 2 + 12) * P ^ (1 - η / 2 + ε₀) * (d : ℝ) ^ (-(7 / 4 : ℝ)) := by
    have hC := C_quadWeyl_pos
    have hdiv_pos := Nat.divisorRpowBoundConst_pos (half_pos hε₀)
    have hr_le_weyl : (r : ℝ) ≤ (2 * C_w) ^ 2 * P ^ (1 - η) * (d : ℝ) ^ (-2 : ℝ) := by
      have hdq_le_d : (coprimePart d q : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (coprimePart_le_self d q)
      have hP_exp : P ^ (1 - 2 * η + 8 * ε₀) ≤ P ^ (1 - η) :=
        Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
      have hd_pow : (d : ℝ) ^ (-4 : ℝ) * (d : ℝ) ^ 2 = (d : ℝ) ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_add hdp]; congr 1; norm_num
      calc (r : ℝ) ≤ (2 * C_w) ^ 2 * P ^ (1 - 2 * η + 8 * ε₀) * (d : ℝ) ^ (-4 : ℝ) *
            (coprimePart d q : ℝ) ^ 2 := hr_weyl
        _ ≤ (2 * C_w) ^ 2 * P ^ (1 - η) * (d : ℝ) ^ (-4 : ℝ) * (d : ℝ) ^ 2 := by gcongr
        _ = (2 * C_w) ^ 2 * P ^ (1 - η) * ((d : ℝ) ^ (-4 : ℝ) * (d : ℝ) ^ 2) := by ring
        _ = (2 * C_w) ^ 2 * P ^ (1 - η) * (d : ℝ) ^ (-2 : ℝ) := by rw [hd_pow]
    have hrad_le : ∀ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
        ((r : ℝ) + 4 * (r : ℝ) * (P / d) ^ 2 *
          |3 * (h : ℝ) * (α * (d : ℝ) ^ 3 - (b : ℝ) / r)|) ^ (1 / 2 : ℝ) ≤
        Real.sqrt ((2 * C_w) ^ 2 + 12) * P ^ ((1 - η) / 2) * (d : ℝ) ^ (-(3 / 4 : ℝ)) := by
      intro h hh
      have hh_le : (h : ℝ) ≤ Real.sqrt P / d :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hh).2).trans (Nat.floor_le (by positivity))
      have h4r_le : 4 * (r : ℝ) * (P / d) ^ 2 * |3 * (h : ℝ) * (α * (d : ℝ) ^ 3 - (b : ℝ) / r)| ≤
          12 * P ^ (1 - η) * (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have h1 : |3 * (h : ℝ) * (α * (d : ℝ) ^ 3 - (b : ℝ) / r)| ≤
            3 * (Real.sqrt P / d) * ((r : ℝ)⁻¹ * R₁⁻¹) := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hh_le (by norm_num)) hr_approx (abs_nonneg _)
            (by positivity)
        have hstep : 4 * (r : ℝ) * (P / d) ^ 2 * (3 * (Real.sqrt P / d) * ((r : ℝ)⁻¹ * R₁⁻¹)) =
            12 * P ^ (1 - η) * (d : ℝ) ^ (-2 : ℝ) * ((coprimePart d q : ℝ) / (d : ℝ)) /
              (Nat.gcd d q : ℝ) := by
          dsimp [R₁]
          have hP_num : P ^ 2 * Real.sqrt P / P ^ (3 / 2 + η) = P ^ (1 - η) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast P 2, ← Real.rpow_add hPp,
              ← Real.rpow_sub hPp]
            congr 1; push_cast; ring
          have hd_neg2 : (d : ℝ) ^ (-2 : ℝ) = ((d : ℝ) ^ 2)⁻¹ := by
            rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_neg hdp.le]; norm_num
          rw [hd_neg2, inv_div]
          calc 4 * (r : ℝ) * (P / d) ^ 2 *
                (3 * (Real.sqrt P / d) * ((r : ℝ)⁻¹ *
                  ((coprimePart d q : ℝ) / (P ^ (3 / 2 + η) * (Nat.gcd d q : ℝ)))))
              = 12 * ((r : ℝ) * (r : ℝ)⁻¹) * (P ^ 2 * Real.sqrt P / P ^ (3 / 2 + η)) *
                  ((d : ℝ) ^ 2)⁻¹ * ((coprimePart d q : ℝ) / (d : ℝ)) / (Nat.gcd d q : ℝ) := by
                ring
            _ = 12 * P ^ (1 - η) * ((d : ℝ) ^ 2)⁻¹ * ((coprimePart d q : ℝ) / (d : ℝ)) /
                  (Nat.gcd d q : ℝ) := by
                rw [mul_inv_cancel₀ hrp.ne', mul_one, hP_num]
        have hc1 : (coprimePart d q : ℝ) / (d : ℝ) ≤ 1 :=
          (div_le_one hdp).mpr (Nat.cast_le.mpr (coprimePart_le_self d q))
        have hg_ge1 : (1 : ℝ) ≤ (Nat.gcd d q : ℝ) := Nat.one_le_cast.mpr hg1
        have hd_mono : (d : ℝ) ^ (-2 : ℝ) ≤ (d : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hdR1 (by norm_num)
        calc 4 * (r : ℝ) * (P / d) ^ 2 * |3 * (h : ℝ) * (α * (d : ℝ) ^ 3 - (b : ℝ) / r)|
            ≤ 4 * (r : ℝ) * (P / d) ^ 2 * (3 * (Real.sqrt P / d) * ((r : ℝ)⁻¹ * R₁⁻¹)) := by
              gcongr
          _ = 12 * P ^ (1 - η) * (d : ℝ) ^ (-2 : ℝ) * ((coprimePart d q : ℝ) / (d : ℝ)) /
                (Nat.gcd d q : ℝ) := hstep
          _ ≤ 12 * P ^ (1 - η) * (d : ℝ) ^ (-(3 / 2 : ℝ)) * 1 / 1 := by gcongr
          _ = 12 * P ^ (1 - η) * (d : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
      have hd_mono2 : (d : ℝ) ^ (-2 : ℝ) ≤ (d : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hdR1 (by norm_num)
      have hsum_in : (r : ℝ) + 4 * (r : ℝ) * (P / d) ^ 2 *
            |3 * (h : ℝ) * (α * (d : ℝ) ^ 3 - (b : ℝ) / r)| ≤
          ((2 * C_w) ^ 2 + 12) * P ^ (1 - η) * (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hr2 : (r : ℝ) ≤ (2 * C_w) ^ 2 * P ^ (1 - η) * (d : ℝ) ^ (-(3 / 2 : ℝ)) :=
          hr_le_weyl.trans (by gcongr)
        linarith
      refine (Real.rpow_le_rpow (by positivity) hsum_in (by norm_num)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.sqrt_eq_rpow, ← Real.rpow_mul hPp.le, ← Real.rpow_mul hdp.le]
      congr 1
      · congr 1; ring_nf
      · congr 1; norm_num
    have hr_le_P : (r : ℝ) ≤ P := rpow_le_P_of_weyl hP1 hd1 hP_eta_eps hη hr_weyl
    have hlog_r : Real.log (r : ℝ) + 1 ≤ (1 + 2 / ε₀) * P ^ (ε₀ / 2) :=
      (by linarith [Real.log_le_log hrp hr_le_P] : Real.log (r : ℝ) + 1 ≤ Real.log P + 1).trans
        (log_add_one_le_mul_rpow hP1 hε₀)
    have htau_r : (r.divisors.card : ℝ) ≤ Nat.divisorRpowBoundConst (ε₀ / 2) * P ^ (ε₀ / 2) :=
      (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (half_pos hε₀) r).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hrp.le hr_le_P (by positivity)) hdiv_pos.le)
    let coeff : ℝ := 2 * C_quadWeyl * Real.sqrt 3 * (1 + 2 / ε₀) *
      Real.sqrt ((2 * C_w) ^ 2 + 12) * P ^ ((1 - η) / 2 + ε₀ / 2) * (d : ℝ) ^ (-(3 / 4 : ℝ))
    have hcoeff_nn : 0 ≤ coeff := by dsimp [coeff]; positivity
    have hterm_le : ∀ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
        ‖orig h - main h‖ ≤ coeff * (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ) := by
      intro h hh
      have hsub := norm_dyadic_quad_diff_sub_approx_le (X := P / d) hX_nn hr1 (hγ h hh)
      have hgcd_le : (Nat.gcd (3 * b * (h : ℤ)).natAbs r : ℝ) ^ (1 / 2 : ℝ) ≤
          Real.sqrt 3 * (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : (Nat.gcd (3 * b * (h : ℤ)).natAbs r : ℝ) ≤ 3 * (Nat.gcd r h : ℝ) := by
          exact_mod_cast gcd_three_mul_le' hr1 hcop h
        have h2 : (Nat.gcd (3 * b * (h : ℤ)).natAbs r : ℝ) ^ (1 / 2 : ℝ) ≤
            (3 * (Nat.gcd r h : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by norm_num)
        rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow 3] at h2
        exact h2
      have hP_comb : P ^ ((1 - η) / 2) * P ^ (ε₀ / 2) = P ^ ((1 - η) / 2 + ε₀ / 2) := by
        rw [← Real.rpow_add hPp]
      calc ‖orig h - main h‖
          ≤ 2 * C_quadWeyl * (Real.sqrt 3 * (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ)) *
              (Real.sqrt ((2 * C_w) ^ 2 + 12) * P ^ ((1 - η) / 2) * (d : ℝ) ^ (-(3 / 4 : ℝ))) *
              ((1 + 2 / ε₀) * P ^ (ε₀ / 2)) :=
            hsub.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hgcd_le (by positivity))
              (hrad_le h hh) (by positivity) (by positivity)) hlog_r
              (by positivity) (by positivity))
        _ = 2 * C_quadWeyl * Real.sqrt 3 * (1 + 2 / ε₀) * Real.sqrt ((2 * C_w) ^ 2 + 12) *
              (P ^ ((1 - η) / 2) * P ^ (ε₀ / 2)) * (d : ℝ) ^ (-(3 / 4 : ℝ)) *
              (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ) := by ring
        _ = coeff * (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ) := by rw [hP_comb]
    have hfl_le : ((⌊Real.sqrt P / d⌋₊ : ℕ) : ℝ) ≤ P ^ (1 / 2 : ℝ) * (d : ℝ)⁻¹ :=
      (Nat.floor_le (by positivity)).trans_eq (by rw [Real.sqrt_eq_rpow, div_eq_mul_inv])
    have hP_fin : P ^ ((1 - η) / 2 + ε₀ / 2) * P ^ (ε₀ / 2) * P ^ (1 / 2 : ℝ) =
        P ^ (1 - η / 2 + ε₀) := by
      rw [← Real.rpow_add hPp, ← Real.rpow_add hPp]; congr 1; ring
    have hd_fin : (d : ℝ) ^ (-(3 / 4 : ℝ)) * (d : ℝ)⁻¹ = (d : ℝ) ^ (-(7 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one (d : ℝ), ← Real.rpow_add hdp]; congr 1; ring
    calc ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊, ‖orig h - main h‖
        ≤ ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊, coeff * (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ) :=
          Finset.sum_le_sum hterm_le
      _ = coeff * ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊, (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ coeff * ((r.divisors.card : ℝ) * (⌊Real.sqrt P / d⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_sqrt_gcd_le_card_divisors_mul hr1 _) hcoeff_nn
      _ ≤ coeff * ((Nat.divisorRpowBoundConst (ε₀ / 2) * P ^ (ε₀ / 2)) *
            (P ^ (1 / 2 : ℝ) * (d : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul htau_r hfl_le (Nat.cast_nonneg _) (by positivity))
            hcoeff_nn
      _ = 2 * C_quadWeyl * Real.sqrt 3 * (1 + 2 / ε₀) * Nat.divisorRpowBoundConst (ε₀ / 2) *
            Real.sqrt ((2 * C_w) ^ 2 + 12) *
            (P ^ ((1 - η) / 2 + ε₀ / 2) * P ^ (ε₀ / 2) * P ^ (1 / 2 : ℝ)) *
            ((d : ℝ) ^ (-(3 / 4 : ℝ)) * (d : ℝ)⁻¹) := by dsimp [coeff]; ring
      _ = 2 * C_quadWeyl * Real.sqrt 3 * (1 + 2 / ε₀) * Nat.divisorRpowBoundConst (ε₀ / 2) *
            Real.sqrt ((2 * C_w) ^ 2 + 12) * P ^ (1 - η / 2 + ε₀) * (d : ℝ) ^ (-(7 / 4 : ℝ)) := by
          rw [hP_fin, hd_fin]
  exact hsplit_norm.trans (add_le_add hmain_sum herr_sum)

private lemma main_term_sum_over_h_le {P : ℝ} (hP : 2 ≤ P) {d r : ℕ} (hd1 : 1 ≤ d)
    (hd_sqrt : (d : ℝ) ≤ Real.sqrt P) (hr1 : 1 ≤ r) (hr_le_P : (r : ℝ) ≤ P)
    {b : ℤ} (α : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    4 * Real.sqrt 3 * (P / d) *
        (∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
          (r : ℝ) ^ (-(1 / 2 : ℝ)) * (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ) /
            (1 + (P / d) ^ 2 * (h : ℝ) * |α * (d : ℝ) ^ 3 - (b : ℝ) / r|)) ≤
      12 * Real.sqrt 3 * Nat.divisorRpowBoundConst (ε₀ / 2) * (1 + 2 / ε₀) *
        Real.sqrt P * P ^ (1 + ε₀) *
        ((r : ℝ) ^ (-(1 / 2 : ℝ)) / (d : ℝ) ^ 2 *
          (1 + Real.sqrt P * P ^ 2 * |α - (b : ℝ) / ((r : ℝ) * (d : ℝ) ^ 3)|)⁻¹) := by
  have hPp : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hdR1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd1
  have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hH_ge1 : 1 ≤ Real.sqrt P / d := (le_div_iff₀ hdp).mpr (by linarith)
  have hHp : 0 < Real.sqrt P / d := zero_lt_one.trans_le hH_ge1
  have hlog_nn : 0 ≤ 1 + Real.log (Real.sqrt P / d) := by linarith [Real.log_nonneg hH_ge1]
  set K : ℝ := (P / d) ^ 2 * |α * (d : ℝ) ^ 3 - (b : ℝ) / r|
  have hK_nn : 0 ≤ K := by positivity
  have hgcd_le : ∀ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
      (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ) ≤ (Nat.gcd r h : ℝ) := fun h _ ↦ by
    have hg1 : (1 : ℝ) ≤ Nat.gcd r h := Nat.one_le_cast.mpr (Nat.gcd_pos_of_pos_left h hr1)
    exact (Real.rpow_le_rpow_of_exponent_le hg1 (by norm_num)).trans_eq (Real.rpow_one _)
  have hsum_h :
      (∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
          (r : ℝ) ^ (-(1 / 2 : ℝ)) * (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ) /
            (1 + K * (h : ℝ))) ≤
        (r : ℝ) ^ (-(1 / 2 : ℝ)) *
          (3 * (r.divisors.card : ℝ) * (1 + Real.log (Real.sqrt P / d)) * (Real.sqrt P / d) /
            (1 + K * (Real.sqrt P / d))) := by
    have h1 :
        (∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
            (r : ℝ) ^ (-(1 / 2 : ℝ)) * (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ) / (1 + K * (h : ℝ))) ≤
          (r : ℝ) ^ (-(1 / 2 : ℝ)) *
            ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊, (Nat.gcd r h : ℝ) / (1 + K * (h : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun h hh ↦ ?_
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hgcd_le h hh) (by positivity)) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (sum_Icc_gcd_div_one_add_le hK_nn hH_ge1 hr1) (by positivity))
  have hdiv_pos := Nat.divisorRpowBoundConst_pos (half_pos hε₀)
  have htau_r : (r.divisors.card : ℝ) ≤ Nat.divisorRpowBoundConst (ε₀ / 2) * P ^ (ε₀ / 2) :=
    (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (half_pos hε₀) r).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hrp.le hr_le_P (by positivity)) hdiv_pos.le)
  have hlogH : 1 + Real.log (Real.sqrt P / d) ≤ (1 + 2 / ε₀) * P ^ (ε₀ / 2) := by
    have hle_P : Real.sqrt P / d ≤ P :=
      (div_le_self (Real.sqrt_nonneg P) hdR1).trans (Real.sqrt_le_iff.mpr ⟨hPp.le, by nlinarith⟩)
    exact (by linarith [Real.log_le_log hHp hle_P] :
      1 + Real.log (Real.sqrt P / d) ≤ Real.log P + 1).trans (log_add_one_le_mul_rpow hP1 hε₀)
  have hden_eq :
      1 + K * (Real.sqrt P / d) =
        1 + Real.sqrt P * P ^ 2 * |α - (b : ℝ) / ((r : ℝ) * (d : ℝ) ^ 3)| := by
    dsimp [K]
    have habs : |α * (d : ℝ) ^ 3 - (b : ℝ) / r| =
        (d : ℝ) ^ 3 * |α - (b : ℝ) / ((r : ℝ) * (d : ℝ) ^ 3)| := by
      rw [show α * (d : ℝ) ^ 3 - (b : ℝ) / r =
          (d : ℝ) ^ 3 * (α - (b : ℝ) / ((r : ℝ) * (d : ℝ) ^ 3)) by field_simp [hdp.ne'],
        abs_mul, abs_of_pos (by positivity : 0 < (d : ℝ) ^ 3)]
    rw [habs]; field_simp [hdp.ne']
  have hP_comb : P ^ (ε₀ / 2) * P ^ (ε₀ / 2) = P ^ ε₀ := by
    rw [← Real.rpow_add hPp]; congr 1; ring
  have hP_one : P * P ^ ε₀ = P ^ (1 + ε₀) := by rw [← Real.rpow_one_add' hPp.le (by positivity)]
  have hrew_sum :
      (∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
          (r : ℝ) ^ (-(1 / 2 : ℝ)) * (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ) /
            (1 + (P / d) ^ 2 * (h : ℝ) * |α * (d : ℝ) ^ 3 - (b : ℝ) / r|)) =
        ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
          (r : ℝ) ^ (-(1 / 2 : ℝ)) * (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ) / (1 + K * (h : ℝ)) :=
    Finset.sum_congr rfl fun h _ ↦ by dsimp [K]; ring_nf
  rw [hrew_sum]
  calc 4 * Real.sqrt 3 * (P / d) *
        ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
          (r : ℝ) ^ (-(1 / 2 : ℝ)) * (Nat.gcd r h : ℝ) ^ (1 / 2 : ℝ) / (1 + K * (h : ℝ))
      ≤ 4 * Real.sqrt 3 * (P / d) *
          ((r : ℝ) ^ (-(1 / 2 : ℝ)) *
            (3 * (r.divisors.card : ℝ) * (1 + Real.log (Real.sqrt P / d)) * (Real.sqrt P / d) /
              (1 + K * (Real.sqrt P / d)))) := by gcongr
    _ ≤ 4 * Real.sqrt 3 * (P / d) *
          ((r : ℝ) ^ (-(1 / 2 : ℝ)) *
            (3 * (Nat.divisorRpowBoundConst (ε₀ / 2) * P ^ (ε₀ / 2)) *
              ((1 + 2 / ε₀) * P ^ (ε₀ / 2)) * (Real.sqrt P / d) /
                (1 + K * (Real.sqrt P / d)))) := by gcongr
    _ = 12 * Real.sqrt 3 * Nat.divisorRpowBoundConst (ε₀ / 2) * (1 + 2 / ε₀) *
          Real.sqrt P * (P * (P ^ (ε₀ / 2) * P ^ (ε₀ / 2))) *
          ((r : ℝ) ^ (-(1 / 2 : ℝ)) / (d : ℝ) ^ 2 * (1 + K * (Real.sqrt P / d))⁻¹) := by
        field_simp [hdp.ne']; ring
    _ = 12 * Real.sqrt 3 * Nat.divisorRpowBoundConst (ε₀ / 2) * (1 + 2 / ε₀) *
          Real.sqrt P * P ^ (1 + ε₀) *
          ((r : ℝ) ^ (-(1 / 2 : ℝ)) / (d : ℝ) ^ 2 *
            (1 + Real.sqrt P * P ^ 2 * |α - (b : ℝ) / ((r : ℝ) * (d : ℝ) ^ 3)|)⁻¹) := by
        rw [hP_comb, hP_one, hden_eq]

private lemma isMinorGoodDivisor_of_not_713 {P η : ℝ} (hP : 1 ≤ P) {q d r : ℕ} {b : ℤ} {α : ℝ}
    (hsq : Squarefree d) (hd1 : 1 ≤ d) (hd_sqrt : (d : ℝ) ≤ Real.sqrt P)
    (hr1 : 1 ≤ r) (hcop : Nat.Coprime b.natAbs r)
    (hlt : (r : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ 2 *
        (1 + Real.sqrt P * P ^ 2 * |α - (b : ℝ) / ((r : ℝ) * (d : ℝ) ^ 3)|) <
      Real.sqrt P * (coprimePart d q : ℝ) * P ^ (-η)) :
    isMinorGoodDivisor P η q d r b α := by
  have hPp : 0 < P := zero_lt_one.trans_le hP
  have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hH_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hPp
  have hden_ge1 : 1 ≤ 1 + Real.sqrt P * P ^ 2 * |α - (b : ℝ) / ((r : ℝ) * (d : ℝ) ^ 3)| :=
    le_add_of_nonneg_right (by positivity)
  have hr_half_le : (r : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ 2 ≤
      Real.sqrt P * (coprimePart d q : ℝ) * P ^ (-η) := by
    nlinarith [show 0 ≤ (r : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ 2 by positivity]
  have hr_le : (r : ℝ) ≤ P ^ (1 - 2 * η) * (d : ℝ) ^ (-4 : ℝ) * (coprimePart d q : ℝ) ^ 2 := by
    have hsq1 := pow_le_pow_left₀ (by positivity : 0 ≤ (r : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ 2)
      hr_half_le 2
    rw [mul_pow, ← Real.rpow_natCast ((r : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hrp.le,
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
      mul_pow, mul_pow, Real.sq_sqrt hPp.le,
      ← Real.rpow_natCast (P ^ (-η)) 2, ← Real.rpow_mul hPp.le,
      show -η * ((2 : ℕ) : ℝ) = -(2 * η) by ring] at hsq1
    have h1 := mul_le_mul_of_nonneg_right hsq1 (by positivity : 0 ≤ (d : ℝ) ^ (-4 : ℝ))
    have hd_cancel : ((d : ℝ) ^ 2) ^ 2 * (d : ℝ) ^ (-4 : ℝ) = 1 := by
      rw [← pow_mul, ← Real.rpow_natCast (d : ℝ) 4, ← Real.rpow_add hdp]
      norm_num [Real.rpow_zero]
    have hP_comb : P * P ^ (-(2 * η)) = P ^ (1 - 2 * η) := by
      calc P * P ^ (-(2 * η)) = P ^ (1 : ℝ) * P ^ (-(2 * η)) := by rw [Real.rpow_one]
        _ = P ^ (1 - 2 * η) := by rw [← Real.rpow_add hPp]; congr 1
    calc (r : ℝ) = (r : ℝ) * (((d : ℝ) ^ 2) ^ 2 * (d : ℝ) ^ (-4 : ℝ)) := by rw [hd_cancel, mul_one]
      _ = ((r : ℝ) * ((d : ℝ) ^ 2) ^ 2) * (d : ℝ) ^ (-4 : ℝ) := by ring
      _ ≤ (P * (coprimePart d q : ℝ) ^ 2 * P ^ (-(2 * η))) * (d : ℝ) ^ (-4 : ℝ) := h1
      _ = (P * P ^ (-(2 * η))) * (d : ℝ) ^ (-4 : ℝ) * (coprimePart d q : ℝ) ^ 2 := by ring
      _ = P ^ (1 - 2 * η) * (d : ℝ) ^ (-4 : ℝ) * (coprimePart d q : ℝ) ^ 2 := by rw [hP_comb]
  have hdiff_le : |(d : ℝ) ^ 3 * α - (b : ℝ) / (r : ℝ)| ≤
      (r : ℝ) ^ (-(1 / 2 : ℝ)) * P ^ (-2 - η) * (d : ℝ) * (coprimePart d q : ℝ) := by
    have hmid : (r : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ 2 *
        (Real.sqrt P * P ^ 2 * |α - (b : ℝ) / ((r : ℝ) * (d : ℝ) ^ 3)|) ≤
        Real.sqrt P * (coprimePart d q : ℝ) * P ^ (-η) := by
      nlinarith [show 0 ≤ (r : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ 2 by positivity]
    have hmid2 : Real.sqrt P * ((r : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ 2 * P ^ 2 *
          |α - (b : ℝ) / ((r : ℝ) * (d : ℝ) ^ 3)|) ≤
        Real.sqrt P * ((coprimePart d q : ℝ) * P ^ (-η)) := by linarith
    have hcancel_H := le_of_mul_le_mul_left hmid2 hH_pos
    have hmul_dr := mul_le_mul_of_nonneg_left hcancel_H
      (by positivity : 0 ≤ (d : ℝ) * (r : ℝ) ^ (-(1 / 2 : ℝ)) * P ^ (-2 : ℝ))
    have hr_c : (r : ℝ) ^ (-(1 / 2 : ℝ)) * (r : ℝ) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hrp]; norm_num
    have hP_c : P ^ (-2 : ℝ) * P ^ 2 = 1 := by
      rw [← Real.rpow_natCast P 2, ← Real.rpow_add hPp]; norm_num
    have hP_e : P ^ (-2 : ℝ) * P ^ (-η) = P ^ (-2 - η) := by
      rw [← Real.rpow_add hPp]; ring_nf
    have habs_eq : |(d : ℝ) ^ 3 * α - (b : ℝ) / (r : ℝ)| =
        (d : ℝ) ^ 3 * |α - (b : ℝ) / ((r : ℝ) * (d : ℝ) ^ 3)| := by
      rw [show (d : ℝ) ^ 3 * α - (b : ℝ) / (r : ℝ) =
          (d : ℝ) ^ 3 * (α - (b : ℝ) / ((r : ℝ) * (d : ℝ) ^ 3)) by field_simp [hdp.ne'],
        abs_mul, abs_of_pos (by positivity : 0 < (d : ℝ) ^ 3)]
    rw [habs_eq]
    calc (d : ℝ) ^ 3 * |α - (b : ℝ) / ((r : ℝ) * (d : ℝ) ^ 3)|
        = ((d : ℝ) * (r : ℝ) ^ (-(1 / 2 : ℝ)) * P ^ (-2 : ℝ)) *
            ((r : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ 2 * P ^ 2 *
              |α - (b : ℝ) / ((r : ℝ) * (d : ℝ) ^ 3)|) := by
          calc (d : ℝ) ^ 3 * |α - (b : ℝ) / ((r : ℝ) * (d : ℝ) ^ 3)|
              = ((d : ℝ) * (d : ℝ) ^ 2) * ((r : ℝ) ^ (-(1 / 2 : ℝ)) * (r : ℝ) ^ (1 / 2 : ℝ)) *
                  (P ^ (-2 : ℝ) * P ^ 2) * |α - (b : ℝ) / ((r : ℝ) * (d : ℝ) ^ 3)| := by
                rw [hr_c, hP_c]; ring
            _ = ((d : ℝ) * (r : ℝ) ^ (-(1 / 2 : ℝ)) * P ^ (-2 : ℝ)) *
                  ((r : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ 2 * P ^ 2 *
                    |α - (b : ℝ) / ((r : ℝ) * (d : ℝ) ^ 3)|) := by ring
      _ ≤ ((d : ℝ) * (r : ℝ) ^ (-(1 / 2 : ℝ)) * P ^ (-2 : ℝ)) *
            ((coprimePart d q : ℝ) * P ^ (-η)) := hmul_dr
      _ = (r : ℝ) ^ (-(1 / 2 : ℝ)) * (P ^ (-2 : ℝ) * P ^ (-η)) * (d : ℝ) *
            (coprimePart d q : ℝ) := by ring
      _ = (r : ℝ) ^ (-(1 / 2 : ℝ)) * P ^ (-2 - η) * (d : ℝ) * (coprimePart d q : ℝ) := by
          rw [hP_e]
  exact ⟨hsq, hd1, hd_sqrt, hr1, hcop, hr_le, hdiff_le⟩

/-! ### Main minor-arc reduction and Theorem 1.2 -/

/-- Minor-arc reduction bound: for any $\varepsilon, \eta > 0$, there exists $C > 0$ such that
for all $P \ge 1$, every $P$-smooth integer $w \ge 1$, and every $\alpha \in \mathfrak{m}$ with
$H = \sqrt{P}$, there exist $q \in \mathbb{N}$ and rational approximation maps
$r_d : \mathbb{N} \to \mathbb{N}$, $b_d : \mathbb{N} \to \mathbb{Z}$ satisfying
$\|F_w(\alpha)\| \le C \bigl(P^{1 + 2\eta} + \sqrt{P}\, P^{1 + \varepsilon}
(\mathfrak{f}_w^\dagger + \mathfrak{f}_w^\ddagger)\bigr)$. -/
theorem norm_cubicDiffWeylSum_minorArcs_reduction :
    ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ P ≥ (1 : ℝ), ∀ w ≥ 1, (∀ p : ℕ, p.Prime → p ∣ w → (p : ℝ) ≤ P) →
        ∀ α ∈ cubeMinorArcs P (Real.sqrt P),
          ∃ (q : ℕ) (r_d : ℕ → ℕ) (b_d : ℕ → ℤ),
            ‖cubicDiffWeylSum P (Real.sqrt P) w α‖ ≤
              C * (P ^ (1 + 2 * η) + Real.sqrt P * P ^ (1 + ε) *
                (minorSumDagger P η w q r_d b_d α + minorSumDdoubleDagger P η w q r_d b_d α)) := by
  intro ε hε η hη
  set η₀ : ℝ := min η 1
  have hη₀_pos : 0 < η₀ := lt_min hη zero_lt_one
  have hη₀_le1 : η₀ ≤ 1 := min_le_right η 1
  have hη₀_le_η : η₀ ≤ η := min_le_left η 1
  set ε₀ : ℝ := min (ε / 2) (η₀ / 16)
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hε) (by positivity)
  have hε₀_le_ε : ε₀ ≤ ε := (min_le_left _ _).trans (by linarith)
  have hε₀_le_eta : ε₀ ≤ η₀ / 16 := min_le_right _ _
  obtain ⟨C_w, hC_w, hWeyl⟩ := norm_cubicDiffRawSum_le_weyl hε₀_pos
  have hC := C_quadWeyl_pos
  have hdiv_e := Nat.divisorRpowBoundConst_pos (half_pos hε₀_pos)
  have hdiv_eta := Nat.divisorRpowBoundConst_pos (show 0 < η₀ / 8 by positivity)
  let C_E : ℝ := Nat.divisorRpowBoundConst (η₀ / 8) * (6 : ℝ) ^ (η₀ / 8) * (1 + 2 / (η₀ / 8))
  let C_poiss : ℝ :=
    2 * C_quadWeyl * Real.sqrt 3 * (1 + 2 / ε₀) * Nat.divisorRpowBoundConst (ε₀ / 2) *
      Real.sqrt ((2 * C_w) ^ 2 + 12) * 3
  let C_main : ℝ := 12 * Real.sqrt 3 * Nat.divisorRpowBoundConst (ε₀ / 2) * (1 + 2 / ε₀)
  let C_prune : ℝ := C_main * C_E
  let P₀ : ℝ := max 2 (max ((4 * C_w) ^ (4 / η₀))
    (max (6 ^ (1 / η₀)) (((2 * C_w) ^ 2 + 1) ^ (1 / (η₀ / 2)))))
  have hP₀_ge2 : 2 ≤ P₀ := le_max_left _ _
  have hP₀_pos : 0 < P₀ := by linarith
  let C_small : ℝ := 2 * P₀ ^ (3 / 2 : ℝ)
  let C_big : ℝ := max (C_E + C_poiss + C_prune + C_small) C_main
  refine ⟨C_big, by positivity, fun P hP w hw _ α hα ↦ ?_⟩
  have hPp : 0 < P := zero_lt_one.trans_le hP
  by_cases hP_large : P₀ ≤ P
  · have hP2 : 2 ≤ P := hP₀_ge2.trans hP_large
    have hP_thresh : 4 * C_w * P ^ (-η₀ / 4) ≤ 1 := by
      have h1 : (4 * C_w) ^ (4 / η₀) ≤ P :=
        hP_large.trans' ((le_max_left _ _).trans (le_max_right _ _))
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ η₀ / 4)
      rw [← Real.rpow_mul (by positivity),
        show (4 / η₀) * (η₀ / 4) = 1 by field_simp [hη₀_pos.ne'], Real.rpow_one] at h2
      rwa [show -η₀ / 4 = -(η₀ / 4) by ring, Real.rpow_neg hPp.le,
        ← div_eq_mul_inv, div_le_one (by positivity)]
    have hP_half : 6 ≤ P ^ η₀ := by
      have h1 : (6 : ℝ) ^ (1 / η₀) ≤ P :=
        hP_large.trans' ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have h2 := Real.rpow_le_rpow (by positivity) h1 hη₀_pos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hη₀_pos.ne', Real.rpow_one] at h2
    have hP_eta_eps : (2 * C_w) ^ 2 * P ^ (8 * ε₀ - η₀) ≤ 1 := by
      have h1 : ((2 * C_w) ^ 2 + 1) ^ (1 / (η₀ / 2)) ≤ P :=
        hP_large.trans' ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ η₀ / 2)
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt (by positivity)),
        Real.rpow_one] at h2
      have h3 : (2 * C_w) ^ 2 ≤ P ^ (η₀ / 2) := by linarith
      have h4 : P ^ (8 * ε₀ - η₀) ≤ P ^ (-(η₀ / 2)) :=
        Real.rpow_le_rpow_of_exponent_le hP (by linarith)
      rw [Real.rpow_neg hPp.le] at h4
      have h5 : (2 * C_w) ^ 2 * (P ^ (η₀ / 2))⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h3
      exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans h5
    obtain ⟨q, hq1, _, hq_le⟩ := exists_minorArc_global_approx hP hα
    let S_all := w.divisors.filter (fun d : ℕ ↦ Squarefree d ∧ (d : ℝ) ≤ Real.sqrt P)
    let S_E := S_all.filter (fun d : ℕ ↦
      ‖cubicDiffRawSum (P / d) (Real.sqrt P / d) (α * (d : ℝ) ^ 3)‖ ≤
        P ^ (1 + η₀) / (coprimePart d q : ℝ))
    let S_D := S_all.filter (fun d : ℕ ↦
      P ^ (1 + η₀) / (coprimePart d q : ℝ) <
        ‖cubicDiffRawSum (P / d) (Real.sqrt P / d) (α * (d : ℝ) ^ 3)‖)
    let R₁ : ℕ → ℝ := fun d ↦ P ^ (3 / 2 + η₀) * (Nat.gcd d q : ℝ) / (coprimePart d q : ℝ)
    have hR₁_ge1 : ∀ d ∈ S_all, 1 ≤ R₁ d := fun d hd ↦ by
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
      have hdq_le_sqrt : (coprimePart d q : ℝ) ≤ Real.sqrt P :=
        (Nat.cast_le.mpr (coprimePart_le_self d q)).trans (Finset.mem_filter.mp hd).2.2
      have hg_ge1 : (1 : ℝ) ≤ Nat.gcd d q := Nat.one_le_cast.mpr (Nat.gcd_pos_of_pos_left q hd1)
      have hP12 : Real.sqrt P ≤ P ^ (3 / 2 + η₀) :=
        Real.sqrt_eq_rpow P ▸ Real.rpow_le_rpow_of_exponent_le hP (by linarith)
      dsimp [R₁]; rw [le_div_iff₀ (Nat.cast_pos.mpr (coprimePart_pos_of_pos hd1 q))]
      have h1 : (coprimePart d q : ℝ) ≤ P ^ (3 / 2 + η₀) := hdq_le_sqrt.trans hP12
      nlinarith [show 0 ≤ P ^ (3 / 2 + η₀) by positivity]
    let approxOf : ℕ → ℕ × ℤ := fun d ↦
      if hd : d ∈ S_D then
        have hN_pos : 0 < ⌊R₁ d⌋₊ := Nat.floor_pos.mpr (hR₁_ge1 d (Finset.mem_filter.mp hd).1)
        let rat := Classical.choose (Real.exists_rat_abs_sub_le_and_den_le (α * (d : ℝ) ^ 3) hN_pos)
        (rat.den, rat.num)
      else (1, 0)
    let r_d : ℕ → ℕ := fun d ↦ (approxOf d).1; let b_d : ℕ → ℤ := fun d ↦ (approxOf d).2
    have happrox_prop : ∀ d ∈ S_D,
        1 ≤ r_d d ∧ (r_d d : ℝ) ≤ R₁ d ∧ Nat.Coprime (b_d d).natAbs (r_d d) ∧
          |α * (d : ℝ) ^ 3 - (b_d d : ℝ) / (r_d d : ℝ)| ≤ (r_d d : ℝ)⁻¹ * (R₁ d)⁻¹ ∧
          |(r_d d : ℝ) * (α * (d : ℝ) ^ 3) - (b_d d : ℝ)| ≤ (r_d d : ℝ)⁻¹ := fun d hd ↦ by
      have hS := Finset.mem_filter.mp hd
      have hN_pos : 0 < ⌊R₁ d⌋₊ := Nat.floor_pos.mpr (hR₁_ge1 d hS.1)
      have hspec := Classical.choose_spec
        (Real.exists_rat_abs_sub_le_and_den_le (α * (d : ℝ) ^ 3) hN_pos)
      set rat := Classical.choose
        (Real.exists_rat_abs_sub_le_and_den_le (α * (d : ℝ) ^ 3) hN_pos)
      have hrd_eq : r_d d = rat.den := by dsimp [r_d, approxOf]; rw [dite_eq_left hd]
      have hbd_eq : b_d d = rat.num := by dsimp [b_d, approxOf]; rw [dite_eq_left hd]
      rw [hrd_eq, hbd_eq]
      have hrp : (0 : ℝ) < rat.den := Nat.cast_pos.mpr rat.pos
      have hr_le : (rat.den : ℝ) ≤ R₁ d :=
        (Nat.cast_le.mpr hspec.2).trans (Nat.floor_le (by linarith [hR₁_ge1 d hS.1]))
      have hR₁_lt : R₁ d < (⌊R₁ d⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (R₁ d)
      have hR₁_pos : 0 < R₁ d := by linarith [hR₁_ge1 d hS.1]
      have hdiff1 : |α * (d : ℝ) ^ 3 - (rat.num : ℝ) / (rat.den : ℝ)| ≤
          (rat.den : ℝ)⁻¹ * (R₁ d)⁻¹ := by
        have h1 : |α * (d : ℝ) ^ 3 - (rat : ℝ)| ≤ ((rat.den : ℝ) * ((⌊R₁ d⌋₊ : ℝ) + 1))⁻¹ := by
          simpa only [one_div, mul_comm ((⌊R₁ d⌋₊ : ℝ) + 1) (rat.den : ℝ)] using hspec.1
        rw [Rat.cast_def] at h1
        refine h1.trans ?_
        rw [mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hR₁_pos hR₁_lt.le) (by positivity)
      have hdiff2 : |(rat.den : ℝ) * (α * (d : ℝ) ^ 3) - (rat.num : ℝ)| ≤ 1 / (rat.den : ℝ) := by
        have hmul : |(rat.den : ℝ) * (α * (d : ℝ) ^ 3) - (rat.num : ℝ)| =
            (rat.den : ℝ) * |α * (d : ℝ) ^ 3 - (rat.num : ℝ) / (rat.den : ℝ)| := by
          rw [show (rat.den : ℝ) * (α * (d : ℝ) ^ 3) - (rat.num : ℝ) =
              (rat.den : ℝ) * (α * (d : ℝ) ^ 3 - (rat.num : ℝ) / (rat.den : ℝ)) by
              field_simp [hrp.ne'],
            abs_mul, abs_of_pos hrp]
        rw [hmul, one_div]
        calc (rat.den : ℝ) * |α * (d : ℝ) ^ 3 - (rat.num : ℝ) / (rat.den : ℝ)|
            ≤ (rat.den : ℝ) * ((rat.den : ℝ)⁻¹ * (R₁ d)⁻¹) :=
              mul_le_mul_of_nonneg_left hdiff1 hrp.le
          _ = (R₁ d)⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ hrp.ne', one_mul]
          _ ≤ (rat.den : ℝ)⁻¹ := inv_anti₀ hrp hr_le
      exact ⟨rat.pos, hr_le, rat.reduced, hdiff1, by simpa only [one_div] using hdiff2⟩
    have hD_weyl : ∀ d ∈ S_D,
        (r_d d : ℝ) ≤ (2 * C_w) ^ 2 * P ^ (1 - 2 * η₀ + 8 * ε₀) * (d : ℝ) ^ (-4 : ℝ) *
          (coprimePart d q : ℝ) ^ 2 := by
      intro d hd
      obtain ⟨hS_mem, hG_gt⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdw, hsq, hd_sqrt⟩ := Finset.mem_filter.mp hS_mem
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hdw
      obtain ⟨hr1, hr_le_R1, hcop, _, hr_weyl_in⟩ := happrox_prop d hd
      have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
      have hY1 : 1 ≤ Real.sqrt P / d := (le_div_iff₀ hdp).mpr (by linarith)
      have hYX : Real.sqrt P / d ≤ P / d :=
        div_le_div_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hPp.le, by nlinarith⟩) hdp.le
      have hW := hWeyl (P / d) (Real.sqrt P / d) (α * (d : ℝ) ^ 3) (b_d d) (r_d d)
        hY1 hYX hr1 hcop (by simpa only [one_div] using hr_weyl_in)
      exact weyl_reduction_of_large_G hP hη₀_pos hη₀_le1 hε₀_pos hε₀_le_eta hC_w hd1 hd_sqrt hr1
        hr_le_R1 hP_thresh (hG_gt.trans_le hW)
    have hF_split :
        ‖cubicDiffWeylSum P (Real.sqrt P) w α‖ ≤
          ∑ d ∈ S_E, ‖cubicDiffRawSum (P / d) (Real.sqrt P / d) (α * (d : ℝ) ^ 3)‖ +
          ∑ d ∈ S_D, ‖cubicDiffRawSum (P / d) (Real.sqrt P / d) (α * (d : ℝ) ^ 3)‖ := by
      rw [cubicDiffWeylSum_eq_sum_squarefree_le_sqrt hPp.le hw α]
      have hmu_norm : ∀ d : ℕ, ‖(μ d : ℂ)‖ ≤ 1 := fun d ↦ by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      have htri :
          ‖∑ d ∈ S_all, (μ d : ℂ) * cubicDiffRawSum (P / d) (Real.sqrt P / d) (α * (d : ℝ) ^ 3)‖ ≤
            ∑ d ∈ S_all, ‖cubicDiffRawSum (P / d) (Real.sqrt P / d) (α * (d : ℝ) ^ 3)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hmu_norm d) (norm_nonneg _)).trans_eq (one_mul _)
      refine htri.trans_eq ?_
      rw [← Finset.sum_filter_add_sum_filter_not S_all
        (fun d : ℕ ↦ ‖cubicDiffRawSum (P / d) (Real.sqrt P / d) (α * (d : ℝ) ^ 3)‖ ≤
          P ^ (1 + η₀) / (coprimePart d q : ℝ))]
      congr 2; ext d; simp only [S_D, Finset.mem_filter, not_le]
    have hE_sum :
        ∑ d ∈ S_E, ‖cubicDiffRawSum (P / d) (Real.sqrt P / d) (α * (d : ℝ) ^ 3)‖ ≤
          C_E * P ^ (1 + 2 * η) := by
      have h1 :
          ∑ d ∈ S_E, ‖cubicDiffRawSum (P / d) (Real.sqrt P / d) (α * (d : ℝ) ^ 3)‖ ≤
            P ^ (1 + η₀) * ∑ d ∈ S_all, ((coprimePart d q : ℝ))⁻¹ := by
        calc ∑ d ∈ S_E, ‖cubicDiffRawSum (P / d) (Real.sqrt P / d) (α * (d : ℝ) ^ 3)‖
            ≤ ∑ d ∈ S_E, P ^ (1 + η₀) / (coprimePart d q : ℝ) :=
              Finset.sum_le_sum fun d hd ↦ (Finset.mem_filter.mp hd).2
          _ ≤ ∑ d ∈ S_all, P ^ (1 + η₀) / (coprimePart d q : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
                positivity
          _ = P ^ (1 + η₀) * ∑ d ∈ S_all, ((coprimePart d q : ℝ))⁻¹ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ div_eq_mul_inv _ _
      have h2 :=
        sum_divisors_inv_coprimePart_le_rpow hP hw hq1 hq_le (show 0 < η₀ / 8 by positivity)
      have hP_exp : P ^ (1 + η₀) * P ^ (2 * (η₀ / 8)) ≤ P ^ (1 + 2 * η) := by
        rw [← Real.rpow_add hPp]; exact Real.rpow_le_rpow_of_exponent_le hP (by linarith)
      calc ∑ d ∈ S_E, ‖cubicDiffRawSum (P / d) (Real.sqrt P / d) (α * (d : ℝ) ^ 3)‖
          ≤ P ^ (1 + η₀) * (C_E * P ^ (2 * (η₀ / 8))) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = C_E * (P ^ (1 + η₀) * P ^ (2 * (η₀ / 8))) := by ring
        _ ≤ C_E * P ^ (1 + 2 * η) := mul_le_mul_of_nonneg_left hP_exp (by dsimp [C_E]; positivity)
    let M_term : ℕ → ℝ := fun d ↦
      4 * Real.sqrt 3 * (P / d) *
        ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
          (r_d d : ℝ) ^ (-(1 / 2 : ℝ)) * (Nat.gcd (r_d d) h : ℝ) ^ (1 / 2 : ℝ) /
            (1 + (P / d) ^ 2 * (h : ℝ) * |α * (d : ℝ) ^ 3 - (b_d d : ℝ) / (r_d d : ℝ)|)
    let E_term : ℕ → ℝ := fun d ↦
      2 * C_quadWeyl * Real.sqrt 3 * (1 + 2 / ε₀) * Nat.divisorRpowBoundConst (ε₀ / 2) *
        Real.sqrt ((2 * C_w) ^ 2 + 12) * P ^ (1 - η₀ / 2 + ε₀) * (d : ℝ) ^ (-(7 / 4 : ℝ))
    have hD_step :
        ∑ d ∈ S_D, ‖cubicDiffRawSum (P / d) (Real.sqrt P / d) (α * (d : ℝ) ^ 3)‖ ≤
          ∑ d ∈ S_D, M_term d + ∑ d ∈ S_D, E_term d := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      obtain ⟨hS_mem, _⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdw, _, _⟩ := Finset.mem_filter.mp hS_mem
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hdw
      obtain ⟨hr1, _, hcop, hr_approx, _⟩ := happrox_prop d hd
      exact cubicDiffRawSum_approx_step hP2 hη₀_pos hη₀_le1 hε₀_pos hε₀_le_eta hd1
        hr1 hcop hr_approx (hD_weyl d hd) hP_half hP_eta_eps
    have hD_err : ∑ d ∈ S_D, E_term d ≤ C_poiss * P ^ (1 + 2 * η) := by
      let B₀ : ℝ :=
        2 * C_quadWeyl * Real.sqrt 3 * (1 + 2 / ε₀) * Nat.divisorRpowBoundConst (ε₀ / 2) *
          Real.sqrt ((2 * C_w) ^ 2 + 12)
      have hB₀_nn : 0 ≤ B₀ := by dsimp [B₀]; positivity
      have hsub_w : S_D ⊆ Finset.Icc 1 w := fun d hd ↦ by
        have hdw := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdw,
          Nat.le_of_dvd hw (Nat.mem_divisors.mp hdw).1⟩
      have hd_inv : ∀ d ∈ Finset.Icc 1 w, (d : ℝ) ^ (-(7 / 4 : ℝ)) ≤ 1 / ((d : ℝ) * Real.sqrt d) :=
        fun d hd ↦ by
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
          have hdR1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd1
          rw [one_div, Real.sqrt_eq_rpow,
            show (d : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) = (d : ℝ) ^ (3 / 2 : ℝ) by
              rw [← Real.rpow_one_add' hdp.le (by norm_num)]; congr 1; norm_num,
            ← Real.rpow_neg hdp.le]
          exact Real.rpow_le_rpow_of_exponent_le hdR1 (by norm_num)
      have hsum_d : ∑ d ∈ S_D, (d : ℝ) ^ (-(7 / 4 : ℝ)) ≤ 3 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_w fun _ _ _ ↦ by positivity).trans
          ((Finset.sum_le_sum hd_inv).trans (Real.sum_Icc_one_inv_mul_sqrt_le w))
      have hP_exp : P ^ (1 - η₀ / 2 + ε₀) ≤ P ^ (1 + 2 * η) :=
        Real.rpow_le_rpow_of_exponent_le hP (by linarith)
      calc ∑ d ∈ S_D, E_term d
          = B₀ * P ^ (1 - η₀ / 2 + ε₀) * ∑ d ∈ S_D, (d : ℝ) ^ (-(7 / 4 : ℝ)) := by
            rw [Finset.mul_sum]
        _ ≤ B₀ * P ^ (1 - η₀ / 2 + ε₀) * 3 := mul_le_mul_of_nonneg_left hsum_d (by positivity)
        _ = C_poiss * P ^ (1 - η₀ / 2 + ε₀) := by dsimp [C_poiss, B₀]; ring
        _ ≤ C_poiss * P ^ (1 + 2 * η) :=
            mul_le_mul_of_nonneg_left hP_exp (by dsimp [C_poiss]; positivity)
    have hM_bound : ∀ d ∈ S_D,
        M_term d ≤ C_main * Real.sqrt P * P ^ (1 + ε₀) *
          ((r_d d : ℝ) ^ (-(1 / 2 : ℝ)) / (d : ℝ) ^ 2 *
            (1 + Real.sqrt P * P ^ 2 * |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)|)⁻¹) := by
      intro d hd
      obtain ⟨hS_mem, _⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdw, _, hd_sqrt⟩ := Finset.mem_filter.mp hS_mem
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hdw
      obtain ⟨hr1, _, _, _, _⟩ := happrox_prop d hd
      have hr_le_P : (r_d d : ℝ) ≤ P :=
        rpow_le_P_of_weyl hP hd1 hP_eta_eps hη₀_pos (hD_weyl d hd)
      exact (main_term_sum_over_h_le hP2 hd1 hd_sqrt hr1 hr_le_P α hε₀_pos).trans_eq (by
        dsimp [C_main])
    let goodPred : ℕ → Prop := fun d ↦
      (r_d d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ 2 *
          (1 + Real.sqrt P * P ^ 2 * |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)|) <
        Real.sqrt P * (coprimePart d q : ℝ) * P ^ (-η)
    let S_D' := S_D.filter goodPred
    let S_D_bad := S_D.filter (fun d : ℕ ↦ ¬ goodPred d)
    have hM_split :
        ∑ d ∈ S_D, M_term d ≤ ∑ d ∈ S_D', M_term d + ∑ d ∈ S_D_bad, M_term d := by
      rw [← Finset.sum_filter_add_sum_filter_not S_D goodPred]
    have hM_bad : ∑ d ∈ S_D_bad, M_term d ≤ C_prune * P ^ (1 + 2 * η) := by
      have hterm : ∀ d ∈ S_D_bad,
          M_term d ≤ C_main * P ^ (1 + ε₀ + η) * (coprimePart d q : ℝ)⁻¹ := by
        intro d hd
        have hd_D := (Finset.mem_filter.mp hd).1
        have hnot := (Finset.mem_filter.mp hd).2
        dsimp [goodPred] at hnot
        push Not at hnot
        have hdw := (Finset.mem_filter.mp (Finset.mem_filter.mp hd_D).1).1
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hdw
        obtain ⟨hr1, _, _, _, _⟩ := happrox_prop d hd_D
        have hrp : (0 : ℝ) < r_d d := Nat.cast_pos.mpr hr1
        have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
        have hdqp : (0 : ℝ) < coprimePart d q := Nat.cast_pos.mpr (coprimePart_pos_of_pos hd1 q)
        have hinv_le :
            (r_d d : ℝ) ^ (-(1 / 2 : ℝ)) / (d : ℝ) ^ 2 *
                (1 + Real.sqrt P * P ^ 2 * |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)|)⁻¹ ≤
              (Real.sqrt P)⁻¹ * P ^ η * (coprimePart d q : ℝ)⁻¹ := by
          have heq1 :
              (r_d d : ℝ) ^ (-(1 / 2 : ℝ)) / (d : ℝ) ^ 2 *
                  (1 + Real.sqrt P * P ^ 2 * |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)|)⁻¹ =
                ((r_d d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ 2 *
                  (1 + Real.sqrt P * P ^ 2 *
                    |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)|))⁻¹ := by
            rw [Real.rpow_neg hrp.le, div_eq_mul_inv, mul_inv, mul_inv]
          have heq2 : (Real.sqrt P * (coprimePart d q : ℝ) * P ^ (-η))⁻¹ =
              (Real.sqrt P)⁻¹ * P ^ η * (coprimePart d q : ℝ)⁻¹ := by
            rw [Real.rpow_neg hPp.le, mul_inv, mul_inv, inv_inv]; ring
          rw [heq1, ← heq2]
          exact inv_anti₀ (by positivity) hnot
        have hH_cancel : Real.sqrt P * (Real.sqrt P)⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.sqrt_pos.mpr hPp).ne'
        have hP_comb : P ^ (1 + ε₀) * P ^ η = P ^ (1 + ε₀ + η) := by rw [← Real.rpow_add hPp]
        calc M_term d
            ≤ C_main * Real.sqrt P * P ^ (1 + ε₀) *
                ((r_d d : ℝ) ^ (-(1 / 2 : ℝ)) / (d : ℝ) ^ 2 *
                  (1 + Real.sqrt P * P ^ 2 * |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)|)⁻¹) :=
              hM_bound d hd_D
          _ ≤ C_main * Real.sqrt P * P ^ (1 + ε₀) *
                ((Real.sqrt P)⁻¹ * P ^ η * (coprimePart d q : ℝ)⁻¹) := by gcongr
          _ = C_main * (Real.sqrt P * (Real.sqrt P)⁻¹) * (P ^ (1 + ε₀) * P ^ η) *
                (coprimePart d q : ℝ)⁻¹ := by ring
          _ = C_main * P ^ (1 + ε₀ + η) * (coprimePart d q : ℝ)⁻¹ := by
              rw [hH_cancel, mul_one, hP_comb]
      have h2 :=
        sum_divisors_inv_coprimePart_le_rpow hP hw hq1 hq_le (show 0 < η₀ / 8 by positivity)
      have hP_exp : P ^ (1 + ε₀ + η) * P ^ (2 * (η₀ / 8)) ≤ P ^ (1 + 2 * η) := by
        rw [← Real.rpow_add hPp]; exact Real.rpow_le_rpow_of_exponent_le hP (by linarith)
      have hsub_all : S_D_bad ⊆ S_all := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      calc ∑ d ∈ S_D_bad, M_term d
          ≤ ∑ d ∈ S_D_bad, C_main * P ^ (1 + ε₀ + η) * (coprimePart d q : ℝ)⁻¹ :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ d ∈ S_all, C_main * P ^ (1 + ε₀ + η) * (coprimePart d q : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun _ _ _ ↦ by positivity
        _ = C_main * P ^ (1 + ε₀ + η) * ∑ d ∈ S_all, ((coprimePart d q : ℝ))⁻¹ := by
            rw [Finset.mul_sum]
        _ ≤ C_main * P ^ (1 + ε₀ + η) * (C_E * P ^ (2 * (η₀ / 8))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = C_prune * (P ^ (1 + ε₀ + η) * P ^ (2 * (η₀ / 8))) := by dsimp [C_prune]; ring
        _ ≤ C_prune * P ^ (1 + 2 * η) :=
            mul_le_mul_of_nonneg_left hP_exp (by dsimp [C_prune, C_main, C_E]; positivity)
    have hD'_sub : S_D' ⊆ minorDaggerSet P η w q r_d b_d α ∪
        minorDdoubleDaggerSet P η w q r_d b_d α := by
      intro d hd
      obtain ⟨hd_D, hlt⟩ := Finset.mem_filter.mp hd
      obtain ⟨hS_mem, _⟩ := Finset.mem_filter.mp hd_D
      obtain ⟨hdw, hsq, hd_sqrt⟩ := Finset.mem_filter.mp hS_mem
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hdw
      obtain ⟨hr1, _, hcop, _, _⟩ := happrox_prop d hd_D
      have hgood := isMinorGoodDivisor_of_not_713 hP hsq hd1 hd_sqrt hr1 hcop hlt
      rcases le_or_gt ((coprimePart d q : ℝ) ^ 2 * (d : ℝ)⁻¹)
          ((Nat.gcd (b_d d).natAbs (d ^ 3) : ℝ) * P ^ (1 / 4 : ℝ)) with hle | hgt
      · exact Finset.mem_union_left _ (mem_minorDaggerSet_iff.mpr ⟨hdw, hgood, hle⟩)
      · exact Finset.mem_union_right _ (mem_minorDdoubleDaggerSet_iff.mpr ⟨hdw, hgood, hgt⟩)
    have hD'_disj : Disjoint (minorDaggerSet P η w q r_d b_d α)
        (minorDdoubleDaggerSet P η w q r_d b_d α) := by
      rw [Finset.disjoint_left]; intro d hd1 hd2
      have h1 := (mem_minorDaggerSet_iff.mp hd1).2.2
      have h2 := (mem_minorDdoubleDaggerSet_iff.mp hd2).2.2
      linarith
    have hdag_nn := minorSumDagger_nonneg P η w q r_d b_d α
    have hddag_nn := minorSumDdoubleDagger_nonneg P η w q r_d b_d α
    have hM_good :
        ∑ d ∈ S_D', M_term d ≤
          C_main * (Real.sqrt P * P ^ (1 + ε) *
            (minorSumDagger P η w q r_d b_d α + minorSumDdoubleDagger P η w q r_d b_d α)) := by
      let wterm : ℕ → ℝ := fun d ↦
        (r_d d : ℝ) ^ (-(1 / 2 : ℝ)) / (d : ℝ) ^ 2 *
          (1 + Real.sqrt P * P ^ 2 * |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)|)⁻¹
      have hsum_w :
          ∑ d ∈ S_D', M_term d ≤
            C_main * (Real.sqrt P * P ^ (1 + ε₀) * ∑ d ∈ S_D', wterm d) := by
        calc ∑ d ∈ S_D', M_term d
            ≤ ∑ d ∈ S_D', C_main * Real.sqrt P * P ^ (1 + ε₀) * wterm d :=
              Finset.sum_le_sum fun d hd ↦ hM_bound d (Finset.mem_filter.mp hd).1
          _ = C_main * Real.sqrt P * P ^ (1 + ε₀) * ∑ d ∈ S_D', wterm d := by
              rw [← Finset.mul_sum]
          _ = C_main * (Real.sqrt P * P ^ (1 + ε₀) * ∑ d ∈ S_D', wterm d) := by ring
      have hsub_sum :
          ∑ d ∈ S_D', wterm d ≤
            minorSumDagger P η w q r_d b_d α + minorSumDdoubleDagger P η w q r_d b_d α := by
        rw [minorSumDagger_def, minorSumDdoubleDagger_def, ← Finset.sum_union hD'_disj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hD'_sub fun _ _ _ ↦ by dsimp [wterm]; positivity
      have hP_eps : P ^ (1 + ε₀) ≤ P ^ (1 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hP (by linarith)
      calc ∑ d ∈ S_D', M_term d
          ≤ C_main * (Real.sqrt P * P ^ (1 + ε₀) *
              (minorSumDagger P η w q r_d b_d α + minorSumDdoubleDagger P η w q r_d b_d α)) :=
            hsum_w.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsub_sum (by positivity)) (by positivity))
        _ ≤ C_main * (Real.sqrt P * P ^ (1 + ε) *
              (minorSumDagger P η w q r_d b_d α + minorSumDdoubleDagger P η w q r_d b_d α)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hP_eps (Real.sqrt_nonneg P))
              (add_nonneg hdag_nn hddag_nn)) (by dsimp [C_main]; positivity)
    refine ⟨q, r_d, b_d, ?_⟩
    have hsum_nn : 0 ≤ Real.sqrt P * P ^ (1 + ε) *
        (minorSumDagger P η w q r_d b_d α + minorSumDdoubleDagger P η w q r_d b_d α) := by
      positivity
    have htotal :
        ‖cubicDiffWeylSum P (Real.sqrt P) w α‖ ≤
          (C_E + C_poiss + C_prune) * P ^ (1 + 2 * η) +
            C_main * (Real.sqrt P * P ^ (1 + ε) *
              (minorSumDagger P η w q r_d b_d α + minorSumDdoubleDagger P η w q r_d b_d α)) := by
      linarith
    have hC1 : C_E + C_poiss + C_prune ≤ C_big := by
      have hmax := le_max_left (C_E + C_poiss + C_prune + C_small) C_main
      dsimp [C_big]
      linarith [show 0 ≤ C_small by dsimp [C_small]; positivity]
    have hC2 : C_main ≤ C_big := le_max_right _ _
    calc ‖cubicDiffWeylSum P (Real.sqrt P) w α‖
        ≤ C_big * P ^ (1 + 2 * η) +
            C_big * (Real.sqrt P * P ^ (1 + ε) *
              (minorSumDagger P η w q r_d b_d α + minorSumDdoubleDagger P η w q r_d b_d α)) :=
          htotal.trans (add_le_add (mul_le_mul_of_nonneg_right hC1 (by positivity))
            (mul_le_mul_of_nonneg_right hC2 hsum_nn))
      _ = C_big * (P ^ (1 + 2 * η) + Real.sqrt P * P ^ (1 + ε) *
            (minorSumDagger P η w q r_d b_d α + minorSumDdoubleDagger P η w q r_d b_d α)) := by
          ring
  · have hP_lt : P < P₀ := lt_of_not_ge hP_large
    refine ⟨1, fun _ ↦ 1, fun _ ↦ 0, ?_⟩
    have htriv := norm_cubicDiffWeylSum_le_trivial hPp.le (Real.sqrt_nonneg P) w α
    have hP32_le : Real.sqrt P * P ≤ P₀ ^ (3 / 2 : ℝ) :=
      (by rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hPp.ne']; congr 1; norm_num :
        Real.sqrt P * P = P ^ (3 / 2 : ℝ)).trans_le
        (Real.rpow_le_rpow hPp.le hP_lt.le (by norm_num))
    have hP_ge1 : 1 ≤ P ^ (1 + 2 * η) := Real.one_le_rpow hP (by positivity)
    have htriv2 : ‖cubicDiffWeylSum P (Real.sqrt P) w α‖ ≤ C_small * P ^ (1 + 2 * η) :=
      (by linarith : ‖cubicDiffWeylSum P (Real.sqrt P) w α‖ ≤ C_small * 1).trans
        (mul_le_mul_of_nonneg_left hP_ge1 (by dsimp [C_small]; positivity))
    have hC_small_le : C_small ≤ C_big := by
      have hmax := le_max_left (C_E + C_poiss + C_prune + C_small) C_main
      dsimp [C_big]; linarith [show 0 ≤ C_E + C_poiss + C_prune by
        dsimp [C_E, C_poiss, C_prune, C_main]; positivity]
    have hsum_nn : 0 ≤ Real.sqrt P * P ^ (1 + ε) *
        (minorSumDagger P η w 1 (fun _ ↦ 1) (fun _ ↦ 0) α +
          minorSumDdoubleDagger P η w 1 (fun _ ↦ 1) (fun _ ↦ 0) α) :=
      mul_nonneg (by positivity) (add_nonneg (minorSumDagger_nonneg _ _ _ _ _ _ _)
        (minorSumDdoubleDagger_nonneg _ _ _ _ _ _ _))
    exact (htriv2.trans (mul_le_mul_of_nonneg_right hC_small_le (by positivity))).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hsum_nn) (by positivity))

/-- Uniform minor-arc bound on the differenced cubic Weyl sum $F_w(\alpha)$:
for every $\varepsilon > 0$ there exists $C > 0$ such that
$\|F_w(\alpha)\| \le C P^{1 + \varepsilon}$ uniformly for all $P \ge 1$, $w \ge 1$, and
$\alpha \in \mathfrak{m}$ with $H = \sqrt{P}$. -/
theorem norm_cubicDiffWeylSum_minorArcs_le :
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ P ≥ (1 : ℝ), ∀ w ≥ 1,
      ∀ α ∈ cubeMinorArcs P (Real.sqrt P),
        ‖cubicDiffWeylSum P (Real.sqrt P) w α‖ ≤ C * P ^ (1 + ε) :=
  norm_cubicDiffWeylSum_minorArcs_of_L73 norm_cubicDiffWeylSum_minorArcs_reduction

end Papers.arxiv_2409_16795
