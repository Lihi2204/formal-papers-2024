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

public import Papers.arxiv_2409_16795.MomentDefs

import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Pruned Major-Arc Mean-Square Bound via Ramanujan Sums

This module formalizes the pruned major-arc pruning bound
$$\int_0^1 \Xi(\alpha) |Z(\alpha)|^2\,d\alpha \ll (H P^2)^{\varepsilon - 1} (P Z + Z^2)$$
used in Section 8 of Jörg Brüdern and Simon L. Rydin Myerson, *"Expander estimates for cubes"*
(`arXiv:2409.16795`), proved via arcwise translation, coprime exponential sum bounds in terms of
Ramanujan sums, and divisor-weighted gcd summation.

## Main declarations

- `Papers.«arxiv-2409.16795».intervalIntegrable_xiWeight_mul_normSq`: interval integrability of
  $\alpha \mapsto \Xi(\alpha) |Z(\alpha)|^2$ on $[0, 1]$ for $P \ge 1296$.
- `Papers.«arxiv-2409.16795».integral_xiWeight_mul_normSq_charPolySet_le`: pruned major-arc
  mean-square bound $\int_0^1 \Xi(\alpha) |Z(\alpha)|^2\,d\alpha \ll (H P^2)^{\varepsilon - 1}
  (P Z + Z^2)$ at $P = N^{2/5}$ and $H = \sqrt{P}$.

## Source correspondence

- `expander-accepted-arxiv.tex` (`\cite[Lemma 2]{B89}`,
  lines 1057–1059): `intervalIntegrable_xiWeight_mul_normSq`,
  `integral_xiWeight_mul_normSq_charPolySet_le`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open CircleMethod Finset Filter MeasureTheory
open scoped ArithmeticFunction.Moebius

/-! ### Auxiliary integration and Ramanujan-sum estimates -/

private lemma rpow_two_fifths_pow_five_halves {N : ℕ} (hN : 1 ≤ N) :
    ((N : ℝ) ^ (2 / 5 : ℝ)) ^ (5 / 2 : ℝ) = (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; rw [← Real.rpow_mul hN_pos.le]; norm_num

private lemma one_le_rpow_two_fifths {N : ℕ} (hN : 1 ≤ N) : (1 : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) :=
  Real.one_le_rpow (Nat.one_le_cast.mpr hN) (by norm_num)

private lemma sqrt_mul_sq_eq_rpow {P : ℝ} (hP : 0 < P) :
    Real.sqrt P * P ^ 2 = P ^ (5 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast P 2, ← Real.rpow_add hP]; congr 1; norm_num

private lemma intervalIntegrable_finset_sum_ab {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun α : ℝ ↦ ∑ i ∈ s, f i α) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      simp only [Finset.sum_insert hx]; exact (hf x (Finset.mem_insert_self x s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_ab {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ α in a..b, ∑ i ∈ s, f i α) = ∑ i ∈ s, ∫ α in a..b, f i α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
        (intervalIntegrable_finset_sum_ab s f a b fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_one_add_mul_abs_inv_le {A δ : ℝ} (hA : 0 < A) (hδ : 0 ≤ δ) :
    ∫ β in (-δ)..δ, (1 + A * |β|)⁻¹ ≤ 2 * A⁻¹ * Real.log (1 + A * δ) := by
  have hcont : Continuous (fun β : ℝ ↦ (1 + A * |β|)⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun β ↦ by linarith [show 0 ≤ A * |β| by positivity]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hcont.intervalIntegrable (-δ) 0) (hcont.intervalIntegrable 0 δ),
    show ∫ β in (-δ)..0, (1 + A * |β|)⁻¹ = ∫ β in (0 : ℝ)..δ, (1 + A * |β|)⁻¹ by
      simpa [abs_neg] using (intervalIntegral.integral_comp_neg
        (fun β : ℝ ↦ (1 + A * |β|)⁻¹) (a := (0 : ℝ)) (b := δ)).symm, ← two_mul,
    intervalIntegral.integral_congr (fun β hβ ↦ by
      rw [Set.uIcc_of_le hδ] at hβ; dsimp only; rw [abs_of_nonneg hβ.1] :
        Set.EqOn (fun β : ℝ ↦ (1 + A * |β|)⁻¹) (fun β : ℝ ↦ (1 + A * β)⁻¹) (Set.uIcc 0 δ))]
  have hderiv : ∀ β ∈ Set.uIcc 0 δ,
      HasDerivAt (fun t : ℝ ↦ A⁻¹ * Real.log (1 + A * t)) ((1 + A * β)⁻¹) β := fun β hβ ↦ by
    rw [Set.uIcc_of_le hδ] at hβ; have hpos : 0 < 1 + A * β := by nlinarith [hβ.1]
    have hc : HasDerivAt (fun t : ℝ ↦ Real.log (1 + A * t)) ((1 + A * β)⁻¹ * A) β :=
      (Real.hasDerivAt_log hpos.ne').comp (h := fun t : ℝ ↦ 1 + A * t) β
        (by simpa using ((hasDerivAt_id β).const_mul A).const_add 1)
    convert hc.const_mul A⁻¹ using 1; field_simp [hA.ne', hpos.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (ContinuousOn.intervalIntegrable fun β hβ ↦ by
    rw [Set.uIcc_of_le hδ] at hβ; have hpos : 0 < 1 + A * β := by nlinarith [hβ.1]
    exact ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.inv₀
      hpos.ne').continuousWithinAt)]
  simp only [mul_zero, add_zero, Real.log_one, sub_zero]; ring_nf; exact le_rfl

private lemma norm_sum_coprime_stdExp_div_le {q : ℕ} (hq : 1 ≤ q) (m : ℤ) :
    ‖∑ a ∈ (Finset.Icc 0 q).filter (Nat.Coprime · q),
        CircleMethod.stdExp ((a : ℝ) * (m : ℝ) / (q : ℝ))‖ ≤
      2 * |(ZMod.intRamanujanSum q m : ℝ)| := by
  let q_nz : NeZero q := ⟨by omega⟩; by_cases hq1 : q = 1
  · subst hq1; have hset : (Finset.Icc 0 1).filter (Nat.Coprime · 1) = {0, 1} := by decide
    rw [hset, Finset.sum_pair (by decide), ZMod.intRamanujanSum_one_left]
    simp only [Nat.cast_zero, zero_mul, CircleMethod.stdExp_zero, Nat.cast_one, one_mul,
      div_one, CircleMethod.stdExp_intCast, Int.cast_one, abs_one]
    exact (norm_add_le (1 : ℂ) 1).trans (by norm_num)
  · have hset :
        (Finset.Icc 0 q).filter (Nat.Coprime · q) = (Finset.range q).filter (Nat.Coprime · q) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      refine ⟨fun ⟨⟨_, haq⟩, hcop⟩ ↦ ⟨?_, hcop⟩, fun ⟨haq, hcop⟩ ↦ ⟨⟨Nat.zero_le a, haq.le⟩, hcop⟩⟩
      rcases eq_or_lt_of_le haq with rfl | hlt
      · exfalso; rw [Nat.coprime_self] at hcop; omega
      · exact hlt
    rw [hset, ← Complex.norm_intCast, ← @ZMod.ramanujanSum_intCast_eq_intRamanujanSum q q_nz m,
      @ZMod.ramanujanSum_eq_sum_coprime q q_nz]
    have hsum_eq : ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
        CircleMethod.stdExp ((a : ℝ) * (m : ℝ) / (q : ℝ)) =
        ∑ x ∈ (Finset.range q).filter (Nat.Coprime · q), ZMod.stdAddChar ((m : ZMod q) *
          (x : ZMod q)) := Finset.sum_congr rfl fun a _ ↦ by
        rw [show (a : ℝ) * (m : ℝ) / (q : ℝ) = (((m * (a : ℤ) : ℤ) : ℝ) / (q : ℝ)) by
          push_cast; ring, CircleMethod.stdExp_div_eq_stdAddChar]; push_cast; rfl
    rw [hsum_eq]; linarith [norm_nonneg (∑ x ∈ (Finset.range q).filter (Nat.Coprime · q),
      ZMod.stdAddChar ((m : ZMod q) * (x : ZMod q)))]

private lemma abs_intRamanujanSum_le {q : ℕ} {m : ℤ} (hm : m ≠ 0) :
    |(ZMod.intRamanujanSum q m : ℝ)| ≤ (Int.gcd m q : ℝ) * ((Int.gcd m q).divisors.card : ℝ) := by
  rw [ZMod.intRamanujanSum_def, Int.cast_sum]
  set g : ℕ := Int.gcd m q; have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_left q hm
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun d hd ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]))
  push_cast; rw [abs_mul, Nat.abs_cast]
  have hd_le : (d : ℝ) ≤ (g : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd hg_pos
    (Nat.dvd_of_mem_divisors hd))
  have hmu_le : |(μ (q / d) : ℝ)| ≤ 1 := by
    by_cases hsq : Squarefree (q / d)
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast; simp
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
  exact (mul_le_mul hd_le hmu_le (abs_nonneg _) (Nat.cast_nonneg g)).trans_eq (mul_one _)

private lemma sum_pruned_gcd_weight_le {ε : ℝ} (hε : 0 < ε) {Q : ℕ} (hQ : 1 ≤ Q) {m : ℤ}
    (hm : m ≠ 0) : ∑ q ∈ Finset.Icc 1 Q, ((4 : ℝ) ^ q.primeFactors.card / (q : ℝ)) *
      |(ZMod.intRamanujanSum q m : ℝ)| ≤
      (Nat.divisorRpowBoundConst (ε / 8)) ^ 4 * (m.natAbs : ℝ) ^ (ε / 2) *
        (Real.log (Q : ℝ) + 1) ^ 4 := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ; set C := Nat.divisorRpowBoundConst (ε / 8)
  have hC_pos : 0 < C := Nat.divisorRpowBoundConst_pos (by positivity)
  have hm_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have hstep1 : ∑ q ∈ Finset.Icc 1 Q,
      ((4 : ℝ) ^ q.primeFactors.card / (q : ℝ)) * |(ZMod.intRamanujanSum q m : ℝ)| ≤
      ∑ g ∈ m.natAbs.divisors, ∑ r ∈ Finset.Icc 1 Q, (g.divisors.card : ℝ) ^ 3 *
        ((r.divisors.card : ℝ) ^ 2 / (r : ℝ)) := by
    have h1 : ∑ q ∈ Finset.Icc 1 Q, ((4 : ℝ) ^ q.primeFactors.card / (q : ℝ)) *
          ((Int.gcd m q : ℝ) * ((Int.gcd m q).divisors.card : ℝ)) =
        ∑ g ∈ m.natAbs.divisors, ∑ q ∈ Finset.Icc 1 Q, if Int.gcd m q = g then
          ((4 : ℝ) ^ q.primeFactors.card / (q : ℝ)) * ((g : ℝ) * (g.divisors.card : ℝ)) else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hg_mem : Int.gcd m q ∈ m.natAbs.divisors :=
        Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr (Int.gcd_dvd_left m q), hm_pos.ne'⟩
      rw [Finset.sum_ite_eq m.natAbs.divisors (Int.gcd m q),
        ite_eq_left_iff.mpr fun h ↦ absurd hg_mem h]
    refine ((Finset.sum_le_sum fun _ _ ↦
      mul_le_mul_of_nonneg_left (abs_intRamanujanSum_le hm) (by positivity)).trans_eq h1).trans
      (Finset.sum_le_sum fun g hg ↦ ?_)
    have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg; have hg_ne : (g : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hg_pos.ne'
    rw [← Finset.sum_filter]
    have hinj : (Finset.Icc 1 Q).filter (fun q : ℕ ↦ Int.gcd m (q : ℤ) = g) ⊆
        (Finset.Icc 1 Q).image (fun r ↦ g * r) := by
      intro q hq; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hq ⊢
      rcases Int.ofNat_dvd.mp (hq.2 ▸ Int.gcd_dvd_right m q) with ⟨r, rfl⟩
      have hr0 : r ≠ 0 := by rintro rfl; simp at hq
      exact ⟨r, ⟨Nat.one_le_iff_ne_zero.mpr hr0,
        (Nat.le_mul_of_pos_left r hg_pos).trans hq.1.2⟩, rfl⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hinj fun _ _ _ ↦ by positivity).trans
      ((Finset.sum_image fun _ _ _ _ h ↦ mul_right_injective₀ hg_pos.ne' h).trans_le
        (Finset.sum_le_sum fun r hr ↦ ?_))
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1; have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
    have h2 : (2 : ℝ) ^ (g * r).primeFactors.card ≤ ((g * r).divisors.card : ℝ) := by
      exact_mod_cast Nat.two_pow_card_primeFactors_le_card_divisors
        (Nat.mul_ne_zero hg_pos.ne' (Nat.one_le_iff_ne_zero.mp hr1))
    have h4_le : (4 : ℝ) ^ (g * r).primeFactors.card ≤
        (g.divisors.card : ℝ) ^ 2 * (r.divisors.card : ℝ) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul, ← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) h2 2).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.card_divisors_mul_le g r) 2)
    exact (by gcongr : ((4 : ℝ) ^ (g * r).primeFactors.card / ((g * r : ℕ) : ℝ)) *
        ((g : ℝ) * (g.divisors.card : ℝ)) ≤
      (((g.divisors.card : ℝ) ^ 2 * (r.divisors.card : ℝ) ^ 2) / ((g * r : ℕ) : ℝ)) *
        ((g : ℝ) * (g.divisors.card : ℝ))).trans_eq
      (by push_cast; field_simp [hg_ne, hr_pos.ne'])
  have hg_sum : ∑ g ∈ m.natAbs.divisors, (g.divisors.card : ℝ) ^ 3 ≤
      C ^ 4 * (m.natAbs : ℝ) ^ (ε / 2) := by
    have hm_tau : (m.natAbs.divisors.card : ℝ) ≤ C * (m.natAbs : ℝ) ^ (ε / 8) :=
      Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (by positivity) m.natAbs
    have h1 : ∑ g ∈ m.natAbs.divisors, (g.divisors.card : ℝ) ^ 3 ≤
        (m.natAbs.divisors.card : ℝ) ^ 4 :=
      (Finset.sum_le_sum fun g hg ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
        (Finset.card_le_card (Nat.divisors_subset_of_dvd hm_pos.ne'
          (Nat.dvd_of_mem_divisors hg)))) 3).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
    exact (h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_tau 4)).trans_eq
      (by rw [mul_pow, ← Real.rpow_natCast ((m.natAbs : ℝ) ^ (ε / 8)) 4,
        ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 2; norm_num; ring)
  have hr_sum : ∑ r ∈ Finset.Icc 1 Q, (r.divisors.card : ℝ) ^ 2 / (r : ℝ) ≤
      (Real.log (Q : ℝ) + 1) ^ 4 := by simpa using Nat.sum_Icc_card_divisors_pow_div_le hQ 2
  refine hstep1.trans ((by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦
    (Finset.mul_sum _ _ _).symm :
    (∑ g ∈ m.natAbs.divisors, ∑ r ∈ Finset.Icc 1 Q, (g.divisors.card : ℝ) ^ 3 *
      ((r.divisors.card : ℝ) ^ 2 / (r : ℝ))) =
    (∑ g ∈ m.natAbs.divisors, (g.divisors.card : ℝ) ^ 3) *
      (∑ r ∈ Finset.Icc 1 Q, (r.divisors.card : ℝ) ^ 2 / (r : ℝ))).trans_le ?_)
  exact ((mul_le_mul hg_sum hr_sum (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (by positivity)).trans_eq (by ring))

private lemma integral_pruned_q_arc_le {P H : ℝ} (hP1 : 1 ≤ P)
    (hHP2 : H * P ^ 2 = P ^ (5 / 2 : ℝ)) (Z : Finset ℕ) {q : ℕ} (hq1 : 1 ≤ q) :
    (∑ a ∈ (Finset.Icc 0 q).filter (Nat.Coprime · q),
      ∫ α in ((a : ℝ) / q - (q : ℝ)⁻¹ * P ^ (-(7 / 4 : ℝ)))..((a : ℝ) / q +
          (q : ℝ)⁻¹ * P ^ (-(7 / 4 : ℝ))),
        (4 : ℝ) ^ q.primeFactors.card * ((q : ℝ) + H * P ^ 2 * |(q : ℝ) * α - (a : ℝ)|)⁻¹ *
          Complex.normSq (charPolySet Z α)) ≤
    4 * ((4 : ℝ) ^ q.primeFactors.card / (q : ℝ)) * (H * P ^ 2)⁻¹ * Real.log (P + 2) *
      ∑ z₁ ∈ Z, ∑ z₂ ∈ Z, |(ZMod.intRamanujanSum q ((z₁ : ℤ) - (z₂ : ℤ)) : ℝ)| := by
  have hP_pos : 0 < P := by linarith
  set HP2 : ℝ := H * P ^ 2; set copA := (Finset.Icc 0 q).filter (Nat.Coprime · q)
  have hHP2_pos : 0 < HP2 := by rw [hHP2]; positivity
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1; set δ : ℝ := (q : ℝ)⁻¹ * P ^ (-(7 / 4 : ℝ))
  have hshift : ∀ a : ℕ, (∫ α in ((a : ℝ) / q - δ)..((a : ℝ) / q + δ),
        (4 : ℝ) ^ q.primeFactors.card * ((q : ℝ) + HP2 * |(q : ℝ) * α - (a : ℝ)|)⁻¹ *
          Complex.normSq (charPolySet Z α)) = ((4 : ℝ) ^ q.primeFactors.card / (q : ℝ)) *
        ∫ β in (-δ)..δ,
          (1 + HP2 * |β|)⁻¹ * Complex.normSq (charPolySet Z ((a : ℝ) / q + β)) := by
    intro a; have hcomp := intervalIntegral.integral_comp_add_left (fun α : ℝ ↦
      (4 : ℝ) ^ q.primeFactors.card * ((q : ℝ) + HP2 * |(q : ℝ) * α - (a : ℝ)|)⁻¹ *
        Complex.normSq (charPolySet Z α)) ((a : ℝ) / q) (a := -δ) (b := δ)
    rw [show (a : ℝ) / q + -δ = (a : ℝ) / q - δ by ring] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun β _ ↦ ?_
    have habs : |(q : ℝ) * ((a : ℝ) / q + β) - (a : ℝ)| = (q : ℝ) * |β| := by
      rw [show (q : ℝ) * ((a : ℝ) / q + β) - (a : ℝ) = (q : ℝ) * β by field_simp [hq_pos.ne']; ring,
        abs_mul, abs_of_pos hq_pos]
    rw [habs, show (q : ℝ) + HP2 * ((q : ℝ) * |β|) = (q : ℝ) * (1 + HP2 * |β|) by ring, mul_inv]
    ring
  have hcont_inv : Continuous (fun β : ℝ ↦ (1 + HP2 * |β|)⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun β ↦ by linarith [show 0 ≤ HP2 * |β| by positivity]
  have hcont_β : ∀ a : ℕ, Continuous
      (fun β : ℝ ↦ (1 + HP2 * |β|)⁻¹ * Complex.normSq (charPolySet Z ((a : ℝ) / q + β))) :=
    fun a ↦ hcont_inv.mul ((continuous_normSq_charPolySet Z).comp
      (continuous_const.add continuous_id))
  simp_rw [hshift]; rw [← Finset.mul_sum,
    ← integral_finset_sum_ab _ _ (-δ) δ fun a _ ↦ (hcont_β a).intervalIntegrable (-δ) δ]
  set S : ℝ := ∑ z₁ ∈ Z, ∑ z₂ ∈ Z, |(ZMod.intRamanujanSum q ((z₁ : ℤ) - (z₂ : ℤ)) : ℝ)|
  have hsum_a_le : ∀ β : ℝ,
      (∑ a ∈ copA, (1 + HP2 * |β|)⁻¹ * Complex.normSq (charPolySet Z ((a : ℝ) / q + β))) ≤
      2 * (1 + HP2 * |β|)⁻¹ * S := by
    intro β; rw [← Finset.mul_sum]
    have hC_eq : ((∑ a ∈ copA, Complex.normSq (charPolySet Z ((a : ℝ) / q + β)) : ℝ) : ℂ) =
        ∑ z₁ ∈ Z, ∑ z₂ ∈ Z, (∑ a ∈ copA,
          CircleMethod.stdExp ((a : ℝ) * (((z₁ : ℤ) - (z₂ : ℤ) : ℤ) : ℝ) / (q : ℝ))) *
          CircleMethod.stdExp (β * (((z₁ : ℤ) - (z₂ : ℤ) : ℤ) : ℝ)) := by
      push_cast; simp_rw [normSq_charPolySet_eq_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← CircleMethod.stdExp_add]; congr 1; push_cast; ring
    have hre_le : (∑ a ∈ copA, Complex.normSq (charPolySet Z ((a : ℝ) / q + β))) ≤
        ‖((∑ a ∈ copA, Complex.normSq (charPolySet Z ((a : ℝ) / q + β)) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)]
    have hsum_le : ∑ z₁ ∈ Z, ∑ z₂ ∈ Z, ‖∑ a ∈ copA,
        CircleMethod.stdExp ((a : ℝ) * (((z₁ : ℤ) - (z₂ : ℤ) : ℤ) : ℝ) / (q : ℝ))‖ ≤ 2 * S := by
      dsimp [S]; simp_rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
        norm_sum_coprime_stdExp_div_le hq1 _
    have hnorm := hre_le.trans (hC_eq ▸ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
      norm_sum_le _ _)).trans ((Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by
        rw [norm_mul, CircleMethod.norm_stdExp, mul_one]).trans hsum_le))
    exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq (by ring)
  have hlog_δ : Real.log (1 + HP2 * δ) ≤ Real.log (P + 2) := by
    refine Real.log_le_log (by positivity) ?_
    have hq_inv : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hq1)
    have h1 : 1 + HP2 * δ ≤ 1 + P ^ (3 / 4 : ℝ) := ((by rw [hHP2] : 1 + HP2 * δ =
        1 + P ^ (5 / 2 : ℝ) * ((q : ℝ)⁻¹ * P ^ (-(7 / 4 : ℝ)))).trans_le
        (by gcongr : 1 + P ^ (5 / 2 : ℝ) * ((q : ℝ)⁻¹ * P ^ (-(7 / 4 : ℝ))) ≤
          1 + P ^ (5 / 2 : ℝ) * (1 * P ^ (-(7 / 4 : ℝ))))).trans_eq
        (by rw [one_mul, ← Real.rpow_add hP_pos]; congr 2; norm_num)
    linarith [(Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one P)]
  have hint_δ : ∫ β in (-δ)..δ, ∑ a ∈ copA,
        (1 + HP2 * |β|)⁻¹ * Complex.normSq (charPolySet Z ((a : ℝ) / q + β)) ≤
      4 * HP2⁻¹ * Real.log (P + 2) * S := by
    have h1 := intervalIntegral.integral_mono_on (neg_le_self (by positivity : 0 ≤ δ))
      (intervalIntegrable_finset_sum_ab _ _ (-δ) δ fun a _ ↦ (hcont_β a).intervalIntegrable (-δ) δ)
      ((hcont_inv.intervalIntegrable (-δ) δ).const_mul _ |>.mul_const _) fun _ _ ↦ hsum_a_le _
    simp_rw [show ∀ β : ℝ, 2 * (1 + HP2 * |β|)⁻¹ * S = (2 * S) * (1 + HP2 * |β|)⁻¹ by
      intro _; ring] at h1
    rw [intervalIntegral.integral_const_mul] at h1
    exact (h1.trans (mul_le_mul_of_nonneg_left
      ((integral_one_add_mul_abs_inv_le hHP2_pos (by positivity)).trans
        (mul_le_mul_of_nonneg_left hlog_δ (by positivity))) (by positivity))).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hint_δ (by positivity)).trans_eq (by ring)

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

/-! ### Pruned major-arc integrability and mean-square pruning bound -/

/-- Interval integrability of $\alpha \mapsto \Xi(\alpha) |Z(\alpha)|^2$ on $[0, 1]$ at
$H = \sqrt{P}$ when $P \ge 1296$. -/
theorem intervalIntegrable_xiWeight_mul_normSq {P : ℝ} (hP1296 : 1296 ≤ P) (Z : Finset ℕ) :
    IntervalIntegrable
      (fun α : ℝ ↦ xiWeight P (Real.sqrt P) α * Complex.normSq (charPolySet Z α)) volume 0 1 := by
  have hP_pos : 0 < P := by linarith
  have hP_ge1 : 1 ≤ P := by linarith
  have hH_gt : 1 / 3 < Real.sqrt P := by linarith [Real.one_le_sqrt.mpr hP_ge1]
  set Q : ℕ := ⌊P ^ (3 / 4 : ℝ)⌋₊
  let f : ℕ → ℕ → ℝ → ℝ := fun q a t ↦ (4 : ℝ) ^ q.primeFactors.card *
    ((q : ℝ) + Real.sqrt P * P ^ 2 * |(q : ℝ) * t - (a : ℝ)|)⁻¹ * Complex.normSq (charPolySet Z t)
  have hq_le_P : ∀ {q : ℕ}, q ∈ Finset.Icc 1 Q → q ∈ Finset.Icc 1 ⌊P⌋₊ := fun {q} hq ↦ by
    rw [Finset.mem_Icc] at hq ⊢; exact ⟨hq.1, (Nat.le_floor_iff hP_pos.le).mpr
      ((Nat.cast_le.mpr hq.2).trans ((Nat.floor_le (by positivity)).trans
        (Real.rpow_le_self_of_one_le hP_ge1 (by norm_num))))⟩
  have heq_sum : (fun α : ℝ ↦ xiWeight P (Real.sqrt P) α * Complex.normSq (charPolySet Z α)) =
      fun α ↦ ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 0 q).filter (Nat.Coprime · q),
        (prunedMajorArc P q a).indicator (f q a) α := by
    ext α; by_cases hex : ∃ q ∈ Finset.Icc 1 Q,
        ∃ a ∈ (Finset.Icc 0 q).filter (Nat.Coprime · q), α ∈ prunedMajorArc P q a
    · rcases hex with ⟨q₀, hq₀, a₀, ha₀, hα₀⟩
      have hdisj : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ (Finset.Icc 0 q).filter (Nat.Coprime · q),
          (q, a) ≠ (q₀, a₀) → α ∉ prunedMajorArc P q a := fun q hq a ha hne hα ↦
        Set.disjoint_left.mp (disjoint_cubeMajorArc hP_ge1 hH_gt (hq_le_P hq)
          (hq_le_P hq₀) ha ha₀ hne) (prunedMajorArc_subset_cubeMajorArc hP1296 q a hα)
            (prunedMajorArc_subset_cubeMajorArc hP1296 q₀ a₀ hα₀)
      rw [xiWeight_eq_of_mem hP1296 hq₀ ha₀ hα₀, Finset.sum_eq_single q₀]
      · rw [Finset.sum_eq_single a₀]
        · exact (Set.indicator_of_mem hα₀ (f q₀ a₀)).symm
        · exact fun a ha hne ↦ Set.indicator_of_notMem
            (hdisj q₀ hq₀ a ha fun h ↦ hne (Prod.mk.inj h).2) (f q₀ a)
        · exact fun ha ↦ absurd ha₀ ha
      · exact fun q hq hne ↦ Finset.sum_eq_zero fun a ha ↦
          Set.indicator_of_notMem (hdisj q hq a ha fun h ↦ hne (Prod.mk.inj h).1) (f q a)
      · exact fun hq ↦ absurd hq₀ hq
    · have hxi0 : xiWeight P (Real.sqrt P) α = 0 := by
        rw [xiWeight_def]; split_ifs with h
        · exact absurd h hex
        · rfl
      rw [hxi0, zero_mul, Eq.comm]; exact Finset.sum_eq_zero fun q hq ↦
        Finset.sum_eq_zero fun a ha ↦ Set.indicator_of_notMem (fun hα ↦ hex ⟨q, hq, a, ha, hα⟩) _
  rw [heq_sum]; refine intervalIntegrable_finset_sum_ab _ _ 0 1 fun q hq ↦
    intervalIntegrable_finset_sum_ab _ _ 0 1 fun a _ ↦ ?_
  have hmeas : MeasurableSet (prunedMajorArc P q a) := by
    rw [prunedMajorArc_def]; exact measurableSet_Icc.inter (measurableSet_Iic.preimage
      (by fun_prop : Continuous fun t : ℝ ↦ |(q : ℝ) * t - (a : ℝ)|).measurable)
  have hcont : Continuous (f q a) := by
    dsimp [f]; refine Continuous.mul (Continuous.mul continuous_const
      (Continuous.inv₀ (by fun_prop) fun t ↦ ?_)) (continuous_normSq_charPolySet Z)
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
    linarith [show 0 ≤ Real.sqrt P * P ^ 2 * |(q : ℝ) * t - (a : ℝ)| by positivity]
  exact ((hcont.integrableOn_Icc.mono_set (fun _ hx ↦
    (mem_prunedMajorArc_iff.mp hx).1)).integrable_indicator hmeas).intervalIntegrable

private lemma sum_ite_eq_diag_off {α : Type*} [DecidableEq α] (s : Finset α) (A B : ℝ)
    (hB : 0 ≤ B) :
    ∑ x ∈ s, ∑ y ∈ s, (if x = y then A else B) ≤ A * (s.card : ℝ) + B * (s.card : ℝ) ^ 2 := by
  refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by split_ifs <;> linarith :
    ∑ x ∈ s, ∑ y ∈ s, (if x = y then A else B) ≤
      ∑ x ∈ s, ∑ y ∈ s, ((if x = y then A else 0) + B)).trans_eq ?_
  simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]; ring

private lemma integral_xiWeight_mul_normSq_charPolySet_le_of_large {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1296 ≤ (N : ℝ) ^ (2 / 5 : ℝ) → ∀ Z : Finset ℕ, Z ⊆ Finset.Icc 1 N →
      let P : ℝ := (N : ℝ) ^ (2 / 5 : ℝ)
      ∫ α in (0 : ℝ)..1, xiWeight P (Real.sqrt P) α * Complex.normSq (charPolySet Z α) ≤
        C * (Real.sqrt P * P ^ 2) ^ (ε - 1) * (P * (Z.card : ℝ) + (Z.card : ℝ) ^ 2) := by
  obtain ⟨C_log, hC_log_ge1, hlog_all⟩ :=
    exists_log_pow_le_rpow (k := 5) (by positivity : 0 < ε / 4) (by norm_num : (1 : ℝ) ≤ 1296)
  have hC_log_pos : 0 < C_log := lt_of_lt_of_le zero_lt_one hC_log_ge1
  set C₂ : ℝ := Nat.divisorRpowBoundConst (ε / 16)
  have hC₂_pos : 0 < C₂ := Nat.divisorRpowBoundConst_pos (by positivity)
  set D₄ : ℝ := C₂ ^ 4; have hD4_pos : 0 < D₄ := pow_pos hC₂_pos 4
  set C : ℝ := 4 * C_log ^ 2 * C₂ ^ 2 + 4 * C_log ^ 2 * D₄
  refine ⟨C, by positivity, fun N hP1296 Z hZ ↦ ?_⟩; intro P; have hP_pos : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hN1 : 1 ≤ N := by
    by_contra! hN0; obtain rfl : N = 0 := by omega
    change 1296 ≤ ((0 : ℕ) : ℝ) ^ (2 / 5 : ℝ) at hP1296
    rw [Nat.cast_zero, Real.zero_rpow (by norm_num : (2 / 5 : ℝ) ≠ 0)] at hP1296; linarith
  have hN_eq : (N : ℝ) = P ^ (5 / 2 : ℝ) := (rpow_two_fifths_pow_five_halves hN1).symm
  set H : ℝ := Real.sqrt P; set HP2 : ℝ := H * P ^ 2; set L : ℝ := Real.log (P + 2)
  set zR : ℝ := (Z.card : ℝ); set Q : ℕ := ⌊P ^ (3 / 4 : ℝ)⌋₊
  have hHP2 : HP2 = P ^ (5 / 2 : ℝ) := sqrt_mul_sq_eq_rpow hP_pos
  have hHP2_pos : 0 < HP2 := by rw [hHP2]; positivity
  have hQ1 : 1 ≤ Q :=
    (Nat.le_floor_iff (by positivity)).mpr (by push_cast; exact Real.one_le_rpow hP1 (by norm_num))
  have hQ_le : (Q : ℝ) ≤ P ^ (3 / 4 : ℝ) := Nat.floor_le (by positivity)
  let W : ℕ → ℕ → ℝ → ℝ := fun q a α ↦
    (4 : ℝ) ^ q.primeFactors.card * ((q : ℝ) + HP2 * |(q : ℝ) * α - (a : ℝ)|)⁻¹
  let δ : ℕ → ℝ := fun q ↦ (q : ℝ)⁻¹ * P ^ (-(7 / 4 : ℝ))
  let arcIcc : ℕ → ℕ → Set ℝ := fun q a ↦ Set.Icc ((a : ℝ) / q - δ q) ((a : ℝ) / q + δ q)
  have hcont_W : ∀ q ∈ Finset.Icc 1 Q, ∀ a : ℕ,
      Continuous (fun t : ℝ ↦ W q a t * Complex.normSq (charPolySet Z t)) := fun q hq a ↦ by
    dsimp [W]; refine Continuous.mul (Continuous.mul continuous_const
      (Continuous.inv₀ (by fun_prop) fun t ↦ ?_)) (continuous_normSq_charPolySet Z)
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1; positivity
  have hint_ind : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ (Finset.Icc 0 q).filter (Nat.Coprime · q),
      IntervalIntegrable ((arcIcc q a).indicator
        (fun t ↦ W q a t * Complex.normSq (charPolySet Z t))) volume 0 1 := fun q hq a _ ↦
    ((hcont_W q hq a).integrableOn_Icc.integrable_indicator measurableSet_Icc).intervalIntegrable
  have hpt : ∀ α ∈ Set.Icc (0 : ℝ) 1, xiWeight P H α * Complex.normSq (charPolySet Z α) ≤
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 0 q).filter (Nat.Coprime · q),
        (arcIcc q a).indicator (fun t ↦ W q a t * Complex.normSq (charPolySet Z t)) α := by
    intro α _; by_cases hαN : α ∈ prunedMajorArcs P
    · rw [prunedMajorArcs_def] at hαN; simp only [Set.mem_iUnion] at hαN
      rcases hαN with ⟨q₀, hq₀_mem, a₀, ha₀_mem, hα_arc⟩; have hα_int : α ∈ arcIcc q₀ a₀ := by
        rw [mem_prunedMajorArc_iff] at hα_arc
        have hq₀_pos : (0 : ℝ) < q₀ := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq₀_mem).1
        have hmul : (q₀ : ℝ) * |α - (a₀ : ℝ) / q₀| = |(q₀ : ℝ) * α - (a₀ : ℝ)| := by
          rw [show (q₀ : ℝ) * α - (a₀ : ℝ) = (q₀ : ℝ) * (α - (a₀ : ℝ) / q₀) by
            field_simp [hq₀_pos.ne'], abs_mul, abs_of_pos hq₀_pos]
        rcases abs_sub_le_iff.mp ((le_inv_mul_iff₀ hq₀_pos).mpr (hmul.symm ▸ hα_arc.2)) with
          ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      rw [xiWeight_eq_of_mem hP1296 hq₀_mem ha₀_mem hα_arc]
      have hnn : ∀ q a t, 0 ≤ W q a t * Complex.normSq (charPolySet Z t) := fun q a t ↦
        mul_nonneg (by dsimp [W]; positivity) (Complex.normSq_nonneg _)
      exact ((Finset.single_le_sum (fun q _ ↦ Finset.sum_nonneg fun a _ ↦
        Set.indicator_nonneg (fun t _ ↦ hnn q a t) _) hq₀_mem).trans'
        ((Finset.single_le_sum (fun a _ ↦
          Set.indicator_nonneg (fun t _ ↦ hnn q₀ a t) _) ha₀_mem).trans'
          (by rw [Set.indicator_of_mem hα_int])))
    · have hxi0 : xiWeight P H α = 0 := by
        rw [xiWeight_def]; split_ifs with hex
        · exfalso; apply hαN; rw [prunedMajorArcs_def]; rcases hex with ⟨q, hq, a, ha, hα_arc⟩
          exact Set.mem_biUnion hq (Set.mem_biUnion ha hα_arc)
        · rfl
      rw [hxi0, zero_mul]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (by dsimp [W]; positivity)
          (Complex.normSq_nonneg _)) _
  have h_arc_sum : ∫ α in (0 : ℝ)..1, xiWeight P H α * Complex.normSq (charPolySet Z α) ≤
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 0 q).filter (Nat.Coprime · q),
        ∫ α in ((a : ℝ) / q - δ q)..((a : ℝ) / q + δ q), W q a α * Complex.normSq
          (charPolySet Z α) := by
    have h1 := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_xiWeight_mul_normSq hP1296 Z)
      (intervalIntegrable_finset_sum_ab _ _ 0 1 fun q hq ↦
        intervalIntegrable_finset_sum_ab _ _ 0 1 fun a ha ↦ hint_ind q hq a ha) hpt
    rw [integral_finset_sum_ab _ _ 0 1 fun q hq ↦
      intervalIntegrable_finset_sum_ab _ _ 0 1 fun a ha ↦ hint_ind q hq a ha,
      Finset.sum_congr rfl fun q hq ↦
        integral_finset_sum_ab _ _ 0 1 fun a ha ↦ hint_ind q hq a ha] at h1
    refine h1.trans (Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun a _ ↦ ?_)
    have hlo : (a : ℝ) / q - δ q ≤ (a : ℝ) / q + δ q := by
      dsimp [δ]; linarith [show 0 ≤ (q : ℝ)⁻¹ * P ^ (-(7 / 4 : ℝ)) by positivity]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hlo]
    exact (MeasureTheory.setIntegral_le_integral
      ((hcont_W q hq a).integrableOn_Icc.integrable_indicator measurableSet_Icc)
      (Filter.Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦
        mul_nonneg (by dsimp [W]; positivity) (Complex.normSq_nonneg _)) _)).trans_eq
      ((MeasureTheory.integral_indicator measurableSet_Icc).trans
        MeasureTheory.integral_Icc_eq_integral_Ioc)
  have hlog_ge4 : (4 : ℝ) ≤ L := (Real.le_log_iff_exp_le (by linarith)).mpr <| by
    have : Real.exp 4 ≤ 3 ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 4
    linarith
  have hQ_log : (Real.log (Q : ℝ) + 1) ^ 4 ≤ L ^ 4 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    have h1 : Real.log (Q : ℝ) ≤ (3 / 4 : ℝ) * Real.log P :=
      (Real.log_le_log (Nat.cast_pos.mpr hQ1) hQ_le).trans_eq (Real.log_rpow hP_pos _)
    have h2 : Real.log P ≤ L := Real.log_le_log hP_pos (by linarith); linarith
  have hlog5_HP4 : L ^ 5 ≤ C_log * HP2 ^ (ε / 4) := by
    refine (hlog_all P hP1296).trans ?_; rw [hHP2]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hP_pos.le ((Real.rpow_one P).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num : (1 : ℝ) ≤ 5 / 2))) (by positivity))
      hC_log_pos.le
  set A : ℝ := C_log * C₂ ^ 2 * P * HP2 ^ (ε / 2); set B : ℝ := C_log * D₄ * HP2 ^ (ε / 2)
  have h_off : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → (∑ q ∈ Finset.Icc 1 Q,
      ((4 : ℝ) ^ q.primeFactors.card / (q : ℝ)) *
        |(ZMod.intRamanujanSum q ((z₁ : ℤ) - (z₂ : ℤ)) : ℝ)|) ≤ B := by
    intro z₁ hz₁ z₂ hz₂ hne; set m : ℤ := (z₁ : ℤ) - (z₂ : ℤ)
    have hm : m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    have hm_le_N : (m.natAbs : ℝ) ≤ (N : ℝ) := by
      have := Finset.mem_Icc.mp (hZ hz₁); have := Finset.mem_Icc.mp (hZ hz₂)
      exact_mod_cast (show m.natAbs ≤ N by omega)
    have hm_pow : (m.natAbs : ℝ) ^ (ε / 4) ≤ HP2 ^ (ε / 4) := by
      rw [hHP2, ← hN_eq]; exact Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le_N (by positivity)
    have hlog_pow : L ^ 4 ≤ C_log * HP2 ^ (ε / 4) :=
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ L) (by omega : 4 ≤ 5)).trans hlog5_HP4
    have hpr := sum_pruned_gcd_weight_le (by positivity : 0 < ε / 2) hQ1 hm
    rw [show (ε / 2) / 8 = ε / 16 by ring, show (ε / 2) / 2 = ε / 4 by ring] at hpr
    have hprod_le : (Nat.divisorRpowBoundConst (ε / 16)) ^ 4 * (m.natAbs : ℝ) ^ (ε / 4) *
        (Real.log (Q : ℝ) + 1) ^ 4 ≤ D₄ * HP2 ^ (ε / 4) * (C_log * HP2 ^ (ε / 4)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm_pow (by positivity))
        (hQ_log.trans hlog_pow) (by positivity) (by positivity)
    refine (hpr.trans hprod_le).trans_eq ?_
    dsimp [B]; rw [show D₄ * HP2 ^ (ε / 4) * (C_log * HP2 ^ (ε / 4)) =
      C_log * D₄ * (HP2 ^ (ε / 4) * HP2 ^ (ε / 4)) by ring, ← Real.rpow_add hHP2_pos]
    exact congrArg (fun x ↦ C_log * D₄ * HP2 ^ x) (by ring)
  have h_diag : (∑ q ∈ Finset.Icc 1 Q, ((4 : ℝ) ^ q.primeFactors.card / (q : ℝ)) *
      |(ZMod.intRamanujanSum q 0 : ℝ)|) ≤ A := by
    have hterm : ∀ q ∈ Finset.Icc 1 Q, ((4 : ℝ) ^ q.primeFactors.card / (q : ℝ)) *
        |(ZMod.intRamanujanSum q 0 : ℝ)| ≤ C₂ ^ 2 * P ^ (ε / 4) := by
      intro q hq; have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      simp only [ZMod.intRamanujanSum_zero_right, Int.cast_natCast, Nat.abs_cast]
      have h2 : (2 : ℝ) ^ q.primeFactors.card ≤ (q.divisors.card : ℝ) := by
        exact_mod_cast Nat.two_pow_card_primeFactors_le_card_divisors (by omega : q ≠ 0)
      have h4_le : (4 : ℝ) ^ q.primeFactors.card ≤ (C₂ * (q : ℝ) ^ (ε / 16)) ^ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
        exact pow_le_pow_left₀ (by positivity)
          (h2.trans (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (by positivity) q)) 2
      have hq_le_P : (q : ℝ) ≤ P := (Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans
        (hQ_le.trans (Real.rpow_le_self_of_one_le hP1 (by norm_num)))
      have htot : ((4 : ℝ) ^ q.primeFactors.card / (q : ℝ)) * (q.totient : ℝ) ≤
          (4 : ℝ) ^ q.primeFactors.card := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hq1)]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.totient_le q)) (by positivity)
      have hq_eps : (C₂ * (q : ℝ) ^ (ε / 16)) ^ 2 ≤ C₂ ^ 2 * P ^ (ε / 4) := by
        rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (ε / 16)) 2,
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (Nat.cast_nonneg _) hq_le_P
          (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith))) (sq_nonneg _)
      exact htot.trans (h4_le.trans hq_eps)
    have hQ_le_P : (Q : ℝ) ≤ P := hQ_le.trans (Real.rpow_le_self_of_one_le hP1 (by norm_num))
    refine ((Finset.sum_le_sum hterm).trans_eq (by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])).trans ?_
    dsimp [A]; rw [hHP2]
    have hP_eps : P ^ (ε / 4) ≤ (P ^ (5 / 2 : ℝ)) ^ (ε / 2) :=
      (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith : ε / 4 ≤ 5 * ε / 4)).trans_eq
        (by rw [← Real.rpow_mul hP_pos.le]; congr 1; ring)
    exact ((mul_le_mul_of_nonneg_right hQ_le_P (by positivity)).trans_eq
      (by ring : P * (C₂ ^ 2 * P ^ (ε / 4)) = 1 * C₂ ^ 2 * P * P ^ (ε / 4))).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_log_ge1 (sq_nonneg _))
        hP_pos.le) hP_eps (by positivity) (by positivity))
  have hHP_ge1 : 1 ≤ HP2 := by rw [hHP2]; exact Real.one_le_rpow hP1 (by norm_num)
  have hHP_rpow : HP2⁻¹ * HP2 ^ (ε / 4) * HP2 ^ (ε / 2) ≤ HP2 ^ (ε - 1) := by
    rw [← Real.rpow_neg_one HP2, ← Real.rpow_add hHP2_pos, ← Real.rpow_add hHP2_pos]
    exact Real.rpow_le_rpow_of_exponent_le hHP_ge1 (by linarith)
  have hstep_arc : ∫ α in (0 : ℝ)..1, xiWeight P H α * Complex.normSq (charPolySet Z α) ≤
      4 * HP2⁻¹ * L * ∑ z₁ ∈ Z, ∑ z₂ ∈ Z, (if z₁ = z₂ then A else B) := by
    have h1 := h_arc_sum.trans
      (Finset.sum_le_sum fun q hq ↦ integral_pruned_q_arc_le hP1 hHP2 Z (Finset.mem_Icc.mp hq).1)
    rw [show (∑ q ∈ Finset.Icc 1 Q, 4 * ((4 : ℝ) ^ q.primeFactors.card / (q : ℝ)) * HP2⁻¹ * L *
        ∑ z₁ ∈ Z, ∑ z₂ ∈ Z, |(ZMod.intRamanujanSum q ((z₁ : ℤ) - (z₂ : ℤ)) : ℝ)|) =
        4 * HP2⁻¹ * L * ∑ z₁ ∈ Z, ∑ z₂ ∈ Z, ∑ q ∈ Finset.Icc 1 Q,
          ((4 : ℝ) ^ q.primeFactors.card / (q : ℝ)) *
            |(ZMod.intRamanujanSum q ((z₁ : ℤ) - (z₂ : ℤ)) : ℝ)| by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        ring] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z₁ _ ↦
      Finset.sum_le_sum fun z₂ _ ↦ ?_) (by positivity))
    split_ifs with heq
    · subst heq; rw [sub_self]; exact h_diag
    · exact h_off z₁ ‹_› z₂ ‹_› heq
  have hlog_le_HP4 : L ≤ C_log * HP2 ^ (ε / 4) :=
    ((pow_one L).symm.trans_le (pow_le_pow_right₀ (by linarith) (by omega : 1 ≤ 5))).trans hlog5_HP4
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hZ_nn : 0 ≤ zR := Nat.cast_nonneg _; have h4HP2_nn : 0 ≤ 4 * HP2⁻¹ := by positivity
  have hsum_nn : 0 ≤ A * zR + B * zR ^ 2 :=
    add_nonneg (mul_nonneg hA_nn hZ_nn) (mul_nonneg hB_nn (sq_nonneg _))
  have hmid := hstep_arc.trans ((mul_le_mul_of_nonneg_left (sum_ite_eq_diag_off Z A B hB_nn)
    (mul_nonneg h4HP2_nn (by linarith))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le_HP4 h4HP2_nn) hsum_nn))
  have hc1_nn : 0 ≤ 4 * C_log ^ 2 * C₂ ^ 2 := by positivity
  have hc2_nn : 0 ≤ 4 * C_log ^ 2 * D₄ := mul_nonneg (by positivity) hD4_pos.le
  have hHP_rpow_nn : 0 ≤ HP2 ^ (ε - 1) := Real.rpow_nonneg hHP2_pos.le _
  have hPz_nn := mul_nonneg hP_pos.le hZ_nn
  refine hmid.trans ?_; rw [show 4 * HP2⁻¹ * (C_log * HP2 ^ (ε / 4)) * (A * zR + B * zR ^ 2) =
        (4 * C_log ^ 2 * C₂ ^ 2) * (HP2⁻¹ * HP2 ^ (ε / 4) * HP2 ^ (ε / 2)) * (P * zR) +
        (4 * C_log ^ 2 * D₄) * (HP2⁻¹ * HP2 ^ (ε / 4) * HP2 ^ (ε / 2)) * zR ^ 2 by
        dsimp [A, B]; ring, show C * HP2 ^ (ε - 1) * (P * zR + zR ^ 2) =
        (4 * C_log ^ 2 * C₂ ^ 2) * HP2 ^ (ε - 1) * (P * zR) +
        (4 * C_log ^ 2 * D₄) * HP2 ^ (ε - 1) * zR ^ 2 +
        ((4 * C_log ^ 2 * C₂ ^ 2) * HP2 ^ (ε - 1) * zR ^ 2 +
         (4 * C_log ^ 2 * D₄) * HP2 ^ (ε - 1) * (P * zR)) by dsimp [C]; ring]
  exact (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHP_rpow hc1_nn) hPz_nn)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHP_rpow hc2_nn) (sq_nonneg _))).trans
    (le_add_of_nonneg_right (add_nonneg (mul_nonneg (mul_nonneg hc1_nn hHP_rpow_nn) (sq_nonneg _))
      (mul_nonneg (mul_nonneg hc2_nn hHP_rpow_nn) hPz_nn)))

/-- Pruned major-arc mean-square bound: for every $\varepsilon > 0$ there exists $C > 0$ such
that for all $N \ge 2$ and all finite subsets $Z \subseteq [1, N]$, with $P = N^{2/5}$ and
$H = \sqrt{P}$,
$\int_0^1 \Xi(\alpha) |Z(\alpha)|^2\,d\alpha \le C (H P^2)^{\varepsilon - 1}
(P (\# Z) + (\# Z)^2)$. -/
theorem integral_xiWeight_mul_normSq_charPolySet_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ N ≥ 2, ∀ Z : Finset ℕ, Z ⊆ Finset.Icc 1 N →
      let P : ℝ := (N : ℝ) ^ (2 / 5 : ℝ)
      ∫ α in (0 : ℝ)..1, xiWeight P (Real.sqrt P) α * Complex.normSq (charPolySet Z α) ≤
        C * (Real.sqrt P * P ^ 2) ^ (ε - 1) * (P * (Z.card : ℝ) + (Z.card : ℝ) ^ 2) := by
  obtain ⟨C₁, hC₁, hlarge⟩ := integral_xiWeight_mul_normSq_charPolySet_le_of_large hε
  obtain ⟨M₀, hM₀_eq⟩ : ∃ M₀ : ℕ, M₀ = 1296 ^ 3 := ⟨1296 ^ 3, rfl⟩
  have h4M0 : (0 : ℝ) ≤ (4 : ℝ) ^ M₀ := pow_nonneg (by norm_num) M₀
  let C_small : ℝ := (4 : ℝ) ^ M₀ * max 1 ((M₀ : ℝ) ^ (1 - ε))
  refine ⟨max C₁ C_small, lt_of_lt_of_le hC₁ (le_max_left _ _), fun N hN Z hZ ↦ ?_⟩
  intro P; set zR : ℝ := (Z.card : ℝ); have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hP_ge1 : 1 ≤ P := one_le_rpow_two_fifths (by omega)
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP_ge1; have hPZ_nn : 0 ≤ P * zR + zR ^ 2 :=
    add_nonneg (mul_nonneg hP_pos.le (Nat.cast_nonneg _)) (sq_nonneg _)
  by_cases hP1296 : 1296 ≤ P
  · exact (hlarge N hP1296 Z hZ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        hPZ_nn)
  · have hN_le_M₀ : N ≤ M₀ := by
      by_contra! hgt; exact hP1296 (le_rpow_two_fifths_of_M0_le (hM₀_eq ▸ hgt.le))
    have hHP2 : Real.sqrt P * P ^ 2 = (N : ℝ) :=
      (sqrt_mul_sq_eq_rpow hP_pos).trans (rpow_two_fifths_pow_five_halves (by omega))
    have hQ_le_M₀ : ⌊P ^ (3 / 4 : ℝ)⌋₊ ≤ M₀ := by
      have hP_le_N : P ≤ (N : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega))
          (by norm_num)).trans (Real.rpow_one _).le
      exact Nat.floor_le_of_le (((Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)).trans_eq
        (Real.rpow_one _)).trans (hP_le_N.trans (Nat.cast_le.mpr hN_le_M₀)))
    have hxi_le : ∀ α : ℝ, xiWeight P (Real.sqrt P) α ≤ (4 : ℝ) ^ M₀ := by
      intro α; rw [xiWeight_def]; split_ifs with hex
      · set q := Classical.choose hex; have hq := Classical.choose_spec hex
        have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hq.1).1
        have hpf_le : q.primeFactors.card ≤ M₀ :=
          ((Finset.card_le_card fun p hp ↦ Finset.mem_Icc.mpr
            ⟨(Nat.prime_of_mem_primeFactors hp).pos, Nat.le_of_mem_primeFactors hp⟩).trans
            (by rw [Nat.card_Icc, Nat.add_sub_cancel])).trans ((Finset.mem_Icc.mp hq.1).2.trans
              hQ_le_M₀)
        have hden : (1 : ℝ) ≤ (q : ℝ) + Real.sqrt P * P ^ 2 *
            |(q : ℝ) * α - ((Classical.choose hq.2 : ℕ) : ℝ)| := by
          linarith [show 0 ≤ Real.sqrt P * P ^ 2 *
            |(q : ℝ) * α - ((Classical.choose hq.2 : ℕ) : ℝ)| by positivity]
        exact (mul_le_mul (pow_le_pow_right₀ (by norm_num) hpf_le) (inv_le_one_of_one_le₀ hden)
          (inv_nonneg.mpr (by linarith)) h4M0).trans_eq (mul_one _)
      · exact h4M0
    have hN_rpow_ge := one_le_const_mul_rpow_sub_one (ε := ε)
      (Nat.one_le_cast.mpr (by omega : 1 ≤ N)) (Nat.cast_le.mpr hN_le_M₀)
    have hZ_le : zR ≤ P * zR + zR ^ 2 := by
      linarith [le_mul_of_one_le_left (Nat.cast_nonneg _ : 0 ≤ zR) hP_ge1,
        show 0 ≤ zR ^ 2 by positivity]
    have hint_le : ∫ α in (0 : ℝ)..1,
        xiWeight P (Real.sqrt P) α * Complex.normSq (charPolySet Z α) ≤ (4 : ℝ) ^ M₀ * zR := by
      by_cases hint : IntervalIntegrable
          (fun α : ℝ ↦ xiWeight P (Real.sqrt P) α * Complex.normSq (charPolySet Z α)) volume 0 1
      · exact (intervalIntegral.integral_mono_on zero_le_one hint
          (((continuous_normSq_charPolySet Z).intervalIntegrable 0 1).const_mul _)
          fun α _ ↦ mul_le_mul_of_nonneg_right (hxi_le α) (Complex.normSq_nonneg _)).trans_eq
          (by rw [intervalIntegral.integral_const_mul, integral_normSq_charPolySet])
      · rw [intervalIntegral.integral_undef hint]; positivity
    have hsmall : (4 : ℝ) ^ M₀ * zR ≤ C_small * (N : ℝ) ^ (ε - 1) * (P * zR + zR ^ 2) :=
      ((by ring : (4 : ℝ) ^ M₀ * zR = (4 : ℝ) ^ M₀ * (1 * zR)).trans_le (mul_le_mul_of_nonneg_left
          (mul_le_mul hN_rpow_ge hZ_le (Nat.cast_nonneg _) (by positivity)) h4M0)).trans_eq
        (by dsimp [C_small]; ring)
    refine (hint_le.trans hsmall).trans ?_; rw [hHP2]; exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN_pos.le _)) hPZ_nn

end Papers.arxiv_2409_16795
