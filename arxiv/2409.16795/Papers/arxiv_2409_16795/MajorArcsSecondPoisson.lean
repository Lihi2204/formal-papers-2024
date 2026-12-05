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

public import Papers.arxiv_2409_16795.HuaSum
public import Papers.arxiv_2409_16795.MajorArcsFirstPoisson

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Major Arcs: Second Application of Poisson Summation

This module formalizes Section 4 of Jörg Brüdern and Simon L. Rydin Myerson,
*"Expander estimates for cubes"* (`arXiv:2409.16795`), applying van der Corput's truncated Poisson
summation formula to the inner $h$-sum of $F^*_w(\alpha)$, isolating the zero-frequency main term
$\mathscr{S}_0(\alpha, w) K(\beta)$, and bounding both the non-stationary oscillatory frequencies
$c \in C_d^+$ (via Titchmarsh's first-derivative bound and Hua's cubic sum bound) and the
stationary-phase frequencies $c \in C_d^-$ (via Fubini reversal and dyadic quadratic integral
decay) to establish Lemma 4.1 (`\label{L37}`).

## Main declarations

- `Papers.«arxiv-2409.16795».norm_majorTruncCubicSum_sub_singularSeries_mul_le`: Lemma 4.1
  (`\label{L37}`), proving
  $\|F^*_w(\alpha) - \mathscr{S}_0(\alpha, w) K(\beta)\| \le C P^{1 + \varepsilon}$
  uniformly for $P \ge 1$, $w \ge 1$, $1 \le q \le P$, $\gcd(a, q) = 1$, and
  $\alpha \in \mathfrak{M}(q, a)$ with $\beta = \alpha - a/q$.

## Source correspondence

- `expander-accepted-arxiv.tex` (`\label{L37}`,
  `\eqref{314}`–`\eqref{325}`, lines 546–548, 597–688):
  `norm_majorTruncCubicSum_sub_singularSeries_mul_le`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open CircleMethod Finset MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius

/-! ### Balanced residue systems, periodic integer sums, and gcd sums -/

private def balancedResSet (q : ℕ) : Finset ℤ :=
  Finset.Icc (-(((q - 1) / 2 : ℕ) : ℤ)) (((q / 2 : ℕ) : ℤ))

private def extendedFreqSet (q : ℕ) : Finset ℤ :=
  Finset.Icc (-(((q - 1) / 2 : ℕ) : ℤ) - (q : ℤ)) (((q / 2 : ℕ) : ℤ) + (q : ℤ))

private lemma zero_mem_extendedFreqSet (q : ℕ) : (0 : ℤ) ∈ extendedFreqSet q := by
  rw [extendedFreqSet, Finset.mem_Icc]; omega

private lemma natCast_natAbs_eq_abs (c : ℤ) : (c.natAbs : ℝ) = |(c : ℝ)| := by
  rcases le_or_gt 0 c with hc | hc
  · rw [abs_of_nonneg (by exact_mod_cast hc), ← Int.cast_natCast, Int.natAbs_of_nonneg hc]
  · rw [abs_of_neg (by exact_mod_cast hc), ← Int.cast_neg, ← Int.cast_natCast,
      Int.ofNat_natAbs_of_nonpos hc.le]

private lemma abs_le_half_of_mem_balancedResSet {q : ℕ} {b : ℤ} (hb : b ∈ balancedResSet q) :
    |(b : ℝ)| ≤ (q : ℝ) / 2 := by
  rw [balancedResSet, Finset.mem_Icc] at hb
  have h1 : (2 : ℝ) * (((q - 1) / 2 : ℕ) : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (show 2 * ((q - 1) / 2) ≤ q by omega)
  have h2 : (2 : ℝ) * ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (show 2 * (q / 2) ≤ q by omega)
  have hb1 : -(((q - 1) / 2 : ℕ) : ℝ) ≤ (b : ℝ) := by
    have hZ := Int.cast_mono (R := ℝ) hb.1
    rw [Int.cast_neg, Int.cast_natCast] at hZ
    exact hZ
  have hb2 : (b : ℝ) ≤ ((q / 2 : ℕ) : ℝ) := by
    have hZ := Int.cast_mono (R := ℝ) hb.2
    rw [Int.cast_natCast] at hZ
    exact hZ
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma natAbs_le_two_mul_of_mem_extendedFreqSet {q : ℕ} {c : ℤ}
    (hc : c ∈ extendedFreqSet q) : c.natAbs ≤ 2 * q := by
  rw [extendedFreqSet, Finset.mem_Icc] at hc; omega

private lemma sum_Icc_int_periodic {α : Type*} [AddCommMonoid α] {q : ℕ} (hq : 1 ≤ q)
    (G : ℤ → α) (hper : ∀ b : ℤ, G (b + (q : ℤ)) = G b) (A : ℤ) :
    ∑ b ∈ Finset.Icc A (A + (q : ℤ) - 1), G b = ∑ z ∈ Finset.Icc 1 q, G (z : ℤ) := by
  have hstep : ∀ B : ℤ, ∑ b ∈ Finset.Icc (B + 1) (B + 1 + (q : ℤ) - 1), G b =
      ∑ b ∈ Finset.Icc B (B + (q : ℤ) - 1), G b := fun B ↦ by
    have h1 : Finset.Icc B (B + (q : ℤ) - 1) =
        insert B (Finset.Icc (B + 1) (B + (q : ℤ) - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc (B + 1) (B + 1 + (q : ℤ) - 1) =
        insert (B + (q : ℤ)) (Finset.Icc (B + 1) (B + (q : ℤ) - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hper B]
  have hshift : ∑ b ∈ Finset.Icc A (A + (q : ℤ) - 1), G b =
      ∑ b ∈ Finset.Icc (1 : ℤ) (1 + (q : ℤ) - 1), G b := by
    rcases le_or_gt (1 : ℤ) A with hle | hgt
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, A = 1 + (n : ℤ) := ⟨(A - 1).toNat, by omega⟩
      rw [hn]; clear hle hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show (1 : ℤ) + ((n + 1 : ℕ) : ℤ) = (1 + (n : ℤ)) + 1 by push_cast; ring, hstep, ih]
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, A = 1 - (n : ℤ) := ⟨(1 - A).toNat, by omega⟩
      rw [hn]; clear hgt hn
      induction n with
      | zero => simp
      | succ n ih =>
        have heq : (1 : ℤ) - (n : ℤ) = (1 - ((n + 1 : ℕ) : ℤ)) + 1 := by push_cast; ring
        rw [← hstep (1 - ((n + 1 : ℕ) : ℤ)), ← heq, ih]
  rw [hshift, show (1 : ℤ) + (q : ℤ) - 1 = (q : ℤ) by ring]
  exact Finset.sum_nbij' Int.toNat Nat.cast
    (fun b hb ↦ by rw [Finset.mem_Icc] at hb ⊢; omega)
    (fun z hz ↦ by rw [Finset.mem_Icc] at hz ⊢; omega)
    (fun b hb ↦ by rw [Finset.mem_Icc] at hb; omega)
    (fun z _ ↦ Int.toNat_natCast z)
    (fun b hb ↦ by rw [Finset.mem_Icc] at hb; congr 1; omega)

private lemma balancedResSet_eq_Icc {q : ℕ} (hq : 1 ≤ q) :
    balancedResSet q =
      Finset.Icc (-(((q - 1) / 2 : ℕ) : ℤ)) (-(((q - 1) / 2 : ℕ) : ℤ) + (q : ℤ) - 1) := by
  rw [balancedResSet]; congr 1; omega

private lemma sum_balancedResSet_stdExp_int_div {q : ℕ} (hq : 1 ≤ q) (m : ℤ) :
    ∑ b ∈ balancedResSet q, stdExp ((b : ℝ) * (m : ℝ) / (q : ℝ)) =
      if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [balancedResSet_eq_Icc hq, sum_Icc_int_periodic hq
    (fun b : ℤ ↦ stdExp ((b : ℝ) * (m : ℝ) / (q : ℝ))) (fun b ↦ by
      rw [show ((b + (q : ℤ) : ℤ) : ℝ) * (m : ℝ) / (q : ℝ) =
        (b : ℝ) * (m : ℝ) / (q : ℝ) + (m : ℝ) by push_cast; field_simp [hq0],
        stdExp_add_intCast])]
  simpa [mul_comm] using sum_Icc_stdExp_int_div (by omega : 0 < q) m

private lemma sum_balancedResSet_norm_huaCubicSum_sq {q : ℕ} (hq : 1 ≤ q) (c : ℤ) :
    ∑ b ∈ balancedResSet q, ‖huaCubicSum q c b‖ ^ 2 = (q : ℝ) ^ 2 := by
  rw [balancedResSet_eq_Icc hq, sum_Icc_int_periodic hq (fun b : ℤ ↦ ‖huaCubicSum q c b‖ ^ 2)
    (fun b ↦ by rw [huaCubicSum_add_right]), sum_Icc_norm_huaCubicSum_sq hq c]

private lemma sum_extendedFreqSet_eq {α : Type*} [AddCommMonoid α] {q : ℕ} (hq : 1 ≤ q)
    (F : ℤ → α) :
    ∑ b ∈ balancedResSet q, ∑ l ∈ Finset.Icc (-1 : ℤ) 1, F (b + l * (q : ℤ)) =
      ∑ c ∈ extendedFreqSet q, F c := by
  set L₀ : ℤ := -(((q - 1) / 2 : ℕ) : ℤ)
  set R₀ : ℤ := ((q / 2 : ℕ) : ℤ)
  have hlen : R₀ - L₀ + 1 = (q : ℤ) := by dsimp only [L₀, R₀]; omega
  let lOf : ℤ → ℤ := fun c ↦ if c < L₀ then -1 else if R₀ < c then 1 else 0
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p : ℤ × ℤ ↦ p.1 + p.2 * (q : ℤ))
    (fun c ↦ (c - lOf c * (q : ℤ), lOf c))
    (fun ⟨b, l⟩ hp ↦ by
      simp only [Finset.mem_product, balancedResSet, Finset.mem_Icc] at hp
      rw [extendedFreqSet, Finset.mem_Icc]
      rcases (by omega : l = -1 ∨ l = 0 ∨ l = 1) with rfl | rfl | rfl <;> omega)
    (fun c hc ↦ by
      rw [extendedFreqSet, Finset.mem_Icc] at hc
      simp only [Finset.mem_product, balancedResSet, Finset.mem_Icc, lOf]
      split_ifs <;> omega)
    (fun ⟨b, l⟩ hp ↦ by
      simp only [Finset.mem_product, balancedResSet, Finset.mem_Icc] at hp
      ext <;> dsimp only [lOf] <;>
        (rcases (by omega : l = -1 ∨ l = 0 ∨ l = 1) with rfl | rfl | rfl <;>
          split_ifs <;> omega))
    (fun c _ ↦ by ring)
    (fun _ _ ↦ rfl)

private lemma intervalIntegrable_parametric_of_continuous {f : ℝ → ℝ → ℂ}
    (hf : Continuous (Function.uncurry f)) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    IntervalIntegrable (fun u ↦ ∫ η in c..d, f u η) MeasureTheory.volume a b := by
  have hf_int : Integrable (Function.uncurry f)
      ((MeasureTheory.volume.restrict (Set.Ioc a b)).prod
        (MeasureTheory.volume.restrict (Set.Ioc c d))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_Icc (a := (a, c)) (b := (b, d))).mono_set
      fun p hp ↦ ⟨⟨hp.1.1.le, hp.2.1.le⟩, ⟨hp.1.2, hp.2.2⟩⟩
  refine ⟨?_, ?_⟩
  · dsimp only [MeasureTheory.IntegrableOn]
    simpa only [intervalIntegral.integral_of_le hcd, Function.uncurry] using
      hf_int.integral_prod_left
  · rw [MeasureTheory.IntegrableOn, Set.Ioc_eq_empty (by linarith),
      MeasureTheory.Measure.restrict_empty]
    exact integrable_zero_measure

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun u ↦ ∑ i ∈ s, f i u) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma sum_Icc_gcd_le_card_divisors_mul {q : ℕ} (hq : 1 ≤ q) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (Nat.gcd q k : ℝ) ≤ (q.divisors.card : ℝ) * (M : ℝ) := by
  have hle : ∀ k : ℕ, (Nat.gcd q k : ℝ) ≤ ∑ g ∈ q.divisors, if g ∣ k then (g : ℝ) else 0 :=
    fun k ↦ by
      have hs := Finset.single_le_sum (f := fun g : ℕ ↦ if g ∣ k then (g : ℝ) else 0)
        (fun _ _ ↦ by split_ifs <;> positivity)
        (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q k, by omega⟩)
      simpa [Nat.gcd_dvd_right q k] using hs
  refine (Finset.sum_le_sum fun k _ ↦ hle k).trans
    (Finset.sum_comm.trans_le ((Finset.sum_le_sum fun g hg ↦ ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])))
  have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
  have hsub : (Finset.Icc 1 M).filter (g ∣ ·) ⊆ (Finset.Icc 1 (M / g)).image (g * ·) := by
    intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk; rcases hk.2 with ⟨m, rfl⟩
    exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr
      ⟨by rcases eq_or_ne m 0 with rfl | _ <;> [simp at hk; omega],
       (Nat.le_div_iff_mul_le hg_pos).mpr (mul_comm g m ▸ hk.1.2)⟩, rfl⟩
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (((Finset.Icc 1 M).filter (g ∣ ·)).card : ℝ) ≤ (M / g : ℕ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (by simp [Nat.card_Icc]))
  exact (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg g)).trans
    (by exact_mod_cast Nat.div_mul_le_self M g)

private lemma sum_Icc_gcd_div_le {q : ℕ} (hq : 1 ≤ q) {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (Nat.gcd q k : ℝ) / (k : ℝ) ≤
      (q.divisors.card : ℝ) * (Real.log (M : ℝ) + 1) := by
  have hle : ∀ k ∈ Finset.Icc 1 M,
      (Nat.gcd q k : ℝ) / (k : ℝ) ≤ ∑ g ∈ q.divisors, if g ∣ k then ((k / g : ℕ) : ℝ)⁻¹ else 0 := by
    intro k hk; rw [Finset.mem_Icc] at hk
    set g := Nat.gcd q k
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k hq
    have hk_eq : (k : ℝ) = (g : ℝ) * ((k / g : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right q k)).symm
    have hdiv_eq : (g : ℝ) / (k : ℝ) = ((k / g : ℕ) : ℝ)⁻¹ := by
      conv_lhs => rw [hk_eq]
      have hg_ne : (g : ℝ) ≠ 0 := by positivity
      field_simp [hg_ne]
    have hs : (if g ∣ k then ((k / g : ℕ) : ℝ)⁻¹ else 0) ≤
        ∑ d ∈ q.divisors, if d ∣ k then ((k / d : ℕ) : ℝ)⁻¹ else 0 :=
      Finset.single_le_sum (f := fun d : ℕ ↦ if d ∣ k then ((k / d : ℕ) : ℝ)⁻¹ else 0)
        (fun _ _ ↦ by split_ifs <;> positivity)
        (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q k, by omega⟩)
    split_ifs at hs with hg_dvd
    · exact hdiv_eq.trans_le hs
    · exact absurd (Nat.gcd_dvd_right q k) hg_dvd
  refine (Finset.sum_le_sum hle).trans (Finset.sum_comm.trans_le
    ((Finset.sum_le_sum fun g hg ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])))
  have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
  rw [← Finset.sum_filter]
  have hsub_sum : ∑ k ∈ (Finset.Icc 1 M).filter (g ∣ ·), ((k / g : ℕ) : ℝ)⁻¹ ≤
      ∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹ := by
    have hinj : ∑ k ∈ (Finset.Icc 1 M).filter (g ∣ ·), ((k / g : ℕ) : ℝ)⁻¹ =
        ∑ m ∈ ((Finset.Icc 1 M).filter (g ∣ ·)).image (· / g), (m : ℝ)⁻¹ := by
      symm
      refine Finset.sum_image fun k₁ hk₁ k₂ hk₂ heq ↦ ?_
      have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hk₁).2
      have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hk₂).2
      have heq' : k₁ / g = k₂ / g := heq
      calc k₁ = g * (k₁ / g) := h1.symm
        _ = g * (k₂ / g) := congrArg (g * ·) heq'
        _ = k₂ := h2
    rw [hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun _ _ _ ↦ by positivity)
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hk.1.1 hk.2) hg_pos,
      (Nat.div_le_self k g).trans hk.1.2⟩
  exact hsub_sum.trans (Nat.sum_Icc_inv_le_log_add_one hM)

/-! ### Phase polynomial $\Psi(u, t)$, orthogonality (`\eqref{316}`), and Poisson (`\eqref{320}`) -/

private def cubicDiffPhase (u t : ℝ) : ℝ :=
  t ^ 3 + 3 * u * t ^ 2 + 3 * u ^ 2 * t

private lemma hasDerivAt_cubicDiffPhase_line (β u : ℝ) (d q : ℕ) (c : ℤ) (η : ℝ) :
    HasDerivAt (fun t : ℝ ↦ β * cubicDiffPhase u ((d : ℝ) * t) - (c : ℝ) * t / (q : ℝ))
      (3 * (d : ℝ) * β * ((d : ℝ) * η + u) ^ 2 - (c : ℝ) / (q : ℝ)) η := by
  have hd_t : HasDerivAt (fun t : ℝ ↦ (d : ℝ) * t) (d : ℝ) η := by
    simpa using (hasDerivAt_id η).const_mul (d : ℝ)
  have h1 : HasDerivAt (fun t : ℝ ↦ ((d : ℝ) * t + u) ^ 3 - u ^ 3)
      (3 * ((d : ℝ) * η + u) ^ 2 * (d : ℝ)) η := by
    simpa using ((hd_t.add_const u).pow 3).sub_const (u ^ 3)
  have h2 : HasDerivAt (fun t : ℝ ↦ β * (((d : ℝ) * t + u) ^ 3 - u ^ 3) - (c : ℝ) * t / (q : ℝ))
      (β * (3 * ((d : ℝ) * η + u) ^ 2 * (d : ℝ)) - (c : ℝ) / (q : ℝ)) η := by
    have hc : HasDerivAt (fun t : ℝ ↦ (c : ℝ) * t / (q : ℝ)) ((c : ℝ) / (q : ℝ)) η := by
      simpa [mul_one] using ((hasDerivAt_id η).const_mul (c : ℝ)).div_const (q : ℝ)
    exact (h1.const_mul β).sub hc
  have hfun : (fun t : ℝ ↦ β * cubicDiffPhase u ((d : ℝ) * t) - (c : ℝ) * t / (q : ℝ)) =
      fun t : ℝ ↦ β * (((d : ℝ) * t + u) ^ 3 - u ^ 3) - (c : ℝ) * t / (q : ℝ) := by
    ext t; dsimp only [cubicDiffPhase]; ring
  rw [hfun]
  convert h2 using 1; ring

private lemma hasDerivAt_cubicDiffPhase_deriv (β u : ℝ) (d q : ℕ) (c : ℤ) (η : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 3 * (d : ℝ) * β * ((d : ℝ) * t + u) ^ 2 - (c : ℝ) / (q : ℝ))
      (6 * (d : ℝ) ^ 2 * β * ((d : ℝ) * η + u)) η := by
  have hd_t : HasDerivAt (fun t : ℝ ↦ (d : ℝ) * t + u) (d : ℝ) η := by
    simpa using ((hasDerivAt_id η).const_mul (d : ℝ)).add_const u
  have h1 := ((hd_t.pow 2).const_mul (3 * (d : ℝ) * β)).sub_const ((c : ℝ) / (q : ℝ))
  convert h1 using 1; ring

private lemma monotone_or_antitone_cubicDiffPhase_deriv {u B : ℝ} (hu : 0 ≤ u)
    (d q : ℕ) (β : ℝ) (c : ℤ) :
    MonotoneOn (fun t : ℝ ↦ 3 * (d : ℝ) * β * ((d : ℝ) * t + u) ^ 2 - (c : ℝ) / (q : ℝ))
        (Set.Icc 0 B) ∨
      AntitoneOn (fun t : ℝ ↦ 3 * (d : ℝ) * β * ((d : ℝ) * t + u) ^ 2 - (c : ℝ) / (q : ℝ))
        (Set.Icc 0 B) := by
  rcases le_or_gt 0 β with hβ | hβ
  · left
    intro t₁ ht₁ t₂ _ ht12
    dsimp only
    have hsq : ((d : ℝ) * t₁ + u) ^ 2 ≤ ((d : ℝ) * t₂ + u) ^ 2 :=
      pow_le_pow_left₀ (by have := ht₁.1; positivity) (by gcongr) 2
    have hmul : 3 * (d : ℝ) * β * ((d : ℝ) * t₁ + u) ^ 2 ≤
        3 * (d : ℝ) * β * ((d : ℝ) * t₂ + u) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  · right
    intro t₁ ht₁ t₂ _ ht12
    dsimp only
    have hsq : ((d : ℝ) * t₁ + u) ^ 2 ≤ ((d : ℝ) * t₂ + u) ^ 2 :=
      pow_le_pow_left₀ (by have := ht₁.1; positivity) (by gcongr) 2
    have hmul : 3 * (d : ℝ) * β * ((d : ℝ) * t₂ + u) ^ 2 ≤
        3 * (d : ℝ) * β * ((d : ℝ) * t₁ + u) ^ 2 :=
      mul_le_mul_of_nonpos_left hsq (by nlinarith [Nat.cast_nonneg (α := ℝ) d])
    linarith

private lemma inner_orthogonality_pointwise {q : ℕ} (hq : 1 ≤ q) (a d M : ℕ) (β u : ℝ) :
    (∑ h ∈ Finset.Icc 1 M, ∑ z ∈ Finset.Icc 1 q,
        stdExp ((((a : ℤ) * (d : ℤ) ^ 3 *
            ((h : ℤ) ^ 3 + 3 * (z : ℤ) * (h : ℤ) ^ 2 + 3 * (z : ℤ) ^ 2 * (h : ℤ)) : ℤ) : ℝ) /
          (q : ℝ) + β * cubicDiffPhase u ((d : ℝ) * (h : ℝ)))) =
      (q : ℂ)⁻¹ * ∑ b ∈ balancedResSet q,
        (‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) b‖ ^ 2 : ℂ) *
          ∑ h ∈ Finset.Icc 1 M,
            stdExp (β * cubicDiffPhase u ((d : ℝ) * (h : ℝ)) - (b : ℝ) * (h : ℝ) / (q : ℝ)) := by
  have hq_pos : 0 < q := by omega
  have hq_neR : (q : ℝ) ≠ 0 := by positivity
  have hq_neC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  symm
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  simp_rw [← doubleCubicGaussSum_eq_norm_sq, doubleCubicGaussSum_def, Finset.sum_mul,
    Finset.mul_sum]
  have hswap_kz : ∀ b ∈ balancedResSet q,
      (∑ k ∈ Finset.Icc 1 q, ∑ z ∈ Finset.Icc 1 q,
        (q : ℂ)⁻¹ * (stdExp (((((a : ℤ) * (d : ℤ) ^ 3 : ℤ) : ℝ) *
            ((k : ℝ) ^ 3 + 3 * (z : ℝ) * (k : ℝ) ^ 2 + 3 * (z : ℝ) ^ 2 * (k : ℝ)) +
          (b : ℝ) * (k : ℝ)) / (q : ℝ)) *
          stdExp (β * cubicDiffPhase u ((d : ℝ) * (h : ℝ)) - (b : ℝ) * (h : ℝ) / (q : ℝ)))) =
      ∑ z ∈ Finset.Icc 1 q, ∑ k ∈ Finset.Icc 1 q,
        (q : ℂ)⁻¹ * stdExp ((((a : ℤ) * (d : ℤ) ^ 3 *
            ((k : ℤ) ^ 3 + 3 * (z : ℤ) * (k : ℤ) ^ 2 + 3 * (z : ℤ) ^ 2 * (k : ℤ)) : ℤ) : ℝ) /
          (q : ℝ) + β * cubicDiffPhase u ((d : ℝ) * (h : ℝ))) *
          stdExp ((b : ℝ) * (((k : ℤ) - (h : ℤ) : ℤ) : ℝ) / (q : ℝ)) := fun b _ ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc ((q : ℂ)⁻¹)]
    congr 1
    rw [← stdExp_add, ← stdExp_add]
    congr 1; push_cast; field_simp [hq_neR]; ring
  rw [Finset.sum_congr rfl hswap_kz, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_comm]
  have hk_eval : ∀ k ∈ Finset.Icc 1 q,
      (∑ b ∈ balancedResSet q,
        (q : ℂ)⁻¹ * stdExp ((((a : ℤ) * (d : ℤ) ^ 3 *
            ((k : ℤ) ^ 3 + 3 * (z : ℤ) * (k : ℤ) ^ 2 + 3 * (z : ℤ) ^ 2 * (k : ℤ)) : ℤ) : ℝ) /
          (q : ℝ) + β * cubicDiffPhase u ((d : ℝ) * (h : ℝ))) *
          stdExp ((b : ℝ) * (((k : ℤ) - (h : ℤ) : ℤ) : ℝ) / (q : ℝ))) =
      if k = (if h % q = 0 then q else h % q) then
        stdExp ((((a : ℤ) * (d : ℤ) ^ 3 *
            ((h : ℤ) ^ 3 + 3 * (z : ℤ) * (h : ℤ) ^ 2 + 3 * (z : ℤ) ^ 2 * (h : ℤ)) : ℤ) : ℝ) /
          (q : ℝ) + β * cubicDiffPhase u ((d : ℝ) * (h : ℝ)))
      else 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [← Finset.mul_sum, sum_balancedResSet_stdExp_int_div hq ((k : ℤ) - (h : ℤ))]
    set k₀ : ℕ := if h % q = 0 then q else h % q
    have hk₀_mem : 1 ≤ k₀ ∧ k₀ ≤ q := by
      dsimp only [k₀]; have := Nat.mod_lt h hq_pos; split_ifs <;> omega
    have hk₀_dvd : (q : ℤ) ∣ ((k₀ : ℤ) - (h : ℤ)) := by
      dsimp only [k₀]
      have hdivZ : (q : ℤ) * ((h / q : ℕ) : ℤ) + ((h % q : ℕ) : ℤ) = (h : ℤ) := by
        exact_mod_cast Nat.div_add_mod h q
      split_ifs with hm0
      · refine ⟨1 - ((h / q : ℕ) : ℤ), ?_⟩
        rw [hm0, Nat.cast_zero, add_zero] at hdivZ; linarith
      · refine ⟨-((h / q : ℕ) : ℤ), ?_⟩; linarith
    have hdvd_iff : ((q : ℤ) ∣ ((k : ℤ) - (h : ℤ))) ↔ k = k₀ := by
      refine ⟨fun hd ↦ ?_, fun heq ↦ heq ▸ hk₀_dvd⟩
      obtain ⟨t, ht⟩ := dvd_sub hd hk₀_dvd
      have hsub : (k : ℤ) - (k₀ : ℤ) = (q : ℤ) * t := by linarith
      have hk1Z : (1 : ℤ) ≤ k := by exact_mod_cast hk.1
      have hkqZ : (k : ℤ) ≤ q := by exact_mod_cast hk.2
      have hk₀1Z : (1 : ℤ) ≤ k₀ := by exact_mod_cast hk₀_mem.1
      have hk₀qZ : (k₀ : ℤ) ≤ q := by exact_mod_cast hk₀_mem.2
      have ht0 : t = 0 := by
        rcases lt_trichotomy t 0 with htn | rfl | htp
        · have ht_le : t ≤ -1 := by omega
          nlinarith
        · rfl
        · have ht_ge : 1 ≤ t := by omega
          nlinarith
      rw [ht0, mul_zero] at hsub
      exact Int.ofNat_inj.mp (sub_eq_zero.mp hsub)
    by_cases hkk₀ : k = k₀
    · have hk_dvd : (q : ℤ) ∣ ((k : ℤ) - (h : ℤ)) := hdvd_iff.mpr hkk₀
      simp only [hk_dvd, ↓reduceIte]
      conv_rhs => simp only [hkk₀, ↓reduceIte]
      have hcancel : (q : ℂ)⁻¹ *
          stdExp ((((a : ℤ) * (d : ℤ) ^ 3 *
              ((k : ℤ) ^ 3 + 3 * (z : ℤ) * (k : ℤ) ^ 2 + 3 * (z : ℤ) ^ 2 * (k : ℤ)) : ℤ) : ℝ) /
            (q : ℝ) + β * cubicDiffPhase u ((d : ℝ) * (h : ℝ))) * (q : ℂ) =
          stdExp ((((a : ℤ) * (d : ℤ) ^ 3 *
              ((k : ℤ) ^ 3 + 3 * (z : ℤ) * (k : ℤ) ^ 2 + 3 * (z : ℤ) ^ 2 * (k : ℤ)) : ℤ) : ℝ) /
            (q : ℝ) + β * cubicDiffPhase u ((d : ℝ) * (h : ℝ))) := by
        field_simp [hq_neC]
      rw [hcancel, stdExp_add, stdExp_add]
      congr 1
      have hkh_mod : (k : ℤ) ≡ (h : ℤ) [ZMOD q] :=
        Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using hk_dvd.neg_right)
      have hpoly_mod :
          (a : ℤ) * (d : ℤ) ^ 3 *
            ((k : ℤ) ^ 3 + 3 * (z : ℤ) * (k : ℤ) ^ 2 + 3 * (z : ℤ) ^ 2 * (k : ℤ)) ≡
          (a : ℤ) * (d : ℤ) ^ 3 *
            ((h : ℤ) ^ 3 + 3 * (z : ℤ) * (h : ℤ) ^ 2 + 3 * (z : ℤ) ^ 2 * (h : ℤ)) [ZMOD q] := by
        obtain ⟨r, hr⟩ := Int.modEq_iff_dvd.mp hkh_mod
        refine Int.modEq_iff_dvd.mpr
          ⟨(a : ℤ) * (d : ℤ) ^ 3 * r *
            (((h : ℤ) ^ 2 + (h : ℤ) * (k : ℤ) + (k : ℤ) ^ 2) +
              3 * (z : ℤ) * ((h : ℤ) + (k : ℤ)) + 3 * (z : ℤ) ^ 2), ?_⟩
        linear_combination (a : ℤ) * (d : ℤ) ^ 3 *
          (((h : ℤ) ^ 2 + (h : ℤ) * (k : ℤ) + (k : ℤ) ^ 2) +
            3 * (z : ℤ) * ((h : ℤ) + (k : ℤ)) + 3 * (z : ℤ) ^ 2) * hr
      exact stdExp_int_div_eq_of_modeq hq_pos hpoly_mod
    · simp only [mt hdvd_iff.mp hkk₀, hkk₀, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl hk_eval, Finset.sum_ite_eq']
  have hk₀_in : (if h % q = 0 then q else h % q) ∈ Finset.Icc 1 q := by
    rw [Finset.mem_Icc]; have := Nat.mod_lt h hq_pos; split_ifs <;> omega
  simp [hk₀_in]

private lemma majorTruncCubicSum_eq_sum_balancedResSet {P : ℝ} {q a w : ℕ} (hq : 1 ≤ q)
    (α : ℝ) :
    let β := α - (a : ℝ) / q
    majorTruncCubicSum P β w q (a : ℤ) α =
      ∑ d ∈ majorTruncDivisorSet P β w,
        ((μ d : ℂ) / ((q : ℂ) ^ 2 * (d : ℂ))) *
          ∑ b ∈ balancedResSet q,
            (‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) b‖ ^ 2 : ℂ) *
              ∫ u in P..(2 * P),
                ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
                  stdExp (β * cubicDiffPhase u ((d : ℝ) * (h : ℝ)) -
                    (b : ℝ) * (h : ℝ) / (q : ℝ)) := by
  intro β
  have hq_neR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_neC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [majorTruncCubicSum_def]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_neC : (d : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := one_le_of_mem_majorTruncDivisorSet hd; omega)
  have hα_eq : α = (a : ℝ) / (q : ℝ) + β := by dsimp only [β]; ring
  have hterm : ∀ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
      stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
        quadGaussSum q (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ) ^ 2)
          (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ)) *
        dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 2 * β)
          (3 * (h : ℝ) * (d : ℝ) * β) P =
      ∫ u in P..(2 * P), ∑ z ∈ Finset.Icc 1 q,
        stdExp ((((a : ℤ) * (d : ℤ) ^ 3 *
            ((h : ℤ) ^ 3 + 3 * (z : ℤ) * (h : ℤ) ^ 2 + 3 * (z : ℤ) ^ 2 * (h : ℤ)) : ℤ) : ℝ) /
          (q : ℝ) + β * cubicDiffPhase u ((d : ℝ) * (h : ℝ))) := by
    intro h _
    have hcont_z : ∀ z ∈ Finset.Icc 1 q,
        IntervalIntegrable (fun u : ℝ ↦
          stdExp ((((a : ℤ) * (d : ℤ) ^ 3 *
              ((h : ℤ) ^ 3 + 3 * (z : ℤ) * (h : ℤ) ^ 2 + 3 * (z : ℤ) ^ 2 * (h : ℤ)) : ℤ) : ℝ) /
            (q : ℝ) + β * cubicDiffPhase u ((d : ℝ) * (h : ℝ))))
          MeasureTheory.volume P (2 * P) := fun _ _ ↦ by
      refine Continuous.intervalIntegrable ?_ P (2 * P)
      dsimp only [cubicDiffPhase]; fun_prop
    symm
    rw [intervalIntegral.integral_finsetSum hcont_z, quadGaussSum_def, Finset.mul_sum,
      Finset.sum_mul, dyadicQuadOscIntegral_def]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← stdExp_add, ← stdExp_add]
    congr 1
    dsimp only [cubicDiffPhase]
    rw [hα_eq]; push_cast; field_simp [hq_neR]; ring
  rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum (fun h _ ↦ by
    refine Continuous.intervalIntegrable ?_ P (2 * P)
    dsimp only [cubicDiffPhase]; fun_prop)]
  have hint_eq :
      (∫ u in P..(2 * P), ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊, ∑ z ∈ Finset.Icc 1 q,
        stdExp ((((a : ℤ) * (d : ℤ) ^ 3 *
            ((h : ℤ) ^ 3 + 3 * (z : ℤ) * (h : ℤ) ^ 2 + 3 * (z : ℤ) ^ 2 * (h : ℤ)) : ℤ) : ℝ) /
          (q : ℝ) + β * cubicDiffPhase u ((d : ℝ) * (h : ℝ)))) =
      (q : ℂ)⁻¹ * ∑ b ∈ balancedResSet q,
        (‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) b‖ ^ 2 : ℂ) *
          ∫ u in P..(2 * P), ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
            stdExp (β * cubicDiffPhase u ((d : ℝ) * (h : ℝ)) -
              (b : ℝ) * (h : ℝ) / (q : ℝ)) := by
    simp_rw [inner_orthogonality_pointwise hq a d ⌊Real.sqrt P / d⌋₊ β]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun b _ ↦ by
      refine Continuous.intervalIntegrable ?_ P (2 * P)
      dsimp only [cubicDiffPhase]; fun_prop)]
    congr 1
    exact Finset.sum_congr rfl fun b _ ↦ intervalIntegral.integral_const_mul _ _
  rw [hint_eq, ← mul_assoc]
  congr 1
  field_simp [hq_neC, hd_neC]

private lemma majorTruncDivisorSet_subset_Icc_sqrt (P β : ℝ) (w : ℕ) :
    majorTruncDivisorSet P β w ⊆ Finset.Icc 1 ⌊Real.sqrt P⌋₊ := by
  intro d hd
  have hd1 : 1 ≤ d := one_le_of_mem_majorTruncDivisorSet hd
  have hd_le := (mem_majorTruncDivisorSet_iff.mp hd).2.2.2.1
  exact Finset.mem_Icc.mpr ⟨hd1, Nat.le_floor hd_le⟩

private lemma sum_Icc_sqrt_inv_le_log_add_one {P : ℝ} (hP : 1 ≤ P) :
    ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊, (d : ℝ)⁻¹ ≤ Real.log P + 1 := by
  have hH_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hP)
  have hsqrt_fl1 : 1 ≤ ⌊Real.sqrt P⌋₊ := by
    rw [Nat.le_floor_iff hH_pos.le, Nat.cast_one]
    exact (Real.le_sqrt' zero_lt_one).mpr (by linarith)
  refine (Nat.sum_Icc_inv_le_log_add_one hsqrt_fl1).trans ?_
  have hfl_le : (⌊Real.sqrt P⌋₊ : ℝ) ≤ P :=
    (Nat.floor_le hH_pos.le).trans (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
  linarith [Real.log_le_log (Nat.cast_pos.mpr hsqrt_fl1) hfl_le]

private lemma norm_majorTruncCubicSum_sub_extendedFreq_le {P β : ℝ} (hP : 4 ≤ P)
    {w q a : ℕ} (hq : 1 ≤ q) (α : ℝ) (hβ : β = α - (a : ℝ) / q) :
    ‖majorTruncCubicSum P β w q (a : ℤ) α -
        ∑ d ∈ majorTruncDivisorSet P β w,
          ((μ d : ℂ) / ((q : ℂ) ^ 2 * (d : ℂ))) *
            ∑ c ∈ extendedFreqSet q,
              (‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) c‖ ^ 2 : ℂ) *
                ∫ u in P..(2 * P), ∫ η in (0 : ℝ)..(Real.sqrt P / d),
                  stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (c : ℝ) * η / (q : ℝ))‖ ≤
      30 * P * (Real.log P + 1) := by
  subst hβ
  let β : ℝ := α - (a : ℝ) / q
  have hP_pos : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hH_ge2 : 2 ≤ Real.sqrt P := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_le_half : Real.sqrt P ≤ P / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hH_ge2 (Real.sqrt_nonneg P)
    rw [Real.mul_self_sqrt hP_pos.le] at hmul; linarith
  have hq_posR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [majorTruncCubicSum_eq_sum_balancedResSet hq α]
  have hfold : ∀ d ∈ majorTruncDivisorSet P β w,
      (∑ c ∈ extendedFreqSet q,
        (‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) c‖ ^ 2 : ℂ) *
          ∫ u in P..(2 * P), ∫ η in (0 : ℝ)..(Real.sqrt P / d),
            stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (c : ℝ) * η / (q : ℝ))) =
      ∑ b ∈ balancedResSet q,
        (‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) b‖ ^ 2 : ℂ) *
          ∫ u in P..(2 * P), ∑ l ∈ Finset.Icc (-1 : ℤ) 1,
            ∫ η in (0 : ℝ)..(Real.sqrt P / d),
              stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (b : ℝ) * η / (q : ℝ) -
                (l : ℝ) * η) := by
    intro d hd
    have hd_posR : (0 : ℝ) < d := Nat.cast_pos.mpr (one_le_of_mem_majorTruncDivisorSet hd)
    rw [← sum_extendedFreqSet_eq hq]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hint_l : ∀ l ∈ Finset.Icc (-1 : ℤ) 1,
        IntervalIntegrable (fun u : ℝ ↦ ∫ η in (0 : ℝ)..(Real.sqrt P / d),
          stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (b : ℝ) * η / (q : ℝ) - (l : ℝ) * η))
          MeasureTheory.volume P (2 * P) := fun l _ ↦
      intervalIntegrable_parametric_of_continuous
        (by dsimp only [Function.uncurry, cubicDiffPhase]; fun_prop) (by linarith) (by positivity)
    rw [intervalIntegral.integral_finsetSum hint_l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [huaCubicSum_add_mul_right]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ intervalIntegral.integral_congr fun η _ ↦ ?_
    congr 1; push_cast; field_simp [hq_posR.ne']; ring
  have hsub_ext :
      (∑ d ∈ majorTruncDivisorSet P β w,
        ((μ d : ℂ) / ((q : ℂ) ^ 2 * (d : ℂ))) *
          ∑ c ∈ extendedFreqSet q,
            (‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) c‖ ^ 2 : ℂ) *
              ∫ u in P..(2 * P), ∫ η in (0 : ℝ)..(Real.sqrt P / d),
                stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (c : ℝ) * η / (q : ℝ))) =
      ∑ d ∈ majorTruncDivisorSet P β w,
        ((μ d : ℂ) / ((q : ℂ) ^ 2 * (d : ℂ))) *
          ∑ b ∈ balancedResSet q,
            (‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) b‖ ^ 2 : ℂ) *
              ∫ u in P..(2 * P), ∑ l ∈ Finset.Icc (-1 : ℤ) 1,
                ∫ η in (0 : ℝ)..(Real.sqrt P / d),
                  stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (b : ℝ) * η / (q : ℝ) -
                    (l : ℝ) * η) :=
    Finset.sum_congr rfl fun d hd ↦ by rw [hfold d hd]
  change ‖(∑ d ∈ majorTruncDivisorSet P β w, _) -
      ∑ d ∈ majorTruncDivisorSet P β w,
        ((μ d : ℂ) / ((q : ℂ) ^ 2 * (d : ℂ))) *
          ∑ c ∈ extendedFreqSet q,
            (‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) c‖ ^ 2 : ℂ) *
              ∫ u in P..(2 * P), ∫ η in (0 : ℝ)..(Real.sqrt P / d),
                stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (c : ℝ) * η / (q : ℝ))‖ ≤ _
  rw [hsub_ext, ← Finset.sum_sub_distrib]
  have hd_err : ∀ d ∈ majorTruncDivisorSet P β w,
      ‖(((μ d : ℂ) / ((q : ℂ) ^ 2 * (d : ℂ))) *
          ∑ b ∈ balancedResSet q,
            (‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) b‖ ^ 2 : ℂ) *
              ∫ u in P..(2 * P), ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
                stdExp (β * cubicDiffPhase u ((d : ℝ) * (h : ℝ)) -
                  (b : ℝ) * (h : ℝ) / (q : ℝ))) -
        (((μ d : ℂ) / ((q : ℂ) ^ 2 * (d : ℂ))) *
          ∑ b ∈ balancedResSet q,
            (‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) b‖ ^ 2 : ℂ) *
              ∫ u in P..(2 * P), ∑ l ∈ Finset.Icc (-1 : ℤ) 1,
                ∫ η in (0 : ℝ)..(Real.sqrt P / d),
                  stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (b : ℝ) * η / (q : ℝ) -
                    (l : ℝ) * η))‖ ≤
      30 * P * (d : ℝ)⁻¹ := by
    intro d hd
    have hd_mem := mem_majorTruncDivisorSet_iff.mp hd
    have hd1 : 1 ≤ d := one_le_of_mem_majorTruncDivisorSet hd
    have hd_posR : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hμ_le : ‖(μ d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_div, norm_mul, norm_pow,
      Complex.norm_natCast, Complex.norm_natCast]
    have hb_err : ∀ b ∈ balancedResSet q,
        ‖((‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) b‖ ^ 2 : ℂ) *
            ∫ u in P..(2 * P), ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
              stdExp (β * cubicDiffPhase u ((d : ℝ) * (h : ℝ)) -
                (b : ℝ) * (h : ℝ) / (q : ℝ))) -
          ((‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) b‖ ^ 2 : ℂ) *
            ∫ u in P..(2 * P), ∑ l ∈ Finset.Icc (-1 : ℤ) 1,
              ∫ η in (0 : ℝ)..(Real.sqrt P / d),
                stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (b : ℝ) * η / (q : ℝ) -
                  (l : ℝ) * η))‖ ≤
        ‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) b‖ ^ 2 * (30 * P) := by
      intro b hb
      have hb_abs := abs_le_half_of_mem_balancedResSet hb
      have hint1 : IntervalIntegrable (fun u : ℝ ↦ ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
          stdExp (β * cubicDiffPhase u ((d : ℝ) * (h : ℝ)) - (b : ℝ) * (h : ℝ) / (q : ℝ)))
          MeasureTheory.volume P (2 * P) := by
        refine Continuous.intervalIntegrable ?_ P (2 * P)
        dsimp only [cubicDiffPhase]; fun_prop
      have hint2 : IntervalIntegrable (fun u : ℝ ↦ ∑ l ∈ Finset.Icc (-1 : ℤ) 1,
          ∫ η in (0 : ℝ)..(Real.sqrt P / d),
            stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (b : ℝ) * η / (q : ℝ) - (l : ℝ) * η))
          MeasureTheory.volume P (2 * P) :=
        intervalIntegrable_finset_sum (Finset.Icc (-1 : ℤ) 1) fun l _ ↦
          intervalIntegrable_parametric_of_continuous
            (by unfold Function.uncurry cubicDiffPhase; fun_prop) (by linarith) (by positivity)
      rw [← mul_sub, ← intervalIntegral.integral_sub hint1 hint2, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 30) fun u hu ↦ ?_).trans_eq
        (by rw [show 2 * P - P = P by ring, abs_of_pos hP_pos])
      rw [Set.uIoc_of_le (by linarith)] at hu
      have hu_ge : P ≤ u := hu.1.le
      have hu_le : u ≤ 2 * P := hu.2
      have hpoiss := norm_sum_Ioc_stdExp_sub_sum_integral_le (A := 0) (B := Real.sqrt P / d)
        (M := 57 / 64) le_rfl (by positivity)
        (fun η _ ↦ hasDerivAt_cubicDiffPhase_line β u d q b η)
        (fun η _ ↦ hasDerivAt_cubicDiffPhase_deriv β u d q b η)
        (monotone_or_antitone_cubicDiffPhase_deriv (by linarith) d q β b)
        (by norm_num)
        (fun η hη ↦ by
          have hdη_le : (d : ℝ) * η ≤ Real.sqrt P :=
            (mul_le_mul_of_nonneg_left hη.2 hd_posR.le).trans_eq (mul_div_cancel₀ _ hd_posR.ne')
          have hsum_le : (d : ℝ) * η + u ≤ (5 / 2 : ℝ) * P := by linarith
          have hsq_le : 3 * ((d : ℝ) * η + u) ^ 2 ≤ (75 / 4 : ℝ) * P ^ 2 := by
            have := pow_le_pow_left₀ (add_nonneg (mul_nonneg hd_posR.le hη.1) (by linarith))
              hsum_le 2
            linarith
          have ht1 : |3 * (d : ℝ) * β * ((d : ℝ) * η + u) ^ 2| ≤ 25 / 64 := by
            rw [show 3 * (d : ℝ) * β * ((d : ℝ) * η + u) ^ 2 =
                ((d : ℝ) * β) * (3 * ((d : ℝ) * η + u) ^ 2) by ring,
              abs_mul, abs_mul, abs_of_pos hd_posR,
              abs_of_nonneg (by positivity : 0 ≤ 3 * ((d : ℝ) * η + u) ^ 2)]
            calc ((d : ℝ) * |β|) * (3 * ((d : ℝ) * η + u) ^ 2)
                ≤ (1 / (48 * P ^ 2)) * ((75 / 4 : ℝ) * P ^ 2) :=
                  mul_le_mul hd_mem.2.2.2.2 hsq_le (by positivity) (by positivity)
              _ = 25 / 64 := by field_simp [hP_pos.ne']; norm_num
          have ht2 : |(b : ℝ) / (q : ℝ)| ≤ 1 / 2 := by
            rw [abs_div, abs_of_pos hq_posR, div_le_iff₀ hq_posR]; linarith
          exact (abs_sub _ _).trans (by linarith))
        (by norm_num)
      have hfl0 : (⌊(0 : ℝ)⌋₊ : ℕ) = 0 := Nat.floor_zero
      have hflM : (⌊(57 / 64 : ℝ)⌋₊ : ℕ) = 0 :=
        Nat.floor_eq_zero.mpr (by norm_num : (57 / 64 : ℝ) < 1)
      have hIoc_eq : Finset.Ioc (0 : ℕ) ⌊Real.sqrt P / d⌋₊ =
          Finset.Icc 1 ⌊Real.sqrt P / d⌋₊ := by ext x; simp [Finset.mem_Ioc, Finset.mem_Icc]; omega
      simpa only [hfl0, hIoc_eq, hflM, Nat.cast_zero, zero_add] using hpoiss
    have hsum_b :
        ‖∑ b ∈ balancedResSet q,
          ((‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) b‖ ^ 2 : ℂ) *
              (∫ u in P..(2 * P), ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
                stdExp (β * cubicDiffPhase u ((d : ℝ) * (h : ℝ)) -
                  (b : ℝ) * (h : ℝ) / (q : ℝ))) -
            (‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) b‖ ^ 2 : ℂ) *
              (∫ u in P..(2 * P), ∑ l ∈ Finset.Icc (-1 : ℤ) 1,
                ∫ η in (0 : ℝ)..(Real.sqrt P / d),
                  stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (b : ℝ) * η / (q : ℝ) -
                    (l : ℝ) * η)))‖ ≤
        (q : ℝ) ^ 2 * (30 * P) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hb_err).trans_eq ?_)
      rw [← Finset.sum_mul, sum_balancedResSet_norm_huaCubicSum_sq hq]
    calc ‖(μ d : ℂ)‖ / ((q : ℝ) ^ 2 * (d : ℝ)) * ‖∑ b ∈ balancedResSet q, _‖
        ≤ (1 / ((q : ℝ) ^ 2 * (d : ℝ))) * ((q : ℝ) ^ 2 * (30 * P)) :=
          mul_le_mul (div_le_div_of_nonneg_right hμ_le (by positivity)) hsum_b (norm_nonneg _)
            (by positivity)
      _ = 30 * P * (d : ℝ)⁻¹ := by field_simp [hq_posR.ne', hd_posR.ne']
  have hsub_D : majorTruncDivisorSet P β w ⊆ Finset.Icc 1 ⌊Real.sqrt P⌋₊ :=
    majorTruncDivisorSet_subset_Icc_sqrt P β w
  have hharm : ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊, (d : ℝ)⁻¹ ≤ Real.log P + 1 :=
    sum_Icc_sqrt_inv_le_log_add_one hP1
  calc ‖∑ d ∈ majorTruncDivisorSet P β w, _‖
      ≤ ∑ d ∈ majorTruncDivisorSet P β w, 30 * P * (d : ℝ)⁻¹ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hd_err)
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊, 30 * P * (d : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_D fun _ _ _ ↦ by positivity
    _ = 30 * P * ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊, (d : ℝ)⁻¹ := by rw [← Finset.mul_sum]
    _ ≤ 30 * P * (Real.log P + 1) := mul_le_mul_of_nonneg_left hharm (by positivity)

private def isGoodMajorFreq (P β : ℝ) (q d : ℕ) (c : ℤ) : Prop :=
  ∀ u ∈ Set.Icc P (2 * P), ∀ η ∈ Set.Icc (0 : ℝ) (Real.sqrt P / d),
    |(c : ℝ)| / (5 * (q : ℝ)) ≤ |3 * (d : ℝ) * β * ((d : ℝ) * η + u) ^ 2 - (c : ℝ) / (q : ℝ)|

private lemma zero_freq_term_eq {P β : ℝ} (hP : 0 ≤ P) {w q : ℕ} (a : ℤ) :
    (∑ d ∈ majorTruncDivisorSet P β w,
      ((μ d : ℂ) / ((q : ℂ) ^ 2 * (d : ℂ))) *
        ((‖huaCubicSum q (a * (d : ℤ) ^ 3) 0‖ ^ 2 : ℂ) *
          ∫ u in P..(2 * P), ∫ η in (0 : ℝ)..(Real.sqrt P / d),
            stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (0 : ℝ) * η / (q : ℝ)))) =
      majorTruncSingularSeries P β q a w * majorArcDoubleIntegral P β := by
  rw [majorTruncSingularSeries_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_posR : (0 : ℝ) < d := Nat.cast_pos.mpr (one_le_of_mem_majorTruncDivisorSet hd)
  have hd_neC : (d : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := one_le_of_mem_majorTruncDivisorSet hd; omega)
  rw [← cubicGaussSum_def]
  have hint_scale : ∀ u : ℝ,
      (∫ η in (0 : ℝ)..(Real.sqrt P / d),
        stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (0 : ℝ) * η / (q : ℝ))) =
      (d : ℂ)⁻¹ * ∫ v in (0 : ℝ)..Real.sqrt P,
        stdExp (β * (v ^ 3 + 3 * u * v ^ 2 + 3 * u ^ 2 * v)) := fun u ↦ by
    have hsimp : (∫ η in (0 : ℝ)..(Real.sqrt P / d),
        stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (0 : ℝ) * η / (q : ℝ))) =
        ∫ η in (0 : ℝ)..(Real.sqrt P / d),
          stdExp (β * (((d : ℝ) * η) ^ 3 + 3 * u * ((d : ℝ) * η) ^ 2 +
            3 * u ^ 2 * ((d : ℝ) * η))) :=
      intervalIntegral.integral_congr fun η _ ↦ by dsimp only [cubicDiffPhase]; congr 1; ring
    rw [hsimp, intervalIntegral.integral_comp_mul_left
      (fun v : ℝ ↦ stdExp (β * (v ^ 3 + 3 * u * v ^ 2 + 3 * u ^ 2 * v))) hd_posR.ne',
      mul_zero, mul_div_cancel₀ _ hd_posR.ne', Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast]
  simp_rw [hint_scale]
  rw [intervalIntegral.integral_const_mul, ← majorArcDoubleIntegral_eq_integral_swap hP β]
  field_simp [hd_neC]

private lemma norm_good_freq_sum_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C_plus > (0 : ℝ), ∀ {P β : ℝ}, 4 ≤ P → ∀ {w q a : ℕ}, 1 ≤ q → (q : ℝ) ≤ P →
      Nat.Coprime a q → [∀ d, DecidablePred (isGoodMajorFreq P β q d)] →
        ‖∑ d ∈ majorTruncDivisorSet P β w,
          ((μ d : ℂ) / ((q : ℂ) ^ 2 * (d : ℂ))) *
            ∑ c ∈ ((extendedFreqSet q).erase 0).filter (isGoodMajorFreq P β q d),
              (‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) c‖ ^ 2 : ℂ) *
                ∫ u in P..(2 * P), ∫ η in (0 : ℝ)..(Real.sqrt P / d),
                  stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (c : ℝ) * η / (q : ℝ))‖ ≤
          C_plus * P ^ (1 + ε) := by
  obtain ⟨C_Hua, hCHua_pos, hHua⟩ := norm_huaCubicSum_cube_mul_le (show 0 < ε / 4 by positivity)
  obtain ⟨C_log, hC_log_ge1, hlog_le⟩ :=
    exists_log_add_one_pow_le_rpow (k := 2) (show 0 < ε / 4 by positivity)
  set C_div : ℝ := Nat.divisorRpowBoundConst (ε / 4)
  have hC_div_pos : 0 < C_div := Nat.divisorRpowBoundConst_pos (by positivity)
  set C_plus : ℝ := 20 * C_Hua ^ 2 * C_div * C_log
  have hCp_pos : 0 < C_plus := mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hCHua_pos))
    hC_div_pos) (lt_of_lt_of_le zero_lt_one hC_log_ge1)
  refine ⟨C_plus, hCp_pos, fun {P β} hP {w q a} hq hqP ha _ ↦ ?_⟩
  have hP_pos : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hq_posR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hd_bound : ∀ d ∈ majorTruncDivisorSet P β w,
      ‖((μ d : ℂ) / ((q : ℂ) ^ 2 * (d : ℂ))) *
          ∑ c ∈ ((extendedFreqSet q).erase 0).filter (isGoodMajorFreq P β q d),
            (‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) c‖ ^ 2 : ℂ) *
              ∫ u in P..(2 * P), ∫ η in (0 : ℝ)..(Real.sqrt P / d),
                stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (c : ℝ) * η / (q : ℝ))‖ ≤
      10 * C_Hua ^ 2 * P * (q : ℝ) ^ (ε / 2) * (q.divisors.card : ℝ) *
        (Real.log (2 * (q : ℝ)) + 1) * (d : ℝ)⁻¹ := by
    intro d hd
    have hd_mem := mem_majorTruncDivisorSet_iff.mp hd
    have hd1 : 1 ≤ d := one_le_of_mem_majorTruncDivisorSet hd
    have hd_posR : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hB_pos : 0 < Real.sqrt P / (d : ℝ) :=
      div_pos (Real.sqrt_pos.mpr hP_pos) hd_posR
    have hμ_le : ‖(μ d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    have hc_term : ∀ c ∈ ((extendedFreqSet q).erase 0).filter (isGoodMajorFreq P β q d),
        ‖(‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) c‖ ^ 2 : ℂ) *
            ∫ u in P..(2 * P), ∫ η in (0 : ℝ)..(Real.sqrt P / d),
              stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (c : ℝ) * η / (q : ℝ))‖ ≤
        5 * C_Hua ^ 2 * P * (q : ℝ) ^ (2 + ε / 2) *
          ((Nat.gcd q c.natAbs : ℝ) / (c.natAbs : ℝ)) := by
      intro c hc
      rw [Finset.mem_filter, Finset.mem_erase] at hc
      have hc_ne : c ≠ 0 := hc.1.1
      have hc_pos : (0 : ℝ) < |(c : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hc_ne)
      have hc_natAbs : (c.natAbs : ℝ) = |(c : ℝ)| := natCast_natAbs_eq_abs c
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      have hU := hHua q (a : ℤ) c (d : ℤ) hq (by simpa using ha)
        (Int.squarefree_natCast.mpr hd_mem.2.2.1)
      have hU_sq : ‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) c‖ ^ 2 ≤
          C_Hua ^ 2 * (q : ℝ) ^ (1 + ε / 2) * (Nat.gcd q c.natAbs : ℝ) := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hU 2
        refine hsq.trans_eq ?_
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (1 / 2 + ε / 4)) 2,
          ← Real.rpow_mul hq_posR.le,
          ← Real.rpow_natCast ((Nat.gcd q c.natAbs : ℝ) ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        have he1 : (1 / 2 + ε / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 + ε / 2 := by push_cast; ring
        have he2 : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
        rw [he1, he2, Real.rpow_one]
      have hint_u : ‖∫ u in P..(2 * P), ∫ η in (0 : ℝ)..(Real.sqrt P / d),
          stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (c : ℝ) * η / (q : ℝ))‖ ≤
          5 * P * (q : ℝ) / (c.natAbs : ℝ) := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := 5 * (q : ℝ) / (c.natAbs : ℝ)) fun u hu ↦ ?_).trans_eq ?_
        · rw [Set.uIoc_of_le (by linarith)] at hu
          have htit := norm_intervalIntegral_stdExp_le hB_pos
            (fun η _ ↦ hasDerivAt_cubicDiffPhase_line β u d q c η)
            (monotone_or_antitone_cubicDiffPhase_deriv (by linarith [hu.1]) d q β c)
            (div_pos hc_pos (by positivity))
            (fun η hη ↦ hc.2 u ⟨hu.1.le, hu.2⟩ η ⟨hη.1.le, hη.2.le⟩)
          refine htit.trans_eq ?_
          rw [hc_natAbs]; field_simp [hc_pos.ne', hq_posR.ne']
        · rw [show 2 * P - P = P by ring, abs_of_pos hP_pos]; ring
      calc ‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) c‖ ^ 2 * ‖∫ u in P..(2 * P), _‖
          ≤ (C_Hua ^ 2 * (q : ℝ) ^ (1 + ε / 2) * (Nat.gcd q c.natAbs : ℝ)) *
              (5 * P * (q : ℝ) / (c.natAbs : ℝ)) :=
            mul_le_mul hU_sq hint_u (norm_nonneg _) (by positivity)
        _ = 5 * C_Hua ^ 2 * P * ((q : ℝ) ^ (1 + ε / 2) * (q : ℝ)) *
              ((Nat.gcd q c.natAbs : ℝ) / (c.natAbs : ℝ)) := by ring
        _ = 5 * C_Hua ^ 2 * P * (q : ℝ) ^ (2 + ε / 2) *
              ((Nat.gcd q c.natAbs : ℝ) / (c.natAbs : ℝ)) := by
            rw [← Real.rpow_add_one hq_posR.ne', show (1 + ε / 2 : ℝ) + 1 = 2 + ε / 2 by ring]
    have hsum_c :
        ∑ c ∈ ((extendedFreqSet q).erase 0).filter (isGoodMajorFreq P β q d),
            (Nat.gcd q c.natAbs : ℝ) / (c.natAbs : ℝ) ≤
          2 * ((q.divisors.card : ℝ) * (Real.log (2 * (q : ℝ)) + 1)) := by
      have hfib : ∀ c ∈ ((extendedFreqSet q).erase 0).filter (isGoodMajorFreq P β q d),
          c.natAbs ∈ Finset.Icc 1 (2 * q) := fun c hc ↦ by
        rw [Finset.mem_filter, Finset.mem_erase] at hc
        exact Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hc.1.1,
          natAbs_le_two_mul_of_mem_extendedFreqSet hc.1.2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hfib]
      have hcard2 : ∀ k ∈ Finset.Icc 1 (2 * q),
          ∑ c ∈ (((extendedFreqSet q).erase 0).filter (isGoodMajorFreq P β q d)).filter
              (fun c ↦ c.natAbs = k),
            (Nat.gcd q c.natAbs : ℝ) / (c.natAbs : ℝ) ≤
          2 * ((Nat.gcd q k : ℝ) / (k : ℝ)) := fun k _ ↦ by
        have hcongr : ∑ c ∈ (((extendedFreqSet q).erase 0).filter (isGoodMajorFreq P β q d)).filter
              (fun c ↦ c.natAbs = k), (Nat.gcd q c.natAbs : ℝ) / (c.natAbs : ℝ) =
            ∑ _c ∈ (((extendedFreqSet q).erase 0).filter (isGoodMajorFreq P β q d)).filter
              (fun c ↦ c.natAbs = k), (Nat.gcd q k : ℝ) / (k : ℝ) :=
          Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        have hsub2 : (((extendedFreqSet q).erase 0).filter (isGoodMajorFreq P β q d)).filter
            (fun c ↦ c.natAbs = k) ⊆ ({(k : ℤ), -(k : ℤ)} : Finset ℤ) := fun c hc ↦ by
          have hk_eq := (Finset.mem_filter.mp hc).2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Int.natAbs_eq_iff.mp hk_eq
        have hcard_le : ((((extendedFreqSet q).erase 0).filter (isGoodMajorFreq P β q d)).filter
            (fun c ↦ c.natAbs = k)).card ≤ 2 :=
          (Finset.card_le_card hsub2).trans ((Finset.card_insert_le _ _).trans (by simp))
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
      refine (Finset.sum_le_sum hcard2).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Nat.cast_mul] using sum_Icc_gcd_div_le hq (by omega : 1 ≤ 2 * q)) zero_le_two
    have hnorm_c :
        ‖∑ c ∈ ((extendedFreqSet q).erase 0).filter (isGoodMajorFreq P β q d),
          (‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) c‖ ^ 2 : ℂ) *
            ∫ u in P..(2 * P), ∫ η in (0 : ℝ)..(Real.sqrt P / d),
              stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (c : ℝ) * η / (q : ℝ))‖ ≤
        10 * C_Hua ^ 2 * P * (q : ℝ) ^ (2 + ε / 2) * (q.divisors.card : ℝ) *
          (Real.log (2 * (q : ℝ)) + 1) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hc_term).trans ?_)
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hsum_c (by positivity)).trans_eq (by ring)
    have hq_exp : (q : ℝ) ^ (2 + ε / 2) / (q : ℝ) ^ 2 = (q : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_sub hq_posR]; congr 1; push_cast; ring
    calc ‖(μ d : ℂ)‖ / ((q : ℝ) ^ 2 * (d : ℝ)) * ‖∑ c ∈ _, _‖
        ≤ (1 / ((q : ℝ) ^ 2 * (d : ℝ))) *
            (10 * C_Hua ^ 2 * P * (q : ℝ) ^ (2 + ε / 2) * (q.divisors.card : ℝ) *
              (Real.log (2 * (q : ℝ)) + 1)) :=
          mul_le_mul (div_le_div_of_nonneg_right hμ_le (by positivity)) hnorm_c (norm_nonneg _)
            (by positivity)
      _ = 10 * C_Hua ^ 2 * P * ((q : ℝ) ^ (2 + ε / 2) / (q : ℝ) ^ 2) * (q.divisors.card : ℝ) *
            (Real.log (2 * (q : ℝ)) + 1) * (d : ℝ)⁻¹ := by
          field_simp [hq_posR.ne', hd_posR.ne']
      _ = 10 * C_Hua ^ 2 * P * (q : ℝ) ^ (ε / 2) * (q.divisors.card : ℝ) *
            (Real.log (2 * (q : ℝ)) + 1) * (d : ℝ)⁻¹ := by rw [hq_exp]
  have hsub_D : majorTruncDivisorSet P β w ⊆ Finset.Icc 1 ⌊Real.sqrt P⌋₊ :=
    majorTruncDivisorSet_subset_Icc_sqrt P β w
  have hharm : ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊, (d : ℝ)⁻¹ ≤ Real.log P + 1 :=
    sum_Icc_sqrt_inv_le_log_add_one hP1
  have hlog2q : Real.log (2 * (q : ℝ)) + 1 ≤ 2 * (Real.log P + 1) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : Real.log (2 * (q : ℝ)) ≤ Real.log 2 + Real.log P := by
      rw [Real.log_mul two_pos.ne' hq_posR.ne']
      linarith [Real.log_le_log hq_posR hqP]
    linarith [Real.log_nonneg hP1]
  have hdiv_q : (q.divisors.card : ℝ) ≤ C_div * P ^ (ε / 4) :=
    (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (by positivity : 0 < ε / 4) q).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq_posR.le hqP (by positivity)) hC_div_pos.le)
  have hq_rpow : (q : ℝ) ^ (ε / 2) ≤ P ^ (ε / 2) := Real.rpow_le_rpow hq_posR.le hqP (by positivity)
  have hq1R : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hlog2q_nn : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
  have hlog_sq := hlog_le P hP1
  calc ‖∑ d ∈ majorTruncDivisorSet P β w, _‖
      ≤ ∑ d ∈ majorTruncDivisorSet P β w,
          10 * C_Hua ^ 2 * P * (q : ℝ) ^ (ε / 2) * (q.divisors.card : ℝ) *
            (Real.log (2 * (q : ℝ)) + 1) * (d : ℝ)⁻¹ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hd_bound)
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊,
          10 * C_Hua ^ 2 * P * (q : ℝ) ^ (ε / 2) * (q.divisors.card : ℝ) *
            (Real.log (2 * (q : ℝ)) + 1) * (d : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_D fun _ _ _ ↦ by positivity
    _ = 10 * C_Hua ^ 2 * P * (q : ℝ) ^ (ε / 2) * (q.divisors.card : ℝ) *
          (Real.log (2 * (q : ℝ)) + 1) * ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊, (d : ℝ)⁻¹ := by
        rw [← Finset.mul_sum]
    _ ≤ 10 * C_Hua ^ 2 * P * P ^ (ε / 2) * (C_div * P ^ (ε / 4)) *
          (2 * (Real.log P + 1)) * (Real.log P + 1) := by
        have := Real.log_nonneg hP1
        gcongr
    _ = 20 * C_Hua ^ 2 * C_div * P * P ^ (ε / 2) * P ^ (ε / 4) * (Real.log P + 1) ^ 2 := by ring
    _ ≤ 20 * C_Hua ^ 2 * C_div * P * P ^ (ε / 2) * P ^ (ε / 4) * (C_log * P ^ (ε / 4)) :=
        mul_le_mul_of_nonneg_left hlog_sq (by positivity)
    _ = C_plus * (P * (P ^ (ε / 2) * P ^ (ε / 4) * P ^ (ε / 4))) := by dsimp only [C_plus]; ring
    _ = C_plus * P ^ (1 + ε) := by
        rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos,
          show ε / 2 + ε / 4 + ε / 4 = ε by ring, ← Real.rpow_one_add' hP_pos.le (by positivity)]

private lemma norm_bad_freq_sum_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C_minus > (0 : ℝ), ∀ {P : ℝ}, 4 ≤ P → ∀ {w q a : ℕ}, 1 ≤ q → (q : ℝ) ≤ P →
      Nat.Coprime a q → ∀ {α : ℝ}, α ∈ cubeMajorArc P (Real.sqrt P) q a →
        let β := α - (a : ℝ) / q
        [∀ d, DecidablePred (isGoodMajorFreq P β q d)] →
        ‖∑ d ∈ majorTruncDivisorSet P β w,
          ((μ d : ℂ) / ((q : ℂ) ^ 2 * (d : ℂ))) *
            ∑ c ∈ ((extendedFreqSet q).erase 0).filter (fun c ↦ ¬ isGoodMajorFreq P β q d c),
              (‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) c‖ ^ 2 : ℂ) *
                ∫ u in P..(2 * P), ∫ η in (0 : ℝ)..(Real.sqrt P / d),
                  stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (c : ℝ) * η / (q : ℝ))‖ ≤
          C_minus * P ^ (1 + ε) := by
  obtain ⟨C_Hua, hCHua_pos, hHua⟩ := norm_huaCubicSum_cube_mul_le (show 0 < ε / 4 by positivity)
  obtain ⟨C_log, hC_log_ge1, hlog_le⟩ :=
    exists_log_add_one_pow_le_rpow (k := 2) (show 0 < ε / 4 by positivity)
  set C_div : ℝ := Nat.divisorRpowBoundConst (ε / 4)
  have hC_div_pos : 0 < C_div := Nat.divisorRpowBoundConst_pos (by positivity)
  set C_minus : ℝ := 192 * C_Hua ^ 2 * C_div * C_log
  have hCm_pos : 0 < C_minus := mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hCHua_pos))
    hC_div_pos) (lt_of_lt_of_le zero_lt_one hC_log_ge1)
  refine ⟨C_minus, hCm_pos, fun {P} hP {w q a} hq hqP ha {α} hα ↦ ?_⟩
  intro β _
  have hP_pos : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hH_ge2 : 2 ≤ Real.sqrt P := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_le_half : Real.sqrt P ≤ P / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hH_ge2 (Real.sqrt_nonneg P)
    rw [Real.mul_self_sqrt hP_pos.le] at hmul; linarith
  have hq_posR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hβ_arc : |β| ≤ 1 / (6 * Real.sqrt P * P) := by
    have h1 := (mem_cubeMajorArc_iff.mp hα).2
    rw [show (q : ℝ) * α - (a : ℝ) = (q : ℝ) * β by dsimp only [β]; field_simp [hq_posR.ne'],
      abs_mul, abs_of_pos hq_posR] at h1
    have hq1R : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
    nlinarith [abs_nonneg β]
  have hd_bound : ∀ d ∈ majorTruncDivisorSet P β w,
      ‖((μ d : ℂ) / ((q : ℂ) ^ 2 * (d : ℂ))) *
          ∑ c ∈ ((extendedFreqSet q).erase 0).filter (fun c ↦ ¬ isGoodMajorFreq P β q d c),
            (‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) c‖ ^ 2 : ℂ) *
              ∫ u in P..(2 * P), ∫ η in (0 : ℝ)..(Real.sqrt P / d),
                stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (c : ℝ) * η / (q : ℝ))‖ ≤
      192 * C_Hua ^ 2 * P * (q : ℝ) ^ (ε / 2) * (q.divisors.card : ℝ) *
        (Real.log P + 1) * (d : ℝ)⁻¹ := by
    intro d hd
    have hd_mem := mem_majorTruncDivisorSet_iff.mp hd
    have hd1 : 1 ≤ d := one_le_of_mem_majorTruncDivisorSet hd
    have hd_posR : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    let C_bad := ((extendedFreqSet q).erase 0).filter (fun c ↦ ¬ isGoodMajorFreq P β q d c)
    change ‖((μ d : ℂ) / ((q : ℂ) ^ 2 * (d : ℂ))) * ∑ c ∈ C_bad, _‖ ≤ _
    rcases C_bad.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.sum_empty, mul_zero, norm_zero]
      have := Real.log_nonneg hP1; positivity
    · have hc_range : ∀ c ∈ C_bad,
          0 < |β| ∧ c.natAbs ≤ ⌊24 * (q : ℝ) * (d : ℝ) * |β| * P ^ 2⌋₊ := by
        intro c hc
        rw [Finset.mem_filter, Finset.mem_erase] at hc
        have hc_ne : c ≠ 0 := hc.1.1
        have hnot := hc.2
        unfold isGoodMajorFreq at hnot
        push Not at hnot
        rcases hnot with ⟨u₀, hu₀, η₀, hη₀, hlt⟩
        have hdη_le : (d : ℝ) * η₀ ≤ Real.sqrt P :=
          (mul_le_mul_of_nonneg_left hη₀.2 hd_posR.le).trans_eq (mul_div_cancel₀ _ hd_posR.ne')
        have hsq_le : 3 * ((d : ℝ) * η₀ + u₀) ^ 2 ≤ (75 / 4 : ℝ) * P ^ 2 := by
          have := pow_le_pow_left₀ (add_nonneg (mul_nonneg hd_posR.le hη₀.1) (by linarith [hu₀.1]))
            (by linarith [hu₀.2] : (d : ℝ) * η₀ + u₀ ≤ (5 / 2 : ℝ) * P) 2
          linarith
        have hmul_q := mul_lt_mul_of_pos_left hlt hq_posR
        have hmul_lhs : (q : ℝ) * (|(c : ℝ)| / (5 * (q : ℝ))) = |(c : ℝ)| / 5 := by
          field_simp [hq_posR.ne']
        have hmul_rhs :
            (q : ℝ) * |3 * (d : ℝ) * β * ((d : ℝ) * η₀ + u₀) ^ 2 - (c : ℝ) / (q : ℝ)| =
              |3 * (q : ℝ) * (d : ℝ) * β * ((d : ℝ) * η₀ + u₀) ^ 2 - (c : ℝ)| := by
          calc (q : ℝ) * |3 * (d : ℝ) * β * ((d : ℝ) * η₀ + u₀) ^ 2 - (c : ℝ) / (q : ℝ)|
              = |(q : ℝ)| *
                  |3 * (d : ℝ) * β * ((d : ℝ) * η₀ + u₀) ^ 2 - (c : ℝ) / (q : ℝ)| := by
                rw [abs_of_pos hq_posR]
            _ = |(q : ℝ) * (3 * (d : ℝ) * β * ((d : ℝ) * η₀ + u₀) ^ 2 - (c : ℝ) / (q : ℝ))| :=
                (abs_mul _ _).symm
            _ = |3 * (q : ℝ) * (d : ℝ) * β * ((d : ℝ) * η₀ + u₀) ^ 2 - (c : ℝ)| := by
                congr 1; field_simp [hq_posR.ne']
        rw [hmul_lhs, hmul_rhs] at hmul_q
        have hrev : |(c : ℝ)| - |3 * (q : ℝ) * (d : ℝ) * β * ((d : ℝ) * η₀ + u₀) ^ 2| ≤
            |3 * (q : ℝ) * (d : ℝ) * β * ((d : ℝ) * η₀ + u₀) ^ 2 - (c : ℝ)| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
        have h45 : (4 / 5 : ℝ) * |(c : ℝ)| <
            (75 / 4 : ℝ) * (q : ℝ) * (d : ℝ) * |β| * P ^ 2 := by
          have habs_prod : |3 * (q : ℝ) * (d : ℝ) * β * ((d : ℝ) * η₀ + u₀) ^ 2| ≤
              (75 / 4 : ℝ) * (q : ℝ) * (d : ℝ) * |β| * P ^ 2 := by
            rw [show 3 * (q : ℝ) * (d : ℝ) * β * ((d : ℝ) * η₀ + u₀) ^ 2 =
                ((q : ℝ) * (d : ℝ) * β) * (3 * ((d : ℝ) * η₀ + u₀) ^ 2) by ring,
              abs_mul, abs_mul, abs_mul, abs_of_pos hq_posR, abs_of_pos hd_posR,
              abs_of_nonneg (by positivity : 0 ≤ 3 * ((d : ℝ) * η₀ + u₀) ^ 2)]
            exact (mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans_eq (by ring)
          linarith
        have hc_ge1 : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc_ne
        have hβ_pos : 0 < |β| := by
          by_contra h0
          have hb0 : |β| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg β)
          rw [hb0] at h45; linarith
        refine ⟨hβ_pos, Nat.le_floor ?_⟩
        have hc_nat : (c.natAbs : ℝ) = |(c : ℝ)| := natCast_natAbs_eq_abs c
        rw [hc_nat]; linarith
      rcases hne with ⟨c₀, hc₀⟩
      have hβ_pos : 0 < |β| := (hc_range c₀ hc₀).1
      set M : ℕ := ⌊24 * (q : ℝ) * (d : ℝ) * |β| * P ^ 2⌋₊
      have hM_le : (M : ℝ) ≤ 24 * (q : ℝ) * (d : ℝ) * |β| * P ^ 2 :=
        Nat.floor_le (by positivity)
      have hint_c : ∀ c ∈ C_bad,
          ‖∫ u in P..(2 * P), ∫ η in (0 : ℝ)..(Real.sqrt P / d),
            stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (c : ℝ) * η / (q : ℝ))‖ ≤
          4 * (Real.log P + 1) / (P * (d : ℝ) * |β|) := by
        intro c _
        rw [intervalIntegral_swap_of_continuous
          (f := fun u η ↦ stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (c : ℝ) * η / (q : ℝ)))
          (by dsimp only [Function.uncurry, cubicDiffPhase]; fun_prop) (by linarith)
          (by positivity)]
        have hrew_inner : ∀ η : ℝ,
            (∫ u in P..(2 * P),
              stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (c : ℝ) * η / (q : ℝ))) =
            stdExp (β * (d : ℝ) ^ 3 * η ^ 3 - (c : ℝ) * η / (q : ℝ)) *
              dyadicQuadOscIntegral (3 * η ^ 2 * (d : ℝ) ^ 2 * β)
                (3 * η * (d : ℝ) * β) P := fun η ↦ by
          rw [dyadicQuadOscIntegral_def, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          rw [← stdExp_add]; dsimp only [cubicDiffPhase]; congr 1; ring
        simp_rw [hrew_inner]
        have hB : 0 ≤ Real.sqrt P / (d : ℝ) := by positivity
        refine (intervalIntegral.norm_integral_le_integral_norm hB).trans ?_
        set A₀ : ℝ := P ^ 2 * (d : ℝ) * |β|
        have hA₀_pos : 0 < A₀ := by dsimp only [A₀]; positivity
        have hint_rhs : IntervalIntegrable (fun η : ℝ ↦ 2 * P * (1 + A₀ * η)⁻¹)
            MeasureTheory.volume 0 (Real.sqrt P / d) :=
          ContinuousOn.intervalIntegrable (continuousOn_const.mul
            ((Continuous.continuousOn (by fun_prop : Continuous fun x : ℝ ↦ 1 + A₀ * x)).inv₀
              fun η hη ↦ by rw [Set.uIcc_of_le hB] at hη; nlinarith [hη.1]))
        have hmono : (∫ η in (0 : ℝ)..(Real.sqrt P / d),
            ‖stdExp (β * (d : ℝ) ^ 3 * η ^ 3 - (c : ℝ) * η / (q : ℝ)) *
              dyadicQuadOscIntegral (3 * η ^ 2 * (d : ℝ) ^ 2 * β)
                (3 * η * (d : ℝ) * β) P‖) ≤
            ∫ η in (0 : ℝ)..(Real.sqrt P / d), 2 * P * (1 + A₀ * η)⁻¹ := by
          refine intervalIntegral.integral_mono_on hB
            ((by
              simp_rw [← hrew_inner]
              exact (intervalIntegrable_parametric_of_continuous
                (f := fun η u ↦
                  stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (c : ℝ) * η / (q : ℝ)))
                (by dsimp only [Function.uncurry, cubicDiffPhase]; fun_prop) hB
                (by linarith)).norm))
            hint_rhs
            fun η hη ↦ ?_
          rw [norm_mul, norm_stdExp, one_mul]
          exact (norm_dyadicQuadOscIntegral_cubicDiff_le hP_pos.le hη.1 hd_posR.le β).trans_eq
            (by dsimp only [A₀]; rw [div_eq_mul_inv]; ring_nf)
        have hftc : (∫ η in (0 : ℝ)..(Real.sqrt P / d), 2 * P * (1 + A₀ * η)⁻¹) =
            2 * P * A₀⁻¹ * Real.log (1 + A₀ * (Real.sqrt P / d)) := by
          have hderiv : ∀ η ∈ Set.uIcc 0 (Real.sqrt P / d),
              HasDerivAt (fun t : ℝ ↦ 2 * P * A₀⁻¹ * Real.log (1 + A₀ * t))
                (2 * P * (1 + A₀ * η)⁻¹) η := fun η hη ↦ by
            rw [Set.uIcc_of_le hB] at hη
            have hpos : 0 < 1 + A₀ * η := by nlinarith [hη.1]
            have hc1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + A₀ * t))
                ((1 + A₀ * η)⁻¹ * A₀) η :=
              (Real.hasDerivAt_log hpos.ne').comp (h := fun t : ℝ ↦ 1 + A₀ * t) η
                (by simpa using ((hasDerivAt_id η).const_mul A₀).const_add 1)
            convert hc1.const_mul (2 * P * A₀⁻¹) using 1
            field_simp [hA₀_pos.ne', hpos.ne']
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_rhs]
          simp only [mul_zero, add_zero, Real.log_one, sub_zero]
        have hlog_bound : Real.log (1 + A₀ * (Real.sqrt P / d)) ≤ 2 * (Real.log P + 1) := by
          have harg_le : 1 + A₀ * (Real.sqrt P / d) ≤ 2 * P := by
            have h1 : A₀ * (Real.sqrt P / d) = P ^ 2 * Real.sqrt P * |β| := by
              dsimp only [A₀]; field_simp [hd_posR.ne']
            have h2 : P ^ 2 * Real.sqrt P * |β| ≤ P / 6 := by
              calc P ^ 2 * Real.sqrt P * |β|
                  ≤ P ^ 2 * Real.sqrt P * (1 / (6 * Real.sqrt P * P)) :=
                    mul_le_mul_of_nonneg_left hβ_arc (by positivity)
                _ = P / 6 := by
                    have hH_ne : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hP_pos).ne'
                    field_simp [hH_ne, hP_pos.ne']
            linarith
          have hlog2 : Real.log 2 ≤ 1 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc Real.log (1 + A₀ * (Real.sqrt P / d))
              ≤ Real.log (2 * P) := Real.log_le_log (by positivity) harg_le
            _ = Real.log 2 + Real.log P := Real.log_mul two_pos.ne' hP_pos.ne'
            _ ≤ 2 * (Real.log P + 1) := by linarith [Real.log_nonneg hP1]
        refine hmono.trans (hftc.trans_le ?_)
        calc 2 * P * A₀⁻¹ * Real.log (1 + A₀ * (Real.sqrt P / d))
            ≤ 2 * P * A₀⁻¹ * (2 * (Real.log P + 1)) :=
              mul_le_mul_of_nonneg_left hlog_bound (by positivity)
          _ = 4 * (Real.log P + 1) / (P * (d : ℝ) * |β|) := by
              dsimp only [A₀]; field_simp [hP_pos.ne', hd_posR.ne', hβ_pos.ne']; ring
      have hsum_U : ∑ c ∈ C_bad, ‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) c‖ ^ 2 ≤
          48 * C_Hua ^ 2 * (q : ℝ) ^ (2 + ε / 2) * (q.divisors.card : ℝ) * (d : ℝ) *
            |β| * P ^ 2 := by
        have hc_U : ∀ c ∈ C_bad, ‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) c‖ ^ 2 ≤
            C_Hua ^ 2 * (q : ℝ) ^ (1 + ε / 2) * (Nat.gcd q c.natAbs : ℝ) := fun c _ ↦ by
          have hU := hHua q (a : ℤ) c (d : ℤ) hq (by simpa using ha)
            (Int.squarefree_natCast.mpr hd_mem.2.2.1)
          refine (pow_le_pow_left₀ (norm_nonneg _) hU 2).trans_eq ?_
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (1 / 2 + ε / 4)) 2,
            ← Real.rpow_mul hq_posR.le,
            ← Real.rpow_natCast ((Nat.gcd q c.natAbs : ℝ) ^ (1 / 2 : ℝ)) 2,
            ← Real.rpow_mul (Nat.cast_nonneg _)]
          have he1 : (1 / 2 + ε / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 + ε / 2 := by push_cast; ring
          have he2 : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
          rw [he1, he2, Real.rpow_one]
        have hfib : ∀ c ∈ C_bad, c.natAbs ∈ Finset.Icc 1 M := fun c hc ↦
          Finset.mem_Icc.mpr
            ⟨Int.natAbs_pos.mpr (Finset.mem_erase.mp (Finset.mem_filter.mp hc).1).1,
             (hc_range c hc).2⟩
        have hsum_gcd : ∑ c ∈ C_bad, (Nat.gcd q c.natAbs : ℝ) ≤
            2 * ((q.divisors.card : ℝ) * (M : ℝ)) := by
          rw [← Finset.sum_fiberwise_of_maps_to hfib]
          have hcard2 : ∀ k ∈ Finset.Icc 1 M,
              ∑ c ∈ C_bad.filter (fun c ↦ c.natAbs = k), (Nat.gcd q c.natAbs : ℝ) ≤
                2 * (Nat.gcd q k : ℝ) := fun k _ ↦ by
            have hcongr : ∑ c ∈ C_bad.filter (fun c ↦ c.natAbs = k), (Nat.gcd q c.natAbs : ℝ) =
                ∑ _c ∈ C_bad.filter (fun c ↦ c.natAbs = k), (Nat.gcd q k : ℝ) :=
              Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul]
            have hsub2 : C_bad.filter (fun c ↦ c.natAbs = k) ⊆ ({(k : ℤ), -(k : ℤ)} : Finset ℤ) :=
              fun c hc ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton]
                exact Int.natAbs_eq_iff.mp (Finset.mem_filter.mp hc).2
            have hle2 : (C_bad.filter (fun c ↦ c.natAbs = k)).card ≤ 2 :=
              (Finset.card_le_card hsub2).trans ((Finset.card_insert_le _ _).trans (by simp))
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle2) (Nat.cast_nonneg _)
          refine (Finset.sum_le_sum hcard2).trans ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_Icc_gcd_le_card_divisors_mul hq M) zero_le_two
        calc ∑ c ∈ C_bad, ‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) c‖ ^ 2
            ≤ ∑ c ∈ C_bad, C_Hua ^ 2 * (q : ℝ) ^ (1 + ε / 2) * (Nat.gcd q c.natAbs : ℝ) :=
              Finset.sum_le_sum hc_U
          _ = C_Hua ^ 2 * (q : ℝ) ^ (1 + ε / 2) * ∑ c ∈ C_bad, (Nat.gcd q c.natAbs : ℝ) := by
              rw [← Finset.mul_sum]
          _ ≤ C_Hua ^ 2 * (q : ℝ) ^ (1 + ε / 2) *
                (2 * ((q.divisors.card : ℝ) * (24 * (q : ℝ) * (d : ℝ) * |β| * P ^ 2))) :=
              mul_le_mul_of_nonneg_left
                (hsum_gcd.trans (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg _)) zero_le_two))
                (by positivity)
          _ = 48 * C_Hua ^ 2 * ((q : ℝ) ^ (1 + ε / 2) * (q : ℝ)) * (q.divisors.card : ℝ) *
                (d : ℝ) * |β| * P ^ 2 := by ring
          _ = 48 * C_Hua ^ 2 * (q : ℝ) ^ (2 + ε / 2) * (q.divisors.card : ℝ) * (d : ℝ) *
                |β| * P ^ 2 := by
              rw [← Real.rpow_add_one hq_posR.ne', show (1 + ε / 2 : ℝ) + 1 = 2 + ε / 2 by ring]
      have hμ_le : ‖(μ d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
      have hsum_prod : ‖∑ c ∈ C_bad, (‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) c‖ ^ 2 : ℂ) *
            ∫ u in P..(2 * P), ∫ η in (0 : ℝ)..(Real.sqrt P / d),
              stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (c : ℝ) * η / (q : ℝ))‖ ≤
          (48 * C_Hua ^ 2 * (q : ℝ) ^ (2 + ε / 2) * (q.divisors.card : ℝ) * (d : ℝ) *
            |β| * P ^ 2) * (4 * (Real.log P + 1) / (P * (d : ℝ) * |β|)) := by
        refine (norm_sum_le _ _).trans ?_
        have hpt : ∀ c ∈ C_bad,
            ‖(‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) c‖ ^ 2 : ℂ) *
                ∫ u in P..(2 * P), ∫ η in (0 : ℝ)..(Real.sqrt P / d),
                  stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (c : ℝ) * η / (q : ℝ))‖ ≤
              ‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) c‖ ^ 2 *
                (4 * (Real.log P + 1) / (P * (d : ℝ) * |β|)) := fun c hc ↦ by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hint_c c hc) (sq_nonneg _)
        refine (Finset.sum_le_sum hpt).trans ?_
        rw [← Finset.sum_mul]
        have := Real.log_nonneg hP1
        exact mul_le_mul_of_nonneg_right hsum_U (by positivity)
      have hq_exp : (q : ℝ) ^ (2 + ε / 2) / (q : ℝ) ^ 2 = (q : ℝ) ^ (ε / 2) := by
        rw [← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_sub hq_posR]; congr 1; push_cast; ring
      calc ‖(μ d : ℂ)‖ / ((q : ℝ) ^ 2 * (d : ℝ)) * ‖∑ c ∈ C_bad, _‖
          ≤ (1 / ((q : ℝ) ^ 2 * (d : ℝ))) *
              ((48 * C_Hua ^ 2 * (q : ℝ) ^ (2 + ε / 2) * (q.divisors.card : ℝ) * (d : ℝ) *
                |β| * P ^ 2) * (4 * (Real.log P + 1) / (P * (d : ℝ) * |β|))) :=
            mul_le_mul (div_le_div_of_nonneg_right hμ_le (by positivity)) hsum_prod
              (norm_nonneg _) (by positivity)
        _ = 192 * C_Hua ^ 2 * P * ((q : ℝ) ^ (2 + ε / 2) / (q : ℝ) ^ 2) *
              (q.divisors.card : ℝ) * (Real.log P + 1) * (d : ℝ)⁻¹ := by
            field_simp [hq_posR.ne', hd_posR.ne', hP_pos.ne', hβ_pos.ne']; ring
        _ = 192 * C_Hua ^ 2 * P * (q : ℝ) ^ (ε / 2) * (q.divisors.card : ℝ) *
              (Real.log P + 1) * (d : ℝ)⁻¹ := by rw [hq_exp]
  have hsub_D : majorTruncDivisorSet P β w ⊆ Finset.Icc 1 ⌊Real.sqrt P⌋₊ :=
    majorTruncDivisorSet_subset_Icc_sqrt P β w
  have hharm : ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊, (d : ℝ)⁻¹ ≤ Real.log P + 1 :=
    sum_Icc_sqrt_inv_le_log_add_one hP1
  have hdiv_q : (q.divisors.card : ℝ) ≤ C_div * P ^ (ε / 4) :=
    (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (by positivity : 0 < ε / 4) q).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq_posR.le hqP (by positivity)) hC_div_pos.le)
  have hq_rpow : (q : ℝ) ^ (ε / 2) ≤ P ^ (ε / 2) := Real.rpow_le_rpow hq_posR.le hqP (by positivity)
  have hlog_sq := hlog_le P hP1
  calc ‖∑ d ∈ majorTruncDivisorSet P β w, _‖
      ≤ ∑ d ∈ majorTruncDivisorSet P β w,
          192 * C_Hua ^ 2 * P * (q : ℝ) ^ (ε / 2) * (q.divisors.card : ℝ) *
            (Real.log P + 1) * (d : ℝ)⁻¹ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hd_bound)
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊,
          192 * C_Hua ^ 2 * P * (q : ℝ) ^ (ε / 2) * (q.divisors.card : ℝ) *
            (Real.log P + 1) * (d : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_D fun _ _ _ ↦ by
          have := Real.log_nonneg hP1; positivity
    _ = 192 * C_Hua ^ 2 * P * (q : ℝ) ^ (ε / 2) * (q.divisors.card : ℝ) *
          (Real.log P + 1) * ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊, (d : ℝ)⁻¹ := by
        rw [← Finset.mul_sum]
    _ ≤ 192 * C_Hua ^ 2 * P * P ^ (ε / 2) * (C_div * P ^ (ε / 4)) *
          (Real.log P + 1) * (Real.log P + 1) := by
        have := Real.log_nonneg hP1; gcongr
    _ = 192 * C_Hua ^ 2 * C_div * P * P ^ (ε / 2) * P ^ (ε / 4) * (Real.log P + 1) ^ 2 := by ring
    _ ≤ 192 * C_Hua ^ 2 * C_div * P * P ^ (ε / 2) * P ^ (ε / 4) * (C_log * P ^ (ε / 4)) :=
        mul_le_mul_of_nonneg_left hlog_sq (by positivity)
    _ = C_minus * (P * (P ^ (ε / 2) * P ^ (ε / 4) * P ^ (ε / 4))) := by
        dsimp only [C_minus]; ring
    _ = C_minus * P ^ (1 + ε) := by
        rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos,
          show ε / 2 + ε / 4 + ε / 4 = ε by ring, ← Real.rpow_one_add' hP_pos.le (by positivity)]

private lemma sum_extendedFreqSet_split (q : ℕ) (coeff : ℂ) (f : ℤ → ℂ) (P_good : ℤ → Prop)
    [DecidablePred P_good] :
    coeff * (∑ c ∈ extendedFreqSet q, f c) =
      coeff * f 0 +
        (coeff * (∑ c ∈ ((extendedFreqSet q).erase 0).filter P_good, f c) +
         coeff * (∑ c ∈ ((extendedFreqSet q).erase 0).filter (fun c ↦ ¬ P_good c), f c)) := by
  rw [← Finset.sum_erase_add _ _ (zero_mem_extendedFreqSet q),
    ← Finset.sum_filter_add_sum_filter_not ((extendedFreqSet q).erase 0) P_good]
  ring

/-- Lemma 4.1 (`\label{L37}`): second application of Poisson summation on major arcs.
For every $\varepsilon > 0$, there exists $C > 0$ such that uniformly for $P \ge 1$, $w \ge 1$,
$1 \le q \le P$, $\gcd(a, q) = 1$, and $\alpha \in \mathfrak{M}(q, a)$ with $\beta = \alpha - a/q$,
$\|F^*_w(\alpha) - \mathscr{S}_0(\alpha, w) K(\beta)\| \le C P^{1 + \varepsilon}$. -/
theorem norm_majorTruncCubicSum_sub_singularSeries_mul_le :
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (P : ℝ), 1 ≤ P → ∀ (w : ℕ), 1 ≤ w →
      ∀ {q a : ℕ}, 1 ≤ q → q ≤ ⌊P⌋₊ → Nat.Coprime a q →
        ∀ {α : ℝ}, α ∈ cubeMajorArc P (Real.sqrt P) q a →
          let β := α - (a : ℝ) / q
          ‖majorTruncCubicSum P β w q (a : ℤ) α -
              majorTruncSingularSeries P β q (a : ℤ) w *
                majorArcDoubleIntegral P β‖ ≤ C * P ^ (1 + ε) := by
  intro ε hε
  obtain ⟨C_log1, hC_log1_ge1, hlog1_le⟩ := exists_log_add_one_pow_le_rpow (k := 1) hε
  obtain ⟨C_plus, hCp_pos, hgood⟩ := norm_good_freq_sum_le hε
  obtain ⟨C_minus, hCm_pos, hbad⟩ := norm_bad_freq_sum_le hε
  set C_large : ℝ := 30 * C_log1 + C_plus + C_minus
  set C : ℝ := max C_large 32
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 32) (le_max_right _ _)
  refine ⟨C, hC_pos, fun P hP w hw {q a} hq1 hqP ha {α} hα ↦ ?_⟩
  intro β
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hq_posR : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hqP_R : (q : ℝ) ≤ P := (Nat.cast_le.mpr hqP).trans (Nat.floor_le hP_pos.le)
  by_cases hP4 : 4 ≤ P
  · classical
    obtain ⟨ExtSum, hExt⟩ : ∃ x : ℂ, x =
      ∑ d ∈ majorTruncDivisorSet P β w,
        ((μ d : ℂ) / ((q : ℂ) ^ 2 * (d : ℂ))) *
          ∑ c ∈ extendedFreqSet q,
            (‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) c‖ ^ 2 : ℂ) *
              ∫ u in P..(2 * P), ∫ η in (0 : ℝ)..(Real.sqrt P / d),
                stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (c : ℝ) * η / (q : ℝ)) := ⟨_, rfl⟩
    obtain ⟨GoodSum, hGood⟩ : ∃ x : ℂ, x =
      ∑ d ∈ majorTruncDivisorSet P β w,
        ((μ d : ℂ) / ((q : ℂ) ^ 2 * (d : ℂ))) *
          ∑ c ∈ ((extendedFreqSet q).erase 0).filter (isGoodMajorFreq P β q d),
            (‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) c‖ ^ 2 : ℂ) *
              ∫ u in P..(2 * P), ∫ η in (0 : ℝ)..(Real.sqrt P / d),
                stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (c : ℝ) * η / (q : ℝ)) := ⟨_, rfl⟩
    obtain ⟨BadSum, hBad⟩ : ∃ x : ℂ, x =
      ∑ d ∈ majorTruncDivisorSet P β w,
        ((μ d : ℂ) / ((q : ℂ) ^ 2 * (d : ℂ))) *
          ∑ c ∈ ((extendedFreqSet q).erase 0).filter (fun c ↦ ¬ isGoodMajorFreq P β q d c),
            (‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) c‖ ^ 2 : ℂ) *
              ∫ u in P..(2 * P), ∫ η in (0 : ℝ)..(Real.sqrt P / d),
                stdExp (β * cubicDiffPhase u ((d : ℝ) * η) - (c : ℝ) * η / (q : ℝ)) := ⟨_, rfl⟩
    have hsplit_ext : ExtSum =
        majorTruncSingularSeries P β q (a : ℤ) w * majorArcDoubleIntegral P β +
          GoodSum + BadSum := by
      rw [hExt, hGood, hBad]
      refine (Finset.sum_congr rfl fun d _ ↦
        sum_extendedFreqSet_split q _ _ (isGoodMajorFreq P β q d)).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← add_assoc]
      congr 2
      have hz := zero_freq_term_eq (β := β) (w := w) (q := q) hP_pos.le (a : ℤ)
      refine (Finset.sum_congr rfl fun d _ ↦ ?_).trans hz
      simp only [Int.cast_zero]
    have herr_poiss : ‖majorTruncCubicSum P β w q (a : ℤ) α - ExtSum‖ ≤
        30 * C_log1 * P ^ (1 + ε) := by
      rw [hExt]
      have h1 :=
        norm_majorTruncCubicSum_sub_extendedFreq_le (β := β) hP4 (w := w) (a := a) hq1 α rfl
      have h2 : Real.log P + 1 ≤ C_log1 * P ^ ε := by simpa using hlog1_le P hP
      refine h1.trans ?_
      calc 30 * P * (Real.log P + 1)
          ≤ 30 * P * (C_log1 * P ^ ε) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 30 * C_log1 * (P * P ^ ε) := by ring
        _ = 30 * C_log1 * P ^ (1 + ε) := by
            rw [← Real.rpow_one_add' hP_pos.le (by positivity)]
    have hgood_le : ‖GoodSum‖ ≤ C_plus * P ^ (1 + ε) := by
      rw [hGood]
      exact hgood hP4 (w := w) hq1 hqP_R ha (β := β)
    have hbad_le : ‖BadSum‖ ≤ C_minus * P ^ (1 + ε) := by
      rw [hBad]
      exact hbad hP4 (w := w) hq1 hqP_R ha hα
    have htri_eq : majorTruncCubicSum P β w q (a : ℤ) α -
        majorTruncSingularSeries P β q (a : ℤ) w * majorArcDoubleIntegral P β =
        (majorTruncCubicSum P β w q (a : ℤ) α - ExtSum) + (GoodSum + BadSum) := by
      rw [hsplit_ext]; ring
    rw [htri_eq]
    have hsum3 : ‖(majorTruncCubicSum P β w q (a : ℤ) α - ExtSum) + (GoodSum + BadSum)‖ ≤
        C_large * P ^ (1 + ε) := by
      refine ((norm_add_le _ _).trans (add_le_add herr_poiss
        ((norm_add_le _ _).trans (add_le_add hgood_le hbad_le)))).trans_eq ?_
      dsimp only [C_large]; ring
    exact hsum3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hP_lt4 : P < 4 := lt_of_not_ge hP4
    have hsqrt_lt2 : Real.sqrt P < 2 := (Real.sqrt_lt' two_pos).mpr (by linarith : P < 2 ^ 2)
    have hD_sub1 : majorTruncDivisorSet P β w ⊆ {1} := fun d hd ↦ by
      have hd1 := one_le_of_mem_majorTruncDivisorSet hd
      have hd_le := (mem_majorTruncDivisorSet_iff.mp hd).2.2.2.1
      have hd_lt2 : (d : ℝ) < 2 := hd_le.trans_lt hsqrt_lt2
      have hd_lt2N : d < 2 := by exact_mod_cast hd_lt2
      exact Finset.mem_singleton.mpr (by omega)
    have hF_le : ‖majorTruncCubicSum P β w q (a : ℤ) α‖ ≤ 4 := by
      rw [majorTruncCubicSum_def]
      have hd_le1 : ∀ d ∈ majorTruncDivisorSet P β w,
          ‖((μ d : ℂ) / ((q : ℂ) * (d : ℂ))) * ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
            stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
              quadGaussSum q (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ) ^ 2)
                (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ)) *
              dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 2 * β)
                (3 * (h : ℝ) * (d : ℝ) * β) P‖ ≤ 4 := fun d hd ↦ by
        obtain rfl : d = 1 := Finset.mem_singleton.mp (hD_sub1 hd)
        have hfl1 : ⌊Real.sqrt P / (1 : ℕ)⌋₊ ≤ 1 := by
          have hlt : Real.sqrt P / (1 : ℕ) < 2 := by simpa using hsqrt_lt2
          exact Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr hlt)
        have hIcc_sub : Finset.Icc 1 ⌊Real.sqrt P / (1 : ℕ)⌋₊ ⊆ {1} := fun h hh ↦ by
          rw [Finset.mem_Icc] at hh; exact Finset.mem_singleton.mpr (by omega)
        rw [norm_mul, norm_div, ArithmeticFunction.moebius_apply_one, Int.cast_one, norm_one,
          Nat.cast_one, mul_one, Complex.norm_natCast]
        have hh_le : ∀ h ∈ Finset.Icc 1 ⌊Real.sqrt P / (1 : ℕ)⌋₊,
            ‖stdExp (α * ((1 : ℕ) : ℝ) ^ 3 * (h : ℝ) ^ 3) *
              quadGaussSum q (3 * (a : ℤ) * ((1 : ℕ) : ℤ) ^ 3 * (h : ℤ) ^ 2)
                (3 * (a : ℤ) * ((1 : ℕ) : ℤ) ^ 3 * (h : ℤ)) *
              dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * ((1 : ℕ) : ℝ) ^ 2 * β)
                (3 * (h : ℝ) * ((1 : ℕ) : ℝ) * β) P‖ ≤ (q : ℝ) * 4 := fun h _ ↦ by
          rw [norm_mul, norm_mul, norm_stdExp, one_mul]
          have hS : ‖quadGaussSum q (3 * (a : ℤ) * ((1 : ℕ) : ℤ) ^ 3 * (h : ℤ) ^ 2)
              (3 * (a : ℤ) * ((1 : ℕ) : ℤ) ^ 3 * (h : ℤ))‖ ≤ q := by
            rw [quadGaussSum_def]; exact (norm_sum_le _ _).trans_eq (by simp [Nat.card_Icc])
          have hJ : ‖dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * ((1 : ℕ) : ℝ) ^ 2 * β)
              (3 * (h : ℝ) * ((1 : ℕ) : ℝ) * β) P‖ ≤ 4 :=
            (norm_dyadicQuadOscIntegral_le_self hP_pos.le _ _).trans hP_lt4.le
          exact mul_le_mul hS hJ (norm_nonneg _) (by positivity)
        have hsum_h : ‖∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / (1 : ℕ)⌋₊,
            stdExp (α * ((1 : ℕ) : ℝ) ^ 3 * (h : ℝ) ^ 3) *
              quadGaussSum q (3 * (a : ℤ) * ((1 : ℕ) : ℤ) ^ 3 * (h : ℤ) ^ 2)
                (3 * (a : ℤ) * ((1 : ℕ) : ℤ) ^ 3 * (h : ℤ)) *
              dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * ((1 : ℕ) : ℝ) ^ 2 * β)
                (3 * (h : ℝ) * ((1 : ℕ) : ℝ) * β) P‖ ≤ (q : ℝ) * 4 :=
          ((norm_sum_le _ _).trans (Finset.sum_le_sum hh_le)).trans
            ((Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub fun _ _ _ ↦ by positivity).trans_eq
              (Finset.sum_singleton _ _))
        exact (mul_le_mul_of_nonneg_left hsum_h (by positivity)).trans_eq
          (by field_simp [hq_posR.ne'])
      exact ((norm_sum_le _ _).trans (Finset.sum_le_sum hd_le1)).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg hD_sub1 fun _ _ _ ↦ by norm_num).trans_eq
          (Finset.sum_singleton _ _))
    have hS0_le : ‖majorTruncSingularSeries P β q (a : ℤ) w‖ ≤ 1 := by
      rw [majorTruncSingularSeries_def]
      have hd_le1 : ∀ d ∈ majorTruncDivisorSet P β w,
          ‖((μ d : ℂ) / ((q : ℂ) ^ 2 * (d : ℂ) ^ 2)) *
            (‖cubicGaussSum q ((a : ℤ) * (d : ℤ) ^ 3)‖ ^ 2 : ℂ)‖ ≤ 1 := fun d hd ↦ by
        obtain rfl : d = 1 := Finset.mem_singleton.mp (hD_sub1 hd)
        rw [norm_mul, norm_div, ArithmeticFunction.moebius_apply_one, Int.cast_one, norm_one,
          Nat.cast_one, one_pow, mul_one, norm_pow, Complex.norm_natCast, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), cubicGaussSum_def]
        have hU : ‖huaCubicSum q ((a : ℤ) * ((1 : ℕ) : ℤ) ^ 3) 0‖ ^ 2 ≤ (q : ℝ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_huaCubicSum_le _ _ _) 2
        exact (mul_le_mul_of_nonneg_left hU (by positivity)).trans_eq
          (by field_simp [hq_posR.ne'])
      exact ((norm_sum_le _ _).trans (Finset.sum_le_sum hd_le1)).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg hD_sub1 fun _ _ _ ↦ by norm_num).trans_eq
          (Finset.sum_singleton _ _))
    have hK_le : ‖majorArcDoubleIntegral P β‖ ≤ 8 :=
      (norm_majorArcDoubleIntegral_le_self hP_pos.le β).trans (by nlinarith [Real.sqrt_nonneg P])
    have hprod_le :
        ‖majorTruncSingularSeries P β q (a : ℤ) w * majorArcDoubleIntegral P β‖ ≤ 8 := by
      rw [norm_mul]
      exact (mul_le_mul hS0_le hK_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hsub_le : ‖majorTruncCubicSum P β w q (a : ℤ) α -
        majorTruncSingularSeries P β q (a : ℤ) w * majorArcDoubleIntegral P β‖ ≤ 32 :=
      ((norm_sub_le _ _).trans (add_le_add hF_le hprod_le)).trans (by norm_num)
    calc ‖majorTruncCubicSum P β w q (a : ℤ) α -
          majorTruncSingularSeries P β q (a : ℤ) w * majorArcDoubleIntegral P β‖
        ≤ 32 * 1 := by linarith
      _ ≤ C * P ^ (1 + ε) := mul_le_mul (le_max_right _ _)
          (Real.one_le_rpow hP (by positivity)) zero_le_one hC_pos.le

end Papers.arxiv_2409_16795
