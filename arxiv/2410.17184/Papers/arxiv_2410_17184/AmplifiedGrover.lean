module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kahlil Dozier, Justin Beltran, Kylie Berg,
   Hugo Matousek, Loqman Salamatian, Ethan Katz-Bassett, Dan Rubenstein, "Technical Report:
   Toward Applying Quantum Computing to Network Verification", arXiv:2410.17184,
   https://arxiv.org/abs/2410.17184, DOI: https://doi.org/10.1145/3696348.3696891. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Amplified Grover (Brassard–Høyer Amplitude Amplification) for Biased Link Failures

Formalization of the Amplified Grover enhancement in Section 4.2 of `arXiv:2410.17184`
(`main.tex:156, 267`), following Brassard–Høyer amplitude amplification:

- **Biased link-failure product state** (`biasedState n p`): initializes each of the `n` link
  qubits with failure probability `p ∈ [0, 1]`, producing Bernoulli product probabilities
  `p^(weight x) * (1 - p)^(n - weight x)`, Binomial layer probabilities
  `n.choose w * p^w * (1 - p)^(n - w)`, and expected failure count `n * p`.
- **Optimality of biased initialization** (`biased_prob_le_at_ratio`,
  `biased_prob_gt_uniform`): for a target failure count `w ≤ n`, the weight-`w` probability is
  maximized at `p = w / n`, strictly beating uniform Hadamard initialization (`p = 1 / 2`)
  whenever `2 * w ≠ n`.
- **Exact Brassard–Høyer Amplitude Amplification** (`goodProb_ampAmpIter`,
  `ampAmp_optimal_success`): for any unit initial state `ψ₀ : Qubits n` and Boolean verifier `f`
  with initial success probability `a = goodProb f ψ₀` and angle `θ = arcsin √a`, `t` amplitude
  amplification iterates yield exact success probability `sin²((2t + 1) θ)`, and
  `T = ⌊π / (4θ)⌋ ≤ π / (4 √a)` iterates succeed with probability at least `1 - a`.
- **Strict query-bound advantage for low-failure violations**
  (`amplifiedGrover_speedup_for_fixed_weight`): when violating failure patterns have Hamming
  weight `w` with `2 * w ≠ n`, setting `p = w / n` strictly increases the initial success
  probability over uniform Grover and strictly reduces the `π / (4 √a)` iteration bound.

## Main definitions

- `Papers.arxiv_2410_17184.biasedState`: product quantum state with per-qubit failure
  probability `p`.
- `Papers.arxiv_2410_17184.phaseFlip`, `Papers.arxiv_2410_17184.reflectAbout`,
  `Papers.arxiv_2410_17184.ampAmpStep`, `Papers.arxiv_2410_17184.ampAmpIter`: general
  amplitude amplification operators on `Cslib.Quantum.Qubits n`.
- `Papers.arxiv_2410_17184.goodProb`, `Papers.arxiv_2410_17184.ampAmpAngle`.

## Main results

- `Papers.arxiv_2410_17184.norm_biasedState`
- `Papers.arxiv_2410_17184.measureProb_biasedState_weightLayer`
- `Papers.arxiv_2410_17184.expected_weight_biasedState`
- `Papers.arxiv_2410_17184.biased_prob_gt_uniform`
- `Papers.arxiv_2410_17184.goodProb_ampAmpIter`
- `Papers.arxiv_2410_17184.ampAmp_optimal_success`
- `Papers.arxiv_2410_17184.amplifiedGrover_speedup_for_fixed_weight`
-/

public section

namespace Papers.arxiv_2410_17184

open Cslib.BitString Cslib.Quantum Finset Real

/-! ### Biased product state for link-failure distributions -/

/-- The `n`-qubit product state initializing each qubit with failure (`true`) probability `p`
and operational (`false`) probability `1 - p` (Section 4.2, `main.tex:267`). -/
noncomputable def biasedState (n : ℕ) (p : ℝ) : Cslib.Quantum.Qubits n :=
  WithLp.toLp 2 fun x : Fin n → Bool =>
    ((Real.sqrt (p ^ Cslib.BitString.weight x *
      (1 - p) ^ (n - Cslib.BitString.weight x)) : ℝ) : ℂ)

/-- Squared amplitude of basis string `x` in `biasedState n p` is the Bernoulli product
probability `p^(weight x) * (1 - p)^(n - weight x)`. -/
theorem norm_sq_biasedState_apply {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Cslib.BitString n) :
    ‖(biasedState n p).ofLp x‖ ^ 2 =
      p ^ Cslib.BitString.weight x * (1 - p) ^ (n - Cslib.BitString.weight x) := by
  have hnn : 0 ≤ p ^ Cslib.BitString.weight x * (1 - p) ^ (n - Cslib.BitString.weight x) :=
    mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)
  simp [biasedState, Complex.norm_real, Real.sq_sqrt hnn]

/-- Probability of measuring a single failure bitstring `x` in `biasedState n p`. -/
theorem measureProb_biasedState_singleton {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Cslib.BitString n) :
    Cslib.Quantum.measureProb (biasedState n p) {x} =
      p ^ Cslib.BitString.weight x * (1 - p) ^ (n - Cslib.BitString.weight x) := by
  simp [Cslib.Quantum.measureProb, norm_sq_biasedState_apply hp0 hp1]

/-- Probability of measuring a failure pattern of exact Hamming weight `w` in `biasedState n p`
is the Binomial probability `n.choose w * p^w * (1 - p)^(n - w)`. -/
theorem measureProb_biasedState_weightLayer {n w : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Cslib.Quantum.measureProb (biasedState n p) (Cslib.BitString.weightLayer n w) =
      (n.choose w : ℝ) * p ^ w * (1 - p) ^ (n - w) := by
  rw [Cslib.Quantum.measureProb]
  have hcongr : ∑ x ∈ Cslib.BitString.weightLayer n w, ‖(biasedState n p).ofLp x‖ ^ 2 =
      ∑ _x ∈ Cslib.BitString.weightLayer n w, p ^ w * (1 - p) ^ (n - w) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [norm_sq_biasedState_apply hp0 hp1, Cslib.BitString.mem_weightLayer.mp hx]
  rw [hcongr, Finset.sum_const, Cslib.BitString.card_weightLayer, nsmul_eq_mul]
  ring

/-- `biasedState n p` is a unit quantum state for every `p ∈ [0, 1]`. -/
theorem norm_biasedState {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖biasedState n p‖ = 1 := by
  have hsq : ‖biasedState n p‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Cslib.BitString n)))
      (t := Finset.range (n + 1))
      (g := fun x : Cslib.BitString n => Cslib.BitString.weight x)
      (f := fun x : Cslib.BitString n => ‖(biasedState n p).ofLp x‖ ^ 2)
      (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Cslib.BitString.weight_le_length x)))
    rw [← hfib]
    have hlayer : ∀ w ∈ Finset.range (n + 1),
        ∑ x ∈ Finset.univ.filter (fun x : Cslib.BitString n => Cslib.BitString.weight x = w),
          ‖(biasedState n p).ofLp x‖ ^ 2 =
          p ^ w * (1 - p) ^ (n - w) * (n.choose w : ℝ) := by
      intro w _
      have heq : Finset.univ.filter (fun x : Cslib.BitString n => Cslib.BitString.weight x = w) =
          Cslib.BitString.weightLayer n w := by
        ext x
        simp [Cslib.BitString.mem_weightLayer]
      rw [heq]
      have hm := measureProb_biasedState_weightLayer (n := n) (w := w) hp0 hp1
      rw [Cslib.Quantum.measureProb] at hm
      rw [hm]
      ring
    rw [Finset.sum_congr rfl hlayer, ← add_pow]
    simp
  nlinarith [norm_nonneg (biasedState n p)]

/-- At `p = 1 / 2`, every basis string has uniform squared probability `(1 / 2) ^ n`, recovering
the uniform Hadamard initialization of standard Grover's algorithm (`main.tex:267`). -/
theorem norm_sq_biasedState_half (n : ℕ) (x : Cslib.BitString n) :
    ‖(biasedState n (1 / 2)).ofLp x‖ ^ 2 = (1 / 2 : ℝ) ^ n := by
  rw [norm_sq_biasedState_apply (by norm_num) (by norm_num)]
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hsub, ← pow_add, Nat.add_sub_of_le (Cslib.BitString.weight_le_length x)]

/-- The expected number of failing links measured from `biasedState n p` is `n * p`
(`main.tex:267`). -/
theorem expected_weight_biasedState {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ x : Cslib.BitString n, (Cslib.BitString.weight x : ℝ) * ‖(biasedState n p).ofLp x‖ ^ 2 =
      (n : ℝ) * p := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Cslib.BitString n)))
    (t := Finset.range (n + 1))
    (g := fun x : Cslib.BitString n => Cslib.BitString.weight x)
    (f := fun x : Cslib.BitString n =>
      (Cslib.BitString.weight x : ℝ) * ‖(biasedState n p).ofLp x‖ ^ 2)
    (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Cslib.BitString.weight_le_length x)))
  rw [← hfib]
  have hlayer : ∀ w ∈ Finset.range (n + 1),
      ∑ x ∈ Finset.univ.filter (fun x : Cslib.BitString n => Cslib.BitString.weight x = w),
        (Cslib.BitString.weight x : ℝ) * ‖(biasedState n p).ofLp x‖ ^ 2 =
        (w : ℝ) * (n.choose w : ℝ) * p ^ w * (1 - p) ^ (n - w) := by
    intro w _
    have hcongr : ∑ x ∈ Finset.univ.filter
          (fun x : Cslib.BitString n => Cslib.BitString.weight x = w),
          (Cslib.BitString.weight x : ℝ) * ‖(biasedState n p).ofLp x‖ ^ 2 =
        ∑ _x ∈ Cslib.BitString.weightLayer n w,
          (w : ℝ) * (p ^ w * (1 - p) ^ (n - w)) := by
      have heq : Finset.univ.filter (fun x : Cslib.BitString n => Cslib.BitString.weight x = w) =
          Cslib.BitString.weightLayer n w := by
        ext x; simp [Cslib.BitString.mem_weightLayer]
      rw [heq]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [norm_sq_biasedState_apply hp0 hp1, Cslib.BitString.mem_weightLayer.mp hx]
    rw [hcongr, Finset.sum_const, Cslib.BitString.card_weightLayer, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hlayer]
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        ((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) * p ^ (j + 1) *
          (1 - p) ^ (m + 1 - (j + 1)) =
        ((m + 1 : ℕ) : ℝ) * p * (p ^ j * (1 - p) ^ (m - j) * (m.choose j : ℝ)) := by
      intro j _
      have hch : (m + 1).choose (j + 1) * (j + 1) = (m + 1) * m.choose j :=
        (Nat.add_one_mul_choose_eq m j).symm
      have hch' : ((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
        exact_mod_cast (mul_comm (j + 1) ((m + 1).choose (j + 1))).trans hch
      have hpow : p ^ (j + 1) = p * p ^ j := by rw [pow_succ']
      rw [Nat.succ_sub_succ, hch', hpow]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow]
    simp

/-- **Maximum-likelihood optimality of `p = w / n`**: for any target failure weight `w ≤ n`
(`n ≥ 1`), the per-pattern probability `p^w (1 - p)^(n - w)` is maximized at `p = w / n`,
with strict inequality whenever `p ≠ w / n`. -/
theorem biased_prob_lt_at_ratio {n w : ℕ} (hn : 0 < n) (hw : w ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hne : p ≠ (w : ℝ) / (n : ℝ)) :
    p ^ w * (1 - p) ^ (n - w) <
      ((w : ℝ) / (n : ℝ)) ^ w * (1 - (w : ℝ) / (n : ℝ)) ^ (n - w) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set q : ℝ := (w : ℝ) / n
  rcases Nat.eq_zero_or_pos w with rfl | hwpos
  · have hq0 : q = 0 := by simp [q]
    have hppos : 0 < p := lt_of_le_of_ne hp0 (by simpa [hq0] using hne.symm)
    have hlt1 : 1 - p < 1 := by linarith
    have hpow : (1 - p) ^ n < 1 ^ n := pow_lt_pow_left₀ hlt1 (sub_nonneg.mpr hp1) hn.ne'
    simpa [q] using hpow
  · rcases eq_or_lt_of_le hw with rfl | hwlt
    · have hq1 : q = 1 := div_self hn0.ne'
      have hplt1 : p < 1 := lt_of_le_of_ne hp1 (by simpa [hq1] using hne)
      have hpow : p ^ w < 1 ^ w := pow_lt_pow_left₀ hplt1 hp0 hwpos.ne'
      simpa [q, hq1] using hpow
    · have hqpos : 0 < q := div_pos (by exact_mod_cast hwpos) hn0
      have hqlt1 : q < 1 := (div_lt_one hn0).mpr (by exact_mod_cast hwlt)
      have h1qpos : 0 < 1 - q := sub_pos.mpr hqlt1
      have hnwpos : 0 < n - w := Nat.sub_pos_of_lt hwlt
      have hrhs_pos : 0 < q ^ w * (1 - q) ^ (n - w) :=
        mul_pos (pow_pos hqpos _) (pow_pos h1qpos _)
      rcases eq_or_lt_of_le hp0 with rfl | hppos
      · simpa [zero_pow hwpos.ne'] using hrhs_pos
      · rcases eq_or_lt_of_le hp1 with rfl | hplt1
        · simpa [sub_self, zero_pow hnwpos.ne'] using hrhs_pos
        · have h1ppos : 0 < 1 - p := sub_pos.mpr hplt1
          have hr1_ne : p / q ≠ 1 := by
            intro h
            exact hne ((div_eq_one_iff_eq hqpos.ne').mp h)
          have hr2_ne : (1 - p) / (1 - q) ≠ 1 := by
            intro h
            have h1 : 1 - p = 1 - q := (div_eq_one_iff_eq h1qpos.ne').mp h
            exact hne (by linarith)
          have hlog1 : Real.log (p / q) < p / q - 1 :=
            Real.log_lt_sub_one_of_pos (div_pos hppos hqpos) hr1_ne
          have hlog2 : Real.log ((1 - p) / (1 - q)) < (1 - p) / (1 - q) - 1 :=
            Real.log_lt_sub_one_of_pos (div_pos h1ppos h1qpos) hr2_ne
          have h1q_eq : 1 - q = ((n - w : ℕ) : ℝ) / n := by
            rw [Nat.cast_sub hw]
            dsimp [q]
            field_simp [hn0.ne']
          have hsum_rhs : (w : ℝ) * (p / q - 1) + ((n - w : ℕ) : ℝ) * ((1 - p) / (1 - q) - 1) =
              0 := by
            rw [h1q_eq]
            dsimp [q]
            rw [Nat.cast_sub hw]
            have hw0 : (w : ℝ) ≠ 0 := by exact_mod_cast hwpos.ne'
            have hnw0 : ((n : ℝ) - w) ≠ 0 := by
              have : (w : ℝ) < n := by exact_mod_cast hwlt
              linarith
            field_simp [hn0.ne', hw0, hnw0]
            ring
          have hcomb : (w : ℝ) * Real.log (p / q) +
              ((n - w : ℕ) : ℝ) * Real.log ((1 - p) / (1 - q)) < 0 := by
            have ha := mul_lt_mul_of_pos_left hlog1 (by exact_mod_cast hwpos : (0 : ℝ) < w)
            have hb := mul_lt_mul_of_pos_left hlog2
              (by exact_mod_cast hnwpos : (0 : ℝ) < (n - w : ℕ))
            linarith
          have hexp : Real.exp ((w : ℝ) * Real.log (p / q) +
              ((n - w : ℕ) : ℝ) * Real.log ((1 - p) / (1 - q))) < 1 := by
            simpa [Real.exp_zero] using Real.exp_lt_exp.mpr hcomb
          have hlhs : Real.exp ((w : ℝ) * Real.log (p / q) +
              ((n - w : ℕ) : ℝ) * Real.log ((1 - p) / (1 - q))) =
              (p / q) ^ w * ((1 - p) / (1 - q)) ^ (n - w) := by
            rw [mul_comm (w : ℝ), mul_comm ((n - w : ℕ) : ℝ), Real.exp_add,
              ← Real.rpow_def_of_pos (div_pos hppos hqpos),
              ← Real.rpow_def_of_pos (div_pos h1ppos h1qpos), Real.rpow_natCast, Real.rpow_natCast]
          have hdiv : (p / q) ^ w * ((1 - p) / (1 - q)) ^ (n - w) * (q ^ w * (1 - q) ^ (n - w)) =
              p ^ w * (1 - p) ^ (n - w) := by
            rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, div_mul_cancel₀ _ hqpos.ne',
              div_mul_cancel₀ _ h1qpos.ne']
          rw [hlhs] at hexp
          have hmul := mul_lt_mul_of_pos_right hexp hrhs_pos
          linarith

/-- **Strict advantage of biased initialization over uniform Hadamard initialization**
(Section 4.2, `main.tex:267`): for any failure count `w ≤ n` with `2 * w ≠ n` (in particular,
for rare link failures `w < n / 2`), choosing `p = w / n` strictly boosts the initial probability
of every weight-`w` failure pattern above `(1 / 2)^n`. -/
theorem biased_prob_gt_uniform {n w : ℕ} (hn : 0 < n) (hw : w ≤ n) (hne : 2 * w ≠ n) :
    (1 / 2 : ℝ) ^ n < ((w : ℝ) / (n : ℝ)) ^ w * (1 - (w : ℝ) / (n : ℝ)) ^ (n - w) := by
  have hpne : (1 / 2 : ℝ) ≠ (w : ℝ) / (n : ℝ) := by
    intro h
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hmul : (n : ℝ) = 2 * (w : ℝ) := by
      have h' := (eq_div_iff hn0).mp h
      linarith
    have hnat : n = 2 * w := by exact_mod_cast hmul
    exact hne hnat.symm
  have hlt := biased_prob_lt_at_ratio hn hw (p := 1 / 2) (by norm_num) (by norm_num) hpne
  have hhalf : (1 / 2 : ℝ) ^ w * (1 - 1 / 2 : ℝ) ^ (n - w) = (1 / 2 : ℝ) ^ n := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_of_le hw]
  rw [← hhalf]
  exact hlt

/-! ### General Brassard–Høyer Amplitude Amplification -/

/-- Phase-flip unitary `S_f` multiplying marked basis states (`f x = true`) by `-1` and leaving
unmarked states unchanged. -/
noncomputable def phaseFlip {n : ℕ} (f : Cslib.BitString n → Bool) :
    Cslib.Quantum.Qubits n ≃ₗᵢ[ℂ] Cslib.Quantum.Qubits n :=
  { toFun := fun ψ => WithLp.toLp 2 fun x => (if f x then -1 else 1) * ψ.ofLp x
    map_add' := fun ψ φ => by
      ext x
      simp [mul_add]
    map_smul' := fun c ψ => by
      ext x
      simp [mul_left_comm]
    invFun := fun ψ => WithLp.toLp 2 fun x => (if f x then -1 else 1) * ψ.ofLp x
    left_inv := fun ψ => by
      ext x
      cases hfx : f x <;> simp [hfx]
    right_inv := fun ψ => by
      ext x
      cases hfx : f x <;> simp [hfx]
    norm_map' := fun ψ => by
      change ‖(WithLp.toLp 2 fun x => (if f x then (-1 : ℂ) else 1) * ψ.ofLp x)‖ = ‖ψ‖
      have hsq : ‖(WithLp.toLp 2 fun x => (if f x then (-1 : ℂ) else 1) * ψ.ofLp x)‖ ^ 2 =
          ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun x _ => ?_
        cases hfx : f x <;> simp [hfx]
      nlinarith [norm_nonneg ψ,
        norm_nonneg (WithLp.toLp 2 fun x => (if f x then (-1 : ℂ) else 1) * ψ.ofLp x)] }

/-- Coordinate action of `phaseFlip f`. -/
@[simp]
theorem phaseFlip_apply {n : ℕ} (f : Cslib.BitString n → Bool) (ψ : Cslib.Quantum.Qubits n)
    (x : Cslib.BitString n) :
    (phaseFlip f ψ).ofLp x = (if f x then -1 else 1) * ψ.ofLp x := by rfl

/-- Reflection `S_{ψ₀} = 2 |ψ₀⟩⟨ψ₀| - I` about an arbitrary initial state `ψ₀`. -/
noncomputable def reflectAbout {n : ℕ} (ψ₀ : Cslib.Quantum.Qubits n) :
    Cslib.Quantum.Qubits n ≃ₗᵢ[ℂ] Cslib.Quantum.Qubits n :=
  (ℂ ∙ ψ₀).reflection

/-- Explicit formula `reflectAbout ψ₀ ψ = (2 * ⟨ψ₀, ψ⟩) • ψ₀ - ψ` when `‖ψ₀‖ = 1`. -/
theorem reflectAbout_eq {n : ℕ} {ψ₀ : Cslib.Quantum.Qubits n} (hψ₀ : ‖ψ₀‖ = 1)
    (ψ : Cslib.Quantum.Qubits n) :
    reflectAbout ψ₀ ψ = (2 * inner ℂ ψ₀ ψ) • ψ₀ - ψ := by
  rw [reflectAbout, Submodule.reflection_apply, Submodule.starProjection_singleton, hψ₀]
  simp only [one_pow, RCLike.ofReal_one, div_one, two_smul]
  rw [two_mul, add_smul]

/-- Single Brassard–Høyer amplitude amplification iterate `Q = S_{ψ₀} ∘ S_f`. -/
noncomputable def ampAmpStep {n : ℕ} (ψ₀ : Cslib.Quantum.Qubits n)
    (f : Cslib.BitString n → Bool) :
    Cslib.Quantum.Qubits n ≃ₗᵢ[ℂ] Cslib.Quantum.Qubits n :=
  (phaseFlip f).trans (reflectAbout ψ₀)

/-- State produced after `t` applications of the amplitude amplification iterate `Q` to `ψ₀`. -/
noncomputable def ampAmpIter {n : ℕ} (ψ₀ : Cslib.Quantum.Qubits n)
    (f : Cslib.BitString n → Bool) (t : ℕ) : Cslib.Quantum.Qubits n :=
  (ampAmpStep ψ₀ f)^[t] ψ₀

/-- At `t = 0`, amplitude amplification is the initial state `ψ₀`. -/
@[simp]
theorem ampAmpIter_zero {n : ℕ} (ψ₀ : Cslib.Quantum.Qubits n) (f : Cslib.BitString n → Bool) :
    ampAmpIter ψ₀ f 0 = ψ₀ := by rfl

/-- One amplitude amplification step applies `reflectAbout ψ₀ ∘ phaseFlip f`. -/
@[simp]
theorem ampAmpIter_succ {n : ℕ} (ψ₀ : Cslib.Quantum.Qubits n) (f : Cslib.BitString n → Bool)
    (t : ℕ) :
    ampAmpIter ψ₀ f (t + 1) = reflectAbout ψ₀ (phaseFlip f (ampAmpIter ψ₀ f t)) := by
  simp [ampAmpIter, ampAmpStep, Function.iterate_succ_apply']

/-- Total probability of measuring a marked basis state (`f x = true`) from quantum state `ψ`. -/
noncomputable def goodProb {n : ℕ} (f : Cslib.BitString n → Bool)
    (ψ : Cslib.Quantum.Qubits n) : ℝ :=
  Cslib.Quantum.measureProb ψ (Finset.univ.filter fun x : Cslib.BitString n => f x = true)

/-- The Brassard–Høyer amplitude amplification angle `θ_a = arcsin(√a)`, where
`a = goodProb f ψ₀`. -/
noncomputable def ampAmpAngle {n : ℕ} (ψ₀ : Cslib.Quantum.Qubits n)
    (f : Cslib.BitString n → Bool) : ℝ :=
  Real.arcsin (Real.sqrt (goodProb f ψ₀))

/-- Orthogonal projection onto the marked subspace `{x | f x = true}`. -/
private noncomputable def goodProj {n : ℕ} (f : Cslib.BitString n → Bool)
    (ψ : Cslib.Quantum.Qubits n) : Cslib.Quantum.Qubits n :=
  WithLp.toLp 2 fun x => if f x then ψ.ofLp x else 0

/-- Orthogonal projection onto the unmarked subspace `{x | f x = false}`. -/
private noncomputable def badProj {n : ℕ} (f : Cslib.BitString n → Bool)
    (ψ : Cslib.Quantum.Qubits n) : Cslib.Quantum.Qubits n :=
  WithLp.toLp 2 fun x => if f x then 0 else ψ.ofLp x

private theorem goodProj_add_badProj {n : ℕ} (f : Cslib.BitString n → Bool)
    (ψ : Cslib.Quantum.Qubits n) : goodProj f ψ + badProj f ψ = ψ := by
  ext x
  cases hfx : f x <;> simp [goodProj, badProj, hfx]

private theorem norm_sq_goodProj {n : ℕ} (f : Cslib.BitString n → Bool)
    (ψ : Cslib.Quantum.Qubits n) : ‖goodProj f ψ‖ ^ 2 = goodProb f ψ := by
  rw [EuclideanSpace.norm_sq_eq, goodProb, Cslib.Quantum.measureProb, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases hfx : f x <;> simp [goodProj, hfx]

private theorem norm_sq_badProj {n : ℕ} (f : Cslib.BitString n → Bool)
    (ψ : Cslib.Quantum.Qubits n) : ‖badProj f ψ‖ ^ 2 = ‖ψ‖ ^ 2 - goodProb f ψ := by
  have hsum : ‖goodProj f ψ‖ ^ 2 + ‖badProj f ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases hfx : f x <;> simp [goodProj, badProj, hfx]
  linarith [norm_sq_goodProj f ψ]

private theorem inner_goodProj_badProj {n : ℕ} (f : Cslib.BitString n → Bool)
    (ψ φ : Cslib.Quantum.Qubits n) : inner ℂ (goodProj f ψ) (badProj f φ) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_eq_zero fun x _ => ?_
  cases hfx : f x <;> simp [goodProj, badProj, hfx]

private theorem inner_badProj_goodProj {n : ℕ} (f : Cslib.BitString n → Bool)
    (ψ φ : Cslib.Quantum.Qubits n) : inner ℂ (badProj f ψ) (goodProj f φ) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_eq_zero fun x _ => ?_
  cases hfx : f x <;> simp [goodProj, badProj, hfx]

private theorem phaseFlip_goodProj {n : ℕ} (f : Cslib.BitString n → Bool)
    (ψ : Cslib.Quantum.Qubits n) : phaseFlip f (goodProj f ψ) = -goodProj f ψ := by
  ext x
  cases hfx : f x <;> simp [goodProj, hfx]

private theorem phaseFlip_badProj {n : ℕ} (f : Cslib.BitString n → Bool)
    (ψ : Cslib.Quantum.Qubits n) : phaseFlip f (badProj f ψ) = badProj f ψ := by
  ext x
  cases hfx : f x <;> simp [badProj, hfx]

/-- `goodProb f ψ` lies in `[0, 1]` for any unit state `ψ`. -/
theorem goodProb_nonneg {n : ℕ} (f : Cslib.BitString n → Bool) (ψ : Cslib.Quantum.Qubits n) :
    0 ≤ goodProb f ψ :=
  Cslib.Quantum.measureProb_nonneg _ _

/-- `goodProb f ψ ≤ 1` for any unit state `ψ`. -/
theorem goodProb_le_one {n : ℕ} (f : Cslib.BitString n → Bool) {ψ : Cslib.Quantum.Qubits n}
    (hψ : ‖ψ‖ = 1) : goodProb f ψ ≤ 1 := by
  have hle := Cslib.Quantum.measureProb_le_measureProb_univ ψ
    (Finset.univ.filter fun x : Cslib.BitString n => f x = true)
  rw [Cslib.Quantum.measureProb_univ, hψ, one_pow] at hle
  exact hle

/-- **Exact Brassard–Høyer Amplitude Amplification formula** (Section 4.2, `main.tex:267`):
for any unit initial state `ψ₀ : Qubits n`, any Boolean oracle `f`, and any iterate count `t : ℕ`,
measuring `ampAmpIter ψ₀ f t` yields a marked input with exact probability
`sin²((2t + 1) * ampAmpAngle ψ₀ f)`. -/
theorem goodProb_ampAmpIter {n : ℕ} {ψ₀ : Cslib.Quantum.Qubits n} (hψ₀ : ‖ψ₀‖ = 1)
    (f : Cslib.BitString n → Bool) (t : ℕ) :
    goodProb f (ampAmpIter ψ₀ f t) = Real.sin ((2 * t + 1) * ampAmpAngle ψ₀ f) ^ 2 := by
  set a := goodProb f ψ₀ with ha_def
  set θ := ampAmpAngle ψ₀ f with hθ_def
  have ha0 : 0 ≤ a := goodProb_nonneg f ψ₀
  have ha1 : a ≤ 1 := goodProb_le_one f hψ₀
  rcases eq_or_lt_of_le ha0 with ha_zero | ha_pos
  · have hθ0 : θ = 0 := by simp [hθ_def, ampAmpAngle, ← ha_def, ← ha_zero]
    have hg0 : goodProj f ψ₀ = 0 := by
      have hsq : ‖goodProj f ψ₀‖ ^ 2 = 0 := by rw [norm_sq_goodProj, ← ha_def, ← ha_zero]
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (goodProj f ψ₀)])
    have hb : badProj f ψ₀ = ψ₀ := by
      have := goodProj_add_badProj f ψ₀
      rwa [hg0, zero_add] at this
    have hfix : ∀ k, ampAmpIter ψ₀ f k = ψ₀ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [ampAmpIter_succ, ih, ← hb, phaseFlip_badProj, hb, reflectAbout_eq hψ₀,
          inner_self_eq_norm_sq_to_K, hψ₀]
        simp [two_smul]
    rw [hfix t, ← ha_def, ← ha_zero, hθ0]
    simp
  · rcases eq_or_lt_of_le ha1 with ha_one | ha_lt1
    · have hθpi : θ = Real.pi / 2 := by simp [hθ_def, ampAmpAngle, ← ha_def, ha_one]
      have hb0 : badProj f ψ₀ = 0 := by
        have hsq : ‖badProj f ψ₀‖ ^ 2 = 0 := by
          rw [norm_sq_badProj, hψ₀, one_pow, ← ha_def, ha_one, sub_self]
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (badProj f ψ₀)])
      have hg : goodProj f ψ₀ = ψ₀ := by
        have := goodProj_add_badProj f ψ₀
        rwa [hb0, add_zero] at this
      have hsign : ∀ k, ampAmpIter ψ₀ f k = ((-1 : ℂ) ^ k) • ψ₀ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [ampAmpIter_succ, ih, map_smul, ← hg, phaseFlip_goodProj, hg, smul_neg, map_neg,
            reflectAbout_eq hψ₀, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ₀]
          simp only [RCLike.ofReal_one, one_pow, mul_one]
          rw [← sub_smul, ← neg_smul]
          congr 1
          ring
      rw [hsign t, ← norm_sq_goodProj, ← hg]
      have hproj_smul : goodProj f (((-1 : ℂ) ^ t) • goodProj f ψ₀) =
          ((-1 : ℂ) ^ t) • goodProj f ψ₀ := by
        ext x
        cases hfx : f x <;> simp [goodProj, hfx]
      rw [hproj_smul, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_sq_goodProj, ← ha_def, ha_one, hθpi]
      have hsin : Real.sin ((2 * (t : ℝ) + 1) * (Real.pi / 2)) ^ 2 = 1 := by
        have harg : (2 * (t : ℝ) + 1) * (Real.pi / 2) = (t : ℝ) * Real.pi + Real.pi / 2 := by
          ring
        rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
        rcases neg_one_pow_eq_or ℝ t with h | h <;> rw [h] <;> norm_num
      exact hsin.symm
    · have h1a_pos : 0 < 1 - a := sub_pos.mpr ha_lt1
      set sa := Real.sqrt a
      set sb := Real.sqrt (1 - a)
      have hsa_pos : 0 < sa := Real.sqrt_pos.mpr ha_pos
      have hsb_pos : 0 < sb := Real.sqrt_pos.mpr h1a_pos
      have hsa_sq : sa ^ 2 = a := Real.sq_sqrt ha0
      have hsb_sq : sb ^ 2 = 1 - a := Real.sq_sqrt h1a_pos.le
      have hsinθ : Real.sin θ = sa :=
        Real.sin_arcsin (by linarith) (Real.sqrt_le_one.mpr ha1)
      have hcosθ : Real.cos θ = sb := by
        rw [hθ_def, ampAmpAngle, Real.cos_arcsin, Real.sq_sqrt ha0]
      set ug : Cslib.Quantum.Qubits n := ((sa⁻¹ : ℝ) : ℂ) • goodProj f ψ₀
      set ub : Cslib.Quantum.Qubits n := ((sb⁻¹ : ℝ) : ℂ) • badProj f ψ₀
      have hug_norm : ‖ug‖ = 1 := by
        have hsq : ‖ug‖ ^ 2 = 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsa_pos.le),
            mul_pow, inv_pow, norm_sq_goodProj, ← ha_def, hsa_sq]
          exact inv_mul_cancel₀ ha_pos.ne'
        nlinarith [norm_nonneg ug]
      have hub_norm : ‖ub‖ = 1 := by
        have hsq : ‖ub‖ ^ 2 = 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsb_pos.le),
            mul_pow, inv_pow, norm_sq_badProj, hψ₀, one_pow, ← ha_def, hsb_sq]
          exact inv_mul_cancel₀ h1a_pos.ne'
        nlinarith [norm_nonneg ub]
      have hinner_gb : inner ℂ ug ub = 0 := by
        dsimp only [ug, ub]
        rw [inner_smul_left, inner_smul_right, inner_goodProj_badProj]
        simp
      have hinner_bg : inner ℂ ub ug = 0 := by
        dsimp only [ug, ub]
        rw [inner_smul_left, inner_smul_right, inner_badProj_goodProj]
        simp
      have hinner_gg : inner ℂ ug ug = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hug_norm]; simp
      have hinner_bb : inner ℂ ub ub = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hub_norm]; simp
      have hψ₀_decomp : ψ₀ = (Real.sin θ : ℂ) • ug + (Real.cos θ : ℂ) • ub := by
        rw [hsinθ, hcosθ]
        dsimp only [ug, ub]
        rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hsa_pos.ne', mul_inv_cancel₀ hsb_pos.ne', Complex.ofReal_one,
          one_smul, one_smul, goodProj_add_badProj]
      have hflip_ug : phaseFlip f ug = -ug := by
        dsimp only [ug]
        rw [map_smul, phaseFlip_goodProj, smul_neg]
      have hflip_ub : phaseFlip f ub = ub := by
        dsimp only [ub]
        rw [map_smul, phaseFlip_badProj]
      have hiter : ∀ k : ℕ, ampAmpIter ψ₀ f k =
          (Real.sin ((2 * (k : ℝ) + 1) * θ) : ℂ) • ug +
          (Real.cos ((2 * (k : ℝ) + 1) * θ) : ℂ) • ub := by
        intro k
        induction k with
        | zero => simpa using hψ₀_decomp
        | succ k ih =>
          rw [ampAmpIter_succ, ih, map_add, LinearIsometryEquiv.map_smul, hflip_ug,
            LinearIsometryEquiv.map_smul, hflip_ub, smul_neg, reflectAbout_eq hψ₀]
          set S := Real.sin ((2 * (k : ℝ) + 1) * θ)
          set C := Real.cos ((2 * (k : ℝ) + 1) * θ)
          have hinner_val : inner ℂ ψ₀ (-((S : ℂ) • ug) + (C : ℂ) • ub) =
              ((Real.cos θ * C - Real.sin θ * S : ℝ) : ℂ) := by
            conv_lhs => rw [hψ₀_decomp]
            rw [inner_add_left, inner_add_right, inner_add_right, inner_neg_right,
              inner_neg_right]
            simp only [inner_smul_left, inner_smul_right, hinner_gg, hinner_bb, hinner_gb,
              hinner_bg, Complex.conj_ofReal, mul_zero, mul_one, add_zero]
            push_cast
            ring
          rw [hinner_val]
          conv_lhs => rw [hψ₀_decomp]
          have harg : (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ = (2 * (k : ℝ) + 1) * θ + 2 * θ := by
            push_cast; ring
          have hcoeff_g_real :
              2 * (Real.cos θ * C - Real.sin θ * S) * Real.sin θ + S =
                Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) := by
            rw [harg, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul']
            dsimp only [S, C]
            linear_combination -Real.sin ((2 * (k : ℝ) + 1) * θ) * Real.sin_sq_add_cos_sq θ
          have hcoeff_b_real :
              2 * (Real.cos θ * C - Real.sin θ * S) * Real.cos θ - C =
                Real.cos ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) := by
            rw [harg, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
            dsimp only [S, C]
            ring
          have hcoeff_g :
              2 * ((Real.cos θ * C - Real.sin θ * S : ℝ) : ℂ) * (Real.sin θ : ℂ) + (S : ℂ) =
                (Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) : ℂ) := by
            exact_mod_cast hcoeff_g_real
          have hcoeff_b :
              2 * ((Real.cos θ * C - Real.sin θ * S : ℝ) : ℂ) * (Real.cos θ : ℂ) - (C : ℂ) =
                (Real.cos ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) : ℂ) := by
            exact_mod_cast hcoeff_b_real
          rw [← hcoeff_g, ← hcoeff_b]
          module
      rw [hiter t, ← norm_sq_goodProj]
      have hproj_comb : goodProj f ((Real.sin ((2 * (t : ℝ) + 1) * θ) : ℂ) • ug +
          (Real.cos ((2 * (t : ℝ) + 1) * θ) : ℂ) • ub) =
          (Real.sin ((2 * (t : ℝ) + 1) * θ) : ℂ) • ug := by
        ext x
        cases hfx : f x <;> simp [goodProj, badProj, ug, ub, hfx]
      rw [hproj_comb, norm_smul, hug_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Optimal Brassard–Høyer Amplitude Amplification bound** (Section 4.2, `main.tex:267`):
for any unit initial state `ψ₀` and oracle `f` with `0 < goodProb f ψ₀`, choosing
`T = ⌊π / (4 * ampAmpAngle ψ₀ f)⌋` iterates yields success probability at least
`1 - goodProb f ψ₀` with `T ≤ π / (4 * √(goodProb f ψ₀))`. -/
theorem ampAmp_optimal_success {n : ℕ} {ψ₀ : Cslib.Quantum.Qubits n} (hψ₀ : ‖ψ₀‖ = 1)
    (f : Cslib.BitString n → Bool) (hpos : 0 < goodProb f ψ₀) :
    1 - goodProb f ψ₀ ≤ goodProb f (ampAmpIter ψ₀ f ⌊Real.pi / (4 * ampAmpAngle ψ₀ f)⌋₊) ∧
      (⌊Real.pi / (4 * ampAmpAngle ψ₀ f)⌋₊ : ℝ) ≤
        Real.pi / (4 * Real.sqrt (goodProb f ψ₀)) := by
  set a := goodProb f ψ₀
  set θ := ampAmpAngle ψ₀ f
  set T := ⌊Real.pi / (4 * θ)⌋₊
  have ha1 : a ≤ 1 := goodProb_le_one f hψ₀
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr hpos
  have hs : Real.sin θ = Real.sqrt a :=
    Real.sin_arcsin (by linarith) (Real.sqrt_le_one.mpr ha1)
  have hθ0 : 0 < θ := Real.arcsin_pos.mpr hsa
  have hθpi : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsinθ : Real.sin θ ≤ θ := Real.sin_le hθ0.le
  have hT1 : (T : ℝ) ≤ Real.pi / (4 * θ) := Nat.floor_le (by positivity)
  have hT2 : Real.pi / (4 * θ) < (T : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨?_, ?_⟩
  · rw [goodProb_ampAmpIter hψ₀ f T]
    set y := (2 * (T : ℝ) + 1) * θ
    have hy1 : y ≤ Real.pi / 2 + θ := by
      have hmul : (T : ℝ) * (4 * θ) ≤ Real.pi := (le_div_iff₀ (by positivity)).mp hT1
      nlinarith
    have hy2 : Real.pi / 2 - θ < y := by
      have hmul : Real.pi < ((T : ℝ) + 1) * (4 * θ) := (div_lt_iff₀ (by positivity)).mp hT2
      nlinarith
    have hcos : Real.cos y ^ 2 ≤ Real.sin θ ^ 2 := by
      rw [← Real.sin_pi_div_two_sub]
      have h1 : Real.sin (Real.pi / 2 - y) ≤ Real.sin θ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθpi (by linarith)
      have h2 : -Real.sin θ ≤ Real.sin (Real.pi / 2 - y) := by
        rw [← Real.sin_neg]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      nlinarith
    rw [hs, Real.sq_sqrt hpos.le] at hcos
    nlinarith [Real.sin_sq_add_cos_sq y]
  · calc
      (T : ℝ) ≤ Real.pi / (4 * θ) := hT1
      _ ≤ Real.pi / (4 * Real.sin θ) := by gcongr; rw [hs]; positivity
      _ = Real.pi / (4 * Real.sqrt a) := by rw [hs]

/-- **Strict speedup of Amplified Grover for low-weight link-failure violations**
(Section 4.2, `main.tex:267`): if an oracle `f` has at least one marked input and every marked
input has Hamming weight `w` with `2 * w ≠ n` (e.g., few link failures `w < n / 2`), then
initializing with `biasedState n (w / n)` strictly increases the initial good probability over
uniform Grover (`biasedState n (1 / 2)`) and strictly reduces the Brassard–Høyer iteration
bound `π / (4 √a)`. -/
theorem amplifiedGrover_speedup_for_fixed_weight {n w : ℕ} (hn : 0 < n) (hw : w ≤ n)
    (hne : 2 * w ≠ n) (f : Cslib.BitString n → Bool)
    (hex : ∃ x : Cslib.BitString n, f x = true)
    (hwt : ∀ x : Cslib.BitString n, f x = true → Cslib.BitString.weight x = w) :
    goodProb f (biasedState n (1 / 2)) < goodProb f (biasedState n ((w : ℝ) / n)) ∧
      Real.pi / (4 * Real.sqrt (goodProb f (biasedState n ((w : ℝ) / n)))) <
        Real.pi / (4 * Real.sqrt (goodProb f (biasedState n (1 / 2)))) := by
  have hp0 : 0 ≤ (w : ℝ) / n := by positivity
  have hp1 : (w : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hw) (Nat.cast_nonneg _)
  have hS_ne : (Finset.univ.filter fun x : Cslib.BitString n => f x = true).Nonempty := by
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, by simp [hx]⟩
  have hgt : goodProb f (biasedState n (1 / 2)) < goodProb f (biasedState n ((w : ℝ) / n)) := by
    rw [goodProb, goodProb, Cslib.Quantum.measureProb, Cslib.Quantum.measureProb]
    refine Finset.sum_lt_sum_of_nonempty hS_ne fun x hx => ?_
    have hfx : f x = true := (Finset.mem_filter.mp hx).2
    rw [norm_sq_biasedState_half, norm_sq_biasedState_apply hp0 hp1, hwt x hfx]
    exact biased_prob_gt_uniform hn hw hne
  have hunif_pos : 0 < goodProb f (biasedState n (1 / 2)) := by
    rw [goodProb, Cslib.Quantum.measureProb]
    obtain ⟨x, hx⟩ := hS_ne
    have hterm : 0 < ‖(biasedState n (1 / 2)).ofLp x‖ ^ 2 := by
      rw [norm_sq_biasedState_half]; positivity
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun y : Cslib.BitString n => ‖(biasedState n (1 / 2)).ofLp y‖ ^ 2)
        (fun _ _ => sq_nonneg _) hx)
  refine ⟨hgt, ?_⟩
  have hsq_lt : Real.sqrt (goodProb f (biasedState n (1 / 2))) <
      Real.sqrt (goodProb f (biasedState n ((w : ℝ) / n))) :=
    Real.sqrt_lt_sqrt hunif_pos.le hgt
  exact div_lt_div_of_pos_left Real.pi_pos
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr hunif_pos))
    (mul_lt_mul_of_pos_left hsq_lt (by norm_num))

end Papers.arxiv_2410_17184
