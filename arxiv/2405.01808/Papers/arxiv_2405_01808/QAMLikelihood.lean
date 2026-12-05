module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danilo Gligoroski, Sahana Sridhar, Katina
   Kralevska, "GRAND Massive Parallel Decoding Framework for Low Latency in Beyond 5G",
   arXiv:2405.01808 (v1), https://arxiv.org/abs/2405.01808. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log

/-!
# Square $M$-QAM Constellation, Likelihood Function, and Near Neighbour Errors

This module formalizes Section II (square $M$-QAM constellations, baseband quadrature signals,
minimum Euclidean distance scaling, and binary reflected Gray labeling) and Section III
(the Voronoi cell corner likelihood function $\mathcal{L}(r, s)$, horizontal/vertical/diagonal
Near Neighbour Errors, and the $\mathcal{O}(4^{N/\log_2 M})$ symbol error pattern space bound)
from `arXiv:2405.01808v1` under standard Lean axioms.

## Main declarations

- `pamAxis`, `qamConstellation`, `qamMinDistScale`, `scaledQamPoint`, `qamBasebandSignal`:
  integer and scaled square $M$-QAM constellations ($M = 2^{2m}$) and baseband signals.
- `grayEncodeNat`, `grayDecodeNat`, `pamGrayEncode`, `pamGrayDecode`, `qamGrayLabel`:
  binary reflected Gray coding on $m$-bit PAM axes and $2m$-bit square $M$-QAM constellations.
- `qamHorizDist`, `qamVertDist`, `qamLikelihood`, `signReal`:
  the likelihood function $\mathcal{L}(r, s) = \sqrt{d_1^2 + d_2^2}$ and its Voronoi cell corner
  distance identity.
- `signInt`, `nneHorizontal`, `nneVertical`, `nneDiagonal`, `symbolCandidateSet`,
  `sequenceCandidateSet`, `symbol_error_pattern_space_card_le`:
  the at-most-four candidate symbols per received symbol and the $4^{\lceil N/(2m)\rceil}$
  bound on the symbol error pattern space.
-/

@[expose] public section

namespace Papers.arxiv_2405_01808

/-! ### Square $M$-QAM Constellation and Baseband Signal -/

/-- Integer PAM coordinate axis `{- (2^m - 1), ..., -1, 1, ..., 2^m - 1}` of size `2^m`. -/
def pamAxis (m : ℕ) : Finset ℤ :=
  Finset.image (fun k : ℕ ↦ (2 * (k : ℤ) + 1 - 2 ^ m)) (Finset.range (2 ^ m))

theorem pamAxis_def (m : ℕ) :
    pamAxis m = Finset.image (fun k : ℕ ↦ (2 * (k : ℤ) + 1 - 2 ^ m)) (Finset.range (2 ^ m)) :=
  rfl

@[simp]
theorem mem_pamAxis_iff (m : ℕ) (x : ℤ) :
    x ∈ pamAxis m ↔ ∃ k : ℕ, k < 2 ^ m ∧ 2 * (k : ℤ) + 1 - 2 ^ m = x := by
  simp [pamAxis_def]

/-- Integer square `M`-QAM constellation (`M = 2^(2m)`) as the product of two PAM axes. -/
def qamConstellation (m : ℕ) : Finset (ℤ × ℤ) :=
  pamAxis m ×ˢ pamAxis m

theorem qamConstellation_def (m : ℕ) :
    qamConstellation m = pamAxis m ×ˢ pamAxis m :=
  rfl

@[simp]
theorem mem_qamConstellation_iff (m : ℕ) (s : ℤ × ℤ) :
    s ∈ qamConstellation m ↔ s.1 ∈ pamAxis m ∧ s.2 ∈ pamAxis m := by
  simp [qamConstellation_def]

/-- Cardinality of the `m`-bit integer PAM axis is `2 ^ m`. -/
theorem card_pamAxis (m : ℕ) : (pamAxis m).card = 2 ^ m := by
  rw [pamAxis_def, Finset.card_image_of_injective, Finset.card_range]
  intro a b h
  have h1 : 2 * (a : ℤ) + 1 = 2 * (b : ℤ) + 1 := sub_left_inj.mp h
  omega

/-- Cardinality of the integer square `M`-QAM constellation is `M = 2 ^ (2 * m)`. -/
theorem card_qamConstellation (m : ℕ) : (qamConstellation m).card = 2 ^ (2 * m) := by
  rw [qamConstellation_def, Finset.card_product, card_pamAxis, ← pow_add, two_mul]

/-- Every element of `pamAxis m` (`1 ≤ m`) is an odd integer. -/
theorem odd_of_mem_pamAxis {m : ℕ} (hm : 1 ≤ m) {x : ℤ} (hx : x ∈ pamAxis m) : Odd x := by
  obtain ⟨k, _, rfl⟩ := (mem_pamAxis_iff m x).mp hx
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  refine ⟨(k : ℤ) - (2 ^ m' : ℤ), ?_⟩
  push_cast [pow_succ']
  ring

/-- Every element of `pamAxis m` has absolute value at most `2 ^ m - 1`. -/
theorem abs_le_of_mem_pamAxis {m : ℕ} {x : ℤ} (hx : x ∈ pamAxis m) :
    |x| ≤ (2 ^ m : ℤ) - 1 := by
  obtain ⟨k, hk, rfl⟩ := (mem_pamAxis_iff m x).mp hx
  have hk' : (k : ℤ) < (2 : ℤ) ^ m := by exact_mod_cast hk
  have hb : (1 : ℤ) ≤ (2 : ℤ) ^ m := one_le_pow₀ (by decide)
  rw [abs_le]
  constructor
  · have h1 : -((2 : ℤ) ^ m - 1) ≤ 2 * (k : ℤ) + 1 - (2 : ℤ) ^ m := by omega
    exact_mod_cast h1
  · have h2 : 2 * (k : ℤ) + 1 - (2 : ℤ) ^ m ≤ (2 : ℤ) ^ m - 1 := by omega
    exact_mod_cast h2

/-- The difference between any two elements of `pamAxis m` is even. -/
theorem even_sub_of_mem_pamAxis {m : ℕ} {x y : ℤ}
    (hx : x ∈ pamAxis m) (hy : y ∈ pamAxis m) : Even (x - y) := by
  obtain ⟨kx, _, rfl⟩ := (mem_pamAxis_iff m x).mp hx
  obtain ⟨ky, _, rfl⟩ := (mem_pamAxis_iff m y).mp hy
  refine ⟨(kx : ℤ) - (ky : ℤ), ?_⟩
  ring

/-- Distinct elements of `pamAxis m` have squared difference at least `4`. -/
theorem four_le_sq_sub_of_mem_pamAxis {m : ℕ} {x y : ℤ}
    (hx : x ∈ pamAxis m) (hy : y ∈ pamAxis m) (hne : x ≠ y) :
    4 ≤ (x - y) ^ 2 := by
  obtain ⟨d, hd⟩ := even_sub_of_mem_pamAxis hx hy
  have hd0 : d ≠ 0 := by
    intro h0
    apply hne
    omega
  have hd_sq : 1 ≤ d ^ 2 := by
    rcases lt_trichotomy d 0 with hneg | rfl | hpos
    · nlinarith
    · exact absurd rfl hd0
    · nlinarith
  have hxy : x - y = 2 * d := by omega
  rw [hxy]
  nlinarith

/-- Distinct points in `qamConstellation m` have squared Euclidean distance at least `4`. -/
theorem four_le_sq_dist_qamConstellation {m : ℕ} {s₁ s₂ : ℤ × ℤ}
    (hs₁ : s₁ ∈ qamConstellation m) (hs₂ : s₂ ∈ qamConstellation m) (hne : s₁ ≠ s₂) :
    4 ≤ (s₁.1 - s₂.1) ^ 2 + (s₁.2 - s₂.2) ^ 2 := by
  rw [mem_qamConstellation_iff] at hs₁ hs₂
  by_cases h1 : s₁.1 = s₂.1
  · have h2 : s₁.2 ≠ s₂.2 := fun h2 ↦ hne (Prod.ext h1 h2)
    have hsq2 := four_le_sq_sub_of_mem_pamAxis hs₁.2 hs₂.2 h2
    nlinarith [sq_nonneg (s₁.1 - s₂.1)]
  · have hsq1 := four_le_sq_sub_of_mem_pamAxis hs₁.1 hs₂.1 h1
    nlinarith [sq_nonneg (s₁.2 - s₂.2)]

/-- Half-minimum Euclidean distance scaling factor `d = sqrt(3 * m * Eb / (M - 1))`. -/
noncomputable def qamMinDistScale (m : ℕ) (Eb : ℝ) : ℝ :=
  Real.sqrt (3 * (m : ℝ) * Eb / ((2 ^ (2 * m) : ℝ) - 1))

theorem qamMinDistScale_def (m : ℕ) (Eb : ℝ) :
    qamMinDistScale m Eb = Real.sqrt (3 * (m : ℝ) * Eb / ((2 ^ (2 * m) : ℝ) - 1)) :=
  rfl

theorem qamMinDistScale_nonneg (m : ℕ) (Eb : ℝ) : 0 ≤ qamMinDistScale m Eb :=
  Real.sqrt_nonneg _

theorem qamMinDistScale_sq {m : ℕ} {Eb : ℝ} (hEb : 0 ≤ Eb) :
    qamMinDistScale m Eb ^ 2 = 3 * (m : ℝ) * Eb / ((2 ^ (2 * m) : ℝ) - 1) := by
  rw [qamMinDistScale_def, Real.sq_sqrt]
  apply div_nonneg
  · positivity
  · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := one_le_pow₀ (by norm_num)
    linarith

/-- Scaled constellation point `(d * A_{ic}, d * A_{is}) ∈ ℝ × ℝ`. -/
noncomputable def scaledQamPoint (m : ℕ) (Eb : ℝ) (s : ℤ × ℤ) : ℝ × ℝ :=
  (qamMinDistScale m Eb * (s.1 : ℝ), qamMinDistScale m Eb * (s.2 : ℝ))

theorem scaledQamPoint_def (m : ℕ) (Eb : ℝ) (s : ℤ × ℤ) :
    scaledQamPoint m Eb s =
      (qamMinDistScale m Eb * (s.1 : ℝ), qamMinDistScale m Eb * (s.2 : ℝ)) :=
  rfl

@[simp]
theorem scaledQamPoint_apply (m : ℕ) (Eb : ℝ) (s : ℤ × ℤ) :
    scaledQamPoint m Eb s =
      (qamMinDistScale m Eb * (s.1 : ℝ), qamMinDistScale m Eb * (s.2 : ℝ)) :=
  rfl

/-- Baseband quadrature `M`-QAM signal `s_i(t) = A_{ic} cos(2π f_c t) - A_{is} sin(2π f_c t)`. -/
noncomputable def qamBasebandSignal (fc : ℝ) (s : ℝ × ℝ) (t : ℝ) : ℝ :=
  s.1 * Real.cos (2 * Real.pi * fc * t) - s.2 * Real.sin (2 * Real.pi * fc * t)

theorem qamBasebandSignal_def (fc : ℝ) (s : ℝ × ℝ) (t : ℝ) :
    qamBasebandSignal fc s t =
      s.1 * Real.cos (2 * Real.pi * fc * t) - s.2 * Real.sin (2 * Real.pi * fc * t) :=
  rfl

@[simp]
theorem qamBasebandSignal_apply (fc : ℝ) (s : ℝ × ℝ) (t : ℝ) :
    qamBasebandSignal fc s t =
      s.1 * Real.cos (2 * Real.pi * fc * t) - s.2 * Real.sin (2 * Real.pi * fc * t) :=
  rfl

/-- Distinct scaled constellation points have squared Euclidean distance at least `(2d)^2`. -/
theorem sq_dist_scaledQamPoint_ge {m : ℕ} {Eb : ℝ} {s₁ s₂ : ℤ × ℤ}
    (hs₁ : s₁ ∈ qamConstellation m) (hs₂ : s₂ ∈ qamConstellation m) (hne : s₁ ≠ s₂) :
    (2 * qamMinDistScale m Eb) ^ 2 ≤
      ((scaledQamPoint m Eb s₁).1 - (scaledQamPoint m Eb s₂).1) ^ 2 +
        ((scaledQamPoint m Eb s₁).2 - (scaledQamPoint m Eb s₂).2) ^ 2 := by
  have hint : (4 : ℝ) ≤ (((s₁.1 - s₂.1) ^ 2 + (s₁.2 - s₂.2) ^ 2 : ℤ) : ℝ) := by
    exact_mod_cast four_le_sq_dist_qamConstellation hs₁ hs₂ hne
  push_cast at hint
  have hfactor :
      ((scaledQamPoint m Eb s₁).1 - (scaledQamPoint m Eb s₂).1) ^ 2 +
          ((scaledQamPoint m Eb s₁).2 - (scaledQamPoint m Eb s₂).2) ^ 2 =
        qamMinDistScale m Eb ^ 2 *
          (((s₁.1 : ℝ) - (s₂.1 : ℝ)) ^ 2 + ((s₁.2 : ℝ) - (s₂.2 : ℝ)) ^ 2) := by
    simp only [scaledQamPoint_apply]
    ring
  rw [hfactor]
  nlinarith [sq_nonneg (qamMinDistScale m Eb)]

/-- Distinct scaled constellation points have Euclidean distance at least `2d`. -/
theorem dist_scaledQamPoint_ge {m : ℕ} {Eb : ℝ} {s₁ s₂ : ℤ × ℤ}
    (hs₁ : s₁ ∈ qamConstellation m) (hs₂ : s₂ ∈ qamConstellation m) (hne : s₁ ≠ s₂) :
    2 * qamMinDistScale m Eb ≤
      Real.sqrt (((scaledQamPoint m Eb s₁).1 - (scaledQamPoint m Eb s₂).1) ^ 2 +
        ((scaledQamPoint m Eb s₁).2 - (scaledQamPoint m Eb s₂).2) ^ 2) := by
  have h2d : 0 ≤ 2 * qamMinDistScale m Eb := by
    linarith [qamMinDistScale_nonneg m Eb]
  rw [← Real.sqrt_sq h2d]
  exact Real.sqrt_le_sqrt (sq_dist_scaledQamPoint_ge hs₁ hs₂ hne)

private theorem three_mul_sum_pamAxis_sq (m : ℕ) :
    3 * ∑ x ∈ pamAxis m, (x : ℝ) ^ 2 = (2 ^ m : ℝ) * ((2 ^ (2 * m) : ℝ) - 1) := by
  have hsum : ∀ n : ℕ,
      3 * ∑ k ∈ Finset.range (2 ^ n), ((2 * (k : ℝ) + 1 - (2 ^ n : ℝ)) ^ 2) =
        (2 ^ n : ℝ) * ((2 ^ (2 * n) : ℝ) - 1) := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      conv_lhs => rw [hpow, Finset.sum_range_add]
      have hpair :
          ∑ j ∈ Finset.range (2 ^ n),
              ((2 * (j : ℝ) + 1 - (2 ^ (n + 1) : ℝ)) ^ 2 +
                (2 * ((2 ^ n + j : ℕ) : ℝ) + 1 - (2 ^ (n + 1) : ℝ)) ^ 2) =
            ∑ j ∈ Finset.range (2 ^ n),
              (2 * (2 * (j : ℝ) + 1 - (2 ^ n : ℝ)) ^ 2 + 2 * ((2 ^ n : ℝ) ^ 2)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast [pow_succ']
        ring
      rw [← Finset.sum_add_distrib, hpair, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hpow2 : ((2 : ℝ) ^ (2 * (n + 1))) = 4 * ((2 : ℝ) ^ (2 * n)) := by
        rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
        ring
      have hpow_succ : ((2 : ℝ) ^ (n + 1)) = 2 * ((2 : ℝ) ^ n) := by
        rw [pow_succ']
      have hsq : ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ (2 * n) := by
        rw [← pow_mul, mul_comm]
      push_cast [hpow2, hpow_succ]
      calc
        3 * (2 * ∑ i ∈ Finset.range (2 ^ n), (2 * (i : ℝ) + 1 - (2 ^ n : ℝ)) ^ 2 +
            (2 ^ n : ℝ) * (2 * ((2 ^ n : ℝ) ^ 2)))
          = 2 * (3 * ∑ i ∈ Finset.range (2 ^ n), (2 * (i : ℝ) + 1 - (2 ^ n : ℝ)) ^ 2) +
              6 * (2 ^ n : ℝ) * ((2 ^ n : ℝ) ^ 2) := by ring
        _ = 2 * ((2 ^ n : ℝ) * ((2 ^ (2 * n) : ℝ) - 1)) +
              6 * (2 ^ n : ℝ) * (2 ^ (2 * n) : ℝ) := by rw [ih, hsq]
        _ = (2 * (2 ^ n : ℝ)) * (4 * (2 ^ (2 * n) : ℝ) - 1) := by ring
  rw [pamAxis_def, Finset.sum_image]
  · simpa using hsum m
  · intro a _ b _ h
    have h1 : 2 * (a : ℤ) + 1 = 2 * (b : ℤ) + 1 := sub_left_inj.mp h
    omega

/-- Average symbol energy identity: total energy over `M = 2^(2m)` symbols is `M * (2m E_b)`. -/
theorem sum_energy_qamConstellation {m : ℕ} (hm : 1 ≤ m) {Eb : ℝ} (hEb : 0 ≤ Eb) :
    ∑ s ∈ qamConstellation m,
        ((scaledQamPoint m Eb s).1 ^ 2 + (scaledQamPoint m Eb s).2 ^ 2) =
      (2 ^ (2 * m) : ℝ) * (2 * (m : ℝ) * Eb) := by
  have hprod :
      ∑ s ∈ qamConstellation m, ((s.1 : ℝ) ^ 2 + (s.2 : ℝ) ^ 2) =
        2 * (2 ^ m : ℝ) * ∑ x ∈ pamAxis m, (x : ℝ) ^ 2 := by
    rw [qamConstellation_def, Finset.sum_product]
    simp only [Finset.sum_add_distrib, Finset.sum_const, card_pamAxis, nsmul_eq_mul,
      ← Finset.mul_sum]
    push_cast
    ring
  have hscaled :
      ∑ s ∈ qamConstellation m,
          ((scaledQamPoint m Eb s).1 ^ 2 + (scaledQamPoint m Eb s).2 ^ 2) =
        qamMinDistScale m Eb ^ 2 *
          ∑ s ∈ qamConstellation m, ((s.1 : ℝ) ^ 2 + (s.2 : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [scaledQamPoint_apply]
    ring
  have hM_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * m) := by
    have h2 : 2 ≤ 2 * m := by omega
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * m) := pow_le_pow_right₀ (by norm_num) h2
    linarith
  have hdenom : (2 ^ (2 * m) : ℝ) - 1 ≠ 0 := by linarith
  have h2m : (2 ^ m : ℝ) * (2 ^ m : ℝ) = (2 ^ (2 * m) : ℝ) := by
    rw [← pow_add, two_mul]
  rw [hscaled, qamMinDistScale_sq hEb, hprod]
  have hpam := three_mul_sum_pamAxis_sq m
  calc
    3 * (m : ℝ) * Eb / ((2 ^ (2 * m) : ℝ) - 1) *
        (2 * (2 ^ m : ℝ) * ∑ x ∈ pamAxis m, (x : ℝ) ^ 2)
      = 2 * (m : ℝ) * Eb / ((2 ^ (2 * m) : ℝ) - 1) *
          ((2 ^ m : ℝ) * (3 * ∑ x ∈ pamAxis m, (x : ℝ) ^ 2)) := by ring
    _ = 2 * (m : ℝ) * Eb / ((2 ^ (2 * m) : ℝ) - 1) *
          ((2 ^ m : ℝ) * ((2 ^ m : ℝ) * ((2 ^ (2 * m) : ℝ) - 1))) := by rw [hpam]
    _ = 2 * (m : ℝ) * Eb / ((2 ^ (2 * m) : ℝ) - 1) *
          (((2 ^ m : ℝ) * (2 ^ m : ℝ)) * ((2 ^ (2 * m) : ℝ) - 1)) := by ring
    _ = 2 * (m : ℝ) * Eb / ((2 ^ (2 * m) : ℝ) - 1) *
          ((2 ^ (2 * m) : ℝ) * ((2 ^ (2 * m) : ℝ) - 1)) := by rw [h2m]
    _ = (2 ^ (2 * m) : ℝ) * (2 * (m : ℝ) * Eb) := by
        field_simp [hdenom]

/-! ### Binary Reflected Gray Code and 16-QAM Labeling (`fig:16-QAM-Constellation`) -/

/-- Binary reflected Gray code on natural numbers: `k ↦ k xor (k >>> 1)`. -/
def grayEncodeNat (k : ℕ) : ℕ :=
  k ^^^ (k >>> 1)

theorem grayEncodeNat_def (k : ℕ) : grayEncodeNat k = k ^^^ (k >>> 1) :=
  rfl

/-- Inverse binary reflected Gray code on `m`-bit integers. -/
def grayDecodeNat : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, g => g ^^^ grayDecodeNat m (g >>> 1)

theorem grayDecodeNat_zero (g : ℕ) : grayDecodeNat 0 g = 0 :=
  rfl

theorem grayDecodeNat_succ (m g : ℕ) :
    grayDecodeNat (m + 1) g = g ^^^ grayDecodeNat m (g >>> 1) :=
  rfl

private theorem xor_shiftRight_one (a b : ℕ) : (a ^^^ b) >>> 1 = (a >>> 1) ^^^ (b >>> 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_xor, Nat.testBit_shiftRight]

private theorem xor_cancel_self_right (a b : ℕ) : (a ^^^ b) ^^^ b = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_xor]

/-- `grayDecodeNat m` inverts `grayEncodeNat` on `0 ≤ k < 2 ^ m`. -/
theorem grayDecodeNat_grayEncodeNat : ∀ (m k : ℕ), k < 2 ^ m →
    grayDecodeNat m (grayEncodeNat k) = k
  | 0, k, hk => by
    simp at hk
    simp [hk, grayDecodeNat_zero]
  | m + 1, k, hk => by
    have hk' : k >>> 1 < 2 ^ m := by
      rw [Nat.shiftRight_eq_div_pow, pow_one]
      rw [pow_succ'] at hk
      omega
    have ih := grayDecodeNat_grayEncodeNat m (k >>> 1) hk'
    rw [grayEncodeNat_def] at ih
    rw [grayDecodeNat_succ, grayEncodeNat_def, xor_shiftRight_one, ih, xor_cancel_self_right]

/-- `grayEncodeNat` inverts `grayDecodeNat m` on `0 ≤ g < 2 ^ m`. -/
theorem grayEncodeNat_grayDecodeNat : ∀ (m g : ℕ), g < 2 ^ m →
    grayEncodeNat (grayDecodeNat m g) = g
  | 0, g, hg => by
    simp at hg
    simp [hg, grayDecodeNat_zero, grayEncodeNat_def]
  | m + 1, g, hg => by
    have hg' : g >>> 1 < 2 ^ m := by
      rw [Nat.shiftRight_eq_div_pow, pow_one]
      rw [pow_succ'] at hg
      omega
    have ih := grayEncodeNat_grayDecodeNat m (g >>> 1) hg'
    rw [grayEncodeNat_def] at ih
    rw [grayEncodeNat_def, grayDecodeNat_succ, xor_shiftRight_one]
    calc
      (g ^^^ grayDecodeNat m (g >>> 1)) ^^^
          ((g >>> 1) ^^^ (grayDecodeNat m (g >>> 1) >>> 1))
        = (g ^^^ (g >>> 1)) ^^^
            (grayDecodeNat m (g >>> 1) ^^^ (grayDecodeNat m (g >>> 1) >>> 1)) := by
            ac_rfl
      _ = (g ^^^ (g >>> 1)) ^^^ (g >>> 1) := by rw [ih]
      _ = g := xor_cancel_self_right g (g >>> 1)

/-- `m`-bit MSB-first Gray code word for PAM index `k`. -/
def pamGrayEncode (m k : ℕ) (i : Fin m) : Bool :=
  (grayEncodeNat k).testBit (m - 1 - i.val)

theorem pamGrayEncode_def (m k : ℕ) (i : Fin m) :
    pamGrayEncode m k i = (grayEncodeNat k).testBit (m - 1 - i.val) :=
  rfl

/-- Decode an `m`-bit MSB-first Gray code word back to its PAM index. -/
def pamGrayDecode (m : ℕ) (bits : Fin m → Bool) : ℕ :=
  grayDecodeNat m (∑ i : Fin m, if bits i then 2 ^ (m - 1 - i.val) else 0)

theorem pamGrayDecode_def (m : ℕ) (bits : Fin m → Bool) :
    pamGrayDecode m bits =
      grayDecodeNat m (∑ i : Fin m, if bits i then 2 ^ (m - 1 - i.val) else 0) :=
  rfl

/-- `2m`-bit Gray labeling of `M`-QAM constellation indices `(kx, ky)`, matching Figure 1. -/
def qamGrayLabel (m kx ky : ℕ) (i : Fin (2 * m)) : Bool :=
  if h : i.val < m then
    pamGrayEncode m kx ⟨i.val, h⟩
  else
    pamGrayEncode m (2 ^ m - 1 - ky) ⟨i.val - m, by omega⟩

theorem qamGrayLabel_def (m kx ky : ℕ) (i : Fin (2 * m)) :
    qamGrayLabel m kx ky i =
      if h : i.val < m then
        pamGrayEncode m kx ⟨i.val, h⟩
      else
        pamGrayEncode m (2 ^ m - 1 - ky) ⟨i.val - m, by omega⟩ :=
  rfl

/-- Constellation point associated to PAM indices `(kx, ky)`. -/
def qamGrayPoint (m kx ky : ℕ) : ℤ × ℤ :=
  (2 * (kx : ℤ) + 1 - 2 ^ m, 2 * (ky : ℤ) + 1 - 2 ^ m)

theorem qamGrayPoint_def (m kx ky : ℕ) :
    qamGrayPoint m kx ky = (2 * (kx : ℤ) + 1 - 2 ^ m, 2 * (ky : ℤ) + 1 - 2 ^ m) :=
  rfl

/-- Verification of the 16-QAM (`m = 2`) Gray labeling from `fig:16-QAM-Constellation`. -/
theorem qamGrayLabel_16qam_fig1 :
  (qamGrayPoint 2 0 3 = (-3, 3) ∧ List.ofFn (qamGrayLabel 2 0 3) = [false, false, false, false]) ∧
  (qamGrayPoint 2 1 3 = (-1, 3) ∧ List.ofFn (qamGrayLabel 2 1 3) = [false, true, false, false]) ∧
  (qamGrayPoint 2 2 3 = (1, 3) ∧ List.ofFn (qamGrayLabel 2 2 3) = [true, true, false, false]) ∧
  (qamGrayPoint 2 3 3 = (3, 3) ∧ List.ofFn (qamGrayLabel 2 3 3) = [true, false, false, false]) ∧
  (qamGrayPoint 2 0 2 = (-3, 1) ∧ List.ofFn (qamGrayLabel 2 0 2) = [false, false, false, true]) ∧
  (qamGrayPoint 2 1 2 = (-1, 1) ∧ List.ofFn (qamGrayLabel 2 1 2) = [false, true, false, true]) ∧
  (qamGrayPoint 2 2 2 = (1, 1) ∧ List.ofFn (qamGrayLabel 2 2 2) = [true, true, false, true]) ∧
  (qamGrayPoint 2 3 2 = (3, 1) ∧ List.ofFn (qamGrayLabel 2 3 2) = [true, false, false, true]) ∧
  (qamGrayPoint 2 0 1 = (-3, -1) ∧ List.ofFn (qamGrayLabel 2 0 1) = [false, false, true, true]) ∧
  (qamGrayPoint 2 1 1 = (-1, -1) ∧ List.ofFn (qamGrayLabel 2 1 1) = [false, true, true, true]) ∧
  (qamGrayPoint 2 2 1 = (1, -1) ∧ List.ofFn (qamGrayLabel 2 2 1) = [true, true, true, true]) ∧
  (qamGrayPoint 2 3 1 = (3, -1) ∧ List.ofFn (qamGrayLabel 2 3 1) = [true, false, true, true]) ∧
  (qamGrayPoint 2 0 0 = (-3, -3) ∧ List.ofFn (qamGrayLabel 2 0 0) = [false, false, true, false]) ∧
  (qamGrayPoint 2 1 0 = (-1, -3) ∧ List.ofFn (qamGrayLabel 2 1 0) = [false, true, true, false]) ∧
  (qamGrayPoint 2 2 0 = (1, -3) ∧ List.ofFn (qamGrayLabel 2 2 0) = [true, true, true, false]) ∧
  (qamGrayPoint 2 3 0 = (3, -3) ∧ List.ofFn (qamGrayLabel 2 3 0) = [true, false, true, false]) :=
  by decide

/-! ### Likelihood Function $\mathcal{L}(r, s)$ (`def:LikelihoodFunctionAndNNEs`) -/

/-- Real-valued sign function `1` if `x > 0`, `-1` if `x < 0`, and `0` if `x = 0`. -/
noncomputable def signReal (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

theorem signReal_def (x : ℝ) :
    signReal x = if 0 < x then 1 else if x < 0 then -1 else 0 :=
  rfl

@[simp]
theorem signReal_apply (x : ℝ) :
    signReal x = if 0 < x then 1 else if x < 0 then -1 else 0 :=
  rfl

/-- Horizontal Voronoi boundary distance `d_1 = 1 - |A_{ic} - a|`. -/
noncomputable def qamHorizDist (r : ℝ × ℝ) (s : ℤ × ℤ) : ℝ :=
  1 - |(s.1 : ℝ) - r.1|

theorem qamHorizDist_def (r : ℝ × ℝ) (s : ℤ × ℤ) :
    qamHorizDist r s = 1 - |(s.1 : ℝ) - r.1| :=
  rfl

@[simp]
theorem qamHorizDist_apply (r : ℝ × ℝ) (s : ℤ × ℤ) :
    qamHorizDist r s = 1 - |(s.1 : ℝ) - r.1| :=
  rfl

/-- Vertical Voronoi boundary distance `d_2 = 1 - |A_{is} - b|`. -/
noncomputable def qamVertDist (r : ℝ × ℝ) (s : ℤ × ℤ) : ℝ :=
  1 - |(s.2 : ℝ) - r.2|

theorem qamVertDist_def (r : ℝ × ℝ) (s : ℤ × ℤ) :
    qamVertDist r s = 1 - |(s.2 : ℝ) - r.2| :=
  rfl

@[simp]
theorem qamVertDist_apply (r : ℝ × ℝ) (s : ℤ × ℤ) :
    qamVertDist r s = 1 - |(s.2 : ℝ) - r.2| :=
  rfl

/-- Likelihood function `L(r, s) = sqrt(d_1^2 + d_2^2)` (`def:LikelihoodFunctionAndNNEs`). -/
noncomputable def qamLikelihood (r : ℝ × ℝ) (s : ℤ × ℤ) : ℝ :=
  Real.sqrt (qamHorizDist r s ^ 2 + qamVertDist r s ^ 2)

theorem qamLikelihood_def (r : ℝ × ℝ) (s : ℤ × ℤ) :
    qamLikelihood r s = Real.sqrt (qamHorizDist r s ^ 2 + qamVertDist r s ^ 2) :=
  rfl

@[simp]
theorem qamLikelihood_apply (r : ℝ × ℝ) (s : ℤ × ℤ) :
    qamLikelihood r s = Real.sqrt (qamHorizDist r s ^ 2 + qamVertDist r s ^ 2) :=
  rfl

theorem qamHorizDist_of_pos {r : ℝ × ℝ} {s : ℤ × ℤ} (h : 0 < (s.1 : ℝ) - r.1) :
    qamHorizDist r s = 1 - ((s.1 : ℝ) - r.1) := by
  rw [qamHorizDist_apply, abs_of_pos h]

theorem qamHorizDist_of_neg {r : ℝ × ℝ} {s : ℤ × ℤ} (h : (s.1 : ℝ) - r.1 < 0) :
    qamHorizDist r s = 1 + ((s.1 : ℝ) - r.1) := by
  rw [qamHorizDist_apply, abs_of_neg h]
  ring

theorem qamVertDist_of_pos {r : ℝ × ℝ} {s : ℤ × ℤ} (h : 0 < (s.2 : ℝ) - r.2) :
    qamVertDist r s = 1 - ((s.2 : ℝ) - r.2) := by
  rw [qamVertDist_apply, abs_of_pos h]

theorem qamVertDist_of_neg {r : ℝ × ℝ} {s : ℤ × ℤ} (h : (s.2 : ℝ) - r.2 < 0) :
    qamVertDist r s = 1 + ((s.2 : ℝ) - r.2) := by
  rw [qamVertDist_apply, abs_of_neg h]
  ring

theorem qamLikelihood_nonneg (r : ℝ × ℝ) (s : ℤ × ℤ) : 0 ≤ qamLikelihood r s :=
  Real.sqrt_nonneg _

/-- Inside the Voronoi cell `|r.1 - s.1| ≤ 1`, `|r.2 - s.2| ≤ 1`, we have `ℒ(r, s) ≤ √2`. -/
theorem qamLikelihood_le_sqrt_two {r : ℝ × ℝ} {s : ℤ × ℤ}
    (hx : |r.1 - (s.1 : ℝ)| ≤ 1) (hy : |r.2 - (s.2 : ℝ)| ≤ 1) :
    qamLikelihood r s ≤ Real.sqrt 2 := by
  rw [qamLikelihood_apply]
  refine Real.sqrt_le_sqrt ?_
  have hx' : |(s.1 : ℝ) - r.1| ≤ 1 := by rwa [abs_sub_comm]
  have hy' : |(s.2 : ℝ) - r.2| ≤ 1 := by rwa [abs_sub_comm]
  have hd1_lo : 0 ≤ 1 - |(s.1 : ℝ) - r.1| := sub_nonneg.mpr hx'
  have hd1_hi : 1 - |(s.1 : ℝ) - r.1| ≤ 1 := sub_le_self 1 (abs_nonneg _)
  have hd2_lo : 0 ≤ 1 - |(s.2 : ℝ) - r.2| := sub_nonneg.mpr hy'
  have hd2_hi : 1 - |(s.2 : ℝ) - r.2| ≤ 1 := sub_le_self 1 (abs_nonneg _)
  simp only [qamHorizDist_apply, qamVertDist_apply]
  nlinarith

private theorem one_sub_abs_sq_eq_sub_signReal_sq {x : ℝ} (hx : x ≠ 0) :
    (1 - |x|) ^ 2 = (x - signReal x) ^ 2 := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hnot : ¬ (0 < x) := not_lt.mpr hneg.le
    rw [abs_of_neg hneg, signReal_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
      ite_eq_left_iff.mpr (fun h ↦ absurd hneg h)]
    ring
  · exact absurd rfl hx
  · rw [abs_of_pos hpos, signReal_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
    ring

/-- Geometric characterization (`fig:LikelihoodFunction`): `ℒ(r, s)^2` is the squared Euclidean
distance from `r` to the nearest corner `(s.1 - sign(s.1 - r.1), s.2 - sign(s.2 - r.2))`. -/
theorem qamLikelihood_sq_eq_corner_dist_sq {r : ℝ × ℝ} {s : ℤ × ℤ}
    (hx : r.1 ≠ (s.1 : ℝ)) (hy : r.2 ≠ (s.2 : ℝ)) :
    qamLikelihood r s ^ 2 =
      (r.1 - ((s.1 : ℝ) - signReal ((s.1 : ℝ) - r.1))) ^ 2 +
        (r.2 - ((s.2 : ℝ) - signReal ((s.2 : ℝ) - r.2))) ^ 2 := by
  have hx' : (s.1 : ℝ) - r.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hy' : (s.2 : ℝ) - r.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  rw [qamLikelihood_apply, Real.sq_sqrt (by positivity), qamHorizDist_apply, qamVertDist_apply,
    one_sub_abs_sq_eq_sub_signReal_sq hx', one_sub_abs_sq_eq_sub_signReal_sq hy']
  ring

theorem qamLikelihood_eq_corner_dist {r : ℝ × ℝ} {s : ℤ × ℤ}
    (hx : r.1 ≠ (s.1 : ℝ)) (hy : r.2 ≠ (s.2 : ℝ)) :
    qamLikelihood r s =
      Real.sqrt ((r.1 - ((s.1 : ℝ) - signReal ((s.1 : ℝ) - r.1))) ^ 2 +
        (r.2 - ((s.2 : ℝ) - signReal ((s.2 : ℝ) - r.2))) ^ 2) := by
  rw [← qamLikelihood_sq_eq_corner_dist_sq hx hy, Real.sqrt_sq (qamLikelihood_nonneg r s)]

/-! ### Near Neighbour Errors (`def:OurNNEs`) and Symbol Error Pattern Space Corollary -/

/-- Integer sign function `1` if `x > 0`, `-1` if `x < 0`, and `0` if `x = 0`. -/
noncomputable def signInt (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

theorem signInt_def (x : ℝ) :
    signInt x = if 0 < x then 1 else if x < 0 then -1 else 0 :=
  rfl

@[simp]
theorem signInt_apply (x : ℝ) :
    signInt x = if 0 < x then 1 else if x < 0 then -1 else 0 :=
  rfl

theorem signInt_of_pos {x : ℝ} (h : 0 < x) : signInt x = 1 := by
  rw [signInt_apply, ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]

theorem signInt_of_neg {x : ℝ} (h : x < 0) : signInt x = -1 := by
  have hnot : ¬ (0 < x) := not_lt.mpr h.le
  rw [signInt_apply, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hnot),
    ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]

theorem signInt_ne_zero_of_ne {x : ℝ} (h : x ≠ 0) : signInt x ≠ 0 := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [signInt_of_neg hneg]; decide
  · exact absurd rfl h
  · rw [signInt_of_pos hpos]; decide

/-- Horizontal Near Neighbour Error `s_{d_1} = s - (2 * Sign(A_{ic} - a), 0)`. -/
noncomputable def nneHorizontal (r : ℝ × ℝ) (s : ℤ × ℤ) : ℤ × ℤ :=
  (s.1 - 2 * signInt ((s.1 : ℝ) - r.1), s.2)

theorem nneHorizontal_def (r : ℝ × ℝ) (s : ℤ × ℤ) :
    nneHorizontal r s = (s.1 - 2 * signInt ((s.1 : ℝ) - r.1), s.2) :=
  rfl

@[simp]
theorem nneHorizontal_apply (r : ℝ × ℝ) (s : ℤ × ℤ) :
    nneHorizontal r s = (s.1 - 2 * signInt ((s.1 : ℝ) - r.1), s.2) :=
  rfl

/-- Vertical Near Neighbour Error `s_{d_2} = s - (0, 2 * Sign(A_{is} - b))`. -/
noncomputable def nneVertical (r : ℝ × ℝ) (s : ℤ × ℤ) : ℤ × ℤ :=
  (s.1, s.2 - 2 * signInt ((s.2 : ℝ) - r.2))

theorem nneVertical_def (r : ℝ × ℝ) (s : ℤ × ℤ) :
    nneVertical r s = (s.1, s.2 - 2 * signInt ((s.2 : ℝ) - r.2)) :=
  rfl

@[simp]
theorem nneVertical_apply (r : ℝ × ℝ) (s : ℤ × ℤ) :
    nneVertical r s = (s.1, s.2 - 2 * signInt ((s.2 : ℝ) - r.2)) :=
  rfl

/-- Diagonal Near Neighbour Error
`s_{d_1 d_2} = s - (2 * Sign(A_{ic} - a), 2 * Sign(A_{is} - b))`. -/
noncomputable def nneDiagonal (r : ℝ × ℝ) (s : ℤ × ℤ) : ℤ × ℤ :=
  (s.1 - 2 * signInt ((s.1 : ℝ) - r.1), s.2 - 2 * signInt ((s.2 : ℝ) - r.2))

theorem nneDiagonal_def (r : ℝ × ℝ) (s : ℤ × ℤ) :
    nneDiagonal r s =
      (s.1 - 2 * signInt ((s.1 : ℝ) - r.1), s.2 - 2 * signInt ((s.2 : ℝ) - r.2)) :=
  rfl

@[simp]
theorem nneDiagonal_apply (r : ℝ × ℝ) (s : ℤ × ℤ) :
    nneDiagonal r s =
      (s.1 - 2 * signInt ((s.1 : ℝ) - r.1), s.2 - 2 * signInt ((s.2 : ℝ) - r.2)) :=
  rfl

private theorem axis_sq_dist_gt_of_not_nne {m : ℕ} {x x' : ℤ} {rx : ℝ}
    (hx : x ∈ pamAxis m) (hx' : x' ∈ pamAxis m)
    (hcell : |rx - (x : ℝ)| < 1) (hne : rx ≠ (x : ℝ))
    (h1 : x' ≠ x) (h2 : x' ≠ x - 2 * signInt ((x : ℝ) - rx)) :
    (2 - |(x : ℝ) - rx|) ^ 2 < ((x' : ℝ) - rx) ^ 2 := by
  obtain ⟨d, hd⟩ := even_sub_of_mem_pamAxis hx' hx
  have hd_eq : x' - x = 2 * d := by omega
  have hd_real : (x' : ℝ) - rx = ((x : ℝ) - rx) + 2 * (d : ℝ) := by
    have : (x' : ℝ) - (x : ℝ) = 2 * (d : ℝ) := by exact_mod_cast hd_eq
    linarith
  have hd0 : d ≠ 0 := fun h0 ↦ h1 (by omega)
  have hcell' : |(x : ℝ) - rx| < 1 := by rwa [abs_sub_comm]
  rw [abs_lt] at hcell'
  rcases lt_trichotomy ((x : ℝ) - rx) 0 with hneg | heq | hpos
  · have hsign : signInt ((x : ℝ) - rx) = -1 := signInt_of_neg hneg
    have hd1 : d ≠ 1 := fun h1' ↦ h2 (by omega)
    rw [abs_of_neg hneg, hd_real]
    rcases lt_or_gt_of_ne hd0 with hd_lt | hd_gt
    · have hle : (d : ℝ) ≤ -1 := by exact_mod_cast (by omega : d ≤ -1)
      nlinarith
    · have hge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
      nlinarith
  · exact absurd (sub_eq_zero.mp heq).symm hne
  · have hsign : signInt ((x : ℝ) - rx) = 1 := signInt_of_pos hpos
    have hdm1 : d ≠ -1 := fun h1' ↦ h2 (by omega)
    rw [abs_of_pos hpos, hd_real]
    rcases lt_or_gt_of_ne hd0 with hd_lt | hd_gt
    · have hle : (d : ℝ) ≤ -2 := by exact_mod_cast (by omega : d ≤ -2)
      nlinarith
    · have hge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      nlinarith

/-- Optimality of the three NNEs (`fig:LikelihoodFunction`): for `r` strictly inside a Voronoi
quadrant of `s`, any constellation point `s'` outside `{s, s_{d_1}, s_{d_2}, s_{d_1 d_2}}` is
strictly farther from `r` in Euclidean distance than `s` and all three NNEs. -/
theorem sq_dist_gt_of_not_mem_nne {m : ℕ} {r : ℝ × ℝ} {s s' : ℤ × ℤ}
    (hs : s ∈ qamConstellation m) (hs' : s' ∈ qamConstellation m)
    (hx_cell : |r.1 - (s.1 : ℝ)| < 1) (hy_cell : |r.2 - (s.2 : ℝ)| < 1)
    (hrx : r.1 ≠ (s.1 : ℝ)) (hry : r.2 ≠ (s.2 : ℝ))
    (hnot : s' ∉ ({s, nneHorizontal r s, nneVertical r s, nneDiagonal r s} : Finset (ℤ × ℤ))) :
    qamLikelihood r s ^ 2 < ((s'.1 : ℝ) - r.1) ^ 2 + ((s'.2 : ℝ) - r.2) ^ 2 := by
  rw [mem_qamConstellation_iff] at hs hs'
  have hx_lt : |(s.1 : ℝ) - r.1| < 1 := by rwa [abs_sub_comm]
  have hy_lt : |(s.2 : ℝ) - r.2| < 1 := by rwa [abs_sub_comm]
  have hd1_le : qamHorizDist r s ^ 2 ≤ 1 := by
    rw [qamHorizDist_apply]
    have h0 := abs_nonneg ((s.1 : ℝ) - r.1)
    nlinarith
  have hd2_le : qamVertDist r s ^ 2 ≤ 1 := by
    rw [qamVertDist_apply]
    have h0 := abs_nonneg ((s.2 : ℝ) - r.2)
    nlinarith
  have hL_eq : qamLikelihood r s ^ 2 = qamHorizDist r s ^ 2 + qamVertDist r s ^ 2 := by
    rw [qamLikelihood_apply, Real.sq_sqrt (by positivity)]
  simp only [Finset.mem_insert, Finset.mem_singleton, nneHorizontal_apply, nneVertical_apply,
    nneDiagonal_apply, not_or] at hnot
  by_cases hx_cand : s'.1 = s.1 ∨ s'.1 = s.1 - 2 * signInt ((s.1 : ℝ) - r.1)
  · have hy_cand : s'.2 ≠ s.2 ∧ s'.2 ≠ s.2 - 2 * signInt ((s.2 : ℝ) - r.2) := by
      rcases hx_cand with hx1 | hx2
      · exact ⟨fun hy1 ↦ hnot.1 (Prod.ext hx1 hy1), fun hy2 ↦ hnot.2.2.1 (Prod.ext hx1 hy2)⟩
      · exact ⟨fun hy1 ↦ hnot.2.1 (Prod.ext hx2 hy1), fun hy2 ↦ hnot.2.2.2 (Prod.ext hx2 hy2)⟩
    have hy_far := axis_sq_dist_gt_of_not_nne hs.2 hs'.2 hy_cell hry hy_cand.1 hy_cand.2
    have h0 := abs_nonneg ((s.2 : ℝ) - r.2)
    have hgap : qamVertDist r s ^ 2 + 1 < (2 - |(s.2 : ℝ) - r.2|) ^ 2 := by
      rw [qamVertDist_apply]
      nlinarith
    linarith [sq_nonneg ((s'.1 : ℝ) - r.1)]
  · push Not at hx_cand
    have hx_far := axis_sq_dist_gt_of_not_nne hs.1 hs'.1 hx_cell hrx hx_cand.1 hx_cand.2
    have h0 := abs_nonneg ((s.1 : ℝ) - r.1)
    have hgap : qamHorizDist r s ^ 2 + 1 < (2 - |(s.1 : ℝ) - r.1|) ^ 2 := by
      rw [qamHorizDist_apply]
      nlinarith
    linarith [sq_nonneg ((s'.2 : ℝ) - r.2)]

/-- Candidate symbol set `{s} ∪ ({s_{d_1}, s_{d_2}, s_{d_1 d_2}} ∩ Const)` (`def:OurNNEs`). -/
noncomputable def symbolCandidateSet (m : ℕ) (r : ℝ × ℝ) (s : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  insert s ({nneHorizontal r s, nneVertical r s, nneDiagonal r s} ∩ qamConstellation m)

theorem symbolCandidateSet_def (m : ℕ) (r : ℝ × ℝ) (s : ℤ × ℤ) :
    symbolCandidateSet m r s =
      insert s ({nneHorizontal r s, nneVertical r s, nneDiagonal r s} ∩ qamConstellation m) :=
  rfl

theorem mem_symbolCandidateSet_self (m : ℕ) (r : ℝ × ℝ) (s : ℤ × ℤ) :
    s ∈ symbolCandidateSet m r s :=
  Finset.mem_insert_self s _

/-- Each received symbol yields at most `4` candidate constellation points. -/
theorem card_symbolCandidateSet_le (m : ℕ) (r : ℝ × ℝ) (s : ℤ × ℤ) :
    (symbolCandidateSet m r s).card ≤ 4 := by
  have hsub :
      symbolCandidateSet m r s ⊆
        insert s {nneHorizontal r s, nneVertical r s, nneDiagonal r s} := by
    rw [symbolCandidateSet_def]
    exact Finset.insert_subset_insert s Finset.inter_subset_left
  calc
    (symbolCandidateSet m r s).card
      ≤ (insert s
          ({nneHorizontal r s, nneVertical r s, nneDiagonal r s} : Finset (ℤ × ℤ))).card :=
          Finset.card_le_card hsub
    _ ≤ ({nneHorizontal r s, nneVertical r s, nneDiagonal r s} : Finset (ℤ × ℤ)).card + 1 :=
          Finset.card_insert_le _ _
    _ ≤ 3 + 1 := by
          gcongr
          exact le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (Finset.card_insert_le _ _))

private theorem pamAxis_step_mem {m : ℕ} {x : ℤ} (hx : x ∈ pamAxis m)
    (hx_lo : -(2 ^ m : ℤ) + 1 < x) (hx_hi : x < (2 ^ m : ℤ) - 1) {δ : ℤ}
    (hδ : δ = 1 ∨ δ = -1) :
    x - 2 * δ ∈ pamAxis m := by
  obtain ⟨k, hk, rfl⟩ := (mem_pamAxis_iff m x).mp hx
  have hk' : (k : ℤ) < ((2 ^ m : ℕ) : ℤ) := Int.ofNat_lt.mpr hk
  push_cast at hk'
  rw [mem_pamAxis_iff]
  rcases hδ with rfl | rfl
  · refine ⟨k - 1, by omega, ?_⟩
    have hk1 : 1 ≤ k := by omega
    omega
  · have hk_succ : ((k + 1 : ℕ) : ℤ) < ((2 ^ m : ℕ) : ℤ) := by
      push_cast
      omega
    refine ⟨k + 1, Int.ofNat_lt.mp hk_succ, ?_⟩
    omega

/-- At an interior point of `qamConstellation m` off the symmetry axes, all `4` candidates lie in
the constellation and are distinct. -/
theorem card_symbolCandidateSet_eq_four {m : ℕ} {r : ℝ × ℝ} {s : ℤ × ℤ}
    (hs : s ∈ qamConstellation m)
    (hx_lo : -(2 ^ m : ℤ) + 1 < s.1) (hx_hi : s.1 < (2 ^ m : ℤ) - 1)
    (hy_lo : -(2 ^ m : ℤ) + 1 < s.2) (hy_hi : s.2 < (2 ^ m : ℤ) - 1)
    (hrx : r.1 ≠ (s.1 : ℝ)) (hry : r.2 ≠ (s.2 : ℝ)) :
    (symbolCandidateSet m r s).card = 4 := by
  rcases s with ⟨sx, sy⟩
  rw [mem_qamConstellation_iff] at hs
  have hdx_ne : signInt ((sx : ℝ) - r.1) ≠ 0 :=
    signInt_ne_zero_of_ne (sub_ne_zero.mpr (Ne.symm hrx))
  have hdy_ne : signInt ((sy : ℝ) - r.2) ≠ 0 :=
    signInt_ne_zero_of_ne (sub_ne_zero.mpr (Ne.symm hry))
  have hdx_pm : signInt ((sx : ℝ) - r.1) = 1 ∨ signInt ((sx : ℝ) - r.1) = -1 := by
    simp only [signInt_apply] at hdx_ne ⊢
    split_ifs at hdx_ne ⊢ <;> simp_all
  have hdy_pm : signInt ((sy : ℝ) - r.2) = 1 ∨ signInt ((sy : ℝ) - r.2) = -1 := by
    simp only [signInt_apply] at hdy_ne ⊢
    split_ifs at hdy_ne ⊢ <;> simp_all
  have hx_step : sx - 2 * signInt ((sx : ℝ) - r.1) ∈ pamAxis m :=
    pamAxis_step_mem hs.1 hx_lo hx_hi hdx_pm
  have hy_step : sy - 2 * signInt ((sy : ℝ) - r.2) ∈ pamAxis m :=
    pamAxis_step_mem hs.2 hy_lo hy_hi hdy_pm
  have heq :
      symbolCandidateSet m r (sx, sy) =
        insert (sx, sy)
          {nneHorizontal r (sx, sy), nneVertical r (sx, sy), nneDiagonal r (sx, sy)} := by
    rw [symbolCandidateSet_def]
    congr 1
    rw [Finset.inter_eq_left]
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [nneHorizontal_apply, mem_qamConstellation_iff]
      exact ⟨hx_step, hs.2⟩
    · rw [nneVertical_apply, mem_qamConstellation_iff]
      exact ⟨hs.1, hy_step⟩
    · rw [nneDiagonal_apply, mem_qamConstellation_iff]
      exact ⟨hx_step, hy_step⟩
  rw [heq]
  simp only [nneHorizontal_apply, nneVertical_apply, nneDiagonal_apply]
  generalize signInt ((sx : ℝ) - r.1) = dx at hdx_ne
  generalize signInt ((sy : ℝ) - r.2) = dy at hdy_ne
  have h1 : (sx, sy) ∉ ({(sx - 2 * dx, sy), (sx, sy - 2 * dy),
      (sx - 2 * dx, sy - 2 * dy)} : Finset (ℤ × ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have h2 : (sx - 2 * dx, sy) ∉ ({(sx, sy - 2 * dy),
      (sx - 2 * dx, sy - 2 * dy)} : Finset (ℤ × ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have h3 : (sx, sy - 2 * dy) ∉
      ({(sx - 2 * dx, sy - 2 * dy)} : Finset (ℤ × ℤ)) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

/-- Sequence-level candidate error pattern space across `L` received `M`-QAM symbols. -/
noncomputable def sequenceCandidateSet (m L : ℕ)
    (r : Fin L → ℝ × ℝ) (s : Fin L → ℤ × ℤ) : Finset (Fin L → ℤ × ℤ) :=
  Fintype.piFinset fun i ↦ symbolCandidateSet m (r i) (s i)

theorem sequenceCandidateSet_def (m L : ℕ)
    (r : Fin L → ℝ × ℝ) (s : Fin L → ℤ × ℤ) :
    sequenceCandidateSet m L r s =
      Fintype.piFinset fun i ↦ symbolCandidateSet m (r i) (s i) :=
  rfl

/-- Corollary (`camera.tex:333-335`): for `N` bits transmitted over `L = ⌈N / (2m)⌉` symbols of
`M = 2^(2m)`-QAM, the symbol error pattern space has size at most `4 ^ ⌈N / (2m)⌉`. -/
theorem symbol_error_pattern_space_card_le (m N : ℕ)
    (r : Fin ((N + 2 * m - 1) / (2 * m)) → ℝ × ℝ)
    (s : Fin ((N + 2 * m - 1) / (2 * m)) → ℤ × ℤ) :
    (sequenceCandidateSet m ((N + 2 * m - 1) / (2 * m)) r s).card ≤
      4 ^ ((N + 2 * m - 1) / (2 * m)) := by
  rw [sequenceCandidateSet_def, Fintype.card_piFinset]
  calc
    ∏ i : Fin ((N + 2 * m - 1) / (2 * m)), (symbolCandidateSet m (r i) (s i)).card
      ≤ ∏ _i : Fin ((N + 2 * m - 1) / (2 * m)), 4 :=
          Finset.prod_le_prod fun i _ ↦ card_symbolCandidateSet_le m (r i) (s i)
    _ = 4 ^ ((N + 2 * m - 1) / (2 * m)) := by
          simp

/-- When `2 * m ∣ N` (`log_2 M ∣ N`), the symbol error pattern space has size at most
`4 ^ (N / (2 * m)) = 4 ^ (N / log_2 M)`. -/
theorem symbol_error_pattern_space_card_le_of_dvd {m N : ℕ} (hdvd : 2 * m ∣ N)
    (r : Fin ((N + 2 * m - 1) / (2 * m)) → ℝ × ℝ)
    (s : Fin ((N + 2 * m - 1) / (2 * m)) → ℤ × ℤ) :
    (sequenceCandidateSet m ((N + 2 * m - 1) / (2 * m)) r s).card ≤ 4 ^ (N / (2 * m)) := by
  refine le_trans (symbol_error_pattern_space_card_le m N r s) ?_
  apply Nat.pow_le_pow_right (by decide : 1 ≤ 4)
  rcases Nat.eq_zero_or_pos (2 * m) with hm0 | hmpos
  · simp [hm0]
  · obtain ⟨q, rfl⟩ := hdvd
    rcases q with _ | q
    · simp [Nat.div_eq_of_lt (by omega : 2 * m - 1 < 2 * m)]
    · have hnum : (2 * m) * (q + 1) + 2 * m - 1 = (2 * m) * (q + 1) + (2 * m - 1) := by omega
      rw [hnum, Nat.mul_add_div hmpos, Nat.div_eq_of_lt (by omega : 2 * m - 1 < 2 * m),
        Nat.mul_div_cancel_left _ hmpos]

/-- In general, the symbol error pattern space has size at most `4 * 4 ^ (N / (2 * m))`, i.e.,
`O(4 ^ (N / log_2 M))` where `log_2 M = Nat.log 2 (2 ^ (2 * m)) = 2 * m`. -/
theorem symbol_error_pattern_space_card_le_four_mul (m N : ℕ)
    (r : Fin ((N + 2 * m - 1) / (2 * m)) → ℝ × ℝ)
    (s : Fin ((N + 2 * m - 1) / (2 * m)) → ℤ × ℤ) :
    (sequenceCandidateSet m ((N + 2 * m - 1) / (2 * m)) r s).card ≤
      4 * 4 ^ (N / Nat.log 2 (2 ^ (2 * m))) := by
  rw [Nat.log_pow (by decide : 1 < 2)]
  refine le_trans (symbol_error_pattern_space_card_le m N r s) ?_
  rw [← pow_succ']
  apply Nat.pow_le_pow_right (by decide : 1 ≤ 4)
  rcases Nat.eq_zero_or_pos (2 * m) with hm0 | hmpos
  · simp [hm0]
  · have hlt : N + 2 * m - 1 < (N / (2 * m) + 2) * (2 * m) := by
      have hmod := Nat.div_add_mod N (2 * m)
      have hmod_lt := Nat.mod_lt N hmpos
      have hexp : (N / (2 * m) + 2) * (2 * m) = 2 * m * (N / (2 * m)) + 2 * (2 * m) := by ring
      omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hmpos).mpr hlt)

end Papers.arxiv_2405_01808
