

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from Gerhard Schindl (https://arxiv.org/abs/2401.10933); copyright (c) 2024 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv-2401.10933/README.md.
-/

public import Papers.arxiv_2401_10933.DyadicSeq
import Mathlib.Analysis.PSeries
/-!
# Concrete Dyadic Weight-Sequence Families for Non-Quasianalytic and Quasianalytic Regimes
Instantiations of the unified dyadic template from `DyadicSeq.lean` realizing the four
constructions in Sections 3.2 and 3.3 of
`Comparisonweightfunction.tex`:
1. `Ultradifferentiable.nqDyadicSeq`: non-quasianalytic family (`2 < A₀ ≤ A`) satisfying
   `ℒ𝒞`, `(mg)`, `(β_3)`, `(nq)`, `liminf μ_{ℓ k} / μ_k ≤ ℓ ^ schindlBeta`, and pairwise
   non-equivalence across distinct `A`.
2. `Ultradifferentiable.qaCaseASeq`: quasianalytic Case (a) family (`1 < A < 2`) satisfying
   `ℒ𝒞`, `(mg)`, `(β_3)`, `liminf μ_{ℓ k} / μ_k ≤ ℓ ^ schindlBeta`, pairwise non-equivalence,
   and `μ_k / k → 0`.
3. `Ultradifferentiable.qaCaseBSeq`: quasianalytic Case (b) sequence satisfying `ℒ𝒞`, `(mg)`,
   `(β_3)`, `liminf μ_{ℓ k} / μ_k ≤ ℓ ^ schindlBeta`, quasianalyticity, and `μ_k / k → +∞`.
4. `Ultradifferentiable.qaCaseCSeq`: quasianalytic Case (c) sequence satisfying `ℒ𝒞`, `(mg)`,
   `(β_3)`, `liminf μ_{ℓ k} / μ_k ≤ ℓ ^ schindlBeta`, quasianalyticity, `liminf μ_k / k = 0`, and
   `limsup μ_k / k = +∞`.
## Main declarations
* `Ultradifferentiable.nqStepD`, `Ultradifferentiable.nqDyadicSeq`,
  `Ultradifferentiable.isNonQuasianalyticSeq_nqDyadicSeq`.
* `Ultradifferentiable.qaCaseASeq`, `Ultradifferentiable.isQuasianalyticSeq_qaCaseASeq`,
  `Ultradifferentiable.tendsto_weightQuot_div_qaCaseASeq`.
* `Ultradifferentiable.qaCaseBD`, `Ultradifferentiable.qaCaseBC`,
  `Ultradifferentiable.qaCaseBSeq`, `Ultradifferentiable.isQuasianalyticSeq_qaCaseBSeq`,
  `Ultradifferentiable.tendsto_weightQuot_div_qaCaseBSeq`.
* `Ultradifferentiable.qaCaseCD`, `Ultradifferentiable.qaCaseCC`,
  `Ultradifferentiable.qaCaseCSeq`, `Ultradifferentiable.isQuasianalyticSeq_qaCaseCSeq`,
  `Ultradifferentiable.liminf_weightQuot_div_qaCaseCSeq`,
  `Ultradifferentiable.limsup_weightQuot_div_qaCaseCSeq`.
## Source correspondence
Corresponds to Sections 3.2 and 3.3 of
`Comparisonweightfunction.tex`:
`\label{nonquasianalyticweightsequsect}`, `\label{gammaMrelation}`, `\label{AbaninStepIVequ}`,
`\label{AbaninStepIVequ5}`, `\label{AbaninStepIVequ1}`, `\label{AbaninStepIVequ1impl}`,
`\label{AbaninStepIVequ4}`, `\label{AbaninStepIVequ4impl}`, `\label{AbaninStepIVequ4imp2}`,
`\label{AbaninStepIVequ4imp3}`, `\label{AbaninStepIVequ6}`, `\label{nonequivequ}`,
`\label{quasianalyticweightsequsect}`, `\label{Abaninexamplethmremequ}`,
`\label{AbaninStepIVeququasi}`, `\label{AbaninStepIVequ1implquasi}`,
`\label{AbaninStepIVequ5quasibase}`, `\label{AbaninStepIVequ5quasi}`,
`\label{AbaninStepIVequ5quasi1}`, `\label{sequenceccasec0}`, `\label{sequenceccasec}`.
## Implementation notes
In Case (b) of Section 3.3, `\eqref{AbaninStepIVequ5quasi}` and `\eqref{AbaninStepIVequ5quasi1}`
are enforced for all `j ≥ 2` with base choice `(d_1, c_1) = (1, 1)` (at `j = 1`, `1 - 1 / j = 0`
precludes a simultaneous choice, while tail divergence and `μ_k / k → +∞` depend only on `j ≥ 2`).

-/

open Filter Topology
open Ultradifferentiable

namespace Papers.arxiv_2401_10933

namespace Ultradifferentiable

@[expose] public section

/-! ### Shared block-sum and exponential-ceiling helpers -/

private lemma two_pow_succ_mul' (i m : ℕ) : 2 ^ (i + 1) * m = 2 * (2 ^ i * m) := by
  rw [pow_succ', mul_assoc]

private lemma card_Ioc_two_pow_mul (i N : ℕ) :
    (Finset.Ioc (2 ^ i * N) (2 ^ (i + 1) * N)).card = 2 ^ i * N := by
  rw [Nat.card_Ioc, two_pow_succ_mul']; omega

private lemma sum_Ioc_two_pow_mul (f : ℕ → ℝ) (N m : ℕ) :
    ∑ k ∈ Finset.Ioc N (2 ^ m * N), f k =
      ∑ i ∈ Finset.range m, ∑ k ∈ Finset.Ioc (2 ^ i * N) (2 ^ (i + 1) * N), f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : N ≤ 2 ^ m * N := Nat.le_mul_of_pos_left N (by positivity)
    have h2 : 2 ^ m * N ≤ 2 ^ (m + 1) * N :=
      Nat.mul_le_mul_right N (Nat.pow_le_pow_right (by decide) (Nat.le_succ m))
    have hunion : Finset.Ioc N (2 ^ (m + 1) * N) =
        Finset.Ioc N (2 ^ m * N) ∪ Finset.Ioc (2 ^ m * N) (2 ^ (m + 1) * N) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ioc N (2 ^ m * N))
        (Finset.Ioc (2 ^ m * N) (2 ^ (m + 1) * N)) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by simp at hk1 hk2; omega
    rw [hunion, Finset.sum_union hdisj, Finset.sum_range_succ, ih]

private lemma sum_range_pow_eq {r : ℝ} (hr : r ≠ 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, r ^ i = (r ^ n - 1) / (r - 1) := by
  have hr' : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; field_simp [hr']; ring

private lemma sum_Ioc_dyadicA_dyadicB_eq {μ₁ A : ℝ} {d : ℕ → ℕ} (c : ℕ → ℕ) (hμ₁ : 0 < μ₁)
    (hA : 0 < A) (hd : ∀ r ≥ 1, 1 ≤ d r) {j : ℕ} (hj : 1 ≤ j) :
    ∑ k ∈ Finset.Ioc (dyadicA d c j) (dyadicB d c j), 1 / dyadicQuot μ₁ A d c k =
      ((dyadicA d c j : ℝ) / (A * dyadicQuot μ₁ A d c (dyadicA d c j))) *
        ∑ i ∈ Finset.range (d j), (2 / A) ^ i := by
  rw [dyadicB_apply, sum_Ioc_two_pow_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < d j := Finset.mem_range.mp hi
  have hcongr : ∑ k ∈ Finset.Ioc (2 ^ i * dyadicA d c j) (2 ^ (i + 1) * dyadicA d c j),
      1 / dyadicQuot μ₁ A d c k =
      ∑ _k ∈ Finset.Ioc (2 ^ i * dyadicA d c j) (2 ^ (i + 1) * dyadicA d c j),
        1 / (A ^ (i + 1) * dyadicQuot μ₁ A d c (dyadicA d c j)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [dyadicQuot_of_mem_Ioc_dyadicA μ₁ A hd hj hi' (Finset.mem_Ioc.mp hk)]
  rw [hcongr, Finset.sum_const, card_Ioc_two_pow_mul, nsmul_eq_mul, pow_succ' A i, div_pow]
  have hμ_ne : dyadicQuot μ₁ A d c (dyadicA d c j) ≠ 0 := (dyadicQuot_pos hμ₁ hA d c _).ne'
  have hAi_ne : A ^ i ≠ 0 := pow_ne_zero i hA.ne'
  push_cast; field_simp [hA.ne', hAi_ne, hμ_ne]

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two

private lemma sqrt_two_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two

private lemma sqrt_two_pow_eq_two_rpow' (n : ℕ) :
    (Real.sqrt 2) ^ n = (2 : ℝ) ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) n,
    ← Real.rpow_mul zero_le_two, one_div_mul_eq_div]

private lemma sum_Ioc_dyadicB_dyadicA_succ_ge (μ₁ A : ℝ) (d c : ℕ → ℕ) (hμ₁ : 1 ≤ μ₁)
    (hA : 1 ≤ A) {j : ℕ} (hj : 1 ≤ j) (hcj : 1 ≤ c j) :
    ((dyadicB d c j : ℝ) / dyadicQuot μ₁ A d c (dyadicB d c j)) *
        (((Real.sqrt 2) ^ (c j - 1) - 1) / (Real.sqrt 2 - 1)) ≤
      ∑ k ∈ Finset.Ioc (dyadicB d c j) (dyadicA d c (j + 1)), 1 / dyadicQuot μ₁ A d c k := by
  have hμ₁_pos : 0 < μ₁ := zero_lt_one.trans_le hμ₁
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  have hq_mono : Monotone (dyadicQuot μ₁ A d c) := dyadicQuot_mono hμ₁ hA d c
  have hbj_pos : 0 < dyadicQuot μ₁ A d c (dyadicB d c j) := dyadicQuot_pos hμ₁_pos hA_pos d c _
  have hsub_pos : 0 < Real.sqrt 2 - 1 := sub_pos.mpr one_lt_sqrt_two
  rw [dyadicA_succ_eq_two_pow_mul_dyadicB d c hj, sum_Ioc_two_pow_mul]
  have hterm : ∀ i ∈ Finset.range (c j),
      ((dyadicB d c j : ℝ) / (Real.sqrt 2 * dyadicQuot μ₁ A d c (dyadicB d c j))) *
        (Real.sqrt 2) ^ i ≤
        ∑ k ∈ Finset.Ioc (2 ^ i * dyadicB d c j) (2 ^ (i + 1) * dyadicB d c j),
          1 / dyadicQuot μ₁ A d c k := by
    intro i hi
    have hi' : i < c j := Finset.mem_range.mp hi
    have hub : ∀ k ∈ Finset.Ioc (2 ^ i * dyadicB d c j) (2 ^ (i + 1) * dyadicB d c j),
        1 / ((Real.sqrt 2) ^ (i + 1) * dyadicQuot μ₁ A d c (dyadicB d c j)) ≤
          1 / dyadicQuot μ₁ A d c k := fun k hk ↦
      one_div_le_one_div_of_le (dyadicQuot_pos hμ₁_pos hA_pos d c k)
        ((hq_mono (Finset.mem_Ioc.mp hk).2).trans_eq
          ((dyadicQuot_two_pow_succ_mul_dyadicB μ₁ A d c hj hi').trans
            (by rw [← sqrt_two_pow_eq_two_rpow'])))
    refine (Finset.sum_le_sum hub).trans' ?_
    rw [Finset.sum_const, card_Ioc_two_pow_mul, nsmul_eq_mul, pow_succ' (Real.sqrt 2) i]
    have h2i : ((2 : ℝ) ^ i) = (Real.sqrt 2) ^ i * (Real.sqrt 2) ^ i := by
      rw [← mul_pow, Real.mul_self_sqrt zero_le_two]
    have hs_ne : (Real.sqrt 2) ^ i ≠ 0 := pow_ne_zero i sqrt_two_pos.ne'
    have hb_ne : (dyadicB d c j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dyadicB_pos d c j).ne'
    push_cast; rw [h2i]; field_simp [sqrt_two_pos.ne', hs_ne, hbj_pos.ne', hb_ne]
    simp
  refine (Finset.sum_le_sum hterm).trans' ?_
  rw [← Finset.mul_sum, sum_range_pow_eq one_lt_sqrt_two.ne']
  have hnum : Real.sqrt 2 * ((Real.sqrt 2) ^ (c j - 1) - 1) ≤ (Real.sqrt 2) ^ c j - 1 := by
    have hpow : (Real.sqrt 2) ^ c j = Real.sqrt 2 * (Real.sqrt 2) ^ (c j - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hcj, pow_succ']
    rw [hpow]; linarith [one_lt_sqrt_two]
  have hdiv_le : (Real.sqrt 2 * ((Real.sqrt 2) ^ (c j - 1) - 1)) / (Real.sqrt 2 - 1) ≤
      ((Real.sqrt 2) ^ c j - 1) / (Real.sqrt 2 - 1) :=
    div_le_div_of_nonneg_right hnum hsub_pos.le
  refine (mul_le_mul_of_nonneg_left hdiv_le (by positivity)).trans' (le_of_eq ?_)
  field_simp [sqrt_two_pos.ne', hbj_pos.ne', hsub_pos.ne']

private lemma sum_Ico_succ_eq_sum_Ioc (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, g (k + 1) = ∑ k ∈ Finset.Ioc a b, g k := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih,
      show Finset.Ioc a (m + 1) = insert (m + 1) (Finset.Ioc a m) by ext k; simp; omega,
      Finset.sum_insert (by simp), add_comm]

private lemma not_summable_of_Ioc_sum_ge {g : ℕ → ℝ} {u v : ℕ → ℕ} {δ : ℝ} (hδ : 0 < δ)
    (J₀ : ℕ) (hblock : ∀ j ≥ J₀, j ≤ u j ∧ u j ≤ v j ∧ δ ≤ ∑ k ∈ Finset.Ioc (u j) (v j), g k) :
    ¬ Summable (fun k : ℕ ↦ g (k + 1)) := by
  intro hs
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, g (k + 1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs.hasSum.tendsto_sum_nat (δ / 2) (half_pos hδ)
  let j := max J₀ N
  obtain ⟨hju, huv, hsum_ge⟩ := hblock j (le_max_left _ _)
  have huN : N ≤ u j := (le_max_right J₀ N).trans hju
  have h1 := abs_lt.mp (Real.dist_eq (S (v j)) _ ▸ hN (v j) (huN.trans huv))
  have h2 := abs_lt.mp (Real.dist_eq (S (u j)) _ ▸ hN (u j) huN)
  have hdiff : S (v j) - S (u j) = ∑ k ∈ Finset.Ioc (u j) (v j), g k := by
    dsimp only [S]
    rw [← Finset.sum_Ico_eq_sub _ huv, sum_Ico_succ_eq_sum_Ioc _ huv]
  linarith

private lemma le_pow_of_ceil_div_log_le {q y : ℝ} {d : ℕ} (hq : 1 < q) (hy : 0 < y)
    (hd : ⌈Real.log y / Real.log q⌉₊ ≤ d) : y ≤ q ^ d := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hmul : Real.log y ≤ (d : ℝ) * Real.log q :=
    (div_le_iff₀ hlogq).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hd))
  simpa [Real.exp_log hy, Real.exp_nat_mul, Real.exp_log hq0] using Real.exp_le_exp.mpr hmul

private lemma pow_floor_div_log_bounds {q U : ℝ} (hq : 1 < q) (hU : 1 ≤ U) :
    U / q ≤ q ^ ⌊Real.log U / Real.log q⌋₊ ∧ q ^ ⌊Real.log U / Real.log q⌋₊ ≤ U := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hlogq : 0 < Real.log q := Real.log_pos hq
  set k := ⌊Real.log U / Real.log q⌋₊
  have hnn : 0 ≤ Real.log U / Real.log q := div_nonneg (Real.log_nonneg hU) hlogq.le
  have hub : q ^ k ≤ U := by
    have hmul : (k : ℝ) * Real.log q ≤ Real.log U := (le_div_iff₀ hlogq).mp (Nat.floor_le hnn)
    simpa [Real.exp_nat_mul, Real.exp_log hq0, Real.exp_log hU0] using Real.exp_le_exp.mpr hmul
  have hlb : U / q ≤ q ^ k := by
    have hmul : Real.log U ≤ ((k + 1 : ℕ) : ℝ) * Real.log q := by
      have hlt := (div_lt_iff₀ hlogq).mp (Nat.lt_floor_add_one (Real.log U / Real.log q))
      push_cast; exact hlt.le
    have hexp : U ≤ q ^ k * q := by
      have h' : U ≤ q ^ (k + 1) := by
        have hexp_eq : Real.exp (((k + 1 : ℕ) : ℝ) * Real.log q) = q ^ (k + 1) := by
          rw [Real.exp_nat_mul, Real.exp_log hq0]
        exact (Real.exp_log hU0 ▸ Real.exp_le_exp.mpr hmul).trans_eq hexp_eq
      simpa [pow_succ] using h'
    exact (div_le_iff₀ hq0).mpr hexp
  exact ⟨hlb, hub⟩

private lemma le_floor_div_log_of_pow_le {q U : ℝ} {m : ℕ} (hq : 1 < q) (hm : q ^ m ≤ U) :
    m ≤ ⌊Real.log U / Real.log q⌋₊ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine Nat.le_floor ((le_div_iff₀ (Real.log_pos hq)).mpr ?_)
  simpa [Real.log_pow] using Real.log_le_log (pow_pos hq0 m) hm

private lemma dyadicQuot_dyadicA_succ_div_eq_inv {μ₁ A : ℝ} {d : ℕ → ℕ} (c : ℕ → ℕ) (hμ₁ : 0 < μ₁)
    (hA : 0 < A) (hd : ∀ r ≥ 1, 1 ≤ d r) {j : ℕ} (hj : 1 ≤ j) :
    (dyadicA d c (j + 1) : ℝ) / dyadicQuot μ₁ A d c (dyadicA d c (j + 1)) =
      (2 : ℝ) ^ ((c j : ℝ) / 2) * (2 / A) ^ d j *
        ((dyadicA d c j : ℝ) / dyadicQuot μ₁ A d c (dyadicA d c j)) := by
  have h1 := dyadicQuot_dyadicA_succ_div μ₁ A d c hj
  rw [dyadicQuot_dyadicB_div μ₁ A c hd hj] at h1
  have hposA : 0 < dyadicQuot μ₁ A d c (dyadicA d c j) := dyadicQuot_pos hμ₁ hA d c _
  have hposA1 : 0 < dyadicQuot μ₁ A d c (dyadicA d c (j + 1)) := dyadicQuot_pos hμ₁ hA d c _
  have ha : (dyadicA d c j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dyadicA_pos d c j).ne'
  have ha1 : (dyadicA d c (j + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dyadicA_pos d c (j + 1)).ne'
  have h2_ne : ((2 : ℝ) ^ ((c j : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hprod : (2 / A) ^ d j * (A / 2) ^ d j = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ hA.ne', div_self two_ne_zero, one_pow]
  have hinv := congrArg (· ⁻¹) h1
  rw [inv_div] at hinv
  refine hinv.trans ?_
  rw [mul_inv, mul_inv, one_div, inv_inv, inv_div, ← inv_pow, inv_div, mul_assoc]

/-! ### Construction 1: Non-quasianalytic dyadic family (`nqStepD`, `nqDyadicSeq`) -/

/-- Strictly increasing block-length sequence `d_j` for the non-quasianalytic dyadic family at
parameter `A₀ > 2`, satisfying `(2 / A₀)^{d_j} ≤ 1 / 2^{j / 2 + 1}` for all `j ≥ 1`. -/
noncomputable def nqStepD (A₀ : ℝ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    max (nqStepD A₀ j + 1)
      ⌈Real.log ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2 + 1)) / Real.log (A₀ / 2)⌉₊

theorem nqStepD_def (A₀ : ℝ) :
    ∀ n, nqStepD A₀ n = match n with
      | 0 => 0
      | j + 1 =>
        max (nqStepD A₀ j + 1)
          ⌈Real.log ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2 + 1)) / Real.log (A₀ / 2)⌉₊ := by
  rintro (_ | _) <;> rfl

@[simp, grind =] theorem nqStepD_zero (A₀ : ℝ) : nqStepD A₀ 0 = 0 := rfl

@[simp, grind =]
theorem nqStepD_succ (A₀ : ℝ) (j : ℕ) :
    nqStepD A₀ (j + 1) =
      max (nqStepD A₀ j + 1)
        ⌈Real.log ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) / 2 + 1)) / Real.log (A₀ / 2)⌉₊ := rfl

/-- `nqStepD A₀` is strictly increasing on `ℕ`. -/
theorem strictMono_nqStepD (A₀ : ℝ) : StrictMono (nqStepD A₀) :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

/-- For all `j ≥ 1`, `1 ≤ nqStepD A₀ j`. -/
theorem one_le_nqStepD (A₀ : ℝ) {j : ℕ} (hj : 1 ≤ j) : 1 ≤ nqStepD A₀ j :=
  ((strictMono_nqStepD A₀).monotone hj).trans' (by simp [nqStepD_succ])

/-- Growth bound `(2 / A₀)^{d_j} ≤ 1 / 2^{j / 2 + 1}` for `2 < A₀` and `j ≥ 1`. -/
theorem two_div_pow_nqStepD_le {A₀ : ℝ} (hA₀ : 2 < A₀) {j : ℕ} (hj : 1 ≤ j) :
    (2 / A₀) ^ nqStepD A₀ j ≤ 1 / (2 : ℝ) ^ ((j : ℝ) / 2 + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hq : 1 < A₀ / 2 := by linarith
  have hy : 0 < (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2 + 1) := Real.rpow_pos_of_pos zero_lt_two _
  have hpow := le_pow_of_ceil_div_log_le (d := nqStepD A₀ (m + 1)) hq hy (le_max_right _ _)
  have hinv := one_div_le_one_div_of_le hy hpow
  refine hinv.trans_eq' ?_
  rw [div_pow, one_div_div]
  ring

/-- Non-quasianalytic dyadic weight sequence `M_j` for parameters `2 < A₀ ≤ A`. -/
noncomputable def nqDyadicSeq (A₀ A : ℝ) (j : ℕ) : ℝ :=
  dyadicSeq 2 A (nqStepD A₀) id j

theorem nqDyadicSeq_def (A₀ A : ℝ) (j : ℕ) :
    nqDyadicSeq A₀ A j = dyadicSeq 2 A (nqStepD A₀) id j := rfl

@[simp, grind =]
theorem nqDyadicSeq_apply (A₀ A : ℝ) (j : ℕ) :
    nqDyadicSeq A₀ A j = dyadicSeq 2 A (nqStepD A₀) id j := rfl

/-- For `1 < A`, `nqDyadicSeq A₀ A` belongs to `ℒ𝒞`. -/
theorem isLCWeightSeq_nqDyadicSeq (A₀ : ℝ) {A : ℝ} (hA : 1 < A) :
    IsLCWeightSeq (nqDyadicSeq A₀ A) :=
  isLCWeightSeq_dyadicSeq id one_le_two hA fun _ hj ↦ one_le_nqStepD A₀ hj

/-- For `1 < A`, `nqDyadicSeq A₀ A` satisfies moderate growth `(mg)`. -/
theorem hasSeqModerateGrowth_nqDyadicSeq (A₀ : ℝ) {A : ℝ} (hA : 1 < A) :
    HasSeqModerateGrowth (nqDyadicSeq A₀ A) :=
  hasSeqModerateGrowth_dyadicSeq one_le_two hA (fun _ hj ↦ one_le_nqStepD A₀ hj) (fun _ hj ↦ hj)

/-- For `1 < A`, `nqDyadicSeq A₀ A` satisfies `(β_3)`. -/
theorem hasBeta3_nqDyadicSeq (A₀ : ℝ) {A : ℝ} (hA : 1 < A) :
    HasBeta3 (nqDyadicSeq A₀ A) :=
  hasBeta3_dyadicSeq one_le_two hA (fun _ hj ↦ one_le_nqStepD A₀ hj) (fun _ hj ↦ hj)

/-- For `1 < A` and `2 ≤ ℓ`, `liminf_{k → +∞} μ_{ℓ k} / μ_k ≤ ℓ ^ schindlBeta` for
`nqDyadicSeq A₀ A`. -/
theorem liminf_weightQuot_nqDyadicSeq_le (A₀ : ℝ) {A : ℝ} (hA : 1 < A) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Filter.liminf
        (fun k : ℕ ↦ ENNReal.ofReal
          (weightQuot (nqDyadicSeq A₀ A) (ℓ * k) / weightQuot (nqDyadicSeq A₀ A) k))
        atTop ≤
      ENNReal.ofReal ((ℓ : ℝ) ^ schindlBeta) :=
  liminf_weightQuot_dyadicSeq_le one_le_two hA (fun _ hj ↦ one_le_nqStepD A₀ hj)
    (fun _ _ ↦ le_rfl) hℓ

/-- For `1 < A < A'`, `nqDyadicSeq A₀ A'` and `nqDyadicSeq A₀ A` have unbounded quotient ratios. -/
theorem exists_gt_weightQuot_div_nqDyadicSeq (A₀ : ℝ) {A A' : ℝ} (hA : 1 < A) (hAA' : A < A')
    (K : ℝ) :
    ∃ k ≥ 1, K < weightQuot (nqDyadicSeq A₀ A') k / weightQuot (nqDyadicSeq A₀ A) k :=
  exists_gt_weightQuot_div_dyadicSeq id zero_lt_two hA hAA' (fun _ hj ↦ one_le_nqStepD A₀ hj) K

/-- For `2 < A₀` and `A₀ ≤ A`, `nqDyadicSeq A₀ A` satisfies non-quasianalyticity `(nq)`. -/
theorem isNonQuasianalyticSeq_nqDyadicSeq {A₀ A : ℝ} (hA₀ : 2 < A₀) (hAA₀ : A₀ ≤ A) :
    IsNonQuasianalyticSeq (nqDyadicSeq A₀ A) := by
  have hA2 : 2 < A := hA₀.trans_le hAA₀
  have hA_pos : 0 < A := zero_lt_two.trans hA2
  have hd : ∀ r ≥ 1, 1 ≤ nqStepD A₀ r := fun _ hr ↦ one_le_nqStepD A₀ hr
  set d := nqStepD A₀
  set a := dyadicA d id
  set b := dyadicB d id
  set μ := dyadicQuot 2 A d id
  have hd_pow : ∀ j ≥ 1, (2 / A) ^ d j ≤ 1 / (2 : ℝ) ^ ((j : ℝ) / 2 + 1) := fun j hj ↦
    (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left zero_le_two (zero_lt_two.trans hA₀) hAA₀) (d j)).trans
      (two_div_pow_nqStepD_le hA₀ hj)
  have haj_div : ∀ j ≥ 1, (a j : ℝ) / μ (a j) ≤ 1 / (2 : ℝ) ^ j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => simp [a, μ]
    | succ j hj ih =>
      dsimp only [a, μ] at ih ⊢
      rw [dyadicQuot_dyadicA_succ_div_eq_inv id zero_lt_two hA_pos hd hj, id_eq]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hd_pow j hj)
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) / 2)))
        (div_nonneg (Nat.cast_nonneg (dyadicA d id j))
          (dyadicQuot_pos zero_lt_two hA_pos d id (dyadicA d id j)).le)
      have hmul2 := mul_le_mul_of_nonneg_left ih
        (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) / 2))
          (by positivity : 0 ≤ 1 / (2 : ℝ) ^ ((j : ℝ) / 2 + 1)))
      refine (hmul.trans hmul2).trans_eq ?_
      rw [Real.rpow_add zero_lt_two, Real.rpow_one, pow_succ]
      have h2j : ((2 : ℝ) ^ j) ≠ 0 := by positivity
      have h2half : ((2 : ℝ) ^ ((j : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
      field_simp [h2j, h2half]
  have hblock1 : ∀ j ≥ 1,
      ∑ k ∈ Finset.Ioc (a j) (b j), 1 / μ k ≤ (1 / (A - 2)) * (1 / 2 : ℝ) ^ j := by
    intro j hj
    rw [sum_Ioc_dyadicA_dyadicB_eq id zero_lt_two hA_pos hd hj,
      sum_range_pow_eq (by linarith [(div_lt_one hA_pos).mpr hA2] : 2 / A ≠ 1)]
    have h1m : 0 < 1 - 2 / A := by linarith [(div_lt_one hA_pos).mpr hA2]
    have hgeom : ((2 / A) ^ d j - 1) / (2 / A - 1) ≤ A / (A - 2) := by
      have h1 : (1 - (2 / A) ^ d j) / (1 - 2 / A) ≤ 1 / (1 - 2 / A) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg (by positivity : 0 ≤ 2 / A) (d j)])
          h1m.le
      have h2m_ne : 2 / A - 1 ≠ 0 := by linarith [(div_lt_one hA_pos).mpr hA2]
      have hl : ((2 / A) ^ d j - 1) / (2 / A - 1) = (1 - (2 / A) ^ d j) / (1 - 2 / A) := by
        rw [div_eq_div_iff h2m_ne h1m.ne']; ring
      have hr : 1 / (1 - 2 / A) = A / (A - 2) := by
        rw [div_eq_div_iff h1m.ne' (sub_pos.mpr hA2).ne', one_mul]; field_simp [hA_pos.ne']
      linarith
    have hpref : (a j : ℝ) / (A * μ (a j)) ≤ (1 / A) * (1 / (2 : ℝ) ^ j) := by
      have hdiv := div_le_div_of_nonneg_right (haj_div j hj) hA_pos.le
      refine hdiv.trans_eq' ?_ |>.trans_eq ?_
      · rw [div_div, mul_comm (μ (a j)) A]
      · ring
    have hq_pos : 0 ≤ ((2 / A) ^ d j - 1) / (2 / A - 1) := by
      have h2m_ne : 2 / A - 1 ≠ 0 := by linarith [(div_lt_one hA_pos).mpr hA2]
      rw [show ((2 / A) ^ d j - 1) / (2 / A - 1) = (1 - (2 / A) ^ d j) / (1 - 2 / A) by
        rw [div_eq_div_iff h2m_ne h1m.ne']; ring]
      exact div_nonneg (sub_nonneg.mpr
        (pow_le_one₀ (by positivity) (by linarith [(div_lt_one hA_pos).mpr hA2]))) h1m.le
    exact (mul_le_mul hpref hgeom hq_pos (by positivity)).trans_eq
      (by rw [one_div_pow]; field_simp [hA_pos.ne', (sub_pos.mpr hA2).ne'])
  have hblock2 : ∀ j ≥ 1,
      ∑ k ∈ Finset.Ioc (b j) (a (j + 1)), 1 / μ k ≤ (1 / 2) * (1 / Real.sqrt 2) ^ j := by
    intro j hj
    have hq_mono : Monotone μ := dyadicQuot_mono one_le_two (one_le_two.trans hA2.le) d id
    have hbj_pos : 0 < μ (b j) := dyadicQuot_pos zero_lt_two hA_pos d id (b j)
    have hsum_le : ∑ k ∈ Finset.Ioc (b j) (a (j + 1)), 1 / μ k ≤ (a (j + 1) : ℝ) / μ (b j) := by
      calc
        ∑ k ∈ Finset.Ioc (b j) (a (j + 1)), 1 / μ k
            ≤ ∑ _k ∈ Finset.Ioc (b j) (a (j + 1)), 1 / μ (b j) :=
              Finset.sum_le_sum fun k hk ↦
                one_div_le_one_div_of_le hbj_pos (hq_mono (Finset.mem_Ioc.mp hk).1.le)
        _ = ((a (j + 1) - b j : ℕ) : ℝ) / μ (b j) := by
              rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one_div]
        _ ≤ (a (j + 1) : ℝ) / μ (b j) :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hbj_pos.le
    refine hsum_le.trans ?_
    have hrw : (a (j + 1) : ℝ) / μ (b j) =
        (2 : ℝ) ^ j * (2 / A) ^ d j * ((a j : ℝ) / μ (a j)) := by
      dsimp only [a, b, μ]
      rw [dyadicA_succ_eq_two_pow_mul_dyadicB d id hj, dyadicQuot_dyadicB 2 A hd hj, dyadicB_apply,
        id_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, div_pow]
      have hμ_ne : dyadicQuot 2 A d id (dyadicA d id j) ≠ 0 :=
        (dyadicQuot_pos zero_lt_two hA_pos d id _).ne'
      field_simp [pow_ne_zero (d j) hA_pos.ne', hμ_ne]
    rw [hrw]
    have hmul := mul_le_mul
      (mul_le_mul_of_nonneg_left (hd_pow j hj) (by positivity : (0 : ℝ) ≤ 2 ^ j))
      (haj_div j hj) (div_nonneg (Nat.cast_nonneg _)
        (dyadicQuot_pos zero_lt_two hA_pos d id _).le)
      (by positivity)
    refine hmul.trans_eq ?_
    rw [Real.rpow_add zero_lt_two, Real.rpow_one, ← sqrt_two_pow_eq_two_rpow' j, one_div_pow]
    have h2j : ((2 : ℝ) ^ j) ≠ 0 := by positivity
    have hsqj : (Real.sqrt 2) ^ j ≠ 0 := pow_ne_zero j sqrt_two_pos.ne'
    field_simp [h2j, hsqj]
  have hpart : ∀ J : ℕ,
      ∑ k ∈ Finset.Ioc 1 (a (J + 1)), 1 / μ k ≤
        (1 / (A - 2)) * ∑ j ∈ Finset.Icc 1 J, (1 / 2 : ℝ) ^ j +
          (1 / 2) * ∑ j ∈ Finset.Icc 1 J, (1 / Real.sqrt 2) ^ j := by
    intro J
    induction J with
    | zero => simp [a]
    | succ J ih =>
      have hab : a (J + 1) ≤ b (J + 1) := dyadicA_le_dyadicB d id (J + 1)
      have hba : b (J + 1) ≤ a (J + 2) := dyadicB_le_dyadicA_succ d id (Nat.succ_pos J)
      have ha1 : 1 ≤ a (J + 1) := by
        dsimp only [a]
        exact (Nat.succ_pos J).trans_le (le_dyadicA_of_one_le hd (J + 1) (Nat.succ_pos J))
      have hunion1 : Finset.Ioc 1 (a (J + 2)) =
          Finset.Ioc 1 (a (J + 1)) ∪ Finset.Ioc (a (J + 1)) (a (J + 2)) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hunion2 : Finset.Ioc (a (J + 1)) (a (J + 2)) =
          Finset.Ioc (a (J + 1)) (b (J + 1)) ∪ Finset.Ioc (b (J + 1)) (a (J + 2)) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      rw [hunion1, Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
          simp at h1 h2; omega),
        hunion2, Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
          simp at h1 h2; omega),
        show Finset.Icc 1 (J + 1) = insert (J + 1) (Finset.Icc 1 J) by ext j; simp; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      linarith [hblock1 (J + 1) (Nat.succ_pos J), hblock2 (J + 1) (Nat.succ_pos J)]
  rw [isNonQuasianalyticSeq_iff]
  have hgeom_icc : ∀ {r : ℝ}, 0 ≤ r → r < 1 → ∀ J : ℕ,
      ∑ j ∈ Finset.Icc 1 J, r ^ j ≤ r / (1 - r) := by
    intro r hr0 hr1 J
    have hbij : ∑ j ∈ Finset.Icc 1 J, r ^ j = r * ∑ i ∈ Finset.range J, r ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (· - 1) (· + 1)
        (fun j hj ↦ by simp at hj ⊢; omega) (fun i hi ↦ by simp at hi ⊢; omega)
        (fun j hj ↦ by simp at hj; omega) (fun _ _ ↦ by omega)
        (fun j hj ↦ ?_)
      conv_lhs => rw [← Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1, pow_succ']
    rw [hbij, sum_range_pow_eq (by linarith)]
    have hle : (r ^ J - 1) / (r - 1) ≤ 1 / (1 - r) := by
      rw [show (r ^ J - 1) / (r - 1) = (1 - r ^ J) / (1 - r) by
        field_simp [(sub_ne_zero.mpr (by linarith : r ≠ 1)),
          (sub_pos.mpr hr1).ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 J]) (by linarith)
    exact (mul_le_mul_of_nonneg_left hle hr0).trans_eq (mul_one_div r (1 - r))
  refine summable_of_sum_range_le
    (c := A / (2 * (A - 2)) + 1 / (2 * (Real.sqrt 2 - 1)))
    (fun k ↦ by
      change 0 ≤ 1 / weightQuot (dyadicSeq 2 A (nqStepD A₀) id) (k + 1)
      rw [weightQuot_dyadicSeq zero_lt_two hA_pos]
      exact div_nonneg zero_le_one (dyadicQuot_pos zero_lt_two hA_pos d id _).le)
    fun N ↦ ?_
  have hcongr : ∑ k ∈ Finset.range N, 1 / weightQuot (nqDyadicSeq A₀ A) (k + 1) =
      ∑ k ∈ Finset.Ioc 0 N, 1 / μ k := by
    have h := sum_Ico_succ_eq_sum_Ioc (fun k ↦ 1 / μ k) (Nat.zero_le N)
    rw [Finset.range_eq_Ico, ← h]
    exact Finset.sum_congr rfl fun k _ ↦ by
      change 1 / weightQuot (dyadicSeq 2 A (nqStepD A₀) id) (k + 1) = 1 / μ (k + 1)
      rw [weightQuot_dyadicSeq zero_lt_two hA_pos]
  rw [hcongr]
  have hN_le : N ≤ a (N + 1) :=
    (Nat.le_succ N).trans (le_dyadicA_of_one_le (c := id) hd (N + 1) (by omega))
  have hsub : ∑ k ∈ Finset.Ioc 0 N, 1 / μ k ≤ ∑ k ∈ Finset.Ioc 0 (a (N + 1)), 1 / μ k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hN_le) fun k _ _ ↦
      div_nonneg zero_le_one (dyadicQuot_pos zero_lt_two hA_pos d id k).le
  have hsplit0 : Finset.Ioc 0 (a (N + 1)) = insert 1 (Finset.Ioc 1 (a (N + 1))) := by
    have : 1 ≤ a (N + 1) :=
      (Nat.succ_pos N).trans_le (le_dyadicA_of_one_le (c := id) hd (N + 1) (by omega))
    ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [hsplit0, Finset.sum_insert (by simp)] at hsub
  have hg1 := hgeom_icc (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) N
  have hinv_lt : 1 / Real.sqrt 2 < 1 := (div_lt_one sqrt_two_pos).mpr one_lt_sqrt_two
  have hg2 := hgeom_icc (r := 1 / Real.sqrt 2) (by positivity) hinv_lt N
  have hc1 : (1 : ℝ) / μ 1 + (1 / (A - 2)) * ((1 / 2 : ℝ) / (1 - 1 / 2)) = A / (2 * (A - 2)) := by
    change (1 : ℝ) / 2 + _ = _; field_simp [(sub_pos.mpr hA2).ne']; ring
  have hc2 : (1 / 2 : ℝ) * ((1 / Real.sqrt 2) / (1 - 1 / Real.sqrt 2)) =
      1 / (2 * (Real.sqrt 2 - 1)) := by
    field_simp [sqrt_two_pos.ne', (sub_pos.mpr one_lt_sqrt_two).ne']
  have hm1 := mul_le_mul_of_nonneg_left hg1 (by positivity : 0 ≤ 1 / (A - 2))
  have hm2 := mul_le_mul_of_nonneg_left hg2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  linarith [hpart N]

/-! ### Construction 2: Quasianalytic Case (a) family (`qaCaseASeq`) -/

/-- Quasianalytic Case (a) dyadic weight sequence for `1 < A < 2`, with `d_j = j`, `c_j = j`, and
`μ_1 = 1`. -/
noncomputable def qaCaseASeq (A : ℝ) (j : ℕ) : ℝ :=
  dyadicSeq 1 A id id j

theorem qaCaseASeq_def (A : ℝ) (j : ℕ) :
    qaCaseASeq A j = dyadicSeq 1 A id id j := rfl

@[simp, grind =]
theorem qaCaseASeq_apply (A : ℝ) (j : ℕ) :
    qaCaseASeq A j = dyadicSeq 1 A id id j := rfl

/-- For `1 < A`, `qaCaseASeq A` belongs to `ℒ𝒞`. -/
theorem isLCWeightSeq_qaCaseASeq {A : ℝ} (hA : 1 < A) : IsLCWeightSeq (qaCaseASeq A) :=
  isLCWeightSeq_dyadicSeq id le_rfl hA fun _ hj ↦ hj

/-- For `1 < A`, `qaCaseASeq A` satisfies moderate growth `(mg)`. -/
theorem hasSeqModerateGrowth_qaCaseASeq {A : ℝ} (hA : 1 < A) :
    HasSeqModerateGrowth (qaCaseASeq A) :=
  hasSeqModerateGrowth_dyadicSeq le_rfl hA (fun _ hj ↦ hj) (fun _ hj ↦ hj)

/-- For `1 < A`, `qaCaseASeq A` satisfies `(β_3)`. -/
theorem hasBeta3_qaCaseASeq {A : ℝ} (hA : 1 < A) : HasBeta3 (qaCaseASeq A) :=
  hasBeta3_dyadicSeq le_rfl hA (fun _ hj ↦ hj) (fun _ hj ↦ hj)

/-- For `1 < A` and `2 ≤ ℓ`, `liminf_{k → +∞} μ_{ℓ k} / μ_k ≤ ℓ ^ schindlBeta` for
`qaCaseASeq A`. -/
theorem liminf_weightQuot_qaCaseASeq_le {A : ℝ} (hA : 1 < A) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Filter.liminf
        (fun k : ℕ ↦ ENNReal.ofReal
          (weightQuot (qaCaseASeq A) (ℓ * k) / weightQuot (qaCaseASeq A) k))
        atTop ≤
      ENNReal.ofReal ((ℓ : ℝ) ^ schindlBeta) :=
  liminf_weightQuot_dyadicSeq_le le_rfl hA (fun _ hj ↦ hj) (fun _ _ ↦ le_rfl) hℓ

/-- For `1 < A < A'`, `qaCaseASeq A'` and `qaCaseASeq A` have unbounded quotient ratios. -/
theorem exists_gt_weightQuot_div_qaCaseASeq {A A' : ℝ} (hA : 1 < A) (hAA' : A < A') (K : ℝ) :
    ∃ k ≥ 1, K < weightQuot (qaCaseASeq A') k / weightQuot (qaCaseASeq A) k :=
  exists_gt_weightQuot_div_dyadicSeq id zero_lt_one hA hAA' (fun _ hj ↦ hj) K

/-- For `1 < A < 2`, `qaCaseASeq A` is quasianalytic (`¬ IsNonQuasianalyticSeq`). -/
theorem isQuasianalyticSeq_qaCaseASeq {A : ℝ} (hA1 : 1 < A) (hA2 : A < 2) :
    IsQuasianalyticSeq (qaCaseASeq A) := by
  have hA_pos : 0 < A := zero_lt_one.trans hA1
  set q := 2 / A
  have hq1 : 1 < q := (one_lt_div hA_pos).mpr hA2
  set a := dyadicA id id
  set b := dyadicB id id
  set μ := dyadicQuot 1 A id id
  have hlb_rec : ∀ j ≥ 1, 1 ≤ ((a j : ℝ) / μ (a j)) * ((q ^ j - 1) / (q - 1)) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => simp [a, μ, div_self (sub_ne_zero.mpr hq1.ne')]
    | succ j hj ih =>
      have hqj_gt : 1 < q ^ j := one_lt_pow₀ hq1 (by omega)
      have hdiv_ge : (q - 1) / (q ^ j - 1) ≤ (a j : ℝ) / μ (a j) := by
        have hpos_den : 0 < (q ^ j - 1) / (q - 1) :=
          div_pos (sub_pos.mpr hqj_gt) (sub_pos.mpr hq1)
        have h := (div_le_iff₀ hpos_den).mpr ih
        rwa [one_div_div] at h
      dsimp only [a, μ] at ih ⊢
      have hf1 : 1 ≤ (2 : ℝ) ^ ((j : ℝ) / 2) := Real.one_le_rpow one_le_two (by positivity)
      have hf2 : 1 ≤ q ^ j := hqj_gt.le
      have hf3 : 1 ≤ ((q - 1) / (q ^ j - 1)) * ((q ^ (j + 1) - 1) / (q - 1)) := by
        have hrw : ((q - 1) / (q ^ j - 1)) * ((q ^ (j + 1) - 1) / (q - 1)) =
            (q ^ (j + 1) - 1) / (q ^ j - 1) := by
          field_simp [(sub_pos.mpr hq1).ne', (sub_pos.mpr hqj_gt).ne']
        rw [hrw, one_le_div (sub_pos.mpr hqj_gt)]
        exact sub_le_sub_right (pow_le_pow_right₀ hq1.le (Nat.le_succ j)) 1
      have hprod1 : 1 ≤ (2 : ℝ) ^ ((j : ℝ) / 2) * q ^ j := one_le_mul_of_one_le_of_one_le hf1 hf2
      have hprod2 : 1 ≤ ((dyadicA id id j : ℝ) / dyadicQuot 1 A id id (dyadicA id id j)) *
          ((q ^ (j + 1) - 1) / (q - 1)) :=
        hf3.trans (mul_le_mul_of_nonneg_right hdiv_ge
          (div_nonneg (sub_nonneg.mpr (one_lt_pow₀ hq1 (by omega)).le) (sub_pos.mpr hq1).le))
      change 1 ≤ (dyadicA id id (j + 1) : ℝ) / dyadicQuot 1 A id id (dyadicA id id (j + 1)) *
          ((q ^ (j + 1) - 1) / (q - 1))
      have hdiv_inv := dyadicQuot_dyadicA_succ_div_eq_inv id zero_lt_one hA_pos (fun _ hr ↦ hr) hj
      change (dyadicA id id (j + 1) : ℝ) / dyadicQuot 1 A id id (dyadicA id id (j + 1)) =
          (2 : ℝ) ^ ((j : ℝ) / 2) * (2 / A) ^ j *
            ((dyadicA id id j : ℝ) / dyadicQuot 1 A id id (dyadicA id id j)) at hdiv_inv
      rw [hdiv_inv]
      simpa only [mul_assoc] using one_le_mul_of_one_le_of_one_le hprod1 hprod2
  rw [isQuasianalyticSeq_iff, isNonQuasianalyticSeq_iff]
  have hcongr : (fun k : ℕ ↦ 1 / weightQuot (qaCaseASeq A) (k + 1)) =
      fun k : ℕ ↦ (1 / μ (k + 1)) := by
    ext k
    change 1 / weightQuot (dyadicSeq 1 A id id) (k + 1) = 1 / μ (k + 1)
    rw [weightQuot_dyadicSeq zero_lt_one hA_pos]
  rw [hcongr]
  refine not_summable_of_Ioc_sum_ge (g := fun k ↦ 1 / μ k) (u := a) (v := b) (δ := 1 / A)
    (by positivity) 1 ?_
  intro j hj
  refine ⟨le_dyadicA_of_one_le (fun _ hr ↦ hr) j hj, dyadicA_le_dyadicB id id j, ?_⟩
  change 1 / A ≤ ∑ k ∈ Finset.Ioc (dyadicA id id j) (dyadicB id id j), 1 / dyadicQuot 1 A id id k
  have hsum := sum_Ioc_dyadicA_dyadicB_eq id zero_lt_one hA_pos (fun _ hr ↦ hr) hj
  change ∑ k ∈ Finset.Ioc (dyadicA id id j) (dyadicB id id j), 1 / dyadicQuot 1 A id id k =
      ((dyadicA id id j : ℝ) / (A * dyadicQuot 1 A id id (dyadicA id id j))) *
        ∑ i ∈ Finset.range j, (2 / A) ^ i at hsum
  rw [hsum, sum_range_pow_eq hq1.ne']
  have hrw : ((dyadicA id id j : ℝ) / (A * dyadicQuot 1 A id id (dyadicA id id j))) *
        (((2 / A) ^ j - 1) / (2 / A - 1)) =
      (1 / A) * (((dyadicA id id j : ℝ) / dyadicQuot 1 A id id (dyadicA id id j)) *
        ((q ^ j - 1) / (q - 1))) := by
    dsimp only [q]; ring
  rw [hrw]
  simpa using mul_le_mul_of_nonneg_left (hlb_rec j hj) (by positivity : 0 ≤ 1 / A)

/-- For `1 < A < 2`, `weightQuot (qaCaseASeq A) k / k → 0` as `k → +∞`. -/
theorem tendsto_weightQuot_div_qaCaseASeq {A : ℝ} (hA1 : 1 < A) (hA2 : A < 2) :
    Tendsto (fun k : ℕ ↦ weightQuot (qaCaseASeq A) k / (k : ℝ)) atTop (𝓝 0) := by
  have hA_pos : 0 < A := zero_lt_one.trans hA1
  set a := dyadicA id id
  set μ := dyadicQuot 1 A id id
  have haj_ub : ∀ j ≥ 1, μ (a j) / (a j : ℝ) ≤ (1 / Real.sqrt 2) ^ (j - 1) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => simp [a, μ]
    | succ j hj ih =>
      have h1 := dyadicQuot_dyadicA_succ_div 1 A id id hj
      have h2 := dyadicQuot_dyadicB_div 1 A id (fun _ hr ↦ hr) hj
      change dyadicQuot 1 A id id (dyadicB id id j) / (dyadicB id id j : ℝ) =
          (A / 2) ^ j * (dyadicQuot 1 A id id (dyadicA id id j) / (dyadicA id id j : ℝ)) at h2
      dsimp only [a, μ] at ih ⊢
      rw [h1, h2, id_eq, Nat.add_sub_cancel]
      have hpowA : (A / 2) ^ j ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
      have hpow2 : 1 / (2 : ℝ) ^ ((j : ℝ) / 2) ≤ 1 / Real.sqrt 2 := by
        rw [Real.sqrt_eq_rpow]
        exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos zero_lt_two _)
          (Real.rpow_le_rpow_of_exponent_le one_le_two
            (by have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj; linarith))
      have hnn : 0 ≤ μ (a j) / (a j : ℝ) :=
        div_nonneg (dyadicQuot_pos zero_lt_one hA_pos id id _).le (Nat.cast_nonneg _)
      calc
        (1 / (2 : ℝ) ^ ((j : ℝ) / 2)) * ((A / 2) ^ j * (μ (a j) / (a j : ℝ)))
            ≤ (1 / Real.sqrt 2) * (1 * (1 / Real.sqrt 2) ^ (j - 1)) :=
              mul_le_mul hpow2 (mul_le_mul hpowA ih hnn zero_le_one)
                (mul_nonneg (pow_nonneg (by positivity) j) hnn) (by positivity)
        _ = (1 / Real.sqrt 2) ^ j := by
              rw [one_mul, ← pow_succ', Nat.sub_add_cancel hj]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_sqrt_two).eventually_gt_atTop
    (A / ε)).exists
  refine ⟨a (m + 2), fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := by
    have h2 : a 2 ≤ a (m + 2) :=
      monotoneOn_dyadicA id id (Set.mem_Ici.mpr (by omega))
        (Set.mem_Ici.mpr (by omega)) (by omega)
    have ha2 : 2 ≤ a 2 := by
      change 2 ≤ dyadicA id id 2
      rw [dyadicA_add_two, dyadicA_one]; norm_num
    exact (ha2.trans h2).trans hk
  obtain ⟨j, hj1, hk_mem⟩ := exists_mem_Ioc_dyadicA (d := id) (c := id) (fun _ hr ↦ hr) hk2
  have hmj : m + 1 ≤ j := by
    by_contra hlt; push Not at hlt
    have hle : a (j + 1) ≤ a (m + 1) :=
      monotoneOn_dyadicA id id (Set.mem_Ici.mpr (by omega))
        (Set.mem_Ici.mpr (by omega)) (by omega)
    have hbd : dyadicB id id (m + 1) < a (m + 2) := by
      dsimp only [a]
      rw [dyadicA_succ_eq_two_pow_mul_dyadicB id id (by omega), id_eq]
      have h2 : 2 ≤ 2 ^ (m + 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m + 1)
      nlinarith [dyadicB_pos id id (m + 1)]
    have hlt_a : a (m + 1) < a (m + 2) := (dyadicA_le_dyadicB id id (m + 1)).trans_lt hbd
    have h1 : a (j + 1) < a (m + 2) := hle.trans_lt hlt_a
    have h2 : a (m + 2) ≤ k := hk
    have h3 : k ≤ a (j + 1) := hk_mem.2
    exact absurd (h2.trans h3) (not_le_of_gt h1)
  have hub : weightQuot (qaCaseASeq A) k / (k : ℝ) ≤ A * (1 / Real.sqrt 2) ^ (j - 1) := by
    change weightQuot (dyadicSeq 1 A id id) k / (k : ℝ) ≤ _
    rw [weightQuot_dyadicSeq zero_lt_one hA_pos]
    exact (dyadicQuot_div_le_of_le_two id zero_lt_one hA1 hA2.le (fun _ hr ↦ hr) hj1
      ⟨hk_mem.1.le, hk_mem.2⟩).trans (mul_le_mul_of_nonneg_left (haj_ub j hj1) hA_pos.le)
  have hpow_le : (1 / Real.sqrt 2) ^ (j - 1) ≤ (1 / Real.sqrt 2) ^ m := by
    have hinv_le : 1 / Real.sqrt 2 ≤ 1 := (div_le_one sqrt_two_pos).mpr one_lt_sqrt_two.le
    exact pow_le_pow_of_le_one (by positivity) hinv_le (by omega)
  have hlt : A * (1 / Real.sqrt 2) ^ m < ε := by
    rw [one_div_pow, mul_one_div, div_lt_iff₀ (pow_pos sqrt_two_pos m)]
    exact ((div_lt_iff₀ hε).mp hm).trans_eq (mul_comm _ _)
  have hnn : 0 ≤ weightQuot (qaCaseASeq A) k / (k : ℝ) := by
    change 0 ≤ weightQuot (dyadicSeq 1 A id id) k / (k : ℝ)
    rw [weightQuot_dyadicSeq zero_lt_one hA_pos]
    exact div_nonneg (dyadicQuot_pos zero_lt_one hA_pos id id k).le (Nat.cast_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hub.trans_lt ((mul_le_mul_of_nonneg_left hpow_le hA_pos.le).trans_lt hlt)

/-! ### Construction 3: Quasianalytic Case (b) sequence (`qaCaseBD`, `qaCaseBC`, `qaCaseBSeq`) -/

private lemma dyadicA_congr {d₁ c₁ d₂ c₂ : ℕ → ℕ} :
    ∀ n, (∀ r < n, d₁ r = d₂ r ∧ c₁ r = c₂ r) → dyadicA d₁ c₁ n = dyadicA d₂ c₂ n
  | 0, _ => rfl
  | 1, _ => rfl
  | j + 2, h => by
    have h1 := h (j + 1) (by omega)
    rw [dyadicA_add_two, dyadicA_add_two, h1.1, h1.2,
      dyadicA_congr (j + 1) fun r hr ↦ h r (by omega)]

private lemma dyadicB_congr {d₁ c₁ d₂ c₂ : ℕ → ℕ} {j : ℕ}
    (h : ∀ r ≤ j, d₁ r = d₂ r ∧ c₁ r = c₂ r) : dyadicB d₁ c₁ j = dyadicB d₂ c₂ j := by
  rw [dyadicB_apply, dyadicB_apply, (h j le_rfl).1,
    dyadicA_congr j fun r hr ↦ h r hr.le]

private lemma dyadicQuot_dyadicA_congr (μ₁ A : ℝ) {d₁ c₁ d₂ c₂ : ℕ → ℕ} {j : ℕ} (hj : 1 ≤ j)
    (h : ∀ r < j, d₁ r = d₂ r ∧ c₁ r = c₂ r) :
    dyadicQuot μ₁ A d₁ c₁ (dyadicA d₁ c₁ j) = dyadicQuot μ₁ A d₂ c₂ (dyadicA d₂ c₂ j) := by
  have hA_eq : dyadicA d₁ c₁ j = dyadicA d₂ c₂ j := dyadicA_congr j h
  have hstep : ∀ m < dyadicA d₁ c₁ j, stepFactor A d₁ c₁ m = stepFactor A d₂ c₂ m := by
    intro m hm
    rw [stepFactor_def, stepFactor_def]
    have heq : (∃ i ∈ Finset.Icc 1 m, dyadicA d₁ c₁ i ≤ m ∧ m < dyadicB d₁ c₁ i) ↔
        ∃ i ∈ Finset.Icc 1 m, dyadicA d₂ c₂ i ≤ m ∧ m < dyadicB d₂ c₂ i := by
      constructor <;> rintro ⟨i, hi, hiA, hiB⟩
      · have hij : i < j := by
          by_contra hge; push Not at hge
          have hle := monotoneOn_dyadicA d₁ c₁ (Set.mem_Ici.mpr hj)
            (Set.mem_Ici.mpr (hj.trans hge)) hge
          omega
        refine ⟨i, hi, ?_, ?_⟩
        · rwa [← dyadicA_congr i fun r hr ↦ h r (hr.trans hij)]
        · rwa [← dyadicB_congr fun r hr ↦ h r (hr.trans_lt hij)]
      · have hij : i < j := by
          by_contra hge; push Not at hge
          have hle := monotoneOn_dyadicA d₂ c₂ (Set.mem_Ici.mpr hj)
            (Set.mem_Ici.mpr (hj.trans hge)) hge
          omega
        refine ⟨i, hi, ?_, ?_⟩
        · rwa [dyadicA_congr i fun r hr ↦ h r (hr.trans hij)]
        · rwa [dyadicB_congr fun r hr ↦ h r (hr.trans_lt hij)]
    simp only [heq]
  have hq : ∀ k ≤ dyadicA d₁ c₁ j, dyadicQuot μ₁ A d₁ c₁ k = dyadicQuot μ₁ A d₂ c₂ k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rcases k with _ | m
      · rfl
      · rw [dyadicQuot_add_two, dyadicQuot_add_two, hstep (m + 1) (by omega), ih (by omega)]
  rw [← hA_eq]
  exact hq _ le_rfl

/-- Recursive block-exponent pair `(d_j, c_j)` for quasianalytic Case (b), with base case
`(d_0, c_0) = (0, 0)`, `(d_1, c_1) = (1, 1)`, and for `j ≥ 2`, `d_j` chosen so that
`μ_{b_j} / b_j ≥ 6 * log(j + 1) * (√2 ^ j + 1)` and `c_j` chosen so that
`(μ_{b_j} / b_j) / (j * log(j + 1)) + 1 ≤ √2 ^ (c_j - 1) ≤ (μ_{b_j} / b_j) / log(j + 1)`. -/
noncomputable def qaCaseBDC : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (1, 1)
  | j + 2 =>
    let dPrev := fun r ↦ if r < j + 2 then (qaCaseBDC r).1 else 0
    let cPrev := fun r ↦ if r < j + 2 then (qaCaseBDC r).2 else 0
    let aj := dyadicA dPrev cPrev (j + 2)
    let μaj := dyadicQuot 4 4 dPrev cPrev aj
    let target := 6 * Real.log ((j + 2 : ℝ) + 1) * ((Real.sqrt 2) ^ (j + 2) + 1) *
      ((aj : ℝ) / μaj)
    let dj := max 1 ⌈Real.log target / Real.log 2⌉₊
    let bj := 2 ^ dj * aj
    let μbj := (4 : ℝ) ^ dj * μaj
    let cj := max (j + 2) (1 + ⌊Real.log ((μbj / (bj : ℝ)) / Real.log ((j + 2 : ℝ) + 1)) /
      Real.log (Real.sqrt 2)⌋₊)
    (dj, cj)

/-- First dyadic block exponent `d_j` for quasianalytic Case (b). -/
noncomputable def qaCaseBD (j : ℕ) : ℕ := (qaCaseBDC j).1

/-- Second dyadic block exponent `c_j` for quasianalytic Case (b). -/
noncomputable def qaCaseBC (j : ℕ) : ℕ := (qaCaseBDC j).2

theorem qaCaseBD_def (j : ℕ) : qaCaseBD j = (qaCaseBDC j).1 := rfl
theorem qaCaseBC_def (j : ℕ) : qaCaseBC j = (qaCaseBDC j).2 := rfl

@[simp, grind =] theorem qaCaseBD_zero : qaCaseBD 0 = 0 := by simp [qaCaseBD_def, qaCaseBDC]
@[simp, grind =] theorem qaCaseBC_zero : qaCaseBC 0 = 0 := by simp [qaCaseBC_def, qaCaseBDC]
@[simp, grind =] theorem qaCaseBD_one : qaCaseBD 1 = 1 := by simp [qaCaseBD_def, qaCaseBDC]
@[simp, grind =] theorem qaCaseBC_one : qaCaseBC 1 = 1 := by simp [qaCaseBC_def, qaCaseBDC]

/-- For `j ≥ 1`, `1 ≤ qaCaseBD j`. -/
theorem one_le_qaCaseBD : ∀ {j : ℕ}, 1 ≤ j → 1 ≤ qaCaseBD j
  | 1, _ => by simp
  | j + 2, _ => by
    change 1 ≤ (qaCaseBDC (j + 2)).1
    unfold qaCaseBDC
    exact le_max_left _ _

/-- For `j ≥ 1`, `j ≤ qaCaseBC j`. -/
theorem le_qaCaseBC : ∀ {j : ℕ}, 1 ≤ j → j ≤ qaCaseBC j
  | 1, _ => by simp
  | j + 2, _ => by
    change j + 2 ≤ (qaCaseBDC (j + 2)).2
    unfold qaCaseBDC
    exact le_max_left _ _

private lemma qaCaseB_step_eval (m : ℕ) :
    let j := m + 2
    let aj := dyadicA qaCaseBD qaCaseBC j
    let μaj := dyadicQuot 4 4 qaCaseBD qaCaseBC aj
    let bj := dyadicB qaCaseBD qaCaseBC j
    let μbj := dyadicQuot 4 4 qaCaseBD qaCaseBC bj
    let target := 6 * Real.log ((j : ℝ) + 1) * ((Real.sqrt 2) ^ j + 1) * ((aj : ℝ) / μaj)
    qaCaseBD j = max 1 ⌈Real.log target / Real.log 2⌉₊ ∧
      qaCaseBC j = max j (1 + ⌊Real.log ((μbj / (bj : ℝ)) / Real.log ((j : ℝ) + 1)) /
        Real.log (Real.sqrt 2)⌋₊) := by
  intro j aj μaj bj μbj target
  set dPrev : ℕ → ℕ := fun r ↦ if r < j then qaCaseBD r else 0
  set cPrev : ℕ → ℕ := fun r ↦ if r < j then qaCaseBC r else 0
  have hcongr_lt : ∀ r < j, dPrev r = qaCaseBD r ∧ cPrev r = qaCaseBC r := fun r hr ↦
    ⟨ite_eq_left_of_eq_true _ _ (eq_true hr), ite_eq_left_of_eq_true _ _ (eq_true hr)⟩
  have hA_eq : dyadicA dPrev cPrev j = aj := dyadicA_congr j hcongr_lt
  have hq_eq : dyadicQuot 4 4 dPrev cPrev (dyadicA dPrev cPrev j) = μaj :=
    dyadicQuot_dyadicA_congr 4 4 (by omega : 1 ≤ j) hcongr_lt
  have hdj_eq : qaCaseBD j = max 1 ⌈Real.log target / Real.log 2⌉₊ := by
    change (qaCaseBDC (m + 2)).1 = _
    rw [qaCaseBDC]
    dsimp only
    rw [show (m : ℝ) + 2 + 1 = ((j : ℕ) : ℝ) + 1 by dsimp [j]; push_cast; ring]
    change max 1 ⌈Real.log (6 * Real.log ((j : ℝ) + 1) * ((Real.sqrt 2) ^ j + 1) *
      ((dyadicA dPrev cPrev j : ℝ) / dyadicQuot 4 4 dPrev cPrev (dyadicA dPrev cPrev j))) /
      Real.log 2⌉₊ = _
    rw [hq_eq, hA_eq]
  have hbj_eq : 2 ^ qaCaseBD j * aj = bj := (dyadicB_apply _ _ _).symm
  have hμbj_eq : (4 : ℝ) ^ qaCaseBD j * μaj = μbj := by
    dsimp [μbj, μaj, aj]; rw [dyadicQuot_dyadicB 4 4 (fun _ hr ↦ one_le_qaCaseBD hr) (by omega)]
  refine ⟨hdj_eq, ?_⟩
  change (qaCaseBDC (m + 2)).2 = _
  rw [qaCaseBDC]
  dsimp only
  rw [show (m : ℝ) + 2 + 1 = ((j : ℕ) : ℝ) + 1 by dsimp [j]; push_cast; ring]
  change max j (1 + ⌊Real.log (((4 : ℝ) ^ (max 1 ⌈Real.log (6 * Real.log ((j : ℝ) + 1) *
    ((Real.sqrt 2) ^ j + 1) * ((dyadicA dPrev cPrev j : ℝ) /
      dyadicQuot 4 4 dPrev cPrev (dyadicA dPrev cPrev j))) / Real.log 2⌉₊) *
    dyadicQuot 4 4 dPrev cPrev (dyadicA dPrev cPrev j)) /
    ((2 ^ (max 1 ⌈Real.log (6 * Real.log ((j : ℝ) + 1) * ((Real.sqrt 2) ^ j + 1) *
      ((dyadicA dPrev cPrev j : ℝ) /
        dyadicQuot 4 4 dPrev cPrev (dyadicA dPrev cPrev j))) / Real.log 2⌉₊) *
      dyadicA dPrev cPrev j : ℕ) : ℝ) / Real.log ((j : ℝ) + 1)) / Real.log (Real.sqrt 2)⌋₊) = _
  rw [hq_eq, hA_eq, show max 1 ⌈Real.log (6 * Real.log ((j : ℝ) + 1) * ((Real.sqrt 2) ^ j + 1) *
    ((aj : ℝ) / μaj)) / Real.log 2⌉₊ = qaCaseBD j from hdj_eq.symm, hbj_eq, hμbj_eq]

private lemma qaCaseB_bounds {j : ℕ} (hj : 2 ≤ j) :
    let bj := dyadicB qaCaseBD qaCaseBC j
    let μbj := dyadicQuot 4 4 qaCaseBD qaCaseBC bj
    (Real.sqrt 2) ^ (qaCaseBC j - 1) * Real.log ((j : ℝ) + 1) ≤ μbj / (bj : ℝ) ∧
      (μbj / (bj : ℝ)) / ((j : ℝ) * Real.log ((j : ℝ) + 1)) + 1 ≤
        (Real.sqrt 2) ^ (qaCaseBC j - 1) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hj
  have hj_eq : j = m + 2 := by omega
  obtain ⟨hdj, hcj⟩ := qaCaseB_step_eval m
  rw [← hj_eq] at hdj hcj
  set aj := dyadicA qaCaseBD qaCaseBC j
  set μaj := dyadicQuot 4 4 qaCaseBD qaCaseBC aj
  set bj := dyadicB qaCaseBD qaCaseBC j
  set μbj := dyadicQuot 4 4 qaCaseBD qaCaseBC bj
  have hAj_pos : (0 : ℝ) < (aj : ℝ) := Nat.cast_pos.mpr (dyadicA_pos _ _ j)
  have hμaj_pos : 0 < μaj := dyadicQuot_pos (by norm_num) (by norm_num) _ _ aj
  have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hlogj_pos : 0 < Real.log ((j : ℝ) + 1) := Real.log_pos (by linarith)
  have htarget_pos : 0 < 6 * Real.log ((j : ℝ) + 1) * ((Real.sqrt 2) ^ j + 1) *
      ((aj : ℝ) / μaj) := by positivity
  have hpow2 : 6 * Real.log ((j : ℝ) + 1) * ((Real.sqrt 2) ^ j + 1) * ((aj : ℝ) / μaj) ≤
      (2 : ℝ) ^ qaCaseBD j :=
    le_pow_of_ceil_div_log_le one_lt_two htarget_pos (hdj ▸ le_max_right 1 _ : _ ≤ qaCaseBD j)
  have hBval_eq : μbj / (bj : ℝ) = (2 : ℝ) ^ qaCaseBD j * (μaj / (aj : ℝ)) := by
    change dyadicQuot 4 4 qaCaseBD qaCaseBC (dyadicB qaCaseBD qaCaseBC j) /
        (dyadicB qaCaseBD qaCaseBC j : ℝ) =
      (2 : ℝ) ^ qaCaseBD j * (dyadicQuot 4 4 qaCaseBD qaCaseBC (dyadicA qaCaseBD qaCaseBC j) /
        (dyadicA qaCaseBD qaCaseBC j : ℝ))
    rw [dyadicQuot_dyadicB_div 4 4 qaCaseBC (fun _ hr ↦ one_le_qaCaseBD hr) (by omega)]
    norm_num
  have hBval_lb : 6 * Real.log ((j : ℝ) + 1) * ((Real.sqrt 2) ^ j + 1) ≤ μbj / (bj : ℝ) := by
    rw [hBval_eq]
    have hmul := mul_le_mul_of_nonneg_right hpow2 (div_nonneg hμaj_pos.le hAj_pos.le)
    refine hmul.trans' (le_of_eq ?_)
    field_simp [hAj_pos.ne', hμaj_pos.ne']
  set W := (μbj / (bj : ℝ)) / Real.log ((j : ℝ) + 1)
  have hW_ge_6 : 6 * ((Real.sqrt 2) ^ j + 1) ≤ W :=
    (le_div_iff₀ hlogj_pos).mpr (by nlinarith)
  have hW_ge_sq : (Real.sqrt 2) ^ j ≤ W := by
    have : 0 ≤ (Real.sqrt 2) ^ j := pow_nonneg sqrt_two_pos.le j
    linarith
  have hW_ge1 : 1 ≤ W := by linarith [pow_pos sqrt_two_pos j]
  have hj_le_floor : j ≤ ⌊Real.log W / Real.log (Real.sqrt 2)⌋₊ :=
    le_floor_div_log_of_pow_le one_lt_sqrt_two hW_ge_sq
  have hcj_eq : qaCaseBC j - 1 = ⌊Real.log W / Real.log (Real.sqrt 2)⌋₊ := by
    have hmax : max j (1 + ⌊Real.log W / Real.log (Real.sqrt 2)⌋₊) =
        1 + ⌊Real.log W / Real.log (Real.sqrt 2)⌋₊ :=
      max_eq_right (by omega)
    rw [hcj, hmax]; omega
  obtain ⟨hfl_lb, hfl_ub⟩ := pow_floor_div_log_bounds one_lt_sqrt_two hW_ge1
  rw [← hcj_eq] at hfl_lb hfl_ub
  refine ⟨(le_div_iff₀ hlogj_pos).mp hfl_ub, ?_⟩
  have hstep1 : W / Real.sqrt 2 = (μbj / (bj : ℝ)) / (Real.sqrt 2 * Real.log ((j : ℝ) + 1)) := by
    dsimp [W]; rw [div_div, mul_comm (Real.log ((j : ℝ) + 1)) (Real.sqrt 2)]
  have hW_6 : 6 ≤ W := by linarith [pow_pos sqrt_two_pos j]
  have hsq_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hdiff_lb : 1 / 6 ≤ 1 / Real.sqrt 2 - 1 / (j : ℝ) := by
    have h1 : (2 : ℝ) / 3 ≤ 1 / Real.sqrt 2 :=
      (one_div_le_one_div_of_le sqrt_two_pos hsq_lt.le).trans_eq' (by norm_num)
    have h2 : 1 / (j : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hj2
    linarith
  have hmain_ineq :
      (μbj / (bj : ℝ)) / ((j : ℝ) * Real.log ((j : ℝ) + 1)) + 1 ≤ W / Real.sqrt 2 := by
    rw [hstep1]
    have hmul := mul_le_mul_of_nonneg_left hdiff_lb (by linarith : 0 ≤ W)
    have hW1 : 1 ≤ W * (1 / Real.sqrt 2 - 1 / (j : ℝ)) := by linarith
    have heq : W * (1 / Real.sqrt 2 - 1 / (j : ℝ)) =
        (μbj / (bj : ℝ)) / (Real.sqrt 2 * Real.log ((j : ℝ) + 1)) -
          (μbj / (bj : ℝ)) / ((j : ℝ) * Real.log ((j : ℝ) + 1)) := by
      dsimp [W]; field_simp [sqrt_two_pos.ne', hlogj_pos.ne', (show (j : ℝ) ≠ 0 by positivity)]
    linarith
  exact hmain_ineq.trans hfl_lb

/-- Quasianalytic Case (b) dyadic weight sequence `M_j` with `μ_1 = 4` and `A = 4`. -/
noncomputable def qaCaseBSeq (j : ℕ) : ℝ :=
  dyadicSeq 4 4 qaCaseBD qaCaseBC j

theorem qaCaseBSeq_def (j : ℕ) : qaCaseBSeq j = dyadicSeq 4 4 qaCaseBD qaCaseBC j := rfl
@[simp, grind =]
theorem qaCaseBSeq_apply (j : ℕ) : qaCaseBSeq j = dyadicSeq 4 4 qaCaseBD qaCaseBC j := rfl

/-- `qaCaseBSeq` belongs to `ℒ𝒞`. -/
theorem isLCWeightSeq_qaCaseBSeq : IsLCWeightSeq qaCaseBSeq :=
  isLCWeightSeq_dyadicSeq qaCaseBC (by norm_num) (by norm_num) fun _ hj ↦ one_le_qaCaseBD hj

/-- `qaCaseBSeq` satisfies moderate growth `(mg)`. -/
theorem hasSeqModerateGrowth_qaCaseBSeq : HasSeqModerateGrowth qaCaseBSeq :=
  hasSeqModerateGrowth_dyadicSeq (by norm_num) (by norm_num)
    (fun _ hj ↦ one_le_qaCaseBD hj) (fun _ hj ↦ le_trans hj (le_qaCaseBC hj |>.trans' le_rfl))

/-- `qaCaseBSeq` satisfies `(β_3)`. -/
theorem hasBeta3_qaCaseBSeq : HasBeta3 qaCaseBSeq :=
  hasBeta3_dyadicSeq (by norm_num) (by norm_num)
    (fun _ hj ↦ one_le_qaCaseBD hj) (fun _ hj ↦ hj.trans (le_qaCaseBC hj))

/-- For every `ℓ ≥ 2`, `liminf_{k → +∞} μ_{ℓ k} / μ_k ≤ ℓ ^ schindlBeta` for `qaCaseBSeq`. -/
theorem liminf_weightQuot_qaCaseBSeq_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Filter.liminf
        (fun k : ℕ ↦ ENNReal.ofReal (weightQuot qaCaseBSeq (ℓ * k) / weightQuot qaCaseBSeq k))
        atTop ≤
      ENNReal.ofReal ((ℓ : ℝ) ^ schindlBeta) :=
  liminf_weightQuot_dyadicSeq_le (by norm_num) (by norm_num) (fun _ hj ↦ one_le_qaCaseBD hj)
    (fun _ hj ↦ le_qaCaseBC hj) hℓ

/-- `qaCaseBSeq` is quasianalytic (`¬ IsNonQuasianalyticSeq`). -/
theorem isQuasianalyticSeq_qaCaseBSeq : IsQuasianalyticSeq qaCaseBSeq := by
  set a := dyadicA qaCaseBD qaCaseBC
  set b := dyadicB qaCaseBD qaCaseBC
  set μ := dyadicQuot 4 4 qaCaseBD qaCaseBC
  have hcongr : (fun k : ℕ ↦ 1 / weightQuot qaCaseBSeq (k + 1)) =
      fun k : ℕ ↦ (1 / μ (k + 1)) := by
    ext k
    change 1 / weightQuot (dyadicSeq 4 4 qaCaseBD qaCaseBC) (k + 1) = 1 / μ (k + 1)
    rw [weightQuot_dyadicSeq (by norm_num) (by norm_num)]
  rw [isQuasianalyticSeq_iff, isNonQuasianalyticSeq_iff, hcongr]
  have hsub_pos : 0 < Real.sqrt 2 - 1 := sub_pos.mpr one_lt_sqrt_two
  have hterm_ge : ∀ j : ℕ, 2 ≤ j →
      (1 / (Real.sqrt 2 - 1)) * (1 / ((j : ℝ) * Real.log ((j : ℝ) + 1))) ≤
        ∑ k ∈ Finset.Ioc (b j) (a (j + 1)), 1 / μ k := by
    intro j hj
    have hbj_pos : (0 : ℝ) < (b j : ℝ) := Nat.cast_pos.mpr (dyadicB_pos _ _ j)
    have hμbj_pos : 0 < μ (b j) := dyadicQuot_pos (by norm_num) (by norm_num) _ _ (b j)
    have hcj1 : 1 ≤ qaCaseBC j := (by omega : 1 ≤ j).trans (le_qaCaseBC (by omega))
    dsimp only [a, b, μ]
    have hsum := sum_Ioc_dyadicB_dyadicA_succ_ge 4 4 qaCaseBD qaCaseBC (by norm_num) (by norm_num)
      (by omega : 1 ≤ j) hcj1
    have hb2 := (qaCaseB_bounds hj).2
    have hlogj_pos : 0 < Real.log ((j : ℝ) + 1) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < j + 1))
    have hmul : (μ (b j) / (b j : ℝ)) / ((j : ℝ) * Real.log ((j : ℝ) + 1)) ≤
        (Real.sqrt 2) ^ (qaCaseBC j - 1) - 1 := by linarith
    have hdiv := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmul hsub_pos.le)
      (div_nonneg hbj_pos.le hμbj_pos.le)
    refine hsum.trans' (hdiv.trans_eq' ?_)
    field_simp [hbj_pos.ne', hμbj_pos.ne', hsub_pos.ne', (show (j : ℝ) ≠ 0 by positivity),
      hlogj_pos.ne']
  intro hs
  have hs_shift : Summable (fun k : ℕ ↦ 1 / μ k) := (summable_nat_add_iff 1).mp hs
  have hsum_log :
      Summable (fun j : ℕ ↦ 1 / (((j + 2 : ℕ) : ℝ) * Real.log (((j + 2 : ℕ) : ℝ) + 1))) := by
    have hsub : ∀ N : ℕ,
        (1 / (Real.sqrt 2 - 1)) * ∑ j ∈ Finset.range N,
          1 / (((j + 2 : ℕ) : ℝ) * Real.log (((j + 2 : ℕ) : ℝ) + 1)) ≤
          ∑ k ∈ Finset.Ioc (b 2) (a (N + 2)), 1 / μ k := by
      intro N
      induction N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
        exact Finset.sum_nonneg fun k _ ↦
          div_nonneg zero_le_one (dyadicQuot_pos (by norm_num) (by norm_num) _ _ k).le
      | succ N ih =>
        rw [Finset.sum_range_succ, mul_add]
        rcases N with _ | N
        · simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add]
          simpa using hterm_ge 2 (by omega)
        · have h1 : b 2 ≤ a (N + 3) := by
            dsimp only [a, b]
            exact (dyadicB_le_dyadicA_succ qaCaseBD qaCaseBC (by omega : 1 ≤ 2)).trans
              (monotoneOn_dyadicA qaCaseBD qaCaseBC (Set.mem_Ici.mpr (by omega))
                (Set.mem_Ici.mpr (by omega)) (by omega : 3 ≤ N + 3))
          have h2 : a (N + 3) ≤ b (N + 3) := dyadicA_le_dyadicB _ _ _
          have h3 : b (N + 3) ≤ a (N + 4) := dyadicB_le_dyadicA_succ _ _ (by omega)
          have hunion1 : Finset.Ioc (b 2) (a (N + 4)) =
              Finset.Ioc (b 2) (a (N + 3)) ∪ Finset.Ioc (a (N + 3)) (a (N + 4)) := by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
          have hunion2 : Finset.Ioc (a (N + 3)) (a (N + 4)) =
              Finset.Ioc (a (N + 3)) (b (N + 3)) ∪ Finset.Ioc (b (N + 3)) (a (N + 4)) := by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
          rw [hunion1, Finset.sum_union (Finset.disjoint_left.mpr fun k ha hb ↦ by
              simp at ha hb; omega),
            hunion2, Finset.sum_union (Finset.disjoint_left.mpr fun k ha hb ↦ by
              simp at ha hb; omega)]
          have hnonneg : 0 ≤ ∑ k ∈ Finset.Ioc (a (N + 3)) (b (N + 3)), 1 / μ k :=
            Finset.sum_nonneg fun k _ ↦
              div_nonneg zero_le_one (dyadicQuot_pos (by norm_num) (by norm_num) _ _ k).le
          linarith [hterm_ge (N + 3) (by omega)]
    refine summable_of_sum_range_le (c := (Real.sqrt 2 - 1) * ∑' k : ℕ, 1 / μ k)
      (fun j ↦ div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (j + 2) + 1))))) fun N ↦ ?_
    have hle_tsum : ∑ k ∈ Finset.Ioc (b 2) (a (N + 2)), 1 / μ k ≤ ∑' k : ℕ, 1 / μ k :=
      hs_shift.sum_le_tsum _ fun k _ ↦
        div_nonneg zero_le_one (dyadicQuot_pos (by norm_num) (by norm_num) _ _ k).le
    have hmul := mul_le_mul_of_nonneg_left ((hsub N).trans hle_tsum) hsub_pos.le
    rw [← mul_assoc, mul_one_div_cancel hsub_pos.ne', one_mul] at hmul
    exact hmul
  have hcond : ∀ k : ℕ,
      (1 / (2 * Real.log 2)) * (1 / ((k + 2 : ℕ) : ℝ)) ≤
        ∑ j ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1)) : Finset ℕ),
          1 / ((j : ℝ) * Real.log ((j : ℝ) + 1)) := by
    intro k
    have hj_ub : ∀ j ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1)) : Finset ℕ),
        1 / ((2 ^ (k + 1) : ℕ) * (((k + 2 : ℕ) : ℝ) * Real.log 2)) ≤
          1 / ((j : ℝ) * Real.log ((j : ℝ) + 1)) := by
      intro j hj
      have hj' := Finset.mem_Ioc.mp hj
      have hj1 : 1 ≤ j := (Nat.one_le_pow k 2 (by decide)).trans hj'.1.le
      have hlog_pos : 0 < Real.log ((j : ℝ) + 1) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < j + 1))
      have hle_pow : (j : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 2) := by
        have : j + 1 ≤ 2 ^ (k + 2) := by
          have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
          rw [pow_succ' 2 (k + 1)]; omega
        exact_mod_cast this
      have hlog_le : Real.log ((j : ℝ) + 1) ≤ ((k + 2 : ℕ) : ℝ) * Real.log 2 := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity) hle_pow
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact mul_le_mul (by exact_mod_cast hj'.2) hlog_le hlog_pos.le (by positivity)
    refine (Finset.sum_le_sum hj_ub).trans' ?_
    rw [Finset.sum_const, Nat.card_Ioc, show 2 ^ (k + 1) - 2 ^ k = 2 ^ k by rw [pow_succ']; omega,
      nsmul_eq_mul]
    push_cast
    rw [pow_succ' (2 : ℝ) k]
    field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0), (Real.log_pos one_lt_two).ne']
    linarith
  have hs_full : Summable (fun j : ℕ ↦ 1 / ((j : ℝ) * Real.log ((j : ℝ) + 1))) :=
    (summable_nat_add_iff 2).mp (by simpa using hsum_log)
  have hharm : Summable (fun k : ℕ ↦ 1 / ((k + 2 : ℕ) : ℝ)) := by
    refine summable_of_sum_range_le
      (c := (2 * Real.log 2) * ∑' j : ℕ, 1 / ((j : ℝ) * Real.log ((j : ℝ) + 1)))
      (fun _ ↦ by positivity) fun N ↦ ?_
    have hdisj : ∀ n : ℕ,
        (1 / (2 * Real.log 2)) * ∑ k ∈ Finset.range n, 1 / ((k + 2 : ℕ) : ℝ) ≤
          ∑ j ∈ (Finset.Ioc 1 (2 ^ n) : Finset ℕ), 1 / ((j : ℝ) * Real.log ((j : ℝ) + 1)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add]
        have hunion : (Finset.Ioc 1 (2 ^ (n + 1)) : Finset ℕ) =
            Finset.Ioc 1 (2 ^ n) ∪ Finset.Ioc (2 ^ n) (2 ^ (n + 1)) := by
          have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
          have h2 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ n)
          ext j; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
        rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun j ha hb ↦ by
          simp at ha hb; omega)]
        linarith [hcond n]
    have hle_tsum : ∑ j ∈ (Finset.Ioc 1 (2 ^ N) : Finset ℕ),
          1 / ((j : ℝ) * Real.log ((j : ℝ) + 1)) ≤
        ∑' j : ℕ, 1 / ((j : ℝ) * Real.log ((j : ℝ) + 1)) :=
      hs_full.sum_le_tsum _ fun j _ ↦
        div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg _])))
    have hmul := mul_le_mul_of_nonneg_left ((hdisj N).trans hle_tsum)
      (by positivity : 0 ≤ 2 * Real.log 2)
    rw [← mul_assoc, mul_one_div_cancel (by positivity : 2 * Real.log 2 ≠ 0), one_mul] at hmul
    exact hmul
  have hnat_inv : Summable (fun k : ℕ ↦ (k : ℝ)⁻¹) :=
    (summable_nat_add_iff 2).mp (by simpa [one_div] using hharm)
  exact Real.not_summable_natCast_inv hnat_inv

/-- `weightQuot qaCaseBSeq k / k → +∞` as `k → +∞`. -/
theorem tendsto_weightQuot_div_qaCaseBSeq :
    Tendsto (fun k : ℕ ↦ weightQuot qaCaseBSeq k / (k : ℝ)) atTop atTop := by
  set a := dyadicA qaCaseBD qaCaseBC
  set μ := dyadicQuot 4 4 qaCaseBD qaCaseBC
  have haj_lb : ∀ j : ℕ, 2 ≤ j → Real.log ((j : ℝ) + 1) / Real.sqrt 2 ≤
      μ (a (j + 1)) / (a (j + 1) : ℝ) := by
    intro j hj
    dsimp only [a, μ]
    rw [dyadicQuot_dyadicA_succ_div 4 4 qaCaseBD qaCaseBC (by omega), ← sqrt_two_pow_eq_two_rpow']
    have h1 := (qaCaseB_bounds hj).1
    have hsq_pos : 0 < (Real.sqrt 2) ^ qaCaseBC j := pow_pos sqrt_two_pos _
    have hcj1 : 1 ≤ qaCaseBC j := (by omega : 1 ≤ j).trans (le_qaCaseBC (by omega))
    have hpow : (Real.sqrt 2) ^ qaCaseBC j = Real.sqrt 2 * (Real.sqrt 2) ^ (qaCaseBC j - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hcj1, pow_succ']
    rw [div_le_iff₀ sqrt_two_pos, one_div_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hsq_pos,
      hpow]
    have hmul : (Real.sqrt 2) ^ (qaCaseBC j - 1) * Real.log ((j : ℝ) + 1) * Real.sqrt 2 ≤
        dyadicQuot 4 4 qaCaseBD qaCaseBC (dyadicB qaCaseBD qaCaseBC j) /
          (dyadicB qaCaseBD qaCaseBC j : ℝ) * Real.sqrt 2 :=
      mul_le_mul_of_nonneg_right h1 sqrt_two_pos.le
    nlinarith
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨m, hm⟩ := ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add
    tendsto_const_nhds)).eventually_gt_atTop (Real.sqrt 2 * max B 4)).exists
  refine ⟨a (m + 4), fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := by
    have h2 : a 2 ≤ a (m + 4) :=
      monotoneOn_dyadicA qaCaseBD qaCaseBC (Set.mem_Ici.mpr (by omega))
        (Set.mem_Ici.mpr (by omega)) (by omega)
    have ha2 : 2 ≤ a 2 := by
      change 2 ≤ dyadicA qaCaseBD qaCaseBC 2
      rw [dyadicA_add_two, qaCaseBD_one, qaCaseBC_one, dyadicA_one]; norm_num
    exact (ha2.trans h2).trans hk
  obtain ⟨j, hj1, hk_mem⟩ :=
    exists_mem_Ioc_dyadicA (d := qaCaseBD) (c := qaCaseBC) (fun _ hr ↦ one_le_qaCaseBD hr) hk2
  have hmj : m + 3 ≤ j := by
    by_contra hlt; push Not at hlt
    have hle : a (j + 1) ≤ a (m + 3) :=
      monotoneOn_dyadicA qaCaseBD qaCaseBC (Set.mem_Ici.mpr (by omega))
        (Set.mem_Ici.mpr (by omega)) (by omega)
    have hbj : dyadicB qaCaseBD qaCaseBC (m + 3) < a (m + 4) := by
      dsimp only [a]
      rw [dyadicA_succ_eq_two_pow_mul_dyadicB qaCaseBD qaCaseBC (by omega)]
      have h2 : 2 ≤ 2 ^ qaCaseBC (m + 3) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2)
          ((by omega : 1 ≤ m + 3).trans (le_qaCaseBC (by omega)))
      nlinarith [dyadicB_pos qaCaseBD qaCaseBC (m + 3)]
    have hlt_a : a (m + 3) < a (m + 4) :=
      (dyadicA_le_dyadicB qaCaseBD qaCaseBC (m + 3)).trans_lt hbj
    have h1 : a (j + 1) < a (m + 4) := hle.trans_lt hlt_a
    have h2 : a (m + 4) ≤ k := hk
    have h3 : k ≤ a (j + 1) := hk_mem.2
    exact absurd (h2.trans h3) (not_le_of_gt h1)
  have hj_ge3 : 2 ≤ j - 1 := by omega
  have hlog_ge : Real.log ((m : ℝ) + 1) ≤ Real.log (((j - 1 : ℕ) : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : m + 1 ≤ (j - 1) + 1))
  have hm_ge : Real.sqrt 2 * max B 4 < Real.log ((m : ℝ) + 1) := by simpa using hm
  have hmin_ge : B ≤ min (μ (a j) / (a j : ℝ)) (μ (a (j + 1)) / (a (j + 1) : ℝ)) := by
    have ha_j : Real.log (((j - 1 : ℕ) : ℝ) + 1) / Real.sqrt 2 ≤ μ (a j) / (a j : ℝ) := by
      have := haj_lb (j - 1) hj_ge3
      rwa [Nat.sub_add_cancel hj1] at this
    have ha_j1 : Real.log ((j : ℝ) + 1) / Real.sqrt 2 ≤ μ (a (j + 1)) / (a (j + 1) : ℝ) :=
      haj_lb j (by omega)
    have hlog_j1 : Real.log (((j - 1 : ℕ) : ℝ) + 1) ≤ Real.log ((j : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : (j - 1) + 1 ≤ j + 1))
    have h1 : B ≤ Real.log (((j - 1 : ℕ) : ℝ) + 1) / Real.sqrt 2 := by
      rw [le_div_iff₀ sqrt_two_pos]
      exact (mul_le_mul_of_nonneg_right (le_max_left B 4) sqrt_two_pos.le).trans
        ((by linarith [hm_ge] : max B 4 * Real.sqrt 2 ≤ Real.log ((m : ℝ) + 1)).trans hlog_ge)
    exact le_min (h1.trans ha_j)
      ((h1.trans (div_le_div_of_nonneg_right hlog_j1 sqrt_two_pos.le)).trans ha_j1)
  change B ≤ weightQuot (dyadicSeq 4 4 qaCaseBD qaCaseBC) k / (k : ℝ)
  rw [weightQuot_dyadicSeq (by norm_num) (by norm_num)]
  exact hmin_ge.trans (min_le_dyadicQuot_div_of_two_le qaCaseBC (by norm_num) (by norm_num)
    (fun _ hr ↦ one_le_qaCaseBD hr) hj1 ⟨hk_mem.1.le, hk_mem.2⟩)

/-! ### Construction 4: Quasianalytic Case (c) sequence (`qaCaseCD`, `qaCaseCC`, `qaCaseCSeq`) -/

/-- Recursive block-exponent pair `(d_j, c_j)` for quasianalytic Case (c), ensuring
`μ_{b_j} / b_j > j` and `√2^{c_j} ≥ j * (μ_{b_j} / b_j)` so `liminf μ_k / k = 0` and
`limsup μ_k / k = +∞` while `∑ 1 / μ_k = +∞`. -/
noncomputable def qaCaseCDC : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | j + 1 =>
    let dPrev := fun r ↦ if r < j + 1 then (qaCaseCDC r).1 else 0
    let cPrev := fun r ↦ if r < j + 1 then (qaCaseCDC r).2 else 0
    let aj := dyadicA dPrev cPrev (j + 1)
    let μaj := dyadicQuot 4 4 dPrev cPrev aj
    let dj := max 1 ⌈Real.log (((j + 1 : ℝ) + 1) * ((aj : ℝ) / μaj)) / Real.log 2⌉₊
    let bj := 2 ^ dj * aj
    let μbj := (4 : ℝ) ^ dj * μaj
    let cj := max (j + 1) ⌈Real.log ((j + 1 : ℝ) * (μbj / (bj : ℝ))) / Real.log (Real.sqrt 2)⌉₊
    (dj, cj)

/-- First dyadic block exponent `d_j` for quasianalytic Case (c). -/
noncomputable def qaCaseCD (j : ℕ) : ℕ := (qaCaseCDC j).1

/-- Second dyadic block exponent `c_j` for quasianalytic Case (c). -/
noncomputable def qaCaseCC (j : ℕ) : ℕ := (qaCaseCDC j).2

theorem qaCaseCD_def (j : ℕ) : qaCaseCD j = (qaCaseCDC j).1 := rfl
theorem qaCaseCC_def (j : ℕ) : qaCaseCC j = (qaCaseCDC j).2 := rfl

@[simp, grind =] theorem qaCaseCD_zero : qaCaseCD 0 = 0 := by simp [qaCaseCD_def, qaCaseCDC]
@[simp, grind =] theorem qaCaseCC_zero : qaCaseCC 0 = 0 := by simp [qaCaseCC_def, qaCaseCDC]

/-- For `j ≥ 1`, `1 ≤ qaCaseCD j`. -/
theorem one_le_qaCaseCD : ∀ {j : ℕ}, 1 ≤ j → 1 ≤ qaCaseCD j
  | j + 1, _ => by
    change 1 ≤ (qaCaseCDC (j + 1)).1
    unfold qaCaseCDC
    exact le_max_left _ _

/-- For `j ≥ 1`, `j ≤ qaCaseCC j`. -/
theorem le_qaCaseCC : ∀ {j : ℕ}, 1 ≤ j → j ≤ qaCaseCC j
  | j + 1, _ => by
    change j + 1 ≤ (qaCaseCDC (j + 1)).2
    unfold qaCaseCDC
    exact le_max_left _ _

private lemma qaCaseC_step_eval (m : ℕ) :
    let j := m + 1
    let aj := dyadicA qaCaseCD qaCaseCC j
    let μaj := dyadicQuot 4 4 qaCaseCD qaCaseCC aj
    let bj := dyadicB qaCaseCD qaCaseCC j
    let μbj := dyadicQuot 4 4 qaCaseCD qaCaseCC bj
    qaCaseCD j = max 1 ⌈Real.log (((j : ℝ) + 1) * ((aj : ℝ) / μaj)) / Real.log 2⌉₊ ∧
      qaCaseCC j = max j ⌈Real.log ((j : ℝ) * (μbj / (bj : ℝ))) / Real.log (Real.sqrt 2)⌉₊ := by
  intro j aj μaj bj μbj
  set dPrev : ℕ → ℕ := fun r ↦ if r < j then qaCaseCD r else 0
  set cPrev : ℕ → ℕ := fun r ↦ if r < j then qaCaseCC r else 0
  have hcongr_lt : ∀ r < j, dPrev r = qaCaseCD r ∧ cPrev r = qaCaseCC r := fun r hr ↦
    ⟨ite_eq_left_of_eq_true _ _ (eq_true hr), ite_eq_left_of_eq_true _ _ (eq_true hr)⟩
  have hA_eq : dyadicA dPrev cPrev j = aj := dyadicA_congr j hcongr_lt
  have hq_eq : dyadicQuot 4 4 dPrev cPrev (dyadicA dPrev cPrev j) = μaj :=
    dyadicQuot_dyadicA_congr 4 4 (by omega : 1 ≤ j) hcongr_lt
  have hdj_eq : qaCaseCD j = max 1 ⌈Real.log (((j : ℝ) + 1) * ((aj : ℝ) / μaj)) / Real.log 2⌉₊ := by
    change (qaCaseCDC (m + 1)).1 = _
    rw [qaCaseCDC]
    dsimp only
    rw [show (m : ℝ) + 1 + 1 = ((j : ℕ) : ℝ) + 1 by dsimp [j]; push_cast; ring]
    change max 1 ⌈Real.log (((j : ℝ) + 1) *
      ((dyadicA dPrev cPrev j : ℝ) / dyadicQuot 4 4 dPrev cPrev (dyadicA dPrev cPrev j))) /
      Real.log 2⌉₊ = _
    rw [hq_eq, hA_eq]
  have hbj_eq : 2 ^ qaCaseCD j * aj = bj := (dyadicB_apply _ _ _).symm
  have hμbj_eq : (4 : ℝ) ^ qaCaseCD j * μaj = μbj := by
    dsimp [μbj, μaj, aj]; rw [dyadicQuot_dyadicB 4 4 (fun _ hr ↦ one_le_qaCaseCD hr) (by omega)]
  refine ⟨hdj_eq, ?_⟩
  change (qaCaseCDC (m + 1)).2 = _
  rw [qaCaseCDC]
  dsimp only
  rw [show (m : ℝ) + 1 + 1 = ((j : ℕ) : ℝ) + 1 by dsimp [j]; push_cast; ring,
    show (m : ℝ) + 1 = (j : ℝ) by dsimp [j]; push_cast; ring]
  change max j ⌈Real.log ((j : ℝ) * (((4 : ℝ) ^ (max 1 ⌈Real.log (((j : ℝ) + 1) *
    ((dyadicA dPrev cPrev j : ℝ) / dyadicQuot 4 4 dPrev cPrev (dyadicA dPrev cPrev j))) /
    Real.log 2⌉₊) * dyadicQuot 4 4 dPrev cPrev (dyadicA dPrev cPrev j)) /
    ((2 ^ (max 1 ⌈Real.log (((j : ℝ) + 1) * ((dyadicA dPrev cPrev j : ℝ) /
      dyadicQuot 4 4 dPrev cPrev (dyadicA dPrev cPrev j))) / Real.log 2⌉₊) *
      dyadicA dPrev cPrev j : ℕ) : ℝ))) / Real.log (Real.sqrt 2)⌉₊ = _
  rw [hq_eq, hA_eq, show max 1 ⌈Real.log (((j : ℝ) + 1) * ((aj : ℝ) / μaj)) / Real.log 2⌉₊ =
    qaCaseCD j from hdj_eq.symm, hbj_eq, hμbj_eq]

private lemma qaCaseC_bounds {j : ℕ} (hj : 1 ≤ j) :
    let bj := dyadicB qaCaseCD qaCaseCC j
    let μbj := dyadicQuot 4 4 qaCaseCD qaCaseCC bj
    (j : ℝ) < μbj / (bj : ℝ) ∧
      (j : ℝ) * (μbj / (bj : ℝ)) ≤ (Real.sqrt 2) ^ qaCaseCC j := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hj
  have hj_eq : j = m + 1 := by omega
  obtain ⟨hdj, hcj⟩ := qaCaseC_step_eval m
  rw [← hj_eq] at hdj hcj
  set aj := dyadicA qaCaseCD qaCaseCC j
  set μaj := dyadicQuot 4 4 qaCaseCD qaCaseCC aj
  set bj := dyadicB qaCaseCD qaCaseCC j
  set μbj := dyadicQuot 4 4 qaCaseCD qaCaseCC bj
  have hAj_pos : (0 : ℝ) < (aj : ℝ) := Nat.cast_pos.mpr (dyadicA_pos _ _ j)
  have hμaj_pos : 0 < μaj := dyadicQuot_pos (by norm_num) (by norm_num) _ _ aj
  have hpow2 := le_pow_of_ceil_div_log_le one_lt_two
    (by positivity : 0 < ((j : ℝ) + 1) * ((aj : ℝ) / μaj))
    (hdj ▸ le_max_right 1 _ : _ ≤ qaCaseCD j)
  have hBval_eq : μbj / (bj : ℝ) = (2 : ℝ) ^ qaCaseCD j * (μaj / (aj : ℝ)) := by
    change dyadicQuot 4 4 qaCaseCD qaCaseCC (dyadicB qaCaseCD qaCaseCC j) /
        (dyadicB qaCaseCD qaCaseCC j : ℝ) =
      (2 : ℝ) ^ qaCaseCD j * (dyadicQuot 4 4 qaCaseCD qaCaseCC (dyadicA qaCaseCD qaCaseCC j) /
        (dyadicA qaCaseCD qaCaseCC j : ℝ))
    rw [dyadicQuot_dyadicB_div 4 4 qaCaseCC (fun _ hr ↦ one_le_qaCaseCD hr) hj]
    norm_num
  have hBval_ge : (j : ℝ) + 1 ≤ μbj / (bj : ℝ) := by
    rw [hBval_eq]
    have hmul := mul_le_mul_of_nonneg_right hpow2 (div_nonneg hμaj_pos.le hAj_pos.le)
    refine hmul.trans' (le_of_eq ?_)
    field_simp [hAj_pos.ne', hμaj_pos.ne']
  have hBval_gt : (j : ℝ) < μbj / (bj : ℝ) := by linarith
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hpow_sq := le_pow_of_ceil_div_log_le one_lt_sqrt_two
    (mul_pos hj_pos (lt_trans hj_pos hBval_gt))
    (hcj ▸ le_max_right j _ : _ ≤ qaCaseCC j)
  exact ⟨hBval_gt, hpow_sq⟩

/-- Quasianalytic Case (c) dyadic weight sequence `M_j` with `μ_1 = 4` and `A = 4`. -/
noncomputable def qaCaseCSeq (j : ℕ) : ℝ :=
  dyadicSeq 4 4 qaCaseCD qaCaseCC j

theorem qaCaseCSeq_def (j : ℕ) : qaCaseCSeq j = dyadicSeq 4 4 qaCaseCD qaCaseCC j := rfl
@[simp, grind =]
theorem qaCaseCSeq_apply (j : ℕ) : qaCaseCSeq j = dyadicSeq 4 4 qaCaseCD qaCaseCC j := rfl

/-- `qaCaseCSeq` belongs to `ℒ𝒞`. -/
theorem isLCWeightSeq_qaCaseCSeq : IsLCWeightSeq qaCaseCSeq :=
  isLCWeightSeq_dyadicSeq qaCaseCC (by norm_num) (by norm_num) fun _ hj ↦ one_le_qaCaseCD hj

/-- `qaCaseCSeq` satisfies moderate growth `(mg)`. -/
theorem hasSeqModerateGrowth_qaCaseCSeq : HasSeqModerateGrowth qaCaseCSeq :=
  hasSeqModerateGrowth_dyadicSeq (by norm_num) (by norm_num)
    (fun _ hj ↦ one_le_qaCaseCD hj) (fun _ hj ↦ hj.trans (le_qaCaseCC hj))

/-- `qaCaseCSeq` satisfies `(β_3)`. -/
theorem hasBeta3_qaCaseCSeq : HasBeta3 qaCaseCSeq :=
  hasBeta3_dyadicSeq (by norm_num) (by norm_num)
    (fun _ hj ↦ one_le_qaCaseCD hj) (fun _ hj ↦ hj.trans (le_qaCaseCC hj))

/-- For every `ℓ ≥ 2`, `liminf_{k → +∞} μ_{ℓ k} / μ_k ≤ ℓ ^ schindlBeta` for `qaCaseCSeq`. -/
theorem liminf_weightQuot_qaCaseCSeq_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Filter.liminf
        (fun k : ℕ ↦ ENNReal.ofReal (weightQuot qaCaseCSeq (ℓ * k) / weightQuot qaCaseCSeq k))
        atTop ≤
      ENNReal.ofReal ((ℓ : ℝ) ^ schindlBeta) :=
  liminf_weightQuot_dyadicSeq_le (by norm_num) (by norm_num) (fun _ hj ↦ one_le_qaCaseCD hj)
    (fun _ hj ↦ le_qaCaseCC hj) hℓ

/-- `qaCaseCSeq` is quasianalytic (`¬ IsNonQuasianalyticSeq`). -/
theorem isQuasianalyticSeq_qaCaseCSeq : IsQuasianalyticSeq qaCaseCSeq := by
  set a := dyadicA qaCaseCD qaCaseCC
  set b := dyadicB qaCaseCD qaCaseCC
  set μ := dyadicQuot 4 4 qaCaseCD qaCaseCC
  have hcongr : (fun k : ℕ ↦ 1 / weightQuot qaCaseCSeq (k + 1)) =
      fun k : ℕ ↦ (1 / μ (k + 1)) := by
    ext k
    change 1 / weightQuot (dyadicSeq 4 4 qaCaseCD qaCaseCC) (k + 1) = 1 / μ (k + 1)
    rw [weightQuot_dyadicSeq (by norm_num) (by norm_num)]
  rw [isQuasianalyticSeq_iff, isNonQuasianalyticSeq_iff, hcongr]
  have hsub_pos : 0 < Real.sqrt 2 - 1 := sub_pos.mpr one_lt_sqrt_two
  refine not_summable_of_Ioc_sum_ge (g := fun k ↦ 1 / μ k) (u := b) (v := fun j ↦ a (j + 1))
    (δ := 1 / (Real.sqrt 2 - 1)) (by positivity) 3 ?_
  intro j hj
  have hj1 : 1 ≤ j := by omega
  have hbj_pos : (0 : ℝ) < (b j : ℝ) := Nat.cast_pos.mpr (dyadicB_pos _ _ j)
  have hμbj_pos : 0 < μ (b j) := dyadicQuot_pos (by norm_num) (by norm_num) _ _ (b j)
  have hcj1 : 1 ≤ qaCaseCC j := hj1.trans (le_qaCaseCC hj1)
  refine ⟨le_dyadicB_of_one_le (d := qaCaseCD) (c := qaCaseCC)
    (fun _ hr ↦ one_le_qaCaseCD hr) hj1, dyadicB_le_dyadicA_succ qaCaseCD qaCaseCC hj1, ?_⟩
  dsimp only [a, b, μ]
  have hsum := sum_Ioc_dyadicB_dyadicA_succ_ge 4 4 qaCaseCD qaCaseCC (by norm_num) (by norm_num)
    hj1 hcj1
  obtain ⟨hb1, hb2⟩ := qaCaseC_bounds hj1
  have hsq_ge : (μ (b j) / (b j : ℝ)) + 1 ≤ (Real.sqrt 2) ^ (qaCaseCC j - 1) := by
    have hpow : (Real.sqrt 2) ^ qaCaseCC j = Real.sqrt 2 * (Real.sqrt 2) ^ (qaCaseCC j - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hcj1, pow_succ']
    have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 2 ≤ j)
    have h1 : (j : ℝ) * (μ (b j) / (b j : ℝ)) / Real.sqrt 2 ≤ (Real.sqrt 2) ^ (qaCaseCC j - 1) := by
      rw [div_le_iff₀ sqrt_two_pos]; linarith
    have h2 : μ (b j) / (b j : ℝ) + 1 ≤ (j : ℝ) * (μ (b j) / (b j : ℝ)) / Real.sqrt 2 := by
      rw [le_div_iff₀ sqrt_two_pos]
      have hratio_gt : (3 : ℝ) < μ (b j) / (b j : ℝ) := by
        have : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        linarith [hb1]
      have hsqrt_bnd : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hsqrt_le : (μ (b j) / (b j : ℝ) + 1) * Real.sqrt 2 ≤ 2 * (μ (b j) / (b j : ℝ)) := by
        have h1 : (μ (b j) / (b j : ℝ) + 1) * Real.sqrt 2 ≤
            (μ (b j) / (b j : ℝ) + 1) * (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_bnd (by positivity)
        linarith [hratio_gt, h1]
      have hmul2 : 2 * (μ (b j) / (b j : ℝ)) ≤ (j : ℝ) * (μ (b j) / (b j : ℝ)) :=
        mul_le_mul_of_nonneg_right hj2 (div_nonneg hμbj_pos.le hbj_pos.le)
      exact hsqrt_le.trans hmul2
    exact h2.trans h1
  have hdiv := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right
      (by linarith : μ (b j) / (b j : ℝ) ≤ (Real.sqrt 2) ^ (qaCaseCC j - 1) - 1)
      hsub_pos.le)
    (div_nonneg hbj_pos.le hμbj_pos.le)
  refine hsum.trans' (hdiv.trans_eq' ?_)
  field_simp [hbj_pos.ne', hμbj_pos.ne', hsub_pos.ne']

/-- `liminf_{k → +∞} weightQuot qaCaseCSeq k / k = 0`. -/
theorem liminf_weightQuot_div_qaCaseCSeq :
    Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (weightQuot qaCaseCSeq k / (k : ℝ))) atTop = 0 := by
  refine le_antisymm ?_ bot_le
  rw [Filter.liminf_eq]
  refine sSup_le fun a ha ↦ ?_
  rcases eq_or_ne a 0 with rfl | ha0
  · exact le_rfl
  · by_contra hgt
    obtain ⟨K, hK⟩ := eventually_atTop.mp ha
    let B : ℝ := if a = ⊤ then 1 else a.toReal
    have hB_pos : 0 < B := by
      dsimp [B]; split_ifs with htop
      · exact zero_lt_one
      · exact ENNReal.toReal_pos ha0 htop
    obtain ⟨j₀, hj₀⟩ := exists_nat_one_div_lt hB_pos
    let j := max (max K 1) (j₀ + 1)
    have hj1 : 1 ≤ j := le_trans (le_max_right K 1) (le_max_left _ _)
    have ha_ge : K ≤ dyadicA qaCaseCD qaCaseCC (j + 1) :=
      (le_max_left K 1).trans ((le_max_left _ _).trans
        ((Nat.le_succ j).trans (le_dyadicA_of_one_le (fun _ hr ↦ one_le_qaCaseCD hr)
          (j + 1) (by omega))))
    have hval := hK (dyadicA qaCaseCD qaCaseCC (j + 1)) ha_ge
    change a ≤ ENNReal.ofReal
      (weightQuot (dyadicSeq 4 4 qaCaseCD qaCaseCC) (dyadicA qaCaseCD qaCaseCC (j + 1)) /
        (dyadicA qaCaseCD qaCaseCC (j + 1) : ℝ)) at hval
    rw [weightQuot_dyadicSeq (by norm_num) (by norm_num)] at hval
    have hratio : dyadicQuot 4 4 qaCaseCD qaCaseCC (dyadicA qaCaseCD qaCaseCC (j + 1)) /
        (dyadicA qaCaseCD qaCaseCC (j + 1) : ℝ) ≤ 1 / (j : ℝ) := by
      rw [dyadicQuot_dyadicA_succ_div 4 4 qaCaseCD qaCaseCC hj1, ← sqrt_two_pow_eq_two_rpow']
      have hb2 := (qaCaseC_bounds hj1).2
      have hsq_pos : 0 < (Real.sqrt 2) ^ qaCaseCC j := pow_pos sqrt_two_pos _
      rw [one_div_mul_eq_div, div_le_div_iff₀ hsq_pos (by positivity)]
      nlinarith
    have hlt_B : 1 / (j : ℝ) < B := by
      refine lt_of_le_of_lt ?_ hj₀
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast le_max_right (max K 1) (j₀ + 1))
    have hlt_a : ENNReal.ofReal
        (dyadicQuot 4 4 qaCaseCD qaCaseCC (dyadicA qaCaseCD qaCaseCC (j + 1)) /
          (dyadicA qaCaseCD qaCaseCC (j + 1) : ℝ)) < a := by
      refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hratio) ?_
      dsimp [B] at hlt_B
      split_ifs at hlt_B with htop
      · subst htop; exact ENNReal.ofReal_lt_top
      · have hposB : 0 < a.toReal := ENNReal.toReal_pos ha0 htop
        rw [← ENNReal.ofReal_toReal htop, ENNReal.ofReal_lt_ofReal_iff hposB]
        exact hlt_B
    exact not_lt_of_ge hval hlt_a

/-- `limsup_{k → +∞} weightQuot qaCaseCSeq k / k = +∞`. -/
theorem limsup_weightQuot_div_qaCaseCSeq :
    Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (weightQuot qaCaseCSeq k / (k : ℝ))) atTop = ⊤ := by
  rw [Filter.limsup_eq, sInf_eq_top]
  rintro a ha
  by_contra hne
  obtain ⟨K, hK⟩ := eventually_atTop.mp ha
  obtain ⟨n, hn⟩ := exists_nat_gt a.toReal
  let j := max (max K 1) n
  have hj1 : 1 ≤ j := le_trans (le_max_right K 1) (le_max_left _ _)
  have hbj_ge : K ≤ dyadicB qaCaseCD qaCaseCC j :=
    (le_max_left K 1).trans ((le_max_left _ _).trans
      (le_dyadicB_of_one_le (fun _ hr ↦ one_le_qaCaseCD hr) hj1))
  have hval := hK (dyadicB qaCaseCD qaCaseCC j) hbj_ge
  change ENNReal.ofReal
      (weightQuot (dyadicSeq 4 4 qaCaseCD qaCaseCC) (dyadicB qaCaseCD qaCaseCC j) /
        (dyadicB qaCaseCD qaCaseCC j : ℝ)) ≤ a at hval
  rw [weightQuot_dyadicSeq (by norm_num) (by norm_num)] at hval
  have hgt_a : a < ENNReal.ofReal
      (dyadicQuot 4 4 qaCaseCD qaCaseCC (dyadicB qaCaseCD qaCaseCC j) /
        (dyadicB qaCaseCD qaCaseCC j : ℝ)) := by
    have hlt_real : a.toReal <
        dyadicQuot 4 4 qaCaseCD qaCaseCC (dyadicB qaCaseCD qaCaseCC j) /
          (dyadicB qaCaseCD qaCaseCC j : ℝ) :=
      hn.trans ((by exact_mod_cast le_max_right (max K 1) n : (n : ℝ) ≤ (j : ℝ)).trans_lt
        (qaCaseC_bounds hj1).1)
    have hpos_rhs : 0 < dyadicQuot 4 4 qaCaseCD qaCaseCC (dyadicB qaCaseCD qaCaseCC j) /
        (dyadicB qaCaseCD qaCaseCC j : ℝ) :=
      div_pos
        (dyadicQuot_pos (by norm_num) (by norm_num) qaCaseCD qaCaseCC (dyadicB qaCaseCD qaCaseCC j))
        (Nat.cast_pos.mpr (dyadicB_pos qaCaseCD qaCaseCC j))
    rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mpr hlt_real
  exact not_lt_of_ge hval hgt_a

end

end Ultradifferentiable

end Papers.arxiv_2401_10933

