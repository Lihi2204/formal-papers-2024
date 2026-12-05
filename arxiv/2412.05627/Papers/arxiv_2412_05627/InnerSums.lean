module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaaki Furusawa, Tomo Narahara, "On a
   certain identity for the cotangent zeta finite Dirichlet series and its application to the
   Berndt--Arakawa formula", arXiv:2412.05627, https://arxiv.org/abs/2412.05627. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05627.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inner-Sum Identities and Asymptotic Bounds for `T_m^{(1)}(k)` and `T_m^{(2)}(k)`

This module formalizes Subsubsection 2.2.3 of Furusawa and Narahara, deriving the partial-fraction
cotangent expansions and uniform error estimates for the inner sums of `T_m^{(1)}(k)` and
`T_m^{(2)}(k)` under the standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_05627.t1InnerSum`, `Papers.arxiv_2412_05627.t2InnerSum`: inner sums of
  `T_m^{(1)}(k)` and `T_m^{(2)}(k)`, with `t1Sum_eq_sum_t1InnerSum` and
  `t2Sum_eq_sum_t2InnerSum`.
* `Papers.arxiv_2412_05627.tendsto_sum_Icc_inv_sub_eq_pi_mul_cot`: symmetric partial-sum
  limit `∑_{w=-N}^N 1 / (x - w) → π cot(π x)` for `x ∈ ℝ \ ℤ`.
* `Papers.arxiv_2412_05627.sum_Icc_inv_sub_eq`: general exact inner-sum identity valid for all
  `L ≤ R + 1` and `x ∈ ℝ \ ℤ`, handling both `B ≤ A` and `A < B`.
* `Papers.arxiv_2412_05627.t1InnerSum_eq`, `Papers.arxiv_2412_05627.t1InnerSum_eq_of_nonneg`:
  exact inner-sum identity for `T_m^{(1)}(k)` and the sharp condition `0 ≤ d v + c ⌊α v⌋`.
* `Papers.arxiv_2412_05627.t2InnerSum_add_boundary_eq`,
  `Papers.arxiv_2412_05627.t2InnerSum_eq`: shifted-endpoint identity for `T_m^{(2)}(k)`.
* `Papers.arxiv_2412_05627.eqref_sum_counterexample`,
  `Papers.arxiv_2412_05627.l774_counterexample`: explicit counterexamples showing verbatim
  `\eqref{sum}` and lines 774–778 fail when `A` and `B` invert.
* `Papers.arxiv_2412_05627.t1InnerSum_asymp_bound`,
  `Papers.arxiv_2412_05627.t2InnerSum_asymp_bound`: uniform asymptotic error estimates
  `\eqref{t_m^1-4}` and `\eqref{t_m^2-3}`.

## Source correspondence

* Subsubsection 2.2.3, `\eqref{sum}`, `\eqref{t_m^1-4}`:
  `tendsto_sum_Icc_inv_sub_eq_pi_mul_cot`, `t1InnerSum_eq`, `t1InnerSum_eq_of_nonneg`,
  `t1InnerSum_asymp_bound`.
* Subsubsection 2.2.3, line 771, lines 774–778, `\eqref{t_m^2-3}`:
  `t2InnerSum_add_boundary_eq`, `t2InnerSum_eq`, `t2InnerSum_asymp_bound`.

## Formalization Notes

In `arXiv:2412.05627`, Subsubsection 2.2.3 (lines 708–732, equation `\eqref{sum}`) assumes
`⌊(k - d v) / c⌋ - ⌊α v⌋ ≤ ⌊(k + d v) / c⌋ + ⌊α v⌋`, which holds when `0 ≤ d v + c ⌊α v⌋`
(e.g. for `c ≤ η v`) but fails for small `v` when `d v + c ⌊α v⌋ < 0`
(`eqref_sum_counterexample`). The same index inversion occurs in the `T_m^{(2)}(k)` display on
lines 774–778 when `⌊(K + a u) / c⌋ - ⌊V α u⌋ < ⌊(K - a u) / c⌋ + ⌊V α u⌋ + 1`
(`l774_counterexample`). Using `sum_Icc_inv_sub_eq`, both asymptotic bounds `\eqref{t_m^1-4}`
and `\eqref{t_m^2-3}` nevertheless remain unconditionally true.
-/

public section

noncomputable section

open Filter

open scoped MatrixGroups Real Topology

namespace Papers.arxiv_2412_05627

/-! ### Inner sums of `T_m^{(1)}(k)` and `T_m^{(2)}(k)` -/

/-- The inner sum of `T_m^{(1)}(k)` at index `v`:
`∑_{-(k + d v)/c ≤ w ≤ (k - d v)/c} 1 / (α v - w)`. -/
def t1InnerSum (k : ℕ) (c d : ℤ) (α : ℝ) (v : ℤ) : ℝ :=
  ∑ w ∈ Finset.Icc ⌈(-((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ))⌉
      ⌊(((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ))⌋,
    (1 : ℝ) / (α * (v : ℝ) - (w : ℝ))

lemma t1InnerSum_def (k : ℕ) (c d : ℤ) (α : ℝ) (v : ℤ) :
    t1InnerSum k c d α v =
      ∑ w ∈ Finset.Icc ⌈(-((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ))⌉
          ⌊(((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ))⌋,
        (1 : ℝ) / (α * (v : ℝ) - (w : ℝ)) :=
  by rfl

/-- The inner sum of `T_m^{(2)}(k)` at index `u` and upper cutoff `K`:
`∑_{-(K - a u)/c ≤ w ≤ (K + a u)/c} 1 / (V α u - w)`. -/
def t2InnerSum (K : ℤ) (V : Matrix.SpecialLinearGroup (Fin 2) ℤ) (α : ℝ) (u : ℤ) : ℝ :=
  let a : ℤ := V.1 0 0;
  let c : ℤ := V.1 1 0;
  ∑ w ∈ Finset.Icc ⌈(-((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ))⌉
      ⌊(((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ))⌋,
    (1 : ℝ) / (mobiusAction V α * (u : ℝ) - (w : ℝ))

lemma t2InnerSum_def (K : ℤ) (V : Matrix.SpecialLinearGroup (Fin 2) ℤ) (α : ℝ) (u : ℤ) :
    t2InnerSum K V α u =
      let a : ℤ := V.1 0 0;
      let c : ℤ := V.1 1 0;
      ∑ w ∈ Finset.Icc ⌈(-((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ))⌉
          ⌊(((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ))⌋,
        (1 : ℝ) / (mobiusAction V α * (u : ℝ) - (w : ℝ)) :=
  by rfl

/-- Expresses `t1Sum` in terms of `t1InnerSum`. -/
theorem t1Sum_eq_sum_t1InnerSum (k m : ℕ) (c d : ℤ) (α η : ℝ) :
    t1Sum k m c d α η =
      ∑ v ∈ Finset.Icc (1 : ℤ) ⌊(k : ℝ) / η⌋,
        (1 / (v : ℝ) ^ (2 * m - 1)) * t1InnerSum k c d α v := by
  rw [t1Sum_def]; simp_rw [t1InnerSum_def]

/-- Expresses `t2Sum` in terms of `t2InnerSum`. -/
theorem t2Sum_eq_sum_t2InnerSum (k m : ℕ)
    (V : Matrix.SpecialLinearGroup (Fin 2) ℤ) (α η : ℝ) :
    t2Sum k m V α η =
      ∑ u ∈ Finset.Icc (1 : ℤ) k,
        (1 / (u : ℝ) ^ (2 * m - 1)) * t2InnerSum ⌊(k : ℝ) / η⌋ V α u := by
  rw [t2Sum_def]; simp_rw [t2InnerSum_def]

/-! ### Symmetric cotangent limit -/

private lemma sum_Icc_neg_self (f : ℤ → ℝ) (N : ℕ) :
    ∑ w ∈ Finset.Icc (-(N : ℤ)) N, f w =
      f 0 + ∑ j ∈ Finset.range N, (f ((j : ℤ) + 1) + f (-((j : ℤ) + 1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N : ℤ) + 1)) (insert ((N : ℤ) + 1) (Finset.Icc (-(N : ℤ)) N)) := by
      ext w; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h1 : (-((N : ℤ) + 1)) ∉ insert ((N : ℤ) + 1) (Finset.Icc (-(N : ℤ)) N) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h2 : ((N : ℤ) + 1) ∉ Finset.Icc (-(N : ℤ)) N := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert h1, Finset.sum_insert h2, ih, Finset.sum_range_succ]
    ring

private lemma mem_integerComplement_ofReal {x : ℝ} (hx : ∀ m : ℤ, x ≠ m) :
    (x : ℂ) ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨m, hm⟩
  exact hx m (by exact_mod_cast hm.symm)

/-- Symmetric partial-sum limit `∑_{w=-N}^N 1 / (x - w) → π cot(π x)` for `x ∈ ℝ \ ℤ`. -/
theorem tendsto_sum_Icc_inv_sub_eq_pi_mul_cot {x : ℝ} (hx : ∀ m : ℤ, x ≠ m) :
    Tendsto (fun N : ℕ => ∑ w ∈ Finset.Icc (-(N : ℤ)) N, (1 : ℝ) / (x - (w : ℝ)))
      atTop (𝓝 (Real.pi * Real.cot (Real.pi * x))) := by
  have hxC : (x : ℂ) ∈ Complex.integerComplement := mem_integerComplement_ofReal hx
  have hrep : (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (x : ℂ)) - 1 / (x : ℂ) =
      ∑' n : ℕ, (1 / ((x : ℂ) - ((n : ℂ) + 1)) + 1 / ((x : ℂ) + ((n : ℂ) + 1))) := by
    have hcot := cot_series_rep hxC
    have hshift := tsum_pnat_eq_tsum_succ
      (f := fun n : ℕ => 1 / ((x : ℂ) - n) + 1 / ((x : ℂ) + n))
    simp only [Nat.cast_add, Nat.cast_one] at hshift
    rw [hshift] at hcot
    rw [hcot]; ring
  have hsum : HasSum
      (fun n : ℕ => (1 : ℂ) / ((x : ℂ) - ((n : ℂ) + 1)) + 1 / ((x : ℂ) + ((n : ℂ) + 1)))
      ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (x : ℂ)) - 1 / (x : ℂ)) :=
    hrep ▸ (summable_cotTerm hxC).hasSum
  have htendC : Tendsto
      (fun N : ℕ => 1 / (x : ℂ) + ∑ j ∈ Finset.range N,
        (1 / ((x : ℂ) - ((j : ℂ) + 1)) + 1 / ((x : ℂ) + ((j : ℂ) + 1))))
      atTop (𝓝 ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (x : ℂ)))) := by
    simpa [add_sub_cancel] using hsum.tendsto_sum_nat.const_add (1 / (x : ℂ))
  have htendR := (Complex.continuous_re.tendsto _).comp htendC
  have hlim : ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (x : ℂ))).re =
      Real.pi * Real.cot (Real.pi * x) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cot, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hlim] at htendR
  refine htendR.congr (fun N => ?_)
  dsimp only [Function.comp_def]
  rw [sum_Icc_neg_self (fun w => (1 : ℝ) / (x - (w : ℝ))) N]
  have hre :
      ((1 / (x - ((0 : ℤ) : ℝ)) + ∑ j ∈ Finset.range N,
          (1 / (x - (((j : ℤ) + 1 : ℤ) : ℝ)) +
            1 / (x - ((-((j : ℤ) + 1) : ℤ) : ℝ))) : ℝ) : ℂ) =
        1 / (x : ℂ) + ∑ j ∈ Finset.range N,
          (1 / ((x : ℂ) - ((j : ℂ) + 1)) + 1 / ((x : ℂ) + ((j : ℂ) + 1))) := by
    push_cast; simp only [sub_zero, sub_neg_eq_add]
  rw [← hre, Complex.ofReal_re]

/-! ### Tail series summability and telescoping bounds -/

private lemma tail_term_nonneg_le {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) {w : ℤ}
    (hw : 2 ≤ w) :
    0 ≤ 2 * f / ((w : ℝ) ^ 2 - f ^ 2) ∧
      2 * f / ((w : ℝ) ^ 2 - f ^ 2) ≤ 2 * (1 / ((w : ℝ) - 1) - 1 / (w : ℝ)) := by
  have hwR : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hw1 : 0 < (w : ℝ) - 1 := by linarith
  have hw0 : 0 < (w : ℝ) := by linarith
  have hden0 : 0 < (w : ℝ) ^ 2 - f ^ 2 := by
    have : f ^ 2 < 1 := by nlinarith
    nlinarith
  refine ⟨div_nonneg (by positivity) hden0.le, ?_⟩
  have hdiff : 2 * (1 / ((w : ℝ) - 1) - 1 / (w : ℝ)) = 2 / (((w : ℝ) - 1) * (w : ℝ)) := by
    field_simp [hw1.ne', hw0.ne']; ring
  rw [hdiff, div_le_div_iff₀ hden0 (mul_pos hw1 hw0)]
  have hf2 : f ^ 2 ≤ 1 := by nlinarith
  nlinarith

private lemma hasSum_telescope_inv {M : ℤ} (hM : 1 ≤ M) :
    HasSum
      (fun n : ℕ => 1 / ((M + (n : ℤ) : ℤ) : ℝ) - 1 / ((M + 1 + (n : ℤ) : ℤ) : ℝ))
      (1 / (M : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hden : Tendsto (fun N : ℕ => (M : ℝ) + (N : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun N : ℕ => by
        have : (0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 0 ≤ M)
        linarith) tendsto_natCast_atTop_atTop
    have htend : Tendsto (fun N : ℕ => 1 / (M : ℝ) - 1 / ((M : ℝ) + (N : ℝ)))
        atTop (𝓝 (1 / (M : ℝ) - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
    rw [sub_zero] at htend
    refine htend.congr (fun N => ?_)
    have htel := Finset.sum_range_sub' (fun n : ℕ => (1 : ℝ) / ((M : ℝ) + (n : ℝ))) N
    simp only [Nat.cast_zero, add_zero] at htel
    rw [← htel]
    exact Finset.sum_congr rfl (fun n _ => by push_cast; ring)
  · intro n
    have h1 : (0 : ℝ) < (M : ℝ) + (n : ℝ) := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle := one_div_le_one_div_of_le h1 (by linarith : (M : ℝ) + n ≤ (M : ℝ) + 1 + n)
    push_cast; linarith

/-- Summability of the infinite tail `∑'_{n ≥ 0} 2 f / ((M + 1 + n)^2 - f^2)` for
`f ∈ (0, 1)`. -/
lemma summable_tail_two_mul_fract {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) (M : ℤ) :
    Summable (fun n : ℕ => 2 * f / (((M + 1 + (n : ℤ) : ℤ) : ℝ) ^ 2 - f ^ 2)) := by
  let k : ℕ := (max (1 - M) 0).toNat
  rw [← summable_nat_add_iff k]
  have hkM : 1 ≤ M + (k : ℤ) := by dsimp [k]; omega
  refine Summable.of_nonneg_of_le
    (fun n => (tail_term_nonneg_le hf0 hf1 (by omega : 2 ≤ M + 1 + ((n + k : ℕ) : ℤ))).1)
    (fun n => ?_) ((hasSum_telescope_inv hkM).summable.mul_left 2)
  have hle := (tail_term_nonneg_le hf0 hf1 (by omega : 2 ≤ M + 1 + ((n + k : ℕ) : ℤ))).2
  refine hle.trans_eq ?_
  congr 3 <;> push_cast <;> ring

private lemma tsum_tail_two_mul_fract_nonneg_le {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1)
    {M : ℤ} (hM : 1 ≤ M) :
    0 ≤ ∑' n : ℕ, 2 * f / (((M + 1 + (n : ℤ) : ℤ) : ℝ) ^ 2 - f ^ 2) ∧
      ∑' n : ℕ, 2 * f / (((M + 1 + (n : ℤ) : ℤ) : ℝ) ^ 2 - f ^ 2) ≤ 2 / (M : ℝ) := by
  have hs1 := summable_tail_two_mul_fract hf0 hf1 M
  have htel := hasSum_telescope_inv hM
  refine ⟨tsum_nonneg (fun n => (tail_term_nonneg_le hf0 hf1 (by omega)).1), ?_⟩
  have hle := hs1.tsum_le_tsum (fun n => ?_) (htel.summable.mul_left 2)
  · rwa [tsum_mul_left, htel.tsum_eq, mul_one_div] at hle
  · have h := (tail_term_nonneg_le hf0 hf1 (by omega : 2 ≤ M + 1 + (n : ℤ))).2
    have h1 : (((M + 1 + (n : ℤ) : ℤ) : ℝ) - 1) = ((M + (n : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    rwa [h1] at h

/-- Reindexing an infinite sum over `{w : ℤ // x < w}` to `ℕ` starting at `⌊x⌋ + 1`. -/
lemma tsum_subtype_gt_eq_tsum_nat (x : ℝ) (g : ℤ → ℝ) :
    (∑' w : {w : ℤ // x < (w : ℝ)}, g w.1) = ∑' n : ℕ, g (⌊x⌋ + 1 + (n : ℤ)) := by
  let e : ℕ ≃ {w : ℤ // x < (w : ℝ)} :=
    { toFun := fun n => ⟨⌊x⌋ + 1 + (n : ℤ), by
        have hx := Int.lt_floor_add_one x
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        push_cast; linarith⟩
      invFun := fun w => (w.1 - (⌊x⌋ + 1)).toNat
      left_inv := fun n => by dsimp; omega
      right_inv := fun w => by
        have := Int.floor_lt.mpr w.2
        ext; dsimp; omega }
  exact (e.tsum_eq (fun w => g w.1)).symm

/-! ### General inner-sum partial-fraction identity -/

private lemma sum_Icc_split {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c + 1) (g : ℤ → ℝ) :
    ∑ w ∈ Finset.Icc a c, g w =
      ∑ w ∈ Finset.Icc a (b - 1), g w + ∑ w ∈ Finset.Icc b c, g w := by
  rw [← Finset.sum_union]
  · congr 1; ext w; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  · rw [Finset.disjoint_left]; intro w h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega

private lemma sum_Icc_shift_neg_add (a b c : ℤ) (g : ℤ → ℝ) :
    ∑ w ∈ Finset.Icc a b, g w = ∑ w ∈ Finset.Icc (-b + c) (-a + c), g (c - w) := by
  refine Finset.sum_bij (fun w _ => -w + c)
    (fun w hw => by simp only [Finset.mem_Icc] at hw ⊢; omega)
    (fun _ _ _ _ h => by omega)
    (fun w hw => by
      simp only [Finset.mem_Icc] at hw
      exact ⟨c - w, Finset.mem_Icc.mpr (by omega), by omega⟩)
    (fun w _ => by congr 1; omega)

private lemma sum_Icc_shift_sub (a b c : ℤ) (g : ℤ → ℝ) :
    ∑ w ∈ Finset.Icc a b, g w = ∑ w ∈ Finset.Icc (a - c) (b - c), g (w + c) := by
  refine Finset.sum_bij (fun w _ => w - c)
    (fun w hw => by simp only [Finset.mem_Icc] at hw ⊢; omega)
    (fun _ _ _ _ h => by omega)
    (fun w hw => by
      simp only [Finset.mem_Icc] at hw
      exact ⟨w + c, Finset.mem_Icc.mpr (by omega), by omega⟩)
    (fun w _ => by congr 1; omega)

private lemma abs_sum_Icc_inv_add_le_div {a b : ℤ} {c U : ℝ} (hc : -1 < c) (ha : 2 ≤ a)
    (hcard : ((Finset.Icc a b).card : ℝ) ≤ U) :
    |∑ w ∈ Finset.Icc a b, (1 : ℝ) / ((w : ℝ) + c)| ≤ U / ((a : ℝ) - 1) := by
  have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by exact_mod_cast (by omega : 0 < a - 1)
  have hterm : ∀ w ∈ Finset.Icc a b, |(1 : ℝ) / ((w : ℝ) + c)| ≤ 1 / ((a : ℝ) - 1) := by
    intro w hw; rw [Finset.mem_Icc] at hw
    have hwR : (a : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw.1
    have hpos : 0 < (w : ℝ) + c := by linarith
    rw [abs_of_nonneg (div_nonneg zero_le_one hpos.le)]
    exact div_le_div_of_nonneg_left zero_le_one ha1 (by linarith)
  calc |∑ w ∈ Finset.Icc a b, (1 : ℝ) / ((w : ℝ) + c)|
      ≤ ∑ w ∈ Finset.Icc a b, |(1 : ℝ) / ((w : ℝ) + c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (Finset.Icc a b).card • (1 / ((a : ℝ) - 1)) := Finset.sum_le_card_nsmul _ _ _ hterm
    _ = ((Finset.Icc a b).card : ℝ) * (1 / ((a : ℝ) - 1)) := nsmul_eq_mul _ _
    _ ≤ U * (1 / ((a : ℝ) - 1)) := mul_le_mul_of_nonneg_right hcard (div_nonneg zero_le_one ha1.le)
    _ = U / ((a : ℝ) - 1) := mul_one_div U _

private lemma tendsto_sum_Icc_tail_vanish {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) (n₀ : ℤ) :
    Tendsto
      (fun N : ℕ =>
        -∑ w ∈ Finset.Icc ((N : ℤ) - n₀.natAbs + 1) ((N : ℤ) + n₀), (1 : ℝ) / ((w : ℝ) + f) +
          ∑ w ∈ Finset.Icc ((N : ℤ) - n₀.natAbs + 1) ((N : ℤ) - n₀), (1 : ℝ) / ((w : ℝ) - f))
      atTop (𝓝 0) := by
  let k₀ : ℕ := n₀.natAbs
  have hn₀_bd : -(k₀ : ℤ) ≤ n₀ ∧ n₀ ≤ (k₀ : ℤ) := by dsimp [k₀]; omega
  have hbd : ∀ᶠ N : ℕ in atTop,
      |-∑ w ∈ Finset.Icc ((N : ℤ) - k₀ + 1) ((N : ℤ) + n₀), (1 : ℝ) / ((w : ℝ) + f) +
          ∑ w ∈ Finset.Icc ((N : ℤ) - k₀ + 1) ((N : ℤ) - n₀), (1 : ℝ) / ((w : ℝ) - f)| ≤
        8 * (k₀ : ℝ) / (N : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 * k₀ + 2)] with N hN
    have ha2 : 2 ≤ (N : ℤ) - (k₀ : ℤ) + 1 := by omega
    have hN2 : (N : ℝ) / 2 ≤ (((N : ℤ) - (k₀ : ℤ) + 1 : ℤ) : ℝ) - 1 := by
      have : (N : ℝ) ≤ 2 * ((N : ℝ) - (k₀ : ℝ)) := by
        exact_mod_cast (by omega : (N : ℤ) ≤ 2 * ((N : ℤ) - k₀))
      push_cast; linarith
    have hc1 : ((Finset.Icc ((N : ℤ) - k₀ + 1) ((N : ℤ) + n₀)).card : ℝ) ≤ 2 * (k₀ : ℝ) := by
      rw [Int.card_Icc]; exact_mod_cast (by omega :
        (((N : ℤ) + n₀ + 1 - ((N : ℤ) - k₀ + 1)).toNat : ℤ) ≤ 2 * (k₀ : ℤ))
    have hc2 : ((Finset.Icc ((N : ℤ) - k₀ + 1) ((N : ℤ) - n₀)).card : ℝ) ≤ 2 * (k₀ : ℝ) := by
      rw [Int.card_Icc]; exact_mod_cast (by omega :
        (((N : ℤ) - n₀ + 1 - ((N : ℤ) - k₀ + 1)).toNat : ℤ) ≤ 2 * (k₀ : ℤ))
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hdiv_eq : 2 * (k₀ : ℝ) / ((N : ℝ) / 2) = 4 * (k₀ : ℝ) / (N : ℝ) := by
      field_simp [hNpos.ne']; ring
    have hs1 := (abs_sum_Icc_inv_add_le_div (c := f) (by linarith) ha2 hc1).trans
      ((div_le_div_of_nonneg_left (by positivity) (by positivity) hN2).trans_eq hdiv_eq)
    have hs2 := (abs_sum_Icc_inv_add_le_div (c := -f) (by linarith) ha2 hc2).trans
      ((div_le_div_of_nonneg_left (by positivity) (by positivity) hN2).trans_eq hdiv_eq)
    have hsum_eq :
        (∑ w ∈ Finset.Icc ((N : ℤ) - k₀ + 1) ((N : ℤ) - n₀), (1 : ℝ) / ((w : ℝ) + (-f))) =
          ∑ w ∈ Finset.Icc ((N : ℤ) - k₀ + 1) ((N : ℤ) - n₀), (1 : ℝ) / ((w : ℝ) - f) := by
      simp only [← sub_eq_add_neg]
    rw [hsum_eq] at hs2
    have htri := abs_add_le
      (-∑ w ∈ Finset.Icc ((N : ℤ) - k₀ + 1) ((N : ℤ) + n₀), (1 : ℝ) / ((w : ℝ) + f))
      (∑ w ∈ Finset.Icc ((N : ℤ) - k₀ + 1) ((N : ℤ) - n₀), (1 : ℝ) / ((w : ℝ) - f))
    rw [abs_neg] at htri
    linarith [show 4 * (k₀ : ℝ) / (N : ℝ) + 4 * (k₀ : ℝ) / (N : ℝ) = 8 * (k₀ : ℝ) / (N : ℝ) by ring]
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    (Eventually.of_forall (fun _ => abs_nonneg _)) hbd

private lemma tendsto_sum_Icc_paired_tail {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) (M n₀ : ℤ) :
    Tendsto
      (fun N : ℕ => ∑ w ∈ Finset.Icc (M + 1) ((N : ℤ) - n₀.natAbs),
        ((1 : ℝ) / ((w : ℝ) - f) - 1 / ((w : ℝ) + f)))
      atTop (𝓝 (∑' n : ℕ, 2 * f / (((M + 1 + (n : ℤ) : ℤ) : ℝ) ^ 2 - f ^ 2))) := by
  let k₀ : ℕ := n₀.natAbs
  have hlim := (summable_tail_two_mul_fract hf0 hf1 M).hasSum.tendsto_sum_nat
  have hlen : Tendsto (fun N : ℕ => ((N : ℤ) - k₀ - M).toNat) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨k₀ + (max M 0).natAbs + b, fun N hN => by omega⟩)
  refine (hlim.comp hlen).congr' ?_
  filter_upwards [eventually_ge_atTop (k₀ + (max M 0).natAbs + 1)] with N hN
  dsimp only [Function.comp_def]
  refine Finset.sum_bij (fun n _ => M + 1 + (n : ℤ))
    (fun n hn => by rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h => by omega)
    (fun w hw => by rw [Finset.mem_Icc] at hw; exact ⟨(w - (M + 1)).toNat,
      Finset.mem_range.mpr (by omega), by omega⟩)
    (fun n _ => ?_)
  have hz_ne : ∀ s : ℝ, -1 < s → s < 1 → s ≠ 0 → ∀ z : ℤ, (z : ℝ) + s ≠ 0 := by
    intro s hs0 hs1 hsn z hz
    rcases lt_trichotomy z 0 with hzn | rfl | hzp
    · have : (z : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hzn
      linarith
    · rw [Int.cast_zero, zero_add] at hz; exact hsn hz
    · have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hzp
      linarith
  have h1 : ((M + 1 + (n : ℤ) : ℤ) : ℝ) - f ≠ 0 := by
    rw [sub_eq_add_neg]; exact hz_ne (-f) (by linarith) (by linarith) (by linarith) _
  have h2 : ((M + 1 + (n : ℤ) : ℤ) : ℝ) + f ≠ 0 := hz_ne f (by linarith) hf1 hf0.ne' _
  have h12 : (((M + 1 + (n : ℤ) : ℤ) : ℝ) ^ 2 - f ^ 2) ≠ 0 := by
    rw [sq_sub_sq]; exact mul_ne_zero h2 h1
  push_cast at h1 h2 h12 ⊢
  rw [div_sub_div _ _ h1 h2, div_eq_div_iff h12 (mul_ne_zero h1 h2)]
  ring

/-- General exact inner-sum identity valid for all `x ∈ ℝ \ ℤ` and `L ≤ R + 1`, handling both
`B ≤ A` and `A < B`. -/
theorem sum_Icc_inv_sub_eq {x : ℝ} (hx : ∀ m : ℤ, x ≠ m) {L R : ℤ} (hLR : L ≤ R + 1) :
    let n₀ : ℤ := ⌊x⌋;
    let f : ℝ := Int.fract x;
    let A : ℤ := -L + n₀;
    let B : ℤ := R - n₀;
    ∑ w ∈ Finset.Icc L R, (1 : ℝ) / (x - (w : ℝ)) =
      Real.pi * Real.cot (Real.pi * x) +
        ∑ w ∈ Finset.Icc (B + 1) A, (1 : ℝ) / ((w : ℝ) - f) -
        ∑ w ∈ Finset.Icc (A + 1) B, (1 : ℝ) / ((w : ℝ) + f) +
        ∑' n : ℕ, 2 * f / (((max A B + 1 + (n : ℤ) : ℤ) : ℝ) ^ 2 - f ^ 2) := by
  intro n₀ f A B
  have hxf : (n₀ : ℝ) + f = x := Int.floor_add_fract x
  have hf0 : 0 < f := lt_of_le_of_ne (Int.fract_nonneg x)
    (Ne.symm fun h0 => hx n₀ (by rw [h0, add_zero] at hxf; exact hxf.symm))
  have hf1 : f < 1 := Int.fract_lt_one x
  let M : ℤ := max A B
  let k₀ : ℕ := n₀.natAbs
  have hk₀_bd : -(k₀ : ℤ) ≤ n₀ ∧ n₀ ≤ (k₀ : ℤ) := by dsimp [k₀]; omega
  let s1 : ℝ := ∑ w ∈ Finset.Icc (B + 1) A, (1 : ℝ) / ((w : ℝ) - f)
  let s2 : ℝ := ∑ w ∈ Finset.Icc (A + 1) B, (1 : ℝ) / ((w : ℝ) + f)
  have hcomb : Tendsto
      (fun N : ℕ =>
        ∑ w ∈ Finset.Icc (-(N : ℤ)) N, (1 : ℝ) / (x - (w : ℝ)) + s1 - s2 +
          ∑ w ∈ Finset.Icc (M + 1) ((N : ℤ) - k₀), ((1 : ℝ) / ((w : ℝ) - f) - 1 / ((w : ℝ) + f)) +
          (-∑ w ∈ Finset.Icc ((N : ℤ) - k₀ + 1) ((N : ℤ) + n₀), (1 : ℝ) / ((w : ℝ) + f) +
            ∑ w ∈ Finset.Icc ((N : ℤ) - k₀ + 1) ((N : ℤ) - n₀), (1 : ℝ) / ((w : ℝ) - f)))
      atTop (𝓝 (Real.pi * Real.cot (Real.pi * x) + s1 - s2 +
        ∑' n : ℕ, 2 * f / (((M + 1 + (n : ℤ) : ℤ) : ℝ) ^ 2 - f ^ 2))) := by
    have h1 := (((tendsto_sum_Icc_inv_sub_eq_pi_mul_cot hx).add
      (tendsto_const_nhds (x := s1))).sub (tendsto_const_nhds (x := s2))).add
      (tendsto_sum_Icc_paired_tail hf0 hf1 M n₀)
    simpa [k₀, add_zero] using h1.add (tendsto_sum_Icc_tail_vanish hf0 hf1 n₀)
  have hev : ∀ᶠ N : ℕ in atTop,
      ∑ w ∈ Finset.Icc L R, (1 : ℝ) / (x - (w : ℝ)) =
        ∑ w ∈ Finset.Icc (-(N : ℤ)) N, (1 : ℝ) / (x - (w : ℝ)) + s1 - s2 +
          ∑ w ∈ Finset.Icc (M + 1) ((N : ℤ) - k₀), ((1 : ℝ) / ((w : ℝ) - f) - 1 / ((w : ℝ) + f)) +
          (-∑ w ∈ Finset.Icc ((N : ℤ) - k₀ + 1) ((N : ℤ) + n₀), (1 : ℝ) / ((w : ℝ) + f) +
            ∑ w ∈ Finset.Icc ((N : ℤ) - k₀ + 1) ((N : ℤ) - n₀), (1 : ℝ) / ((w : ℝ) - f)) := by
    filter_upwards [eventually_ge_atTop (L.natAbs + R.natAbs + M.natAbs + k₀ + 2)] with N hN
    have hL_bd : -(L.natAbs : ℤ) ≤ L ∧ L ≤ (L.natAbs : ℤ) := by omega
    have hR_bd : -(R.natAbs : ℤ) ≤ R ∧ R ≤ (R.natAbs : ℤ) := by omega
    have hM_bd : -(M.natAbs : ℤ) ≤ M ∧ M ≤ (M.natAbs : ℤ) := by omega
    have hsplitN : ∑ w ∈ Finset.Icc (-(N : ℤ)) N, (1 : ℝ) / (x - (w : ℝ)) =
        ∑ w ∈ Finset.Icc (-(N : ℤ)) (L - 1), (1 : ℝ) / (x - (w : ℝ)) +
          ∑ w ∈ Finset.Icc L R, (1 : ℝ) / (x - (w : ℝ)) +
          ∑ w ∈ Finset.Icc (R + 1) N, (1 : ℝ) / (x - (w : ℝ)) := by
      rw [sum_Icc_split (b := L) (by omega) (by omega),
        sum_Icc_split (b := R + 1) hLR (by omega)]; ring
    have hleft : ∑ w ∈ Finset.Icc (-(N : ℤ)) (L - 1), (1 : ℝ) / (x - (w : ℝ)) =
        ∑ w ∈ Finset.Icc (A + 1) ((N : ℤ) + n₀), (1 : ℝ) / ((w : ℝ) + f) := by
      rw [sum_Icc_shift_neg_add (-(N : ℤ)) (L - 1) n₀,
        show -(L - 1) + n₀ = A + 1 by omega, show -(-(N : ℤ)) + n₀ = (N : ℤ) + n₀ by omega]
      exact Finset.sum_congr rfl (fun w _ => by
        rw [show x - (((n₀ - w : ℤ) : ℝ)) = (w : ℝ) + f by rw [← hxf]; push_cast; ring])
    have hright : -∑ w ∈ Finset.Icc (R + 1) N, (1 : ℝ) / (x - (w : ℝ)) =
        ∑ w ∈ Finset.Icc (B + 1) ((N : ℤ) - n₀), (1 : ℝ) / ((w : ℝ) - f) := by
      rw [sum_Icc_shift_sub (R + 1) N n₀, ← Finset.sum_neg_distrib,
        show R + 1 - n₀ = B + 1 by omega]
      exact Finset.sum_congr rfl (fun w _ => by
        rw [show x - (((w + n₀ : ℤ) : ℝ)) = -((w : ℝ) - f) by rw [← hxf]; push_cast; ring,
          div_neg, neg_neg])
    have hs2_eq : Finset.Icc (A + 1) (M + 1 - 1) = Finset.Icc (A + 1) B := by
      ext w; simp only [Finset.mem_Icc]; omega
    have hs1_eq : Finset.Icc (B + 1) (M + 1 - 1) = Finset.Icc (B + 1) A := by
      ext w; simp only [Finset.mem_Icc]; omega
    have hNk_eq : (N : ℤ) - (k₀ : ℤ) + 1 - 1 = (N : ℤ) - (k₀ : ℤ) := by omega
    have hAM : ∑ w ∈ Finset.Icc (A + 1) ((N : ℤ) + n₀), (1 : ℝ) / ((w : ℝ) + f) =
        s2 + ∑ w ∈ Finset.Icc (M + 1) ((N : ℤ) - k₀), (1 : ℝ) / ((w : ℝ) + f) +
          ∑ w ∈ Finset.Icc ((N : ℤ) - k₀ + 1) ((N : ℤ) + n₀), (1 : ℝ) / ((w : ℝ) + f) := by
      rw [sum_Icc_split (b := M + 1) (by omega : A + 1 ≤ M + 1) (by omega),
        sum_Icc_split (b := (N : ℤ) - k₀ + 1) (by omega : M + 1 ≤ (N : ℤ) - k₀ + 1) (by omega),
        hs2_eq, hNk_eq]
      dsimp only [s2]
      ring
    have hBM : ∑ w ∈ Finset.Icc (B + 1) ((N : ℤ) - n₀), (1 : ℝ) / ((w : ℝ) - f) =
        s1 + ∑ w ∈ Finset.Icc (M + 1) ((N : ℤ) - k₀), (1 : ℝ) / ((w : ℝ) - f) +
          ∑ w ∈ Finset.Icc ((N : ℤ) - k₀ + 1) ((N : ℤ) - n₀), (1 : ℝ) / ((w : ℝ) - f) := by
      rw [sum_Icc_split (b := M + 1) (by omega : B + 1 ≤ M + 1) (by omega),
        sum_Icc_split (b := (N : ℤ) - k₀ + 1) (by omega : M + 1 ≤ (N : ℤ) - k₀ + 1) (by omega),
        hs1_eq, hNk_eq]
      dsimp only [s1]
      ring
    rw [Finset.sum_sub_distrib]; linarith
  exact tendsto_nhds_unique tendsto_const_nhds (hcomb.congr' (hev.mono (fun _ h => h.symm)))

/-! ### Floor, cardinality, and asymptotic helper lemmas -/

private lemma floor_add_int_ub (x : ℝ) (m : ℤ) :
    ((⌊x⌋ + m : ℤ) : ℝ) ≤ x + (m : ℝ) := by
  push_cast; linarith [Int.floor_le x]

private lemma floor_add_int_lb (x : ℝ) (m : ℤ) :
    x + (m : ℝ) - 1 < ((⌊x⌋ + m : ℤ) : ℝ) := by
  push_cast; linarith [Int.lt_floor_add_one x]

private lemma int_card_Icc_le_of_real {a b : ℤ} {U : ℝ} (hU : 0 ≤ U)
    (h : a ≤ b → (b : ℝ) - (a : ℝ) ≤ U) :
    ((Finset.Icc (a + 1) b).card : ℝ) ≤ U := by
  rw [Int.card_Icc]
  by_cases hab : a ≤ b
  · have hZ : (((b + 1 - (a + 1)).toNat : ℕ) : ℝ) = ((b - a : ℤ) : ℝ) := by
      exact_mod_cast (show ((b + 1 - (a + 1)).toNat : ℤ) = b - a by omega)
    rw [hZ]; push_cast; exact h hab
  · have h0 : (b + 1 - (a + 1)).toNat = 0 := by omega
    rw [h0, Nat.cast_zero]; exact hU

private lemma int_mul_ge_div {n d N : ℤ} (hd : 0 < d) (h : ⌊(N : ℝ) / (d : ℝ)⌋ < n) :
    (N : ℝ) ≤ (d : ℝ) * (n : ℝ) := by
  have hcR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  have hlt : (N : ℝ) / (d : ℝ) < (n : ℝ) := Int.floor_lt.mp h
  exact (div_lt_iff₀ hcR).mp hlt |>.le.trans_eq (mul_comm _ _)

private lemma int_mul_gt_div_add_one {n d N : ℤ} (hd : 0 < d) (h : ⌊(N : ℝ) / (d : ℝ)⌋ < n) :
    (N : ℝ) + 1 ≤ (d : ℝ) * (n : ℝ) := by
  have hcR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  have hlt : (N : ℝ) / (d : ℝ) < (n : ℝ) := Int.floor_lt.mp h
  have h1 : (N : ℝ) < ((d * n : ℤ) : ℝ) := by
    push_cast; linarith [(div_lt_iff₀ hcR).mp hlt]
  have hZ : N < d * n := by exact_mod_cast h1
  exact_mod_cast (by omega : N + 1 ≤ d * n)

private lemma inv_sum_le_of_lb {A B : ℤ} {s L U : ℝ} (hL : 0 < L)
    (hcard : ((Finset.Icc (A + 1) B).card : ℝ) ≤ U)
    (hterm : ∀ w ∈ Finset.Icc (A + 1) B, L ≤ (w : ℝ) + s) :
    |∑ w ∈ Finset.Icc (A + 1) B, (1 : ℝ) / ((w : ℝ) + s)| ≤ U / L := by
  have hle : ∀ w ∈ Finset.Icc (A + 1) B,
      0 ≤ (1 : ℝ) / ((w : ℝ) + s) ∧ (1 : ℝ) / ((w : ℝ) + s) ≤ 1 / L := fun w hw =>
    ⟨div_nonneg zero_le_one (lt_of_lt_of_le hL (hterm w hw)).le,
      one_div_le_one_div_of_le hL (hterm w hw)⟩
  rw [abs_of_nonneg (Finset.sum_nonneg (fun w hw => (hle w hw).1))]
  calc ∑ w ∈ Finset.Icc (A + 1) B, (1 : ℝ) / ((w : ℝ) + s)
      ≤ (Finset.Icc (A + 1) B).card • (1 / L) :=
        Finset.sum_le_card_nsmul _ _ _ (fun w hw => (hle w hw).2)
    _ = ((Finset.Icc (A + 1) B).card : ℝ) * (1 / L) := nsmul_eq_mul _ _
    _ ≤ U * (1 / L) := mul_le_mul_of_nonneg_right hcard (div_nonneg zero_le_one hL.le)
    _ = U / L := mul_one_div U L

private lemma tail_le_inv {f W : ℝ} (hf0 : 0 < f) (hf1 : f < 1) {M : ℤ} (hM : 1 ≤ M)
    (hW : 0 < W) (hMW : W ≤ (M : ℝ)) :
    |∑' n : ℕ, 2 * f / (((M + 1 + (n : ℤ) : ℤ) : ℝ) ^ 2 - f ^ 2)| ≤ 2 / W := by
  have htail := tsum_tail_two_mul_fract_nonneg_le hf0 hf1 hM
  rw [abs_of_nonneg htail.1]
  exact htail.2.trans (div_le_div_of_nonneg_left (by positivity) hW hMW)

private lemma div_le_two_mul_div {x y u : ℝ} (hx : 0 < x) (hy : 0 < y) (hyx : y ≤ 2 * x)
    (hu : 1 ≤ u) :
    1 / x ≤ 2 * (u / y) := by
  have h1 : 1 / x = 2 / (2 * x) := by field_simp [hx.ne']
  have h2 : 2 / (2 * x) ≤ 2 / y := div_le_div_of_nonneg_left (by positivity) hy hyx
  have h3 : 2 / y ≤ 2 * u / y :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hu) hy.le
  linarith [show 2 * u / y = 2 * (u / y) by ring]

private lemma inv_sub_add_tail_ne {w : ℤ} {f : ℝ} (hw : 1 < (w : ℝ)) (hf0 : 0 < f) (hf1 : f < 1) :
    -(1 / ((w : ℝ) + f)) ≠ 2 * f / ((w : ℝ) ^ 2 - f ^ 2) := by
  intro heq
  have hp : (w : ℝ) + f ≠ 0 := by linarith
  have hm : (w : ℝ) - f ≠ 0 := by linarith
  have hsq : (w : ℝ) ^ 2 - f ^ 2 ≠ 0 := by nlinarith
  have h0 : (1 : ℝ) / ((w : ℝ) - f) = 0 := by
    calc (1 : ℝ) / ((w : ℝ) - f)
        = 2 * f / ((w : ℝ) ^ 2 - f ^ 2) + 1 / ((w : ℝ) + f) := by
          field_simp [hp, hm, hsq]; ring
      _ = 0 := by linarith
  linarith [div_pos zero_lt_one (by linarith : (0 : ℝ) < (w : ℝ) - f)]

private lemma inv_add_sub_tail_ne {w : ℤ} {f : ℝ} (hw : 1 < (w : ℝ)) (hf0 : 0 < f) (hf1 : f < 1) :
    1 / ((w : ℝ) - f) ≠ 2 * f / ((w : ℝ) ^ 2 - f ^ 2) := by
  intro heq
  have hp : (w : ℝ) + f ≠ 0 := by linarith
  have hm : (w : ℝ) - f ≠ 0 := by linarith
  have hsq : (w : ℝ) ^ 2 - f ^ 2 ≠ 0 := by nlinarith
  have h0 : (1 : ℝ) / ((w : ℝ) + f) = 0 := by
    calc (1 : ℝ) / ((w : ℝ) + f)
        = 1 / ((w : ℝ) - f) - 2 * f / ((w : ℝ) ^ 2 - f ^ 2) := by
          field_simp [hp, hm, hsq]; ring
      _ = 0 := by linarith
  linarith [div_pos zero_lt_one (by linarith : (0 : ℝ) < (w : ℝ) + f)]

/-! ### `T_m^{(1)}(k)` exact identity, sharp condition, counterexample, and bound -/

/-- Exact general inner-sum identity for `t1InnerSum`, valid for all `k : ℕ`, `0 < c`, and
`α * v ∉ ℤ`. -/
theorem t1InnerSum_eq (k : ℕ) {c : ℤ} (d : ℤ) {α : ℝ} {v : ℤ}
    (hc : 0 < c) (hx : ∀ m : ℤ, α * (v : ℝ) ≠ m) :
    let n₀ : ℤ := ⌊α * (v : ℝ)⌋;
    let f : ℝ := Int.fract (α * (v : ℝ));
    let A : ℤ := ⌊((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ)⌋ + n₀;
    let B : ℤ := ⌊((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ)⌋ - n₀;
    t1InnerSum k c d α v =
      Real.pi * Real.cot (Real.pi * (α * (v : ℝ))) +
        ∑ w ∈ Finset.Icc (B + 1) A, (1 : ℝ) / ((w : ℝ) - f) -
        ∑ w ∈ Finset.Icc (A + 1) B, (1 : ℝ) / ((w : ℝ) + f) +
        ∑' n : ℕ, 2 * f / (((max A B + 1 + (n : ℤ) : ℤ) : ℝ) ^ 2 - f ^ 2) := by
  have hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
  let L : ℤ := ⌈(-((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ))⌉
  let R : ℤ := ⌊(((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ))⌋
  have hle_real : (-((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ)) ≤
      (((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ)) := by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [div_le_div_iff_of_pos_right hcR]; linarith
  have hLR : L ≤ R + 1 := by
    have h1 := Int.ceil_lt_add_one (-((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ))
    have h2 := Int.lt_floor_add_one (((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ))
    have hZ : L < R + 2 := by exact_mod_cast (by linarith : (L : ℝ) < (R : ℝ) + 2)
    omega
  have hL : -L = ⌊((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ)⌋ := by
    dsimp [L]
    rw [show (-((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ)) =
        -(((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ)) by ring, Int.ceil_neg, neg_neg]
  have hid := sum_Icc_inv_sub_eq hx hLR
  dsimp at hid; rw [hL] at hid; rw [t1InnerSum_def]; exact hid

/-- Sharp sufficient condition `0 ≤ d * v + c * ⌊α * v⌋` under which the printed identity
`\eqref{sum}` holds verbatim. -/
theorem t1InnerSum_eq_of_nonneg (k : ℕ) {c d : ℤ} {α : ℝ} {v : ℤ}
    (hc : 0 < c) (hx : ∀ m : ℤ, α * (v : ℝ) ≠ m)
    (hpos : 0 ≤ d * v + c * ⌊α * (v : ℝ)⌋) :
    let n₀ : ℤ := ⌊α * (v : ℝ)⌋;
    let f : ℝ := Int.fract (α * (v : ℝ));
    let A : ℤ := ⌊((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ)⌋ + n₀;
    let B : ℤ := ⌊((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ)⌋ - n₀;
    t1InnerSum k c d α v =
      Real.pi * Real.cot (Real.pi * (α * (v : ℝ))) +
        ∑ w ∈ Finset.Icc (B + 1) A, (1 : ℝ) / ((w : ℝ) - f) +
        ∑' n : ℕ, 2 * f / (((A + 1 + (n : ℤ) : ℤ) : ℝ) ^ 2 - f ^ 2) := by
  intro n₀ f A B
  have hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
  have hBA : B ≤ A := by
    have hdiff : 0 ≤ ((d * v + c * n₀ : ℤ) : ℝ) := by exact_mod_cast hpos
    have hle : ((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ) - (n₀ : ℝ) ≤
        ((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ) + (n₀ : ℝ) := by
      rw [← sub_nonneg, show ((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ) + (n₀ : ℝ) -
          (((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ) - (n₀ : ℝ)) =
          2 * ((d * v + c * n₀ : ℤ) : ℝ) / (c : ℝ) by push_cast; field_simp [hcR.ne']; ring]
      exact div_nonneg (by linarith) hcR.le
    have hfl := Int.floor_mono hle
    rwa [Int.floor_sub_intCast, Int.floor_add_intCast] at hfl
  have hid := t1InnerSum_eq k d hc hx
  dsimp at hid
  rw [hid, Finset.Icc_eq_empty_of_lt (by omega : B < A + 1), Finset.sum_empty, sub_zero,
    max_eq_left hBA]

/-- Shows that `c ≤ η * v` implies `0 ≤ d * v + c * ⌊α * v⌋` when `c > 0` and `η = c α + d`. -/
lemma nonneg_of_le_eta_mul {c d v : ℤ} {α : ℝ} (hc : 0 < c)
    (hcv : (c : ℝ) ≤ ((c : ℝ) * α + (d : ℝ)) * (v : ℝ)) :
    0 ≤ d * v + c * ⌊α * (v : ℝ)⌋ := by
  have hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
  have hf1 : Int.fract (α * (v : ℝ)) < 1 := Int.fract_lt_one _
  have hfloor : (⌊α * (v : ℝ)⌋ : ℝ) = α * (v : ℝ) - Int.fract (α * (v : ℝ)) := by
    linarith [Int.floor_add_fract (α * (v : ℝ))]
  have hlt : (-1 : ℤ) < d * v + c * ⌊α * (v : ℝ)⌋ := by
    exact_mod_cast (by push_cast; rw [hfloor]; nlinarith :
      (-1 : ℝ) < ((d * v + c * ⌊α * (v : ℝ)⌋ : ℤ) : ℝ))
  omega

private lemma irrational_sub_rat_mul_div {α : ℝ} (hα : Irrational α) (q : ℚ) (hq : q ≠ 0)
    (r : ℚ) : Irrational ((q : ℝ) * α + (r : ℝ)) := by
  simpa [add_comm] using (hα.ratCast_mul hq).ratCast_add r

private lemma irrational_mul_nz {α : ℝ} (hα : Irrational α) {v : ℤ} (hv : v ≠ 0) :
    ∀ m : ℤ, α * (v : ℝ) ≠ m := by
  intro m hm
  refine hα.ne_rat ((m : ℚ) / (v : ℚ)) ?_
  have hvR : (v : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hv
  push_cast; rw [eq_div_iff hvR]; exact hm

private lemma fract_pos_of_ne_int {x : ℝ} (hx : ∀ m : ℤ, x ≠ m) : 0 < Int.fract x := by
  have hne : Int.fract x ≠ 0 := fun h0 =>
    hx ⌊x⌋ (by have := Int.floor_add_fract x; rw [h0, add_zero] at this; exact this.symm)
  exact lt_of_le_of_ne (Int.fract_nonneg x) hne.symm

/-- Explicit counterexample showing verbatim `\eqref{sum}` (`main.tex:726-732`) fails at
`c = 2, d = 1, α = √2 / 10 - 1 / 2, v = 1, k = 10`, even though all standing hypotheses hold. -/
theorem eqref_sum_counterexample :
    let c : ℤ := 2;
    let d : ℤ := 1;
    let α : ℝ := Real.sqrt 2 / 10 - 1 / 2;
    let v : ℤ := 1;
    let k : ℕ := 10;
    let η : ℝ := (c : ℝ) * α + (d : ℝ);
    Irrational α ∧ 0 < c ∧ 0 < η ∧ v ∈ Finset.Icc (1 : ℤ) ⌊(k : ℝ) / η⌋ ∧
    t1InnerSum k c d α v ≠
      Real.pi * Real.cot (Real.pi * (α * (v : ℝ))) +
        ∑ w ∈ Finset.Icc
            (⌊((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ) - (⌊α * (v : ℝ)⌋ : ℝ)⌋ + 1)
            ⌊((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ) + (⌊α * (v : ℝ)⌋ : ℝ)⌋,
          (1 : ℝ) / ((w : ℝ) - Int.fract (α * (v : ℝ))) +
        ∑' w : {w : ℤ //
            ((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ) + (⌊α * (v : ℝ)⌋ : ℝ) < (w : ℝ)},
          (2 * Int.fract (α * (v : ℝ))) /
            ((w : ℝ) ^ 2 - Int.fract (α * (v : ℝ)) ^ 2) := by
  intro c d α v k η
  have hα : Irrational α := by
    simpa [α, div_eq_mul_inv, mul_comm, sub_eq_add_neg] using
      irrational_sub_rat_mul_div irrational_sqrt_two (1 / 10) (by norm_num) (-1 / 2)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hs2_lo : (1.4 : ℝ) < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hs2_hi : Real.sqrt 2 < (1.5 : ℝ) := by nlinarith [Real.sqrt_nonneg 2]
  have hη : 0 < η := by dsimp [η, c, d, α]; linarith
  have hv_mem : v ∈ Finset.Icc (1 : ℤ) ⌊(k : ℝ) / η⌋ :=
    Finset.mem_Icc.mpr
      ⟨le_rfl, Int.le_floor.mpr ((le_div_iff₀ hη).mpr (by dsimp [v, k, η, c, d, α]; linarith))⟩
  refine ⟨hα, by omega, hη, hv_mem, ?_⟩
  have hfl : ⌊α * (v : ℝ)⌋ = -1 := by rw [Int.floor_eq_iff]; dsimp [α, v]; constructor <;> linarith
  have hx := irrational_mul_nz hα (v := v) (by decide)
  have hf0 := fract_pos_of_ne_int hx
  have hf1 := Int.fract_lt_one (α * (v : ℝ))
  have hA : ⌊((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ)⌋ + ⌊α * (v : ℝ)⌋ = 4 := by
    rw [hfl, show ⌊((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ)⌋ = 5 from
      Int.floor_eq_iff.mpr (by dsimp [k, c, d, v]; norm_num)]; norm_num
  have hB : ⌊((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ)⌋ - ⌊α * (v : ℝ)⌋ = 5 := by
    rw [hfl, show ⌊((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ)⌋ = 4 from
      Int.floor_eq_iff.mpr (by dsimp [k, c, d, v]; norm_num)]; norm_num
  have hLHS := t1InnerSum_eq k d (by omega : 0 < c) hx
  dsimp at hLHS; rw [hA, hB] at hLHS
  rw [Finset.Icc_eq_empty_of_lt (by omega : (4 : ℤ) < 5 + 1),
    show Finset.Icc ((4 : ℤ) + 1) 5 = {5} by
      ext w; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega,
    show max (4 : ℤ) 5 = 5 by decide, Finset.sum_empty, add_zero, Finset.sum_singleton] at hLHS
  have hRHS_mid : Finset.Icc (⌊((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ) - (⌊α * (v : ℝ)⌋ : ℝ)⌋ + 1)
      ⌊((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ) + (⌊α * (v : ℝ)⌋ : ℝ)⌋ = ∅ := by
    rw [Int.floor_sub_intCast, Int.floor_add_intCast, hB, hA]
    exact Finset.Icc_eq_empty_of_lt (by omega)
  have htsum_eq :
      (∑' w : {w : ℤ // ((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ) + (⌊α * (v : ℝ)⌋ : ℝ) < (w : ℝ)},
          (2 * Int.fract (α * (v : ℝ))) / ((w : ℝ) ^ 2 - Int.fract (α * (v : ℝ)) ^ 2)) =
        2 * Int.fract (α * (v : ℝ)) / ((5 : ℝ) ^ 2 - Int.fract (α * (v : ℝ)) ^ 2) +
          ∑' n : ℕ, 2 * Int.fract (α * (v : ℝ)) /
            (((5 + 1 + (n : ℤ) : ℤ) : ℝ) ^ 2 - Int.fract (α * (v : ℝ)) ^ 2) := by
    rw [tsum_subtype_gt_eq_tsum_nat _ (fun w => (2 * Int.fract (α * (v : ℝ))) /
        ((w : ℝ) ^ 2 - Int.fract (α * (v : ℝ)) ^ 2)), Int.floor_add_intCast, hA,
      (summable_tail_two_mul_fract hf0 hf1 4).tsum_eq_zero_add]
    refine congrArg₂ (· + ·) (by push_cast; ring) (tsum_congr fun n => by push_cast; ring)
  rw [hLHS, hRHS_mid, Finset.sum_empty, add_zero, htsum_eq]
  intro heq
  exact inv_sub_add_tail_ne (w := 5) (by norm_num) hf0 hf1 (by linarith)

/-- Uniform asymptotic inner-sum estimate `\eqref{t_m^1-4}` for `T_m^{(1)}(k)`. -/
theorem t1InnerSum_asymp_bound {α : ℝ} (hα : Irrational α) {c d : ℤ}
    (hc : 0 < c) (hη : 0 < (c : ℝ) * α + (d : ℝ)) :
    ∃ k₀ : ℕ, ∃ C > 0, ∀ k : ℕ, k₀ ≤ k →
      ∀ v ∈ Finset.Icc (1 : ℤ) ⌊(k : ℝ) / ((c : ℝ) * α + (d : ℝ))⌋,
        |t1InnerSum k c d α v - Real.pi * Real.cot (Real.pi * (α * (v : ℝ)))| ≤
          C * ((v : ℝ) / ((k : ℝ) - ((c : ℝ) * α + (d : ℝ)) * (v : ℝ) + 1)) := by
  let η : ℝ := (c : ℝ) * α + (d : ℝ)
  have hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
  refine ⟨4 * c.natAbs, 2 * η + 17 * (c : ℝ), by linarith, fun k hk v hv => ?_⟩
  rw [Finset.mem_Icc] at hv
  have hv_pos : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv.1
  have hkv_nn : 0 ≤ (k : ℝ) - η * (v : ℝ) := by
    linarith [(le_div_iff₀ hη).mp (Int.le_floor.mp hv.2)]
  have hk_ge : 4 * (c : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 4 * c ≤ (k : ℤ))
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hden_pos : 0 < (k : ℝ) - η * (v : ℝ) + 1 := by linarith
  have hden_le : (k : ℝ) - η * (v : ℝ) + 1 ≤ 2 * (k : ℝ) := by
    linarith [mul_pos hη (by linarith : (0 : ℝ) < (v : ℝ))]
  have hk_inv := div_le_two_mul_div hk_pos hden_pos hden_le hv_pos
  have hx := irrational_mul_nz hα (by omega : v ≠ 0)
  have hf0 := fract_pos_of_ne_int hx
  have hf1 := Int.fract_lt_one (α * (v : ℝ))
  set n₀ : ℤ := ⌊α * (v : ℝ)⌋
  set f : ℝ := Int.fract (α * (v : ℝ))
  set A : ℤ := ⌊((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ)⌋ + n₀
  set B : ℤ := ⌊((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ)⌋ - n₀
  set M : ℤ := max A B
  have hxf : (n₀ : ℝ) + f = α * (v : ℝ) := Int.floor_add_fract _
  have hid := t1InnerSum_eq k d hc hx; dsimp at hid
  have hA_lo : (k : ℝ) / (c : ℝ) - 1 < (A : ℝ) + 1 := by
    have hfl := floor_add_int_lb (((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ)) n₀
    have hid1 : ((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ) + (n₀ : ℝ) =
        ((k : ℝ) + η * (v : ℝ)) / (c : ℝ) - f := by
      dsimp [η]; field_simp [hcR.ne']; linear_combination (c : ℝ) * hxf
    have hlt1 : (k : ℝ) / (c : ℝ) < ((k : ℝ) + η * (v : ℝ)) / (c : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hcR]
      linarith only [mul_pos hη (by linarith only [hv_pos] : (0 : ℝ) < (v : ℝ))]
    linarith only [hfl, hid1, hlt1, hf1]
  have hM_lo : (k : ℝ) / (2 * (c : ℝ)) < (M : ℝ) := by
    have hAM : (A : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left A B
    have hk2 : (k : ℝ) / (2 * (c : ℝ)) + 2 ≤ (k : ℝ) / (c : ℝ) := by
      rw [← sub_nonneg, show (k : ℝ) / (c : ℝ) - ((k : ℝ) / (2 * (c : ℝ)) + 2) =
          ((k : ℝ) - 4 * (c : ℝ)) / (2 * (c : ℝ)) by field_simp [hcR.ne']; ring]
      exact div_nonneg (by linarith only [hk_ge]) (by positivity)
    linarith only [hAM, hA_lo, hk2]
  have hM1 : 1 ≤ M := by
    exact_mod_cast (by exact_mod_cast lt_trans (div_pos hk_pos (by positivity)) hM_lo : 0 < M)
  have htail_le :
      |∑' n : ℕ, 2 * f / (((M + 1 + (n : ℤ) : ℤ) : ℝ) ^ 2 - f ^ 2)| ≤
        8 * (c : ℝ) * ((v : ℝ) / ((k : ℝ) - η * (v : ℝ) + 1)) := by
    have h1 := tail_le_inv hf0 hf1 hM1 (div_pos hk_pos (by positivity)) hM_lo.le
    rw [show 2 / ((k : ℝ) / (2 * (c : ℝ))) = 4 * (c : ℝ) * (1 / (k : ℝ)) by
      field_simp [hcR.ne', hk_pos.ne']; ring] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hk_inv (by positivity)).trans_eq (by ring))
  have hmid1_le :
      |∑ w ∈ Finset.Icc (B + 1) A, (1 : ℝ) / ((w : ℝ) - f)| ≤
        (2 * η + (c : ℝ)) * ((v : ℝ) / ((k : ℝ) - η * (v : ℝ) + 1)) := by
    have hcard : ((Finset.Icc (B + 1) A).card : ℝ) ≤ (2 * η / (c : ℝ) + 1) * (v : ℝ) := by
      refine int_card_Icc_le_of_real (by positivity) (fun _ => ?_)
      have hA_ub := floor_add_int_ub (((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ)) n₀
      have hB_lb := floor_add_int_lb (((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ)) (-n₀)
      have hB_eq : ((⌊((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ)⌋ + -n₀ : ℤ) : ℝ) = (B : ℝ) := by
        dsimp [B]; push_cast; ring
      rw [hB_eq] at hB_lb
      have h1 : (A : ℝ) - (B : ℝ) ≤ 2 * ((d : ℝ) * (v : ℝ) + (c : ℝ) * (n₀ : ℝ)) / (c : ℝ) + 1 := by
        have h2 : ((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ) + (n₀ : ℝ) -
            (((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ) + (-n₀ : ℤ) - 1) =
            2 * ((d : ℝ) * (v : ℝ) + (c : ℝ) * (n₀ : ℝ)) / (c : ℝ) + 1 := by
          push_cast; field_simp [hcR.ne']; ring
        linarith only [hA_ub, hB_lb, h2]
      have h2 : (d : ℝ) * (v : ℝ) + (c : ℝ) * (n₀ : ℝ) ≤ η * (v : ℝ) := by
        have hcn : (c : ℝ) * (n₀ : ℝ) = (c : ℝ) * α * (v : ℝ) - (c : ℝ) * f := by
          calc (c : ℝ) * (n₀ : ℝ) = (c : ℝ) * ((n₀ : ℝ) + f) - (c : ℝ) * f := by ring
            _ = (c : ℝ) * (α * (v : ℝ)) - (c : ℝ) * f := by rw [hxf]
            _ = (c : ℝ) * α * (v : ℝ) - (c : ℝ) * f := by ring
        have hcf_pos : 0 < (c : ℝ) * f := mul_pos hcR hf0
        dsimp [η]; linarith only [hcn, hcf_pos]
      have h3 := div_le_div_of_nonneg_right (by linarith only [h2] :
        2 * ((d : ℝ) * (v : ℝ) + (c : ℝ) * (n₀ : ℝ)) ≤ 2 * η * (v : ℝ)) hcR.le
      have h4 : 2 * η * (v : ℝ) / (c : ℝ) = (2 * η / (c : ℝ)) * (v : ℝ) := by ring
      linarith only [h1, h3, h4, hv_pos]
    have hterm : ∀ w ∈ Finset.Icc (B + 1) A,
        ((k : ℝ) - η * (v : ℝ) + 1) / (c : ℝ) ≤ (w : ℝ) + (-f) := by
      intro w hw; rw [Finset.mem_Icc] at hw
      have hw1 : B + 1 ≤ w := hw.1
      have hB_eq : ⌊((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ)⌋ = B + n₀ := by dsimp [B]; ring
      have hZ := int_mul_gt_div_add_one hc (N := k - d * v) (n := w + n₀) (by
        rw [show ((k - d * v : ℤ) : ℝ) = (k : ℝ) - (d : ℝ) * (v : ℝ) by push_cast; ring, hB_eq]
        omega)
      push_cast at hZ; rw [div_le_iff₀ hcR]
      have hrel : (k : ℝ) - η * (v : ℝ) + 1 =
          ((k : ℝ) - (d : ℝ) * (v : ℝ) + 1) - (c : ℝ) * ((n₀ : ℝ) + f) := by
        dsimp [η]; rw [hxf]; ring
      linarith only [hZ, hrel]
    have hbd := inv_sum_le_of_lb (div_pos hden_pos hcR) hcard hterm
    simp only [← sub_eq_add_neg] at hbd
    exact hbd.trans_eq (by field_simp [hcR.ne', hden_pos.ne'])
  have hmid2_le :
      |∑ w ∈ Finset.Icc (A + 1) B, (1 : ℝ) / ((w : ℝ) + f)| ≤
        8 * (c : ℝ) * ((v : ℝ) / ((k : ℝ) - η * (v : ℝ) + 1)) := by
    have hcard : ((Finset.Icc (A + 1) B).card : ℝ) ≤ 2 := by
      refine int_card_Icc_le_of_real (by norm_num) (fun _ => ?_)
      have hA_lb := floor_add_int_lb (((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ)) n₀
      have hB_ub := floor_add_int_ub (((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ)) (-n₀)
      have hB_eq : ((⌊((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ)⌋ + -n₀ : ℤ) : ℝ) = (B : ℝ) := by
        dsimp [B]; push_cast; ring
      rw [hB_eq] at hB_ub
      have hneg : -((d : ℝ) * (v : ℝ) + (c : ℝ) * (n₀ : ℝ)) < (c : ℝ) := by
        have hcn : (d : ℝ) * (v : ℝ) + (c : ℝ) * (n₀ : ℝ) = η * (v : ℝ) - (c : ℝ) * f := by
          calc (d : ℝ) * (v : ℝ) + (c : ℝ) * (n₀ : ℝ)
              = (d : ℝ) * (v : ℝ) + (c : ℝ) * ((n₀ : ℝ) + f) - (c : ℝ) * f := by ring
            _ = η * (v : ℝ) - (c : ℝ) * f := by rw [hxf]; dsimp [η]; ring
        have hηv : 0 < η * (v : ℝ) := mul_pos hη (by linarith only [hv_pos])
        have hcf : (c : ℝ) * f < (c : ℝ) := mul_lt_of_lt_one_right hcR hf1
        linarith only [hcn, hηv, hcf]
      have h1 : (B : ℝ) - (A : ℝ) <
          2 * (-((d : ℝ) * (v : ℝ) + (c : ℝ) * (n₀ : ℝ))) / (c : ℝ) + 1 := by
        have h2 : ((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ) + ((-n₀ : ℤ) : ℝ) -
            (((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ) + (n₀ : ℝ) - 1) =
            2 * (-((d : ℝ) * (v : ℝ) + (c : ℝ) * (n₀ : ℝ))) / (c : ℝ) + 1 := by
          push_cast; field_simp [hcR.ne']; ring
        linarith only [hA_lb, hB_ub, h2]
      have h2 : 2 * (-((d : ℝ) * (v : ℝ) + (c : ℝ) * (n₀ : ℝ))) / (c : ℝ) < 2 := by
        rw [div_lt_iff₀ hcR]; linarith only [hneg]
      have hBA : B - A ≤ 2 := by
        have : B - A < 3 := by exact_mod_cast (by push_cast; linarith only [h1, h2] :
          ((B - A : ℤ) : ℝ) < 3)
        omega
      exact_mod_cast hBA
    have hterm : ∀ w ∈ Finset.Icc (A + 1) B, (k : ℝ) / (2 * (c : ℝ)) ≤ (w : ℝ) + f := by
      intro w hw; rw [Finset.mem_Icc] at hw
      have hwA : (A : ℝ) + 1 ≤ (w : ℝ) := by exact_mod_cast hw.1
      have hk2 : (k : ℝ) / (2 * (c : ℝ)) + 1 ≤ (k : ℝ) / (c : ℝ) - 1 := by
        rw [← sub_nonneg, show (k : ℝ) / (c : ℝ) - 1 - ((k : ℝ) / (2 * (c : ℝ)) + 1) =
            ((k : ℝ) - 4 * (c : ℝ)) / (2 * (c : ℝ)) by field_simp [hcR.ne']; ring]
        exact div_nonneg (by linarith only [hk_ge]) (by positivity)
      linarith only [hwA, hA_lo, hk2, hf0]
    have hbd := inv_sum_le_of_lb (div_pos hk_pos (by positivity)) hcard hterm
    rw [show 2 / ((k : ℝ) / (2 * (c : ℝ))) = 4 * (c : ℝ) * (1 / (k : ℝ)) by
      field_simp [hcR.ne', hk_pos.ne']; ring] at hbd
    exact hbd.trans ((mul_le_mul_of_nonneg_left hk_inv (by positivity)).trans_eq (by ring))
  have hsub : t1InnerSum k c d α v - Real.pi * Real.cot (Real.pi * (α * (v : ℝ))) =
      ∑ w ∈ Finset.Icc (B + 1) A, (1 : ℝ) / ((w : ℝ) - f) -
        ∑ w ∈ Finset.Icc (A + 1) B, (1 : ℝ) / ((w : ℝ) + f) +
        ∑' n : ℕ, 2 * f / (((M + 1 + (n : ℤ) : ℤ) : ℝ) ^ 2 - f ^ 2) := by
    linarith only [hid]
  rw [hsub]
  calc |∑ w ∈ Finset.Icc (B + 1) A, (1 : ℝ) / ((w : ℝ) - f) -
        ∑ w ∈ Finset.Icc (A + 1) B, (1 : ℝ) / ((w : ℝ) + f) +
        ∑' n : ℕ, 2 * f / (((M + 1 + (n : ℤ) : ℤ) : ℝ) ^ 2 - f ^ 2)|
      ≤ |∑ w ∈ Finset.Icc (B + 1) A, (1 : ℝ) / ((w : ℝ) - f)| +
          |∑ w ∈ Finset.Icc (A + 1) B, (1 : ℝ) / ((w : ℝ) + f)| +
          |∑' n : ℕ, 2 * f / (((M + 1 + (n : ℤ) : ℤ) : ℝ) ^ 2 - f ^ 2)| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ (2 * η + 17 * (c : ℝ)) * ((v : ℝ) / ((k : ℝ) - η * (v : ℝ) + 1)) := by
        linarith only [hmid1_le, hmid2_le, htail_le]

/-! ### `T_m^{(2)}(k)` boundary shift, exact identity, counterexample, and bound -/

/-- Shifted-endpoint relation (`main.tex:771`) for `t2InnerSum` when `0 ≤ K` and `0 < c`. -/
theorem t2InnerSum_add_boundary_eq {K : ℤ} (hK : 0 ≤ K)
    (V : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hc : 0 < V.1 1 0) (α : ℝ) (u : ℤ) :
    let a : ℤ := V.1 0 0;
    let c : ℤ := V.1 1 0;
    let β : ℝ := mobiusAction V α;
    t2InnerSum K V α u +
        1 / (β * (u : ℝ) + (⌊((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ : ℝ) + 1) =
      ∑ w ∈ Finset.Icc (⌈(-((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ))⌉ - 1)
          ⌊(((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ))⌋,
        (1 : ℝ) / (β * (u : ℝ) - (w : ℝ)) := by
  intro a c β
  have hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
  let L₀ : ℤ := ⌈(-((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ))⌉
  let R₀ : ℤ := ⌊(((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ))⌋
  have hle_real : (-((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)) ≤
      (((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ)) := by
    have hKR : (0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    rw [div_le_div_iff_of_pos_right hcR]; linarith
  have hL₀R₀ : L₀ ≤ R₀ + 1 := by
    have h1 := Int.ceil_lt_add_one (-((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ))
    have h2 := Int.lt_floor_add_one (((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ))
    have hZ : L₀ < R₀ + 2 := by exact_mod_cast (by linarith : (L₀ : ℝ) < (R₀ : ℝ) + 2)
    omega
  have hL₀_eq : -L₀ = ⌊((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ := by
    dsimp [L₀]
    rw [show (-((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)) =
        -(((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)) by ring, Int.ceil_neg, neg_neg]
  rw [t2InnerSum_def]
  change (∑ w ∈ Finset.Icc L₀ R₀, (1 : ℝ) / (β * (u : ℝ) - (w : ℝ))) +
      1 / (β * (u : ℝ) + (⌊((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ : ℝ) + 1) =
    ∑ w ∈ Finset.Icc (L₀ - 1) R₀, (1 : ℝ) / (β * (u : ℝ) - (w : ℝ))
  rw [show Finset.Icc (L₀ - 1) R₀ = insert (L₀ - 1) (Finset.Icc L₀ R₀) by
      ext w; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  congr 1
  rw [show ((L₀ - 1 : ℤ) : ℝ) = -(⌊((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ : ℝ) - 1 by
    exact_mod_cast (by omega : L₀ - 1 = -⌊((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ - 1)]
  ring_nf

/-- Exact general identity for the extended `t2InnerSum`, valid for all `0 ≤ K`, `0 < c`, and
`mobiusAction V α * u ∉ ℤ`. -/
theorem t2InnerSum_eq {K : ℤ} (hK : 0 ≤ K)
    (V : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hc : 0 < V.1 1 0) {α : ℝ} {u : ℤ}
    (hx : ∀ m : ℤ, mobiusAction V α * (u : ℝ) ≠ m) :
    let a : ℤ := V.1 0 0;
    let c : ℤ := V.1 1 0;
    let β : ℝ := mobiusAction V α;
    let m₀ : ℤ := ⌊β * (u : ℝ)⌋;
    let g : ℝ := Int.fract (β * (u : ℝ));
    let A : ℤ := ⌊((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ + m₀ + 1;
    let B : ℤ := ⌊((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ - m₀;
    t2InnerSum K V α u +
        1 / (β * (u : ℝ) + (⌊((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ : ℝ) + 1) =
      Real.pi * Real.cot (Real.pi * (β * (u : ℝ))) +
        ∑ w ∈ Finset.Icc (B + 1) A, (1 : ℝ) / ((w : ℝ) - g) -
        ∑ w ∈ Finset.Icc (A + 1) B, (1 : ℝ) / ((w : ℝ) + g) +
        ∑' n : ℕ, 2 * g / (((max A B + 1 + (n : ℤ) : ℤ) : ℝ) ^ 2 - g ^ 2) := by
  intro a c β m₀ g A B
  have hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
  let L : ℤ := ⌈(-((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ))⌉ - 1
  let R : ℤ := ⌊(((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ))⌋
  have hle_real : (-((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)) ≤
      (((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ)) := by
    have hKR : (0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    rw [div_le_div_iff_of_pos_right hcR]; linarith
  have hLR : L ≤ R + 1 := by
    have h1 := Int.ceil_lt_add_one (-((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ))
    have h2 := Int.lt_floor_add_one (((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ))
    have hL1 : ((L + 1 : ℤ) : ℝ) =
        (⌈(-((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ))⌉ : ℝ) := by
      dsimp [L]; push_cast; ring
    have hZ : L + 1 < R + 2 := by
      exact_mod_cast (by linarith : ((L + 1 : ℤ) : ℝ) < (R : ℝ) + 2)
    omega
  have hL : -L = ⌊((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ + 1 := by
    dsimp [L]
    rw [show (-((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)) =
        -(((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)) by ring, Int.ceil_neg]; omega
  have hid := sum_Icc_inv_sub_eq hx hLR
  dsimp at hid
  rw [hL, show ⌊((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ + 1 + m₀ = A by omega] at hid
  rw [t2InnerSum_add_boundary_eq hK V hc α u]; exact hid

/-- Explicit counterexample showing the verbatim printed `T_m^{(2)}(k)` expansion (`main.tex`
lines 774–778) fails at `V = !![1, 1; 3, 4], α = √2 / 10 - 1, u = 1, k = 15` (`K = 10`). -/
theorem l774_counterexample :
    let V : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 1; 3, 4], by decide⟩;
    let a : ℤ := V.1 0 0;
    let c : ℤ := V.1 1 0;
    let α : ℝ := Real.sqrt 2 / 10 - 1;
    let η : ℝ := (c : ℝ) * α + (V.1 1 1 : ℝ);
    let u : ℤ := 1;
    let k : ℕ := 15;
    let K : ℤ := 10;
    let β : ℝ := mobiusAction V α;
    Irrational α ∧ 0 < c ∧ 0 < η ∧ K = ⌊(k : ℝ) / η⌋ ∧ u ∈ Finset.Icc (1 : ℤ) k ∧
    ∑ w ∈ Finset.Icc (⌈(-((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ))⌉ - 1)
        ⌊(((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ))⌋,
        (1 : ℝ) / (β * (u : ℝ) - (w : ℝ)) ≠
      Real.pi * Real.cot (Real.pi * (β * (u : ℝ))) -
        ∑ w ∈ Finset.Icc
            (⌊((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ) + (⌊β * (u : ℝ)⌋ : ℝ) + 1⌋ + 1)
            ⌊((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ) - (⌊β * (u : ℝ)⌋ : ℝ)⌋,
          (1 : ℝ) / ((w : ℝ) + Int.fract (β * (u : ℝ))) +
        ∑' w : {w : ℤ //
            ((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ) - (⌊β * (u : ℝ)⌋ : ℝ) < (w : ℝ)},
          (2 * Int.fract (β * (u : ℝ))) /
            ((w : ℝ) ^ 2 - Int.fract (β * (u : ℝ)) ^ 2) := by
  intro V a c α η u k K β
  have hV00 : V.1 0 0 = 1 := rfl
  have hV01 : V.1 0 1 = 1 := rfl
  have hV10 : V.1 1 0 = 3 := rfl
  have hV11 : V.1 1 1 = 4 := rfl
  have ha1 : a = 1 := rfl
  have hc3 : c = 3 := rfl
  have hα : Irrational α := by
    simpa [α, div_eq_mul_inv, mul_comm, sub_eq_add_neg] using
      irrational_sub_rat_mul_div irrational_sqrt_two (1 / 10) (by norm_num) (-1)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hs2_lo : (1.4 : ℝ) < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hs2_hi : Real.sqrt 2 < (1.5 : ℝ) := by nlinarith [Real.sqrt_nonneg 2]
  have hη : 0 < η := by dsimp [η, α]; rw [hc3, hV11]; norm_num; linarith
  have hK_eq : K = ⌊(k : ℝ) / η⌋ := by
    symm; rw [Int.floor_eq_iff, le_div_iff₀ hη, div_lt_iff₀ hη]
    dsimp [K, k, η, α]; rw [hc3, hV11]; norm_num; constructor <;> linarith
  refine ⟨hα, by omega, hη, hK_eq, Finset.mem_Icc.mpr (by dsimp [u, k]; omega), ?_⟩
  have hβ_irr := irrational_mobiusAction V hα
  have hβ_eq : β = (Real.sqrt 2 / 10) / (1 + 3 * (Real.sqrt 2 / 10)) := by
    dsimp [β]; rw [mobiusAction_def, hV00, hV01, hV10, hV11]
    dsimp [α]; congr 1 <;> push_cast <;> ring
  have hβ_pos : 0 < β := by rw [hβ_eq]; exact div_pos (by linarith) (by linarith)
  have hβ_lt1 : β < 1 := by rw [hβ_eq, div_lt_one (by linarith)]; linarith
  have hm₀ : ⌊β * (u : ℝ)⌋ = 0 := by
    rw [Int.floor_eq_iff]; dsimp [u]; simp only [Int.cast_one, mul_one, Int.cast_zero, zero_add]
    exact ⟨hβ_pos.le, hβ_lt1⟩
  have hg_eq : Int.fract (β * (u : ℝ)) = β := by rw [Int.fract, hm₀]; dsimp [u]; simp
  have hx := irrational_mul_nz hβ_irr (v := u) (by decide)
  have hg0 := fract_pos_of_ne_int hx
  have hg1 := Int.fract_lt_one (β * (u : ℝ))
  have hA : ⌊((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ + ⌊β * (u : ℝ)⌋ + 1 = 4 := by
    rw [hm₀, show ⌊((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ = 3 from
      Int.floor_eq_iff.mpr (by dsimp [K, u]; rw [ha1, hc3]; norm_num)]
    norm_num
  have hB : ⌊((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ - ⌊β * (u : ℝ)⌋ = 3 := by
    rw [hm₀, show ⌊((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ = 3 from
      Int.floor_eq_iff.mpr (by dsimp [K, u]; rw [ha1, hc3]; norm_num)]; norm_num
  have hbd := t2InnerSum_add_boundary_eq (by decide : 0 ≤ K) V (by omega : 0 < c) α u
  dsimp at hbd
  have hLHS := t2InnerSum_eq (by decide : 0 ≤ K) V (by omega : 0 < c) hx
  dsimp at hLHS; rw [hbd, hA, hB] at hLHS
  rw [show Finset.Icc ((3 : ℤ) + 1) 4 = {4} by
        ext w; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega,
    Finset.Icc_eq_empty_of_lt (by omega : (3 : ℤ) < 4 + 1), show max (4 : ℤ) 3 = 4 by decide,
    Finset.sum_singleton, Finset.sum_empty, sub_zero] at hLHS
  have hRHS_mid :
      Finset.Icc (⌊((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ) + (⌊β * (u : ℝ)⌋ : ℝ) + 1⌋ + 1)
        ⌊((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ) - (⌊β * (u : ℝ)⌋ : ℝ)⌋ = ∅ := by
    have ha1' : ⌊((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ) + (⌊β * (u : ℝ)⌋ : ℝ) + 1⌋ = 4 := by
      rw [show ((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ) + (⌊β * (u : ℝ)⌋ : ℝ) + 1 =
          ((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ) + ((⌊β * (u : ℝ)⌋ + 1 : ℤ) : ℝ) by
            push_cast; ring,
        Int.floor_add_intCast]; omega
    rw [Int.floor_sub_intCast, ha1', hB]; exact Finset.Icc_eq_empty_of_lt (by omega)
  have htsum_eq :
      (∑' w : {w : ℤ // ((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ) - (⌊β * (u : ℝ)⌋ : ℝ) < (w : ℝ)},
          (2 * Int.fract (β * (u : ℝ))) / ((w : ℝ) ^ 2 - Int.fract (β * (u : ℝ)) ^ 2)) =
        2 * Int.fract (β * (u : ℝ)) / ((4 : ℝ) ^ 2 - Int.fract (β * (u : ℝ)) ^ 2) +
          ∑' n : ℕ, 2 * Int.fract (β * (u : ℝ)) /
            (((4 + 1 + (n : ℤ) : ℤ) : ℝ) ^ 2 - Int.fract (β * (u : ℝ)) ^ 2) := by
    rw [tsum_subtype_gt_eq_tsum_nat _ (fun w => (2 * Int.fract (β * (u : ℝ))) /
        ((w : ℝ) ^ 2 - Int.fract (β * (u : ℝ)) ^ 2)), Int.floor_sub_intCast, hB,
      (summable_tail_two_mul_fract hg0 hg1 3).tsum_eq_zero_add]
    refine congrArg₂ (· + ·) (by push_cast; ring) (tsum_congr fun n => by
      dsimp [β]; push_cast; ring)
  rw [hLHS, hRHS_mid, Finset.sum_empty, sub_zero, htsum_eq, hg_eq]
  intro heq
  exact inv_add_sub_tail_ne (w := 4) (by norm_num) hβ_pos hβ_lt1 (by linarith)

private lemma mobiusAction_mul_sub_eq (V : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    {α : ℝ} (hη : (V.1 1 0 : ℝ) * α + (V.1 1 1 : ℝ) ≠ 0) :
    (V.1 1 0 : ℝ) * mobiusAction V α =
      (V.1 0 0 : ℝ) - 1 / ((V.1 1 0 : ℝ) * α + (V.1 1 1 : ℝ)) := by
  have hdetR : (V.1 0 0 : ℝ) * (V.1 1 1 : ℝ) - (V.1 0 1 : ℝ) * (V.1 1 0 : ℝ) = 1 := by
    exact_mod_cast sl2_det_coord V
  rw [mobiusAction_def]; field_simp [hη]; linarith

/-- Uniform asymptotic inner-sum estimate `\eqref{t_m^2-3}` for `T_m^{(2)}(k)`. -/
theorem t2InnerSum_asymp_bound {α : ℝ} (hα : Irrational α)
    (V : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hc : 0 < V.1 1 0)
    (hη : 0 < (V.1 1 0 : ℝ) * α + (V.1 1 1 : ℝ)) :
    ∃ k₀ : ℕ, ∃ C > 0, ∀ k : ℕ, k₀ ≤ k →
      ∀ u ∈ Finset.Icc (1 : ℤ) k,
        let η : ℝ := (V.1 1 0 : ℝ) * α + (V.1 1 1 : ℝ);
        let K : ℤ := ⌊(k : ℝ) / η⌋;
        |t2InnerSum K V α u -
          (Real.pi * Real.cot (Real.pi * (mobiusAction V α * (u : ℝ))) -
            1 / (mobiusAction V α * (u : ℝ) +
              (⌊((K : ℝ) - (V.1 0 0 : ℝ) * (u : ℝ)) / (V.1 1 0 : ℝ)⌋ : ℝ) + 1))| ≤
          C * ((u : ℝ) / ((K : ℝ) - (u : ℝ) / η + 1 + (V.1 1 0 : ℝ))) := by
  let a : ℤ := V.1 0 0
  let c : ℤ := V.1 1 0
  let η : ℝ := (c : ℝ) * α + (V.1 1 1 : ℝ)
  let β : ℝ := mobiusAction V α
  have hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
  have hβ_irr := irrational_mobiusAction V hα
  have hmc := mobiusAction_mul_sub_eq V hη.ne'
  refine ⟨Nat.ceil (2 * (c : ℝ) * η) + 1, 2 / η + 12 * (c : ℝ),
    by positivity, fun k hk u hu => ?_⟩
  rw [Finset.mem_Icc] at hu
  have hu_pos : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1
  have hu_le : (u : ℝ) ≤ (k : ℝ) := by exact_mod_cast hu.2
  set K : ℤ := ⌊(k : ℝ) / η⌋
  have h2cK : 2 * c ≤ K := Int.le_floor.mpr ((le_div_iff₀ hη).mpr (by
    have h1 := Nat.le_ceil (2 * (c : ℝ) * η)
    have h2 : (Nat.ceil (2 * (c : ℝ) * η) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (2 * (c : ℝ) * η) ≤ k)
    push_cast; linarith))
  have hK0 : 0 ≤ K := by omega
  have hKR : 2 * (c : ℝ) ≤ (K : ℝ) := by exact_mod_cast h2cK
  have hden_pos : 0 < (K : ℝ) - (u : ℝ) / η + 1 + (c : ℝ) := by
    have hK_lt := Int.lt_floor_add_one ((k : ℝ) / η)
    have huη := div_le_div_of_nonneg_right hu_le hη.le
    linarith
  have hden_le : (K : ℝ) - (u : ℝ) / η + 1 + (c : ℝ) ≤ 2 * (K : ℝ) := by
    have h1c : (1 : ℝ) + (c : ℝ) ≤ 2 * (c : ℝ) := by exact_mod_cast (by omega : 1 + c ≤ 2 * c)
    linarith [div_pos (by linarith : (0 : ℝ) < (u : ℝ)) hη]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hK_inv := div_le_two_mul_div hK_pos hden_pos hden_le hu_pos
  have hx := irrational_mul_nz hβ_irr (by omega : u ≠ 0)
  have hg0 := fract_pos_of_ne_int hx
  have hg1 := Int.fract_lt_one (β * (u : ℝ))
  set m₀ : ℤ := ⌊β * (u : ℝ)⌋
  set g : ℝ := Int.fract (β * (u : ℝ))
  set A : ℤ := ⌊((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ + m₀ + 1
  set B : ℤ := ⌊((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ - m₀
  set M : ℤ := max A B
  have hβf : (m₀ : ℝ) + g = β * (u : ℝ) := Int.floor_add_fract _
  have hcβu : (c : ℝ) * ((m₀ : ℝ) + g) = (a : ℝ) * (u : ℝ) - (u : ℝ) / η := by
    calc (c : ℝ) * ((m₀ : ℝ) + g) = (c : ℝ) * β * (u : ℝ) := by rw [hβf]; ring
      _ = ((a : ℝ) - 1 / η) * (u : ℝ) := by rw [hmc]
      _ = (a : ℝ) * (u : ℝ) - (u : ℝ) / η := by ring
  have hau_cm : (a : ℝ) * (u : ℝ) - (c : ℝ) * (m₀ : ℝ) = (u : ℝ) / η + (c : ℝ) * g := by linarith
  have hid := t2InnerSum_eq hK0 V hc hx; dsimp at hid
  have hB_lo : (K : ℝ) / (c : ℝ) < (B : ℝ) + 1 := by
    have hfl := floor_add_int_lb (((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ)) (-m₀)
    have hB_eq : ((⌊((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ + -m₀ : ℤ) : ℝ) = (B : ℝ) := by
      dsimp [B]; push_cast; ring
    rw [hB_eq] at hfl
    have hid1 : ((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ) + (-m₀ : ℤ) =
        ((K : ℝ) + (u : ℝ) / η) / (c : ℝ) + g := by
      push_cast; field_simp [hcR.ne', hη.ne']; linarith only [hau_cm]
    have hlt1 : (K : ℝ) / (c : ℝ) < ((K : ℝ) + (u : ℝ) / η) / (c : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hcR]
      linarith only [div_pos (by linarith only [hu_pos] : (0 : ℝ) < (u : ℝ)) hη]
    linarith only [hfl, hid1, hlt1, hg0]
  have hM_lo : (K : ℝ) / (2 * (c : ℝ)) < (M : ℝ) := by
    have hBM : (B : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right A B
    have hk2 : (K : ℝ) / (2 * (c : ℝ)) + 1 ≤ (K : ℝ) / (c : ℝ) := by
      rw [← sub_nonneg, show (K : ℝ) / (c : ℝ) - ((K : ℝ) / (2 * (c : ℝ)) + 1) =
          ((K : ℝ) - 2 * (c : ℝ)) / (2 * (c : ℝ)) by field_simp [hcR.ne']; ring]
      exact div_nonneg (by linarith only [hKR]) (by positivity)
    linarith only [hBM, hB_lo, hk2]
  have hM1 : 1 ≤ M := by
    exact_mod_cast (by exact_mod_cast lt_trans (div_pos hK_pos (by positivity)) hM_lo : 0 < M)
  have htail_le :
      |∑' n : ℕ, 2 * g / (((M + 1 + (n : ℤ) : ℤ) : ℝ) ^ 2 - g ^ 2)| ≤
        8 * (c : ℝ) * ((u : ℝ) / ((K : ℝ) - (u : ℝ) / η + 1 + (c : ℝ))) := by
    have h1 := tail_le_inv hg0 hg1 hM1 (div_pos hK_pos (by positivity)) hM_lo.le
    rw [show 2 / ((K : ℝ) / (2 * (c : ℝ))) = 4 * (c : ℝ) * (1 / (K : ℝ)) by
      field_simp [hcR.ne', hK_pos.ne']; ring] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hK_inv (by positivity)).trans_eq (by ring))
  have hmid1_le :
      |∑ w ∈ Finset.Icc (B + 1) A, (1 : ℝ) / ((w : ℝ) - g)| ≤
        2 * (c : ℝ) * ((u : ℝ) / ((K : ℝ) - (u : ℝ) / η + 1 + (c : ℝ))) := by
    have hcard : ((Finset.Icc (B + 1) A).card : ℝ) ≤ 1 := by
      refine int_card_Icc_le_of_real (by norm_num) (fun _ => ?_)
      have hA_ub := floor_add_int_ub (((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)) (m₀ + 1)
      have hA_eq :
          ((⌊((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ + (m₀ + 1) : ℤ) : ℝ) = (A : ℝ) := by
        dsimp [A]; push_cast; ring
      rw [hA_eq] at hA_ub
      have hB_lb := floor_add_int_lb (((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ)) (-m₀)
      have hB_eq : ((⌊((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ + -m₀ : ℤ) : ℝ) = (B : ℝ) := by
        dsimp [B]; push_cast; ring
      rw [hB_eq] at hB_lb
      have h1 : (A : ℝ) - (B : ℝ) <
          2 - 2 * ((a : ℝ) * (u : ℝ) - (c : ℝ) * (m₀ : ℝ)) / (c : ℝ) := by
        have h2 : ((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ) + ((m₀ + 1 : ℤ) : ℝ) -
            (((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ) + (-m₀ : ℤ) - 1) =
            2 - 2 * ((a : ℝ) * (u : ℝ) - (c : ℝ) * (m₀ : ℝ)) / (c : ℝ) := by
          push_cast; field_simp [hcR.ne']; ring
        linarith only [hA_ub, hB_lb, h2]
      have h2 : 0 < (a : ℝ) * (u : ℝ) - (c : ℝ) * (m₀ : ℝ) := by
        rw [hau_cm]
        linarith only [div_pos (by linarith only [hu_pos] : (0 : ℝ) < (u : ℝ)) hη, mul_pos hcR hg0]
      have h3 : 0 < 2 * ((a : ℝ) * (u : ℝ) - (c : ℝ) * (m₀ : ℝ)) / (c : ℝ) :=
        div_pos (by linarith only [h2]) hcR
      have hAB : A - B ≤ 1 := by
        have : A - B < 2 := by
          exact_mod_cast (by push_cast; linarith only [h1, h3] : ((A - B : ℤ) : ℝ) < 2)
        omega
      exact_mod_cast hAB
    have hterm : ∀ w ∈ Finset.Icc (B + 1) A, (K : ℝ) / (c : ℝ) ≤ (w : ℝ) + (-g) := by
      intro w hw; rw [Finset.mem_Icc] at hw
      have hw1 : B + 1 ≤ w := hw.1
      have hB_eq : ⌊((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ = B + m₀ := by dsimp [B]; ring
      have hZ := int_mul_ge_div hc (N := K + a * u) (n := w + m₀) (by
        rw [show ((K + a * u : ℤ) : ℝ) = (K : ℝ) + (a : ℝ) * (u : ℝ) by push_cast; ring, hB_eq]
        omega)
      push_cast at hZ; rw [div_le_iff₀ hcR]
      linarith only [hZ, hau_cm, div_pos (by linarith only [hu_pos] : (0 : ℝ) < (u : ℝ)) hη]
    have hbd := inv_sum_le_of_lb (div_pos hK_pos hcR) hcard hterm
    simp only [← sub_eq_add_neg] at hbd
    rw [show 1 / ((K : ℝ) / (c : ℝ)) = (c : ℝ) * (1 / (K : ℝ)) by
      field_simp [hcR.ne', hK_pos.ne']] at hbd
    exact hbd.trans ((mul_le_mul_of_nonneg_left hK_inv hcR.le).trans_eq (by ring))
  have hmid2_le :
      |∑ w ∈ Finset.Icc (A + 1) B, (1 : ℝ) / ((w : ℝ) + g)| ≤
        (2 / η + 2 * (c : ℝ)) * ((u : ℝ) / ((K : ℝ) - (u : ℝ) / η + 1 + (c : ℝ))) := by
    have hcard : ((Finset.Icc (A + 1) B).card : ℝ) ≤ (2 / ((c : ℝ) * η) + 2) * (u : ℝ) := by
      refine int_card_Icc_le_of_real (by positivity) (fun _ => ?_)
      have hB_ub := floor_add_int_ub (((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ)) (-m₀)
      have hB_eq : ((⌊((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ + -m₀ : ℤ) : ℝ) = (B : ℝ) := by
        dsimp [B]; push_cast; ring
      rw [hB_eq] at hB_ub
      have hA_lb := floor_add_int_lb (((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)) (m₀ + 1)
      have hA_eq :
          ((⌊((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ + (m₀ + 1) : ℤ) : ℝ) = (A : ℝ) := by
        dsimp [A]; push_cast; ring
      rw [hA_eq] at hA_lb
      have h1 : (B : ℝ) - (A : ℝ) ≤
          2 * ((a : ℝ) * (u : ℝ) - (c : ℝ) * (m₀ : ℝ)) / (c : ℝ) := by
        have h2 : ((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ) + (-m₀ : ℤ) -
            (((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ) + ((m₀ + 1 : ℤ) : ℝ) - 1) =
            2 * ((a : ℝ) * (u : ℝ) - (c : ℝ) * (m₀ : ℝ)) / (c : ℝ) := by
          push_cast; field_simp [hcR.ne']; ring
        linarith only [hB_ub, hA_lb, h2]
      rw [hau_cm] at h1
      have h2 : 2 * ((u : ℝ) / η + (c : ℝ) * g) / (c : ℝ) =
          2 * (u : ℝ) / ((c : ℝ) * η) + 2 * g := by field_simp [hcR.ne', hη.ne']
      have h3 : 2 * (u : ℝ) / ((c : ℝ) * η) = (2 / ((c : ℝ) * η)) * (u : ℝ) := by ring
      linarith only [h1, h2, h3, hg1, hu_pos]
    have hterm : ∀ w ∈ Finset.Icc (A + 1) B,
        ((K : ℝ) - (u : ℝ) / η + 1 + (c : ℝ)) / (c : ℝ) ≤ (w : ℝ) + g := by
      intro w hw; rw [Finset.mem_Icc] at hw
      have hw1 : A + 1 ≤ w := hw.1
      have hA_eq : ⌊((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ = A - m₀ - 1 := by dsimp [A]; omega
      have hZ := int_mul_gt_div_add_one hc (N := K - a * u) (n := w - m₀ - 1) (by
        rw [show ((K - a * u : ℤ) : ℝ) = (K : ℝ) - (a : ℝ) * (u : ℝ) by push_cast; ring, hA_eq]
        omega)
      push_cast at hZ; rw [div_le_iff₀ hcR]
      linarith only [hZ, hau_cm]
    have hbd := inv_sum_le_of_lb (div_pos hden_pos hcR) hcard hterm
    exact hbd.trans_eq (by field_simp [hcR.ne', hη.ne', hden_pos.ne'])
  have hsub :
      t2InnerSum K V α u -
          (Real.pi * Real.cot (Real.pi * (β * (u : ℝ))) -
            1 / (β * (u : ℝ) + (⌊((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ : ℝ) + 1)) =
        ∑ w ∈ Finset.Icc (B + 1) A, (1 : ℝ) / ((w : ℝ) - g) -
          ∑ w ∈ Finset.Icc (A + 1) B, (1 : ℝ) / ((w : ℝ) + g) +
          ∑' n : ℕ, 2 * g / (((M + 1 + (n : ℤ) : ℤ) : ℝ) ^ 2 - g ^ 2) := by
    linarith only [hid]
  change |t2InnerSum K V α u -
      (Real.pi * Real.cot (Real.pi * (β * (u : ℝ))) -
        1 / (β * (u : ℝ) + (⌊((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ : ℝ) + 1))| ≤ _
  rw [hsub]
  calc |∑ w ∈ Finset.Icc (B + 1) A, (1 : ℝ) / ((w : ℝ) - g) -
        ∑ w ∈ Finset.Icc (A + 1) B, (1 : ℝ) / ((w : ℝ) + g) +
        ∑' n : ℕ, 2 * g / (((M + 1 + (n : ℤ) : ℤ) : ℝ) ^ 2 - g ^ 2)|
      ≤ |∑ w ∈ Finset.Icc (B + 1) A, (1 : ℝ) / ((w : ℝ) - g)| +
          |∑ w ∈ Finset.Icc (A + 1) B, (1 : ℝ) / ((w : ℝ) + g)| +
          |∑' n : ℕ, 2 * g / (((M + 1 + (n : ℤ) : ℤ) : ℝ) ^ 2 - g ^ 2)| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ (2 / η + 12 * (c : ℝ)) * ((u : ℝ) / ((K : ℝ) - (u : ℝ) / η + 1 + (c : ℝ))) := by
        linarith only [hmid1_le, hmid2_le, htail_le]

end Papers.arxiv_2412_05627
