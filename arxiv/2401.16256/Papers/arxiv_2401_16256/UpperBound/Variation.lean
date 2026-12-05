module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Hardy, "Bounds for Exponential Sums
   With Random Multiplicative Coefficients", arXiv:2401.16256, https://arxiv.org/abs/2401.16256,
   DOI: https://doi.org/10.1093/imrn/rnae234. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16256.Defs

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.ArithmeticFunction.VaughanWooleyFactor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds
import Papers.arxiv_2401_16256.UpperBound.ShiftedQuadruple

/-!
# Shifted-Progression Variance Bound (`arXiv:2401.16256`, Section 3.1)

This module proves Lemma 3 of Seth Hardy's *Bounds for exponential sums
with random multiplicative coefficients* (`arXiv:2401.16256`), showing that for any Steinhaus
random multiplicative function $f$ and any $\varepsilon > 0$, `maxVariation f N` is bounded by
$C (\log N)^{5/2 + \varepsilon}$ with probability tending to $1$ as $N \to \infty$, under standard
Lean axioms.

## Main declarations
- `Papers.arxiv_2401_16256.lemma_variation`: probabilistic upper bound on `maxVariation f N`.

## Source correspondence
`main.tex` (`arXiv:2401.16256`, `main.tex:288-293, 363-434`).

## Formalization Notes
None.
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.RandomMultiplicative Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2401_16256

/-! ### 1. Conjugation symmetry from $j \ne 0$ to $j \ge 1$ -/

private lemma sum_variationKRange_neg (N r : ℕ) {j : ℤ} (hj : 1 ≤ j) (g : ℤ → ℝ) :
    ∑ k ∈ variationKRange N r (-j), g k = ∑ k ∈ variationKRange N r j, g (-k) := by
  rw [variationKRange_of_neg N r (by omega), variationKRange_of_nonneg N r (by omega)]
  set x : ℝ := (j : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))
  rw [show ((-j : ℤ) : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1)) = -x by
    dsimp [x]; push_cast; ring, Int.ceil_neg]; symm
  exact sum_bij (fun k _ ↦ -k) (fun k hk ↦ by rw [mem_Icc] at hk ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨-k, mem_Icc.mpr (by rw [mem_Icc] at hk; omega), neg_neg k⟩) fun _ _ ↦ rfl

private def coprimeInv (q b : ℕ) : ℕ := if q = 1 then 1 else q - b
private lemma coprimeInv_mem {q b : ℕ} (hb : b ∈ (Icc 1 q).filter (Nat.Coprime · q)) :
    coprimeInv q b ∈ (Icc 1 q).filter (Nat.Coprime · q) := by
  rcases mem_filter.mp hb with ⟨hbIcc, hcop⟩; rcases mem_Icc.mp hbIcc with ⟨hb1, hbq⟩
  by_cases hq1 : q = 1; · subst hq1; simp [coprimeInv]
  have hblt : b < q := lt_of_le_of_ne hbq fun heq ↦ hq1 (by simpa [heq] using hcop)
  rw [coprimeInv, ite_eq_right_iff.mpr fun h ↦ (hq1 h).elim]
  exact mem_filter.mpr
    ⟨mem_Icc.mpr ⟨by omega, by omega⟩, (Nat.coprime_self_sub_left hbq).mpr hcop⟩
private lemma coprimeInv_involutive {q b : ℕ} (hb : b ∈ (Icc 1 q).filter (Nat.Coprime · q)) :
    coprimeInv q (coprimeInv q b) = b := by
  rcases mem_Icc.mp (mem_filter.mp hb).1 with ⟨_, _⟩
  by_cases hq1 : q = 1 <;> simp [coprimeInv, hq1] <;> omega
private lemma stdExp_coprimeInv_neg_eq_conj {N q r b m : ℕ} {j k : ℤ}
    (hb : b ∈ (Icc 1 q).filter (Nat.Coprime · q)) :
    CircleMethod.stdExp ((m : ℝ) * ((coprimeInv q b : ℝ) / q +
      ((-j : ℤ) : ℝ) / (4 * Real.pi * (r + 1)) +
        ((-k : ℤ) : ℝ) / (4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ)))) =
      starRingEnd ℂ (CircleMethod.stdExp ((m : ℝ) * ((b : ℝ) / q +
        (j : ℝ) / (4 * Real.pi * (r + 1)) +
          (k : ℝ) / (4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ))))) := by
  rcases mem_Icc.mp (mem_filter.mp hb).1 with ⟨hb1, hbq⟩
  rw [← Complex.star_def, CircleMethod.star_stdExp]
  set α : ℝ := (b : ℝ) / q + (j : ℝ) / (4 * Real.pi * (r + 1)) +
    (k : ℝ) / (4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ))
  set α' : ℝ := (coprimeInv q b : ℝ) / q + ((-j : ℤ) : ℝ) / (4 * Real.pi * (r + 1)) +
    ((-k : ℤ) : ℝ) / (4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ))
  by_cases hq1 : q = 1
  · obtain ⟨rfl, rfl⟩ : q = 1 ∧ b = 1 := ⟨hq1, by omega⟩
    rw [show (m : ℝ) * α' = -((m : ℝ) * α) + ((2 * (m : ℤ) : ℤ) : ℝ) by
      dsimp [α', α, coprimeInv]; push_cast; ring, CircleMethod.stdExp_add_intCast]
  · have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : (coprimeInv q b : ℝ) = (q : ℝ) - b := by
      rw [coprimeInv, ite_eq_right_iff.mpr fun h ↦ (hq1 h).elim, Nat.cast_sub hbq]
    rw [show (m : ℝ) * α' = -((m : ℝ) * α) + ((m : ℤ) : ℝ) by
      dsimp [α', α]; rw [hsub]; field_simp [hq_ne]; push_cast; ring,
      CircleMethod.stdExp_add_intCast]

private lemma variationSum_neg_eq_conj {Ω : Type*} (f : ℕ → Ω → ℂ) (N q : ℕ) {j : ℤ}
    (hj : 1 ≤ j) (ω : Ω) :
    variationSum f N q (-j) ω = variationSum (fun m ω' ↦ starRingEnd ℂ (f m ω')) N q j ω := by
  rw [variationSum_def, variationSum_def]; refine sum_congr rfl fun r _ ↦ ?_
  have hb_bij (g : ℕ → ℝ) : ∑ b ∈ (Icc 1 q).filter (Nat.Coprime · q), g b =
      ∑ b ∈ (Icc 1 q).filter (Nat.Coprime · q), g (coprimeInv q b) :=
    (sum_bij (fun b _ ↦ coprimeInv q b) (fun _ hb ↦ coprimeInv_mem hb)
      (fun _ hb₁ _ hb₂ h ↦ by
        simpa [coprimeInv_involutive hb₁, coprimeInv_involutive hb₂] using
          congrArg (coprimeInv q) h)
      (fun b hb ↦ ⟨coprimeInv q b, coprimeInv_mem hb, coprimeInv_involutive hb⟩)
      fun _ _ ↦ rfl).symm
  rw [hb_bij]; refine sum_congr rfl fun b hb ↦ ?_; rw [sum_variationKRange_neg N r hj]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show |((-j : ℤ) : ℝ)| = |(j : ℝ)| by rw [Int.cast_neg, abs_neg]]; congr 2
  rw [← Complex.norm_conj (∑ m ∈ Icc 1 r, starRingEnd ℂ (f m ω) * CircleMethod.stdExp
    ((m : ℝ) * ((b : ℝ) / q + (j : ℝ) / (4 * Real.pi * (r + 1)) +
      (k : ℝ) / (4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ))))), map_sum]
  exact congrArg norm (sum_congr rfl fun m _ ↦ by
    rw [map_mul, Complex.conj_conj, stdExp_coprimeInv_neg_eq_conj hb])

private noncomputable def posVariationPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 ⌊4 * Real.pi * Real.sqrt (N : ℝ)⌋₊).biUnion fun q ↦
    (Icc 1 ⌊Real.sqrt (N : ℝ) / (q : ℝ)⌋₊).image fun j ↦ (q, j)
private lemma maxVariation_le_of_posVariationPairs {Ω : Type*} (f : ℕ → Ω → ℂ) {N : ℕ}
    (hN : 1 ≤ N) (ω : Ω) {B : ℝ}
    (hf_pos : ∀ p ∈ posVariationPairs N, variationSum f N p.1 (p.2 : ℤ) ω ≤ B)
    (hf_neg : ∀ p ∈ posVariationPairs N,
      variationSum (fun m ω' ↦ starRingEnd ℂ (f m ω')) N p.1 (p.2 : ℤ) ω ≤ B) :
    maxVariation f N ω ≤ B := by
  rw [maxVariation_le_iff f hN ω]; rintro ⟨q, j⟩ hp
  rcases mem_variationPairs_iff.mp hp with ⟨hq, hjIcc, hj0⟩
  dsimp only at hq hjIcc hj0; rw [mem_Icc] at hjIcc
  have hfl : (⌊Real.sqrt (N : ℝ) / (q : ℝ)⌋₊ : ℤ) = ⌊Real.sqrt (N : ℝ) / (q : ℝ)⌋ :=
    Int.natCast_floor_eq_floor (by positivity)
  have hmem (j₀ : ℕ) (h1 : 1 ≤ j₀) (h2 : (j₀ : ℤ) ≤ ⌊Real.sqrt (N : ℝ) / (q : ℝ)⌋) :
      (q, j₀) ∈ posVariationPairs N :=
    mem_biUnion.mpr ⟨q, hq, mem_image.mpr ⟨j₀, mem_Icc.mpr ⟨h1, by omega⟩, rfl⟩⟩
  rcases lt_or_gt_of_ne hj0 with hj_neg | hj_pos
  · rw [show j = -((-j).toNat : ℤ) by omega, variationSum_neg_eq_conj f N q (by omega) ω]
    exact hf_neg _ (hmem (-j).toNat (by omega) (by omega))
  · rw [show j = (j.toNat : ℤ) by omega]; exact hf_pos _ (hmem j.toNat (by omega) (by omega))

/-! ### 2. Diagonal separation and dyadic partition -/

private lemma norm_sum_sq_eq_diag_add_offDiag {r : ℕ} {g : ℕ → ℂ}
    (hg : ∀ m ∈ Icc 1 r, ‖g m‖ = 1) (α : ℝ) :
    ‖∑ m ∈ Icc 1 r, g m * CircleMethod.stdExp ((m : ℝ) * α)‖ ^ 2 = (r : ℝ) +
      (∑ m₁ ∈ Icc 1 r, ∑ m₂ ∈ (Icc 1 r).filter (· ≠ m₁),
        g m₁ * starRingEnd ℂ (g m₂) * CircleMethod.stdExp ((((m₁ : ℤ) - m₂ : ℤ) : ℝ) * α)).re := by
  let z (m : ℕ) : ℂ := g m * CircleMethod.stdExp ((m : ℝ) * α)
  have hz_norm : ∀ m ∈ Icc 1 r, ‖z m‖ = 1 := fun m hm ↦ by
    dsimp [z]; rw [norm_mul, hg m hm, CircleMethod.norm_stdExp, mul_one]
  have hsq : ((‖∑ m ∈ Icc 1 r, z m‖ ^ 2 : ℝ) : ℂ) = ∑ m₁ ∈ Icc 1 r, (z m₁ * starRingEnd ℂ (z m₁) +
      ∑ m₂ ∈ (Icc 1 r).filter (· ≠ m₁), z m₁ * starRingEnd ℂ (z m₂)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul]
    refine sum_congr rfl fun m₁ hm₁ ↦ ?_; rw [mul_sum, ← add_sum_erase _ _ hm₁]; congr 1
    exact sum_congr (by ext; simp [mem_erase, mem_filter, and_comm]) fun _ _ ↦ rfl
  have hre := congrArg Complex.re hsq
  simp only [Complex.ofReal_re, Complex.re_sum, Complex.add_re] at hre
  rw [hre, sum_add_distrib, Complex.re_sum]; congr 1
  · rw [sum_congr rfl (fun m₁ hm₁ ↦ by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, hz_norm m₁ hm₁, one_pow]),
      sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  · refine sum_congr rfl fun m₁ _ ↦ ?_; rw [Complex.re_sum]; refine sum_congr rfl fun m₂ _ ↦ ?_
    congr 1; dsimp [z]; rw [map_mul, ← Complex.star_def, CircleMethod.star_stdExp,
      show (((m₁ : ℤ) - m₂ : ℤ) : ℝ) * α = (m₁ : ℝ) * α + -((m₂ : ℝ) * α) by push_cast; ring,
      CircleMethod.stdExp_add]; ring

private lemma card_filter_coprime_le_totient {q : ℕ} (hq : 1 ≤ q) :
    ((Icc 1 q).filter (Nat.Coprime · q)).card ≤ q.totient := by
  rcases eq_or_lt_of_le hq with rfl | hq2; · decide
  rw [Nat.totient_eq_card_coprime]; refine card_le_card fun b hb ↦ ?_
  rcases mem_filter.mp hb with ⟨hbIcc, hcop⟩
  refine mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_ne (mem_Icc.mp hbIcc).2 ?_), hcop.symm⟩
  intro heq; exact absurd (by simpa [heq] using hcop : q = 1) (by omega)
private lemma sum_Icc_eq_sum_dyadic (R : ℕ) (g : ℕ → ℝ) :
    ∑ r ∈ Icc 1 R, g r =
      ∑ l ∈ range (Nat.log 2 R + 1), ∑ r ∈ Icc (2 ^ l) (min (2 ^ (l + 1) - 1) R), g r := by
  have hdisj : (range (Nat.log 2 R + 1) : Set ℕ).PairwiseDisjoint
      (fun l ↦ Icc (2 ^ l) (min (2 ^ (l + 1) - 1) R)) := by
    have hlt_disj {a b r : ℕ} (h : a < b) (ha : r ≤ min (2 ^ (a + 1) - 1) R) (hb : 2 ^ b ≤ r) :
        False := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h
      have := Nat.one_le_pow (a + 1) 2 (by decide); have := ha.trans (min_le_left _ _); omega
    intro l₁ _ l₂ _ hne; change Disjoint _ _; rw [disjoint_left]; intro r hr₁ hr₂
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt_disj h (mem_Icc.mp hr₁).2 (mem_Icc.mp hr₂).1
    · exact hlt_disj h (mem_Icc.mp hr₂).2 (mem_Icc.mp hr₁).1
  rw [← sum_biUnion hdisj]; refine sum_congr ?_ fun _ _ ↦ rfl
  ext r; simp only [mem_Icc, mem_biUnion, mem_range]
  refine ⟨fun ⟨hr1, hrR⟩ ↦ ⟨Nat.log 2 r, Nat.lt_succ_of_le (Nat.log_mono_right hrR),
    Nat.pow_log_le_self 2 (by omega), le_min ?_ hrR⟩, fun ⟨l, _, hlo, hhi⟩ ↦
      ⟨(Nat.one_le_pow l 2 (by decide)).trans hlo, hhi.trans (min_le_right _ _)⟩⟩
  have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) r; omega

private lemma sum_Icc_inv_le_one_add_log (K : ℕ) :
    ∑ n ∈ Icc 1 K, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (K : ℝ) := by
  have h := harmonic_le_one_add_log K; rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
  simpa only [Rat.cast_inv, Rat.cast_natCast, one_div] using h
private lemma one_le_log_of_three_le {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log (N : ℝ) := by
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
    ((Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans (mod_cast hN))
private lemma two_le_log_of_eight_le {K : ℕ} (hK : 8 ≤ K) : 2 ≤ Real.log (K : ℝ) := by
  refine (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) ?_)
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, show (8 : ℝ) ≤ K from mod_cast hK]

private lemma variationSum_le_three_add_dyadic {Ω : Type*} (f : ℕ → Ω → ℂ) {N q j : ℕ}
    (hN : 32 ≤ N) (hq : 1 ≤ q) (hj : 1 ≤ j) {ω : Ω} (hunit : ∀ m ∈ Icc 1 N, ‖f m ω‖ = 1) :
    variationSum f N q (j : ℤ) ω ≤ 3 +
      ∑ l ∈ range (Nat.log 2 ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊ + 1),
        1 / ((N : ℝ) ^ (2 / 5 : ℝ) * (j : ℝ) * (q.totient : ℝ) * Real.log (N : ℝ)) *
          ‖dyadicOffDiagSum f N q j (2 ^ l) (min (2 ^ (l + 1) - 1) ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊) ω‖ := by
  set R : ℕ := ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊
  have hN1 : (1 : ℝ) ≤ N := mod_cast (show 1 ≤ N by omega)
  have hN02 : (N : ℝ) ^ (0.2 : ℝ) = (N : ℝ) ^ (1 / 5 : ℝ) := by norm_num
  have hR_ge1 : 1 ≤ R := Nat.le_floor <| by
    rw [Nat.cast_one, hN02]; exact Real.one_le_rpow hN1 (by norm_num)
  have hR_le_rpow : (R : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) := hN02 ▸ Nat.floor_le (by positivity)
  have hR_le_N : R ≤ N := Nat.cast_le (α := ℝ).mp <| hR_le_rpow.trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 5 : ℝ) ≤ 1))
  have hlogN_ge1 := one_le_log_of_three_le (show 3 ≤ N by omega)
  set w : ℝ := 1 / ((N : ℝ) ^ (2 / 5 : ℝ) * (j : ℝ) * (q.totient : ℝ) * Real.log (N : ℝ))
  have hw_nn : 0 ≤ w := by
    dsimp [w]; have : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq); positivity
  rw [variationSum_def]; simp_rw [show |((j : ℤ) : ℝ)| = (j : ℝ) by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg j)]]
  let B_cop := (Icc 1 q).filter (Nat.Coprime · q)
  let offTerm (r b : ℕ) (k : ℤ) : ℂ := ∑ m₁ ∈ Icc 1 r, ∑ m₂ ∈ (Icc 1 r).filter (· ≠ m₁),
    f m₁ ω * starRingEnd ℂ (f m₂ ω) * CircleMethod.stdExp ((((m₁ : ℤ) - m₂ : ℤ) : ℝ) *
      ((b : ℝ) / q + (j : ℝ) / (4 * Real.pi * (r + 1)) +
        (k : ℝ) / (4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ))))
  have hsplit : ∀ r ∈ Icc 1 R,
      (∑ b ∈ B_cop, ∑ k ∈ variationKRange N r (j : ℤ),
        w * ‖∑ m ∈ Icc 1 r, f m ω * CircleMethod.stdExp ((m : ℝ) *
          ((b : ℝ) / q + ((j : ℤ) : ℝ) / (4 * Real.pi * (r + 1)) +
            (k : ℝ) / (4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ))))‖ ^ 2) =
      (∑ b ∈ B_cop, ∑ _k ∈ variationKRange N r (j : ℤ), w * (r : ℝ)) +
        w * (∑ b ∈ B_cop, ∑ k ∈ variationKRange N r (j : ℤ), offTerm r b k).re := fun r hr ↦ by
    have hunit_r : ∀ m ∈ Icc 1 r, ‖f m ω‖ = 1 := fun m hm ↦ hunit m
      (mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans ((mem_Icc.mp hr).2.trans hR_le_N)⟩)
    trans ∑ b ∈ B_cop, ∑ k ∈ variationKRange N r (j : ℤ), (w * (r : ℝ) + w * (offTerm r b k).re)
    · refine sum_congr rfl fun b _ ↦ sum_congr rfl fun k _ ↦ ?_
      rw [norm_sum_sq_eq_diag_add_offDiag hunit_r, Int.cast_natCast, mul_add]
    · simp only [sum_add_distrib, Complex.re_sum, mul_sum]
  change ∑ r ∈ Icc 1 R, _ ≤ _; rw [sum_congr rfl hsplit, sum_add_distrib]; refine add_le_add ?_ ?_
  · have hdiag_r : ∀ r ∈ Icc 1 R,
        (∑ b ∈ B_cop, ∑ _k ∈ variationKRange N r (j : ℤ), w * (r : ℝ)) ≤
        1 / ((r : ℝ) * Real.log (N : ℝ)) +
          (r : ℝ) / ((N : ℝ) ^ (2 / 5 : ℝ) * Real.log (N : ℝ)) := fun r hr ↦ by
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (mem_Icc.mp hr).1
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
      have hphi_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
      have hN25_pos : (0 : ℝ) < (N : ℝ) ^ (2 / 5 : ℝ) := by positivity
      set X : ℝ := (j : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))
      have hk_card : ((variationKRange N r (j : ℤ)).card : ℝ) ≤ X + 1 := by
        rw [variationKRange_of_nonneg N r (by omega), Int.cast_natCast, Int.card_Icc]
        have : 0 ≤ ⌊X⌋ := Int.floor_nonneg.mpr (by positivity)
        rw [show (((⌊X⌋ + 1 - 0).toNat : ℕ) : ℝ) = (⌊X⌋ : ℝ) + 1 from
          mod_cast (by omega : ((⌊X⌋ + 1 - 0).toNat : ℤ) = ⌊X⌋ + 1)]
        linarith [Int.floor_le X]
      have hb_card : (B_cop.card : ℝ) ≤ q.totient := mod_cast card_filter_coprime_le_totient hq
      simp only [sum_const, nsmul_eq_mul]
      calc (B_cop.card : ℝ) * (((variationKRange N r (j : ℤ)).card : ℝ) * (w * r))
          ≤ (q.totient : ℝ) * ((X + 1) * (w * r)) := by gcongr
        _ = 1 / (((r : ℝ) + 1) * Real.log N) +
              (r : ℝ) / ((N : ℝ) ^ (2 / 5 : ℝ) * j * Real.log N) := by
            dsimp [w, X]; field_simp [hr_pos.ne', (by positivity : (r : ℝ) + 1 ≠ 0), hj_pos.ne',
              hphi_pos.ne', hN25_pos.ne', (by linarith : Real.log (N : ℝ) ≠ 0)]
        _ ≤ _ := add_le_add (one_div_le_one_div_of_le (by positivity) (by nlinarith))
            (div_le_div_of_nonneg_left hr_pos.le (by positivity)
              (by nlinarith [show (1 : ℝ) ≤ j from mod_cast hj,
                mul_pos hN25_pos (by linarith : 0 < Real.log (N : ℝ))]))
    refine (sum_le_sum hdiag_r).trans ?_
    rw [sum_add_distrib, show (∑ r ∈ Icc 1 R, 1 / ((r : ℝ) * Real.log N)) =
        (1 / Real.log N) * ∑ r ∈ Icc 1 R, (1 : ℝ) / r by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring,
      show (∑ r ∈ Icc 1 R, (r : ℝ) / ((N : ℝ) ^ (2 / 5 : ℝ) * Real.log N)) =
        (1 / ((N : ℝ) ^ (2 / 5 : ℝ) * Real.log N)) * ∑ r ∈ Icc 1 R, (r : ℝ) by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]
    have hd1 : (1 / Real.log N) * (∑ r ∈ Icc 1 R, (1 : ℝ) / r) ≤ 2 := by
      rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]
      linarith [sum_Icc_inv_le_one_add_log R,
        Real.log_le_log (Nat.cast_pos.mpr hR_ge1) (Nat.cast_le.mpr hR_le_N)]
    have hd2 : (1 / ((N : ℝ) ^ (2 / 5 : ℝ) * Real.log N)) * (∑ r ∈ Icc 1 R, (r : ℝ)) ≤ 1 := by
      have hsum_r : ∑ r ∈ Icc 1 R, (r : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) :=
        ((sum_le_sum fun r hr ↦ Nat.cast_le.mpr (mem_Icc.mp hr).2).trans_eq
          (by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])).trans
          ((mul_le_mul hR_le_rpow hR_le_rpow (Nat.cast_nonneg R) (by positivity)).trans_eq
            (by rw [← Real.rpow_add (by positivity)]; norm_num))
      rw [one_div_mul_eq_div, div_le_one (by positivity)]
      nlinarith [show (0 : ℝ) < (N : ℝ) ^ (2 / 5 : ℝ) by positivity]
    linarith
  · rw [sum_Icc_eq_sum_dyadic R]; refine sum_le_sum fun l _ ↦ ?_
    rw [← mul_sum, ← Complex.re_sum]; dsimp [B_cop, offTerm]; rw [← dyadicOffDiagSum_def]
    exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hw_nn

/-! ### 3. Combined fourth-moment sum over $(q, j)$ and multiplicative quadruples -/

private lemma dyadicQuadrupleSum_le {N M R₁ : ℕ}
    (hN : 256 ≤ N) (hM : 1 ≤ M) (hMN : (M : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ))
    (hMR : M ≤ R₁) (hR : R₁ ≤ 2 * M) :
    (∑ q ∈ Icc 1 ⌊4 * Real.pi * Real.sqrt (N : ℝ)⌋₊,
      ∑ j ∈ Icc 1 ⌊Real.sqrt (N : ℝ) / (q : ℝ)⌋₊,
        (1 / ((N : ℝ) ^ (2 / 5 : ℝ) * (j : ℝ) * (q.totient : ℝ) * Real.log (N : ℝ))) ^ 2 *
          ∑ m₁ ∈ Icc 1 R₁, ∑ m₂ ∈ (Icc 1 R₁).filter (· ≠ m₁),
            ∑ u₃ ∈ Icc 1 R₁, ∑ u₄ ∈ (Icc 1 R₁).filter (· ≠ u₃),
              if m₁ * u₄ = m₂ * u₃ then
                ‖dyadicPairCoeff N q j M R₁ m₁ m₂‖ * ‖dyadicPairCoeff N q j M R₁ u₃ u₄‖
              else 0) ≤
      (10 ^ 15 * Real.exp 22) * (Real.log (N : ℝ)) ^ 2 *
        (1 + Real.log (Real.log (N : ℝ))) ^ 2 := by
  set Q : ℕ := ⌊4 * Real.pi * Real.sqrt (N : ℝ)⌋₊; set B : ℕ := 2 * M
  let IB := Icc 1 B; let IR := Icc 1 R₁
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hN25_pos : (0 : ℝ) < (N : ℝ) ^ (2 / 5 : ℝ) := by positivity
  have hlogN_ge1 := one_le_log_of_three_le (show 3 ≤ N by omega)
  have hsqrtN_ge16 : 16 ≤ Real.sqrt (N : ℝ) :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)).symm.trans_le (Real.sqrt_le_sqrt (mod_cast hN))
  have hQ_ge8 : 8 ≤ Q := Nat.le_floor (by push_cast; nlinarith [Real.pi_gt_three])
  have hQ_le_N : (Q : ℝ) ≤ N :=
    ((Nat.floor_le (by positivity)).trans
      (by nlinarith [Real.pi_lt_four, Real.sqrt_nonneg (N : ℝ)] :
        4 * Real.pi * Real.sqrt N ≤ 16 * Real.sqrt N)).trans
      ((mul_le_mul_of_nonneg_right hsqrtN_ge16 (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt hN_pos.le))
  have hB_le_N : (B : ℝ) ≤ N := by
    dsimp [B]; push_cast
    have h15_45 : (N : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) = N := by
      rw [← Real.rpow_add hN_pos]; norm_num
    have h2_32 : (2 : ℝ) ≤ (32 : ℝ) ^ (4 / 5 : ℝ) := by
      rw [show (2 : ℝ) = (32 : ℝ) ^ (1 / 5 : ℝ) by
        rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul zero_le_two]; norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h45_ge2 := h2_32.trans (Real.rpow_le_rpow (by norm_num)
      (show (32 : ℝ) ≤ N from mod_cast (by omega : 32 ≤ N)) (by norm_num))
    nlinarith [show (0 : ℝ) < (N : ℝ) ^ (1 / 5 : ℝ) by positivity]
  have h1_log2M : 1 + Real.log (2 * (M : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
    linarith [Real.log_le_log (by positivity) (show 2 * (M : ℝ) ≤ N by simpa [B] using hB_le_N)]
  let Q_all := ((IB ×ˢ IB) ×ˢ (IB ×ˢ IB)).filter fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
    x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧ x.1.1 * x.2.1 = x.1.2 * x.2.2
  let qWt (q : ℕ) (x : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
    (Int.gcd ((x.1.1 : ℤ) - x.1.2) q : ℝ) * (Int.gcd ((x.2.1 : ℤ) - x.2.2) q : ℝ) *
      (1 / ((M : ℝ) * Real.sqrt |(x.1.1 : ℝ) - x.1.2| * Real.sqrt |(x.2.1 : ℝ) - x.2.2|))
  let W (u₁ u₂ : ℕ) : ℝ := ∑ a₁ ∈ IB, ∑ a₂ ∈ Icc 1 a₁,
    1 / ((a₁ : ℝ) ^ (3 / 2 : ℝ) * (a₂ : ℝ) ^ (1 / 2 : ℝ) *
      (Nat.lcm (u₁ / a₁.gcd u₁) (u₂ / a₂.gcd u₂) : ℝ))
  let pairQuadSum (q j : ℕ) : ℝ := ∑ m₁ ∈ IR, ∑ m₂ ∈ IR.filter (· ≠ m₁),
    ∑ u₃ ∈ IR, ∑ u₄ ∈ IR.filter (· ≠ u₃), if m₁ * u₄ = m₂ * u₃ then
      ‖dyadicPairCoeff N q j M R₁ m₁ m₂‖ * ‖dyadicPairCoeff N q j M R₁ u₃ u₄‖ else 0
  let dWt (q d₁ d₂ : ℕ) : ℝ := (if Nat.lcm d₁ d₂ ∣ q then (d₁ : ℝ) * d₂ else 0) *
    (4 * (1 + Real.log (2 * (M : ℝ))) * (W d₁ d₂ + W d₂ d₁))
  have hstep_qj : ∀ q ∈ Icc 1 Q, ∀ j ∈ Icc 1 ⌊Real.sqrt (N : ℝ) / (q : ℝ)⌋₊,
      (1 / ((N : ℝ) ^ (2 / 5 : ℝ) * j * q.totient * Real.log N)) ^ 2 * pairQuadSum q j ≤
        (80000 ^ 2 / ((Real.log N) ^ 2 * (q.totient : ℝ) ^ 2)) * (1 / (j : ℝ)) *
          ∑ x ∈ Q_all, qWt q x := fun q hq j hj ↦ by
    have hq1 := (mem_Icc.mp hq).1; have hj1 := (mem_Icc.mp hj).1
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
    have hphi_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
    let R_quad := ((IR ×ˢ IR) ×ˢ (IR ×ˢ IR)).filter fun y : (ℕ × ℕ) × (ℕ × ℕ) ↦
      y.1.1 ≠ y.1.2 ∧ y.2.1 ≠ y.2.2 ∧ y.1.1 * y.2.2 = y.1.2 * y.2.1
    have hrew_sum : pairQuadSum q j = ∑ y ∈ R_quad,
        ‖dyadicPairCoeff N q j M R₁ y.1.1 y.1.2‖ * ‖dyadicPairCoeff N q j M R₁ y.2.1 y.2.2‖ := by
      simp only [pairQuadSum, R_quad, sum_filter, sum_product]
      refine sum_congr rfl fun m₁ _ ↦ sum_congr rfl fun m₂ _ ↦ ?_
      by_cases h12 : m₁ = m₂; · subst h12; simp
      simp only [ne_eq, Ne.symm h12, not_false_eq_true, ↓reduceIte]
      refine sum_congr rfl fun u₃ _ ↦ sum_congr rfl fun u₄ _ ↦ ?_
      by_cases h34 : u₃ = u₄; · subst h34; simp [h12]
      by_cases hmul : m₁ * u₄ = m₂ * u₃ <;> simp [h12, h34, Ne.symm h34, hmul]
    rw [hrew_sum, mul_sum]
    let swap2 (y : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) := (y.1, (y.2.2, y.2.1))
    let F_q (x : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
      (80000 ^ 2 / ((Real.log N) ^ 2 * (q.totient : ℝ) ^ 2)) * (1 / (j : ℝ)) * qWt q x
    have hpt_y : ∀ y ∈ R_quad,
        (1 / ((N : ℝ) ^ (2 / 5 : ℝ) * j * q.totient * Real.log N)) ^ 2 *
          (‖dyadicPairCoeff N q j M R₁ y.1.1 y.1.2‖ *
            ‖dyadicPairCoeff N q j M R₁ y.2.1 y.2.2‖) ≤ F_q (swap2 y) := by
      rintro ⟨⟨m₁, m₂⟩, ⟨u₃, u₄⟩⟩ hy; simp only [R_quad, IR, mem_filter, mem_product] at hy
      have hb1 := norm_dyadicPairCoeff_le hN1 hq1 hj1 hM hMN hMR hR hy.1.1.1 hy.1.1.2 hy.2.1
      have hb2 := norm_dyadicPairCoeff_le hN1 hq1 hj1 hM hMN hMR hR hy.1.2.1 hy.1.2.2 hy.2.2.1
      have hgcd_symm : Int.gcd ((u₃ : ℤ) - u₄) q = Int.gcd ((u₄ : ℤ) - u₃) q := by
        simp only [Int.gcd, show ((u₃ : ℤ) - u₄).natAbs = ((u₄ : ℤ) - u₃).natAbs by omega]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity))
        (by positivity)).trans_eq ?_
      dsimp [F_q, qWt, swap2]; rw [hgcd_symm, abs_sub_comm (u₃ : ℝ) u₄]
      have hs1 := (Real.sqrt_pos.mpr (abs_pos.mpr
        (sub_ne_zero.mpr (show (m₁ : ℝ) ≠ m₂ from mod_cast hy.2.1)))).ne'
      have hs2 := (Real.sqrt_pos.mpr (abs_pos.mpr
        (sub_ne_zero.mpr (show (u₄ : ℝ) ≠ u₃ from mod_cast hy.2.2.1.symm)))).ne'
      field_simp [hN25_pos.ne', hj_pos.ne', hphi_pos.ne', (by linarith : Real.log (N : ℝ) ≠ 0),
        (Real.sqrt_pos.mpr hM_pos).ne', hM_pos.ne', hs1, hs2]
      nlinarith [Real.mul_self_sqrt hj_pos.le, Real.mul_self_sqrt hM_pos.le]
    have hmap_mem : ∀ y ∈ R_quad, swap2 y ∈ Q_all := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ hy ↦ by
      simp only [R_quad, Q_all, IB, IR, swap2, mem_filter, mem_product, mem_Icc] at hy ⊢
      exact ⟨⟨⟨⟨hy.1.1.1.1, hy.1.1.1.2.trans hR⟩, ⟨hy.1.1.2.1, hy.1.1.2.2.trans hR⟩⟩,
        ⟨⟨hy.1.2.2.1, hy.1.2.2.2.trans hR⟩, ⟨hy.1.2.1.1, hy.1.2.1.2.trans hR⟩⟩⟩,
        hy.2.1, hy.2.2.1.symm, hy.2.2.2⟩
    have hmap_inj : Set.InjOn swap2 R_quad := fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h ↦ by
      simp only [swap2, Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.2, h.2.1⟩
    rw [mul_sum]; exact (sum_le_sum hpt_y).trans ((sum_image hmap_inj).symm.trans_le
      (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmap_mem)
        fun _ _ _ ↦ by dsimp [F_q, qWt]; positivity))
  have hj_sum : ∀ q ∈ Icc 1 Q,
      ∑ j ∈ Icc 1 ⌊Real.sqrt (N : ℝ) / (q : ℝ)⌋₊, (1 : ℝ) / j ≤ 2 * Real.log N := fun q hq ↦ by
    set J := ⌊Real.sqrt (N : ℝ) / (q : ℝ)⌋₊
    rcases eq_or_ne J 0 with hJ0 | hJ_ne; · rw [hJ0]; simp; linarith
    have hJ_le_N : (J : ℝ) ≤ N :=
      ((Nat.floor_le (by positivity)).trans (div_le_self (Real.sqrt_nonneg _)
        (mod_cast (mem_Icc.mp hq).1))).trans
        (by nlinarith [Real.mul_self_sqrt hN_pos.le, Real.sqrt_pos.mpr hN_pos])
    linarith [sum_Icc_inv_le_one_add_log J,
      Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hJ_ne)) hJ_le_N]
  have hgcd_div (m₁ m₂ q : ℕ) (hm₁ : m₁ ∈ IB) (hm₂ : m₂ ∈ IB) (hne : m₁ ≠ m₂) :
      (Int.gcd ((m₁ : ℤ) - m₂) q : ℝ) ≤
        ∑ d ∈ IB, if d ∣ q ∧ (d : ℤ) ∣ (m₁ : ℤ) - m₂ then (d : ℝ) else 0 := by
    set g := Int.gcd ((m₁ : ℤ) - m₂) q
    have hpos : 0 < ((m₁ : ℤ) - m₂).natAbs := by omega
    have hle : ((m₁ : ℤ) - m₂).natAbs ≤ B := by
      rcases mem_Icc.mp hm₁ with ⟨_, _⟩; rcases mem_Icc.mp hm₂ with ⟨_, _⟩; omega
    have hg_mem : g ∈ IB :=
      mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hpos, (Nat.gcd_le_left _ hpos).trans hle⟩
    have hdvd : g ∣ q ∧ (g : ℤ) ∣ (m₁ : ℤ) - m₂ :=
      ⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _), Int.gcd_dvd_left _ _⟩
    simpa [hdvd] using single_le_sum (f := fun d : ℕ ↦ if d ∣ q ∧ (d : ℤ) ∣ (m₁ : ℤ) - m₂
      then (d : ℝ) else 0) (fun _ _ ↦ by split_ifs <;> positivity) hg_mem
  have hQ_gcd_le : ∀ q ∈ Icc 1 Q,
      ∑ x ∈ Q_all, qWt q x ≤ ∑ d₁ ∈ IB, ∑ d₂ ∈ IB, dWt q d₁ d₂ := fun q _ ↦ by
    have hpt : ∀ x ∈ Q_all, qWt q x ≤ ∑ d₁ ∈ IB, ∑ d₂ ∈ IB,
        (if d₁ ∣ q ∧ (d₁ : ℤ) ∣ (x.1.1 : ℤ) - x.1.2 then (d₁ : ℝ) else 0) *
        (if d₂ ∣ q ∧ (d₂ : ℤ) ∣ (x.2.1 : ℤ) - x.2.2 then (d₂ : ℝ) else 0) *
        (1 / ((M : ℝ) * Real.sqrt |(x.1.1 : ℝ) - x.1.2| * Real.sqrt |(x.2.1 : ℝ) - x.2.2|)) := by
      intro x hx; simp only [Q_all, mem_filter, mem_product] at hx
      have hmul := mul_le_mul (hgcd_div x.1.1 x.1.2 q hx.1.1.1 hx.1.1.2 hx.2.1)
        (hgcd_div x.2.1 x.2.2 q hx.1.2.1 hx.1.2.2 hx.2.2.1) (Nat.cast_nonneg _)
        (sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
      refine (mul_le_mul_of_nonneg_right hmul (by positivity)).trans_eq ?_
      rw [sum_mul, sum_mul]; refine sum_congr rfl fun _ _ ↦ by rw [mul_sum, sum_mul]
    refine (sum_le_sum hpt).trans ?_; rw [sum_comm, sum_congr rfl fun d₁ _ ↦ sum_comm]
    refine sum_le_sum fun d₁ hd₁ ↦ sum_le_sum fun d₂ hd₂ ↦ ?_
    have hinner : (∑ x ∈ Q_all,
          (if d₁ ∣ q ∧ (d₁ : ℤ) ∣ (x.1.1 : ℤ) - x.1.2 then (d₁ : ℝ) else 0) *
          (if d₂ ∣ q ∧ (d₂ : ℤ) ∣ (x.2.1 : ℤ) - x.2.2 then (d₂ : ℝ) else 0) *
          (1 / ((M : ℝ) * Real.sqrt |(x.1.1 : ℝ) - x.1.2| * Real.sqrt |(x.2.1 : ℝ) - x.2.2|))) =
        (if Nat.lcm d₁ d₂ ∣ q then (d₁ : ℝ) * d₂ else 0) *
          ∑ x ∈ ((IB ×ˢ IB) ×ˢ (IB ×ˢ IB)).filter (fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
            x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧ x.1.1 * x.2.1 = x.1.2 * x.2.2 ∧
              (d₁ : ℤ) ∣ (x.1.1 : ℤ) - x.1.2 ∧ (d₂ : ℤ) ∣ (x.2.1 : ℤ) - x.2.2),
            1 / ((M : ℝ) * Real.sqrt |(x.1.1 : ℝ) - x.1.2| * Real.sqrt |(x.2.1 : ℝ) - x.2.2|) := by
      rw [mul_sum, sum_filter]; simp only [sum_filter]; refine sum_congr rfl fun x _ ↦ ?_
      by_cases hbase : x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧ x.1.1 * x.2.1 = x.1.2 * x.2.2
      · rcases hbase with ⟨h1, h2, h3⟩
        by_cases hdq1 : d₁ ∣ q <;> by_cases hdq2 : d₂ ∣ q <;>
          by_cases hx1 : (d₁ : ℤ) ∣ (x.1.1 : ℤ) - x.1.2 <;>
          by_cases hx2 : (d₂ : ℤ) ∣ (x.2.1 : ℤ) - x.2.2 <;>
          simp [Nat.lcm_dvd_iff, h1, h2, h3, hdq1, hdq2, hx1, hx2, mul_assoc]
      · simp [hbase, show ¬(x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧ x.1.1 * x.2.1 = x.1.2 * x.2.2 ∧
          (d₁ : ℤ) ∣ (x.1.1 : ℤ) - x.1.2 ∧ (d₂ : ℤ) ∣ (x.2.1 : ℤ) - x.2.2) from
            fun h ↦ hbase ⟨h.1, h.2.1, h.2.2.1⟩]
    rw [hinner]; exact mul_le_mul_of_nonneg_left
      (dyadicFixedDivisorQuadSum_le hM (mem_Icc.mp hd₁).1 (mem_Icc.mp hd₂).1)
      (by split_ifs <;> positivity)
  set V_sum : ℝ := ∑ d₁ ∈ IB, ∑ d₂ ∈ IB, ((d₁ : ℝ) * d₂ / (Nat.lcm d₁ d₂ : ℝ) ^ 2) * W d₁ d₂
  have hV_le : V_sum ≤ 2048 * (Real.log (N : ℝ)) ^ 2 :=
    ((Nat.sum_vaughanWooley_lcm_bound B).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
        dsimp [B]; push_cast; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * M by
          linarith [show (1 : ℝ) ≤ M from mod_cast hM])])
        (by dsimp [B]; push_cast; exact h1_log2M) 2) (by norm_num))).trans_eq (by ring)
  have hll_le : 1 + Real.log (Real.log (Q : ℝ)) ≤ 1 + Real.log (Real.log (N : ℝ)) :=
    add_le_add_right (Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < Q by omega)))
      (Real.log_le_log (Nat.cast_pos.mpr (by omega)) hQ_le_N)) 1
  have hllQ_nn : 0 ≤ 1 + Real.log (Real.log (Q : ℝ)) := by
    linarith [Real.log_nonneg (by linarith [two_le_log_of_eight_le hQ_ge8] : 1 ≤ Real.log (Q : ℝ))]
  calc _ ≤ ∑ q ∈ Icc 1 Q, ∑ j ∈ Icc 1 ⌊Real.sqrt (N : ℝ) / (q : ℝ)⌋₊,
          (80000 ^ 2 / ((Real.log N) ^ 2 * (q.totient : ℝ) ^ 2)) * (1 / (j : ℝ)) *
            ∑ x ∈ Q_all, qWt q x :=
        sum_le_sum fun q hq ↦ sum_le_sum fun j hj ↦ hstep_qj q hq j hj
    _ ≤ ∑ q ∈ Icc 1 Q, (2 * 80000 ^ 2 / (Real.log N * (q.totient : ℝ) ^ 2)) *
          ∑ d₁ ∈ IB, ∑ d₂ ∈ IB, dWt q d₁ d₂ := by
        refine sum_le_sum fun q hq ↦ ?_; rw [← sum_mul, ← mul_sum]
        have hphi_ne : (q.totient : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (mem_Icc.mp hq).1).ne'
        refine ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hj_sum q hq)
          (by positivity)) (sum_nonneg fun _ _ ↦ by dsimp [qWt]; positivity)).trans_eq ?_).trans
          (mul_le_mul_of_nonneg_left (hQ_gcd_le q hq) (by positivity))
        field_simp [(by linarith : Real.log (N : ℝ) ≠ 0), hphi_ne]
    _ ≤ (16 * 80000 ^ 2) * ∑ d₁ ∈ IB, ∑ d₂ ∈ IB, ((d₁ : ℝ) * d₂) *
          (2 * Real.exp 22 * (1 + Real.log (Real.log N)) ^ 2 / (Nat.lcm d₁ d₂ : ℝ) ^ 2) *
          (W d₁ d₂ + W d₂ d₁) := by
        have hswap_qd : (∑ q ∈ Icc 1 Q, (2 * 80000 ^ 2 / (Real.log N * (q.totient : ℝ) ^ 2)) *
              ∑ d₁ ∈ IB, ∑ d₂ ∈ IB, dWt q d₁ d₂) =
            (8 * 80000 ^ 2 * (1 + Real.log (2 * (M : ℝ))) / Real.log N) *
              ∑ d₁ ∈ IB, ∑ d₂ ∈ IB, ((d₁ : ℝ) * d₂) *
                (∑ q ∈ (Icc 1 Q).filter (Nat.lcm d₁ d₂ ∣ ·), 1 / (q.totient : ℝ) ^ 2) *
                (W d₁ d₂ + W d₂ d₁) := by
          simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun d₁ _ ↦ ?_
          rw [sum_comm]; refine sum_congr rfl fun d₂ _ ↦ ?_; rw [sum_filter, sum_mul, mul_sum]
          exact sum_congr rfl fun q _ ↦ by dsimp [dWt]; split_ifs <;> ring
        rw [hswap_qd]
        have hcoef : 8 * 80000 ^ 2 * (1 + Real.log (2 * (M : ℝ))) / Real.log N ≤
            16 * 80000 ^ 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
        have hW_nn (u₁ u₂ : ℕ) : 0 ≤ W u₁ u₂ :=
          sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
        refine mul_le_mul hcoef (sum_le_sum fun d₁ hd₁ ↦ sum_le_sum fun d₂ hd₂ ↦ ?_)
          (sum_nonneg fun d₁ _ ↦ sum_nonneg fun d₂ _ ↦ mul_nonneg
            (mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ by positivity))
            (add_nonneg (hW_nn d₁ d₂) (hW_nn d₂ d₁))) (by norm_num)
        have hlcm1 : 1 ≤ Nat.lcm d₁ d₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero
          (by have := (mem_Icc.mp hd₁).1; omega) (by have := (mem_Icc.mp hd₂).1; omega))
        have htot := (Nat.sum_Icc_dvd_inv_totient_sq_le hQ_ge8 hlcm1).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hllQ_nn hll_le 2) (by positivity)) (by positivity))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htot (by positivity))
          (add_nonneg (hW_nn d₁ d₂) (hW_nn d₂ d₁))
    _ = (64 * 80000 ^ 2 * Real.exp 22 * (1 + Real.log (Real.log N)) ^ 2) * V_sum := by
        have hsymm_d : (∑ d₁ ∈ IB, ∑ d₂ ∈ IB,
            ((d₁ : ℝ) * d₂ / (Nat.lcm d₁ d₂ : ℝ) ^ 2) * W d₂ d₁) = V_sum := by
          rw [sum_comm]; exact sum_congr rfl fun d₂ _ ↦ sum_congr rfl fun d₁ _ ↦ by
            rw [Nat.lcm_comm d₁ d₂, mul_comm (d₁ : ℝ) (d₂ : ℝ)]
        set K_c : ℝ := 2 * Real.exp 22 * (1 + Real.log (Real.log N)) ^ 2
        rw [show (∑ d₁ ∈ IB, ∑ d₂ ∈ IB, ((d₁ : ℝ) * d₂) * (K_c / (Nat.lcm d₁ d₂ : ℝ) ^ 2) *
              (W d₁ d₂ + W d₂ d₁)) = K_c * (V_sum + V_sum) by
          rw [sum_congr rfl (fun d₁ (_ : d₁ ∈ IB) ↦ show (∑ d₂ ∈ IB, ((d₁ : ℝ) * d₂) *
                (K_c / (Nat.lcm d₁ d₂ : ℝ) ^ 2) * (W d₁ d₂ + W d₂ d₁)) =
              K_c * ((∑ d₂ ∈ IB, ((d₁ : ℝ) * d₂ / (Nat.lcm d₁ d₂ : ℝ) ^ 2) * W d₁ d₂) +
                ∑ d₂ ∈ IB, ((d₁ : ℝ) * d₂ / (Nat.lcm d₁ d₂ : ℝ) ^ 2) * W d₂ d₁) by
                rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring),
            ← mul_sum, sum_add_distrib, hsymm_d]]; dsimp [K_c]; ring
    _ ≤ (64 * 80000 ^ 2 * Real.exp 22 * (1 + Real.log (Real.log N)) ^ 2) *
          (2048 * (Real.log N) ^ 2) := mul_le_mul_of_nonneg_left hV_le (by positivity)
    _ ≤ (10 ^ 15 * Real.exp 22) * (Real.log N) ^ 2 * (1 + Real.log (Real.log N)) ^ 2 := by
        have : (64 : ℝ) * 80000 ^ 2 * 2048 ≤ 10 ^ 15 := by norm_num
        nlinarith [mul_nonneg (mul_nonneg (Real.exp_pos 22).le (sq_nonneg (Real.log N)))
          (sq_nonneg (1 + Real.log (Real.log N)))]

/-! ### 4. Steinhaus fourth moment, dyadic Markov union bound, and main theorem -/

private lemma integrable_norm_dyadicOffDiagSum_sq_and_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : ℕ → Ω → ℂ} (hg : IsSteinhausRMF g P)
    (N q j M R₁ : ℕ) :
    Integrable (fun ω ↦ ‖dyadicOffDiagSum g N q j M R₁ ω‖ ^ 2) P ∧
      ∫ ω, ‖dyadicOffDiagSum g N q j M R₁ ω‖ ^ 2 ∂P ≤
        ∑ m₁ ∈ Icc 1 R₁, ∑ m₂ ∈ (Icc 1 R₁).filter (· ≠ m₁),
          ∑ u₃ ∈ Icc 1 R₁, ∑ u₄ ∈ (Icc 1 R₁).filter (· ≠ u₃), if m₁ * u₄ = m₂ * u₃ then
            ‖dyadicPairCoeff N q j M R₁ m₁ m₂‖ * ‖dyadicPairCoeff N q j M R₁ u₃ u₄‖ else 0 := by
  let S := ((Icc 1 R₁) ×ˢ (Icc 1 R₁)).filter fun p ↦ p.1 ≠ p.2
  let c (p : ℕ × ℕ) : ℂ := dyadicPairCoeff N q j M R₁ p.1 p.2
  let X (p : ℕ × ℕ) (ω : Ω) : ℂ := c p * (g p.1 ω * starRingEnd ℂ (g p.2 ω))
  have hsum_S (ω : Ω) : dyadicOffDiagSum g N q j M R₁ ω = ∑ p ∈ S, X p ω := by
    rw [dyadicOffDiagSum_eq_sum_pairCoeff]; simp only [S, X, c, sum_filter, sum_product]
    exact sum_congr rfl fun m₁ _ ↦ sum_congr rfl fun m₂ _ ↦ by
      by_cases h : m₁ = m₂; · subst h; simp
      simp [h, Ne.symm h]
  have hmeas_g (m : ℕ) : AEStronglyMeasurable (g m) P := (hg.aemeasurable m).aestronglyMeasurable
  have hmeas_conj (m : ℕ) : AEStronglyMeasurable (fun ω ↦ starRingEnd ℂ (g m ω)) P :=
    (Complex.continuous_conj.measurable.comp_aemeasurable (hg.aemeasurable m)).aestronglyMeasurable
  have hX_meas (p : ℕ × ℕ) : AEStronglyMeasurable (X p) P :=
    aestronglyMeasurable_const.mul ((hmeas_g p.1).mul (hmeas_conj p.2))
  have hae_le1 : ∀ᵐ ω ∂P, ∀ m ∈ Icc 1 R₁, ‖g m ω‖ ≤ 1 :=
    (ae_ball_iff (Icc 1 R₁).countable_toSet).mpr fun m _ ↦ hg.ae_norm_le_one m
  have hnorm_mul {a b : ℕ} {ω : Ω} (hω : ∀ m ∈ Icc 1 R₁, ‖g m ω‖ ≤ 1)
      (ha : a ∈ Icc 1 R₁) (hb : b ∈ Icc 1 R₁) : ‖g a ω‖ * ‖g b ω‖ ≤ 1 := by
    nlinarith [norm_nonneg (g a ω), norm_nonneg (g b ω), hω a ha, hω b hb]
  have hint_sq : Integrable (fun ω ↦ ‖dyadicOffDiagSum g N q j M R₁ ω‖ ^ 2) P := by
    rw [show (fun ω ↦ ‖dyadicOffDiagSum g N q j M R₁ ω‖ ^ 2) = fun ω ↦ ‖∑ p ∈ S, X p ω‖ ^ 2 from
      funext fun ω ↦ by rw [hsum_S]]
    refine Integrable.of_bound
      ((((continuous_pow 2).comp continuous_norm).measurable.comp_aemeasurable
        (Finset.aemeasurable_fun_sum S fun p _ ↦ (hX_meas p).aemeasurable)).aestronglyMeasurable)
      ((∑ p ∈ S, ‖c p‖) ^ 2) ?_
    filter_upwards [hae_le1] with ω hω; rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le S _).trans (sum_le_sum ?_)) 2
    intro p hp; rcases mem_product.mp (mem_filter.mp hp).1 with ⟨hp1, hp2⟩
    simp only [X, norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg (c p), hnorm_mul hω hp1 hp2]
  refine ⟨hint_sq, ?_⟩
  let Y (p q' : ℕ × ℕ) (ω : Ω) : ℂ := (c p * starRingEnd ℂ (c q')) *
    (g p.1 ω * starRingEnd ℂ (g p.2 ω) * starRingEnd ℂ (g q'.1 ω) * g q'.2 ω)
  have hY_int : ∀ p ∈ S, ∀ q' ∈ S, Integrable (Y p q') P := fun p hp q' hq' ↦ by
    rcases mem_product.mp (mem_filter.mp hp).1 with ⟨hp1, hp2⟩
    rcases mem_product.mp (mem_filter.mp hq').1 with ⟨hq1, hq2⟩
    refine Integrable.of_bound (aestronglyMeasurable_const.mul
      ((((hmeas_g p.1).mul (hmeas_conj p.2)).mul (hmeas_conj q'.1)).mul (hmeas_g q'.2)))
      (‖c p‖ * ‖c q'‖) ?_
    filter_upwards [hae_le1] with ω hω; simp only [Y, norm_mul, Complex.norm_conj]
    have hprod1 : ‖g p.1 ω‖ * ‖g p.2 ω‖ * ‖g q'.1 ω‖ * ‖g q'.2 ω‖ ≤ 1 := by
      nlinarith [hnorm_mul hω hp1 hp2, hnorm_mul hω hq1 hq2,
        mul_nonneg (norm_nonneg (g p.1 ω)) (norm_nonneg (g p.2 ω)),
        mul_nonneg (norm_nonneg (g q'.1 ω)) (norm_nonneg (g q'.2 ω))]
    exact (mul_le_mul_of_nonneg_left hprod1 (by positivity)).trans_eq (mul_one _)
  have hcast : ((∫ ω, ‖dyadicOffDiagSum g N q j M R₁ ω‖ ^ 2 ∂P : ℝ) : ℂ) =
      ∑ p ∈ S, ∑ q' ∈ S, if p.1 * q'.2 = p.2 * q'.1 then c p * starRingEnd ℂ (c q') else 0 := by
    rw [← integral_complex_ofReal]
    simp_rw [show ∀ ω, ((‖dyadicOffDiagSum g N q j M R₁ ω‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ S, ∑ q' ∈ S, Y p q' ω from fun ω ↦ by
      rw [hsum_S, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul]
      refine sum_congr rfl fun p _ ↦ ?_; rw [mul_sum]
      exact sum_congr rfl fun _ _ ↦ by dsimp [X, Y]; rw [map_mul, map_mul, Complex.conj_conj]; ring]
    rw [integral_finsetSum S fun p hp ↦ integrable_finsetSum S fun q' hq' ↦ hY_int p hp q' hq']
    refine sum_congr rfl fun p hp ↦ ?_
    rw [integral_finsetSum S fun q' hq' ↦ hY_int p hp q' hq']; refine sum_congr rfl fun q' hq' ↦ ?_
    rcases mem_product.mp (mem_filter.mp hp).1 with ⟨hp1, hp2⟩
    rcases mem_product.mp (mem_filter.mp hq').1 with ⟨hq1, hq2⟩
    dsimp [Y]; rw [integral_const_mul, hg.integral_four_prod (mem_Icc.mp hp1).1
      (mem_Icc.mp hp2).1 (mem_Icc.mp hq1).1 (mem_Icc.mp hq2).1]; split_ifs <;> simp
  have hre := congrArg Complex.re hcast; simp only [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre]; refine (sum_le_sum fun p _ ↦ sum_le_sum fun q' _ ↦
    show (if p.1 * q'.2 = p.2 * q'.1 then c p * starRingEnd ℂ (c q') else 0).re ≤
      if p.1 * q'.2 = p.2 * q'.1 then ‖c p‖ * ‖c q'‖ else 0 by
      split_ifs; · exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
      · simp).trans_eq ?_
  simp only [S, c, sum_filter, sum_product]
  refine sum_congr rfl fun m₁ _ ↦ sum_congr rfl fun m₂ _ ↦ ?_
  by_cases h12 : m₁ = m₂; · subst h12; simp
  simp only [ne_eq, h12, not_false_eq_true, Ne.symm h12, ↓reduceIte]
  refine sum_congr rfl fun u₃ _ ↦ sum_congr rfl fun u₄ _ ↦ ?_
  by_cases h34 : u₃ = u₄; · subst h34; simp
  simp only [h34, Ne.symm h34, not_false_eq_true, ↓reduceIte]

private lemma meas_posVariationPairs_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : ℕ → Ω → ℂ} (hg : IsSteinhausRMF g P)
    {N : ℕ} (hN : 256 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ¬ ∀ p ∈ posVariationPairs N,
        variationSum g N p.1 (p.2 : ℤ) ω ≤ 6 * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2 + ε)} ≤
      ENNReal.ofReal ((10 ^ 15 * Real.exp 22) *
        (1 + Real.log (Real.log (N : ℝ))) ^ 2 / (Real.log (N : ℝ)) ^ (2 * ε)) := by
  set R := ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊; set L := Nat.log 2 R + 1; set Q := ⌊4 * Real.pi * Real.sqrt N⌋₊
  let R_hi (l : ℕ) : ℕ := min (2 ^ (l + 1) - 1) R
  let w (q j : ℕ) : ℝ := 1 / ((N : ℝ) ^ (2 / 5 : ℝ) * j * q.totient * Real.log N)
  let Z (l : ℕ) (ω : Ω) : ℝ := ∑ q ∈ Icc 1 Q, ∑ j ∈ Icc 1 ⌊Real.sqrt (N : ℝ) / (q : ℝ)⌋₊,
    (w q j) ^ 2 * ‖dyadicOffDiagSum g N q j (2 ^ l) (R_hi l) ω‖ ^ 2
  have hN1 : (1 : ℝ) ≤ N := mod_cast (by omega : 1 ≤ N); have hN_pos : (0 : ℝ) < N := by positivity
  have hN02 : (N : ℝ) ^ (0.2 : ℝ) = (N : ℝ) ^ (1 / 5 : ℝ) := by norm_num
  have hR_ge1 : 1 ≤ R := Nat.le_floor <| by
    rw [Nat.cast_one, hN02]; exact Real.one_le_rpow hN1 (by norm_num)
  have hR_le_rpow : (R : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) := hN02 ▸ Nat.floor_le (by positivity)
  have hlogN_ge2 := two_le_log_of_eight_le (show 8 ≤ N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hL_le_logN : (L : ℝ) ≤ Real.log (N : ℝ) := by
    have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_log (Real.exp_pos 1)
        (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ)))
      rw [Real.log_exp, Real.log_pow] at h; push_cast at h; linarith
    have hlog_pow := Real.log_le_log (by positivity)
      ((Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))).trans hR_le_rpow)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_rpow hN_pos] at hlog_pow
    dsimp [L]; push_cast; nlinarith [show (0 : ℝ) ≤ (Nat.log 2 R : ℝ) by positivity]
  let U : Set Ω := {ω | ∀ m ∈ Icc 1 N, ‖g m ω‖ = 1}
  have hUc_zero : P Uᶜ = 0 := ae_iff.mp <|
    (ae_ball_iff (Icc 1 N).countable_toSet).mpr fun m hm ↦ hg.ae_norm_eq_one (mem_Icc.mp hm).1
  set T : ℝ := (Real.log (N : ℝ)) ^ (3 + 2 * ε)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hlogN_pos _
  have hsub : {ω | ¬ ∀ p ∈ posVariationPairs N,
        variationSum g N p.1 (p.2 : ℤ) ω ≤ 6 * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2 + ε)} ⊆
      Uᶜ ∪ ⋃ l ∈ range L, {ω | T ≤ Z l ω} := fun ω hω ↦ by
    refine (em (ω ∈ U)).elim (fun hωU ↦ Or.inr ?_) Or.inl
    push Not at hω; rcases hω with ⟨p, hp, hgt⟩
    rcases mem_biUnion.mp hp with ⟨q, hq, hp_im⟩
    rcases mem_image.mp hp_im with ⟨j, hj, rfl⟩; dsimp only at hgt
    have hvar : variationSum g N q (j : ℤ) ω ≤
        3 + ∑ l ∈ range L, w q j * ‖dyadicOffDiagSum g N q j (2 ^ l) (R_hi l) ω‖ :=
      variationSum_le_three_add_dyadic g (by omega) (mem_Icc.mp hq).1 (mem_Icc.mp hj).1 hωU
    have hex_l : ∃ l ∈ range L, (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2 + ε) ≤
        w q j * ‖dyadicOffDiagSum g N q j (2 ^ l) (R_hi l) ω‖ := by
      by_contra! hall
      have hle := (sum_le_sum fun l hl ↦ (hall l hl).le).trans_eq
        (by rw [sum_const, card_range, nsmul_eq_mul])
      have hmul_log : (L : ℝ) * (Real.log N) ^ ((3 : ℝ) / 2 + ε) ≤
          (Real.log N) ^ ((5 : ℝ) / 2 + ε) :=
        (mul_le_mul_of_nonneg_right hL_le_logN (by positivity)).trans_eq (by
          rw [show (5 : ℝ) / 2 + ε = 1 + ((3 : ℝ) / 2 + ε) by ring, Real.rpow_add hlogN_pos 1,
            Real.rpow_one])
      linarith [Real.one_le_rpow (by linarith : 1 ≤ Real.log (N : ℝ))
        (by positivity : (0 : ℝ) ≤ (5 : ℝ) / 2 + ε)]
    rcases hex_l with ⟨l, hl, hal⟩; refine Set.mem_iUnion₂.mpr ⟨l, hl, ?_⟩
    have hsq : T ≤ (w q j) ^ 2 * ‖dyadicOffDiagSum g N q j (2 ^ l) (R_hi l) ω‖ ^ 2 := by
      rw [show T = ((Real.log (N : ℝ)) ^ ((3 : ℝ) / 2 + ε)) ^ (2 : ℕ) by
        dsimp [T]; rw [← Real.rpow_natCast, ← Real.rpow_mul hlogN_pos.le]
        exact congrArg _ (by push_cast; ring), ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hal 2
    exact hsq.trans ((single_le_sum
      (f := fun j' ↦ (w q j') ^ 2 * ‖dyadicOffDiagSum g N q j' (2 ^ l) (R_hi l) ω‖ ^ 2)
      (fun _ _ ↦ by positivity) hj).trans (single_le_sum
      (f := fun q' : ℕ ↦ ∑ j' ∈ Icc 1 ⌊Real.sqrt (N : ℝ) / (q' : ℝ)⌋₊,
        (w q' j') ^ 2 * ‖dyadicOffDiagSum g N q' j' (2 ^ l) (R_hi l) ω‖ ^ 2)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity) hq))
  set B_quad : ℝ := (10 ^ 15 * Real.exp 22) * (Real.log N) ^ 2 * (1 + Real.log (Real.log N)) ^ 2
  have hB_nn : 0 ≤ B_quad := by dsimp [B_quad]; positivity
  have hmarkov_l : ∀ l ∈ range L, P {ω | T ≤ Z l ω} ≤ ENNReal.ofReal (B_quad / T) := fun l hl ↦ by
    have hMR_pow : 2 ^ l ≤ R := (Nat.pow_le_pow_right (by decide : 1 ≤ 2)
      (Nat.lt_succ_iff.mp (mem_range.mp hl))).trans (Nat.pow_log_le_self 2 (by omega))
    have hbd (q j : ℕ) := integrable_norm_dyadicOffDiagSum_sq_and_bound hg N q j (2 ^ l) (R_hi l)
    have hZ_int : Integrable (Z l) P :=
      integrable_finsetSum _ fun q _ ↦ integrable_finsetSum _ fun j _ ↦ (hbd q j).1.const_mul _
    have hZ_nn (ω : Ω) : 0 ≤ Z l ω := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
    have hZ_exp : ∫ ω, Z l ω ∂P ≤ B_quad := by
      dsimp [Z]
      rw [integral_finsetSum _ fun q _ ↦ integrable_finsetSum _ fun j _ ↦ (hbd q j).1.const_mul _]
      refine (sum_le_sum fun q _ ↦ ?_).trans (dyadicQuadrupleSum_le (M := 2 ^ l) (R₁ := R_hi l) hN
        (Nat.one_le_pow l 2 (by decide)) ((Nat.cast_le.mpr hMR_pow).trans hR_le_rpow)
        (le_min (by rw [pow_succ]; omega) hMR_pow)
        ((min_le_left _ _).trans (by rw [pow_succ]; omega)))
      rw [integral_finsetSum _ fun j _ ↦ (hbd q j).1.const_mul _]
      refine sum_le_sum fun j _ ↦ ?_; rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hbd q j).2 (sq_nonneg _)
    let S_l : Set Ω := {ω | T ≤ Z l ω}
    have hlin := mul_meas_ge_le_lintegral₀
      (ENNReal.measurable_ofReal.comp_aemeasurable hZ_int.aemeasurable) (ENNReal.ofReal T)
    rw [← show S_l = {ω | ENNReal.ofReal T ≤ (ENNReal.ofReal ∘ Z l) ω} from
      Set.ext fun ω ↦ (ENNReal.ofReal_le_ofReal_iff (hZ_nn ω)).symm] at hlin
    dsimp only [Function.comp_apply] at hlin
    rw [← ofReal_integral_eq_lintegral_ofReal hZ_int (Filter.Eventually.of_forall hZ_nn)] at hlin
    have hmul_real : ENNReal.ofReal (T * P.real S_l) ≤ ENNReal.ofReal B_quad := by
      rw [ENNReal.ofReal_mul hT_pos.le, Measure.real_def,
        ENNReal.ofReal_toReal (measure_ne_top P S_l)]
      exact hlin.trans (ENNReal.ofReal_le_ofReal hZ_exp)
    rw [← ENNReal.ofReal_toReal (measure_ne_top P S_l), ← Measure.real_def]
    exact ENNReal.ofReal_le_ofReal
      ((le_div_iff₀' hT_pos).mpr ((ENNReal.ofReal_le_ofReal_iff hB_nn).mp hmul_real))
  have hmeas_le : P {ω | ¬ ∀ p ∈ posVariationPairs N,
        variationSum g N p.1 (p.2 : ℤ) ω ≤ 6 * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2 + ε)} ≤
      ENNReal.ofReal ((L : ℝ) * (B_quad / T)) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans <| by
      rw [hUc_zero, zero_add]
      refine (measure_biUnion_finset_le _ _).trans ((sum_le_sum hmarkov_l).trans_eq ?_)
      rw [sum_const, card_range, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg L)])
  refine hmeas_le.trans (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right hL_le_logN (div_nonneg hB_nn hT_pos.le)).trans_eq ?_))
  dsimp [B_quad, T]; rw [Real.rpow_add hlogN_pos 3 (2 * ε), show (Real.log N) ^ (3 : ℝ) =
    Real.log N * (Real.log N) ^ 2 by rw [show (3 : ℝ) = 1 + (2 : ℕ) by norm_num,
      Real.rpow_add hlogN_pos, Real.rpow_one, Real.rpow_natCast]]
  field_simp [hlogN_pos.ne', (Real.rpow_pos_of_pos hlogN_pos (2 * ε)).ne']

/-- Probabilistic upper bound on the shifted variance functional `maxVariation f N`:
for any Steinhaus random multiplicative function $f$, there exists $C > 0$ such that for every
$\varepsilon > 0$, $\mathbb{P}(\mathrm{maxVariation}(f, N) \le C (\log N)^{5/2 + \varepsilon})
\to 1$ as $N \to \infty$. -/
theorem lemma_variation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun N : ℕ ↦ P.real {ω |
          maxVariation f N ω ≤ C * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2 + ε)})
        Filter.atTop (nhds 1) := by
  refine ⟨6, by norm_num, fun ε hε ↦ ?_⟩
  let err (N : ℕ) : ℝ := (2 * 10 ^ 15 * Real.exp 22) *
    ((1 + Real.log (Real.log (N : ℝ))) / (Real.log (N : ℝ)) ^ ε) ^ 2
  have herr_tendsto : Filter.Tendsto (fun N : ℕ ↦ 1 - err N) Filter.atTop (nhds 1) := by
    have hsum : Filter.Tendsto (fun x : ℝ ↦ (1 + Real.log x) / x ^ ε) Filter.atTop (nhds 0) := by
      rw [show (fun x : ℝ ↦ (1 + Real.log x) / x ^ ε) = fun x ↦ (x ^ ε)⁻¹ + Real.log x / x ^ ε
          from funext fun x ↦ by rw [add_div, one_div], show (0 : ℝ) = 0 + 0 by norm_num]
      exact (tendsto_rpow_atTop hε).inv_tendsto_atTop.add
        (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
    have hsq := ((continuous_pow 2).tendsto 0).comp
      (hsum.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    have herr0 : Filter.Tendsto err Filter.atTop (nhds 0) := by
      simpa [err, Function.comp_def] using tendsto_const_nhds.mul hsq
    simpa using tendsto_const_nhds.sub herr0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' herr_tendsto tendsto_const_nhds ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨256, fun N hN ↦ ?_⟩
    set B : ℝ := 6 * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2 + ε)
    let G_N : Set Ω := {ω | maxVariation f N ω ≤ B}
    let f_conj (m : ℕ) (ω' : Ω) : ℂ := starRingEnd ℂ (f m ω')
    have hG_meas : NullMeasurableSet G_N P :=
      (aemeasurable_maxVariation hf.aemeasurable (by omega)).nullMeasurable measurableSet_Iic
    have hcompl_sub : G_Nᶜ ⊆
        {ω | ¬ ∀ p ∈ posVariationPairs N, variationSum f N p.1 (p.2 : ℤ) ω ≤ B} ∪
          {ω | ¬ ∀ p ∈ posVariationPairs N, variationSum f_conj N p.1 (p.2 : ℤ) ω ≤ B} :=
      fun ω hω ↦ by
        rw [Set.mem_union]; by_contra hnot; rw [not_or] at hnot
        exact hω (maxVariation_le_of_posVariationPairs f (by omega) ω
          (Classical.not_not.mp hnot.1) (Classical.not_not.mp hnot.2))
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have herr_half_nn : 0 ≤ (10 ^ 15 * Real.exp 22) *
        (1 + Real.log (Real.log N)) ^ 2 / (Real.log N) ^ (2 * ε) := by positivity
    have herr_eq : err N = 2 * ((10 ^ 15 * Real.exp 22) *
        (1 + Real.log (Real.log N)) ^ 2 / (Real.log N) ^ (2 * ε)) := by
      dsimp [err]; rw [div_pow, ← Real.rpow_natCast ((Real.log N) ^ ε) 2,
        ← Real.rpow_mul hlogN_pos.le]; push_cast; ring_nf
    have hcompl_le : P G_Nᶜ ≤ ENNReal.ofReal (err N) :=
      ((measure_mono hcompl_sub).trans (measure_union_le _ _)).trans <|
        (add_le_add (meas_posVariationPairs_gt_le hf hN hε)
          (meas_posVariationPairs_gt_le hf.conj hN hε)).trans_eq
          (by rw [← ENNReal.ofReal_add herr_half_nn herr_half_nn, herr_eq]; ring_nf)
    have hPreal_compl : P.real G_Nᶜ ≤ err N := by
      rw [Measure.real_def]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcompl_le).trans_eq
        (ENNReal.toReal_ofReal (by rw [herr_eq]; positivity))
    rw [Measure.real_def, prob_compl_eq_one_sub₀ hG_meas,
      ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one, ← Measure.real_def]
      at hPreal_compl
    linarith
  · refine Filter.eventually_atTop.mpr ⟨1, fun N _ ↦ ?_⟩; rw [Measure.real_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

end Papers.arxiv_2401_16256
