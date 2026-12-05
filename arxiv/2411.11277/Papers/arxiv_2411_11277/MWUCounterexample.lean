module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Bui, Hoa T. Vu, "Massively Parallel
   Maximum Coverage Revisited", arXiv:2411.11277, https://arxiv.org/abs/2411.11277. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11277.Defs
public import Papers.arxiv_2411_11277.PrefixCoverage
public import Papers.arxiv_2411_11277.Oracle
public import Papers.arxiv_2411_11277.MWU
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample to the Literal Infeasibility Converse in Lemma 6 (`main.tex:455`)

This module formalizes an explicit finite set family (`n = 199`, `m = 101`, `k = 1`, `L = 100`,
`ε = 1/4`) satisfying all standing hypotheses of Sections 1–3 of Bui and Vu (`arXiv:2411.11277`)
for which no exact `Π₁`-feasible solution with objective `L = 100` exists, yet Algorithm 2
(`alg:mwu`) completes all `T` iterations and outputs a valid `(1 + ε)`-approximate solution rather
than declaring infeasibility. This clarifies the literal "Otherwise" sentence at `main.tex:455`
while confirming that the `Ψ₁` promise specification required by Theorem 2 holds unconditionally.

## Main definitions

- `mwuCounterexampleFamily`: Explicit `Fin 101 → Finset (Fin 199)` instance (`OPT₁ = 99 < 100`).

## Main results

- `mwu_infeasible_not_always_detected`: Disproof under standard Lean axioms showing all standing
  assumptions hold, `Π₁` is strictly infeasible at `L = 100`, yet `mwuOutput` returns `some`.
-/

public section

namespace Papers.arxiv_2411_11277

open scoped BigOperators

/-! ### Public Counterexample to the Literal Infeasibility Converse (`main.tex:455`) -/

/-- Explicit counterexample family (`n = 199`, `m = 101`, `k = 1`, `L = 100`):
- `S 0 = {0, …, 98}` (99 elements, each of frequency 1),
- `S (1 + r) = {99, …, 198} \ {99 + r}` for `r ∈ {0, …, 99}` (each of size 99, each element in
  `{99, …, 198}` of frequency 99). -/
@[expose] def mwuCounterexampleFamily : Fin 101 → Finset (Fin 199) :=
  fun j ↦
    if j.val = 0 then
      Finset.univ.filter (fun i : Fin 199 ↦ i.val < 99)
    else
      Finset.univ.filter (fun i : Fin 199 ↦ 99 ≤ i.val ∧ i.val ≠ 98 + j.val)

private theorem card_filter_lt_fin (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).card = k := by
  have hbij : (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).card =
      (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
  simpa using hbij

private theorem card_filter_ge_fin (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val)).card = n - k := by
  have hcompl : Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val) =
      Finset.univ \ Finset.univ.filter (fun i : Fin n ↦ i.val < k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, true_and]
    omega
  rw [hcompl, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
    Fintype.card_fin, card_filter_lt_fin n k hk]

private theorem mwuCounterexample_freq (i : Fin 199) :
    freq mwuCounterexampleFamily i = if i.val < 99 then 1 else 99 := by
  rw [freq_eq_card_filter]
  unfold mwuCounterexampleFamily
  by_cases hi : i.val < 99
  · simp only [hi, ↓reduceIte]
    have hfilt :
        Finset.univ.filter (fun j : Fin 101 ↦
          i ∈ if j.val = 0 then Finset.univ.filter (fun x : Fin 199 ↦ x.val < 99)
            else Finset.univ.filter (fun x : Fin 199 ↦ 99 ≤ x.val ∧ x.val ≠ 98 + j.val)) =
        {(⟨0, by decide⟩ : Fin 101)} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        by_cases hj : j.val = 0
        · exact Fin.ext hj
        · simp only [hj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h
          omega
      · intro h; subst h; simp [hi]
    rw [hfilt, Finset.card_singleton]
  · simp only [hi, ↓reduceIte]
    let j₀ : Fin 101 := ⟨i.val - 98, by omega⟩
    let z₀ : Fin 101 := ⟨0, by decide⟩
    have hne : z₀ ≠ j₀ := by intro h; have := congrArg Fin.val h; simp [z₀, j₀] at this; omega
    have hfilt :
        Finset.univ.filter (fun j : Fin 101 ↦
          i ∈ if j.val = 0 then Finset.univ.filter (fun x : Fin 199 ↦ x.val < 99)
            else Finset.univ.filter (fun x : Fin 199 ↦ 99 ≤ x.val ∧ x.val ≠ 98 + j.val)) =
        (Finset.univ.erase z₀).erase j₀ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · intro h
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h
          omega
        · simp only [hj0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h
          refine ⟨?_, ?_, trivial⟩
          · intro heq; subst heq; simp [j₀] at h; omega
          · intro heq; subst heq; simp [z₀] at hj0
      · rintro ⟨hnj, hnz, _⟩
        have hj0 : j.val ≠ 0 := fun h ↦ hnz (Fin.ext h)
        simp only [hj0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by omega, ?_⟩
        intro heq
        exact hnj (Fin.ext (by simp [j₀]; omega))
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private theorem mwuCounterexample_freq_lt {i : Fin 199} (hi : i.val < 99) :
    freq mwuCounterexampleFamily i = 1 := by
  rw [mwuCounterexample_freq]; simp only [hi, ↓reduceIte]

private theorem mwuCounterexample_freq_ge {i : Fin 199} (hi : 99 ≤ i.val) :
    freq mwuCounterexampleFamily i = 99 := by
  rw [mwuCounterexample_freq]; simp only [show ¬ i.val < 99 by omega, ↓reduceIte]

private theorem mwuCounterexample_card (j : Fin 101) :
    (mwuCounterexampleFamily j).card = 99 := by
  unfold mwuCounterexampleFamily
  by_cases hj : j.val = 0
  · simp only [hj, ↓reduceIte]
    exact card_filter_lt_fin 199 99 (by omega)
  · simp only [hj, ↓reduceIte]
    let B : Finset (Fin 199) := Finset.univ.filter (fun i : Fin 199 ↦ 99 ≤ i.val)
    let i₀ : Fin 199 := ⟨98 + j.val, by omega⟩
    have hi₀B : i₀ ∈ B := by simp [B, i₀]; omega
    have hBcard : B.card = 100 := card_filter_ge_fin 199 99 (by omega)
    have hfilt :
        Finset.univ.filter (fun i : Fin 199 ↦ 99 ≤ i.val ∧ i.val ≠ 98 + j.val) = B.erase i₀ := by
      ext i
      simp only [B, i₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun h ↦ h2 (congrArg Fin.val h), h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, fun h ↦ h1 (Fin.ext h)⟩
    rw [hfilt, Finset.card_erase_of_mem hi₀B, hBcard]

private theorem mwuCounterexample_infeasible :
    ¬ ∃ x z, Pi1Feasible mwuCounterexampleFamily 1 x z ∧ ∑ i : Fin 199, x i = 100 := by
  rintro ⟨x, z, hfeas, hsum⟩
  have hcov : AllCovered mwuCounterexampleFamily := fun i ↦ by
    rw [mwuCounterexample_freq]; split_ifs <;> omega
  let y : Fin 101 → ℝ := fun j ↦ 1 - z j
  have hpi0 : Pi0Feasible mwuCounterexampleFamily 1 x y :=
    (pi0_iff_pi1 mwuCounterexampleFamily hcov 1 x y z (fun j ↦ by dsimp only [y]; ring)).mpr hfeas
  have hle : ∑ i : Fin 199, x i ≤ 99 := by
    calc
      ∑ i : Fin 199, x i
          ≤ ∑ i : Fin 199, ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ mwuCounterexampleFamily j), y j :=
            Finset.sum_le_sum fun i _ ↦ hpi0.2.1 i
      _ = ∑ j : Fin 101, ((mwuCounterexampleFamily j).card : ℝ) * y j := by
            calc
              ∑ i : Fin 199, ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ mwuCounterexampleFamily j), y j
                  = ∑ i : Fin 199, ∑ j : Fin 101,
                      if i ∈ mwuCounterexampleFamily j then y j else 0 := by
                    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_filter ..
              _ = ∑ j : Fin 101, ∑ i : Fin 199,
                      if i ∈ mwuCounterexampleFamily j then y j else 0 := Finset.sum_comm
              _ = ∑ j : Fin 101, ∑ _i ∈ mwuCounterexampleFamily j, y j := by
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [← Finset.sum_filter]
                    congr 1; ext i; simp
              _ = ∑ j : Fin 101, ((mwuCounterexampleFamily j).card : ℝ) * y j := by
                    refine Finset.sum_congr rfl fun j _ ↦ by simp
      _ = 99 * ∑ j : Fin 101, y j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mwuCounterexample_card j]
            norm_num
      _ = 99 * 1 := by rw [hpi0.2.2]; norm_num
      _ = 99 := mul_one _
  linarith

/-- Helper: if `∃ x z ∈ P` with `oracleLHS S w x z ≤ ∑ w`, then `oracleEval` returns `some`. -/
private theorem oracleEval_isSome_of_exists_lhs_le {n m N k L : ℕ}
    (S : Fin m → Finset (Fin n)) (hk : k ≤ m) (hL : L ≤ n)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {x : Fin n → ℝ} {z : Fin m → ℝ}
    (hP : ConvexRegionP n m k (L : ℝ) x z) (hlhs : oracleLHS S w x z ≤ ∑ i : Fin n, w i) :
    (oracleEval S k L N w).isSome = true := by
  let b := truncBits N
  let X := bottomKIndices (pHatNat S w b) L
  let Z := bottomKIndices (qHatNat S w b) (m - k)
  let lhsNat := ∑ i ∈ X, pHatNat S w b i + ∑ j ∈ Z, qHatNat S w b j
  let rhsNat := Nat.floor ((∑ i : Fin n, w i) * (2 : ℝ) ^ b)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hsumw_nn : 0 ≤ ∑ i : Fin n, w i := Finset.sum_nonneg fun i _ ↦ hw i
  have hmin_x :
      ∑ i ∈ bottomKIndices (pHat S w b) L, pHat S w b i ≤ ∑ i : Fin n, pHat S w b i * x i :=
    min_linear_over_box hL (pHat S w b) hP.1.1 hP.2.1
  have hmk_sum : ∑ j : Fin m, z j = ((m - k : ℕ) : ℝ) := by rw [hP.2.2, Nat.cast_sub hk]
  have hmin_z :
      ∑ j ∈ bottomKIndices (qHat S w b) (m - k), qHat S w b j ≤
        ∑ j : Fin m, qHat S w b j * z j :=
    min_linear_over_box (Nat.sub_le m k) (qHat S w b) hP.1.2 hmk_sum
  have hbotP : X = bottomKIndices (pHat S w b) L := bottomKIndices_pHatNat_eq S w b L
  have hbotQ : Z = bottomKIndices (qHat S w b) (m - k) := bottomKIndices_qHatNat_eq S w b (m - k)
  have hlhs_hat_le : oracleLHSHat S w b x z ≤ oracleLHS S w x z := by
    rw [oracleLHS_eq, oracleLHSHat_eq_sum]
    have hp_le : ∀ i, pHat S w b i ≤ oracleP S w i := fun i ↦ by
      rw [pHat_eq_div, pHatNat_eq_truncNat, truncNat_eq_natFloor, div_le_iff₀ h2pos]
      exact Nat.floor_le (mul_nonneg (div_nonneg (hw i) (Nat.cast_nonneg _)) h2pos.le)
    have hq_le : ∀ j, qHat S w b j ≤ oracleQ S w j := fun j ↦ by
      rw [qHat_eq_div, qHatNat_eq_sum, oracleQ_eq_sum, Nat.cast_sum, Finset.sum_div]
      exact Finset.sum_le_sum fun i _ ↦ hp_le i
    have h1 : ∑ i : Fin n, pHat S w b i * x i ≤ ∑ i : Fin n, oracleP S w i * x i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hp_le i) (hP.1.1 i).1
    have h2 : ∑ j : Fin m, qHat S w b j * z j ≤ ∑ j : Fin m, oracleQ S w j * z j :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hq_le j) (hP.1.2 j).1
    linarith
  have hlhs_div : (lhsNat : ℝ) / (2 : ℝ) ^ b ≤ ∑ i : Fin n, w i := by
    have heq : (lhsNat : ℝ) / (2 : ℝ) ^ b =
        ∑ i ∈ X, pHat S w b i + ∑ j ∈ Z, qHat S w b j := by
      simp only [lhsNat, pHat_eq_div, qHat_eq_div, Nat.cast_add, Nat.cast_sum, add_div,
        Finset.sum_div]
    rw [heq, hbotP, hbotQ]
    have : ∑ i ∈ bottomKIndices (pHat S w b) L, pHat S w b i +
        ∑ j ∈ bottomKIndices (qHat S w b) (m - k), qHat S w b j ≤ oracleLHSHat S w b x z := by
      rw [oracleLHSHat_eq_sum]; linarith
    linarith
  have hle_nat : lhsNat ≤ rhsNat :=
    (Nat.le_floor_iff (mul_nonneg hsumw_nn h2pos.le)).mpr ((div_le_iff₀ h2pos).mp hlhs_div)
  rw [oracleEval_eq_ite]
  simp only [b, X, Z, lhsNat, rhsNat, hle_nat, ↓reduceIte, Option.isSome_some]

private theorem two_rpow_bounds_aux :
    (2 : ℝ) ^ (26 / 4 : ℝ) < (9088 / 100 : ℝ) ∧
    (10752 / 100 : ℝ) < (2 : ℝ) ^ (27 / 4 : ℝ) ∧
    (2 : ℝ) ^ (38 / 396 : ℝ) < (1072 / 1000 : ℝ) ∧
    (998 / 1000 : ℝ) < (2 : ℝ) ^ (-1 / 396 : ℝ) ∧
    (1001 / 1000 : ℝ) < (2 : ℝ) ^ (1 / 396 : ℝ) := by
  have hpos : (0 : ℝ) < 2 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h4 : ((2 : ℝ) ^ (26 / 4 : ℝ)) ^ (4 : ℕ) < (9088 / 100 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) h4
  · have h4 : (10752 / 100 : ℝ) ^ (4 : ℕ) < ((2 : ℝ) ^ (27 / 4 : ℝ)) ^ (4 : ℕ) := by
      have hr : ((2 : ℝ) ^ (27 / 4 : ℝ)) ^ (4 : ℕ) = (2 : ℝ) ^ (27 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
      rw [hr]; norm_num
    exact lt_of_pow_lt_pow_left₀ 4 (by positivity) h4
  · have hmono : (2 : ℝ) ^ (38 / 396 : ℝ) ≤ (2 : ℝ) ^ (1 / 10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h10 : ((2 : ℝ) ^ (1 / 10 : ℝ)) ^ (10 : ℕ) < (1072 / 1000 : ℝ) ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      norm_num
    exact lt_of_le_of_lt hmono (lt_of_pow_lt_pow_left₀ 10 (by norm_num) h10)
  · have hmono : (2 : ℝ) ^ (-1 / 396 : ℝ) ≥ (2 : ℝ) ^ (-1 / 350 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h1 : (998 / 1000 : ℝ) < (2 : ℝ) ^ (-1 / 350 : ℝ) := by
      have hpos_r : (0 : ℝ) < (2 : ℝ) ^ (1 / 350 : ℝ) := by positivity
      rw [show (-1 / 350 : ℝ) = -(1 / 350 : ℝ) by ring, Real.rpow_neg hpos.le,
        lt_inv_comm₀ (by norm_num) hpos_r]
      have h350 : ((2 : ℝ) ^ (1 / 350 : ℝ)) ^ (350 : ℕ) < ((998 / 1000 : ℝ)⁻¹) ^ (350 : ℕ) := by
        have hl : ((2 : ℝ) ^ (1 / 350 : ℝ)) ^ (350 : ℕ) = 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
        rw [hl]
        have h10 : (10202 / 10000 : ℝ) ≤ (1000 / 998 : ℝ) ^ (10 : ℕ) := by norm_num
        have h35 : (2 : ℝ) < (10202 / 10000 : ℝ) ^ (35 : ℕ) := by norm_num
        have hstep : (2 : ℝ) < (1000 / 998 : ℝ) ^ (350 : ℕ) := by
          calc
            (2 : ℝ) < (10202 / 10000 : ℝ) ^ (35 : ℕ) := h35
            _ ≤ ((1000 / 998 : ℝ) ^ (10 : ℕ)) ^ (35 : ℕ) :=
              pow_le_pow_left₀ (by norm_num) h10 35
            _ = (1000 / 998 : ℝ) ^ (350 : ℕ) := by rw [← pow_mul]
        have hinv : (998 / 1000 : ℝ)⁻¹ = (1000 / 998 : ℝ) := by norm_num
        rwa [hinv]
      exact lt_of_pow_lt_pow_left₀ 350 (by norm_num) h350
    linarith
  · have h396 : (1001 / 1000 : ℝ) ^ (396 : ℕ) < ((2 : ℝ) ^ (1 / 396 : ℝ)) ^ (396 : ℕ) := by
      have hr : ((2 : ℝ) ^ (1 / 396 : ℝ)) ^ (396 : ℕ) = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
      rw [hr]
      have h10 : (1001 / 1000 : ℝ) ^ (10 : ℕ) ≤ (10101 / 10000 : ℝ) := by norm_num
      have h40 : (10101 / 10000 : ℝ) ^ (40 : ℕ) < (2 : ℝ) := by norm_num
      have hle : (1001 / 1000 : ℝ) ^ (396 : ℕ) ≤ (1001 / 1000 : ℝ) ^ (400 : ℕ) :=
        pow_le_pow_right₀ (by norm_num) (by norm_num)
      have hpow : (1001 / 1000 : ℝ) ^ (400 : ℕ) ≤ (10101 / 10000 : ℝ) ^ (40 : ℕ) := by
        calc
          (1001 / 1000 : ℝ) ^ (400 : ℕ) = ((1001 / 1000 : ℝ) ^ (10 : ℕ)) ^ (40 : ℕ) := by
            rw [← pow_mul]
          _ ≤ (10101 / 10000 : ℝ) ^ (40 : ℕ) := pow_le_pow_left₀ (by norm_num) h10 40
      exact lt_of_le_of_lt (hle.trans hpow) h40
    exact lt_of_pow_lt_pow_left₀ 396 (by positivity) h396

private theorem mwuT_199_le_480 : mwuT 199 (1 / 4 : ℝ) ≤ 480 := by
  rw [mwuT_eq_ceil, Nat.ceil_le]
  have hlog : Real.log (2 * (199 : ℝ)) < 6 := by
    have hlt : 2 * (199 : ℝ) < Real.exp 6 := by
      have he : (2718 / 1000 : ℝ) < Real.exp 1 := by
        have := Real.exp_one_gt_d9
        linarith
      have hpow : (2718 / 1000 : ℝ) ^ (6 : ℕ) < (Real.exp 1) ^ (6 : ℕ) :=
        pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt
  have hq : (1 / 4 : ℝ) ^ 2 = 1 / 16 := by norm_num
  have h : 5 * Real.log (2 * (199 : ℝ)) / (1 / 4 : ℝ) ^ 2 < 480 := by
    rw [hq, div_lt_iff₀ (by norm_num)]
    have h480 : (480 : ℝ) * (1 / 16) = 30 := by norm_num
    rw [h480]
    linarith
  exact_mod_cast h.le

/-- Disproof under standard Lean axioms of the literal infeasibility converse at `main.tex:455`:
on `mwuCounterexampleFamily` (`n = 199`, `m = 101`, `k = 1`, `L = 100`, `ε = 1/4`, `N = 199`),
all standing assumptions of Sections 1–3 hold (`AllCovered`, `m ≤ n`, `1/ε < n/10`, `ε ≤ 1/4`),
no exact `Π₁`-feasible solution with objective `L = 100` exists, yet Algorithm 2 does NOT declare
infeasibility and returns a valid `(1 + ε)`-approximate solution (`ApproxPi1`). -/
theorem mwu_infeasible_not_always_detected :
    let S := mwuCounterexampleFamily
    let ε : ℝ := 1 / 4
    let T := mwuT 199 ε
    AllCovered S ∧ (101 : ℕ) ≤ 199 ∧ 1 / ε < (199 : ℝ) / 10 ∧ ε ≤ 1 / 4 ∧
    (¬ ∃ x z, Pi1Feasible S 1 x z ∧ ∑ i : Fin 199, x i = 100) ∧
    (mwuOutput S 1 100 199 ε T).isSome = true := by
  intro S ε T
  have hcov : AllCovered S := fun i ↦ by
    simp only [S, mwuCounterexample_freq]; split_ifs <;> omega
  refine ⟨hcov, by omega, by norm_num [ε], by norm_num [ε], mwuCounterexample_infeasible, ?_⟩
  let A : Finset (Fin 199) := Finset.univ.filter (fun i : Fin 199 ↦ i.val < 99)
  let B : Finset (Fin 199) := Finset.univ.filter (fun i : Fin 199 ↦ 99 ≤ i.val)
  have hAcard : A.card = 99 := card_filter_lt_fin 199 99 (by omega)
  have hBcard : B.card = 100 := card_filter_ge_fin 199 99 (by omega)
  have h2b_gt : (10 ^ 20 : ℝ) < (2 : ℝ) ^ (truncBits 199) := by
    have h1 : 2 * (199 : ℕ) ^ 10 ≤ 2 ^ Nat.clog 2 (2 * 199 ^ 10) :=
      Nat.le_pow_clog (by decide) (2 * 199 ^ 10)
    have h2 : 2 ^ Nat.clog 2 (2 * 199 ^ 10) ≤ 2 ^ truncBits 199 :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    have h3 : (10 : ℕ) ^ 20 < 2 * (199 : ℕ) ^ 10 := by norm_num
    have h4 : (10 : ℕ) ^ 20 < 2 ^ truncBits 199 := lt_of_lt_of_le h3 (h1.trans h2)
    exact_mod_cast h4
  obtain ⟨hb26, hb27, hb38, hbm1, hbp1⟩ := two_rpow_bounds_aux
  -- Inductive invariant for all t ≤ 480
  let Inv : ℕ → Prop := fun t ↦
    let st := mwuIter S 1 100 199 ε t
    st.alive = true ∧
    (∃ eA : ℤ, 0 ≤ eA ∧ eA ≤ 27 ∧
      (∀ i : Fin 199, i.val < 99 → st.eCum i = eA) ∧
      (∀ i j : Fin 199, 99 ≤ i.val → 99 ≤ j.val → st.eCum i - st.eCum j ≤ 2) ∧
      -(100 * eA + 2 * (t : ℤ)) ≤ ∑ i ∈ B, st.eCum i ∧
      ∑ i ∈ B, st.eCum i ≤ -100 * eA)
  have hInv : ∀ t ≤ 480, Inv t := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨rfl, 0, le_rfl, by omega, fun i _ ↦ rfl, fun i j _ _ ↦ by simp,
        by simp, by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨halive, eA, heA0, heA27, hAeq, hBsp, hBsum_lo, hBsum_hi⟩ := ih (by omega)
      let st := mwuIter S 1 100 199 ε t
      let w := mwuWeight S ε st.eCum
      have hw_pos : ∀ i, 0 < w i := fun i ↦ mwuWeight_pos S ε st.eCum i
      have hB_bounds : ∀ i : Fin 199, 99 ≤ i.val → -38 ≤ st.eCum i ∧ st.eCum i ≤ 1 := by
        intro i hi
        have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        have hup : 100 * st.eCum i ≤ (∑ j ∈ B, st.eCum j) + 198 := by
          have h1 : ∑ j ∈ B, (st.eCum i - st.eCum j) ≤ ∑ j ∈ B, (if j = i then (0 : ℤ) else 2) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            split_ifs with hji
            · subst hji; simp
            · exact hBsp i j hi (Finset.mem_filter.mp hj).2
          have h2 : ∑ j ∈ B, (if j = i then (0 : ℤ) else 2) = 198 := by
            rw [Finset.sum_ite, Finset.filter_eq' B i]
            simp only [hiB, ↓reduceIte, Finset.sum_const_zero, zero_add]
            have : (B.filter (fun j ↦ ¬ j = i)).card = 99 := by
              rw [show B.filter (fun j ↦ ¬ j = i) = B.erase i by ext x; simp [and_comm],
                Finset.card_erase_of_mem hiB, hBcard]
            simp [this]
          rw [Finset.sum_sub_distrib, Finset.sum_const, hBcard] at h1
          simp only [nsmul_eq_mul] at h1
          push_cast at h1
          linarith
        have hlo : (∑ j ∈ B, st.eCum j) - 198 ≤ 100 * st.eCum i := by
          have h1 : ∑ j ∈ B, (st.eCum j - st.eCum i) ≤ ∑ j ∈ B, (if j = i then (0 : ℤ) else 2) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            split_ifs with hji
            · subst hji; simp
            · exact hBsp j i (Finset.mem_filter.mp hj).2 hi
          have h2 : ∑ j ∈ B, (if j = i then (0 : ℤ) else 2) = 198 := by
            rw [Finset.sum_ite, Finset.filter_eq' B i]
            simp only [hiB, ↓reduceIte, Finset.sum_const_zero, zero_add]
            have : (B.filter (fun j ↦ ¬ j = i)).card = 99 := by
              rw [show B.filter (fun j ↦ ¬ j = i) = B.erase i by ext x; simp [and_comm],
                Finset.card_erase_of_mem hiB, hBcard]
            simp [this]
          rw [Finset.sum_sub_distrib, Finset.sum_const, hBcard] at h1
          simp only [nsmul_eq_mul] at h1
          push_cast at h1
          linarith
        dsimp only [st] at hup hlo ⊢
        omega
      have hwA_eq : ∀ i : Fin 199, i.val < 99 → w i = (2 : ℝ) ^ (-(eA : ℝ) / 4) := by
        intro i hi
        change mwuWeight S ε st.eCum i = _
        rw [mwuWeight_eq_rpow, mwuCounterexample_freq_lt hi, hAeq i hi]
        congr 1; simp only [ε]; push_cast; ring
      have hwB_eq : ∀ i : Fin 199, 99 ≤ i.val → w i = (2 : ℝ) ^ (-(st.eCum i : ℝ) / 396) := by
        intro i hi
        change mwuWeight S ε st.eCum i = _
        rw [mwuWeight_eq_rpow, mwuCounterexample_freq_ge hi]
        congr 1; simp only [ε]; push_cast; ring
      have hwB_range : ∀ i : Fin 199, 99 ≤ i.val →
        (998 / 1000 : ℝ) < w i ∧ w i < (1072 / 1000 : ℝ) := by
        intro i hi
        rw [hwB_eq i hi]
        obtain ⟨hlo, hhi⟩ := hB_bounds i hi
        have h1 : (-1 / 396 : ℝ) ≤ -(st.eCum i : ℝ) / 396 := by
          have : (st.eCum i : ℝ) ≤ 1 := by exact_mod_cast hhi
          linarith
        have h2 : -(st.eCum i : ℝ) / 396 ≤ (38 / 396 : ℝ) := by
          have : (-38 : ℝ) ≤ (st.eCum i : ℝ) := by exact_mod_cast hlo
          linarith
        exact ⟨lt_of_lt_of_le hbm1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) h1),
          lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by norm_num) h2) hb38⟩
      -- Split on eA ≤ 26 (Branch 1) vs eA = 27 (Branch 2)
      by_cases heA_lt : eA ≤ 26
      · -- Branch 1: eA ≤ 26
        have hwA_lo : (100 / 9088 : ℝ) < (2 : ℝ) ^ (-(eA : ℝ) / 4) := by
          have h1 : (-(26 / 4 : ℝ)) ≤ -(eA : ℝ) / 4 := by
            have : (eA : ℝ) ≤ 26 := by exact_mod_cast heA_lt
            linarith
          have h2 : (100 / 9088 : ℝ) < (2 : ℝ) ^ (-(26 / 4 : ℝ)) := by
            rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              lt_inv_comm₀ (by norm_num) (by positivity)]
            simpa using hb26
          exact lt_of_lt_of_le h2 (Real.rpow_le_rpow_of_exponent_le (by norm_num) h1)
        -- Candidate 1: x = 1_B, z = 1_{1..100}
        let x1 : Fin 199 → ℝ := fun i ↦ if 99 ≤ i.val then 1 else 0
        let z1 : Fin 101 → ℝ := fun j ↦ if j.val = 0 then 0 else 1
        have hP1 : ConvexRegionP 199 101 1 (100 : ℝ) x1 z1 := by
          refine ⟨⟨fun i ↦ by dsimp [x1]; split_ifs <;> norm_num,
            fun j ↦ by dsimp [z1]; split_ifs <;> norm_num⟩, ?_, ?_⟩
          · have : ∑ i : Fin 199, x1 i = (B.card : ℝ) := by
              simp [x1, B, Finset.sum_boole]
            rw [this, hBcard]; norm_num
          · have hfilt : (Finset.univ.filter (fun j : Fin 101 ↦ j.val ≠ 0)).card = 100 := by
              have heq : Finset.univ.filter (fun j : Fin 101 ↦ j.val ≠ 0) =
                  Finset.univ.erase (⟨0, by decide⟩ : Fin 101) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
                exact ⟨fun h h0 ↦ h (congrArg Fin.val h0), fun h h0 ↦ h (Fin.ext h0)⟩
              rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                Fintype.card_fin]
            have : ∑ j : Fin 101, z1 j =
                ((Finset.univ.filter (fun j : Fin 101 ↦ j.val ≠ 0)).card : ℝ) := by
              rw [← Finset.sum_boole]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hj : j.val = 0
              · simp only [z1, hj, ↓reduceIte, ne_eq, not_true_eq_false]
              · simp only [z1, hj, ↓reduceIte, ne_eq, not_false_eq_true]
            rw [this, hfilt]; norm_num
        have hlhs1 : oracleLHS S w x1 z1 ≤ ∑ i : Fin 199, w i := by
          have hunion_top : (Finset.univ : Finset (Fin 199)) = A ∪ B := by
            ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, true_iff]; omega
          have hdisj_top : Disjoint A B := by
            rw [Finset.disjoint_left]; intro i hiA hiB
            simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB; omega
          have hsum_split : ∑ i : Fin 199, w i = ∑ i ∈ A, w i + ∑ i ∈ B, w i := by
            rw [hunion_top, Finset.sum_union hdisj_top]
          have hLHS_eq : oracleLHS S w x1 z1 = (100 / 99 : ℝ) * ∑ i ∈ B, w i := by
            rw [oracleLHS_eq_sum]
            simp only [oracleP_eq_div]
            rw [Finset.mul_sum]
            have hA0 : ∀ i ∈ A,
                w i / (freq S i : ℝ) *
                  (x1 i + ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z1 j) = 0 := by
              intro i hiA
              have hi : i.val < 99 := (Finset.mem_filter.mp hiA).2
              have hx0 : x1 i = 0 := by simp [x1]; omega
              have hz0 : ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z1 j = 0 := by
                refine Finset.sum_eq_zero fun j hj ↦ ?_
                have hmem := (Finset.mem_filter.mp hj).2
                by_cases hj0 : j.val = 0
                · simp only [z1, hj0, ↓reduceIte]
                · simp only [S, mwuCounterexampleFamily, hj0, ↓reduceIte, Finset.mem_filter,
                    Finset.mem_univ, true_and] at hmem
                  omega
              rw [hx0, hz0]; ring
            have hBval : ∀ i ∈ B,
                w i / (freq S i : ℝ) *
                  (x1 i + ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z1 j) =
                  (100 / 99 : ℝ) * w i := by
              intro i hiB
              have hi : 99 ≤ i.val := (Finset.mem_filter.mp hiB).2
              have hx1 : x1 i = 1 := by simp [x1, hi]
              have hz99 : ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z1 j = (freq S i : ℝ) := by
                have h1 : ∀ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z1 j = 1 := by
                  intro j hj
                  have hmem := (Finset.mem_filter.mp hj).2
                  have hj0 : j.val ≠ 0 := by
                    intro h0
                    simp only [S, mwuCounterexampleFamily, h0, ↓reduceIte, Finset.mem_filter,
                      Finset.mem_univ, true_and] at hmem
                    omega
                  simp only [z1, hj0, ↓reduceIte]
                rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
              rw [hx1, hz99, mwuCounterexample_freq_ge hi]
              push_cast; ring
            have hunion : (Finset.univ : Finset (Fin 199)) = A ∪ B := by
              ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                true_and, true_iff]; omega
            have hdisj : Disjoint A B := by
              rw [Finset.disjoint_left]; intro i hiA hiB
              simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB; omega
            rw [hunion, Finset.sum_union hdisj, Finset.sum_eq_zero hA0, zero_add]
            exact Finset.sum_congr rfl hBval
          rw [hLHS_eq, hsum_split]
          have hWA : 99 * (100 / 9088 : ℝ) < ∑ i ∈ A, w i := by
            have h1 : ∑ i ∈ A, w i = 99 * (2 : ℝ) ^ (-(eA : ℝ) / 4) := by
              have hcongr : ∑ i ∈ A, w i = ∑ _i ∈ A, (2 : ℝ) ^ (-(eA : ℝ) / 4) :=
                Finset.sum_congr rfl fun i hi ↦ hwA_eq i (Finset.mem_filter.mp hi).2
              rw [hcongr, Finset.sum_const, hAcard]; simp
            rw [h1]; linarith
          have hWB : ∑ i ∈ B, w i < 100 * (1072 / 1000 : ℝ) := by
            calc
              ∑ i ∈ B, w i < ∑ _i ∈ B, (1072 / 1000 : ℝ) :=
                Finset.sum_lt_sum_of_nonempty (by rw [← Finset.card_pos, hBcard]; omega)
                  fun i hi ↦ (hwB_range i (Finset.mem_filter.mp hi).2).2
              _ = 100 * (1072 / 1000 : ℝ) := by rw [Finset.sum_const, hBcard]; simp
          linarith
        have hsome := oracleEval_isSome_of_exists_lhs_le (N := 199) S (by decide) (by decide)
          (fun i ↦ (hw_pos i).le) hP1 hlhs1
        rcases Option.isSome_iff_exists.mp hsome with ⟨⟨X, Z⟩, hor⟩
        -- Show X = B and Z = Finset.univ.erase 0
        have hp_lt : ∀ iB ∈ B, ∀ iA ∈ A,
            pHatNat S w (truncBits 199) iB < pHatNat S w (truncBits 199) iA := by
          intro iB hiB iA hiA
          have hBval : oracleP S w iB < (1072 / 99000 : ℝ) := by
            rw [oracleP_eq_div]
            rw [mwuCounterexample_freq_ge (Finset.mem_filter.mp hiB).2]
            have := (hwB_range iB (Finset.mem_filter.mp hiB).2).2
            push_cast; linarith
          have hAval : (100 / 9088 : ℝ) < oracleP S w iA := by
            rw [oracleP_eq_div]
            rw [mwuCounterexample_freq_lt (Finset.mem_filter.mp hiA).2,
              hwA_eq iA (Finset.mem_filter.mp hiA).2]
            push_cast; linarith
          have hgap : oracleP S w iB + 1 / (2 : ℝ) ^ (truncBits 199) < oracleP S w iA := by
            have : 1 / (2 : ℝ) ^ (truncBits 199) < 1 / (10 ^ 20 : ℝ) :=
              one_div_lt_one_div_of_lt (by norm_num) h2b_gt
            linarith
          have hmul :
              oracleP S w iB * (2 : ℝ) ^ (truncBits 199) + 1 <
                oracleP S w iA * (2 : ℝ) ^ (truncBits 199) := by
            have h2p : (0 : ℝ) < (2 : ℝ) ^ (truncBits 199) := by positivity
            have := mul_lt_mul_of_pos_right hgap h2p
            have h1 : (oracleP S w iB + 1 / (2 : ℝ) ^ truncBits 199) * (2 : ℝ) ^ truncBits 199 =
                oracleP S w iB * (2 : ℝ) ^ truncBits 199 + 1 := by
              field_simp [h2p.ne']
            linarith
          have hflB : (pHatNat S w (truncBits 199) iB : ℝ) ≤
              oracleP S w iB * (2 : ℝ) ^ (truncBits 199) :=
            Nat.floor_le
              (mul_nonneg (div_nonneg (hw_pos iB).le (Nat.cast_nonneg _)) (by positivity))
          have hflA : oracleP S w iA * (2 : ℝ) ^ (truncBits 199) - 1 <
              (pHatNat S w (truncBits 199) iA : ℝ) := by
            rw [pHatNat_eq_truncNat, truncNat_eq_natFloor]
            have := Nat.lt_floor_add_one (oracleP S w iA * (2 : ℝ) ^ (truncBits 199))
            linarith
          exact_mod_cast (show (pHatNat S w (truncBits 199) iB : ℝ) <
            (pHatNat S w (truncBits 199) iA : ℝ) by linarith)
        have hq_lt : ∀ j : Fin 101, j.val ≠ 0 →
            qHatNat S w (truncBits 199) j < qHatNat S w (truncBits 199) ⟨0, by decide⟩ := by
          intro j hj0
          have hqB : (qHatNat S w (truncBits 199) j : ℝ) ≤
              (1072 / 1000 : ℝ) * (2 : ℝ) ^ (truncBits 199) := by
            rw [qHatNat_eq_sum]
            rw [Nat.cast_sum]
            calc
              ∑ i ∈ S j, (pHatNat S w (truncBits 199) i : ℝ)
                  ≤ ∑ _i ∈ S j, (1072 / 99000 : ℝ) * (2 : ℝ) ^ (truncBits 199) := by
                    refine Finset.sum_le_sum fun i hi ↦ ?_
                    have hiB : 99 ≤ i.val := by
                      simp only [S, mwuCounterexampleFamily, hj0, ↓reduceIte, Finset.mem_filter,
                        Finset.mem_univ, true_and] at hi
                      exact hi.1
                    rw [pHatNat_eq_truncNat, truncNat_eq_natFloor]
                    have hfl :
                        (⌊oracleP S w i * (2 : ℝ) ^ truncBits 199⌋₊ : ℝ) ≤
                          oracleP S w i * (2 : ℝ) ^ truncBits 199 :=
                      Nat.floor_le
                        (mul_nonneg (div_nonneg (hw_pos i).le (Nat.cast_nonneg _))
                          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ truncBits 199))
                    have hp : oracleP S w i ≤ (1072 / 99000 : ℝ) := by
                      rw [oracleP_eq_div]
                      rw [mwuCounterexample_freq_ge hiB]
                      have := (hwB_range i hiB).2
                      push_cast; linarith
                    exact hfl.trans (mul_le_mul_of_nonneg_right hp (by positivity))
              _ = ((S j).card : ℝ) * ((1072 / 99000 : ℝ) * (2 : ℝ) ^ (truncBits 199)) := by simp
              _ = (1072 / 1000 : ℝ) * (2 : ℝ) ^ (truncBits 199) := by
                    rw [mwuCounterexample_card j]; norm_num; ring
          have hqA : (99 * (100 / 9088 : ℝ)) * (2 : ℝ) ^ (truncBits 199) - 99 <
              (qHatNat S w (truncBits 199) ⟨0, by decide⟩ : ℝ) := by
            rw [qHatNat_eq_sum]
            rw [Nat.cast_sum]
            have hS0 : S ⟨0, by decide⟩ = A := by
              simp [S, mwuCounterexampleFamily, A]
            rw [hS0]
            calc
              (99 * (100 / 9088 : ℝ)) * (2 : ℝ) ^ (truncBits 199) - 99
                  = ∑ _i ∈ A, ((100 / 9088 : ℝ) * (2 : ℝ) ^ (truncBits 199) - 1) := by
                    rw [Finset.sum_const, hAcard]; simp; ring
              _ < ∑ i ∈ A, (pHatNat S w (truncBits 199) i : ℝ) := by
                    refine Finset.sum_lt_sum_of_nonempty (by rw [← Finset.card_pos, hAcard]; omega)
                      fun i hi ↦ ?_
                    have hAval : (100 / 9088 : ℝ) < oracleP S w i := by
                      rw [oracleP_eq_div]
                      rw [mwuCounterexample_freq_lt (Finset.mem_filter.mp hi).2,
                        hwA_eq i (Finset.mem_filter.mp hi).2]
                      push_cast; linarith
                    rw [pHatNat_eq_truncNat, truncNat_eq_natFloor]
                    have hfl := Nat.lt_floor_add_one (oracleP S w i * (2 : ℝ) ^ truncBits 199)
                    have hmul := mul_lt_mul_of_pos_right hAval
                      (by positivity : (0 : ℝ) < (2 : ℝ) ^ truncBits 199)
                    linarith
          exact_mod_cast (show (qHatNat S w (truncBits 199) j : ℝ) <
            (qHatNat S w (truncBits 199) ⟨0, by decide⟩ : ℝ) by linarith)
        have hX_def : X = bottomKIndices (pHatNat S w (truncBits 199)) 100 := by
          rw [oracleEval_eq_ite] at hor
          dsimp only at hor
          split_ifs at hor
          exact (Prod.mk.inj (Option.some.inj hor)).1.symm
        have hZ_def : Z = bottomKIndices (qHatNat S w (truncBits 199)) 100 := by
          rw [oracleEval_eq_ite] at hor
          dsimp only at hor
          split_ifs at hor
          exact (Prod.mk.inj (Option.some.inj hor)).2.symm
        have hX_eq : X = B := by
          have hsub : B ⊆ X := by
            intro iB hiB
            by_contra hnot
            have hcardX : X.card = 100 := by rw [hX_def, card_bottomKIndices]; decide
            have hnot_sub : ¬ X ⊆ B := by
              intro hXB
              have hEq := Finset.eq_of_subset_of_card_le hXB (by omega)
              exact hnot (hEq ▸ hiB)
            obtain ⟨iA, hiAX, hiAnB⟩ := Finset.not_subset.mp hnot_sub
            have hiAA : iA ∈ A := by
              simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hiAnB ⊢; omega
            have hle := bottomKIndices_le_outside (pHatNat S w (truncBits 199)) 100
              (hX_def ▸ hiAX) (hX_def ▸ hnot)
            exact absurd hle (not_le.mpr (hp_lt iB hiB iA hiAA))
          exact (Finset.eq_of_subset_of_card_le hsub (by
            rw [hBcard, hX_def, card_bottomKIndices]; decide)).symm
        have hZ_eq : Z = Finset.univ.erase ⟨0, by decide⟩ := by
          let Z₀ : Finset (Fin 101) := Finset.univ.erase ⟨0, by decide⟩
          have hZ₀card : Z₀.card = 100 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          have hsub : Z₀ ⊆ Z := by
            intro j hj
            by_contra hnot
            have hcardZ : Z.card = 100 := by rw [hZ_def, card_bottomKIndices]; decide
            have hnot_sub : ¬ Z ⊆ Z₀ := by
              intro hZZ₀
              have hEq := Finset.eq_of_subset_of_card_le hZZ₀ (by omega)
              exact hnot (hEq ▸ hj)
            obtain ⟨j₀, hj₀Z, hj₀n⟩ := Finset.not_subset.mp hnot_sub
            have hj₀_eq : j₀ = ⟨0, by decide⟩ := by
              simp only [Z₀, Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hj₀n
              exact hj₀n
            have hj_ne : j.val ≠ 0 := by
              intro h0
              have := Finset.mem_erase.mp hj
              exact this.1 (Fin.ext h0)
            have hle := bottomKIndices_le_outside (qHatNat S w (truncBits 199)) 100
              (hZ_def ▸ hj₀Z) (hZ_def ▸ hnot)
            rw [hj₀_eq] at hle
            exact absurd hle (not_le.mpr (hq_lt j hj_ne))
          exact (Finset.eq_of_subset_of_card_le hsub (by
            rw [hZ₀card, hZ_def, card_bottomKIndices]; decide)).symm
        -- Compute next state under X = B, Z = univ \ {0}
        have hst1 : mwuIter S 1 100 199 ε (t + 1) =
            { alive := true
              eCum := fun i ↦ if i.val < 99 then st.eCum i + 1 else st.eCum i - 1
              xSum := fun i ↦ st.xSum i + if i ∈ X then 1 else 0
              zSum := fun j ↦ st.zSum j + if j ∈ Z then 1 else 0 } := by
          rw [mwuIter_succ, mwuStep_of_some S 1 100 199 ε st halive hor]
          congr 1
          funext i
          by_cases hi : i.val < 99
          · have hiX : i ∉ X := by rw [hX_eq]; simp [B]; omega
            have hW0 : (Z.filter (fun j ↦ i ∈ S j)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro j hj hmem
              rw [hZ_eq] at hj
              have hj0 : j.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
              simp only [S, mwuCounterexampleFamily, hj0, ↓reduceIte, Finset.mem_filter,
                Finset.mem_univ, true_and] at hmem
              omega
            rw [mwuCounterexample_freq_lt hi, hW0]; simp only [hi, hiX, ↓reduceIte]
            omega
          · have hiX : i ∈ X := by rw [hX_eq]; simp [B]; omega
            have hW99 : (Z.filter (fun j ↦ i ∈ S j)).card = 99 := by
              have hfeq : Z.filter (fun j ↦ i ∈ S j) = Finset.univ.filter (fun j ↦ i ∈ S j) := by
                ext j
                rw [hZ_eq]
                simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
                constructor
                · exact fun h ↦ h.2
                · intro hmem
                  refine ⟨?_, hmem⟩
                  intro h0
                  subst h0
                  simp only [S, mwuCounterexampleFamily, ↓reduceIte, Finset.mem_filter,
                    Finset.mem_univ, true_and] at hmem
                  omega
              rw [hfeq]
              have := mwuCounterexample_freq_ge (show 99 ≤ i.val by omega)
              exact this
            rw [mwuCounterexample_freq_ge (show 99 ≤ i.val by omega), hW99]
            simp only [hi, hiX, ↓reduceIte]
            omega
        dsimp only [Inv]
        rw [hst1]
        refine ⟨rfl, eA + 1, by omega, by omega, ?_, ?_, ?_, ?_⟩
        · intro i hi
          simp only [hi, ↓reduceIte]
          have := hAeq i hi
          change st.eCum i = eA at this
          omega
        · intro i j hi hj
          have hi' : ¬ i.val < 99 := by omega
          have hj' : ¬ j.val < 99 := by omega
          simp only [hi', hj', ↓reduceIte]
          have := hBsp i j hi hj
          change st.eCum i - st.eCum j ≤ 2 at this
          omega
        · have hsumB :
              ∑ i ∈ B, (if i.val < 99 then st.eCum i + 1 else st.eCum i - 1) =
                (∑ i ∈ B, st.eCum i) - 100 := by
            have hcongr : ∀ i ∈ B,
                (if i.val < 99 then st.eCum i + 1 else st.eCum i - 1) = st.eCum i - 1 := by
              intro i hi
              have := (Finset.mem_filter.mp hi).2
              simp [show ¬ i.val < 99 by omega]
            rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_const, hBcard]
            simp
          rw [hsumB]; push_cast; linarith
        · have hsumB :
              ∑ i ∈ B, (if i.val < 99 then st.eCum i + 1 else st.eCum i - 1) =
                (∑ i ∈ B, st.eCum i) - 100 := by
            have hcongr : ∀ i ∈ B,
                (if i.val < 99 then st.eCum i + 1 else st.eCum i - 1) = st.eCum i - 1 := by
              intro i hi
              have := (Finset.mem_filter.mp hi).2
              simp [show ¬ i.val < 99 by omega]
            rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_const, hBcard]
            simp
          rw [hsumB]; linarith
      · -- Branch 2: eA = 27
        have heA_eq : eA = 27 := by omega
        have hwA_hi : (2 : ℝ) ^ (-(eA : ℝ) / 4) < (100 / 10752 : ℝ) := by
          rw [heA_eq]
          have h : (2 : ℝ) ^ (-(27 / 4 : ℝ)) < (100 / 10752 : ℝ) := by
            rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              inv_lt_comm₀ (by positivity) (by norm_num)]
            simpa using hb27
          convert h using 2; push_cast; ring
        -- Candidate 2: x_A = 1, x_B = 1/100; z_0 = 1, z_{1..100} = 99/100
        let x2 : Fin 199 → ℝ := fun i ↦ if i.val < 99 then 1 else 1 / 100
        let z2 : Fin 101 → ℝ := fun j ↦ if j.val = 0 then 1 else 99 / 100
        have hP2 : ConvexRegionP 199 101 1 (100 : ℝ) x2 z2 := by
          refine ⟨⟨fun i ↦ by dsimp [x2]; split_ifs <;> norm_num,
            fun j ↦ by dsimp [z2]; split_ifs <;> norm_num⟩, ?_, ?_⟩
          · have hunion : (Finset.univ : Finset (Fin 199)) = A ∪ B := by
              ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                true_and, true_iff]; omega
            have hdisj : Disjoint A B := by
              rw [Finset.disjoint_left]; intro i hiA hiB
              simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB; omega
            rw [hunion, Finset.sum_union hdisj]
            have h1 : ∑ i ∈ A, x2 i = 99 := by
              have hc : ∀ i ∈ A, x2 i = 1 := fun i hi ↦ by simp [x2, (Finset.mem_filter.mp hi).2]
              rw [Finset.sum_congr rfl hc, Finset.sum_const, hAcard]; simp
            have h2 : ∑ i ∈ B, x2 i = 1 := by
              have hc : ∀ i ∈ B, x2 i = 1 / 100 := fun i hi ↦ by
                have := (Finset.mem_filter.mp hi).2; simp [x2, show ¬ i.val < 99 by omega]
              rw [Finset.sum_congr rfl hc, Finset.sum_const, hBcard]; norm_num
            linarith
          · have hsplit :
                ∑ j : Fin 101, z2 j =
                  z2 ⟨0, by decide⟩ + ∑ j ∈ Finset.univ.erase (⟨0, by decide⟩ : Fin 101), z2 j := by
              rw [Finset.add_sum_erase _ _ (Finset.mem_univ _)]
            rw [hsplit]
            have h0 : z2 ⟨0, by decide⟩ = 1 := by simp [z2]
            have hrest :
                ∑ j ∈ Finset.univ.erase (⟨0, by decide⟩ : Fin 101), z2 j = 99 := by
              have hc : ∀ j ∈ Finset.univ.erase (⟨0, by decide⟩ : Fin 101), z2 j = 99 / 100 := by
                intro j hj
                have hj0 : j.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
                simp only [z2, hj0, ↓reduceIte]
              have hcard : (Finset.univ.erase (⟨0, by decide⟩ : Fin 101)).card = 100 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                  Fintype.card_fin]
              rw [Finset.sum_congr rfl hc, Finset.sum_const, hcard]; norm_num
            rw [h0, hrest]; norm_num
        have hlhs2 : oracleLHS S w x2 z2 ≤ ∑ i : Fin 199, w i := by
          have hunion : (Finset.univ : Finset (Fin 199)) = A ∪ B := by
            ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, true_iff]; omega
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_left]; intro i hiA hiB
            simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB; omega
          have hLHS_eq :
              oracleLHS S w x2 z2 = 2 * (∑ i ∈ A, w i) + (9802 / 9900 : ℝ) * (∑ i ∈ B, w i) := by
            rw [oracleLHS_eq_sum]
            simp only [oracleP_eq_div]
            rw [hunion, Finset.sum_union hdisj, Finset.mul_sum, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun i hiA ↦ ?_
              have hi := (Finset.mem_filter.mp hiA).2
              have hfilt : Finset.univ.filter (fun j : Fin 101 ↦ i ∈ S j) = {⟨0, by decide⟩} := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                constructor
                · intro h
                  by_cases hj : j.val = 0
                  · exact Fin.ext hj
                  · simp only [S, mwuCounterexampleFamily, hj, ↓reduceIte, Finset.mem_filter,
                      Finset.mem_univ, true_and] at h; omega
                · intro h; subst h; simp [S, mwuCounterexampleFamily, hi]
              rw [hfilt, Finset.sum_singleton, mwuCounterexample_freq_lt hi]
              simp only [x2, z2, hi, ↓reduceIte]; push_cast; ring
            · refine Finset.sum_congr rfl fun i hiB ↦ ?_
              have hi := (Finset.mem_filter.mp hiB).2
              have hzsum : ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z2 j =
                99 * (99 / 100 : ℝ) := by
                have hc : ∀ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), z2 j = 99 / 100 := by
                  intro j hj
                  have hmem := (Finset.mem_filter.mp hj).2
                  have hj0 : j.val ≠ 0 := by
                    intro h0
                    simp only [S, mwuCounterexampleFamily, h0, ↓reduceIte, Finset.mem_filter,
                      Finset.mem_univ, true_and] at hmem; omega
                  simp only [z2, hj0, ↓reduceIte]
                rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
                have hf : (Finset.univ.filter (fun j ↦ i ∈ S j)).card = 99 := by
                  exact mwuCounterexample_freq_ge hi
                rw [hf]; norm_num
              rw [hzsum, mwuCounterexample_freq_ge hi]
              simp only [x2, show ¬ i.val < 99 by omega, ↓reduceIte]; push_cast; ring
          rw [hLHS_eq, hunion, Finset.sum_union hdisj]
          have hWA : ∑ i ∈ A, w i < 99 * (100 / 10752 : ℝ) := by
            have h1 : ∑ i ∈ A, w i = 99 * (2 : ℝ) ^ (-(eA : ℝ) / 4) := by
              have hcongr : ∑ i ∈ A, w i = ∑ _i ∈ A, (2 : ℝ) ^ (-(eA : ℝ) / 4) :=
                Finset.sum_congr rfl fun i hi ↦ hwA_eq i (Finset.mem_filter.mp hi).2
              rw [hcongr, Finset.sum_const, hAcard]; simp
            rw [h1]; linarith
          have hWB : 100 * (998 / 1000 : ℝ) < ∑ i ∈ B, w i := by
            calc
              100 * (998 / 1000 : ℝ) = ∑ _i ∈ B, (998 / 1000 : ℝ) := by
                rw [Finset.sum_const, hBcard]; simp
              _ < ∑ i ∈ B, w i :=
                Finset.sum_lt_sum_of_nonempty (by rw [← Finset.card_pos, hBcard]; omega)
                  fun i hi ↦ (hwB_range i (Finset.mem_filter.mp hi).2).1
          linarith
        have hsome := oracleEval_isSome_of_exists_lhs_le (N := 199) S (by decide) (by decide)
          (fun i ↦ (hw_pos i).le) hP2 hlhs2
        rcases Option.isSome_iff_exists.mp hsome with ⟨⟨X, Z⟩, hor⟩
        -- Show pHatNat A < pHatNat B and qHatNat 0 < qHatNat j (j ≠ 0)
        have hp_lt : ∀ iA ∈ A, ∀ iB ∈ B,
            pHatNat S w (truncBits 199) iA < pHatNat S w (truncBits 199) iB := by
          intro iA hiA iB hiB
          have hAval : oracleP S w iA < (100 / 10752 : ℝ) := by
            rw [oracleP_eq_div]
            rw [mwuCounterexample_freq_lt (Finset.mem_filter.mp hiA).2,
              hwA_eq iA (Finset.mem_filter.mp hiA).2]
            push_cast; linarith
          have hBval : (998 / 99000 : ℝ) < oracleP S w iB := by
            rw [oracleP_eq_div]
            rw [mwuCounterexample_freq_ge (Finset.mem_filter.mp hiB).2]
            have := (hwB_range iB (Finset.mem_filter.mp hiB).2).1
            push_cast; linarith
          have hgap : oracleP S w iA + 1 / (2 : ℝ) ^ (truncBits 199) < oracleP S w iB := by
            have : 1 / (2 : ℝ) ^ (truncBits 199) < 1 / (10 ^ 20 : ℝ) :=
              one_div_lt_one_div_of_lt (by norm_num) h2b_gt
            linarith
          have h2p : (0 : ℝ) < (2 : ℝ) ^ (truncBits 199) := by positivity
          have hmul :
              oracleP S w iA * (2 : ℝ) ^ (truncBits 199) + 1 <
                oracleP S w iB * (2 : ℝ) ^ (truncBits 199) := by
            have := mul_lt_mul_of_pos_right hgap h2p
            have h1 : (oracleP S w iA + 1 / (2 : ℝ) ^ truncBits 199) * (2 : ℝ) ^ truncBits 199 =
                oracleP S w iA * (2 : ℝ) ^ truncBits 199 + 1 := by field_simp [h2p.ne']
            linarith
          have hflA :
              (⌊oracleP S w iA * (2 : ℝ) ^ truncBits 199⌋₊ : ℝ) ≤
                oracleP S w iA * (2 : ℝ) ^ truncBits 199 :=
            Nat.floor_le (mul_nonneg (div_nonneg (hw_pos iA).le (Nat.cast_nonneg _)) h2p.le)
          have hflB := Nat.lt_floor_add_one (oracleP S w iB * (2 : ℝ) ^ truncBits 199)
          rw [pHatNat_eq_truncNat, pHatNat_eq_truncNat, truncNat_eq_natFloor, truncNat_eq_natFloor]
          exact_mod_cast (show (⌊oracleP S w iA * (2 : ℝ) ^ truncBits 199⌋₊ : ℝ) <
            (⌊oracleP S w iB * (2 : ℝ) ^ truncBits 199⌋₊ : ℝ) by linarith)
        have hq_lt : ∀ j : Fin 101, j.val ≠ 0 →
            qHatNat S w (truncBits 199) ⟨0, by decide⟩ < qHatNat S w (truncBits 199) j := by
          intro j hj0
          have h2p : (0 : ℝ) < (2 : ℝ) ^ (truncBits 199) := by positivity
          have hqA : (qHatNat S w (truncBits 199) ⟨0, by decide⟩ : ℝ) ≤
              (99 * (100 / 10752 : ℝ)) * (2 : ℝ) ^ (truncBits 199) := by
            rw [qHatNat_eq_sum]
            rw [Nat.cast_sum]
            have hS0 : S ⟨0, by decide⟩ = A := by simp [S, mwuCounterexampleFamily, A]
            rw [hS0]
            calc
              ∑ i ∈ A, (pHatNat S w (truncBits 199) i : ℝ)
                  ≤ ∑ _i ∈ A, (100 / 10752 : ℝ) * (2 : ℝ) ^ (truncBits 199) := by
                    refine Finset.sum_le_sum fun i hi ↦ ?_
                    have hAval : oracleP S w i ≤ (100 / 10752 : ℝ) := by
                      rw [oracleP_eq_div]
                      rw [mwuCounterexample_freq_lt (Finset.mem_filter.mp hi).2,
                        hwA_eq i (Finset.mem_filter.mp hi).2]
                      push_cast; linarith
                    exact (Nat.floor_le
                      (mul_nonneg (div_nonneg (hw_pos i).le (Nat.cast_nonneg _)) h2p.le)).trans
                      (mul_le_mul_of_nonneg_right hAval h2p.le)
              _ = (99 * (100 / 10752 : ℝ)) * (2 : ℝ) ^ (truncBits 199) := by
                    rw [Finset.sum_const, hAcard]; simp; ring
          have hqB : (998 / 1000 : ℝ) * (2 : ℝ) ^ (truncBits 199) - 99 <
              (qHatNat S w (truncBits 199) j : ℝ) := by
            rw [qHatNat_eq_sum]
            rw [Nat.cast_sum]
            calc
              (998 / 1000 : ℝ) * (2 : ℝ) ^ (truncBits 199) - 99
                  = ∑ _i ∈ S j, ((998 / 99000 : ℝ) * (2 : ℝ) ^ (truncBits 199) - 1) := by
                    rw [Finset.sum_const, mwuCounterexample_card j]; norm_num; ring
              _ < ∑ i ∈ S j, (pHatNat S w (truncBits 199) i : ℝ) := by
                    refine Finset.sum_lt_sum_of_nonempty
                      (by rw [← Finset.card_pos, mwuCounterexample_card j]; omega) fun i hi ↦ ?_
                    have hiB : 99 ≤ i.val := by
                      simp only [S, mwuCounterexampleFamily, hj0, ↓reduceIte, Finset.mem_filter,
                        Finset.mem_univ, true_and] at hi
                      exact hi.1
                    have hBval : (998 / 99000 : ℝ) < oracleP S w i := by
                      rw [oracleP_eq_div]
                      rw [mwuCounterexample_freq_ge hiB]
                      have := (hwB_range i hiB).1
                      push_cast; linarith
                    rw [pHatNat_eq_truncNat, truncNat_eq_natFloor]
                    have hfl := Nat.lt_floor_add_one (oracleP S w i * (2 : ℝ) ^ truncBits 199)
                    have hmul := mul_lt_mul_of_pos_right hBval h2p
                    linarith
          exact_mod_cast (show (qHatNat S w (truncBits 199) ⟨0, by decide⟩ : ℝ) <
            (qHatNat S w (truncBits 199) j : ℝ) by linarith)
        -- Strict order inversion on B: eCum i1 < eCum i2 => pHatNat i2 < pHatNat i1
        have hp_anti_B : ∀ i1 ∈ B, ∀ i2 ∈ B,
            st.eCum i1 < st.eCum i2 →
              pHatNat S w (truncBits 199) i2 < pHatNat S w (truncBits 199) i1 := by
          intro i1 hi1 i2 hi2 hlt
          have h1 := (Finset.mem_filter.mp hi1).2
          have h2 := (Finset.mem_filter.mp hi2).2
          have hdiff : (1 / 396 : ℝ) ≤ -(st.eCum i1 : ℝ) / 396 - (-(st.eCum i2 : ℝ) / 396) := by
            have : (st.eCum i1 : ℝ) + 1 ≤ (st.eCum i2 : ℝ) := by exact_mod_cast hlt
            linarith
          have hratio : (1001 / 1000 : ℝ) * w i2 < w i1 := by
            rw [hwB_eq i1 h1, hwB_eq i2 h2]
            have hdiv : (2 : ℝ) ^ (1 / 396 : ℝ) ≤
                (2 : ℝ) ^ (-(st.eCum i1 : ℝ) / 396) / (2 : ℝ) ^ (-(st.eCum i2 : ℝ) / 396) := by
              rw [← Real.rpow_sub (by norm_num)]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiff
            have hlt' := lt_of_lt_of_le hbp1 hdiv
            exact (lt_div_iff₀ (by positivity)).mp hlt'
          have hgap : oracleP S w i2 + 1 / (2 : ℝ) ^ (truncBits 199) < oracleP S w i1 := by
            rw [oracleP_eq_div, oracleP_eq_div]
            rw [mwuCounterexample_freq_ge h1, mwuCounterexample_freq_ge h2]
            have hw2 := (hwB_range i2 h2).1
            have : 1 / (2 : ℝ) ^ (truncBits 199) < 1 / (10 ^ 20 : ℝ) :=
              one_div_lt_one_div_of_lt (by norm_num) h2b_gt
            push_cast; linarith
          have h2p : (0 : ℝ) < (2 : ℝ) ^ (truncBits 199) := by positivity
          have hmul :
              oracleP S w i2 * (2 : ℝ) ^ (truncBits 199) + 1 <
                oracleP S w i1 * (2 : ℝ) ^ (truncBits 199) := by
            have := mul_lt_mul_of_pos_right hgap h2p
            have hrew : (oracleP S w i2 + 1 / (2 : ℝ) ^ truncBits 199) * (2 : ℝ) ^ truncBits 199 =
                oracleP S w i2 * (2 : ℝ) ^ truncBits 199 + 1 := by field_simp [h2p.ne']
            linarith
          have hfl2 : (pHatNat S w (truncBits 199) i2 : ℝ) ≤
              oracleP S w i2 * (2 : ℝ) ^ truncBits 199 :=
            Nat.floor_le (mul_nonneg (div_nonneg (hw_pos i2).le (Nat.cast_nonneg _)) h2p.le)
          have hfl1 : oracleP S w i1 * (2 : ℝ) ^ truncBits 199 - 1 <
              (pHatNat S w (truncBits 199) i1 : ℝ) := by
            rw [pHatNat_eq_truncNat, truncNat_eq_natFloor]
            have := Nat.lt_floor_add_one (oracleP S w i1 * (2 : ℝ) ^ truncBits 199)
            linarith
          exact_mod_cast (show (pHatNat S w (truncBits 199) i2 : ℝ) <
            (pHatNat S w (truncBits 199) i1 : ℝ) by linarith)
        have hX_def : X = bottomKIndices (pHatNat S w (truncBits 199)) 100 := by
          rw [oracleEval_eq_ite] at hor
          dsimp only at hor
          split_ifs at hor
          exact (Prod.mk.inj (Option.some.inj hor)).1.symm
        have hZ_def : Z = bottomKIndices (qHatNat S w (truncBits 199)) 100 := by
          rw [oracleEval_eq_ite] at hor
          dsimp only at hor
          split_ifs at hor
          exact (Prod.mk.inj (Option.some.inj hor)).2.symm
        have hA_sub_X : A ⊆ X := by
          intro iA hiA
          by_contra hnot
          have hcardX : X.card = 100 := by rw [hX_def, card_bottomKIndices]; decide
          have hnot_sub : ¬ X ⊆ A := by
            intro hXA
            have := Finset.card_le_card hXA
            omega
          obtain ⟨iB, hiBX, hiBnA⟩ := Finset.not_subset.mp hnot_sub
          have hiBB : iB ∈ B := by
            simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hiBnA ⊢; omega
          have hle := bottomKIndices_le_outside (pHatNat S w (truncBits 199)) 100
            (hX_def ▸ hiBX) (hX_def ▸ hnot)
          exact absurd hle (not_le.mpr (hp_lt iA hiA iB hiBB))
        have h0_mem_Z : (⟨0, by decide⟩ : Fin 101) ∈ Z := by
          by_contra hnot
          have hcardZ : Z.card = 100 := by rw [hZ_def, card_bottomKIndices]; decide
          have hne : Z.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨j, hjZ⟩ := hne
          have hj0 : j.val ≠ 0 :=
            fun h0 ↦ hnot (Fin.ext (show j.val = (⟨0, by decide⟩ : Fin 101).val from h0) ▸ hjZ)
          have hle := bottomKIndices_le_outside (qHatNat S w (truncBits 199)) 100
            (hZ_def ▸ hjZ) (hZ_def ▸ hnot)
          exact absurd hle (not_le.mpr (hq_lt j hj0))
        -- Unique iStar ∈ X ∩ B and unique jStar ∉ Z
        have hXB_card : (X ∩ B).card = 1 := by
          have hXsplit : X = A ∪ (X ∩ B) := by
            ext i
            simp only [Finset.mem_union, Finset.mem_inter]
            constructor
            · intro hiX
              by_cases hiA : i ∈ A
              · exact Or.inl hiA
              · right; refine ⟨hiX, ?_⟩
                simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hiA ⊢; omega
            · rintro (hiA | ⟨hiX, _⟩)
              · exact hA_sub_X hiA
              · exact hiX
          have hdisj : Disjoint A (X ∩ B) := by
            rw [Finset.disjoint_left]; intro i hiA hiXB
            have hiB := (Finset.mem_inter.mp hiXB).2
            simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB; omega
          have hcardX : X.card = 100 := by rw [hX_def, card_bottomKIndices]; decide
          rw [hXsplit, Finset.card_union_of_disjoint hdisj, hAcard] at hcardX
          omega
        obtain ⟨iStar, hiStar_eq⟩ := Finset.card_eq_one.mp hXB_card
        have hiStar_mem : iStar ∈ X ∧ iStar ∈ B := by
          have : iStar ∈ X ∩ B := by rw [hiStar_eq]; exact Finset.mem_singleton_self iStar
          exact Finset.mem_inter.mp this
        have hZcomp_card : (Finset.univ \ Z).card = 1 := by
          have hcardZ : Z.card = 100 := by rw [hZ_def, card_bottomKIndices]; decide
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ Z), Finset.card_univ,
            Fintype.card_fin]
          omega
        obtain ⟨jStar, hjStar_eq⟩ := Finset.card_eq_one.mp hZcomp_card
        have hjStar_not : jStar ∉ Z := by
          have : jStar ∈ Finset.univ \ Z := by rw [hjStar_eq]; exact Finset.mem_singleton_self jStar
          exact (Finset.mem_sdiff.mp this).2
        have hjStar_ne0 : jStar.val ≠ 0 :=
          fun h0 ↦ hjStar_not (Fin.ext (show (⟨0, by decide⟩ : Fin 101).val =
            jStar.val from h0.symm) ▸ h0_mem_Z)
        let kStar : Fin 199 := ⟨98 + jStar.val, by omega⟩
        have hkStar_B : kStar ∈ B := by simp [B, kStar]; omega
        -- Both iStar and kStar maximize st.eCum over B
        have hiStar_max : ∀ i ∈ B, st.eCum i ≤ st.eCum iStar := by
          intro i hiB
          by_cases hii : i = iStar
          · subst hii; exact le_rfl
          · have hi_notX : i ∉ X := by
              intro hiX
              have : i ∈ X ∩ B := Finset.mem_inter.mpr ⟨hiX, hiB⟩
              rw [hiStar_eq, Finset.mem_singleton] at this
              exact hii this
            have hple := bottomKIndices_le_outside (pHatNat S w (truncBits 199)) 100
              (hX_def ▸ hiStar_mem.1) (hX_def ▸ hi_notX)
            by_contra hlt
            push Not at hlt
            exact absurd hple (not_le.mpr (hp_anti_B iStar hiStar_mem.2 i hiB hlt))
        have hkStar_max : ∀ i ∈ B, st.eCum i ≤ st.eCum kStar := by
          intro i hiB
          by_cases hik : i = kStar
          · subst hik; exact le_rfl
          · let j : Fin 101 := ⟨i.val - 98, by have := (Finset.mem_filter.mp hiB).2; omega⟩
            have hj_ne : j ≠ jStar := by
              intro hEq
              apply hik
              apply Fin.ext
              have := congrArg Fin.val hEq
              have hi99 := (Finset.mem_filter.mp hiB).2
              simp [j, kStar] at this ⊢; omega
            have hj_memZ : j ∈ Z := by
              by_contra hnot
              have : j ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
              rw [hjStar_eq, Finset.mem_singleton] at this
              exact hj_ne this
            have hqle := bottomKIndices_le_outside (qHatNat S w (truncBits 199)) 100
              (hZ_def ▸ hj_memZ) (hZ_def ▸ hjStar_not)
            have hSj : S j = B.erase i := by
              ext x
              have hj0 : j.val ≠ 0 := by
                have := (Finset.mem_filter.mp hiB).2; simp [j]; omega
              simp only [S, mwuCounterexampleFamily, hj0, ↓reduceIte, B, Finset.mem_filter,
                Finset.mem_univ, true_and, Finset.mem_erase]
              have hi99 := (Finset.mem_filter.mp hiB).2
              constructor
              · rintro ⟨hx, hne⟩; exact ⟨fun hx' ↦ hne (by simp [j] at *; omega), hx⟩
              · rintro ⟨hne, hx⟩; exact ⟨hx, fun hx' ↦ hne (Fin.ext (by simp [j] at *; omega))⟩
            have hSjStar : S jStar = B.erase kStar := by
              ext x
              simp only [S, mwuCounterexampleFamily, hjStar_ne0, ↓reduceIte, B, Finset.mem_filter,
                Finset.mem_univ, true_and, Finset.mem_erase, kStar]
              constructor
              · rintro ⟨hx, hne⟩; exact ⟨fun h ↦ hne (congrArg Fin.val h), hx⟩
              · rintro ⟨hne, hx⟩; exact ⟨hx, fun h ↦ hne (Fin.ext h)⟩
            have hq_sum_j :
                qHatNat S w (truncBits 199) j + pHatNat S w (truncBits 199) i =
                  ∑ x ∈ B, pHatNat S w (truncBits 199) x := by
              rw [qHatNat_eq_sum]; rw [hSj, Finset.sum_erase_add _ _ hiB]
            have hq_sum_jS :
                qHatNat S w (truncBits 199) jStar + pHatNat S w (truncBits 199) kStar =
                  ∑ x ∈ B, pHatNat S w (truncBits 199) x := by
              rw [qHatNat_eq_sum]; rw [hSjStar, Finset.sum_erase_add _ _ hkStar_B]
            have hple : pHatNat S w (truncBits 199) kStar ≤ pHatNat S w (truncBits 199) i := by
              omega
            by_contra hlt
            push Not at hlt
            exact absurd hple (not_le.mpr (hp_anti_B kStar hkStar_B i hiB hlt))
        -- Evaluate E_i on A and on B
        have hstep_eq : mwuIter S 1 100 199 ε (t + 1) =
            { alive := true
              eCum := fun i ↦
                st.eCum i + ((freq S i : ℤ) - (if i ∈ X then 1 else 0) -
                  ((Z.filter (fun j ↦ i ∈ S j)).card : ℤ))
              xSum := fun i ↦ st.xSum i + if i ∈ X then 1 else 0
              zSum := fun j ↦ st.zSum j + if j ∈ Z then 1 else 0 } := by
          rw [mwuIter_succ, mwuStep_of_some S 1 100 199 ε st halive hor]
        have hEA : ∀ i : Fin 199, i.val < 99 →
            (mwuIter S 1 100 199 ε (t + 1)).eCum i = 26 := by
          intro i hi
          rw [hstep_eq]
          dsimp only
          have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          have hiX : i ∈ X := hA_sub_X hiA
          have hW1 : (Z.filter (fun j ↦ i ∈ S j)).card = 1 := by
            have hfilt : Z.filter (fun j ↦ i ∈ S j) = {⟨0, by decide⟩} := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨_, hmem⟩
                by_cases hj : j.val = 0
                · exact Fin.ext hj
                · simp only [S, mwuCounterexampleFamily, hj, ↓reduceIte, Finset.mem_filter,
                    Finset.mem_univ, true_and] at hmem; omega
              · intro h; subst h; exact ⟨h0_mem_Z, by simp [S, mwuCounterexampleFamily, hi]⟩
            rw [hfilt, Finset.card_singleton]
          rw [hAeq i hi, heA_eq, mwuCounterexample_freq_lt hi, hW1]; simp only [hiX, ↓reduceIte]
          omega
        have hEB : ∀ i ∈ B,
            (mwuIter S 1 100 199 ε (t + 1)).eCum i =
              st.eCum i + 1 - (if i = iStar then 1 else 0) - (if i = kStar then 1 else 0) := by
          intro i hiB
          rw [hstep_eq]
          dsimp only
          have hi99 := (Finset.mem_filter.mp hiB).2
          have hiX_iff : (i ∈ X) ↔ i = iStar := by
            constructor
            · intro hiX
              have : i ∈ X ∩ B := Finset.mem_inter.mpr ⟨hiX, hiB⟩
              rw [hiStar_eq, Finset.mem_singleton] at this; exact this
            · intro h; subst h; exact hiStar_mem.1
          have hZ_eq_erase : Z = Finset.univ.erase jStar := by
            ext j
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            constructor
            · intro hj hEq; subst hEq; exact hjStar_not hj
            · intro hne
              by_contra hnot
              have : j ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
              rw [hjStar_eq, Finset.mem_singleton] at this
              exact hne this
          have hW_val : (Z.filter (fun j ↦ i ∈ S j)).card =
              if i = kStar then 99 else 98 := by
            have hSall : (Finset.univ.filter (fun j ↦ i ∈ S j)).card = 99 :=
              mwuCounterexample_freq_ge hi99
            rw [hZ_eq_erase]
            have hfilt : (Finset.univ.erase jStar).filter (fun j ↦ i ∈ S j) =
                (Finset.univ.filter (fun j ↦ i ∈ S j)).erase jStar := by
              ext j; simp [and_comm]
            rw [hfilt]
            by_cases hik : i = kStar
            · subst hik
              have hnot_mem : jStar ∉ Finset.univ.filter (fun j ↦ kStar ∈ S j) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, mwuCounterexampleFamily,
                  hjStar_ne0, ↓reduceIte, kStar]
                omega
              simp only [↓reduceIte, Finset.erase_eq_of_notMem hnot_mem, hSall]
            · have hmem : jStar ∈ Finset.univ.filter (fun j ↦ i ∈ S j) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, S,
                  mwuCounterexampleFamily, hjStar_ne0, ↓reduceIte]
                refine ⟨hi99, fun hEq ↦ hik (Fin.ext (by simp [kStar]; omega))⟩
              simp only [hik, ↓reduceIte, Finset.card_erase_of_mem hmem, hSall]
          rw [mwuCounterexample_freq_ge hi99, hW_val]
          by_cases hii : i = iStar
          · have hiX : i ∈ X := hiX_iff.mpr hii
            simp only [hiX, ↓reduceIte]
            split_ifs <;> omega
          · have hiX : i ∉ X := fun h ↦ hii (hiX_iff.mp h)
            simp only [hiX, ↓reduceIte]
            split_ifs <;> omega
        refine ⟨by rw [hstep_eq], 26, by omega, by omega, hEA, ?_, ?_, ?_⟩
        · intro i j hi hj
          have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          have hjB : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          rw [hEB i hiB, hEB j hjB]
          let M := st.eCum iStar
          have hkM : st.eCum kStar = M := le_antisymm (hiStar_max kStar hkStar_B)
            (hkStar_max iStar hiStar_mem.2)
          have hrange : ∀ x ∈ B,
              M - 1 ≤ st.eCum x + 1 - (if x = iStar then 1 else 0) - (if x = kStar then 1 else 0) ∧
              st.eCum x + 1 - (if x = iStar then 1 else 0) - (if x =
                kStar then 1 else 0) ≤ M + 1 := by
            intro x hxB
            have hx_lo : M - 2 ≤ st.eCum x := by
              have hsp : st.eCum iStar - st.eCum x ≤ 2 :=
                hBsp iStar x (Finset.mem_filter.mp hiStar_mem.2).2 (Finset.mem_filter.mp hxB).2
              omega
            have hx_hi : st.eCum x ≤ M := hiStar_max x hxB
            by_cases hxi : x = iStar
            · subst hxi; split_ifs <;> omega
            · by_cases hxk : x = kStar
              · subst hxk; simp only [hxi, ↓reduceIte]; omega
              · simp only [hxi, hxk, ↓reduceIte]; omega
          have hiR := hrange i hiB
          have hjR := hrange j hjB
          omega
        · have hsumB :
              ∑ i ∈ B, (mwuIter S 1 100 199 ε (t + 1)).eCum i = (∑ i ∈ B, st.eCum i) + 98 := by
            rw [Finset.sum_congr rfl hEB]
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, hBcard,
              nsmul_eq_mul, mul_one, Finset.sum_ite_eq' B iStar, Finset.sum_ite_eq' B kStar,
              hiStar_mem.2, hkStar_B, ↓reduceIte]
            omega
          rw [hsumB]; push_cast; linarith
        · have hsumB :
              ∑ i ∈ B, (mwuIter S 1 100 199 ε (t + 1)).eCum i = (∑ i ∈ B, st.eCum i) + 98 := by
            rw [Finset.sum_congr rfl hEB]
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, hBcard,
              nsmul_eq_mul, mul_one, Finset.sum_ite_eq' B iStar, Finset.sum_ite_eq' B kStar,
              hiStar_mem.2, hkStar_B, ↓reduceIte]
            omega
          rw [hsumB]; linarith
  have hT_alive : (mwuIter S 1 100 199 ε T).alive = true := (hInv T mwuT_199_le_480).1
  rw [mwuOutput_eq_ite]
  simp [hT_alive]

end Papers.arxiv_2411_11277

end
