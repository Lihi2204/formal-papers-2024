module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Peter Ivanov, Chin Ho Lee,
   Emanuele Viola, "Pseudorandomness, Symmetry, Smoothing: I", lipics-ccc-2024-18, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2024.18. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2024_18.Defs
public import Papers.lipics_ccc_2024_18.ShiftedSymmetricBase

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Shifted Symmetric Small-Bias Bound (Section 4.2, Theorem 34)

Formalizes Theorem 34 (`shifted_symmetric_smallBias_fools_symmetric_general`) and a concrete
non-vacuity witness (`exists_theorem34_nonvacuous_witness`) from Section 4.2 of Derksen, Ivanov,
Lee, and Viola (LIPIcs CCC 2024, `doi:10.4230/LIPIcs.CCC.2024.18`): for every $k \ge 1$, $n \ge 1$,
symmetric $\varepsilon$-biased distribution $D_{\mathrm{sym}}$, shift $z \in \{-1, 1\}^n$, and
symmetric bounded function $f : \{-1, 1\}^n \to [-1, 1]$,
$$|\mathbb{E}[f(z \cdot D_{\mathrm{sym}})] - \mathbb{E}[f(U)]| \le
C \left(\left(\frac{11 \max(|1^\top z|, \sqrt{kn})}{n}\right)^{k/2} +
\left(\left(\frac{e^3 n}{2k}\right)^k \varepsilon\right)^{1/2}\right)$$
for a universal constant $C > 0$ independent of $k$ and $n$. All results are proved from standard
Lean axioms with zero `sorry`.
-/

public section

namespace Papers.lipics_ccc_2024_18

open Cslib Cslib.BitString Finset PaperLib.BooleanFunction
open scoped BigOperators ENNReal

private lemma expect_eq_sum {n : ℕ} (D : PMF (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) :
    expect D f = ∑ x : Fin n → Bool, (D x).toReal * f x := rfl

private lemma prob_eq_expect {n : ℕ} (D : PMF (Fin n → Bool)) (P : (Fin n → Bool) → Prop)
    [DecidablePred P] : prob D P = expect D (fun x ↦ if P x then 1 else 0) := rfl

private lemma signSum_eq {n : ℕ} (x : Fin n → Bool) :
    signSum x = ∑ i : Fin n, signVal (x i) := rfl

private lemma hammingWeight_eq {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = (univ.filter fun i : Fin n ↦ x i = true).card := rfl

private lemma fEnds_eq (n k : ℕ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    fEnds n k f x = ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ k ∨ n - k ≤ S.card),
      fourierCoeff f S * chi ℝ S x := rfl

private lemma abs_expect_le_one {n : ℕ} (D : PMF (Fin n → Bool)) {f : (Fin n → Bool) → ℝ}
    (hf1 : ∀ x, |f x| ≤ 1) : |expect D f| ≤ 1 := by
  rw [expect_eq_sum]
  calc |∑ x : Fin n → Bool, (D x).toReal * f x|
      ≤ ∑ x : Fin n → Bool, (D x).toReal * |f x| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ ↦ by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
    _ ≤ ∑ x : Fin n → Bool, (D x).toReal * 1 :=
        sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hf1 x) ENNReal.toReal_nonneg
    _ = 1 := by simp [sum_pmf_toReal]

private lemma chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    chi ℝ S x * chi ℝ T x = chi ℝ (symmDiff S T) x := by
  have hS : S = (S \ T) ∪ (S ∩ T) := by ext i; simp
  have hT : T = (T \ S) ∪ (S ∩ T) := by ext i; simp; tauto
  have hSD : symmDiff S T = (S \ T) ∪ (T \ S) := Finset.symmDiff_def S T
  have hd1 : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
    (Finset.mem_sdiff.mp hi1).2 (Finset.mem_inter.mp hi2).2
  have hd2 : Disjoint (T \ S) (S ∩ T) := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
    (Finset.mem_sdiff.mp hi1).2 (Finset.mem_inter.mp hi2).1
  have hd3 : Disjoint (S \ T) (T \ S) := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
    (Finset.mem_sdiff.mp hi1).2 (Finset.mem_sdiff.mp hi2).1
  have h1 : chi ℝ S x = chi ℝ (S \ T) x * chi ℝ (S ∩ T) x := by
    rw [← chi_union hd1, ← hS]
  have h2 : chi ℝ T x = chi ℝ (T \ S) x * chi ℝ (S ∩ T) x := by
    rw [← chi_union hd2, ← hT]
  rw [h1, h2, hSD, chi_union hd3]
  calc (chi ℝ (S \ T) x * chi ℝ (S ∩ T) x) * (chi ℝ (T \ S) x * chi ℝ (S ∩ T) x)
      = chi ℝ (S \ T) x * chi ℝ (T \ S) x * (chi ℝ (S ∩ T) x * chi ℝ (S ∩ T) x) := by ring
    _ = chi ℝ (S \ T) x * chi ℝ (T \ S) x := by rw [chi_mul_self, mul_one]

private lemma sum_choose_le_two_mul_choose {n k : ℕ} (h3k : 3 * k ≤ n) :
    ∑ j ∈ range (k + 1), n.choose j ≤ 2 * n.choose k := by
  have haux : ∀ m ≤ k, ∑ j ∈ range (m + 1), n.choose j ≤ 2 * n.choose m := fun m ↦ by
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hmk
      rw [Finset.sum_range_succ]
      have hprev := ih (by omega)
      have hstep : 2 * n.choose m ≤ n.choose (m + 1) := by
        have hch := Nat.choose_succ_right_eq n m
        have h1 : 2 * (m + 1) ≤ n - m := by omega
        have h2 : 2 * n.choose m * (m + 1) ≤ n.choose m * (n - m) := by
          calc 2 * n.choose m * (m + 1) = n.choose m * (2 * (m + 1)) := by ring
            _ ≤ n.choose m * (n - m) := Nat.mul_le_mul_left _ h1
        rw [← hch] at h2
        exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos m)
      omega
  exact haux k le_rfl

private lemma card_ends_le_four_mul_exp3 {n k : ℕ} (hk1 : 1 ≤ k) (h3k : 3 * k ≤ n) :
    ((univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ k ∨ n - k ≤ S.card)).card : ℝ) ≤
      4 * (Real.exp 3 * (n : ℝ) / (2 * (k : ℝ))) ^ k := by
  let A : Finset (Finset (Fin n)) := (range (k + 1)).biUnion (univ.powersetCard)
  let B : Finset (Finset (Fin n)) :=
    (range (k + 1)).biUnion fun j ↦ (univ : Finset (Fin n)).powersetCard (n - j)
  have hsub : univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ k ∨ n - k ≤ S.card) ⊆ A ∪ B := by
    intro S hS
    rcases (mem_filter.mp hS).2 with hSk | hSnk
    · exact mem_union_left B (mem_biUnion.mpr ⟨S.card, mem_range.mpr (by omega),
        mem_powersetCard.mpr ⟨subset_univ S, rfl⟩⟩)
    · have hSn : S.card ≤ n := S.card_le_univ.trans_eq (by simp)
      refine mem_union_right A (mem_biUnion.mpr ⟨n - S.card, mem_range.mpr (by omega),
        mem_powersetCard.mpr ⟨subset_univ S, by omega⟩⟩)
  have hA : A.card ≤ 2 * n.choose k := by
    calc A.card ≤ ∑ j ∈ range (k + 1), ((univ : Finset (Fin n)).powersetCard j).card :=
          card_biUnion_le
      _ = ∑ j ∈ range (k + 1), n.choose j := sum_congr rfl fun j _ ↦ by
          rw [card_powersetCard, card_univ, Fintype.card_fin]
      _ ≤ 2 * n.choose k := sum_choose_le_two_mul_choose h3k
  have hB : B.card ≤ 2 * n.choose k := by
    calc B.card ≤ ∑ j ∈ range (k + 1), ((univ : Finset (Fin n)).powersetCard (n - j)).card :=
          card_biUnion_le
      _ = ∑ j ∈ range (k + 1), n.choose j := sum_congr rfl fun j hj ↦ by
          have hjn : j ≤ n := by have := mem_range.mp hj; omega
          rw [card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_symm hjn]
      _ ≤ 2 * n.choose k := sum_choose_le_two_mul_choose h3k
  have hcard_nat : (univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ k ∨ n - k ≤ S.card)).card ≤
      4 * n.choose k := by
    calc (univ.filter _).card ≤ (A ∪ B).card := card_le_card hsub
      _ ≤ A.card + B.card := card_union_le A B
      _ ≤ 4 * n.choose k := by omega
  have hbase : Real.exp 1 * (n : ℝ) / (k : ℝ) ≤ Real.exp 3 * (n : ℝ) / (2 * (k : ℝ)) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (4 : ℝ) < Real.exp 1 ^ 2 := by nlinarith [Real.exp_pos 1]
    have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h2e : 2 * Real.exp 1 ≤ Real.exp 3 := by
      rw [he3]
      calc 2 * Real.exp 1 ≤ 4 * Real.exp 1 := by linarith [Real.exp_pos 1]
        _ ≤ Real.exp 1 ^ 2 * Real.exp 1 := mul_le_mul_of_nonneg_right he2.le (Real.exp_pos 1).le
        _ = Real.exp 1 ^ 3 := by ring
    rw [div_le_div_iff₀ hk_pos (by positivity)]
    have : 2 * Real.exp 1 * (n : ℝ) * (k : ℝ) ≤ Real.exp 3 * (n : ℝ) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2e hn_nn) hk_pos.le
    linarith
  calc ((univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ k ∨ n - k ≤ S.card)).card : ℝ)
      ≤ 4 * (n.choose k : ℝ) := by exact_mod_cast hcard_nat
    _ ≤ 4 * (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_left (choose_le_exp_div hk1 (by omega)) (by norm_num)
    _ ≤ 4 * (Real.exp 3 * (n : ℝ) / (2 * (k : ℝ))) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase k) (by norm_num)

private lemma abs_expect_fEnds_sub_le_four_delta {n k : ℕ} (hk1 : 1 ≤ k) (h3k : 3 * k ≤ n)
    (D : PMF (Fin n → Bool)) {ε : ℝ} (hε : 0 ≤ ε) (hD : IsEpsBiased D ε) (z : Fin n → Bool)
    {f : (Fin n → Bool) → ℝ} (hf1 : ∀ x, |f x| ≤ 1) :
    |expect D (fun x ↦ fEnds n k f (z + x)) - expect (uniformPMF n) f| ≤
      4 * ((Real.exp 3 * (n : ℝ) / (2 * (k : ℝ))) ^ k * ε) := by
  have hchi_add : ∀ (S : Finset (Fin n)) (x : Fin n → Bool),
      chi ℝ S (z + x) = chi ℝ S z * chi ℝ S x := fun S x ↦ by
    simp only [chi_eq_prod_signVal, Pi.add_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ signVal_add_bool (z i) (x i)
  let ends := univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ k ∨ n - k ≤ S.card)
  have h0_mem : (∅ : Finset (Fin n)) ∈ ends := by simp [ends]
  have hexp : expect D (fun x ↦ fEnds n k f (z + x)) =
      ∑ S ∈ ends, fourierCoeff f S * chi ℝ S z * expect D (chi ℝ S) := by
    simp_rw [fEnds_eq]
    rw [expect_eq_sum]
    simp_rw [hchi_add, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [expect_eq_sum, Finset.mul_sum]
    refine sum_congr rfl fun x _ ↦ by ring
  have h0 : fourierCoeff f ∅ * chi ℝ (∅ : Finset (Fin n)) z * expect D (chi ℝ ∅) =
      expect (uniformPMF n) f := by
    have hchi0 : chi ℝ (∅ : Finset (Fin n)) = fun _ ↦ 1 := funext chi_empty
    simp [hchi0, expect_const, fourierCoeff_empty, expect_uniformPMF]
  rw [hexp, ← Finset.add_sum_erase _ _ h0_mem, h0, add_sub_cancel_left]
  calc |∑ S ∈ ends.erase ∅, fourierCoeff f S * chi ℝ S z * expect D (chi ℝ S)|
      ≤ ∑ S ∈ ends.erase ∅, |fourierCoeff f S * chi ℝ S z * expect D (chi ℝ S)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ ends.erase ∅, ε := by
        refine sum_le_sum fun S hS ↦ ?_
        rw [abs_mul, abs_mul, abs_chi, mul_one]
        have hSpos : 0 < S.card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1)
        have hSn : S.card ≤ n := S.card_le_univ.trans_eq (by simp)
        calc |fourierCoeff f S| * |expect D (chi ℝ S)|
            ≤ 1 * ε := mul_le_mul (abs_fourierCoeff_le_one hf1 S) (hD S hSpos hSn)
                (abs_nonneg _) zero_le_one
          _ = ε := one_mul ε
    _ = ((ends.erase ∅).card : ℝ) * ε := by simp [nsmul_eq_mul]
    _ ≤ (ends.card : ℝ) * ε :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (erase_subset _ _)) hε
    _ ≤ (4 * (Real.exp 3 * (n : ℝ) / (2 * (k : ℝ))) ^ k) * ε :=
        mul_le_mul_of_nonneg_right (card_ends_le_four_mul_exp3 hk1 h3k) hε
    _ = 4 * ((Real.exp 3 * (n : ℝ) / (2 * (k : ℝ))) ^ k * ε) := by ring

private lemma expect_fEnds_sq_le {n k : ℕ} (hk1 : 1 ≤ k) (h3k : 3 * k ≤ n)
    (D : PMF (Fin n → Bool)) {ε : ℝ} (hε : 0 ≤ ε) (hD : IsEpsBiased D ε) (z : Fin n → Bool)
    {f : (Fin n → Bool) → ℝ} (hf1 : ∀ x, |f x| ≤ 1) :
    expect D (fun x ↦ fEnds n k f (z + x) ^ 2) ≤
      1 + 4 * ((Real.exp 3 * (n : ℝ) / (2 * (k : ℝ))) ^ k * ε) := by
  let ends := univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ k ∨ n - k ≤ S.card)
  have hchi_add : ∀ (S : Finset (Fin n)) (x : Fin n → Bool),
      chi ℝ S (z + x) = chi ℝ S z * chi ℝ S x := fun S x ↦ by
    simp only [chi_eq_prod_signVal, Pi.add_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ signVal_add_bool (z i) (x i)
  have hexp : expect D (fun x ↦ fEnds n k f (z + x) ^ 2) =
      ∑ S ∈ ends, ∑ T ∈ ends,
        fourierCoeff f S * fourierCoeff f T * (chi ℝ S z * chi ℝ T z) *
          expect D (chi ℝ (symmDiff S T)) := by
    rw [expect_eq_sum]
    have hsq : ∀ x : Fin n → Bool,
        (D x).toReal * fEnds n k f (z + x) ^ 2 =
          ∑ S ∈ ends, ∑ T ∈ ends,
            fourierCoeff f S * fourierCoeff f T * (chi ℝ S z * chi ℝ T z) *
              ((D x).toReal * chi ℝ (symmDiff S T) x) := fun x ↦ by
      rw [fEnds_eq]
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine sum_congr rfl fun S _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun T _ ↦ ?_
      rw [hchi_add S x, hchi_add T x, ← chi_mul_chi S T x]
      ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [expect_eq_sum, Finset.mul_sum]
  have hparseval : ∑ S ∈ ends, fourierCoeff f S ^ 2 ≤ 1 := by
    calc ∑ S ∈ ends, fourierCoeff f S ^ 2
        ≤ ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 :=
          sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = 𝔼 x : Fin n → Bool, f x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq f).symm
      _ ≤ 𝔼 _x : Fin n → Bool, (1 : ℝ) := expect_le_expect fun x _ ↦ by
          rw [← sq_abs (f x)]; nlinarith [hf1 x, abs_nonneg (f x)]
      _ = 1 := by simp
  have hsplit : expect D (fun x ↦ fEnds n k f (z + x) ^ 2) =
      (∑ S ∈ ends, fourierCoeff f S ^ 2) +
      ∑ S ∈ ends, ∑ T ∈ ends.erase S,
        fourierCoeff f S * fourierCoeff f T * (chi ℝ S z * chi ℝ T z) *
          expect D (chi ℝ (symmDiff S T)) := by
    rw [hexp, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun S hS ↦ ?_
    rw [← Finset.add_sum_erase _ _ hS]
    congr 1
    have hsd : symmDiff S S = ∅ := symmDiff_self S
    have hchi0 : chi ℝ (∅ : Finset (Fin n)) = fun _ ↦ 1 := funext chi_empty
    rw [hsd, hchi0, expect_const, chi_mul_self]; ring
  have hoff : ∑ S ∈ ends, ∑ T ∈ ends.erase S,
        fourierCoeff f S * fourierCoeff f T * (chi ℝ S z * chi ℝ T z) *
          expect D (chi ℝ (symmDiff S T)) ≤
      (ends.card : ℝ) * ε := by
    have hterm : ∀ S ∈ ends, ∀ T ∈ ends.erase S,
        fourierCoeff f S * fourierCoeff f T * (chi ℝ S z * chi ℝ T z) *
          expect D (chi ℝ (symmDiff S T)) ≤
        |fourierCoeff f S| * |fourierCoeff f T| * ε := fun S _ T hT ↦ by
      have hne : T ≠ S := (mem_erase.mp hT).1
      have hsd_ne : symmDiff S T ≠ ∅ := fun h ↦ hne (symmDiff_eq_bot.mp h).symm
      have hsd_pos : 0 < (symmDiff S T).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hsd_ne)
      have hsd_le : (symmDiff S T).card ≤ n := (symmDiff S T).card_le_univ.trans_eq (by simp)
      calc fourierCoeff f S * fourierCoeff f T * (chi ℝ S z * chi ℝ T z) *
            expect D (chi ℝ (symmDiff S T))
          ≤ |fourierCoeff f S * fourierCoeff f T * (chi ℝ S z * chi ℝ T z) *
              expect D (chi ℝ (symmDiff S T))| := le_abs_self _
        _ = |fourierCoeff f S| * |fourierCoeff f T| * |expect D (chi ℝ (symmDiff S T))| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_chi, abs_chi, mul_one, mul_one]
        _ ≤ |fourierCoeff f S| * |fourierCoeff f T| * ε :=
            mul_le_mul_of_nonneg_left (hD _ hsd_pos hsd_le) (by positivity)
    have hsum1 : ∑ S ∈ ends, ∑ T ∈ ends.erase S,
          fourierCoeff f S * fourierCoeff f T * (chi ℝ S z * chi ℝ T z) *
            expect D (chi ℝ (symmDiff S T)) ≤
        (∑ S ∈ ends, |fourierCoeff f S|) ^ 2 * ε := by
      calc ∑ S ∈ ends, ∑ T ∈ ends.erase S,
            fourierCoeff f S * fourierCoeff f T * (chi ℝ S z * chi ℝ T z) *
              expect D (chi ℝ (symmDiff S T))
          ≤ ∑ S ∈ ends, ∑ T ∈ ends.erase S, |fourierCoeff f S| * |fourierCoeff f T| * ε :=
            sum_le_sum fun S hS ↦ sum_le_sum fun T hT ↦ hterm S hS T hT
        _ ≤ ∑ S ∈ ends, ∑ T ∈ ends, |fourierCoeff f S| * |fourierCoeff f T| * ε :=
            sum_le_sum fun S _ ↦ sum_le_sum_of_subset_of_nonneg (erase_subset S ends)
              fun _ _ _ ↦ by positivity
        _ = (∑ S ∈ ends, |fourierCoeff f S|) ^ 2 * ε := by
            rw [sq, Finset.sum_mul, Finset.sum_mul]
            refine sum_congr rfl fun S _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
    have hcs : (∑ S ∈ ends, |fourierCoeff f S|) ^ 2 ≤ (ends.card : ℝ) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq ends (fun _ ↦ (1 : ℝ)) (fun S ↦ |fourierCoeff f S|)
      simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
      calc (∑ S ∈ ends, |fourierCoeff f S|) ^ 2
          ≤ (ends.card : ℝ) * ∑ S ∈ ends, fourierCoeff f S ^ 2 := h
        _ ≤ (ends.card : ℝ) * 1 := mul_le_mul_of_nonneg_left hparseval (Nat.cast_nonneg _)
        _ = (ends.card : ℝ) := mul_one _
    exact hsum1.trans (mul_le_mul_of_nonneg_right hcs hε)
  calc expect D (fun x ↦ fEnds n k f (z + x) ^ 2)
      ≤ 1 + (ends.card : ℝ) * ε := by rw [hsplit]; linarith
    _ ≤ 1 + (4 * (Real.exp 3 * (n : ℝ) / (2 * (k : ℝ))) ^ k) * ε := by
        gcongr; exact card_ends_le_four_mul_exp3 hk1 h3k
    _ = 1 + 4 * ((Real.exp 3 * (n : ℝ) / (2 * (k : ℝ))) ^ k * ε) := by ring

private lemma abs_expect_fEnds_not_mem_le {n k : ℕ} (D : PMF (Fin n → Bool))
    (G : Finset (Fin n → Bool)) (z : Fin n → Bool) (f : (Fin n → Bool) → ℝ)
    (hsq5 : expect D (fun x ↦ fEnds n k f (z + x) ^ 2) ≤ 5) :
    |expect D (fun x ↦ if x ∉ G then fEnds n k f (z + x) else 0)| ≤
      3 * prob D (fun x ↦ x ∉ G) ^ (1 / 2 : ℝ) := by
  have habs : |expect D (fun x ↦ if x ∉ G then fEnds n k f (z + x) else 0)| ≤
      ∑ x : Fin n → Bool,
        (Real.sqrt (D x).toReal * |fEnds n k f (z + x)|) *
          (Real.sqrt (D x).toReal * (if x ∉ G then (1 : ℝ) else 0)) := by
    rw [expect_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ ↦ ?_)
    by_cases hx : x ∈ G
    · simp [hx]
    · simp only [hx, not_false_eq_true, ↓reduceIte, mul_one, abs_mul,
        abs_of_nonneg ENNReal.toReal_nonneg]
      calc (D x).toReal * |fEnds n k f (z + x)|
          = (Real.sqrt (D x).toReal * Real.sqrt (D x).toReal) * |fEnds n k f (z + x)| := by
            rw [Real.mul_self_sqrt ENNReal.toReal_nonneg]
        _ = _ := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n → Bool))
    (fun x ↦ Real.sqrt (D x).toReal * |fEnds n k f (z + x)|)
    (fun x ↦ Real.sqrt (D x).toReal * (if x ∉ G then (1 : ℝ) else 0))
  have hsum1 : ∑ x : Fin n → Bool, (Real.sqrt (D x).toReal * |fEnds n k f (z + x)|) ^ 2 =
      expect D (fun x ↦ fEnds n k f (z + x) ^ 2) := by
    rw [expect_eq_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, sq_abs]
  have hsum2 : ∑ x : Fin n → Bool,
        (Real.sqrt (D x).toReal * (if x ∉ G then (1 : ℝ) else 0)) ^ 2 =
      prob D (fun x ↦ x ∉ G) := by
    rw [prob_eq_expect, expect_eq_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ G
    · simp [hx]
    · simp only [hx, not_false_eq_true, ↓reduceIte, mul_one, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hprob_nn : 0 ≤ prob D (fun x ↦ x ∉ G) := by
    rw [prob_eq_expect, expect_eq_sum]
    exact sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
  rw [hsum1, hsum2] at hcs
  have hsq_le : (∑ x : Fin n → Bool,
        (Real.sqrt (D x).toReal * |fEnds n k f (z + x)|) *
          (Real.sqrt (D x).toReal * (if x ∉ G then (1 : ℝ) else 0))) ^ 2 ≤
      9 * prob D (fun x ↦ x ∉ G) := by
    calc _ ≤ expect D (fun x ↦ fEnds n k f (z + x) ^ 2) * prob D (fun x ↦ x ∉ G) := hcs
      _ ≤ 5 * prob D (fun x ↦ x ∉ G) := mul_le_mul_of_nonneg_right hsq5 hprob_nn
      _ ≤ 9 * prob D (fun x ↦ x ∉ G) := by linarith
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (sum_nonneg fun _ _ ↦ by positivity), Real.sqrt_mul (by norm_num),
    show Real.sqrt (9 : ℝ) = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    Real.sqrt_eq_rpow] at hsqrt
  exact habs.trans hsqrt

private lemma mul_neg_log_le_inv_exp {y : ℝ} (hy : 0 < y) :
    y * (-Real.log y) ≤ (Real.exp 1)⁻¹ := by
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos he_pos hy))
  rw [Real.log_inv, Real.log_mul he_pos.ne' hy.ne', Real.log_exp] at h1
  have h2 : -Real.log y ≤ (Real.exp 1 * y)⁻¹ := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hy.le
  refine h3.trans_eq ?_
  field_simp [he_pos.ne', hy.ne']

private lemma nine_elevenths_rpow_le_target {n k : ℕ} {M : ℝ} (hn1 : 1 ≤ n)
    (hM_pos : 0 < M) (h11M : 11 * M < (n : ℝ)) (hkn_M : (k : ℝ) * (n : ℝ) ≤ M ^ 2) :
    (9 / 11 : ℝ) ^ (M / 2) ≤ (11 * M / (n : ℝ)) ^ ((k : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  set u : ℝ := M / (n : ℝ)
  have hu_pos : 0 < u := div_pos hM_pos hn_pos
  have h11u_pos : 0 < 11 * u := by positivity
  have h11u_lt1 : 11 * u < 1 := by
    dsimp only [u]; rw [mul_div_assoc', div_lt_one hn_pos]; exact h11M
  have hlog_neg : 0 ≤ -Real.log (11 * u) :=
    neg_nonneg.mpr (Real.log_nonpos h11u_pos.le h11u_lt1.le)
  have hk_le_Mu : (k : ℝ) ≤ M * u := by
    dsimp only [u]; rw [mul_div_assoc', le_div_iff₀ hn_pos]; nlinarith
  have hlog_bd : (k : ℝ) * (-Real.log (11 * u)) ≤ M / (11 * Real.exp 1) := by
    have hml := mul_neg_log_le_inv_exp h11u_pos
    have hu_ml : u * (-Real.log (11 * u)) ≤ (11 * Real.exp 1)⁻¹ := by
      have hdiv := div_le_div_of_nonneg_right hml (by norm_num : (0 : ℝ) ≤ 11)
      refine hdiv.trans_eq' ?_ |>.trans_eq ?_
      · ring
      · rw [div_eq_mul_inv, mul_comm, mul_inv]
    calc (k : ℝ) * (-Real.log (11 * u))
        ≤ (M * u) * (-Real.log (11 * u)) := mul_le_mul_of_nonneg_right hk_le_Mu hlog_neg
      _ = M * (u * (-Real.log (11 * u))) := by ring
      _ ≤ M * (11 * Real.exp 1)⁻¹ := mul_le_mul_of_nonneg_left hu_ml hM_pos.le
      _ = M / (11 * Real.exp 1) := by rw [div_eq_mul_inv]
  have hlog911 : Real.log (9 / 11 : ℝ) ≤ -(2 / 11 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 11)]
  have hexp1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hinv_le : M / (11 * Real.exp 1) ≤ M * (2 / 11 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.exp_pos 1]
  have hexp_le : (M / 2) * Real.log (9 / 11 : ℝ) ≤ ((k : ℝ) / 2) * Real.log (11 * u) := by
    have h1 : (M / 2) * Real.log (9 / 11 : ℝ) ≤ -(M / 2) * (2 / 11 : ℝ) := by nlinarith
    linarith
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9 / 11),
    Real.rpow_def_of_pos (by positivity : 0 < 11 * M / (n : ℝ))]
  have hu_eq : 11 * M / (n : ℝ) = 11 * u := by dsimp only [u]; ring
  rw [hu_eq]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma two_rpow_neg_div32_le_target {n k : ℕ} {M : ℝ} (hn1 : 1 ≤ n)
    (hM_pos : 0 < M) (h11M : 11 * M < (n : ℝ)) (hkn_M : (k : ℝ) * (n : ℝ) ≤ M ^ 2) :
    (2 : ℝ) ^ (-((n : ℝ) / 32)) ≤ (11 * M / (n : ℝ)) ^ ((k : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  set u : ℝ := M / (n : ℝ)
  have hu_pos : 0 < u := div_pos hM_pos hn_pos
  have h11u_pos : 0 < 11 * u := by positivity
  have h11u_lt1 : 11 * u < 1 := by
    dsimp only [u]; rw [mul_div_assoc', div_lt_one hn_pos]; exact h11M
  have hlog_neg : 0 ≤ -Real.log (11 * u) :=
    neg_nonneg.mpr (Real.log_nonpos h11u_pos.le h11u_lt1.le)
  have hk_le_Mu : (k : ℝ) ≤ M * u := by
    dsimp only [u]; rw [mul_div_assoc', le_div_iff₀ hn_pos]; nlinarith
  have hlog_bd : ((k : ℝ) / 2) * (-Real.log (11 * u)) ≤ (n : ℝ) / 484 := by
    have hml := mul_neg_log_le_inv_exp h11u_pos
    have hu_ml : u * (-Real.log (11 * u)) ≤ (11 * Real.exp 1)⁻¹ := by
      have hdiv := div_le_div_of_nonneg_right hml (by norm_num : (0 : ℝ) ≤ 11)
      refine hdiv.trans_eq' ?_ |>.trans_eq ?_
      · ring
      · rw [div_eq_mul_inv, mul_comm, mul_inv]
    have hexp1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hinv_22 : (11 * Real.exp 1)⁻¹ ≤ 1 / 22 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith
    have hu_22 : u * (-Real.log (11 * u)) ≤ 1 / 22 := hu_ml.trans hinv_22
    calc ((k : ℝ) / 2) * (-Real.log (11 * u))
        ≤ ((M * u) / 2) * (-Real.log (11 * u)) :=
          mul_le_mul_of_nonneg_right (by linarith) hlog_neg
      _ = (M / 2) * (u * (-Real.log (11 * u))) := by ring
      _ ≤ ((n : ℝ) / 11 / 2) * (1 / 22) :=
          mul_le_mul (by linarith) hu_22 (by positivity) (by positivity)
      _ = (n : ℝ) / 484 := by ring
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos (by positivity : 0 < 11 * M / (n : ℝ))]
  have hu_eq : 11 * M / (n : ℝ) = 11 * u := by dsimp only [u]; ring
  rw [hu_eq]
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma thm34_mid_reg1 {n k : ℕ} {D' : PMF (Fin n → Bool)} {z : Fin n → Bool}
    {M t : ℝ} (hn1 : 1 ≤ n) (hM_pos : 0 < M) (hM_ge_s : |signSum z| ≤ M)
    (h11M : 11 * M < (n : ℝ)) (hkn_M : (k : ℝ) * (n : ℝ) ≤ M ^ 2)
    (ht_sq : t ^ 2 = (k : ℝ) * (n : ℝ) ^ 2 / M)
    (hD'_bound : ∀ x, 0 < (D' x).toReal → |signSum x| ≤ t) :
    ∑ l ∈ Icc (k + 1) (min (Nat.floor M) (n / 8)), midTerm n l D' z ≤
      22 * (11 * M / (n : ℝ)) ^ ((k : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  set s : ℝ := |signSum z|
  set u : ℝ := M / (n : ℝ)
  set B : ℝ := 11 * M / (n : ℝ)
  set r₁ : ℝ := (10 / 11 : ℝ) ^ (1 / 2 : ℝ)
  have hu_pos : 0 < u := div_pos hM_pos hn_pos
  have hu_lt11 : u < 1 / 11 := by dsimp only [u]; rw [div_lt_iff₀ hn_pos]; linarith
  have hB_pos : 0 < B := by positivity
  have hB_lt1 : B < 1 := by dsimp only [B]; rw [div_lt_one hn_pos]; exact h11M
  have hB_eq : B = 11 * u := by dsimp only [B, u]; ring
  have ht2_le_u : t ^ 2 / (n : ℝ) ^ 2 ≤ u := by
    have ht2_n2 : t ^ 2 / (n : ℝ) ^ 2 = (k : ℝ) / M := by
      rw [ht_sq]; field_simp [hn_pos.ne', hM_pos.ne']
    rw [ht2_n2]; dsimp only [u]; rw [div_le_div_iff₀ hM_pos hn_pos]; nlinarith
  have hs2_le : s ^ 2 / (n : ℝ) ^ 2 ≤ (1 / 11 : ℝ) * u := by
    have h1 : s ^ 2 / (n : ℝ) ^ 2 ≤ u ^ 2 := by
      dsimp only [u]; rw [div_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hM_ge_s 2) (by positivity)
    nlinarith
  have hexp1_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hr₁_nn : 0 ≤ r₁ := by positivity
  have hr₁_le : r₁ ≤ 21 / 22 := by
    have h := Real.rpow_le_rpow (by norm_num) (by norm_num : (10 / 11 : ℝ) ≤ (21 / 22 : ℝ) ^ 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine h.trans_eq ?_
    rw [← Real.rpow_natCast (21 / 22 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hr₁_lt1 : r₁ < 1 := lt_of_le_of_lt hr₁_le (by norm_num)
  have hterm1 : ∀ l ∈ Icc (k + 1) (min (Nat.floor M) (n / 8)),
      midTerm n l D' z ≤ r₁ ^ l * B ^ ((k : ℝ) / 2) := fun l hl ↦ by
    have hl' := mem_Icc.mp hl
    have hl1 : 1 ≤ l := by omega
    have hln : l ≤ n := by have := le_trans hl'.2 (min_le_right _ _); omega
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl1
    have hl_le_M : (l : ℝ) ≤ M :=
      le_trans (by exact_mod_cast le_trans hl'.2 (min_le_left _ _)) (Nat.floor_le hM_pos.le)
    have hl_n : (l : ℝ) / (n : ℝ) ≤ u := div_le_div_of_nonneg_right hl_le_M hn_pos.le
    have hkl : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : k ≤ l)
    have hts_cross : t ^ 2 * s ^ 2 / ((n : ℝ) ^ 3 * (l : ℝ)) ≤ u := by
      have h1 : t ^ 2 * s ^ 2 / ((n : ℝ) ^ 3 * (l : ℝ)) =
          ((k : ℝ) / (l : ℝ)) * (s ^ 2 / (M * (n : ℝ))) := by
        rw [ht_sq]; field_simp [hn_pos.ne', hM_pos.ne', hl_pos.ne']
      rw [h1]
      have hkl1 : (k : ℝ) / (l : ℝ) ≤ 1 := (div_le_one hl_pos).mpr hkl
      have hsM : s ^ 2 / (M * (n : ℝ)) ≤ u := by
        dsimp only [u]; rw [div_le_div_iff₀ (mul_pos hM_pos hn_pos) hn_pos]
        nlinarith [pow_le_pow_left₀ (abs_nonneg _) hM_ge_s 2]
      exact (mul_le_mul hkl1 hsM (by positivity) zero_le_one).trans_eq (one_mul u)
    have hbase_le : Real.exp 1 * ((n : ℝ) / (l : ℝ)) *
          ((l : ℝ) / (n : ℝ) + t ^ 2 / (n : ℝ) ^ 2) *
          ((l : ℝ) / (n : ℝ) + s ^ 2 / (n : ℝ) ^ 2) ≤ (10 / 11 : ℝ) * B := by
      have hexpand : Real.exp 1 * ((n : ℝ) / (l : ℝ)) *
            ((l : ℝ) / (n : ℝ) + t ^ 2 / (n : ℝ) ^ 2) *
            ((l : ℝ) / (n : ℝ) + s ^ 2 / (n : ℝ) ^ 2) =
          Real.exp 1 * ((l : ℝ) / (n : ℝ) + t ^ 2 / (n : ℝ) ^ 2 +
            s ^ 2 / (n : ℝ) ^ 2 + t ^ 2 * s ^ 2 / ((n : ℝ) ^ 3 * (l : ℝ))) := by
        field_simp [hn_pos.ne', hl_pos.ne']; ring
      rw [hexpand, hB_eq]
      nlinarith [Real.exp_pos 1]
    calc midTerm n l D' z
        ≤ ((10 / 11 : ℝ) * B) ^ ((l : ℝ) / 2) :=
          (midTerm_le_krawtchouk hl1 hln hD'_bound le_rfl).trans
            (Real.rpow_le_rpow (by positivity) hbase_le (by positivity))
      _ = (10 / 11 : ℝ) ^ ((l : ℝ) / 2) * B ^ ((l : ℝ) / 2) :=
          Real.mul_rpow (by norm_num) hB_pos.le
      _ = r₁ ^ l * B ^ ((l : ℝ) / 2) := by
          congr 1; dsimp only [r₁]
          rw [← Real.rpow_natCast ((10 / 11 : ℝ) ^ (1 / 2 : ℝ)) l,
            ← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ ≤ r₁ ^ l * B ^ ((k : ℝ) / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr₁_nn l)
          exact Real.rpow_le_rpow_of_exponent_ge hB_pos hB_lt1.le (by linarith)
  have hgeom := geom_ratio_sum_le (k + 1) (min (Nat.floor M) (n / 8)) hr₁_nn hr₁_lt1
    (fun l ↦ r₁ ^ l) (fun l ↦ pow_nonneg hr₁_nn l) (fun l _ ↦ by rw [pow_succ'])
  have hinv22 : (1 - r₁)⁻¹ ≤ 22 := by
    rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hr₁_lt1)]; linarith
  have hr₁_pow : r₁ ^ (k + 1) ≤ 1 := pow_le_one₀ hr₁_nn hr₁_lt1.le
  calc ∑ l ∈ Icc (k + 1) (min (Nat.floor M) (n / 8)), midTerm n l D' z
      ≤ ∑ l ∈ Icc (k + 1) (min (Nat.floor M) (n / 8)), r₁ ^ l * B ^ ((k : ℝ) / 2) :=
        sum_le_sum hterm1
    _ = (∑ l ∈ Icc (k + 1) (min (Nat.floor M) (n / 8)), r₁ ^ l) * B ^ ((k : ℝ) / 2) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ ((1 - r₁)⁻¹ * r₁ ^ (k + 1)) * B ^ ((k : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hgeom (by positivity)
    _ ≤ (22 * 1) * B ^ ((k : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hinv22 hr₁_pow (pow_nonneg hr₁_nn _) (by norm_num)) (by positivity)
    _ = 22 * B ^ ((k : ℝ) / 2) := by ring

private lemma thm34_mid_reg2 {n k : ℕ} {D' : PMF (Fin n → Bool)} {z : Fin n → Bool}
    {M t : ℝ} (hn1 : 1 ≤ n) (hM_pos : 0 < M) (hM_ge_s : |signSum z| ≤ M)
    (h11M : 11 * M < (n : ℝ)) (hkn_M : (k : ℝ) * (n : ℝ) ≤ M ^ 2)
    (ht_sq : t ^ 2 = (k : ℝ) * (n : ℝ) ^ 2 / M)
    (hD'_bound : ∀ x, 0 < (D' x).toReal → |signSum x| ≤ t) :
    ∑ l ∈ Icc (max (k + 1) (Nat.floor M + 1)) (n / 8), midTerm n l D' z ≤
      11 * (11 * M / (n : ℝ)) ^ ((k : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  set s : ℝ := |signSum z|
  set u : ℝ := M / (n : ℝ)
  set B : ℝ := 11 * M / (n : ℝ)
  set A : ℕ := max (k + 1) (Nat.floor M + 1)
  set r₂ : ℝ := (9 / 11 : ℝ) ^ (1 / 2 : ℝ)
  have hu_pos : 0 < u := div_pos hM_pos hn_pos
  have hu_lt11 : u < 1 / 11 := by dsimp only [u]; rw [div_lt_iff₀ hn_pos]; linarith
  have ht2_le_u : t ^ 2 / (n : ℝ) ^ 2 ≤ u := by
    have ht2_n2 : t ^ 2 / (n : ℝ) ^ 2 = (k : ℝ) / M := by
      rw [ht_sq]; field_simp [hn_pos.ne', hM_pos.ne']
    rw [ht2_n2]; dsimp only [u]; rw [div_le_div_iff₀ hM_pos hn_pos]; nlinarith
  have hs2_le_u2 : s ^ 2 / (n : ℝ) ^ 2 ≤ u ^ 2 := by
    dsimp only [u]; rw [div_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hM_ge_s 2) (by positivity)
  have hu2_le : u ^ 2 ≤ (1 / 11 : ℝ) * u := by nlinarith
  have hexp1_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hr₂_nn : 0 ≤ r₂ := by positivity
  have hr₂_le : r₂ ≤ 10 / 11 := by
    have h := Real.rpow_le_rpow (by norm_num) (by norm_num : (9 / 11 : ℝ) ≤ (10 / 11 : ℝ) ^ 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine h.trans_eq ?_
    rw [← Real.rpow_natCast (10 / 11 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hr₂_lt1 : r₂ < 1 := lt_of_le_of_lt hr₂_le (by norm_num)
  have hterm2 : ∀ l ∈ Icc A (n / 8), midTerm n l D' z ≤ r₂ ^ l := fun l hl ↦ by
    have hl' := mem_Icc.mp hl
    have hl1 : 1 ≤ l := by have : k + 1 ≤ l := le_trans (le_max_left _ _) hl'.1; omega
    have hln : l ≤ n := by omega
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl1
    have hM_lt_l : M < (l : ℝ) := by
      have hL1 : Nat.floor M + 1 ≤ l := le_trans (le_max_right _ _) hl'.1
      have hL1R : ((Nat.floor M : ℝ) + 1) ≤ (l : ℝ) := by exact_mod_cast hL1
      exact lt_of_lt_of_le (Nat.lt_floor_add_one M) hL1R
    have hu_lt_ln : u < (l : ℝ) / (n : ℝ) := div_lt_div_of_pos_right hM_lt_l hn_pos
    have hln_8 : (l : ℝ) / (n : ℝ) ≤ 1 / 8 := by
      rw [div_le_iff₀ hn_pos]
      have : 8 * l ≤ n := by omega
      linarith [show (8 : ℝ) * (l : ℝ) ≤ (n : ℝ) by exact_mod_cast this]
    have hts_cross : t ^ 2 * s ^ 2 / ((n : ℝ) ^ 3 * (l : ℝ)) ≤ u ^ 2 := by
      have h1 : t ^ 2 * s ^ 2 / ((n : ℝ) ^ 3 * (l : ℝ)) =
          ((k : ℝ) * (n : ℝ)) / (M * (l : ℝ)) * (s ^ 2 / (n : ℝ) ^ 2) := by
        rw [ht_sq]; field_simp [hn_pos.ne', hM_pos.ne', hl_pos.ne']
      rw [h1]
      have hkn_Ml : (k : ℝ) * (n : ℝ) / (M * (l : ℝ)) ≤ 1 := by
        rw [div_le_one (mul_pos hM_pos hl_pos)]
        exact hkn_M.trans (by nlinarith)
      exact (mul_le_mul hkn_Ml hs2_le_u2 (by positivity) zero_le_one).trans_eq (one_mul _)
    have hbase_le : Real.exp 1 * ((n : ℝ) / (l : ℝ)) *
          ((l : ℝ) / (n : ℝ) + t ^ 2 / (n : ℝ) ^ 2) *
          ((l : ℝ) / (n : ℝ) + s ^ 2 / (n : ℝ) ^ 2) ≤ 9 / 11 := by
      have hexpand : Real.exp 1 * ((n : ℝ) / (l : ℝ)) *
            ((l : ℝ) / (n : ℝ) + t ^ 2 / (n : ℝ) ^ 2) *
            ((l : ℝ) / (n : ℝ) + s ^ 2 / (n : ℝ) ^ 2) =
          Real.exp 1 * ((l : ℝ) / (n : ℝ) + t ^ 2 / (n : ℝ) ^ 2 +
            s ^ 2 / (n : ℝ) ^ 2 + t ^ 2 * s ^ 2 / ((n : ℝ) ^ 3 * (l : ℝ))) := by
        field_simp [hn_pos.ne', hl_pos.ne']; ring
      rw [hexpand]
      nlinarith [Real.exp_pos 1]
    calc midTerm n l D' z
        ≤ (9 / 11 : ℝ) ^ ((l : ℝ) / 2) :=
          (midTerm_le_krawtchouk hl1 hln hD'_bound le_rfl).trans
            (Real.rpow_le_rpow (by positivity) hbase_le (by positivity))
      _ = r₂ ^ l := by
          dsimp only [r₂]
          rw [← Real.rpow_natCast ((9 / 11 : ℝ) ^ (1 / 2 : ℝ)) l,
            ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hgeom := geom_ratio_sum_le A (n / 8) hr₂_nn hr₂_lt1
    (fun l ↦ r₂ ^ l) (fun l ↦ pow_nonneg hr₂_nn l) (fun l _ ↦ by rw [pow_succ'])
  have hinv11 : (1 - r₂)⁻¹ ≤ 11 := by
    rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hr₂_lt1)]; linarith
  have hM_le_A : M ≤ (A : ℝ) := by
    have hL1 : Nat.floor M + 1 ≤ A := le_max_right _ _
    have hL1R : ((Nat.floor M : ℝ) + 1) ≤ (A : ℝ) := by exact_mod_cast hL1
    exact (Nat.lt_floor_add_one M).le.trans hL1R
  have hr₂_A : r₂ ^ A ≤ B ^ ((k : ℝ) / 2) := by
    have h1 : r₂ ^ A = (9 / 11 : ℝ) ^ ((A : ℝ) / 2) := by
      dsimp only [r₂]
      rw [← Real.rpow_natCast ((9 / 11 : ℝ) ^ (1 / 2 : ℝ)) A,
        ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [h1]
    exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)).trans
      (nine_elevenths_rpow_le_target hn1 hM_pos h11M hkn_M)
  calc ∑ l ∈ Icc A (n / 8), midTerm n l D' z
      ≤ ∑ l ∈ Icc A (n / 8), r₂ ^ l := sum_le_sum hterm2
    _ ≤ (1 - r₂)⁻¹ * r₂ ^ A := hgeom
    _ ≤ 11 * B ^ ((k : ℝ) / 2) :=
        mul_le_mul hinv11 hr₂_A (pow_nonneg hr₂_nn A) (by norm_num)

private lemma thm34_mid_reg3 {n k : ℕ} {D' : PMF (Fin n → Bool)} {z : Fin n → Bool}
    {M t M₃ : ℝ} (hM₃ : ∀ x : ℝ, 0 ≤ x → x ^ 3 ≤ M₃ * (2 : ℝ) ^ ((1 / 8 : ℝ) * x))
    (hn1 : 1 ≤ n) (hM_pos : 0 < M) (hM_ge_s : |signSum z| ≤ M)
    (h11M : 11 * M < (n : ℝ)) (hkn_M : (k : ℝ) * (n : ℝ) ≤ M ^ 2)
    (ht_sq : t ^ 2 = (k : ℝ) * (n : ℝ) ^ 2 / M)
    (hD'_bound : ∀ x, 0 < (D' x).toReal → |signSum x| ≤ t) :
    ∑ l ∈ Icc (n / 8 + 1) (n / 2), midTerm n l D' z ≤
      8 * M₃ * (11 * M / (n : ℝ)) ^ ((k : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  set s : ℝ := |signSum z|
  set u : ℝ := M / (n : ℝ)
  set B : ℝ := 11 * M / (n : ℝ)
  have hu_pos : 0 < u := div_pos hM_pos hn_pos
  have hu_lt11 : u < 1 / 11 := by dsimp only [u]; rw [div_lt_iff₀ hn_pos]; linarith
  have ht2_le_u : t ^ 2 / (n : ℝ) ^ 2 ≤ u := by
    have ht2_n2 : t ^ 2 / (n : ℝ) ^ 2 = (k : ℝ) / M := by
      rw [ht_sq]; field_simp [hn_pos.ne', hM_pos.ne']
    rw [ht2_n2]; dsimp only [u]; rw [div_le_div_iff₀ hM_pos hn_pos]; nlinarith
  have hs2_le_u2 : s ^ 2 / (n : ℝ) ^ 2 ≤ u ^ 2 := by
    dsimp only [u]; rw [div_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hM_ge_s 2) (by positivity)
  have hts_8 : t ^ 2 / (n : ℝ) ^ 2 + s ^ 2 / (n : ℝ) ^ 2 ≤ 1 / 8 := by nlinarith
  have hterm3 : ∀ l ∈ Icc (n / 8 + 1) (n / 2),
      midTerm n l D' z ≤ (n + 1 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (5 / 32 : ℝ))) :=
    fun l hl ↦ by
    have hl' := mem_Icc.mp hl
    exact midTerm_le_entropy_eighth hn1 (by omega) (by omega) hD'_bound le_rfl hts_8
  have hcard_le : (Icc (n / 8 + 1) (n / 2)).card ≤ n := by rw [Nat.card_Icc]; omega
  have hn1_sq : (n : ℝ) * (n + 1 : ℝ) ^ (3 / 2 : ℝ) ≤ 8 * (n : ℝ) ^ 3 := by
    have h1 : n + 1 ≤ 2 * n := by omega
    have h2 : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h1
    have h3 : (n + 1 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 * (n : ℝ)) ^ 2 := by
      calc (n + 1 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 * (n : ℝ)) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h2 (by norm_num)
        _ ≤ (2 * (n : ℝ)) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = (2 * (n : ℝ)) ^ 2 := Real.rpow_natCast _ 2
    nlinarith
  have hsplit2 : (2 : ℝ) ^ (-((n : ℝ) * (5 / 32 : ℝ))) =
      (2 : ℝ) ^ (-((1 / 8 : ℝ) * (n : ℝ))) * (2 : ℝ) ^ (-((n : ℝ) / 32)) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hpoly_exp : (n : ℝ) ^ 3 * (2 : ℝ) ^ (-((1 / 8 : ℝ) * (n : ℝ))) ≤ M₃ := by
    have h := mul_le_mul_of_nonneg_right (hM₃ (n : ℝ) hn_pos.le)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-((1 / 8 : ℝ) * (n : ℝ))))
    rw [mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, mul_one] at h
    exact h
  have hexp_B := two_rpow_neg_div32_le_target hn1 hM_pos h11M hkn_M
  calc ∑ l ∈ Icc (n / 8 + 1) (n / 2), midTerm n l D' z
      ≤ ∑ _l ∈ Icc (n / 8 + 1) (n / 2),
          (n + 1 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (5 / 32 : ℝ))) :=
        sum_le_sum hterm3
    _ = ((Icc (n / 8 + 1) (n / 2)).card : ℝ) *
          ((n + 1 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (5 / 32 : ℝ)))) := by
        simp [nsmul_eq_mul]
    _ ≤ (n : ℝ) * ((n + 1 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (5 / 32 : ℝ)))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
    _ = ((n : ℝ) * (n + 1 : ℝ) ^ (3 / 2 : ℝ)) * (2 : ℝ) ^ (-((n : ℝ) * (5 / 32 : ℝ))) := by
        ring
    _ ≤ (8 * (n : ℝ) ^ 3) *
          ((2 : ℝ) ^ (-((1 / 8 : ℝ) * (n : ℝ))) * (2 : ℝ) ^ (-((n : ℝ) / 32))) := by
        rw [← hsplit2]
        exact mul_le_mul_of_nonneg_right hn1_sq (by positivity)
    _ = 8 * ((n : ℝ) ^ 3 * (2 : ℝ) ^ (-((1 / 8 : ℝ) * (n : ℝ)))) *
          (2 : ℝ) ^ (-((n : ℝ) / 32)) := by ring
    _ ≤ 8 * M₃ * B ^ ((k : ℝ) / 2) := by
        have hM₃_nn : 0 ≤ M₃ := le_trans (by positivity) hpoly_exp
        refine mul_le_mul ?_ hexp_B (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hpoly_exp (by norm_num)

private lemma thm34_mid_sum_le {n k : ℕ} {D' : PMF (Fin n → Bool)} {z : Fin n → Bool}
    {M₃ : ℝ} (hM₃ : ∀ x : ℝ, 0 ≤ x → x ^ 3 ≤ M₃ * (2 : ℝ) ^ ((1 / 8 : ℝ) * x))
    (hk1 : 1 ≤ k) (hn1 : 1 ≤ n)
    (h11M : 11 * max |signSum z| (Real.sqrt ((k : ℝ) * (n : ℝ))) < (n : ℝ))
    (hD'_bound : ∀ x, 0 < (D' x).toReal →
      |signSum x| ≤ Real.sqrt ((k : ℝ) * (n : ℝ) ^ 2 /
        max |signSum z| (Real.sqrt ((k : ℝ) * (n : ℝ))))) :
    ∑ l ∈ Icc (k + 1) (n / 2), midTerm n l D' z ≤
      (33 + 8 * M₃) *
        (11 * max |signSum z| (Real.sqrt ((k : ℝ) * (n : ℝ))) / (n : ℝ)) ^ ((k : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  set M : ℝ := max |signSum z| (Real.sqrt ((k : ℝ) * (n : ℝ)))
  set t : ℝ := Real.sqrt ((k : ℝ) * (n : ℝ) ^ 2 / M)
  have hM_ge_sqrt : Real.sqrt ((k : ℝ) * (n : ℝ)) ≤ M := le_max_right _ _
  have hM_ge_s : |signSum z| ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.sqrt_pos.mpr (mul_pos hk_pos hn_pos)) hM_ge_sqrt
  have hkn_M : (k : ℝ) * (n : ℝ) ≤ M ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hM_ge_sqrt 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have ht_sq : t ^ 2 = (k : ℝ) * (n : ℝ) ^ 2 / M := Real.sq_sqrt (by positivity)
  set L : ℕ := Nat.floor M
  have hsplit_all : Icc (k + 1) (n / 2) ⊆
      Icc (k + 1) (min L (n / 8)) ∪ Icc (max (k + 1) (L + 1)) (n / 8) ∪
      Icc (n / 8 + 1) (n / 2) := by
    intro l hl
    simp only [mem_Icc] at hl
    simp only [mem_union, mem_Icc]
    by_cases h8 : l ≤ n / 8
    · by_cases hL : l ≤ L
      · exact Or.inl (Or.inl ⟨hl.1, le_min hL h8⟩)
      · exact Or.inl (Or.inr ⟨max_le hl.1 (by omega), h8⟩)
    · exact Or.inr ⟨by omega, hl.2⟩
  have hd12 : Disjoint (Icc (k + 1) (min L (n / 8))) (Icc (max (k + 1) (L + 1)) (n / 8)) := by
    rw [Finset.disjoint_left]; intro l h1 h2
    simp only [mem_Icc] at h1 h2
    have h1' : l ≤ L := le_trans h1.2 (min_le_left _ _)
    have h2' : L + 1 ≤ l := le_trans (le_max_right _ _) h2.1
    omega
  have hd123 : Disjoint (Icc (k + 1) (min L (n / 8)) ∪ Icc (max (k + 1) (L + 1)) (n / 8))
      (Icc (n / 8 + 1) (n / 2)) := by
    rw [Finset.disjoint_left]; intro l h1 h2
    simp only [mem_union, mem_Icc] at h1 h2
    rcases h1 with h1a | h1b
    · have : l ≤ n / 8 := le_trans h1a.2 (min_le_right _ _); omega
    · omega
  have hsum_split : ∑ l ∈ Icc (k + 1) (n / 2), midTerm n l D' z ≤
      ∑ l ∈ Icc (k + 1) (min L (n / 8)), midTerm n l D' z +
      ∑ l ∈ Icc (max (k + 1) (L + 1)) (n / 8), midTerm n l D' z +
      ∑ l ∈ Icc (n / 8 + 1) (n / 2), midTerm n l D' z := by
    rw [← Finset.sum_union hd12, ← Finset.sum_union hd123]
    exact sum_le_sum_of_subset_of_nonneg hsplit_all fun _ _ _ ↦ midTerm_nonneg _ _ _ _
  have h1 := thm34_mid_reg1 hn1 hM_pos hM_ge_s h11M hkn_M ht_sq hD'_bound
  have h2 := thm34_mid_reg2 hn1 hM_pos hM_ge_s h11M hkn_M ht_sq hD'_bound
  have h3 := thm34_mid_reg3 hM₃ hn1 hM_pos hM_ge_s h11M hkn_M ht_sq hD'_bound
  linarith

/-- **Theorem 34** (Section 4.2, general case): there is a universal constant $C > 0$ (independent
of $k$ and $n$) such that for every $k \ge 1$, $n \ge 1$, symmetric $\varepsilon$-biased
distribution $D_{\mathrm{sym}}$ on $\{-1, 1\}^n$, shift $z \in \{-1, 1\}^n$, and symmetric bounded
function $f : \{-1, 1\}^n \to [-1, 1]$,
$$|\mathbb{E}[f(z \cdot D_{\mathrm{sym}})] - \mathbb{E}[f(U)]| \le
C \left(\left(\frac{11 \max(|1^\top z|, \sqrt{kn})}{n}\right)^{k/2} +
\left(\left(\frac{e^3 n}{2k}\right)^k \varepsilon\right)^{1/2}\right).$$ -/
theorem shifted_symmetric_smallBias_fools_symmetric_general :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, 1 ≤ n →
      ∀ D_sym : PMF (Fin n → Bool), IsSymmetricDist D_sym →
      ∀ ε : ℝ, 0 ≤ ε → IsEpsBiased D_sym ε →
      ∀ z : Fin n → Bool,
      ∀ f : (Fin n → Bool) → ℝ, BooleanFunction.IsSymmetric f → (∀ x, |f x| ≤ 1) →
      |expect D_sym (fun x ↦ f (z + x)) - expect (uniformPMF n) f| ≤
        C * ((11 * max |signSum z| (Real.sqrt ((k : ℝ) * (n : ℝ))) / (n : ℝ)) ^ ((k : ℝ) / 2) +
          ((Real.exp 3 * (n : ℝ) / (2 * (k : ℝ))) ^ k * ε) ^ (1 / 2 : ℝ)) := by
  obtain ⟨M₃, hM₃_pos, hM₃⟩ := pow_le_const_mul_two_rpow 3 (c := 1 / 8) (by norm_num)
  let C : ℝ := 74 + 16 * M₃
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun k hk1 n hn1 D_sym hDsym ε hε hDeps z f hf hf1 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  set M : ℝ := max |signSum z| (Real.sqrt ((k : ℝ) * (n : ℝ)))
  set B : ℝ := 11 * M / (n : ℝ)
  set δ : ℝ := (Real.exp 3 * (n : ℝ) / (2 * (k : ℝ))) ^ k * ε
  have hM_ge_sqrt : Real.sqrt ((k : ℝ) * (n : ℝ)) ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.sqrt_pos.mpr (mul_pos hk_pos hn_pos)) hM_ge_sqrt
  have hB_pos : 0 < B := by positivity
  have hδ_nn : 0 ≤ δ := by positivity
  have htriv : |expect D_sym (fun x ↦ f (z + x)) - expect (uniformPMF n) f| ≤ 2 := by
    have h1 : |expect D_sym (fun x ↦ f (z + x))| ≤ 1 := abs_expect_le_one D_sym fun x ↦ hf1 _
    have h2 : |expect (uniformPMF n) f| ≤ 1 := abs_expect_le_one (uniformPMF n) hf1
    exact (abs_sub _ _).trans (by linarith)
  by_cases hbig : 1 ≤ B ∨ 1 ≤ δ
  · have hrhs_ge1 : 1 ≤ B ^ ((k : ℝ) / 2) + δ ^ (1 / 2 : ℝ) := by
      rcases hbig with hB1 | hδ1
      · have h1 : (1 : ℝ) ≤ B ^ ((k : ℝ) / 2) := Real.one_le_rpow hB1 (by positivity)
        linarith [Real.rpow_nonneg hδ_nn (1 / 2 : ℝ)]
      · have h1 : (1 : ℝ) ≤ δ ^ (1 / 2 : ℝ) := Real.one_le_rpow hδ1 (by norm_num)
        linarith [Real.rpow_nonneg hB_pos.le ((k : ℝ) / 2)]
    calc |expect D_sym (fun x ↦ f (z + x)) - expect (uniformPMF n) f|
        ≤ 2 := htriv
      _ ≤ C * 1 := by linarith
      _ ≤ C * (B ^ ((k : ℝ) / 2) + δ ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrhs_ge1 hC_pos.le
  · push Not at hbig
    obtain ⟨hB_lt1, hδ_lt1⟩ := hbig
    have h11M : 11 * M < (n : ℝ) := by
      dsimp only [B] at hB_lt1; exact (div_lt_one hn_pos).mp hB_lt1
    have h121k_lt : 121 * k < n := by
      have h1 : 11 * Real.sqrt ((k : ℝ) * (n : ℝ)) < (n : ℝ) := by linarith
      have h2 : (11 * Real.sqrt ((k : ℝ) * (n : ℝ))) ^ 2 < (n : ℝ) ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg ((k : ℝ) * (n : ℝ))]) h1
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
      have h3 : (121 : ℝ) * (k : ℝ) < (n : ℝ) := by nlinarith
      exact_mod_cast h3
    have h2k_le : 2 * k ≤ n := by omega
    have h3k_le : 3 * k ≤ n := by omega
    have h2k_lt : 2 * k < n := by omega
    set t : ℝ := Real.sqrt ((k : ℝ) * (n : ℝ) ^ 2 / M)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have ht_sq : t ^ 2 = (k : ℝ) * (n : ℝ) ^ 2 / M := Real.sq_sqrt (by positivity)
    let G : Finset (Fin n → Bool) := univ.filter fun x ↦ |signSum x| ≤ t
    have hGsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool), x ∘ σ ∈ G ↔ x ∈ G :=
      fun σ x ↦ by
      have hsign : signSum (x ∘ σ) = signSum x := by
        rw [signSum_eq, signSum_eq]
        exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl
      simp only [G, mem_filter, mem_univ, true_and, hsign]
    have hDeps_2k : IsEpsKBiased D_sym ε (2 * k) := fun S hS1 hS2 ↦ hDeps S hS1 (hS2.trans h2k_le)
    obtain ⟨U', hU'_kw, hU'_tv⟩ := exists_kWiseUniform_tvDist_le (by omega : 1 ≤ 2 * k) h2k_le
      hε hDeps_2k
    have htv_le_δ : tvDist D_sym U' ≤ δ := by
      refine hU'_tv.trans_eq ?_
      have hexp : (((2 * k : ℕ) : ℝ) / 2) = (k : ℝ) := by push_cast; ring
      have hden : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
      rw [hexp, hden, Real.rpow_natCast]
    have hprob_U' : prob U' (fun x ↦ t ≤ |signSum x|) ≤ Real.sqrt 2 * B ^ k := by
      refine (prob_abs_signSum_ge_le hU'_kw ht_pos).trans ?_
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k)
        (Real.sqrt_nonneg _)
      have hbase_eq : 2 * (k : ℝ) * (n : ℝ) / (Real.exp 1 * t ^ 2) =
          (2 / Real.exp 1) * (M / (n : ℝ)) := by
        rw [ht_sq]; field_simp [hn_pos.ne', hk_pos.ne', hM_pos.ne', (Real.exp_pos 1).ne']
      rw [hbase_eq]
      have h2e : 2 / Real.exp 1 ≤ 11 := by
        rw [div_le_iff₀ (Real.exp_pos 1)]
        linarith [Real.exp_one_gt_d9]
      calc (2 / Real.exp 1) * (M / (n : ℝ)) ≤ 11 * (M / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right h2e (by positivity)
        _ = B := by dsimp only [B]; ring
    have hprob_out_le : prob D_sym (fun x ↦ x ∉ G) ≤ Real.sqrt 2 * B ^ k + 2 * δ := by
      have hle_ge : prob D_sym (fun x ↦ x ∉ G) ≤ prob D_sym (fun x ↦ t ≤ |signSum x|) := by
        rw [prob_eq_expect, prob_eq_expect]
        refine expect_mono D_sym fun x ↦ ?_
        simp only [G, mem_filter, mem_univ, true_and, not_le]
        split_ifs with h1 h2 <;> linarith
      have htv_prob : |prob D_sym (fun x ↦ t ≤ |signSum x|) -
          prob U' (fun x ↦ t ≤ |signSum x|)| ≤ 2 * tvDist D_sym U' := by
        rw [prob_eq_expect, prob_eq_expect]
        exact abs_expect_sub_le_two_mul_tvDist D_sym U' fun x ↦ by split_ifs <;> norm_num
      linarith [(abs_le.mp htv_prob).2]
    have hprob_out_nn : 0 ≤ prob D_sym (fun x ↦ x ∉ G) := by
      rw [prob_eq_expect, expect_eq_sum]
      exact sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
    have hprob_out_le1 : prob D_sym (fun x ↦ x ∉ G) ≤ 1 := by
      rw [prob_eq_expect]
      conv_rhs => rw [← expect_const D_sym 1]
      exact expect_mono D_sym fun x ↦ by split_ifs <;> norm_num
    have hprob_sqrt : prob D_sym (fun x ↦ x ∉ G) ^ (1 / 2 : ℝ) ≤
        2 * B ^ ((k : ℝ) / 2) + 2 * δ ^ (1 / 2 : ℝ) := by
      have h1 : prob D_sym (fun x ↦ x ∉ G) ^ (1 / 2 : ℝ) ≤
          (Real.sqrt 2 * B ^ k + 2 * δ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hprob_out_nn hprob_out_le (by norm_num)
      have hadd_sqrt : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
          (a + b) ^ (1 / 2 : ℝ) ≤ a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) := fun a b ha hb ↦ by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        have hsq : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
          rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
          nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
        calc Real.sqrt (a + b) ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) :=
              Real.sqrt_le_sqrt hsq
          _ = Real.sqrt a + Real.sqrt b :=
              Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))
      have h2 := hadd_sqrt (Real.sqrt 2 * B ^ k) (2 * δ) (by positivity) (by positivity)
      have h3 : (Real.sqrt 2 * B ^ k) ^ (1 / 2 : ℝ) ≤ 2 * B ^ ((k : ℝ) / 2) := by
        rw [Real.mul_rpow (Real.sqrt_nonneg _) (by positivity),
          ← Real.rpow_natCast B k, ← Real.rpow_mul hB_pos.le,
          show (k : ℝ) * (1 / 2 : ℝ) = (k : ℝ) / 2 by ring]
        have hs2 : (Real.sqrt 2) ^ (1 / 2 : ℝ) ≤ 2 := by
          rw [← Real.sqrt_eq_rpow]
          have hlt2 : Real.sqrt 2 ≤ 4 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          calc Real.sqrt (Real.sqrt 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hlt2
            _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        exact mul_le_mul_of_nonneg_right hs2 (by positivity)
      have h4 : (2 * δ) ^ (1 / 2 : ℝ) ≤ 2 * δ ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hδ_nn]
        have hs2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
        exact mul_le_mul_of_nonneg_right hs2 (by positivity)
      linarith
    have hprob_le_sqrt : prob D_sym (fun x ↦ x ∉ G) ≤
        prob D_sym (fun x ↦ x ∉ G) ^ (1 / 2 : ℝ) := by
      rcases hprob_out_nn.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by norm_num)]
      · calc prob D_sym (fun x ↦ x ∉ G) = prob D_sym (fun x ↦ x ∉ G) ^ (1 : ℝ) :=
              (Real.rpow_one _).symm
          _ ≤ prob D_sym (fun x ↦ x ∉ G) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hpos hprob_out_le1 (by norm_num)
    have hδ_le_sqrt : δ ≤ δ ^ (1 / 2 : ℝ) := by
      rcases hδ_nn.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by norm_num)]
      · calc δ = δ ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ δ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hδ_lt1.le (by norm_num)
    have hterm_ends : |expect D_sym (fun x ↦ fEnds n k f (z + x)) - expect (uniformPMF n) f| ≤
        4 * δ ^ (1 / 2 : ℝ) :=
      (abs_expect_fEnds_sub_le_four_delta hk1 h3k_le D_sym hε hDeps z hf1).trans (by linarith)
    have hsq5 : expect D_sym (fun x ↦ fEnds n k f (z + x) ^ 2) ≤ 5 := by
      have h := expect_fEnds_sq_le hk1 h3k_le D_sym hε hDeps z hf1
      linarith
    have hterm_ends_out :
        |expect D_sym (fun x ↦ if x ∉ G then fEnds n k f (z + x) else 0)| ≤
          6 * B ^ ((k : ℝ) / 2) + 6 * δ ^ (1 / 2 : ℝ) :=
      (abs_expect_fEnds_not_mem_le D_sym G z f hsq5).trans (by linarith)
    have hterm_f_out :
        |expect D_sym (fun x ↦ if x ∉ G then f (z + x) else 0)| ≤
          2 * B ^ ((k : ℝ) / 2) + 2 * δ ^ (1 / 2 : ℝ) := by
      have h1 : |expect D_sym (fun x ↦ if x ∉ G then f (z + x) else 0)| ≤
          prob D_sym (fun x ↦ x ∉ G) := by
        rw [expect_eq_sum, prob_eq_expect, expect_eq_sum]
        calc |∑ x : Fin n → Bool, (D_sym x).toReal * (if x ∉ G then f (z + x) else 0)|
            ≤ ∑ x : Fin n → Bool, (D_sym x).toReal * |if x ∉ G then f (z + x) else 0| :=
              (Finset.abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ ↦ by
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
          _ ≤ ∑ x : Fin n → Bool, (D_sym x).toReal * (if x ∉ G then (1 : ℝ) else 0) :=
              sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (by
                by_cases hx : x ∈ G
                · simp [hx]
                · simp [hx, hf1 (z + x)]) ENNReal.toReal_nonneg
      linarith
    have hterm_mid_in :
        |expect D_sym (fun x ↦ if x ∈ G then fMid n k f (z + x) else 0)| ≤
          (66 + 16 * M₃) * B ^ ((k : ℝ) / 2) := by
      have hpG_nn : 0 ≤ prob D_sym (· ∈ G) := by
        rw [prob_eq_expect, expect_eq_sum]
        exact sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
      rcases hpG_nn.eq_or_lt with hpG0 | hpG_pos
      · have hzero : expect D_sym (fun x ↦ if x ∈ G then fMid n k f (z + x) else 0) = 0 := by
          have hall : ∀ x ∈ G, (D_sym x).toReal = 0 := by
            have hsum_eq : ∑ x : Fin n → Bool, (if x ∈ G then (D_sym x).toReal else 0) =
                prob D_sym (· ∈ G) := by
              rw [prob_eq_expect, expect_eq_sum]
              exact sum_congr rfl fun x _ ↦ by split_ifs <;> ring
            have hsum0 : ∑ x : Fin n → Bool, (if x ∈ G then (D_sym x).toReal else 0) = 0 :=
              hsum_eq.trans hpG0.symm
            have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ by
              split_ifs
              · exact ENNReal.toReal_nonneg
              · exact le_rfl)).mp hsum0
            intro x hx
            simpa [hx] using h0 x (mem_univ x)
          rw [expect_eq_sum]
          exact Finset.sum_eq_zero fun x _ ↦ by
            by_cases hx : x ∈ G
            · rw [hall x hx, zero_mul]
            · simp [hx]
        rw [hzero, abs_zero]
        positivity
      · obtain ⟨D', hD'_sym, hD'_supp, _, hD'_toReal⟩ :=
          cond_symm_exists D_sym hDsym G hGsym hpG_pos
        have hD'_bound : ∀ x, 0 < (D' x).toReal → |signSum x| ≤ t := fun x hx ↦
          (mem_filter.mp (hD'_supp x hx)).2
        have hrel : expect D_sym (fun x ↦ if x ∈ G then fMid n k f (z + x) else 0) =
            prob D_sym (· ∈ G) * expect D' (fun x ↦ fMid n k f (z + x)) := by
          rw [expect_eq_sum, expect_eq_sum, Finset.mul_sum]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [hD'_toReal]
          by_cases hx : x ∈ G
          · simp only [hx, ↓reduceIte]; field_simp [hpG_pos.ne']
          · simp [hx]
        have hpG_le1 : prob D_sym (· ∈ G) ≤ 1 := by
          rw [prob_eq_expect]
          conv_rhs => rw [← expect_const D_sym 1]
          exact expect_mono D_sym fun x ↦ by split_ifs <;> norm_num
        have hmid_bd := abs_expect_fMid_le_two_sum_midTerm h2k_lt hD'_sym z hf hf1
        have hsum_bd := thm34_mid_sum_le hM₃ hk1 hn1 h11M hD'_bound
        rw [hrel, abs_mul, abs_of_pos hpG_pos]
        calc prob D_sym (· ∈ G) * |expect D' (fun x ↦ fMid n k f (z + x))|
            ≤ 1 * |expect D' (fun x ↦ fMid n k f (z + x))| :=
              mul_le_mul_of_nonneg_right hpG_le1 (abs_nonneg _)
          _ = |expect D' (fun x ↦ fMid n k f (z + x))| := one_mul _
          _ ≤ 2 * ∑ l ∈ Icc (k + 1) (n / 2), midTerm n l D' z := hmid_bd
          _ ≤ 2 * ((33 + 8 * M₃) * B ^ ((k : ℝ) / 2)) := by linarith
          _ = (66 + 16 * M₃) * B ^ ((k : ℝ) / 2) := by ring
    have hdecomp : expect D_sym (fun x ↦ f (z + x)) - expect (uniformPMF n) f =
        expect D_sym (fun x ↦ if x ∈ G then fMid n k f (z + x) else 0) +
        (expect D_sym (fun x ↦ fEnds n k f (z + x)) - expect (uniformPMF n) f) -
        expect D_sym (fun x ↦ if x ∉ G then fEnds n k f (z + x) else 0) +
        expect D_sym (fun x ↦ if x ∉ G then f (z + x) else 0) := by
      have hpt : ∀ x : Fin n → Bool,
          f (z + x) = (if x ∈ G then fMid n k f (z + x) else 0) +
            fEnds n k f (z + x) - (if x ∉ G then fEnds n k f (z + x) else 0) +
            (if x ∉ G then f (z + x) else 0) := fun x ↦ by
        have hfm := f_eq_fEnds_add_fMid h2k_lt f (z + x)
        by_cases hx : x ∈ G
        · simp [hx]; linarith
        · simp [hx]
      have hexp_eq : expect D_sym (fun x ↦ f (z + x)) =
          expect D_sym (fun x ↦ if x ∈ G then fMid n k f (z + x) else 0) +
          expect D_sym (fun x ↦ fEnds n k f (z + x)) -
          expect D_sym (fun x ↦ if x ∉ G then fEnds n k f (z + x) else 0) +
          expect D_sym (fun x ↦ if x ∉ G then f (z + x) else 0) := by
        rw [← expect_add, ← expect_sub, ← expect_add]
        congr 1; ext x; exact hpt x
      linarith
    have htri : |expect D_sym (fun x ↦ f (z + x)) - expect (uniformPMF n) f| ≤
        |expect D_sym (fun x ↦ if x ∈ G then fMid n k f (z + x) else 0)| +
        |expect D_sym (fun x ↦ fEnds n k f (z + x)) - expect (uniformPMF n) f| +
        |expect D_sym (fun x ↦ if x ∉ G then fEnds n k f (z + x) else 0)| +
        |expect D_sym (fun x ↦ if x ∉ G then f (z + x) else 0)| := by
      rw [hdecomp]
      have h1 := abs_add_le
        (expect D_sym (fun x ↦ if x ∈ G then fMid n k f (z + x) else 0) +
          (expect D_sym (fun x ↦ fEnds n k f (z + x)) - expect (uniformPMF n) f) -
          expect D_sym (fun x ↦ if x ∉ G then fEnds n k f (z + x) else 0))
        (expect D_sym (fun x ↦ if x ∉ G then f (z + x) else 0))
      have h2 := abs_sub
        (expect D_sym (fun x ↦ if x ∈ G then fMid n k f (z + x) else 0) +
          (expect D_sym (fun x ↦ fEnds n k f (z + x)) - expect (uniformPMF n) f))
        (expect D_sym (fun x ↦ if x ∉ G then fEnds n k f (z + x) else 0))
      have h3 := abs_add_le
        (expect D_sym (fun x ↦ if x ∈ G then fMid n k f (z + x) else 0))
        (expect D_sym (fun x ↦ fEnds n k f (z + x)) - expect (uniformPMF n) f)
      linarith
    dsimp only [C]
    nlinarith

/-- Non-vacuity witness for Theorem 34 on a concrete non-degenerate instance ($n = 4$, $k = 1$,
symmetric $0$-biased `uniformPMF 4`, non-constant shift $z$, and non-constant symmetric
threshold function $f$). -/
theorem exists_theorem34_nonvacuous_witness :
    ∃ (k n : ℕ) (D_sym : PMF (Fin n → Bool)) (ε : ℝ) (z : Fin n → Bool)
      (f : (Fin n → Bool) → ℝ),
      1 ≤ k ∧ 1 ≤ n ∧ IsSymmetricDist D_sym ∧ 0 ≤ ε ∧ IsEpsBiased D_sym ε ∧
      BooleanFunction.IsSymmetric f ∧ (∀ x, |f x| ≤ 1) ∧
      (∃ x y, f x ≠ f y) ∧ signSum z ≠ 0 := by
  let z : Fin 4 → Bool := fun i ↦ i.val = 0
  let f : (Fin 4 → Bool) → ℝ := fun x ↦ if hammingWeight x ≤ 2 then 1 else -1
  refine ⟨1, 4, uniformPMF 4, 0, z, f, le_rfl, by omega, ?_, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ x
    refine (ENNReal.toReal_eq_toReal_iff' ((uniformPMF 4).apply_ne_top _)
      ((uniformPMF 4).apply_ne_top _)).mp ?_
    rw [uniformPMF_apply_toReal, uniformPMF_apply_toReal]
  · intro S hS1 _
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hS1
    let flip : (Fin 4 → Bool) ≃ (Fin 4 → Bool) :=
      { toFun := fun x ↦ Function.update x i₀ (!x i₀)
        invFun := fun x ↦ Function.update x i₀ (!x i₀)
        left_inv := fun x ↦ by
          ext j; by_cases hj : j = i₀
          · subst hj; simp
          · simp [hj]
        right_inv := fun x ↦ by
          ext j; by_cases hj : j = i₀
          · subst hj; simp
          · simp [hj] }
    have hchi_flip : ∀ x : Fin 4 → Bool, chi ℝ S (flip x) = -chi ℝ S x := fun x ↦ by
      simp only [chi_eq_prod_signVal]
      rw [← Finset.mul_prod_erase S _ hi₀, ← Finset.mul_prod_erase S _ hi₀]
      have hrest : ∏ j ∈ S.erase i₀, signVal (flip x j) = ∏ j ∈ S.erase i₀, signVal (x j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          simp [flip, (Finset.mem_erase.mp hj).1]
      have hhead : signVal (flip x i₀) = -signVal (x i₀) := by
        cases hx : x i₀ <;> simp [flip, hx, signVal_false, signVal_true]
      rw [hrest, hhead]; ring
    have hsum0 : ∑ x : Fin 4 → Bool, chi ℝ S x = 0 := by
      have hinv := Fintype.sum_equiv flip (fun x ↦ chi ℝ S (flip x)) (fun x ↦ chi ℝ S x)
        (fun _ ↦ rfl)
      simp_rw [hchi_flip, Finset.sum_neg_distrib] at hinv
      linarith
    have hexp0 : expect (uniformPMF 4) (chi ℝ S) = 0 := by
      rw [expect_eq_sum]
      simp_rw [uniformPMF_apply_toReal, ← Finset.mul_sum, hsum0, mul_zero]
    rw [hexp0, abs_zero]
  · intro σ x
    have hwt : hammingWeight (x ∘ σ) = hammingWeight x := by
      rw [hammingWeight_eq, hammingWeight_eq]
      refine Finset.card_bij (fun i _ ↦ σ i)
        (fun i hi ↦ by simpa using hi)
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun j hj ↦ ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩)
    simp only [f, hwt]
  · intro x; dsimp only [f]; split_ifs <;> norm_num
  · refine ⟨fun _ ↦ false, fun _ ↦ true, ?_⟩
    have h0 : hammingWeight (fun _ : Fin 4 ↦ false) = 0 := by decide
    have h4 : hammingWeight (fun _ : Fin 4 ↦ true) = 4 := by decide
    simp only [f, h0, h4]
    norm_num
  · have hval : signSum z = 2 := by
      rw [signSum_eq_sub_two_mul_hammingWeight]
      have hw : hammingWeight z = 1 := by decide
      rw [hw]; norm_num
    rw [hval]; norm_num

end Papers.lipics_ccc_2024_18
