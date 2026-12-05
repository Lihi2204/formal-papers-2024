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

import Papers.lipics_ccc_2024_18.CircuitGadgets
import Papers.lipics_ccc_2024_18.KrawtchoukBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.Krawtchouk.Krasikov

/-!
# The Distribution `D_α`, Bias, Noise Closure, and Threshold Separation (Claims 20--23, Theorem 9)

Formalizes Sections 2.1 (Claims 20--23) and Theorem 9 of Derksen, Ivanov, Lee, and Viola
(LIPIcs CCC 2024, `doi:10.4230/LIPIcs.CCC.2024.18`):

- **Claim 20**: Nonnegativity and PMF construction `distAlphaPMF` for $D_\alpha$ when
  $\alpha \in [0, 1/(5e)]$.
- **Claim 21**: $(2k-1)$-wise uniformity, $\alpha^k \binom{n}{2k}^{-1/2}$-bias, and closeness of
  $D_\alpha$ to $(2k)$-wise uniformity.
- **Claim 22**: Closure under noise $D_\alpha \cdot N_\rho = D_{\alpha \rho^2}$.
- **Claim 23**: Disproof at the unguarded threshold $t \ge 2\sqrt{kn}$ (`not_claim23_at_two_sqrt_kn`
  at $n = 42, k = 6, t = 32$) and sharp repair at $t \ge 2\sqrt{2k(n-2k)}$ with factor $8kn$
  (`prob_signSum_distAlpha_ge`).
- **Theorem 9**: Threshold separation under noise at threshold $2\sqrt{2kn}$
  (`exists_smallBias_threshold_separation`).

Also provides shared hypercube helper lemmas (`card_hypercube`, `fourierCoeff_eq_expect'`).

All results are proved under standard Lean axioms with zero `sorry`.
-/

public section

namespace Papers.lipics_ccc_2024_18

open Cslib Cslib.BitString Finset
open PaperLib.BooleanFunction
open scoped BigOperators ENNReal

/-! ### Private and Shared Helpers: Rewrites, Binomial Bounds, Moments, and Hoeffding -/

private lemma expect_eq {n : ℕ} (D : PMF (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) :
    expect D f = ∑ x : Fin n → Bool, (D x).toReal * f x := rfl

private lemma prob_eq_expect {n : ℕ} (D : PMF (Fin n → Bool)) (P : (Fin n → Bool) → Prop)
    [DecidablePred P] : prob D P = expect D (fun x ↦ if P x then 1 else 0) := rfl

private lemma prob_eq_sum {n : ℕ} (D : PMF (Fin n → Bool)) (P : (Fin n → Bool) → Prop)
    [DecidablePred P] :
    prob D P = ∑ x : Fin n → Bool, (D x).toReal * (if P x then 1 else 0) := rfl

private lemma tvDist_eq {n : ℕ} (D₁ D₂ : PMF (Fin n → Bool)) :
    tvDist D₁ D₂ = (1 / 2 : ℝ) * ∑ x : Fin n → Bool, |(D₁ x).toReal - (D₂ x).toReal| := rfl

private lemma krawtchoukBar_eq (n m : ℕ) (x : Fin n → Bool) :
    krawtchoukBar n m x = ∑ S ∈ (univ : Finset (Fin n)).powersetCard m, chi ℝ S x := rfl

private lemma distAlphaFn_eq (n k : ℕ) (α : ℝ) (x : Fin n → Bool) :
    distAlphaFn n k α x =
      ((2 : ℝ) ^ n)⁻¹ *
        (1 + α ^ k * ((n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ))) * krawtchoukBar n (2 * k) x) := rfl

private lemma signSum_eq {n : ℕ} (x : Fin n → Bool) :
    signSum x = ∑ i : Fin n, signVal (x i) := rfl

private lemma hammingWeight_eq {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = (univ.filter fun i : Fin n ↦ x i = true).card := rfl

/-- The cardinality of `Fin n → Bool` as a real number is `2 ^ n`. -/
theorem card_hypercube (n : ℕ) :
    (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
  simp [Fintype.card_bool, Fintype.card_fin]

/-- Expresses `fourierCoeff f S` as the uniform expectation of `f x * chi ℝ S x`. -/
theorem fourierCoeff_eq_expect' {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff f S = 𝔼 x : Fin n → Bool, f x * chi ℝ S x := by
  rw [fourierCoeff_eq_sum, Fintype.expect_eq_sum_div_card, card_hypercube, Fintype.card_fin]

/-- The Hamming weight of a bitstring of length `n` is at most `n`. -/
theorem hammingWeight_le_len {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  rw [hammingWeight_eq]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Precomposing a bitstring by a coordinate permutation preserves its Hamming weight. -/
theorem hammingWeight_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    hammingWeight (x ∘ σ) = hammingWeight x := by
  rw [hammingWeight_eq, hammingWeight_eq]
  exact Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ by simpa [Function.comp_apply] using hi)
    (fun _ _ _ _ h ↦ σ.injective h)
    fun j hj ↦ ⟨σ.symm j, by simpa only [Function.comp_apply, mem_filter, mem_univ,
      Equiv.apply_symm_apply, true_and] using hj, σ.apply_symm_apply j⟩

/-- Precomposing a bitstring by a coordinate permutation preserves `krawtchoukBar`. -/
theorem krawtchoukBar_comp_perm {n m : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    krawtchoukBar n m (x ∘ σ) = krawtchoukBar n m x := by
  rw [krawtchoukBar_eq_choose_mul_realEval, krawtchoukBar_eq_choose_mul_realEval,
    hammingWeight_comp_perm]

/-- Upper bound `(n.choose m : ℝ) ≤ (Real.exp 1 * n / m) ^ m` for `1 ≤ m ≤ n`. -/
theorem choose_le_exp_mul_div_pow {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (n.choose m : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hm hmn)
  have h1 : ((m : ℝ) / (n : ℝ)) ^ m * (n.choose m : ℝ) ≤ Real.exp (m : ℝ) := by
    calc ((m : ℝ) / (n : ℝ)) ^ m * (n.choose m : ℝ)
        ≤ ∑ j ∈ range (n + 1), ((m : ℝ) / (n : ℝ)) ^ j * (n.choose j : ℝ) :=
          Finset.single_le_sum (f := fun j ↦ ((m : ℝ) / (n : ℝ)) ^ j * (n.choose j : ℝ))
            (fun _ _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_of_le hmn))
      _ = (1 + (m : ℝ) / (n : ℝ)) ^ n := by
          rw [add_comm (1 : ℝ), add_pow]
          exact sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one]
      _ ≤ (Real.exp ((m : ℝ) / (n : ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp ((m : ℝ) / (n : ℝ))]) n
      _ = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn_pos.ne']
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((n : ℝ) / (m : ℝ)) ^ m)
  calc (n.choose m : ℝ)
      = ((n : ℝ) / (m : ℝ)) ^ m * (((m : ℝ) / (n : ℝ)) ^ m * (n.choose m : ℝ)) := by
          rw [← mul_assoc, ← mul_pow, show ((n : ℝ) / (m : ℝ)) * ((m : ℝ) / (n : ℝ)) = 1 by
            field_simp, one_pow, one_mul]
    _ ≤ ((n : ℝ) / (m : ℝ)) ^ m * Real.exp (m : ℝ) := hmul
    _ = (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m := by
          rw [show Real.exp (m : ℝ) = (Real.exp 1) ^ m by rw [← Real.exp_nat_mul, mul_one],
            mul_comm, ← mul_pow]; congr 1; ring

private lemma descFactorial_eq_prod (a b : ℕ) :
    (a.descFactorial b : ℝ) = ∏ j ∈ range b, ((a - j : ℕ) : ℝ) := by
  induction b with
  | zero => simp
  | succ r ih => rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih, mul_comm]

private lemma div_pow_le_choose {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ((n : ℝ) / (m : ℝ)) ^ m ≤ (n.choose m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hch : (n.choose m : ℝ) = (n.descFactorial m : ℝ) / (m.factorial : ℝ) := by
    have hnat : (n.descFactorial m : ℝ) = (m.factorial : ℝ) * (n.choose m : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n m
    rw [hnat, mul_div_cancel_left₀ _ hfac_pos.ne']
  rw [hch, ← Nat.descFactorial_self m, descFactorial_eq_prod, descFactorial_eq_prod,
    ← Finset.prod_div_distrib]
  calc ((n : ℝ) / (m : ℝ)) ^ m = ∏ _j ∈ range m, ((n : ℝ) / (m : ℝ)) := by
          rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ j ∈ range m, ((n - j : ℕ) : ℝ) / ((m - j : ℕ) : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
        have hjm : j < m := mem_range.mp hj
        have hmj_pos : (0 : ℝ) < ((m - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_div_iff₀ hm_pos hmj_pos, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        nlinarith [show (m : ℝ) ≤ (n : ℝ) by exact_mod_cast hmn, Nat.cast_nonneg (α := ℝ) j]

private lemma sum_krawtchoukBar_eq_zero {n m : ℕ} (hm : 0 < m) :
    ∑ x : Fin n → Bool, krawtchoukBar n m x = 0 := by
  simp_rw [krawtchoukBar_eq]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hne : S ≠ ∅ := fun h0 ↦ by have := (mem_powersetCard.mp hS).2; subst h0; simp at this; omega
  rw [sum_chi, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

private lemma fourierCoeff_krawtchoukBar (n m : ℕ) (S : Finset (Fin n)) :
    fourierCoeff (krawtchoukBar n m) S = if S.card = m then 1 else 0 := by
  have hk : krawtchoukBar n m = fun x ↦
      ∑ T : Finset (Fin n), (if T.card = m then (1 : ℝ) else 0) * chi ℝ T x := by
    ext x; rw [krawtchoukBar_eq]
    rw [← Finset.sum_subset (subset_univ ((univ : Finset (Fin n)).powersetCard m))]
    · exact sum_congr rfl fun T hT ↦ by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (mem_powersetCard.mp hT).2 h), one_mul]
    · intro T _ hT
      simp [show T.card ≠ m from fun h ↦ hT (mem_powersetCard.mpr ⟨subset_univ T, h⟩)]
  rw [hk, fourierCoeff_sum_mul_chi]

/-- The uniform second moment of `krawtchoukBar n m` equals `n.choose m`. -/
theorem expect_krawtchoukBar_sq (n m : ℕ) :
    𝔼 x : Fin n → Bool, krawtchoukBar n m x ^ 2 = (n.choose m : ℝ) := by
  rw [expect_sq_eq_sum_fourierCoeff_sq]; simp_rw [fourierCoeff_krawtchoukBar]
  calc ∑ S : Finset (Fin n), (if S.card = m then (1 : ℝ) else 0) ^ 2
      = ∑ S : Finset (Fin n), if S.card = m then (1 : ℝ) else 0 :=
          sum_congr rfl fun _ _ ↦ by split_ifs <;> norm_num
    _ = ((univ.filter fun S : Finset (Fin n) ↦ S.card = m).card : ℝ) := by simp [Finset.sum_boole]
    _ = (n.choose m : ℝ) := by
          rw [show univ.filter (fun S : Finset (Fin n) ↦ S.card = m) =
            (univ : Finset (Fin n)).powersetCard m by ext S; simp [mem_powersetCard],
            Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma chi_mul_chi_symmDiff {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    chi ℝ S x * chi ℝ T x = chi ℝ (symmDiff S T) x := by
  classical
  simp only [chi_eq_prod_signVal]
  have hS : S = (S \ T) ∪ (S ∩ T) := by
    ext i; simp only [mem_union, mem_sdiff, mem_inter]; tauto
  have hT : T = (T \ S) ∪ (S ∩ T) := by
    ext i; simp only [mem_union, mem_sdiff, mem_inter]; tauto
  have hdisjST : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun a h1 h2 ↦ (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
  rw [Finset.symmDiff_def, Finset.prod_union hdisjST]
  have hprodS : ∏ i ∈ S, signVal (x i) =
      (∏ i ∈ S \ T, signVal (x i)) * (∏ i ∈ S ∩ T, signVal (x i)) := by
    conv_lhs => rw [hS]
    exact Finset.prod_union (Finset.disjoint_sdiff_inter S T)
  have hprodT : ∏ i ∈ T, signVal (x i) =
      (∏ i ∈ T \ S, signVal (x i)) * (∏ i ∈ S ∩ T, signVal (x i)) := by
    conv_lhs => rw [hT]
    exact Finset.prod_union (Finset.disjoint_left.mpr fun a ha hb ↦
      (mem_sdiff.mp ha).2 (mem_inter.mp hb).1)
  rw [hprodS, hprodT]
  have hsq : (∏ i ∈ S ∩ T, signVal (x i)) * (∏ i ∈ S ∩ T, signVal (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ by cases x i <;> simp [signVal]
  calc ((∏ i ∈ S \ T, signVal (x i)) * ∏ i ∈ S ∩ T, signVal (x i)) *
        ((∏ i ∈ T \ S, signVal (x i)) * ∏ i ∈ S ∩ T, signVal (x i))
      = (∏ i ∈ S \ T, signVal (x i)) * (∏ i ∈ T \ S, signVal (x i)) *
          ((∏ i ∈ S ∩ T, signVal (x i)) * (∏ i ∈ S ∩ T, signVal (x i))) := by ring
    _ = _ := by rw [hsq, mul_one]

private lemma card_powersetCard_inter_eq {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = 2 * k) :
    (((univ : Finset (Fin n)).powersetCard (2 * k)).filter fun T ↦ (S ∩ T).card = k).card =
      (2 * k).choose k * (n - 2 * k).choose k := by
  classical
  have hbij :
      (((univ : Finset (Fin n)).powersetCard (2 * k)).filter fun T ↦ (S ∩ T).card = k) =
        (S.powersetCard k ×ˢ (univ \ S).powersetCard k).image fun p ↦ p.1 ∪ p.2 := by
    ext T
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image, mem_product,
      Prod.exists]
    constructor
    · rintro ⟨hT, hST⟩
      refine ⟨S ∩ T, T \ S, ⟨⟨Finset.inter_subset_left, hST⟩, fun a ha ↦ by
        simp [(mem_sdiff.mp ha).2], by
        have := Finset.card_inter_add_card_sdiff T S; rw [Finset.inter_comm] at this; omega⟩,
        by ext a; by_cases ha : a ∈ S <;> simp [ha]⟩
    · rintro ⟨A, B, ⟨⟨hAS, hAk⟩, ⟨hBS, hBk⟩⟩, rfl⟩
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun a haA haB ↦
        (mem_sdiff.mp (hBS haB)).2 (hAS haA)
      have hinter : S ∩ (A ∪ B) = A := by
        ext a; simp only [mem_inter, mem_union]
        exact ⟨fun ⟨haS, h⟩ ↦ h.elim id fun haB ↦ absurd haS (mem_sdiff.mp (hBS haB)).2,
          fun haA ↦ ⟨hAS haA, Or.inl haA⟩⟩
      exact ⟨by rw [Finset.card_union_of_disjoint hdisj, hAk, hBk]; omega, by rw [hinter, hAk]⟩
  rw [hbij, Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hS,
      Finset.card_sdiff_of_subset (subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
  · rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ heq
    simp only [mem_coe, mem_product, mem_powersetCard] at h₁ h₂
    have heq' : A₁ ∪ B₁ = A₂ ∪ B₂ := heq
    have hA : ∀ A B : Finset (Fin n), A ⊆ S → B ⊆ univ \ S → S ∩ (A ∪ B) = A :=
      fun A B hAS hBS ↦ by
        ext a; simp only [mem_inter, mem_union]
        exact ⟨fun ⟨haS, h⟩ ↦ h.elim id fun haB ↦ absurd haS (mem_sdiff.mp (hBS haB)).2,
          fun haA ↦ ⟨hAS haA, Or.inl haA⟩⟩
    have hB : ∀ A B : Finset (Fin n), A ⊆ S → B ⊆ univ \ S → (A ∪ B) \ S = B :=
      fun A B hAS hBS ↦ by
        ext a; simp only [mem_sdiff, mem_union]
        exact ⟨fun ⟨h, haS⟩ ↦ h.elim (fun haA ↦ absurd (hAS haA) haS) id,
          fun haB ↦ ⟨Or.inr haB, (mem_sdiff.mp (hBS haB)).2⟩⟩
    exact Prod.ext (by rw [← hA A₁ B₁ h₁.1.1 h₁.2.1, ← hA A₂ B₂ h₂.1.1 h₂.2.1, heq'])
      (by rw [← hB A₁ B₁ h₁.1.1 h₁.2.1, ← hB A₂ B₂ h₂.1.1 h₂.2.1, heq'])

/-- The uniform third moment of `krawtchoukBar n (2 * k)` equals
`(n.choose (2 * k)) * ((2 * k).choose k) * ((n - 2 * k).choose k)`. -/
theorem expect_krawtchoukBar_cube (n k : ℕ) :
    𝔼 x : Fin n → Bool, krawtchoukBar n (2 * k) x ^ 3 =
      (n.choose (2 * k) : ℝ) * ((2 * k).choose k : ℝ) * ((n - 2 * k).choose k : ℝ) := by
  classical
  set P := (univ : Finset (Fin n)).powersetCard (2 * k)
  have hexpand : ∀ x : Fin n → Bool, krawtchoukBar n (2 * k) x ^ 3 =
      ∑ S ∈ P, ∑ T ∈ P, ∑ R ∈ P, chi ℝ (symmDiff (symmDiff S T) R) x := fun x ↦ by
    rw [krawtchoukBar_eq, pow_succ, pow_two, Finset.sum_mul, Finset.sum_mul]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [show (chi ℝ S x * ∑ T ∈ P, chi ℝ T x) = ∑ T ∈ P, chi ℝ S x * chi ℝ T x from
      Finset.mul_sum .., Finset.sum_mul]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun R _ ↦ by rw [chi_mul_chi_symmDiff, chi_mul_chi_symmDiff]
  have hcomm :
      𝔼 x : Fin n → Bool, krawtchoukBar n (2 * k) x ^ 3 =
        ∑ S ∈ P, ∑ T ∈ P, ∑ R ∈ P,
          𝔼 x : Fin n → Bool, chi ℝ (symmDiff (symmDiff S T) R) x := by
    simp_rw [hexpand, Fintype.expect_eq_sum_div_card, Finset.sum_div]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hcomm]
  have hinner : ∀ S ∈ P, ∀ T ∈ P,
      ∑ R ∈ P, 𝔼 x : Fin n → Bool, chi ℝ (symmDiff (symmDiff S T) R) x =
        if (S ∩ T).card = k then (1 : ℝ) else 0 := fun S hS T hT ↦ by
    have hterm : ∀ R ∈ P, 𝔼 x : Fin n → Bool, chi ℝ (symmDiff (symmDiff S T) R) x =
        if R = symmDiff S T then (1 : ℝ) else 0 := fun R _ ↦ by
      rw [expect_chi]
      have hiff : symmDiff (symmDiff S T) R = ∅ ↔ R = symmDiff S T := by
        rw [← Finset.bot_eq_empty, symmDiff_eq_bot, eq_comm]
      by_cases h : R = symmDiff S T <;> simp [h, hiff]
    rw [sum_congr rfl hterm, Finset.sum_ite_eq']
    have hmem : symmDiff S T ∈ P ↔ (S ∩ T).card = k := by
      simp only [P, mem_powersetCard, subset_univ, true_and]
      have hdisj : Disjoint (S \ T) (T \ S) :=
        Finset.disjoint_left.mpr fun a h1 h2 ↦ (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
      have hsd : (symmDiff S T).card = (S \ T).card + (T \ S).card := by
        rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]
      have h1 := Finset.card_sdiff_add_card_inter S T
      have h2 := Finset.card_sdiff_add_card_inter T S; rw [Finset.inter_comm] at h2
      have := (mem_powersetCard.mp hS).2; have := (mem_powersetCard.mp hT).2; omega
    by_cases h : (S ∩ T).card = k <;> simp [h, hmem]
  have hmid : ∀ S ∈ P,
      ∑ T ∈ P, ∑ R ∈ P, 𝔼 x : Fin n → Bool, chi ℝ (symmDiff (symmDiff S T) R) x =
        ((2 * k).choose k : ℝ) * ((n - 2 * k).choose k : ℝ) := fun S hS ↦ by
    rw [sum_congr rfl fun T hT ↦ hinner S hS T hT, Finset.sum_boole]
    exact_mod_cast card_powersetCard_inter_eq S (mem_powersetCard.mp hS).2
  rw [sum_congr rfl hmid, Finset.sum_const, nsmul_eq_mul,
    show P.card = n.choose (2 * k) by
      simp [P, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
  ring

private lemma cosh_le_exp_half_sq (t : ℝ) : Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
  suffices hnn : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ Real.exp (x ^ 2 / 2) by
    rcases le_total 0 t with ht | ht
    · exact hnn t ht
    · rw [← Real.cosh_neg, show t ^ 2 / 2 = (-t) ^ 2 / 2 by ring]; exact hnn (-t) (by linarith)
  intro x hx
  have hderiv_cosh : ∀ s : ℝ, HasDerivAt Real.cosh (Real.sinh s) s := fun s ↦ by
    have hfun : Real.cosh = fun r : ℝ ↦ (Real.exp r + Real.exp (-r)) / 2 :=
      funext Real.cosh_eq
    rw [hfun]
    have hneg : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_neg s).exp
    convert (((Real.hasDerivAt_exp s).add hneg).div_const 2) using 1
    rw [Real.sinh_eq]; ring
  have hderiv_sinh : ∀ s : ℝ, HasDerivAt Real.sinh (Real.cosh s) s := fun s ↦ by
    have hfun : Real.sinh = fun r : ℝ ↦ (Real.exp r - Real.exp (-r)) / 2 :=
      funext Real.sinh_eq
    rw [hfun]
    have hneg : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_neg s).exp
    convert (((Real.hasDerivAt_exp s).sub hneg).div_const 2) using 1
    rw [Real.cosh_eq]; ring
  have hsinh : ∀ s : ℝ, 0 ≤ s → Real.sinh s ≤ s * Real.cosh s := by
    let u : ℝ → ℝ := fun s ↦ s * Real.cosh s - Real.sinh s
    have hd : ∀ s : ℝ, HasDerivAt u (s * Real.sinh s) s := fun s ↦ by
      have : u = id * Real.cosh - Real.sinh := rfl
      rw [this]
      convert ((hasDerivAt_id s).mul (hderiv_cosh s)).sub (hderiv_sinh s) using 1
      simp only [id_eq]; ring
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt).continuousOn
      (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        rw [(hd s).deriv]; rw [interior_Ici] at hs
        exact mul_nonneg hs.le (by
          rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show -s ≤ s by linarith [hs.le])])
    intro s hs
    have h0 := hm (Set.mem_Ici.mpr le_rfl) hs hs
    dsimp only [u] at h0; simp only [zero_mul, Real.sinh_zero, sub_zero] at h0; linarith
  let h : ℝ → ℝ := fun s ↦ Real.cosh s * Real.exp (-(s ^ 2 / 2))
  have hd : ∀ s : ℝ, HasDerivAt h ((Real.sinh s - s * Real.cosh s) * Real.exp (-(s ^ 2 / 2))) s :=
    fun s ↦ by
      have h2 : HasDerivAt (fun r : ℝ ↦ -(r ^ 2 / 2)) (-s) s := by
        convert ((hasDerivAt_pow 2 s).div_const 2).neg using 1; ring
      convert (hderiv_cosh s).mul h2.exp using 1; ring
  have ha := antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
    (continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt).continuousOn
    (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [(hd s).deriv]; rw [interior_Ici] at hs
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hsinh s hs.le]) (Real.exp_pos _).le
  have hh := ha (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp only [h] at hh
  simp only [Real.cosh_zero, zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at hh
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hh; exact hh

/-- Two-sided Hoeffding tail bound for `signSum` under the uniform distribution `uniformPMF n`. -/
theorem hoeffding_signSum_uniform (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    prob (uniformPMF n) (fun x ↦ t ≤ |signSum x|) ≤
      2 * Real.exp (-(t ^ 2 / (2 * (n : ℝ)))) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.cast_zero, mul_zero, div_zero, neg_zero, Real.exp_zero, mul_one]
    have hle1 : prob (uniformPMF 0) (fun x ↦ t ≤ |signSum x|) ≤ 1 := by
      rw [prob_eq_expect]
      exact (expect_mono _ fun x ↦ by split_ifs <;> norm_num).trans_eq (expect_const _ 1)
    linarith
  · have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hone_side : ∀ c : ℝ, (c = 1 ∨ c = -1) →
        prob (uniformPMF n) (fun x ↦ t ≤ c * signSum x) ≤
          Real.exp (-(t ^ 2 / (2 * (n : ℝ)))) := fun c hc ↦ by
      set lam : ℝ := t / (n : ℝ)
      have hlam_nn : 0 ≤ lam := by positivity
      have hmarkov : Real.exp (lam * t) * prob (uniformPMF n) (fun x ↦ t ≤ c * signSum x) ≤
          expect (uniformPMF n) (fun x ↦ Real.exp (lam * (c * signSum x))) := by
        rw [prob_eq_expect, ← expect_const_mul]
        refine expect_mono _ fun x ↦ ?_
        split_ifs with hx
        · rw [mul_one]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hlam_nn)
        · rw [mul_zero]; exact (Real.exp_pos _).le
      have hmgf : expect (uniformPMF n) (fun x ↦ Real.exp (lam * (c * signSum x))) =
          Real.cosh lam ^ n := by
        rw [expect_uniformPMF, Fintype.expect_eq_sum_div_card, card_hypercube]
        have hprod : ∀ x : Fin n → Bool,
            Real.exp (lam * (c * signSum x)) = ∏ i : Fin n, Real.exp (lam * (c * signVal (x i))) :=
          fun x ↦ by rw [signSum_eq, Finset.mul_sum, Finset.mul_sum, Real.exp_sum]
        simp_rw [hprod]
        rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) ↦ Real.exp (lam * (c * signVal b)))]
        have hcoord : ∑ b : Bool, Real.exp (lam * (c * signVal b)) = 2 * Real.cosh lam := by
          rw [Fintype.sum_bool, signVal_true, signVal_false, Real.cosh_eq]
          rcases hc with rfl | rfl <;> ring_nf
        simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
        rw [mul_div_cancel_left₀ _ (by positivity)]
      have hcosh : Real.cosh lam ^ n ≤ Real.exp (t ^ 2 / (2 * (n : ℝ))) := by
        calc Real.cosh lam ^ n
            ≤ Real.exp (lam ^ 2 / 2) ^ n :=
              pow_le_pow_left₀ (Real.cosh_pos lam).le (cosh_le_exp_half_sq lam) n
          _ = Real.exp ((n : ℝ) * (lam ^ 2 / 2)) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (t ^ 2 / (2 * (n : ℝ))) := by
              congr 1; dsimp only [lam]; field_simp [hnR.ne']
      have h2 := mul_le_mul_of_nonneg_left (hmarkov.trans (hmgf.le.trans hcosh))
        (Real.exp_pos (-(lam * t))).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
        ← Real.exp_add] at h2
      refine h2.trans_eq ?_; congr 1; dsimp only [lam]; field_simp [hnR.ne']; ring
    have hunion : prob (uniformPMF n) (fun x ↦ t ≤ |signSum x|) ≤
        prob (uniformPMF n) (fun x ↦ t ≤ 1 * signSum x) +
          prob (uniformPMF n) (fun x ↦ t ≤ (-1) * signSum x) := by
      rw [prob_eq_expect, prob_eq_expect, prob_eq_expect, ← expect_add]
      refine expect_mono _ fun x ↦ ?_
      simp only [one_mul, neg_one_mul]
      by_cases h1 : t ≤ signSum x <;> by_cases h2 : t ≤ -signSum x
      · split_ifs <;> linarith
      · split_ifs <;> linarith
      · split_ifs <;> linarith
      · have habs : ¬ (t ≤ |signSum x|) := by
          rw [le_abs]; push Not at h1 h2 ⊢; exact ⟨h1, h2⟩
        simp [h1, h2, habs]
    linarith [hunion, hone_side 1 (Or.inl rfl), hone_side (-1) (Or.inr rfl)]

/-- Two PMFs on `Fin n → Bool` with identical parity expectations are equal. -/
theorem pmf_eq_of_expect_chi_eq {n : ℕ} {D₁ D₂ : PMF (Fin n → Bool)}
    (h : ∀ S : Finset (Fin n), expect D₁ (chi ℝ S) = expect D₂ (chi ℝ S)) : D₁ = D₂ := by
  classical
  ext z
  rw [← ENNReal.toReal_eq_toReal_iff' (D₁.apply_ne_top z) (D₂.apply_ne_top z)]
  let ind : (Fin n → Bool) → ℝ := fun x ↦ if x = z then 1 else 0
  have h1 : (D₁ z).toReal = expect D₁ ind := by rw [expect_eq]; simp [ind]
  have h2 : (D₂ z).toReal = expect D₂ ind := by rw [expect_eq]; simp [ind]
  rw [h1, h2, expect_eq_sum_fourierCoeff, expect_eq_sum_fourierCoeff]
  exact sum_congr rfl fun S _ ↦ by rw [h S]

/-! ### Section 1: Claim 20 (Nonnegativity and PMF Construction for `D_α`) -/

/-- **Claim 20 (nonnegativity)**: For `1 ≤ k`, `2 * k ≤ n`, and `α ∈ [0, 1 / (5e)]`,
`distAlphaFn n k α x ≥ 0` for every `x : Fin n → Bool`. -/
theorem distAlphaFn_nonneg {n k : ℕ} {α : ℝ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (5 * Real.exp 1)) (x : Fin n → Bool) :
    0 ≤ distAlphaFn n k α x := by
  rw [distAlphaFn_eq]; refine mul_nonneg (by positivity) ?_
  have hch_pos : (0 : ℝ) < (n.choose (2 * k) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h2k)
  by_cases hband : |signSum x| ≤ 2 * Real.sqrt (2 * (k : ℝ) * (n : ℝ))
  · have hbound :
        |α ^ k * ((n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ))) * krawtchoukBar n (2 * k) x| ≤ 1 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hsq : signSum x ^ 2 ≤ 8 * (k : ℝ) * (n : ℝ) := by
        have := pow_le_pow_left₀ (abs_nonneg _) hband 2
        rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at this; linarith
      have hbase_le :
          ((2 * k : ℕ) : ℝ) / (n : ℝ) + signSum x ^ 2 / (n : ℝ) ^ 2 ≤
            10 * (k : ℝ) / (n : ℝ) := by
        have hterm : signSum x ^ 2 / (n : ℝ) ^ 2 ≤ 8 * (k : ℝ) / (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
        push_cast
        linarith [show 2 * (k : ℝ) / (n : ℝ) + 8 * (k : ℝ) / (n : ℝ) =
          10 * (k : ℝ) / (n : ℝ) by ring]
      have hkraw' : |krawtchoukBar n (2 * k) x| ≤
          (n.choose (2 * k) : ℝ) * (10 * (k : ℝ) / (n : ℝ)) ^ k := by
        refine (abs_krawtchoukBar_le (by omega : 1 ≤ 2 * k) h2k x).trans
          (mul_le_mul_of_nonneg_left ?_ hch_pos.le)
        rw [show ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
        exact pow_le_pow_left₀ (by positivity) hbase_le k
      have hch_half : (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) * (n.choose (2 * k) : ℝ) =
          (n.choose (2 * k) : ℝ) ^ (1 / 2 : ℝ) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (n.choose (2 * k) : ℝ)]
        rw [← Real.rpow_add hch_pos]; norm_num
      have hch_ub : (n.choose (2 * k) : ℝ) ^ (1 / 2 : ℝ) ≤
          (Real.exp 1 * (n : ℝ) / (2 * (k : ℝ))) ^ k := by
        have hch_e := choose_le_exp_mul_div_pow (by omega : 1 ≤ 2 * k) h2k
        push_cast at hch_e
        refine (Real.rpow_le_rpow hch_pos.le hch_e (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((2 * k : ℕ) : ℝ) * (1 / 2) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
      have h5e : 5 * Real.exp 1 * α ≤ 1 := by rwa [le_div_iff₀' (by positivity)] at hα1
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hα0 k),
        abs_of_nonneg (Real.rpow_nonneg hch_pos.le _)]
      calc α ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) * |krawtchoukBar n (2 * k) x|
          ≤ α ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) *
              ((n.choose (2 * k) : ℝ) * (10 * (k : ℝ) / (n : ℝ)) ^ k) :=
            mul_le_mul_of_nonneg_left hkraw' (by positivity)
        _ = α ^ k * ((n.choose (2 * k) : ℝ) ^ (1 / 2 : ℝ)) * (10 * (k : ℝ) / (n : ℝ)) ^ k := by
            rw [← mul_assoc, mul_assoc (α ^ k), hch_half]
        _ ≤ α ^ k * (Real.exp 1 * (n : ℝ) / (2 * (k : ℝ))) ^ k * (10 * (k : ℝ) / (n : ℝ)) ^ k :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hch_ub (pow_nonneg hα0 k)) (by positivity)
        _ = (5 * Real.exp 1 * α) ^ k := by
            rw [← mul_pow, ← mul_pow]; congr 1; field_simp [hk_pos.ne', hn_pos.ne']; ring
        _ ≤ 1 ^ k := pow_le_pow_left₀ (by positivity) h5e k
        _ = 1 := one_pow k
    linarith [(abs_le.mp hbound).1]
  · push Not at hband
    have h4k : 2 * (2 * k) ≤ n := by
      have hlt : 2 * Real.sqrt (2 * (k : ℝ) * (n : ℝ)) < (n : ℝ) :=
        lt_of_lt_of_le hband (abs_signSum_le x)
      have hsq : (2 * Real.sqrt (2 * (k : ℝ) * (n : ℝ))) ^ 2 < (n : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      have h8k : 8 * (k : ℝ) < (n : ℝ) := by
        have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); nlinarith
      have : 8 * k < n := by exact_mod_cast h8k
      omega
    have hno_root : ∀ t : ℝ, 2 * Real.sqrt (2 * (k : ℝ) * (n : ℝ)) < |(n : ℝ) - 2 * t| →
        Krawtchouk.realEval n (2 * k) t ≠ 0 := fun t ht h0 ↦ by
      have hkr := Krawtchouk.abs_sub_two_mul_root_le (by omega : 1 ≤ 2 * k) h4k h0
      have hle : Real.sqrt (((2 * k : ℕ) : ℝ) * ((n : ℝ) - ((2 * k : ℕ) : ℝ))) ≤
          Real.sqrt (2 * (k : ℝ) * (n : ℝ)) := by
        apply Real.sqrt_le_sqrt; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      linarith
    have hcont : Continuous (fun t : ℝ ↦ Krawtchouk.realEval n (2 * k) t) := by
      have : (fun t : ℝ ↦ Krawtchouk.realEval n (2 * k) t) =
          fun t ↦ (Krawtchouk.realPoly n (2 * k)).eval t :=
        funext fun t ↦ (Krawtchouk.realPoly_eval n (2 * k) t).symm
      rw [this]; exact (Krawtchouk.realPoly n (2 * k)).continuous
    set w : ℝ := (hammingWeight x : ℝ)
    have hw_nn : 0 ≤ w := Nat.cast_nonneg _
    have hw_le : w ≤ (n : ℝ) := by dsimp only [w]; exact_mod_cast hammingWeight_le_len x
    have hreal_nn : 0 ≤ Krawtchouk.realEval n (2 * k) w := by
      rw [signSum_eq_sub_two_mul_hammingWeight x] at hband
      rcases lt_or_gt_of_ne (show (n : ℝ) - 2 * w ≠ 0 by
        intro h0; rw [h0, abs_zero] at hband; linarith [Real.sqrt_nonneg (2 * (k : ℝ) * (n : ℝ))])
        with hneg | hpos
      · rw [abs_of_neg hneg] at hband; by_contra hlt; push Not at hlt
        have hn_ev : Krawtchouk.realEval n (2 * k) (n : ℝ) = 1 := by
          rw [Krawtchouk.realEval_at_nat_len h2k, pow_mul]; norm_num
        obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hw_le hcont.continuousOn ⟨hlt.le, by linarith⟩
        exact hno_root c (by rw [abs_of_neg (by linarith [hc.1])]; linarith [hc.1]) hce
      · rw [abs_of_pos hpos] at hband; by_contra hlt; push Not at hlt
        have h0_ev : Krawtchouk.realEval n (2 * k) 0 = 1 := Krawtchouk.realEval_at_zero h2k
        obtain ⟨c, hc, hce⟩ :=
          intermediate_value_Icc' hw_nn hcont.continuousOn ⟨hlt.le, by linarith⟩
        exact hno_root c (by rw [abs_of_pos (by linarith [hc.2])]; linarith [hc.2]) hce
    have hkraw_nn : 0 ≤ krawtchoukBar n (2 * k) x := by
      rw [krawtchoukBar_eq_choose_mul_realEval]; exact mul_nonneg hch_pos.le hreal_nn
    have hterm_nn :
        0 ≤ α ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) * krawtchoukBar n (2 * k) x :=
      mul_nonneg (mul_nonneg (pow_nonneg hα0 k) (Real.rpow_nonneg hch_pos.le _)) hkraw_nn
    linarith

/-- **Claim 20**: The probability mass function `distAlphaPMF` realizing $D_\alpha$ on
`Fin n → Bool` whenever `1 ≤ k`, `2 * k ≤ n`, and `α ∈ [0, 1 / (5e)]`. -/
noncomputable def distAlphaPMF (n k : ℕ) (α : ℝ) (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (5 * Real.exp 1)) : PMF (Fin n → Bool) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (distAlphaFn n k α x)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ distAlphaFn_nonneg hk h2k hα0 hα1 x)]
    have hsum : ∑ x : Fin n → Bool, distAlphaFn n k α x = 1 := by
      simp_rw [distAlphaFn_eq, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_krawtchoukBar_eq_zero (by omega : 0 < 2 * k), mul_zero, add_zero, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, card_hypercube]
      exact inv_mul_cancel₀ (by positivity)
    rw [hsum, ENNReal.ofReal_one]

/-- Pointwise evaluation of `distAlphaPMF` as a real number. -/
theorem distAlphaPMF_apply_toReal (n k : ℕ) (α : ℝ) (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (5 * Real.exp 1)) (x : Fin n → Bool) :
    (distAlphaPMF n k α hk h2k hα0 hα1 x).toReal = distAlphaFn n k α x := by
  simp [distAlphaPMF, ENNReal.toReal_ofReal (distAlphaFn_nonneg hk h2k hα0 hα1 x)]

/-- `distAlphaPMF` is a symmetric distribution on `Fin n → Bool`. -/
theorem distAlphaPMF_isSymmetricDist (n k : ℕ) (α : ℝ) (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (5 * Real.exp 1)) :
    IsSymmetricDist (distAlphaPMF n k α hk h2k hα0 hα1) := by
  intro σ x
  rw [← ENNReal.toReal_eq_toReal_iff' ((distAlphaPMF n k α hk h2k hα0 hα1).apply_ne_top _)
    ((distAlphaPMF n k α hk h2k hα0 hα1).apply_ne_top _),
    distAlphaPMF_apply_toReal, distAlphaPMF_apply_toReal, distAlphaFn_eq, distAlphaFn_eq,
    krawtchoukBar_comp_perm]

/-! ### Section 2: Claims 21 & 22 (Fourier Spectrum, Distance to `2k`-Wise Uniformity, and Noise) -/

/-- Exact parity expectations of `distAlphaPMF`: `1` on `∅`, `α^k * C(n, 2k)^(-1/2)` on
`|S| = 2k`, and `0` otherwise. -/
theorem expect_distAlphaPMF_chi (n k : ℕ) (α : ℝ) (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (5 * Real.exp 1)) (S : Finset (Fin n)) :
    expect (distAlphaPMF n k α hk h2k hα0 hα1) (chi ℝ S) =
      if S = ∅ then 1
      else if S.card = 2 * k then α ^ k * ((n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)))
      else 0 := by
  rw [expect_eq]; simp_rw [distAlphaPMF_apply_toReal, distAlphaFn_eq]
  set c : ℝ := α ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ))
  have hrew :
      ∑ x : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * (1 + c * krawtchoukBar n (2 * k) x) * chi ℝ S x =
        (𝔼 x : Fin n → Bool, chi ℝ S x) +
          c * (𝔼 x : Fin n → Bool, krawtchoukBar n (2 * k) x * chi ℝ S x) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, card_hypercube,
      div_eq_inv_mul, div_eq_inv_mul, ← mul_assoc, mul_comm c, mul_assoc (((2 : ℝ) ^ n)⁻¹),
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by ring
  rw [hrew, expect_chi, ← fourierCoeff_eq_expect', fourierCoeff_krawtchoukBar]
  by_cases hS0 : S = ∅
  · subst hS0; simp [show 0 ≠ 2 * k by omega]
  · simp only [hS0, ↓reduceIte, zero_add]; by_cases hSc : S.card = 2 * k <;> simp [hSc]

/-- **Claim 21 (part 1)**: `distAlphaPMF` is `(2 * k - 1)`-wise uniform. -/
theorem distAlphaPMF_kWiseUniform (n k : ℕ) (α : ℝ) (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (5 * Real.exp 1)) :
    IsKWiseUniform (distAlphaPMF n k α hk h2k hα0 hα1) (2 * k - 1) := by
  intro S hS1 hS2
  rw [expect_distAlphaPMF_chi,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.card_pos.mp hS1).ne_empty,
    ite_eq_right_iff.mpr fun h ↦ by omega, abs_zero]

/-- **Claim 21 (part 2)**: `distAlphaPMF` is `α^k * C(n, 2k)^(-1/2)`-biased. -/
theorem distAlphaPMF_epsBiased (n k : ℕ) (α : ℝ) (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (5 * Real.exp 1)) :
    IsEpsBiased (distAlphaPMF n k α hk h2k hα0 hα1)
      (α ^ k * ((n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  intro S hS1 _
  have hnn : 0 ≤ α ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (pow_nonneg hα0 k) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [expect_distAlphaPMF_chi,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.card_pos.mp hS1).ne_empty]
  split_ifs
  · rw [abs_of_nonneg hnn]
  · rw [abs_zero]; exact hnn

/-- Upper-bounds the bias of `distAlphaPMF` by `(2 * α * k / n) ^ k`. -/
theorem distAlphaPMF_epsBiased_pow {n k : ℕ} {α : ℝ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (5 * Real.exp 1)) :
    IsEpsBiased (distAlphaPMF n k α hk h2k hα0 hα1) ((2 * α * (k : ℝ) / (n : ℝ)) ^ k) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  intro S hS1 hSn
  refine (distAlphaPMF_epsBiased n k α hk h2k hα0 hα1 S hS1 hSn).trans ?_
  have hch_lb : ((n : ℝ) / (2 * (k : ℝ))) ^ (2 * k) ≤ (n.choose (2 * k) : ℝ) := by
    simpa using div_pow_le_choose (by omega : 1 ≤ 2 * k) h2k
  have hinv_le : (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 * (k : ℝ) / (n : ℝ)) ^ k := by
    have hrp := Real.rpow_le_rpow_of_nonpos (by positivity) hch_lb (by norm_num : (-(1 / 2 : ℝ)) ≤
      0)
    refine hrp.trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((2 * k : ℕ) : ℝ) * -(1 / 2 : ℝ) = -((k : ℝ)) by push_cast; ring,
      Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow, inv_div]
  calc α ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ))
      ≤ α ^ k * (2 * (k : ℝ) / (n : ℝ)) ^ k := mul_le_mul_of_nonneg_left hinv_le (pow_nonneg hα0 k)
    _ = (2 * α * (k : ℝ) / (n : ℝ)) ^ k := by rw [← mul_pow]; congr 1; ring

/-- **Claim 21 (part 3)**: `distAlphaPMF` is `(α * e^3 / 2)^k`-close in TV distance to a
`(2 * k)`-wise uniform distribution. -/
theorem distAlphaPMF_close_twoKWiseUniform (n k : ℕ) (α : ℝ) (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (5 * Real.exp 1)) :
    ∃ D' : PMF (Fin n → Bool),
      IsKWiseUniform D' (2 * k) ∧
        tvDist (distAlphaPMF n k α hk h2k hα0 hα1) D' ≤ (α * Real.exp 3 / 2) ^ k := by
  refine ⟨uniformPMF n, fun S hS1 _ ↦ by
    rw [expect_uniformPMF, expect_chi, ite_eq_right_iff.mpr fun h ↦
      absurd h (Finset.card_pos.mp hS1).ne_empty, abs_zero], ?_⟩
  have hch_pos : (0 : ℝ) < (n.choose (2 * k) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h2k)
  have htv : tvDist (distAlphaPMF n k α hk h2k hα0 hα1) (uniformPMF n) ≤ α ^ k / 2 := by
    rw [tvDist_eq]
    have hsum_eq :
        ∑ x : Fin n → Bool,
            |(distAlphaPMF n k α hk h2k hα0 hα1 x).toReal - (uniformPMF n x).toReal| =
          α ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) *
            𝔼 x : Fin n → Bool, |krawtchoukBar n (2 * k) x| := by
      simp_rw [distAlphaPMF_apply_toReal, distAlphaFn_eq, uniformPMF_apply_toReal]
      have hpt : ∀ x : Fin n → Bool,
          |((2 : ℝ) ^ n)⁻¹ *
              (1 + α ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) * krawtchoukBar n (2 * k) x) -
            ((2 : ℝ) ^ n)⁻¹| =
          α ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) *
            (((2 : ℝ) ^ n)⁻¹ * |krawtchoukBar n (2 * k) x|) := fun x ↦ by
        rw [show ((2 : ℝ) ^ n)⁻¹ *
            (1 + α ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) * krawtchoukBar n (2 * k) x) -
            ((2 : ℝ) ^ n)⁻¹ =
            (α ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ n)⁻¹) *
              krawtchoukBar n (2 * k) x by ring,
          abs_mul, abs_of_nonneg (by positivity)]; ring
      simp_rw [hpt, ← Finset.mul_sum, Fintype.expect_eq_sum_div_card, card_hypercube,
        div_eq_inv_mul]
    rw [hsum_eq]
    have hcs : 𝔼 x : Fin n → Bool, |krawtchoukBar n (2 * k) x| ≤
        (n.choose (2 * k) : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n → Bool))
        (fun _ ↦ (1 : ℝ)) (fun x ↦ |krawtchoukBar n (2 * k) x|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        sq_abs] at hsq
      have hN : (0 : ℝ) < (Fintype.card (Fin n → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hEsq : (𝔼 x : Fin n → Bool, |krawtchoukBar n (2 * k) x|) ^ 2 ≤
          (n.choose (2 * k) : ℝ) := by
        rw [← expect_krawtchoukBar_sq n (2 * k), Fintype.expect_eq_sum_div_card,
          Fintype.expect_eq_sum_div_card, div_pow, div_le_div_iff₀ (pow_pos hN 2) hN]
        nlinarith
      have hsr := Real.sqrt_le_sqrt hEsq
      rwa [Real.sqrt_sq (expect_nonneg fun _ _ ↦ abs_nonneg _), Real.sqrt_eq_rpow] at hsr
    have hcancel :
        (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) * (n.choose (2 * k) : ℝ) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hch_pos, neg_add_cancel, Real.rpow_zero]
    calc (1 / 2 : ℝ) * (α ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) *
            𝔼 x : Fin n → Bool, |krawtchoukBar n (2 * k) x|)
        ≤ (1 / 2 : ℝ) * (α ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) *
            (n.choose (2 * k) : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by positivity)) (by norm_num)
      _ = α ^ k / 2 := by rw [mul_assoc (α ^ k), hcancel, mul_one]; ring
  refine htv.trans ?_
  have hpow : (1 : ℝ) ≤ (Real.exp 3 / 2) ^ k :=
    one_le_pow₀ (by linarith [Real.add_one_le_exp (3 : ℝ)])
  calc α ^ k / 2 ≤ α ^ k * 1 := by linarith [pow_nonneg hα0 k]
    _ ≤ α ^ k * (Real.exp 3 / 2) ^ k := mul_le_mul_of_nonneg_left hpow (pow_nonneg hα0 k)
    _ = (α * Real.exp 3 / 2) ^ k := by rw [← mul_pow]; congr 1; ring

/-- **Claim 22**: Adding noise $N_\rho$ to $D_\alpha$ yields $D_{\alpha \rho^2}$. -/
theorem distAlphaPMF_xor_noisePMF (n k : ℕ) (α ρ : ℝ) (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (5 * Real.exp 1)) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    xorPMF (distAlphaPMF n k α hk h2k hα0 hα1) (noisePMF n ρ hρ) =
      distAlphaPMF n k (α * ρ ^ 2) hk h2k (mul_nonneg hα0 (sq_nonneg ρ))
        ((mul_le_of_le_one_right hα0 (by nlinarith [hρ.1, hρ.2])).trans hα1) := by
  refine pmf_eq_of_expect_chi_eq fun S ↦ ?_
  rw [expect_xorPMF_chi, expect_noisePMF_chi, expect_distAlphaPMF_chi, expect_distAlphaPMF_chi]
  by_cases hS0 : S = ∅
  · subst hS0; simp
  · simp only [hS0, ↓reduceIte]
    by_cases hSc : S.card = 2 * k
    · simp only [hSc, ↓reduceIte, mul_pow, ← pow_mul, mul_comm 2 k]; ring
    · simp [hSc]

/-! ### Section 3: Claim 23 (Disproof + Sharp Repair) and Theorem 9 -/

private lemma prob_lt_of_pointwise {n : ℕ} {D₁ D₂ : PMF (Fin n → Bool)}
    {P : (Fin n → Bool) → Prop} [DecidablePred P]
    (hpt : ∀ x, P x → (D₁ x).toReal < (D₂ x).toReal) (hex : ∃ x, P x) :
    prob D₁ P < prob D₂ P := by
  rw [prob_eq_sum, prob_eq_sum]
  refine Finset.sum_lt_sum (fun x _ ↦ ?_) ?_
  · by_cases hx : P x
    · simp only [hx, ↓reduceIte, mul_one]; exact (hpt x hx).le
    · simp only [hx, ↓reduceIte, mul_zero, le_rfl]
  · obtain ⟨x₀, hx₀⟩ := hex
    exact ⟨x₀, mem_univ x₀, by simp only [hx₀, ↓reduceIte, mul_one]; exact hpt x₀ hx₀⟩

private lemma prob_uniform_pos_of_exists {n : ℕ} {P : (Fin n → Bool) → Prop} [DecidablePred P]
    (hex : ∃ x, P x) : 0 < prob (uniformPMF n) P := by
  obtain ⟨x₀, hx₀⟩ := hex
  rw [prob_eq_sum]
  refine Finset.sum_pos' (fun x _ ↦ by
    by_cases hx : P x
    · simp only [hx, ↓reduceIte, mul_one]; exact ENNReal.toReal_nonneg
    · simp only [hx, ↓reduceIte, mul_zero, le_rfl]) ⟨x₀, mem_univ x₀, ?_⟩
  simp only [hx₀, ↓reduceIte, mul_one, uniformPMF_apply_toReal]
  exact inv_pos.mpr (pow_pos zero_lt_two n)

/-- Disproof of the unguarded threshold $t \ge 2\sqrt{kn}$ in Claim 23: at $n = 42, k = 6, t = 32$
(Hamming weight $w = 5$), $t \ge 2\sqrt{kn}$ holds yet $\bar{K}(12, 32) = -467976 < 0$, so
$\Pr[1^\top D_\alpha = t] < \Pr[1^\top U = t](1 + (\alpha t^2 / (4kn))^k)$ for every
$\alpha \in (0, 1/(5e)]$. -/
theorem not_claim23_at_two_sqrt_kn :
    ∃ (n k : ℕ) (t : ℝ) (hk : 1 ≤ k) (h2k : 2 * k ≤ n),
      2 * Real.sqrt ((k : ℝ) * (n : ℝ)) ≤ t ∧
      ∀ (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1 / (5 * Real.exp 1)),
        prob (distAlphaPMF n k α hk h2k hα0.le hα1) (fun x ↦ signSum x = t) <
          prob (uniformPMF n) (fun x ↦ signSum x = t) *
            (1 + (α * t ^ 2 / (4 * (k : ℝ) * (n : ℝ))) ^ k) := by
  refine ⟨42, 6, 32, by omega, by omega, ?_, fun α hα0 hα1 ↦ ?_⟩
  · have hsq : (2 * Real.sqrt (((6 : ℕ) : ℝ) * ((42 : ℕ) : ℝ))) ^ 2 ≤ (32 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (((6 : ℕ) : ℝ) * ((42 : ℕ) : ℝ))]
  · have hkraw_int :
        ∑ j ∈ range 13, (-1 : ℤ) ^ j * (Nat.choose 5 j : ℤ) * (Nat.choose 37 (12 - j) : ℤ) =
          -467976 := by decide
    have hkraw_w5 : ∀ x : Fin 42 → Bool, signSum x = 32 → krawtchoukBar 42 12 x = -467976 := by
      intro x hx
      have hw : hammingWeight x = 5 := by
        have h := signSum_eq_sub_two_mul_hammingWeight x
        rw [hx] at h; norm_num at h
        exact_mod_cast (by linarith : (hammingWeight x : ℝ) = 5)
      rw [krawtchoukBar_eq_choose_mul_realEval, hw, Krawtchouk.realEval_at_nat (by omega)]
      have hch_ne : ((Nat.choose 42 12 : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      rw [← mul_assoc, mul_inv_cancel₀ hch_ne, one_mul]
      have hcast : ((∑ j ∈ range 13,
          (-1 : ℤ) ^ j * (Nat.choose 5 j : ℤ) * (Nat.choose 37 (12 - j) : ℤ) : ℤ) : ℝ) =
          (-467976 : ℝ) := by exact_mod_cast hkraw_int
      push_cast at hcast
      simpa only [show 42 - 5 = 37 by norm_num] using hcast
    have hch_pos : (0 : ℝ) < (Nat.choose 42 12 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hpt_lt : ∀ x : Fin 42 → Bool, signSum x = 32 →
        (distAlphaPMF 42 6 α (by omega) (by omega) hα0.le hα1 x).toReal <
          (uniformPMF 42 x).toReal := fun x hx ↦ by
      rw [distAlphaPMF_apply_toReal, distAlphaFn_eq, uniformPMF_apply_toReal, hkraw_w5 x hx]
      have hpos : 0 < α ^ 6 * ((Nat.choose 42 12 : ℝ) ^ (-(1 / 2 : ℝ))) * 467976 := by positivity
      nlinarith
    have hex : ∃ x : Fin 42 → Bool, signSum x = 32 := by
      refine ⟨BooleanFunction.weightVec 42 5, ?_⟩
      rw [signSum_eq_sub_two_mul_hammingWeight]
      have hwt : hammingWeight (BooleanFunction.weightVec 42 5) = 5 := by
        have h1 : hammingWeight (BooleanFunction.weightVec 42 5) =
            (BooleanFunction.boolSupport (BooleanFunction.weightVec 42 5)).card := by
          rw [hammingWeight_eq]; rfl
        rw [h1]; exact BooleanFunction.card_boolSupport_weightVec_of_le (by omega)
      rw [hwt]; norm_num
    have hprob_lt :
        prob (distAlphaPMF 42 6 α (by omega) (by omega) hα0.le hα1) (fun x ↦ signSum x = 32) <
          prob (uniformPMF 42) (fun x ↦ signSum x = 32) :=
      prob_lt_of_pointwise hpt_lt hex
    have hprob_pos : 0 < prob (uniformPMF 42) (fun x ↦ signSum x = 32) :=
      prob_uniform_pos_of_exists hex
    have hfac_gt : (1 : ℝ) < 1 + (α * (32 : ℝ) ^ 2 / (4 * ((6 : ℕ) : ℝ) * ((42 : ℕ) : ℝ))) ^ 6 := by
      have : (0 : ℝ) < (α * (32 : ℝ) ^ 2 / (4 * ((6 : ℕ) : ℝ) * ((42 : ℕ) : ℝ))) ^ 6 := by
        push_cast; positivity
      linarith
    exact hprob_lt.trans (lt_mul_of_one_lt_right hprob_pos hfac_gt)

private lemma distAlphaFn_ge_uniform_mul {n k : ℕ} {α : ℝ} (hk : 1 ≤ k) (h4k : 4 * k ≤ n)
    (hα0 : 0 ≤ α) (x : Fin n → Bool)
    (ht : 2 * Real.sqrt (2 * (k : ℝ) * ((n : ℝ) - 2 * (k : ℝ))) ≤ signSum x) :
    ((2 : ℝ) ^ n)⁻¹ * (1 + (α * signSum x ^ 2 / (8 * (k : ℝ) * (n : ℝ))) ^ k) ≤
      distAlphaFn n k α x := by
  have h2k : 2 * k ≤ n := by omega
  have hch_pos : (0 : ℝ) < (n.choose (2 * k) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h2k)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have ht0 : 0 < signSum x := by
    have hn2k_pos : (0 : ℝ) < (n : ℝ) - 2 * (k : ℝ) := by
      have : (4 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4k
      linarith
    exact lt_of_lt_of_le
      (mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two hk_pos) hn2k_pos)))
      ht
  have hkraw := krawtchoukBar_ge (by omega : 2 * (2 * k) ≤ n) x (by push_cast; exact ht)
  have hch_lb : ((n : ℝ) / (2 * (k : ℝ))) ^ k ≤ (n.choose (2 * k) : ℝ) ^ (1 / 2 : ℝ) := by
    have hlb := div_pow_le_choose (by omega : 1 ≤ 2 * k) h2k
    push_cast at hlb
    have hrp := Real.rpow_le_rpow (by positivity) hlb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((2 * k : ℕ) : ℝ) * (1 / 2) = (k : ℝ) by push_cast; ring, Real.rpow_natCast] at hrp
  have hch_half : (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) * (n.choose (2 * k) : ℝ) =
      (n.choose (2 * k) : ℝ) ^ (1 / 2 : ℝ) := by
    conv_lhs => arg 2; rw [← Real.rpow_one (n.choose (2 * k) : ℝ)]
    rw [← Real.rpow_add hch_pos]; norm_num
  rw [distAlphaFn_eq]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  calc (α * signSum x ^ 2 / (8 * (k : ℝ) * (n : ℝ))) ^ k
      = α ^ k * ((n : ℝ) / (2 * (k : ℝ))) ^ k * (signSum x / (2 * (n : ℝ))) ^ (2 * k) := by
          rw [pow_mul, ← mul_pow, ← mul_pow]; congr 1; field_simp [hk_pos.ne', hn_pos.ne']; ring
    _ ≤ α ^ k * (n.choose (2 * k) : ℝ) ^ (1 / 2 : ℝ) * (signSum x / (2 * (n : ℝ))) ^ (2 * k) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hch_lb (pow_nonneg hα0 k)) (by positivity)
    _ = α ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) *
          ((n.choose (2 * k) : ℝ) * (signSum x / (2 * (n : ℝ))) ^ (2 * k)) := by
          rw [← hch_half]; ring
    _ ≤ α ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) * krawtchoukBar n (2 * k) x :=
          mul_le_mul_of_nonneg_left hkraw (by positivity)

/-- **Claim 23 (sharp repair)**: For `1 ≤ k`, `4 * k ≤ n`, `α ∈ [0, 1/(5e)]`, and
`t ≥ 2 √(2k(n - 2k))`,
$\Pr[1^\top D_\alpha = t] \ge \Pr[1^\top U = t] \cdot (1 + (\alpha t^2 / (8kn))^k)$. -/
theorem prob_signSum_distAlpha_ge {n k : ℕ} {α t : ℝ} (hk : 1 ≤ k) (h4k : 4 * k ≤ n)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (5 * Real.exp 1))
    (ht : 2 * Real.sqrt (2 * (k : ℝ) * ((n : ℝ) - 2 * (k : ℝ))) ≤ t) :
    prob (distAlphaPMF n k α hk (by omega) hα0 hα1) (fun x ↦ signSum x = t) ≥
      prob (uniformPMF n) (fun x ↦ signSum x = t) *
        (1 + (α * t ^ 2 / (8 * (k : ℝ) * (n : ℝ))) ^ k) := by
  rw [ge_iff_le, prob_eq_sum, prob_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : signSum x = t
  · simp only [hx, ↓reduceIte, mul_one, uniformPMF_apply_toReal, distAlphaPMF_apply_toReal]
    have := distAlphaFn_ge_uniform_mul hk h4k hα0 x (hx ▸ ht)
    rwa [hx] at this
  · simp only [hx, ↓reduceIte, mul_zero, zero_mul, le_rfl]

/-- **Theorem 9 (sharp repair at threshold $2\sqrt{2kn}$)**: There exist universal constants
`c₁, c₂ > 0` such that for all `1 ≤ k` and `16 * k ≤ n`, there is a symmetric `(2k-1)`-wise
uniform `(c₁ k / n)^k`-biased distribution `D` satisfying
$\Pr[1^\top (D \cdot N_\rho) \ge 2\sqrt{2kn}] \ge \Pr[1^\top U \ge 2\sqrt{2kn}] + (c_2 \rho)^{2k}$
for every $\rho \in [0, 1]$. -/
theorem exists_smallBias_threshold_separation :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n k : ℕ, 1 ≤ k → 16 * k ≤ n →
        ∃ D : PMF (Fin n → Bool),
          IsSymmetricDist D ∧
          IsKWiseUniform D (2 * k - 1) ∧
          IsEpsBiased D ((c₁ * (k : ℝ) / (n : ℝ)) ^ k) ∧
          ∀ (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1),
            prob (xorPMF D (noisePMF n ρ hρ))
                (fun x ↦ 2 * Real.sqrt (2 * (k : ℝ) * n) ≤ signSum x) ≥
              prob (uniformPMF n)
                (fun x ↦ 2 * Real.sqrt (2 * (k : ℝ) * n) ≤ signSum x) +
                (c₂ * ρ) ^ (2 * k) := by
  obtain ⟨c_bin, _, htail⟩ := binomial_tail_lower_bound
  set α₀ : ℝ := 1 / (5 * Real.exp 1)
  have hα₀_pos : 0 < α₀ := by positivity
  set c₁ : ℝ := 2 * α₀
  set c₂ : ℝ := Real.sqrt ((2 : ℝ) ^ (-c_bin) * α₀)
  refine ⟨c₁, c₂, by positivity, Real.sqrt_pos.mpr (by positivity), fun n k hk h16k ↦ ?_⟩
  have h2k : 2 * k ≤ n := by omega
  have h4k : 4 * k ≤ n := by omega
  refine ⟨distAlphaPMF n k α₀ hk h2k hα₀_pos.le le_rfl,
    distAlphaPMF_isSymmetricDist n k α₀ hk h2k hα₀_pos.le le_rfl,
    distAlphaPMF_kWiseUniform n k α₀ hk h2k hα₀_pos.le le_rfl,
    distAlphaPMF_epsBiased_pow hk h2k hα₀_pos.le le_rfl, fun ρ hρ ↦ ?_⟩
  rw [distAlphaPMF_xor_noisePMF n k α₀ ρ hk h2k hα₀_pos.le le_rfl hρ, ge_iff_le]
  have hprob_mul :
      prob (uniformPMF n) (fun x ↦ 2 * Real.sqrt (2 * (k : ℝ) * n) ≤ signSum x) *
          (1 + (α₀ * ρ ^ 2) ^ k) ≤
        prob (distAlphaPMF n k (α₀ * ρ ^ 2) hk h2k (mul_nonneg hα₀_pos.le (sq_nonneg ρ))
            ((mul_le_of_le_one_right hα₀_pos.le (by nlinarith [hρ.1, hρ.2])).trans le_rfl))
          (fun x ↦ 2 * Real.sqrt (2 * (k : ℝ) * n) ≤ signSum x) := by
    rw [prob_eq_sum, prob_eq_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hx : 2 * Real.sqrt (2 * (k : ℝ) * n) ≤ signSum x
    · simp only [hx, ↓reduceIte, mul_one, uniformPMF_apply_toReal, distAlphaPMF_apply_toReal]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsqrt_le : 2 * Real.sqrt (2 * (k : ℝ) * ((n : ℝ) - 2 * (k : ℝ))) ≤ signSum x :=
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) zero_le_two).trans hx
      refine le_trans ?_
        (distAlphaFn_ge_uniform_mul hk h4k (mul_nonneg hα₀_pos.le (sq_nonneg ρ)) x hsqrt_le)
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (pow_le_pow_left₀ (by positivity) ?_ k))
        (by positivity)
      have hsq : 8 * (k : ℝ) * (n : ℝ) ≤ signSum x ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hx 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at this; linarith
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    · simp only [hx, ↓reduceIte, mul_zero, zero_mul, le_rfl]
  have hc2_eq : (c₂ * ρ) ^ (2 * k) = (2 : ℝ) ^ (-(c_bin * (k : ℝ))) * (α₀ * ρ ^ 2) ^ k := by
    have h1 : (2 : ℝ) ^ (-(c_bin * (k : ℝ))) = ((2 : ℝ) ^ (-c_bin)) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [h1, pow_mul, mul_pow, Real.sq_sqrt (by positivity), ← mul_pow]; congr 1; ring
  have hmul_le := mul_le_mul_of_nonneg_right (htail n k hk h16k)
    (pow_nonneg (mul_nonneg hα₀_pos.le (sq_nonneg ρ)) k)
  linarith

end Papers.lipics_ccc_2024_18
