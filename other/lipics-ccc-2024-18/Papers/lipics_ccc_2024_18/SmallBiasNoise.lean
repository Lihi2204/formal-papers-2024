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

public import Papers.lipics_ccc_2024_18.BoundedUniformNoise
public import Papers.lipics_ccc_2024_18.Defs
public import Papers.lipics_ccc_2024_18.KrawtchoukBounds
public import Papers.lipics_ccc_2024_18.SmallBiasDistance

import CslibFrontier.Foundations.BooleanAnalysis.Degree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Bias Plus Noise Repairs and Polylog-Block Impossibility (Theorem 7(ii) & Corollary 12)

This module formalizes Section 3 (Theorem 7(ii) disproof, sharp repairs, and sharpness) and
Corollary 12 of Derksen, Ivanov, Lee, and Viola (LIPIcs CCC 2024,
`doi:10.4230/LIPIcs.CCC.2024.18`):

1. **Theorem 7(ii) Disproof & Sharp Repairs**:
   - `not_theorem7_ii_unguarded`: disproves the unguarded literal Theorem 7(ii) for all
     constants `c₁, c₂ > 0`.
   - `epsBiased_noise_fools_symmetric_of_rho_ge`: proves the `11 * (e * ρ) ^ (k / 2)` bound
     under the sharp guard `ρ = 0 ∨ (4k / n)^3 ≤ ρ` via Lemma 8 + Theorem 7(i).
   - `epsBiased_noise_fools_symmetric_of_rho_mul_sqrt_le` and
     `epsBiased_noise_fools_symmetric_all_rho`: sharp small-`ρ` and unconditional bounds, plus
     `not_epsBiased_all_rho_linear_sqrt` showing the linear-in-`√n` error fails at `k = n / 4`.
2. **Corollary 12 Polylog-Block Impossibility** (`polylog_block_symmetric_advantage_le`): rules out
   inverse-polylogarithmic per-block advantage on `≤ (log n)^A`-bit blocks at bias
   `n^(-c_ρ * log log n)`.
-/

public section

namespace Papers.lipics_ccc_2024_18

open Cslib Cslib.BitString Finset PaperLib.BooleanFunction
open scoped BigOperators ENNReal

private lemma expect_eq_sum {n : ℕ} (D : PMF (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) :
    expect D f = ∑ x : Fin n → Bool, (D x).toReal * f x := rfl

private lemma tvDist_eq_sum {n : ℕ} (D₁ D₂ : PMF (Fin n → Bool)) :
    tvDist D₁ D₂ = (1 / 2 : ℝ) * ∑ x : Fin n → Bool, |(D₁ x).toReal - (D₂ x).toReal| := rfl

private lemma fools_iff {n : ℕ} (D : PMF (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) (δ : ℝ) :
    Fools D f δ ↔ |expect (uniformPMF n) f - expect D f| ≤ δ := Iff.rfl

private lemma signSum_eq {n : ℕ} (x : Fin n → Bool) :
    signSum x = ∑ i : Fin n, signVal (x i) := rfl

private lemma krawtchoukBar_eq {n k : ℕ} (x : Fin n → Bool) :
    krawtchoukBar n k x = ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, chi ℝ S x := rfl

private lemma expect_xorPMF_noise_zero {n : ℕ} (D : PMF (Fin n → Bool))
    (h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1) (f : (Fin n → Bool) → ℝ) :
    expect (xorPMF D (noisePMF n 0 h0)) f = expect (uniformPMF n) f := by
  rw [expect_xorPMF_noise]
  have hpt : ∀ x : Fin n → Bool, noiseOp 0 f x = expect (uniformPMF n) f := fun x ↦ by
    change biasedExpect 0 (fun y ↦ f (x + y)) = _
    rw [biasedExpect_zero, expect_uniformPMF]
    exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl
  rw [expect_eq_sum]
  simp_rw [hpt, ← Finset.sum_mul, sum_pmf_toReal, one_mul]

private lemma isKWiseUniform_xorPMF_noise {n k : ℕ} {D : PMF (Fin n → Bool)}
    (hD : IsKWiseUniform D k) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    IsKWiseUniform (xorPMF D (noisePMF n ρ hρ)) k := by
  intro S hS1 hSk
  have h0 := hD S hS1 hSk
  rw [abs_nonpos_iff] at h0
  rw [expect_xorPMF_chi, h0, zero_mul, abs_zero]

private lemma expect_eq_uniform_of_mem_lowDegree {n k : ℕ} {D : PMF (Fin n → Bool)}
    (hD : IsKWiseUniform D k) {g : (Fin n → Bool) → ℝ} (hg : g ∈ lowDegree ℝ (Fin n) k) :
    expect D g = expect (uniformPMF n) g := by
  rw [expect_eq_sum_fourierCoeff, expect_eq_sum_fourierCoeff]
  refine sum_congr rfl fun S _ ↦ ?_
  by_cases hS0 : S = ∅
  · subst hS0
    have hchi : chi ℝ (∅ : Finset (Fin n)) = fun _ ↦ 1 := funext chi_empty
    rw [hchi, expect_const, expect_const]
  · by_cases hSk : S.card ≤ k
    · have h0 := hD S (card_pos.mpr (nonempty_iff_ne_empty.mpr hS0)) hSk
      rw [abs_nonpos_iff] at h0
      rw [h0, expect_uniformPMF, expect_chi, ite_eq_right_iff.mpr fun h ↦ absurd h hS0, mul_zero]
    · rw [fourierCoeff_eq_zero_of_mem_lowDegree hg (not_le.mp hSk), zero_mul, zero_mul]

private lemma exp_one_gt_two_point_seven : (2.7 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private lemma exp_one_lt_two_point_seventy_two : Real.exp 1 < (2.72 : ℝ) := by
  linarith [Real.exp_one_lt_d9]

/-! ### 1. Theorem 7(ii): Disproof of the Unguarded Statement and Sharp Repairs -/

private lemma tvDist_xorPMF_noise_le {n : ℕ} (D₁ D₂ : PMF (Fin n → Bool)) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    tvDist (xorPMF D₁ (noisePMF n ρ hρ)) (xorPMF D₂ (noisePMF n ρ hρ)) ≤ tvDist D₁ D₂ := by
  set N := noisePMF n ρ hρ
  have hbool_inv : ∀ a b c : Bool, a + b = c → b = a + c := by decide
  have hbool_inv2 : ∀ a c : Bool, a + (a + c) = c := by decide
  have hval : ∀ (D : PMF (Fin n → Bool)) (z : Fin n → Bool),
      (xorPMF D N z).toReal = ∑ x : Fin n → Bool, (D x).toReal * (N (x + z)).toReal := by
    intro D z
    have h1 : (xorPMF D N z).toReal =
        expect (xorPMF D N) (fun w ↦ if w = z then 1 else 0) := by
      rw [expect_eq_sum]; simp
    rw [h1, expect_xorPMF, expect_eq_sum]
    refine sum_congr rfl fun x _ ↦ congrArg ((D x).toReal * ·) ?_
    rw [expect_eq_sum]
    have hinv : ∀ y : Fin n → Bool, (x + y = z) ↔ (y = x + z) := fun y ↦ by
      constructor
      · intro h; ext i; exact hbool_inv (x i) (y i) (z i) (congrFun h i)
      · intro h; subst h; ext i; exact hbool_inv2 (x i) (z i)
    rw [Finset.sum_eq_single (x + z)]
    · simp [(hinv (x + z)).mpr rfl]
    · intro y _ hy
      have hne : x + y ≠ z := fun h ↦ hy ((hinv y).mp h)
      simp [hne]
    · intro h; exact absurd (mem_univ _) h
  rw [tvDist_eq_sum, tvDist_eq_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ z : Fin n → Bool, |(xorPMF D₁ N z).toReal - (xorPMF D₂ N z).toReal|
      = ∑ z : Fin n → Bool, |∑ x : Fin n → Bool, ((D₁ x).toReal - (D₂ x).toReal) *
          (N (x + z)).toReal| := sum_congr rfl fun z _ ↦ by
          rw [hval D₁ z, hval D₂ z, ← Finset.sum_sub_distrib]
          congr 1; exact sum_congr rfl fun x _ ↦ by ring
    _ ≤ ∑ z : Fin n → Bool, ∑ x : Fin n → Bool,
          |(D₁ x).toReal - (D₂ x).toReal| * (N (x + z)).toReal :=
        sum_le_sum fun z _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ ↦ by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
    _ = ∑ x : Fin n → Bool, |(D₁ x).toReal - (D₂ x).toReal| *
          ∑ z : Fin n → Bool, (N (x + z)).toReal := by
        rw [Finset.sum_comm]
        exact sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ x : Fin n → Bool, |(D₁ x).toReal - (D₂ x).toReal| := by
        refine sum_congr rfl fun x _ ↦ ?_
        have hsum : ∑ z : Fin n → Bool, (N (x + z)).toReal = 1 :=
          (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl).trans (sum_pmf_toReal N)
        rw [hsum, mul_one]

private lemma expect_xorPMF_noise_mul {n : ℕ} (D : PMF (Fin n → Bool)) {ρ₁ ρ₂ : ℝ}
    (h₁ : ρ₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : ρ₂ ∈ Set.Icc (0 : ℝ) 1)
    (h₁₂ : ρ₁ * ρ₂ ∈ Set.Icc (0 : ℝ) 1) (f : (Fin n → Bool) → ℝ) :
    expect (xorPMF (xorPMF D (noisePMF n ρ₁ h₁)) (noisePMF n ρ₂ h₂)) f =
      expect (xorPMF D (noisePMF n (ρ₁ * ρ₂) h₁₂)) f := by
  rw [expect_eq_sum_fourierCoeff, expect_eq_sum_fourierCoeff]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [expect_xorPMF_chi, expect_xorPMF_chi, expect_xorPMF_chi, expect_noisePMF_chi,
    expect_noisePMF_chi, expect_noisePMF_chi, mul_assoc, ← mul_pow]

/-- **Disproof of unguarded Theorem 7(ii)**: for any constants `c₁, c₂ > 0`, there exist `n, k`
with `1 ≤ k`, `4 * k ≤ n`, `ρ ∈ [0, 1]`, a symmetric `(c₁ * k / n)^(4 * k)`-biased distribution
`D`, and a bounded symmetric test `f` such that `D · N_ρ` fails to `c₂ (e ρ)^(k/2)`-fool `f`. -/
theorem not_theorem7_ii_unguarded {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ (n k : ℕ) (_ : 1 ≤ k) (_ : 4 * k ≤ n) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
      (D : PMF (Fin n → Bool)) (f : (Fin n → Bool) → ℝ),
      IsSymmetricDist D ∧ IsEpsBiased D ((c₁ * (k : ℝ) / n) ^ (4 * k)) ∧
        BooleanFunction.IsSymmetric f ∧ (∀ x, |f x| ≤ 1) ∧
        ¬ Fools (xorPMF D (noisePMF n ρ hρ)) f (c₂ * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2)) := by
  let k : ℕ := 4
  let n : ℕ := max 16 (Nat.ceil ((4 * c₁) ^ 2) + 1)
  have hn16 : 16 ≤ n := le_max_left _ _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ceil : (4 * c₁) ^ 2 ≤ (n : ℝ) := by
    have h1 : (Nat.ceil ((4 * c₁) ^ 2) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right 16 _))
    exact (Nat.le_ceil _).trans h1
  let ε : ℝ := (c₁ * (k : ℝ) / n) ^ (4 * k)
  have hε_pos : 0 < ε := by positivity
  have hnε_le1 : (n : ℝ) * ε ≤ 1 := by
    have hsq : (c₁ * (k : ℝ) / n) ^ 2 ≤ 1 / (n : ℝ) := by
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
      have h4k : (c₁ * (k : ℝ)) ^ 2 = (4 * c₁) ^ 2 := by dsimp only [k]; norm_num; ring
      rw [h4k, one_mul, sq]
      simpa [sq] using mul_le_mul_of_nonneg_right hn_ceil hn_pos.le
    have hε_le : ε ≤ (1 / (n : ℝ)) ^ 8 := by
      have heq : ε = ((c₁ * (k : ℝ) / n) ^ 2) ^ 8 := by dsimp only [ε, k]; ring
      rw [heq]
      exact pow_le_pow_left₀ (sq_nonneg _) hsq 8
    calc (n : ℝ) * ε ≤ (n : ℝ) * (1 / (n : ℝ)) ^ 8 :=
          mul_le_mul_of_nonneg_left hε_le hn_pos.le
      _ = 1 / (n : ℝ) ^ 7 := by field_simp [hn_pos.ne']
      _ ≤ 1 := (div_le_one (pow_pos hn_pos 7)).mpr (one_le_pow₀ (by
          exact_mod_cast (by omega : 1 ≤ n)))
  let fD : (Fin n → Bool) → ℝ := fun x ↦ ((2 : ℝ) ^ n)⁻¹ * (1 + ε * signSum x)
  have hfD_nn : ∀ x, 0 ≤ fD x := fun x ↦ by
    have h1 : -((n : ℝ) * ε) ≤ ε * signSum x := by
      have h := (abs_le.mp (abs_signSum_le x)).1
      nlinarith [hε_pos]
    have h2 : 0 ≤ 1 + ε * signSum x := by linarith
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) n)) h2
  have hsum_sign : ∑ x : Fin n → Bool, signSum x = 0 := by
    have hsum_chi : signSum = ∑ i : Fin n, chi ℝ ({i} : Finset (Fin n)) := funext fun x ↦ by
      rw [signSum_eq]; simp only [Finset.sum_apply, chi_singleton]
    rw [hsum_chi]
    simp_rw [Finset.sum_apply]
    rw [Finset.sum_comm]
    refine sum_eq_zero fun i _ ↦ ?_
    rw [sum_chi, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.singleton_ne_empty i)]
  have hfD_sum : ∑ x : Fin n → Bool, fD x = 1 := by
    dsimp only [fD]
    rw [← Finset.mul_sum]
    have hsum1 : ∑ x : Fin n → Bool, (1 + ε * signSum x) = (2 : ℝ) ^ n := by
      rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
        hsum_sign, mul_zero, add_zero]
      norm_cast
    rw [hsum1]
    exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num))
  let D : PMF (Fin n → Bool) := PMF.ofFintype (fun x ↦ ENNReal.ofReal (fD x)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hfD_nn x), hfD_sum, ENNReal.ofReal_one]
  have hD_toReal : ∀ x, (D x).toReal = fD x := fun x ↦ by
    simp [D, ENNReal.toReal_ofReal (hfD_nn x)]
  have hsign_sym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool), signSum (x ∘ σ) = signSum x := by
    intro σ x
    rw [signSum_eq, signSum_eq]
    exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl
  have hD_sym : IsSymmetricDist D := fun σ x ↦ by
    refine (ENNReal.toReal_eq_toReal_iff' (D.apply_ne_top _) (D.apply_ne_top _)).mp ?_
    rw [hD_toReal, hD_toReal]
    dsimp only [fD]
    rw [hsign_sym]
  have hD_exp : ∀ S : Finset (Fin n), 0 < S.card →
      expect D (chi ℝ S) = if S.card = 1 then ε else 0 := fun S hS ↦ by
    rw [expect_eq_sum]
    simp_rw [hD_toReal, fD]
    have hE : (∑ x : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * (1 + ε * signSum x) * chi ℝ S x) =
        𝔼 x : Fin n → Bool, (1 + ε * signSum x) * chi ℝ S x := by
      rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast
      exact sum_congr rfl fun x _ ↦ by ring
    rw [hE]
    have hsign_chi : (fun x : Fin n → Bool ↦ (1 + ε * signSum x) * chi ℝ S x) =
        fun x ↦ chi ℝ S x + ε * ∑ i : Fin n, chi ℝ {i} x * chi ℝ S x := funext fun x ↦ by
      have hs : signSum x = ∑ i : Fin n, chi ℝ {i} x := by
        rw [signSum_eq]; exact sum_congr rfl fun i _ ↦ (chi_singleton i x).symm
      rw [hs, add_mul, one_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    rw [hsign_chi, expect_add_distrib, expect_chi,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.card_pos.mp hS).ne_empty),
      zero_add, ← mul_expect, expect_sum_comm]
    have hsum_eq : ∑ i : Fin n, 𝔼 x : Fin n → Bool, chi ℝ {i} x * chi ℝ S x =
        if S.card = 1 then 1 else 0 := by
      simp_rw [expect_chi_mul_chi]
      split_ifs with h1
      · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp h1
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro j _ hj; simp [Finset.singleton_injective.ne hj]
        · intro h; exact absurd (mem_univ i₀) h
      · refine sum_eq_zero fun i _ ↦ ?_
        rw [ite_eq_right_iff]
        intro h; exact absurd (h ▸ Finset.card_singleton i) h1
    rw [hsum_eq]
    split_ifs <;> ring
  have hD_bias : IsEpsBiased D ε := fun S hS _ ↦ by
    rw [hD_exp S hS]
    split_ifs <;> simp [abs_of_pos hε_pos, hε_pos.le]
  let f : (Fin n → Bool) → ℝ := fun x ↦ signSum x / (n : ℝ)
  have hf_sym : BooleanFunction.IsSymmetric f := fun σ x ↦ by
    dsimp only [f]; rw [hsign_sym]
  have hf1 : ∀ x, |f x| ≤ 1 := fun x ↦ by
    dsimp only [f]
    rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos]
    exact abs_signSum_le x
  let ρ : ℝ := min (1 / 2 : ℝ) (ε / (2 * c₂ * Real.exp 1 ^ 2))
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ_le1 : ρ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hρ : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ_pos.le, hρ_le1⟩
  refine ⟨n, k, by norm_num [k], by dsimp only [k]; omega, ρ, hρ, D, f, hD_sym, hD_bias,
    hf_sym, hf1, ?_⟩
  rw [fools_iff, not_le]
  have hf_unif : expect (uniformPMF n) f = 0 := by
    rw [expect_uniformPMF, Fintype.expect_eq_sum_div_card]
    have hsum0 : ∑ x : Fin n → Bool, f x = 0 := by
      dsimp only [f]
      rw [← Finset.sum_div, hsum_sign, zero_div]
    rw [hsum0, zero_div]
  have hf_xor : expect (xorPMF D (noisePMF n ρ hρ)) f = ρ * ε := by
    have hfc : ∀ x : Fin n → Bool, f x = ∑ i : Fin n, (n : ℝ)⁻¹ * chi ℝ {i} x := fun x ↦ by
      dsimp only [f]
      rw [signSum_eq, div_eq_inv_mul, Finset.mul_sum]
      exact sum_congr rfl fun i _ ↦ by rw [chi_singleton]
    rw [expect_eq_sum_fourierCoeff]
    have hf_coeff : ∀ S : Finset (Fin n),
        fourierCoeff f S = if S.card = 1 then (n : ℝ)⁻¹ else 0 := fun S ↦ by
      have heq : f = fun x ↦ ∑ T : Finset (Fin n),
          (if T.card = 1 then (n : ℝ)⁻¹ else 0) * chi ℝ T x := funext fun x ↦ by
        rw [hfc x]
        symm
        calc ∑ T : Finset (Fin n), (if T.card = 1 then (n : ℝ)⁻¹ else 0) * chi ℝ T x
            = ∑ T ∈ univ.filter (fun T : Finset (Fin n) ↦ T.card = 1),
                (n : ℝ)⁻¹ * chi ℝ T x := by
              simp_rw [ite_mul, zero_mul]
              rw [← Finset.sum_filter]
          _ = ∑ i : Fin n, (n : ℝ)⁻¹ * chi ℝ {i} x := by
              refine (Finset.sum_bij (fun i _ ↦ ({i} : Finset (Fin n))) (fun i _ ↦ by simp)
                (fun _ _ _ _ h ↦ Finset.singleton_injective h) (fun T hT ↦ ?_)
                (fun _ _ ↦ rfl)).symm
              obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (mem_filter.mp hT).2
              exact ⟨i, mem_univ i, rfl⟩
      rw [heq, fourierCoeff_sum_mul_chi]
    simp_rw [hf_coeff, expect_xorPMF_chi, expect_noisePMF_chi]
    have hsum1 : ∑ S : Finset (Fin n),
        (if S.card = 1 then (n : ℝ)⁻¹ else 0) * (expect D (chi ℝ S) * ρ ^ S.card) =
        ∑ _S ∈ univ.filter (fun S : Finset (Fin n) ↦ S.card = 1),
          (n : ℝ)⁻¹ * (ε * ρ) := by
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine sum_congr rfl fun S hS ↦ ?_
      have h1 : S.card = 1 := (mem_filter.mp hS).2
      rw [hD_exp S (by omega), ite_eq_left_iff.mpr fun h ↦ absurd h1 h, h1, pow_one]
    rw [hsum1, sum_const]
    have hcard : (univ.filter (fun S : Finset (Fin n) ↦ S.card = 1)).card = n := by
      have hfilt : univ.filter (fun S : Finset (Fin n) ↦ S.card = 1) =
          (univ : Finset (Fin n)).powersetCard 1 := by ext S; simp
      rw [hfilt, card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_one_right]
    rw [hcard, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  rw [hf_unif, hf_xor, zero_sub, abs_neg, abs_of_pos (mul_pos hρ_pos hε_pos)]
  have hrhs_eq : c₂ * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) = c₂ * Real.exp 1 ^ 2 * ρ ^ 2 := by
    rw [show (k : ℝ) / 2 = (2 : ℕ) by dsimp only [k]; norm_num, Real.rpow_natCast, mul_pow]
    ring
  rw [hrhs_eq]
  have hle_half : c₂ * Real.exp 1 ^ 2 * ρ ≤ ε / 2 := by
    have hm := min_le_right (1 / 2 : ℝ) (ε / (2 * c₂ * Real.exp 1 ^ 2))
    have hpos : 0 < 2 * c₂ * Real.exp 1 ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hm hpos.le
    rw [mul_div_cancel₀ _ hpos.ne'] at h1
    change 2 * c₂ * Real.exp 1 ^ 2 * ρ ≤ ε at h1
    linarith
  nlinarith [hρ_pos, hε_pos]

/-- **Sharp repair of Theorem 7(ii)** under the sharp guard $\rho = 0 \lor (4k/n)^3 \le \rho$:
any $(c k / n)^{4k}$-biased distribution (with $c = 1 / (2 e)$) $11(e\rho)^{k/2}$-fools
every bounded symmetric function. -/
theorem epsBiased_noise_fools_symmetric_of_rho_ge {n k : ℕ} (hk1 : 1 ≤ k) (hkn : 4 * k ≤ n)
    {D : PMF (Fin n → Bool)} {f : (Fin n → Bool) → ℝ} {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hD : IsEpsBiased D (((1 / (2 * Real.exp 1)) * (k : ℝ) / n) ^ (4 * k)))
    (hf : BooleanFunction.IsSymmetric f) (hf1 : ∀ x, |f x| ≤ 1)
    (hguard : ρ = 0 ∨ (4 * (k : ℝ) / n) ^ 3 ≤ ρ) :
    Fools (xorPMF D (noisePMF n ρ hρ)) f (11 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2)) := by
  rw [fools_iff]
  set c : ℝ := 1 / (2 * Real.exp 1)
  set ε : ℝ := (c * (k : ℝ) / n) ^ (4 * k)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hε_nn : 0 ≤ ε := by positivity
  rcases hguard with rfl | hρ_ge
  · rw [expect_xorPMF_noise_zero, sub_self, abs_zero]; positivity
  have hρ_pos : 0 < ρ := by
    have hpos : (0 : ℝ) < (4 * (k : ℝ) / n) ^ 3 := by positivity
    linarith
  rcases le_or_gt (1 / Real.exp 3) ρ with hρe3 | hρe3
  · have hD2k : IsEpsKBiased D ε (2 * k) := fun S hS1 hSk ↦
      hD S hS1 (hSk.trans (by omega))
    obtain ⟨D', hD'_kw, hD'_tv⟩ := exists_kWiseUniform_tvDist_le (by omega : 1 ≤ 2 * k)
      (by omega : 2 * k ≤ n) hε_nn hD2k
    have htv_noise := tvDist_xorPMF_noise_le D D' hρ
    have h2tv : 2 * tvDist (xorPMF D (noisePMF n ρ hρ)) (xorPMF D' (noisePMF n ρ hρ)) ≤
        (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
      have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have hbase_eq : (Real.exp 3 * (n : ℝ) / ((2 * k : ℕ) : ℝ)) * (c * (k : ℝ) / n) ^ 4 =
          ((k : ℝ) / n) ^ 3 / (32 * Real.exp 1) := by
        push_cast; simp only [c]; rw [he3]; field_simp [(Real.exp_pos 1).ne']; ring
      have hkn_le : (k : ℝ) / n ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4)]
        exact_mod_cast (by omega : k * 4 ≤ 1 * n)
      have hterm_le : (Real.exp 3 * (n : ℝ) / ((2 * k : ℕ) : ℝ)) * (c * (k : ℝ) / n) ^ 4 ≤
          1 / (2048 * Real.exp 1) := by
        rw [hbase_eq]
        have hpow3 : ((k : ℝ) / n) ^ 3 ≤ (1 / 4 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hkn_le 3
        calc ((k : ℝ) / n) ^ 3 / (32 * Real.exp 1)
            ≤ (1 / 4 : ℝ) ^ 3 / (32 * Real.exp 1) :=
              div_le_div_of_nonneg_right hpow3 (by positivity)
          _ = 1 / (2048 * Real.exp 1) := by ring
      have hpow_eq : (Real.exp 3 * (n : ℝ) / ((2 * k : ℕ) : ℝ)) ^ (((2 * k : ℕ) : ℝ) / 2) * ε =
          ((Real.exp 3 * (n : ℝ) / ((2 * k : ℕ) : ℝ)) * (c * (k : ℝ) / n) ^ 4) ^ k := by
        push_cast; dsimp only [ε]
        rw [show 2 * (k : ℝ) / 2 = (k : ℝ) by ring, Real.rpow_natCast, mul_pow,
          ← pow_mul, mul_comm 4 k, pow_mul]
      have htv_le : tvDist D D' ≤ (1 / (2048 * Real.exp 1)) ^ k := by
        refine hD'_tv.trans ?_
        rw [hpow_eq]
        exact pow_le_pow_left₀ (by positivity) hterm_le k
      have hrhs_ge : (Real.exp 1)⁻¹ ^ k ≤ (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
        have h1 : (Real.exp 1)⁻¹ ^ (2 : ℝ) ≤ Real.exp 1 * ρ := by
          have hex3 : (Real.exp 1) ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
          rw [Real.rpow_two, ← one_div, div_pow, one_pow]
          calc (1 : ℝ) / Real.exp 1 ^ 2
              = Real.exp 1 / Real.exp 3 := by rw [← hex3]; field_simp
            _ = Real.exp 1 * (1 / Real.exp 3) := by ring
            _ ≤ Real.exp 1 * ρ := mul_le_mul_of_nonneg_left hρe3 (Real.exp_pos 1).le
        have hpow := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)
        rwa [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
          Real.rpow_natCast] at hpow
      have h2le : 2 * (1 / (2048 * Real.exp 1)) ^ k ≤ (Real.exp 1)⁻¹ ^ k := by
        have hpow_le : (1 / (2048 * Real.exp 1)) ^ k ≤ (1 / 2 : ℝ) * (Real.exp 1)⁻¹ ^ k := by
          have heq : (1 / (2048 * Real.exp 1)) ^ k = (1 / 2048 : ℝ) ^ k * (Real.exp 1)⁻¹ ^ k := by
            rw [← mul_pow]; congr 1; ring
          rw [heq]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (1 / 2048 : ℝ) ^ k ≤ (1 / 2048 : ℝ) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
            _ ≤ 1 / 2 := by norm_num
        linarith
      calc 2 * tvDist (xorPMF D (noisePMF n ρ hρ)) (xorPMF D' (noisePMF n ρ hρ))
          ≤ 2 * tvDist D D' := mul_le_mul_of_nonneg_left htv_noise (by norm_num)
        _ ≤ 2 * (1 / (2048 * Real.exp 1)) ^ k := mul_le_mul_of_nonneg_left htv_le (by norm_num)
        _ ≤ (Real.exp 1)⁻¹ ^ k := h2le
        _ ≤ (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := hrhs_ge
    have h7i := (fools_iff _ _ _).mp (kWiseUniform_noise_fools_symmetric hρ hD'_kw hf hf1)
    have htv_exp := abs_expect_sub_le_two_mul_tvDist (xorPMF D (noisePMF n ρ hρ))
      (xorPMF D' (noisePMF n ρ hρ)) hf1
    have htri := abs_sub_le (expect (uniformPMF n) f)
      (expect (xorPMF D' (noisePMF n ρ hρ)) f) (expect (xorPMF D (noisePMF n ρ hρ)) f)
    rw [abs_sub_comm (expect (xorPMF D' (noisePMF n ρ hρ)) f)
      (expect (xorPMF D (noisePMF n ρ hρ)) f)] at htri
    linarith
  · set ρ₁ : ℝ := ρ ^ (1 / 3 : ℝ)
    set ρ₂ : ℝ := ρ ^ (2 / 3 : ℝ)
    have hρ₁_pos : 0 < ρ₁ := Real.rpow_pos_of_pos hρ_pos _
    have hρ₂_pos : 0 < ρ₂ := Real.rpow_pos_of_pos hρ_pos _
    have hρ₁_le1 : ρ₁ ≤ 1 := Real.rpow_le_one hρ_pos.le hρ.2 (by norm_num)
    have hρ₂_le1 : ρ₂ ≤ 1 := Real.rpow_le_one hρ_pos.le hρ.2 (by norm_num)
    have hρ₁ : ρ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ₁_pos.le, hρ₁_le1⟩
    have hρ₂ : ρ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ₂_pos.le, hρ₂_le1⟩
    have hρ_mul : ρ₁ * ρ₂ = ρ := by
      dsimp only [ρ₁, ρ₂]; rw [← Real.rpow_add hρ_pos]; norm_num
    have hguard1 : ρ₁ = 0 ∨ ((4 * k : ℕ) : ℝ) ≤ ρ₁ * n := by
      right
      have hcube : (4 * (k : ℝ) / n) ≤ ρ₁ := by
        have hp := Real.rpow_le_rpow (by positivity) hρ_ge (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show (3 : ℕ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
      push_cast; rwa [div_le_iff₀ hn_pos] at hcube
    have hD4k : IsEpsKBiased D ε (4 * k) := fun S hS1 hSk ↦ hD S hS1 (hSk.trans hkn)
    obtain ⟨D', hD'_kw, hD'_tv⟩ := exists_kWiseUniform_noise_tvDist_le (by omega : 1 ≤ 4 * k)
      hkn hε_nn hρ₁ hD4k hguard1
    have htv_noise := tvDist_xorPMF_noise_le (xorPMF D (noisePMF n ρ₁ hρ₁)) D' hρ₂
    have h2tv : 2 * tvDist (xorPMF (xorPMF D (noisePMF n ρ₁ hρ₁)) (noisePMF n ρ₂ hρ₂))
        (xorPMF D' (noisePMF n ρ₂ hρ₂)) ≤ (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
      have hkn_le : (k : ℝ) / n ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4)]
        exact_mod_cast (by omega : k * 4 ≤ 1 * n)
      have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have hbase_eq : (Real.exp 3 * ρ₁ * (n : ℝ) / ((4 * k : ℕ) : ℝ)) * (c * (k : ℝ) / n) ^ 2 =
          (Real.exp 1 / 16) * ((k : ℝ) / n) * ρ₁ := by
        push_cast; simp only [c]; rw [he3]; field_simp [(Real.exp_pos 1).ne']; ring
      have hbase_le : (Real.exp 3 * ρ₁ * (n : ℝ) / ((4 * k : ℕ) : ℝ)) * (c * (k : ℝ) / n) ^ 2 ≤
          (Real.exp 1 / 64) * ρ₁ := by
        rw [hbase_eq]
        have h1 : (Real.exp 1 / 16) * ((k : ℝ) / n) ≤ Real.exp 1 / 64 := by
          nlinarith [Real.exp_pos 1, hkn_le]
        exact mul_le_mul_of_nonneg_right h1 hρ₁_pos.le
      have hpow_eq : (Real.exp 3 * ρ₁ * (n : ℝ) / ((4 * k : ℕ) : ℝ)) ^ (((4 * k : ℕ) : ℝ) / 2) *
          ε = ((Real.exp 3 * ρ₁ * (n : ℝ) / ((4 * k : ℕ) : ℝ)) *
            (c * (k : ℝ) / n) ^ 2) ^ (2 * k) := by
        push_cast; dsimp only [ε]
        rw [show 4 * (k : ℝ) / 2 = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
          mul_pow, ← pow_mul, show 2 * (2 * k) = 4 * k by ring]
      have hρ₁_pow : ρ₁ ^ (2 * k) ≤ ρ ^ ((k : ℝ) / 2) := by
        rw [← Real.rpow_natCast ρ₁ (2 * k)]
        dsimp only [ρ₁]
        rw [← Real.rpow_mul hρ_pos.le]
        refine Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ.2 ?_
        push_cast; linarith
      have he64 : 2 * (Real.exp 1 / 64) ^ (2 * k) ≤ (Real.exp 1) ^ ((k : ℝ) / 2) := by
        have h1 : Real.exp 1 / 64 ≤ 1 / 2 := by linarith [exp_one_lt_two_point_seventy_two]
        have h2 : (Real.exp 1 / 64) ^ (2 * k) ≤ (1 / 2 : ℝ) ^ (2 * 1) :=
          (pow_le_pow_left₀ (by positivity) h1 (2 * k)).trans
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 * 1 ≤ 2 * k))
        have h3 : (1 : ℝ) ≤ (Real.exp 1) ^ ((k : ℝ) / 2) :=
          Real.one_le_rpow (by linarith [exp_one_gt_two_point_seven]) (by positivity)
        linarith
      calc 2 * tvDist (xorPMF (xorPMF D (noisePMF n ρ₁ hρ₁)) (noisePMF n ρ₂ hρ₂))
            (xorPMF D' (noisePMF n ρ₂ hρ₂))
          ≤ 2 * tvDist (xorPMF D (noisePMF n ρ₁ hρ₁)) D' :=
            mul_le_mul_of_nonneg_left htv_noise (by norm_num)
        _ ≤ 2 * ((Real.exp 3 * ρ₁ * (n : ℝ) / ((4 * k : ℕ) : ℝ)) ^ (((4 * k : ℕ) : ℝ) / 2) *
              ε) := mul_le_mul_of_nonneg_left hD'_tv (by norm_num)
        _ ≤ 2 * ((Real.exp 1 / 64) * ρ₁) ^ (2 * k) := by
            rw [hpow_eq]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_le (2 * k))
              (by norm_num)
        _ = (2 * (Real.exp 1 / 64) ^ (2 * k)) * ρ₁ ^ (2 * k) := by rw [mul_pow]; ring
        _ ≤ (Real.exp 1) ^ ((k : ℝ) / 2) * ρ ^ ((k : ℝ) / 2) :=
            mul_le_mul he64 hρ₁_pow (by positivity) (by positivity)
        _ = (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) :=
            (Real.mul_rpow (Real.exp_pos 1).le hρ_pos.le).symm
    have hD'_2k : IsKWiseUniform D' (2 * (2 * k)) := fun S hS1 hSk ↦
      hD'_kw S hS1 (by omega)
    have h7i := (fools_iff _ _ _).mp (kWiseUniform_noise_fools_symmetric hρ₂ hD'_2k hf hf1)
    have h7i' : |expect (uniformPMF n) f - expect (xorPMF D' (noisePMF n ρ₂ hρ₂)) f| ≤
        10 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) := by
      refine h7i.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have hpow_eq : (Real.exp 1 * ρ₂) ^ (((2 * k : ℕ) : ℝ) / 2) =
          (Real.exp 1 ^ 2 * ρ ^ (4 / 3 : ℝ)) ^ ((k : ℝ) / 2) := by
        push_cast
        rw [show 2 * (k : ℝ) / 2 = (k : ℝ) by ring]
        have h1 : Real.exp 1 * ρ₂ = (Real.exp 1 ^ 2 * ρ ^ (4 / 3 : ℝ)) ^ (1 / 2 : ℝ) := by
          dsimp only [ρ₂]
          rw [Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg hρ_pos.le _),
            ← Real.rpow_natCast (Real.exp 1) 2, ← Real.rpow_mul (Real.exp_pos 1).le,
            ← Real.rpow_mul hρ_pos.le]
          norm_num
        rw [h1, ← Real.rpow_mul (by positivity), mul_comm (1 / 2 : ℝ), ← mul_div_assoc, mul_one]
      rw [hpow_eq]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      have he_r1 : Real.exp 1 * ρ₁ ≤ 1 := by
        have hr_lt : ρ < (1 / Real.exp 1) ^ 3 := by
          have hex3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          rw [div_pow, one_pow, ← hex3]; exact hρe3
        have hp := Real.rpow_lt_rpow hρ_pos.le hr_lt (by norm_num : (0 : ℝ) < 1 / 3)
        rw [← Real.rpow_natCast (1 / Real.exp 1) 3, ← Real.rpow_mul (by positivity),
          show (3 : ℕ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
        rw [← le_div_iff₀' (Real.exp_pos 1)]
        exact hp.le
      calc Real.exp 1 ^ 2 * ρ ^ (4 / 3 : ℝ)
          = (Real.exp 1 * ρ₁) * (Real.exp 1 * ρ) := by
            dsimp only [ρ₁]
            rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add hρ_pos, Real.rpow_one]
            ring
        _ ≤ 1 * (Real.exp 1 * ρ) := mul_le_mul_of_nonneg_right he_r1 (by positivity)
        _ = Real.exp 1 * ρ := one_mul _
    have htv_exp := abs_expect_sub_le_two_mul_tvDist
      (xorPMF (xorPMF D (noisePMF n ρ₁ hρ₁)) (noisePMF n ρ₂ hρ₂))
      (xorPMF D' (noisePMF n ρ₂ hρ₂)) hf1
    have hmul_eq : expect (xorPMF (xorPMF D (noisePMF n ρ₁ hρ₁)) (noisePMF n ρ₂ hρ₂)) f =
        expect (xorPMF D (noisePMF n ρ hρ)) f := by
      rw [expect_eq_sum_fourierCoeff, expect_eq_sum_fourierCoeff]
      refine sum_congr rfl fun S _ ↦ ?_
      rw [expect_xorPMF_chi, expect_xorPMF_chi, expect_xorPMF_chi, expect_noisePMF_chi,
        expect_noisePMF_chi, expect_noisePMF_chi, mul_assoc, ← mul_pow, hρ_mul]
    rw [hmul_eq] at htv_exp
    have htri := abs_sub_le (expect (uniformPMF n) f)
      (expect (xorPMF D' (noisePMF n ρ₂ hρ₂)) f)
      (expect (xorPMF (xorPMF D (noisePMF n ρ₁ hρ₁)) (noisePMF n ρ₂ hρ₂)) f)
    rw [abs_sub_comm (expect (xorPMF D' (noisePMF n ρ₂ hρ₂)) f)
      (expect (xorPMF (xorPMF D (noisePMF n ρ₁ hρ₁)) (noisePMF n ρ₂ hρ₂)) f), hmul_eq] at htri
    linarith

private lemma abs_expect_sub_xorPMF_noise_le_sqrt {n : ℕ} {D : PMF (Fin n → Bool)} {ε ρ : ℝ}
    (hε : 0 ≤ ε) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hD : IsEpsBiased D ε)
    {f : (Fin n → Bool) → ℝ} (hf1 : ∀ x, |f x| ≤ 1) :
    |expect (uniformPMF n) f - expect (xorPMF D (noisePMF n ρ hρ)) f| ≤
      ε * Real.sqrt ((1 + ρ ^ 2) ^ n - 1) := by
  have hdiff : expect (xorPMF D (noisePMF n ρ hρ)) f - expect (uniformPMF n) f =
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ S ≠ ∅),
        fourierCoeff f S * (expect D (chi ℝ S) * ρ ^ S.card) := by
    rw [expect_eq_sum_fourierCoeff,
      ← Finset.add_sum_erase _ _ (mem_univ (∅ : Finset (Fin n)))]
    have h0 : fourierCoeff f ∅ * expect (xorPMF D (noisePMF n ρ hρ)) (chi ℝ ∅) =
        expect (uniformPMF n) f := by
      have hchi : chi ℝ (∅ : Finset (Fin n)) = fun _ ↦ 1 := funext chi_empty
      rw [hchi, expect_const, mul_one, fourierCoeff_empty, expect_uniformPMF]
    rw [h0, add_sub_cancel_left]
    have hfilt : univ.erase (∅ : Finset (Fin n)) = univ.filter (· ≠ ∅) := by
      ext S; simp
    rw [hfilt]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [expect_xorPMF_chi, expect_noisePMF_chi]
  rw [abs_sub_comm, hdiff]
  let nonemp := univ.filter (fun S : Finset (Fin n) ↦ S ≠ ∅)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq nonemp (fun S ↦ fourierCoeff f S)
    (fun S ↦ expect D (chi ℝ S) * ρ ^ S.card)
  have hL2 : ∑ S ∈ nonemp, fourierCoeff f S ^ 2 ≤ 1 := by
    calc ∑ S ∈ nonemp, fourierCoeff f S ^ 2
        ≤ ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 :=
          sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = 𝔼 x, f x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq f).symm
      _ ≤ 1 := expect_le univ_nonempty fun x _ ↦ (sq_le_one_iff_abs_le_one _).mpr (hf1 x)
  have hsum_rho : ∑ S : Finset (Fin n), (ρ ^ 2) ^ S.card = (1 + ρ ^ 2) ^ n := by
    have hmap : ∀ S ∈ (univ : Finset (Finset (Fin n))), S.card ∈ range (n + 1) := fun S _ ↦
      mem_range.mpr (Nat.lt_succ_of_le (S.card_le_univ.trans_eq (by simp)))
    rw [← sum_fiberwise_of_maps_to hmap, add_comm (1 : ℝ), add_pow]
    refine sum_congr rfl fun j _ ↦ ?_
    have hfilt : univ.filter (fun S : Finset (Fin n) ↦ S.card = j) =
        (univ : Finset (Fin n)).powersetCard j := by ext S; simp
    rw [hfilt, sum_congr rfl fun S hS ↦ by rw [(mem_powersetCard.mp hS).2], sum_const,
      card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, one_pow, mul_one, mul_comm]
  have hR2 : ∑ S ∈ nonemp, (expect D (chi ℝ S) * ρ ^ S.card) ^ 2 ≤
      ε ^ 2 * ((1 + ρ ^ 2) ^ n - 1) := by
    calc ∑ S ∈ nonemp, (expect D (chi ℝ S) * ρ ^ S.card) ^ 2
        ≤ ∑ S ∈ nonemp, ε ^ 2 * (ρ ^ 2) ^ S.card := by
          refine sum_le_sum fun S hS ↦ ?_
          have hS_pos : 0 < S.card := Finset.card_pos.mpr
            (nonempty_iff_ne_empty.mpr (mem_filter.mp hS).2)
          have hSn : S.card ≤ n := S.card_le_univ.trans_eq (by simp)
          have hD_bd : expect D (chi ℝ S) ^ 2 ≤ ε ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg hε]; exact hD S hS_pos hSn)
          calc (expect D (chi ℝ S) * ρ ^ S.card) ^ 2
              = expect D (chi ℝ S) ^ 2 * (ρ ^ 2) ^ S.card := by
                rw [mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul]
            _ ≤ ε ^ 2 * (ρ ^ 2) ^ S.card := mul_le_mul_of_nonneg_right hD_bd (by positivity)
      _ = ε ^ 2 * ∑ S ∈ nonemp, (ρ ^ 2) ^ S.card := (Finset.mul_sum _ _ _).symm
      _ = ε ^ 2 * ((1 + ρ ^ 2) ^ n - 1) := by
          congr 1
          rw [← hsum_rho, ← Finset.add_sum_erase _ _ (mem_univ (∅ : Finset (Fin n)))]
          have hfilt : univ.erase (∅ : Finset (Fin n)) = nonemp := by
            ext S; simp [nonemp]
          rw [hfilt, card_empty, pow_zero, add_sub_cancel_left]
  have hsq : (∑ S ∈ nonemp, fourierCoeff f S * (expect D (chi ℝ S) * ρ ^ S.card)) ^ 2 ≤
      1 * (ε ^ 2 * ((1 + ρ ^ 2) ^ n - 1)) := by
    refine hcs.trans (mul_le_mul hL2 hR2 (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [one_mul, Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε] at hsqrt
  exact hsqrt

/-- Sharp small-`ρ` bound for `ε`-biased distributions with `ε = (c k / n)^(4k)` when
`ρ * √n ≤ 1 / 2`. -/
theorem epsBiased_noise_fools_symmetric_of_rho_mul_sqrt_le {n : ℕ} {D : PMF (Fin n → Bool)}
    {ε ρ : ℝ} (hε : 0 ≤ ε) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hD : IsEpsBiased D ε)
    {f : (Fin n → Bool) → ℝ} (hf1 : ∀ x, |f x| ≤ 1) (hsmall : ρ * Real.sqrt n ≤ 1 / 2) :
    Fools (xorPMF D (noisePMF n ρ hρ)) f (2 * ρ * Real.sqrt n * ε) := by
  rw [fools_iff]
  refine (abs_expect_sub_xorPMF_noise_le_sqrt hε hρ hD hf1).trans ?_
  rw [mul_comm ε _]
  refine mul_le_mul_of_nonneg_right ?_ hε
  have ht_le : ρ ^ 2 * (n : ℝ) ≤ 1 / 4 := by
    have h := pow_le_pow_left₀ (mul_nonneg hρ.1 (Real.sqrt_nonneg n)) hsmall 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h
    linarith
  have h1t : 0 < 1 - ρ ^ 2 * (n : ℝ) := by linarith
  have hexp_le : Real.exp (ρ ^ 2 * (n : ℝ)) ≤ (1 - ρ ^ 2 * (n : ℝ))⁻¹ := by
    have h := Real.add_one_le_exp (-(ρ ^ 2 * (n : ℝ)))
    rw [Real.exp_neg] at h
    exact (le_inv_comm₀ h1t (Real.exp_pos _)).mp (by linarith)
  have hpow_le : (1 + ρ ^ 2) ^ n - 1 ≤ 4 * ρ ^ 2 * (n : ℝ) := by
    have h1 : (1 + ρ ^ 2) ^ n ≤ Real.exp (ρ ^ 2 * (n : ℝ)) := by
      calc (1 + ρ ^ 2) ^ n ≤ (Real.exp (ρ ^ 2)) ^ n :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (ρ ^ 2)]) n
        _ = Real.exp (ρ ^ 2 * (n : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    have h2 : (1 - ρ ^ 2 * (n : ℝ))⁻¹ - 1 ≤ 4 * ρ ^ 2 * (n : ℝ) := by
      rw [sub_le_iff_le_add, inv_le_comm₀ h1t (by positivity)]
      have ht_nn : 0 ≤ ρ ^ 2 * (n : ℝ) := mul_nonneg (sq_nonneg ρ) (Nat.cast_nonneg n)
      have hprod : 1 ≤ (4 * ρ ^ 2 * (n : ℝ) + 1) * (1 - ρ ^ 2 * (n : ℝ)) := by
        have hsq : 0 ≤ (ρ ^ 2 * (n : ℝ)) * (1 - 4 * (ρ ^ 2 * (n : ℝ))) :=
          mul_nonneg ht_nn (by linarith [ht_le])
        nlinarith
      have hpos1 : (0 : ℝ) < 4 * ρ ^ 2 * (n : ℝ) + 1 := by positivity
      calc (4 * ρ ^ 2 * (n : ℝ) + 1)⁻¹
          ≤ (4 * ρ ^ 2 * (n : ℝ) + 1)⁻¹ *
              ((4 * ρ ^ 2 * (n : ℝ) + 1) * (1 - ρ ^ 2 * (n : ℝ))) :=
            le_mul_of_one_le_right (inv_nonneg.mpr hpos1.le) hprod
        _ = 1 - ρ ^ 2 * (n : ℝ) := by field_simp [hpos1.ne']
    linarith
  calc Real.sqrt ((1 + ρ ^ 2) ^ n - 1)
      ≤ Real.sqrt (4 * ρ ^ 2 * (n : ℝ)) := Real.sqrt_le_sqrt hpow_le
    _ = Real.sqrt (4 * ρ ^ 2) * Real.sqrt n := Real.sqrt_mul (by positivity) _
    _ = 2 * ρ * Real.sqrt n := by
        rw [show (4 : ℝ) * ρ ^ 2 = (2 * ρ) ^ 2 by ring, Real.sqrt_sq (by linarith [hρ.1])]

/-- Unconditional bound for all `ρ ∈ [0, 1]` on `(c k / n)^(4k)`-biased distributions
(`c = 1 / (2e)`), matching `11 * (e * ρ)^(k/2)` when `ρ = 0 ∨ (4k/n)^3 ≤ ρ` and at most
`2 * ρ * √n * ε` when `ρ * √n ≤ 1 / 2`. -/
theorem epsBiased_noise_fools_symmetric_all_rho {n k : ℕ} (hk1 : 1 ≤ k) (hkn : 4 * k ≤ n)
    {D : PMF (Fin n → Bool)} {f : (Fin n → Bool) → ℝ} {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hD : IsEpsBiased D (((1 / (2 * Real.exp 1)) * (k : ℝ) / n) ^ (4 * k)))
    (hf : BooleanFunction.IsSymmetric f) (hf1 : ∀ x, |f x| ≤ 1) :
    Fools (xorPMF D (noisePMF n ρ hρ)) f
      (11 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) +
        ((1 / (2 * Real.exp 1)) * (k : ℝ) / n) ^ (4 * k) * Real.sqrt ((1 + ρ ^ 2) ^ n - 1)) := by
  have hnn1 : 0 ≤ 11 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (mul_nonneg (Real.exp_pos 1).le hρ.1) _)
  have hnn2 : 0 ≤ ((1 / (2 * Real.exp 1)) * (k : ℝ) / n) ^ (4 * k) *
      Real.sqrt ((1 + ρ ^ 2) ^ n - 1) := by positivity
  by_cases hguard : ρ = 0 ∨ (4 * (k : ℝ) / n) ^ 3 ≤ ρ
  · rw [fools_iff]
    exact ((fools_iff _ _ _).mp
      (epsBiased_noise_fools_symmetric_of_rho_ge hk1 hkn hρ hD hf hf1 hguard)).trans
      (le_add_of_nonneg_right hnn2)
  · rw [fools_iff]
    exact (abs_expect_sub_xorPMF_noise_le_sqrt (by positivity) hρ hD hf1).trans
      (le_add_of_nonneg_left hnn1)

private lemma not_epsBiased_all_rho_linear_sqrt_aux (n k : ℕ) (hn_eq : n = 10 ^ 28)
    (hk_eq : k = 25 * 10 ^ 26) :
    let c : ℝ := 1 / (2 * Real.exp 1)
    ∃ (_ : 1 ≤ k) (_ : 4 * k ≤ n) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
      (D : PMF (Fin n → Bool)) (f : (Fin n → Bool) → ℝ),
      IsEpsBiased D ((c * (k : ℝ) / n) ^ (4 * k)) ∧
        BooleanFunction.IsSymmetric f ∧ (∀ x, |f x| ≤ 1) ∧
        ¬ Fools (xorPMF D (noisePMF n ρ hρ)) f
          (11 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) +
            2 * ρ * Real.sqrt n * ((c * (k : ℝ) / n) ^ (4 * k))) := by
  intro c
  have hk1 : 1 ≤ k := by omega
  have hkn : 4 * k ≤ n := by omega
  let ρ : ℝ := (10 : ℝ) ^ (-12 : ℤ)
  have hρ : ρ ∈ Set.Icc (0 : ℝ) 1 := by norm_num [ρ]
  let ε : ℝ := (c * (k : ℝ) / n) ^ (4 * k)
  have hε_eq : ε = (1 / (8 * Real.exp 1)) ^ n := by
    have hkn4 : (k : ℝ) / n = 1 / 4 := by
      rw [hn_eq, hk_eq]; norm_num
    have h4k : 4 * k = n := by omega
    dsimp only [ε, c]
    rw [mul_div_assoc, hkn4, h4k]
    congr 1; ring
  have hε_pos : 0 < ε := by positivity
  have hch2_le : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : n.choose 2 ≤ n ^ 2 := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (by rw [sq]; exact Nat.mul_le_mul_left n (Nat.sub_le n 1))
    exact_mod_cast this
  have hε_k2 : ∀ x : Fin n → Bool, ε * |krawtchoukBar n 2 x| ≤ 1 := fun x ↦ by
    have hkb : |krawtchoukBar n 2 x| ≤ (n.choose 2 : ℝ) := by
      rw [krawtchoukBar_eq]
      calc |∑ S ∈ (univ : Finset (Fin n)).powersetCard 2, chi ℝ S x|
          ≤ ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2, |chi ℝ S x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = (n.choose 2 : ℝ) := by
          simp only [abs_chi, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
    have hpow_le : (1 / (8 * Real.exp 1)) ^ n * (n : ℝ) ^ 2 ≤ 1 := by
      have h1 : 1 / (8 * Real.exp 1) ≤ 1 / 2 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]
        linarith [exp_one_gt_two_point_seven]
      have hn_le : (n : ℝ) ^ 2 = (10 : ℝ) ^ 56 := by rw [hn_eq]; norm_num
      have h200 : 200 ≤ n := by omega
      have hpow56 : (1 / 2 : ℝ) ^ n * (n : ℝ) ^ 2 ≤ 1 := by
        calc (1 / 2 : ℝ) ^ n * (n : ℝ) ^ 2
            ≤ (1 / 2 : ℝ) ^ 200 * (n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_of_le_one (by norm_num) (by norm_num) h200) (sq_nonneg _)
          _ = (1 / 2 : ℝ) ^ 200 * (10 : ℝ) ^ 56 := by rw [hn_le]
          _ ≤ 1 := by norm_num
      calc (1 / (8 * Real.exp 1)) ^ n * (n : ℝ) ^ 2
          ≤ (1 / 2 : ℝ) ^ n * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 n) (sq_nonneg _)
        _ ≤ 1 := hpow56
    calc ε * |krawtchoukBar n 2 x|
        ≤ ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (hkb.trans hch2_le) hε_pos.le
      _ = (1 / (8 * Real.exp 1)) ^ n * (n : ℝ) ^ 2 := by rw [hε_eq]
      _ ≤ 1 := hpow_le
  let fD : (Fin n → Bool) → ℝ := fun x ↦ ((2 : ℝ) ^ n)⁻¹ * (1 + ε * krawtchoukBar n 2 x)
  have hfD_nn : ∀ x, 0 ≤ fD x := fun x ↦ by
    have h1 := hε_k2 x
    rw [← abs_of_pos hε_pos, ← abs_mul] at h1
    have := (abs_le.mp h1).1
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) n)) (by linarith)
  have hsum_k2 : ∑ x : Fin n → Bool, krawtchoukBar n 2 x = 0 := by
    simp_rw [krawtchoukBar_eq]
    rw [Finset.sum_comm]
    refine sum_eq_zero fun S hS ↦ ?_
    have hne : S ≠ ∅ := by
      intro h; subst h; have := (mem_powersetCard.mp hS).2; simp at this
    rw [sum_chi, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  have hfD_sum : ∑ x : Fin n → Bool, fD x = 1 := by
    dsimp only [fD]
    rw [← Finset.mul_sum]
    have hsum1 : ∑ x : Fin n → Bool, (1 + ε * krawtchoukBar n 2 x) = (2 : ℝ) ^ n := by
      rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
        hsum_k2, mul_zero, add_zero]
      norm_cast
    rw [hsum1]
    exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num))
  let D : PMF (Fin n → Bool) := PMF.ofFintype (fun x ↦ ENNReal.ofReal (fD x)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hfD_nn x), hfD_sum, ENNReal.ofReal_one]
  have hD_toReal : ∀ x, (D x).toReal = fD x := fun x ↦ by
    simp [D, ENNReal.toReal_ofReal (hfD_nn x)]
  have hD_exp : ∀ S : Finset (Fin n), 0 < S.card →
      expect D (chi ℝ S) = if S.card = 2 then ε else 0 := fun S hS ↦ by
    rw [expect_eq_sum]
    simp_rw [hD_toReal, fD]
    have hE : (∑ x : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * (1 + ε * krawtchoukBar n 2 x) * chi ℝ S x) =
        𝔼 x : Fin n → Bool, (1 + ε * krawtchoukBar n 2 x) * chi ℝ S x := by
      rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast
      exact sum_congr rfl fun x _ ↦ by ring
    rw [hE]
    have hS0 : S ≠ ∅ := (Finset.card_pos.mp hS).ne_empty
    have hk2_fc : fourierCoeff (krawtchoukBar n 2) S = if S.card = 2 then 1 else 0 := by
      have heq : krawtchoukBar n 2 = fun x ↦ ∑ T : Finset (Fin n),
          (if T.card = 2 then (1 : ℝ) else 0) * chi ℝ T x := funext fun x ↦ by
        rw [krawtchoukBar_eq]
        simp_rw [ite_mul, zero_mul]
        rw [← Finset.sum_filter]
        refine sum_congr ?_ fun T _ ↦ by rw [one_mul]
        ext T; simp
      rw [heq, fourierCoeff_sum_mul_chi]
    have hpt : (fun x : Fin n → Bool ↦ (1 + ε * krawtchoukBar n 2 x) * chi ℝ S x) =
        fun x ↦ chi ℝ S x + ε * (krawtchoukBar n 2 x * chi ℝ S x) := funext fun x ↦ by ring
    rw [hpt, expect_add_distrib, expect_chi, ite_eq_right_iff.mpr fun h ↦ absurd h hS0,
      zero_add, ← mul_expect]
    change ε * fourierCoeff (krawtchoukBar n 2) S = _
    rw [hk2_fc]
    split_ifs <;> ring
  have hD_bias : IsEpsBiased D ε := fun S hS _ ↦ by
    rw [hD_exp S hS]
    split_ifs <;> simp [abs_of_pos hε_pos, hε_pos.le]
  let f : (Fin n → Bool) → ℝ := fun x ↦ if 0 ≤ krawtchoukBar n 2 x then 1 else -1
  have hsign_sym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool),
      krawtchoukBar n 2 (x ∘ σ) = krawtchoukBar n 2 x := fun σ x ↦ by
    rw [krawtchoukBar_eq, krawtchoukBar_eq]
    refine Finset.sum_bij (fun S _ ↦ S.map σ.toEmbedding)
      (fun S hS ↦ mem_powersetCard.mpr ⟨subset_univ _, by simpa using (mem_powersetCard.mp hS).2⟩)
      (fun _ _ _ _ h ↦ by ext i; simpa using congrArg (σ i ∈ ·) h)
      (fun T hT ↦ ⟨T.map σ.symm.toEmbedding,
        mem_powersetCard.mpr ⟨subset_univ _, by simpa using (mem_powersetCard.mp hT).2⟩,
        by ext i; simp⟩)
      (fun S _ ↦ by
        simp only [chi_eq_prod_signVal, Finset.prod_map, Equiv.coe_toEmbedding,
          Function.comp_apply])
  have hf_sym : BooleanFunction.IsSymmetric f := fun σ x ↦ by
    dsimp only [f]; rw [hsign_sym]
  have hf1 : ∀ x, |f x| ≤ 1 := fun x ↦ by dsimp only [f]; split_ifs <;> norm_num
  refine ⟨hk1, hkn, ρ, hρ, D, f, hD_bias, hf_sym, hf1, ?_⟩
  rw [fools_iff, not_le]
  have hdiff_eq : expect (xorPMF D (noisePMF n ρ hρ)) f - expect (uniformPMF n) f =
      ε * ρ ^ 2 * 𝔼 x : Fin n → Bool, |krawtchoukBar n 2 x| := by
    have hE_eq : expect (xorPMF D (noisePMF n ρ hρ)) f - expect (uniformPMF n) f =
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ S ≠ ∅),
          fourierCoeff f S * (expect D (chi ℝ S) * ρ ^ S.card) := by
      rw [expect_eq_sum_fourierCoeff,
        ← Finset.add_sum_erase _ _ (mem_univ (∅ : Finset (Fin n)))]
      have h0 : fourierCoeff f ∅ * expect (xorPMF D (noisePMF n ρ hρ)) (chi ℝ ∅) =
          expect (uniformPMF n) f := by
        have hchi : chi ℝ (∅ : Finset (Fin n)) = fun _ ↦ 1 := funext chi_empty
        rw [hchi, expect_const, mul_one, fourierCoeff_empty, expect_uniformPMF]
      rw [h0, add_sub_cancel_left]
      have hfilt : univ.erase (∅ : Finset (Fin n)) = univ.filter (· ≠ ∅) := by
        ext S; simp
      rw [hfilt]
      refine sum_congr rfl fun S _ ↦ ?_
      rw [expect_xorPMF_chi, expect_noisePMF_chi]
    rw [hE_eq]
    have hsub : ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ S ≠ ∅),
          fourierCoeff f S * (expect D (chi ℝ S) * ρ ^ S.card) =
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2, fourierCoeff f S * (ε * ρ ^ 2) := by
      have hpow_sub : (univ : Finset (Fin n)).powersetCard 2 ⊆
          univ.filter (fun S : Finset (Fin n) ↦ S ≠ ∅) := fun S hS ↦ by
        rw [mem_filter]
        refine ⟨mem_univ _, fun h ↦ by subst h; simp at hS⟩
      rw [← Finset.sum_subset hpow_sub]
      · refine sum_congr rfl fun S hS ↦ ?_
        have h2 : S.card = 2 := (mem_powersetCard.mp hS).2
        rw [hD_exp S (by omega), ite_eq_left_iff.mpr fun h ↦ absurd h2 h, h2]
      · intro S hS hnot
        have hne : S ≠ ∅ := (mem_filter.mp hS).2
        have h2 : S.card ≠ 2 := fun h ↦ hnot (mem_powersetCard.mpr ⟨subset_univ _, h⟩)
        rw [hD_exp S (Finset.card_pos.mpr (nonempty_iff_ne_empty.mpr hne)),
          ite_eq_right_iff.mpr fun h ↦ absurd h h2, zero_mul, mul_zero]
    rw [hsub, ← Finset.sum_mul]
    have hsum_fc : ∑ S ∈ (univ : Finset (Fin n)).powersetCard 2, fourierCoeff f S =
        𝔼 x : Fin n → Bool, |krawtchoukBar n 2 x| := by
      simp_rw [fourierCoeff]
      rw [← expect_sum_comm]
      refine expect_congr rfl fun x _ ↦ ?_
      rw [← Finset.mul_sum, ← krawtchoukBar_eq]
      dsimp only [f]
      split_ifs with hx
      · rw [one_mul, abs_of_nonneg hx]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hx)]
    rw [hsum_fc]; ring
  have hk2_deg : ∀ S : Finset (Fin n), 2 < S.card → fourierCoeff (krawtchoukBar n 2) S = 0 := by
    intro S hS
    have heq : krawtchoukBar n 2 = fun x ↦ ∑ T : Finset (Fin n),
        (if T.card = 2 then (1 : ℝ) else 0) * chi ℝ T x := funext fun x ↦ by
      rw [krawtchoukBar_eq]
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine sum_congr ?_ fun T _ ↦ by rw [one_mul]
      ext T; simp
    rw [heq, fourierCoeff_sum_mul_chi, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hk2_l2 : 𝔼 x : Fin n → Bool, krawtchoukBar n 2 x ^ 2 = (n.choose 2 : ℝ) := by
    rw [expect_sq_eq_sum_fourierCoeff_sq]
    have hfc : ∀ S : Finset (Fin n),
        fourierCoeff (krawtchoukBar n 2) S = if S.card = 2 then 1 else 0 := fun S ↦ by
      have heq : krawtchoukBar n 2 = fun x ↦ ∑ T : Finset (Fin n),
          (if T.card = 2 then (1 : ℝ) else 0) * chi ℝ T x := funext fun x ↦ by
        rw [krawtchoukBar_eq]
        simp_rw [ite_mul, zero_mul]
        rw [← Finset.sum_filter]
        refine sum_congr ?_ fun T _ ↦ by rw [one_mul]
        ext T; simp
      rw [heq, fourierCoeff_sum_mul_chi]
    simp_rw [hfc]
    have hfilt : (univ.filter (fun S : Finset (Fin n) ↦ S.card = 2)) =
        (univ : Finset (Fin n)).powersetCard 2 := by ext S; simp
    calc ∑ S : Finset (Fin n), (if S.card = 2 then (1 : ℝ) else 0) ^ 2
        = ∑ _S ∈ univ.filter (fun S : Finset (Fin n) ↦ S.card = 2), (1 : ℝ) := by
          simp_rw [ite_pow, one_pow, zero_pow (by norm_num : 2 ≠ 0)]
          rw [← Finset.sum_filter]
      _ = (n.choose 2 : ℝ) := by
          rw [hfilt, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one]
  have hl1_ge : Real.exp (-2 : ℝ) * Real.sqrt (n.choose 2) ≤
      𝔼 x : Fin n → Bool, |krawtchoukBar n 2 x| := by
    have hl2 := l2_le_exp_mul_l1_of_deg_le hk2_deg
    rw [hk2_l2] at hl2
    have hmul := mul_le_mul_of_nonneg_left hl2 (Real.exp_pos (-2 : ℝ)).le
    rwa [← mul_assoc, ← Real.exp_add, Nat.cast_ofNat, neg_add_cancel, Real.exp_zero,
      one_mul] at hmul
  have hρ2_l1 : 400 * ε ≤ ε * ρ ^ 2 * 𝔼 x : Fin n → Bool, |krawtchoukBar n 2 x| := by
    have hch_ge : (7 * (10 : ℝ) ^ 27) ^ 2 ≤ (n.choose 2 : ℝ) := by
      have : (7 * 10 ^ 27) ^ 2 ≤ n.choose 2 := by
        rw [hn_eq, Nat.choose_two_right]; norm_num
      exact_mod_cast this
    have hsqrt_ge : 7 * (10 : ℝ) ^ 27 ≤ Real.sqrt (n.choose 2) := by
      calc 7 * (10 : ℝ) ^ 27 = Real.sqrt ((7 * (10 : ℝ) ^ 27) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (n.choose 2) := Real.sqrt_le_sqrt hch_ge
    have hexp2 : (1 / 8 : ℝ) ≤ Real.exp (-2 : ℝ) := by
      have hexp_pos : 0 < Real.exp 1 ^ 2 := pow_pos (Real.exp_pos 1) 2
      rw [Real.exp_neg, ← one_div, one_div_le_one_div (by norm_num)
        (hexp_pos.trans_eq (by rw [← Real.exp_nat_mul]; norm_num))]
      have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      nlinarith [exp_one_lt_two_point_seventy_two, (Real.exp_pos 1).le]
    have hl1_num : 7 * (10 : ℝ) ^ 27 / 8 ≤ 𝔼 x : Fin n → Bool, |krawtchoukBar n 2 x| := by
      calc 7 * (10 : ℝ) ^ 27 / 8 = (1 / 8 : ℝ) * (7 * (10 : ℝ) ^ 27) := by ring
        _ ≤ Real.exp (-2 : ℝ) * Real.sqrt (n.choose 2) :=
            mul_le_mul hexp2 hsqrt_ge (by positivity) (Real.exp_pos (-2 : ℝ)).le
        _ ≤ 𝔼 x : Fin n → Bool, |krawtchoukBar n 2 x| := hl1_ge
    have hnum : (400 : ℝ) ≤ ρ ^ 2 * (7 * (10 : ℝ) ^ 27 / 8) := by
      dsimp only [ρ]; norm_num
    calc 400 * ε ≤ (ρ ^ 2 * (7 * (10 : ℝ) ^ 27 / 8)) * ε :=
          mul_le_mul_of_nonneg_right hnum hε_pos.le
      _ ≤ (ρ ^ 2 * 𝔼 x : Fin n → Bool, |krawtchoukBar n 2 x|) * ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl1_num (sq_nonneg ρ)) hε_pos.le
      _ = ε * ρ ^ 2 * 𝔼 x : Fin n → Bool, |krawtchoukBar n 2 x| := by ring
  have hrhs1 : 2 * ρ * Real.sqrt n * ε = 200 * ε := by
    have hsq : Real.sqrt n = (10 : ℝ) ^ 14 := by
      have : (n : ℝ) = ((10 : ℝ) ^ 14) ^ 2 := by rw [hn_eq]; norm_num
      rw [this, Real.sqrt_sq (by positivity)]
    rw [hsq]; norm_num [ρ]
  have hrhs2 : 11 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) < 200 * ε := by
    have her_le : Real.exp 1 * ρ ≤ (2.72 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) :=
      mul_le_mul_of_nonneg_right exp_one_lt_two_point_seventy_two.le hρ.1
    have hbase_lt : (Real.exp 1 * ρ) ^ (1 / 8 : ℝ) < (1 / (8 * Real.exp 1)) := by
      have h1 : (2.72 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) < (1 / (8 * 2.72)) ^ 8 := by norm_num
      have h2 : (1 / (8 * 2.72 : ℝ)) ^ 8 ≤ (1 / (8 * Real.exp 1)) ^ 8 := by
        gcongr; linarith [exp_one_lt_two_point_seventy_two]
      have h3 : Real.exp 1 * ρ < (1 / (8 * Real.exp 1)) ^ 8 :=
        lt_of_le_of_lt her_le (lt_of_lt_of_le h1 h2)
      have hp := Real.rpow_lt_rpow (by positivity) h3 (by norm_num : (0 : ℝ) < 1 / 8)
      rwa [← Real.rpow_natCast (1 / (8 * Real.exp 1)) 8,
        ← Real.rpow_mul (by positivity), show (8 : ℕ) * (1 / 8 : ℝ) = 1 by norm_num,
        Real.rpow_one] at hp
    have hpow_lt : (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) = ((Real.exp 1 * ρ) ^ (1 / 8 : ℝ)) ^ n := by
      rw [← Real.rpow_natCast ((Real.exp 1 * ρ) ^ (1 / 8 : ℝ)) n, ← Real.rpow_mul (by positivity)]
      congr 1; rw [hk_eq, hn_eq]; norm_num
    have hn_pow : ((Real.exp 1 * ρ) ^ (1 / 8 : ℝ)) ^ n < (1 / (8 * Real.exp 1)) ^ n :=
      pow_lt_pow_left₀ hbase_lt (by positivity) (by omega)
    rw [← hpow_lt, ← hε_eq] at hn_pow
    linarith [hε_pos]
  rw [abs_sub_comm, hdiff_eq]
  calc 11 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) + 2 * ρ * Real.sqrt n * ε
      < 200 * ε + 200 * ε := add_lt_add_of_lt_of_le hrhs2 hrhs1.le
    _ = 400 * ε := by ring
    _ ≤ ε * ρ ^ 2 * 𝔼 x : Fin n → Bool, |krawtchoukBar n 2 x| := hρ2_l1
    _ ≤ |(ε * ρ ^ 2 * 𝔼 x : Fin n → Bool, |krawtchoukBar n 2 x|)| := le_abs_self _

/-- Sharpness note: when `k = n / 4` and `1 / (2 * √n) < ρ < 1 / e^3`, the linear-in-`√n`
remainder `2 * ρ * √n * ε` cannot bound the error uniformly over all `n, k, ρ`: at `n = 10^28`,
`k = 25 * 10^26`, `ρ = 10^(-12)` with `l = 2` (`D(x) = 2^(-n)(1 + ε K_2(x))`), the symmetric test
`sign(K_2)` achieves advantage exceeding `11 * (e * ρ)^(k/2) + 2 * ρ * √n * ε`. -/
theorem not_epsBiased_all_rho_linear_sqrt :
    let c : ℝ := 1 / (2 * Real.exp 1)
    ∃ (n k : ℕ) (_ : 1 ≤ k) (_ : 4 * k ≤ n) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
      (D : PMF (Fin n → Bool)) (f : (Fin n → Bool) → ℝ),
      IsEpsBiased D ((c * (k : ℝ) / n) ^ (4 * k)) ∧
        BooleanFunction.IsSymmetric f ∧ (∀ x, |f x| ≤ 1) ∧
        ¬ Fools (xorPMF D (noisePMF n ρ hρ)) f
          (11 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) +
            2 * ρ * Real.sqrt n * ((c * (k : ℝ) / n) ^ (4 * k))) := by
  obtain ⟨hk1, hkn, ρ, hρ, D, f, h1, h2, h3, h4⟩ :=
    not_epsBiased_all_rho_linear_sqrt_aux (10 ^ 28) (25 * 10 ^ 26) rfl rfl
  exact ⟨10 ^ 28, 25 * 10 ^ 26, hk1, hkn, ρ, hρ, D, f, h1, h2, h3, h4⟩

/-! ### 2. Corollary 12: Polylogarithmic-Block Symmetric Impossibility Theorem -/

/-- **Corollary 12 (Polylog-block impossibility)**: For any `c_ρ > 0`, integer `A ≥ 1`, and
`ρ ∈ (0, 1/e)`, there exist `γ > 0` and `N₀` such that for all `n ≥ N₀`, every block length
`1 ≤ m ≤ (log n)^A`, every `n^(-c_ρ * log log n)`-biased distribution `D_m` on `m` bits, and
every bounded symmetric function `f` on `m` bits, `D_m · N_ρ` fools `f` to within `n^(-γ)`. -/
theorem polylog_block_symmetric_advantage_le {c_ρ : ℝ} (hcρ : 0 < c_ρ) {A : ℕ} (hA : 1 ≤ A)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / Real.exp 1)) :
    ∃ (γ : ℝ), 0 < γ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m : ℕ, 1 ≤ (m : ℝ) → (m : ℝ) ≤ (Real.log n) ^ A →
      ∀ D_m : PMF (Fin m → Bool),
        IsEpsBiased D_m ((n : ℝ) ^ (-(c_ρ * Real.log (Real.log n)))) →
        ∀ f : (Fin m → Bool) → ℝ, BooleanFunction.IsSymmetric f → (∀ x, |f x| ≤ 1) →
          |expect (uniformPMF m) f -
            expect (xorPMF D_m (noisePMF m ρ ⟨le_of_lt hρ.1,
              le_of_lt (hρ.2.trans ((div_lt_one (Real.exp_pos 1)).mpr
                (by linarith [exp_one_gt_two_point_seven])))⟩)) f| ≤
            (n : ℝ) ^ (-γ) := by
  have hρ1 : ρ ≤ 1 := le_of_lt (hρ.2.trans ((div_lt_one (Real.exp_pos 1)).mpr
    (by linarith [exp_one_gt_two_point_seven])))
  set hρ_icc : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hρ.1, hρ1⟩
  set r : ℝ := Real.exp 1 * ρ
  have hr_pos : 0 < r := mul_pos (Real.exp_pos 1) hρ.1
  have hr_lt1 : r < 1 := (lt_div_iff₀' (Real.exp_pos 1)).mp hρ.2
  have hlogr_neg : Real.log r < 0 := Real.log_neg hr_pos hr_lt1
  have hneglog : 0 < -Real.log r := neg_pos.mpr hlogr_neg
  have hA_pos : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  set γ₁ : ℝ := c_ρ / 4
  set γ₂ : ℝ := c_ρ * (-Real.log r) / (128 * (A : ℝ))
  let γ : ℝ := min γ₁ γ₂
  have hγ_pos : 0 < γ := lt_min (by positivity) (by positivity)
  have htend_log : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htend_loglog :
      Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp htend_log
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, 16 ≤ n := Filter.eventually_ge_atTop 16
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.log (Real.log (n : ℝ)) :=
    htend_loglog.eventually_ge_atTop 1
  have h3 : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ c_ρ * Real.log (n : ℝ) / (16 * (A : ℝ)) :=
    (Filter.Tendsto.atTop_div_const (by positivity : (0 : ℝ) < 16 * A)
      (htend_log.const_mul_atTop hcρ)).eventually_ge_atTop 2
  have h4 : ∀ᶠ n : ℕ in Filter.atTop, (20 : ℝ) ≤ (n : ℝ) ^ γ := by
    have ht : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ γ) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hγ_pos).comp tendsto_natCast_atTop_atTop
    exact ht.eventually_ge_atTop 20
  have h5 : ∀ᶠ n : ℕ in Filter.atTop, 3 ≤ (Real.log (Real.log (n : ℝ))) :=
    htend_loglog.eventually_ge_atTop 3
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h1.and (h2.and (h3.and (h4.and h5))))
  refine ⟨γ, hγ_pos, N₀, fun n hn m hm1 hm_le D_m hD_m f hf hf1 ↦ ?_⟩
  obtain ⟨hn16, _, hdiv2, hnγ20, hloglog3⟩ := hN₀ n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let ε : ℝ := (n : ℝ) ^ (-(c_ρ * Real.log (Real.log (n : ℝ))))
  have hε_nn : 0 ≤ ε := Real.rpow_nonneg hn_pos.le _
  let k : ℕ := Nat.floor (c_ρ * Real.log (n : ℝ) / (16 * (A : ℝ)))
  have hk_ge2 : 2 ≤ k := by
    have := Nat.le_floor hdiv2
    simpa [Nat.floor_ofNat] using this
  have hk_le : (k : ℝ) ≤ c_ρ * Real.log (n : ℝ) / (16 * (A : ℝ)) :=
    Nat.floor_le (by positivity)
  have hk_ge_half : c_ρ * Real.log (n : ℝ) / (32 * (A : ℝ)) ≤ (k : ℝ) := by
    have hlt : c_ρ * Real.log (n : ℝ) / (16 * (A : ℝ)) < (k : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk_ge2
    have hhalf : c_ρ * Real.log (n : ℝ) / (32 * (A : ℝ)) =
        (c_ρ * Real.log (n : ℝ) / (16 * (A : ℝ))) / 2 := by ring
    linarith
  have hm_nat1 : 1 ≤ m := by exact_mod_cast hm1
  have hε_eq : ε = Real.exp (-c_ρ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    dsimp only [ε]
    rw [Real.rpow_def_of_pos hn_pos]
    congr 1; ring
  have hpowγ_inv : (n : ℝ) ^ (-γ) ≤ 1 / 20 := by
    rw [Real.rpow_neg hn_pos.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hnγ20
  have hpowγ_nn : 0 ≤ (n : ℝ) ^ (-γ) := Real.rpow_nonneg hn_pos.le (-γ)
  by_cases hm2k : m ≤ 2 * k
  · obtain ⟨D', hD'_kw, hD'_tv⟩ := exists_kWiseUniform_tvDist_le hm_nat1 le_rfl hε_nn
      (fun S hS1 hSm ↦ hD_m S hS1 hSm)
    have hD'_unif : expect (xorPMF D' (noisePMF m ρ hρ_icc)) f = expect (uniformPMF m) f := by
      have hD'_all : IsKWiseUniform D' m := hD'_kw
      have hZ := isKWiseUniform_xorPMF_noise hD'_all hρ_icc
      have hmem : f ∈ lowDegree ℝ (Fin m) m :=
        lowDegree_mono (by rw [Fintype.card_fin]) (mem_lowDegree_self f)
      rw [expect_eq_uniform_of_mem_lowDegree hZ hmem]
    have htv_noise := tvDist_xorPMF_noise_le D_m D' hρ_icc
    have htv_exp := abs_expect_sub_le_two_mul_tvDist (xorPMF D_m (noisePMF m ρ hρ_icc))
      (xorPMF D' (noisePMF m ρ hρ_icc)) hf1
    rw [hD'_unif, abs_sub_comm] at htv_exp
    have htv_bd : 2 * tvDist D_m D' ≤ (n : ℝ) ^ (-γ) := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_nat1
      have hm_le2k : (m : ℝ) / 2 ≤ (k : ℝ) := by
        have : (m : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hm2k
        linarith
      have hpow_le : (Real.exp 3 * (m : ℝ) / (m : ℝ)) ^ ((m : ℝ) / 2) ≤
          Real.exp (3 * c_ρ * Real.log (n : ℝ) / (16 * (A : ℝ))) := by
        rw [mul_div_cancel_right₀ _ hm_pos.ne', ← Real.exp_mul]
        exact Real.exp_le_exp.mpr (by
          calc 3 * ((m : ℝ) / 2) ≤ 3 * (k : ℝ) := by linarith
            _ ≤ 3 * (c_ρ * Real.log (n : ℝ) / (16 * (A : ℝ))) := by linarith
            _ = 3 * c_ρ * Real.log (n : ℝ) / (16 * (A : ℝ)) := by ring)
      have hexp_comb : Real.exp (3 * c_ρ * Real.log (n : ℝ) / (16 * (A : ℝ))) * ε ≤
          Real.exp (-(2 * γ) * Real.log (n : ℝ)) := by
        rw [hε_eq, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
        have hdiv_le : 3 * c_ρ * Real.log (n : ℝ) / (16 * (A : ℝ)) ≤
            (3 / 16 : ℝ) * (c_ρ * Real.log (n : ℝ)) := by
          rw [show 3 * c_ρ * Real.log (n : ℝ) / (16 * (A : ℝ)) =
            ((3 / 16 : ℝ) * (c_ρ * Real.log (n : ℝ))) / (A : ℝ) by ring]
          exact div_le_self (by positivity) hA1
        have h11_le : (11 / 16 : ℝ) * (c_ρ * Real.log (n : ℝ)) ≤
            c_ρ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
          have h1 : (11 / 16 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by linarith [hloglog3]
          calc (11 / 16 : ℝ) * (c_ρ * Real.log (n : ℝ))
              ≤ Real.log (Real.log (n : ℝ)) * (c_ρ * Real.log (n : ℝ)) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = c_ρ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by ring
        have hγ_le : 2 * γ ≤ c_ρ / 2 := by
          have : γ ≤ γ₁ := min_le_left _ _
          dsimp only [γ₁] at this; linarith
        have hγ_mul : 2 * γ * Real.log (n : ℝ) ≤ (c_ρ / 2) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right hγ_le hlogn_pos.le
        linarith
      have h2_le : 2 * Real.exp (-(2 * γ) * Real.log (n : ℝ)) ≤ (n : ℝ) ^ (-γ) := by
        have h1 : Real.exp (-(2 * γ) * Real.log (n : ℝ)) = (n : ℝ) ^ (-γ) * (n : ℝ) ^ (-γ) := by
          rw [← Real.rpow_add hn_pos, Real.rpow_def_of_pos hn_pos]
          congr 1; ring
        rw [h1]
        calc 2 * ((n : ℝ) ^ (-γ) * (n : ℝ) ^ (-γ))
            ≤ 2 * ((1 / 20 : ℝ) * (n : ℝ) ^ (-γ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpowγ_inv hpowγ_nn) (by norm_num)
          _ ≤ (n : ℝ) ^ (-γ) := by linarith [hpowγ_nn]
      calc 2 * tvDist D_m D'
          ≤ 2 * ((Real.exp 3 * (m : ℝ) / (m : ℝ)) ^ ((m : ℝ) / 2) * ε) :=
            mul_le_mul_of_nonneg_left hD'_tv (by norm_num)
        _ ≤ 2 * (Real.exp (3 * c_ρ * Real.log (n : ℝ) / (16 * (A : ℝ))) * ε) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hε_nn) (by norm_num)
        _ ≤ 2 * Real.exp (-(2 * γ) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_comb (by norm_num)
        _ ≤ (n : ℝ) ^ (-γ) := h2_le
    exact (htv_exp.trans (mul_le_mul_of_nonneg_left htv_noise (by norm_num))).trans htv_bd
  · push Not at hm2k
    have h2k_le : 2 * k ≤ m := by omega
    obtain ⟨D', hD'_kw, hD'_tv⟩ := exists_kWiseUniform_tvDist_le (by omega : 1 ≤ 2 * k)
      h2k_le hε_nn (fun S hS1 hSk ↦ hD_m S hS1 (hSk.trans h2k_le))
    have htv_noise := tvDist_xorPMF_noise_le D_m D' hρ_icc
    have htv_exp := abs_expect_sub_le_two_mul_tvDist (xorPMF D_m (noisePMF m ρ hρ_icc))
      (xorPMF D' (noisePMF m ρ hρ_icc)) hf1
    have h7i := (fools_iff _ _ _).mp (kWiseUniform_noise_fools_symmetric hρ_icc hD'_kw hf hf1)
    have htri := abs_sub_le (expect (uniformPMF m) f)
      (expect (xorPMF D' (noisePMF m ρ hρ_icc)) f)
      (expect (xorPMF D_m (noisePMF m ρ hρ_icc)) f)
    rw [abs_sub_comm (expect (xorPMF D' (noisePMF m ρ hρ_icc)) f)
      (expect (xorPMF D_m (noisePMF m ρ hρ_icc)) f)] at htri
    have htv_bd : 2 * tvDist D_m D' ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-γ) := by
      have hm_le' : (m : ℝ) ≤ (Real.log (n : ℝ)) ^ A := hm_le
      have hpow_le : (Real.exp 3 * (m : ℝ) / ((2 * k : ℕ) : ℝ)) ^ (((2 * k : ℕ) : ℝ) / 2) ≤
          Real.exp ((k : ℝ) * (3 + (A : ℝ) * Real.log (Real.log (n : ℝ)))) := by
        have h2k_ge1 : (1 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
        have hbase_le : Real.exp 3 * (m : ℝ) / ((2 * k : ℕ) : ℝ) ≤
            Real.exp 3 * (Real.log (n : ℝ)) ^ A := by
          calc Real.exp 3 * (m : ℝ) / ((2 * k : ℕ) : ℝ)
              ≤ Real.exp 3 * (m : ℝ) / 1 :=
                div_le_div_of_nonneg_left (by positivity) zero_lt_one h2k_ge1
            _ = Real.exp 3 * (m : ℝ) := div_one _
            _ ≤ Real.exp 3 * (Real.log (n : ℝ)) ^ A :=
                mul_le_mul_of_nonneg_left hm_le' (Real.exp_pos 3).le
        have hexp_eq : ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
        rw [hexp_eq, Real.rpow_natCast]
        calc (Real.exp 3 * (m : ℝ) / ((2 * k : ℕ) : ℝ)) ^ k
            ≤ (Real.exp 3 * (Real.log (n : ℝ)) ^ A) ^ k :=
              pow_le_pow_left₀ (by positivity) hbase_le k
          _ = (Real.exp (3 + (A : ℝ) * Real.log (Real.log (n : ℝ)))) ^ k := by
              congr 1
              rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hlogn_pos]
          _ = Real.exp ((k : ℝ) * (3 + (A : ℝ) * Real.log (Real.log (n : ℝ)))) := by
              rw [← Real.exp_nat_mul]
      have hterm_le : (k : ℝ) * (3 + (A : ℝ) * Real.log (Real.log (n : ℝ))) -
          c_ρ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
          -(2 * γ) * Real.log (n : ℝ) := by
        have hk_bound : (k : ℝ) * (3 + (A : ℝ) * Real.log (Real.log (n : ℝ))) ≤
            (c_ρ * Real.log (n : ℝ) / (16 * (A : ℝ))) *
              (3 + (A : ℝ) * Real.log (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hk_le (by positivity)
        have hexp_simp : (c_ρ * Real.log (n : ℝ) / (16 * (A : ℝ))) *
              (3 + (A : ℝ) * Real.log (Real.log (n : ℝ))) =
            3 * (c_ρ * Real.log (n : ℝ)) / (16 * (A : ℝ)) +
              (1 / 16 : ℝ) * (c_ρ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
          field_simp [hA_pos.ne']
        have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
        have hdiv_le : 3 * (c_ρ * Real.log (n : ℝ)) / (16 * (A : ℝ)) ≤
            (3 / 16 : ℝ) * (c_ρ * Real.log (n : ℝ)) := by
          rw [show 3 * (c_ρ * Real.log (n : ℝ)) / (16 * (A : ℝ)) =
            ((3 / 16 : ℝ) * (c_ρ * Real.log (n : ℝ))) / (A : ℝ) by ring]
          exact div_le_self (by positivity) hA1
        have h1516_le : (45 / 16 : ℝ) * (c_ρ * Real.log (n : ℝ)) ≤
            (15 / 16 : ℝ) * (c_ρ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
          have h3' : (3 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := hloglog3
          have hmul : (3 : ℝ) * (c_ρ * Real.log (n : ℝ)) ≤
              Real.log (Real.log (n : ℝ)) * (c_ρ * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_right h3' (by positivity)
          linarith
        have hγ_le : 2 * γ ≤ c_ρ / 2 := by
          have : γ ≤ γ₁ := min_le_left _ _
          dsimp only [γ₁] at this; linarith
        have hγ_mul : 2 * γ * Real.log (n : ℝ) ≤ (c_ρ / 2) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right hγ_le hlogn_pos.le
        have h11_le : (11 / 16 : ℝ) * (c_ρ * Real.log (n : ℝ)) ≤
            (15 / 16 : ℝ) * (c_ρ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
          linarith [mul_nonneg hcρ.le hlogn_pos.le]
        linarith
      have h2_le : 2 * Real.exp (-(2 * γ) * Real.log (n : ℝ)) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-γ) := by
        have h1 : Real.exp (-(2 * γ) * Real.log (n : ℝ)) = (n : ℝ) ^ (-γ) * (n : ℝ) ^ (-γ) := by
          rw [← Real.rpow_add hn_pos, Real.rpow_def_of_pos hn_pos]
          congr 1; ring
        rw [h1]
        calc 2 * ((n : ℝ) ^ (-γ) * (n : ℝ) ^ (-γ))
            ≤ 2 * ((1 / 20 : ℝ) * (n : ℝ) ^ (-γ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpowγ_inv hpowγ_nn) (by norm_num)
          _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-γ) := by linarith [hpowγ_nn]
      calc 2 * tvDist D_m D'
          ≤ 2 * ((Real.exp 3 * (m : ℝ) / ((2 * k : ℕ) : ℝ)) ^ (((2 * k : ℕ) : ℝ) / 2) * ε) :=
            mul_le_mul_of_nonneg_left hD'_tv (by norm_num)
        _ ≤ 2 * (Real.exp ((k : ℝ) * (3 + (A : ℝ) * Real.log (Real.log (n : ℝ)))) * ε) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hε_nn) (by norm_num)
        _ = 2 * Real.exp ((k : ℝ) * (3 + (A : ℝ) * Real.log (Real.log (n : ℝ))) -
              c_ρ * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
            rw [hε_eq, ← Real.exp_add]; ring_nf
        _ ≤ 2 * Real.exp (-(2 * γ) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hterm_le) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-γ) := h2_le
    have h7i_bd : 10 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-γ) := by
      have hexp_le : (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) ≤ Real.exp (-(2 * γ) * Real.log (n : ℝ)) := by
        rw [Real.rpow_def_of_pos hr_pos]
        refine Real.exp_le_exp.mpr ?_
        have h64_eq : c_ρ * Real.log (n : ℝ) / (64 * (A : ℝ)) =
            (c_ρ * Real.log (n : ℝ) / (32 * (A : ℝ))) / 2 := by ring
        have hmul : (c_ρ * Real.log (n : ℝ) / (64 * (A : ℝ))) * (-Real.log r) ≤
            ((k : ℝ) / 2) * (-Real.log r) := by
          refine mul_le_mul_of_nonneg_right ?_ hneglog.le
          linarith [hk_ge_half, h64_eq]
        have h128_eq : c_ρ * (-Real.log r) / (64 * (A : ℝ)) =
            2 * (c_ρ * (-Real.log r) / (128 * (A : ℝ))) := by ring
        have hγ_le : 2 * γ ≤ c_ρ * (-Real.log r) / (64 * (A : ℝ)) := by
          have : γ ≤ γ₂ := min_le_right _ _
          dsimp only [γ₂] at this; linarith
        have hγ_mul : 2 * γ * Real.log (n : ℝ) ≤
            (c_ρ * Real.log (n : ℝ) / (64 * (A : ℝ))) * (-Real.log r) := by
          calc 2 * γ * Real.log (n : ℝ)
              ≤ (c_ρ * (-Real.log r) / (64 * (A : ℝ))) * Real.log (n : ℝ) :=
                mul_le_mul_of_nonneg_right hγ_le hlogn_pos.le
            _ = (c_ρ * Real.log (n : ℝ) / (64 * (A : ℝ))) * (-Real.log r) := by ring
        change Real.log r * ((k : ℝ) / 2) ≤ -(2 * γ) * Real.log (n : ℝ)
        linarith
      have h10_le : 10 * Real.exp (-(2 * γ) * Real.log (n : ℝ)) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-γ) := by
        have h1 : Real.exp (-(2 * γ) * Real.log (n : ℝ)) = (n : ℝ) ^ (-γ) * (n : ℝ) ^ (-γ) := by
          rw [← Real.rpow_add hn_pos, Real.rpow_def_of_pos hn_pos]
          congr 1; ring
        rw [h1]
        calc 10 * ((n : ℝ) ^ (-γ) * (n : ℝ) ^ (-γ))
            ≤ 10 * ((1 / 20 : ℝ) * (n : ℝ) ^ (-γ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpowγ_inv hpowγ_nn) (by norm_num)
          _ = (1 / 2 : ℝ) * (n : ℝ) ^ (-γ) := by ring
      exact (mul_le_mul_of_nonneg_left hexp_le (by norm_num)).trans h10_le
    have htv_total :
        |expect (xorPMF D_m (noisePMF m ρ hρ_icc)) f -
            expect (xorPMF D' (noisePMF m ρ hρ_icc)) f| ≤
          2 * tvDist D_m D' :=
      htv_exp.trans (mul_le_mul_of_nonneg_left htv_noise (by norm_num))
    calc |expect (uniformPMF m) f - expect (xorPMF D_m (noisePMF m ρ hρ_icc)) f|
        ≤ |expect (uniformPMF m) f - expect (xorPMF D' (noisePMF m ρ hρ_icc)) f| +
            |expect (xorPMF D_m (noisePMF m ρ hρ_icc)) f -
              expect (xorPMF D' (noisePMF m ρ hρ_icc)) f| := htri
      _ ≤ 10 * (Real.exp 1 * ρ) ^ ((k : ℝ) / 2) + 2 * tvDist D_m D' :=
          add_le_add h7i htv_total
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-γ) + (1 / 2 : ℝ) * (n : ℝ) ^ (-γ) :=
          add_le_add h7i_bd htv_bd
      _ = (n : ℝ) ^ (-γ) := by ring

end Papers.lipics_ccc_2024_18
