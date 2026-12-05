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
public import Papers.lipics_ccc_2024_18.KrawtchoukBounds
public import Papers.lipics_ccc_2024_18.SmallBiasDistance

import CslibFrontier.Foundations.BooleanAnalysis.Bonami
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted Symmetric Small-Bias Distributions: Shared Base Bounds (Section 4)

Shared binomial-entropy bounds, Krawtchouk symmetry identities, symmetric-distribution Fourier
helpers, Fourier band decompositions (`fEnds`, `fMid`, `midTerm`), conditioning helpers, and
exponential-decay bounds used by both Section 4.1 (`ShiftedSymmetric.lean`) and Section 4.2
(`ShiftedSymmetricGeneral.lean`) of Derksen, Ivanov, Lee, and Viola (LIPIcs CCC 2024,
`doi:10.4230/LIPIcs.CCC.2024.18`). All results are proved from standard Lean axioms with zero
`sorry`.
-/

public section

namespace Papers.lipics_ccc_2024_18

open Cslib Cslib.BitString Finset PaperLib.BooleanFunction
open scoped BigOperators ENNReal

private lemma expect_eq_sum {n : ℕ} (D : PMF (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) :
    expect D f = ∑ x : Fin n → Bool, (D x).toReal * f x := rfl

private lemma prob_eq_expect {n : ℕ} (D : PMF (Fin n → Bool)) (P : (Fin n → Bool) → Prop)
    [DecidablePred P] : prob D P = expect D (fun x ↦ if P x then 1 else 0) := rfl

private lemma krawtchoukBar_eq {n k : ℕ} (x : Fin n → Bool) :
    krawtchoukBar n k x = ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, chi ℝ S x := rfl

private lemma normKrawtchoukBar_eq {n k : ℕ} (x : Fin n → Bool) :
    normKrawtchoukBar n k x = krawtchoukBar n k x / (n.choose k : ℝ) := rfl

private lemma binEntropy2_eq (p : ℝ) : binEntropy2 p = Real.binEntropy p / Real.log 2 := rfl

/-! ### Part 1: Elementary Binomial-Entropy and Krawtchouk Symmetry Helpers -/

private lemma two_rpow_neg_mul_binEntropy2 {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) :
    (2 : ℝ) ^ (-((n : ℝ) * binEntropy2 ((m : ℝ) / (n : ℝ)))) =
      ((m : ℝ) / (n : ℝ)) ^ m * (1 - (m : ℝ) / (n : ℝ)) ^ (n - m) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
  · simp [binEntropy2_eq, Real.binEntropy_zero]
  · rcases eq_or_lt_of_le hm with rfl | hmn
    · simp [binEntropy2_eq, div_self hnpos.ne', Real.binEntropy_one]
    · have hp : 0 < (m : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr hmpos) hnpos
      have h1p : 0 < 1 - (m : ℝ) / (n : ℝ) := by
        rw [sub_pos, div_lt_one hnpos]; exact_mod_cast hmn
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hexp :
          Real.log 2 * -((n : ℝ) * binEntropy2 ((m : ℝ) / (n : ℝ))) =
            (m : ℝ) * Real.log ((m : ℝ) / (n : ℝ)) +
              ((n - m : ℕ) : ℝ) * Real.log (1 - (m : ℝ) / (n : ℝ)) := by
        rw [binEntropy2_eq, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        simp only [Real.negMulLog]
        rw [Nat.cast_sub hm]; field_simp [hlog2, hnpos.ne']; ring
      rw [hexp, Real.exp_add, ← Real.log_pow, ← Real.log_pow,
        Real.exp_log (pow_pos hp m), Real.exp_log (pow_pos h1p (n - m))]

/-- Elementary binomial-entropy lower bound without Stirling:
$\binom{n}{\ell} \ge \frac{1}{n+1} 2^{n H(\ell/n)}$ for $0 < n$ and $\ell \le n$. -/
theorem choose_ge_inv_succ_mul_two_pow_binEntropy2 {n l : ℕ} (hn : 0 < n) (hl : l ≤ n) :
    ((n + 1 : ℝ)⁻¹) * (2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ))) ≤
      (n.choose l : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le (Nat.zero_le l) with rfl | _
  · simp only [Nat.cast_zero, zero_div, binEntropy2_eq, Real.binEntropy_zero, mul_zero,
      Real.rpow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one]
    exact inv_le_one_of_one_le₀ (by linarith)
  · rcases eq_or_lt_of_le hl with rfl | hln
    · simp only [div_self hnpos.ne', binEntropy2_eq, Real.binEntropy_one, zero_div, mul_zero,
        Real.rpow_zero, mul_one, Nat.choose_self, Nat.cast_one]
      exact inv_le_one_of_one_le₀ (by linarith)
    · let p : ℝ := (l : ℝ) / (n : ℝ)
      have h1p : 0 < 1 - p := by rw [sub_pos, div_lt_one hnpos]; exact_mod_cast hln
      let term : ℕ → ℝ := fun j ↦ (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)
      have hsum : ∑ j ∈ range (n + 1), term j = 1 := by
        have := add_pow p (1 - p) n
        rw [add_sub_cancel, one_pow] at this
        rw [this]
        exact sum_congr rfl fun j _ ↦ by dsimp only [term]; ring
      have hstep : ∀ j < n,
          term (j + 1) * ((j + 1 : ℝ) * (1 - p)) = term j * ((n - j : ℝ) * p) := fun j hj ↦ by
        have hch : (n.choose (j + 1) : ℝ) * (j + 1 : ℝ) =
            (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_succ_right_eq n j
        have hsub : n - (j + 1) + 1 = n - j := by omega
        dsimp only [term]
        rw [Nat.cast_sub hj.le] at hch
        calc (n.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - (j + 1)) *
              ((j + 1 : ℝ) * (1 - p))
            = ((n.choose (j + 1) : ℝ) * (j + 1 : ℝ)) * (p ^ j * p) *
                ((1 - p) ^ (n - (j + 1)) * (1 - p)) := by rw [pow_succ]; ring
          _ = ((n.choose j : ℝ) * (n - j : ℝ)) * (p ^ j * p) * (1 - p) ^ (n - j) := by
              rw [hch, ← pow_succ, ← pow_succ, hsub]
          _ = _ := by ring
      have hmono : ∀ j < l, term j ≤ term (j + 1) := fun j hj ↦ by
        have hden : 0 < (j + 1 : ℝ) * (1 - p) := by positivity
        have hnum : (j + 1 : ℝ) * (1 - p) ≤ (n - j : ℝ) * p := by
          have hj1 : (j : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ l)
          have hdiff : ((n : ℝ) - j) * p - ((j : ℝ) + 1) * (1 - p) =
              ((n : ℝ) * ((l : ℝ) - ((j : ℝ) + 1)) + (l : ℝ)) / (n : ℝ) := by
            dsimp only [p]; field_simp [hnpos.ne']; ring
          have hnn : 0 ≤ ((n : ℝ) * ((l : ℝ) - ((j : ℝ) + 1)) + (l : ℝ)) / (n : ℝ) :=
            div_nonneg (add_nonneg (mul_nonneg hnpos.le (sub_nonneg.mpr hj1)) (Nat.cast_nonneg l))
              hnpos.le
          linarith
        have h1 : term j * ((j + 1 : ℝ) * (1 - p)) ≤ term j * ((n - j : ℝ) * p) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
        rw [← hstep j (hj.trans hln)] at h1
        exact le_of_mul_le_mul_right h1 hden
      have hanti : ∀ j, l ≤ j → j < n → term (j + 1) ≤ term j := fun j hlj hj ↦ by
        have hden : 0 < (j + 1 : ℝ) * (1 - p) := by positivity
        have hnum : (n - j : ℝ) * p ≤ (j + 1 : ℝ) * (1 - p) := by
          have hlj' : (l : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlj
          have hln' : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hln.le
          have hdiff : ((j : ℝ) + 1) * (1 - p) - ((n : ℝ) - j) * p =
              ((n : ℝ) * ((j : ℝ) - (l : ℝ)) + ((n : ℝ) - (l : ℝ))) / (n : ℝ) := by
            dsimp only [p]; field_simp [hnpos.ne']; ring
          have hnn : 0 ≤ ((n : ℝ) * ((j : ℝ) - (l : ℝ)) + ((n : ℝ) - (l : ℝ))) / (n : ℝ) :=
            div_nonneg (add_nonneg (mul_nonneg hnpos.le (sub_nonneg.mpr hlj'))
              (sub_nonneg.mpr hln')) hnpos.le
          linarith
        have h1 : term j * ((n - j : ℝ) * p) ≤ term j * ((j + 1 : ℝ) * (1 - p)) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
        rw [← hstep j hj] at h1
        exact le_of_mul_le_mul_right h1 hden
      have hle_left : ∀ b ≤ l, ∀ j ≤ b, term j ≤ term b := fun b hbl ↦ by
        induction b with
        | zero => intro j hj; rw [Nat.le_zero.mp hj]
        | succ b ih =>
          intro j hj
          rcases eq_or_lt_of_le hj with rfl | hlt
          · exact le_rfl
          · exact (ih (by omega) j (by omega)).trans (hmono b (by omega))
      have hle_right : ∀ d : ℕ, l + d ≤ n → term (l + d) ≤ term l := fun d ↦ by
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ih =>
          intro hd
          exact (hanti (l + d) (by omega) (by omega)).trans (ih (by omega))
      have hmax : ∀ j ∈ range (n + 1), term j ≤ term l := fun j hj ↦ by
        rcases le_total j l with hjl | hlj
        · exact hle_left l le_rfl j hjl
        · have h := hle_right (j - l) (by have := mem_range.mp hj; omega)
          rwa [Nat.add_sub_cancel' hlj] at h
      have h1_le : 1 ≤ (n + 1 : ℝ) * term l := by
        calc (1 : ℝ) = ∑ j ∈ range (n + 1), term j := hsum.symm
          _ ≤ ∑ _j ∈ range (n + 1), term l := sum_le_sum hmax
          _ = (n + 1 : ℝ) * term l := by simp [nsmul_eq_mul]
      have hent : p ^ l * (1 - p) ^ (n - l) =
          ((2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ))))⁻¹ := by
        rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        exact (two_rpow_neg_mul_binEntropy2 hn hl).symm
      have hpow_pos : 0 < (2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ))) := by positivity
      have hinv : (n + 1 : ℝ)⁻¹ ≤ term l := (inv_le_iff_one_le_mul₀' (by positivity)).mpr h1_le
      calc (n + 1 : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ)))
          ≤ term l * (2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hinv hpow_pos.le
        _ = (n.choose l : ℝ) *
              (p ^ l * (1 - p) ^ (n - l) *
                (2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ)))) := by
            dsimp only [term]; ring
        _ = (n.choose l : ℝ) := by
            rw [hent, inv_mul_cancel₀ hpow_pos.ne', mul_one]

/-- Standard binomial upper bound $\binom{n}{\ell} \le (e n / \ell)^\ell$ for $1 \le \ell \le n$. -/
theorem choose_le_exp_div {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    (n.choose l : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (l : ℝ)) ^ l := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hl1 hln)
  have h1 : (n.choose l : ℝ) * ((l : ℝ) / (n : ℝ)) ^ l ≤ (1 + (l : ℝ) / (n : ℝ)) ^ n := by
    rw [add_comm (1 : ℝ), add_pow]
    refine (Finset.single_le_sum (f := fun j ↦ ((l : ℝ) / (n : ℝ)) ^ j * (1 : ℝ) ^ (n - j) *
      (n.choose j : ℝ)) (fun _ _ ↦ by positivity)
      (mem_range.mpr (Nat.lt_succ_of_le hln))).trans_eq' ?_
    simp [one_pow]; ring
  have h2 : (1 + (l : ℝ) / (n : ℝ)) ^ n ≤ Real.exp (l : ℝ) := by
    calc (1 + (l : ℝ) / (n : ℝ)) ^ n
        ≤ (Real.exp ((l : ℝ) / (n : ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp ((l : ℝ) / (n : ℝ))]) n
      _ = Real.exp (l : ℝ) := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hnpos.ne']
  have h3 := (le_div_iff₀ (by positivity : 0 < ((l : ℝ) / (n : ℝ)) ^ l)).mpr (h1.trans h2)
  refine h3.trans_eq ?_
  rw [show Real.exp (l : ℝ) = (Real.exp 1) ^ l by rw [← Real.exp_nat_mul, mul_one],
    div_pow, div_div_eq_mul_div, ← mul_pow, ← div_pow]

private lemma sum_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : (Fin n → Bool) → ℝ) :
    ∑ x : Fin n → Bool, g (x ∘ σ) = ∑ y : Fin n → Bool, g y := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.piCongrLeft' (fun _ ↦ Bool) σ
  have he : ∀ x : Fin n → Bool, x ∘ σ = e.symm x := fun x ↦ by ext i; simp [e]
  simp_rw [he]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

private lemma exists_perm_image_eq {n : ℕ} {S T : Finset (Fin n)} (hST : S.card = T.card) :
    ∃ σ : Equiv.Perm (Fin n), S.map σ.toEmbedding = T := by
  classical
  have h1 : Fintype.card { i : Fin n // i ∈ S } = Fintype.card { i : Fin n // i ∈ T } := by
    simpa only [Fintype.card_coe] using hST
  have h2 : Fintype.card { i : Fin n // i ∉ S } = Fintype.card { i : Fin n // i ∉ T } := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, hST]
  let e1 := Fintype.equivOfCardEq h1
  let e2 := Fintype.equivOfCardEq h2
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ if hi : i ∈ S then (e1 ⟨i, hi⟩).1 else (e2 ⟨i, hi⟩).1
      invFun := fun j ↦ if hj : j ∈ T then (e1.symm ⟨j, hj⟩).1 else (e2.symm ⟨j, hj⟩).1
      left_inv := fun i ↦ by
        by_cases hi : i ∈ S <;> [simp [hi, (e1 ⟨i, hi⟩).2]; simp [hi, (e2 ⟨i, hi⟩).2]]
      right_inv := fun j ↦ by
        by_cases hj : j ∈ T <;>
          [simp [hj, (e1.symm ⟨j, hj⟩).2]; simp [hj, (e2.symm ⟨j, hj⟩).2]] }
  refine ⟨σ, ?_⟩
  ext j; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨i, hi, h⟩ ↦ h ▸ by simp [σ, hi, (e1 ⟨i, hi⟩).2],
    fun hj ↦ ⟨(e1.symm ⟨j, hj⟩).1, (e1.symm ⟨j, hj⟩).2, by simp [σ, (e1.symm ⟨j, hj⟩).2]⟩⟩

private lemma krawtchoukBar_sub_abs_eq {n l : ℕ} (hl : l ≤ n) (x : Fin n → Bool) :
    |krawtchoukBar n (n - l) x| = |krawtchoukBar n l x| := by
  have hbij : krawtchoukBar n (n - l) x =
      chi ℝ (univ : Finset (Fin n)) x * krawtchoukBar n l x := by
    rw [krawtchoukBar_eq, krawtchoukBar_eq, Finset.mul_sum]
    refine (Finset.sum_bij (fun S _ ↦ Sᶜ)
      (fun S hS ↦ by
        rw [mem_powersetCard]; refine ⟨subset_univ _, ?_⟩
        rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp hS).2])
      (fun S₁ _ S₂ _ h ↦ compl_inj_iff.mp h)
      (fun T hT ↦ ⟨Tᶜ, by
        rw [mem_powersetCard]; refine ⟨subset_univ _, ?_⟩
        have hTc := (mem_powersetCard.mp hT).2
        have hTn : T.card ≤ n := T.card_le_univ.trans_eq (by simp)
        rw [card_compl, Fintype.card_fin, hTc]; omega, compl_compl T⟩)
      (fun S _ ↦ by
        have hmul : chi ℝ (univ : Finset (Fin n)) x = chi ℝ Sᶜ x * chi ℝ S x := by
          rw [← chi_union disjoint_compl_left, show Sᶜ ∪ S = univ by ext i; simp]
        have := congrArg (· * chi ℝ S x) hmul
        rw [mul_assoc, chi_mul_self, mul_one] at this
        exact this)).symm
  rw [hbij, abs_mul, abs_chi, one_mul]

private lemma normKrawtchoukBar_sub_abs_eq {n l : ℕ} (hl : l ≤ n) (x : Fin n → Bool) :
    |normKrawtchoukBar n (n - l) x| = |normKrawtchoukBar n l x| := by
  rw [normKrawtchoukBar_eq, normKrawtchoukBar_eq, abs_div, abs_div, krawtchoukBar_sub_abs_eq hl,
    Nat.choose_symm hl]

/-! ### Part 2: Symmetric-Distribution Fourier Expansion Helpers -/

/-- The coordinatewise XOR of two independent symmetric distributions is symmetric. -/
theorem isSymmetricDist_xorPMF {n : ℕ} {D₁ D₂ : PMF (Fin n → Bool)}
    (h₁ : IsSymmetricDist D₁) (h₂ : IsSymmetricDist D₂) :
    IsSymmetricDist (xorPMF D₁ D₂) := by
  intro σ z
  have hchar (D : PMF (Fin n → Bool)) (w : Fin n → Bool) :
      (D w).toReal = expect D (fun y ↦ if y = w then 1 else 0) := by
    rw [expect_eq_sum]; simp
  have h1 : (xorPMF D₁ D₂ (z ∘ σ)).toReal =
      expect D₁ (fun x ↦ expect D₂ (fun y ↦ if x + y = z ∘ σ then (1 : ℝ) else 0)) := by
    rw [hchar, expect_xorPMF]
  have h2 : (xorPMF D₁ D₂ z).toReal =
      expect D₁ (fun x ↦ expect D₂ (fun y ↦ if x + y = z then (1 : ℝ) else 0)) := by
    rw [hchar, expect_xorPMF]
  have htoReal : (xorPMF D₁ D₂ (z ∘ σ)).toReal = (xorPMF D₁ D₂ z).toReal := by
    rw [h1, h2]
    simp only [expect_eq_sum]
    refine (sum_comp_perm σ (fun x ↦ (D₁ x).toReal *
      ∑ y, (D₂ y).toReal * if x + y = z ∘ σ then (1 : ℝ) else 0)).symm.trans ?_
    refine sum_congr rfl fun x _ ↦ ?_
    rw [h₁ σ x]
    congr 1
    refine (sum_comp_perm σ (fun y ↦ (D₂ y).toReal *
      if x ∘ σ + y = z ∘ σ then (1 : ℝ) else 0)).symm.trans ?_
    refine sum_congr rfl fun y _ ↦ ?_
    rw [h₂ σ y]
    have hcomp : x ∘ σ + y ∘ σ = (x + y) ∘ σ := rfl
    have heq : (x ∘ σ + y ∘ σ = z ∘ σ) ↔ (x + y = z) := by
      rw [hcomp]
      exact ⟨fun h ↦ funext fun i ↦ by simpa using congrFun h (σ.symm i), fun h ↦ by rw [h]⟩
    simp [heq]
  exact (ENNReal.toReal_eq_toReal_iff' ((xorPMF D₁ D₂).apply_ne_top _)
    ((xorPMF D₁ D₂).apply_ne_top _)).mp htoReal

/-- For a symmetric distribution $D$ and any subset $S$ of size $\ell$,
$\mathbb{E}[D^S] = \mathbb{E}[N\bar{K}(\ell, 1^\top D)]$. -/
theorem expect_chi_eq_expect_normKrawtchoukBar_of_isSymmetricDist {n l : ℕ}
    {D : PMF (Fin n → Bool)} (hD : IsSymmetricDist D) {S : Finset (Fin n)} (hS : S.card = l) :
    expect D (chi ℝ S) = expect D (normKrawtchoukBar n l) := by
  have hln : l ≤ n := hS ▸ S.card_le_univ.trans_eq (by simp)
  have hch_ne : (n.choose l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hln).ne'
  have hT_eq : ∀ T ∈ (univ : Finset (Fin n)).powersetCard l,
      expect D (chi ℝ T) = expect D (chi ℝ S) := fun T hT ↦ by
    obtain ⟨σ, hσ⟩ := exists_perm_image_eq ((mem_powersetCard.mp hT).2.trans hS.symm)
    rw [← hσ]
    have hchi : ∀ x : Fin n → Bool,
        chi ℝ (T.map σ.toEmbedding) x = chi ℝ T (x ∘ σ) := fun x ↦ by
      simp only [chi_eq_prod_signVal, Finset.prod_map, Equiv.coe_toEmbedding, Function.comp_apply]
    rw [expect_eq_sum, expect_eq_sum]
    exact (sum_comp_perm σ (fun y ↦ (D y).toReal * chi ℝ T y)).symm.trans
      (sum_congr rfl fun x _ ↦ by rw [hD σ x, ← hchi x])
  have hsum : (n.choose l : ℝ) * expect D (chi ℝ S) = expect D (krawtchoukBar n l) := by
    have hcon := sum_congr rfl hT_eq
    rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul] at hcon
    rw [← hcon]
    simp_rw [expect_eq_sum, krawtchoukBar_eq, mul_sum]
    exact Finset.sum_comm
  rw [expect_eq_sum, expect_eq_sum] at hsum
  rw [expect_eq_sum, expect_eq_sum]
  symm
  calc ∑ x : Fin n → Bool, (D x).toReal * normKrawtchoukBar n l x
      = (∑ x : Fin n → Bool, (D x).toReal * krawtchoukBar n l x) / (n.choose l : ℝ) := by
        rw [Finset.sum_div]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [normKrawtchoukBar_eq, mul_div_assoc]
    _ = ((n.choose l : ℝ) * ∑ x : Fin n → Bool, (D x).toReal * chi ℝ S x) /
          (n.choose l : ℝ) := by
        rw [← hsum]
    _ = ∑ x : Fin n → Bool, (D x).toReal * chi ℝ S x := mul_div_cancel_left₀ _ hch_ne

/-- Fourier upper bound for symmetric distributions supported on $|1^\top x| \le t$
(via Corollary 16). -/
theorem abs_expect_chi_le_of_isSymmetricDist_bound {n l : ℕ} {D : PMF (Fin n → Bool)} {t : ℝ}
    (hl1 : 1 ≤ l) (hD : IsSymmetricDist D) (ht : ∀ x, 0 < (D x).toReal → |signSum x| ≤ t)
    {S : Finset (Fin n)} (hS : S.card = l) :
    |expect D (chi ℝ S)| ≤ ((l : ℝ) / (n : ℝ) + t ^ 2 / (n : ℝ) ^ 2) ^ ((l : ℝ) / 2) := by
  have hln : l ≤ n := hS ▸ S.card_le_univ.trans_eq (by simp)
  rw [expect_chi_eq_expect_normKrawtchoukBar_of_isSymmetricDist hD hS, expect_eq_sum]
  calc |∑ x : Fin n → Bool, (D x).toReal * normKrawtchoukBar n l x|
      ≤ ∑ x : Fin n → Bool, |(D x).toReal * normKrawtchoukBar n l x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : Fin n → Bool, (D x).toReal * |normKrawtchoukBar n l x| :=
        sum_congr rfl fun x _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ x : Fin n → Bool, (D x).toReal *
          ((l : ℝ) / (n : ℝ) + t ^ 2 / (n : ℝ) ^ 2) ^ ((l : ℝ) / 2) := by
        refine sum_le_sum fun x _ ↦ ?_
        rcases ENNReal.toReal_nonneg.eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left ?_ hpos.le
          refine (abs_normKrawtchoukBar_le hl1 hln x).trans
            (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
          have hsq : signSum x ^ 2 ≤ t ^ 2 := by
            rw [← sq_abs (signSum x)]
            exact pow_le_pow_left₀ (abs_nonneg _) (ht x hpos) 2
          gcongr
    _ = ((l : ℝ) / (n : ℝ) + t ^ 2 / (n : ℝ) ^ 2) ^ ((l : ℝ) / 2) := by
        rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]

/-- Entropy-based Fourier upper bound for symmetric distributions supported on
$|1^\top x| \le t$ (via Corollary 18). -/
theorem choose_mul_abs_expect_chi_le_binEntropy2_of_isSymmetricDist_bound {n l : ℕ}
    {D : PMF (Fin n → Bool)} {t : ℝ} (hn : 0 < n) (hD : IsSymmetricDist D)
    (ht : ∀ x, 0 < (D x).toReal → |signSum x| ≤ t)
    {S : Finset (Fin n)} (hS : S.card = l) :
    (n.choose l : ℝ) * |expect D (chi ℝ S)| ≤
      (2 : ℝ) ^ (((n : ℝ) / 2) * (binEntropy2 ((l : ℝ) / (n : ℝ)) + t ^ 2 / (n : ℝ) ^ 2)) := by
  have hln : l ≤ n := hS ▸ S.card_le_univ.trans_eq (by simp)
  have hch_pos : 0 < (n.choose l : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hln)
  rw [expect_chi_eq_expect_normKrawtchoukBar_of_isSymmetricDist hD hS, expect_eq_sum]
  calc (n.choose l : ℝ) * |∑ x : Fin n → Bool, (D x).toReal * normKrawtchoukBar n l x|
      = |∑ x : Fin n → Bool, (D x).toReal * krawtchoukBar n l x| := by
        rw [← abs_of_pos hch_pos, ← abs_mul, Finset.mul_sum]
        congr 1; refine sum_congr rfl fun x _ ↦ ?_
        rw [normKrawtchoukBar_eq]; field_simp [hch_pos.ne']
    _ ≤ ∑ x : Fin n → Bool, (D x).toReal * |krawtchoukBar n l x| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ x : Fin n → Bool, (D x).toReal *
          (2 : ℝ) ^ (((n : ℝ) / 2) * (binEntropy2 ((l : ℝ) / (n : ℝ)) + t ^ 2 / (n : ℝ) ^ 2)) := by
        refine sum_le_sum fun x _ ↦ ?_
        rcases ENNReal.toReal_nonneg.eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left ?_ hpos.le
          refine (abs_krawtchoukBar_le_binEntropy2_sq hn hln x).trans
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
          have hsq : signSum x ^ 2 ≤ t ^ 2 := by
            rw [← sq_abs (signSum x)]
            exact pow_le_pow_left₀ (abs_nonneg _) (ht x hpos) 2
          gcongr
    _ = (2 : ℝ) ^ (((n : ℝ) / 2) *
          (binEntropy2 ((l : ℝ) / (n : ℝ)) + t ^ 2 / (n : ℝ) ^ 2)) := by
        rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]

/-! ### Part 3: Middle-Frequency Fourier Bounds and Exponential Decay Helpers -/

/-- Low- and high-degree Fourier truncation
$f_{\mathrm{ends}}(x) = \sum_{|S| \le k \text{ or } |S| \ge n - k} \widehat{f}(S) \chi_S(x)$. -/
@[expose]
noncomputable def fEnds (n k : ℕ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ k ∨ n - k ≤ S.card),
    fourierCoeff f S * chi ℝ S x

/-- Middle-degree Fourier truncation
$f_{\mathrm{mid}}(x) = \sum_{k < |S| < n - k} \widehat{f}(S) \chi_S(x)$. -/
@[expose]
noncomputable def fMid (n k : ℕ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ k < S.card ∧ S.card < n - k),
    fourierCoeff f S * chi ℝ S x

/-- Decomposition $f = f_{\mathrm{ends}} + f_{\mathrm{mid}}$ whenever $2k < n$. -/
theorem f_eq_fEnds_add_fMid {n k : ℕ} (h2k : 2 * k < n) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    f x = fEnds n k f x + fMid n k f x := by
  have hpart := (Finset.sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin n)))
    (fun S : Finset (Fin n) ↦ S.card ≤ k ∨ n - k ≤ S.card)
    (fun S ↦ fourierCoeff f S * chi ℝ S x)).symm
  rw [← sum_fourierCoeff_mul_chi f x, hpart]
  congr 1
  refine sum_congr (by ext S; simp only [mem_filter, mem_univ, true_and]; omega) (fun _ _ ↦ rfl)

/-- Level-$\ell$ contribution $\binom{n}{\ell}^{-1/2} \mathbb{E}[|N\bar{K}(\ell, 1^\top D)|]
\cdot |\bar{K}(\ell, 1^\top z)|$ in the middle-frequency bound. -/
@[expose]
noncomputable def midTerm (n l : ℕ) (D : PMF (Fin n → Bool)) (z : Fin n → Bool) : ℝ :=
  (n.choose l : ℝ) ^ (-(1 / 2 : ℝ)) * expect D (fun x ↦ |normKrawtchoukBar n l x|) *
    |krawtchoukBar n l z|

/-- Nonnegativity of `midTerm`. -/
theorem midTerm_nonneg (n l : ℕ) (D : PMF (Fin n → Bool)) (z : Fin n → Bool) :
    0 ≤ midTerm n l D z := by
  unfold midTerm
  rw [expect_eq_sum]
  refine mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_) (abs_nonneg _)
  exact sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)

/-- Middle-frequency expectation bound for a symmetric bounded function $f$ under a shifted
symmetric distribution $z + D$. -/
theorem abs_expect_fMid_le_two_sum_midTerm {n k : ℕ} (h2k : 2 * k < n)
    {D : PMF (Fin n → Bool)} (hD : IsSymmetricDist D) (z : Fin n → Bool)
    {f : (Fin n → Bool) → ℝ} (hf : BooleanFunction.IsSymmetric f) (hf1 : ∀ x, |f x| ≤ 1) :
    |expect D (fun x ↦ fMid n k f (z + x))| ≤
      2 * ∑ l ∈ Icc (k + 1) (n / 2), midTerm n l D z := by
  have hexp : expect D (fun x ↦ fMid n k f (z + x)) =
      ∑ m ∈ Ioo k (n - k), ∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
        fourierCoeff f S * chi ℝ S z * expect D (chi ℝ S) := by
    unfold fMid
    have hchi_add : ∀ (S : Finset (Fin n)) (x : Fin n → Bool),
        chi ℝ S (z + x) = chi ℝ S z * chi ℝ S x := fun S x ↦ by
      simp only [chi_eq_prod_signVal, Pi.add_apply, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ signVal_add_bool (z i) (x i)
    conv_lhs => rw [expect_eq_sum]; simp only [hchi_add, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hmaps : ∀ S ∈ univ.filter (fun S : Finset (Fin n) ↦ k < S.card ∧ S.card < n - k),
        S.card ∈ Ioo k (n - k) := fun S hS ↦ mem_Ioo.mpr (mem_filter.mp hS).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun m hm ↦ ?_
    have hfilt : (univ.filter (fun S : Finset (Fin n) ↦ k < S.card ∧ S.card < n - k)).filter
        (fun S ↦ S.card = m) = (univ : Finset (Fin n)).powersetCard m := by
      ext S; simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rw [h]; exact mem_Ioo.mp hm, h⟩⟩
    rw [hfilt]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [expect_eq_sum]
    calc ∑ x : Fin n → Bool, (D x).toReal * (fourierCoeff f S * (chi ℝ S z * chi ℝ S x))
        = ∑ x : Fin n → Bool, (fourierCoeff f S * chi ℝ S z) * ((D x).toReal * chi ℝ S x) :=
          sum_congr rfl fun x _ ↦ by ring
      _ = fourierCoeff f S * chi ℝ S z * ∑ x : Fin n → Bool, (D x).toReal * chi ℝ S x :=
          (Finset.mul_sum _ _ _).symm
  have hlevel : ∀ m ∈ Ioo k (n - k),
      |∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
        fourierCoeff f S * chi ℝ S z * expect D (chi ℝ S)| ≤ midTerm n (min m (n - m)) D z := by
    intro m hm
    have hm_oo := mem_Ioo.mp hm
    have hmn : m ≤ n := by omega
    obtain ⟨S₀, hS₀⟩ := Finset.powersetCard_nonempty.mpr
      (by simpa using hmn : m ≤ (univ : Finset (Fin n)).card)
    have hS₀_card : S₀.card = m := (mem_powersetCard.mp hS₀).2
    have hsum_eq : ∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
        fourierCoeff f S * chi ℝ S z * expect D (chi ℝ S) =
        fourierCoeff f S₀ * expect D (chi ℝ S₀) * krawtchoukBar n m z := by
      rw [krawtchoukBar_eq, Finset.mul_sum]
      refine sum_congr rfl fun S hS ↦ ?_
      have hScard : S.card = m := (mem_powersetCard.mp hS).2
      have hfc : fourierCoeff f S = fourierCoeff f S₀ :=
        fourierCoeff_eq_of_isSymmetric hf (hScard.trans hS₀_card.symm)
      have hchi : expect D (chi ℝ S) = expect D (chi ℝ S₀) := by
        rw [expect_chi_eq_expect_normKrawtchoukBar_of_isSymmetricDist hD hScard,
          expect_chi_eq_expect_normKrawtchoukBar_of_isSymmetricDist hD hS₀_card]
      rw [hfc, hchi]; ring
    rw [hsum_eq, abs_mul, abs_mul]
    set l := min m (n - m)
    have hch_eq : n.choose m = n.choose (min m (n - m)) := by
      rcases le_total m (n - m) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, ← Nat.choose_symm hmn]
    have hkraw_eq : |krawtchoukBar n m z| = |krawtchoukBar n (min m (n - m)) z| := by
      rcases le_total m (n - m) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h]
        have heq : m = n - (n - m) := by omega
        conv_lhs => rw [heq]
        exact krawtchoukBar_sub_abs_eq (by omega) z
    have hexp_le : |expect D (chi ℝ S₀)| ≤
        expect D (fun x ↦ |normKrawtchoukBar n (min m (n - m)) x|) := by
      rw [expect_chi_eq_expect_normKrawtchoukBar_of_isSymmetricDist hD hS₀_card, expect_eq_sum,
        expect_eq_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      congr 1
      rcases le_total m (n - m) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h]
        have heq : m = n - (n - m) := by omega
        conv_lhs => rw [heq]
        exact normKrawtchoukBar_sub_abs_eq (by omega) x
    have hfc_le : |fourierCoeff f S₀| ≤ (n.choose l : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← hch_eq]
      exact abs_fourierCoeff_le_inv_sqrt_choose hf hf1 hS₀_card
    calc |fourierCoeff f S₀| * |expect D (chi ℝ S₀)| * |krawtchoukBar n m z|
        ≤ (n.choose l : ℝ) ^ (-(1 / 2 : ℝ)) *
            expect D (fun x ↦ |normKrawtchoukBar n l x|) * |krawtchoukBar n l z| := by
          rw [← hkraw_eq]
          gcongr
      _ = midTerm n l D z := rfl
  have hsplit : ∑ m ∈ Ioo k (n - k), midTerm n (min m (n - m)) D z ≤
      2 * ∑ l ∈ Icc (k + 1) (n / 2), midTerm n l D z := by
    have hpart : Ioo k (n - k) = Icc (k + 1) (n / 2) ∪ Ioo (n / 2) (n - k) := by
      ext m; simp only [mem_Ioo, mem_union, mem_Icc]; omega
    have hdisj : Disjoint (Icc (k + 1) (n / 2)) (Ioo (n / 2) (n - k)) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [mem_Icc] at hm1; simp only [mem_Ioo] at hm2; omega
    rw [hpart, sum_union hdisj]
    have h1 : ∑ m ∈ Icc (k + 1) (n / 2), midTerm n (min m (n - m)) D z =
        ∑ l ∈ Icc (k + 1) (n / 2), midTerm n l D z := by
      refine sum_congr rfl fun m hm ↦ ?_
      have hm' := mem_Icc.mp hm
      rw [min_eq_left (by omega)]
    have h2 : ∑ m ∈ Ioo (n / 2) (n - k), midTerm n (min m (n - m)) D z ≤
        ∑ l ∈ Icc (k + 1) (n / 2), midTerm n l D z := by
      have hmin : ∀ m ∈ Ioo (n / 2) (n - k), min m (n - m) = n - m := fun m hm ↦ by
        have := mem_Ioo.mp hm; exact min_eq_right (by omega)
      rw [sum_congr rfl fun m hm ↦ congrArg (fun l ↦ midTerm n l D z) (hmin m hm)]
      rw [← Finset.sum_image (f := fun l ↦ midTerm n l D z) (g := fun m ↦ n - m)
        (fun m₁ hm₁ m₂ hm₂ h ↦ by
          have h1' := mem_Ioo.mp hm₁; have h2' := mem_Ioo.mp hm₂; dsimp only at h; omega)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_)
        (fun _ _ _ ↦ midTerm_nonneg _ _ _ _)
      rcases Finset.mem_image.mp hl with ⟨m, hm, rfl⟩
      have := mem_Ioo.mp hm
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    rw [h1]; linarith
  rw [hexp]
  calc |∑ m ∈ Ioo k (n - k), ∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
        fourierCoeff f S * chi ℝ S z * expect D (chi ℝ S)|
      ≤ ∑ m ∈ Ioo k (n - k), |∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
          fourierCoeff f S * chi ℝ S z * expect D (chi ℝ S)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Ioo k (n - k), midTerm n (min m (n - m)) D z := sum_le_sum hlevel
    _ ≤ 2 * ∑ l ∈ Icc (k + 1) (n / 2), midTerm n l D z := hsplit

/-- Krawtchouk upper bound on `midTerm` (via Corollary 16 and $\binom{n}{\ell} \le (en/\ell)^\ell$).
-/
theorem midTerm_le_krawtchouk {n l : ℕ} {D : PMF (Fin n → Bool)} {z : Fin n → Bool}
    {t s : ℝ} (hl1 : 1 ≤ l) (hln : l ≤ n)
    (ht : ∀ x, 0 < (D x).toReal → |signSum x| ≤ t) (hs : |signSum z| ≤ s) :
    midTerm n l D z ≤
      (Real.exp 1 * ((n : ℝ) / (l : ℝ)) *
        ((l : ℝ) / (n : ℝ) + t ^ 2 / (n : ℝ) ^ 2) *
        ((l : ℝ) / (n : ℝ) + s ^ 2 / (n : ℝ) ^ 2)) ^ ((l : ℝ) / 2) := by
  have hch_pos : 0 < (n.choose l : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hln)
  have hexp_le : expect D (fun x ↦ |normKrawtchoukBar n l x|) ≤
      ((l : ℝ) / (n : ℝ) + t ^ 2 / (n : ℝ) ^ 2) ^ ((l : ℝ) / 2) := by
    rw [expect_eq_sum]
    calc ∑ x : Fin n → Bool, (D x).toReal * |normKrawtchoukBar n l x|
        ≤ ∑ x : Fin n → Bool, (D x).toReal *
            ((l : ℝ) / (n : ℝ) + t ^ 2 / (n : ℝ) ^ 2) ^ ((l : ℝ) / 2) := by
          refine sum_le_sum fun x _ ↦ ?_
          rcases ENNReal.toReal_nonneg.eq_or_lt with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ hpos.le
            refine (abs_normKrawtchoukBar_le hl1 hln x).trans
              (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
            have hsq : signSum x ^ 2 ≤ t ^ 2 := by
              rw [← sq_abs (signSum x)]
              exact pow_le_pow_left₀ (abs_nonneg _) (ht x hpos) 2
            gcongr
      _ = ((l : ℝ) / (n : ℝ) + t ^ 2 / (n : ℝ) ^ 2) ^ ((l : ℝ) / 2) := by
          rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]
  have hkraw_le : |krawtchoukBar n l z| ≤
      (n.choose l : ℝ) * ((l : ℝ) / (n : ℝ) + s ^ 2 / (n : ℝ) ^ 2) ^ ((l : ℝ) / 2) := by
    refine (abs_krawtchoukBar_le hl1 hln z).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
        hch_pos.le)
    have hsq : signSum z ^ 2 ≤ s ^ 2 := by
      rw [← sq_abs (signSum z)]
      exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    gcongr
  have hsqrt_ch : (n.choose l : ℝ) ^ (-(1 / 2 : ℝ)) * (n.choose l : ℝ) =
      (n.choose l : ℝ) ^ ((1 : ℝ) / 2) := by
    calc (n.choose l : ℝ) ^ (-(1 / 2 : ℝ)) * (n.choose l : ℝ)
        = (n.choose l : ℝ) ^ (-(1 / 2 : ℝ)) * (n.choose l : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (n.choose l : ℝ) ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add hch_pos _ _).symm
      _ = (n.choose l : ℝ) ^ ((1 : ℝ) / 2) := by norm_num
  have hch_rpow : (n.choose l : ℝ) ^ ((1 : ℝ) / 2) ≤
      (Real.exp 1 * ((n : ℝ) / (l : ℝ))) ^ ((l : ℝ) / 2) := by
    have hle := Real.rpow_le_rpow hch_pos.le (choose_le_exp_div hl1 hln)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine hle.trans_eq ?_
    have hexp_mul : (l : ℝ) * (1 / 2 : ℝ) = (l : ℝ) / 2 := by ring
    rw [← Real.rpow_natCast _ l, ← Real.rpow_mul (by positivity), hexp_mul, mul_div_assoc]
  have hterm : midTerm n l D z ≤
      (Real.exp 1 * ((n : ℝ) / (l : ℝ))) ^ ((l : ℝ) / 2) *
        ((l : ℝ) / (n : ℝ) + t ^ 2 / (n : ℝ) ^ 2) ^ ((l : ℝ) / 2) *
        ((l : ℝ) / (n : ℝ) + s ^ 2 / (n : ℝ) ^ 2) ^ ((l : ℝ) / 2) := by
    unfold midTerm
    calc (n.choose l : ℝ) ^ (-(1 / 2 : ℝ)) * expect D (fun x ↦ |normKrawtchoukBar n l x|) *
          |krawtchoukBar n l z|
        ≤ (n.choose l : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((l : ℝ) / (n : ℝ) + t ^ 2 / (n : ℝ) ^ 2) ^ ((l : ℝ) / 2) *
            ((n.choose l : ℝ) *
              ((l : ℝ) / (n : ℝ) + s ^ 2 / (n : ℝ) ^ 2) ^ ((l : ℝ) / 2)) := by
          gcongr
      _ = ((n.choose l : ℝ) ^ (-(1 / 2 : ℝ)) * (n.choose l : ℝ)) *
            ((l : ℝ) / (n : ℝ) + t ^ 2 / (n : ℝ) ^ 2) ^ ((l : ℝ) / 2) *
            ((l : ℝ) / (n : ℝ) + s ^ 2 / (n : ℝ) ^ 2) ^ ((l : ℝ) / 2) := by ring
      _ ≤ _ := by rw [hsqrt_ch]; gcongr
  refine hterm.trans_eq ?_
  rw [← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]

/-- General entropy upper bound on `midTerm` (via Corollary 18 and
`choose_ge_inv_succ_mul_two_pow_binEntropy2`). -/
theorem midTerm_le_entropy_of_rate {n l : ℕ} {D : PMF (Fin n → Bool)} {z : Fin n → Bool}
    {t s c : ℝ} (hn : 0 < n) (hln : l ≤ n)
    (ht : ∀ x, 0 < (D x).toReal → |signSum x| ≤ t) (hs : |signSum z| ≤ s)
    (hc : c ≤ (1 / 2 : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ)) -
      (t ^ 2 / (n : ℝ) ^ 2 + s ^ 2 / (n : ℝ) ^ 2) / 2) :
    midTerm n l D z ≤ (n + 1 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * c)) := by
  have hch_pos : 0 < (n.choose l : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hln)
  have hexp_kraw : (n.choose l : ℝ) * expect D (fun x ↦ |normKrawtchoukBar n l x|) ≤
      (2 : ℝ) ^ (((n : ℝ) / 2) * (binEntropy2 ((l : ℝ) / (n : ℝ)) + t ^ 2 / (n : ℝ) ^ 2)) := by
    rw [expect_eq_sum, Finset.mul_sum]
    calc ∑ x : Fin n → Bool, (n.choose l : ℝ) * ((D x).toReal * |normKrawtchoukBar n l x|)
        = ∑ x : Fin n → Bool, (D x).toReal * |krawtchoukBar n l x| := by
          refine sum_congr rfl fun x _ ↦ ?_
          rw [normKrawtchoukBar_eq, abs_div, abs_of_pos hch_pos]; field_simp [hch_pos.ne']
      _ ≤ ∑ x : Fin n → Bool, (D x).toReal *
            (2 : ℝ) ^ (((n : ℝ) / 2) * (binEntropy2 ((l : ℝ) / (n : ℝ)) +
              t ^ 2 / (n : ℝ) ^ 2)) := by
          refine sum_le_sum fun x _ ↦ ?_
          rcases ENNReal.toReal_nonneg.eq_or_lt with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ hpos.le
            refine (abs_krawtchoukBar_le_binEntropy2_sq hn hln x).trans
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
            have hsq : signSum x ^ 2 ≤ t ^ 2 := by
              rw [← sq_abs (signSum x)]; exact pow_le_pow_left₀ (abs_nonneg _) (ht x hpos) 2
            gcongr
      _ = _ := by rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]
  have hkraw_ent : |krawtchoukBar n l z| ≤
      (2 : ℝ) ^ (((n : ℝ) / 2) * (binEntropy2 ((l : ℝ) / (n : ℝ)) + s ^ 2 / (n : ℝ) ^ 2)) := by
    refine (abs_krawtchoukBar_le_binEntropy2_sq hn hln z).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hsq : signSum z ^ 2 ≤ s ^ 2 := by
      rw [← sq_abs (signSum z)]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    gcongr
  have hch_rpow : (n.choose l : ℝ) ^ (-(1 / 2 : ℝ)) * expect D (fun x ↦ |normKrawtchoukBar n l x|) =
      (n.choose l : ℝ) ^ (-(3 / 2 : ℝ)) *
        ((n.choose l : ℝ) * expect D (fun x ↦ |normKrawtchoukBar n l x|)) := by
    rw [← mul_assoc]; congr 1
    calc (n.choose l : ℝ) ^ (-(1 / 2 : ℝ))
        = (n.choose l : ℝ) ^ (-(3 / 2 : ℝ) + 1) := by norm_num
      _ = (n.choose l : ℝ) ^ (-(3 / 2 : ℝ)) * (n.choose l : ℝ) ^ (1 : ℝ) :=
          Real.rpow_add hch_pos _ _
      _ = (n.choose l : ℝ) ^ (-(3 / 2 : ℝ)) * (n.choose l : ℝ) := by rw [Real.rpow_one]
  have hmid_bd : midTerm n l D z ≤
      (n.choose l : ℝ) ^ (-(3 / 2 : ℝ)) *
        (2 : ℝ) ^ (((n : ℝ) / 2) *
          (2 * binEntropy2 ((l : ℝ) / (n : ℝ)) + t ^ 2 / (n : ℝ) ^ 2 + s ^ 2 / (n : ℝ) ^ 2)) := by
    unfold midTerm
    rw [hch_rpow]
    calc (n.choose l : ℝ) ^ (-(3 / 2 : ℝ)) *
          ((n.choose l : ℝ) * expect D (fun x ↦ |normKrawtchoukBar n l x|)) *
          |krawtchoukBar n l z|
        ≤ (n.choose l : ℝ) ^ (-(3 / 2 : ℝ)) *
            (2 : ℝ) ^ (((n : ℝ) / 2) * (binEntropy2 ((l : ℝ) / (n : ℝ)) + t ^ 2 / (n : ℝ) ^ 2)) *
            (2 : ℝ) ^ (((n : ℝ) / 2) * (binEntropy2 ((l : ℝ) / (n : ℝ)) +
              s ^ 2 / (n : ℝ) ^ 2)) := by
          gcongr
      _ = (n.choose l : ℝ) ^ (-(3 / 2 : ℝ)) *
            ((2 : ℝ) ^ (((n : ℝ) / 2) * (binEntropy2 ((l : ℝ) / (n : ℝ)) + t ^ 2 / (n : ℝ) ^ 2)) *
            (2 : ℝ) ^ (((n : ℝ) / 2) * (binEntropy2 ((l : ℝ) / (n : ℝ)) +
              s ^ 2 / (n : ℝ) ^ 2))) := by
          ring
      _ = _ := by
          rw [← Real.rpow_add (by norm_num)]
          congr 2; ring
  have hch_inv : (n.choose l : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      (n + 1 : ℝ) ^ (3 / 2 : ℝ) *
        (2 : ℝ) ^ (-((3 / 2 : ℝ) * ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ))))) := by
    have hlow := choose_ge_inv_succ_mul_two_pow_binEntropy2 hn hln
    have hpos_lhs :
        0 < (n + 1 : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ))) :=
      mul_pos (inv_pos.mpr (by positivity)) (by positivity)
    have hpow := Real.rpow_le_rpow_of_nonpos hpos_lhs hlow (by norm_num : -(3 / 2 : ℝ) ≤ 0)
    refine hpow.trans_eq ?_
    have hexp : (n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ)) * -(3 / 2 : ℝ) =
        -((3 / 2 : ℝ) * ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ)))) := by ring
    rw [Real.mul_rpow (inv_nonneg.mpr (by positivity)) (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hexp, neg_neg]
  calc midTerm n l D z
      ≤ (n + 1 : ℝ) ^ (3 / 2 : ℝ) *
          ((2 : ℝ) ^ (-((3 / 2 : ℝ) * ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ))))) *
          (2 : ℝ) ^ (((n : ℝ) / 2) *
            (2 * binEntropy2 ((l : ℝ) / (n : ℝ)) + t ^ 2 / (n : ℝ) ^ 2 +
              s ^ 2 / (n : ℝ) ^ 2))) := by
        calc midTerm n l D z ≤ _ := hmid_bd
          _ ≤ ((n + 1 : ℝ) ^ (3 / 2 : ℝ) *
                (2 : ℝ) ^ (-((3 / 2 : ℝ) * ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ)))))) *
                _ := by gcongr
          _ = _ := by ring
    _ = (n + 1 : ℝ) ^ (3 / 2 : ℝ) *
          (2 : ℝ) ^ (-((n : ℝ) * ((1 / 2 : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ)) -
            (t ^ 2 / (n : ℝ) ^ 2 + s ^ 2 / (n : ℝ) ^ 2) / 2))) := by
        rw [← Real.rpow_add (by norm_num)]; congr 2; ring
    _ ≤ (n + 1 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * c)) := by
        gcongr
        norm_num

/-- Entropy upper bound on `midTerm` for $\ell \in (n/4, n/2]$. -/
theorem midTerm_le_entropy {n l : ℕ} {D : PMF (Fin n → Bool)} {z : Fin n → Bool}
    {t s : ℝ} (hn : 0 < n) (hl_lo : n < 4 * l) (hl_hi : 2 * l ≤ n)
    (ht : ∀ x, 0 < (D x).toReal → |signSum x| ≤ t) (hs : |signSum z| ≤ s)
    (hts : t ^ 2 / (n : ℝ) ^ 2 + s ^ 2 / (n : ℝ) ^ 2 ≤ 3 / 8) :
    midTerm n l D z ≤ (n + 1 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (3 / 16 : ℝ))) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbin_ge : (3 / 4 : ℝ) ≤ binEntropy2 ((l : ℝ) / (n : ℝ)) := by
    set γ : ℝ := (l : ℝ) / (n : ℝ) - 1 / 2
    have hlo : (1 / 4 : ℝ) ≤ (l : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hnpos]
      linarith [show (n : ℝ) ≤ 4 * (l : ℝ) by exact_mod_cast (by omega : n ≤ 4 * l)]
    have hhi : (l : ℝ) / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hnpos]
      linarith [show 2 * (l : ℝ) ≤ (n : ℝ) by exact_mod_cast hl_hi]
    have hγ : |γ| ≤ 1 / 4 := by
      rw [abs_le]; dsimp only [γ]; constructor <;> linarith
    have hH := binEntropy2_half_add_ge (by linarith : |γ| ≤ 1 / 2)
    rw [show 1 / 2 + γ = (l : ℝ) / (n : ℝ) by dsimp only [γ]; ring] at hH
    have h4 : 4 * γ ^ 2 ≤ 1 / 4 := by
      have : γ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hγ 2
      linarith
    linarith
  exact midTerm_le_entropy_of_rate hn (by omega) ht hs (by linarith)

/-- Entropy upper bound on `midTerm` for $\ell \in (n/8, n/2]$. -/
theorem midTerm_le_entropy_eighth {n l : ℕ} {D : PMF (Fin n → Bool)} {z : Fin n → Bool}
    {t s : ℝ} (hn : 0 < n) (hl_lo : n < 8 * l) (hl_hi : 2 * l ≤ n)
    (ht : ∀ x, 0 < (D x).toReal → |signSum x| ≤ t) (hs : |signSum z| ≤ s)
    (hts : t ^ 2 / (n : ℝ) ^ 2 + s ^ 2 / (n : ℝ) ^ 2 ≤ 1 / 8) :
    midTerm n l D z ≤ (n + 1 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (5 / 32 : ℝ))) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbin_ge : (7 / 16 : ℝ) ≤ binEntropy2 ((l : ℝ) / (n : ℝ)) := by
    set γ : ℝ := (l : ℝ) / (n : ℝ) - 1 / 2
    have hlo : (1 / 8 : ℝ) ≤ (l : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hnpos]
      linarith [show (n : ℝ) ≤ 8 * (l : ℝ) by exact_mod_cast (by omega : n ≤ 8 * l)]
    have hhi : (l : ℝ) / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hnpos]
      linarith [show 2 * (l : ℝ) ≤ (n : ℝ) by exact_mod_cast hl_hi]
    have hγ : |γ| ≤ 3 / 8 := by
      rw [abs_le]; dsimp only [γ]; constructor <;> linarith
    have hH := binEntropy2_half_add_ge (by linarith : |γ| ≤ 1 / 2)
    rw [show 1 / 2 + γ = (l : ℝ) / (n : ℝ) by dsimp only [γ]; ring] at hH
    have h4 : 4 * γ ^ 2 ≤ 9 / 16 := by
      have : γ ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hγ 2
      linarith
    linarith
  exact midTerm_le_entropy_of_rate hn (by omega) ht hs (by linarith)

/-- Geometric-ratio finite sum bound. -/
theorem geom_ratio_sum_le (A B : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a : ℕ → ℝ)
    (ha_nn : ∀ j, 0 ≤ a j) (hstep : ∀ j ∈ Ico A B, a (j + 1) ≤ r * a j) :
    ∑ j ∈ Icc A B, a j ≤ (1 - r)⁻¹ * a A := by
  by_cases hAB : B < A
  · rw [Icc_eq_empty (not_le.mpr hAB), sum_empty]
    exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hr1).le) (ha_nn A)
  · have hpow_d : ∀ d : ℕ, A + d ≤ B → a (A + d) ≤ r ^ d * a A := fun d ↦ by
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        calc a (A + (d + 1)) = a ((A + d) + 1) := by ring_nf
          _ ≤ r * a (A + d) := hstep (A + d) (mem_Ico.mpr ⟨by omega, by omega⟩)
          _ ≤ r * (r ^ d * a A) := mul_le_mul_of_nonneg_left (ih (by omega)) hr0
          _ = r ^ (d + 1) * a A := by rw [pow_succ']; ring
    have hpow : ∀ j ∈ Icc A B, a j ≤ r ^ (j - A) * a A := fun j hj ↦ by
      have hjA : A ≤ j := (mem_Icc.mp hj).1
      have hjB : j ≤ B := (mem_Icc.mp hj).2
      have h := hpow_d (j - A) (by omega)
      rwa [Nat.add_sub_cancel' hjA] at h
    have hsum_geom : ∑ j ∈ Icc A B, r ^ (j - A) ≤ (1 - r)⁻¹ := by
      have hbij : ∑ j ∈ Icc A B, r ^ (j - A) = ∑ d ∈ range (B - A + 1), r ^ d :=
        sum_bij (fun j _ ↦ j - A) (fun j hj ↦ mem_range.mpr (by
          have := mem_Icc.mp hj; omega))
          (fun j₁ hj₁ j₂ hj₂ h ↦ by
            have := mem_Icc.mp hj₁; have := mem_Icc.mp hj₂; omega)
          (fun d hd ↦ ⟨A + d, mem_Icc.mpr ⟨by omega, by
            have := mem_range.mp hd; omega⟩, Nat.add_sub_cancel_left A d⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, geom_sum_eq hr1.ne]
      have hden : 0 < 1 - r := sub_pos.mpr hr1
      rw [← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ hden, inv_mul_cancel₀ hden.ne']
      linarith [pow_nonneg hr0 (B - A + 1)]
    calc ∑ j ∈ Icc A B, a j
        ≤ ∑ j ∈ Icc A B, r ^ (j - A) * a A := sum_le_sum hpow
      _ = (∑ j ∈ Icc A B, r ^ (j - A)) * a A := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 - r)⁻¹ * a A := mul_le_mul_of_nonneg_right hsum_geom (ha_nn A)

/-- Polynomial-vs-exponential bound $x^m \le M \cdot 2^{c x}$ for $x \ge 0$ and $c > 0$. -/
theorem pow_le_const_mul_two_rpow (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, 0 ≤ x → x ^ m ≤ M * (2 : ℝ) ^ (c * x) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, one_pos, fun x hx ↦ ?_⟩
    simp only [pow_zero, one_mul]
    exact Real.one_le_rpow (by norm_num) (mul_nonneg hc.le hx)
  · set α : ℝ := c * Real.log 2 / (m : ℝ)
    have hα : 0 < α := by positivity
    refine ⟨α⁻¹ ^ m, pow_pos (inv_pos.mpr hα) m, fun x hx ↦ ?_⟩
    have hlin : α * x ≤ Real.exp (α * x) := by linarith [Real.add_one_le_exp (α * x)]
    have hpow := pow_le_pow_left₀ (mul_nonneg hα.le hx) hlin m
    rw [mul_pow, ← Real.exp_nat_mul] at hpow
    have hexp : Real.exp ((m : ℝ) * (α * x)) = (2 : ℝ) ^ (c * x) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      dsimp only [α]; field_simp [(Nat.cast_pos.mpr hm).ne']
    rw [hexp] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (pow_nonneg (inv_nonneg.mpr hα.le) m)
    refine hmul.trans_eq' ?_
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hα.ne', one_pow, one_mul]

/-- Exponential decay beats inverse polynomial: $r^n \le M n^{-cm}$ for $0 < r < 1$. -/
theorem geom_base_le_const_mul_rpow {r c : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (m : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n → r ^ (n : ℝ) ≤ M * (n : ℝ) ^ (-(c * (m : ℝ))) := by
  have hlog : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrate : 0 < (-Real.log r) / (c * Real.log 2) := by positivity
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := pow_le_const_mul_two_rpow m hrate
  refine ⟨M₁ ^ c, Real.rpow_pos_of_pos hM₁_pos c, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrn_pos : 0 < r ^ (n : ℝ) := Real.rpow_pos_of_pos hr0 _
  have hbd : (n : ℝ) ^ m ≤ M₁ * (r ^ (n : ℝ)) ^ (-c⁻¹) := by
    refine (hM₁ (n : ℝ) hn_pos.le).trans_eq ?_
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos hr0, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 2; field_simp [hlog2.ne', hc.ne']
  have hr_bd := Real.rpow_le_rpow (by positivity) hbd hc.le
  rw [← Real.rpow_natCast (n : ℝ) m, ← Real.rpow_mul hn_pos.le,
    Real.mul_rpow hM₁_pos.le (Real.rpow_nonneg hrn_pos.le _),
    ← Real.rpow_mul hrn_pos.le, neg_mul, inv_mul_cancel₀ hc.ne', Real.rpow_neg_one] at hr_bd
  have hmul : (n : ℝ) ^ (c * (m : ℝ)) * r ^ (n : ℝ) ≤ M₁ ^ c := by
    have h := mul_le_mul_of_nonneg_right hr_bd hrn_pos.le
    rwa [mul_assoc, inv_mul_cancel₀ hrn_pos.ne', mul_one, mul_comm (m : ℝ) c] at h
  calc r ^ (n : ℝ)
      = (n : ℝ) ^ (c * (m : ℝ)) * r ^ (n : ℝ) * (n : ℝ) ^ (-(c * (m : ℝ))) := by
        rw [mul_comm ((n : ℝ) ^ (c * (m : ℝ))), mul_assoc, ← Real.rpow_add hn_pos,
          add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ M₁ ^ c * (n : ℝ) ^ (-(c * (m : ℝ))) :=
        mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hn_pos.le _)

/-! ### Part 4: Conditioning and End-Band Fourier Helpers -/

private lemma choose_le_pow_self (n j : ℕ) : n.choose j ≤ n ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hmul := Nat.choose_succ_right_eq n j
    have h1 : n.choose (j + 1) * (j + 1) ≤ n ^ j * n := by
      calc n.choose (j + 1) * (j + 1) = n.choose j * (n - j) := hmul
        _ ≤ n ^ j * n := Nat.mul_le_mul ih (Nat.sub_le n j)
    have h2 : n.choose (j + 1) * 1 ≤ n.choose (j + 1) * (j + 1) :=
      Nat.mul_le_mul_left _ (Nat.succ_pos j)
    rw [← pow_succ] at h1
    omega

private lemma sum_choose_le_succ_pow (n k : ℕ) :
    ∑ j ∈ range (k + 1), n.choose j ≤ (n + 1) ^ k := by
  have hgeom : ∀ m : ℕ, ∑ j ∈ range (m + 1), n ^ j ≤ (n + 1) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ (n + 1), pow_succ n, mul_add, mul_one]
      have hnpow : n ^ m ≤ (n + 1) ^ m := Nat.pow_le_pow_left (Nat.le_succ n) m
      have h1 : n ^ m * n ≤ (n + 1) ^ m * n := Nat.mul_le_mul_right n hnpow
      omega
  exact (sum_le_sum fun j _ ↦ choose_le_pow_self n j).trans (hgeom k)

private lemma card_ends_band_le {n k : ℕ} (hkn : k ≤ n) :
    (univ.filter (fun S : Finset (Fin n) ↦
      (0 < S.card ∧ S.card ≤ k) ∨ n - k ≤ S.card)).card ≤ 2 * (n + 1) ^ k := by
  let A : Finset (Finset (Fin n)) := (range (k + 1)).biUnion (univ.powersetCard)
  let B : Finset (Finset (Fin n)) :=
    (range (k + 1)).biUnion fun j ↦ (univ : Finset (Fin n)).powersetCard (n - j)
  have hsub : univ.filter (fun S : Finset (Fin n) ↦
      (0 < S.card ∧ S.card ≤ k) ∨ n - k ≤ S.card) ⊆ A ∪ B := by
    intro S hS
    rcases (mem_filter.mp hS).2 with ⟨_, hSk⟩ | hSnk
    · exact mem_union_left B (mem_biUnion.mpr ⟨S.card, mem_range.mpr (by omega),
        mem_powersetCard.mpr ⟨subset_univ S, rfl⟩⟩)
    · have hSn : S.card ≤ n := S.card_le_univ.trans_eq (by simp)
      refine mem_union_right A (mem_biUnion.mpr ⟨n - S.card, mem_range.mpr (by omega),
        mem_powersetCard.mpr ⟨subset_univ S, by omega⟩⟩)
  have hA : A.card ≤ (n + 1) ^ k := by
    calc A.card ≤ ∑ j ∈ range (k + 1), ((univ : Finset (Fin n)).powersetCard j).card :=
          card_biUnion_le
      _ = ∑ j ∈ range (k + 1), n.choose j := sum_congr rfl fun j _ ↦ by
          rw [card_powersetCard, card_univ, Fintype.card_fin]
      _ ≤ (n + 1) ^ k := sum_choose_le_succ_pow n k
  have hB : B.card ≤ (n + 1) ^ k := by
    calc B.card ≤ ∑ j ∈ range (k + 1), ((univ : Finset (Fin n)).powersetCard (n - j)).card :=
          card_biUnion_le
      _ = ∑ j ∈ range (k + 1), n.choose j := sum_congr rfl fun j hj ↦ by
          have hjn : j ≤ n := by have := mem_range.mp hj; omega
          rw [card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_symm hjn]
      _ ≤ (n + 1) ^ k := sum_choose_le_succ_pow n k
  calc (univ.filter _).card ≤ (A ∪ B).card := card_le_card hsub
    _ ≤ A.card + B.card := card_union_le A B
    _ ≤ 2 * (n + 1) ^ k := by omega

/-- Existence of a conditioned symmetric distribution $D' = D \mid G$ on a permutation-invariant
event $G$ of positive probability, together with its pointwise density and TV-distance bound. -/
theorem cond_symm_exists {n : ℕ} (D : PMF (Fin n → Bool)) (hD : IsSymmetricDist D)
    (G : Finset (Fin n → Bool))
    (hGsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool), x ∘ σ ∈ G ↔ x ∈ G)
    (hG : 0 < prob D (· ∈ G)) :
    ∃ D' : PMF (Fin n → Bool),
      IsSymmetricDist D' ∧
      (∀ x, 0 < (D' x).toReal → x ∈ G) ∧
      tvDist D D' ≤ 1 - prob D (· ∈ G) ∧
      (∀ x, (D' x).toReal = if x ∈ G then (D x).toReal / prob D (· ∈ G) else 0) := by
  let pG : ℝ := prob D (· ∈ G)
  have hnn : ∀ x : Fin n → Bool, 0 ≤ if x ∈ G then (D x).toReal / pG else 0 := fun x ↦ by
    split_ifs
    · exact div_nonneg ENNReal.toReal_nonneg hG.le
    · exact le_refl 0
  have hsum : ∑ x : Fin n → Bool, (if x ∈ G then (D x).toReal / pG else 0) = 1 := by
    have hprob : pG = ∑ x : Fin n → Bool, if x ∈ G then (D x).toReal else 0 := by
      rw [show pG = prob D (· ∈ G) from rfl, prob_eq_expect, expect_eq_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ G <;> simp [hx]
    have hdiv : ∑ x : Fin n → Bool, (if x ∈ G then (D x).toReal / pG else 0) =
        (∑ x : Fin n → Bool, if x ∈ G then (D x).toReal else 0) / pG := by
      rw [Finset.sum_div]
      exact sum_congr rfl fun x _ ↦ by split_ifs <;> simp
    rw [hdiv, ← hprob, div_self hG.ne']
  let D' : PMF (Fin n → Bool) :=
    PMF.ofFintype (fun x ↦ if x ∈ G then ENNReal.ofReal ((D x).toReal / pG) else 0) <| by
      have hite : ∀ x : Fin n → Bool,
          (if x ∈ G then ENNReal.ofReal ((D x).toReal / pG) else 0) =
            ENNReal.ofReal (if x ∈ G then (D x).toReal / pG else 0) := fun x ↦ by
        split_ifs <;> simp
      simp_rw [hite]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnn x), hsum, ENNReal.ofReal_one]
  have hD'_toReal : ∀ x, (D' x).toReal = if x ∈ G then (D x).toReal / pG else 0 := fun x ↦ by
    by_cases hx : x ∈ G
    · simp only [D', hx, ↓reduceIte, PMF.ofFintype_apply]
      exact ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hG.le)
    · simp [D', hx]
  refine ⟨D', isSymmetricDist_cond_of_spec hD hGsym hD'_toReal, fun x hx ↦ ?_,
    tvDist_cond_le_of_spec D D' G hG hD'_toReal, hD'_toReal⟩
  by_contra hxG
  rw [hD'_toReal, ite_eq_right_iff.mpr fun h ↦ absurd h hxG] at hx
  exact lt_irrefl 0 hx

/-- Every Fourier coefficient of a bounded function $f : \{-1, 1\}^n \to [-1, 1]$ has
$|\widehat{f}(S)| \le 1$. -/
theorem abs_fourierCoeff_le_one {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf1 : ∀ x, |f x| ≤ 1)
    (S : Finset (Fin n)) : |fourierCoeff f S| ≤ 1 := by
  have hsq : fourierCoeff f S ^ 2 ≤ 1 := by
    calc fourierCoeff f S ^ 2
        ≤ ∑ T : Finset (Fin n), fourierCoeff f T ^ 2 :=
          Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_univ S)
      _ = 𝔼 x : Fin n → Bool, f x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq f).symm
      _ ≤ 𝔼 _x : Fin n → Bool, (1 : ℝ) := expect_le_expect fun x _ ↦ by
          have h2 := pow_le_pow_left₀ (abs_nonneg (f x)) (hf1 x) 2
          rwa [sq_abs, one_pow] at h2
      _ = 1 := by simp
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (fourierCoeff f S)]

/-- End-band Fourier error bound $|\mathbb{E}[f_{\mathrm{ends}}(z + D)] - \mathbb{E}[f]| \le
2 (n + 1)^k \varepsilon'$ for an $\varepsilon'$-biased distribution $D$. -/
theorem abs_expect_fEnds_sub_le {n k : ℕ} (h2k : 2 * k < n) (D : PMF (Fin n → Bool))
    {ε' : ℝ} (hε' : 0 ≤ ε') (hD : IsEpsBiased D ε') (z : Fin n → Bool)
    {f : (Fin n → Bool) → ℝ} (hf1 : ∀ x, |f x| ≤ 1) :
    |expect D (fun x ↦ fEnds n k f (z + x)) - expect (uniformPMF n) f| ≤
      2 * (n + 1 : ℝ) ^ k * ε' := by
  have hchi_add : ∀ (S : Finset (Fin n)) (x : Fin n → Bool),
      chi ℝ S (z + x) = chi ℝ S z * chi ℝ S x := fun S x ↦ by
    simp only [chi_eq_prod_signVal, Pi.add_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ signVal_add_bool (z i) (x i)
  let ends := univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ k ∨ n - k ≤ S.card)
  let ends₀ :=
    univ.filter (fun S : Finset (Fin n) ↦ (0 < S.card ∧ S.card ≤ k) ∨ n - k ≤ S.card)
  have h0_mem : (∅ : Finset (Fin n)) ∈ ends := by
    simp [ends]
  have hsub_ends : ends.erase ∅ = ends₀ := by
    ext S; simp only [mem_erase, mem_filter, mem_univ, true_and, ends, ends₀]
    constructor
    · rintro ⟨hne, h1 | h2⟩
      · exact Or.inl ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne), h1⟩
      · exact Or.inr h2
    · rintro (⟨hpos, h1⟩ | h2)
      · exact ⟨(Finset.card_pos.mp hpos).ne_empty, Or.inl h1⟩
      · have hne : S ≠ ∅ := by intro h; subst h; simp at h2; omega
        exact ⟨hne, Or.inr h2⟩
  have hexp : expect D (fun x ↦ fEnds n k f (z + x)) =
      ∑ S ∈ ends, fourierCoeff f S * chi ℝ S z * expect D (chi ℝ S) := by
    unfold fEnds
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
  rw [hexp, ← Finset.add_sum_erase _ _ h0_mem, h0, add_sub_cancel_left, hsub_ends]
  calc |∑ S ∈ ends₀, fourierCoeff f S * chi ℝ S z * expect D (chi ℝ S)|
      ≤ ∑ S ∈ ends₀, |fourierCoeff f S * chi ℝ S z * expect D (chi ℝ S)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ ends₀, ε' := by
        refine sum_le_sum fun S hS ↦ ?_
        rw [abs_mul, abs_mul, abs_chi, mul_one]
        have hSpos : 0 < S.card := by
          rcases (mem_filter.mp hS).2 with ⟨hpos, _⟩ | h2
          · exact hpos
          · omega
        have hSn : S.card ≤ n := S.card_le_univ.trans_eq (by simp)
        calc |fourierCoeff f S| * |expect D (chi ℝ S)|
            ≤ 1 * ε' := mul_le_mul (abs_fourierCoeff_le_one hf1 S) (hD S hSpos hSn)
                (abs_nonneg _) zero_le_one
          _ = ε' := one_mul ε'
    _ = (ends₀.card : ℝ) * ε' := by simp [nsmul_eq_mul]
    _ ≤ (2 * (n + 1 : ℝ) ^ k) * ε' := by
        refine mul_le_mul_of_nonneg_right ?_ hε'
        exact_mod_cast card_ends_band_le (by omega : k ≤ n)
    _ = 2 * (n + 1 : ℝ) ^ k * ε' := by ring

end Papers.lipics_ccc_2024_18
