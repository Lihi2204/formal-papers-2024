module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Zaimi, "On the distances between
   Pisot numbers generating the same number field", arXiv:2402.06182,
   https://arxiv.org/abs/2402.06182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2402_06182.PisotDensity
public import Papers.arxiv_2402_06182.SalemLemmas

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Main Results on Differences of Field Pisot Numbers (Theorem 1.1 and Corollary 1.2)

This module formalizes Section 4 of Toufik Zaïmi, *On the distances between Pisot numbers
generating the same number field* (`arXiv:2402.06182v1`, lines 689--849), establishing
Theorem 1.1(i)--(iii) and Corollary 1.2 (lines 171--190):
- `infinite_pow_sub_one_mem_pisotFieldSet`: for any real number field `K` of degree `≥ 2` and
  `α ∈ ℘_K` with positive real conjugates, `α ^ q - 1 ∈ ℘_K` for infinitely many `q ≥ 1`.
- `infinite_pow_add_one_mem_pisotFieldSet_of_all_nonreal`: when all embeddings other than the
  identity are non-real, `α ^ n + 1 ∈ ℘_K` for infinitely many `n ≥ 1`.
- `one_mem_diffSet` and `infinite_pairs_diff_eq_one` (Theorem 1.1(i)): `1 ∈ D_K`, and `1` admits
  infinitely many representations `θ₁ - θ₂` with `θ₁, θ₂ ∈ ℘_K`.
- `pisotFieldSet_subset_diffSet` and `pisotFieldSet_ssubset_diffSet` (Theorem 1.1(ii)):
  `℘_K ⊂ D_K`.
- `mem_diffSet_of_isSalem` (Corollary 1.2): every Salem number `τ` generating `K` over `ℚ` lies in
  `D_K`.
- `diffSet_sdiff_pisotFieldSet_infinite`, `two_le_card_consecDiffSet`, and
  `two_le_ncard_consecDiffSet` (Theorem 1.1(iii)): when `2 ≤ Module.finrank ℚ K`, `D_K \ ℘_K`
  is infinite and `2 ≤ (consecDiffSet K).ncard`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2402.06182».infinite_pow_sub_one_mem_pisotFieldSet`,
  `Papers.«arxiv-2402.06182».infinite_pow_add_one_mem_pisotFieldSet_of_all_nonreal`,
  `Papers.«arxiv-2402.06182».one_mem_diffSet`,
  `Papers.«arxiv-2402.06182».infinite_pairs_diff_eq_one`,
  `Papers.«arxiv-2402.06182».pisotFieldSet_subset_diffSet`,
  `Papers.«arxiv-2402.06182».pisotFieldSet_ssubset_diffSet`,
  `Papers.«arxiv-2402.06182».mem_diffSet_of_isSalem`,
  `Papers.«arxiv-2402.06182».diffSet_sdiff_pisotFieldSet_infinite`,
  `Papers.«arxiv-2402.06182».two_le_card_consecDiffSet`,
  `Papers.«arxiv-2402.06182».two_le_ncard_consecDiffSet`.

## Source correspondence

- `main.tex` (`arXiv:2402.06182v1`, lines 171--190 and Section 4,
  lines 689--849).
-/

namespace Papers.arxiv_2402_06182

open Polynomial NumberField
open scoped IntermediateField

public section

section Helpers

private lemma ringHom_eq_of_eq_on_adjoin {K : Type*} [Field K] [NumberField K] {a : K}
    (hadj : Algebra.adjoin ℚ {a} = ⊤) {σ₁ σ₂ : K →+* ℂ} (heq : σ₁ a = σ₂ a) :
    σ₁ = σ₂ := by
  have hsub : ∀ x ∈ Algebra.adjoin ℚ {a}, σ₁ x = σ₂ x := fun x hx ↦ by
    induction hx using Algebra.adjoin_induction with
    | mem y hy => rw [Set.mem_singleton_iff.mp hy, heq]
    | algebraMap r => rw [eq_ratCast, map_ratCast, map_ratCast]
    | add _ _ _ _ ih1 ih2 => simp [map_add, ih1, ih2]
    | mul _ _ _ _ ih1 ih2 => simp [map_mul, ih1, ih2]
  exact RingHom.ext fun x ↦ hsub x (hadj.symm ▸ Algebra.mem_top)

private lemma exists_ne_identityEmbedding {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (hd : 2 ≤ Module.finrank ℚ K) :
    ∃ σ : K →+* ℂ, σ ≠ identityEmbedding K := by
  have hcard : 1 < (Finset.univ : Finset (K →+* ℂ)).card := by
    rw [Finset.card_univ, NumberField.Embeddings.card K ℂ]
    omega
  obtain ⟨σ, -, hne⟩ := Finset.exists_mem_ne hcard (identityEmbedding K)
  exact ⟨σ, hne⟩

private lemma natCast_mem_pisotFieldSet_of_finrank_eq_one {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] (hd : Module.finrank ℚ K = 1) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ∈ pisotFieldSet K := by
  rw [mem_pisotFieldSet_iff_natDegree]
  refine ⟨TauCeti.isPisot_natCast_iff.mpr hn, ⟨(n : K), map_natCast _ n⟩, ?_⟩
  have hmin : minpoly ℚ (n : ℝ) = X - C (n : ℚ) := by
    refine (minpoly.eq_of_irreducible_of_monic (irreducible_X_sub_C (n : ℚ)) ?_
      (monic_X_sub_C (n : ℚ))).symm
    simp
  rw [hmin, natDegree_X_sub_C, hd]

private lemma adjoin_eq_top_of_mem_pisotFieldSet {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] {a : K} (ha : algebraMap K ℝ a ∈ pisotFieldSet K) :
    Algebra.adjoin ℚ {a} = ⊤ := by
  obtain ⟨_, b, hba, hadj⟩ := id ha
  have hba_eq : b = a := (RingHom.injective (algebraMap K ℝ)) hba
  rwa [← hba_eq]

private lemma norm_pow_add_one_lt_one_aux {z : ℂ} {ω : ℝ} {n : ℕ}
    (hz_pos : 0 < ‖z‖) (hz_lt : ‖z‖ < 1) (hn : 1 ≤ n)
    (hz_polar : z = (‖z‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ω))
    (c : ℤ) (hc : c = 1 ∨ c = -1)
    (hcos : (c : ℝ) * Real.cos (2 * Real.pi * (n : ℝ) * ω) < -(1 / 2)) :
    ‖z ^ n + (c : ℂ)‖ < 1 := by
  have hpow : z ^ n =
      ((‖z‖ ^ n : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (n : ℝ) * ω : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [hz_polar, mul_pow, ← Complex.exp_nat_mul]
    rw [Complex.ofReal_pow]
    congr 2
    push_cast
    ring
  have hre : (z ^ n).re = ‖z‖ ^ n * Real.cos (2 * Real.pi * (n : ℝ) * ω) := by
    rw [hpow, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hnorm_zn : ‖z ^ n‖ = ‖z‖ ^ n := norm_pow z n
  have hr_pos : 0 < ‖z‖ ^ n := pow_pos hz_pos n
  have hr_lt : ‖z‖ ^ n < 1 := pow_lt_one₀ hz_pos.le hz_lt (by omega)
  have hc_sq : (c : ℝ) ^ 2 = 1 := by
    rcases hc with rfl | rfl <;> norm_num
  have hns : Complex.normSq (z ^ n + (c : ℂ)) =
      ‖z‖ ^ n * (‖z‖ ^ n + 2 * ((c : ℝ) * Real.cos (2 * Real.pi * (n : ℝ) * ω))) + 1 := by
    have hc_re : ((c : ℂ)).re = (c : ℝ) := by norm_cast
    have hc_im : ((c : ℂ)).im = 0 := by norm_cast
    have hns_zn : (z ^ n).re ^ 2 + (z ^ n).im ^ 2 = (‖z‖ ^ n) ^ 2 := by
      have h := Complex.normSq_eq_norm_sq (z ^ n)
      rw [Complex.normSq_apply, hnorm_zn, sq] at h
      linarith
    rw [Complex.normSq_apply, Complex.add_re, Complex.add_im, hc_re, hc_im, add_zero]
    rw [show ((z ^ n).re + (c : ℝ)) * ((z ^ n).re + (c : ℝ)) + (z ^ n).im * (z ^ n).im =
        ((z ^ n).re ^ 2 + (z ^ n).im ^ 2) + 2 * (c : ℝ) * (z ^ n).re + (c : ℝ) ^ 2 by ring]
    rw [hns_zn, hc_sq, hre]
    ring
  have hneg : ‖z‖ ^ n + 2 * ((c : ℝ) * Real.cos (2 * Real.pi * (n : ℝ) * ω)) < 0 := by linarith
  have hns_lt : Complex.normSq (z ^ n + (c : ℂ)) < 1 := by
    rw [hns]
    nlinarith [mul_neg_of_pos_of_neg hr_pos hneg]
  rw [Complex.normSq_eq_norm_sq] at hns_lt
  nlinarith [norm_nonneg (z ^ n + (c : ℂ))]

private lemma cos_gt_half_of_abs_lt_pi_div_three {θ : ℝ} (hθ : |θ| < Real.pi / 3) :
    1 / 2 < Real.cos θ := by
  have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos]) hθ
  rw [Real.cos_abs, Real.cos_pi_div_three] at hlt
  exact hlt

private lemma norm_pow_sub_one_lt_one {z : ℂ} {ω : ℝ} {p : ℤ} {q : ℕ}
    (hz_pos : 0 < ‖z‖) (hz_lt : ‖z‖ < 1) (hq : 1 ≤ q)
    (hz_polar : z = (‖z‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ω))
    (happrox : |(q : ℝ) * ω - (p : ℝ)| < 1 / 6) :
    ‖z ^ q - 1‖ < 1 := by
  let θ : ℝ := 2 * Real.pi * ((q : ℝ) * ω - (p : ℝ))
  have hθ_lt : |θ| < Real.pi / 3 := by
    dsimp only [θ]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have h1 := mul_lt_mul_of_pos_left happrox (by positivity : (0 : ℝ) < 2 * Real.pi)
    linarith
  have hcos_eq : Real.cos (2 * Real.pi * (q : ℝ) * ω) = Real.cos θ := by
    have hsplit : 2 * Real.pi * (q : ℝ) * ω = θ + (p : ℤ) * (2 * Real.pi) := by
      dsimp only [θ]; ring
    rw [hsplit, Real.cos_add_int_mul_two_pi]
  have hcos_gt : 1 / 2 < Real.cos (2 * Real.pi * (q : ℝ) * ω) := by
    rw [hcos_eq]
    exact cos_gt_half_of_abs_lt_pi_div_three hθ_lt
  have hmain := norm_pow_add_one_lt_one_aux hz_pos hz_lt hq hz_polar (-1) (Or.inr rfl) (by
    push_cast
    linarith)
  rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg] at hmain
  exact hmain

private lemma norm_pow_add_one_lt_one {z : ℂ} {ω : ℝ} {p : ℤ} {n : ℕ}
    (hz_pos : 0 < ‖z‖) (hz_lt : ‖z‖ < 1) (hn : 1 ≤ n)
    (hz_polar : z = (‖z‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ω))
    (happrox : |(n : ℝ) * ω - (p : ℝ) - 1 / 2| < 1 / 6) :
    ‖z ^ n + 1‖ < 1 := by
  let θ : ℝ := 2 * Real.pi * ((n : ℝ) * ω - (p : ℝ) - 1 / 2)
  have hθ_lt : |θ| < Real.pi / 3 := by
    dsimp only [θ]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have h1 := mul_lt_mul_of_pos_left happrox (by positivity : (0 : ℝ) < 2 * Real.pi)
    linarith
  have hcos_eq : Real.cos (2 * Real.pi * (n : ℝ) * ω) = -Real.cos θ := by
    have hsplit : 2 * Real.pi * (n : ℝ) * ω = (θ + Real.pi) + (p : ℤ) * (2 * Real.pi) := by
      dsimp only [θ]; ring
    rw [hsplit, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
  have hcos_lt : Real.cos (2 * Real.pi * (n : ℝ) * ω) < -(1 / 2) := by
    rw [hcos_eq]
    linarith [cos_gt_half_of_abs_lt_pi_div_three hθ_lt]
  have hmain := norm_pow_add_one_lt_one_aux hz_pos hz_lt hn hz_polar 1 (Or.inl rfl) (by
    push_cast
    linarith)
  rw [Int.cast_one] at hmain
  exact hmain

private lemma exists_infinite_pow_add_int_mem_pisotFieldSet {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] {a : 𝓞 K} (ha : algebraMap K ℝ (a : K) ∈ pisotFieldSet K)
    (c : ℤ) (hc : c = 1 ∨ c = -1)
    (hreal : ∀ σ : K →+* ℝ, σ ≠ algebraMap K ℝ →
      ∀ n : ℕ, 1 ≤ n → |σ (a : K) ^ n + (c : ℝ)| < 1) :
    {n : ℕ | 1 ≤ n ∧
      algebraMap K ℝ ((a ^ n + (c : 𝓞 K) : 𝓞 K) : K) ∈ pisotFieldSet K}.Infinite := by
  classical
  have hadj : Algebra.adjoin ℚ {(a : K)} = ⊤ := adjoin_eq_top_of_mem_pisotFieldSet ha
  have ha' := (algebraMap_mem_pisotFieldSet_iff (a : K)).mp ha
  have hgt : 1 < algebraMap K ℝ (a : K) := ha'.2.1
  have holt : ∀ σ : K →+* ℂ, σ ≠ identityEmbedding K → ‖σ (a : K)‖ < 1 := ha'.2.2
  have ha0 : (a : K) ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hgt
    linarith
  have heval_inj : Function.Injective (fun σ : K →+* ℂ ↦ σ (a : K)) :=
    fun σ₁ σ₂ heq ↦ ringHom_eq_of_eq_on_adjoin hadj heq
  let Spos : Finset (K →+* ℂ) := Finset.univ.filter fun σ ↦ 0 < (σ (a : K)).im
  let s : ℕ := Spos.card
  let e : Spos ≃ Fin s := Spos.equivFin
  let σ_fun : Fin s → (K →+* ℂ) := fun j ↦ (e.symm j : K →+* ℂ)
  let z : Fin s → ℂ := fun j ↦ σ_fun j (a : K)
  let ω : Fin s → ℝ := fun j ↦ (z j).arg / (2 * Real.pi)
  have hz_im : ∀ j, 0 < (z j).im := fun j ↦ (Finset.mem_filter.mp (e.symm j).2).2
  have hσ_ne : ∀ j, σ_fun j ≠ identityEmbedding K := fun j heq ↦ by
    have him := hz_im j
    rw [show z j = σ_fun j (a : K) from rfl, heq, identityEmbedding_apply,
      Complex.ofReal_im] at him
    linarith
  have hz_mem : ∀ j, z j ∈ (minpoly ℚ (algebraMap K ℝ (a : K))).rootSet ℂ := fun j ↦ by
    have hmin : minpoly ℚ (algebraMap K ℝ (a : K)) = minpoly ℚ (a : K) :=
      minpoly.algHom_eq ((Algebra.ofId K ℝ).restrictScalars ℚ) (RingHom.injective _) (a : K)
    rw [hmin, ← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ (a : K)]
    exact ⟨σ_fun j, rfl⟩
  have hz_inj : Function.Injective z :=
    heval_inj.comp (Subtype.val_injective.comp e.symm.injective)
  have hz_conj : ∀ i j, z i ≠ starRingEnd ℂ (z j) := fun i j heq ↦ by
    have him := congrArg Complex.im heq
    simp only [Complex.conj_im] at him
    linarith [hz_im i, hz_im j]
  have hz_polar : ∀ j, z j = (‖z j‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ω j) := by
    intro j
    have harg : 2 * Real.pi * Complex.I * ((ω j : ℝ) : ℂ) = ((z j).arg : ℂ) * Complex.I := by
      dsimp only [ω]
      push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi]
    rw [harg, Complex.norm_mul_exp_arg_mul_I]
  have hli := lemma_3_2_pisot_boyd_pisot ha.1 hz_mem hz_inj hz_conj hz_polar
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (2 : ℝ) hgt
  let η : Fin s → ℝ := fun _ ↦ if c = 1 then 1 / 2 else 0
  refine Set.infinite_of_forall_exists_gt fun M ↦ ?_
  obtain ⟨p, n, hn_gt, hp⟩ := lemma_3_0_kronecker hli η (max (M : ℝ) (n₀ : ℝ))
    (by norm_num : (0 : ℝ) < 1 / 6)
  have hn_M : M < n := Nat.cast_lt.mp ((le_max_left (M : ℝ) n₀).trans_lt hn_gt)
  have hn_n₀ : n₀ < n := Nat.cast_lt.mp ((le_max_right (M : ℝ) n₀).trans_lt hn_gt)
  have hn1 : 1 ≤ n := by omega
  let b : 𝓞 K := a ^ n + (c : 𝓞 K)
  have hb_coe : (b : K) = (a : K) ^ n + (c : K) := by push_cast [b]; rfl
  have hgt_b : 1 < algebraMap K ℝ (b : K) := by
    have hpow : (2 : ℝ) < (algebraMap K ℝ (a : K)) ^ n :=
      hn₀.trans (pow_lt_pow_right₀ hgt hn_n₀)
    have hc_ge : (-1 : ℝ) ≤ (c : ℝ) := by
      rcases hc with rfl | rfl <;> norm_num
    rw [hb_coe, map_add, map_pow, map_intCast]
    linarith
  have hnonreal_lt : ∀ j, ‖σ_fun j (b : K)‖ < 1 := fun j ↦ by
    have hz_pos : 0 < ‖z j‖ := norm_pos_iff.mpr ((map_ne_zero (σ_fun j)).mpr ha0)
    have hz_lt : ‖z j‖ < 1 := holt (σ_fun j) (hσ_ne j)
    have hσb : σ_fun j (b : K) = z j ^ n + (c : ℂ) := by
      rw [hb_coe, map_add, map_pow, map_intCast]
    rw [hσb]
    rcases hc with rfl | rfl
    · have hpj : |(n : ℝ) * ω j - (p j : ℝ) - 1 / 2| < 1 / 6 := by
        simpa [η] using hp j
      push_cast
      exact norm_pow_add_one_lt_one hz_pos hz_lt hn1 (hz_polar j) hpj
    · have hpj : |(n : ℝ) * ω j - (p j : ℝ)| < 1 / 6 := by
        simpa [η] using hp j
      push_cast
      rw [← sub_eq_add_neg]
      exact norm_pow_sub_one_lt_one hz_pos hz_lt hn1 (hz_polar j) hpj
  have holt_b : ∀ σ : K →+* ℂ, σ ≠ identityEmbedding K → ‖σ (b : K)‖ < 1 := by
    intro σ hσ
    by_cases hσ_real : ComplexEmbedding.IsReal σ
    · let σR : K →+* ℝ := ComplexEmbedding.IsReal.embedding hσ_real
      have hσ_eq : Complex.ofRealHom.comp σR = σ := by
        ext x
        simp [σR]
      have hσR_ne : σR ≠ algebraMap K ℝ := fun h_eq ↦ by
        apply hσ
        rw [← hσ_eq, h_eq, identityEmbedding_def]
      have hσb : σ (b : K) = ((σR (a : K) ^ n + (c : ℝ) : ℝ) : ℂ) := by
        rw [← hσ_eq, hb_coe]
        simp
      rw [hσb, Complex.norm_real, Real.norm_eq_abs]
      exact hreal σR hσR_ne n hn1
    · have him_ne : (σ (a : K)).im ≠ 0 := fun him0 ↦ by
        apply hσ_real
        rw [ComplexEmbedding.isReal_iff]
        apply heval_inj
        change starRingEnd ℂ (σ (a : K)) = σ (a : K)
        rw [Complex.conj_eq_iff_im]
        exact him0
      rcases lt_or_gt_of_ne him_ne with hneg | hpos
      · have hconj_mem : ComplexEmbedding.conjugate σ ∈ Spos := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          change (starRingEnd ℂ (σ (a : K))).im > 0
          simp only [Complex.conj_im]
          linarith
        let j : Fin s := e ⟨ComplexEmbedding.conjugate σ, hconj_mem⟩
        have hconj_eq : ComplexEmbedding.conjugate σ = σ_fun j := by
          dsimp only [σ_fun, j]
          rw [Equiv.symm_apply_apply]
        have hnorm_eq : ‖σ (b : K)‖ = ‖σ_fun j (b : K)‖ := by
          rw [← hconj_eq]
          change ‖σ (b : K)‖ = ‖starRingEnd ℂ (σ (b : K))‖
          rw [Complex.norm_conj]
        rw [hnorm_eq]
        exact hnonreal_lt j
      · have hmem : σ ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
        let j : Fin s := e ⟨σ, hmem⟩
        have hσ_eq : σ = σ_fun j := by
          dsimp only [σ_fun, j]
          rw [Equiv.symm_apply_apply]
        rw [hσ_eq]
        exact hnonreal_lt j
  exact ⟨n, ⟨hn1, (primitive_of_pisot_embedding b hgt_b holt_b).2⟩, hn_M⟩

private lemma isReal_identityEmbedding (K : Type*) [Field K] [Algebra K ℝ] :
    ComplexEmbedding.IsReal (identityEmbedding K) :=
  ComplexEmbedding.isReal_iff.mpr <| RingHom.ext fun x ↦ by
    simp [identityEmbedding_apply]

private lemma one_lt_real_of_ne_zero_of_lt_one {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K) {η : 𝓞 K} (hη : η ≠ 0)
    (hlt : ∀ σ : K →+* ℂ, σ ≠ identityEmbedding K → ‖σ (η : K)‖ < 1) :
    1 < |algebraMap K ℝ (η : K)| := by
  classical
  let w₀ : InfinitePlace K := InfinitePlace.mk (identityEmbedding K)
  have hw₀_real : InfinitePlace.IsReal w₀ :=
    InfinitePlace.isReal_mk_iff.mpr (isReal_identityEmbedding K)
  have hmult₀ : InfinitePlace.mult w₀ = 1 := hw₀_real.mult_eq_one
  have herase_ne : (Finset.univ.erase w₀).Nonempty := by
    by_contra! hempty
    have hsum := InfinitePlace.sum_mult_eq (K := K)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w₀), hempty, Finset.sum_empty,
      add_zero, hmult₀] at hsum
    omega
  have hw_lt : ∀ w : InfinitePlace K, w ≠ w₀ → w (η : K) < 1 := by
    intro w hw
    have hσ_ne : w.embedding ≠ identityEmbedding K := fun h ↦ by
      apply hw
      rw [← InfinitePlace.mk_embedding w, h]
    rw [← InfinitePlace.norm_embedding_eq]
    exact hlt w.embedding hσ_ne
  obtain ⟨w₁, hw₁⟩ := herase_ne
  have hprod_lt : ∏ w ∈ Finset.univ.erase w₀, w (η : K) ^ InfinitePlace.mult w < 1 := by
    rw [← Finset.mul_prod_erase (Finset.univ.erase w₀) _ hw₁]
    have hw₁_lt : w₁ (η : K) ^ InfinitePlace.mult w₁ < 1 :=
      pow_lt_one₀ (apply_nonneg _ _) (hw_lt w₁ (Finset.ne_of_mem_erase hw₁))
        InfinitePlace.mult_ne_zero
    have hrest_le :
        ∏ w ∈ (Finset.univ.erase w₀).erase w₁, w (η : K) ^ InfinitePlace.mult w ≤ 1 := by
      refine Finset.prod_le_one₀ (fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _) fun w hw ↦ ?_
      have hw_ne : w ≠ w₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
      exact pow_le_one₀ (apply_nonneg _ _) (hw_lt w hw_ne).le
    have hw₁_nn : 0 ≤ w₁ (η : K) ^ InfinitePlace.mult w₁ := pow_nonneg (apply_nonneg _ _) _
    have hrest_nn :
        0 ≤ ∏ w ∈ (Finset.univ.erase w₀).erase w₁, w (η : K) ^ InfinitePlace.mult w :=
      Finset.prod_nonneg fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _
    nlinarith
  have hprod_nn : 0 ≤ ∏ w ∈ Finset.univ.erase w₀, w (η : K) ^ InfinitePlace.mult w :=
    Finset.prod_nonneg fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _
  have hnorm_ge : (1 : ℝ) ≤ |Algebra.norm ℚ (η : K)| := by
    rw [← Algebra.coe_norm_int, ← Int.cast_one, ← Int.cast_abs, Rat.cast_intCast, Int.cast_le]
    exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hη)
  have hprod := InfinitePlace.prod_eq_abs_norm (η : K)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀), hmult₀, pow_one] at hprod
  have hw₀_eq : w₀ (η : K) = |algebraMap K ℝ (η : K)| := by
    simp [w₀, InfinitePlace.apply, identityEmbedding_apply, Complex.norm_real, Real.norm_eq_abs]
  rw [hw₀_eq] at hprod
  by_contra! hle
  nlinarith

end Helpers

section Section4Results

/-- For any real number field `K` of degree `≥ 2` and any `a : 𝓞 K` lying in `pisotFieldSet K`
with all real Galois conjugates strictly positive, there are infinitely many exponents `q ≥ 1`
such that `a ^ q - 1` lies in `pisotFieldSet K`. -/
theorem infinite_pow_sub_one_mem_pisotFieldSet {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K) {a : 𝓞 K}
    (ha : algebraMap K ℝ (a : K) ∈ pisotFieldSet K)
    (hpos : ∀ σ : K →+* ℝ, 0 < σ (a : K)) :
    {q : ℕ | 1 ≤ q ∧ algebraMap K ℝ ((a ^ q - 1 : 𝓞 K) : K) ∈ pisotFieldSet K}.Infinite := by
  classical
  have ha' := (algebraMap_mem_pisotFieldSet_iff (a : K)).mp ha
  have hreal : ∀ σ : K →+* ℝ, σ ≠ algebraMap K ℝ →
      ∀ n : ℕ, 1 ≤ n → |σ (a : K) ^ n + ((-1 : ℤ) : ℝ)| < 1 := by
    intro σ hσ n hn
    have hσc : Complex.ofRealHom.comp σ ≠ identityEmbedding K := fun h ↦ by
      apply hσ
      ext x
      exact Complex.ofReal_injective (RingHom.congr_fun h x)
    have hlt1 : σ (a : K) < 1 := by
      have h := ha'.2.2 (Complex.ofRealHom.comp σ) hσc
      change ‖(σ (a : K) : ℂ)‖ < 1 at h
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos σ)] at h
      exact h
    have hpow_pos : 0 < σ (a : K) ^ n := pow_pos (hpos σ) n
    have hpow_lt : σ (a : K) ^ n < 1 := pow_lt_one₀ (hpos σ).le hlt1 (by omega)
    rw [Int.cast_neg, Int.cast_one, abs_lt]
    constructor <;> linarith
  by_cases hs : (Finset.univ.filter fun σ : K →+* ℂ ↦ 0 < (σ (a : K)).im).Nonempty
  · simpa [sub_eq_add_neg] using
      exists_infinite_pow_add_int_mem_pisotFieldSet ha (-1) (Or.inr rfl) hreal
  · have hadj : Algebra.adjoin ℚ {(a : K)} = ⊤ := adjoin_eq_top_of_mem_pisotFieldSet ha
    have heval_inj : Function.Injective (fun σ : K →+* ℂ ↦ σ (a : K)) :=
      fun σ₁ σ₂ heq ↦ ringHom_eq_of_eq_on_adjoin hadj heq
    have hall_real : ∀ σ : K →+* ℂ, ComplexEmbedding.IsReal σ := fun σ ↦ by
      rw [ComplexEmbedding.isReal_iff]
      apply heval_inj
      change starRingEnd ℂ (σ (a : K)) = σ (a : K)
      rw [Complex.conj_eq_iff_im]
      by_contra him0
      rcases lt_or_gt_of_ne him0 with hneg | hpos_im
      · exact hs ⟨ComplexEmbedding.conjugate σ, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by change (starRingEnd ℂ (σ (a : K))).im > 0; simp; linarith⟩⟩
      · exact hs ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos_im⟩⟩
    refine Set.infinite_of_forall_exists_gt fun M ↦ ?_
    let q : ℕ := M + 1
    have hq : 1 ≤ q := by omega
    let b : 𝓞 K := a ^ q - 1
    have hb_coe : (b : K) = (a : K) ^ q - 1 := by simp [b]
    have hpow_gt1 : 1 < algebraMap K ℝ (a : K) ^ q :=
      one_lt_pow₀ ha'.2.1 (by omega : q ≠ 0)
    have hb_pos : 0 < algebraMap K ℝ (b : K) := by
      rw [hb_coe, map_sub, map_pow, map_one]; linarith
    have hb_ne : b ≠ 0 := fun h0 ↦ by simp [h0] at hb_pos
    have holt_b : ∀ σ : K →+* ℂ, σ ≠ identityEmbedding K → ‖σ (b : K)‖ < 1 := by
      intro σ hσ
      let σR : K →+* ℝ := ComplexEmbedding.IsReal.embedding (hall_real σ)
      have hσ_eq : Complex.ofRealHom.comp σR = σ := by ext x; simp [σR]
      have hσR_ne : σR ≠ algebraMap K ℝ := fun h_eq ↦
        hσ (by rw [← hσ_eq, h_eq, identityEmbedding_def])
      have hσb : σ (b : K) = ((σR (a : K) ^ q + ((-1 : ℤ) : ℝ) : ℝ) : ℂ) := by
        rw [← hσ_eq, hb_coe]; simp [sub_eq_add_neg]
      rw [hσb, Complex.norm_real, Real.norm_eq_abs]
      exact hreal σR hσR_ne q hq
    have hgt_b : 1 < algebraMap K ℝ (b : K) := by
      have habs := one_lt_real_of_ne_zero_of_lt_one hd hb_ne holt_b
      rwa [abs_of_pos hb_pos] at habs
    exact ⟨q, ⟨hq, (primitive_of_pisot_embedding b hgt_b holt_b).2⟩, by omega⟩

/-- For any real number field `K` of degree `≥ 2` and `a : 𝓞 K` in `pisotFieldSet K` whose
embeddings other than `identityEmbedding K` are all non-real, there are infinitely many exponents
`n ≥ 1` such that `a ^ n + 1` lies in `pisotFieldSet K`. -/
theorem infinite_pow_add_one_mem_pisotFieldSet_of_all_nonreal {K : Type*} [Field K]
    [NumberField K] [Algebra K ℝ] (_hd : 2 ≤ Module.finrank ℚ K) {a : 𝓞 K}
    (ha : algebraMap K ℝ (a : K) ∈ pisotFieldSet K)
    (hnonreal : ∀ σ : K →+* ℂ, σ ≠ identityEmbedding K → ¬ ComplexEmbedding.IsReal σ) :
    {n : ℕ | 1 ≤ n ∧ algebraMap K ℝ ((a ^ n + 1 : 𝓞 K) : K) ∈ pisotFieldSet K}.Infinite := by
  have hreal : ∀ σ : K →+* ℝ, σ ≠ algebraMap K ℝ →
      ∀ n : ℕ, 1 ≤ n → |σ (a : K) ^ n + ((1 : ℤ) : ℝ)| < 1 := by
    intro σ hσ
    exfalso
    have hσc_real : ComplexEmbedding.IsReal (Complex.ofRealHom.comp σ) := by
      rw [ComplexEmbedding.isReal_iff]
      ext x
      simp
    have hσc_ne : Complex.ofRealHom.comp σ ≠ identityEmbedding K := fun h ↦ by
      apply hσ
      ext x
      exact Complex.ofReal_injective (RingHom.congr_fun h x)
    exact hnonreal _ hσc_ne hσc_real
  simpa using exists_infinite_pow_add_int_mem_pisotFieldSet ha 1 (Or.inl rfl) hreal

/-- The number `1` can be written as `θ₁ - θ₂` with `θ₁, θ₂ ∈ pisotFieldSet K` in infinitely
many ways. -/
theorem infinite_pairs_diff_eq_one (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    {(θ₁, θ₂) : ℝ × ℝ | θ₁ ∈ pisotFieldSet K ∧ θ₂ ∈ pisotFieldSet K ∧ θ₁ - θ₂ = 1}.Infinite := by
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  rcases Nat.eq_or_lt_of_le hpos with h1 | h2
  · let f : ℕ → ℝ × ℝ := fun n ↦ (((n + 3 : ℕ) : ℝ), ((n + 2 : ℕ) : ℝ))
    have hf_inj : Function.Injective f := fun m n h ↦ by
      have h2 := congrArg Prod.snd h
      have h_eq : (m : ℝ) + 2 = (n : ℝ) + 2 := by simpa [f] using h2
      exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
    refine (Set.infinite_range_of_injective hf_inj).mono ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨natCast_mem_pisotFieldSet_of_finrank_eq_one h1.symm (by omega),
      natCast_mem_pisotFieldSet_of_finrank_eq_one h1.symm (by omega), ?_⟩
    push_cast
    ring
  · obtain ⟨θ₀, hθ₀⟩ := exists_pisotFieldSet_nonempty K
    obtain ⟨_, a₀, rfl, _⟩ := id hθ₀
    have ha₀ := (algebraMap_mem_pisotFieldSet_iff a₀).mp hθ₀
    let o₀ : 𝓞 K := ⟨a₀, ha₀.1⟩
    let a : 𝓞 K := o₀ ^ 2
    have ha_coe : (a : K) = a₀ ^ 2 := rfl
    have ha : algebraMap K ℝ (a : K) ∈ pisotFieldSet K := by
      rw [ha_coe, map_pow]
      exact pow_mem_pisotFieldSet hθ₀ 2 (by omega)
    have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ by
      have h1 := ha₀.2.1
      rw [h0, map_zero] at h1
      linarith
    have hpos_a : ∀ σ : K →+* ℝ, 0 < σ (a : K) := fun σ ↦ by
      rw [ha_coe, map_pow]
      exact sq_pos_of_ne_zero ((map_ne_zero σ).mpr ha₀_ne)
    have hS := infinite_pow_sub_one_mem_pisotFieldSet h2 ha hpos_a
    let θ : ℝ := algebraMap K ℝ (a : K)
    have hθ_gt : 1 < θ := one_lt_of_mem_pisotFieldSet ha
    let g : ℕ → ℝ × ℝ := fun q ↦ (θ ^ q, θ ^ q - 1)
    have hg_inj : Function.Injective g := fun m n h ↦
      (pow_right_strictMono₀ hθ_gt).injective (congrArg Prod.fst h)
    refine (hS.image (fun m _ n _ h ↦ hg_inj h)).mono ?_
    rintro _ ⟨q, ⟨hq1, hq_mem⟩, rfl⟩
    refine ⟨pow_mem_pisotFieldSet ha q hq1, ?_, by ring⟩
    simpa [θ, sub_eq_add_neg] using hq_mem

/-- The unit `1` belongs to `diffSet K` for every real number field `K`. -/
theorem one_mem_diffSet (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    (1 : ℝ) ∈ diffSet K := by
  obtain ⟨⟨θ₁, θ₂⟩, h₁, h₂, hsub⟩ := (infinite_pairs_diff_eq_one K).nonempty
  exact ⟨θ₁, h₁, θ₂, h₂, by linarith, hsub.symm⟩

/-- Every element of `pisotFieldSet K` lies in `diffSet K`. -/
theorem pisotFieldSet_subset_diffSet (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    pisotFieldSet K ⊆ diffSet K := by
  intro τ hτ
  obtain ⟨θ₁, h₁, θ₂, h₂, hlt, h1⟩ := one_mem_diffSet K
  have hτ_pos : 0 < τ := pos_of_mem_pisotFieldSet hτ
  refine ⟨τ * θ₁, mul_mem_pisotFieldSet hτ h₁, τ * θ₂, mul_mem_pisotFieldSet hτ h₂,
    mul_lt_mul_of_pos_left hlt hτ_pos, ?_⟩
  calc τ = τ * 1 := (mul_one τ).symm
    _ = τ * (θ₁ - θ₂) := by rw [h1]
    _ = τ * θ₁ - τ * θ₂ := mul_sub τ θ₁ θ₂

/-- The inclusion `pisotFieldSet K ⊂ diffSet K` is strict for every real number field `K`. -/
theorem pisotFieldSet_ssubset_diffSet (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    pisotFieldSet K ⊂ diffSet K := by
  refine ⟨pisotFieldSet_subset_diffSet K, fun hsub ↦ ?_⟩
  exact lt_irrefl 1 (one_lt_of_mem_pisotFieldSet (hsub (one_mem_diffSet K)))

private lemma mul_salem_mem_pisotFieldSet {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    {τ θ : ℝ} (hτ : Real.IsSalem τ)
    (hgen : ∃ a : K, algebraMap K ℝ a = τ ∧ Algebra.adjoin ℚ {a} = ⊤)
    (hθ : θ ∈ pisotFieldSet K) :
    τ * θ ∈ pisotFieldSet K := by
  obtain ⟨a, rfl, hadj⟩ := hgen
  obtain ⟨_, b, rfl, _⟩ := id hθ
  have hb := (algebraMap_mem_pisotFieldSet_iff b).mp hθ
  have ha_int : IsIntegral ℤ a := (isIntegral_algebraMap_iff (B := ℝ)).mp hτ.isIntegral
  have hab_gt : 1 < algebraMap K ℝ (a * b) := by
    rw [map_mul]
    nlinarith [hτ.one_lt, hb.2.1]
  have hab_conj : ∀ σ : K →+* ℂ, σ ≠ identityEmbedding K → ‖σ (a * b)‖ < 1 := by
    intro σ hσ
    have hmem : σ a ∈ (minpoly ℚ (algebraMap K ℝ a)).rootSet ℂ := by
      have hmin : minpoly ℚ (algebraMap K ℝ a) = minpoly ℚ a :=
        minpoly.algHom_eq ((Algebra.ofId K ℝ).restrictScalars ℚ) (RingHom.injective _) a
      rw [hmin, ← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ a]
      exact ⟨σ, rfl⟩
    have hne : σ a ≠ ((algebraMap K ℝ a : ℝ) : ℂ) := fun heq ↦
      hσ (ringHom_eq_of_eq_on_adjoin hadj heq)
    have hσa_le : ‖σ a‖ ≤ 1 := hτ.norm_le_one hmem hne
    rw [map_mul, norm_mul]
    calc ‖σ a‖ * ‖σ b‖
        ≤ 1 * ‖σ b‖ := mul_le_mul_of_nonneg_right hσa_le (norm_nonneg _)
      _ < 1 := by simpa using hb.2.2 σ hσ
  have hmem := (algebraMap_mem_pisotFieldSet_iff (a * b)).mpr ⟨ha_int.mul hb.1, hab_gt, hab_conj⟩
  rwa [map_mul] at hmem

/-- Every Salem number `τ` generating `K` over `ℚ` belongs to `diffSet K`. -/
theorem mem_diffSet_of_isSalem {K : Type*} [Field K] [NumberField K] [Algebra K ℝ] {τ : ℝ}
    (hτ : Real.IsSalem τ) (hgen : ∃ a : K, algebraMap K ℝ a = τ ∧ Algebra.adjoin ℚ {a} = ⊤) :
    τ ∈ diffSet K := by
  obtain ⟨θ₁, h₁, θ₂, h₂, hlt, h1⟩ := one_mem_diffSet K
  refine ⟨τ * θ₁, mul_salem_mem_pisotFieldSet hτ hgen h₁,
    τ * θ₂, mul_salem_mem_pisotFieldSet hτ hgen h₂,
    mul_lt_mul_of_pos_left hlt hτ.pos, ?_⟩
  calc τ = τ * 1 := (mul_one τ).symm
    _ = τ * (θ₁ - θ₂) := by rw [h1]
    _ = τ * θ₁ - τ * θ₂ := mul_sub τ θ₁ θ₂

/-- For any real number field `K` of degree `≥ 2`, the complement `diffSet K \ pisotFieldSet K`
is infinite. -/
theorem diffSet_sdiff_pisotFieldSet_infinite {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K) :
    (diffSet K \ pisotFieldSet K).Infinite := by
  classical
  obtain ⟨α₀, hα₀⟩ := exists_pisotFieldSet_nonempty K
  obtain ⟨_, a₀, rfl, _⟩ := id hα₀
  have ha₀ := (algebraMap_mem_pisotFieldSet_iff a₀).mp hα₀
  let o₀ : 𝓞 K := ⟨a₀, ha₀.1⟩
  by_cases h_real : ∃ σ : K →+* ℂ, σ ≠ identityEmbedding K ∧ ComplexEmbedding.IsReal σ
  · obtain ⟨σ₀, hσ₀_ne, hσ₀_real⟩ := h_real
    let σR : K →+* ℝ := ComplexEmbedding.IsReal.embedding hσ₀_real
    have hσ₀_eq : Complex.ofRealHom.comp σR = σ₀ := by
      ext x
      simp [σR]
    have hσR_ne : σR ≠ algebraMap K ℝ := fun h_eq ↦ by
      apply hσ₀_ne
      rw [← hσ₀_eq, h_eq, identityEmbedding_def]
    let a : 𝓞 K := o₀ ^ 2
    have ha_coe : (a : K) = a₀ ^ 2 := rfl
    let α : ℝ := algebraMap K ℝ (a : K)
    have hα : α ∈ pisotFieldSet K := by
      dsimp only [α]
      rw [ha_coe, map_pow]
      exact pow_mem_pisotFieldSet hα₀ 2 (by omega)
    have ha' := (algebraMap_mem_pisotFieldSet_iff (a : K)).mp hα
    have hα_gt : 1 < α := ha'.2.1
    have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ by
      have h1 := ha₀.2.1
      rw [h0, map_zero] at h1
      linarith
    have hpos_a : ∀ σ : K →+* ℝ, 0 < σ (a : K) := fun σ ↦ by
      rw [ha_coe, map_pow]
      exact sq_pos_of_ne_zero ((map_ne_zero σ).mpr ha₀_ne)
    have hσR_pos : 0 < σR (a : K) := hpos_a σR
    have hσR_lt : σR (a : K) < 1 := by
      have h := ha'.2.2 σ₀ hσ₀_ne
      rw [← hσ₀_eq, RingHom.comp_apply, Complex.ofRealHom_eq_coe, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hσR_pos] at h
      exact h
    have hS := infinite_pow_sub_one_mem_pisotFieldSet hd hα hpos_a
    obtain ⟨q₀, hq₀⟩ := pow_unbounded_of_one_lt (α + 1) hα_gt
    let M : ℕ := max q₀ 2
    have hS' := hS.sdiff (Set.finite_le_nat M)
    let f : ℕ → ℝ := fun q ↦ (α ^ q - 1) - α
    have hf_inj : Function.Injective f := fun m n h ↦ by
      have hpow : α ^ m = α ^ n := by dsimp only [f] at h; linarith
      exact (pow_right_strictMono₀ hα_gt).injective hpow
    refine (hS'.image (fun m _ n _ h ↦ hf_inj h)).mono ?_
    rintro _ ⟨q, ⟨⟨hq1, hq_mem⟩, hqM⟩, rfl⟩
    have hMq : M < q := Nat.lt_of_not_ge hqM
    have hq₀_lt : q₀ < q := lt_of_le_of_lt (le_max_left _ _) hMq
    have hq2 : 2 ≤ q := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hMq)
    have hpow_gt : α + 1 < α ^ q := hq₀.trans (pow_lt_pow_right₀ hα_gt hq₀_lt)
    have hq_real : algebraMap K ℝ ((a ^ q - 1 : 𝓞 K) : K) = α ^ q - 1 := by push_cast [α]; rfl
    have hmem_diff : f q ∈ diffSet K :=
      ⟨α ^ q - 1, hq_real ▸ hq_mem, α, hα, by linarith, rfl⟩
    have hnot_pisot : f q ∉ pisotFieldSet K := by
      intro hmem_p
      let b : 𝓞 K := a ^ q - 1 - a
      have hb_coe : algebraMap K ℝ (b : K) = f q := by push_cast [b, f, α]; rfl
      rw [← hb_coe] at hmem_p
      have hσ₀_lt := ((algebraMap_mem_pisotFieldSet_iff (b : K)).mp hmem_p).2.2 σ₀ hσ₀_ne
      have hσ₀_b : σ₀ (b : K) = ((σR (a : K) ^ q - 1 - σR (a : K) : ℝ) : ℂ) := by
        have hb_eq : (b : K) = (a : K) ^ q - 1 - (a : K) := by push_cast [b]; rfl
        rw [← hσ₀_eq, hb_eq, map_sub, map_sub, map_pow, map_one]
        simp
      have hxpow_lt : σR (a : K) ^ q < σR (a : K) := by
        simpa using pow_lt_pow_right_of_lt_one₀ hσR_pos hσR_lt (by omega : 1 < q)
      have hval_lt : σR (a : K) ^ q - 1 - σR (a : K) < -1 := by linarith
      rw [hσ₀_b, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at hσ₀_lt
      linarith
    exact ⟨hmem_diff, hnot_pisot⟩
  · push Not at h_real
    have hnonreal : ∀ σ : K →+* ℂ, σ ≠ identityEmbedding K → ¬ ComplexEmbedding.IsReal σ :=
      h_real
    obtain ⟨σ₂, hσ₂_ne⟩ := exists_ne_identityEmbedding hd
    let α : ℝ := algebraMap K ℝ (o₀ : K)
    have hα : α ∈ pisotFieldSet K := hα₀
    have hα_gt : 1 < α := ha₀.2.1
    have hσ₂_lt : ‖σ₂ (o₀ : K)‖ < 1 := ha₀.2.2 σ₂ hσ₂_ne
    have hpos_o₀ : ∀ σ : K →+* ℝ, 0 < σ (o₀ : K) := fun σ ↦ by
      have hσ_eq : σ = algebraMap K ℝ := by
        by_contra hne
        have hσc_ne : Complex.ofRealHom.comp σ ≠ identityEmbedding K := fun h ↦ by
          apply hne; ext x; exact Complex.ofReal_injective (RingHom.congr_fun h x)
        have hσc_real : ComplexEmbedding.IsReal (Complex.ofRealHom.comp σ) := by
          rw [ComplexEmbedding.isReal_iff]; ext x; simp
        exact hnonreal _ hσc_ne hσc_real
      rw [hσ_eq]
      exact zero_lt_one.trans hα_gt
    obtain ⟨q₀, hq₀⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hσ₂_lt
    have hS_sub := infinite_pow_sub_one_mem_pisotFieldSet hd hα hpos_o₀
    obtain ⟨q, ⟨hq1, hq_mem⟩, hqq₀⟩ := (hS_sub.sdiff (Set.finite_le_nat q₀)).nonempty
    have hq₀_lt : q₀ < q := Nat.lt_of_not_ge hqq₀
    have hσ₂_q : ‖σ₂ (o₀ : K)‖ ^ q < 1 / 2 :=
      (pow_le_pow_of_le_one (norm_nonneg _) hσ₂_lt.le hq₀_lt.le).trans_lt hq₀
    have hS_add := infinite_pow_add_one_mem_pisotFieldSet_of_all_nonreal hd hα hnonreal
    have hS' := hS_add.sdiff (Set.finite_le_nat q)
    let f : ℕ → ℝ := fun n ↦ (α ^ n + 1) - (α ^ q - 1)
    have hf_inj : Function.Injective f := fun m n h ↦ by
      have hpow : α ^ m = α ^ n := by dsimp only [f] at h; linarith
      exact (pow_right_strictMono₀ hα_gt).injective hpow
    refine (hS'.image (fun m _ n _ h ↦ hf_inj h)).mono ?_
    rintro _ ⟨n, ⟨⟨hn1, hn_mem⟩, hnq⟩, rfl⟩
    have hqn : q < n := Nat.lt_of_not_ge hnq
    have hpow_lt : α ^ q < α ^ n := pow_lt_pow_right₀ hα_gt hqn
    have hq_real : algebraMap K ℝ ((o₀ ^ q - 1 : 𝓞 K) : K) = α ^ q - 1 := by push_cast [α]; rfl
    have hn_real : algebraMap K ℝ ((o₀ ^ n + 1 : 𝓞 K) : K) = α ^ n + 1 := by push_cast [α]; rfl
    have hmem_diff : f n ∈ diffSet K :=
      ⟨α ^ n + 1, hn_real ▸ hn_mem, α ^ q - 1, hq_real ▸ hq_mem, by linarith, rfl⟩
    have hnot_pisot : f n ∉ pisotFieldSet K := by
      intro hmem_p
      let b : 𝓞 K := (o₀ ^ n + 1) - (o₀ ^ q - 1)
      have hb_coe : algebraMap K ℝ (b : K) = f n := by push_cast [b, f, α]; rfl
      rw [← hb_coe] at hmem_p
      have hσ₂_b_lt := ((algebraMap_mem_pisotFieldSet_iff (b : K)).mp hmem_p).2.2 σ₂ hσ₂_ne
      have hσ₂_b : σ₂ (b : K) = 2 + σ₂ (o₀ : K) ^ n - σ₂ (o₀ : K) ^ q := by
        have hb_eq : (b : K) = 2 + (o₀ : K) ^ n - (o₀ : K) ^ q := by push_cast [b]; ring
        rw [hb_eq, map_sub, map_add, map_pow, map_pow, map_ofNat]
      have hσ₂_n : ‖σ₂ (o₀ : K)‖ ^ n < 1 / 2 :=
        (pow_le_pow_of_le_one (norm_nonneg _) hσ₂_lt.le hqn.le).trans_lt hσ₂_q
      have htri : (2 : ℝ) ≤
          ‖σ₂ (b : K)‖ + ‖σ₂ (o₀ : K)‖ ^ n + ‖σ₂ (o₀ : K)‖ ^ q := by
        have h2 : (2 : ℂ) = σ₂ (b : K) + (σ₂ (o₀ : K) ^ q - σ₂ (o₀ : K) ^ n) := by
          rw [hσ₂_b]
          ring
        calc (2 : ℝ) = ‖(2 : ℂ)‖ := by norm_num
          _ = ‖σ₂ (b : K) + (σ₂ (o₀ : K) ^ q - σ₂ (o₀ : K) ^ n)‖ := by rw [h2]
          _ ≤ ‖σ₂ (b : K)‖ + ‖σ₂ (o₀ : K) ^ q - σ₂ (o₀ : K) ^ n‖ := norm_add_le _ _
          _ ≤ ‖σ₂ (b : K)‖ + (‖σ₂ (o₀ : K) ^ q‖ + ‖σ₂ (o₀ : K) ^ n‖) :=
              add_le_add_right (norm_sub_le _ _) _
          _ = ‖σ₂ (b : K)‖ + ‖σ₂ (o₀ : K)‖ ^ n + ‖σ₂ (o₀ : K)‖ ^ q := by
              rw [norm_pow, norm_pow]
              ring
      linarith
    exact ⟨hmem_diff, hnot_pisot⟩

/-- For any real number field `K` of degree `≥ 2`, the finite set `(consecDiffSet_finite
K).toFinset` has cardinality at least `2`. -/
theorem two_le_card_consecDiffSet {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (hd : 2 ≤ Module.finrank ℚ K) :
    2 ≤ (consecDiffSet_finite K).toFinset.card := by
  by_contra! hlt
  let S := (consecDiffSet_finite K).toFinset
  have hS_le : S.card ≤ 1 := Nat.le_of_lt_succ hlt
  let d₁ : ℝ := pisotSeq K 1 - pisotSeq K 0
  have hd₁_mem : d₁ ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨0, rfl⟩
  have hstep : ∀ k : ℕ, pisotSeq K (k + 1) - pisotSeq K k = d₁ := fun k ↦ by
    have hk_mem : pisotSeq K (k + 1) - pisotSeq K k ∈ S :=
      (Set.Finite.mem_toFinset _).mpr ⟨k, rfl⟩
    exact Finset.card_le_one.mp hS_le _ hk_mem _ hd₁_mem
  have htele : ∀ n : ℕ, pisotSeq K n - pisotSeq K 0 = (n : ℝ) * d₁ := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      have hk := hstep k
      push_cast
      linarith
  obtain ⟨_, a₀, ha₀, _⟩ := id (pisotSeq_mem K 0)
  obtain ⟨_, a₁, ha₁, _⟩ := id (pisotSeq_mem K 1)
  have ha₀' := (algebraMap_mem_pisotFieldSet_iff a₀).mp (ha₀.symm ▸ pisotSeq_mem K 0)
  have ha₁' := (algebraMap_mem_pisotFieldSet_iff a₁).mp (ha₁.symm ▸ pisotSeq_mem K 1)
  obtain ⟨σ, hσ_ne⟩ := exists_ne_identityEmbedding hd
  let δ : K := a₁ - a₀
  have hδ_real : algebraMap K ℝ δ = d₁ := by rw [map_sub, ha₁, ha₀]
  have hd₁_pos : 0 < d₁ := sub_pos.mpr (pisotSeq_strictMono K zero_lt_one)
  have hδ_ne : δ ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hδ_real; linarith
  have hσδ_pos : 0 < ‖σ δ‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hδ_ne)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ‖σ δ‖)
  obtain ⟨_, aₙ, haₙ, _⟩ := id (pisotSeq_mem K n)
  have haₙ' := (algebraMap_mem_pisotFieldSet_iff aₙ).mp (haₙ.symm ▸ pisotSeq_mem K n)
  have heq_K : aₙ - a₀ = (n : K) * δ := (RingHom.injective (algebraMap K ℝ)) <| by
    rw [map_sub, map_mul, map_natCast, haₙ, ha₀, hδ_real]
    exact htele n
  have hσ_eq : σ aₙ - σ a₀ = (n : ℂ) * σ δ := by
    simpa [map_sub, map_mul, map_natCast] using congrArg σ heq_K
  have hbound : (n : ℝ) * ‖σ δ‖ < 2 := by
    calc (n : ℝ) * ‖σ δ‖
        = ‖(n : ℂ)‖ * ‖σ δ‖ := by simp
      _ = ‖(n : ℂ) * σ δ‖ := (norm_mul _ _).symm
      _ = ‖σ aₙ - σ a₀‖ := by rw [hσ_eq]
      _ ≤ ‖σ aₙ‖ + ‖σ a₀‖ := norm_sub_le _ _
      _ < 1 + 1 := add_lt_add (haₙ'.2.2 σ hσ_ne) (ha₀'.2.2 σ hσ_ne)
      _ = 2 := by norm_num
  have hlt2 : 2 < (n : ℝ) * ‖σ δ‖ := by
    have h := mul_lt_mul_of_pos_right hn hσδ_pos
    rwa [div_mul_cancel₀ _ hσδ_pos.ne'] at h
  linarith

/-- For any real number field `K` of degree `≥ 2`, `consecDiffSet K` has cardinality at least
`2`. -/
theorem two_le_ncard_consecDiffSet {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (hd : 2 ≤ Module.finrank ℚ K) :
    2 ≤ (consecDiffSet K).ncard := by
  rw [Set.ncard_eq_toFinset_card _ (consecDiffSet_finite K)]
  exact two_le_card_consecDiffSet hd

end Section4Results

end

end Papers.arxiv_2402_06182
