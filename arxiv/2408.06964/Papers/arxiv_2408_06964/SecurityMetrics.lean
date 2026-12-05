module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Sykot, Md Shawmoon Azad, Wahida
   Rahman Tanha, BM Monjur Morshed, Syed Emad Uddin Shubha, M. R. C. Mahdy, "Multi-Layered
   Security System: Integrating Quantum Key Distribution with Classical Cryptography to Enhance
   Steganographic Security", arXiv:2408.06964, https://arxiv.org/abs/2408.06964, DOI:
   https://doi.org/10.1016/j.aej.2025.02.056. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Probability.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cryptographic Image Security Metrics: Shannon Entropy, NPCR, and UACI

Formalizes the information-theoretic and differential-attack evaluation metrics of Sykot et al.
(`arXiv:2408.06964`, `main.tex` Sections 4.1–4.2) on top of `Cslib.Probability.PMF.entropy` and
`Cslib.Crypto.Byte`.

## Main definitions

* `Papers.arxiv_2408_06964.shannonEntropyBase`: base-`b` Shannon entropy
  `H_b(X) = -∑_i P(x_i) log_b(P(x_i))` (`main.tex:316`).
* `Papers.arxiv_2408_06964.imageHistogramPMF`, `imageEntropy`: empirical pixel-intensity PMF
  and Shannon entropy of an `M × N` 8-bit image.
* `Papers.arxiv_2408_06964.diffIndicator`, `npcr`, `uaci`: Number of Pixels Change Rate and
  Unified Average Changing Intensity (`main.tex:343, 348`).

## Main results

* `Papers.arxiv_2408_06964.shannonEntropyBase_two`: `shannonEntropyBase 2 p = entropy p`.
* `Papers.arxiv_2408_06964.entropy_byte_bounds`, `entropy_byte_eq_eight_iff`: for 8-bit pixel
  distributions, `0 ≤ H(p) ≤ 8` with `H(p) = 8` iff `p` is uniform (`main.tex:319`).
* `Papers.arxiv_2408_06964.npcr_bounds`, `uaci_bounds`, `npcr_eq_zero_iff`, `uaci_eq_zero_iff`,
  `npcr_uaci_comparison`: sharp bounds, symmetry, identity, and comparison laws.
* `Papers.arxiv_2408_06964.expectedUniformNPCR_eq`, `expectedUniformUACI_eq`: exact ideal
  expectations `25500/256 ≈ 99.6094%` and `6425/192 ≈ 33.4635%` for independent uniform 8-bit
  images.
-/

public section

namespace Papers.arxiv_2408_06964

open Cslib.Crypto Cslib.Probability.PMF Finset

/-! ### Section 4.1: Shannon entropy of encrypted images -/

/-- Base-`b` Shannon entropy `H_b(p) = -∑_a P(a) log_b P(a)` (`main.tex:316`). -/
noncomputable def shannonEntropyBase (b : ℝ) {α : Type*} [Fintype α] (p : PMF α) : ℝ :=
  -(∑ a : α, (p a).toReal * Real.logb b (p a).toReal)

/-- At base `b = 2`, `shannonEntropyBase` coincides with `Cslib.Probability.PMF.entropy`. -/
theorem shannonEntropyBase_two {α : Type*} [Fintype α] (p : PMF α) :
    shannonEntropyBase 2 p = entropy p := by
  rw [shannonEntropyBase, entropy_eq_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.logb, Real.negMulLog]
  ring

/-- Base-change identity `H_b(p) = H_2(p) / log_2(b)` for `b > 1`. -/
theorem shannonEntropyBase_eq_div {b : ℝ} (hb : 1 < b) {α : Type*} [Fintype α] (p : PMF α) :
    shannonEntropyBase b p = entropy p / Real.logb 2 b := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlogb : Real.log b ≠ 0 := (Real.log_pos hb).ne'
  rw [shannonEntropyBase, entropy_eq_sum, Real.logb, ← Finset.sum_neg_distrib]
  have hlhs : ∑ a : α, -((p a).toReal * Real.logb b (p a).toReal) =
      (∑ a : α, Real.negMulLog (p a).toReal) / Real.log b := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Real.logb, Real.negMulLog]
    ring
  rw [hlhs]
  field_simp [hlog2, hlogb]

/-- Base-`b` Shannon entropy is nonnegative for `b > 1`. -/
theorem shannonEntropyBase_nonneg {b : ℝ} (hb : 1 < b) {α : Type*} [Fintype α] (p : PMF α) :
    0 ≤ shannonEntropyBase b p := by
  rw [shannonEntropyBase_eq_div hb]
  exact div_nonneg (entropy_nonneg p) (Real.logb_pos (by norm_num) hb).le

/-- Base-`b` Shannon entropy is bounded above by `log_b |α|` for `b > 1`. -/
theorem shannonEntropyBase_le_logb_card {b : ℝ} (hb : 1 < b) {α : Type*} [Fintype α]
    (p : PMF α) :
    shannonEntropyBase b p ≤ Real.logb b (Fintype.card α) := by
  have hpos : 0 < Real.logb 2 b := Real.logb_pos (by norm_num) hb
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlogb : Real.log b ≠ 0 := (Real.log_pos hb).ne'
  rw [shannonEntropyBase_eq_div hb]
  have hle : entropy p / Real.logb 2 b ≤ Real.logb 2 (Fintype.card α) / Real.logb 2 b :=
    div_le_div_of_nonneg_right (entropy_le_log_card p) hpos.le
  refine hle.trans_eq ?_
  simp only [Real.logb]
  field_simp [hlog2, hlogb]

/-- Uniform distributions maximize base-`b` Shannon entropy at `log_b |α|`. -/
theorem shannonEntropyBase_uniform {b : ℝ} (hb : 1 < b) {α : Type*} [Fintype α] [Nonempty α] :
    shannonEntropyBase b (uniformOfFintype α) = Real.logb b (Fintype.card α) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlogb : Real.log b ≠ 0 := (Real.log_pos hb).ne'
  rw [shannonEntropyBase_eq_div hb, entropy_uniform]
  simp only [Real.logb]
  field_simp [hlog2, hlogb]

private theorem pmf_sum_toReal {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have ht := p.tsum_coe
  rw [tsum_fintype] at ht
  have hne : ∀ a : α, p a ≠ ⊤ := fun a => PMF.apply_ne_top p a
  have hto : ENNReal.toReal (∑ a : α, p a) = 1 := by rw [ht]; simp
  rwa [ENNReal.toReal_sum (fun a _ => hne a)] at hto

/-- Strict maximum characterization: a finite distribution attains `H(p) = log₂ |α|` if and only
if it is the uniform distribution on `α`. -/
theorem entropy_eq_log_card_iff {α : Type*} [Fintype α] [Nonempty α] (p : PMF α) :
    entropy p = Real.logb 2 (Fintype.card α) ↔ p = uniformOfFintype α := by
  constructor
  · intro hH
    set N : ℝ := (Fintype.card α : ℝ)
    have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    have hsum1 : ∑ a : α, (p a).toReal = 1 := pmf_sum_toReal p
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hnat : ∑ a : α, Real.negMulLog (p a).toReal = Real.log N := by
      rw [entropy_eq_sum, Real.logb] at hH
      exact (div_left_inj₀ hlog2pos.ne').mp hH
    let g : α → ℝ := fun a => (N⁻¹ - (p a).toReal) -
      (Real.negMulLog (p a).toReal - (p a).toReal * Real.log N)
    have hg_nonneg : ∀ a : α, 0 ≤ g a := by
      intro a
      dsimp only [g]
      by_cases hpa : (p a).toReal = 0
      · rw [hpa, Real.negMulLog_zero]
        have : 0 < N⁻¹ := inv_pos.mpr hNpos
        linarith
      · have hpos : 0 < (p a).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpa)
        have harg : 0 < (N * (p a).toReal)⁻¹ := inv_pos.mpr (mul_pos hNpos hpos)
        have hlog := Real.log_le_sub_one_of_pos harg
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        have hlhs : (p a).toReal * Real.log (N * (p a).toReal)⁻¹ =
            Real.negMulLog (p a).toReal - (p a).toReal * Real.log N := by
          rw [Real.log_inv, Real.log_mul hNpos.ne' hpos.ne', Real.negMulLog]
          ring
        have hrhs : (p a).toReal * ((N * (p a).toReal)⁻¹ - 1) = N⁻¹ - (p a).toReal := by
          field_simp [hNpos.ne', hpos.ne']
        linarith
    have hg_sum : ∑ a : α, g a = 0 := by
      have h1 : ∑ a : α, (N⁻¹ - (p a).toReal) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum1]
        have : (Fintype.card α : ℝ) * N⁻¹ = 1 := mul_inv_cancel₀ hNpos.ne'
        linarith
      have h2 : ∑ a : α, (Real.negMulLog (p a).toReal - (p a).toReal * Real.log N) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul, hnat, sub_self]
      dsimp only [g]
      rw [Finset.sum_sub_distrib, h1, h2, sub_self]
    have hg_zero : ∀ a : α, g a = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hg_nonneg a)).mp hg_sum
      exact fun a => h a (Finset.mem_univ a)
    ext a
    have hga := hg_zero a
    dsimp only [g] at hga
    have hpa_ne : (p a).toReal ≠ 0 := by
      intro h0
      rw [h0, Real.negMulLog_zero] at hga
      have : 0 < N⁻¹ := inv_pos.mpr hNpos
      linarith
    have hpos : 0 < (p a).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpa_ne)
    have harg : 0 < (N * (p a).toReal)⁻¹ := inv_pos.mpr (mul_pos hNpos hpos)
    have hlog_eq : Real.log (N * (p a).toReal)⁻¹ = (N * (p a).toReal)⁻¹ - 1 := by
      have h1 : (p a).toReal * Real.log (N * (p a).toReal)⁻¹ =
          (p a).toReal * ((N * (p a).toReal)⁻¹ - 1) := by
        have hlhs : (p a).toReal * Real.log (N * (p a).toReal)⁻¹ =
            Real.negMulLog (p a).toReal - (p a).toReal * Real.log N := by
          rw [Real.log_inv, Real.log_mul hNpos.ne' hpos.ne', Real.negMulLog]
          ring
        have hrhs : (p a).toReal * ((N * (p a).toReal)⁻¹ - 1) = N⁻¹ - (p a).toReal := by
          field_simp [hNpos.ne', hpos.ne']
        linarith
      exact mul_left_cancel₀ hpos.ne' h1
    have hinv_eq : (N * (p a).toReal)⁻¹ = 1 := by
      by_contra hne
      linarith [Real.log_lt_sub_one_of_pos harg hne]
    have hpa_eq : (p a).toReal = N⁻¹ := by
      have hmul : N * (p a).toReal = 1 := inv_eq_one.mp hinv_eq
      field_simp [hNpos.ne']
      linarith
    rw [uniformOfFintype_apply]
    have hfin : p a ≠ ⊤ := PMF.apply_ne_top p a
    rw [← ENNReal.ofReal_toReal hfin, hpa_eq, ENNReal.ofReal_inv_of_pos hNpos]
    simp [N]
  · intro hp
    rw [hp, entropy_uniform]

/-- For 8-bit pixel intensity distributions (`Byte = Fin 256`), Shannon entropy lies in `[0, 8]`
(`main.tex:319`). -/
theorem entropy_byte_bounds (p : PMF Byte) : 0 ≤ entropy p ∧ entropy p ≤ 8 := by
  refine ⟨entropy_nonneg p, ?_⟩
  have h := entropy_le_log_card p
  have hcard : Real.logb 2 (Fintype.card Byte : ℝ) = 8 := by
    have hc : (Fintype.card Byte : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by
      simp only [Byte, Fintype.card_fin]
      norm_num
    rw [hc, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    norm_num
  rwa [hcard] at h

/-- An 8-bit pixel intensity distribution attains the ideal entropy `8` if and only if it is
uniform (`main.tex:319`). -/
theorem entropy_byte_eq_eight_iff (p : PMF Byte) :
    entropy p = 8 ↔ p = uniformOfFintype Byte := by
  have hcard : Real.logb 2 (Fintype.card Byte : ℝ) = 8 := by
    have hc : (Fintype.card Byte : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by
      simp only [Byte, Fintype.card_fin]
      norm_num
    rw [hc, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    norm_num
  rw [← hcard, entropy_eq_log_card_iff]

/-- The empirical pixel-intensity distribution of a nonempty `M × N` 8-bit image. -/
noncomputable def imageHistogramPMF {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (img : Fin M → Fin N → Byte) : PMF Byte :=
  have : Nonempty (Fin M × Fin N) := ⟨(⟨0, hM⟩, ⟨0, hN⟩)⟩
  (uniformOfFintype (Fin M × Fin N)).map (fun p => img p.1 p.2)

/-- The Shannon entropy of an `M × N` 8-bit image (`main.tex:316-320`). -/
noncomputable def imageEntropy {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (img : Fin M → Fin N → Byte) : ℝ :=
  entropy (imageHistogramPMF hM hN img)

/-- Every nonempty `M × N` 8-bit image has Shannon entropy in `[0, 8]` (`main.tex:319`). -/
theorem imageEntropy_bounds {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (img : Fin M → Fin N → Byte) :
    0 ≤ imageEntropy hM hN img ∧ imageEntropy hM hN img ≤ 8 :=
  entropy_byte_bounds (imageHistogramPMF hM hN img)

/-- Applying any bijective (injective) per-pixel byte substitution preserves image Shannon
entropy. -/
theorem imageEntropy_comp_injective {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (img : Fin M → Fin N → Byte) {f : Byte → Byte} (hf : Function.Injective f) :
    imageEntropy hM hN (fun i j => f (img i j)) = imageEntropy hM hN img := by
  have hmap : imageHistogramPMF hM hN (fun i j => f (img i j)) =
      (imageHistogramPMF hM hN img).map f := by
    rw [imageHistogramPMF, imageHistogramPMF, PMF.map_comp]
    rfl
  rw [imageEntropy, hmap, entropy_map_of_injective _ hf, imageEntropy]

/-! ### Section 4.2: NPCR and UACI differential attack metrics -/

/-- Binary pixel-difference array `D(i, j)` equal to `1` if `c₁(i, j) ≠ c₂(i, j)` and `0`
otherwise (`main.tex:345`). -/
def diffIndicator {M N : ℕ} (c₁ c₂ : Fin M → Fin N → Byte) (i : Fin M) (j : Fin N) : ℕ :=
  if c₁ i j ≠ c₂ i j then 1 else 0

/-- Number of Pixels Change Rate `NPCR(c₁, c₂)` in percent (`main.tex:343`). -/
noncomputable def npcr {M N : ℕ} (c₁ c₂ : Fin M → Fin N → Byte) : ℝ :=
  ((∑ i : Fin M, ∑ j : Fin N, (diffIndicator c₁ c₂ i j : ℝ)) / ((M * N : ℕ) : ℝ)) * 100

/-- Unified Average Changing Intensity `UACI(c₁, c₂)` in percent (`main.tex:348`). -/
noncomputable def uaci {M N : ℕ} (c₁ c₂ : Fin M → Fin N → Byte) : ℝ :=
  (1 / ((M * N : ℕ) : ℝ)) *
    (∑ i : Fin M, ∑ j : Fin N, (|(c₁ i j : ℝ) - (c₂ i j : ℝ)| / 255)) * 100

/-- `NPCR` is symmetric in its two images. -/
theorem npcr_comm {M N : ℕ} (c₁ c₂ : Fin M → Fin N → Byte) : npcr c₁ c₂ = npcr c₂ c₁ := by
  simp only [npcr, diffIndicator, ne_comm]

/-- `UACI` is symmetric in its two images. -/
theorem uaci_comm {M N : ℕ} (c₁ c₂ : Fin M → Fin N → Byte) : uaci c₁ c₂ = uaci c₂ c₁ := by
  simp only [uaci]
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [abs_sub_comm]

/-- For any nonempty `M × N` 8-bit images, `0 ≤ NPCR(c₁, c₂) ≤ 100`. -/
theorem npcr_bounds {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (c₁ c₂ : Fin M → Fin N → Byte) :
    0 ≤ npcr c₁ c₂ ∧ npcr c₁ c₂ ≤ 100 := by
  have hMN : (0 : ℝ) < (M * N : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hM hN)
  have hsum_nonneg : 0 ≤ ∑ i : Fin M, ∑ j : Fin N, (diffIndicator c₁ c₂ i j : ℝ) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have hsum_le : ∑ i : Fin M, ∑ j : Fin N, (diffIndicator c₁ c₂ i j : ℝ) ≤ (M * N : ℕ) := by
    calc
      ∑ i : Fin M, ∑ j : Fin N, (diffIndicator c₁ c₂ i j : ℝ)
        ≤ ∑ _i : Fin M, ∑ _j : Fin N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          dsimp only [diffIndicator]
          split_ifs <;> norm_num
      _ = (M * N : ℕ) := by simp [Nat.cast_mul]
  constructor
  · rw [npcr]; positivity
  · rw [npcr]
    have hdiv : (∑ i : Fin M, ∑ j : Fin N, (diffIndicator c₁ c₂ i j : ℝ)) / ((M * N : ℕ) : ℝ) ≤
        1 := (div_le_one hMN).mpr hsum_le
    linarith

/-- Pixel-level inequality `D(i, j) / 255 ≤ |c₁(i, j) - c₂(i, j)| / 255 ≤ D(i, j)` for 8-bit
bytes. -/
private theorem byte_abs_diff_bounds (a b : Byte) :
    (diffIndicator (M := 1) (N := 1) (fun _ _ => a) (fun _ _ => b) 0 0 : ℝ) / 255 ≤
      |(a.val : ℝ) - (b.val : ℝ)| / 255 ∧
    |(a.val : ℝ) - (b.val : ℝ)| / 255 ≤
      (diffIndicator (M := 1) (N := 1) (fun _ _ => a) (fun _ _ => b) 0 0 : ℝ) := by
  by_cases h : a ≠ b
  · have hdi : diffIndicator (M := 1) (N := 1) (fun _ _ => a) (fun _ _ => b) 0 0 = 1 := by
      simp [diffIndicator, h]
    rw [hdi, Nat.cast_one]
    have hval_ne : a.val ≠ b.val := fun hv => h (Fin.ext hv)
    have ha : a.val ≤ 255 := Nat.le_pred_of_lt a.isLt
    have hb : b.val ≤ 255 := Nat.le_pred_of_lt b.isLt
    have h1 : (1 : ℝ) ≤ |(a.val : ℝ) - (b.val : ℝ)| := by
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hle : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have hle : (b.val : ℝ) + 1 ≤ (a.val : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]
        linarith
    have h255 : |(a.val : ℝ) - (b.val : ℝ)| ≤ 255 := by
      have ha' : (a.val : ℝ) ≤ 255 := by exact_mod_cast ha
      have hb' : (b.val : ℝ) ≤ 255 := by exact_mod_cast hb
      have ha0 : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
      have hb0 : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    exact ⟨by linarith, by linarith⟩
  · push Not at h
    subst h
    simp [diffIndicator]

/-- Sharp comparison between `NPCR` and `UACI`: `NPCR / 255 ≤ UACI ≤ NPCR`. -/
theorem npcr_uaci_comparison {M N : ℕ} (c₁ c₂ : Fin M → Fin N → Byte) :
    npcr c₁ c₂ / 255 ≤ uaci c₁ c₂ ∧ uaci c₁ c₂ ≤ npcr c₁ c₂ := by
  have h1 : ∑ i : Fin M, ∑ j : Fin N, ((diffIndicator c₁ c₂ i j : ℝ) / 255) ≤
      ∑ i : Fin M, ∑ j : Fin N, (|(c₁ i j : ℝ) - (c₂ i j : ℝ)| / 255) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simpa [diffIndicator] using (byte_abs_diff_bounds (c₁ i j) (c₂ i j)).1
  have h2 : ∑ i : Fin M, ∑ j : Fin N, (|(c₁ i j : ℝ) - (c₂ i j : ℝ)| / 255) ≤
      ∑ i : Fin M, ∑ j : Fin N, (diffIndicator c₁ c₂ i j : ℝ) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simpa [diffIndicator] using (byte_abs_diff_bounds (c₁ i j) (c₂ i j)).2
  have hMN : (0 : ℝ) ≤ ((M * N : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [npcr, uaci]
  have hfactor : ∑ i : Fin M, ∑ j : Fin N, ((diffIndicator c₁ c₂ i j : ℝ) / 255) =
      (∑ i : Fin M, ∑ j : Fin N, (diffIndicator c₁ c₂ i j : ℝ)) / 255 := by
    simp only [← Finset.sum_div]
  rw [hfactor] at h1
  constructor
  · have hdiv := div_le_div_of_nonneg_right h1 hMN
    have hmul := mul_le_mul_of_nonneg_right hdiv (by norm_num : (0 : ℝ) ≤ 100)
    have hlhs : (∑ i : Fin M, ∑ j : Fin N, (diffIndicator c₁ c₂ i j : ℝ)) / 255 /
        ((M * N : ℕ) : ℝ) * 100 =
        (∑ i : Fin M, ∑ j : Fin N, (diffIndicator c₁ c₂ i j : ℝ)) / ((M * N : ℕ) : ℝ) * 100 /
        255 := by ring
    have hrhs : (∑ i : Fin M, ∑ j : Fin N, (|(c₁ i j : ℝ) - (c₂ i j : ℝ)| / 255)) /
        ((M * N : ℕ) : ℝ) * 100 =
        1 / ((M * N : ℕ) : ℝ) *
          (∑ i : Fin M, ∑ j : Fin N, (|(c₁ i j : ℝ) - (c₂ i j : ℝ)| / 255)) * 100 := by ring
    linarith
  · have hdiv := div_le_div_of_nonneg_right h2 hMN
    have hmul := mul_le_mul_of_nonneg_right hdiv (by norm_num : (0 : ℝ) ≤ 100)
    have hlhs : (∑ i : Fin M, ∑ j : Fin N, (|(c₁ i j : ℝ) - (c₂ i j : ℝ)| / 255)) /
        ((M * N : ℕ) : ℝ) * 100 =
        1 / ((M * N : ℕ) : ℝ) *
          (∑ i : Fin M, ∑ j : Fin N, (|(c₁ i j : ℝ) - (c₂ i j : ℝ)| / 255)) * 100 := by ring
    linarith

/-- For any nonempty `M × N` 8-bit images, `0 ≤ UACI(c₁, c₂) ≤ 100`. -/
theorem uaci_bounds {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (c₁ c₂ : Fin M → Fin N → Byte) :
    0 ≤ uaci c₁ c₂ ∧ uaci c₁ c₂ ≤ 100 := by
  have hcmp := npcr_uaci_comparison c₁ c₂
  have hnb := npcr_bounds hM hN c₁ c₂
  exact ⟨by linarith, by linarith⟩

/-- `NPCR(c₁, c₂) = 0` iff the two images are identical (for `M, N > 0`). -/
theorem npcr_eq_zero_iff {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (c₁ c₂ : Fin M → Fin N → Byte) :
    npcr c₁ c₂ = 0 ↔ c₁ = c₂ := by
  have hMN : ((M * N : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.mul_pos hM hN)).ne'
  constructor
  · intro h
    rw [npcr] at h
    have hsum : ∑ i : Fin M, ∑ j : Fin N, (diffIndicator c₁ c₂ i j : ℝ) = 0 := by
      have hdiv : (∑ i : Fin M, ∑ j : Fin N, (diffIndicator c₁ c₂ i j : ℝ)) /
          ((M * N : ℕ) : ℝ) = 0 := by linarith
      exact (div_eq_zero_iff.mp hdiv).resolve_right hMN
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => (Nat.cast_nonneg _ : (0 : ℝ) ≤ _)).mp hsum
    funext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ =>
      (Nat.cast_nonneg _ : (0 : ℝ) ≤ _)).mp (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
    simp only [diffIndicator, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] at hij
    exact hij
  · intro h
    subst h
    simp [npcr, diffIndicator]

/-- `UACI(c₁, c₂) = 0` iff the two images are identical (for `M, N > 0`). -/
theorem uaci_eq_zero_iff {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (c₁ c₂ : Fin M → Fin N → Byte) :
    uaci c₁ c₂ = 0 ↔ c₁ = c₂ := by
  constructor
  · intro h
    have hcmp := npcr_uaci_comparison c₁ c₂
    have hnpcr0 : npcr c₁ c₂ = 0 := le_antisymm (by linarith) (npcr_bounds hM hN c₁ c₂).1
    exact (npcr_eq_zero_iff hM hN c₁ c₂).mp hnpcr0
  · intro h
    subst h
    simp [uaci]

/-- `NPCR(c₁, c₂) = 100` iff every pixel differs between `c₁` and `c₂` (for `M, N > 0`). -/
theorem npcr_eq_hundred_iff {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (c₁ c₂ : Fin M → Fin N → Byte) :
    npcr c₁ c₂ = 100 ↔ ∀ i j, c₁ i j ≠ c₂ i j := by
  have hMN : (0 : ℝ) < (M * N : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hM hN)
  constructor
  · intro h i j
    rw [npcr] at h
    have hsum : ∑ i' : Fin M, ∑ j' : Fin N, (diffIndicator c₁ c₂ i' j' : ℝ) = (M * N : ℕ) := by
      have hdiv : (∑ i' : Fin M, ∑ j' : Fin N, (diffIndicator c₁ c₂ i' j' : ℝ)) /
          ((M * N : ℕ) : ℝ) = 1 := by linarith
      exact (div_eq_one_iff_eq hMN.ne').mp hdiv
    have hzero : ∑ i' : Fin M, ∑ j' : Fin N, (1 - (diffIndicator c₁ c₂ i' j' : ℝ)) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsum, Nat.cast_mul, sub_self]
    have hle1 : ∀ i' j', (0 : ℝ) ≤ 1 - (diffIndicator c₁ c₂ i' j' : ℝ) := by
      intro i' j'
      dsimp only [diffIndicator]
      split_ifs <;> norm_num
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
      Finset.sum_nonneg fun j' _ => hle1 i' j').mp hzero
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ =>
      hle1 i j').mp (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
    dsimp only [diffIndicator] at hij
    by_contra heq
    simp [heq] at hij
  · intro h
    rw [npcr]
    have hsum : ∑ i : Fin M, ∑ j : Fin N, (diffIndicator c₁ c₂ i j : ℝ) = (M * N : ℕ) := by
      simp [diffIndicator, h, Nat.cast_mul]
    rw [hsum, div_self hMN.ne', one_mul]

/-! ### Theoretical expectations of NPCR and UACI for independent uniform 8-bit ciphertexts -/

/-- Exact pairwise `L¹` sum `3 * ∑_{x,y < L} |x - y| = L * (L^2 - 1)` over `Fin L`. -/
private theorem three_mul_sum_abs_sub_fin (L : ℕ) :
    3 * ∑ x : Fin L, ∑ y : Fin L, |(x.val : ℝ) - (y.val : ℝ)| =
      (L : ℝ) * ((L : ℝ) ^ 2 - 1) := by
  induction L with
  | zero => simp
  | succ n ih =>
    have hsplit : ∑ x : Fin (n + 1), ∑ y : Fin (n + 1), |(x.val : ℝ) - (y.val : ℝ)| =
        (∑ x : Fin n, ∑ y : Fin n, |(x.val : ℝ) - (y.val : ℝ)|) +
          2 * ∑ k : Fin n, ((n : ℝ) - (k.val : ℝ)) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, sub_self, abs_zero,
        add_zero, Finset.sum_add_distrib]
      have h1 : ∀ k : Fin n, |(k.val : ℝ) - (n : ℝ)| = (n : ℝ) - (k.val : ℝ) := by
        intro k
        have hlt : (k.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast k.isLt.le
        rw [abs_of_nonpos (by linarith)]
        ring
      have h2 : ∀ k : Fin n, |(n : ℝ) - (k.val : ℝ)| = (n : ℝ) - (k.val : ℝ) := by
        intro k
        have hlt : (k.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast k.isLt.le
        exact abs_of_nonneg (by linarith)
      simp only [h1, h2]
      ring
    have htri : 2 * ∑ k : Fin n, ((n : ℝ) - (k.val : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) := by
      have hsumk : 2 * ∑ k : Fin n, (k.val : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        clear ih hsplit
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
          linarith
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      linarith
    rw [hsplit, htri, mul_add, ih]
    push_cast
    ring

/-- Expected `NPCR` of two independent uniformly random 8-bit images is
`25500 / 256 = 99.609375%`. -/
theorem expectedUniformNPCR_eq :
    ((∑ x : Byte, ∑ y : Byte, (if x ≠ y then (1 : ℝ) else 0)) / (256 * 256 : ℝ)) * 100 =
      25500 / 256 := by
  have hinner : ∀ x : Byte, ∑ y : Byte, (if x ≠ y then (1 : ℝ) else 0) = 255 := by
    intro x
    have hsplit : ∑ y : Byte, (if x ≠ y then (1 : ℝ) else 0) +
        ∑ y : Byte, (if x = y then (1 : ℝ) else 0) = ∑ _y : Byte, (1 : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : x = y <;> simp [hxy]
    have hdiag : ∑ y : Byte, (if x = y then (1 : ℝ) else 0) = 1 := by
      simp
    have hall : ∑ _y : Byte, (1 : ℝ) = 256 := by
      simp only [Finset.sum_const, Finset.card_univ, Byte, Fintype.card_fin, nsmul_eq_mul, mul_one]
      norm_num
    rw [hdiag, hall] at hsplit
    exact (eq_sub_of_add_eq hsplit).trans (by norm_num)
  simp only [hinner, Finset.sum_const, Finset.card_univ, Byte, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Expected `UACI` of two independent uniformly random 8-bit images is `6425 / 192 ≈ 33.4635%`. -/
theorem expectedUniformUACI_eq :
    ((∑ x : Byte, ∑ y : Byte, (|(x.val : ℝ) - (y.val : ℝ)| / 255)) / (256 * 256 : ℝ)) * 100 =
      6425 / 192 := by
  have hsum : ∑ x : Byte, ∑ y : Byte, |(x.val : ℝ) - (y.val : ℝ)| =
      (256 : ℝ) * ((256 : ℝ) ^ 2 - 1) / 3 := by
    have h := three_mul_sum_abs_sub_fin (2 ^ 8)
    have hcast : ((2 ^ 8 : ℕ) : ℝ) = 256 := by norm_num
    rw [hcast] at h
    exact eq_div_of_mul_eq (by norm_num) (by rw [mul_comm]; exact h)
  have hdiv : ∑ x : Byte, ∑ y : Byte, (|(x.val : ℝ) - (y.val : ℝ)| / 255) =
      (∑ x : Byte, ∑ y : Byte, |(x.val : ℝ) - (y.val : ℝ)|) / 255 := by
    simp only [← Finset.sum_div]
  rw [hdiv, hsum]
  norm_num

end Papers.arxiv_2408_06964
