module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Golovnev, Zeyu Guo, Pooya Hatami,
   Satyajeet Nagargoje, Chao Yan, "Hilbert Functions and Low-Degree Randomness Extractors",
   arXiv:2405.10277, https://arxiv.org/abs/2405.10277. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2405_10277.FullHilbertCover
public import CslibFrontier.Probability.Chernoff
public import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fixed-Source Low-Degree Extractors and Correlation Bounds

Formalizes Section 2.1 (Chernoff and Hoeffding recalls), Theorem 7.3 (`thm:main-extractor` /
`thm:intro-extractor-fixedsource`), and Theorem 1.11 (`thm:intro-correlationbound`) of Golovnev,
Guo, Hatami, Nagargoje, and Yan, *Hilbert Functions and Low-Degree Randomness Extractors*
(`arXiv:2405.10277`):

* `chernoff_bound` (`chernoff`) and `hoeffding_bound` (`hoeffding`): direct recalls of
  `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_mul` and
  `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge`.
* `prob_lowDegree_correlation_bound` (Theorem 1.11, `thm:intro-correlationbound`): for every
  fixed function `g : 𝔽_2^n → 𝔽_2` and min-entropy-`≥ k` source `X`, a uniformly random
  degree-`d` polynomial satisfies `|Pr[f(X) = g(X)] - 1/2| ≤ ε` with probability at least
  `1 - exp(3n - ε² \binom{ℓ}{\le d} / (C n²))`.
* `prob_isBitExtractorFor_ge` (Theorem 7.3, `thm:main-extractor`): specialization of
  `prob_lowDegree_correlation_bound` to `g ≡ 1`.
-/

public section

namespace Papers.arxiv_2405_10277

open Finset
open scoped Cslib.Probability.PMF

/-! ### Section 2.1: Recalls of Chernoff and Hoeffding Bounds -/

section ConcentrationRecalls

/-- **Chernoff bound** (`chernoff`, Section 2.1): direct recall of
`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_mul`. -/
theorem chernoff_bound {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {outcome | δ * ∑ i, ∑ a, (p i a).toReal * score i a ≤
        |∑ i, score i (outcome i) - ∑ i, ∑ a, (p i a).toReal * score i a|}).toReal ≤
      2 * Real.exp (-(δ ^ 2 * (∑ i, ∑ a, (p i a).toReal * score i a) / 3)) :=
  Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_mul p score hscore hδ hδ₁

/-- **Hoeffding's inequality** (`hoeffding`, Section 2.1): direct recall of
`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge`. -/
theorem hoeffding_bound {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ) {bound R : ℝ} (hbound : 0 ≤ bound)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 bound) (hR : 0 ≤ R) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {outcome | R ≤
        |∑ i, score i (outcome i) - ∑ i, ∑ a, (p i a).toReal * score i a|}).toReal ≤
      2 * Real.exp (-2 * R ^ 2 / (Fintype.card ι * bound ^ 2)) :=
  Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge p score hbound hscore hR

end ConcentrationRecalls

/-! ### Theorem 1.10 (`thm:intro-correlationbound`) and Theorem 7.3 (`thm:main-extractor`) -/

section FixedSourceExtraction

private theorem pmf_toOuterMeasure_le_one {α : Type*} (μ : PMF α) (s : Set α) :
    μ.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← μ.tsum_coe]
  exact tsum_le_tsum (fun a => Set.indicator_le_self s μ a)

private theorem pmf_toOuterMeasure_ne_top {α : Type*} (μ : PMF α) (s : Set α) :
    μ.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one μ s)

private theorem pmf_toOuterMeasure_univ {α : Type*} (μ : PMF α) :
    μ.toOuterMeasure Set.univ = 1 := by
  rw [PMF.toOuterMeasure_apply]
  simp [μ.tsum_coe]

private theorem pmf_toOuterMeasure_support {α : Type*} (μ : PMF α) :
    μ.toOuterMeasure μ.support = 1 := by
  rw [PMF.toOuterMeasure_apply, ← μ.tsum_coe]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ μ.support
  · exact Set.indicator_of_mem ha _
  · rw [Set.indicator_of_notMem ha]
    exact (not_ne_iff.mp ((PMF.mem_support_iff μ a).not.mp ha)).symm

private theorem pmf_toOuterMeasure_union_le {α : Type*} (μ : PMF α) (s t : Set α) :
    μ.toOuterMeasure (s ∪ t) ≤ μ.toOuterMeasure s + μ.toOuterMeasure t := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
    ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  by_cases hs : a ∈ s <;> by_cases ht : a ∈ t <;> simp [hs, ht]

private theorem pmf_toOuterMeasure_biUnion_finset_le {α ι : Type*} (μ : PMF α)
    (I : Finset ι) (f : ι → Set α) :
    μ.toOuterMeasure (⋃ i ∈ I, f i) ≤ ∑ i ∈ I, μ.toOuterMeasure (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (pmf_toOuterMeasure_union_le μ _ _).trans (add_le_add le_rfl ih)

/-- Auxiliary lemma: existence of an almost-uniform covering of `S_i` by full-Hilbert-dimension
sets `T_1, ..., T_t` of size `B = \binom{ℓ}{\le d}`. -/
private theorem exists_almostUniform_fullHilbert_cover {n d ℓ : ℕ}
    (Si : Finset (Fin n → ZMod 2)) {ε' : ℝ}
    (hε'_pos : 0 < ε') (hε'_le : ε' ≤ 1 / 64)
    (hSi_big : (2 : ℝ) ^ (2 * ℓ + 1) / ε' < (Si.card : ℝ))
    (hfail_lt : (2 : ℝ) ^ (n + 1) * Real.exp (-(ε' ^ 2 * (chooseLe ℓ d : ℝ) / 7)) < 1) :
    let B := chooseLe ℓ d
    ∃ (T : Fin Si.card → Finset (Fin n → ZMod 2)),
      (∀ j : Fin Si.card, T j ⊆ Si ∧ (T j).card = B ∧
        hilbertFunc ((T j : Finset _) : Set (Fin n → ZMod 2)) d = B) ∧
      (∀ x ∈ Si,
        (1 - 2 * ε') * (B : ℝ) ≤
          ((Finset.univ.filter fun j : Fin Si.card => x ∈ T j).card : ℝ) ∧
        ((Finset.univ.filter fun j : Fin Si.card => x ∈ T j).card : ℝ) ≤
          (1 + 2 * ε') * (B : ℝ)) := by
  classical
  intro B
  have hB_pos : 1 ≤ B := by
    rw [show B = chooseLe ℓ d from rfl, chooseLe_eq_sum]
    have h0 : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ d)
    calc 1 = Nat.choose ℓ 0 := (Nat.choose_zero_right ℓ).symm
      _ ≤ ∑ i ∈ Finset.range (d + 1), Nat.choose ℓ i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
  have hB_rpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB_pos
  have hB_le_pow : (B : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    have hnat : chooseLe ℓ d ≤ 2 ^ ℓ := by
      have h1 : chooseLe ℓ d ≤ ∑ i ∈ Finset.range (ℓ + 1), Nat.choose ℓ i := by
        rw [chooseLe_eq_sum]
        by_cases hdℓ : d ≤ ℓ
        · exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hdℓ))
        · rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (by omega : ℓ ≤ d)))]
          intro i hi hnot
          exact Nat.choose_eq_zero_of_lt (by simp only [Finset.mem_range] at hi hnot; omega)
      simpa [Nat.sum_range_choose] using h1
    exact_mod_cast hnat
  have hSi_rpos : (0 : ℝ) < Si.card := lt_trans (by positivity) hSi_big
  have hSi_ne : Si.Nonempty := Finset.card_pos.mp (by exact_mod_cast hSi_rpos)
  set δ : ℝ := (B : ℝ) * (2 : ℝ) ^ ℓ / (Si.card : ℝ)
  have hδ_le : δ ≤ ε' / 2 := by
    rw [div_le_iff₀ hSi_rpos]
    have h1 : (2 : ℝ) ^ (2 * ℓ + 1) = 2 * ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ) := by
      rw [pow_succ, two_mul, pow_add]; ring
    have h2 : (2 : ℝ) ^ (2 * ℓ + 1) < (Si.card : ℝ) * ε' := (div_lt_iff₀ hε'_pos).mp hSi_big
    have h3 : (B : ℝ) * (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ :=
      mul_le_mul_of_nonneg_right hB_le_pow (by positivity)
    linarith
  have hδ_lt1 : δ < 1 := by linarith
  let G := (Si.powersetCard B).filter fun (T : Finset (Fin n → ZMod 2)) =>
    hilbertFunc (T : Set (Fin n → ZMod 2)) d = B
  obtain ⟨hG_ne, hG_bounds⟩ := prob_mem_good_subset_bounds (d := d) (ℓ := ℓ) Si hδ_lt1 hSi_ne
  let q : PMF (Finset (Fin n → ZMod 2)) := Cslib.Probability.PMF.uniformOfFinset G hG_ne
  let prod : PMF (Fin Si.card → Finset (Fin n → ZMod 2)) :=
    Cslib.Probability.PMF.pi fun _ : Fin Si.card => q
  -- For each `x ∈ Si`, apply two-sided Chernoff (`pi_sum_ge_one_add_mul_of_le_one` +
  -- `pi_sum_le_one_sub_mul`).
  have hbad_x : ∀ x ∈ Si,
      (prod.toOuterMeasure {T |
          ((Finset.univ.filter fun j : Fin Si.card => x ∈ T j).card : ℝ) < (1 - 2 * ε') * (B : ℝ) ∨
          (1 + 2 * ε') * (B : ℝ) <
            ((Finset.univ.filter fun j : Fin Si.card => x ∈ T j).card : ℝ)}).toReal ≤
        2 * Real.exp (-(ε' ^ 2 * (B : ℝ) / 7)) := by
    intro x hx
    let score : Fin Si.card → Finset (Fin n → ZMod 2) → ℝ :=
      fun _ T => if x ∈ T then 1 else 0
    have hscore_range : ∀ (j : Fin Si.card) (T : Finset (Fin n → ZMod 2)),
        T ∈ q.support → score j T ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ T _; dsimp [score]; split_ifs <;> simp
    have hsum_eq : ∀ T : Fin Si.card → Finset (Fin n → ZMod 2),
        ∑ j : Fin Si.card, score j (T j) =
          ((Finset.univ.filter fun j : Fin Si.card => x ∈ T j).card : ℝ) := by
      intro T
      conv_rhs => rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [score]
    have hmean_eq : ∑ _j : Fin Si.card, ∑ T : Finset (Fin n → ZMod 2), (q T).toReal * score _j T =
        (Si.card : ℝ) * (q.toOuterMeasure {T | x ∈ T}).toReal := by
      have hsingle : ∑ T : Finset (Fin n → ZMod 2), (q T).toReal * (if x ∈ T then (1 : ℝ) else 0) =
          (q.toOuterMeasure {T | x ∈ T}).toReal := by
        rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
          rw [Set.indicator_apply]; split_ifs
          · exact PMF.apply_ne_top _ _
          · simp)]
        refine Finset.sum_congr rfl fun T _ => ?_
        by_cases h : x ∈ T <;> simp [h]
      simp only [score, hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    obtain ⟨hlo_p, hhi_p⟩ := hG_bounds x hx
    have hmean_lo : (1 - ε') * (B : ℝ) ≤
        ∑ j : Fin Si.card, ∑ T, (q T).toReal * score j T := by
      rw [hmean_eq]
      calc (1 - ε') * (B : ℝ)
          ≤ (1 - δ) * (B : ℝ) := by nlinarith
        _ = (Si.card : ℝ) * ((1 - δ) * ((B : ℝ) / (Si.card : ℝ))) := by
            field_simp [hSi_rpos.ne']
        _ ≤ (Si.card : ℝ) * (q.toOuterMeasure {T | x ∈ T}).toReal :=
            mul_le_mul_of_nonneg_left hlo_p hSi_rpos.le
    have hmean_hi : ∑ j : Fin Si.card, ∑ T, (q T).toReal * score j T ≤
        (1 + ε') * (B : ℝ) := by
      rw [hmean_eq]
      have hinv_le : (1 - δ)⁻¹ ≤ 1 + ε' := by
        rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - δ)]
        nlinarith
      calc (Si.card : ℝ) * (q.toOuterMeasure {T | x ∈ T}).toReal
          ≤ (Si.card : ℝ) * ((1 - δ)⁻¹ * ((B : ℝ) / (Si.card : ℝ))) :=
            mul_le_mul_of_nonneg_left hhi_p hSi_rpos.le
        _ = (1 - δ)⁻¹ * (B : ℝ) := by field_simp [hSi_rpos.ne']
        _ ≤ (1 + ε') * (B : ℝ) := mul_le_mul_of_nonneg_right hinv_le hB_rpos.le
    -- Upper tail with `μ_hi = (1 + ε') * B`, `δ_hi = ε' / (1 + ε')`.
    have hup := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one
      (fun _ : Fin Si.card => q) score hscore_range
      (μ := (1 + ε') * (B : ℝ)) (δ := ε' / (1 + ε'))
      hmean_hi (by positivity) (by rw [div_le_one (by linarith)]; linarith)
    have hup_eq : (1 + ε' / (1 + ε')) * ((1 + ε') * (B : ℝ)) = (1 + 2 * ε') * (B : ℝ) := by
      have : (0 : ℝ) < 1 + ε' := by linarith
      field_simp; ring
    have hup_exp : Real.exp (-((ε' / (1 + ε')) ^ 2 * ((1 + ε') * (B : ℝ)) / 3)) ≤
        Real.exp (-(ε' ^ 2 * (B : ℝ) / 7)) := by
      rw [Real.exp_le_exp, neg_le_neg_iff]
      have h1 : (ε' / (1 + ε')) ^ 2 * ((1 + ε') * (B : ℝ)) / 3 =
          ε' ^ 2 * (B : ℝ) / (3 * (1 + ε')) := by
        have : (0 : ℝ) < 1 + ε' := by linarith
        field_simp
      rw [h1]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    -- Lower tail with `μ_lo = (1 - ε') * B`, `δ_lo = ε' / (1 - ε')`.
    have hlo := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
      (fun _ : Fin Si.card => q) score hscore_range
      (μ := (1 - ε') * (B : ℝ)) (δ := ε' / (1 - ε'))
      hmean_lo (div_nonneg hε'_pos.le (by linarith))
    have hlo_eq : (1 - ε' / (1 - ε')) * ((1 - ε') * (B : ℝ)) = (1 - 2 * ε') * (B : ℝ) := by
      have : (0 : ℝ) < 1 - ε' := by linarith
      field_simp; ring
    have hlo_exp : Real.exp (-((ε' / (1 - ε')) ^ 2 * ((1 - ε') * (B : ℝ)) / 2)) ≤
        Real.exp (-(ε' ^ 2 * (B : ℝ) / 7)) := by
      rw [Real.exp_le_exp, neg_le_neg_iff]
      have h1 : (ε' / (1 - ε')) ^ 2 * ((1 - ε') * (B : ℝ)) / 2 =
          ε' ^ 2 * (B : ℝ) / (2 * (1 - ε')) := by
        have : (0 : ℝ) < 1 - ε' := by linarith
        field_simp
      rw [h1]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    let E_lo : Set (Fin Si.card → Finset (Fin n → ZMod 2)) :=
      {T | ∑ j, score j (T j) ≤ (1 - 2 * ε') * (B : ℝ)}
    let E_hi : Set (Fin Si.card → Finset (Fin n → ZMod 2)) :=
      {T | (1 + 2 * ε') * (B : ℝ) ≤ ∑ j, score j (T j)}
    have hsub : {T : Fin Si.card → Finset (Fin n → ZMod 2) |
          ((Finset.univ.filter fun j : Fin Si.card => x ∈ T j).card : ℝ) < (1 - 2 * ε') * (B : ℝ) ∨
          (1 + 2 * ε') * (B : ℝ) <
            ((Finset.univ.filter fun j : Fin Si.card => x ∈ T j).card : ℝ)} ⊆
        E_lo ∪ E_hi := by
      intro T hT
      simp only [Set.mem_ofPred_eq, ← hsum_eq T] at hT
      rcases hT with h | h
      · exact Or.inl (le_of_lt h)
      · exact Or.inr (le_of_lt h)
    have hunion : (prod.toOuterMeasure (E_lo ∪ E_hi)).toReal ≤
        (prod.toOuterMeasure E_lo).toReal + (prod.toOuterMeasure E_hi).toReal := by
      have h1 := pmf_toOuterMeasure_union_le prod E_lo E_hi
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨pmf_toOuterMeasure_ne_top prod _,
        pmf_toOuterMeasure_ne_top prod _⟩) h1
      rwa [ENNReal.toReal_add (pmf_toOuterMeasure_ne_top prod _)
        (pmf_toOuterMeasure_ne_top prod _)] at h2
    have hmono : (prod.toOuterMeasure {T |
          ((Finset.univ.filter fun j : Fin Si.card => x ∈ T j).card : ℝ) < (1 - 2 * ε') * (B : ℝ) ∨
          (1 + 2 * ε') * (B : ℝ) <
            ((Finset.univ.filter fun j : Fin Si.card => x ∈ T j).card : ℝ)}).toReal ≤
        (prod.toOuterMeasure (E_lo ∪ E_hi)).toReal :=
      ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top prod _) (prod.toOuterMeasure.mono hsub)
    rw [hup_eq] at hup
    rw [hlo_eq] at hlo
    linarith
  -- Union bound over `x ∈ Si` (`|Si| ≤ 2^n`).
  let BadAll : Set (Fin Si.card → Finset (Fin n → ZMod 2)) :=
    ⋃ x ∈ Si, {T |
      ((Finset.univ.filter fun j : Fin Si.card => x ∈ T j).card : ℝ) < (1 - 2 * ε') * (B : ℝ) ∨
      (1 + 2 * ε') * (B : ℝ) <
        ((Finset.univ.filter fun j : Fin Si.card => x ∈ T j).card : ℝ)}
  have hbadAll_lt1 : (prod.toOuterMeasure BadAll).toReal < 1 := by
    have hsub_sum : prod.toOuterMeasure BadAll ≤
        ∑ x ∈ Si, prod.toOuterMeasure {T |
          ((Finset.univ.filter fun j : Fin Si.card => x ∈ T j).card : ℝ) < (1 - 2 * ε') * (B : ℝ) ∨
          (1 + 2 * ε') * (B : ℝ) <
            ((Finset.univ.filter fun j : Fin Si.card => x ∈ T j).card : ℝ)} :=
      pmf_toOuterMeasure_biUnion_finset_le prod Si _
    have htr : (prod.toOuterMeasure BadAll).toReal ≤
        ∑ x ∈ Si, (prod.toOuterMeasure {T |
          ((Finset.univ.filter fun j : Fin Si.card => x ∈ T j).card : ℝ) < (1 - 2 * ε') * (B : ℝ) ∨
          (1 + 2 * ε') * (B : ℝ) <
            ((Finset.univ.filter fun j : Fin Si.card => x ∈ T j).card : ℝ)}).toReal := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun _ _ => pmf_toOuterMeasure_ne_top prod _) hsub_sum
      rwa [ENNReal.toReal_sum fun _ _ => pmf_toOuterMeasure_ne_top prod _] at h1
    have hSi_le_2n : (Si.card : ℝ) ≤ (2 : ℝ) ^ n := by
      have hnat : Si.card ≤ 2 ^ n := by
        have := Finset.card_le_univ Si
        simpa [Fintype.card_pi_const, ZMod.card] using this
      exact_mod_cast hnat
    calc (prod.toOuterMeasure BadAll).toReal
        ≤ ∑ _x ∈ Si, 2 * Real.exp (-(ε' ^ 2 * (B : ℝ) / 7)) :=
          htr.trans (Finset.sum_le_sum hbad_x)
      _ = (Si.card : ℝ) * (2 * Real.exp (-(ε' ^ 2 * (B : ℝ) / 7))) := by simp
      _ ≤ (2 : ℝ) ^ n * (2 * Real.exp (-(ε' ^ 2 * (B : ℝ) / 7))) :=
          mul_le_mul_of_nonneg_right hSi_le_2n (by positivity)
      _ = (2 : ℝ) ^ (n + 1) * Real.exp (-(ε' ^ 2 * (B : ℝ) / 7)) := by rw [pow_succ]; ring
      _ < 1 := hfail_lt
  have hex : ∃ T ∈ prod.support, T ∉ BadAll := by
    by_contra hall
    push Not at hall
    have h1 : prod.toOuterMeasure BadAll = 1 := by
      have hsup : prod.toOuterMeasure prod.support = 1 := pmf_toOuterMeasure_support prod
      have hge := prod.toOuterMeasure.mono (show prod.support ⊆ BadAll from hall)
      exact le_antisymm (pmf_toOuterMeasure_le_one prod BadAll) (hsup ▸ hge)
    rw [h1, ENNReal.toReal_one] at hbadAll_lt1
    exact lt_irrefl 1 hbadAll_lt1
  obtain ⟨T, hTsup, hTgood⟩ := hex
  refine ⟨T, fun j => ?_, fun x hx => ?_⟩
  · have hTj : T j ∈ q.support := (Cslib.Probability.PMF.mem_support_pi_iff _ T).mp hTsup j
    have hTG : T j ∈ G := (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff hG_ne _).mp hTj
    have h1 := Finset.mem_filter.mp hTG
    have h2 := Finset.mem_powersetCard.mp h1.1
    exact ⟨h2.1, h2.2, h1.2⟩
  · have hnot : ¬ (((Finset.univ.filter fun j : Fin Si.card => x ∈ T j).card : ℝ) <
        (1 - 2 * ε') * (B : ℝ) ∨
        (1 + 2 * ε') * (B : ℝ) <
          ((Finset.univ.filter fun j : Fin Si.card => x ∈ T j).card : ℝ)) :=
      fun h => hTgood (Set.mem_biUnion hx h)
    push Not at hnot
    exact hnot

/-- **Theorem 1.11 (`thm:intro-correlationbound`)**: for `n, k ≥ 1`, `d : ℕ`, `ε > 0`, any fixed
function `g : 𝔽_2^n → 𝔽_2`, and any distribution `X` over `𝔽_2^n` with `H_∞(X) ≥ k`, a uniformly
random polynomial `f ∈ F2Poly n d` satisfies `|Pr_{x ~ X}[f(x) = g(x)] - 1/2| ≤ ε` with
probability at least `1 - exp(3n - ε² \binom{ℓ}{\le d} / (C n²))` where
`ℓ = ⌊k/2 - log₂(32n/ε)⌋` and `C = 7 · 32²`. -/
theorem prob_lowDegree_correlation_bound {n d k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) (g : (Fin n → ZMod 2) → ZMod 2)
    (X : PMF (Fin n → ZMod 2)) (hH : (k : ℝ) ≤ Cslib.Probability.PMF.minEntropy X) :
    let ℓ : ℕ := Nat.floor ((k : ℝ) / 2 - Real.logb 2 (32 * n / ε))
    let C : ℝ := 7 * (32 : ℝ) ^ 2
    1 - Real.exp (3 * n - ε ^ 2 * (chooseLe ℓ d : ℝ) / (C * (n : ℝ) ^ 2)) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (F2Poly n d)).toOuterMeasure
        {f : F2Poly n d |
          |(X.toOuterMeasure {x | MvPolynomial.eval x f.1 = g x}).toReal - 1 / 2| ≤ ε}).toReal := by
  classical
  intro ℓ C
  set B := chooseLe ℓ d
  -- Trivial case 1: `ε ≥ 1 / 2`.
  by_cases hε_half : 1 / 2 ≤ ε
  · have hall : {f : F2Poly n d |
        |(X.toOuterMeasure {x | MvPolynomial.eval x f.1 = g x}).toReal - 1 / 2| ≤ ε} =
          Set.univ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have h0 : 0 ≤ (X.toOuterMeasure {x | MvPolynomial.eval x f.1 = g x}).toReal :=
        ENNReal.toReal_nonneg
      have h1 : (X.toOuterMeasure {x | MvPolynomial.eval x f.1 = g x}).toReal ≤ 1 := by
        have := ENNReal.toReal_mono ENNReal.one_ne_top
          (pmf_toOuterMeasure_le_one X {x | MvPolynomial.eval x f.1 = g x})
        simpa using this
      rw [abs_le]; constructor <;> linarith
    rw [hall, pmf_toOuterMeasure_univ, ENNReal.toReal_one]
    have : 0 < Real.exp (3 * n - ε ^ 2 * (B : ℝ) / (C * (n : ℝ) ^ 2)) := Real.exp_pos _
    linarith
  push Not at hε_half
  -- Trivial case 2: `3 * n - ε² B / (C n²) ≥ 0`.
  by_cases hexp_nn : 0 ≤ 3 * (n : ℝ) - ε ^ 2 * (B : ℝ) / (C * (n : ℝ) ^ 2)
  · have h1 : 1 ≤ Real.exp (3 * (n : ℝ) - ε ^ 2 * (B : ℝ) / (C * (n : ℝ) ^ 2)) :=
      Real.one_le_exp hexp_nn
    have hnn : 0 ≤ ((Cslib.Probability.PMF.uniformOfFintype (F2Poly n d)).toOuterMeasure
        {f : F2Poly n d |
          |(X.toOuterMeasure {x | MvPolynomial.eval x f.1 = g x}).toReal - 1 / 2| ≤ ε}).toReal :=
      ENNReal.toReal_nonneg
    linarith
  push Not at hexp_nn
  -- Trivial case 3: `k / 2 - log₂(32n / ε) ≤ 0` (then `ℓ = 0`, `B = 1`, contradicting `hexp_nn`).
  have hℓ_real_pos : 0 < (k : ℝ) / 2 - Real.logb 2 (32 * n / ε) := by
    by_contra hle
    push Not at hle
    have hℓ0 : ℓ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    have hB1 : B = 1 := by
      rw [show B = chooseLe ℓ d from rfl, hℓ0, chooseLe_eq_sum]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0; exact Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi0)
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ d)) h0
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hbound : ε ^ 2 * (B : ℝ) / (C * (n : ℝ) ^ 2) ≤ 1 := by
      rw [hB1, Nat.cast_one, mul_one, div_le_one (by positivity)]
      dsimp only [C]
      nlinarith
    linarith
  -- Deduce `k ≤ n`, `ε ≥ 2^{-n}`, and `2^{2ℓ} ≤ 2^k * ε'^2`.
  have hk_le_n : k ≤ n := by
    have h1 := card_support_ge_two_pow_of_le_minEntropy hH
    have h2 : X.support.ncard ≤ 2 ^ n := by
      calc X.support.ncard ≤ (Set.univ : Set (Fin n → ZMod 2)).ncard :=
            Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        _ = 2 ^ n := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]; simp [ZMod.card]
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h1.trans h2)
  set ε' : ℝ := ε / (32 * (n : ℝ))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hε'_pos : 0 < ε' := by positivity
  have hε'_le : ε' ≤ 1 / 64 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [ε']
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 32 * n)]
    linarith
  have h2pow_2ℓ : (2 : ℝ) ^ (2 * ℓ) ≤ (2 : ℝ) ^ k * ε' ^ 2 := by
    have hℓ_le : (ℓ : ℝ) ≤ (k : ℝ) / 2 - Real.logb 2 (32 * n / ε) :=
      Nat.floor_le (le_of_lt hℓ_real_pos)
    have h2ℓ_le : ((2 * ℓ : ℕ) : ℝ) ≤ (k : ℝ) - 2 * Real.logb 2 (32 * n / ε) := by
      push_cast; linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h2ℓ_le
    rw [Real.rpow_natCast] at hpow
    have hrhs : (2 : ℝ) ^ ((k : ℝ) - 2 * Real.logb 2 (32 * n / ε)) = (2 : ℝ) ^ k * ε' ^ 2 := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
        mul_comm (2 : ℝ) (Real.logb 2 (32 * n / ε)),
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity : (0 : ℝ) < 32 * n / ε),
        Real.rpow_two, div_eq_mul_inv, ← inv_pow, inv_div]
    rwa [hrhs] at hpow
  have hε_ge : (2 : ℝ) ^ (-(n : ℤ)) ≤ ε := by
    have hlog_lt : Real.logb 2 (32 * n / ε) < (n : ℝ) := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hk_le_n
      linarith
    have hpow : 32 * (n : ℝ) / ε < (2 : ℝ) ^ n := by
      have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlog_lt
      rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at h
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ hε] at hpow
    rw [zpow_neg, zpow_natCast, inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  have hfail_lt : (2 : ℝ) ^ (n + 1) * Real.exp (-(ε' ^ 2 * (B : ℝ) / 7)) < 1 := by
    have hC_eq : ε' ^ 2 * (B : ℝ) / 7 = ε ^ 2 * (B : ℝ) / (C * (n : ℝ) ^ 2) := by
      dsimp only [ε', C]; field_simp
    have h2n1_le : (2 : ℝ) ^ (n + 1) ≤ Real.exp (3 * n) := by
      have he3 : (4 : ℝ) ≤ Real.exp 3 := by
        have h1 : (2.7 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
        have h2 : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
        rw [← Real.exp_nat_mul] at h2
        norm_num at h2
        linarith
      have h4n : (2 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ n := by
        have hnat : 2 ^ (n + 1) ≤ 4 ^ n := by
          have : 4 ^ n = 2 ^ (2 * n) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
          rw [this]
          exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
        exact_mod_cast hnat
      calc (2 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ n := h4n
        _ ≤ (Real.exp 3) ^ n := pow_le_pow_left₀ (by norm_num) he3 n
        _ = Real.exp (3 * n) := by rw [← Real.exp_nat_mul]; ring_nf
    calc (2 : ℝ) ^ (n + 1) * Real.exp (-(ε' ^ 2 * (B : ℝ) / 7))
        ≤ Real.exp (3 * n) * Real.exp (-(ε' ^ 2 * (B : ℝ) / 7)) :=
          mul_le_mul_of_nonneg_right h2n1_le (Real.exp_pos _).le
      _ = Real.exp (3 * n - ε ^ 2 * (B : ℝ) / (C * (n : ℝ) ^ 2)) := by
          rw [← Real.exp_add, hC_eq]; ring_nf
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_nn
      _ = 1 := Real.exp_zero
  -- Partition `support(X)` into level sets `S_i` (`k ≤ i ≤ 2n`) and tail `S_L` (`p_x ≤
  -- 2^{-(2n+1)}`).
  let p : (Fin n → ZMod 2) → ℝ := fun x => (X x).toReal
  have hp_nn : ∀ x, 0 ≤ p x := fun _ => ENNReal.toReal_nonneg
  have hp_le_k : ∀ x, p x ≤ (2 : ℝ) ^ (-(k : ℝ)) :=
    (Cslib.Probability.PMF.le_minEntropy_iff X).mp hH
  let Si (i : ℕ) : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter fun x =>
      (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) < p x ∧ p x ≤ (2 : ℝ) ^ (-(i : ℤ))
  let SL : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter fun x => p x ≤ (2 : ℝ) ^ (-((2 * n + 1 : ℕ) : ℤ))
  have hpart_disj : ∀ i ∈ Finset.Icc k (2 * n), ∀ j ∈ Finset.Icc k (2 * n),
      i ≠ j → Disjoint (Si i) (Si j) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hi := (Finset.mem_filter.mp hxi).2
    have hj := (Finset.mem_filter.mp hxj).2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : (2 : ℝ) ^ (-(j : ℤ)) ≤ (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      linarith
    · have hpow : (2 : ℝ) ^ (-(i : ℤ)) ≤ (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      linarith
  have hSL_disj : Disjoint SL ((Finset.Icc k (2 * n)).biUnion Si) := by
    rw [Finset.disjoint_left]
    intro x hxL hxU
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxU
    have hi_le : i ≤ 2 * n := (Finset.mem_Icc.mp hi).2
    have hL := (Finset.mem_filter.mp hxL).2
    have hI := (Finset.mem_filter.mp hxi).2.1
    have hpow : (2 : ℝ) ^ (-((2 * n + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    linarith
  have huniv_eq : (Finset.univ : Finset (Fin n → ZMod 2)) =
      SL ∪ (Finset.Icc k (2 * n)).biUnion Si := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, true_iff]
    by_cases hL : p x ≤ (2 : ℝ) ^ (-((2 * n + 1 : ℕ) : ℤ))
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩)
    · push Not at hL
      right
      -- Pick the largest `i ∈ [k, 2n]` with `p x ≤ 2^{-i}`.
      have hex_i : ∃ i ∈ Finset.Icc k (2 * n), p x ≤ (2 : ℝ) ^ (-(i : ℤ)) := by
        refine ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
        simpa [Real.rpow_neg, Real.rpow_natCast, zpow_neg, zpow_natCast] using hp_le_k x
      let Tset := (Finset.Icc k (2 * n)).filter fun (i : ℕ) => p x ≤ (2 : ℝ) ^ (-(i : ℤ))
      have hTne : Tset.Nonempty := by
        obtain ⟨i, hi1, hi2⟩ := hex_i
        exact ⟨i, Finset.mem_filter.mpr ⟨hi1, hi2⟩⟩
      let imax := Tset.max' hTne
      have himax_mem := Finset.mem_filter.mp (Finset.max'_mem Tset hTne)
      refine ⟨imax, Finset.mem_Icc.mp himax_mem.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, himax_mem.2⟩⟩
      by_cases htop : imax = 2 * n
      · rwa [htop]
      · by_contra hle'
        push Not at hle'
        have hlt_top : imax + 1 ≤ 2 * n := by
          have := (Finset.mem_Icc.mp himax_mem.1).2; omega
        have hmem_succ : imax + 1 ∈ Tset :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨le_trans (Finset.mem_Icc.mp himax_mem.1).1 (Nat.le_succ _), hlt_top⟩, hle'⟩
        have hle_max := Finset.le_max' Tset (imax + 1) hmem_succ
        omega
  -- Size bound `|Si i| ≤ 2^{i + 1}` from `∑_{x ∈ Si i} p x ≤ 1`.
  have hSi_card_le : ∀ i, ((Si i).card : ℝ) ≤ (2 : ℝ) ^ (i + 1) := by
    intro i
    have hsum_le1 : ∑ x ∈ Si i, p x ≤ 1 := by
      have htot : ∑ x : Fin n → ZMod 2, p x = 1 := by
        rw [← ENNReal.toReal_one, ← X.tsum_coe, tsum_fintype,
          ENNReal.toReal_sum fun x _ => X.apply_ne_top x]
      rw [← htot]
      exact Finset.sum_le_univ_sum_of_nonneg hp_nn
    have hlb : ((Si i).card : ℝ) * (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) ≤ ∑ x ∈ Si i, p x := by
      calc ((Si i).card : ℝ) * (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ))
          = ∑ _x ∈ Si i, (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) := by simp
        _ ≤ ∑ x ∈ Si i, p x := Finset.sum_le_sum fun x hx => le_of_lt (Finset.mem_filter.mp hx).2.1
    have hinv : (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) * (2 : ℝ) ^ (i + 1) = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    calc ((Si i).card : ℝ) =
      ((Si i).card : ℝ) * (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) * (2 : ℝ) ^ (i + 1) := by
          rw [mul_assoc, hinv, mul_one]
      _ ≤ 1 * (2 : ℝ) ^ (i + 1) := mul_le_mul_of_nonneg_right (hlb.trans hsum_le1) (by positivity)
      _ = (2 : ℝ) ^ (i + 1) := one_mul _
  -- Large-`i` tail bound: `|∑_{SL} p_x (1_{f=g} - 1/2)| ≤ ε / 2`.
  have hSL_err : ∀ f : F2Poly n d,
      |∑ x ∈ SL, p x * ((if MvPolynomial.eval x f.1 =
        g x then (1 : ℝ) else 0) - 1 / 2)| ≤ ε / 2 := by
    intro f
    have h1 : |∑ x ∈ SL, p x * ((if MvPolynomial.eval x f.1 = g x then (1 : ℝ) else 0) - 1 / 2)| ≤
        ∑ x ∈ SL, |p x * ((if MvPolynomial.eval x f.1 = g x then (1 : ℝ) else 0) - 1 / 2)| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ x ∈ SL, |p x * ((if MvPolynomial.eval x f.1 = g x then (1 : ℝ) else 0) - 1 / 2)| ≤
        (1 / 2 : ℝ) * ∑ x ∈ SL, p x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [abs_mul, abs_of_nonneg (hp_nn x)]
      have hhalf : |(if MvPolynomial.eval x f.1 = g x then (1 : ℝ) else 0) - 1 / 2| = 1 / 2 := by
        split_ifs <;> norm_num
      rw [hhalf, mul_comm]
    have h3 : ∑ x ∈ SL, p x ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
      have hSL_card : (SL.card : ℝ) ≤ (2 : ℝ) ^ n := by
        have : SL.card ≤ 2 ^ n := by
          have := Finset.card_le_univ SL; simpa [Fintype.card_pi_const, ZMod.card] using this
        exact_mod_cast this
      calc ∑ x ∈ SL, p x
          ≤ ∑ _x ∈ SL, (2 : ℝ) ^ (-((2 * n + 1 : ℕ) : ℤ)) :=
            Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
        _ = (SL.card : ℝ) * (2 : ℝ) ^ (-((2 * n + 1 : ℕ) : ℤ)) := by simp
        _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (-((2 * n + 1 : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_right hSL_card (by positivity)
        _ = (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
            rw [← zpow_natCast (2 : ℝ) n, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1; omega
        _ ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    linarith
  -- For small `S_i`, error is deterministically `≤ 8 * ε'`.
  have hsmall_err : ∀ i ∈ Finset.Icc k (2 * n), ((Si i).card : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ + 1) / ε' →
      ∀ f : F2Poly n d,
        |∑ x ∈ Si i, p x * ((if MvPolynomial.eval x f.1 = g x then (1 : ℝ) else 0) - 1 / 2)| ≤
          8 * ε' := by
    intro i hi hsmall f
    have hik : k ≤ i := (Finset.mem_Icc.mp hi).1
    have h1 : |∑ x ∈ Si i, p x * ((if MvPolynomial.eval x f.1 = g x then (1 : ℝ) else 0) - 1 / 2)| ≤
        (1 / 2 : ℝ) * ∑ x ∈ Si i, p x := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [abs_mul, abs_of_nonneg (hp_nn x)]
      have hhalf : |(if MvPolynomial.eval x f.1 = g x then (1 : ℝ) else 0) - 1 / 2| = 1 / 2 := by
        split_ifs <;> norm_num
      rw [hhalf, mul_comm]
    have h2 : ∑ x ∈ Si i, p x ≤ 2 * ε' := by
      have hpow_le : (2 : ℝ) ^ (-(i : ℤ)) ≤ (2 : ℝ) ^ (-(k : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      calc ∑ x ∈ Si i, p x
          ≤ ∑ _x ∈ Si i, (2 : ℝ) ^ (-(i : ℤ)) :=
            Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2.2
        _ = ((Si i).card : ℝ) * (2 : ℝ) ^ (-(i : ℤ)) := by simp
        _ ≤ ((2 : ℝ) ^ (2 * ℓ + 1) / ε') * (2 : ℝ) ^ (-(k : ℤ)) :=
            mul_le_mul hsmall hpow_le (by positivity) (by positivity)
        _ = (2 * (2 : ℝ) ^ (2 * ℓ)) / ε' * ((2 : ℝ) ^ k)⁻¹ := by
            rw [pow_succ', zpow_neg, zpow_natCast]
        _ ≤ (2 * ((2 : ℝ) ^ k * ε' ^ 2)) / ε' * ((2 : ℝ) ^ k)⁻¹ := by
            gcongr
        _ = 2 * ε' := by
            field_simp [hε'_pos.ne', (show (0 : ℝ) < (2 : ℝ) ^ k by positivity).ne']
    linarith
  -- Large `S_i` indices: `I`.
  let I : Finset ℕ := (Finset.Icc k (2 * n)).filter fun i =>
    (2 : ℝ) ^ (2 * ℓ + 1) / ε' < ((Si i).card : ℝ)
  let μF := Cslib.Probability.PMF.uniformOfFintype (F2Poly n d)
  let BadI (i : ℕ) : Set (F2Poly n d) :=
    {f | 8 * ε' < |∑ x ∈ Si i, p x * ((if MvPolynomial.eval x f.1 =
      g x then (1 : ℝ) else 0) - 1 / 2)|}
  -- For each `i ∈ I`, `Pr_f[f ∈ BadI i] ≤ 2^{n+1} * exp(-2 * ε'^2 * B)`.
  have hbadI_prob : ∀ i ∈ I,
      (μF.toOuterMeasure (BadI i)).toReal ≤
        (2 : ℝ) ^ (n + 1) * Real.exp (-2 * ε' ^ 2 * (B : ℝ)) := by
    intro i hiI
    have hi_icc : i ∈ Finset.Icc k (2 * n) := (Finset.mem_filter.mp hiI).1
    have hSi_big : (2 : ℝ) ^ (2 * ℓ + 1) / ε' < ((Si i).card : ℝ) := (Finset.mem_filter.mp hiI).2
    obtain ⟨T, hT_good, hT_cov⟩ :=
      exists_almostUniform_fullHilbert_cover (d := d) (ℓ :=
        ℓ) (Si i) hε'_pos hε'_le hSi_big hfail_lt
    -- For each `j : Fin (Si i).card`, Hoeffding on `T j`.
    let BadJ (j : Fin (Si i).card) : Set (F2Poly n d) :=
      {f | ε' * (B : ℝ) / (2 : ℝ) ^ i ≤
        |∑ x ∈ T j, p x * ((if MvPolynomial.eval x f.1 = g x then (1 : ℝ) else 0) - 1 / 2)|}
    have hBadJ_prob : ∀ j : Fin (Si i).card,
        (μF.toOuterMeasure (BadJ j)).toReal ≤ 2 * Real.exp (-2 * (B : ℝ) * ε' ^ 2) := by
      intro j
      obtain ⟨hTj_sub, hTj_card, hTj_full⟩ := hT_good j
      have hunif_res := uniform_eval_restrict_of_hilbertFunc_eq_card (d := d) (T j)
        (hTj_card ▸ hTj_full)
      let res : F2Poly n d → ((T j) → ZMod 2) := fun f x => MvPolynomial.eval x.1 f.1
      let score : (T j) → ZMod 2 → ℝ := fun x b =>
        if b = g x.1 then (2 : ℝ) ^ i * p x.1 else 0
      have hscore_range : ∀ (x : T j) (b : ZMod 2),
          b ∈ (Cslib.Probability.PMF.uniformOfFintype (ZMod 2)).support →
            score x b ∈ Set.Icc (0 : ℝ) 1 := by
        intro x b _
        dsimp [score]
        split_ifs
        · refine ⟨by positivity, ?_⟩
          have hx_le : p x.1 ≤ (2 : ℝ) ^ (-(i : ℤ)) :=
            (Finset.mem_filter.mp (hTj_sub x.2)).2.2
          calc (2 : ℝ) ^ i * p x.1
              ≤ (2 : ℝ) ^ i * (2 : ℝ) ^ (-(i : ℤ)) :=
                mul_le_mul_of_nonneg_left hx_le (by positivity)
            _ = 1 := by rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
        · exact ⟨le_rfl, zero_le_one⟩
      have hhoeff := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul
        (fun _ : T j => Cslib.Probability.PMF.uniformOfFintype (ZMod 2))
        score hscore_range (γ := ε') hε'_pos.le
      rw [Cslib.Probability.PMF.pi_uniformOfFintype, ← hunif_res] at hhoeff
      have hcard_Tj : Fintype.card (T j) = B := by rw [Fintype.card_coe, hTj_card]
      rw [hcard_Tj] at hhoeff
      -- Match event `BadJ j` with the pullback of the Hoeffding event under `res`.
      let Hset : Set ((T j) → ZMod 2) :=
        {w | (B : ℝ) * ε' ≤
          |∑ x : T j, score x (w x) -
            ∑ x : T j, ∑ b : ZMod 2,
              (Cslib.Probability.PMF.uniformOfFintype (ZMod 2) b).toReal * score x b|}
      have hmean_x : ∀ x : T j,
          ∑ b : ZMod 2,
            (Cslib.Probability.PMF.uniformOfFintype (ZMod 2) b).toReal * score x b =
          (1 / 2 : ℝ) * ((2 : ℝ) ^ i * p x.1) := by
        intro x
        have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
        have h01 : (0 : ZMod 2) ≠ 1 := by decide
        have hu : ∀ b : ZMod 2,
            (Cslib.Probability.PMF.uniformOfFintype (ZMod 2) b).toReal = 1 / 2 := by
          intro b; rw [Cslib.Probability.PMF.uniformOfFintype_apply]; simp [ZMod.card]
        rw [huniv2, Finset.sum_pair h01, hu 0, hu 1]
        dsimp [score]
        have hg : g x.1 = 0 ∨ g x.1 = 1 := by
          generalize g x.1 = z
          fin_cases z
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hg with h0 | h1
        · simp [h0, h01.symm]
        · simp [h1, h01]
      have hpre : BadJ j ⊆ res ⁻¹' Hset := by
        intro f hf
        simp only [Set.mem_preimage, Hset, Set.mem_ofPred_eq]
        simp_rw [hmean_x]
        have hdiff : ∑ x : T j, score x (res f x) - ∑ x : T j, (1 / 2 : ℝ) * ((2 : ℝ) ^ i * p x.1) =
            (2 : ℝ) ^ i *
              ∑ x ∈ T j, p x * ((if MvPolynomial.eval x f.1 =
                g x then (1 : ℝ) else 0) - 1 / 2) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_attach (T j), Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp [score, res]
          split_ifs <;> ring
        rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ i)]
        have hf' : ε' * (B : ℝ) / (2 : ℝ) ^ i ≤
            |∑ x ∈ T j, p x * ((if MvPolynomial.eval x f.1 = g x then (1 : ℝ) else 0) - 1 / 2)| :=
              hf
        have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ i)).mp hf'
        linarith
      have hpull : (μF.toOuterMeasure (BadJ j)).toReal ≤
        ((μF.map res).toOuterMeasure Hset).toReal := by
        have h1 := μF.toOuterMeasure.mono hpre
        have h2 : μF.toOuterMeasure (res ⁻¹' Hset) = (μF.map res).toOuterMeasure Hset := by
          rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, tsum_fintype, tsum_fintype]
          simp only [Set.indicator_apply, Set.mem_preimage, PMF.map_apply, tsum_fintype]
          trans (∑ f : F2Poly n d, ∑ y : (T j) → ZMod 2,
              if y ∈ Hset ∧ y = res f then μF f else 0)
          · refine Finset.sum_congr rfl fun f _ => ?_
            rw [Finset.sum_eq_single (res f)]
            · by_cases h : res f ∈ Hset <;> simp [h]
            · intro y _ hy; simp [hy]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hy : y ∈ Hset
            · simp only [hy, true_and, ↓reduceIte]
              refine Finset.sum_congr rfl fun f _ => ?_
              by_cases hEq : y = res f <;> simp [hEq]
            · simp [hy]
        exact ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top (μF.map res) _) (h2 ▸ h1)
      exact hpull.trans hhoeff
    -- Show `BadI i ⊆ ⋃ j, BadJ j` using the almost-uniform covering!
    have hBadI_sub : BadI i ⊆ ⋃ j : Fin (Si i).card, BadJ j := by
      intro f hf
      by_contra hnot
      simp only [Set.mem_iUnion, not_exists] at hnot
      have hgoodJ : ∀ j : Fin (Si i).card,
          |∑ x ∈ T j, p x * ((if MvPolynomial.eval x f.1 = g x then (1 : ℝ) else 0) - 1 / 2)| <
            ε' * (B : ℝ) / (2 : ℝ) ^ i := fun j => lt_of_not_ge (hnot j)
      let nx (x : Fin n → ZMod 2) : ℝ :=
        ((Finset.univ.filter fun j : Fin (Si i).card => x ∈ T j).card : ℝ)
      let e (x : Fin n → ZMod 2) : ℝ :=
        p x * ((if MvPolynomial.eval x f.1 = g x then (1 : ℝ) else 0) - 1 / 2)
      have hdouble : ∑ j : Fin (Si i).card, ∑ x ∈ T j, e x = ∑ x ∈ Si i, nx x * e x := by
        have h1 : ∀ j : Fin (Si i).card, ∑ x ∈ T j, e x =
            ∑ x ∈ Si i, if x ∈ T j then e x else 0 := by
          intro j
          rw [← Finset.sum_subset (hT_good j).1]
          · refine Finset.sum_congr rfl fun x hx => by simp [hx]
          · intro x _ hx; simp [hx]
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hB_pos : (0 : ℝ) < B := by
        have h1 : 1 ≤ B := by
          rw [show B = chooseLe ℓ d from rfl, chooseLe_eq_sum]
          have h0 : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ d)
          calc 1 = Nat.choose ℓ 0 := (Nat.choose_zero_right ℓ).symm
            _ ≤ ∑ j ∈ Finset.range (d + 1), Nat.choose ℓ j :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
        exact Nat.cast_pos.mpr h1
      have hmain_id : (B : ℝ) * ∑ x ∈ Si i, e x =
          (∑ j : Fin (Si i).card, ∑ x ∈ T j, e x) + ∑ x ∈ Si i, ((B : ℝ) - nx x) * e x := by
        rw [hdouble, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      have hterm1 : |∑ j : Fin (Si i).card, ∑ x ∈ T j, e x| ≤ 2 * ε' * (B : ℝ) := by
        calc |∑ j : Fin (Si i).card, ∑ x ∈ T j, e x|
            ≤ ∑ j : Fin (Si i).card, |∑ x ∈ T j, e x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin (Si i).card, ε' * (B : ℝ) / (2 : ℝ) ^ i :=
              Finset.sum_le_sum fun j _ => le_of_lt (hgoodJ j)
          _ = ((Si i).card : ℝ) * (ε' * (B : ℝ) / (2 : ℝ) ^ i) := by simp
          _ ≤ (2 : ℝ) ^ (i + 1) * (ε' * (B : ℝ) / (2 : ℝ) ^ i) :=
              mul_le_mul_of_nonneg_right (hSi_card_le i) (by positivity)
          _ = 2 * ε' * (B : ℝ) := by
              rw [pow_succ']
              field_simp [(show (0 : ℝ) < (2 : ℝ) ^ i by positivity).ne']
      have hterm2 : |∑ x ∈ Si i, ((B : ℝ) - nx x) * e x| ≤ ε' * (B : ℝ) := by
        have hsum_le1 : ∑ x ∈ Si i, p x ≤ 1 := by
          have htot : ∑ x : Fin n → ZMod 2, p x = 1 := by
            rw [← ENNReal.toReal_one, ← X.tsum_coe, tsum_fintype,
              ENNReal.toReal_sum fun x _ => X.apply_ne_top x]
          rw [← htot]; exact Finset.sum_le_univ_sum_of_nonneg hp_nn
        calc |∑ x ∈ Si i, ((B : ℝ) - nx x) * e x|
            ≤ ∑ x ∈ Si i, |((B : ℝ) - nx x) * e x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x ∈ Si i, (2 * ε' * (B : ℝ)) * ((1 / 2 : ℝ) * p x) := by
              refine Finset.sum_le_sum fun x hx => ?_
              rw [abs_mul]
              have hnx := hT_cov x hx
              have habs_nx : |(B : ℝ) - nx x| ≤ 2 * ε' * (B : ℝ) := by
                rw [abs_le]; constructor <;> linarith
              have habs_e : |e x| = (1 / 2 : ℝ) * p x := by
                dsimp [e]; rw [abs_mul, abs_of_nonneg (hp_nn x)]
                have hhalf : |(if MvPolynomial.eval x f.1 = g x then (1 : ℝ) else 0) - 1 / 2| =
                    1 / 2 := by split_ifs <;> norm_num
                rw [hhalf, mul_comm]
              rw [habs_e]
              exact mul_le_mul_of_nonneg_right habs_nx (by positivity)
          _ = ∑ x ∈ Si i, (ε' * (B : ℝ)) * p x := Finset.sum_congr rfl fun _ _ => by ring
          _ = ε' * (B : ℝ) * ∑ x ∈ Si i, p x := (Finset.mul_sum _ _ _).symm
          _ ≤ ε' * (B : ℝ) * 1 := mul_le_mul_of_nonneg_left hsum_le1 (by positivity)
          _ = ε' * (B : ℝ) := mul_one _
      have habs_mul : (B : ℝ) * |∑ x ∈ Si i, e x| ≤ 3 * ε' * (B : ℝ) := by
        rw [← abs_of_pos hB_pos, ← abs_mul, abs_of_pos hB_pos, hmain_id]
        exact (abs_add_le _ _).trans (by linarith)
      have habs_le : |∑ x ∈ Si i, e x| ≤ 3 * ε' := by
        exact le_of_mul_le_mul_right (by linarith) hB_pos
      have hf' : 8 * ε' < |∑ x ∈ Si i, e x| := hf
      linarith
    -- Union bound over `j : Fin (Si i).card`.
    have hsub_sum : μF.toOuterMeasure (BadI i) ≤
        ∑ j : Fin (Si i).card, μF.toOuterMeasure (BadJ j) :=
      (μF.toOuterMeasure.mono hBadI_sub).trans (by
        simpa using pmf_toOuterMeasure_biUnion_finset_le μF Finset.univ BadJ)
    have htr : (μF.toOuterMeasure (BadI i)).toReal ≤
        ∑ j : Fin (Si i).card, (μF.toOuterMeasure (BadJ j)).toReal := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun _ _ => pmf_toOuterMeasure_ne_top μF _) hsub_sum
      rwa [ENNReal.toReal_sum fun _ _ => pmf_toOuterMeasure_ne_top μF _] at h1
    have hSi_le_2n : ((Si i).card : ℝ) ≤ (2 : ℝ) ^ n := by
      have : (Si i).card ≤ 2 ^ n := by
        have := Finset.card_le_univ (Si i); simpa [Fintype.card_pi_const, ZMod.card] using this
      exact_mod_cast this
    calc (μF.toOuterMeasure (BadI i)).toReal
        ≤ ∑ _j : Fin (Si i).card, 2 * Real.exp (-2 * (B : ℝ) * ε' ^ 2) :=
          htr.trans (Finset.sum_le_sum fun j _ => hBadJ_prob j)
      _ = ((Si i).card : ℝ) * (2 * Real.exp (-2 * (B : ℝ) * ε' ^ 2)) := by simp
      _ ≤ (2 : ℝ) ^ n * (2 * Real.exp (-2 * (B : ℝ) * ε' ^ 2)) :=
          mul_le_mul_of_nonneg_right hSi_le_2n (by positivity)
      _ = (2 : ℝ) ^ (n + 1) * Real.exp (-2 * ε' ^ 2 * (B : ℝ)) := by
          rw [pow_succ]; ring_nf
  -- Combine over all `i ∈ I` and conclude.
  let GoodF : Set (F2Poly n d) :=
    {f | |(X.toOuterMeasure {x | MvPolynomial.eval x f.1 = g x}).toReal - 1 / 2| ≤ ε}
  have hcompl_sub : GoodFᶜ ⊆ ⋃ i ∈ I, BadI i := by
    intro f hf
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    apply hf
    change |(X.toOuterMeasure {x | MvPolynomial.eval x f.1 = g x}).toReal - 1 / 2| ≤ ε
    have hdiff_eq : (X.toOuterMeasure {x | MvPolynomial.eval x f.1 = g x}).toReal - 1 / 2 =
        ∑ x : Fin n → ZMod 2,
          p x * ((if MvPolynomial.eval x f.1 = g x then (1 : ℝ) else 0) - 1 / 2) := by
      have htot : ∑ x : Fin n → ZMod 2, p x = 1 := by
        rw [← ENNReal.toReal_one, ← X.tsum_coe, tsum_fintype,
          ENNReal.toReal_sum fun x _ => X.apply_ne_top x]
      have hprob_sum : (X.toOuterMeasure {x | MvPolynomial.eval x f.1 = g x}).toReal =
          ∑ x : Fin n → ZMod 2, p x * (if MvPolynomial.eval x f.1 = g x then 1 else 0) := by
        rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ => by
          rw [Set.indicator_apply]; split_ifs
          · exact PMF.apply_ne_top _ _
          · simp]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : MvPolynomial.eval x f.1 = g x <;> simp [p, h]
      rw [hprob_sum]
      calc ∑ x, p x * (if MvPolynomial.eval x f.1 = g x then 1 else 0) - 1 / 2
          = ∑ x, p x * (if MvPolynomial.eval x f.1 = g x then 1 else 0) -
              (1 / 2 : ℝ) * ∑ x, p x := by rw [htot, mul_one]
        _ = ∑ x, p x * ((if MvPolynomial.eval x f.1 = g x then (1 : ℝ) else 0) - 1 / 2) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
    rw [hdiff_eq]
    let e (x : Fin n → ZMod 2) : ℝ :=
      p x * ((if MvPolynomial.eval x f.1 = g x then (1 : ℝ) else 0) - 1 / 2)
    have hsum_split : ∑ x : Fin n → ZMod 2, e x =
        (∑ x ∈ SL, e x) + ∑ i ∈ Finset.Icc k (2 * n), ∑ x ∈ Si i, e x := by
      conv_lhs => rw [huniv_eq]
      rw [Finset.sum_union hSL_disj, Finset.sum_biUnion hpart_disj]
    have hIcc_card : ((Finset.Icc k (2 * n)).card : ℝ) ≤ 2 * (n : ℝ) := by
      have : (Finset.Icc k (2 * n)).card ≤ 2 * n := by
        rw [Nat.card_Icc]; omega
      exact_mod_cast this
    have heach_le : ∀ i ∈ Finset.Icc k (2 * n), |∑ x ∈ Si i, e x| ≤ 8 * ε' := by
      intro i hi
      by_cases hbig : (2 : ℝ) ^ (2 * ℓ + 1) / ε' < ((Si i).card : ℝ)
      · exact le_of_not_gt (hnot i (Finset.mem_filter.mpr ⟨hi, hbig⟩))
      · exact hsmall_err i hi (le_of_not_gt hbig) f
    calc |∑ x : Fin n → ZMod 2, e x|
        = |(∑ x ∈ SL, e x) + ∑ i ∈ Finset.Icc k (2 * n), ∑ x ∈ Si i, e x| := by rw [hsum_split]
      _ ≤ |∑ x ∈ SL, e x| + |∑ i ∈ Finset.Icc k (2 * n), ∑ x ∈ Si i, e x| := abs_add_le _ _
      _ ≤ ε / 2 + ∑ i ∈ Finset.Icc k (2 * n), |∑ x ∈ Si i, e x| :=
          add_le_add (hSL_err f) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ε / 2 + ∑ _i ∈ Finset.Icc k (2 * n), 8 * ε' :=
          add_le_add le_rfl (Finset.sum_le_sum heach_le)
      _ = ε / 2 + ((Finset.Icc k (2 * n)).card : ℝ) * (8 * ε') := by simp
      _ ≤ ε / 2 + (2 * (n : ℝ)) * (8 * ε') := by gcongr
      _ = ε := by dsimp only [ε']; field_simp [hn_pos.ne']; ring
  -- Union bound over `i ∈ I` (`|I| ≤ 2n`) and compare to `exp(3n - ε² B / (C n²))`.
  have hcompl_le : (μF.toOuterMeasure GoodFᶜ).toReal ≤
      Real.exp (3 * n - ε ^ 2 * (B : ℝ) / (C * (n : ℝ) ^ 2)) := by
    have hsub_sum : μF.toOuterMeasure GoodFᶜ ≤ ∑ i ∈ I, μF.toOuterMeasure (BadI i) :=
      (μF.toOuterMeasure.mono hcompl_sub).trans (pmf_toOuterMeasure_biUnion_finset_le μF I BadI)
    have htr : (μF.toOuterMeasure GoodFᶜ).toReal ≤
      ∑ i ∈ I, (μF.toOuterMeasure (BadI i)).toReal := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun _ _ => pmf_toOuterMeasure_ne_top μF _) hsub_sum
      rwa [ENNReal.toReal_sum fun _ _ => pmf_toOuterMeasure_ne_top μF _] at h1
    have hI_card : (I.card : ℝ) ≤ 2 * (n : ℝ) := by
      have : I.card ≤ 2 * n := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast this
    have hcoef_le : (2 * (n : ℝ)) * (2 : ℝ) ^ (n + 1) ≤ Real.exp (3 * n) := by
      have h16 : (16 : ℝ) ≤ Real.exp 3 := by
        have h1 : (2.7 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
        have h2 : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
        rw [← Real.exp_nat_mul] at h2
        norm_num at h2
        linarith
      have hnat : 2 * n * 2 ^ (n + 1) ≤ 16 ^ n := by
        have hn2n : n ≤ 2 ^ n := le_of_lt Nat.lt_two_pow_self
        have h4 : 4 ≤ 4 ^ n := by
          calc 4 = 4 ^ 1 := by norm_num
            _ ≤ 4 ^ n := Nat.pow_le_pow_right (by decide) hn
        have h16eq : 16 ^ n = 4 ^ n * (2 ^ n * 2 ^ n) := by
          rw [← mul_pow, ← mul_pow]; norm_num
        rw [h16eq, pow_succ]
        nlinarith [Nat.pow_pos (a := 2) (n := n) (by decide)]
      calc (2 * (n : ℝ)) * (2 : ℝ) ^ (n + 1)
          ≤ (16 : ℝ) ^ n := by exact_mod_cast hnat
        _ ≤ (Real.exp 3) ^ n := pow_le_pow_left₀ (by norm_num) h16 n
        _ = Real.exp (3 * n) := by rw [← Real.exp_nat_mul]; ring_nf
    have hexp_le : Real.exp (-2 * ε' ^ 2 * (B : ℝ)) ≤
        Real.exp (-(ε ^ 2 * (B : ℝ) / (C * (n : ℝ) ^ 2))) := by
      rw [Real.exp_le_exp]
      have hrew : ε ^ 2 * (B : ℝ) / (C * (n : ℝ) ^ 2) = ε' ^ 2 * (B : ℝ) / 7 := by
        dsimp only [ε', C]; field_simp
      rw [hrew]
      have : 0 ≤ ε' ^ 2 * (B : ℝ) := by positivity
      linarith
    calc (μF.toOuterMeasure GoodFᶜ).toReal
        ≤ ∑ _i ∈ I, (2 : ℝ) ^ (n + 1) * Real.exp (-2 * ε' ^ 2 * (B : ℝ)) :=
          htr.trans (Finset.sum_le_sum hbadI_prob)
      _ = (I.card : ℝ) * ((2 : ℝ) ^ (n + 1) * Real.exp (-2 * ε' ^ 2 * (B : ℝ))) := by simp
      _ ≤ (2 * (n : ℝ)) * ((2 : ℝ) ^ (n + 1) * Real.exp (-2 * ε' ^ 2 * (B : ℝ))) :=
          mul_le_mul_of_nonneg_right hI_card (by positivity)
      _ = ((2 * (n : ℝ)) * (2 : ℝ) ^ (n + 1)) * Real.exp (-2 * ε' ^ 2 * (B : ℝ)) := by ring
      _ ≤ Real.exp (3 * n) * Real.exp (-(ε ^ 2 * (B : ℝ) / (C * (n : ℝ) ^ 2))) :=
          mul_le_mul hcoef_le hexp_le (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (3 * n - ε ^ 2 * (B : ℝ) / (C * (n : ℝ) ^ 2)) := by
          rw [← Real.exp_add, sub_eq_add_neg]
  -- Convert `1 - Pr[GoodFᶜ] = Pr[GoodF]`.
  have hadd1 : (μF.toOuterMeasure GoodF).toReal + (μF.toOuterMeasure GoodFᶜ).toReal = 1 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hcompl := Finset.card_filter_add_card_filter_not (s :=
      (Finset.univ : Finset (F2Poly n d)))
      (p := fun f : F2Poly n d => f ∈ GoodF)
    have hpos : (0 : ℝ) < Fintype.card (F2Poly n d) := Nat.cast_pos.mpr Fintype.card_pos
    have hcast : ((Finset.univ.filter fun f : F2Poly n d => f ∈ GoodF).card : ℝ) +
        ((Finset.univ.filter fun f : F2Poly n d => f ∈ GoodFᶜ).card : ℝ) =
        (Fintype.card (F2Poly n d) : ℝ) := by
      exact_mod_cast hcompl
    rw [← add_div, hcast, div_self hpos.ne']
  linarith

/-- **Theorem 7.3 (`thm:main-extractor` / `thm:intro-extractor-fixedsource`)**: for `n, k ≥ 1`,
`d : ℕ`, `ε > 0`, and any distribution `X` over `𝔽_2^n` with `H_∞(X) ≥ k`, a uniformly random
degree-`d` polynomial `f ∈ F2Poly n d` is an `ε`-extractor for `X` with probability at least
`1 - exp(3n - ε² \binom{ℓ}{\le d} / (C n²))` where `ℓ = ⌊k/2 - log₂(32n/ε)⌋` and `C = 7 · 32²`. -/
theorem prob_isBitExtractorFor_ge {n d k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε)
    (X : PMF (Fin n → ZMod 2)) (hH : (k : ℝ) ≤ Cslib.Probability.PMF.minEntropy X) :
    let ℓ : ℕ := Nat.floor ((k : ℝ) / 2 - Real.logb 2 (32 * n / ε))
    let C : ℝ := 7 * (32 : ℝ) ^ 2
    1 - Real.exp (3 * n - ε ^ 2 * (chooseLe ℓ d : ℝ) / (C * (n : ℝ) ^ 2)) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (F2Poly n d)).toOuterMeasure
        {f : F2Poly n d | IsBitExtractorFor (fun x => MvPolynomial.eval x f.1) X ε}).toReal := by
  have h := prob_lowDegree_correlation_bound (d := d) hn hk hε (fun _ => (1 : ZMod 2)) X hH
  refine h.trans_eq ?_
  congr 2
  ext f
  simp only [Set.mem_ofPred_eq, isBitExtractorFor_iff]
  have heq : ((X.map fun x => MvPolynomial.eval x f.1) 1).toReal =
      (X.toOuterMeasure {x | MvPolynomial.eval x f.1 = 1}).toReal := by
    congr 1
    rw [PMF.map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun x => ?_
    simp [Set.indicator_apply, eq_comm]
  rw [heq]

end FixedSourceExtraction

end Papers.arxiv_2405_10277
