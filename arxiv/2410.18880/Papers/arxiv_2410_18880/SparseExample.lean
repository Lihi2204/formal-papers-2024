module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Mendelson, Grigoris Paouris, Roman
   Vershynin, "Can we spot a fake?", arXiv:2410.18880 (v2), https://arxiv.org/abs/2410.18880.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18880.Defs
public import Papers.arxiv_2410_18880.DetectableUpper
public import Papers.arxiv_2410_18880.Examples
public import Papers.arxiv_2410_18880.UndetectableLower

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import PaperLib.Probability.GenericChaining.FerniqueTalagrand
import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.LogSobolev.Herbst
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Sparse Perturbations Example (`arXiv:2410.18880v2`, Section 1.5, Eq. (1.9))

This module formalizes the sparse adversarial perturbation set
`T_{n,s} = {t ∈ ℝⁿ : ‖t‖₂ ≥ 1, ‖t‖₀ ≤ s}` analyzed in Section 1.5 of Mendelson, Paouris, and
Vershynin, *Can we spot a fake?* (`arXiv:2410.18880v2`):

- High symmetry, closedness, and `inradius = 1`.
- Exact supremum representation `scaledSup T_{n,s} x = max_{|I| = s} ‖x_I‖₂` for `1 ≤ s ≤ n`.
- Matching two-sided bounds `w̄(T_{n,s}) ≍ √(s ln(e n / s))` and
  `r(T_{n,s}) ≍ √(s ln(e n / s))`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise

namespace Papers.arxiv_2410_18880

/-! ### Section 1.5: Sparse Perturbations `T_{n,s} = {t ∈ ℝⁿ : ‖t‖₂ ≥ 1, ‖t‖₀ ≤ s}` -/

section SparseBallComplement

/-- **Equation (1.9) (Section 1.5)**: the set `T_{n,s} = {t ∈ ℝⁿ : ‖t‖₂ ≥ 1, ‖t‖₀ ≤ s}` of
`s`-sparse vectors of Euclidean norm at least `1`. -/
@[expose] def sparseBallComplementSet (n s : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {t | 1 ≤ ‖t‖ ∧ (supportSet t).card ≤ s}

theorem sparseBallComplementSet_def (n s : ℕ) :
    sparseBallComplementSet n s =
      {t : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖t‖ ∧ (supportSet t).card ≤ s} :=
  rfl

theorem isOriginSymmetric_sparseBallComplementSet (n s : ℕ) :
    isOriginSymmetric (sparseBallComplementSet n s) := by
  intro t ht
  refine ⟨by simpa using ht.1, ?_⟩
  have hsupp : supportSet (-t) = supportSet t := by
    ext i; simp [mem_supportSet_iff]
  rw [hsupp]; exact ht.2

theorem isHighlySymmetric_sparseBallComplementSet (n s : ℕ) :
    IsHighlySymmetric (sparseBallComplementSet n s) := by
  intro x hx y hy hxy
  exact ⟨le_trans hx.1 hxy, by rw [hy]; exact hx.2⟩

theorem isClosed_sparseBallComplementSet (n s : ℕ) :
    IsClosed (sparseBallComplementSet n s) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u l hu hl
  refine ⟨(isClosed_le continuous_const continuous_norm).isSeqClosed (fun k ↦ (hu k).1) hl, ?_⟩
  by_contra hcard
  push Not at hcard
  obtain ⟨F, hF_sub, hF_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hcard)
  have hev : ∀ᶠ k in Filter.atTop, ∀ i ∈ F, (u k).ofLp i ≠ 0 := by
    refine (Filter.eventually_all_finset F).mpr fun i hi ↦ ?_
    have hi_ne : l.ofLp i ≠ 0 := (mem_supportSet_iff l i).mp (hF_sub hi)
    have hconv : Filter.Tendsto (fun k ↦ (u k).ofLp i) Filter.atTop (nhds (l.ofLp i)) :=
      ((EuclideanSpace.proj i).continuous.tendsto l).comp hl
    exact hconv.eventually (isOpen_ne.mem_nhds hi_ne)
  obtain ⟨k, hk⟩ := hev.exists
  have hF_sub_uk : F ⊆ supportSet (u k) := fun i hi ↦ (mem_supportSet_iff (u k) i).mpr (hk i hi)
  have hle : F.card ≤ s := (Finset.card_le_card hF_sub_uk).trans (hu k).2
  omega

theorem inradius_sparseBallComplementSet {n s : ℕ} (hn : 0 < n) (hs : 1 ≤ s) :
    inradius (sparseBallComplementSet n s) = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_supp : supportSet e₀ ⊆ {⟨0, hn⟩} := by
    intro i hi
    rw [mem_supportSet_iff] at hi
    by_contra hne
    simp only [Finset.mem_singleton] at hne
    simp [e₀, EuclideanSpace.single, Ne.symm hne] at hi
  have he₀_mem : e₀ ∈ sparseBallComplementSet n s := by
    refine ⟨by simp [he₀_norm], ?_⟩
    exact (Finset.card_le_card he₀_supp).trans (by simpa using hs)
  refine le_antisymm ?_ ?_
  · calc inradius (sparseBallComplementSet n s) ≤ ‖e₀‖ := inradius_le he₀_mem
      _ = 1 := he₀_norm
  · refine le_csInf ⟨‖e₀‖, ⟨e₀, he₀_mem, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ht.1

/-- **Section 1.5**: monotonicity bound `w̄(T_{n,s}) ≤ w̄(Tₙ) ≤ √n`. -/
theorem scaledGaussianWidth_sparseBallComplementSet_le_sqrt {n s : ℕ} (hn : 0 < n) (hs : 1 ≤ s) :
    scaledGaussianWidth n (sparseBallComplementSet n s) ≤ Real.sqrt n := by
  have hsub : sparseBallComplementSet n s ⊆ ballComplementSet n := fun _ ht ↦ ht.1
  have hne : (sparseBallComplementSet n s).Nonempty :=
    nonempty_of_inradius_pos (by rw [inradius_sparseBallComplementSet hn hs]; exact zero_lt_one)
  have hρ_full : 0 < inradius (ballComplementSet n) := by
    rw [inradius_ballComplementSet hn]; exact zero_lt_one
  have hpw : ∀ x : EuclideanSpace ℝ (Fin n),
      scaledSup (sparseBallComplementSet n s) x ≤ scaledSup (ballComplementSet n) x := by
    intro x
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have hbdd : BddAbove ((fun t : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x t / ‖t‖ ^ 2) ''
        ballComplementSet n) := by
      refine ⟨‖x‖ / inradius (ballComplementSet n), ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      have hu_pos : 0 < ‖u‖ := norm_pos_of_inradius_pos hρ_full hu
      calc inner ℝ x u / ‖u‖ ^ 2
          ≤ (‖x‖ * ‖u‖) / ‖u‖ ^ 2 :=
            div_le_div_of_nonneg_right (real_inner_le_norm x u) (sq_nonneg _)
        _ = ‖x‖ / ‖u‖ := by field_simp [hu_pos.ne']
        _ ≤ ‖x‖ / inradius (ballComplementSet n) :=
            div_le_div_of_nonneg_left (norm_nonneg _) hρ_full (inradius_le hu)
    exact le_csSup hbdd ⟨t, hsub ht, rfl⟩
  have hρ_sp : 0 < inradius (sparseBallComplementSet n s) := by
    rw [inradius_sparseBallComplementSet hn hs]; exact zero_lt_one
  have hint1 : Integrable (scaledSup (sparseBallComplementSet n s))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (logSobolevInequality_stdGaussian (E := EuclideanSpace ℝ (Fin n))).integrable_of_lipschitzWith
      (C := 1) (lipschitzWith_scaledSup hρ_sp)
  have hint2 : Integrable (scaledSup (ballComplementSet n))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (logSobolevInequality_stdGaussian (E := EuclideanSpace ℝ (Fin n))).integrable_of_lipschitzWith
      (C := 1) (lipschitzWith_scaledSup hρ_full)
  calc scaledGaussianWidth n (sparseBallComplementSet n s)
      = ∫ x, scaledSup (sparseBallComplementSet n s) x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
        rfl
    _ ≤ ∫ x, scaledSup (ballComplementSet n) x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
        integral_mono hint1 hint2 hpw
    _ = scaledGaussianWidth n (ballComplementSet n) := rfl
    _ ≤ Real.sqrt n := scaledGaussianWidth_ballComplementSet_le_sqrt hn

private lemma stdGaussian_coord_map_sparse {n : ℕ} (i : Fin n) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun x ↦ x.ofLp i) = gaussianReal 0 1 := by
  rw [← map_pi_eq_stdGaussian (ι := Fin n), Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) ∘
      (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))) = fun y ↦ y i := rfl
  rw [hcomp]
  exact (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).map_eq

private lemma integrable_coord_sq_stdGaussian_sparse {n : ℕ} (i : Fin n) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x.ofLp i) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) := by fun_prop
  have hsq : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) := by
    simpa [pow_two] using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  rw [← stdGaussian_coord_map_sparse i] at hsq
  exact hsq.comp_aemeasurable hmeas.aemeasurable

private lemma stdGaussian_subcoord_map {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map
      (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (fun k : Fin m ↦ x.ofLp (f k))) =
      stdGaussian (EuclideanSpace ℝ (Fin m)) := by
  have hindep : iIndepFun (fun i : Fin n ↦ fun z : Fin n → ℝ ↦ z i)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hindep_f : iIndepFun (fun k : Fin m ↦ fun z : Fin n → ℝ ↦ z (f k))
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
    hindep.precomp hf
  have hmap_pi : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
      (fun z : Fin n → ℝ ↦ fun k : Fin m ↦ z (f k)) =
      Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1) := by
    rw [hindep_f.map_fun_eq_pi_map fun _ ↦ (measurable_pi_apply _).aemeasurable]
    congr 1; ext k s
    exact congrFun (congrArg DFunLike.coe
      (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) (f k)).map_eq) s
  rw [← map_pi_eq_stdGaussian (ι := Fin n), Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun x : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (fun k : Fin m ↦ x.ofLp (f k))) ∘
      (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))) =
      (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ∘
        (fun z : Fin n → ℝ ↦ fun k : Fin m ↦ z (f k)) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hmap_pi, map_pi_eq_stdGaussian]

private lemma integral_exp_quarter_sq_gaussianReal :
    ∫ t : ℝ, Real.exp ((1 / 4) * t ^ 2) ∂gaussianReal 0 1 = Real.sqrt 2 := by
  rw [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
  have hpw : ∀ t : ℝ, gaussianPDFReal 0 1 t • Real.exp ((1 / 4) * t ^ 2) =
      Real.sqrt 2 * gaussianPDFReal 0 2 t := by
    intro t
    simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, NNReal.coe_ofNat, sub_zero,
      mul_one]
    have hsqrt_prod : Real.sqrt (2 * Real.pi * 2) = Real.sqrt 2 * Real.sqrt (2 * Real.pi) := by
      rw [show 2 * Real.pi * 2 = 2 * (2 * Real.pi) by ring, Real.sqrt_mul (by norm_num)]
    rw [hsqrt_prod, mul_inv, mul_assoc, mul_assoc]
    have hcancel : Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-t ^ 2 / (2 * 2)))) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / (2 * 2)) := by
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', one_mul]
    rw [hcancel]
    congr 1
    rw [← Real.exp_add]
    congr 2; ring
  simp_rw [hpw]
  rw [integral_const_mul]
  have h1 : ∫ t : ℝ, gaussianPDFReal 0 2 t = 1 := by
    have h := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 2) (by norm_num)
      (f := fun _ : ℝ ↦ (1 : ℝ))
    simpa [smul_eq_mul, probReal_univ] using h.symm
  rw [h1, mul_one]

private lemma nat_choose_le_exp_pow {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    (Nat.choose n s : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hterm_le : (Nat.choose n s : ℝ) * ((s : ℝ) / (n : ℝ)) ^ s ≤
      (1 + (s : ℝ) / (n : ℝ)) ^ n := by
    rw [add_comm 1, add_pow]
    have hmem : s ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum (f := fun k ↦ ((s : ℝ) / (n : ℝ)) ^ k * (1 : ℝ) ^ (n - k) *
      (Nat.choose n k : ℝ)) (fun k _ ↦ by positivity) hmem
    calc (Nat.choose n s : ℝ) * ((s : ℝ) / (n : ℝ)) ^ s
        = ((s : ℝ) / (n : ℝ)) ^ s * (1 : ℝ) ^ (n - s) * (Nat.choose n s : ℝ) := by ring
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            ((s : ℝ) / (n : ℝ)) ^ k * (1 : ℝ) ^ (n - k) * (Nat.choose n k : ℝ) := hsingle
  have hexp_le : (1 + (s : ℝ) / (n : ℝ)) ^ n ≤ (Real.exp 1) ^ s := by
    calc (1 + (s : ℝ) / (n : ℝ)) ^ n
        ≤ (Real.exp ((s : ℝ) / (n : ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((s : ℝ) / (n : ℝ))]) n
      _ = Real.exp (((s : ℝ) / (n : ℝ)) * (n : ℝ)) := by
            rw [mul_comm ((s : ℝ) / (n : ℝ)), Real.exp_nat_mul]
      _ = Real.exp (s : ℝ) := by rw [div_mul_cancel₀ _ hn_pos.ne']
      _ = (Real.exp 1) ^ s := by rw [← Real.exp_nat_mul, mul_one]
  have hcomb : (Nat.choose n s : ℝ) * ((s : ℝ) / (n : ℝ)) ^ s ≤ (Real.exp 1) ^ s :=
    hterm_le.trans hexp_le
  have hdiv : (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s =
      (Real.exp 1) ^ s / ((s : ℝ) / (n : ℝ)) ^ s := by
    rw [← div_pow]; congr 1; field_simp [hs_pos.ne', hn_pos.ne']
  rw [hdiv, le_div_iff₀ (by positivity)]
  exact hcomb

/-- Exact supremum formula for `T_{n,s}` when `1 ≤ s ≤ n`:
`sup_{t ∈ T_{n,s}} ⟪x, t / ‖t‖₂²⟫ = max_{|I| = s} ‖x_I‖₂`. -/
theorem scaledSup_sparseBallComplementSet {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    scaledSup (sparseBallComplementSet n s) x =
      ((Finset.univ : Finset (Fin n)).powersetCard s).sup'
        (Finset.powersetCard_nonempty.mpr (by simpa using hsn))
        (fun I ↦ restrictNorm I x) := by
  let S := (Finset.univ : Finset (Fin n)).powersetCard s
  have hS_ne : S.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hsn)
  have hρ : 0 < inradius (sparseBallComplementSet n s) := by
    rw [inradius_sparseBallComplementSet (by omega : 0 < n) hs]; exact zero_lt_one
  have hT_ne : (sparseBallComplementSet n s).Nonempty := nonempty_of_inradius_pos hρ
  have hbdd : BddAbove ((fun t : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x t / ‖t‖ ^ 2) ''
      sparseBallComplementSet n s) := by
    refine ⟨‖x‖, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht1 : 1 ≤ ‖t‖ := ht.1
    have ht_pos : 0 < ‖t‖ := lt_of_lt_of_le zero_lt_one ht1
    calc inner ℝ x t / ‖t‖ ^ 2
        ≤ (‖x‖ * ‖t‖) / ‖t‖ ^ 2 :=
          div_le_div_of_nonneg_right (real_inner_le_norm x t) (sq_nonneg _)
      _ = ‖x‖ / ‖t‖ := by field_simp [ht_pos.ne']
      _ ≤ ‖x‖ := div_le_self (norm_nonneg _) ht1
  refine le_antisymm ?_ ?_
  · refine csSup_le (hT_ne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_superset_card_eq ht.2 (by simpa using hsn)
    have hI_mem : I ∈ S := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI_card⟩
    have ht_eq : restrictVec I t = t := by
      ext i
      rw [restrictVec_apply]
      by_cases hi : i ∈ I
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        by_contra hne
        exact hi (hI_sub ((mem_supportSet_iff t i).mpr fun h ↦ hne h.symm))
    have ht1 : 1 ≤ ‖t‖ := ht.1
    have ht_pos : 0 < ‖t‖ := lt_of_lt_of_le zero_lt_one ht1
    calc inner ℝ x t / ‖t‖ ^ 2
        = inner ℝ (restrictVec I x) t / ‖t‖ ^ 2 := by
            rw [inner_eq_inner_restrictVec hI_sub]
      _ = inner ℝ (restrictVec I x) (restrictVec I t) / ‖t‖ ^ 2 := by rw [ht_eq]
      _ ≤ (‖restrictVec I x‖ * ‖restrictVec I t‖) / ‖t‖ ^ 2 :=
            div_le_div_of_nonneg_right (real_inner_le_norm _ _) (sq_nonneg _)
      _ = (restrictNorm I x * ‖t‖) / ‖t‖ ^ 2 := by rw [norm_restrictVec, ht_eq]
      _ = restrictNorm I x / ‖t‖ := by field_simp [ht_pos.ne']
      _ ≤ restrictNorm I x := div_le_self (restrictNorm_nonneg I x) ht1
      _ ≤ S.sup' hS_ne (fun I ↦ restrictNorm I x) :=
            Finset.le_sup' (fun I ↦ restrictNorm I x) hI_mem
  · refine Finset.sup'_le hS_ne _ fun I hI ↦ ?_
    have hI_card : I.card = s := (Finset.mem_powersetCard.mp hI).2
    rcases (restrictNorm_nonneg I x).eq_or_lt with h0 | hpos
    · rw [← h0]
      obtain ⟨t₀, ht₀⟩ := hT_ne
      have hneg_t₀ : -t₀ ∈ sparseBallComplementSet n s :=
        isOriginSymmetric_sparseBallComplementSet n s t₀ ht₀
      have h1 : inner ℝ x t₀ / ‖t₀‖ ^ 2 ≤ scaledSup (sparseBallComplementSet n s) x :=
        le_csSup hbdd ⟨t₀, ht₀, rfl⟩
      have h2 : inner ℝ x (-t₀) / ‖-t₀‖ ^ 2 ≤ scaledSup (sparseBallComplementSet n s) x :=
        le_csSup hbdd ⟨-t₀, hneg_t₀, rfl⟩
      have hsum0 : inner ℝ x t₀ / ‖t₀‖ ^ 2 + inner ℝ x (-t₀) / ‖-t₀‖ ^ 2 = 0 := by
        simp [inner_neg_right, neg_div]
      linarith
    · let t : EuclideanSpace ℝ (Fin n) := (1 / restrictNorm I x) • restrictVec I x
      have ht_norm : ‖t‖ = 1 := by
        rw [norm_smul, norm_restrictVec, Real.norm_of_nonneg (by positivity), one_div,
          inv_mul_cancel₀ hpos.ne']
      have ht_supp : supportSet t ⊆ I := by
        intro i hi
        rw [mem_supportSet_iff] at hi
        by_contra hni
        simp [t, restrictVec_apply, hni] at hi
      have ht_mem : t ∈ sparseBallComplementSet n s :=
        ⟨by simp [ht_norm], (Finset.card_le_card ht_supp).trans (le_of_eq hI_card)⟩
      have hinner : inner ℝ x t = restrictNorm I x := by
        rw [inner_smul_right, inner_restrictVec_self, one_div]
        field_simp [hpos.ne']
      calc restrictNorm I x = inner ℝ x t / ‖t‖ ^ 2 := by rw [hinner, ht_norm, one_pow, div_one]
        _ ≤ scaledSup (sparseBallComplementSet n s) x := le_csSup hbdd ⟨t, ht_mem, rfl⟩

/-- **Section 1.5 (Sparse Width Upper Bound)**: for `1 ≤ s ≤ n`,
`w̄(T_{n,s}) ≤ 3 √(s ln(e n / s))`. -/
theorem scaledGaussianWidth_sparseBallComplementSet_le {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    scaledGaussianWidth n (sparseBallComplementSet n s) ≤
      3 * Real.sqrt ((s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ))) := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let S := (Finset.univ : Finset (Fin n)).powersetCard s
  have hS_ne : S.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hsn)
  have hρ : 0 < inradius (sparseBallComplementSet n s) := by
    rw [inradius_sparseBallComplementSet (by omega : 0 < n) hs]; exact zero_lt_one
  let M : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ S.sup' hS_ne (fun I ↦ restrictNorm I x)
  have hM_nonneg : ∀ x, 0 ≤ M x := fun x ↦ by
    obtain ⟨I₀, hI₀⟩ := hS_ne
    exact (restrictNorm_nonneg I₀ x).trans
      (Finset.le_sup' (fun I ↦ restrictNorm I x) hI₀)
  have hM_eq : scaledSup (sparseBallComplementSet n s) = M := by
    ext x; exact scaledSup_sparseBallComplementSet hs hsn x
  have hM_lip : LipschitzWith 1 M := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h := (lipschitzWith_scaledSup hρ).dist_le_mul x y
    change dist (scaledSup (sparseBallComplementSet n s) x)
      (scaledSup (sparseBallComplementSet n s) y) ≤
      (1 / inradius (sparseBallComplementSet n s)) * dist x y at h
    rw [inradius_sparseBallComplementSet (by omega : 0 < n) hs, div_one, hM_eq] at h
    simpa using h
  have hint_M : Integrable M γ :=
    (logSobolevInequality_stdGaussian (E := EuclideanSpace ℝ (Fin n))).integrable_of_lipschitzWith
      (C := 1) hM_lip
  have hM_sq_le : ∀ x : EuclideanSpace ℝ (Fin n), M x ^ 2 ≤ ‖x‖ ^ 2 := fun x ↦ by
    obtain ⟨I, _, hI_eq⟩ := Finset.exists_mem_eq_sup' hS_ne (fun I ↦ restrictNorm I x)
    dsimp [M]; rw [hI_eq]
    exact pow_le_pow_left₀ (restrictNorm_nonneg I x) (restrictNorm_le_norm I x) 2
  have hsum : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) =
      fun x ↦ ∑ i : Fin n, (x.ofLp i) ^ 2 := by
    ext x; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hint_finset : ∀ F : Finset (Fin n),
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ F, (x.ofLp i) ^ 2) γ := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | insert a F ha ih =>
      simp only [Finset.sum_insert ha]
      exact (integrable_coord_sq_stdGaussian_sparse a).add ih
  have hint_norm_sq : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) γ := by
    rw [hsum]; exact hint_finset Finset.univ
  have hint_M_sq : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ M x ^ 2) γ :=
    hint_norm_sq.mono' (hM_lip.continuous.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hM_sq_le x)
  have hmgf_I : ∀ I ∈ S,
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        Real.exp ((1 / 4) * restrictNorm I x ^ 2)) γ ∧
      ∫ x : EuclideanSpace ℝ (Fin n), Real.exp ((1 / 4) * restrictNorm I x ^ 2) ∂γ =
        (Real.sqrt 2) ^ s := by
    intro I hI
    have hI_card : I.card = s := (Finset.mem_powersetCard.mp hI).2
    let eI : Fin I.card ↪ Fin n :=
      I.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
    let projI : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin I.card) :=
      fun x ↦ WithLp.toLp 2 (fun k : Fin I.card ↦ x.ofLp (eI k))
    have hproj_law : γ.map projI = stdGaussian (EuclideanSpace ℝ (Fin I.card)) :=
      stdGaussian_subcoord_map eI eI.injective
    have hsq_proj : ∀ x : EuclideanSpace ℝ (Fin n),
        restrictNorm I x ^ 2 = ∑ k : Fin I.card, ((projI x).ofLp k) ^ 2 := by
      intro x
      rw [restrictNorm_sq, ← Finset.sum_coe_sort I (fun i ↦ x.ofLp i ^ 2)]
      exact (Fintype.sum_equiv I.equivFin.symm _ _ fun _ ↦ rfl).symm
    have hprod_id : ∀ y : EuclideanSpace ℝ (Fin I.card),
        Real.exp ((1 / 4) * ∑ k : Fin I.card, (y.ofLp k) ^ 2) =
          ∏ k : Fin I.card, Real.exp ((1 / 4) * (y.ofLp k) ^ 2) := by
      intro y
      rw [Finset.mul_sum, Real.exp_sum]
    let μI : Measure (Fin I.card → ℝ) := Measure.pi fun _ : Fin I.card ↦ gaussianReal 0 1
    have hint_1d : Integrable (fun t : ℝ ↦ Real.exp ((1 / 4) * t ^ 2)) (gaussianReal 0 1) := by
      rw [gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0),
        integrable_withDensity_iff (measurable_gaussianPDF 0 1)
          (Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)]
      simp_rw [toReal_gaussianPDF, gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one]
      have hdom : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / 4)) volume := by
        have h2 := integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h2
      refine hdom.mono' (by fun_prop : Continuous fun t : ℝ ↦
        Real.exp ((1 / 4) * t ^ 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2))).aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun t ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
      have hinv_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
        have h1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
        exact inv_le_one_of_one_le₀ h1
      have hexp_eq : Real.exp ((1 / 4) * t ^ 2) * Real.exp (-t ^ 2 / 2) =
          Real.exp (-t ^ 2 / 4) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp ((1 / 4) * t ^ 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2))
          = (Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp ((1 / 4) * t ^ 2) * Real.exp (-t ^ 2 / 2)) := by ring
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 4) := by rw [hexp_eq]
        _ ≤ 1 * Real.exp (-t ^ 2 / 4) :=
            mul_le_mul_of_nonneg_right hinv_le (Real.exp_pos _).le
        _ = Real.exp (-t ^ 2 / 4) := one_mul _
    have hint_pi : Integrable
        (fun z : Fin I.card → ℝ ↦ ∏ k : Fin I.card, Real.exp ((1 / 4) * (z k) ^ 2)) μI :=
      Integrable.fintype_prod (fun _ ↦ hint_1d)
    let fY : EuclideanSpace ℝ (Fin I.card) → ℝ :=
      fun y ↦ ∏ k : Fin I.card, Real.exp ((1 / 4) * (y.ofLp k) ^ 2)
    have hfY_cont : Continuous fY := by
      unfold fY; fun_prop
    have hint_y : Integrable fY (stdGaussian (EuclideanSpace ℝ (Fin I.card))) := by
      rw [← map_pi_eq_stdGaussian (ι := Fin I.card)]
      exact (integrable_map_measure hfY_cont.aestronglyMeasurable (by fun_prop)).mpr hint_pi
    have hfun_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦
        Real.exp ((1 / 4) * restrictNorm I x ^ 2)) =
        (fun y : EuclideanSpace ℝ (Fin I.card) ↦
          Real.exp ((1 / 4) * ∑ k : Fin I.card, (y.ofLp k) ^ 2)) ∘ projI := by
      ext x; simp [hsq_proj x]
    have hfun_prod : (fun y : EuclideanSpace ℝ (Fin I.card) ↦
        Real.exp ((1 / 4) * ∑ k : Fin I.card, (y.ofLp k) ^ 2)) = fY :=
      funext hprod_id
    have hint_y_sum : Integrable
        (fun y : EuclideanSpace ℝ (Fin I.card) ↦
          Real.exp ((1 / 4) * ∑ k : Fin I.card, (y.ofLp k) ^ 2))
        (stdGaussian (EuclideanSpace ℝ (Fin I.card))) := by
      rw [hfun_prod]; exact hint_y
    have hprojI_meas : Measurable projI := by dsimp [projI]; fun_prop
    have hint_y_sum_map : AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin I.card) ↦
          Real.exp ((1 / 4) * ∑ k : Fin I.card, (y.ofLp k) ^ 2)) (γ.map projI) := by
      rw [hproj_law]; exact hint_y_sum.aestronglyMeasurable
    refine ⟨?_, ?_⟩
    · rw [hfun_eq]
      have h1 := hint_y_sum
      rw [← hproj_law] at h1
      exact h1.comp_aemeasurable hprojI_meas.aemeasurable
    · rw [hfun_eq]
      simp only [Function.comp_def]
      rw [← integral_map hprojI_meas.aemeasurable hint_y_sum_map,
        hproj_law, hfun_prod, ← map_pi_eq_stdGaussian (ι := Fin I.card),
        integral_map (by fun_prop) hfY_cont.aestronglyMeasurable]
      dsimp [fY]
      rw [integral_fintype_prod_eq_prod (fun (_ : Fin I.card) (t : ℝ) ↦ Real.exp ((1 / 4) * t ^ 2))]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hI_card]
      rw [integral_exp_quarter_sq_gaussianReal]
  have hsum_int_aux : ∀ F : Finset (Finset (Fin n)), (∀ I ∈ F, I ∈ S) →
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ I ∈ F, Real.exp ((1 / 4) * restrictNorm I x ^ 2)) γ := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; simp
    | insert I F hIF ih =>
      intro hsub
      simp only [Finset.sum_insert hIF]
      exact (hmgf_I I (hsub I (Finset.mem_insert_self I F))).1.add
        (ih fun J hJ ↦ hsub J (Finset.mem_insert_of_mem hJ))
  have hsum_int : Integrable
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ I ∈ S, Real.exp ((1 / 4) * restrictNorm I x ^ 2)) γ :=
    hsum_int_aux S fun _ hI ↦ hI
  have hM_exp_le : ∀ x : EuclideanSpace ℝ (Fin n),
      Real.exp ((1 / 4) * M x ^ 2) ≤ ∑ I ∈ S, Real.exp ((1 / 4) * restrictNorm I x ^ 2) := by
    intro x
    obtain ⟨I₀, hI₀, hI₀_eq⟩ := Finset.exists_mem_eq_sup' hS_ne (fun I ↦ restrictNorm I x)
    have hM_eq_I₀ : M x ^ 2 = restrictNorm I₀ x ^ 2 := by dsimp [M]; rw [hI₀_eq]
    rw [hM_eq_I₀]
    exact Finset.single_le_sum (f := fun I : Finset (Fin n) ↦
      Real.exp ((1 / 4) * restrictNorm I x ^ 2)) (fun I _ ↦ (Real.exp_pos _).le) hI₀
  have hint_M_exp : Integrable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp ((1 / 4) * M x ^ 2)) γ :=
    hsum_int.mono'
      (Real.continuous_exp.comp
        (continuous_const.mul (hM_lip.continuous.pow 2))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hM_exp_le x)
  have hjensen_exp : Real.exp ((1 / 4) * ∫ x, M x ^ 2 ∂γ) ≤
      ∫ x, Real.exp ((1 / 4) * M x ^ 2) ∂γ := by
    have hconv : ConvexOn ℝ Set.univ (fun u : ℝ ↦ Real.exp ((1 / 4) * u)) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      set u₀ := (1 / 4 : ℝ) * (a * x + b * y)
      set u₁ := (1 / 4 : ℝ) * x
      set u₂ := (1 / 4 : ℝ) * y
      have hu₀ : u₀ = a * u₁ + b * u₂ := by simp only [u₀, u₁, u₂]; ring
      have h1 : 1 + (u₁ - u₀) ≤ Real.exp (u₁ - u₀) := by linarith [Real.add_one_le_exp (u₁ - u₀)]
      have h2 : 1 + (u₂ - u₀) ≤ Real.exp (u₂ - u₀) := by linarith [Real.add_one_le_exp (u₂ - u₀)]
      have hcomb : 1 ≤ a * Real.exp (u₁ - u₀) + b * Real.exp (u₂ - u₀) := by
        have hlin : a * (1 + (u₁ - u₀)) + b * (1 + (u₂ - u₀)) = 1 := by
          calc a * (1 + (u₁ - u₀)) + b * (1 + (u₂ - u₀))
              = (a + b) + (a * u₁ + b * u₂ - (a + b) * u₀) := by ring
            _ = 1 + (u₀ - 1 * u₀) := by rw [hab, hu₀]
            _ = 1 := by ring
        nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
      have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos u₀).le
      rw [mul_one, mul_add, ← mul_assoc, mul_comm (Real.exp u₀) a, mul_assoc a, ← Real.exp_add,
        add_sub_cancel, ← mul_assoc, mul_comm (Real.exp u₀) b, mul_assoc b, ← Real.exp_add,
        add_sub_cancel] at hmul
      exact hmul
    have h := hconv.map_integral_le (by fun_prop : ContinuousOn (fun u : ℝ ↦
        Real.exp ((1 / 4) * u)) Set.univ) isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hint_M_sq hint_M_exp
    simpa using h
  have hsum_eval_aux : ∀ F : Finset (Finset (Fin n)), (∀ I ∈ F, I ∈ S) →
      ∫ x, (∑ I ∈ F, Real.exp ((1 / 4) * restrictNorm I x ^ 2)) ∂γ =
        ∑ I ∈ F, ∫ x, Real.exp ((1 / 4) * restrictNorm I x ^ 2) ∂γ := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; simp
    | insert I F hIF ih =>
      intro hsub
      simp only [Finset.sum_insert hIF]
      rw [integral_add (hmgf_I I (hsub I (Finset.mem_insert_self I F))).1
        (hsum_int_aux F fun J hJ ↦ hsub J (Finset.mem_insert_of_mem hJ)),
        ih fun J hJ ↦ hsub J (Finset.mem_insert_of_mem hJ)]
  have hsum_eval : ∫ x, (∑ I ∈ S, Real.exp ((1 / 4) * restrictNorm I x ^ 2)) ∂γ =
      (Nat.choose n s : ℝ) * (Real.sqrt 2) ^ s := by
    rw [hsum_eval_aux S fun _ hI ↦ hI]
    have hterm : ∑ I ∈ S, ∫ x, Real.exp ((1 / 4) * restrictNorm I x ^ 2) ∂γ =
        ∑ _I ∈ S, (Real.sqrt 2) ^ s :=
      Finset.sum_congr rfl fun I hI ↦ (hmgf_I I hI).2
    rw [hterm]
    simp [S, Finset.card_powersetCard]
  have hexp_bound : Real.exp ((1 / 4) * ∫ x, M x ^ 2 ∂γ) ≤
      Real.exp ((s : ℝ) * (Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) + 1 / 2)) := by
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hbase_pos : 0 < Real.exp 1 * (n : ℝ) / (s : ℝ) := by positivity
    have hsqrt2_le : Real.sqrt 2 ≤ Real.exp (1 / 2) := by
      rw [Real.sqrt_le_iff]
      refine ⟨(Real.exp_pos _).le, ?_⟩
      rw [← Real.exp_nat_mul]
      norm_num
      linarith [Real.exp_one_gt_d9]
    calc Real.exp ((1 / 4) * ∫ x, M x ^ 2 ∂γ)
        ≤ ∫ x, Real.exp ((1 / 4) * M x ^ 2) ∂γ := hjensen_exp
      _ ≤ ∫ x, (∑ I ∈ S, Real.exp ((1 / 4) * restrictNorm I x ^ 2)) ∂γ :=
            integral_mono hint_M_exp hsum_int hM_exp_le
      _ = (Nat.choose n s : ℝ) * (Real.sqrt 2) ^ s := hsum_eval
      _ ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s * (Real.exp (1 / 2)) ^ s :=
            mul_le_mul (nat_choose_le_exp_pow hs hsn) (pow_le_pow_left₀ (Real.sqrt_nonneg _)
              hsqrt2_le s) (by positivity) (by positivity)
      _ = Real.exp ((s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ))) *
            Real.exp ((s : ℝ) * (1 / 2)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, mul_comm (Real.log _),
              ← Real.exp_nat_mul]
      _ = Real.exp ((s : ℝ) * (Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) + 1 / 2)) := by
            rw [← Real.exp_add]; ring_nf
  have hlog_ge_one : 1 ≤ Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) := by
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    have hsn_le : (s : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hsn
    have he_le : Real.exp 1 ≤ Real.exp 1 * (n : ℝ) / (s : ℝ) := by
      rw [le_div_iff₀ hs_pos]
      nlinarith [Real.exp_pos 1]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) := Real.log_le_log (Real.exp_pos 1) he_le
  have hM_sq_bound : ∫ x, M x ^ 2 ∂γ ≤
      6 * ((s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ))) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hexp_bound
    rw [Real.log_exp, Real.log_exp] at h1
    have hs_nonneg : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    nlinarith
  have hjensen_sq : (∫ x, M x ∂γ) ^ 2 ≤ ∫ x, M x ^ 2 ∂γ := by
    have hnonneg : 0 ≤ ∫ x, (M x - ∫ y, M y ∂γ) ^ 2 ∂γ := integral_nonneg fun _ ↦ sq_nonneg _
    set m := ∫ y, M y ∂γ
    have hint_sub_M : Integrable (fun x ↦ M x ^ 2 - 2 * m * M x) γ :=
      hint_M_sq.sub (hint_M.const_mul (2 * m))
    have hexp : ∫ x, (M x - m) ^ 2 ∂γ = (∫ x, M x ^ 2 ∂γ) - m ^ 2 := by
      have hfun : (fun x ↦ (M x - m) ^ 2) = fun x ↦ (M x ^ 2 - 2 * m * M x) + m ^ 2 := by
        ext x; ring
      rw [hfun, integral_add hint_sub_M (integrable_const (m ^ 2)),
        integral_sub hint_M_sq (hint_M.const_mul (2 * m)), integral_const_mul, integral_const,
        probReal_univ, one_smul]
      change (∫ x, M x ^ 2 ∂γ) - 2 * m * m + m ^ 2 = _
      ring
    linarith
  have hlog_nonneg : 0 ≤ (s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) := by positivity
  change ∫ x, scaledSup (sparseBallComplementSet n s) x ∂γ ≤
    3 * Real.sqrt ((s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)))
  rw [hM_eq, ← sq_le_sq₀ (integral_nonneg hM_nonneg) (by positivity), mul_pow,
    Real.sq_sqrt hlog_nonneg]
  nlinarith

private lemma scaledGaussianWidth_sparseBallComplementSet_ge_of_two_mul_le
    {n s : ℕ} (hs : 1 ≤ s) (h2sn : 2 * s ≤ n) :
    (1 / 512 : ℝ) * Real.sqrt ((s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ))) ≤
      scaledGaussianWidth n (sparseBallComplementSet n s) := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let m : ℕ := n / s
  have hm_ge2 : 2 ≤ m := Nat.le_div_iff_mul_le (by omega : 0 < s) |>.mpr h2sn
  have hsm_le : s * m ≤ n := Nat.mul_div_le n s
  have hFm_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let idx (j : Fin s) (k : Fin m) : Fin n :=
    ⟨j.val * m + k.val, by nlinarith [j.isLt, k.isLt]⟩
  have hidx_inj : ∀ j₁ j₂ k₁ k₂, idx j₁ k₁ = idx j₂ k₂ → j₁ = j₂ ∧ k₁ = k₂ := by
    intro j₁ j₂ k₁ k₂ h
    simp only [idx, Fin.mk.injEq] at h
    have hj : j₁.val = j₂.val := by
      by_contra hne
      rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
      · have : j₁.val + 1 ≤ j₂.val := hlt; nlinarith [k₁.isLt, k₂.isLt]
      · exact hne heq
      · have : j₂.val + 1 ≤ j₁.val := hgt; nlinarith [k₁.isLt, k₂.isLt]
    exact ⟨Fin.ext hj, Fin.ext (by nlinarith)⟩
  let blockSup (j : Fin s) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
    (Finset.univ : Finset (Fin m)).sup' hFm_ne (fun k ↦ x.ofLp (idx j k))
  have hpwise : ∀ x : EuclideanSpace ℝ (Fin n),
      (1 / Real.sqrt s) * ∑ j : Fin s, blockSup j x ≤
        scaledSup (sparseBallComplementSet n s) x := by
    intro x
    let pickK : Fin s → Fin m := fun j ↦
      (Finset.exists_max_image Finset.univ (fun k : Fin m ↦ |x.ofLp (idx j k)|) hFm_ne).choose
    have hpickK_max : ∀ (j : Fin s) (k : Fin m),
        |x.ofLp (idx j k)| ≤ |x.ofLp (idx j (pickK j))| := fun j k ↦
      (Finset.exists_max_image Finset.univ (fun k : Fin m ↦ |x.ofLp (idx j k)|)
        hFm_ne).choose_spec.2 k (Finset.mem_univ k)
    let I : Finset (Fin n) := Finset.univ.image (fun j : Fin s ↦ idx j (pickK j))
    have hI_card : I.card = s := by
      rw [Finset.card_image_of_injOn (fun j₁ _ j₂ _ h ↦
        (hidx_inj j₁ j₂ (pickK j₁) (pickK j₂) h).1), Finset.card_univ, Fintype.card_fin]
    have hI_mem : I ∈ (Finset.univ : Finset (Fin n)).powersetCard s :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI_card⟩
    have hI_norm_sq : restrictNorm I x ^ 2 = ∑ j : Fin s, (x.ofLp (idx j (pickK j))) ^ 2 := by
      rw [restrictNorm_sq, Finset.sum_image (fun j₁ _ j₂ _ h ↦
        (hidx_inj j₁ j₂ (pickK j₁) (pickK j₂) h).1)]
    have hcs : (∑ j : Fin s, |x.ofLp (idx j (pickK j))|) ^ 2 ≤
        (s : ℝ) * restrictNorm I x ^ 2 := by
      rw [hI_norm_sq]
      have hcs_finset : ∀ F : Finset (Fin s),
          (∑ j ∈ F, |x.ofLp (idx j (pickK j))|) ^ 2 ≤
            (F.card : ℝ) * ∑ j ∈ F, (x.ofLp (idx j (pickK j))) ^ 2 := by
        intro F
        induction F using Finset.induction_on with
        | empty => simp
        | insert a F ha ih =>
          rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Finset.sum_insert ha,
            Nat.cast_add, Nat.cast_one]
          have hcross : 2 * |x.ofLp (idx a (pickK a))| * ∑ j ∈ F, |x.ofLp (idx j (pickK j))| ≤
              (F.card : ℝ) * (x.ofLp (idx a (pickK a))) ^ 2 +
                ∑ j ∈ F, (x.ofLp (idx j (pickK j))) ^ 2 := by
            have hsum_pair :
                ∑ j ∈ F, 2 * |x.ofLp (idx a (pickK a))| * |x.ofLp (idx j (pickK j))| ≤
                  ∑ j ∈ F, ((x.ofLp (idx a (pickK a))) ^ 2 + (x.ofLp (idx j (pickK j))) ^ 2) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hsq : 0 ≤ (|x.ofLp (idx a (pickK a))| - |x.ofLp (idx j (pickK j))|) ^ 2 :=
                sq_nonneg _
              have habs_a : |x.ofLp (idx a (pickK a))| ^ 2 = (x.ofLp (idx a (pickK a))) ^ 2 :=
                sq_abs _
              have habs_j : |x.ofLp (idx j (pickK j))| ^ 2 = (x.ofLp (idx j (pickK j))) ^ 2 :=
                sq_abs _
              linarith
            rw [Finset.mul_sum]
            refine hsum_pair.trans_eq ?_
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have habs_a : |x.ofLp (idx a (pickK a))| ^ 2 = (x.ofLp (idx a (pickK a))) ^ 2 :=
            sq_abs _
          have hcard_nonneg : (0 : ℝ) ≤ F.card := Nat.cast_nonneg F.card
          nlinarith [sq_nonneg (x.ofLp (idx a (pickK a)))]
      simpa using hcs_finset Finset.univ
    have hsum_le : ∑ j : Fin s, blockSup j x ≤ Real.sqrt s * restrictNorm I x := by
      have h1 : ∑ j : Fin s, blockSup j x ≤ ∑ j : Fin s, |x.ofLp (idx j (pickK j))| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        refine Finset.sup'_le hFm_ne _ fun k _ ↦ ?_
        exact (le_abs_self _).trans (hpickK_max j k)
      have hs_nonneg : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      have h2 : ∑ j : Fin s, |x.ofLp (idx j (pickK j))| ≤
          Real.sqrt s * restrictNorm I x := by
        have hpos_rhs : 0 ≤ Real.sqrt s * restrictNorm I x :=
          mul_nonneg (Real.sqrt_nonneg _) (restrictNorm_nonneg I x)
        by_cases hsum_neg : ∑ j : Fin s, |x.ofLp (idx j (pickK j))| ≤ 0
        · exact hsum_neg.trans hpos_rhs
        · push Not at hsum_neg
          rw [← sq_le_sq₀ hsum_neg.le hpos_rhs, mul_pow, Real.sq_sqrt hs_nonneg]
          exact hcs
      exact h1.trans h2
    have hs_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    calc (1 / Real.sqrt s) * ∑ j : Fin s, blockSup j x
        ≤ (1 / Real.sqrt s) * (Real.sqrt s * restrictNorm I x) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = restrictNorm I x := by field_simp [hs_pos.ne']
      _ ≤ ((Finset.univ : Finset (Fin n)).powersetCard s).sup'
            (Finset.powersetCard_nonempty.mpr (by simpa using (by omega : s ≤ n)))
            (fun J ↦ restrictNorm J x) := Finset.le_sup' (fun J ↦ restrictNorm J x) hI_mem
      _ = scaledSup (sparseBallComplementSet n s) x :=
            (scaledSup_sparseBallComplementSet hs (by omega : s ≤ n) x).symm
  have hblock_int : ∀ j : Fin s,
      Integrable (blockSup j) γ ∧
        (1 / 256 : ℝ) * Real.sqrt (Real.log m) ≤ ∫ x, blockSup j x ∂γ := by
    intro j
    let proj_j : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
      fun x ↦ WithLp.toLp 2 (fun k : Fin m ↦ x.ofLp (idx j k))
    have hproj_inj : Function.Injective (idx j) := fun k₁ k₂ h ↦ (hidx_inj j j k₁ k₂ h).2
    have hproj_law : γ.map proj_j = stdGaussian (EuclideanSpace ℝ (Fin m)) :=
      stdGaussian_subcoord_map (idx j) hproj_inj
    let sup_m : EuclideanSpace ℝ (Fin m) → ℝ :=
      fun y ↦ (Finset.univ : Finset (Fin m)).sup' hFm_ne (fun k ↦ y.ofLp k)
    have hsup_lip : LipschitzWith 1 sup_m := by
      refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
      constructor
      · rw [neg_le_sub_iff_le_add]
        refine Finset.sup'_le hFm_ne _ fun k _ ↦ ?_
        have h1 : y₁.ofLp k ≤ sup_m y₁ :=
          Finset.le_sup' (fun k ↦ y₁.ofLp k) (Finset.mem_univ k)
        have h2 : |y₁.ofLp k - y₂.ofLp k| ≤ dist y₁ y₂ := by
          calc |y₁.ofLp k - y₂.ofLp k| = ‖(y₁ - y₂).ofLp k‖ := by rw [Real.norm_eq_abs]; rfl
            _ ≤ ‖y₁ - y₂‖ := PiLp.norm_apply_le (y₁ - y₂) k
            _ = dist y₁ y₂ := (dist_eq_norm y₁ y₂).symm
        linarith [(abs_le.mp h2).1]
      · rw [tsub_le_iff_right]
        refine Finset.sup'_le hFm_ne _ fun k _ ↦ ?_
        have h1 : y₂.ofLp k ≤ sup_m y₂ :=
          Finset.le_sup' (fun k ↦ y₂.ofLp k) (Finset.mem_univ k)
        have h2 : |y₁.ofLp k - y₂.ofLp k| ≤ dist y₁ y₂ := by
          calc |y₁.ofLp k - y₂.ofLp k| = ‖(y₁ - y₂).ofLp k‖ := by rw [Real.norm_eq_abs]; rfl
            _ ≤ ‖y₁ - y₂‖ := PiLp.norm_apply_le (y₁ - y₂) k
            _ = dist y₁ y₂ := (dist_eq_norm y₁ y₂).symm
        linarith [(abs_le.mp h2).2]
    have hint_m : Integrable sup_m (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
      (logSobolevInequality_stdGaussian (E := EuclideanSpace ℝ (Fin m))).integrable_of_lipschitzWith
        (C := 1) hsup_lip
    have hcomp : blockSup j = sup_m ∘ proj_j := rfl
    have hproj_j_meas : Measurable proj_j := by dsimp [proj_j]; fun_prop
    have hint_m_map : AEStronglyMeasurable sup_m (γ.map proj_j) := by
      rw [hproj_law]; exact hint_m.aestronglyMeasurable
    refine ⟨?_, ?_⟩
    · rw [hcomp]
      have h1 := hint_m
      rw [← hproj_law] at h1
      exact h1.comp_aemeasurable hproj_j_meas.aemeasurable
    · rw [hcomp]
      simp only [Function.comp_def]
      rw [← integral_map hproj_j_meas.aemeasurable hint_m_map, hproj_law]
      exact const_mul_sqrt_log_le_integral_sup'_pi_gaussian hm_ge2
  have hρ : 0 < inradius (sparseBallComplementSet n s) := by
    rw [inradius_sparseBallComplementSet (by omega : 0 < n) hs]; exact zero_lt_one
  have hint_rhs : Integrable (scaledSup (sparseBallComplementSet n s)) γ :=
    (logSobolevInequality_stdGaussian (E := EuclideanSpace ℝ (Fin n))).integrable_of_lipschitzWith
      (C := 1) (lipschitzWith_scaledSup hρ)
  have hsum_j : ∀ F : Finset (Fin s), Integrable (fun x ↦ ∑ j ∈ F, blockSup j x) γ := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | insert j F hjF ih =>
      simp only [Finset.sum_insert hjF]
      exact (hblock_int j).1.add ih
  have hint_lhs : Integrable (fun x ↦ (1 / Real.sqrt s) * ∑ j : Fin s, blockSup j x) γ :=
    (hsum_j Finset.univ).const_mul _
  have hwidth_ge_m : (1 / 256 : ℝ) * Real.sqrt ((s : ℝ) * Real.log m) ≤
      scaledGaussianWidth n (sparseBallComplementSet n s) := by
    have hs_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hm_log_nonneg : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have hint_sum_j : ∫ x, (∑ j : Fin s, blockSup j x) ∂γ =
        ∑ j : Fin s, ∫ x, blockSup j x ∂γ := by
      have haux : ∀ F : Finset (Fin s),
          ∫ x, (∑ j ∈ F, blockSup j x) ∂γ = ∑ j ∈ F, ∫ x, blockSup j x ∂γ := by
        intro F
        induction F using Finset.induction_on with
        | empty => simp
        | insert j F hjF ih =>
          simp only [Finset.sum_insert hjF]
          rw [integral_add (hblock_int j).1 (hsum_j F), ih]
      exact haux Finset.univ
    calc (1 / 256 : ℝ) * Real.sqrt ((s : ℝ) * Real.log m)
        = (1 / Real.sqrt s) * ((s : ℝ) * ((1 / 256 : ℝ) * Real.sqrt (Real.log m))) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg s)]
            field_simp [hs_pos.ne']
            rw [Real.sq_sqrt (Nat.cast_nonneg s)]
            ring
      _ ≤ (1 / Real.sqrt s) * ∑ j : Fin s, ∫ x, blockSup j x ∂γ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsum := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin s))) ↦
              (hblock_int j).2
            simpa using hsum
      _ = ∫ x, (1 / Real.sqrt s) * ∑ j : Fin s, blockSup j x ∂γ := by
            rw [integral_const_mul, hint_sum_j]
      _ ≤ ∫ x, scaledSup (sparseBallComplementSet n s) x ∂γ :=
            integral_mono hint_lhs hint_rhs hpwise
      _ = scaledGaussianWidth n (sparseBallComplementSet n s) := rfl
  have hlog_comp : Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) ≤ 4 * Real.log m := by
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hn_lt_m : (n : ℝ) < ((m : ℝ) + 1) * (s : ℝ) := by
      have : n < (m + 1) * s := by
        change n < (n / s + 1) * s
        linarith [Nat.lt_mul_div_succ n (by omega : 0 < s)]
      exact_mod_cast this
    have ht_le_2m : (n : ℝ) / (s : ℝ) ≤ 2 * (m : ℝ) := by
      rw [div_le_iff₀ hs_pos]
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm_ge2
      nlinarith
    have hpow_le : Real.exp 1 * (n : ℝ) / (s : ℝ) ≤ (m : ℝ) ^ 4 := by
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm_ge2
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hm3 : (8 : ℝ) ≤ (m : ℝ) ^ 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hm2 3
      calc Real.exp 1 * (n : ℝ) / (s : ℝ)
          = Real.exp 1 * ((n : ℝ) / (s : ℝ)) := by ring
        _ ≤ 3 * (2 * (m : ℝ)) := by nlinarith [div_nonneg (Nat.cast_nonneg n) hs_pos.le]
        _ ≤ (m : ℝ) ^ 3 * (m : ℝ) := by nlinarith
        _ = (m : ℝ) ^ 4 := by ring
    calc Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ))
        ≤ Real.log ((m : ℝ) ^ 4) :=
          Real.log_le_log (div_pos (mul_pos (Real.exp_pos 1) (Nat.cast_pos.mpr (by omega))) hs_pos)
            hpow_le
      _ = 4 * Real.log m := by rw [Real.log_pow]; norm_num
  have hsqrt_comp : Real.sqrt ((s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ))) ≤
      2 * Real.sqrt ((s : ℝ) * Real.log m) := by
    have hm_log_nonneg : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have hmul : (s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) ≤
        4 * ((s : ℝ) * Real.log m) :=
      (mul_le_mul_of_nonneg_left hlog_comp (Nat.cast_nonneg s)).trans_eq (by ring)
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc Real.sqrt ((s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)))
        ≤ Real.sqrt (4 * ((s : ℝ) * Real.log m)) := Real.sqrt_le_sqrt hmul
      _ = 2 * Real.sqrt ((s : ℝ) * Real.log m) := by
          rw [Real.sqrt_mul (by norm_num), hsqrt4]
  linarith

/-- **Section 1.5 (Sparse Width Lower Bound)**: for `1 ≤ s ≤ n`,
`w̄(T_{n,s}) ≥ (1 / 512) √(s ln(e n / s))`. -/
theorem scaledGaussianWidth_sparseBallComplementSet_ge {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    (1 / 512 : ℝ) * Real.sqrt ((s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ))) ≤
      scaledGaussianWidth n (sparseBallComplementSet n s) := by
  by_cases h2sn : 2 * s ≤ n
  · exact scaledGaussianWidth_sparseBallComplementSet_ge_of_two_mul_le hs h2sn
  · have hn_lt : n < 2 * s := Nat.lt_of_not_le h2sn
    let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
    have hρ : 0 < inradius (sparseBallComplementSet n s) := by
      rw [inradius_sparseBallComplementSet (by omega : 0 < n) hs]; exact zero_lt_one
    have hint_rhs : Integrable (scaledSup (sparseBallComplementSet n s)) γ :=
      (logSobolevInequality_stdGaussian (E := EuclideanSpace ℝ (Fin n))).integrable_of_lipschitzWith
        (C := 1) (lipschitzWith_scaledSup hρ)
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    have hlog_le : Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) ≤ 2 := by
      have hn_lt_r : (n : ℝ) < 2 * (s : ℝ) := by exact_mod_cast hn_lt
      have he_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have harg_pos : 0 < Real.exp 1 * (n : ℝ) / (s : ℝ) :=
        div_pos (mul_pos (Real.exp_pos 1) (Nat.cast_pos.mpr (by omega))) hs_pos
      have harg_le : Real.exp 1 * (n : ℝ) / (s : ℝ) ≤ Real.exp 1 ^ 2 := by
        rw [div_le_iff₀ hs_pos]
        calc Real.exp 1 * (n : ℝ) ≤ Real.exp 1 * (2 * (s : ℝ)) :=
              mul_le_mul_of_nonneg_left hn_lt_r.le (Real.exp_pos 1).le
          _ ≤ Real.exp 1 * (Real.exp 1 * (s : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he_gt.le (Nat.cast_nonneg s))
                (Real.exp_pos 1).le
          _ = Real.exp 1 ^ 2 * (s : ℝ) := by ring
      calc Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ))
          ≤ Real.log (Real.exp 1 ^ 2) := Real.log_le_log harg_pos harg_le
        _ = 2 := by rw [Real.log_pow, Real.log_exp]; norm_num
    have hsqrt_le : Real.sqrt ((s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ))) ≤
        Real.sqrt (2 * (s : ℝ)) :=
      Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg s)).trans_eq (by ring))
    have hf_inj : Function.Injective (Fin.castLE hsn) :=
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
    let I₀ : Finset (Fin n) := Finset.univ.image (Fin.castLE hsn)
    have hI₀_card : I₀.card = s := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have hI₀_mem : I₀ ∈ (Finset.univ : Finset (Fin n)).powersetCard s :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I₀, hI₀_card⟩
    have hS_ne : ((Finset.univ : Finset (Fin n)).powersetCard s).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by simpa using hsn)
    by_cases hs5 : 5 ≤ s
    · let proj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin s) :=
        fun x ↦ WithLp.toLp 2 (fun k : Fin s ↦ x.ofLp (Fin.castLE hsn k))
      have hproj_meas : Measurable proj := by dsimp [proj]; fun_prop
      have hproj_law : γ.map proj = stdGaussian (EuclideanSpace ℝ (Fin s)) :=
        stdGaussian_subcoord_map (Fin.castLE hsn) hf_inj
      have hnorm_eq : ∀ x : EuclideanSpace ℝ (Fin n), ‖proj x‖ = restrictNorm I₀ x := by
        intro x
        rw [← sq_eq_sq₀ (norm_nonneg _) (restrictNorm_nonneg _ _), EuclideanSpace.norm_sq_eq,
          restrictNorm_sq, Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [proj, Real.norm_eq_abs, sq_abs]
      have hpwise : ∀ x : EuclideanSpace ℝ (Fin n),
          ‖proj x‖ ≤ scaledSup (sparseBallComplementSet n s) x := by
        intro x
        rw [hnorm_eq x, scaledSup_sparseBallComplementSet hs hsn x]
        exact Finset.le_sup' (fun J ↦ restrictNorm J x) hI₀_mem
      have hnorm_lip : LipschitzWith 1 (fun y : EuclideanSpace ℝ (Fin s) ↦ ‖y‖) :=
        LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
          simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le y₁ y₂
      have hint_s : Integrable (fun y : EuclideanSpace ℝ (Fin s) ↦ ‖y‖)
          (stdGaussian (EuclideanSpace ℝ (Fin s))) :=
        (logSobolevInequality_stdGaussian
          (E := EuclideanSpace ℝ (Fin s))).integrable_of_lipschitzWith (C := 1) hnorm_lip
      have hint_proj : Integrable (fun x ↦ ‖proj x‖) γ := by
        have h1 := hint_s
        rw [← hproj_law] at h1
        exact h1.comp_aemeasurable hproj_meas.aemeasurable
      have hwidth_ge :
          Real.sqrt ((s : ℝ) - 4) ≤ scaledGaussianWidth n (sparseBallComplementSet n s) := by
        calc Real.sqrt ((s : ℝ) - 4)
            ≤ scaledGaussianWidth s (ballComplementSet s) :=
              scaledGaussianWidth_ballComplementSet_ge_sqrt_sub (by omega : 4 ≤ s)
          _ = ∫ y : EuclideanSpace ℝ (Fin s), ‖y‖ ∂stdGaussian (EuclideanSpace ℝ (Fin s)) :=
              scaledGaussianWidth_ballComplementSet_eq_integral_norm (by omega : 0 < s)
          _ = ∫ x : EuclideanSpace ℝ (Fin n), ‖proj x‖ ∂γ := by
              rw [← hproj_law, integral_map hproj_meas.aemeasurable
                continuous_norm.aestronglyMeasurable]
          _ ≤ ∫ x : EuclideanSpace ℝ (Fin n), scaledSup (sparseBallComplementSet n s) x ∂γ :=
              integral_mono hint_proj hint_rhs hpwise
          _ = scaledGaussianWidth n (sparseBallComplementSet n s) := rfl
      have hconst : (1 / 512 : ℝ) * Real.sqrt (2 * (s : ℝ)) ≤ Real.sqrt ((s : ℝ) - 4) := by
        have hs5_r : (5 : ℝ) ≤ s := by exact_mod_cast hs5
        rw [← sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)]
        linarith
      exact ((mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)).trans hconst).trans hwidth_ge
    · have hs4 : s ≤ 4 := by omega
      let k₀ : Fin s := ⟨0, by omega⟩
      let i₀ : Fin n := Fin.castLE hsn k₀
      have hi₀_mem : i₀ ∈ I₀ := Finset.mem_image_of_mem _ (Finset.mem_univ k₀)
      have hpwise : ∀ x : EuclideanSpace ℝ (Fin n),
          |x.ofLp i₀| ≤ scaledSup (sparseBallComplementSet n s) x := by
        intro x
        rw [scaledSup_sparseBallComplementSet hs hsn x]
        have h1 : |x.ofLp i₀| ≤ restrictNorm I₀ x := by
          rw [← sq_le_sq₀ (abs_nonneg _) (restrictNorm_nonneg _ _), sq_abs, restrictNorm_sq]
          exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hi₀_mem
        exact h1.trans (Finset.le_sup' (fun J ↦ restrictNorm J x) hI₀_mem)
      have hcoord_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i₀) := by fun_prop
      have hint_abs : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ |x.ofLp i₀|) γ := by
        have h1 : Integrable (fun t : ℝ ↦ |t|) (gaussianReal 0 1) :=
          ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs
        rw [← stdGaussian_coord_map_sparse i₀] at h1
        exact (h1.comp_aemeasurable hcoord_meas.aemeasurable).congr
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      have hwidth_ge : Real.sqrt (2 / Real.pi) ≤
          scaledGaussianWidth n (sparseBallComplementSet n s) := by
        calc Real.sqrt (2 / Real.pi)
            = ∫ t : ℝ, |t| ∂gaussianReal 0 1 := by
              rw [TauCeti.Probability.integral_abs_gaussianReal 1]; simp
          _ = ∫ x : EuclideanSpace ℝ (Fin n), |x.ofLp i₀| ∂γ := by
              rw [← stdGaussian_coord_map_sparse i₀,
                integral_map hcoord_meas.aemeasurable continuous_abs.aestronglyMeasurable]
          _ ≤ ∫ x : EuclideanSpace ℝ (Fin n), scaledSup (sparseBallComplementSet n s) x ∂γ :=
              integral_mono hint_abs hint_rhs hpwise
          _ = scaledGaussianWidth n (sparseBallComplementSet n s) := rfl
      have hconst : (1 / 512 : ℝ) * Real.sqrt (2 * (s : ℝ)) ≤ Real.sqrt (2 / Real.pi) := by
        have hs4_r : (s : ℝ) ≤ 4 := by exact_mod_cast hs4
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        rw [← sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have h2pi : (1 / 2 : ℝ) < 2 / Real.pi := by
          rw [lt_div_iff₀ Real.pi_pos]; linarith
        linarith
      exact ((mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)).trans hconst).trans hwidth_ge

/-- **Section 1.5**: `r(T_{n,s}) ≤ 6 √(s ln(e n / s)) + √(8 ln 10)` for `1 ≤ s ≤ n`. -/
theorem detectabilityRadius_sparseBallComplementSet_le {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    detectabilityRadius n (sparseBallComplementSet n s) ≤
      6 * Real.sqrt ((s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ))) +
        Real.sqrt (8 * Real.log 10) := by
  have hρ : 0 < inradius (sparseBallComplementSet n s) := by
    rw [inradius_sparseBallComplementSet (by omega : 0 < n) hs]; exact zero_lt_one
  calc detectabilityRadius n (sparseBallComplementSet n s)
      ≤ 2 * scaledGaussianWidth n (sparseBallComplementSet n s) +
          Real.sqrt (8 * Real.log 10) / inradius (sparseBallComplementSet n s) :=
        detectabilityRadius_le hρ
    _ ≤ 6 * Real.sqrt ((s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ))) +
          Real.sqrt (8 * Real.log 10) := by
        rw [inradius_sparseBallComplementSet (by omega : 0 < n) hs, div_one]
        linarith [scaledGaussianWidth_sparseBallComplementSet_le hs hsn]

/-- **Section 1.5**: `r(T_{n,s}) ≥ (1 / 256) √(s ln(e n / s)) - √(8 ln(5/4))` for `1 ≤ s ≤ n`. -/
theorem detectabilityRadius_sparseBallComplementSet_ge {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    (1 / 256 : ℝ) * Real.sqrt ((s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ))) -
        Real.sqrt (8 * Real.log (5 / 4)) ≤
      detectabilityRadius n (sparseBallComplementSet n s) := by
  have hρ : 0 < inradius (sparseBallComplementSet n s) := by
    rw [inradius_sparseBallComplementSet (by omega : 0 < n) hs]; exact zero_lt_one
  calc (1 / 256 : ℝ) * Real.sqrt ((s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ))) -
          Real.sqrt (8 * Real.log (5 / 4))
      ≤ 2 * scaledGaussianWidth n (sparseBallComplementSet n s) -
          Real.sqrt (8 * Real.log (5 / 4)) / inradius (sparseBallComplementSet n s) := by
        rw [inradius_sparseBallComplementSet (by omega : 0 < n) hs, div_one]
        linarith [scaledGaussianWidth_sparseBallComplementSet_ge hs hsn]
    _ ≤ detectabilityRadius n (sparseBallComplementSet n s) :=
        detectabilityRadius_ge (isHighlySymmetric_sparseBallComplementSet n s) hρ

end SparseBallComplement

end Papers.arxiv_2410_18880
