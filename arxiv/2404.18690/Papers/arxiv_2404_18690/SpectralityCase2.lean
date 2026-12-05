module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yali Zheng, Yingqing Xiao, "On the
   spectrality of a class of Moran measures", arXiv:2404.18690,
   https://arxiv.org/abs/2404.18690. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18690.Defs
public import Papers.arxiv_2404_18690.Preliminaries
public import Papers.arxiv_2404_18690.Estimates
public import PaperLib.Analysis.Fourier.SpectralMeasure.Fuglede
public import PaperLib.MeasureTheory.Integral.PeriodicCube

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Case 2 of Section 3: Spectrum Gluing, Complete Digits, Pure (T3), and Proposition 3.7

Formalizes Case 2 of Section 3 of Yali Zheng and Yingqing Xiao, *"On the spectrality of a class
of Moran measures"* (`arXiv:2404.18690`, `main.tex`, lines
740–781):

* `fourierMeasure_moranTail_eq_shifted`: Fourier transform identity relating `moranTail p D N` to
  the shifted Moran measure `moranMeasure (fun k ↦ p (N + k)) (fun k ↦ D (N + k))`.
* `isSpectralPair_moranMeasure_glue_int`: periodic-convolution integer spectrum gluing lemma
  combining a finite spectrum of `moranPartial p D N` with an integer spectrum of the shifted tail.
* `moranMeasure_eq_restrict_unitCube_of_complete_digits`: identification of a complete-digit Moran
  measure with Lebesgue measure restricted to `unitCube 1`.
* `exists_int_spectrum_of_satisfiesT3`: self-contained proof (under standard Lean axioms) of
  existence of an integer spectrum for pure **(T3)** Moran measures (He–He 2017, Theorems 1.1 &
  1.3).
* `exists_int_spectrum_of_finite_card_ge_three` and `isSpectralMeasure_of_finite_card_ge_three`:
  Proposition 3.7, spectrality when only finitely many digit sets have size
  at least $3$.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal BigOperators

namespace Papers.arxiv_2404_18690

private lemma vec1_coord_eq (x : EuclideanSpace ℝ (Fin 1)) : vec1 (x 0) = x := by
  rw [← vec1Equiv_apply, ← vec1Equiv_symm_apply]
  exact vec1Equiv.apply_symm_apply x

private lemma hp_ne_zero_of_abs_ge_two {p : ℕ → ℤ} (hp : ∀ k, 2 ≤ |p k|) (k : ℕ) : p k ≠ 0 := by
  intro h
  have := hp k
  rw [h, abs_zero] at this
  omega

private lemma hp_abs_ge_two_of_one_lt {p : ℕ → ℤ} (hp : ∀ k, 1 < p k) (k : ℕ) : 2 ≤ |p k| := by
  have hk := hp k
  rw [abs_of_pos (by omega)]
  omega

/-! ### 1. Shifted Tail Fourier Transform Identity -/

/-- The Fourier transform of the tail Moran measure `moranTail p D N` equals the Fourier transform
of the shifted Moran measure evaluated at the rescaled frequency `ξ / scaleProd p N`. -/
theorem fourierMeasure_moranTail_eq_shifted {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 2 ≤ |p k|) (hD : ∀ k, (D k).Nonempty)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ C)
    (N : ℕ) (ξ : ℝ) :
    fourierMeasure (moranTail p D N) (vec1 ξ) =
      fourierMeasure (moranMeasure (fun k ↦ p (N + k)) (fun k ↦ D (N + k)))
        (vec1 (ξ / (scaleProd p N : ℝ))) := by
  have ht1 := tendsto_prod_maskPoly_moranTail hp hD hC hbound N ξ
  have ht2 := tendsto_prod_maskPoly_moranMeasure (fun k ↦ hp (N + k)) (fun k ↦ hD (N + k))
    hC (fun k ↦ hbound (N + k)) (ξ / (scaleProd p N : ℝ))
  refine tendsto_nhds_unique ht1 (ht2.congr fun m ↦ Finset.prod_congr rfl fun j _ ↦ ?_)
  congr 1
  rw [div_div, ← Int.cast_mul, ← scaleProd_add p N (j + 1), ← add_assoc]

/-! ### 2. Periodic-Convolution Spectrum Gluing Lemma -/

/-- Periodic-convolution spectrum gluing: if `L₀ ⊆ ℤ` is a finite integer spectrum of
`moranPartial p D N` and `Λ' ⊆ ℤ` is an integer spectrum of the shifted Moran measure from index
`N` onward, then `L₀ + P_N Λ'` is an integer spectrum of `moranMeasure p D`. -/
theorem isSpectralPair_moranMeasure_glue_int {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 2 ≤ |p k|) (hD : ∀ k, (D k).Nonempty)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ C)
    (N : ℕ) {L₀ : Finset ℤ}
    (hL₀ : IsSpectralPair (moranPartial p D N) ((fun m : ℤ ↦ vec1 (m : ℝ)) '' (L₀ : Set ℤ)))
    {Λ' : Set ℤ}
    (hΛ' : IsSpectralPair (moranMeasure (fun k ↦ p (N + k)) (fun k ↦ D (N + k)))
      ((fun m : ℤ ↦ vec1 (m : ℝ)) '' Λ')) :
    IsSpectralPair (moranMeasure p D)
      ((fun m : ℤ ↦ vec1 (m : ℝ)) '' {m : ℤ | ∃ l ∈ L₀, ∃ k ∈ Λ', m = l + scaleProd p N * k}) := by
  classical
  let p' : ℕ → ℤ := fun k ↦ p (N + k)
  let D' : ℕ → Finset ℤ := fun k ↦ D (N + k)
  have hpne : ∀ k, p k ≠ 0 := hp_ne_zero_of_abs_ge_two hp
  have hPne : scaleProd p N ≠ 0 := scaleProd_ne_zero hpne N
  have hPR : (scaleProd p N : ℝ) ≠ 0 := by exact_mod_cast hPne
  have := isProbabilityMeasure_moranMeasure hp hD hC hbound
  have := isProbabilityMeasure_moranPartial (p := p) hD N
  have := isProbabilityMeasure_moranMeasure (fun k ↦ hp (N + k)) (fun k ↦ hD (N + k)) hC
    (fun k ↦ hbound (N + k))
  set S : Set ℤ := {m : ℤ | ∃ l ∈ L₀, ∃ k ∈ Λ', m = l + scaleProd p N * k}
  set Λ : Set (EuclideanSpace ℝ (Fin 1)) := (fun m : ℤ ↦ vec1 (m : ℝ)) '' S
  have hinj_pair : ∀ l₁ ∈ L₀, ∀ k₁ ∈ Λ', ∀ l₂ ∈ L₀, ∀ k₂ ∈ Λ',
      l₁ + scaleProd p N * k₁ = l₂ + scaleProd p N * k₂ → l₁ = l₂ ∧ k₁ = k₂ := by
    intro l₁ hl₁ k₁ _ l₂ hl₂ k₂ _ heq
    have hl_eq : l₁ = l₂ := by
      by_contra hne
      have horth := (orthonormal_expCharLp_iff _ _).mp hL₀.orthonormal
        (vec1 (l₂ : ℝ)) ⟨l₂, hl₂, rfl⟩ (vec1 (l₁ : ℝ)) ⟨l₁, hl₁, rfl⟩
        (fun h ↦ hne (Int.cast_injective (vec1_injective h)).symm)
      have hsub : (l₁ : ℝ) - (l₂ : ℝ) = 0 + (scaleProd p N : ℝ) * ((k₂ - k₁ : ℤ) : ℝ) := by
        exact_mod_cast (by linarith : l₁ - l₂ = 0 + scaleProd p N * (k₂ - k₁))
      rw [← vec1_sub, hsub, fourierMeasure_moranPartial_add_scaleProd_mul hpne hD N 0 (k₂ - k₁),
        vec1_zero, fourierMeasure_zero_eq_one] at horth
      exact one_ne_zero horth
    subst hl_eq
    exact ⟨rfl, mul_left_cancel₀ hPne (add_left_cancel heq)⟩
  let φ : L₀ × Λ' → Λ := fun lk ↦
    ⟨vec1 ((lk.1.1 + scaleProd p N * lk.2.1 : ℤ) : ℝ),
      ⟨lk.1.1 + scaleProd p N * lk.2.1, ⟨lk.1.1, lk.1.2, lk.2.1, lk.2.2, rfl⟩, rfl⟩⟩
  have hφ_bij : Function.Bijective φ := by
    constructor
    · rintro ⟨⟨l₁, hl₁⟩, ⟨k₁, hk₁⟩⟩ ⟨⟨l₂, hl₂⟩, ⟨k₂, hk₂⟩⟩ h
      have hz : l₁ + scaleProd p N * k₁ = l₂ + scaleProd p N * k₂ :=
        Int.cast_injective (vec1_injective (congrArg Subtype.val h))
      obtain ⟨rfl, rfl⟩ := hinj_pair l₁ hl₁ k₁ hk₁ l₂ hl₂ k₂ hk₂ hz
      rfl
    · rintro ⟨v, ⟨m, ⟨l, hl, k, hk, rfl⟩, rfl⟩⟩
      exact ⟨(⟨l, hl⟩, ⟨k, hk⟩), rfl⟩
  let e : L₀ × Λ' ≃ Λ := Equiv.ofBijective φ hφ_bij
  let ψ : Λ' → ((fun m : ℤ ↦ vec1 (m : ℝ)) '' Λ') := fun k ↦
    ⟨vec1 (k.1 : ℝ), ⟨k.1, k.2, rfl⟩⟩
  have hψ_bij : Function.Bijective ψ := by
    constructor
    · rintro ⟨k₁, _⟩ ⟨k₂, _⟩ h
      exact Subtype.ext (Int.cast_injective (vec1_injective (congrArg Subtype.val h)))
    · rintro ⟨v, ⟨k, hk, rfl⟩⟩
      exact ⟨⟨k, hk⟩, rfl⟩
  let e' : Λ' ≃ ((fun m : ℤ ↦ vec1 (m : ℝ)) '' Λ') := Equiv.ofBijective ψ hψ_bij
  rw [isSpectralPair_iff_spectralSum_eq_one]
  intro ξ
  rw [← vec1_coord_eq ξ, spectralSum_def, ← e.tsum_eq]
  set x : ℝ := ξ 0
  let f : L₀ → Λ' → ℝ := fun l k ↦
    ‖fourierMeasure (moranPartial p D N) (vec1 (x + (l.1 : ℝ)))‖ ^ 2 *
      ‖fourierMeasure (moranMeasure p' D')
        (vec1 ((x + (l.1 : ℝ)) / (scaleProd p N : ℝ)) + vec1 (k.1 : ℝ))‖ ^ 2
  have hterm : ∀ lk : L₀ × Λ',
      ‖fourierMeasure (moranMeasure p D) (vec1 x + (e lk).1)‖ ^ 2 = f lk.1 lk.2 := by
    rintro ⟨l, k⟩
    have harg : vec1 x + (e (l, k)).1 =
        vec1 ((x + (l.1 : ℝ)) + (scaleProd p N : ℝ) * (k.1 : ℝ)) := by
      change vec1 x + vec1 ((l.1 + scaleProd p N * k.1 : ℤ) : ℝ) = _
      rw [← vec1_add]
      congr 1
      push_cast
      ring
    have hdiv : ((x + (l.1 : ℝ)) + (scaleProd p N : ℝ) * (k.1 : ℝ)) / (scaleProd p N : ℝ) =
        (x + (l.1 : ℝ)) / (scaleProd p N : ℝ) + (k.1 : ℝ) := by
      field_simp [hPR]
    rw [harg, fourierMeasure_moranMeasure_eq_mul_tail hp hD hC hbound N,
      fourierMeasure_moranPartial_add_scaleProd_mul hpne hD N,
      fourierMeasure_moranTail_eq_shifted hp hD hC hbound N, hdiv, norm_mul, mul_pow]
    simp only [f, vec1_add, p', D']
  simp_rw [hterm]
  have hinner_sum : ∀ l : L₀,
      Summable (fun k : Λ' ↦
        ‖fourierMeasure (moranMeasure p' D')
          (vec1 ((x + (l.1 : ℝ)) / (scaleProd p N : ℝ)) + vec1 (k.1 : ℝ))‖ ^ 2) ∧
      (∑' k : Λ',
        ‖fourierMeasure (moranMeasure p' D')
          (vec1 ((x + (l.1 : ℝ)) / (scaleProd p N : ℝ)) + vec1 (k.1 : ℝ))‖ ^ 2) = 1 := by
    intro l
    have hQ := (isSpectralPair_iff_spectralSum_eq_one _ _).mp hΛ'
      (vec1 ((x + (l.1 : ℝ)) / (scaleProd p N : ℝ)))
    have hsm := summable_of_spectralSum_eq_one hQ
    rw [spectralSum_def, ← e'.tsum_eq] at hQ
    exact ⟨(e'.summable_iff).mpr hsm, hQ⟩
  have hfl_summ : ∀ l : L₀, Summable (f l) := fun l ↦ (hinner_sum l).1.mul_left _
  have hprod_summ : Summable (fun lk : L₀ × Λ' ↦ f lk.1 lk.2) :=
    (summable_prod_of_nonneg (fun _ ↦ by dsimp only [f]; positivity)).mpr
      ⟨hfl_summ, Summable.of_finite⟩
  rw [hprod_summ.tsum_prod' hfl_summ]
  have htsum_l : ∀ l : L₀, (∑' k : Λ', f l k) =
      ‖fourierMeasure (moranPartial p D N) (vec1 (x + (l.1 : ℝ)))‖ ^ 2 := fun l ↦ by
    dsimp only [f]
    rw [tsum_mul_left, (hinner_sum l).2, mul_one]
  simp_rw [htsum_l, tsum_fintype, Finset.univ_eq_attach]
  have hsum_att :
      ∑ l ∈ L₀.attach, ‖fourierMeasure (moranPartial p D N) (vec1 (x + (l.1 : ℝ)))‖ ^ 2 =
        ∑ l ∈ L₀, ‖fourierMeasure (moranPartial p D N) (vec1 x + vec1 (l : ℝ))‖ ^ 2 := by
    simpa [vec1_add] using Finset.sum_attach L₀
      (fun l : ℤ ↦ ‖fourierMeasure (moranPartial p D N) (vec1 x + vec1 (l : ℝ))‖ ^ 2)
  rw [hsum_att]
  have hQ₀ := (isSpectralPair_iff_spectralSum_eq_one _ _).mp hL₀ (vec1 x)
  have hcoe : (fun m : ℤ ↦ vec1 (m : ℝ)) '' (L₀ : Set ℤ) =
      (((L₀.image (fun m : ℤ ↦ vec1 (m : ℝ)) : Finset (EuclideanSpace ℝ (Fin 1))) : Set _)) := by
    rw [Finset.coe_image]
  rwa [hcoe, spectralSum_eq_sum_of_finset,
    Finset.sum_image (fun _ _ _ _ h ↦ Int.cast_injective (vec1_injective h))] at hQ₀

/-! ### 3. Complete-Digit Moran Measure = Uniform Lebesgue Measure on `unitCube 1` -/

private lemma prod_maskPoly_complete_digits {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 1 < p k)
    (hD : ∀ k, D k = (Finset.range (p k).toNat).image Int.ofNat)
    (x : ℝ) (n : ℕ) :
    ∏ k ∈ Finset.range n, maskPoly (D k) (x / (scaleProd p (k + 1) : ℝ)) =
      ((scaleProd p n : ℂ))⁻¹ *
        ∑ j ∈ Finset.range (scaleProd p n).toNat,
          Complex.exp (-(2 * Real.pi * Complex.I) * (j : ℂ) *
            ((x / (scaleProd p n : ℝ) : ℝ) : ℂ)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hP_pos : 0 < scaleProd p n := scaleProd_pos (fun k ↦ by linarith [hp k]) n
    have hp_pos : 0 < p n := by linarith [hp n]
    set P : ℕ := (scaleProd p n).toNat
    set q : ℕ := (p n).toNat
    have hP_cast : (P : ℤ) = scaleProd p n := Int.toNat_of_nonneg hP_pos.le
    have hq_cast : (q : ℤ) = p n := Int.toNat_of_nonneg hp_pos.le
    have hPq_nat : (scaleProd p (n + 1)).toNat = P * q := by
      rw [scaleProd_succ, ← hP_cast, ← hq_cast]
      norm_cast
    have hq_pos : 0 < q := by omega
    have hP_C : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq_C : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    rw [Finset.prod_range_succ, ih, hD n, maskPoly_def,
      Finset.card_image_of_injective _ (fun _ _ h ↦ Int.ofNat.inj h), Finset.card_range,
      Finset.sum_image (fun _ _ _ _ h ↦ Int.ofNat.inj h)]
    have hmul_inv :
        ((scaleProd p n : ℂ))⁻¹ *
            (∑ j ∈ Finset.range P,
              Complex.exp (-(2 * Real.pi * Complex.I) * (j : ℂ) *
                ((x / (scaleProd p n : ℝ) : ℝ) : ℂ))) *
          ((q : ℂ)⁻¹ *
            ∑ r ∈ Finset.range q,
              Complex.exp (-(2 * Real.pi * Complex.I) *
                ((Int.ofNat r : ℝ) * (x / (scaleProd p (n + 1) : ℝ)) : ℝ))) =
          ((scaleProd p (n + 1) : ℂ))⁻¹ *
            ∑ j ∈ Finset.range P, ∑ r ∈ Finset.range q,
              Complex.exp (-(2 * Real.pi * Complex.I) * (((j * q + r : ℕ) : ℂ)) *
                ((x / (scaleProd p (n + 1) : ℝ) : ℝ) : ℂ)) := by
      have hinv : ((scaleProd p (n + 1) : ℂ))⁻¹ = ((scaleProd p n : ℂ))⁻¹ * (q : ℂ)⁻¹ := by
        rw [scaleProd_succ, Int.cast_mul, ← hq_cast, Int.cast_natCast, mul_inv]
      rw [hinv]
      calc ((scaleProd p n : ℂ))⁻¹ *
              (∑ j ∈ Finset.range P,
                Complex.exp (-(2 * Real.pi * Complex.I) * (j : ℂ) *
                  ((x / (scaleProd p n : ℝ) : ℝ) : ℂ))) *
            ((q : ℂ)⁻¹ *
              ∑ r ∈ Finset.range q,
                Complex.exp (-(2 * Real.pi * Complex.I) *
                  ((Int.ofNat r : ℝ) * (x / (scaleProd p (n + 1) : ℝ)) : ℝ)))
          = ((scaleProd p n : ℂ))⁻¹ * (q : ℂ)⁻¹ *
              ((∑ j ∈ Finset.range P,
                Complex.exp (-(2 * Real.pi * Complex.I) * (j : ℂ) *
                  ((x / (scaleProd p n : ℝ) : ℝ) : ℂ))) *
              (∑ r ∈ Finset.range q,
                Complex.exp (-(2 * Real.pi * Complex.I) *
                  ((Int.ofNat r : ℝ) * (x / (scaleProd p (n + 1) : ℝ)) : ℝ)))) := by ring
        _ = ((scaleProd p n : ℂ))⁻¹ * (q : ℂ)⁻¹ *
              ∑ j ∈ Finset.range P, ∑ r ∈ Finset.range q,
                Complex.exp (-(2 * Real.pi * Complex.I) * (((j * q + r : ℕ) : ℂ)) *
                  ((x / (scaleProd p (n + 1) : ℝ) : ℝ) : ℂ)) := by
            congr 1
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← Complex.exp_add]
            congr 1
            have hPn : (scaleProd p n : ℝ) = (P : ℝ) := by exact_mod_cast hP_cast.symm
            have hPn1 : (scaleProd p (n + 1) : ℝ) = (P : ℝ) * (q : ℝ) := by
              rw [scaleProd_succ, Int.cast_mul, hPn, ← hq_cast]; norm_cast
            simp only [Int.ofNat_eq_natCast, hPn, hPn1]
            push_cast
            field_simp [hP_C, hq_C]
            ring
    rw [hmul_inv, hPq_nat]
    congr 1
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun jr : ℕ × ℕ ↦ jr.1 * q + jr.2) (fun m ↦ (m / q, m % q))
      (fun jr hjr ↦ ?_) (fun m hm ↦ ?_) (fun jr hjr ↦ ?_) (fun m _ ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hjr
      rw [Finset.mem_range]
      nlinarith
    · rw [Finset.mem_range] at hm
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.mod_lt m hq_pos⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hjr
      ext
      · dsimp only
        rw [mul_comm jr.1 q, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt hjr.2, add_zero]
      · dsimp only
        rw [mul_comm jr.1 q, Nat.mul_add_mod, Nat.mod_eq_of_lt hjr.2]
    · exact Nat.div_add_mod' m q

private lemma fourierMeasure_unitCube_one (x : ℝ) (hx : x ≠ 0) :
    fourierMeasure (volume.restrict (unitCube 1)) (vec1 x) =
      (Complex.exp (-(2 * Real.pi * Complex.I) * (x : ℂ)) - 1) /
        (-(2 * Real.pi * Complex.I) * (x : ℂ)) := by
  rw [← volume_restrict_unitCubeIco_eq 1, unitCubeIco_def]
  have h := fourierMeasure_restrict_pi_Ico (d := 1) (fun _ ↦ 0) (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) (vec1 x)
  rw [h, Fin.prod_univ_one, vec1_apply]
  set c : ℂ := -(2 * Real.pi * Complex.I) * (x : ℂ)
  have hc : c ≠ 0 := by
    simp only [c, ne_eq, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
      Real.pi_ne_zero, Complex.I_ne_zero, hx, or_self, not_false_eq_true]
  have heq : (fun t : ℝ ↦ Complex.exp (-((2 * Real.pi * x * t : ℝ) : ℂ) * Complex.I)) =
      fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) := by
    ext t
    congr 1
    simp only [c]
    push_cast
    ring
  rw [heq, integral_exp_mul_complex hc]
  simp

private lemma exp_neg_two_pi_I_ne_one_of_abs_lt_one {r : ℝ} (hr0 : r ≠ 0) (hr1 : |r| < 1) :
    Complex.exp (-(2 * Real.pi * Complex.I) * (r : ℂ)) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨k, hk⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hC := mul_right_cancel₀ hpi
    (by linear_combination hk : (-(r : ℂ)) * (2 * Real.pi * Complex.I) =
      (k : ℂ) * (2 * Real.pi * Complex.I))
  have hrk : r = (-k : ℤ) := Complex.ofReal_injective (by push_cast; linear_combination -hC)
  have hk_ne : (-k : ℤ) ≠ 0 := fun h0 ↦ hr0 (by rw [hrk, h0, Int.cast_zero])
  have h1 : (1 : ℝ) ≤ |((-k : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
  rw [← hrk] at h1
  linarith

/-- If every digit set is the complete residue system $\mathcal{D}_k = \{0, 1, \dots, p_k - 1\}$
with $p_k > 1$, then `moranMeasure p D` equals Lebesgue measure restricted to the unit cube
`unitCube 1`. -/
theorem moranMeasure_eq_restrict_unitCube_of_complete_digits {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 1 < p k)
    (hD : ∀ k, D k = (Finset.range (p k).toNat).image Int.ofNat) :
    moranMeasure p D = volume.restrict (unitCube 1) := by
  have hp2 : ∀ k, 2 ≤ |p k| := hp_abs_ge_two_of_one_lt hp
  have hDne : ∀ k, (D k).Nonempty := fun k ↦ by
    rw [hD k]
    have hpos : 0 < (p k).toNat := by have := hp k; omega
    exact (Finset.nonempty_range_iff.mpr hpos.ne').image _
  have hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ 1 := fun k d hd ↦ by
    rw [hD k, Finset.mem_image] at hd
    rcases hd with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    have hpk_pos : (0 : ℝ) < (p k : ℝ) := by exact_mod_cast (show (0 : ℤ) < p k by linarith [hp k])
    rw [Int.ofNat_eq_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg j),
      abs_of_pos hpk_pos, div_le_one hpk_pos]
    exact_mod_cast (show (j : ℤ) ≤ p k by omega)
  have := isProbabilityMeasure_moranMeasure hp2 hDne zero_le_one hbound
  refine Measure.ext_of_fourierMeasure (funext fun ξ ↦ ?_)
  rw [← vec1_coord_eq ξ]
  set x : ℝ := ξ 0
  by_cases hx : x = 0
  · rw [hx, vec1_zero, fourierMeasure_zero_eq_one, fourierMeasure_zero_eq_one]
  · have ht_moran := tendsto_prod_maskPoly_moranMeasure hp2 hDne zero_le_one hbound x
    set c : ℂ := -(2 * Real.pi * Complex.I) * (x : ℂ)
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, hx, or_self, not_false_eq_true]
    have hP_atTop : Tendsto (fun n : ℕ ↦ (scaleProd p n : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono (fun n ↦ ?_)
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
      exact_mod_cast two_pow_le_scaleProd hp n
    let w : ℕ → ℂ := fun n ↦ ((scaleProd p n : ℝ)⁻¹ : ℝ)
    have hw_zero : Tendsto w atTop (𝓝 0) := by
      simpa [w, Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp hP_atTop)
    have hw_ne : ∀ n : ℕ, w n ≠ 0 := fun n ↦ by
      have hpos : (0 : ℝ) < (scaleProd p n : ℝ) := by
        exact_mod_cast scaleProd_pos (fun k ↦ by linarith [hp k]) n
      exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hpos.ne')
    have hderiv : HasDerivAt (fun z : ℂ ↦ Complex.exp (c * z)) c 0 := by
      have h1 : HasDerivAt (fun z : ℂ ↦ c * z) c 0 := by
        simpa [mul_one] using (hasDerivAt_id (0 : ℂ)).const_mul c
      simpa [mul_zero, Complex.exp_zero] using h1.cexp
    have hslope : Tendsto (fun z : ℂ ↦ (Complex.exp (c * z) - 1) / z) (𝓝[≠] 0) (𝓝 c) := by
      simpa [hasDerivAt_iff_tendsto_slope_zero, slope_def_field, div_eq_inv_mul, mul_zero,
        Complex.exp_zero] using hderiv.tendsto_slope_zero
    have hw_nhds : Tendsto w atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_zero
        (Eventually.of_forall fun n ↦ Set.mem_compl_singleton_iff.mpr (hw_ne n))
    have hden_lim : Tendsto (fun n : ℕ ↦ (Complex.exp (c * w n) - 1) / w n) atTop (𝓝 c) :=
      hslope.comp hw_nhds
    have hrhs_lim : Tendsto
        (fun n : ℕ ↦ (Complex.exp c - 1) / ((Complex.exp (c * w n) - 1) / w n))
        atTop (𝓝 ((Complex.exp c - 1) / c)) :=
      tendsto_const_nhds.div hden_lim hc
    have hev : ∀ᶠ n : ℕ in atTop,
        ∏ k ∈ Finset.range n, maskPoly (D k) (x / (scaleProd p (k + 1) : ℝ)) =
          (Complex.exp c - 1) / ((Complex.exp (c * w n) - 1) / w n) := by
      filter_upwards [hP_atTop.eventually_gt_atTop |x|] with n hn
      rw [prod_maskPoly_complete_digits hp hD x n]
      have hP_pos_Z : 0 < scaleProd p n := scaleProd_pos (fun k ↦ by linarith [hp k]) n
      have hP_pos : (0 : ℝ) < (scaleProd p n : ℝ) := by exact_mod_cast hP_pos_Z
      set z : ℂ := Complex.exp (-(2 * Real.pi * Complex.I) * ((x / (scaleProd p n : ℝ) : ℝ) : ℂ))
      have hw_cast : w n = (scaleProd p n : ℂ)⁻¹ := by
        simp [w, Complex.ofReal_inv]
      have hz_eq : z = Complex.exp (c * w n) := by
        simp only [z, c, hw_cast]; push_cast; ring_nf
      have hz_ne1 : z ≠ 1 := by
        apply exp_neg_two_pi_I_ne_one_of_abs_lt_one (div_ne_zero hx hP_pos.ne')
        rw [abs_div, abs_of_pos hP_pos, div_lt_one hP_pos]
        exact hn
      have hsum_pow :
          ∑ j ∈ Finset.range (scaleProd p n).toNat,
            Complex.exp (-(2 * Real.pi * Complex.I) * (j : ℂ) *
              ((x / (scaleProd p n : ℝ) : ℝ) : ℂ)) =
          ∑ j ∈ Finset.range (scaleProd p n).toNat, z ^ j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Complex.exp_nat_mul]
        congr 1
        ring
      have hz_pow : z ^ (scaleProd p n).toNat = Complex.exp c := by
        rw [← Complex.exp_nat_mul]
        congr 1
        have htoNat : (((scaleProd p n).toNat : ℕ) : ℂ) = (scaleProd p n : ℂ) := by
          exact_mod_cast Int.toNat_of_nonneg hP_pos_Z.le
        rw [htoNat]
        have hPR : (scaleProd p n : ℂ) ≠ 0 := by exact_mod_cast hP_pos_Z.ne'
        simp only [c]
        push_cast
        field_simp [hPR]
      rw [hsum_pow, geom_sum_eq hz_ne1, hz_pow, hz_eq, hw_cast]
      have hPR : (scaleProd p n : ℂ) ≠ 0 := by exact_mod_cast hP_pos_Z.ne'
      have hden_ne : Complex.exp (c * (scaleProd p n : ℂ)⁻¹) - 1 ≠ 0 :=
        sub_ne_zero.mpr (by rw [← hw_cast, ← hz_eq]; exact hz_ne1)
      field_simp [hPR, hden_ne]
    rw [fourierMeasure_unitCube_one x hx]
    exact tendsto_nhds_unique ht_moran (hrhs_lim.congr' (hev.mono fun _ h ↦ h.symm))

/-! ### 4. Self-Contained He–He (2017) Theorems 1.1 & 1.3 for Pure (T3) Moran Measures -/

section PureT3

private lemma exists_odd_in_interval {L U : ℝ} (hL : 0 ≤ L) (hgap : L + 2 ≤ U) :
    ∃ a : ℕ, Odd a ∧ L ≤ (a : ℝ) ∧ (a : ℝ) ≤ U := by
  let m : ℕ := ⌈L⌉₊
  have hm_ge : L ≤ (m : ℝ) := Nat.le_ceil L
  have hm_lt : (m : ℝ) < L + 1 := Nat.ceil_lt_add_one hL
  by_cases hodd : Odd m
  · exact ⟨m, hodd, hm_ge, by linarith⟩
  · have heven : Even m := Nat.not_odd_iff_even.mp hodd
    refine ⟨m + 1, heven.add_one, by push_cast; linarith, by push_cast; linarith⟩

private lemma weierstrass_prod_ge {k : ℕ} {a : ℕ → ℝ} (ha : ∀ i < k, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ Finset.range k, a i ≤ ∏ i ∈ Finset.range k, (1 - a i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hak := ha k (Nat.lt_succ_self k)
    have hih := ih (fun i hi ↦ ha i (Nat.lt_succ_of_lt hi))
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range k, a i :=
      Finset.sum_nonneg fun i hi ↦ (ha i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))).1
    have hmul : (1 - ∑ i ∈ Finset.range k, a i) * (1 - a k) ≤
        (∏ i ∈ Finset.range k, (1 - a i)) * (1 - a k) :=
      mul_le_mul_of_nonneg_right hih (by linarith)
    nlinarith [mul_nonneg hsum_nn hak.1]

private lemma abs_cos_pi_sub_int (y : ℝ) (m : ℤ) :
    |Real.cos (Real.pi * y)| = |Real.cos (Real.pi * (y - (m : ℝ)))| := by
  have harg : Real.pi * y = Real.pi * (y - (m : ℝ)) + (m : ℝ) * Real.pi := by ring
  rw [harg, Real.cos_add_int_mul_pi, abs_mul]
  have h1 : |((-1 : ℝ) ^ m)| = 1 := by
    rw [abs_zpow, abs_neg, abs_one, one_zpow]
  rw [h1, one_mul]

private lemma abs_cos_pi_ge_of_abs_le {z B : ℝ} (hz : |z| ≤ B) (hB : B ≤ 1 / 2) :
    Real.cos (Real.pi * B) ≤ |Real.cos (Real.pi * z)| := by
  have h1 : |Real.cos (Real.pi * z)| = |Real.cos (Real.pi * |z|)| := by
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
  rw [h1]
  have hmem1 : Real.pi * |z| ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by positivity, by nlinarith [Real.pi_pos]⟩
  have hmem2 : Real.pi * B ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by nlinarith [abs_nonneg z, Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hle : Real.pi * |z| ≤ Real.pi * B := mul_le_mul_of_nonneg_left hz Real.pi_pos.le
  exact (Real.strictAntiOn_cos.antitoneOn hmem1 hmem2 hle).trans (le_abs_self _)

private lemma t3_data {p : ℤ} {D : Finset ℤ} (h : SatisfiesT3 p D) :
    ∃ d : ℕ, 0 < d ∧ (d : ℤ) < p ∧ D = {0, (d : ℤ)} ∧
      (2 ^ (twoPowVal D + 1) : ℤ) ∣ p := by
  rcases satisfiesT3_iff.mp h with ⟨d, l, d', hd, hdp, hd_eq, hodd, hdvd, rfl⟩
  refine ⟨d, hd, hdp, rfl, ?_⟩
  rw [twoPowVal_pair hd hd_eq hodd]
  exact (two_dvd_div_gcd_iff_pow_succ_dvd (by omega) hd_eq hodd).mp hdvd

private def inPhase (j : ℕ) (x : ℝ) : Prop :=
  if Even j then -(3 / 4 : ℝ) ≤ x ∧ x ≤ 3 / 8 else -(3 / 8 : ℝ) ≤ x ∧ x ≤ 3 / 4

private lemma inPhase_iff_sign_mul (j : ℕ) (x : ℝ) :
    inPhase j x ↔ -(3 / 4 : ℝ) ≤ ((((-1 : ℤ) ^ j : ℤ) : ℝ)) * x ∧
      ((((-1 : ℤ) ^ j : ℤ) : ℝ)) * x ≤ 3 / 8 := by
  dsimp only [inPhase]
  split_ifs with he
  · rw [he.neg_one_pow]; norm_num
  · have ho : Odd j := Nat.not_even_iff_odd.mp he
    rw [ho.neg_one_pow]; norm_num; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Scalar core of the special step `j = nk r - 1 → n = nk r` in the pure-(T3) construction:
proves both the next-level bound `-3/32 ≤ σ * (v / p_n) ≤ 27/64` and the nearest-integer bound
`∃ m₀, |α * (σ * v) - m₀| ≤ 1/2 - 1/48`. -/
private lemma t3_special_step_scalar {σ u v : ℝ} {l a d_n : ℕ} {p_n : ℤ}
    (hσu_lo : -(3 / 8 : ℝ) ≤ σ * u) (hσu_hi : σ * u ≤ 3 / 16)
    (hd_pos : 0 < d_n) (hd_lt : (d_n : ℤ) < p_n) (hpn4 : 4 ≤ p_n)
    (ha_odd : Odd a)
    (hcase : σ * v = σ * u ∨ σ * v = σ * u + (a : ℝ) / (2 : ℝ) ^ (l + 1))
    (hspec_zero : l = 0 →
      let α : ℝ := (d_n : ℝ) / (p_n : ℝ)
      let t : ℝ := 1 - α
      (α ≤ 2 / 3 → a = 1) ∧
      (2 / 3 < α → 1 / 6 < t → a = 3) ∧
      (t ≤ 1 / 6 → 5 / (12 * t) ≤ (a : ℝ) ∧ (a : ℝ) ≤ 3 / (4 * t)))
    (hspec_ne : l ≠ 0 → a = 1) :
    (-(3 / 32 : ℝ) ≤ σ * (v / (p_n : ℝ)) ∧ σ * (v / (p_n : ℝ)) ≤ 27 / 64) ∧
    (∃ m₀ : ℤ, |((d_n : ℝ) / (p_n : ℝ)) * (σ * v) - (m₀ : ℝ)| ≤ 1 / 2 - 1 / 48) := by
  have hpn_ge4 : (4 : ℝ) ≤ (p_n : ℝ) := by exact_mod_cast hpn4
  have hpn_pos : (0 : ℝ) < (p_n : ℝ) := by linarith
  set α : ℝ := (d_n : ℝ) / (p_n : ℝ)
  set t : ℝ := 1 - α
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr hd_pos) hpn_pos
  have hα_lt1 : α < 1 := (div_lt_one hpn_pos).mpr (by exact_mod_cast hd_lt)
  have ht_pos : 0 < t := by linarith
  have ht_ge_inv : 1 / (p_n : ℝ) ≤ t := by
    have h1 : (d_n : ℝ) + 1 ≤ (p_n : ℝ) := by exact_mod_cast (show (d_n : ℤ) + 1 ≤ p_n by omega)
    simp only [t, α]
    rw [one_sub_div hpn_pos.ne']
    exact div_le_div_of_nonneg_right (by linarith) hpn_pos.le
  rcases hcase with hσv | hσv
  · -- Case 1: e = 0
    refine ⟨?_, ⟨0, ?_⟩⟩
    · rw [← mul_div_assoc, hσv]
      constructor
      · have h1 := div_le_div_of_nonneg_right hσu_lo hpn_pos.le
        have h2 : -(3 / 32 : ℝ) ≤ -(3 / 8 : ℝ) / (p_n : ℝ) := by
          rw [neg_div, neg_le_neg_iff]
          have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3 / 8) (by norm_num) hpn_ge4
          linarith
        exact h2.trans h1
      · have h1 := div_le_div_of_nonneg_right hσu_hi hpn_pos.le
        have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3 / 16) (by norm_num) hpn_ge4
        linarith
    · rw [hσv, Int.cast_zero, sub_zero, abs_le]
      constructor <;> nlinarith
  · -- Nonzero branch
    by_cases hl0 : l = 0
    · have hσv0 : σ * v = σ * u + (a : ℝ) / 2 := by rw [hσv, hl0]; norm_num
      obtain ⟨hcase3, hcase4, hcase5⟩ := hspec_zero hl0
      by_cases hα23 : α ≤ 2 / 3
      · -- Case 3: a = 1
        have ha1 : (a : ℝ) = 1 := by exact_mod_cast hcase3 hα23
        rw [ha1] at hσv0
        refine ⟨?_, ⟨0, ?_⟩⟩
        · rw [← mul_div_assoc, hσv0]
          constructor
          · have hpos : (0 : ℝ) ≤ (σ * u + 1 / 2) / (p_n : ℝ) :=
              div_nonneg (by linarith) hpn_pos.le
            linarith
          · have h1 : (σ * u + 1 / 2) / (p_n : ℝ) ≤ (11 / 16 : ℝ) / (p_n : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hpn_pos.le
            have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 11 / 16)
              (by norm_num) hpn_ge4
            linarith
        · rw [hσv0, Int.cast_zero, sub_zero, abs_le]
          constructor <;> nlinarith
      · push Not at hα23
        by_cases ht16 : 1 / 6 < t
        · -- Case 4: a = 3
          have ha3 : (a : ℝ) = 3 := by exact_mod_cast hcase4 hα23 ht16
          rw [ha3] at hσv0
          refine ⟨?_, ⟨1, ?_⟩⟩
          · rw [← mul_div_assoc, hσv0]
            constructor
            · have hpos : (0 : ℝ) ≤ (σ * u + 3 / 2) / (p_n : ℝ) :=
                div_nonneg (by linarith) hpn_pos.le
              linarith
            · have h1 : (σ * u + 3 / 2) / (p_n : ℝ) ≤ (27 / 16 : ℝ) / (p_n : ℝ) :=
                div_le_div_of_nonneg_right (by linarith) hpn_pos.le
              have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 27 / 16)
                (by norm_num) hpn_ge4
              linarith
          · rw [hσv0, Int.cast_one, abs_le]
            constructor <;> nlinarith
        · -- Case 5: t ≤ 1 / 6
          push Not at ht16
          obtain ⟨ha_lo, ha_hi⟩ := hcase5 ht16
          have hat_lo : 5 / 12 ≤ (a : ℝ) * t := by
            have := (div_le_iff₀ (by positivity : (0 : ℝ) < 12 * t)).mp ha_lo
            linarith
          have hat_hi : (a : ℝ) * t ≤ 3 / 4 := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * t)).mp ha_hi
            linarith
          have hpn_ge6 : (6 : ℝ) ≤ (p_n : ℝ) := by
            have h1 : 1 / (p_n : ℝ) ≤ 1 / 6 := ht_ge_inv.trans ht16
            have h2 := (div_le_div_iff₀ hpn_pos (by norm_num : (0 : ℝ) < 6)).mp h1
            linarith
          have ha_le_pn : (a : ℝ) ≤ (3 / 4 : ℝ) * (p_n : ℝ) := by
            have h1 : (a : ℝ) * (1 / (p_n : ℝ)) ≤ (a : ℝ) * t :=
              mul_le_mul_of_nonneg_left ht_ge_inv (Nat.cast_nonneg _)
            rw [mul_one_div] at h1
            exact (div_le_iff₀ hpn_pos).mp (h1.trans hat_hi)
          refine ⟨?_, ?_⟩
          · rw [← mul_div_assoc, hσv0]
            constructor
            · have ha_ge : (5 / 2 : ℝ) ≤ (a : ℝ) := by nlinarith
              have hpos : (0 : ℝ) ≤ (σ * u + (a : ℝ) / 2) / (p_n : ℝ) :=
                div_nonneg (by linarith) hpn_pos.le
              linarith
            · rw [add_div]
              have h1 : σ * u / (p_n : ℝ) ≤ (3 / 16 : ℝ) / 6 :=
                (div_le_div_of_nonneg_right hσu_hi hpn_pos.le).trans
                  (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3 / 16)
                    (by norm_num) hpn_ge6)
              have h2 : ((a : ℝ) / 2) / (p_n : ℝ) ≤ 3 / 8 := by
                rw [div_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (p_n : ℝ))]
                linarith
              linarith
          · rcases ha_odd with ⟨m₀, hm₀⟩
            refine ⟨(m₀ : ℤ), ?_⟩
            have ha_m0 : (a : ℝ) = 2 * (m₀ : ℝ) + 1 := by exact_mod_cast hm₀
            have hα_t : α = 1 - t := by simp only [t]; ring
            have hexpr :
                α * (σ * v) - ((m₀ : ℤ) : ℝ) =
                  1 / 2 - (a : ℝ) * t / 2 + (1 - t) * (σ * u) := by
              rw [hσv0, hα_t, Int.cast_natCast]
              linear_combination (1 / 2) * ha_m0
            rw [hexpr, abs_le]
            have htu_hi : (1 - t) * (σ * u) ≤ 3 / 16 := by nlinarith
            have htu_lo : -(3 / 8 : ℝ) ≤ (1 - t) * (σ * u) := by nlinarith
            constructor <;> linarith
    · -- Case 2: l ≥ 1
      have ha1 : (a : ℝ) = 1 := by exact_mod_cast hspec_ne hl0
      have hl2 : 2 ≤ l + 1 := by omega
      have hpow_le : (1 : ℝ) / (2 : ℝ) ^ (l + 1) ≤ 1 / 4 := by
        rw [one_div, one_div]
        exact inv_anti₀ (by norm_num) (by
          have h1 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (l + 1) := pow_le_pow_right₀ (by norm_num) hl2
          linarith)
      have hpow_pos : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ (l + 1) := by positivity
      rw [ha1] at hσv
      refine ⟨?_, ⟨0, ?_⟩⟩
      · rw [← mul_div_assoc, hσv]
        constructor
        · have h1 : -(3 / 8 : ℝ) / (p_n : ℝ) ≤ (σ * u + 1 / (2 : ℝ) ^ (l + 1)) / (p_n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hpn_pos.le
          have h2 : -(3 / 32 : ℝ) ≤ -(3 / 8 : ℝ) / (p_n : ℝ) := by
            rw [neg_div, neg_le_neg_iff]
            have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3 / 8) (by norm_num) hpn_ge4
            linarith
          exact h2.trans h1
        · have h1 : (σ * u + 1 / (2 : ℝ) ^ (l + 1)) / (p_n : ℝ) ≤ (7 / 16 : ℝ) / (p_n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hpn_pos.le
          have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 7 / 16)
            (by norm_num) hpn_ge4
          linarith
      · rw [hσv, Int.cast_zero, sub_zero, abs_le]
        constructor <;> nlinarith

private lemma t3_tail_prod_ge {p : ℕ → ℤ} {D : ℕ → Finset ℤ} {d : ℕ → ℕ}
    (hp : ∀ k, 1 < p k) (hd_pos : ∀ k, 0 < d k) (hd_lt : ∀ k, (d k : ℤ) < p k)
    (hD_eq : ∀ k, D k = {0, (d k : ℤ)})
    {n : ℕ} {ξ : ℝ} {lam : ℤ}
    (hξ : |ξ| < 1 / 96)
    (hlam_bd : |(lam : ℝ) / (scaleProd p (n + 1) : ℝ)| ≤ 27 / 64)
    (hm0 : ∃ m : ℤ, |(d n : ℝ) * (ξ + (lam : ℝ)) / (scaleProd p (n + 1) : ℝ) - (m : ℝ)| ≤
      1 / 2 - 1 / 96)
    (m : ℕ) :
    Real.cos (Real.pi * (1 / 2 - 1 / 96)) * Real.cos (Real.pi * (83 / 192)) * (2 / 3) ≤
      ∏ j ∈ Finset.range m,
        ‖maskPoly (D (n + j)) ((ξ + (lam : ℝ)) / (scaleProd p (n + j + 1) : ℝ))‖ := by
  set c₀ : ℝ := Real.cos (Real.pi * (1 / 2 - 1 / 96))
  set c₁ : ℝ := Real.cos (Real.pi * (83 / 192))
  set c₂ : ℝ := 2 / 3
  have hc₀_pos : 0 < c₀ := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hc₁_pos : 0 < c₁ := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hc₀_le1 : c₀ ≤ 1 := Real.cos_le_one _
  have hc₁_le1 : c₁ ≤ 1 := Real.cos_le_one _
  have hc₂_pos : 0 < c₂ := by norm_num
  have hc₂_le1 : c₂ ≤ 1 := by norm_num
  have hfac0 : c₀ ≤ ‖maskPoly (D n) ((ξ + (lam : ℝ)) / (scaleProd p (n + 1) : ℝ))‖ := by
    rcases hm0 with ⟨m₀, hm₀⟩
    have hdne : ((d n : ℤ)) ≠ 0 := by exact_mod_cast (hd_pos n).ne'
    have hPne : scaleProd p (n + 1) ≠ 0 :=
      (scaleProd_pos (fun k ↦ by linarith [hp k]) (n + 1)).ne'
    rw [hD_eq n, norm_maskPoly_pair_eq_abs_cos hdne hPne (ξ + (lam : ℝ)),
      show Real.pi * ((d n : ℤ) : ℝ) * (ξ + (lam : ℝ)) / (scaleProd p (n + 1) : ℝ) =
        Real.pi * ((d n : ℝ) * (ξ + (lam : ℝ)) / (scaleProd p (n + 1) : ℝ)) by push_cast; ring,
      abs_cos_pi_sub_int _ m₀]
    exact abs_cos_pi_ge_of_abs_le hm₀ (by norm_num)
  have hPn1_pos : (0 : ℝ) < (scaleProd p (n + 1) : ℝ) := by
    exact_mod_cast scaleProd_pos (fun k ↦ by linarith [hp k]) (n + 1)
  have hPn1_ge1 : (1 : ℝ) ≤ (scaleProd p (n + 1) : ℝ) := by
    have h1 : (2 : ℤ) ^ (n + 1) ≤ scaleProd p (n + 1) := two_pow_le_scaleProd hp (n + 1)
    have h2 : (1 : ℤ) ≤ (2 : ℤ) ^ (n + 1) := one_le_pow₀ (by norm_num)
    exact_mod_cast h2.trans h1
  have hxlam_bd : |ξ + (lam : ℝ)| / (scaleProd p (n + 1) : ℝ) ≤ 83 / 192 := by
    have hξ_div : |ξ| / (scaleProd p (n + 1) : ℝ) ≤ 1 / 96 := by
      calc |ξ| / (scaleProd p (n + 1) : ℝ)
          ≤ (1 / 96 : ℝ) / (scaleProd p (n + 1) : ℝ) :=
            div_le_div_of_nonneg_right hξ.le hPn1_pos.le
        _ ≤ (1 / 96 : ℝ) / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hPn1_ge1
        _ = 1 / 96 := div_one _
    calc |ξ + (lam : ℝ)| / (scaleProd p (n + 1) : ℝ)
        ≤ (|ξ| + |(lam : ℝ)|) / (scaleProd p (n + 1) : ℝ) :=
          div_le_div_of_nonneg_right (abs_add_le _ _) hPn1_pos.le
      _ = |ξ| / (scaleProd p (n + 1) : ℝ) + |(lam : ℝ) / (scaleProd p (n + 1) : ℝ)| := by
          rw [add_div, abs_div, abs_of_pos hPn1_pos]
      _ ≤ 1 / 96 + 27 / 64 := add_le_add hξ_div hlam_bd
      _ = 83 / 192 := by norm_num
  have hfac1 : c₁ ≤ ‖maskPoly (D (n + 1)) ((ξ + (lam : ℝ)) / (scaleProd p (n + 1 + 1) : ℝ))‖ := by
    have hdne : ((d (n + 1) : ℤ)) ≠ 0 := by exact_mod_cast (hd_pos (n + 1)).ne'
    have hPne : scaleProd p (n + 2) ≠ 0 :=
      (scaleProd_pos (fun k ↦ by linarith [hp k]) (n + 2)).ne'
    have hpn1_pos : (0 : ℝ) < (p (n + 1) : ℝ) := by
      exact_mod_cast (show (0 : ℤ) < p (n + 1) by linarith [hp (n + 1)])
    rw [hD_eq (n + 1), norm_maskPoly_pair_eq_abs_cos hdne hPne,
      show Real.pi * ((d (n + 1) : ℤ) : ℝ) * (ξ + (lam : ℝ)) / (scaleProd p (n + 2) : ℝ) =
        Real.pi * (((d (n + 1) : ℝ) / (p (n + 1) : ℝ)) *
          ((ξ + (lam : ℝ)) / (scaleProd p (n + 1) : ℝ))) by
        rw [scaleProd_succ, Int.cast_mul]; push_cast; field_simp [hPn1_pos.ne', hpn1_pos.ne']]
    refine abs_cos_pi_ge_of_abs_le ?_ (by norm_num)
    rw [abs_mul, abs_of_pos (div_pos (Nat.cast_pos.mpr (hd_pos (n + 1))) hpn1_pos),
      abs_div, abs_of_pos hPn1_pos]
    have hdp : (d (n + 1) : ℝ) / (p (n + 1) : ℝ) ≤ 1 :=
      (div_le_one hpn1_pos).mpr (by exact_mod_cast (hd_lt (n + 1)).le)
    calc (d (n + 1) : ℝ) / (p (n + 1) : ℝ) * (|ξ + (lam : ℝ)| / (scaleProd p (n + 1) : ℝ))
        ≤ 1 * (83 / 192) := mul_le_mul hdp hxlam_bd (by positivity) zero_le_one
      _ = 83 / 192 := one_mul _
  have hfac_tail : ∀ t : ℕ,
      1 - (1 / 4 : ℝ) ^ (t + 1) ≤
        ‖maskPoly (D (n + (t + 2))) ((ξ + (lam : ℝ)) / (scaleProd p (n + (t + 2) + 1) : ℝ))‖ := by
    intro t
    have hdne : ((d (n + (t + 2)) : ℤ)) ≠ 0 := by exact_mod_cast (hd_pos _).ne'
    have hPne : scaleProd p (n + (t + 2) + 1) ≠ 0 :=
      (scaleProd_pos (fun k ↦ by linarith [hp k]) _).ne'
    rw [hD_eq (n + (t + 2))]
    refine le_trans ?_ (norm_maskPoly_pair_ge hdne hPne (ξ + (lam : ℝ)))
    have hscale :
        (scaleProd p (n + (t + 2) + 1) : ℝ) =
          (scaleProd p (n + 1) : ℝ) *
            (scaleProd (fun i ↦ p (n + 1 + i)) (t + 1) : ℝ) *
            (p (n + (t + 2)) : ℝ) := by
      rw [scaleProd_succ, Int.cast_mul, show n + (t + 2) = (n + 1) + (t + 1) by omega,
        scaleProd_add p (n + 1) (t + 1), Int.cast_mul]
    have htail_ge : (2 : ℝ) ^ (t + 1) ≤ (scaleProd (fun i ↦ p (n + 1 + i)) (t + 1) : ℝ) := by
      exact_mod_cast two_pow_le_scaleProd (fun i ↦ hp (n + 1 + i)) (t + 1)
    have htail_pos : (0 : ℝ) < (scaleProd (fun i ↦ p (n + 1 + i)) (t + 1) : ℝ) :=
      lt_of_lt_of_le (by positivity) htail_ge
    have hpnt_pos : (0 : ℝ) < (p (n + (t + 2)) : ℝ) := by
      exact_mod_cast (show (0 : ℤ) < p (n + (t + 2)) by linarith [hp (n + (t + 2))])
    have harg_abs :
        |Real.pi * ((d (n + (t + 2)) : ℤ) : ℝ) * (ξ + (lam : ℝ)) /
            (scaleProd p (n + (t + 2) + 1) : ℝ)| ≤
          (Real.pi * 83 / 384) * (1 / 2 : ℝ) ^ t := by
      have hrew :
          Real.pi * ((d (n + (t + 2)) : ℤ) : ℝ) * (ξ + (lam : ℝ)) /
              (scaleProd p (n + (t + 2) + 1) : ℝ) =
            Real.pi * ((d (n + (t + 2)) : ℝ) / (p (n + (t + 2)) : ℝ)) *
              ((ξ + (lam : ℝ)) / (scaleProd p (n + 1) : ℝ)) /
              (scaleProd (fun i ↦ p (n + 1 + i)) (t + 1) : ℝ) := by
        rw [hscale]; push_cast; field_simp [hPn1_pos.ne', htail_pos.ne', hpnt_pos.ne']
      rw [hrew, abs_div, abs_of_pos htail_pos, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
        abs_of_pos (div_pos (Nat.cast_pos.mpr (hd_pos _)) hpnt_pos),
        abs_div, abs_of_pos hPn1_pos]
      have hdp : (d (n + (t + 2)) : ℝ) / (p (n + (t + 2)) : ℝ) ≤ 1 :=
        (div_le_one hpnt_pos).mpr (by exact_mod_cast (hd_lt _).le)
      have hnum :
          Real.pi * ((d (n + (t + 2)) : ℝ) / (p (n + (t + 2)) : ℝ)) *
              (|ξ + (lam : ℝ)| / (scaleProd p (n + 1) : ℝ)) ≤
            Real.pi * (83 / 192) := by
        have h1 := mul_le_mul hdp hxlam_bd (by positivity) zero_le_one
        nlinarith [Real.pi_pos]
      calc Real.pi * ((d (n + (t + 2)) : ℝ) / (p (n + (t + 2)) : ℝ)) *
              (|ξ + (lam : ℝ)| / (scaleProd p (n + 1) : ℝ)) /
              (scaleProd (fun i ↦ p (n + 1 + i)) (t + 1) : ℝ)
          ≤ Real.pi * (83 / 192) / (scaleProd (fun i ↦ p (n + 1 + i)) (t + 1) : ℝ) :=
            div_le_div_of_nonneg_right hnum htail_pos.le
        _ ≤ Real.pi * (83 / 192) / (2 : ℝ) ^ (t + 1) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) htail_ge
        _ = (Real.pi * 83 / 384) * (1 / 2 : ℝ) ^ t := by
            rw [pow_succ', one_div, inv_pow]; ring
    have hsq_le :
        (Real.pi * ((d (n + (t + 2)) : ℤ) : ℝ) * (ξ + (lam : ℝ)) /
            (scaleProd p (n + (t + 2) + 1) : ℝ)) ^ 2 ≤
          ((Real.pi * 83 / 384) * (1 / 2 : ℝ) ^ t) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) harg_abs 2
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hA_le : (1 / 2 : ℝ) * (Real.pi * 83 / 384) ^ 2 ≤ 1 / 4 := by
      have h1 : Real.pi * 83 / 384 < 3.15 * 83 / 384 := by linarith
      have h2 : (Real.pi * 83 / 384) ^ 2 ≤ (3.15 * 83 / 384) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1.le 2
      norm_num at h2
      linarith
    have hpow4 : ((1 / 2 : ℝ) ^ t) ^ 2 = (1 / 4 : ℝ) ^ t := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hterm :
        (1 / 2 : ℝ) *
            (Real.pi * ((d (n + (t + 2)) : ℤ) : ℝ) * (ξ + (lam : ℝ)) /
              (scaleProd p (n + (t + 2) + 1) : ℝ)) ^ 2 ≤
          (1 / 4 : ℝ) ^ (t + 1) := by
      calc (1 / 2 : ℝ) *
              (Real.pi * ((d (n + (t + 2)) : ℤ) : ℝ) * (ξ + (lam : ℝ)) /
                (scaleProd p (n + (t + 2) + 1) : ℝ)) ^ 2
          ≤ (1 / 2 : ℝ) * ((Real.pi * 83 / 384) * (1 / 2 : ℝ) ^ t) ^ 2 := by linarith
        _ = ((1 / 2 : ℝ) * (Real.pi * 83 / 384) ^ 2) * (1 / 4 : ℝ) ^ t := by
            rw [mul_pow, hpow4]; ring
        _ ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ t :=
            mul_le_mul_of_nonneg_right hA_le (by positivity)
        _ = (1 / 4 : ℝ) ^ (t + 1) := by rw [pow_succ']
    linarith
  match m with
  | 0 =>
    simp only [Finset.range_zero, Finset.prod_empty]
    have h1 : c₀ * c₁ ≤ 1 := by nlinarith
    nlinarith
  | 1 =>
    simp only [Finset.range_one, Finset.prod_singleton, add_zero]
    have h1 : c₁ * c₂ ≤ 1 := by nlinarith
    calc c₀ * c₁ * c₂ = c₀ * (c₁ * c₂) := by ring
      _ ≤ c₀ * 1 := mul_le_mul_of_nonneg_left h1 hc₀_pos.le
      _ = c₀ := mul_one _
      _ ≤ ‖maskPoly (D n) ((ξ + (lam : ℝ)) / (scaleProd p (n + 1) : ℝ))‖ := hfac0
  | k + 2 =>
    rw [Finset.prod_range_succ', Finset.prod_range_succ']
    simp only [add_zero]
    have hshift :
        ∏ x ∈ Finset.range k,
            ‖maskPoly (D (n + (x + 1 + 1)))
              ((ξ + (lam : ℝ)) / (scaleProd p (n + (x + 1 + 1) + 1) : ℝ))‖ ≥ c₂ := by
      have hprod_ge :
          ∏ t ∈ Finset.range k, (1 - (1 / 4 : ℝ) ^ (t + 1)) ≤
            ∏ t ∈ Finset.range k,
              ‖maskPoly (D (n + (t + 2)))
                ((ξ + (lam : ℝ)) / (scaleProd p (n + (t + 2) + 1) : ℝ))‖ :=
        Finset.prod_le_prod₀ (fun t _ ↦ by
          have hpow : (1 / 4 : ℝ) ^ (t + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith) fun t _ ↦ hfac_tail t
      have hweier : 1 - ∑ t ∈ Finset.range k, (1 / 4 : ℝ) ^ (t + 1) ≤
          ∏ t ∈ Finset.range k, (1 - (1 / 4 : ℝ) ^ (t + 1)) :=
        weierstrass_prod_ge fun t _ ↦ ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
      have hgeom : ∑ t ∈ Finset.range k, (1 / 4 : ℝ) ^ (t + 1) ≤ 1 / 3 := by
        have h1 : ∑ t ∈ Finset.range k, (1 / 4 : ℝ) ^ (t + 1) =
            (1 / 4 : ℝ) * ∑ t ∈ Finset.range k, (1 / 4 : ℝ) ^ t := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ by rw [pow_succ']
        rw [h1, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
        have h2 : (1 / 4 : ℝ) * (((1 / 4 : ℝ) ^ k - 1) / (1 / 4 - 1)) =
            (1 - (1 / 4 : ℝ) ^ k) / 3 := by ring
        have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
        linarith
      exact le_trans (by dsimp only [c₂]; linarith) (hweier.trans hprod_ge)
    have hmul1 :
        c₂ * c₁ * c₀ ≤
          (∏ x ∈ Finset.range k,
            ‖maskPoly (D (n + (x + 1 + 1)))
              ((ξ + (lam : ℝ)) / (scaleProd p (n + (x + 1 + 1) + 1) : ℝ))‖) *
            ‖maskPoly (D (n + 1)) ((ξ + (lam : ℝ)) / (scaleProd p (n + 1 + 1) : ℝ))‖ *
            ‖maskPoly (D n) ((ξ + (lam : ℝ)) / (scaleProd p (n + 1) : ℝ))‖ := by
      have hm1 : c₂ * c₁ ≤
          (∏ x ∈ Finset.range k,
            ‖maskPoly (D (n + (x + 1 + 1)))
              ((ξ + (lam : ℝ)) / (scaleProd p (n + (x + 1 + 1) + 1) : ℝ))‖) *
            ‖maskPoly (D (n + 1)) ((ξ + (lam : ℝ)) / (scaleProd p (n + 1 + 1) : ℝ))‖ :=
        mul_le_mul hshift hfac1 hc₁_pos.le (hc₂_pos.le.trans hshift)
      exact mul_le_mul hm1 hfac0 hc₀_pos.le (mul_nonneg (hc₂_pos.le.trans hshift)
        (hc₁_pos.le.trans hfac1))
    calc c₀ * c₁ * c₂ = c₂ * c₁ * c₀ := by ring
      _ ≤ _ := hmul1

private lemma exists_int_spectrum_of_satisfiesT3_infinite {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 1 < p k) (hT3 : ∀ k, SatisfiesT3 (p k) (D k))
    (hinf : {k : ℕ | 4 ≤ p k}.Infinite) :
    ∃ Λ : Set ℤ, IsSpectralPair (moranMeasure p D) ((fun m : ℤ ↦ vec1 (m : ℝ)) '' Λ) := by
  classical
  have hdata : ∀ k, ∃ d : ℕ, 0 < d ∧ (d : ℤ) < p k ∧ D k = {0, (d : ℤ)} ∧
      (2 ^ (twoPowVal (D k) + 1) : ℤ) ∣ p k := fun k ↦ t3_data (hT3 k)
  choose d hd_pos hd_lt hD_eq h2dvd using hdata
  let l : ℕ → ℕ := fun k ↦ twoPowVal (D k)
  let q : ℕ → ℤ := fun k ↦ p k / (2 ^ (l k + 1) : ℤ)
  let s : ℕ → ℤ := fun k ↦ (-1 : ℤ) ^ k
  have hq_mul : ∀ k, q k * (2 ^ (l k + 1) : ℤ) = p k := fun k ↦ Int.ediv_mul_cancel (h2dvd k)
  have hq_div : ∀ k, (q k : ℝ) / (p k : ℝ) = 1 / (2 : ℝ) ^ (l k + 1) := fun k ↦ by
    have hp_pos : (0 : ℝ) < (p k : ℝ) := by exact_mod_cast (show (0 : ℤ) < p k by linarith [hp k])
    have hmulR : (q k : ℝ) * (2 : ℝ) ^ (l k + 1) = (p k : ℝ) := by exact_mod_cast hq_mul k
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (l k + 1) := by positivity
    rw [div_eq_div_iff hp_pos.ne' h2pos.ne', one_mul, hmulR]
  have hq_div_le : ∀ k, (q k : ℝ) / (p k : ℝ) ≤ 1 / 2 := fun k ↦ by
    rw [hq_div k, one_div, one_div]
    exact inv_anti₀ (by norm_num) (by
      have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (l k + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le _))
      simpa using h1)
  have hq_div_nonneg : ∀ k, 0 ≤ (q k : ℝ) / (p k : ℝ) := fun k ↦ by
    rw [hq_div k]; positivity
  have hex_ge : ∀ M : ℕ, ∃ k, M ≤ k ∧ 4 ≤ p k := fun M ↦ by
    obtain ⟨k, hk_mem, hk_gt⟩ := hinf.exists_gt M
    exact ⟨k, hk_gt.le, hk_mem⟩
  let nk : ℕ → ℕ := Nat.rec (Classical.choose (hex_ge 1))
    (fun _ prev ↦ Classical.choose (hex_ge (prev + 3)))
  have hnk0 : 1 ≤ nk 0 := (Classical.choose_spec (hex_ge 1)).1
  have hnk_step : ∀ r, nk r + 3 ≤ nk (r + 1) := fun r ↦
    (Classical.choose_spec (hex_ge (nk r + 3))).1
  have hnk_p4 : ∀ r, 4 ≤ p (nk r) := fun r ↦ by
    cases r with
    | zero => exact (Classical.choose_spec (hex_ge 1)).2
    | succ r => exact (Classical.choose_spec (hex_ge (nk r + 3))).2
  have hnk_strict : StrictMono nk := strictMono_nat_of_lt_succ fun r ↦ by
    have := hnk_step r; omega
  have hnk_ge1 : ∀ r, 1 ≤ nk r := fun r ↦ hnk0.trans (hnk_strict.monotone (Nat.zero_le r))
  have hnk_gap : ∀ r₁ r₂, r₁ < r₂ → nk r₁ + 3 ≤ nk r₂ := fun r₁ r₂ hlt ↦
    (hnk_step r₁).trans (hnk_strict.monotone (Nat.succ_le_of_lt hlt))
  have hnk_disj_prev : ∀ r r', nk r - 1 ≠ nk r' ∧ nk r - 1 ≠ nk r' + 1 := fun r r' ↦ by
    have hr1 := hnk_ge1 r
    constructor <;> intro h
    · rcases lt_trichotomy r' r with hlt | rfl | hgt
      · have := hnk_gap r' r hlt; omega
      · omega
      · have := hnk_gap r r' hgt; omega
    · rcases lt_trichotomy r' r with hlt | rfl | hgt
      · have := hnk_gap r' r hlt; omega
      · omega
      · have := hnk_gap r r' hgt; omega
  have hnk_disj_succ : ∀ r r', nk r + 1 ≠ nk r' ∧ nk r + 2 ≠ nk r' := fun r r' ↦ by
    constructor <;> intro h
    · rcases lt_trichotomy r r' with hlt | rfl | hgt
      · have := hnk_gap r r' hlt; omega
      · omega
      · have := hnk_gap r' r hgt; omega
    · rcases lt_trichotomy r r' with hlt | rfl | hgt
      · have := hnk_gap r r' hlt; omega
      · omega
      · have := hnk_gap r' r hgt; omega
  -- Construct odd positive multipliers a : ℕ → ℕ.
  have ha_exists : ∀ j : ℕ, ∃ a : ℕ, Odd a ∧
      (∀ r, j + 1 = nk r → l j = 0 →
        let α := (d (nk r) : ℝ) / (p (nk r) : ℝ)
        let t := 1 - α
        (α ≤ 2 / 3 → a = 1) ∧
        (2 / 3 < α → 1 / 6 < t → a = 3) ∧
        (t ≤ 1 / 6 → 5 / (12 * t) ≤ (a : ℝ) ∧ (a : ℝ) ≤ 3 / (4 * t))) ∧
      ((¬ ∃ r, j + 1 = nk r) → a = 1) ∧ (l j ≠ 0 → a = 1) := by
    intro j
    rcases Classical.em ((∃ r, j + 1 = nk r) ∧ l j = 0) with hstep | hstep
    · rcases hstep with ⟨⟨r₀, hr₀⟩, hl₀⟩
      let α : ℝ := (d (nk r₀) : ℝ) / (p (nk r₀) : ℝ)
      let t : ℝ := 1 - α
      have hr_uniq : ∀ r, j + 1 = nk r → r = r₀ :=
        fun r hr ↦ hnk_strict.injective (hr.symm.trans hr₀)
      by_cases hα : α ≤ 2 / 3
      · refine ⟨1, odd_one, fun r hr _ ↦ ?_,
          fun hne ↦ absurd ⟨r₀, hr₀⟩ hne, fun hl ↦ absurd hl₀ hl⟩
        rw [hr_uniq r hr]
        exact ⟨fun _ ↦ rfl, fun h ↦ absurd hα (not_le.mpr h),
          fun h ↦ absurd h (not_le.mpr (by linarith : (1 : ℝ) / 6 < 1 - α))⟩
      · by_cases ht : 1 / 6 < t
        · refine ⟨3, ⟨1, rfl⟩, fun r hr _ ↦ ?_,
            fun hne ↦ absurd ⟨r₀, hr₀⟩ hne, fun hl ↦ absurd hl₀ hl⟩
          rw [hr_uniq r hr]
          exact ⟨fun h ↦ absurd h hα, fun _ _ ↦ rfl, fun h ↦ absurd h (not_le.mpr ht)⟩
        · have ht_pos : 0 < t := by
            have hp_pos : (0 : ℝ) < (p (nk r₀) : ℝ) := by
              exact_mod_cast (show (0 : ℤ) < p (nk r₀) by linarith [hp (nk r₀)])
            have hlt : (d (nk r₀) : ℝ) < (p (nk r₀) : ℝ) := by exact_mod_cast hd_lt (nk r₀)
            have hdiv : α < 1 := (div_lt_one hp_pos).mpr hlt
            dsimp only [t]; linarith
          have ht_le : t ≤ 1 / 6 := le_of_not_gt ht
          have hgap : 5 / (12 * t) + 2 ≤ 3 / (4 * t) := by
            rw [show (3 : ℝ) / (4 * t) = 9 / (12 * t) by ring, ← sub_nonneg]
            have hsub : 9 / (12 * t) - (5 / (12 * t) + 2) = (4 - 24 * t) / (12 * t) := by
              field_simp [ht_pos.ne']; ring
            rw [hsub]
            exact div_nonneg (by linarith) (by positivity)
          obtain ⟨a₀, ha₀_odd, ha₀_lo, ha₀_hi⟩ :=
            exists_odd_in_interval (by positivity : (0 : ℝ) ≤ 5 / (12 * t)) hgap
          refine ⟨a₀, ha₀_odd, fun r hr _ ↦ ?_,
            fun hne ↦ absurd ⟨r₀, hr₀⟩ hne, fun hl ↦ absurd hl₀ hl⟩
          rw [hr_uniq r hr]
          exact ⟨fun h ↦ absurd h hα, fun _ h2 ↦ absurd h2 ht, fun _ ↦ ⟨ha₀_lo, ha₀_hi⟩⟩
    · exact ⟨1, odd_one, fun r hr hl ↦ absurd ⟨⟨r, hr⟩, hl⟩ hstep, fun _ ↦ rfl, fun _ ↦ rfl⟩
  choose a ha_odd ha_spec ha_one_of_not_nk ha_one_of_l_ne using ha_exists
  let L : ℕ → Finset ℤ := fun j ↦ {0, s j * (a j : ℤ) * q j}
  have hL0 : ∀ j, (0 : ℤ) ∈ L j := fun j ↦ by simp [L]
  have hH : ∀ j, IsHadamardTriple (mat1 (p j)) (finset1 (D j)) (finset1 (L j)) := fun j ↦ by
    have hs_odd : Odd (s j) := by
      rcases Nat.even_or_odd j with he | ho
      · rw [show s j = 1 from he.neg_one_pow]; exact ⟨0, by omega⟩
      · rw [show s j = -1 from ho.neg_one_pow]; exact ⟨-1, by omega⟩
    have haZ_odd : Odd ((a j : ℤ)) := by
      rcases ha_odd j with ⟨m, hm⟩
      exact ⟨m, by exact_mod_cast hm⟩
    have hL_eq : L j = {0, (s j * (a j : ℤ)) * (p j / (2 ^ (1 + twoPowVal (D j)) : ℤ))} := by
      simp only [L, q, l, add_comm 1]
    rw [hL_eq]
    exact isHadamardTriple_t3_odd (hT3 j) (hs_odd.mul haZ_odd)
  -- Step-2 wrapper calling t3_special_step_scalar.
  have hstep_nk : ∀ r (lam' e : ℤ),
      inPhase (nk r - 1) ((lam' : ℝ) / (scaleProd p (nk r - 1) : ℝ)) →
      e ∈ L (nk r - 1) →
      let j := nk r - 1
      let n := nk r
      let lam : ℤ := lam' + scaleProd p j * e
      let σ : ℝ := ((s j : ℤ) : ℝ)
      (-(3 / 32 : ℝ) ≤ σ * ((lam : ℝ) / (scaleProd p (n + 1) : ℝ)) ∧
        σ * ((lam : ℝ) / (scaleProd p (n + 1) : ℝ)) ≤ 27 / 64) ∧
      (∀ ξ : ℝ, |ξ| < 1 / 96 →
        ∃ m : ℤ, |(d n : ℝ) * (ξ + (lam : ℝ)) / (scaleProd p (n + 1) : ℝ) - (m : ℝ)| ≤
          1 / 2 - 1 / 96) := by
    intro r lam' e hph he
    dsimp only
    set j := nk r - 1
    set n := nk r
    have hj1 : j + 1 = n := Nat.sub_add_cancel (hnk_ge1 r)
    set lam : ℤ := lam' + scaleProd p j * e
    set σ : ℝ := ((s j : ℤ) : ℝ)
    have hσ_abs : |σ| = 1 := by
      rcases Nat.even_or_odd j with h | h <;> simp [σ, s, h.neg_one_pow]
    have hσ_sq : σ * σ = 1 := by
      rcases Nat.even_or_odd j with h | h <;> simp [σ, s, h.neg_one_pow]
    have hPj_pos : (0 : ℝ) < (scaleProd p j : ℝ) := by
      exact_mod_cast scaleProd_pos (fun k ↦ by linarith [hp k]) j
    have hpj_ge2 : (2 : ℝ) ≤ (p j : ℝ) := by
      exact_mod_cast (show (2 : ℤ) ≤ p j by linarith [hp j])
    have hpj_pos : (0 : ℝ) < (p j : ℝ) := by linarith
    have hPn_eq : (scaleProd p n : ℝ) = (scaleProd p j : ℝ) * (p j : ℝ) := by
      rw [← hj1, scaleProd_succ, Int.cast_mul]
    have hPn_pos : (0 : ℝ) < (scaleProd p n : ℝ) := by
      rw [hPn_eq]; exact mul_pos hPj_pos hpj_pos
    have hpn_pos : (0 : ℝ) < (p n : ℝ) := by
      exact_mod_cast (show (0 : ℤ) < p n by linarith [hp n])
    have hPn1_eq : (scaleProd p (n + 1) : ℝ) = (scaleProd p n : ℝ) * (p n : ℝ) := by
      rw [scaleProd_succ, Int.cast_mul]
    set u : ℝ := (lam' : ℝ) / (scaleProd p n : ℝ)
    set v : ℝ := (lam : ℝ) / (scaleProd p n : ℝ)
    have hu_eq : u = ((lam' : ℝ) / (scaleProd p j : ℝ)) / (p j : ℝ) := by
      simp only [u, hPn_eq, div_div]
    have hσu_lo : -(3 / 8 : ℝ) ≤ σ * u := by
      have h1 := ((inPhase_iff_sign_mul j _).mp hph).1
      rw [hu_eq, ← mul_div_assoc]
      have h2 := div_le_div_of_nonneg_right h1 hpj_pos.le
      have h3 : -(3 / 8 : ℝ) ≤ -(3 / 4 : ℝ) / (p j : ℝ) := by
        rw [neg_div, neg_le_neg_iff]
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num) hpj_ge2
        linarith
      exact h3.trans h2
    have hσu_hi : σ * u ≤ 3 / 16 := by
      have h1 := ((inPhase_iff_sign_mul j _).mp hph).2
      rw [hu_eq, ← mul_div_assoc]
      have h2 := div_le_div_of_nonneg_right h1 hpj_pos.le
      have h3 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3 / 8) (by norm_num) hpj_ge2
      linarith
    have hv_eq : v = u + (e : ℝ) / (p j : ℝ) := by
      simp only [v, u, lam, hPn_eq]; push_cast; field_simp [hPj_pos.ne', hpj_pos.ne']
    have hv_pn : (lam : ℝ) / (scaleProd p (n + 1) : ℝ) = v / (p n : ℝ) := by
      simp only [v, hPn1_eq, div_div]
    have hcase : σ * v = σ * u ∨ σ * v = σ * u + (a j : ℝ) / (2 : ℝ) ^ (l j + 1) := by
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Or.inl (by simp [hv_eq])
      · refine Or.inr ?_
        rw [hv_eq, mul_add]
        congr 1
        have hcast : ((s j * (a j : ℤ) * q j : ℤ) : ℝ) = σ * (a j : ℝ) * (q j : ℝ) := by
          simp [σ]
        rw [hcast, mul_div_assoc, ← mul_assoc, ← mul_assoc, hσ_sq, one_mul, hq_div j, mul_one_div]
    obtain ⟨hbd, ⟨m₀, hm₀⟩⟩ := t3_special_step_scalar hσu_lo hσu_hi (hd_pos n) (hd_lt n)
      (hnk_p4 r) (ha_odd j) hcase (ha_spec j r hj1) (ha_one_of_l_ne j)
    refine ⟨by rwa [hv_pn], fun ξ hξ ↦ ⟨s j * m₀, ?_⟩⟩
    set α : ℝ := (d n : ℝ) / (p n : ℝ)
    have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr (hd_pos n)) hpn_pos
    have hα_lt1 : α < 1 := (div_lt_one hpn_pos).mpr (by exact_mod_cast hd_lt n)
    have hPn_ge2 : (2 : ℝ) ≤ (scaleProd p n : ℝ) := by
      have h1 : (2 : ℤ) ^ 1 ≤ scaleProd p n :=
        (pow_le_pow_right₀ (by norm_num) (hnk_ge1 r)).trans (two_pow_le_scaleProd hp n)
      exact_mod_cast (by simpa using h1 : (2 : ℤ) ≤ scaleProd p n)
    have hδ : |ξ / (scaleProd p n : ℝ)| ≤ 1 / 192 := by
      rw [abs_div, abs_of_pos hPn_pos]
      calc |ξ| / (scaleProd p n : ℝ)
          ≤ (1 / 96 : ℝ) / (scaleProd p n : ℝ) := div_le_div_of_nonneg_right hξ.le hPn_pos.le
        _ ≤ (1 / 96 : ℝ) / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hPn_ge2
        _ = 1 / 192 := by norm_num
    have hdiff_eq :
        (d n : ℝ) * (ξ + (lam : ℝ)) / (scaleProd p (n + 1) : ℝ) - ((s j * m₀ : ℤ) : ℝ) =
          σ * (α * (σ * v) - (m₀ : ℝ)) + α * (ξ / (scaleProd p n : ℝ)) := by
      have hσm : ((s j * m₀ : ℤ) : ℝ) = σ * (m₀ : ℝ) := by simp [σ]
      rw [hσm, hPn1_eq]
      simp only [α, v]
      calc (d n : ℝ) * (ξ + (lam : ℝ)) / ((scaleProd p n : ℝ) * (p n : ℝ)) - σ * (m₀ : ℝ)
          = (d n : ℝ) / (p n : ℝ) * ((lam : ℝ) / (scaleProd p n : ℝ)) - σ * (m₀ : ℝ) +
              (d n : ℝ) / (p n : ℝ) * (ξ / (scaleProd p n : ℝ)) := by
            field_simp [hPn_pos.ne', hpn_pos.ne']; ring
        _ = σ * σ * ((d n : ℝ) / (p n : ℝ) * ((lam : ℝ) / (scaleProd p n : ℝ))) - σ * (m₀ : ℝ) +
              (d n : ℝ) / (p n : ℝ) * (ξ / (scaleProd p n : ℝ)) := by rw [hσ_sq, one_mul]
        _ = σ * ((d n : ℝ) / (p n : ℝ) * (σ * ((lam : ℝ) / (scaleProd p n : ℝ))) - (m₀ : ℝ)) +
              (d n : ℝ) / (p n : ℝ) * (ξ / (scaleProd p n : ℝ)) := by ring
    rw [hdiff_eq]
    calc |σ * (α * (σ * v) - (m₀ : ℝ)) + α * (ξ / (scaleProd p n : ℝ))|
        ≤ |σ * (α * (σ * v) - (m₀ : ℝ))| + |α * (ξ / (scaleProd p n : ℝ))| := abs_add_le _ _
      _ = |α * (σ * v) - (m₀ : ℝ)| + α * |ξ / (scaleProd p n : ℝ)| := by
          rw [abs_mul, hσ_abs, one_mul, abs_mul, abs_of_pos hα_pos]
      _ ≤ (1 / 2 - 1 / 48) + 1 * (1 / 192) := by
          have h2 := mul_le_mul hα_lt1.le hδ (abs_nonneg _) zero_le_one
          linarith
      _ ≤ 1 / 2 - 1 / 96 := by norm_num
  -- Main induction on j: prove the 3-part phase invariant simultaneously.
  have hphase : ∀ j : ℕ, ∀ lam ∈ towerSpectrumFinset p L j,
      ((∀ r, j ≠ nk r ∧ j ≠ nk r + 1) → inPhase j ((lam : ℝ) / (scaleProd p j : ℝ))) ∧
      (∀ r, j = nk r →
        -(3 / 32 : ℝ) ≤ ((s (nk r - 1) : ℤ) : ℝ) * ((lam : ℝ) / (scaleProd p (nk r + 1) : ℝ)) ∧
        ((s (nk r - 1) : ℤ) : ℝ) * ((lam : ℝ) / (scaleProd p (nk r + 1) : ℝ)) ≤ 27 / 64) ∧
      (∀ r, j = nk r + 1 →
        -(19 / 32 : ℝ) ≤ ((s (nk r - 1) : ℤ) : ℝ) * ((lam : ℝ) / (scaleProd p (nk r + 1) : ℝ)) ∧
        ((s (nk r - 1) : ℤ) : ℝ) * ((lam : ℝ) / (scaleProd p (nk r + 1) : ℝ)) ≤ 27 / 64) := by
    intro j
    induction j with
    | zero =>
      intro lam hlam
      rw [towerSpectrumFinset_zero, Finset.mem_singleton] at hlam
      subst hlam
      refine ⟨fun _ ↦ ?_, fun r hr ↦ absurd hr (by have := hnk_ge1 r; omega),
        fun r hr ↦ absurd hr (by omega)⟩
      rw [inPhase_iff_sign_mul]
      simp
      norm_num
    | succ j ih =>
      intro lam hlam
      rw [towerSpectrumFinset_succ, Finset.mem_biUnion] at hlam
      rcases hlam with ⟨lam', hlam', he⟩
      rcases Finset.mem_image.mp he with ⟨e, heL, rfl⟩
      have hih := ih lam' hlam'
      have hPj_pos : (0 : ℝ) < (scaleProd p j : ℝ) := by
        exact_mod_cast scaleProd_pos (fun k ↦ by linarith [hp k]) j
      have hpj_ge2 : (2 : ℝ) ≤ (p j : ℝ) := by
        exact_mod_cast (show (2 : ℤ) ≤ p j by linarith [hp j])
      have hpj_pos : (0 : ℝ) < (p j : ℝ) := by linarith
      have hsplit :
          ((lam' + scaleProd p j * e : ℤ) : ℝ) / (scaleProd p (j + 1) : ℝ) =
            ((lam' : ℝ) / (scaleProd p j : ℝ)) / (p j : ℝ) + (e : ℝ) / (p j : ℝ) := by
        rw [scaleProd_succ, Int.cast_mul, Int.cast_add, Int.cast_mul]
        field_simp [hPj_pos.ne', hpj_pos.ne']
      refine ⟨?_, ?_, ?_⟩
      · intro hnot
        have hnot_nk : ¬ ∃ r, j + 1 = nk r := fun ⟨r, hr⟩ ↦ (hnot r).1 hr
        have ha1 : (a j : ℝ) = 1 := by exact_mod_cast ha_one_of_not_nk j hnot_nk
        have hsj1 : ((s (j + 1) : ℤ) : ℝ) = -((s j : ℤ) : ℝ) := by
          simp only [s, pow_succ, Int.cast_mul, Int.cast_neg, Int.cast_one]; ring
        have hσe : 0 ≤ ((s j : ℤ) : ℝ) * ((e : ℝ) / (p j : ℝ)) ∧
            ((s j : ℤ) : ℝ) * ((e : ℝ) / (p j : ℝ)) ≤ 1 / 2 := by
          simp only [L, Finset.mem_insert, Finset.mem_singleton] at heL
          rcases heL with rfl | rfl
          · simp
          · have hsq : ((s j : ℤ) : ℝ) * ((s j : ℤ) : ℝ) = 1 := by
              rcases Nat.even_or_odd j with h | h <;> simp [s, h.neg_one_pow]
            have hval : ((s j : ℤ) : ℝ) * (((s j * (a j : ℤ) * q j : ℤ) : ℝ) / (p j : ℝ)) =
                (q j : ℝ) / (p j : ℝ) := by
              push_cast
              rw [ha1, mul_one, mul_div_assoc, ← mul_assoc, hsq, one_mul]
            rw [hval]
            exact ⟨hq_div_nonneg j, hq_div_le j⟩
        by_cases hj_spec : ∃ r, j = nk r + 1
        · rcases hj_spec with ⟨r, hr⟩
          have h3 := hih.2.2 r hr
          have hs_eq : ((s j : ℤ) : ℝ) = ((s (nk r - 1) : ℤ) : ℝ) := by
            have hj_eq : j = (nk r - 1) + 2 := by have := hnk_ge1 r; omega
            rw [hj_eq]
            simp only [s, pow_add]
            norm_num
          have hterm1 : -(19 / 64 : ℝ) ≤
              ((s j : ℤ) : ℝ) * (((lam' : ℝ) / (scaleProd p j : ℝ)) / (p j : ℝ)) ∧
              ((s j : ℤ) : ℝ) * (((lam' : ℝ) / (scaleProd p j : ℝ)) / (p j : ℝ)) ≤ 27 / 128 := by
            rw [← mul_div_assoc, hs_eq]
            rw [← hr] at h3
            constructor
            · have h1 := div_le_div_of_nonneg_right h3.1 hpj_pos.le
              have h2 : -(19 / 64 : ℝ) ≤ -(19 / 32 : ℝ) / (p j : ℝ) := by
                rw [neg_div, neg_le_neg_iff]
                have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 19 / 32)
                  (by norm_num) hpj_ge2
                linarith
              exact h2.trans h1
            · have h1 := div_le_div_of_nonneg_right h3.2 hpj_pos.le
              have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 27 / 64)
                (by norm_num) hpj_ge2
              linarith
          rw [inPhase_iff_sign_mul]
          change -(3 / 4 : ℝ) ≤ ((s (j + 1) : ℤ) : ℝ) * _ ∧
            ((s (j + 1) : ℤ) : ℝ) * _ ≤ 3 / 8
          rw [hsplit, hsj1, neg_mul, mul_add]
          constructor <;> linarith
        · have hj_not : ∀ r, j ≠ nk r ∧ j ≠ nk r + 1 := fun r ↦
            ⟨fun h ↦ (hnot r).2 (by omega), fun h ↦ hj_spec ⟨r, h⟩⟩
          have h1 := (inPhase_iff_sign_mul j _).mp (hih.1 hj_not)
          have hterm1 : -(3 / 8 : ℝ) ≤
              ((s j : ℤ) : ℝ) * (((lam' : ℝ) / (scaleProd p j : ℝ)) / (p j : ℝ)) ∧
              ((s j : ℤ) : ℝ) * (((lam' : ℝ) / (scaleProd p j : ℝ)) / (p j : ℝ)) ≤ 3 / 16 := by
            rw [← mul_div_assoc]
            constructor
            · have ha := div_le_div_of_nonneg_right h1.1 hpj_pos.le
              have hb : -(3 / 8 : ℝ) ≤ -(3 / 4 : ℝ) / (p j : ℝ) := by
                rw [neg_div, neg_le_neg_iff]
                have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3 / 4)
                  (by norm_num) hpj_ge2
                linarith
              exact hb.trans ha
            · have ha := div_le_div_of_nonneg_right h1.2 hpj_pos.le
              have hb := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3 / 8)
                (by norm_num) hpj_ge2
              linarith
          rw [inPhase_iff_sign_mul]
          change -(3 / 4 : ℝ) ≤ ((s (j + 1) : ℤ) : ℝ) * _ ∧
            ((s (j + 1) : ℤ) : ℝ) * _ ≤ 3 / 8
          rw [hsplit, hsj1, neg_mul, mul_add]
          constructor <;> linarith
      · intro r hr
        have hj_eq : j = nk r - 1 := by omega
        subst hj_eq
        exact (hstep_nk r lam' e (hih.1 (hnk_disj_prev r)) heL).1
      · intro r hr
        have hj_eq : j = nk r := by omega
        subst hj_eq
        have h2 := hih.2.1 r rfl
        have hnot_nk : ¬ ∃ r', nk r + 1 = nk r' := fun ⟨r', hr'⟩ ↦ (hnk_disj_succ r r').1 hr'
        have ha1 : (a (nk r) : ℝ) = 1 := by exact_mod_cast ha_one_of_not_nk (nk r) hnot_nk
        have hsn_eq : ((s (nk r) : ℤ) : ℝ) = -((s (nk r - 1) : ℤ) : ℝ) := by
          have h1 : nk r = (nk r - 1) + 1 := (Nat.sub_add_cancel (hnk_ge1 r)).symm
          conv_lhs => rw [h1]
          simp only [s, pow_succ, Int.cast_mul, Int.cast_neg, Int.cast_one]; ring
        have hsq : ((s (nk r - 1) : ℤ) : ℝ) * ((s (nk r - 1) : ℤ) : ℝ) = 1 := by
          rcases Nat.even_or_odd (nk r - 1) with h | h <;> simp [s, h.neg_one_pow]
        have hterm1 :
            ((lam' : ℝ) / (scaleProd p (nk r) : ℝ)) / (p (nk r) : ℝ) =
              (lam' : ℝ) / (scaleProd p (nk r + 1) : ℝ) := by
          rw [scaleProd_succ, Int.cast_mul, div_div]
        rw [hsplit, hterm1, mul_add]
        simp only [L, Finset.mem_insert, Finset.mem_singleton] at heL
        rcases heL with rfl | rfl
        · simp only [Int.cast_zero, zero_div, mul_zero, add_zero]
          exact ⟨by linarith [h2.1], h2.2⟩
        · have he_val :
              ((s (nk r - 1) : ℤ) : ℝ) * (((s (nk r) * (a (nk r) : ℤ) * q (nk r) : ℤ) : ℝ) /
                (p (nk r) : ℝ)) = -((q (nk r) : ℝ) / (p (nk r) : ℝ)) := by
            push_cast
            rw [ha1, mul_one, hsn_eq, neg_mul, neg_div, mul_neg, mul_div_assoc, ← mul_assoc, hsq,
              one_mul]
          rw [he_val]
          exact ⟨by linarith [h2.1, hq_div_le (nk r)], by linarith [h2.2, hq_div_nonneg (nk r)]⟩
  -- Apply Lemma 3.2 (isSpectralPair_towerSpectrum_of_tail_lower_bound).
  set ε : ℝ := Real.cos (Real.pi * (1 / 2 - 1 / 96)) * Real.cos (Real.pi * (83 / 192)) * (2 / 3)
  have hε_pos : 0 < ε := by
    have h0 : 0 < Real.cos (Real.pi * (1 / 2 - 1 / 96)) := Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have h1 : 0 < Real.cos (Real.pi * (83 / 192)) := Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    positivity
  have hbound : ∀ k, ∀ x ∈ D k, |(x : ℝ)| / |(p k : ℝ)| ≤ 1 := fun k x hx ↦ by
    rw [hD_eq k] at hx
    have hpk_pos : (0 : ℝ) < (p k : ℝ) := by
      exact_mod_cast (show (0 : ℤ) < p k by linarith [hp k])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp
    · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hpk_pos,
        div_le_one hpk_pos]
      exact_mod_cast (hd_lt k).le
  have hsp : IsSpectralPair (moranMeasure p D) (towerSpectrum p L) := by
    refine isSpectralPair_towerSpectrum_of_tail_lower_bound hH hL0 zero_le_one hbound hnk_strict
      hε_pos (by norm_num : (0 : ℝ) < 1 / 96) fun r ξ hξ lam hlam ↦ ?_
    set n := nk r
    have hhp2 : ∀ k, 2 ≤ |p k| := hp_abs_ge_two_of_one_lt hp
    have hDne : ∀ k, (D k).Nonempty := fun k ↦ by rw [hD_eq k]; simp
    have ht := (tendsto_prod_maskPoly_moranTail hhp2 hDne zero_le_one hbound n (ξ + (lam : ℝ))).norm
    have hlam_bd : |(lam : ℝ) / (scaleProd p (n + 1) : ℝ)| ≤ 27 / 64 := by
      have h2 := (hphase n lam hlam).2.1 r rfl
      have hσ_abs : |((s (n - 1) : ℤ) : ℝ)| = 1 := by
        rcases Nat.even_or_odd (n - 1) with h | h <;> simp [s, h.neg_one_pow]
      rw [← one_mul |(lam : ℝ) / (scaleProd p (n + 1) : ℝ)|, ← hσ_abs, ← abs_mul, abs_le]
      exact ⟨by linarith [h2.1], h2.2⟩
    have hm0 : ∃ m : ℤ, |(d n : ℝ) * (ξ + (lam : ℝ)) / (scaleProd p (n + 1) : ℝ) - (m : ℝ)| ≤
        1 / 2 - 1 / 96 := by
      have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel (hnk_ge1 r)).symm
      have hlam_s : lam ∈ towerSpectrumFinset p L ((n - 1) + 1) := by rwa [← hn_eq]
      rw [towerSpectrumFinset_succ, Finset.mem_biUnion] at hlam_s
      rcases hlam_s with ⟨lam', hlam', he⟩
      rcases Finset.mem_image.mp he with ⟨e, heL, rfl⟩
      exact (hstep_nk r lam' e ((hphase (n - 1) lam' hlam').1 (hnk_disj_prev r)) heL).2 ξ hξ
    refine ge_of_tendsto' ht fun m ↦ ?_
    rw [norm_prod]
    exact t3_tail_prod_ge hp hd_pos hd_lt hD_eq hξ hlam_bd hm0 m
  refine ⟨⋃ n : ℕ, (towerSpectrumFinset p L n : Set ℤ), ?_⟩
  rwa [Set.image_iUnion, ← towerSpectrum_def]

end PureT3

/-- Self-contained proof of He–He (2017), Theorems 1.1 & 1.3: every pure **(T3)** Moran measure
admits an integer spectrum $\Lambda \subseteq \mathbb{Z}$. -/
theorem exists_int_spectrum_of_satisfiesT3 {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 1 < p k) (hT3 : ∀ k, SatisfiesT3 (p k) (D k)) :
    ∃ Λ : Set ℤ, IsSpectralPair (moranMeasure p D) ((fun m : ℤ ↦ vec1 (m : ℝ)) '' Λ) := by
  by_cases hinf : {k : ℕ | 4 ≤ p k}.Infinite
  · exact exists_int_spectrum_of_satisfiesT3_infinite hp hT3 hinf
  · have hfin : {k : ℕ | 4 ≤ p k}.Finite := Set.not_infinite.mp hinf
    let M : ℕ := hfin.toFinset.sup id + 1
    have hlt4 : ∀ k ≥ M, p k < 4 := fun k hk ↦ by
      by_contra hge
      push Not at hge
      have hmem : k ∈ hfin.toFinset := hfin.mem_toFinset.mpr hge
      have hle : k ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
      omega
    have htail_complete : ∀ k : ℕ,
        D (M + k) = (Finset.range (p (M + k)).toNat).image Int.ofNat := fun k ↦ by
      have hp_lt := hlt4 (M + k) (Nat.le_add_right M k)
      have hp_gt := hp (M + k)
      have h2dvd := (hT3 (M + k)).card_eq.2
      have hp2 : p (M + k) = 2 := by
        rcases h2dvd with ⟨q, hq⟩; omega
      obtain ⟨d, hd_pos, hd_lt, hD_eq, _⟩ := t3_data (hT3 (M + k))
      have hd1 : d = 1 := by omega
      rw [hD_eq, hd1, hp2]
      decide
    have htail_eq :
        moranMeasure (fun k ↦ p (M + k)) (fun k ↦ D (M + k)) = volume.restrict (unitCube 1) :=
      moranMeasure_eq_restrict_unitCube_of_complete_digits (fun k ↦ hp (M + k)) htail_complete
    have htail_sp :
        IsSpectralPair (moranMeasure (fun k ↦ p (M + k)) (fun k ↦ D (M + k)))
          ((fun m : ℤ ↦ vec1 (m : ℝ)) '' Set.univ) := by
      rw [htail_eq, ← range_zLatticeVec_one]
      exact isSpectralPair_restrict_unitCube 1
    let L : ℕ → Finset ℤ := fun k ↦ {0, 1 * (p k / (2 ^ (1 + twoPowVal (D k)) : ℤ))}
    have hH : ∀ k, IsHadamardTriple (mat1 (p k)) (finset1 (D k)) (finset1 (L k)) := fun k ↦
      isHadamardTriple_t3_odd (hT3 k) odd_one
    have hL₀ : IsSpectralPair (moranPartial p D M)
        ((fun m : ℤ ↦ vec1 (m : ℝ)) '' (towerSpectrumFinset p L M : Set ℤ)) :=
      isSpectralPair_moranPartial_towerSpectrumFinset hH M
    have hp2 : ∀ k, 2 ≤ |p k| := hp_abs_ge_two_of_one_lt hp
    have hDne : ∀ k, (D k).Nonempty := fun k ↦
      Finset.card_pos.mp (by rw [(hT3 k).card_eq.1]; norm_num)
    have hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ 1 := fun k d hd ↦ by
      obtain ⟨d₀, _, hd₀_lt, hD_eq, _⟩ := t3_data (hT3 k)
      rw [hD_eq] at hd
      have hpk_pos : (0 : ℝ) < (p k : ℝ) := by
        exact_mod_cast (show (0 : ℤ) < p k by linarith [hp k])
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · simp
      · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hpk_pos,
          div_le_one hpk_pos]
        exact_mod_cast hd₀_lt.le
    exact ⟨_, isSpectralPair_moranMeasure_glue_int hp2 hDne zero_le_one hbound M hL₀ htail_sp⟩

/-! ### 5. Proposition 3.7 (`\label{pro 5.3}`, Case 2) -/

/-- Proposition 3.7 (`\label{pro 5.3}`, integer-spectrum form): under **(T1)–(T3)**, if only
finitely many digit sets have cardinality $\ge 3$, then `moranMeasure p D` admits an integer
spectrum $\Lambda \subseteq \mathbb{Z}$. -/
theorem exists_int_spectrum_of_finite_card_ge_three {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hT : SatisfiesT123 p D) (hfin : {n : ℕ | 3 ≤ (D n).card}.Finite) :
    ∃ Λ : Set ℤ, IsSpectralPair (moranMeasure p D) ((fun m : ℤ ↦ vec1 (m : ℝ)) '' Λ) := by
  let N : ℕ := hfin.toFinset.sup id + 1
  have hT3_tail : ∀ k : ℕ, SatisfiesT3 (p (N + k)) (D (N + k)) := fun k ↦ by
    have hlt3 : (D (N + k)).card < 3 := by
      by_contra hge
      push Not at hge
      have hmem : N + k ∈ hfin.toFinset := hfin.mem_toFinset.mpr hge
      have hle : N + k ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
      omega
    rcases hT.step (N + k) with h1 | h2 | h3
    · have := h1.card_eq.1; omega
    · have := h2.card_eq.1; omega
    · exact h3
  obtain ⟨Λ', hΛ'⟩ := exists_int_spectrum_of_satisfiesT3 (fun k ↦ hT.one_lt_p (N + k)) hT3_tail
  have hL₀ := isSpectralPair_moranPartial_paperLambdaFinset hT (fun _ ↦ Or.inl rfl) N
  have hp2 : ∀ k, 2 ≤ |p k| := hp_abs_ge_two_of_one_lt hT.one_lt_p
  have hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ 1 := fun k d hd ↦ by
    have ⟨hd0, hdp⟩ := hT.digit_mem_bounds k hd
    have hp0 : (0 : ℝ) < (p k : ℝ) := by
      exact_mod_cast (show (0 : ℤ) < p k by linarith [hT.one_lt_p k])
    rwa [abs_of_nonneg (by exact_mod_cast hd0), abs_of_pos hp0]
  exact ⟨_, isSpectralPair_moranMeasure_glue_int hp2 hT.nonempty zero_le_one hbound N hL₀ hΛ'⟩

/-- Proposition 3.7: under **(T1)–(T3)**, if only finitely many digit sets
have cardinality $\ge 3$, then `moranMeasure p D` is a spectral measure. -/
theorem isSpectralMeasure_of_finite_card_ge_three {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hT : SatisfiesT123 p D) (hfin : {n : ℕ | 3 ≤ (D n).card}.Finite) :
    IsSpectralMeasure (moranMeasure p D) := by
  obtain ⟨Λ, hΛ⟩ := exists_int_spectrum_of_finite_card_ge_three hT hfin
  exact (isSpectralMeasure_iff _).mpr ⟨_, hΛ⟩

end Papers.arxiv_2404_18690
