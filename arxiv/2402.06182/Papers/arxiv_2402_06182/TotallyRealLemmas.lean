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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2402_06182.PisotDensity
public import Papers.arxiv_2402_06182.SalemLemmas

import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import TauCeti.NumberTheory.Real.GoldenRatio

/-!
# Totally Real Field Pisot Lower Bounds and Conjugate Density

This module formalizes Section 3, Lemma 3.4(i)--(ii), of Toufik Zaïmi, *On the distances between
Pisot numbers generating the same number field* (`arXiv:2402.06182v1`):
- `pisotFieldSet_sq_gt_two_pow_of_totallyReal` and `pisotFieldSet_gt_two_pow_of_totallyReal`: the
  norm-based lower bound $\theta^2 > 2^{d - 1}$ (equivalently $\theta > 2^{(d - 1)/2}$) for any
  Pisot number $\theta \in \wp_K$ of a totally real number field $K$ of degree $d$.
- `lemma_3_4_i_pisot_gt_two`: every $\theta \in \wp_K$ for a totally real field $K$ of degree
  $d \ge 2$ satisfies $\theta > 2$ (and hence $\theta \in T_K$ is a degree-$d$ Salem trace
  number), except for the unique exception $\theta = (1 + \sqrt{5})/2$ when $K \cong
  \mathbb{Q}(\sqrt{5})$.
- `exists_salemTrace_primitive_of_totallyReal`: existence of a Salem trace number generating $K$
  over $\mathbb{Q}$.
- `lemma_3_4_ii_pisot_conjugates_dense`, `lemma_3_4_ii_pisot_conjugates_dense_infinite`, and
  `lemma_3_4_ii_pisotSeq_tendsto`: density of the non-identity conjugate vectors
  $(\sigma_2(\theta), \dots, \sigma_d(\theta))$ for $\theta \in \wp_K$ in $[-1, 1]^{d - 1}$,
  proved via a Salem lift $\beta = \tau + \tau^{-1}$, integer trace polynomials
  $P_n(\tau + \tau^{-1}) = \tau^n + \tau^{-n}$, and Lemma 3.3.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2402.06182».mem_pisotFieldSet_iff_totallyReal`
- `Papers.«arxiv-2402.06182».pisotFieldSet_sq_gt_two_pow_of_totallyReal`
- `Papers.«arxiv-2402.06182».pisotFieldSet_gt_two_pow_of_totallyReal`
- `Papers.«arxiv-2402.06182».lemma_3_4_i_pisot_gt_two`
- `Papers.«arxiv-2402.06182».exists_salemTrace_primitive_of_totallyReal`
- `Papers.«arxiv-2402.06182».lemma_3_4_ii_pisot_conjugates_dense`
- `Papers.«arxiv-2402.06182».lemma_3_4_ii_pisot_conjugates_dense_infinite`
- `Papers.«arxiv-2402.06182».lemma_3_4_ii_pisotSeq_tendsto`

## Source correspondence

- `main.tex` (`arXiv:2402.06182v1`, Section 3, lines 637--685):
  Lemma 3.4(i)--(ii).
-/

namespace Papers.arxiv_2402_06182

open Polynomial NumberField
open scoped IntermediateField

public section

section TotallyRealPisotAPI

/-- Real-embedding characterization of `pisotFieldSet K` for a totally real number field `K`. -/
theorem mem_pisotFieldSet_iff_totallyReal {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] {θ : ℝ} :
    θ ∈ pisotFieldSet K ↔
      ∃ a : 𝓞 K, algebraMap K ℝ (a : K) = θ ∧ 1 < θ ∧
        ∀ σ : K →+* ℝ, σ ≠ algebraMap K ℝ → |σ (a : K)| < 1 := by
  constructor
  · intro hθ
    obtain ⟨_, a, rfl, _⟩ := id hθ
    have hθ' := (algebraMap_mem_pisotFieldSet_iff a).mp hθ
    refine ⟨⟨a, hθ'.1⟩, rfl, hθ'.2.1, fun σ hσ ↦ ?_⟩
    have hσc : Complex.ofRealHom.comp σ ≠ identityEmbedding K := fun heq ↦ by
      apply hσ
      ext x
      exact Complex.ofReal_injective (RingHom.congr_fun heq x)
    have hlt := hθ'.2.2 (Complex.ofRealHom.comp σ) hσc
    exact (by simpa [Complex.norm_real, Real.norm_eq_abs] using hlt : |σ a| < 1)
  · rintro ⟨a, rfl, hgt, hσ⟩
    refine (primitive_of_pisot_embedding a hgt fun φ hφ ↦ ?_).2
    have hreal : ComplexEmbedding.IsReal φ := NumberField.IsTotallyReal.complexEmbedding_isReal φ
    let σ : K →+* ℝ := ComplexEmbedding.IsReal.embedding hreal
    have hσ_eq : Complex.ofRealHom.comp σ = φ := by ext x; simp [σ]
    have hσ_ne : σ ≠ algebraMap K ℝ := fun heq ↦ by
      apply hφ
      rw [← hσ_eq, heq, identityEmbedding_def]
    have hφa : φ (a : K) = ((σ (a : K) : ℝ) : ℂ) := by rw [← hσ_eq]; rfl
    rw [hφa, Complex.norm_real, Real.norm_eq_abs]
    exact hσ σ hσ_ne

/-- Every non-identity real embedding sends an algebraic integer realizing `θ ∈ pisotFieldSet K`
into the open interval `(-1, 1)`. -/
theorem abs_embedding_lt_one_of_mem_pisotFieldSet {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] {θ : ℝ} (hθ : θ ∈ pisotFieldSet K) {a : K}
    (ha : algebraMap K ℝ a = θ) {σ : K →+* ℝ} (hσ : σ ≠ algebraMap K ℝ) :
    |σ a| < 1 := by
  rw [mem_pisotFieldSet_iff_totallyReal] at hθ
  obtain ⟨b, hb, _, hlt⟩ := hθ
  have hba : (b : K) = a := (RingHom.injective (algebraMap K ℝ)) (hb.trans ha.symm)
  rw [← hba]
  exact hlt σ hσ

end TotallyRealPisotAPI

section LowerBound

private lemma card_infinitePlace_eq_finrank {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] :
    Fintype.card (InfinitePlace K) = Module.finrank ℚ K := by
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero,
    NumberField.IsTotallyReal.finrank]

/-- Norm-based quadratic lower bound for a Pisot number generating a totally real number field
`K`: `2 ^ (d - 1) < θ ^ 2`, where `d = Module.finrank ℚ K`. -/
theorem pisotFieldSet_sq_gt_two_pow_of_totallyReal {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] {θ : ℝ} (hθ : θ ∈ pisotFieldSet K) :
    (2 : ℝ) ^ (Module.finrank ℚ K - 1) < θ ^ 2 := by
  classical
  obtain ⟨a, ha, hθ_gt, hσ⟩ := mem_pisotFieldSet_iff_totallyReal.mp hθ
  let z : 𝓞 K := a ^ 2 * (a ^ 2 - 1)
  have hz_real : algebraMap K ℝ (z : K) = θ ^ 2 * (θ ^ 2 - 1) := by
    have hcoe : (z : K) = (a : K) ^ 2 * ((a : K) ^ 2 - 1) := by
      simp [z]
    rw [hcoe, map_mul, map_sub, map_pow, map_one, ha]
  have hθ_sq_gt : 1 < θ ^ 2 := by nlinarith
  have hz_pos : 0 < θ ^ 2 * (θ ^ 2 - 1) := mul_pos (by linarith) (by linarith)
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    have h0K : (z : K) = 0 := by simp [h0]
    rw [h0K, map_zero] at hz_real
    linarith
  have hnorm_ge : (1 : ℝ) ≤ |((Algebra.norm ℚ (z : K) : ℚ) : ℝ)| := by
    rw [← Rat.cast_abs, ← Algebra.coe_norm_int, ← Int.cast_abs, ← Int.cast_one, Rat.cast_intCast,
      Int.cast_le]
    exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hz_ne)
  have hprod_norm :
      ∏ w : InfinitePlace K, w (z : K) = |((Algebra.norm ℚ (z : K) : ℚ) : ℝ)| := by
    have h := InfinitePlace.prod_eq_abs_norm (z : K)
    rw [Rat.cast_abs] at h
    have heq : ∏ w : InfinitePlace K, w (z : K) =
        ∏ w : InfinitePlace K, w (z : K) ^ InfinitePlace.mult w :=
      Finset.prod_congr rfl fun w _ ↦ by rw [NumberField.IsTotallyReal.mult_eq w, pow_one]
    exact heq.trans h
  let w₀ : InfinitePlace K := InfinitePlace.mk (identityEmbedding K)
  have hw₀_val : w₀ (z : K) = θ ^ 2 * (θ ^ 2 - 1) := by
    rw [InfinitePlace.apply, identityEmbedding_apply, Complex.norm_real, Real.norm_eq_abs,
      hz_real, abs_of_pos hz_pos]
  have hprod_split :
      ∏ w : InfinitePlace K, w (z : K) =
        w₀ (z : K) * ∏ w ∈ Finset.univ.erase w₀, w (z : K) :=
    (Finset.mul_prod_erase Finset.univ (fun w ↦ w (z : K)) (Finset.mem_univ w₀)).symm
  have hfactor_le :
      ∀ w ∈ Finset.univ.erase w₀, w (z : K) ≤ (1 / 4 : ℝ) := by
    intro w hw
    have hw_ne : w ≠ w₀ := Finset.ne_of_mem_erase hw
    have hw_real : w.IsReal := NumberField.IsTotallyReal.isReal w
    let σ : K →+* ℝ := w.embedding_of_isReal hw_real
    have hσ_ne : σ ≠ algebraMap K ℝ := fun heq ↦ by
      apply hw_ne
      have hφ : w.embedding = identityEmbedding K := by
        ext x
        have hσx : σ x = algebraMap K ℝ x := congrArg (fun f : K →+* ℝ ↦ f x) heq
        rw [← InfinitePlace.embedding_of_isReal_apply hw_real x]
        change ((σ x : ℝ) : ℂ) = _
        rw [hσx, identityEmbedding_apply]
      rw [← InfinitePlace.mk_embedding w, hφ]
    have hσa_lt : |σ (a : K)| < 1 := hσ σ hσ_ne
    have hσa_sq_lt : (σ (a : K)) ^ 2 < 1 := by
      have ⟨hlo, hhi⟩ := abs_lt.mp hσa_lt
      nlinarith
    have hwz : w (z : K) = (σ (a : K)) ^ 2 * (1 - (σ (a : K)) ^ 2) := by
      rw [← InfinitePlace.norm_embedding_of_isReal hw_real]
      have hcoe : (z : K) = (a : K) ^ 2 * ((a : K) ^ 2 - 1) := by simp [z]
      rw [hcoe, map_mul, map_sub, map_pow, map_one, Real.norm_eq_abs]
      have hnonpos : (σ (a : K)) ^ 2 * ((σ (a : K)) ^ 2 - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
      rw [abs_of_nonpos hnonpos]
      ring
    rw [hwz]
    nlinarith [sq_nonneg ((σ (a : K)) ^ 2 - 1 / 2)]
  have hcard_erase : (Finset.univ.erase w₀).card = Module.finrank ℚ K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ,
      card_infinitePlace_eq_finrank]
  have hprod_erase_le :
      ∏ w ∈ Finset.univ.erase w₀, w (z : K) ≤ (1 / 4 : ℝ) ^ (Module.finrank ℚ K - 1) := by
    calc ∏ w ∈ Finset.univ.erase w₀, w (z : K)
        ≤ ∏ _w ∈ Finset.univ.erase w₀, (1 / 4 : ℝ) :=
            Finset.prod_le_prod₀ (fun w _ ↦ apply_nonneg w (z : K)) hfactor_le
      _ = (1 / 4 : ℝ) ^ (Finset.univ.erase w₀).card := Finset.prod_const (1 / 4 : ℝ)
      _ = (1 / 4 : ℝ) ^ (Module.finrank ℚ K - 1) := by rw [hcard_erase]
  have hge_one :
      (1 : ℝ) ≤ θ ^ 2 * (θ ^ 2 - 1) * (1 / 4 : ℝ) ^ (Module.finrank ℚ K - 1) := by
    have hprod_le :
        ∏ w : InfinitePlace K, w (z : K) ≤
          θ ^ 2 * (θ ^ 2 - 1) * (1 / 4 : ℝ) ^ (Module.finrank ℚ K - 1) := by
      rw [hprod_split, hw₀_val]
      exact mul_le_mul_of_nonneg_left hprod_erase_le hz_pos.le
    exact hnorm_ge.trans (hprod_norm ▸ hprod_le)
  have hpow_four :
      (4 : ℝ) ^ (Module.finrank ℚ K - 1) ≤ θ ^ 2 * (θ ^ 2 - 1) := by
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ (Module.finrank ℚ K - 1) := by positivity
    have hcancel :
        (1 / 4 : ℝ) ^ (Module.finrank ℚ K - 1) * (4 : ℝ) ^ (Module.finrank ℚ K - 1) = 1 := by
      rw [← mul_pow]
      norm_num
    have hmul := mul_le_mul_of_nonneg_right hge_one h4_pos.le
    rw [one_mul, mul_assoc, hcancel, mul_one] at hmul
    exact hmul
  by_contra! hle
  have hmul_le :
      θ ^ 2 * (θ ^ 2 - 1) ≤
        (2 : ℝ) ^ (Module.finrank ℚ K - 1) * ((2 : ℝ) ^ (Module.finrank ℚ K - 1) - 1) :=
    mul_le_mul hle (by linarith) (by linarith) (by positivity)
  have hpow_two_sq :
      (2 : ℝ) ^ (Module.finrank ℚ K - 1) * (2 : ℝ) ^ (Module.finrank ℚ K - 1) =
        (4 : ℝ) ^ (Module.finrank ℚ K - 1) := by
    rw [← mul_pow]
    norm_num
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (Module.finrank ℚ K - 1) := by positivity
  nlinarith

/-- Lower bound `2 ^ ((d - 1) / 2) < θ` for a Pisot number `θ ∈ pisotFieldSet K` of a totally
real number field `K` of degree `d`. -/
theorem pisotFieldSet_gt_two_pow_of_totallyReal {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] {θ : ℝ} (hθ : θ ∈ pisotFieldSet K) :
    (2 : ℝ) ^ (((Module.finrank ℚ K : ℝ) - 1) / 2) < θ := by
  have hsq := pisotFieldSet_sq_gt_two_pow_of_totallyReal hθ
  have hpos_lhs : 0 < (2 : ℝ) ^ (((Module.finrank ℚ K : ℝ) - 1) / 2) :=
    Real.rpow_pos_of_pos two_pos _
  have hpos_θ : 0 < θ := pos_of_mem_pisotFieldSet hθ
  have hlhs_sq :
      ((2 : ℝ) ^ (((Module.finrank ℚ K : ℝ) - 1) / 2)) ^ 2 =
        (2 : ℝ) ^ (Module.finrank ℚ K - 1) := by
    have hd1 : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (((Module.finrank ℚ K : ℝ) - 1) / 2)) 2,
      ← Real.rpow_mul zero_le_two]
    have hexp :
        (((Module.finrank ℚ K : ℝ) - 1) / 2) * (2 : ℕ) = ((Module.finrank ℚ K - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hd1]
      push_cast
      ring
    rw [hexp, Real.rpow_natCast]
  nlinarith

end LowerBound

section Lemma3_4_i

/-- Minimal polynomial of the golden ratio over `ℚ` is `X ^ 2 - X - 1`. -/
theorem minpoly_rat_goldenRatio :
    minpoly ℚ Real.goldenRatio = X ^ 2 - X - 1 := by
  let p : ℚ[X] := X ^ 2 - X - 1
  have hp_monic : p.Monic := by
    dsimp only [p]
    monicity!
  have hp_aeval : aeval Real.goldenRatio p = 0 := by
    dsimp only [p]
    simp [Real.goldenRatio_sq]
  have hint : IsIntegral ℚ Real.goldenRatio :=
    TauCeti.isPisot_goldenRatio.isIntegral.tower_top
  have hdvd : minpoly ℚ Real.goldenRatio ∣ p := minpoly.dvd ℚ Real.goldenRatio hp_aeval
  have hdeg_pos : 0 < (minpoly ℚ Real.goldenRatio).natDegree := minpoly.natDegree_pos hint
  have hdeg_le : (minpoly ℚ Real.goldenRatio).natDegree ≤ p.natDegree :=
    natDegree_le_of_dvd hdvd hp_monic.ne_zero
  have hp_deg : p.natDegree = 2 := by
    dsimp only [p]
    compute_degree!
  have hdeg_ne_one : (minpoly ℚ Real.goldenRatio).natDegree ≠ 1 := by
    intro h1
    have hq_monic := minpoly.monic hint
    have hq_eq : minpoly ℚ Real.goldenRatio = X + C ((minpoly ℚ Real.goldenRatio).coeff 0) :=
      hq_monic.eq_X_add_C h1
    have hev := minpoly.aeval ℚ Real.goldenRatio
    rw [hq_eq, map_add, aeval_X, aeval_C, eq_ratCast] at hev
    have hrat : ((-((minpoly ℚ Real.goldenRatio).coeff 0) : ℚ) : ℝ) = Real.goldenRatio := by
      push_cast
      linarith
    exact Real.goldenRatio_irrational.ne_rat (-((minpoly ℚ Real.goldenRatio).coeff 0)) hrat.symm
  have hdeg_two : (minpoly ℚ Real.goldenRatio).natDegree = 2 := by omega
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hp_monic hdvd
    (by rw [hp_deg, hdeg_two])).symm

/-- Minimal polynomial of the golden ratio over `ℤ` is `X ^ 2 - X - 1`. -/
theorem minpoly_int_goldenRatio :
    minpoly ℤ Real.goldenRatio = X ^ 2 - X - 1 := by
  have hint := TauCeti.isPisot_goldenRatio.isIntegral
  have hrat := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  rw [minpoly_rat_goldenRatio] at hrat
  have hmap :
      ((X ^ 2 - X - 1 : ℤ[X]).map (algebraMap ℤ ℚ)) = (X ^ 2 - X - 1 : ℚ[X]) := by
    simp
  rw [← hmap] at hrat
  exact Polynomial.map_injective (algebraMap ℤ ℚ)
    (FaithfulSMul.algebraMap_injective ℤ ℚ) hrat.symm

private lemma quadratic_pisot_le_two_eq_goldenRatio {θ : ℝ} (hθ : TauCeti.IsPisot θ)
    (hdeg : (minpoly ℚ θ).natDegree = 2) (hle : θ ≤ 2) :
    θ = (1 + Real.sqrt 5) / 2 ∧ minpoly ℚ θ = X ^ 2 - X - 1 := by
  have hint : IsIntegral ℤ θ := hθ.isIntegral
  let p : ℤ[X] := minpoly ℤ θ
  have hp_monic : p.Monic := minpoly.monic hint
  have hp_deg : p.natDegree = 2 := by
    dsimp only [p]
    rw [← hint.natDegree_minpoly_rat_eq, hdeg]
  have hp_form : p = C 1 * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
    have hdeg_le : p.degree ≤ 2 := natDegree_le_iff_degree_le.mp hp_deg.le
    have hq := Polynomial.eq_quadratic_of_degree_le_two hdeg_le
    have hc2 : p.coeff 2 = 1 := by
      rw [← hp_deg]
      exact hp_monic.leadingCoeff
    rw [hc2] at hq
    exact hq
  have hp_rat : minpoly ℚ θ = p.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hnodup : (p.aroots ℂ).Nodup := by
    have hirr : Irreducible (minpoly ℚ θ) := minpoly.irreducible hint.tower_top
    have hsep := hirr.separable
    have hnd : ((minpoly ℚ θ).aroots ℂ).Nodup := nodup_roots hsep.map
    rwa [hp_rat, aroots_map] at hnd
  have hcard : (p.aroots ℂ).card = 2 := by
    rw [aroots_def, ← Splits.natDegree_eq_card_roots (IsAlgClosed.splits _),
      hp_monic.natDegree_map, hp_deg]
  have hθ_mem : (θ : ℂ) ∈ p.aroots ℂ := by
    rw [mem_aroots]
    refine ⟨hp_monic.ne_zero, ?_⟩
    simpa [aeval_def, Polynomial.aeval_algebraMap_apply] using
      congrArg (algebraMap ℝ ℂ) (minpoly.aeval ℤ θ)
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hθ_mem
  have hs_card : s.card = 1 := by
    have h1 := congrArg Multiset.card hs
    rw [hcard, Multiset.card_cons] at h1
    omega
  obtain ⟨γ, rfl⟩ := Multiset.card_eq_one.mp hs_card
  have haroots_pair : p.aroots ℂ = {(θ : ℂ), γ} := by
    rw [hs]
    rfl
  rw [hp_form] at haroots_pair
  have hsumC : ((p.coeff 1 : ℤ) : ℂ) = -(1 : ℂ) * ((θ : ℂ) + γ) := by
    simpa using Polynomial.eq_neg_mul_add_of_aroots_quadratic_eq_pair haroots_pair
  have hprodC : ((p.coeff 0 : ℤ) : ℂ) = (1 : ℂ) * (θ : ℂ) * γ := by
    simpa using Polynomial.eq_mul_mul_of_aroots_quadratic_eq_pair haroots_pair
  let β : ℝ := -(p.coeff 1 : ℝ) - θ
  have hγ_eq : γ = (β : ℂ) := by
    have h1 : γ = -((p.coeff 1 : ℤ) : ℂ) - (θ : ℂ) := by rw [hsumC]; ring
    rw [h1]
    push_cast [β]
    ring
  rw [hγ_eq] at haroots_pair hsumC hprodC
  have hβ_ne : β ≠ θ := by
    intro heq
    have hnd : ({(θ : ℂ), (β : ℂ)} : Multiset ℂ).Nodup := by
      rwa [hs, hγ_eq] at hnodup
    have hnot : (θ : ℂ) ∉ ({(β : ℂ)} : Multiset ℂ) := (Multiset.nodup_cons.mp hnd).1
    apply hnot
    rw [Multiset.mem_singleton, heq]
  have hβ_mem : (β : ℂ) ∈ p.aroots ℂ := by
    rw [hp_form, haroots_pair]
    simp
  have hβ_lt : |β| < 1 := by
    have hneC : (β : ℂ) ≠ (θ : ℂ) := fun h ↦ hβ_ne (Complex.ofReal_injective h)
    have hlt := hθ.norm_lt_one hβ_mem hneC
    simpa [Complex.norm_real, Real.norm_eq_abs] using hlt
  have hsumR : θ + β = -(p.coeff 1 : ℝ) := Complex.ofReal_injective <| by
    push_cast
    rw [hsumC]
    ring
  have hprodR : θ * β = (p.coeff 0 : ℝ) := Complex.ofReal_injective <| by
    push_cast
    rw [hprodC]
    ring
  have hθ_gt : 1 < θ := hθ.one_lt
  have hc0_bounds : -2 < (p.coeff 0 : ℝ) ∧ (p.coeff 0 : ℝ) < 2 := by
    have h1 : -1 < β ∧ β < 1 := abs_lt.mp hβ_lt
    constructor <;> nlinarith
  have hc0_int_bounds : -2 < p.coeff 0 ∧ p.coeff 0 < 2 := by
    exact_mod_cast hc0_bounds
  have hc0_ne_zero : p.coeff 0 ≠ 0 := by
    intro hc0
    rw [hc0, Int.cast_zero] at hprodR
    have hβ0 : β = 0 := (mul_eq_zero.mp hprodR).resolve_left (zero_lt_one.trans hθ_gt).ne'
    rw [hβ0, add_zero] at hsumR
    have hev : aeval θ (X - C ((-p.coeff 1 : ℤ) : ℚ)) = 0 := by
      simp [hsumR]
    have hdvd : minpoly ℚ θ ∣ X - C ((-p.coeff 1 : ℤ) : ℚ) := minpoly.dvd ℚ θ hev
    have hle1 : (minpoly ℚ θ).natDegree ≤ 1 := by
      calc (minpoly ℚ θ).natDegree
          ≤ (X - C ((-p.coeff 1 : ℤ) : ℚ)).natDegree :=
              natDegree_le_of_dvd hdvd (X_sub_C_ne_zero _)
        _ = 1 := natDegree_X_sub_C _
    omega
  have hc0_cases : p.coeff 0 = 1 ∨ p.coeff 0 = -1 := by omega
  have hc1_bounds : 0 < -(p.coeff 1 : ℝ) ∧ -(p.coeff 1 : ℝ) < 3 := by
    have h1 : -1 < β ∧ β < 1 := abs_lt.mp hβ_lt
    constructor <;> linarith
  have hc1_int_bounds : -3 < p.coeff 1 ∧ p.coeff 1 < 0 := by
    have h0 : (0 : ℤ) < -p.coeff 1 := by exact_mod_cast hc1_bounds.1
    have h3 : -p.coeff 1 < (3 : ℤ) := by exact_mod_cast hc1_bounds.2
    omega
  have hc1_cases : p.coeff 1 = -1 ∨ p.coeff 1 = -2 := by omega
  have hθ_eval : θ ^ 2 + (p.coeff 1 : ℝ) * θ + (p.coeff 0 : ℝ) = 0 := by
    have hev := minpoly.aeval ℤ θ
    change aeval θ p = 0 at hev
    rw [hp_form] at hev
    simpa [aeval_add, aeval_mul, map_pow, aeval_X, aeval_C] using hev
  rcases hc1_cases with hc1 | hc1 <;> rcases hc0_cases with hc0 | hc0
  · exfalso
    rw [hc1] at hsumR
    rw [hc0] at hprodR
    norm_num at hsumR hprodR
    nlinarith [sq_nonneg (θ - β)]
  · have hθ_sq : (2 * θ - 1) ^ 2 = 5 := by
      rw [hc1, hc0] at hθ_eval
      norm_num at hθ_eval
      nlinarith
    have h2θ_pos : 0 ≤ 2 * θ - 1 := by linarith
    have hsqrt : 2 * θ - 1 = Real.sqrt 5 := by
      rw [← Real.sqrt_sq h2θ_pos, hθ_sq]
    have hθ_eq : θ = (1 + Real.sqrt 5) / 2 := by linarith
    refine ⟨hθ_eq, ?_⟩
    rw [hθ_eq]
    exact minpoly_rat_goldenRatio
  · exfalso
    rw [hc1] at hsumR
    rw [hc0] at hprodR
    norm_num at hsumR hprodR
    have hdiff_sq : (θ - β) ^ 2 = 0 := by nlinarith
    exact hβ_ne (by nlinarith [sq_eq_zero_iff.mp hdiff_sq])
  · exfalso
    rw [hc1, hc0] at hθ_eval
    norm_num at hθ_eval
    nlinarith [sq_nonneg (θ - 1)]

/-- Every Pisot number `θ ∈ pisotFieldSet K` of a totally real number field `K` of degree
`d ≥ 2` satisfies `2 < θ` (and hence is a degree-`d` Salem trace number in `salemTraceSet K`),
except when `θ = (1 + √5) / 2` with minimal polynomial `X ^ 2 - X - 1` and
`Module.finrank ℚ K = 2`. -/
theorem lemma_3_4_i_pisot_gt_two {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K)
    {θ : ℝ} (hθ : θ ∈ pisotFieldSet K) :
    (2 < θ ∧ IsSalemTrace θ ∧ (minpoly ℚ θ).natDegree = Module.finrank ℚ K ∧
      θ ∈ salemTraceSet K) ∨
      (θ = (1 + Real.sqrt 5) / 2 ∧ minpoly ℚ θ = X ^ 2 - X - 1 ∧
        Module.finrank ℚ K = 2) := by
  by_cases hgt : 2 < θ
  · left
    obtain ⟨a, ha, _, hσ⟩ := mem_pisotFieldSet_iff_totallyReal.mp hθ
    have hgt_a : 2 < algebraMap K ℝ (a : K) := ha.symm ▸ hgt
    have hσ_lt : ∀ σ : K →+* ℝ, σ ≠ algebraMap K ℝ → |σ (a : K)| < 2 :=
      fun σ hσne ↦ (hσ σ hσne).trans one_lt_two
    have hs := IsSalemTrace.of_real_field hd hgt_a hσ_lt
    rw [ha] at hs
    have hdeg := (mem_pisotFieldSet_iff_natDegree.mp hθ).2.2
    have hT : θ ∈ salemTraceSet K :=
      (mem_salemTraceSet_iff_isSalemTrace hd).mpr ⟨hs.1, (a : K), ha, hs.2⟩
    exact ⟨hgt, hs.1, hdeg, hT⟩
  · right
    have hle : θ ≤ 2 := le_of_not_gt hgt
    have hsq_gt := pisotFieldSet_sq_gt_two_pow_of_totallyReal hθ
    have hθ_pos : 0 < θ := pos_of_mem_pisotFieldSet hθ
    have hsq_le : θ ^ 2 ≤ (2 : ℝ) ^ 2 := by nlinarith
    have hpow_lt : (2 : ℝ) ^ (Module.finrank ℚ K - 1) < (2 : ℝ) ^ 2 := hsq_gt.trans_le hsq_le
    have hpow_ltN : 2 ^ (Module.finrank ℚ K - 1) < 2 ^ 2 := by exact_mod_cast hpow_lt
    have hexp_lt : Module.finrank ℚ K - 1 < 2 :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_ltN
    have hd2 : Module.finrank ℚ K = 2 := by omega
    obtain ⟨hθ_pisot, _, hdeg⟩ := mem_pisotFieldSet_iff_natDegree.mp hθ
    rw [hd2] at hdeg
    obtain ⟨hθ_eq, hmin⟩ := quadratic_pisot_le_two_eq_goldenRatio hθ_pisot hdeg hle
    exact ⟨hθ_eq, hmin, hd2⟩

/-- Existence of a Salem trace number in `salemTraceSet K` generating `K` over `ℚ` for every
totally real number field `K` of degree `d ≥ 2`. -/
theorem exists_salemTrace_primitive_of_totallyReal {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K) :
    ∃ β ∈ salemTraceSet K, IsSalemTrace β ∧ ∃ a : K, algebraMap K ℝ a = β ∧
      Algebra.adjoin ℚ {a} = ⊤ := by
  obtain ⟨θ, hθ_mem, hθ_gt⟩ := pisotFieldSet_unbounded K 2
  rcases lemma_3_4_i_pisot_gt_two hd hθ_mem with ⟨_, h_salem, _, hT⟩ | ⟨hθ_eq, _, _⟩
  · obtain ⟨a, ha, hadj⟩ := (mem_salemTraceSet_iff_isSalemTrace hd).mp hT |>.2
    exact ⟨θ, hT, h_salem, a, ha, hadj⟩
  · exfalso
    have hlt : θ < 2 := by
      rw [hθ_eq]
      exact Real.goldenRatio_lt_two
    linarith

end Lemma3_4_i

section Lemma3_4_ii

private noncomputable def tracePoly : ℕ → ℤ[X]
  | 0 => 2
  | 1 => X
  | n + 2 => X * tracePoly (n + 1) - tracePoly n

private lemma aeval_add_inv_tracePoly {F : Type*} [Field F] {x : F} (hx : x ≠ 0) :
    ∀ n : ℕ, aeval (x + x⁻¹) (tracePoly n) = x ^ n + (x ^ n)⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rw [tracePoly, map_ofNat]
      norm_num
    · simp [tracePoly]
    · have hk1 := ih (k + 1) (by omega)
      have hk0 := ih k (by omega)
      rw [tracePoly, map_sub, map_mul, aeval_X, hk1, hk0]
      have hx1 : x ^ (k + 1) ≠ 0 := pow_ne_zero _ hx
      have hx2 : x ^ (k + 2) ≠ 0 := pow_ne_zero _ hx
      have hxk : x ^ k ≠ 0 := pow_ne_zero _ hx
      field_simp [hx, hx1, hx2, hxk]
      ring

private lemma of_real_embedding_eq_ofReal {K : Type*} [Field K] [NumberField.IsTotallyReal K]
    (φ : K →+* ℂ) :
    Complex.ofRealHom.comp (ComplexEmbedding.IsReal.embedding
      (NumberField.IsTotallyReal.complexEmbedding_isReal φ)) = φ := by
  ext x
  simp

private lemma toReal_toComplex_eq {K : Type*} [Field K] [NumberField.IsTotallyReal K]
    (σ : K →+* ℝ) :
    ComplexEmbedding.IsReal.embedding (NumberField.IsTotallyReal.complexEmbedding_isReal
      (Complex.ofRealHom.comp σ)) = σ := by
  ext x
  apply Complex.ofReal_injective
  simp

private lemma ringHom_int_aeval {K : Type*} [Field K] (σ : K →+* ℝ) (x : K) (p : ℤ[X]) :
    σ (aeval x p) = aeval (σ x) p := by
  have hcomp : σ.comp (algebraMap ℤ K) = algebraMap ℤ ℝ := RingHom.ext_int _ _
  rw [aeval_def, aeval_def, Polynomial.hom_eval₂, hcomp]

private lemma ringOfIntegers_coe_aeval {K : Type*} [Field K] (a : 𝓞 K)
    (p : ℤ[X]) :
    ((aeval a p : 𝓞 K) : K) = aeval (a : K) p :=
  (Polynomial.aeval_algebraMap_apply K a p).symm

/-- For a totally real number field `K` of degree `d ≥ 2`, the vectors of non-identity real
conjugates `(σ a)_{σ ≠ id}` for `θ = algebraMap K ℝ a ∈ pisotFieldSet K` are dense in
`[-1, 1] ^ (d - 1)`, and arbitrarily large `θ ∈ pisotFieldSet K` realize any target
approximation. -/
theorem lemma_3_4_ii_pisot_conjugates_dense {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K)
    (r : {σ : K →+* ℝ // σ ≠ algebraMap K ℝ} → ℝ)
    (hr : ∀ j, r j ∈ Set.Icc (-1 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ θ ∈ pisotFieldSet K, B < θ ∧ ∃ a : 𝓞 K, algebraMap K ℝ (a : K) = θ ∧
      ∀ j : {σ : K →+* ℝ // σ ≠ algebraMap K ℝ}, |j.1 (a : K) - r j| < ε := by
  classical
  let d : ℕ := Module.finrank ℚ K
  obtain ⟨β, -, hβ_salem, b, hb_eq, hb_adj⟩ := exists_salemTrace_primitive_of_totallyReal hd
  have hb_int : IsIntegral ℤ b :=
    (isIntegral_algebraMap_iff (A := K) (B := ℝ)).mp (hb_eq ▸ hβ_salem.1)
  let o : 𝓞 K := ⟨b, hb_int⟩
  have hmin_β : minpoly ℚ β = minpoly ℚ b := by
    rw [← hb_eq]
    exact minpoly.algHom_eq ((Algebra.ofId K ℝ).restrictScalars ℚ) (RingHom.injective _) b
  have hβ_deg : (minpoly ℚ β).natDegree = d := by
    have hadj_if : ℚ⟮b⟯ = ⊤ :=
      (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic b)).mpr hb_adj
    rw [hmin_β, ← IntermediateField.adjoin.finrank hb_int.tower_top, hadj_if,
      IntermediateField.finrank_top']
  obtain ⟨τ, hτ_salem, hτ_deg_raw, hβ_sum, hτ_gt⟩ := lemma_3_1_salem_of_trace hβ_salem
  have hτ_deg : (minpoly ℚ τ).natDegree = 2 * d := hτ_deg_raw.trans (by rw [hβ_deg])
  obtain ⟨z, ω, hz_inj, hz_mem, hz_im, hz_norm, hz_exp⟩ :=
    exists_salem_upperHalfPlane_conjugates hτ_salem hτ_deg
  have hconj := salem_pow_trace_conjugate_mem_rootSet hτ_salem hτ_deg hz_inj hz_mem hz_im hz_norm
    hz_exp
  have hconj_mem : ∀ j : Fin (d - 1),
      ((2 * Real.cos (2 * Real.pi * ω j) : ℝ) : ℂ) ∈ (minpoly ℚ b).rootSet ℂ ∧
        |2 * Real.cos (2 * Real.pi * ω j)| < 2 := fun j ↦ by
    have h1 := hconj.1 1 le_rfl j
    have hτ1 : τ ^ 1 + (τ ^ 1)⁻¹ = β := by simpa [pow_one] using hβ_sum.symm
    have hcos1 : 2 * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * ω j) =
        2 * Real.cos (2 * Real.pi * ω j) := by
      simp
    rw [hτ1, hmin_β, hcos1] at h1
    exact h1
  let e_emb : (K →+* ℝ) ≃ (K →+* ℂ) :=
    { toFun := fun σ ↦ Complex.ofRealHom.comp σ
      invFun := fun φ ↦
        ComplexEmbedding.IsReal.embedding (NumberField.IsTotallyReal.complexEmbedding_isReal φ)
      left_inv := fun σ ↦ toReal_toComplex_eq σ
      right_inv := fun φ ↦ of_real_embedding_eq_ofReal φ }
  let S := {σ : K →+* ℝ // σ ≠ algebraMap K ℝ}
  let S_C := {φ : K →+* ℂ // φ ≠ identityEmbedding K}
  let e_sub : S ≃ S_C :=
    { toFun := fun s ↦ ⟨e_emb s.1, fun heq ↦ s.2 (e_emb.injective (heq.trans rfl))⟩
      invFun := fun φ ↦ ⟨e_emb.symm φ.1, fun heq ↦ φ.2 <| by
        have h1 : e_emb (algebraMap K ℝ) = identityEmbedding K := rfl
        have h2 := congrArg e_emb heq
        rwa [e_emb.apply_symm_apply, h1] at h2⟩
      left_inv := fun s ↦ Subtype.ext (e_emb.symm_apply_apply s.1)
      right_inv := fun φ ↦ Subtype.ext (e_emb.apply_symm_apply φ.1) }
  let _ : Fintype S_C := inferInstance
  let _ : Fintype S := Fintype.ofEquiv S_C e_sub.symm
  have hcard_SC : Fintype.card S_C = d - 1 := by
    have h1 : Fintype.card S_C = (Finset.univ.erase (identityEmbedding K)).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext φ
      simp [Finset.mem_erase, Finset.mem_univ]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      NumberField.Embeddings.card K ℂ]
  have hcard_S : Fintype.card S = d - 1 := (Fintype.card_congr e_sub).trans hcard_SC
  have h_exists_emb : ∀ j : Fin (d - 1),
      ∃ σ : S, σ.1 b = 2 * Real.cos (2 * Real.pi * ω j) := fun j ↦ by
    have hmem := (hconj_mem j).1
    rw [← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ b] at hmem
    obtain ⟨φ, hφ⟩ := hmem
    dsimp only at hφ
    let σ : K →+* ℝ := e_emb.symm φ
    have hσb : σ b = 2 * Real.cos (2 * Real.pi * ω j) := by
      apply Complex.ofReal_injective
      have h1 : ((σ b : ℝ) : ℂ) = e_emb σ b := rfl
      rw [h1, e_emb.apply_symm_apply φ, hφ]
    have hσ_ne : σ ≠ algebraMap K ℝ := fun heq ↦ by
      have hlt : |σ b| < 2 := hσb ▸ (hconj_mem j).2
      rw [heq, hb_eq] at hlt
      linarith [hβ_salem.2.1, (abs_lt.mp hlt).2]
    exact ⟨⟨σ, hσ_ne⟩, hσb⟩
  choose g hg_eq using h_exists_emb
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    apply hconj.2
    have h1 := congrArg (fun s : S ↦ s.1 b) hij
    change (g i).1 b = (g j).1 b at h1
    rw [hg_eq i, hg_eq j] at h1
    exact h1
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by rw [Fintype.card_fin, hcard_S]⟩
  let e : Fin (d - 1) ≃ S := Equiv.ofBijective g hg_bij
  have he_eval : ∀ j : Fin (d - 1), (e j).1 b = 2 * Real.cos (2 * Real.pi * ω j) := hg_eq
  let δ : ℝ := min (1 / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / 2 := min_le_right _ _
  let r' : Fin (d - 1) → ℝ := fun j ↦ (1 - δ) * r (e j)
  have hr'_abs : ∀ j, |r' j| ≤ 1 - δ := fun j ↦ by
    have hrj : |r (e j)| ≤ 1 := abs_le.mpr (hr (e j))
    have h1δ : 0 ≤ 1 - δ := by linarith
    dsimp only [r']
    rw [abs_mul, abs_of_nonneg h1δ]
    nlinarith
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 ((B - 1) / (τ - 1)))
  have hN_ge : 1 ≤ N := by
    have h1 : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN_gt
    exact_mod_cast h1.le
  let j₀ : Fin (d - 1) := ⟨0, by omega⟩
  let F : Finset ℝ := (Finset.Icc 1 N).image (fun m : ℕ ↦ 2 * Real.cos (2 * Real.pi * m * ω j₀))
  have hF_ne : F.Nonempty := ⟨2 * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * ω j₀),
    Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN_ge⟩, rfl⟩⟩
  have hc_ex : (Set.Ioo (r' j₀ - δ / 4) (r' j₀ + δ / 4) \ (F : Set ℝ)).Nonempty :=
    ((Set.Ioo_infinite (by linarith : r' j₀ - δ / 4 < r' j₀ + δ / 4)).sdiff
      F.finite_toSet).nonempty
  obtain ⟨c, hc_Ioo, hc_notF⟩ := hc_ex
  let ηFin : Finset ℝ := F.image (fun x ↦ |c - x|)
  have hηFin_ne : ηFin.Nonempty := hF_ne.image _
  let η : ℝ := ηFin.min' hηFin_ne
  have hη_pos : 0 < η := by
    have hmem := Finset.min'_mem ηFin hηFin_ne
    obtain ⟨x, hxF, hxeq⟩ := Finset.mem_image.mp hmem
    dsimp only [η]
    rw [← hxeq, abs_pos, sub_ne_zero]
    intro heq
    exact hc_notF (heq ▸ hxF)
  let r'' : Fin (d - 1) → ℝ := Function.update r' j₀ c
  have hr''_diff : ∀ j, |r'' j - r' j| < δ / 4 := fun j ↦ by
    by_cases hj : j = j₀
    · subst hj
      simp only [r'', Function.update_self]
      rw [abs_lt]
      constructor <;> linarith [hc_Ioo.1, hc_Ioo.2]
    · simp only [r'', Function.update_of_ne hj, sub_self, abs_zero]
      linarith
  have hr''_Icc : ∀ j, r'' j ∈ Set.Icc (-2 : ℝ) 2 := fun j ↦ by
    have h1 : |r'' j| ≤ |r'' j - r' j| + |r' j| := by
      calc |r'' j| = |(r'' j - r' j) + r' j| := by ring_nf
        _ ≤ |r'' j - r' j| + |r' j| := abs_add_le _ _
    have h2 : |r'' j| ≤ 2 := by linarith [hr''_diff j, hr'_abs j]
    exact abs_le.mp h2
  let ε'' : ℝ := min (δ / 4) η
  have hε''_pos : 0 < ε'' := lt_min (by positivity) hη_pos
  obtain ⟨n, hn1, hn_close⟩ :=
    lemma_3_3_salem_trace_dense hτ_salem hz_inj hz_mem hz_im hz_norm hz_exp r'' hr''_Icc hε''_pos
  have hn_gt_N : N < n := by
    by_contra! hle
    have hxF : 2 * Real.cos (2 * Real.pi * n * ω j₀) ∈ F :=
      Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn1, hle⟩, rfl⟩
    have hle_min : η ≤ |c - 2 * Real.cos (2 * Real.pi * n * ω j₀)| :=
      Finset.min'_le ηFin _ (Finset.mem_image.mpr ⟨_, hxF, rfl⟩)
    have hlt_close : |2 * Real.cos (2 * Real.pi * n * ω j₀) - c| < ε'' := by
      simpa [r''] using hn_close j₀
    rw [abs_sub_comm] at hlt_close
    linarith [min_le_right (δ / 4) η]
  let an : 𝓞 K := aeval o (tracePoly n)
  let θ : ℝ := algebraMap K ℝ (an : K)
  have hτ_ne : τ ≠ 0 := (zero_lt_one.trans hτ_gt).ne'
  have hθ_eq : θ = τ ^ n + (τ ^ n)⁻¹ := by
    have h1 : (an : K) = aeval b (tracePoly n) := ringOfIntegers_coe_aeval o (tracePoly n)
    have h2 : algebraMap K ℝ (aeval b (tracePoly n)) = aeval β (tracePoly n) := by
      rw [← hb_eq]
      exact ringHom_int_aeval (algebraMap K ℝ) b (tracePoly n)
    dsimp only [θ]
    rw [h1, h2, hβ_sum]
    exact aeval_add_inv_tracePoly hτ_ne n
  have hB_lt_θ : B < θ := by
    have hpow_ge : ∀ m : ℕ, 1 + (m : ℝ) * (τ - 1) ≤ τ ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ k ih =>
        push_cast
        rw [pow_succ]
        have hτ_pos : 0 ≤ τ := (zero_lt_one.trans hτ_gt).le
        have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        calc 1 + ((k : ℝ) + 1) * (τ - 1)
            ≤ (1 + (k : ℝ) * (τ - 1)) * τ := by
              nlinarith [mul_nonneg hk_nn (sq_nonneg (τ - 1)), hτ_gt]
          _ ≤ τ ^ k * τ := mul_le_mul_of_nonneg_right ih hτ_pos
    have hpow_ge_n := hpow_ge n
    have hN_lt_n : (N : ℝ) < (n : ℝ) := by exact_mod_cast hn_gt_N
    have hdiv_lt : (B - 1) / (τ - 1) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    have hB_lt_pow : B < τ ^ n := by
      have hτ1_pos : 0 < τ - 1 := by linarith
      have hmul : B - 1 < (N : ℝ) * (τ - 1) := (div_lt_iff₀ hτ1_pos).mp hdiv_lt
      have hmul2 : (N : ℝ) * (τ - 1) < (n : ℝ) * (τ - 1) :=
        mul_lt_mul_of_pos_right hN_lt_n hτ1_pos
      linarith
    have hinv_pos : 0 < (τ ^ n)⁻¹ := inv_pos.mpr (pow_pos (zero_lt_one.trans hτ_gt) n)
    linarith
  have he_an : ∀ j : Fin (d - 1), (e j).1 (an : K) = 2 * Real.cos (2 * Real.pi * n * ω j) := by
    intro j
    have h1 : (an : K) = aeval b (tracePoly n) := ringOfIntegers_coe_aeval o (tracePoly n)
    have h2 : (e j).1 (an : K) = aeval (2 * Real.cos (2 * Real.pi * ω j)) (tracePoly n) := by
      rw [h1, ringHom_int_aeval, he_eval j]
    apply Complex.ofReal_injective
    have haevalC :
        ((aeval (2 * Real.cos (2 * Real.pi * ω j)) (tracePoly n) : ℝ) : ℂ) =
          aeval ((2 * Real.cos (2 * Real.pi * ω j) : ℝ) : ℂ) (tracePoly n) := by
      simpa using (Polynomial.aeval_algebraMap_apply ℂ
        (2 * Real.cos (2 * Real.pi * ω j)) (tracePoly n)).symm
    rw [h2, haevalC]
    have hcos_eq : ((2 * Real.cos (2 * Real.pi * ω j) : ℝ) : ℂ) = z j + (z j)⁻¹ := by
      have hinv : (z j)⁻¹ = Complex.exp (-(2 * Real.pi * Complex.I * (ω j : ℂ))) := by
        rw [hz_exp j, ← Complex.exp_neg]
      rw [hinv, hz_exp j, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos,
        Complex.cos]
      push_cast
      have h1' : (2 * Real.pi * (ω j : ℂ)) * Complex.I =
          2 * Real.pi * Complex.I * (ω j : ℂ) := by ring
      have h2' : -(2 * Real.pi * (ω j : ℂ)) * Complex.I =
          -(2 * Real.pi * Complex.I * (ω j : ℂ)) := by ring
      rw [h1', h2']
      ring
    have hzj_ne : z j ≠ 0 := by
      intro h0
      have hn := hz_norm j
      rw [h0, norm_zero] at hn
      norm_num at hn
    rw [hcos_eq, aeval_add_inv_tracePoly hzj_ne n]
    have hpow : z j ^ n = Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * ω j : ℂ)) := by
      conv_lhs => rw [hz_exp j, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hinv : (z j ^ n)⁻¹ = Complex.exp (-(2 * Real.pi * Complex.I * ((n : ℝ) * ω j : ℂ))) := by
      rw [hpow, ← Complex.exp_neg]
    rw [hinv, hpow, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    push_cast
    have h1' : (2 * Real.pi * (n : ℂ) * (ω j : ℂ)) * Complex.I =
        2 * Real.pi * Complex.I * ((n : ℂ) * (ω j : ℂ)) := by ring
    have h2' : -(2 * Real.pi * (n : ℂ) * (ω j : ℂ)) * Complex.I =
        -(2 * Real.pi * Complex.I * ((n : ℂ) * (ω j : ℂ))) := by ring
    rw [h1', h2']
    ring
  have hr'_close : ∀ j : Fin (d - 1), |(e j).1 (an : K) - r' j| < δ / 2 := fun j ↦ by
    have h1 : |2 * Real.cos (2 * Real.pi * n * ω j) - r'' j| < δ / 4 :=
      (hn_close j).trans_le (min_le_left _ _)
    have h2 : |r'' j - r' j| < δ / 4 := hr''_diff j
    calc |(e j).1 (an : K) - r' j|
        = |(2 * Real.cos (2 * Real.pi * n * ω j) - r'' j) + (r'' j - r' j)| := by
            rw [he_an j]; ring_nf
      _ ≤ |2 * Real.cos (2 * Real.pi * n * ω j) - r'' j| + |r'' j - r' j| := abs_add_le _ _
      _ < δ / 4 + δ / 4 := add_lt_add h1 h2
      _ = δ / 2 := by ring
  have hθ_gt1 : 1 < θ := by
    have hτn_gt1 : 1 < τ ^ n := one_lt_pow₀ hτ_gt (by omega)
    have hinv_pos : 0 < (τ ^ n)⁻¹ := inv_pos.mpr (pow_pos (zero_lt_one.trans hτ_gt) n)
    linarith
  have hσ_lt1 : ∀ σ : K →+* ℝ, σ ≠ algebraMap K ℝ → |σ (an : K)| < 1 := fun σ hσ ↦ by
    let s : S := ⟨σ, hσ⟩
    let j : Fin (d - 1) := e.symm s
    have hes : e j = s := e.apply_symm_apply s
    have hσ_eq : σ = (e j).1 := by rw [hes]
    have h1 : |(e j).1 (an : K)| ≤ |(e j).1 (an : K) - r' j| + |r' j| := by
      calc |(e j).1 (an : K)| = |((e j).1 (an : K) - r' j) + r' j| := by ring_nf
        _ ≤ |(e j).1 (an : K) - r' j| + |r' j| := abs_add_le _ _
    have h2 : |(e j).1 (an : K)| < δ / 2 + (1 - δ) :=
      h1.trans_lt (add_lt_add_of_lt_of_le (hr'_close j) (hr'_abs j))
    rw [hσ_eq]
    linarith
  have hθ_mem : θ ∈ pisotFieldSet K :=
    mem_pisotFieldSet_iff_totallyReal.mpr ⟨an, rfl, hθ_gt1, hσ_lt1⟩
  have hr_close : ∀ s : S, |s.1 (an : K) - r s| < ε := fun s ↦ by
    let j : Fin (d - 1) := e.symm s
    have hes : e j = s := e.apply_symm_apply s
    have h1 : |r' j - r (e j)| ≤ δ := by
      have hrj : |r (e j)| ≤ 1 := abs_le.mpr (hr (e j))
      dsimp only [r']
      have hdiff : (1 - δ) * r (e j) - r (e j) = -δ * r (e j) := by ring
      rw [hdiff, abs_mul, abs_neg, abs_of_pos hδ_pos]
      nlinarith
    have h2 : |(e j).1 (an : K) - r (e j)| ≤ |(e j).1 (an : K) - r' j| + |r' j - r (e j)| := by
      calc |(e j).1 (an : K) - r (e j)|
          = |((e j).1 (an : K) - r' j) + (r' j - r (e j))| := by ring_nf
        _ ≤ |(e j).1 (an : K) - r' j| + |r' j - r (e j)| := abs_add_le _ _
    have h3 : |(e j).1 (an : K) - r (e j)| < ε := by
      have hlt := add_lt_add_of_lt_of_le (hr'_close j) h1
      linarith
    simpa [hes] using h3
  exact ⟨θ, hθ_mem, hB_lt_θ, an, rfl, hr_close⟩

/-- Infinitely many elements of `pisotFieldSet K` realize any `ε`-approximation to any target
`r` in `[-1, 1] ^ (d - 1)` on the non-identity real embeddings of `K`. -/
theorem lemma_3_4_ii_pisot_conjugates_dense_infinite {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K)
    (r : {σ : K →+* ℝ // σ ≠ algebraMap K ℝ} → ℝ)
    (hr : ∀ j, r j ∈ Set.Icc (-1 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    {θ ∈ pisotFieldSet K | ∃ a : K, algebraMap K ℝ a = θ ∧
      ∀ j : {σ : K →+* ℝ // σ ≠ algebraMap K ℝ}, |j.1 a - r j| < ε}.Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨θ, hθ_mem, hB_lt, a, ha, hj⟩ :=
    lemma_3_4_ii_pisot_conjugates_dense hd r hr hε B
  have hθ_in : θ ∈ {θ ∈ pisotFieldSet K | ∃ a : K, algebraMap K ℝ a = θ ∧
      ∀ j : {σ : K →+* ℝ // σ ≠ algebraMap K ℝ}, |j.1 a - r j| < ε} :=
    ⟨hθ_mem, (a : K), ha, hj⟩
  exact absurd (hB hθ_in) hB_lt.not_ge

/-- For any target `r : {σ // σ ≠ id} → [-1, 1]` on a totally real number field `K` of degree
`d ≥ 2`, there exists a strictly increasing subsequence `pisotSeq K (f n)` whose non-identity real
conjugates converge to `r`. -/
theorem lemma_3_4_ii_pisotSeq_tendsto {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K)
    (r : {σ : K →+* ℝ // σ ≠ algebraMap K ℝ} → ℝ)
    (hr : ∀ j, r j ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ (f : ℕ → ℕ) (a : ℕ → 𝓞 K), StrictMono f ∧
      (∀ n, algebraMap K ℝ (a n : K) = pisotSeq K (f n)) ∧
      ∀ j : {σ : K →+* ℝ // σ ≠ algebraMap K ℝ},
        Filter.Tendsto (fun n ↦ j.1 (a n : K)) Filter.atTop (nhds (r j)) := by
  classical
  let nextStep (B ε : ℝ) (hε : 0 < ε) :
      {p : ℕ × 𝓞 K // B < pisotSeq K p.1 ∧ algebraMap K ℝ (p.2 : K) = pisotSeq K p.1 ∧
        ∀ j : {σ : K →+* ℝ // σ ≠ algebraMap K ℝ}, |j.1 (p.2 : K) - r j| < ε} :=
    let h := lemma_3_4_ii_pisot_conjugates_dense hd r hr hε B
    let hθ := Classical.choose_spec h
    let hm := mem_pisotFieldSet_iff_exists_eq_pisotSeq.mp hθ.1
    let m := Classical.choose hm
    let a := Classical.choose hθ.2.2
    let ha := Classical.choose_spec hθ.2.2
    ⟨(m, a), (Classical.choose_spec hm).symm ▸ hθ.2.1,
      ha.1.trans (Classical.choose_spec hm).symm, ha.2⟩
  let step : ℕ → ℕ × 𝓞 K :=
    Nat.rec (nextStep 0 1 one_pos).1
      (fun k prev ↦ (nextStep (pisotSeq K prev.1) (1 / ((k : ℝ) + 2)) (by positivity)).1)
  let f : ℕ → ℕ := fun n ↦ (step n).1
  let a : ℕ → 𝓞 K := fun n ↦ (step n).2
  have hspec : ∀ n : ℕ, algebraMap K ℝ (a n : K) = pisotSeq K (f n) ∧
      (∀ j, |j.1 (a n : K) - r j| < 1 / ((n : ℝ) + 1)) := by
    intro n
    cases n with
    | zero =>
      have hz := (nextStep 0 1 one_pos).2
      dsimp only [a, f, step]
      refine ⟨hz.2.1, fun j ↦ ?_⟩
      simpa using hz.2.2 j
    | succ k =>
      have hs := (nextStep (pisotSeq K (step k).1) (1 / ((k : ℝ) + 2)) (by positivity)).2
      dsimp only [a, f, step]
      refine ⟨hs.2.1, fun j ↦ ?_⟩
      have heq : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [heq]
      exact hs.2.2 j
  have hmono : StrictMono f := strictMono_nat_of_lt_succ fun k ↦ by
    have hs := (nextStep (pisotSeq K (step k).1) (1 / ((k : ℝ) + 2)) (by positivity)).2
    exact (pisotSeq_strictMono K).lt_iff_lt.mp hs.1
  refine ⟨f, a, hmono, fun n ↦ (hspec n).1, fun j ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := (hspec n).2 j
  have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
  exact h1.trans (h2.trans_lt hN)

end Lemma3_4_ii

end

end Papers.arxiv_2402_06182
