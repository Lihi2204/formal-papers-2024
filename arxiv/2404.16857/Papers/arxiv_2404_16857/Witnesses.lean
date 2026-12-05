module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Hüseyin Temel, Boris Skoric,
   Idelfonso Tafur Monroy, "Implementation of Entropically Secure Encryption: Securing Personal
   Health Data", arXiv:2404.16857, https://arxiv.org/abs/2404.16857, DOI:
   https://doi.org/10.1049/ell2.70065. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.Product
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Coding.PrefixFree
public import Papers.arxiv_2404_16857.ESE
public import Papers.arxiv_2404_16857.Entropy
public import Papers.arxiv_2404_16857.SimpleMult

import CslibFrontier.Probability.Collision
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses

This module provides unconditional, non-degenerate joint-hypothesis witnesses for all headline
theorems formalized from *Implementation of Entropically Secure Encryption: Securing Personal
Health Data* (`arXiv:2404.16857`):

* `f4 := X ^ 4 + X + 1 : (ZMod 2)[X]`, proved irreducible of degree `4` (realizing the finite
  field `𝔽₁₆`), paired with a short key length `ℓ = 3 < 4` and a strictly non-uniform,
  full-support 4-bit message distribution `biased4BitPMF` (masses `1 / 12` on 8 messages and
  `1 / 24` on 8 messages, collision probability `5 / 72 < 1 / 8`, hence `3 ≤ H₂ < H`),
  jointly inhabiting the hypotheses of `binaryPolyESE_dist_le_of_keyLength`,
  `binaryPolyESE_predicate_advantage_le_of_keyLength`, `chunked_binaryPolyESE_dist_le`, and
  `collisionEntropy_lt_entropy_of_not_uniformOnSupport`.
* A non-uniform 3-symbol distribution `(1 / 2, 1 / 4, 1 / 4)` with prefix-free Huffman code
  `[false]`, `[true, false]`, `[true, true]` witnessing the lossless compression chain
  `H₂(p) < H(p) = E[|code(X)|] = 3 / 2`.
* Concrete unbalanced binary polynomials `deg p = 8`, `deg q = 2` (`(1 + 2) ∣ (1 + 8)`)
  witnessing `blockCount p q = 3`, `simplemult p q = p * q`, and `t_simplemult` parity splitting.

## Main results

* `Papers.arxiv_2404_16857.irreducible_f4`: `X ^ 4 + X + 1 : (ZMod 2)[X]` is irreducible.
* `Papers.arxiv_2404_16857.nonvacuity_binaryPolyESE`: joint non-degenerate witness for
  `binaryPolyESE`, Equation (1) indistinguishability, predicate entropic security, and 2-chunk
  hybrid security with `ℓ = 3 < 4 = deg f₄`.
* `Papers.arxiv_2404_16857.nonvacuity_lossless_compression`: joint non-degenerate witness for
  prefix-free lossless compression and strict `H₂ < H`.
* `Papers.arxiv_2404_16857.nonvacuity_simplemult`: joint non-degenerate witness for unbalanced
  `simplemult` and parity-split `t_simplemult`.
-/

public section

namespace Papers.arxiv_2404_16857

open Cslib.Probability.PMF
open InformationTheory
open Polynomial
open scoped ENNReal

/-! ### Concrete irreducible degree-4 binary polynomial `X⁴ + X + 1` -/

/-- The primitive degree-4 irreducible binary polynomial `X ^ 4 + X + 1 ∈ (ZMod 2)[X]`. -/
noncomputable def f4 : (ZMod 2)[X] := X ^ 4 + X + 1

private theorem natDegree_f4_eq : f4.natDegree = 4 := by
  have h1 : (X + 1 : (ZMod 2)[X]).natDegree < (X ^ 4 : (ZMod 2)[X]).natDegree := by
    have hX1 : (X + 1 : (ZMod 2)[X]).natDegree ≤ 1 := by
      calc
        (X + 1 : (ZMod 2)[X]).natDegree
            ≤ max (X : (ZMod 2)[X]).natDegree (1 : (ZMod 2)[X]).natDegree :=
          Polynomial.natDegree_add_le _ _
        _ ≤ 1 := by simp
    have hX4 : (X ^ 4 : (ZMod 2)[X]).natDegree = 4 := Polynomial.natDegree_X_pow 4
    omega
  rw [f4, add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1,
    Polynomial.natDegree_X_pow]

private theorem f4_eval_ne_zero (a : ZMod 2) : f4.eval a ≠ 0 := by
  fin_cases a
  · change f4.eval 0 ≠ 0
    rw [f4, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    decide
  · change f4.eval 1 ≠ 0
    rw [f4, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    decide

private theorem quad_eq_of_natDegree_two {p : (ZMod 2)[X]} (hp : p.natDegree = 2) :
    p = X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
  have hp_ne : p ≠ 0 := by
    intro h
    simp [h] at hp
  have hp_monic : p.Monic := monic_of_ne_zero_zmod2 hp_ne
  have hlc : p.coeff 2 = 1 := (congrArg p.coeff hp).symm.trans hp_monic.coeff_natDegree
  ext k
  rcases k with _ | _ | _ | k
  · simp
  · simp
  · simp [hlc]
  · have hgt : p.natDegree < k + 3 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    simp [Polynomial.coeff_X_pow]

private theorem quad_eq_X_sq_add_X_add_one {p : (ZMod 2)[X]} (hp : p.natDegree = 2)
    (hp0 : p.eval 0 ≠ 0) (hp1 : p.eval 1 ≠ 0) : p = X ^ 2 + X + 1 := by
  have hp_eq := quad_eq_of_natDegree_two hp
  rw [hp_eq] at hp0 hp1 ⊢
  generalize p.coeff 1 = a₁ at hp0 hp1 ⊢
  generalize p.coeff 0 = a₀ at hp0 hp1 ⊢
  fin_cases a₁ <;> fin_cases a₀
  · change (X ^ 2 + C (0 : ZMod 2) * X + C 0).eval 0 ≠ 0 at hp0
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hp0
    exact absurd (by decide) hp0
  · change (X ^ 2 + C (0 : ZMod 2) * X + C 1).eval 1 ≠ 0 at hp1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hp1
    exact absurd (by decide) hp1
  · change (X ^ 2 + C (1 : ZMod 2) * X + C 0).eval 0 ≠ 0 at hp0
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hp0
    exact absurd (by decide) hp0
  · change X ^ 2 + C (1 : ZMod 2) * X + C 1 = X ^ 2 + X + 1
    simp only [map_one, one_mul]

private theorem f4_not_dvd_of_natDegree_two {p : (ZMod 2)[X]} (hp : p.natDegree = 2) :
    ¬ p ∣ f4 := by
  have hp_ne : p ≠ 0 := by
    intro h
    simp [h] at hp
  rintro ⟨q, hq⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq_ne : q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hq
    have h0 := f4_eval_ne_zero 0
    rw [hq, Polynomial.eval_zero] at h0
    exact h0 rfl
  have hdeg_q : q.natDegree = 2 := by
    have hmul := Polynomial.natDegree_mul hp_ne hq_ne
    rw [← hq, natDegree_f4_eq, hp] at hmul
    omega
  have hp_eval_ne (a : ZMod 2) : p.eval a ≠ 0 := by
    intro h0
    have hf0 : f4.eval a = 0 := by rw [hq, Polynomial.eval_mul, h0, zero_mul]
    exact f4_eval_ne_zero a hf0
  have hq_eval_ne (a : ZMod 2) : q.eval a ≠ 0 := by
    intro h0
    have hf0 : f4.eval a = 0 := by rw [hq, Polynomial.eval_mul, h0, mul_zero]
    exact f4_eval_ne_zero a hf0
  have hp_is : p = X ^ 2 + X + 1 :=
    quad_eq_X_sq_add_X_add_one hp (hp_eval_ne 0) (hp_eval_ne 1)
  have hq_is : q = X ^ 2 + X + 1 :=
    quad_eq_X_sq_add_X_add_one hdeg_q (hq_eval_ne 0) (hq_eval_ne 1)
  rw [hp_is, hq_is] at hq
  have hsq : (X ^ 2 + X + 1 : (ZMod 2)[X]) * (X ^ 2 + X + 1) = X ^ 4 + X ^ 2 + 1 := by
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      rw [show (2 : (ZMod 2)[X]) = 1 + 1 from one_add_one_eq_two.symm, ← map_one C, ← map_add]
      exact (congrArg C (CharTwo.add_self_eq_zero (1 : ZMod 2))).trans (map_zero C)
    calc
      (X ^ 2 + X + 1 : (ZMod 2)[X]) * (X ^ 2 + X + 1)
          = X ^ 4 + X ^ 2 + 1 + 2 * (X ^ 3 + X ^ 2 + X) := by ring
      _ = X ^ 4 + X ^ 2 + 1 := by rw [h2, zero_mul, add_zero]
  rw [hsq] at hq
  have hc1 := congrArg (fun r : (ZMod 2)[X] ↦ r.coeff 1) hq
  simp [f4, Polynomial.coeff_X_pow] at hc1

/-- `f4 = X ^ 4 + X + 1` is irreducible over `ZMod 2` (and has degree `4`). -/
theorem irreducible_f4 : Irreducible f4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf4_ne : f4 ≠ 0 := by
    intro h
    have h0 := f4_eval_ne_zero 0
    rw [h, Polynomial.eval_zero] at h0
    exact h0 rfl
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_f4_eq] at hdeg
    omega
  · intro p q hmul
    have hp_ne : p ≠ 0 := by
      intro h
      rw [h, zero_mul] at hmul
      exact hf4_ne hmul
    have hq_ne : q ≠ 0 := by
      intro h
      rw [h, mul_zero] at hmul
      exact hf4_ne hmul
    have hsum : p.natDegree + q.natDegree = 4 := by
      rw [← Polynomial.natDegree_mul hp_ne hq_ne, ← hmul, natDegree_f4_eq]
    by_cases hp0 : p.natDegree = 0
    · left
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hp_ne, hp0]
      rfl
    · by_cases hq0 : q.natDegree = 0
      · right
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hq_ne, hq0]
        rfl
      · exfalso
        have hcase : p.natDegree = 1 ∨ p.natDegree = 2 ∨ q.natDegree = 1 := by omega
        rcases hcase with hp1 | hp2 | hq1
        · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
            (by rw [Polynomial.degree_eq_natDegree hp_ne, hp1]; rfl)
          have hfr : f4.eval r = 0 := by
            rw [hmul, Polynomial.eval_mul, hr, zero_mul]
          exact f4_eval_ne_zero r hfr
        · exact f4_not_dvd_of_natDegree_two hp2 ⟨q, hmul⟩
        · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
            (by rw [Polynomial.degree_eq_natDegree hq_ne, hq1]; rfl)
          have hfr : f4.eval r = 0 := by
            rw [hmul, Polynomial.eval_mul, hr, mul_zero]
          exact f4_eval_ne_zero r hfr

/-- `f4` has natural degree `4`. -/
theorem natDegree_f4 : f4.natDegree = 4 := natDegree_f4_eq

/-! ### Non-uniform full-support 4-bit source and joint ESE non-vacuity witness -/

private noncomputable def biased4BitFun (v : Fin f4.natDegree → ZMod 2) : ℝ≥0∞ :=
  if v ⟨0, by rw [natDegree_f4]; omega⟩ = 0 then (12 : ℝ≥0∞)⁻¹ else (24 : ℝ≥0∞)⁻¹

private theorem biased4Bit_card_zero :
    (Finset.univ.filter fun v : Fin f4.natDegree → ZMod 2 ↦
      v ⟨0, by rw [natDegree_f4]; omega⟩ = 0).card = 8 := by
  let e : (Fin f4.natDegree → ZMod 2) ≃ (Fin 4 → ZMod 2) :=
    Equiv.arrowCongr (finCongr natDegree_f4) (Equiv.refl (ZMod 2))
  have hbij :
      (Finset.univ.filter fun v : Fin f4.natDegree → ZMod 2 ↦
        v ⟨0, by rw [natDegree_f4]; omega⟩ = 0).card =
      (Finset.univ.filter fun w : Fin 4 → ZMod 2 ↦ w 0 = 0).card := by
    refine Finset.card_bij (fun v _ ↦ e v) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      change v (Fin.cast natDegree_f4.symm 0) = 0
      have h0 : Fin.cast natDegree_f4.symm (0 : Fin 4) = ⟨0, by rw [natDegree_f4]; omega⟩ := rfl
      rw [h0]
      exact hv.2
    · intro v₁ _ v₂ _ h
      exact e.injective h
    · intro w hw
      rw [Finset.mem_filter] at hw
      refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
      change w (Fin.cast natDegree_f4 ⟨0, _⟩) = 0
      have h0 : Fin.cast natDegree_f4 ⟨0, by rw [natDegree_f4]; omega⟩ = (0 : Fin 4) := rfl
      rw [h0]
      exact hw.2
  rw [hbij]
  decide

private theorem biased4Bit_card_one :
    (Finset.univ.filter fun v : Fin f4.natDegree → ZMod 2 ↦
      ¬ v ⟨0, by rw [natDegree_f4]; omega⟩ = 0).card = 8 := by
  let e : (Fin f4.natDegree → ZMod 2) ≃ (Fin 4 → ZMod 2) :=
    Equiv.arrowCongr (finCongr natDegree_f4) (Equiv.refl (ZMod 2))
  have hbij :
      (Finset.univ.filter fun v : Fin f4.natDegree → ZMod 2 ↦
        ¬ v ⟨0, by rw [natDegree_f4]; omega⟩ = 0).card =
      (Finset.univ.filter fun w : Fin 4 → ZMod 2 ↦ ¬ w 0 = 0).card := by
    refine Finset.card_bij (fun v _ ↦ e v) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      change ¬ v (Fin.cast natDegree_f4.symm 0) = 0
      have h0 : Fin.cast natDegree_f4.symm (0 : Fin 4) = ⟨0, by rw [natDegree_f4]; omega⟩ := rfl
      rw [h0]
      exact hv.2
    · intro v₁ _ v₂ _ h
      exact e.injective h
    · intro w hw
      rw [Finset.mem_filter] at hw
      refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
      change ¬ w (Fin.cast natDegree_f4 ⟨0, _⟩) = 0
      have h0 : Fin.cast natDegree_f4 ⟨0, by rw [natDegree_f4]; omega⟩ = (0 : Fin 4) := rfl
      rw [h0]
      exact hw.2
  rw [hbij]
  decide

/-- Concrete non-uniform, full-support 4-bit message distribution assigning mass `1 / 12` to the
8 vectors with first bit `0` and mass `1 / 24` to the 8 vectors with first bit `1`. -/
noncomputable def biased4BitPMF : PMF (Fin f4.natDegree → ZMod 2) :=
  ⟨biased4BitFun, by
    have hsum : ∑ v : Fin f4.natDegree → ZMod 2, biased4BitFun v = 1 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun v : Fin f4.natDegree → ZMod 2 ↦ v ⟨0, by rw [natDegree_f4]; omega⟩ = 0)]
      have h0 :
          ∑ v ∈ Finset.univ.filter (fun v : Fin f4.natDegree → ZMod 2 ↦
            v ⟨0, by rw [natDegree_f4]; omega⟩ = 0), biased4BitFun v = 8 * (12 : ℝ≥0∞)⁻¹ := by
        have hconst : ∀ v ∈ Finset.univ.filter (fun v : Fin f4.natDegree → ZMod 2 ↦
            v ⟨0, by rw [natDegree_f4]; omega⟩ = 0), biased4BitFun v = (12 : ℝ≥0∞)⁻¹ := by
          intro v hv
          simp [biased4BitFun, (Finset.mem_filter.mp hv).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, biased4Bit_card_zero, nsmul_eq_mul]
        norm_num
      have h1 :
          ∑ v ∈ Finset.univ.filter (fun v : Fin f4.natDegree → ZMod 2 ↦
            ¬ v ⟨0, by rw [natDegree_f4]; omega⟩ = 0), biased4BitFun v = 8 * (24 : ℝ≥0∞)⁻¹ := by
        have hconst : ∀ v ∈ Finset.univ.filter (fun v : Fin f4.natDegree → ZMod 2 ↦
            ¬ v ⟨0, by rw [natDegree_f4]; omega⟩ = 0), biased4BitFun v = (24 : ℝ≥0∞)⁻¹ := by
          intro v hv
          simp [biased4BitFun, (Finset.mem_filter.mp hv).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, biased4Bit_card_one, nsmul_eq_mul]
        norm_num
      rw [h0, h1]
      have htoReal : (8 * (12 : ℝ≥0∞)⁻¹ + 8 * (24 : ℝ≥0∞)⁻¹).toReal = (1 : ℝ≥0∞).toReal := by
        rw [ENNReal.toReal_add (by finiteness) (by finiteness),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv]
        norm_num
      exact (ENNReal.toReal_eq_toReal_iff' (by finiteness) ENNReal.one_ne_top).mp htoReal
    exact hsum ▸ hasSum_fintype biased4BitFun⟩

private theorem collisionProbability_biased4BitPMF :
    collisionProbability biased4BitPMF = 5 / 72 := by
  rw [collisionProbability_eq_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v : Fin f4.natDegree → ZMod 2 ↦ v ⟨0, by rw [natDegree_f4]; omega⟩ = 0)]
  have h0 :
      ∑ v ∈ Finset.univ.filter (fun v : Fin f4.natDegree → ZMod 2 ↦
        v ⟨0, by rw [natDegree_f4]; omega⟩ = 0), (biased4BitPMF v).toReal ^ 2 =
        8 * ((12 : ℝ)⁻¹ ^ 2) := by
    have hconst : ∀ v ∈ Finset.univ.filter (fun v : Fin f4.natDegree → ZMod 2 ↦
        v ⟨0, by rw [natDegree_f4]; omega⟩ = 0),
        (biased4BitPMF v).toReal ^ 2 = (12 : ℝ)⁻¹ ^ 2 := by
      intro v hv
      change (biased4BitFun v).toReal ^ 2 = _
      simp [biased4BitFun, (Finset.mem_filter.mp hv).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, biased4Bit_card_zero, nsmul_eq_mul]
    norm_num
  have h1 :
      ∑ v ∈ Finset.univ.filter (fun v : Fin f4.natDegree → ZMod 2 ↦
        ¬ v ⟨0, by rw [natDegree_f4]; omega⟩ = 0), (biased4BitPMF v).toReal ^ 2 =
        8 * ((24 : ℝ)⁻¹ ^ 2) := by
    have hconst : ∀ v ∈ Finset.univ.filter (fun v : Fin f4.natDegree → ZMod 2 ↦
        ¬ v ⟨0, by rw [natDegree_f4]; omega⟩ = 0),
        (biased4BitPMF v).toReal ^ 2 = (24 : ℝ)⁻¹ ^ 2 := by
      intro v hv
      change (biased4BitFun v).toReal ^ 2 = _
      simp [biased4BitFun, (Finset.mem_filter.mp hv).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, biased4Bit_card_one, nsmul_eq_mul]
    norm_num
  rw [h0, h1]
  norm_num

/-- **Joint non-degenerate non-vacuity witness for `binaryPolyESE` and Equation (1)**:
with irreducible `f4 = X^4 + X + 1` (`deg f4 = 4`), strictly shorter key length `ℓ = 3 < 4`,
security parameter `ε = 1 / 2`, collision-entropy bound `t = 3`, and the strictly non-uniform
full-support source `biased4BitPMF`, every hypothesis of `binaryPolyESE_dist_le_of_keyLength`,
`binaryPolyESE_predicate_advantage_le_of_keyLength`, `chunked_binaryPolyESE_dist_le`, and
`collisionEntropy_lt_entropy_of_not_uniformOnSupport` holds simultaneously, yielding
`H₂ < H`, `dist ≤ 1 / 4`, and 2-chunk `dist ≤ 1 / 2`. -/
theorem nonvacuity_binaryPolyESE :
    Irreducible f4 ∧
      3 < f4.natDegree ∧
      (∀ m, biased4BitPMF m ≠ 0) ∧
      collisionEntropy biased4BitPMF < entropy biased4BitPMF ∧
      (3 : ℝ) ≤ collisionEntropy biased4BitPMF ∧
      eseKeyLength f4.natDegree 3 (1 / 2) ≤ (3 : ℕ) ∧
      dist ((binaryPolyESE f4 3).marginalCiphertextDist biased4BitPMF)
        (uniformOfFintype ((Fin f4.natDegree → ZMod 2) × (Fin f4.natDegree → ZMod 2))) ≤ 1 / 4 ∧
      dist
        (pi fun _ : Fin 2 ↦ (binaryPolyESE f4 3).marginalCiphertextDist biased4BitPMF)
        (uniformOfFintype (Fin 2 → (Fin f4.natDegree → ZMod 2) × (Fin f4.natDegree → ZMod 2))) ≤
        1 / 2 := by
  have hfull : ∀ m, biased4BitPMF m ≠ 0 := by
    intro m
    change biased4BitFun m ≠ 0
    unfold biased4BitFun
    split_ifs <;> simp
  have hnot_unif : biased4BitPMF ≠ uniformOfFintype (Fin f4.natDegree → ZMod 2) := by
    intro h
    have h0 := congrArg (fun p : PMF (Fin f4.natDegree → ZMod 2) ↦ (p 0).toReal) h
    have hlhs : (biased4BitPMF 0).toReal = (12 : ℝ)⁻¹ := by
      change (biased4BitFun 0).toReal = _
      simp [biased4BitFun]
    have hrhs : (uniformOfFintype (Fin f4.natDegree → ZMod 2) 0).toReal = (16 : ℝ)⁻¹ := by
      rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      simp [natDegree_f4]
    rw [hlhs, hrhs] at h0
    norm_num at h0
  have hlt_ent : collisionEntropy biased4BitPMF < entropy biased4BitPMF := by
    refine lt_of_le_of_ne (collisionEntropy_le_entropy biased4BitPMF) fun heq ↦ ?_
    exact hnot_unif ((collisionEntropy_eq_entropy_iff_uniform_of_fullSupport
      biased4BitPMF hfull).mp heq)
  have h3_le : (3 : ℝ) ≤ collisionEntropy biased4BitPMF := by
    rw [le_collisionEntropy_iff, collisionProbability_biased4BitPMF]
    norm_num
  have hkey : eseKeyLength f4.natDegree 3 (1 / 2) ≤ (3 : ℕ) := by
    rw [eseKeyLength_le_iff, natDegree_f4]
    have hlog : Real.logb 2 (1 / (1 / 2 : ℝ)) = 1 := by
      norm_num
    rw [hlog]
    norm_num
  have hdist1 :
      dist ((binaryPolyESE f4 3).marginalCiphertextDist biased4BitPMF)
        (uniformOfFintype ((Fin f4.natDegree → ZMod 2) × (Fin f4.natDegree → ZMod 2))) ≤ 1 / 4 := by
    have h := binaryPolyESE_dist_le_of_keyLength irreducible_f4 (by rw [natDegree_f4]; omega)
      biased4BitPMF (t := 3) (ε := 1 / 2) (by norm_num) h3_le hkey
    linarith
  have hdist2 :
      dist
        (pi fun _ : Fin 2 ↦ (binaryPolyESE f4 3).marginalCiphertextDist biased4BitPMF)
        (uniformOfFintype (Fin 2 → (Fin f4.natDegree → ZMod 2) × (Fin f4.natDegree → ZMod 2))) ≤
        1 / 2 := by
    have h := chunked_binaryPolyESE_dist_le irreducible_f4 (C := 2) (fun _ ↦ 3)
      (fun _ ↦ by rw [natDegree_f4]; omega) (fun _ ↦ biased4BitPMF) (t := fun _ ↦ 3) (ε := 1 / 2)
      (by norm_num) (fun _ ↦ h3_le) (fun _ ↦ hkey)
    linarith
  exact ⟨irreducible_f4, by rw [natDegree_f4]; omega, hfull, hlt_ent, h3_le, hkey, hdist1, hdist2⟩

/-! ### Non-degenerate witness for lossless compression (`main.tex` §4) -/

private noncomputable def dyadic3Fun : Fin 3 → ℝ≥0∞
  | 0 => (2 : ℝ≥0∞)⁻¹
  | 1 => (4 : ℝ≥0∞)⁻¹
  | 2 => (4 : ℝ≥0∞)⁻¹

/-- Concrete non-uniform 3-symbol source `(1 / 2, 1 / 4, 1 / 4)` with optimal prefix-free Huffman
code `[false], [true, false], [true, true]`. -/
noncomputable def dyadic3PMF : PMF (Fin 3) :=
  ⟨dyadic3Fun, by
    have hsum : ∑ i : Fin 3, dyadic3Fun i = 1 := by
      rw [Fin.sum_univ_three]
      have htoReal : (dyadic3Fun 0 + dyadic3Fun 1 + dyadic3Fun 2).toReal = (1 : ℝ≥0∞).toReal := by
        simp only [dyadic3Fun]
        rw [ENNReal.toReal_add (by finiteness) (by finiteness),
          ENNReal.toReal_add (by finiteness) (by finiteness),
          ENNReal.toReal_inv, ENNReal.toReal_inv]
        norm_num
      exact (ENNReal.toReal_eq_toReal_iff' (by simp [dyadic3Fun])
        ENNReal.one_ne_top).mp htoReal
    exact hsum ▸ hasSum_fintype dyadic3Fun⟩

/-- Prefix-free Huffman code for `dyadic3PMF`: `0 ↦ [false]`, `1 ↦ [true, false]`,
`2 ↦ [true, true]`. -/
def huffman3Code : Fin 3 → List Bool
  | 0 => [false]
  | 1 => [true, false]
  | 2 => [true, true]

/-- **Joint non-degenerate witness for lossless compression (`main.tex` §4, lines 463–468)**:
`huffman3Code` is injective and prefix-free without `[]` on the non-uniform full-support source
`dyadic3PMF`, achieving `collisionEntropy < entropy = expectedCodeLength = 3 / 2`. -/
theorem nonvacuity_lossless_compression :
    Set.InjOn huffman3Code dyadic3PMF.support ∧
      IsPrefixFree (huffman3Code '' dyadic3PMF.support) ∧
      [] ∉ huffman3Code '' dyadic3PMF.support ∧
      collisionEntropy dyadic3PMF < entropy dyadic3PMF ∧
      expectedCodeLength dyadic3PMF huffman3Code = 3 / 2 := by
  have hfull : ∀ i : Fin 3, dyadic3PMF i ≠ 0 := by
    intro i
    change dyadic3Fun i ≠ 0
    fin_cases i <;> simp [dyadic3Fun]
  have hinj : Function.Injective huffman3Code := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [huffman3Code] at hij ⊢
  have hpf : IsPrefixFree (huffman3Code '' dyadic3PMF.support) := by
    rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ hpref
    fin_cases i <;> fin_cases j <;> simp [huffman3Code] at hpref ⊢
  have hnil : [] ∉ huffman3Code '' dyadic3PMF.support := by
    rintro ⟨i, _, hi⟩
    fin_cases i <;> simp [huffman3Code] at hi
  have hnot_unif : dyadic3PMF ≠ uniformOfFintype (Fin 3) := by
    intro h
    have h0 := congrArg (fun p : PMF (Fin 3) ↦ (p 0).toReal) h
    have hlhs : (dyadic3PMF 0).toReal = (2 : ℝ)⁻¹ := by
      change (dyadic3Fun 0).toReal = _
      simp [dyadic3Fun]
    have hrhs : (uniformOfFintype (Fin 3) 0).toReal = (3 : ℝ)⁻¹ := by
      simp [uniformOfFintype_apply]
    rw [hlhs, hrhs] at h0
    norm_num at h0
  have hlt : collisionEntropy dyadic3PMF < entropy dyadic3PMF :=
    lt_of_le_of_ne (collisionEntropy_le_entropy dyadic3PMF) fun heq ↦
      hnot_unif ((collisionEntropy_eq_entropy_iff_uniform_of_fullSupport dyadic3PMF hfull).mp heq)
  have hexp : expectedCodeLength dyadic3PMF huffman3Code = 3 / 2 := by
    rw [expectedCodeLength_eq_sum, Fin.sum_univ_three]
    change (dyadic3Fun 0).toReal * ((huffman3Code 0).length : ℝ) +
      (dyadic3Fun 1).toReal * ((huffman3Code 1).length : ℝ) +
      (dyadic3Fun 2).toReal * ((huffman3Code 2).length : ℝ) = 3 / 2
    simp only [dyadic3Fun, huffman3Code, List.length_cons, List.length_nil, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    norm_num
  exact ⟨hinj.injOn, hpf, hnil, hlt, hexp⟩

/-! ### Non-degenerate witness for unbalanced `simplemult` (`main.tex` §3.1.1) -/

/-- **Joint non-degenerate witness for unbalanced `simplemult` and `t_simplemult`** (`main.tex`
§3.1.1, Eq. (2)): with `p = X^8 + X^5 + X^2 + 1` (`deg p = 8`) and `q = X^2 + X + 1` (`deg q = 2`),
exact block divisibility `(1 + deg q) ∣ (1 + deg p)` holds with `blockCount p q = 3`,
`simplemult p q = p * q`, and `simplemultEven p q + simplemultOdd p q = p * q`. -/
theorem nonvacuity_simplemult :
    let p : (ZMod 2)[X] := X ^ 8 + X ^ 5 + X ^ 2 + 1
    let q : (ZMod 2)[X] := X ^ 2 + X + 1
    p.natDegree = 8 ∧
      q.natDegree = 2 ∧
      (1 + q.natDegree) ∣ (1 + p.natDegree) ∧
      blockCount p q = 3 ∧
      simplemult p q = p * q ∧
      simplemultEven p q + simplemultOdd p q = p * q := by
  intro p q
  have hp_deg : p.natDegree = 8 := by
    have hlt : (X ^ 5 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree < (X ^ 8 : (ZMod 2)[X]).natDegree := by
      have h5 : (X ^ 5 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree ≤ 5 := by
        calc
          (X ^ 5 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree
              ≤ max (X ^ 5 + X ^ 2 : (ZMod 2)[X]).natDegree (1 : (ZMod 2)[X]).natDegree :=
                Polynomial.natDegree_add_le _ _
          _ ≤ max (max (X ^ 5 : (ZMod 2)[X]).natDegree (X ^ 2 : (ZMod 2)[X]).natDegree)
                (1 : (ZMod 2)[X]).natDegree := by
                exact max_le_max_right _ (Polynomial.natDegree_add_le _ _)
          _ ≤ 5 := by simp
      rw [Polynomial.natDegree_X_pow]
      omega
    have hrew : p = X ^ 8 + (X ^ 5 + X ^ 2 + 1) := by ring
    rw [hrew, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hq_deg : q.natDegree = 2 := by
    have hlt : (X + 1 : (ZMod 2)[X]).natDegree < (X ^ 2 : (ZMod 2)[X]).natDegree := by
      have h1 : (X + 1 : (ZMod 2)[X]).natDegree ≤ 1 := by
        calc
          (X + 1 : (ZMod 2)[X]).natDegree
              ≤ max (X : (ZMod 2)[X]).natDegree (1 : (ZMod 2)[X]).natDegree :=
                Polynomial.natDegree_add_le _ _
          _ ≤ 1 := by simp
      rw [Polynomial.natDegree_X_pow]
      omega
    have hrew : q = X ^ 2 + (X + 1) := by ring
    rw [hrew, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hdvd : (1 + q.natDegree) ∣ (1 + p.natDegree) := by
    rw [hp_deg, hq_deg]
    exact ⟨3, by norm_num⟩
  have hbc : blockCount p q = 3 := by
    rw [blockCount_eq_div_of_dvd hdvd, hp_deg, hq_deg]
  exact ⟨hp_deg, hq_deg, hdvd, hbc, simplemult_eq_mul p q, simplemultEven_add_simplemultOdd p q⟩

end Papers.arxiv_2404_16857
