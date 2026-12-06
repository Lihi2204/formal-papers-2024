module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lior Bary-Soroker, Noam Goldgraber, "Full
   Galois groups of polynomials with slowly growing coefficients", arXiv:2404.13559,
   https://arxiv.org/abs/2404.13559, DOI: https://doi.org/10.1112/blms.70008. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FunctionField.FourierAnalysis
public import Papers.arxiv_2404_13559.MultiPrimeFourier
public import Papers.arxiv_2404_13559.SquarefreeIndicator
public import Papers.arxiv_2404_13559.UniformBoxGalois

import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Uniform Coefficient $L^1$ Fourier Bound and Square-Divisor Criterion

This module formalizes Section 4.2 of Lior Bary-Soroker and Noam Goldgraber,
*Full Galois groups of polynomials with slowly growing coefficients* (`arXiv:2404.13559`),
under standard Lean axioms:

1. **Multi-prime Chinese Remainder Theorem bridge**: identifies residue tuples modulo a finite
   set of distinct primes `P : Finset Nat.Primes` with residue classes modulo `M = ∏ p ∈ P, p`
   and establishes `μ.real {ω | ∀ p : P, (ζ ω : ZMod p) = g p} = μ.real {ω | ζ ω ≡ u [ZMOD M]}`.
2. **$L^1$ Fourier norm bound for uniform random monic polynomials
   (`sum_norm_multiMonicFourier_le_of_isUniformIntIoc`)**: proves that when the
   coefficients `ζ 0, ..., ζ (n - 1)` are independent and uniform on `(a, a + L] ∩ ℤ`, the
   pushforward probability measure `ℙ_P` on `multiMonicPolys P n` satisfies
   `∑_{F ∈ 𝕄_{P, n}} ‖ℙ̂_P(T⁻ⁿ F)‖ ≤ (1 + M (M - 1) / L) ^ n`.
3. **Sufficient divisor-congruence criterion
   (`abs_nonSqFreeAlternatingSum_le_of_modEq_bound`)**: proves that if independent
   coefficients satisfy `ℙ(ζ k ≡ u [ZMOD d]) ≤ ∏_{p ∣ d} h(p)⁻¹` for all `d ∣ M` and
   `h(p)^2 > p`, then for every subset `Q ⊆ P` the alternating square-divisor sum is bounded in
   absolute value by `∏_{p ∈ Q} (h(p)^2 / p - 1)⁻¹`.

## Main declarations

* `Papers.arxiv_2404_13559.sum_norm_multiMonicFourier_le_of_isUniformIntIoc`: $L^1$ Fourier norm
  bound for independent uniform integer coefficients.
* `Papers.arxiv_2404_13559.div_sub_one_pos_of_lt_sq`: positivity of `h(p)^2 / p - 1` when
  `p < h(p)^2`.
* `Papers.arxiv_2404_13559.measureReal_forall_sq_dvd_multiReduce_le`: joint square-divisor
  probability bound `ℙ(∀ p ∈ Q, D_p^2 ∣ f_p) ≤ ∏_{p ∈ Q} h(p) ^ (-2 deg D_p)` via backward
  coefficient peeling.
* `Papers.arxiv_2404_13559.abs_nonSqFreeAlternatingSum_le_of_modEq_bound`: sufficient criterion
  for the square-divisor alternating-sum condition.

## Source correspondence

In `main.tex` (`arXiv:2404.13559`):

* Section 4.2:
  `sum_norm_multiMonicFourier_le_of_isUniformIntIoc`.
* Section 4.2:
  `div_sub_one_pos_of_lt_sq`, `measureReal_forall_sq_dvd_multiReduce_le`,
  `abs_nonSqFreeAlternatingSum_le_of_modEq_bound`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial
open scoped Polynomial LaurentSeries ENNReal

namespace Papers.arxiv_2404_13559

/-! ### 1. Multi-Prime Chinese Remainder Theorem and Coordinate Bijection -/

section MultiPrimeCRT

private lemma prod_primes_pos (S : Finset Nat.Primes) :
    0 < ∏ p ∈ S, (p : ℕ) :=
  Finset.prod_pos fun p _ ↦ p.2.pos

private lemma coprime_prod_primes_of_notMem {p : Nat.Primes} {S : Finset Nat.Primes}
    (hp : p ∉ S) :
    Nat.Coprime (p : ℕ) (∏ q ∈ S, (q : ℕ)) := by
  refine Nat.Coprime.prod_right fun q hq ↦ ?_
  have hne : (p : ℕ) ≠ (q : ℕ) := fun h ↦ hp (Subtype.ext h ▸ hq)
  exact (Nat.coprime_primes p.2 q.2).mpr hne

private lemma prime_dvd_prod_primes_iff {p : Nat.Primes} {S : Finset Nat.Primes} :
    (p : ℕ) ∣ ∏ q ∈ S, (q : ℕ) ↔ p ∈ S := by
  constructor
  · intro hdvd
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty] at hdvd
      exact absurd (Nat.eq_one_of_dvd_one hdvd) p.2.ne_one
    | insert q T hq ih =>
      rw [Finset.prod_insert hq] at hdvd
      rcases p.2.dvd_mul.mp hdvd with h1 | h2
      · have heq : (p : ℕ) = (q : ℕ) := (Nat.prime_dvd_prime_iff_eq p.2 q.2).mp h1
        exact Finset.mem_insert.mpr (Or.inl (Subtype.ext heq))
      · exact Finset.mem_insert.mpr (Or.inr (ih h2))
  · intro hp
    exact Finset.dvd_prod_of_mem (fun q : Nat.Primes ↦ (q : ℕ)) hp

private lemma exists_int_cast_eq_of_primes (S : Finset Nat.Primes)
    (g : ∀ p : S, ZMod (p.1 : ℕ)) :
    ∃ u : ℤ, ∀ p : S, (u : ZMod (p.1 : ℕ)) = g p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, fun p ↦ absurd p.2 (Finset.notMem_empty p.1)⟩
  | insert q T hq ih =>
    obtain ⟨v, hv⟩ := ih (fun p ↦ g ⟨p.1, Finset.mem_insert_of_mem p.2⟩)
    let M : ℕ := ∏ r ∈ T, (r : ℕ)
    have hM_ne : NeZero M := ⟨(prod_primes_pos T).ne'⟩
    have hcop : Nat.Coprime (q : ℕ) M := coprime_prod_primes_of_notMem hq
    let a : ℕ := (g ⟨q, Finset.mem_insert_self q T⟩).val
    let b : ℕ := (v : ZMod M).val
    let c := Nat.chineseRemainder hcop a b
    refine ⟨(c.1 : ℤ), fun p ↦ ?_⟩
    by_cases hpq : p.1 = q
    · have hp_eq : p = ⟨q, Finset.mem_insert_self q T⟩ := Subtype.ext hpq
      subst hp_eq
      have hmod : (c.1 : ZMod (q : ℕ)) = (a : ZMod (q : ℕ)) :=
        (ZMod.natCast_eq_natCast_iff c.1 a (q : ℕ)).mpr c.2.1
      have hcast : ((c.1 : ℤ) : ZMod (q : ℕ)) = (c.1 : ZMod (q : ℕ)) := Int.cast_natCast c.1
      rw [hcast, hmod]
      exact ZMod.natCast_zmod_val (g ⟨q, Finset.mem_insert_self q T⟩)
    · have hpT : p.1 ∈ T := (Finset.mem_insert.mp p.2).resolve_left hpq
      have hdvd : (p.1 : ℕ) ∣ M :=
        Finset.dvd_prod_of_mem (fun r : Nat.Primes ↦ (r : ℕ)) hpT
      have hmodM : (c.1 : ZMod M) = (b : ZMod M) :=
        (ZMod.natCast_eq_natCast_iff c.1 b M).mpr c.2.2
      have hcastM : ((c.1 : ℤ) : ZMod M) = (v : ZMod M) := by
        rw [Int.cast_natCast, hmodM, ZMod.natCast_zmod_val]
      have hcastP : ((c.1 : ℤ) : ZMod (p.1 : ℕ)) = (v : ZMod (p.1 : ℕ)) := by
        have hmap := congrArg (ZMod.castHom hdvd (ZMod (p.1 : ℕ))) hcastM
        simpa only [map_intCast] using hmap
      rw [hcastP, hv ⟨p.1, hpT⟩]

private lemma forall_int_cast_zmod_eq_iff_modEq (S : Finset Nat.Primes) (u z : ℤ) :
    (∀ p : S, (z : ZMod (p.1 : ℕ)) = (u : ZMod (p.1 : ℕ))) ↔
      z ≡ u [ZMOD ((∏ p ∈ S, (p : ℕ) : ℕ) : ℤ)] := by
  induction S using Finset.induction_on with
  | empty =>
    simp [Int.ModEq]
  | insert q T hq ih =>
    rw [Finset.prod_insert hq, Nat.cast_mul]
    have hcop : Nat.Coprime (q : ℕ) (∏ r ∈ T, (r : ℕ)) := coprime_prod_primes_of_notMem hq
    have hcopZ : (((q : ℕ) : ℤ).natAbs).Coprime (((∏ r ∈ T, (r : ℕ) : ℕ) : ℤ).natAbs) := by
      simpa only [Int.natAbs_natCast] using hcop
    constructor
    · intro h
      have hq_eq : (z : ZMod (q : ℕ)) = (u : ZMod (q : ℕ)) :=
        h ⟨q, Finset.mem_insert_self q T⟩
      have hq_mod : z ≡ u [ZMOD ((q : ℕ) : ℤ)] :=
        (ZMod.intCast_eq_intCast_iff z u (q : ℕ)).mp hq_eq
      have hT_mod : z ≡ u [ZMOD ((∏ r ∈ T, (r : ℕ) : ℕ) : ℤ)] :=
        ih.mp fun r ↦ h ⟨r.1, Finset.mem_insert_of_mem r.2⟩
      exact (Int.modEq_and_modEq_iff_modEq_mul hcopZ).mp ⟨hq_mod, hT_mod⟩
    · intro hmod p
      have ⟨hq_mod, hT_mod⟩ := (Int.modEq_and_modEq_iff_modEq_mul hcopZ).mpr hmod
      by_cases hpq : p.1 = q
      · have hp_eq : p = ⟨q, Finset.mem_insert_self q T⟩ := Subtype.ext hpq
        subst hp_eq
        exact (ZMod.intCast_eq_intCast_iff z u (q : ℕ)).mpr hq_mod
      · have hpT : p.1 ∈ T := (Finset.mem_insert.mp p.2).resolve_left hpq
        exact ih.mpr hT_mod ⟨p.1, hpT⟩

private lemma exists_modEq_set_eq (S : Finset Nat.Primes)
    (g : ∀ p : S, ZMod (p.1 : ℕ)) :
    ∃ u : ℤ, ∀ z : ℤ,
      (∀ p : S, (z : ZMod (p.1 : ℕ)) = g p) ↔
        z ≡ u [ZMOD ((∏ p ∈ S, (p : ℕ) : ℕ) : ℤ)] := by
  obtain ⟨u, hu⟩ := exists_int_cast_eq_of_primes S g
  refine ⟨u, fun z ↦ ?_⟩
  have hrew : (∀ p : S, (z : ZMod (p.1 : ℕ)) = g p) ↔
      (∀ p : S, (z : ZMod (p.1 : ℕ)) = (u : ZMod (p.1 : ℕ))) := by
    constructor <;> intro h p
    · rw [h p, hu p]
    · rw [h p, hu p]
  exact hrew.trans (forall_int_cast_zmod_eq_iff_modEq S u z)

/-- The finite ring `∏ p : P, ZMod p` of simultaneous residue tuples modulo `P`. -/
private abbrev MultiResidue (P : Finset Nat.Primes) : Type :=
  ∀ p : P, ZMod (p.1 : ℕ)

private lemma card_multiResidue (P : Finset Nat.Primes) :
    Fintype.card (MultiResidue P) = ∏ p ∈ P, (p : ℕ) := by
  rw [Fintype.card_pi]
  simp only [ZMod.card]
  exact Finset.prod_attach P (fun p : Nat.Primes ↦ (p : ℕ))

/-- Bijection between `multiMonicPolys P n` and `Fin n → MultiResidue P` via coefficient
extraction. -/
private noncomputable def multiMonicEquiv (P : Finset Nat.Primes) (n : ℕ) :
    {F : ∀ p : P, (ZMod (p.1 : ℕ))[X] // F ∈ multiMonicPolys P n} ≃
      (Fin n → MultiResidue P) where
  toFun F i p := (F.1 p).coeff i.1
  invFun v :=
    ⟨fun p ↦ monicOfCoeffs n (fun k ↦ if hk : k < n then v ⟨k, hk⟩ p else 0), by
      rw [mem_multiMonicPolys]
      intro p
      exact ⟨monicOfCoeffs_monic n _, natDegree_monicOfCoeffs n _⟩⟩
  left_inv F := by
    apply Subtype.ext
    funext p
    have ⟨hmon, hdeg⟩ := ((mem_multiMonicPolys P n).mp F.2) p
    ext k
    rw [coeff_monicOfCoeffs]
    by_cases hk : k < n
    · simp [hk]
    · by_cases hkn : k = n
      · subst hkn
        simp [← hdeg, hmon.leadingCoeff]
      · simp only [hk, hkn, ↓reduceIte]
        exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  right_inv v := by
    refine _root_.funext fun i ↦ _root_.funext fun p ↦ ?_
    simp [coeff_monicOfCoeffs, i.2]

private lemma sum_multiMonicPolys_eq_sum_fin {α : Type*} [AddCommMonoid α]
    (P : Finset Nat.Primes) (n : ℕ)
    (φ : (∀ p : P, (ZMod (p.1 : ℕ))[X]) → α) :
    ∑ F ∈ multiMonicPolys P n, φ F =
      ∑ v : Fin n → MultiResidue P, φ ((multiMonicEquiv P n).symm v).1 := by
  rw [← Finset.sum_attach (multiMonicPolys P n) (fun F ↦ φ F)]
  exact Fintype.sum_equiv (multiMonicEquiv P n) _ _ fun F ↦ by
    simp only [Equiv.symm_apply_apply]

end MultiPrimeCRT

/-! ### 2. Lemma 4.2: $L^1$ Fourier Norm Bound for Uniform Random Monic Polynomials -/

section L1FourierBound

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma measurableSet_forall_zmod_eq {ζ : Ω → ℤ} (hζ : Measurable ζ)
    (P : Finset Nat.Primes) (g : MultiResidue P) :
    MeasurableSet {ω | ∀ p : P, (ζ ω : ZMod (p.1 : ℕ)) = g p} := by
  have hpre : {ω | ∀ p : P, (ζ ω : ZMod (p.1 : ℕ)) = g p} =
      ζ ⁻¹' {z : ℤ | ∀ p : P, (z : ZMod (p.1 : ℕ)) = g p} := rfl
  rw [hpre]
  exact hζ MeasurableSet.of_discrete

private lemma pushforwardProb_monicOfCoeffs_eq_prod {μ : Measure Ω}
    {n : ℕ} {ζ : ℕ → Ω → ℤ} (hindep : iIndepFun ζ μ)
    (P : Finset Nat.Primes) {G : ∀ p : P, (ZMod (p.1 : ℕ))[X]}
    (hG : G ∈ multiMonicPolys P n) :
    pushforwardProb μ (fun ω ↦ monicOfCoeffs n (fun k ↦ ζ k ω)) P G =
      ∏ i : Fin n, μ.real {ω | ∀ p : P, (ζ i.1 ω : ZMod (p.1 : ℕ)) = (G p).coeff i.1} := by
  have hGspec := (mem_multiMonicPolys P n).mp hG
  have hset :
      {ω | multiReduce P (monicOfCoeffs n (fun k ↦ ζ k ω)) = G} =
        ⋂ i ∈ Finset.range n,
          ζ i ⁻¹' {z : ℤ | ∀ p : P, (z : ZMod (p.1 : ℕ)) = (G p).coeff i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Set.mem_preimage]
    constructor
    · intro hEq i hi p
      have hp := congrArg (fun f : (ZMod (p.1 : ℕ))[X] ↦ f.coeff i) (congrFun hEq p)
      simpa [multiReduce_monicOfCoeffs_apply, coeff_monicOfCoeffs, hi] using hp
    · intro h
      refine _root_.funext fun p ↦ ?_
      rw [multiReduce_monicOfCoeffs_apply]
      ext k
      rw [coeff_monicOfCoeffs]
      by_cases hk : k < n
      · simpa [hk] using h k hk p
      · by_cases hkn : k = n
        · subst hkn
          have ⟨hm, hd⟩ := hGspec p
          simp [← hd, hm.leadingCoeff]
        · have ⟨_, hd⟩ := hGspec p
          simp only [hk, hkn, ↓reduceIte]
          exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  rw [pushforwardProb_def, hset, measureReal_def,
    hindep.measure_inter_preimage_eq_mul (Finset.range n) (fun _ _ ↦ MeasurableSet.of_discrete),
    ENNReal.toReal_prod, Finset.prod_range]
  rfl

private lemma single_one_sum_aux {k : Type*} [AddCommMonoid k] {ι : Type*} (s : Finset ι)
    (f : ι → k) :
    HahnSeries.single (1 : ℤ) (∑ i ∈ s, f i) = ∑ i ∈ s, HahnSeries.single (1 : ℤ) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, HahnSeries.single_add, ih, Finset.sum_insert ha]

private lemma multiAddChar_shiftPoly_eq_prod (P : Finset Nat.Primes) (n : ℕ)
    (F G : ∀ p : P, (ZMod (p.1 : ℕ))[X]) :
    multiAddChar P
        (fun p ↦ LaurentSeries.shiftPoly n (F p) *
          LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (G p)) =
      ∏ i : Fin n,
        ∏ p : P,
          LaurentSeries.ffAddChar
            (HahnSeries.single 1 ((G p).coeff i.1 * (F p).coeff (n - 1 - i.1))) := by
  have hcoord :
      ∀ p : P,
        LaurentSeries.ffAddChar
            (LaurentSeries.shiftPoly n (F p) *
              LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (G p)) =
          ∏ i : Fin n,
            LaurentSeries.ffAddChar
              (HahnSeries.single 1 ((G p).coeff i.1 * (F p).coeff (n - 1 - i.1))) := by
    intro p
    rw [LaurentSeries.ffAddChar_eq_single_one,
      LaurentSeries.shiftPoly_mul_polyToLaurentInf_comm,
      LaurentSeries.resInf_shiftPoly_mul_eq_sum]
    rw [single_one_sum_aux (k := ZMod (p.1 : ℕ)) (Finset.range n)
      (fun i ↦ (G p).coeff i * (F p).coeff (n - 1 - i)),
      LaurentSeries.ffAddChar_sum, Finset.prod_range]
  rw [multiAddChar_def]
  calc ∏ p : P,
          LaurentSeries.ffAddChar
            (LaurentSeries.shiftPoly n (F p) *
              LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (G p))
      = ∏ p : P, ∏ i : Fin n,
          LaurentSeries.ffAddChar
            (HahnSeries.single 1 ((G p).coeff i.1 * (F p).coeff (n - 1 - i.1))) :=
        Finset.prod_congr rfl fun p _ ↦ hcoord p
    _ = ∏ i : Fin n, ∏ p : P,
          LaurentSeries.ffAddChar
            (HahnSeries.single 1 ((G p).coeff i.1 * (F p).coeff (n - 1 - i.1))) :=
        Finset.prod_comm

private lemma multiMonicFourier_pushforwardProb_eq_prod {μ : Measure Ω}
    {n : ℕ} {ζ : ℕ → Ω → ℤ} (hindep : iIndepFun ζ μ)
    (P : Finset Nat.Primes) (F : ∀ p : P, (ZMod (p.1 : ℕ))[X]) :
    multiMonicFourier P n
        (fun G ↦ (pushforwardProb μ (fun ω ↦ monicOfCoeffs n (fun k ↦ ζ k ω)) P G : ℂ))
        (fun p ↦ LaurentSeries.shiftPoly n (F p)) =
      ∏ i : Fin n,
        ∑ g : MultiResidue P,
          (μ.real {ω | ∀ p : P, (ζ i.1 ω : ZMod (p.1 : ℕ)) = g p} : ℂ) *
            ∏ p : P,
              LaurentSeries.ffAddChar
                (HahnSeries.single 1 (g p * (F p).coeff (n - 1 - i.1))) := by
  rw [multiMonicFourier_def]
  have hcongr :
      ∑ G ∈ multiMonicPolys P n,
          (pushforwardProb μ (fun ω ↦ monicOfCoeffs n (fun k ↦ ζ k ω)) P G : ℂ) *
            multiAddChar P
              (fun p ↦ LaurentSeries.shiftPoly n (F p) *
                LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (G p)) =
        ∑ G ∈ multiMonicPolys P n,
          ∏ i : Fin n,
            ((μ.real {ω | ∀ p : P, (ζ i.1 ω : ZMod (p.1 : ℕ)) = (G p).coeff i.1} : ℂ) *
              ∏ p : P,
                LaurentSeries.ffAddChar
                  (HahnSeries.single 1 ((G p).coeff i.1 * (F p).coeff (n - 1 - i.1)))) := by
    refine Finset.sum_congr rfl fun G hG ↦ ?_
    rw [pushforwardProb_monicOfCoeffs_eq_prod hindep P hG,
      multiAddChar_shiftPoly_eq_prod P n F G, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [hcongr, sum_multiMonicPolys_eq_sum_fin]
  have hrew :
      ∀ v : Fin n → MultiResidue P,
        (∏ i : Fin n,
          ((μ.real {ω | ∀ p : P,
              (ζ i.1 ω : ZMod (p.1 : ℕ)) = (((multiMonicEquiv P n).symm v).1 p).coeff i.1} : ℂ) *
            ∏ p : P,
              LaurentSeries.ffAddChar
                (HahnSeries.single 1
                  ((((multiMonicEquiv P n).symm v).1 p).coeff i.1 *
                    (F p).coeff (n - 1 - i.1))))) =
          ∏ i : Fin n,
            ((μ.real {ω | ∀ p : P, (ζ i.1 ω : ZMod (p.1 : ℕ)) = v i p} : ℂ) *
              ∏ p : P,
                LaurentSeries.ffAddChar
                  (HahnSeries.single 1 (v i p * (F p).coeff (n - 1 - i.1)))) := by
    intro v
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hcoeff : ∀ p : P, (((multiMonicEquiv P n).symm v).1 p).coeff i.1 = v i p := fun p ↦ by
      simp [multiMonicEquiv, coeff_monicOfCoeffs, i.2]
    simp_rw [hcoeff]
  simp_rw [hrew]
  exact (Fintype.prod_sum fun (i : Fin n) (g : MultiResidue P) ↦
    (μ.real {ω | ∀ p : P, (ζ i.1 ω : ZMod (p.1 : ℕ)) = g p} : ℂ) *
      ∏ p : P,
        LaurentSeries.ffAddChar (HahnSeries.single 1 (g p * (F p).coeff (n - 1 - i.1)))).symm

private lemma sum_measureReal_multiResidue_eq_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ζ : Ω → ℤ} (hζ : Measurable ζ) (P : Finset Nat.Primes) :
    ∑ g : MultiResidue P, μ.real {ω | ∀ p : P, (ζ ω : ZMod (p.1 : ℕ)) = g p} = 1 := by
  have hunion :
      (Set.univ : Set Ω) =
        ⋃ g ∈ (Finset.univ : Finset (MultiResidue P)),
          {ω | ∀ p : P, (ζ ω : ZMod (p.1 : ℕ)) = g p} := by
    ext ω
    simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_univ, Set.mem_ofPred_eq, true_iff]
    exact ⟨fun p ↦ (ζ ω : ZMod (p.1 : ℕ)), trivial, fun _ ↦ rfl⟩
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (MultiResidue P)))
        (fun g : MultiResidue P ↦ {ω | ∀ p : P, (ζ ω : ZMod (p.1 : ℕ)) = g p}) := by
    intro g₁ _ g₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    apply hne
    exact _root_.funext fun p ↦ (h₁ p).symm.trans (h₂ p)
  have h := measureReal_biUnion_finset (μ := μ) hdisj
    (fun g _ ↦ measurableSet_forall_zmod_eq hζ P g)
  rw [← hunion, probReal_univ] at h
  exact h.symm

private lemma sum_prod_ffAddChar_eq_zero_of_exists_ne_zero (P : Finset Nat.Primes)
    (a : MultiResidue P) (ha : ∃ p : P, a p ≠ 0) :
    ∑ g : MultiResidue P,
      ∏ p : P, LaurentSeries.ffAddChar (HahnSeries.single 1 (g p * a p)) = 0 := by
  have hps :
      (∏ p : P, ∑ x : ZMod (p.1 : ℕ), LaurentSeries.ffAddChar (HahnSeries.single 1 (x * a p))) =
        ∑ g : MultiResidue P,
          ∏ p : P, LaurentSeries.ffAddChar (HahnSeries.single 1 (g p * a p)) :=
    Fintype.prod_sum fun (p : P) (x : ZMod (p.1 : ℕ)) ↦
      LaurentSeries.ffAddChar (HahnSeries.single 1 (x * a p))
  rw [← hps]
  obtain ⟨p₀, hp₀⟩ := ha
  refine Finset.prod_eq_zero (Finset.mem_univ p₀) ?_
  have hcomm :
      ∑ x : ZMod (p₀.1 : ℕ),
          LaurentSeries.ffAddChar (HahnSeries.single 1 (x * a p₀)) =
        ∑ x : ZMod (p₀.1 : ℕ),
          LaurentSeries.ffAddChar (HahnSeries.single 1 (a p₀ * x)) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [mul_comm]
  rw [hcomm, LaurentSeries.sum_ffAddChar_single_one (a p₀), ite_eq_right hp₀]

private lemma norm_coord_fourier_factor_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : ℤ} {L : ℕ} {ζ : Ω → ℤ} (hζ : IsUniformIntIoc μ ζ a L)
    (P : Finset Nat.Primes) (c : MultiResidue P) :
    ‖∑ g : MultiResidue P,
        (μ.real {ω | ∀ p : P, (ζ ω : ZMod (p.1 : ℕ)) = g p} : ℂ) *
          ∏ p : P, LaurentSeries.ffAddChar (HahnSeries.single 1 (g p * c p))‖ ≤
      if c = 0 then 1 else ((∏ p ∈ P, (p : ℕ) : ℕ) : ℝ) / (L : ℝ) := by
  let M : ℕ := ∏ p ∈ P, (p : ℕ)
  by_cases hc : c = 0
  · rw [ite_eq_left hc]
    have hprod1 :
        ∀ g : MultiResidue P,
          ∏ p : P, LaurentSeries.ffAddChar (HahnSeries.single 1 (g p * c p)) = 1 := fun g ↦ by
      refine Finset.prod_eq_one fun p _ ↦ ?_
      have hcp : c p = 0 := congrFun hc p
      have h0 : HahnSeries.single (1 : ℤ) (0 : ZMod (p.1 : ℕ)) = 0 := by ext m; simp
      rw [hcp, mul_zero, h0, LaurentSeries.ffAddChar_zero]
    simp_rw [hprod1, mul_one, ← Complex.ofReal_sum,
      sum_measureReal_multiResidue_eq_one hζ.measurable P, Complex.ofReal_one, norm_one]
    exact le_rfl
  · rw [ite_eq_right hc]
    have hex : ∃ p : P, c p ≠ 0 := by
      by_contra h
      push Not at h
      exact hc (_root_.funext fun p ↦ h p)
    have hzero :
        ∑ g : MultiResidue P,
            ((1 / (M : ℝ) : ℝ) : ℂ) *
              ∏ p : P, LaurentSeries.ffAddChar (HahnSeries.single 1 (g p * c p)) = 0 := by
      rw [← Finset.mul_sum, sum_prod_ffAddChar_eq_zero_of_exists_ne_zero P c hex, mul_zero]
    have hsub :
        ∑ g : MultiResidue P,
            (μ.real {ω | ∀ p : P, (ζ ω : ZMod (p.1 : ℕ)) = g p} : ℂ) *
              ∏ p : P, LaurentSeries.ffAddChar (HahnSeries.single 1 (g p * c p)) =
          ∑ g : MultiResidue P,
            (((μ.real {ω | ∀ p : P, (ζ ω : ZMod (p.1 : ℕ)) = g p} - 1 / (M : ℝ) : ℝ) : ℂ)) *
              ∏ p : P, LaurentSeries.ffAddChar (HahnSeries.single 1 (g p * c p)) := by
      rw [← sub_zero (∑ g : MultiResidue P, _), ← hzero, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Complex.ofReal_sub, sub_mul]
    rw [hsub]
    calc ‖∑ g : MultiResidue P,
            ((μ.real {ω | ∀ p : P, (ζ ω : ZMod (p.1 : ℕ)) = g p} - 1 / (M : ℝ) : ℝ) : ℂ) *
              ∏ p : P, LaurentSeries.ffAddChar (HahnSeries.single 1 (g p * c p))‖
        ≤ ∑ g : MultiResidue P,
            ‖((μ.real {ω | ∀ p : P, (ζ ω : ZMod (p.1 : ℕ)) = g p} - 1 / (M : ℝ) : ℝ) : ℂ) *
              ∏ p : P, LaurentSeries.ffAddChar (HahnSeries.single 1 (g p * c p))‖ :=
          norm_sum_le _ _
      _ = ∑ g : MultiResidue P,
            |μ.real {ω | ∀ p : P, (ζ ω : ZMod (p.1 : ℕ)) = g p} - 1 / (M : ℝ)| := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
          have h1 : ∏ p : P, ‖LaurentSeries.ffAddChar (HahnSeries.single 1 (g p * c p))‖ = 1 :=
            Finset.prod_eq_one fun p _ ↦ LaurentSeries.norm_ffAddChar _
          rw [h1, mul_one]
      _ ≤ ∑ _ : MultiResidue P, (1 / (L : ℝ)) := by
          refine Finset.sum_le_sum fun g _ ↦ ?_
          obtain ⟨u, hu⟩ := exists_modEq_set_eq P g
          have hset_eq : {ω | ∀ p : P, (ζ ω : ZMod (p.1 : ℕ)) = g p} =
              {ω | ζ ω ≡ u [ZMOD (M : ℤ)]} := by
            ext ω
            exact hu (ζ ω)
          rw [hset_eq]
          exact hζ.abs_measureReal_modEq_sub_inv_le M (prod_primes_pos P) u
      _ = (M : ℝ) / (L : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, card_multiResidue P, nsmul_eq_mul, mul_one_div]

/-- **$L^1$ Fourier norm bound for independent uniform integer coefficients**: for a random monic
polynomial `f(X) = X^n + ∑_{k < n} ζ_k X^k` with independent coefficients uniform on
`(a, a + L] ∩ ℤ` and any finite set of primes `P` with product `M = ∏_{p ∈ P} p`,
`∑_{F ∈ 𝕄_{P, n}} ‖ℙ̂_P(T⁻ⁿ F)‖ ≤ (1 + M (M - 1) / L) ^ n`. -/
theorem sum_norm_multiMonicFourier_le_of_isUniformIntIoc
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : ℤ} {L n : ℕ} {ζ : ℕ → Ω → ℤ}
    (hindep : iIndepFun ζ μ) (hunif : ∀ k < n, IsUniformIntIoc μ (ζ k) a L)
    (P : Finset Nat.Primes) :
    ∑ F ∈ multiMonicPolys P n,
      ‖multiMonicFourier P n
          (fun G ↦ (pushforwardProb μ (fun ω ↦ monicOfCoeffs n (fun k ↦ ζ k ω)) P G : ℂ))
          (fun p ↦ LaurentSeries.shiftPoly n (F p))‖ ≤
      (1 + ((∏ p ∈ P, (p : ℕ) : ℕ) : ℝ) * (((∏ p ∈ P, (p : ℕ) : ℕ) : ℝ) - 1) / (L : ℝ)) ^ n := by
  classical
  let M : ℕ := ∏ p ∈ P, (p : ℕ)
  have hM_pos : 1 ≤ M := prod_primes_pos P
  let w : MultiResidue P → ℝ := fun c ↦ if c = 0 then 1 else (M : ℝ) / (L : ℝ)
  have hbound :
      ∀ F ∈ multiMonicPolys P n,
        ‖multiMonicFourier P n
            (fun G ↦ (pushforwardProb μ (fun ω ↦ monicOfCoeffs n (fun k ↦ ζ k ω)) P G : ℂ))
            (fun p ↦ LaurentSeries.shiftPoly n (F p))‖ ≤
          ∏ i : Fin n, w (fun p ↦ (F p).coeff (n - 1 - i.1)) := by
    intro F _
    rw [multiMonicFourier_pushforwardProb_eq_prod hindep P F, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    exact norm_coord_fourier_factor_le (hunif i.1 i.2) P (fun p ↦ (F p).coeff (n - 1 - i.1))
  have hsum_le :
      ∑ F ∈ multiMonicPolys P n,
          ‖multiMonicFourier P n
              (fun G ↦ (pushforwardProb μ (fun ω ↦ monicOfCoeffs n (fun k ↦ ζ k ω)) P G : ℂ))
              (fun p ↦ LaurentSeries.shiftPoly n (F p))‖ ≤
        ∑ F ∈ multiMonicPolys P n, ∏ i : Fin n, w (fun p ↦ (F p).coeff (n - 1 - i.1)) :=
    Finset.sum_le_sum hbound
  have hrev_eq :
      ∑ F ∈ multiMonicPolys P n, ∏ i : Fin n, w (fun p ↦ (F p).coeff (n - 1 - i.1)) =
        ∑ v : Fin n → MultiResidue P, ∏ i : Fin n, w (v i) := by
    rw [sum_multiMonicPolys_eq_sum_fin]
    refine Fintype.sum_equiv (Equiv.arrowCongr (Fin.revPerm) (Equiv.refl (MultiResidue P)))
      _ _ fun v ↦ ?_
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hlt : n - 1 - i.1 < n := by omega
    have hval : (Fin.revPerm i).1 = n - 1 - i.1 := by
      rw [show (Fin.revPerm i).1 = i.rev.1 from rfl, Fin.val_rev]
      omega
    have hcoeff : ∀ p : P,
        (((multiMonicEquiv P n).symm v).1 p).coeff (n - 1 - i.1) = v (Fin.revPerm i) p := fun p ↦ by
      simp only [multiMonicEquiv, Equiv.coe_fn_symm_mk, coeff_monicOfCoeffs, hlt, ↓reduceIte]
      exact congrArg (fun j : Fin n ↦ v j p) (Fin.ext hval.symm)
    have hfun : (fun p : P ↦ (((multiMonicEquiv P n).symm v).1 p).coeff (n - 1 - i.1)) =
        v (Fin.revPerm i) := _root_.funext hcoeff
    rw [hfun]
    have hrev_inv : (Equiv.arrowCongr Fin.revPerm (Equiv.refl (MultiResidue P))) v i =
        v (Fin.revPerm.symm i) := rfl
    rw [hrev_inv]
    have hsymm : Fin.revPerm.symm i = Fin.revPerm i := rfl
    rw [hsymm]
  have hsum_w : ∑ c : MultiResidue P, w c = 1 + (M : ℝ) * ((M : ℝ) - 1) / (L : ℝ) := by
    have h0 : (0 : MultiResidue P) ∈ (Finset.univ : Finset (MultiResidue P)) := Finset.mem_univ 0
    rw [← Finset.add_sum_erase _ _ h0]
    have hw0 : w 0 = 1 := ite_eq_left rfl
    have hrest :
        ∑ c ∈ (Finset.univ : Finset (MultiResidue P)).erase 0, w c =
          ((M - 1 : ℕ) : ℝ) * ((M : ℝ) / (L : ℝ)) := by
      have hconst : ∀ c ∈ (Finset.univ : Finset (MultiResidue P)).erase 0,
          w c = (M : ℝ) / (L : ℝ) := fun c hc ↦ ite_eq_right (Finset.mem_erase.mp hc).1
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem h0,
        Finset.card_univ, card_multiResidue P, nsmul_eq_mul]
    rw [hw0, hrest, Nat.cast_sub hM_pos, Nat.cast_one]
    ring
  calc ∑ F ∈ multiMonicPolys P n,
          ‖multiMonicFourier P n
              (fun G ↦ (pushforwardProb μ (fun ω ↦ monicOfCoeffs n (fun k ↦ ζ k ω)) P G : ℂ))
              (fun p ↦ LaurentSeries.shiftPoly n (F p))‖
      ≤ ∑ v : Fin n → MultiResidue P, ∏ i : Fin n, w (v i) := hsum_le.trans_eq hrev_eq
    _ = ∏ _ : Fin n, ∑ c : MultiResidue P, w c := (Fintype.prod_sum fun _ c ↦ w c).symm
    _ = (1 + (M : ℝ) * ((M : ℝ) - 1) / (L : ℝ)) ^ n := by
        rw [hsum_w, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end L1FourierBound

/-! ### 3. Lemma 4.3: Sufficient Divisor-Congruence Criterion -/

section ConvenientCond3

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Positivity of `h(p) ^ 2 / p - 1` whenever `p < h(p) ^ 2`. -/
theorem div_sub_one_pos_of_lt_sq {p : Nat.Primes} {hp_val : ℝ}
    (hlt : (p : ℝ) < hp_val ^ 2) :
    0 < hp_val ^ 2 / (p : ℝ) - 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.2.pos
  have h1 : 1 < hp_val ^ 2 / (p : ℝ) := (one_lt_div hp_pos).mpr hlt
  linarith

private lemma dvd_monicOfCoeffs_iff_low_coeffs {F : Type*} [Field F]
    {M : F[X]} (hM : M.Monic) {n : ℕ} (hMn : M.natDegree ≤ n) (c : ℕ → F) :
    M ∣ monicOfCoeffs n c ↔
      ∀ k < M.natDegree,
        c k = -((X ^ n + ∑ j ∈ Finset.Ico M.natDegree n, C (c j) * X ^ j) %ₘ M).coeff k := by
  set m : ℕ := M.natDegree
  set top : F[X] := X ^ n + ∑ j ∈ Finset.Ico m n, C (c j) * X ^ j
  set bot : F[X] := ∑ k ∈ Finset.range m, C (c k) * X ^ k
  have hsplit : monicOfCoeffs n c = top + bot := by
    rw [monicOfCoeffs_def]
    have hrange : Finset.range n = Finset.range m ∪ Finset.Ico m n := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range m) (Finset.Ico m n) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2
      omega
    rw [hrange, Finset.sum_union hdisj]
    dsimp only [top, bot]
    abel
  have hcoeff_sum : ∀ (s : Finset ℕ) (k : ℕ),
      (∑ j ∈ s, C (c j) * X ^ j).coeff k = ∑ j ∈ s, (C (c j) * X ^ j).coeff k := by
    intro s k
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, coeff_add, ih]
  have hbot_coeff : ∀ k : ℕ, bot.coeff k = if k < m then c k else 0 := by
    intro k
    dsimp only [bot]
    rw [hcoeff_sum]
    simp only [coeff_C_mul_X_pow]
    by_cases hk : k < m
    · rw [ite_eq_left hk, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro hkm; exact absurd (Finset.mem_range.mpr hk) hkm
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjm := Finset.mem_range.mp hj
      simp [show k ≠ j by omega]
  have hM_deg : M.degree = (m : WithBot ℕ) := degree_eq_natDegree hM.ne_zero
  have hbot_deg : bot.degree < M.degree := by
    rw [hM_deg]
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).2 fun k hk ↦ ?_
    exact (degree_C_mul_X_pow_le k (c k)).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))
  have hrem_deg : (top %ₘ M).degree < M.degree :=
    degree_modByMonic_lt top hM
  have hsum_deg : (top %ₘ M + bot).degree < M.degree :=
    (degree_add_le _ _).trans_lt (max_lt hrem_deg hbot_deg)
  have hdvd_iff : M ∣ top + bot ↔ M ∣ top %ₘ M + bot := by
    have heq : (top %ₘ M + bot) - (top + bot) = M * -(top /ₘ M) := by
      have hdiv := modByMonic_add_div top M
      calc (top %ₘ M + bot) - (top + bot)
          = top %ₘ M - top := by abel
        _ = top %ₘ M - (top %ₘ M + M * (top /ₘ M)) := by rw [hdiv]
        _ = M * -(top /ₘ M) := by ring
    exact (dvd_iff_dvd_of_dvd_sub (heq ▸ dvd_mul_right M (-(top /ₘ M)))).symm
  rw [hsplit, hdvd_iff, ← modByMonic_eq_zero_iff_dvd hM,
    (modByMonic_eq_self_iff hM).mpr hsum_deg]
  constructor
  · intro h0 k hk
    have hc0 := congrArg (fun f : F[X] ↦ f.coeff k) h0
    rw [coeff_add, hbot_coeff k, ite_eq_left hk, coeff_zero] at hc0
    exact eq_neg_of_add_eq_zero_right hc0
  · intro h
    ext k
    rw [coeff_add, coeff_zero]
    by_cases hk : k < m
    · rw [hbot_coeff k, ite_eq_left hk, h k hk, add_neg_cancel]
    · rw [hbot_coeff k, ite_eq_right hk, add_zero]
      have hge : M.degree ≤ (k : WithBot ℕ) := by
        rw [hM_deg]
        exact WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hk)
      exact coeff_eq_zero_of_degree_lt (hrem_deg.trans_le hge)

private lemma sum_measureReal_zmod_filter_eq {μ : Measure Ω} [IsFiniteMeasure μ]
    {ζ : Ω → ℤ} (hζ : Measurable ζ) (P S : Finset Nat.Primes) (hS : S ⊆ P)
    (y : MultiResidue S) :
    ∑ x ∈ Finset.univ.filter (fun x : MultiResidue P ↦ ∀ p : S, x ⟨p.1, hS p.2⟩ = y p),
        μ.real {ω | ∀ p : P, (ζ ω : ZMod (p.1 : ℕ)) = x p} =
      μ.real {ω | ∀ p : S, (ζ ω : ZMod (p.1 : ℕ)) = y p} := by
  have hunion :
      {ω | ∀ p : S, (ζ ω : ZMod (p.1 : ℕ)) = y p} =
        ⋃ x ∈ Finset.univ.filter (fun x : MultiResidue P ↦ ∀ p : S, x ⟨p.1, hS p.2⟩ = y p),
          {ω | ∀ p : P, (ζ ω : ZMod (p.1 : ℕ)) = x p} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨fun p ↦ (ζ ω : ZMod (p.1 : ℕ)), ?_⟩
      exact ⟨fun p ↦ h p, fun _ ↦ rfl⟩
    · rintro ⟨x, hx, hω⟩ p
      rw [hω ⟨p.1, hS p.2⟩, hx p]
  have hdisj :
      Set.PairwiseDisjoint
        (↑(Finset.univ.filter (fun x : MultiResidue P ↦ ∀ p : S, x ⟨p.1, hS p.2⟩ = y p)))
        (fun x : MultiResidue P ↦ {ω | ∀ p : P, (ζ ω : ZMod (p.1 : ℕ)) = x p}) := by
    intro x₁ _ x₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    apply hne
    refine _root_.funext fun p ↦ ?_
    exact (h₁ p).symm.trans (h₂ p)
  rw [hunion, measureReal_biUnion_finset hdisj (fun x _ ↦ measurableSet_forall_zmod_eq hζ P x)]

/-- Backward-peeling sum bound on `Fin t → MultiResidue P`: if each coordinate `k < t` is
constrained on a prime subset `S k ⊆ P` to a target value determined purely by coordinates
strictly larger than `k`, then the total product probability is at most the product of the
coordinatewise congruence upper bounds. -/
private lemma sum_prod_le_of_upper_triangular_constraints
    {μ : Measure Ω} [IsFiniteMeasure μ] (P : Finset Nat.Primes) :
    ∀ (t : ℕ) (ζ : Fin t → Ω → ℤ) (_hζ : ∀ k : Fin t, Measurable (ζ k))
      (S : Fin t → Finset Nat.Primes) (hS : ∀ k : Fin t, S k ⊆ P)
      (target : ∀ (k : Fin t), (Fin t → MultiResidue P) → MultiResidue (S k))
      (_htarget : ∀ (k : Fin t) (v₁ v₂ : Fin t → MultiResidue P),
        (∀ j : Fin t, k < j → v₁ j = v₂ j) → target k v₁ = target k v₂)
      (B : Fin t → ℝ) (_hB_nn : ∀ k : Fin t, 0 ≤ B k)
      (_hbound : ∀ (k : Fin t) (y : MultiResidue (S k)),
        μ.real {ω | ∀ p : S k, (ζ k ω : ZMod (p.1 : ℕ)) = y p} ≤ B k),
      ∑ v ∈ Finset.univ.filter (fun v : Fin t → MultiResidue P ↦
          ∀ (k : Fin t) (p : S k), v k ⟨p.1, hS k p.2⟩ = target k v p),
        ∏ k : Fin t, μ.real {ω | ∀ p : P, (ζ k ω : ZMod (p.1 : ℕ)) = v k p} ≤
        ∏ k : Fin t, B k := by
  intro t
  induction t with
  | zero =>
    intro ζ _ S _ target _ B _ _
    simp
  | succ t ih =>
    intro ζ hζ S hS target htarget B hB_nn hbound
    let e : (MultiResidue P × (Fin t → MultiResidue P)) ≃ (Fin (t + 1) → MultiResidue P) :=
      { toFun := fun x ↦ Fin.cases x.1 x.2
        invFun := fun v ↦ (v 0, fun k ↦ v k.succ)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (_root_.funext fun _ ↦ rfl)
        right_inv := fun v ↦ _root_.funext fun k ↦ by cases k using Fin.cases <;> rfl }
    have he0 : ∀ x : MultiResidue P, ∀ w : Fin t → MultiResidue P, e (x, w) 0 = x :=
      fun _ _ ↦ rfl
    have he_succ : ∀ (x : MultiResidue P) (w : Fin t → MultiResidue P) (k : Fin t),
        e (x, w) k.succ = w k := fun _ _ _ ↦ rfl
    let targetTail : ∀ (k : Fin t), (Fin t → MultiResidue P) → MultiResidue (S k.succ) :=
      fun k w ↦ target k.succ (e (0, w))
    have htargetTail : ∀ (k : Fin t) (w₁ w₂ : Fin t → MultiResidue P),
        (∀ j : Fin t, k < j → w₁ j = w₂ j) → targetTail k w₁ = targetTail k w₂ := by
      intro k w₁ w₂ hw
      refine htarget k.succ (e (0, w₁)) (e (0, w₂)) fun j hj ↦ ?_
      cases j using Fin.cases with
      | zero => exact absurd hj (Fin.not_lt_zero _)
      | succ j' =>
        have hj' : k < j' := Fin.succ_lt_succ_iff.mp hj
        rw [he_succ, he_succ, hw j' hj']
    have htarget_succ : ∀ (k : Fin t) (x : MultiResidue P) (w : Fin t → MultiResidue P),
        target k.succ (e (x, w)) = targetTail k w := by
      intro k x w
      refine htarget k.succ (e (x, w)) (e (0, w)) fun j hj ↦ ?_
      cases j using Fin.cases with
      | zero => exact absurd hj (Fin.not_lt_zero _)
      | succ j' => rw [he_succ, he_succ]
    have htarget_zero : ∀ (x : MultiResidue P) (w : Fin t → MultiResidue P),
        target 0 (e (x, w)) = target 0 (e (0, w)) := by
      intro x w
      refine htarget 0 (e (x, w)) (e (0, w)) fun j hj ↦ ?_
      cases j using Fin.cases with
      | zero => exact absurd hj (lt_irrefl _)
      | succ j' => rw [he_succ, he_succ]
    let filtTail : Finset (Fin t → MultiResidue P) :=
      Finset.univ.filter fun w ↦
        ∀ (k : Fin t) (p : S k.succ), w k ⟨p.1, hS k.succ p.2⟩ = targetTail k w p
    let filtHead : (Fin t → MultiResidue P) → Finset (MultiResidue P) :=
      fun w ↦ Finset.univ.filter fun x ↦
        ∀ p : S 0, x ⟨p.1, hS 0 p.2⟩ = target 0 (e (0, w)) p
    have hsum_eq :
        ∑ v ∈ Finset.univ.filter (fun v : Fin (t + 1) → MultiResidue P ↦
            ∀ (k : Fin (t + 1)) (p : S k), v k ⟨p.1, hS k p.2⟩ = target k v p),
          ∏ k : Fin (t + 1), μ.real {ω | ∀ p : P, (ζ k ω : ZMod (p.1 : ℕ)) = v k p} =
        ∑ w ∈ filtTail,
          (∑ x ∈ filtHead w, μ.real {ω | ∀ p : P, (ζ 0 ω : ZMod (p.1 : ℕ)) = x p}) *
            ∏ k : Fin t, μ.real {ω | ∀ p : P, (ζ k.succ ω : ZMod (p.1 : ℕ)) = w k p} := by
      have hsigma :
          ∑ w ∈ filtTail,
              (∑ x ∈ filtHead w, μ.real {ω | ∀ p : P, (ζ 0 ω : ZMod (p.1 : ℕ)) = x p}) *
                ∏ k : Fin t, μ.real {ω | ∀ p : P, (ζ k.succ ω : ZMod (p.1 : ℕ)) = w k p} =
            ∑ y ∈ filtTail.sigma filtHead,
              μ.real {ω | ∀ p : P, (ζ 0 ω : ZMod (p.1 : ℕ)) = y.2 p} *
                ∏ k : Fin t, μ.real {ω | ∀ p : P, (ζ k.succ ω : ZMod (p.1 : ℕ)) = y.1 k p} := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.sum_mul]
      rw [hsigma]
      symm
      refine Finset.sum_bij (fun y _ ↦ e (y.2, y.1)) ?_ ?_ ?_ ?_
      · rintro ⟨w, x⟩ hy
        simp only [Finset.mem_sigma, filtTail, filtHead, Finset.mem_filter, Finset.mem_univ,
          true_and] at hy ⊢
        intro k p
        cases k using Fin.cases with
        | zero =>
          rw [htarget_zero x w, he0]
          exact hy.2 p
        | succ k' =>
          rw [htarget_succ k' x w, he_succ]
          exact hy.1 k' p
      · rintro ⟨w₁, x₁⟩ _ ⟨w₂, x₂⟩ _ heq
        have hpair := e.injective heq
        cases hpair
        rfl
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨⟨fun k ↦ v k.succ, v 0⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, filtTail, filtHead, Finset.mem_filter, Finset.mem_univ,
            true_and]
          have he_v : e (v 0, fun k ↦ v k.succ) = v := e.apply_symm_apply v
          constructor
          · intro k p
            have h1 := hv k.succ p
            rw [← he_v, htarget_succ] at h1
            exact h1
          · intro p
            have h0 := hv 0 p
            rw [← he_v, htarget_zero] at h0
            exact h0
        · exact e.apply_symm_apply v
      · rintro ⟨w, x⟩ _
        rw [Fin.prod_univ_succ]
        congr 1
    rw [hsum_eq, Fin.prod_univ_succ]
    calc ∑ w ∈ filtTail,
            (∑ x ∈ filtHead w, μ.real {ω | ∀ p : P, (ζ 0 ω : ZMod (p.1 : ℕ)) = x p}) *
              ∏ k : Fin t, μ.real {ω | ∀ p : P, (ζ k.succ ω : ZMod (p.1 : ℕ)) = w k p}
        ≤ ∑ w ∈ filtTail,
            B 0 * ∏ k : Fin t, μ.real {ω | ∀ p : P, (ζ k.succ ω : ZMod (p.1 : ℕ)) = w k p} := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)
          rw [sum_measureReal_zmod_filter_eq (hζ 0) P (S 0) (hS 0) (target 0 (e (0, w)))]
          exact hbound 0 (target 0 (e (0, w)))
      _ = B 0 * ∑ w ∈ filtTail,
            ∏ k : Fin t, μ.real {ω | ∀ p : P, (ζ k.succ ω : ZMod (p.1 : ℕ)) = w k p} :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ B 0 * ∏ k : Fin t, B k.succ := by
          refine mul_le_mul_of_nonneg_left ?_ (hB_nn 0)
          exact ih (fun k ↦ ζ k.succ) (fun k ↦ hζ k.succ) (fun k ↦ S k.succ) (fun k ↦ hS k.succ)
            targetTail htargetTail (fun k ↦ B k.succ) (fun k ↦ hB_nn k.succ)
            (fun k y ↦ hbound k.succ y)

/-- **Joint square-divisor probability bound**: under independent coefficients satisfying
`ℙ(ζ k ≡ u [ZMOD d]) ≤ ∏_{p ∣ d} h(p)⁻¹` for all `d ∣ ∏_{p ∈ P} p`, for any subset `Q ⊆ P` and
monic divisors `D_p` of degrees `degs p ≤ n / 2`,
`ℙ(∀ p ∈ Q, D_p^2 ∣ f_p) ≤ ∏_{p ∈ Q} h(p) ^ (-2 deg D_p)`. -/
theorem measureReal_forall_sq_dvd_multiReduce_le
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {ζ : ℕ → Ω → ℤ}
    (hindep : iIndepFun ζ μ) (hmeas : ∀ k < n, Measurable (ζ k))
    (P : Finset Nat.Primes) (h : Nat.Primes → ℝ)
    (hh_nn : ∀ p ∈ P, 0 ≤ h p)
    (hmod : ∀ d : ℕ, d ∣ ∏ p ∈ P, (p : ℕ) → ∀ (u : ℤ) (k : ℕ), k < n →
      μ.real {ω | ζ k ω ≡ u [ZMOD (d : ℤ)]} ≤
        ∏ p ∈ P.filter (fun p : Nat.Primes ↦ (p : ℕ) ∣ d), (h p)⁻¹)
    (Q : Finset P) (degs : Q → ℕ) (hdegs : ∀ p : Q, 2 * degs p ≤ n)
    (D : ∀ p : Q, (ZMod (p.1.1 : ℕ))[X])
    (hD : ∀ p : Q, D p ∈ monicPolysOfNatDegree (ZMod (p.1.1 : ℕ)) (degs p)) :
    μ.real {ω | ∀ p : Q, (D p) ^ 2 ∣
        multiReduce P (monicOfCoeffs n (fun k ↦ ζ k ω)) p.1} ≤
      ∏ p : Q, ((h p.1.1)⁻¹) ^ (2 * degs p) := by
  classical
  let M : ∀ p : Q, (ZMod (p.1.1 : ℕ))[X] := fun p ↦ (D p) ^ 2
  have hM_mon : ∀ p : Q, (M p).Monic := fun p ↦
    ((mem_monicPolysOfNatDegree (degs p)).mp (hD p)).1.pow 2
  have hM_deg : ∀ p : Q, (M p).natDegree = 2 * degs p := fun p ↦ by
    have ⟨hm, hd⟩ := (mem_monicPolysOfNatDegree (degs p)).mp (hD p)
    rw [Monic.natDegree_pow hm, hd]
  let Qatt : Fin n → Finset Q := fun k ↦ Finset.univ.filter (fun p : Q ↦ k.1 < 2 * degs p)
  let Sk : Fin n → Finset Nat.Primes := fun k ↦ (Qatt k).image (fun p : Q ↦ p.1.1)
  have hSk_sub : ∀ k : Fin n, Sk k ⊆ P := by
    intro k q hq
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
    exact p.1.2
  have hQ_of_Sk : ∀ (k : Fin n) (q : Sk k), ∃ p : Q, p.1.1 = q.1 ∧ k.1 < 2 * degs p := by
    intro k q
    obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp q.2
    exact ⟨p, hpq, (Finset.mem_filter.mp hp).2⟩
  let qToQ : ∀ (k : Fin n), Sk k → Q := fun k q ↦ (hQ_of_Sk k q).choose
  have hqToQ_val : ∀ (k : Fin n) (q : Sk k), (qToQ k q).1.1 = q.1 :=
    fun k q ↦ (hQ_of_Sk k q).choose_spec.1
  have hqToQ_lt : ∀ (k : Fin n) (q : Sk k), k.1 < 2 * degs (qToQ k q) :=
    fun k q ↦ (hQ_of_Sk k q).choose_spec.2
  let targetForQ : ∀ (p : Q) (k : Fin n), (Fin n → MultiResidue P) → ZMod (p.1.1 : ℕ) :=
    fun p k v ↦
      -((X ^ n + ∑ j ∈ Finset.Ico (2 * degs p) n,
          C (if hj : j < n then v ⟨j, hj⟩ p.1 else 0) * X ^ j) %ₘ (M p)).coeff k.1
  let target : ∀ (k : Fin n), (Fin n → MultiResidue P) → MultiResidue (Sk k) :=
    fun k v q ↦ ZMod.cast (targetForQ (qToQ k q) k v)
  have htarget_upper : ∀ (k : Fin n) (v₁ v₂ : Fin n → MultiResidue P),
      (∀ j : Fin n, k < j → v₁ j = v₂ j) → target k v₁ = target k v₂ := by
    intro k v₁ v₂ hv
    refine _root_.funext fun q ↦ ?_
    dsimp only [target, targetForQ]
    have hsum :
        (∑ j ∈ Finset.Ico (2 * degs (qToQ k q)) n,
          C (if hj : j < n then v₁ ⟨j, hj⟩ (qToQ k q).1 else 0) * X ^ j) =
        (∑ j ∈ Finset.Ico (2 * degs (qToQ k q)) n,
          C (if hj : j < n then v₂ ⟨j, hj⟩ (qToQ k q).1 else 0) * X ^ j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ge : 2 * degs (qToQ k q) ≤ j := (Finset.mem_Ico.mp hj).1
      have hj_lt : j < n := (Finset.mem_Ico.mp hj).2
      have hkj : k < ⟨j, hj_lt⟩ := Fin.mk_lt_mk.mpr (lt_of_lt_of_le (hqToQ_lt k q) hj_ge)
      simp only [hj_lt, ↓reduceDIte, hv ⟨j, hj_lt⟩ hkj]
    rw [hsum]
  let filt : Finset (Fin n → MultiResidue P) :=
    Finset.univ.filter fun v ↦
      ∀ (k : Fin n) (q : Sk k), v k ⟨q.1, hSk_sub k q.2⟩ = target k v q
  have hcast_zmod : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (x : ZMod m₁),
      (ZMod.cast x : ZMod m₂) = hm ▸ x := by
    rintro m₁ _ rfl x
    exact congrFun ZMod.cast_id' x
  have hsub_union :
      {ω | ∀ p : Q, (D p) ^ 2 ∣ multiReduce P (monicOfCoeffs n (fun k ↦ ζ k ω)) p.1} =
        ⋃ v ∈ filt,
          {ω | ∀ (k : Fin n) (p : P), (ζ k.1 ω : ZMod (p.1 : ℕ)) = v k p} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, filt, Finset.mem_filter, Finset.mem_univ,
      true_and]
    let vω : Fin n → MultiResidue P := fun k p ↦ (ζ k.1 ω : ZMod (p.1 : ℕ))
    have hiff :
        (∀ p : Q, (D p) ^ 2 ∣ multiReduce P (monicOfCoeffs n (fun k ↦ ζ k ω)) p.1) ↔
          (∀ (k : Fin n) (q : Sk k), vω k ⟨q.1, hSk_sub k q.2⟩ = target k vω q) := by
      have hdiv_iff : ∀ p : Q,
          (D p) ^ 2 ∣ multiReduce P (monicOfCoeffs n (fun k ↦ ζ k ω)) p.1 ↔
            ∀ k : Fin n, k.1 < 2 * degs p → vω k p.1 = targetForQ p k vω := by
        intro p
        rw [multiReduce_monicOfCoeffs_apply,
          dvd_monicOfCoeffs_iff_low_coeffs (hM_mon p) ((hM_deg p).le.trans (hdegs p)), hM_deg p]
        have hpoly :
            (∑ j ∈ Finset.Ico (2 * degs p) n, C (ζ j ω : ZMod (p.1.1 : ℕ)) * X ^ j) =
            (∑ j ∈ Finset.Ico (2 * degs p) n,
              C (if hj : j < n then vω ⟨j, hj⟩ p.1 else 0) * X ^ j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [vω, (Finset.mem_Ico.mp hj).2, ↓reduceDIte]
        constructor
        · intro h k hk
          have h1 := h k.1 hk
          dsimp only [vω, targetForQ]
          rw [h1, hpoly]
        · intro h k hk
          have hkn : k < n := lt_of_lt_of_le hk (hdegs p)
          have h1 := h ⟨k, hkn⟩ hk
          dsimp only [vω, targetForQ] at h1
          rw [h1, hpoly]
      simp_rw [hdiv_iff]
      constructor
      · intro h k q
        have h1 := h (qToQ k q) k (hqToQ_lt k q)
        dsimp only [target]
        have hprime_eq : (qToQ k q).1 = ⟨q.1, hSk_sub k q.2⟩ :=
          Subtype.ext (hqToQ_val k q)
        have hnat_eq : ((qToQ k q).1.1 : ℕ) = (q.1 : ℕ) :=
          congrArg (fun p : Nat.Primes ↦ (p : ℕ)) (hqToQ_val k q)
        rw [hcast_zmod hnat_eq]
        have hsubst : ∀ {p₁ p₂ : P} (hp : p₁ = p₂) (x : ZMod (p₁.1 : ℕ)),
            vω k p₂ = (congrArg (fun p : P ↦ (p.1 : ℕ)) hp ▸ x) ↔ vω k p₁ = x := by
          rintro p₁ _ rfl x; rfl
        exact (hsubst hprime_eq _).mpr h1
      · intro h p k hk
        have hq_mem : p.1.1 ∈ Sk k :=
          Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hk⟩, rfl⟩
        have h1 := h k ⟨p.1.1, hq_mem⟩
        have hp_eq : qToQ k ⟨p.1.1, hq_mem⟩ = p := by
          apply Subtype.ext
          apply Subtype.ext
          exact hqToQ_val k ⟨p.1.1, hq_mem⟩
        dsimp only [target] at h1
        have hnat_eq : ((qToQ k ⟨p.1.1, hq_mem⟩).1.1 : ℕ) = (p.1.1 : ℕ) :=
          congrArg (fun q' : Q ↦ (q'.1.1 : ℕ)) hp_eq
        rw [hcast_zmod hnat_eq] at h1
        have hcast_t : ∀ (p₁ p₂ : Q) (hp : p₁ = p₂) (hq : p₁.1.1 = p₂.1.1),
            (congrArg (fun x : Nat.Primes ↦ (x : ℕ)) hq ▸ targetForQ p₁ k vω :
              ZMod (p₂.1.1 : ℕ)) = targetForQ p₂ k vω := by
          rintro p₁ _ rfl _; rfl
        rw [hcast_t (qToQ k ⟨p.1.1, hq_mem⟩) p hp_eq (hqToQ_val k ⟨p.1.1, hq_mem⟩)] at h1
        exact h1
    constructor
    · intro h
      exact ⟨vω, ⟨hiff.mp h, fun _ _ ↦ rfl⟩⟩
    · rintro ⟨v, hv, hEq⟩
      have hveq : vω = v := _root_.funext fun k ↦ _root_.funext fun p ↦ hEq k p
      rw [hiff, hveq]
      exact hv
  have hdisj :
      Set.PairwiseDisjoint (↑filt)
        (fun v : Fin n → MultiResidue P ↦
          {ω | ∀ (k : Fin n) (p : P), (ζ k.1 ω : ZMod (p.1 : ℕ)) = v k p}) := by
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    apply hne
    refine _root_.funext fun k ↦ _root_.funext fun p ↦ ?_
    exact (h₁ k p).symm.trans (h₂ k p)
  have hmeas_v : ∀ v : Fin n → MultiResidue P,
      MeasurableSet {ω | ∀ (k : Fin n) (p : P), (ζ k.1 ω : ZMod (p.1 : ℕ)) = v k p} := fun v ↦ by
    have heq : {ω | ∀ (k : Fin n) (p : P), (ζ k.1 ω : ZMod (p.1 : ℕ)) = v k p} =
        ⋂ k : Fin n, {ω | ∀ p : P, (ζ k.1 ω : ZMod (p.1 : ℕ)) = v k p} := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun k ↦ measurableSet_forall_zmod_eq (hmeas k.1 k.2) P (v k)
  rw [hsub_union, measureReal_biUnion_finset hdisj (fun v _ ↦ hmeas_v v)]
  have hfactor : ∀ v : Fin n → MultiResidue P,
      μ.real {ω | ∀ (k : Fin n) (p : P), (ζ k.1 ω : ZMod (p.1 : ℕ)) = v k p} =
        ∏ k : Fin n, μ.real {ω | ∀ p : P, (ζ k.1 ω : ZMod (p.1 : ℕ)) = v k p} := by
    intro v
    have hset :
        {ω | ∀ (k : Fin n) (p : P), (ζ k.1 ω : ZMod (p.1 : ℕ)) = v k p} =
          ⋂ i ∈ Finset.range n,
            ζ i ⁻¹' {z : ℤ | ∀ p : P, (z : ZMod (p.1 : ℕ)) =
              if hi : i < n then v ⟨i, hi⟩ p else 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Set.mem_preimage]
      constructor
      · intro h i hi p; simpa [hi] using h ⟨i, hi⟩ p
      · intro h k p; simpa [k.2] using h k.1 k.2 p
    rw [hset, measureReal_def,
      hindep.measure_inter_preimage_eq_mul (Finset.range n) (fun _ _ ↦ MeasurableSet.of_discrete),
      ENNReal.toReal_prod, Finset.prod_range]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [k.2, measureReal_def]
  simp_rw [hfactor]
  let B : Fin n → ℝ := fun k ↦ ∏ q ∈ Sk k, (h q)⁻¹
  have hB_nn : ∀ k : Fin n, 0 ≤ B k := fun k ↦
    Finset.prod_nonneg fun q hq ↦ inv_nonneg.mpr (hh_nn q (hSk_sub k hq))
  have hB_bound : ∀ (k : Fin n) (y : MultiResidue (Sk k)),
      μ.real {ω | ∀ p : Sk k, (ζ k.1 ω : ZMod (p.1 : ℕ)) = y p} ≤ B k := by
    intro k y
    obtain ⟨u, hu⟩ := exists_modEq_set_eq (Sk k) y
    have hset : {ω | ∀ p : Sk k, (ζ k.1 ω : ZMod (p.1 : ℕ)) = y p} =
        {ω | ζ k.1 ω ≡ u [ZMOD ((∏ q ∈ Sk k, (q : ℕ) : ℕ) : ℤ)]} := by
      ext ω; exact hu (ζ k.1 ω)
    rw [hset]
    have hdvd : (∏ q ∈ Sk k, (q : ℕ)) ∣ (∏ p ∈ P, (p : ℕ)) :=
      Finset.prod_dvd_prod_of_subset _ _ (fun p : Nat.Primes ↦ (p : ℕ)) (hSk_sub k)
    have hfilt_eq : P.filter (fun p : Nat.Primes ↦ (p : ℕ) ∣ ∏ q ∈ Sk k, (q : ℕ)) = Sk k := by
      ext p
      simp only [Finset.mem_filter, prime_dvd_prod_primes_iff]
      exact ⟨fun h ↦ h.2, fun hp ↦ ⟨hSk_sub k hp, hp⟩⟩
    have hb := hmod (∏ q ∈ Sk k, (q : ℕ)) hdvd u k.1 k.2
    rwa [hfilt_eq] at hb
  have hpeel := sum_prod_le_of_upper_triangular_constraints P n (fun k ↦ ζ k.1)
    (fun k ↦ hmeas k.1 k.2) Sk hSk_sub target htarget_upper B hB_nn hB_bound
  refine hpeel.trans_eq ?_
  have hswap :
      ∀ k : Fin n,
        ∏ q ∈ Sk k, (h q)⁻¹ = ∏ p : Q, if k.1 < 2 * degs p then (h p.1.1)⁻¹ else 1 := by
    intro k
    rw [← Finset.prod_filter]
    have hinj : Set.InjOn (fun p : Q ↦ p.1.1) (Qatt k : Set Q) := by
      intro p₁ _ p₂ _ heq
      exact Subtype.ext (Subtype.ext heq)
    exact Finset.prod_image (f := fun q : Nat.Primes ↦ (h q)⁻¹) hinj
  dsimp only [B]
  simp_rw [hswap]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [← Finset.prod_filter, Finset.prod_const]
  congr 1
  have hcard : (Finset.univ.filter fun k : Fin n ↦ k.1 < 2 * degs p).card = 2 * degs p := by
    have hbij :
        (Finset.univ.filter fun k : Fin n ↦ k.1 < 2 * degs p) =
          (Finset.range (2 * degs p)).attach.image
            (fun j ↦ ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) (hdegs p)⟩) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach]
      constructor
      · intro hk
        exact ⟨⟨k.1, Finset.mem_range.mpr hk⟩, rfl⟩
      · rintro ⟨⟨j, hj⟩, rfl⟩
        exact Finset.mem_range.mp hj
    rw [hbij, Finset.card_image_of_injective]
    · simp only [Finset.card_attach, Finset.card_range]
    · intro a b hab
      exact Subtype.ext (Fin.mk.inj hab)
  exact hcard

private lemma geom_sum_Icc_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, r ^ i ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hid : (1 - r) * ∑ i ∈ Finset.Icc 1 m, r ^ i = r - r ^ (m + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hmem : m + 1 ∉ Finset.Icc 1 m := by simp
      have hEq : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hEq, Finset.sum_insert hmem, mul_add, ih]
      ring
  have hpow_nn : 0 ≤ r ^ (m + 1) := pow_nonneg hr0 (m + 1)
  rw [le_div_iff₀ h1r]
  linarith

/-- **Sufficient divisor-congruence bound for the alternating square-divisor sum**:
if the independent coefficients `ζ_0, ..., ζ_{n-1}` satisfy
`ℙ(ζ_k ≡ u [ZMOD d]) ≤ ∏_{p ∣ d} h(p)⁻¹` for every `d ∣ ∏_{p ∈ P} p`, where `0 ≤ h(p)` and
`p < h(p) ^ 2` for all `p ∈ P`, then for every subset `Q : Finset P` the alternating
square-divisor sum is bounded in absolute value by `∏_{p ∈ Q} (h(p)^2 / p - 1)⁻¹`. -/
theorem abs_nonSqFreeAlternatingSum_le_of_modEq_bound
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {ζ : ℕ → Ω → ℤ}
    (hindep : iIndepFun ζ μ) (hmeas : ∀ k < n, Measurable (ζ k))
    (P : Finset Nat.Primes) (h : Nat.Primes → ℝ)
    (hh_nn : ∀ p ∈ P, 0 ≤ h p)
    (hh_sq : ∀ p ∈ P, (p : ℝ) < (h p) ^ 2)
    (hmod : ∀ d : ℕ, d ∣ ∏ p ∈ P, (p : ℕ) → ∀ (u : ℤ) (k : ℕ), k < n →
      μ.real {ω | ζ k ω ≡ u [ZMOD (d : ℤ)]} ≤
        ∏ p ∈ P.filter (fun p : Nat.Primes ↦ (p : ℕ) ∣ d), (h p)⁻¹)
    (Q : Finset P) :
    |nonSqFreeAlternatingSum μ (fun ω ↦ monicOfCoeffs n (fun k ↦ ζ k ω)) P Q n| ≤
      ∏ p ∈ Q, ((h p.1) ^ 2 / (p.1 : ℝ) - 1)⁻¹ := by
  classical
  have habs_le :
      |∑ degs ∈ Fintype.piFinset (fun _ : Q ↦ Finset.Icc 1 (n / 2)),
          ∑ D ∈ Fintype.piFinset
              (fun p : Q ↦ monicPolysOfNatDegree (ZMod (p.1.1 : ℕ)) (degs p)),
            (∏ p : Q, (UniqueFactorizationMonoid.moebius (D p) : ℝ)) *
              μ.real {ω | ∀ p : Q,
                (D p) ^ 2 ∣ multiReduce P (monicOfCoeffs n (fun k ↦ ζ k ω)) p.1}| ≤
        ∑ degs ∈ Fintype.piFinset (fun _ : Q ↦ Finset.Icc 1 (n / 2)),
          ∏ p : Q, ((p.1.1 : ℝ) / (h p.1.1) ^ 2) ^ (degs p) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun degs hdegs_mem ↦ ?_
    have hdegs_le : ∀ p : Q, 2 * degs p ≤ n := fun p ↦ by
      have hp := (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hdegs_mem) p)).2
      omega
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ D ∈ Fintype.piFinset
              (fun p : Q ↦ monicPolysOfNatDegree (ZMod (p.1.1 : ℕ)) (degs p)),
            |(∏ p : Q, (UniqueFactorizationMonoid.moebius (D p) : ℝ)) *
              μ.real {ω | ∀ p : Q,
                (D p) ^ 2 ∣ multiReduce P (monicOfCoeffs n (fun k ↦ ζ k ω)) p.1}|
        ≤ ∑ D ∈ Fintype.piFinset
              (fun p : Q ↦ monicPolysOfNatDegree (ZMod (p.1.1 : ℕ)) (degs p)),
            ∏ p : Q, ((h p.1.1)⁻¹) ^ (2 * degs p) := by
          refine Finset.sum_le_sum fun D hD ↦ ?_
          rw [abs_mul, abs_of_nonneg measureReal_nonneg]
          have hmu_le : |∏ p : Q, (UniqueFactorizationMonoid.moebius (D p) : ℝ)| ≤ 1 := by
            rw [Finset.abs_prod]
            calc ∏ p : Q, |(UniqueFactorizationMonoid.moebius (D p) : ℝ)|
                ≤ ∏ _p : Q, (1 : ℝ) := by
                  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun p _ ↦ ?_
                  by_cases hsf : Squarefree (D p)
                  · rw [hsf.moebius_eq]; simp
                  · rw [UniqueFactorizationMonoid.moebius_of_not_squarefree hsf]; norm_num
              _ = 1 := Finset.prod_const_one
          calc |∏ p : Q, (UniqueFactorizationMonoid.moebius (D p) : ℝ)| *
                μ.real {ω | ∀ p : Q,
                  (D p) ^ 2 ∣ multiReduce P (monicOfCoeffs n (fun k ↦ ζ k ω)) p.1}
              ≤ 1 * μ.real {ω | ∀ p : Q,
                  (D p) ^ 2 ∣ multiReduce P (monicOfCoeffs n (fun k ↦ ζ k ω)) p.1} :=
                mul_le_mul_of_nonneg_right hmu_le measureReal_nonneg
            _ = μ.real {ω | ∀ p : Q,
                  (D p) ^ 2 ∣ multiReduce P (monicOfCoeffs n (fun k ↦ ζ k ω)) p.1} := one_mul _
            _ ≤ ∏ p : Q, ((h p.1.1)⁻¹) ^ (2 * degs p) :=
                measureReal_forall_sq_dvd_multiReduce_le hindep hmeas P h hh_nn hmod Q degs
                  hdegs_le D (Fintype.mem_piFinset.mp hD)
      _ = ∏ p : Q, ((p.1.1 : ℝ) / (h p.1.1) ^ 2) ^ (degs p) := by
          rw [Finset.sum_const, Fintype.card_piFinset, nsmul_eq_mul, Nat.cast_prod,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p _ ↦ ?_
          rw [card_monicPolysOfNatDegree, Nat.card_zmod, Nat.cast_pow, inv_pow, pow_mul,
            ← inv_pow, ← mul_pow, div_eq_mul_inv]
  rw [nonSqFreeAlternatingSum_def]
  refine habs_le.trans ?_
  rw [← Finset.prod_univ_sum]
  have hprod_le :
      ∏ p : Q, ∑ i ∈ Finset.Icc 1 (n / 2), ((p.1.1 : ℝ) / (h p.1.1) ^ 2) ^ i ≤
        ∏ p : Q, ((h p.1.1) ^ 2 / (p.1.1 : ℝ) - 1)⁻¹ := by
    refine Finset.prod_le_prod₀
      (fun p _ ↦ Finset.sum_nonneg fun i _ ↦ by
        have hp_nn : (0 : ℝ) ≤ (p.1.1 : ℝ) := Nat.cast_nonneg _
        positivity)
      fun p _ ↦ ?_
    have hp_pos : (0 : ℝ) < (p.1.1 : ℝ) := Nat.cast_pos.mpr p.1.1.2.pos
    have hlt : (p.1.1 : ℝ) < (h p.1.1) ^ 2 := hh_sq p.1.1 p.1.2
    have hsq_pos : 0 < (h p.1.1) ^ 2 := hp_pos.trans hlt
    have hr0 : 0 ≤ (p.1.1 : ℝ) / (h p.1.1) ^ 2 := div_nonneg hp_pos.le hsq_pos.le
    have hr1 : (p.1.1 : ℝ) / (h p.1.1) ^ 2 < 1 := (div_lt_one hsq_pos).mpr hlt
    refine (geom_sum_Icc_le hr0 hr1 (n / 2)).trans_eq ?_
    have hne1 : (h p.1.1) ^ 2 - (p.1.1 : ℝ) ≠ 0 := by linarith
    have hh_ne : h p.1.1 ≠ 0 := fun h0 ↦ by
      rw [h0, sq, mul_zero] at hsq_pos
      exact lt_irrefl 0 hsq_pos
    field_simp [hp_pos.ne', hsq_pos.ne', hh_ne, hne1]
  refine hprod_le.trans_eq ?_
  exact Finset.prod_attach Q (fun p : P ↦ ((h p.1) ^ 2 / (p.1 : ℝ) - 1)⁻¹)

end ConvenientCond3

end Papers.arxiv_2404_13559
