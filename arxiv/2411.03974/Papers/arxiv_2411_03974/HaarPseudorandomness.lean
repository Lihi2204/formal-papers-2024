module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wonjun Lee, Hyukjoon Kwon, Gil Young Cho,
   "Fast pseudothermalization", arXiv:2411.03974, https://arxiv.org/abs/2411.03974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import Papers.arxiv_2411_03974.Defs
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2411_03974.HaarMoment

/-!
# Subset Phase Pseudorandomness and Theorem 7 (`arXiv:2411.03974`)

This module proves Aaronson et al. (2024) Theorem 2.1 (explicit trace-distance bound between the
`t`-copy random subset phase state ensemble and the `t`-copy Haar random state ensemble) and
**Theorem 7** (Section V, lines 399–423 of `arXiv:2411.03974`: erroneous sampling with negligible
failure probability implies pseudorandomness), unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2411_03974

open scoped BigOperators NNReal ENNReal ComplexOrder Matrix MatrixOrder
open Filter

/-! ### Exact Entries of `subsetPhaseEnsembleDensity` and Aaronson et al. Theorem 2.1 -/

private theorem subsetPhaseEnsembleDensity_isDensityMatrix {n k t : ℕ} (hkn : k ≤ n) :
    Cslib.Quantum.IsDensityMatrix (subsetPhaseEnsembleDensity n k t) := by
  have hKle : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hkn
  have hcardS : 0 < Fintype.card (SubsetSet n (2 ^ k)) := by
    rw [card_subsetSet]; exact Nat.choose_pos hKle
  have hcardF : 0 < Fintype.card ((Fin n → Bool) → Bool) := Fintype.card_pos
  let Ntot : ℝ := (Fintype.card (SubsetSet n (2 ^ k)) * Fintype.card ((Fin n → Bool) → Bool) : ℕ)
  have hNpos : 0 < Ntot := by positivity
  rw [subsetPhaseEnsembleDensity_eq_sum_prod]
  simp only [← Complex.ofReal_inv]
  refine isDensityMatrix_sum_smul (ι := Fin t → Fin n → Bool)
    (Finset.univ : Finset (SubsetSet n (2 ^ k) × ((Fin n → Bool) → Bool)))
    (fun _ => Ntot⁻¹) (fun _ _ => by positivity) ?_ _ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
    exact mul_inv_cancel₀ hNpos.ne'
  · intro p _
    refine isDensityMatrix_tensorPowerPureState t (norm_subsetPhaseState ?_ p.2)
    exact Finset.card_pos.mp (by rw [p.1.2]; exact Nat.two_pow_pos k)

private theorem avg_boolSign_pow (m : ℕ) :
    ((2 : ℂ)⁻¹) * (∑ b : Bool, (boolSign b) ^ m) = if Even m then 1 else 0 := by
  rw [Fintype.sum_bool]
  simp only [boolSign_true, boolSign_false, one_pow]
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hev : Even m := ⟨r, hr⟩
    simp only [hev, ↓reduceIte]
    rw [hr, show r + r = 2 * r by omega, pow_mul]
    norm_num
  · have hodd : ¬Even m := Nat.not_even_iff_odd.mpr ⟨r, hr⟩
    simp only [hodd, ↓reduceIte]
    rw [hr, pow_add, pow_mul, pow_one]
    norm_num

private theorem card_subsetSet_superset {n K : ℕ} (U : Finset (Fin n → Bool)) (hU : U.card ≤ K) :
    (Finset.univ.filter fun S : SubsetSet n K => U ⊆ S.1).card =
      Nat.choose (2 ^ n - U.card) (K - U.card) := by
  classical
  have hbij : (Finset.univ.filter fun S : SubsetSet n K => U ⊆ S.1).card =
      (Finset.powersetCard (K - U.card) (Uᶜ : Finset (Fin n → Bool))).card := by
    refine Finset.card_bij (fun S _ => S.1 \ U) ?_ ?_ ?_
    · intro S hS
      have hUS : U ⊆ S.1 := (Finset.mem_filter.mp hS).2
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
      · rw [Finset.card_sdiff_of_subset hUS, S.2]
    · intro S₁ hS₁ S₂ hS₂ hEq
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      apply Subtype.ext
      rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, hEq]
    · intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
      have hdisj : Disjoint T U := by
        rw [Finset.disjoint_left]
        intro x hxT hxU
        exact (Finset.mem_compl.mp (hTsub hxT)) hxU
      let S : SubsetSet n K :=
        ⟨T ∪ U, by rw [Finset.card_union_of_disjoint hdisj, hTcard, Nat.sub_add_cancel hU]⟩
      refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩, ?_⟩
      exact Finset.union_sdiff_cancel_right hdisj
  rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

private theorem subsetPhaseEnsembleDensity_apply_injective_left {n k t : ℕ} (hkn : k ≤ n)
    (htK : t ≤ 2 ^ k) {x y : Fin t → Fin n → Bool} (hx : Function.Injective x) :
    subsetPhaseEnsembleDensity n k t x y =
      if tupleMult x = tupleMult y then
        (((Nat.descFactorial (2 ^ k) t : ℂ) / ((2 ^ k : ℂ) ^ t)) *
          ((Nat.choose (2 ^ n) t : ℂ)⁻¹)) * symProj (Fin n → Bool) t x y
      else 0 := by
  classical
  let ι := Fin n → Bool
  let K : ℕ := 2 ^ k
  let N : ℕ := 2 ^ n
  have hKN : K ≤ N := Nat.pow_le_pow_right (by norm_num) hkn
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hcard_f : Fintype.card (ι → Bool) = 2 ^ N := by
    simp [ι, N, Fintype.card_bool, Fintype.card_fin]
  -- Evaluate the entry by separating the `S` sum and the `f` sum.
  have hterm : ∀ (S : SubsetSet n K) (f : ι → Bool),
      tensorPowerPureState t (subsetPhaseState S.1 f) x y =
        (if ∀ r : Fin t, x r ∈ S.1 ∧ y r ∈ S.1 then ((K : ℂ)⁻¹) ^ t else 0) *
          ∏ a : ι, (boolSign (f a)) ^ (tupleMult x a + tupleMult y a) := by
    intro S f
    simp only [tensorPowerPureState_apply, subsetPhaseState_apply, S.2]
    by_cases hmem : ∀ r : Fin t, x r ∈ S.1 ∧ y r ∈ S.1
    · simp only [hmem, and_self, ↓reduceIte]
      have hfactor : ∀ r : Fin t,
          (((Real.sqrt (K : ℝ))⁻¹ : ℝ) : ℂ) * boolSign (f (x r)) *
            star ((((Real.sqrt (K : ℝ))⁻¹ : ℝ) : ℂ) * boolSign (f (y r))) =
            ((K : ℂ)⁻¹) * (boolSign (f (x r)) * boolSign (f (y r))) := by
        intro r
        simp only [star_mul', star_boolSign]
        have hstar : star ((((Real.sqrt (K : ℝ))⁻¹ : ℝ) : ℂ)) =
            (((Real.sqrt (K : ℝ))⁻¹ : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        rw [hstar]
        have hsq : (((Real.sqrt (K : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (K : ℝ))⁻¹ : ℝ) : ℂ) =
            (K : ℂ)⁻¹ := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hKpos.le, Complex.ofReal_inv,
            Complex.ofReal_natCast]
        calc
          (((Real.sqrt (K : ℝ))⁻¹ : ℝ) : ℂ) * boolSign (f (x r)) *
              ((((Real.sqrt (K : ℝ))⁻¹ : ℝ) : ℂ) * boolSign (f (y r)))
            = ((((Real.sqrt (K : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (K : ℝ))⁻¹ : ℝ) : ℂ)) *
                (boolSign (f (x r)) * boolSign (f (y r))) := by ring
          _ = (K : ℂ)⁻¹ * (boolSign (f (x r)) * boolSign (f (y r))) := by rw [hsq]
      simp only [implies_true, ↓reduceIte]
      rw [Finset.prod_congr rfl fun r _ => hfactor r, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [Finset.prod_mul_distrib, prod_fiberwise_tupleMult x (fun a => boolSign (f a)),
        prod_fiberwise_tupleMult y (fun a => boolSign (f a)), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => (pow_add _ _ _).symm
    · simp only [hmem, ↓reduceIte, zero_mul]
      push Not at hmem
      rcases hmem with ⟨r0, hr0⟩
      refine Finset.prod_eq_zero (Finset.mem_univ r0) ?_
      by_cases hxr : x r0 ∈ S.1
      · have hyr : y r0 ∉ S.1 := hr0 hxr
        simp [hxr, hyr]
      · simp [hxr]
  have hsum_f : ((2 : ℂ) ^ N)⁻¹ * ∑ f : ι → Bool,
      ∏ a : ι, (boolSign (f a)) ^ (tupleMult x a + tupleMult y a) =
      if ∀ a : ι, Even (tupleMult x a + tupleMult y a) then 1 else 0 := by
    rw [← Fintype.prod_sum (fun (a : ι) (b : Bool) =>
      (boolSign b) ^ (tupleMult x a + tupleMult y a))]
    have hpowN : ((2 : ℂ) ^ N)⁻¹ = ∏ _a : ι, (2 : ℂ)⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, show Fintype.card ι = N by
        simp [ι, N, Fintype.card_bool, Fintype.card_fin], inv_pow]
    rw [hpowN, ← Finset.prod_mul_distrib]
    simp_rw [avg_boolSign_pow]
    by_cases hev : ∀ a : ι, Even (tupleMult x a + tupleMult y a)
    · simp [hev]
    · simp only [hev, ↓reduceIte]
      push Not at hev
      rcases hev with ⟨a0, ha0⟩
      exact Finset.prod_eq_zero (Finset.mem_univ a0) (by simp [ha0])
  -- Key characterization for injective `x`: `∀ a, Even (mult x a + mult y a) ↔ mult x = mult y`.
  have heven_iff : (∀ a : ι, Even (tupleMult x a + tupleMult y a)) ↔ tupleMult x = tupleMult y := by
    constructor
    · intro hev
      have hx_le_y : ∀ a : ι, tupleMult x a ≤ tupleMult y a := by
        intro a
        by_cases ha : a ∈ Finset.univ.image x
        · rcases Finset.mem_image.mp ha with ⟨r0, _, rfl⟩
          have hx1 : tupleMult x (x r0) = 1 := by
            rw [tupleMult_eq_card_filter]
            have hfilt : (Finset.univ.filter fun r : Fin t => x r = x r0) = {r0} := by
              ext r; simp [hx.eq_iff]
            rw [hfilt, Finset.card_singleton]
          rw [hx1]
          have hne0 : tupleMult y (x r0) ≠ 0 := by
            intro h0
            have := hev (x r0)
            rw [hx1, h0] at this
            exact absurd this (by decide)
          omega
        · have hx0 : tupleMult x a = 0 := by
            rw [tupleMult_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro r _ hxr
            exact ha (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hxr⟩)
          omega
      have hsum_eq : ∑ a : ι, tupleMult x a = ∑ a : ι, tupleMult y a := by
        rw [sum_tupleMult, sum_tupleMult]
      funext a
      by_contra hne
      have hlt : tupleMult x a < tupleMult y a := lt_of_le_of_ne (hx_le_y a) hne
      have hsum_lt : ∑ b : ι, tupleMult x b < ∑ b : ι, tupleMult y b :=
        Finset.sum_lt_sum (fun b _ => hx_le_y b) ⟨a, Finset.mem_univ a, hlt⟩
      omega
    · intro hEq a
      rw [hEq]
      exact ⟨tupleMult y a, rfl⟩
  -- Assemble the matrix entry.
  rw [subsetPhaseEnsembleDensity_apply]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Nat.cast_mul, mul_inv, hcard_f, Nat.cast_pow, Nat.cast_ofNat]
  calc
    ((Fintype.card (SubsetSet n K) : ℂ)⁻¹ * ((2 : ℂ) ^ N)⁻¹) *
        ((∑ S : SubsetSet n K, if ∀ r : Fin t, x r ∈ S.1 ∧ y r ∈ S.1 then ((K : ℂ)⁻¹) ^ t else 0) *
          ∑ f : ι → Bool, ∏ a : ι, (boolSign (f a)) ^ (tupleMult x a + tupleMult y a))
      = ((Fintype.card (SubsetSet n K) : ℂ)⁻¹ *
          ∑ S : SubsetSet n K, if ∀ r : Fin t, x r ∈ S.1 ∧ y r ∈ S.1 then ((K : ℂ)⁻¹) ^ t else 0) *
          (((2 : ℂ) ^ N)⁻¹ * ∑ f : ι → Bool,
            ∏ a : ι, (boolSign (f a)) ^ (tupleMult x a + tupleMult y a)) := by ring
    _ = _ := by
        simp only [hsum_f, heven_iff]
        by_cases hmult : tupleMult x = tupleMult y
        · simp only [hmult, ↓reduceIte, mul_one]
          -- Since `mult x = mult y` and `x` is injective, `img(y) = img(x)` has cardinality `t`.
          let U : Finset ι := Finset.univ.image x
          have hUcard : U.card = t := by
            rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
          have hsub_iff : ∀ S : SubsetSet n K,
              (∀ r : Fin t, x r ∈ S.1 ∧ y r ∈ S.1) ↔ U ⊆ S.1 := by
            intro S
            constructor
            · intro h a ha
              rcases Finset.mem_image.mp ha with ⟨r, _, rfl⟩
              exact (h r).1
            · intro h r
              refine ⟨h (Finset.mem_image_of_mem x (Finset.mem_univ r)), ?_⟩
              have hmy_pos : 0 < tupleMult y (y r) := by
                rw [tupleMult_eq_card_filter]
                exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
              rw [← congrFun hmult (y r), tupleMult_eq_card_filter] at hmy_pos
              rcases Finset.card_pos.mp hmy_pos with ⟨r', hr'⟩
              have hx' : x r' = y r := (Finset.mem_filter.mp hr').2
              rw [← hx']
              exact h (Finset.mem_image_of_mem x (Finset.mem_univ r'))
          have hsumS : (∑ S : SubsetSet n K,
              if ∀ r : Fin t, x r ∈ S.1 ∧ y r ∈ S.1 then ((K : ℂ)⁻¹) ^ t else 0) =
              ((Nat.choose (N - t) (K - t) : ℂ)) * ((K : ℂ)⁻¹) ^ t := by
            simp_rw [hsub_iff, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              nsmul_eq_mul]
            congr 1
            exact_mod_cast (by rw [← hUcard]; exact card_subsetSet_superset U (by omega))
          have hsym : symProj ι t x y = (Nat.factorial t : ℂ)⁻¹ := by
            rw [symProj_apply, ite_eq_left_iff.mpr fun h => absurd hmult h]
            have hprod1 : ∏ a : ι, ((tupleMult x a).factorial : ℂ) = 1 := by
              refine Finset.prod_eq_one fun a _ => ?_
              have hle1 : tupleMult x a ≤ 1 := by
                rw [tupleMult_eq_card_filter]
                exact Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ =>
                  hx ((Finset.mem_filter.mp hr₁).2.trans (Finset.mem_filter.mp hr₂).2.symm)
              interval_cases (tupleMult x a) <;> norm_num [Nat.factorial]
            rw [hprod1, mul_one]
          rw [hsumS, hsym, card_subsetSet]
          -- Binomial identity: `C(N-t, K-t) / C(N, K) = K^{\underline{t}} / (t! * C(N, t))`.
          have hbinom_nat : Nat.choose (N - t) (K - t) * Nat.choose N t * Nat.factorial t =
              Nat.choose N K * Nat.descFactorial K t := by
            have h1 : Nat.choose N K * Nat.choose K t =
                Nat.choose N t * Nat.choose (N - t) (K - t) := by
              have hmul1 := Nat.choose_mul_factorial_mul_factorial hKN
              have hmul2 : Nat.choose K t * Nat.factorial t * Nat.factorial (K - t) =
                  Nat.factorial K := Nat.choose_mul_factorial_mul_factorial htK
              have hmul3 := Nat.choose_mul_factorial_mul_factorial (htK.trans hKN)
              have hmul4 := Nat.choose_mul_factorial_mul_factorial
                (Nat.sub_le_sub_right hKN t)
              have hsub : N - t - (K - t) = N - K := by omega
              rw [hsub] at hmul4
              have hpos : 0 < Nat.factorial t * Nat.factorial (K - t) * Nat.factorial (N - K) := by
                have := Nat.factorial_pos t
                have := Nat.factorial_pos (K - t)
                have := Nat.factorial_pos (N - K)
                positivity
              have heq_fac :
                  Nat.choose N K * Nat.choose K t *
                    (Nat.factorial t * Nat.factorial (K - t) * Nat.factorial (N - K)) =
                  Nat.choose N t * Nat.choose (N - t) (K - t) *
                    (Nat.factorial t * Nat.factorial (K - t) * Nat.factorial (N - K)) := by
                calc
                  _ = Nat.choose N K * (Nat.choose K t * Nat.factorial t * Nat.factorial (K - t)) *
                        Nat.factorial (N - K) := by ring
                  _ = Nat.choose N K * Nat.factorial K * Nat.factorial (N - K) := by rw [hmul2]
                  _ = Nat.factorial N := hmul1
                  _ = Nat.choose N t * Nat.factorial t * Nat.factorial (N - t) := hmul3.symm
                  _ = Nat.choose N t * Nat.factorial t *
                        (Nat.choose (N - t) (K - t) * Nat.factorial (K - t) *
                          Nat.factorial (N - K)) := by rw [← hmul4]
                  _ = _ := by ring
              exact Nat.eq_of_mul_eq_mul_right hpos heq_fac
            have h2 := Nat.descFactorial_eq_factorial_mul_choose K t
            nlinarith
          have hbinom : (Nat.choose (N - t) (K - t) : ℂ) * (Nat.choose N t : ℂ) *
              (Nat.factorial t : ℂ) = (Nat.choose N K : ℂ) * (Nat.descFactorial K t : ℂ) := by
            exact_mod_cast hbinom_nat
          have hNK_ne : (Nat.choose N K : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.choose_pos hKN).ne'
          have hNt_ne : (Nat.choose N t : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.choose_pos (htK.trans hKN)).ne'
          have ht_ne : (Nat.factorial t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
          have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos k).ne'
          rw [show ((2 : ℂ) ^ k) = (K : ℂ) by simp [K]]
          change (Nat.choose N K : ℂ)⁻¹ * ((Nat.choose (N - t) (K - t) : ℂ) * (K : ℂ)⁻¹ ^ t) =
            ((Nat.descFactorial K t : ℂ) / (K : ℂ) ^ t * (Nat.choose N t : ℂ)⁻¹) *
              (Nat.factorial t : ℂ)⁻¹
          rw [inv_pow]
          field_simp [hNK_ne, hNt_ne, ht_ne, hK_ne]
          linear_combination hbinom
        · simp [hmult]

private theorem posSemidef_traceNorm_eq_trace_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : A.traceNorm = A.trace.re := by
  rw [Matrix.traceNorm, CFC.sqrt_unique (b := A) (by rw [hA.isHermitian.eq]) hA.nonneg]

private theorem one_sub_prod_le_sum {n : ℕ} (a : ℕ → ℝ) (ha0 : ∀ i < n, 0 ≤ a i)
    (ha1 : ∀ i < n, a i ≤ 1) :
    1 - ∏ i ∈ Finset.range n, (1 - a i) ≤ ∑ i ∈ Finset.range n, a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hih := ih (fun i hi => ha0 i (Nat.lt_succ_of_lt hi))
      (fun i hi => ha1 i (Nat.lt_succ_of_lt hi))
    have hprod_le : ∏ i ∈ Finset.range n, (1 - a i) ≤ 1 :=
      Finset.prod_le_one₀
        (fun i hi => by linarith [ha1 i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))])
        (fun i hi => by linarith [ha0 i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))])
    have han0 : 0 ≤ a n := ha0 n (Nat.lt_succ_self n)
    nlinarith

private theorem one_sub_descFactorial_div_pow_le {K t : ℕ} (htK : t ≤ K) :
    1 - (Nat.descFactorial K t : ℝ) / (K : ℝ) ^ t ≤ (t : ℝ) ^ 2 / (K : ℝ) := by
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · have ht0 : t = 0 := by omega
    subst ht0; simp
  have hK : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  have hprod : (Nat.descFactorial K t : ℝ) / (K : ℝ) ^ t =
      ∏ r ∈ Finset.range t, (1 - (r : ℝ) / (K : ℝ)) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have hpow : (K : ℝ) ^ t = ∏ _r ∈ Finset.range t, (K : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun r hr => ?_
    have hrK : r ≤ K := (Finset.mem_range.mp hr).le.trans htK
    rw [Nat.cast_sub hrK]
    field_simp [hK.ne']
  rw [hprod]
  have h1 := one_sub_prod_le_sum (n := t) (fun r => (r : ℝ) / (K : ℝ))
    (fun r _ => by positivity)
    (fun r hr => (div_le_one hK).mpr (by exact_mod_cast hr.le.trans htK))
  have hsum : ∑ r ∈ Finset.range t, (r : ℝ) / (K : ℝ) ≤ (t : ℝ) ^ 2 / (K : ℝ) := by
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hK.le
    calc
      ∑ r ∈ Finset.range t, (r : ℝ) ≤ ∑ _r ∈ Finset.range t, (t : ℝ) :=
        Finset.sum_le_sum fun r hr => by exact_mod_cast (Finset.mem_range.mp hr).le
      _ = (t : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
  exact h1.trans hsum

private theorem one_sub_choose_div_sym_le {N t : ℕ} (hNpos : 0 < N) (htN : t ≤ N) :
    1 - (Nat.choose N t : ℝ) / (Nat.choose (N + t - 1) t : ℝ) ≤ (t : ℝ) ^ 2 / (N : ℝ) := by
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · simp
  have hratio : (Nat.choose N t : ℝ) / (Nat.choose (N + t - 1) t : ℝ) =
      (Nat.descFactorial N t : ℝ) / (Nat.descFactorial (N + t - 1) t : ℝ) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose N t
    have h2 := Nat.descFactorial_eq_factorial_mul_choose (N + t - 1) t
    have hf : (Nat.factorial t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
    have h1r : (Nat.descFactorial N t : ℝ) = (Nat.factorial t : ℝ) * (Nat.choose N t : ℝ) := by
      exact_mod_cast h1
    have h2r : (Nat.descFactorial (N + t - 1) t : ℝ) =
        (Nat.factorial t : ℝ) * (Nat.choose (N + t - 1) t : ℝ) := by exact_mod_cast h2
    rw [h1r, h2r, mul_div_mul_left _ _ hf]
  rw [hratio, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    Nat.cast_prod, ← Finset.prod_div_distrib]
  have hge : ∏ r ∈ Finset.range t, (1 - (t : ℝ) / (N : ℝ)) ≤
      ∏ r ∈ Finset.range t, ((N - r : ℕ) : ℝ) / ((N + t - 1 - r : ℕ) : ℝ) := by
    have hle1 : 0 ≤ 1 - (t : ℝ) / (N : ℝ) := by
      have hle : (t : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast htN)
      linarith
    gcongr with r hr
    have hrt : r < t := Finset.mem_range.mp hr
    have hden_pos : (0 : ℝ) < ((N + t - 1 - r : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < N + t - 1 - r)
    have hN_le_den : (N : ℝ) ≤ ((N + t - 1 - r : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N ≤ N + t - 1 - r)
    have hdiff : ((N + t - 1 - r : ℕ) : ℝ) - ((N - r : ℕ) : ℝ) = ((t - 1 : ℕ) : ℝ) := by
      have : (N - r) + (t - 1) = N + t - 1 - r := by omega
      have hcast : ((N - r : ℕ) : ℝ) + ((t - 1 : ℕ) : ℝ) = ((N + t - 1 - r : ℕ) : ℝ) := by
        exact_mod_cast this
      linarith
    have hrew : ((N - r : ℕ) : ℝ) / ((N + t - 1 - r : ℕ) : ℝ) =
        1 - ((t - 1 : ℕ) : ℝ) / ((N + t - 1 - r : ℕ) : ℝ) := by
      field_simp [hden_pos.ne']
      linarith
    rw [hrew]
    have hdiv_le : ((t - 1 : ℕ) : ℝ) / ((N + t - 1 - r : ℕ) : ℝ) ≤ (t : ℝ) / (N : ℝ) := by
      calc
        ((t - 1 : ℕ) : ℝ) / ((N + t - 1 - r : ℕ) : ℝ)
          ≤ (t : ℝ) / ((N + t - 1 - r : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le t 1) hden_pos.le
        _ ≤ (t : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg t) hN hN_le_den
    linarith
  have h1 := one_sub_prod_le_sum (n := t) (fun _ => (t : ℝ) / (N : ℝ))
    (fun _ _ => by positivity)
    (fun _ _ => (div_le_one hN).mpr (by exact_mod_cast htN))
  have hsum : ∑ _r ∈ Finset.range t, (t : ℝ) / (N : ℝ) = (t : ℝ) ^ 2 / (N : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc', sq]
  linarith

/-- **Aaronson et al. (2024) Theorem 2.1** (explicit non-asymptotic bound, proved unconditionally):
For every `k ≤ n` and every `t : ℕ`, the trace distance between the `t`-copy random subset phase
state ensemble `\sigma_{n,k,t}` and the `t`-copy Haar ensemble `\rho_{\mathrm{Haar}}(n,t)` satisfies
`\mathrm{TD}(\sigma_{n,k,t}, \rho_{\mathrm{Haar}}(n, t)) \le t^2 / 2^k + t^2 / 2^n`. -/
theorem traceDistance_subsetPhase_haar_le {n k t : ℕ} (hkn : k ≤ n) :
    Cslib.Quantum.traceDistance (subsetPhaseEnsembleDensity n k t) (haarEnsembleDensity n t) ≤
      (t : ℝ) ^ 2 / (2 : ℝ) ^ k + (t : ℝ) ^ 2 / (2 : ℝ) ^ n := by
  classical
  have hσ_dm := subsetPhaseEnsembleDensity_isDensityMatrix (t := t) hkn
  have hρ_dm := isDensityMatrix_haarEnsembleDensity n t
  by_cases htK : t ≤ 2 ^ k
  · let ι := Fin n → Bool
    let K : ℕ := 2 ^ k
    let N : ℕ := 2 ^ n
    have hKN : K ≤ N := Nat.pow_le_pow_right (by norm_num) hkn
    have htN : t ≤ N := htK.trans hKN
    let σ := subsetPhaseEnsembleDensity n k t
    let ρ := haarEnsembleDensity n t
    -- Orthogonal projectors `PD` onto injective tuples and `PC = 1 - PD` onto collision tuples.
    let PD : Matrix (Fin t → ι) (Fin t → ι) ℂ :=
      Matrix.diagonal fun x => if Function.Injective x then 1 else 0
    let PC : Matrix (Fin t → ι) (Fin t → ι) ℂ :=
      Matrix.diagonal fun x => if Function.Injective x then 0 else 1
    have hPD_add_PC : PD + PC = 1 := by
      ext x y
      by_cases hxy : x = y
      · subst hxy
        by_cases hx : Function.Injective x <;> simp [PD, PC, hx]
      · simp [PD, PC, Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]
    have hPD_herm : PDᴴ = PD := by
      ext x y
      by_cases hxy : x = y
      · subst hxy; by_cases hx : Function.Injective x <;> simp [PD, hx]
      · simp [PD, Matrix.diagonal_apply_ne _ hxy, Matrix.diagonal_apply_ne _ (Ne.symm hxy)]
    have hPC_herm : PCᴴ = PC := by
      ext x y
      by_cases hxy : x = y
      · subst hxy; by_cases hx : Function.Injective x <;> simp [PC, hx]
      · simp [PC, Matrix.diagonal_apply_ne _ hxy, Matrix.diagonal_apply_ne _ (Ne.symm hxy)]
    have hmult_inj : ∀ {x y : Fin t → ι}, tupleMult x = tupleMult y →
        (Function.Injective x ↔ Function.Injective y) := by
      intro x y hmult
      have hchar : ∀ z : Fin t → ι, Function.Injective z ↔ ∀ a : ι, tupleMult z a ≤ 1 := by
        intro z
        constructor
        · intro hz a
          rw [tupleMult_eq_card_filter]
          exact Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ =>
            hz ((Finset.mem_filter.mp hr₁).2.trans (Finset.mem_filter.mp hr₂).2.symm)
        · intro hle r₁ r₂ heq
          have h1 : r₁ ∈ Finset.univ.filter fun r : Fin t => z r = z r₂ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
          have h2 : r₂ ∈ Finset.univ.filter fun r : Fin t => z r = z r₂ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          have hle' := hle (z r₂)
          rw [tupleMult_eq_card_filter] at hle'
          exact Finset.card_le_one.mp hle' r₁ h1 r₂ h2
      rw [hchar x, hchar y, hmult]
    -- Both `σ` and `ρ` are block-diagonal wrt `(PD, PC)`.
    have hσ_block : σ = PD * σ * PD + PC * σ * PC := by
      ext x y
      simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, PD, PC]
      by_cases hx : Function.Injective x <;> by_cases hy : Function.Injective y
      · simp [hx, hy]
      · simp only [hx, hy, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero]
        dsimp only [σ]
        rw [subsetPhaseEnsembleDensity_apply_injective_left hkn htK hx]
        split_ifs with hmult
        · exact absurd ((hmult_inj hmult).mp hx) hy
        · rfl
      · simp only [hx, hy, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero]
        dsimp only [σ]
        have hsym := congrFun (congrFun hσ_dm.posSemidef.isHermitian.eq x) y
        rw [Matrix.conjTranspose_apply] at hsym
        rw [← hsym, subsetPhaseEnsembleDensity_apply_injective_left hkn htK hy]
        split_ifs with hmult
        · exact absurd ((hmult_inj hmult).mp hy) hx
        · simp
      · simp [hx, hy]
    have hρ_block : ρ = PD * ρ * PD + PC * ρ * PC := by
      ext x y
      simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, PD, PC]
      by_cases hx : Function.Injective x <;> by_cases hy : Function.Injective y
      · simp [hx, hy]
      · simp only [hx, hy, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero]
        dsimp only [ρ]
        rw [haarEnsembleDensity_eq_symProj, Matrix.smul_apply, smul_eq_mul, symProj_apply]
        split_ifs with hmult
        · exact absurd ((hmult_inj hmult).mp hx) hy
        · simp
      · simp only [hx, hy, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero]
        dsimp only [ρ]
        rw [haarEnsembleDensity_eq_symProj, Matrix.smul_apply, smul_eq_mul, symProj_apply]
        split_ifs with hmult
        · exact absurd ((hmult_inj hmult).mpr hy) hx
        · simp
      · simp [hx, hy]
    -- Define the normalized symmetric state on distinct tuples `τD`.
    let τD : Matrix (Fin t → ι) (Fin t → ι) ℂ :=
      ((Nat.choose N t : ℂ)⁻¹) • (PD * symProj ι t * PD)
    have hτD_psd : τD.PosSemidef := by
      have h1 : (PD * symProj ι t * PD).PosSemidef := by
        simpa [hPD_herm] using (symProj_posSemidef ι t).mul_mul_conjTranspose_same PD
      have hc : (0 : ℂ) ≤ ((Nat.choose N t : ℂ)⁻¹) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.nonneg_iff]
        exact ⟨by simp, by simp⟩
      exact h1.smul hc
    have hτD_tr : τD.trace = 1 := by
      rw [Matrix.trace_smul, smul_eq_mul]
      have htr_inner : (PD * symProj ι t * PD).trace = (Nat.choose N t : ℂ) := by
        rw [Matrix.trace]
        have hdiag : ∀ x : Fin t → ι,
            (PD * symProj ι t * PD) x x =
              if Function.Injective x then (Nat.factorial t : ℂ)⁻¹ else 0 := by
          intro x
          simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, PD]
          by_cases hx : Function.Injective x
          · simp only [hx, ↓reduceIte, one_mul, mul_one, symProj_apply]
            have hprod1 : ∏ a : ι, ((tupleMult x a).factorial : ℂ) = 1 := by
              refine Finset.prod_eq_one fun a _ => ?_
              have hle1 : tupleMult x a ≤ 1 := by
                rw [tupleMult_eq_card_filter]
                exact Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ =>
                  hx ((Finset.mem_filter.mp hr₁).2.trans (Finset.mem_filter.mp hr₂).2.symm)
              interval_cases (tupleMult x a) <;> norm_num [Nat.factorial]
            rw [hprod1, mul_one]
          · simp [hx]
        simp_rw [Matrix.diag_apply, hdiag, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
        have hcard_inj : (Finset.univ.filter fun x : Fin t → ι => Function.Injective x).card =
            Nat.descFactorial N t := by
          have h1 : (Finset.univ.filter fun x : Fin t → ι => Function.Injective x).card =
              Fintype.card (Fin t ↪ ι) := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr
              { toFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_filter.mp hx).2⟩
                invFun := fun f => ⟨f.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [h1, Fintype.card_embedding_eq, Fintype.card_fin, show Fintype.card ι = N by
            simp [ι, N, Fintype.card_bool, Fintype.card_fin]]
        rw [hcard_inj, Nat.descFactorial_eq_factorial_mul_choose N t, Nat.cast_mul]
        have ht_ne : (Nat.factorial t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
        field_simp [ht_ne]
      rw [htr_inner]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos htN).ne')
    -- Scalar weights `α` and `β` on `PD`.
    let α : ℝ := (Nat.descFactorial K t : ℝ) / (K : ℝ) ^ t
    let β : ℝ := (Nat.choose N t : ℝ) / (Nat.choose (N + t - 1) t : ℝ)
    have hPDσ : PD * σ * PD = (α : ℂ) • τD := by
      ext x y
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, PD, τD, Matrix.smul_apply, smul_eq_mul]
      by_cases hx : Function.Injective x <;> by_cases hy : Function.Injective y
      · simp only [hx, hy, ↓reduceIte, one_mul, mul_one]
        dsimp only [σ]
        rw [subsetPhaseEnsembleDensity_apply_injective_left hkn htK hx]
        by_cases hmult : tupleMult x = tupleMult y
        · simp only [hmult, ↓reduceIte, α, Complex.ofReal_div, Complex.ofReal_natCast,
            Complex.ofReal_pow]
          dsimp only [K, N, ι]
          rw [Nat.cast_pow, Nat.cast_ofNat]
          ring
        · simp only [hmult, ↓reduceIte, symProj_apply, mul_zero]
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
    have hPDρ : PD * ρ * PD = (β : ℂ) • τD := by
      ext x y
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, PD, τD, Matrix.smul_apply, smul_eq_mul,
        ρ, haarEnsembleDensity_eq_symProj]
      by_cases hx : Function.Injective x <;> by_cases hy : Function.Injective y
      · simp only [hx, hy, ↓reduceIte, one_mul, mul_one, β, Complex.ofReal_div,
          Complex.ofReal_natCast]
        have hNt_ne : (Nat.choose (2 ^ n) t : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos htN).ne'
        dsimp only [ι, N]
        field_simp [hNt_ne]
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
    -- Positivity and traces of the collision blocks `PC * σ * PC` and `PC * ρ * PC`.
    have hPCσ_psd : (PC * σ * PC).PosSemidef := by
      simpa [hPC_herm] using hσ_dm.posSemidef.mul_mul_conjTranspose_same PC
    have hPCρ_psd : (PC * ρ * PC).PosSemidef := by
      simpa [hPC_herm] using hρ_dm.posSemidef.mul_mul_conjTranspose_same PC
    have hPCσ_tr : (PC * σ * PC).trace.re = 1 - α := by
      have h1 : σ.trace = (PD * σ * PD).trace + (PC * σ * PC).trace := by
        conv_lhs => rw [hσ_block]
        rw [Matrix.trace_add]
      rw [hσ_dm.trace_eq_one, hPDσ, Matrix.trace_smul, hτD_tr, smul_eq_mul, mul_one] at h1
      have hre := congrArg Complex.re h1
      simp only [Complex.one_re, Complex.add_re, Complex.ofReal_re] at hre
      linarith
    have hPCρ_tr : (PC * ρ * PC).trace.re = 1 - β := by
      have h1 : ρ.trace = (PD * ρ * PD).trace + (PC * ρ * PC).trace := by
        conv_lhs => rw [hρ_block]
        rw [Matrix.trace_add]
      rw [hρ_dm.trace_eq_one, hPDρ, Matrix.trace_smul, hτD_tr, smul_eq_mul, mul_one] at h1
      have hre := congrArg Complex.re h1
      simp only [Complex.one_re, Complex.add_re, Complex.ofReal_re] at hre
      linarith
    have hα_le1 : α ≤ 1 := by
      have hnonneg : 0 ≤ (PC * σ * PC).trace.re :=
        (Complex.nonneg_iff.mp hPCσ_psd.trace_nonneg).1
      linarith
    have hβ_le1 : β ≤ 1 := by
      have hnonneg : 0 ≤ (PC * ρ * PC).trace.re :=
        (Complex.nonneg_iff.mp hPCρ_psd.trace_nonneg).1
      linarith
    -- Triangle inequality for `(σ - ρ).traceNorm`.
    have hdiff_eq : σ - ρ = (((α - β : ℝ) : ℂ) • τD + PC * σ * PC) + -(PC * ρ * PC) := by
      conv_lhs => rw [hσ_block, hρ_block, hPDσ, hPDρ]
      rw [Complex.ofReal_sub, sub_smul]
      abel
    have htn : (σ - ρ).traceNorm ≤ |α - β| + (1 - α) + (1 - β) := by
      rw [hdiff_eq]
      calc
        ((((α - β : ℝ) : ℂ) • τD + PC * σ * PC) + -(PC * ρ * PC)).traceNorm
          ≤ (((α - β : ℝ) : ℂ) • τD + PC * σ * PC).traceNorm + (-(PC * ρ * PC)).traceNorm :=
            Matrix.traceNorm_add_le _ _
        _ ≤ (((α - β : ℝ) : ℂ) • τD).traceNorm + (PC * σ * PC).traceNorm +
              (PC * ρ * PC).traceNorm := by
            rw [Matrix.traceNorm_neg]
            linarith [Matrix.traceNorm_add_le (((α - β : ℝ) : ℂ) • τD) (PC * σ * PC)]
        _ = |α - β| + (1 - α) + (1 - β) := by
            rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
              posSemidef_traceNorm_eq_trace_re hτD_psd, hτD_tr, Complex.one_re, mul_one,
              posSemidef_traceNorm_eq_trace_re hPCσ_psd, hPCσ_tr,
              posSemidef_traceNorm_eq_trace_re hPCρ_psd, hPCρ_tr]
    have habs : |α - β| ≤ (1 - α) + (1 - β) := by
      rw [abs_le]
      constructor <;> linarith
    have htd : Cslib.Quantum.traceDistance σ ρ ≤ (1 - α) + (1 - β) := by
      rw [Cslib.Quantum.traceDistance]
      linarith
    have hα_bd : 1 - α ≤ (t : ℝ) ^ 2 / (2 : ℝ) ^ k := by
      simpa [α, K] using one_sub_descFactorial_div_pow_le htK
    have hβ_bd : 1 - β ≤ (t : ℝ) ^ 2 / (2 : ℝ) ^ n := by
      simpa [β, N] using one_sub_choose_div_sym_le (Nat.two_pow_pos n) htN
    linarith
  · -- When `t > 2^k`, `(t : ℝ)^2 / 2^k > 1 ≥ traceDistance`.
    have h1 := Cslib.Quantum.traceDistance_le_one hσ_dm hρ_dm
    have hKpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have htle : (2 : ℝ) ^ k ≤ (t : ℝ) := by exact_mod_cast (show 2 ^ k ≤ t by omega)
    have h1_le_t : (1 : ℝ) ≤ (t : ℝ) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith
    have hsq_ge : (2 : ℝ) ^ k ≤ (t : ℝ) ^ 2 := by nlinarith
    have hdiv_ge : 1 ≤ (t : ℝ) ^ 2 / (2 : ℝ) ^ k := (one_le_div hKpos).mpr hsq_ge
    have hnonneg : 0 ≤ (t : ℝ) ^ 2 / (2 : ℝ) ^ n := by positivity
    linarith

/-- **Asymptotic Aaronson et al. (2024) Theorem 2.1**:
If `k(n) = \omega(\log n)`, `k(n) ≤ n` eventually, and `t(n) = \mathrm{poly}(n)`, then
`\mathrm{TD}(\sigma_{n, k(n), t(n)}, \rho_{\mathrm{Haar}}(n, t(n)))` is `Negligible`. -/
theorem negligible_traceDistance_subsetPhase_haar {k t : ℕ → ℕ}
    (hk : SuperLog k) (hkn : ∀ᶠ n : ℕ in atTop, k n ≤ n)
    (ht : Cslib.PolynomiallyBounded t) :
    Cslib.Crypto.Negligible (fun n =>
      Real.toNNReal (Cslib.Quantum.traceDistance
        (subsetPhaseEnsembleDensity n (k n) (t n)) (haarEnsembleDensity n (t n)))) := by
  have ht2 : Cslib.PolynomiallyBounded (fun n => t n * t n) := by
    rcases Cslib.polynomiallyBounded_iff_le.mp ht with ⟨c, d, hcd⟩
    rw [Cslib.polynomiallyBounded_iff_le]
    refine ⟨c * c, d + d, fun n => ?_⟩
    calc
      t n * t n ≤ (c * (n + 1) ^ d) * (c * (n + 1) ^ d) := Nat.mul_le_mul (hcd n) (hcd n)
      _ = (c * c) * (n + 1) ^ (d + d) := by rw [pow_add]; ring
  have hneg_k : Cslib.Crypto.Negligible (fun n =>
      ((t n * t n : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ k n)⁻¹) :=
    (negligible_two_pow_neg_of_superLog hk).polynomiallyBounded_mul ht2
  have hn_super : SuperLog (fun n => n) := hk.mono hkn
  have hneg_n : Cslib.Crypto.Negligible (fun n =>
      ((t n * t n : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹) :=
    (negligible_two_pow_neg_of_superLog hn_super).polynomiallyBounded_mul ht2
  refine negligible_toNNReal_of_eventually_le (hneg_k.add hneg_n) ?_
  filter_upwards [hkn] with n hle
  have hbd := traceDistance_subsetPhase_haar_le (t := t n) hle
  dsimp only [Pi.add_apply]
  rw [NNReal.coe_add]
  have hk_eq : (t n : ℝ) ^ 2 / (2 : ℝ) ^ k n =
      ((((t n * t n : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ k n)⁻¹ : ℝ≥0) : ℝ) := by
    push_cast; rw [← sq, div_eq_mul_inv]
  have hn_eq : (t n : ℝ) ^ 2 / (2 : ℝ) ^ n =
      ((((t n * t n : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) : ℝ) := by
    push_cast; rw [← sq, div_eq_mul_inv]
  rw [← hk_eq, ← hn_eq]
  exact hbd

/-! ### Theorem 7 (Section V, lines 399–423 of `arXiv:2411.03974`) -/

/-- **Theorem 7 (Section V, "From erroneous sampling to pseudorandomness")**:
Let `t(n) = \mathrm{poly}(n)` and `k(n) = \omega(\log n)` with `k(n) ≤ n` eventually.
Suppose `\rho_n = (1 - p_{\mathrm{fail}}(n)) \sigma_{n, k(n), t(n)} +
p_{\mathrm{fail}}(n) \sigma_{E, n}` where `\sigma_{E, n}` is any density matrix on `t(n)` copies
of `n`-qubit states and `p_{\mathrm{fail}}(n) \in [0, 1]` is `Negligible`. Then the trace distance
`\mathrm{TD}(\rho_n, \rho_{\mathrm{Haar}}(n, t(n)))` is `Negligible`. -/
theorem thm_erroneous_sampling_to_pseudorandomness
    {k t : ℕ → ℕ} {p_fail : ℕ → ℝ}
    {σ_E : ∀ n, Matrix (Fin (t n) → Fin n → Bool) (Fin (t n) → Fin n → Bool) ℂ}
    (hk : SuperLog k) (hkn : ∀ᶠ n : ℕ in atTop, k n ≤ n)
    (ht : Cslib.PolynomiallyBounded t)
    (hp0 : ∀ n, 0 ≤ p_fail n) (hp1 : ∀ n, p_fail n ≤ 1)
    (hp_neg : Cslib.Crypto.Negligible (fun n => Real.toNNReal (p_fail n)))
    (hσE : ∀ n, Cslib.Quantum.IsDensityMatrix (σ_E n)) :
    Cslib.Crypto.Negligible (fun n =>
      let ρ := ((1 - p_fail n : ℝ) : ℂ) • subsetPhaseEnsembleDensity n (k n) (t n) +
        ((p_fail n : ℝ) : ℂ) • σ_E n
      Real.toNNReal (Cslib.Quantum.traceDistance ρ (haarEnsembleDensity n (t n)))) := by
  have hneg_sub := negligible_traceDistance_subsetPhase_haar hk hkn ht
  refine negligible_toNNReal_of_eventually_le (hp_neg.add hneg_sub) ?_
  filter_upwards [hkn] with n hle
  let ρ := ((1 - p_fail n : ℝ) : ℂ) • subsetPhaseEnsembleDensity n (k n) (t n) +
    ((p_fail n : ℝ) : ℂ) • σ_E n
  let σ := subsetPhaseEnsembleDensity n (k n) (t n)
  let ρH := haarEnsembleDensity n (t n)
  have hconv : Cslib.Quantum.traceDistance ρ ρH ≤
      (1 - p_fail n) * Cslib.Quantum.traceDistance σ ρH +
        p_fail n * Cslib.Quantum.traceDistance (σ_E n) ρH := by
    let w : Bool → ℝ := fun b => if b then p_fail n else 1 - p_fail n
    let A : Bool → Matrix (Fin (t n) → Fin n → Bool) (Fin (t n) → Fin n → Bool) ℂ :=
      fun b => if b then σ_E n else σ
    let B : Bool → Matrix (Fin (t n) → Fin n → Bool) (Fin (t n) → Fin n → Bool) ℂ :=
      fun _ => ρH
    have hw : ∀ b ∈ (Finset.univ : Finset Bool), 0 ≤ w b := fun b _ => by
      cases b
      · change 0 ≤ 1 - p_fail n; linarith [hp1 n]
      · exact hp0 n
    have hsumA : (∑ b : Bool, (w b : ℂ) • A b) = ρ := by
      rw [Fintype.sum_bool]
      simp only [w, A, ↓reduceIte, Bool.false_eq_true, ρ]
      abel
    have hsumB : (∑ b : Bool, (w b : ℂ) • B b) = ρH := by
      rw [Fintype.sum_bool]
      simp only [w, B, ↓reduceIte, Bool.false_eq_true, ← add_smul]
      rw [← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, one_smul]
    have h := Cslib.Quantum.traceDistance_sum_smul_le (Finset.univ : Finset Bool) w hw A B
    rw [hsumA, hsumB, Fintype.sum_bool] at h
    simp only [w, A, B, ↓reduceIte, Bool.false_eq_true] at h
    linarith
  have hle1 : Cslib.Quantum.traceDistance (σ_E n) ρH ≤ 1 :=
    Cslib.Quantum.traceDistance_le_one (hσE n) (isDensityMatrix_haarEnsembleDensity n (t n))
  have hnonneg_σ : 0 ≤ Cslib.Quantum.traceDistance σ ρH := Cslib.Quantum.traceDistance_nonneg σ ρH
  have hbound : Cslib.Quantum.traceDistance ρ ρH ≤
      p_fail n + Cslib.Quantum.traceDistance σ ρH := by
    nlinarith [hp0 n, hp1 n, hconv, hle1, hnonneg_σ]
  dsimp only [Pi.add_apply]
  rw [NNReal.coe_add, Real.coe_toNNReal _ (hp0 n), Real.coe_toNNReal _ hnonneg_σ]
  exact hbound

end Papers.arxiv_2411_03974

end
