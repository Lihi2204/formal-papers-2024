module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kordag Mehmet Kilic, Jin Sima, Jehoshua
   Bruck, "Nearest Neighbor Representations of Neural Circuits", arXiv:2402.08751,
   https://arxiv.org/abs/2402.08751. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08751.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: NN Representations of Convex Polytopes (`AND_m ∘ LT_n`)

This module formalizes Section 2 of `arXiv:2402.08751`:

* `theorem_polytope` (Theorem 1 / `th:polytope`): Every convex polytope `𝟙{A X ≤ b}` with
  `A ∈ ℤ^{m×n}` and `b ∈ ℤ^m` admits a rational NN representation of size at most `m + 1` and
  resolution `O(RES(diag(A Aᵀ)))` (specifically `≤ 4 * vecResolution (diagGram A) + 1`).
* `nnRep_single_pos_is_polytope`: Converse remark (Section 2) showing that any NN
  representation with a single positive anchor and `m` negative anchors computes an intersection
  of `m` strict real half-spaces.
* `corollary_polytope_eq` (Corollary 1.1 / `cor:polytope_eq`): Every system of linear equations
  `𝟙{A X = b}` admits a rational NN representation of size at most `2m + 1` and resolution
  `O(RES(diag(A Aᵀ)))`.
-/

public section

namespace Papers.arxiv_2402_08751

open Cslib Finset

private lemma sqDist_reflect_sub {n : ℕ} (x a₀ : BitString n) (w : Fin n → ℤ) (b : ℤ)
    (hS : 0 < ∑ j : Fin n, (w j) ^ 2) :
    let S : ℤ := ∑ j : Fin n, (w j) ^ 2
    let p₀ : Fin n → ℚ := fun j => bitVal (a₀ j)
    let q : Fin n → ℚ := fun j =>
      bitVal (a₀ j) + ((2 * (b - dotBit w a₀) + 1 : ℤ) : ℚ) / (S : ℚ) * (w j : ℚ)
    sqDist (fun j => bitVal (R := ℚ) (x j)) q - sqDist (fun j => bitVal (R := ℚ) (x j)) p₀ =
      (((2 * (b - dotBit w a₀) + 1 : ℤ) : ℚ) / (S : ℚ)) *
        ((2 * (b - dotBit w x) + 1 : ℤ) : ℚ) := by
  intro S p₀ q
  have hSq : (S : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hS)
  set α : ℚ := ((2 * (b - dotBit w a₀) + 1 : ℤ) : ℚ) / (S : ℚ)
  have hsum : sqDist (fun j => bitVal (R := ℚ) (x j)) q -
      sqDist (fun j => bitVal (R := ℚ) (x j)) p₀ =
      -2 * α * (∑ j : Fin n, (w j : ℚ) * (bitVal (x j) - bitVal (a₀ j))) +
        α ^ 2 * (S : ℚ) := by
    simp only [sqDist_eq]
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ j : Fin n,
        (bitVal (R := ℚ) (x j) - q j) ^ 2 - (bitVal (R := ℚ) (x j) - p₀ j) ^ 2 =
          (-2 * α) * ((w j : ℚ) * (bitVal (x j) - bitVal (a₀ j))) +
            α ^ 2 * ((w j : ℚ) ^ 2) := by
      intro j
      simp only [p₀, q, α]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hSrat : (∑ j : Fin n, (w j : ℚ) ^ 2) = (S : ℚ) := by
      simp only [S]
      push_cast
      rfl
    rw [hSrat]
  rw [hsum]
  have hdot : (∑ j : Fin n, (w j : ℚ) * (bitVal (x j) - bitVal (a₀ j))) =
      ((dotBit w x - dotBit w a₀ : ℤ) : ℚ) := by
    simp only [dotBit_eq]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases x j <;> cases a₀ j <;> simp [bitVal_eq]
  rw [hdot]
  have hαS : α * (S : ℚ) = ((2 * (b - dotBit w a₀) + 1 : ℤ) : ℚ) := by
    simp only [α]
    exact div_mul_cancel₀ _ hSq
  calc
    -2 * α * ((dotBit w x - dotBit w a₀ : ℤ) : ℚ) + α ^ 2 * (S : ℚ)
      = α * ((α * (S : ℚ)) - 2 * ((dotBit w x - dotBit w a₀ : ℤ) : ℚ)) := by ring
    _ = α * (((2 * (b - dotBit w a₀) + 1 : ℤ) : ℚ) -
          2 * ((dotBit w x - dotBit w a₀ : ℤ) : ℚ)) := by rw [hαS]
    _ = α * ((2 * (b - dotBit w x) + 1 : ℤ) : ℚ) := by push_cast; ring

/-- **Theorem 1 (`th:polytope`)**: For any integer matrix `A ∈ ℤ^{m×n}` and bias vector `b ∈ ℤ^m`,
the convex polytope membership function `𝟙{A X ≤ b}` admits a rational NN representation of size
at most `m + 1` and resolution `O(RES(diag(A Aᵀ)))` (explicitly `≤ 4 * RES(diag(A Aᵀ)) + 1`). -/
theorem theorem_polytope {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    ∃ r : RationalNNRep (polytopeFn A b),
      r.size ≤ m + 1 ∧ r.resolution ≤ 4 * vecResolution (diagGram A) + 1 := by
  classical
  by_cases hfeas : ∃ a₀ : BitString n, ∀ i : Fin m, dotBit (A i) a₀ ≤ b i
  · obtain ⟨a₀, ha₀⟩ := hfeas
    let S : Fin m → ℤ := fun i => ∑ j : Fin n, (A i j) ^ 2
    let active : Finset (Fin m) := Finset.univ.filter fun i => 0 < S i ∧ b i ≤ S i
    let p₀ : Fin n → ℚ := fun j => bitVal (a₀ j)
    let q : Fin m → Fin n → ℚ := fun i j =>
      bitVal (a₀ j) + ((2 * (b i - dotBit (A i) a₀) + 1 : ℤ) : ℚ) / (S i : ℚ) * (A i j : ℚ)
    have hdiff : ∀ i ∈ active, ∀ x : BitString n,
        sqDist (fun j => bitVal (R := ℚ) (x j)) (q i) -
          sqDist (fun j => bitVal (R := ℚ) (x j)) p₀ =
          (((2 * (b i - dotBit (A i) a₀) + 1 : ℤ) : ℚ) / (S i : ℚ)) *
            ((2 * (b i - dotBit (A i) x) + 1 : ℤ) : ℚ) := by
      intro i hi x
      have hSi : 0 < S i := (Finset.mem_filter.mp hi).2.1
      exact sqDist_reflect_sub x a₀ (A i) (b i) hSi
    have hcoeff_pos : ∀ i ∈ active,
        (0 : ℚ) < ((2 * (b i - dotBit (A i) a₀) + 1 : ℤ) : ℚ) / (S i : ℚ) := by
      intro i hi
      have hSi : (0 : ℚ) < (S i : ℚ) := by exact_mod_cast (Finset.mem_filter.mp hi).2.1
      have hnum : (0 : ℚ) < ((2 * (b i - dotBit (A i) a₀) + 1 : ℤ) : ℚ) := by
        have := ha₀ i
        exact_mod_cast (show (0 : ℤ) < 2 * (b i - dotBit (A i) a₀) + 1 by omega)
      exact div_pos hnum hSi
    have hdisj : Disjoint ({p₀} : Finset (Fin n → ℚ)) (active.image q) := by
      rw [Finset.disjoint_singleton_left]
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, hi, hEq⟩
      have hd := hdiff i hi a₀
      rw [hEq, sub_self] at hd
      have hpos1 := hcoeff_pos i hi
      have hpos2 : (0 : ℚ) < ((2 * (b i - dotBit (A i) a₀) + 1 : ℤ) : ℚ) := by
        have := ha₀ i
        exact_mod_cast (show (0 : ℤ) < 2 * (b i - dotBit (A i) a₀) + 1 by omega)
      have hprod := mul_pos hpos1 hpos2
      linarith
    have hinactive : ∀ i : Fin m, i ∉ active → ∀ x : BitString n, dotBit (A i) x ≤ b i := by
      intro i hi x
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt,
        not_le] at hi
      rcases hi with hS0 | hbi
      · have hSnonneg : 0 ≤ S i := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hSeq : S i = 0 := le_antisymm hS0 hSnonneg
        have hzero : ∀ j : Fin n, A i j = 0 := by
          intro j
          have hj : (A i j) ^ 2 ≤ S i :=
            Finset.single_le_sum (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)
          nlinarith
        have hdx : dotBit (A i) x = 0 := by simp [dotBit_eq, hzero]
        have hda : dotBit (A i) a₀ = 0 := by simp [dotBit_eq, hzero]
        have := ha₀ i
        linarith
      · have hle := (abs_le.mp (dotBit_abs_le_sqNorm (A i) x)).2
        exact le_trans hle (le_of_lt hbi)
    let r : RationalNNRep (polytopeFn A b) :=
      { pos := {p₀}
        neg := active.image q
        disjoint := hdisj
        sep_pos := fun x hx => by
          have hall : ∀ i : Fin m, dotBit (A i) x ≤ b i := by
            simpa [polytopeFn_eq] using hx
          refine ⟨p₀, Finset.mem_singleton_self _, fun v hv => ?_⟩
          rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
          rw [dist_bitVec_ratVec_lt_iff]
          have hd := hdiff i hi x
          have hpos1 := hcoeff_pos i hi
          have hpos2 : (0 : ℚ) < ((2 * (b i - dotBit (A i) x) + 1 : ℤ) : ℚ) := by
            have := hall i
            exact_mod_cast (show (0 : ℤ) < 2 * (b i - dotBit (A i) x) + 1 by omega)
          have hprod := mul_pos hpos1 hpos2
          linarith
        sep_neg := fun x hx => by
          have hex : ∃ i : Fin m, b i < dotBit (A i) x := by
            simpa [polytopeFn_eq] using hx
          obtain ⟨i, hi⟩ := hex
          have hi_act : i ∈ active := by
            by_contra hnot
            exact not_le_of_gt hi (hinactive i hnot x)
          refine ⟨q i, Finset.mem_image.mpr ⟨i, hi_act, rfl⟩, fun v hv => ?_⟩
          rw [Finset.mem_singleton.mp hv, dist_bitVec_ratVec_lt_iff]
          have hd := hdiff i hi_act x
          have hpos1 := hcoeff_pos i hi_act
          have hneg2 : ((2 * (b i - dotBit (A i) x) + 1 : ℤ) : ℚ) < 0 := by
            exact_mod_cast (show (2 * (b i - dotBit (A i) x) + 1 : ℤ) < 0 by omega)
          have hprod := mul_neg_of_pos_of_neg hpos1 hneg2
          linarith }
    refine ⟨r, ?_, ?_⟩
    · simp only [r, RationalNNRep.size_eq, Finset.card_singleton]
      have hcard : (active.image q).card ≤ m := by
        calc
          (active.image q).card ≤ active.card := Finset.card_image_le
          _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
          _ = m := by simp
      omega
    · apply RationalNNRep.resolution_le
      · intro p hp j
        rw [Finset.mem_singleton.mp hp]
        dsimp only [p₀]
        cases h : a₀ j
        · simp [bitVal_eq, ratResolution_zero]
        · simp [bitVal_eq, ratResolution_one]
      · intro v hv j
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        have hSi_pos : 0 < S i := (Finset.mem_filter.mp hi).2.1
        have hbi_le : b i ≤ S i := (Finset.mem_filter.mp hi).2.2
        have hS_nat : (S i).natAbs = ∑ k : Fin n, (A i k).natAbs ^ 2 := by
          have hS_eq : ((S i).natAbs : ℤ) = S i := Int.natAbs_of_nonneg (le_of_lt hSi_pos)
          have hcast : ((∑ k : Fin n, (A i k).natAbs ^ 2 : ℕ) : ℤ) = S i := by
            push_cast
            refine Finset.sum_congr rfl fun k _ => sq_abs (A i k)
          exact_mod_cast hS_eq.trans hcast.symm
        have hS_pos_nat : 0 < (S i).natAbs := by omega
        have hS_le_pow : (S i).natAbs + 1 ≤ 2 ^ vecResolution (diagGram A) := by
          rw [hS_nat]
          exact row_sqNorm_add_one_le_two_pow_vecResolution A i
        have hR_pos : 1 ≤ vecResolution (diagGram A) := by
          have hm : 0 < m := Fin.pos i
          exact one_le_vecResolution hm (diagGram A)
        let num : ℤ := bitVal (a₀ j) * S i + (2 * (b i - dotBit (A i) a₀) + 1) * A i j
        have hq_eq : q i j = (num : ℚ) / ((S i).natAbs : ℚ) := by
          have hSi_cast : ((S i).natAbs : ℚ) = (S i : ℚ) := by
            have hS_eq : ((S i).natAbs : ℤ) = S i := Int.natAbs_of_nonneg (le_of_lt hSi_pos)
            calc
              ((S i).natAbs : ℚ) = (((S i).natAbs : ℤ) : ℚ) := by simp
              _ = (S i : ℚ) := by rw [hS_eq]
          have hSq : (S i : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hSi_pos)
          rw [hSi_cast]
          simp only [q, num]
          cases a₀ j <;> simp only [bitVal_eq, Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul,
            zero_add] <;> push_cast <;> field_simp [hSq]
        rw [hq_eq]
        apply ratResolution_div_le num (S i).natAbs hS_pos_nat
        · have hAij : |A i j| ≤ S i := by
            have hsq : (A i j) ^ 2 ≤ S i :=
              Finset.single_le_sum (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)
            have habs : |A i j| ≤ (A i j) ^ 2 := by
              rcases eq_or_ne (A i j) 0 with h0 | h0
              · simp [h0]
              · have hge : 1 ≤ |A i j| := Int.one_le_abs h0
                have : |A i j| ≤ |A i j| * |A i j| := by nlinarith
                simpa [sq_abs, sq] using this
            exact le_trans habs hsq
          have hdot_lo : -S i ≤ dotBit (A i) a₀ := (abs_le.mp (dotBit_abs_le_sqNorm (A i) a₀)).1
          have hcoef_lo : 0 ≤ 2 * (b i - dotBit (A i) a₀) + 1 := by
            have := ha₀ i; omega
          have hcoef_hi : 2 * (b i - dotBit (A i) a₀) + 1 ≤ 4 * S i + 1 := by omega
          have hnum_abs : |num| ≤ 4 * (S i) ^ 2 + 2 * S i := by
            have h1 : |bitVal (a₀ j) * S i| ≤ S i := by
              cases a₀ j <;> simp [bitVal_eq, abs_of_pos hSi_pos, le_of_lt hSi_pos]
            have h2 : |(2 * (b i - dotBit (A i) a₀) + 1) * A i j| ≤ (4 * S i + 1) * S i := by
              rw [abs_mul, abs_of_nonneg hcoef_lo]
              exact mul_le_mul hcoef_hi hAij (abs_nonneg _) (by omega)
            have htri := abs_add_le (bitVal (a₀ j) * S i)
              ((2 * (b i - dotBit (A i) a₀) + 1) * A i j)
            have : |num| ≤ S i + (4 * S i + 1) * S i := le_trans htri (add_le_add h1 h2)
            nlinarith
          have hnat : num.natAbs + 1 ≤ 4 * ((S i).natAbs + 1) ^ 2 := by
            zify
            rw [abs_of_pos hSi_pos]
            nlinarith
          calc
            num.natAbs + 1 ≤ 4 * ((S i).natAbs + 1) ^ 2 := hnat
            _ ≤ 4 * (2 ^ vecResolution (diagGram A)) ^ 2 :=
              Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hS_le_pow 2)
            _ = 2 ^ (2 * vecResolution (diagGram A) + 2) := by ring
            _ ≤ 2 ^ (4 * vecResolution (diagGram A) + 1) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
        · calc
            (S i).natAbs + 1 ≤ 2 ^ vecResolution (diagGram A) := hS_le_pow
            _ ≤ 2 ^ (4 * vecResolution (diagGram A) + 1) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
  · have hfalse : ∀ x : BitString n, polytopeFn A b x = false := by
      intro x
      simp only [polytopeFn_eq, decide_eq_false_iff_not]
      intro hx
      exact hfeas ⟨x, hx⟩
    refine ⟨(RationalNNRep.const false).congr (fun x => (hfalse x).symm), ?_, ?_⟩
    · simp only [RationalNNRep.size_congr, RationalNNRep.size_const]
      omega
    · simp only [RationalNNRep.resolution_congr]
      exact le_trans (RationalNNRep.resolution_const_le false) (by omega)

/-- Converse remark (Section 2): any NN representation `(P, N)` with a single
positive anchor `P = {p₀}` and `m` negative anchors `N` computes the membership function of an
intersection of `m` real half-spaces `wᵢᵀ X < βᵢ`. -/
theorem nnRep_single_pos_is_polytope {n : ℕ} {f : BooleanFunction n} (r : NNRep f)
    (p₀ : EuclideanSpace ℝ (Fin n)) (hp₀ : r.pos = {p₀}) :
    ∃ (w : r.neg → Fin n → ℝ) (β : r.neg → ℝ),
      ∀ x : BitString n, f x = true ↔
        ∀ q : r.neg, (∑ j : Fin n, w q j * bitVal (x j)) < β q := by
  refine ⟨fun q j => 2 * (q.1.ofLp j - p₀.ofLp j),
    fun q => ∑ j : Fin n, ((q.1.ofLp j) ^ 2 - (p₀.ofLp j) ^ 2), ?_⟩
  intro x
  have hiff : ∀ q : r.neg,
      dist (bitVecToEucl x) p₀ < dist (bitVecToEucl x) q.1 ↔
        (∑ j : Fin n, 2 * (q.1.ofLp j - p₀.ofLp j) * bitVal (x j)) <
          ∑ j : Fin n, ((q.1.ofLp j) ^ 2 - (p₀.ofLp j) ^ 2) := by
    intro q
    rw [dist_lt_dist_iff_sqDist_lt]
    simp only [sqDist_eq, bitVecToEucl_eq, WithLp.equiv_symm_apply]
    have hdiff : (∑ j : Fin n, (bitVal (R := ℝ) (x j) - q.1.ofLp j) ^ 2) -
        (∑ j : Fin n, (bitVal (R := ℝ) (x j) - p₀.ofLp j) ^ 2) =
        (∑ j : Fin n, ((q.1.ofLp j) ^ 2 - (p₀.ofLp j) ^ 2)) -
          (∑ j : Fin n, 2 * (q.1.ofLp j - p₀.ofLp j) * bitVal (x j)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    constructor <;> intro h <;> linarith
  constructor
  · intro hx q
    obtain ⟨p, hp, hsep⟩ := r.sep_pos x hx
    rw [hp₀, Finset.mem_singleton] at hp
    subst hp
    exact (hiff q).mp (hsep q.1 q.2)
  · intro hall
    by_contra hfx
    have hfx' : f x = false := Bool.eq_false_iff.mpr hfx
    obtain ⟨q, hq, hsep⟩ := r.sep_neg x hfx'
    have hlt := hsep p₀ (by rw [hp₀]; exact Finset.mem_singleton_self _)
    have hgt := (hiff ⟨q, hq⟩).mpr (hall ⟨q, hq⟩)
    exact lt_asymm hlt hgt

/-- **Corollary 1.1 (`cor:polytope_eq`)**: For a system of `m` linear equations `A X = b` with
`A ∈ ℤ^{m×n}` and `b ∈ ℤ^m`, there exists a rational NN representation of size at most `2m + 1`
and resolution `O(RES(diag(A Aᵀ)))` (explicitly `≤ 4 * RES(diag(A Aᵀ)) + 1`). -/
theorem corollary_polytope_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    ∃ r : RationalNNRep (linearSystemFn A b),
      r.size ≤ 2 * m + 1 ∧ r.resolution ≤ 4 * vecResolution (diagGram A) + 1 := by
  let A' : Matrix (Fin (2 * m)) (Fin n) ℤ := fun i j =>
    if h : i.val < m then A ⟨i.val, h⟩ j else -A ⟨i.val - m, by omega⟩ j
  let b' : Fin (2 * m) → ℤ := fun i =>
    if h : i.val < m then b ⟨i.val, h⟩ else -b ⟨i.val - m, by omega⟩
  have hfn : ∀ x : BitString n, polytopeFn A' b' x = linearSystemFn A b x := by
    intro x
    simp only [polytopeFn_eq, linearSystemFn_eq]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · intro h i
      have h1 : dotBit (A' ⟨i.val, by omega⟩) x ≤ b' ⟨i.val, by omega⟩ := h ⟨i.val, by omega⟩
      have h2 : dotBit (A' ⟨m + i.val, by omega⟩) x ≤ b' ⟨m + i.val, by omega⟩ :=
        h ⟨m + i.val, by omega⟩
      have heq1 : dotBit (A' ⟨i.val, by omega⟩) x = dotBit (A i) x := by
        simp only [dotBit_eq, A']
        refine Finset.sum_congr rfl fun j _ => by simp [i.isLt]
      have hb1 : b' ⟨i.val, by omega⟩ = b i := by simp [b', i.isLt]
      have heq2 : dotBit (A' ⟨m + i.val, by omega⟩) x = -dotBit (A i) x := by
        simp only [dotBit_eq, A']
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by
          have hnot : ¬ (m + i.val < m) := by omega
          have hsub : m + i.val - m = i.val := by omega
          simp [hnot, hsub]
      have hb2 : b' ⟨m + i.val, by omega⟩ = -b i := by
        have hnot : ¬ (m + i.val < m) := by omega
        have hsub : m + i.val - m = i.val := by omega
        simp [b', hnot, hsub]
      rw [heq1, hb1] at h1
      rw [heq2, hb2] at h2
      omega
    · intro h i
      by_cases hi : i.val < m
      · have heq : dotBit (A' i) x = dotBit (A ⟨i.val, hi⟩) x := by
          simp only [dotBit_eq, A']
          refine Finset.sum_congr rfl fun j _ => by simp [hi]
        rw [heq]
        simp only [b', hi, ↓reduceDIte]
        exact le_of_eq (h ⟨i.val, hi⟩)
      · have heq : dotBit (A' i) x = -dotBit (A ⟨i.val - m, by omega⟩) x := by
          simp only [dotBit_eq, A']
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by simp [hi]
        rw [heq]
        simp only [b', hi, ↓reduceDIte]
        exact le_of_eq (congrArg Neg.neg (h ⟨i.val - m, by omega⟩))
  have hres : vecResolution (diagGram A') ≤ vecResolution (diagGram A) := by
    rw [vecResolution_le_iff]
    intro i
    by_cases hi : i.val < m
    · have hdiag : diagGram A' i = diagGram A ⟨i.val, hi⟩ := by
        rw [diagGram_eq, diagGram_eq]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by simp [A', hi]
      rw [hdiag]
      exact ratResolution_le_vecResolution (diagGram A) ⟨i.val, hi⟩
    · have hdiag : diagGram A' i = diagGram A ⟨i.val - m, by omega⟩ := by
        rw [diagGram_eq, diagGram_eq]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by simp [A', hi]
      rw [hdiag]
      exact ratResolution_le_vecResolution (diagGram A) ⟨i.val - m, by omega⟩
  obtain ⟨r, hsize, hres'⟩ := theorem_polytope A' b'
  refine ⟨r.congr hfn, ?_, ?_⟩
  · rw [RationalNNRep.size_congr]; exact hsize
  · rw [RationalNNRep.resolution_congr]; omega

end Papers.arxiv_2402_08751
