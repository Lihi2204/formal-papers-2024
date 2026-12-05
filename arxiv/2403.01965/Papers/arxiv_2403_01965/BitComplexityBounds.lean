module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kumar, Varun Ramanathan, Ramprasad
   Saptharishi, Ben Lee Volk, "Towards Deterministic Algorithms for Constant-Depth Factors of
   Constant-Depth Circuits", arXiv:2403.01965, https://arxiv.org/abs/2403.01965. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.FormulaOps
public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import Papers.arxiv_2403_01965.AlgebraPrelims
public import Papers.arxiv_2403_01965.BaseFieldCircuit
public import Papers.arxiv_2403_01965.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bit-Complexity Propagation Bounds for Formulas and Algebraic Number Fields

This module proves explicit polynomial bit-complexity bounds needed by Algorithm 1 and Algorithm 2
of `arXiv:2403.01965`:

- **Prefix specialization of `SPFormula` over `ℚ`** (`HasIntBound`,
  `polyBitComplexity_evalPrefixPoly_spFormula_le`, `polyBitComplexity_derivative_le`).
- **Algebraic number field `ℚ[u] / ⟨A(u)⟩` elements and inverses**
  (`adjoinRootBitComplexity_neg`, `adjoinRootBitComplexity_root_le`,
  `adjoinRootBitComplexity_mk_le`, `adjoinRootBitComplexity_inv_le`,
  `adjoinRootBitComplexity_neg_inv_le`).
-/

public section

namespace Papers.arxiv_2403_01965

open Cslib.Circuits Cslib.Circuits.Arithmetic Finset Matrix MvPolynomial

/-! ### Part 3: Integer-Denominator Polynomial Bounds (`HasIntBound`) -/

/-- A univariate rational polynomial `P ∈ ℚ[y]` admits a positive integer denominator `den ≤ 2 ^ L`
such that `den · P ∈ ℤ[y]` has all integer coefficients bounded in absolute value by `2 ^ L`. -/
def HasIntBound (P : Polynomial ℚ) (L : ℕ) : Prop :=
  ∃ (den : ℕ) (Pz : Polynomial ℤ), 0 < den ∧ den ≤ 2 ^ L ∧
    Pz.map (Int.castRingHom ℚ) = Polynomial.C (den : ℚ) * P ∧
    ∀ k, (Pz.coeff k).natAbs ≤ 2 ^ L

theorem HasIntBound.mono {P : Polynomial ℚ} {L₁ L₂ : ℕ} (h : HasIntBound P L₁) (hle : L₁ ≤ L₂) :
    HasIntBound P L₂ := by
  obtain ⟨den, Pz, hpos, hden, hmap, hcoeff⟩ := h
  have hpow : 2 ^ L₁ ≤ 2 ^ L₂ := Nat.pow_le_pow_right two_pos hle
  exact ⟨den, Pz, hpos, hden.trans hpow, hmap, fun k => (hcoeff k).trans hpow⟩

theorem polyBitComplexity_le_of_hasIntBound {P : Polynomial ℚ} {L : ℕ} (h : HasIntBound P L) :
    polyBitComplexity P ≤ (P.natDegree + 1) * (2 * L + 3) := by
  obtain ⟨den, Pz, hpos, hden, hmap, hcoeff⟩ := h
  simp only [polyBitComplexity_eq_sum]
  have hterm : ∀ k ∈ range (P.natDegree + 1), ratBitComplexity (P.coeff k) ≤ 2 * L + 3 := by
    intro k _
    have hkc : P.coeff k = ((Pz.coeff k : ℤ) : ℚ) / ((den : ℤ) : ℚ) := by
      have h1 := congrArg (fun q : Polynomial ℚ => q.coeff k) hmap
      simp only [Polynomial.coeff_map, eq_intCast, Polynomial.coeff_C_mul] at h1
      have hne : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
      rw [Int.cast_natCast, h1, mul_div_cancel_left₀ _ hne]
    rw [hkc]
    obtain ⟨hnum, hden'⟩ := rat_num_den_le_of_div (Pz.coeff k) (den : ℤ)
      (Int.natCast_ne_zero.mpr hpos.ne')
    have hlogN : Nat.log 2 (((Pz.coeff k : ℤ) : ℚ) / ((den : ℤ) : ℚ)).num.natAbs ≤ L :=
      (Nat.log_mono_right (hnum.trans (hcoeff k))).trans_eq (Nat.log_pow one_lt_two L)
    have hlogD : Nat.log 2 (((Pz.coeff k : ℤ) : ℚ) / ((den : ℤ) : ℚ)).den ≤ L := by
      rw [Int.natAbs_natCast] at hden'
      exact (Nat.log_mono_right (hden'.trans hden)).trans_eq (Nat.log_pow one_lt_two L)
    simp only [ratBitComplexity_eq_add]; omega
  calc ∑ k ∈ range (P.natDegree + 1), ratBitComplexity (P.coeff k)
      ≤ ∑ _k ∈ range (P.natDegree + 1), (2 * L + 3) := sum_le_sum hterm
    _ = (P.natDegree + 1) * (2 * L + 3) := by rw [sum_const, card_range, smul_eq_mul]

private theorem hasIntBound_X : HasIntBound (Polynomial.X : Polynomial ℚ) 0 := by
  refine ⟨1, Polynomial.X, Nat.one_pos, le_rfl, by simp, fun k => ?_⟩
  rw [Polynomial.coeff_X]; split_ifs <;> simp

private theorem hasIntBound_C {q : ℚ} {B : ℕ} (hq : ratBitComplexity q ≤ B) :
    HasIntBound (Polynomial.C q) B := by
  refine ⟨q.den, Polynomial.C q.num, q.pos, ?_, ?_, fun k => ?_⟩
  · have hlog : Nat.log 2 q.den + 1 ≤ B := by rw [ratBitComplexity_eq_add] at hq; omega
    exact (Nat.lt_pow_succ_log_self one_lt_two _).le.trans (Nat.pow_le_pow_right two_pos hlog)
  · rw [Polynomial.map_C, eq_intCast, ← Polynomial.C_mul]
    congr 1
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    calc (q.num : ℚ) = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) :=
          (mul_div_cancel₀ _ hden_ne).symm
      _ = (q.den : ℚ) * q := by rw [Rat.num_div_den]
  · rw [Polynomial.coeff_C]
    split_ifs
    · have hlog : Nat.log 2 q.num.natAbs + 1 ≤ B := by rw [ratBitComplexity_eq_add] at hq; omega
      exact (Nat.lt_pow_succ_log_self one_lt_two _).le.trans (Nat.pow_le_pow_right two_pos hlog)
    · simp

private theorem hasIntBound_C_mul {q : ℚ} {P : Polynomial ℚ} {Bq L : ℕ}
    (hq : ratBitComplexity q ≤ Bq) (hP : HasIntBound P L) :
    HasIntBound (Polynomial.C q * P) (Bq + L) := by
  obtain ⟨den, Pz, hpos, hden, hmap, hcoeff⟩ := hP
  have hqden : q.den ≤ 2 ^ Bq := by
    have hlog : Nat.log 2 q.den + 1 ≤ Bq := by rw [ratBitComplexity_eq_add] at hq; omega
    exact (Nat.lt_pow_succ_log_self one_lt_two _).le.trans (Nat.pow_le_pow_right two_pos hlog)
  have hqnum : q.num.natAbs ≤ 2 ^ Bq := by
    have hlog : Nat.log 2 q.num.natAbs + 1 ≤ Bq := by rw [ratBitComplexity_eq_add] at hq; omega
    exact (Nat.lt_pow_succ_log_self one_lt_two _).le.trans (Nat.pow_le_pow_right two_pos hlog)
  refine ⟨q.den * den, Polynomial.C q.num * Pz, Nat.mul_pos q.pos hpos, ?_, ?_, fun k => ?_⟩
  · rw [pow_add]; exact Nat.mul_le_mul hqden hden
  · rw [Polynomial.map_mul, Polynomial.map_C, eq_intCast, hmap, Nat.cast_mul, Polynomial.C_mul]
    have hq_eq : (q.num : ℚ) = (q.den : ℚ) * q := by
      have hne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      calc (q.num : ℚ) = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := (mul_div_cancel₀ _ hne).symm
        _ = (q.den : ℚ) * q := by rw [Rat.num_div_den]
    rw [hq_eq, Polynomial.C_mul]; ring
  · rw [Polynomial.coeff_C_mul, Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul hqnum (hcoeff k)

private theorem hasIntBound_sum {m : ℕ} {P : Fin m → Polynomial ℚ} {L : Fin m → ℕ}
    (hP : ∀ j, HasIntBound (P j) (L j)) :
    HasIntBound (∑ j : Fin m, P j) ((∑ j : Fin m, L j) + m) := by
  classical
  choose den Pz hpos hden hmap hcoeff using hP
  let D_all : ℕ := ∏ j : Fin m, den j
  let Pz_all : Polynomial ℤ :=
    ∑ j : Fin m, Polynomial.C (∏ j' ∈ univ.erase j, (den j' : ℤ)) * Pz j
  have hDpos : 0 < D_all := Finset.prod_pos fun j _ => hpos j
  have hDle : D_all ≤ 2 ^ ∑ j : Fin m, L j := by
    calc D_all ≤ ∏ j : Fin m, 2 ^ L j := Finset.prod_le_prod fun j _ => hden j
      _ = 2 ^ ∑ j : Fin m, L j := Finset.prod_pow_eq_pow_sum _ _ _
  refine ⟨D_all, Pz_all, hDpos, hDle.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)),
    ?_, fun k => ?_⟩
  · dsimp only [Pz_all]
    rw [Polynomial.map_sum, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, hmap j]
    have hsplit : (D_all : ℚ) = (∏ j' ∈ univ.erase j, (den j' : ℚ)) * (den j : ℚ) := by
      have h1 : D_all = (∏ j' ∈ univ.erase j, den j') * den j :=
        (Finset.prod_erase_mul univ den (mem_univ j)).symm
      rw [h1, Nat.cast_mul, Nat.cast_prod]
    have hCeq : (Int.castRingHom ℚ) (∏ x ∈ univ.erase j, (den x : ℤ)) =
        ∏ x ∈ univ.erase j, (den x : ℚ) := by
      rw [map_prod]; refine prod_congr rfl fun _ _ => by simp
    rw [hsplit, hCeq, Polynomial.C_mul, mul_assoc]
  · dsimp only [Pz_all]
    rw [Polynomial.finsetSum_coeff]
    have hsum_le : (∑ j : Fin m, (Polynomial.C (∏ j' ∈ univ.erase j, (den j' : ℤ)) *
        Pz j).coeff k).natAbs ≤ ∑ _j : Fin m, 2 ^ ∑ i : Fin m, L i := by
      refine (Int.natAbs_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [Polynomial.coeff_C_mul, Int.natAbs_mul]
      have hprod_le : (∏ j' ∈ univ.erase j, (den j' : ℤ)).natAbs ≤
          2 ^ ∑ j' ∈ univ.erase j, L j' := by
        rw [Int.natAbs_prod]
        calc ∏ j' ∈ univ.erase j, (den j' : ℤ).natAbs
            ≤ ∏ j' ∈ univ.erase j, 2 ^ L j' := Finset.prod_le_prod fun j' _ => by
                rw [Int.natAbs_natCast]; exact hden j'
          _ = 2 ^ ∑ j' ∈ univ.erase j, L j' := Finset.prod_pow_eq_pow_sum _ _ _
      calc (∏ j' ∈ univ.erase j, (den j' : ℤ)).natAbs * ((Pz j).coeff k).natAbs
          ≤ 2 ^ (∑ j' ∈ univ.erase j, L j') * 2 ^ L j := Nat.mul_le_mul hprod_le (hcoeff j k)
        _ = 2 ^ (∑ j' ∈ univ.erase j, L j' + L j) := (pow_add 2 _ _).symm
        _ = 2 ^ ∑ i : Fin m, L i := by rw [Finset.sum_erase_add _ _ (mem_univ j)]
    calc _ ≤ m * 2 ^ ∑ i : Fin m, L i := by
          simpa [sum_const, smul_eq_mul] using hsum_le
      _ ≤ 2 ^ m * 2 ^ ∑ i : Fin m, L i := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ ((∑ i : Fin m, L i) + m) := by rw [← pow_add, add_comm]

private theorem natAbs_coeff_mul_int_le {A B : Polynomial ℤ} {dA MA MB : ℕ}
    (hdA : A.natDegree ≤ dA) (hA : ∀ k, (A.coeff k).natAbs ≤ MA)
    (hB : ∀ k, (B.coeff k).natAbs ≤ MB) (k : ℕ) :
    ((A * B).coeff k).natAbs ≤ (dA + 1) * MA * MB := by
  rw [Polynomial.coeff_mul]
  have h1 : (∑ x ∈ antidiagonal k, A.coeff x.1 * B.coeff x.2).natAbs ≤
      ∑ x ∈ (antidiagonal k).filter (fun x => x.1 ≤ dA), (A.coeff x.1 * B.coeff x.2).natAbs := by
    have hsplit : ∑ x ∈ antidiagonal k, A.coeff x.1 * B.coeff x.2 =
        ∑ x ∈ (antidiagonal k).filter (fun x => x.1 ≤ dA), A.coeff x.1 * B.coeff x.2 := by
      symm
      refine sum_subset (filter_subset _ _) fun x hx hnot => ?_
      have hgt : dA < x.1 := by simp only [mem_filter, hx, true_and] at hnot; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdA.trans_lt hgt), zero_mul]
    rw [hsplit]
    exact Int.natAbs_sum_le _ _
  have hcard : ((antidiagonal k).filter (fun x => x.1 ≤ dA)).card ≤ dA + 1 := by
    have hsub : ((antidiagonal k).filter (fun x => x.1 ≤ dA)).image Prod.fst ⊆ range (dA + 1) := by
      intro a ha
      rw [mem_image] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      exact mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hx).2)
    have hinj : Set.InjOn Prod.fst ((antidiagonal k).filter (fun x => x.1 ≤ dA) : Set (ℕ × ℕ)) := by
      intro x hx y hy hxy
      have hx' := mem_antidiagonal.1 (mem_filter.1 hx).1
      have hy' := mem_antidiagonal.1 (mem_filter.1 hy).1
      exact Prod.ext hxy (by omega)
    calc ((antidiagonal k).filter (fun x => x.1 ≤ dA)).card
        = (((antidiagonal k).filter (fun x => x.1 ≤ dA)).image Prod.fst).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (range (dA + 1)).card := Finset.card_le_card hsub
      _ = dA + 1 := card_range _
  calc (∑ x ∈ antidiagonal k, A.coeff x.1 * B.coeff x.2).natAbs
      ≤ ∑ x ∈ (antidiagonal k).filter (fun x => x.1 ≤ dA), (A.coeff x.1 * B.coeff x.2).natAbs := h1
    _ ≤ ∑ _x ∈ (antidiagonal k).filter (fun x => x.1 ≤ dA), (MA * MB) :=
        sum_le_sum fun x _ => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hA x.1) (hB x.2)
    _ = ((antidiagonal k).filter (fun x => x.1 ≤ dA)).card * (MA * MB) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ (dA + 1) * (MA * MB) := Nat.mul_le_mul_right _ hcard
    _ = (dA + 1) * MA * MB := (mul_assoc _ _ _).symm

private theorem succ_le_two_pow_of_pos : ∀ {n : ℕ}, 1 ≤ n → n + 1 ≤ 2 ^ n
  | 0, h => by omega
  | 1, _ => by norm_num
  | n + 2, _ => by
    have ih := succ_le_two_pow_of_pos (n := n + 1) (by omega)
    rw [pow_succ]; omega

private theorem hasIntBound_prod {m : ℕ} {P : Fin m → Polynomial ℚ} {d L : Fin m → ℕ}
    (hd : ∀ j, (P j).natDegree ≤ d j) (hd1 : ∀ j, 1 ≤ d j)
    (hP : ∀ j, HasIntBound (P j) (L j)) :
    HasIntBound (∏ j : Fin m, P j) ((∑ j : Fin m, L j) + ∑ j : Fin m, d j) := by
  induction m with
  | zero =>
    refine ⟨1, 1, Nat.one_pos, le_rfl, by simp, fun k => ?_⟩
    rw [Polynomial.coeff_one]; split_ifs <;> simp
  | succ m ih =>
    obtain ⟨den0, Pz0, hpos0, hden0, hmap0, hcoeff0⟩ := hP 0
    obtain ⟨denR, PzR, hposR, hdenR, hmapR, hcoeffR⟩ :=
      ih (fun j => hd j.succ) (fun j => hd1 j.succ) (fun j => hP j.succ)
    have hdeg0 : Pz0.natDegree ≤ d 0 := by
      have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
      have h1 : Pz0.natDegree = (Polynomial.C (den0 : ℚ) * P 0).natDegree := by
        rw [← hmap0, Polynomial.natDegree_map_eq_of_injective hinj]
      rw [h1, Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr hpos0.ne')]
      exact hd 0
    have hd0_pow : d 0 + 1 ≤ 2 ^ d 0 := succ_le_two_pow_of_pos (hd1 0)
    refine ⟨den0 * denR, Pz0 * PzR, Nat.mul_pos hpos0 hposR, ?_, ?_, fun k => ?_⟩
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      calc den0 * denR ≤ 2 ^ L 0 * 2 ^ ((∑ j : Fin m, L j.succ) + ∑ j : Fin m, d j.succ) :=
            Nat.mul_le_mul hden0 hdenR
        _ = 2 ^ (L 0 + ((∑ j : Fin m, L j.succ) + ∑ j : Fin m, d j.succ)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (L 0 + ∑ j : Fin m, L j.succ + (d 0 + ∑ j : Fin m, d j.succ)) :=
            Nat.pow_le_pow_right two_pos (by omega)
    · rw [Fin.prod_univ_succ, Polynomial.map_mul, hmap0, hmapR, Nat.cast_mul, Polynomial.C_mul]
      ring
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h1 := natAbs_coeff_mul_int_le hdeg0 hcoeff0 hcoeffR k
      calc ((Pz0 * PzR).coeff k).natAbs
          ≤ (d 0 + 1) * 2 ^ L 0 * 2 ^ ((∑ j : Fin m, L j.succ) + ∑ j : Fin m, d j.succ) := h1
        _ ≤ 2 ^ d 0 * 2 ^ L 0 * 2 ^ ((∑ j : Fin m, L j.succ) + ∑ j : Fin m, d j.succ) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd0_pow)
        _ = 2 ^ (L 0 + ∑ j : Fin m, L j.succ + (d 0 + ∑ j : Fin m, d j.succ)) := by
            rw [← pow_add, ← pow_add]; congr 1; omega

private theorem totalDegree_finsetSum_le' {K : Type*} [CommSemiring K] {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ K) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i => (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (totalDegree_add _ _).trans (max_le_max le_rfl ih)

private theorem totalDegree_finsetProd_le' {K : Type*} [CommSemiring K] {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ K) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private theorem totalDegree_spFormula_le_nodeCount {K : Type*} [CommSemiring K] {n : ℕ}
    (F : SPFormula K n) : F.polynomial.totalDegree ≤ F.nodeCount := by
  induction F with
  | input i =>
    simp only [SPFormula.polynomial_input, Formula.nodeCount_input]
    exact totalDegree_X_le i
  | gate op args ih =>
    cases op with
    | const a =>
      have hconst : Formula.gate (SigmaPiOp.const a) args = SPFormula.const a := by
        congr; funext i; exact Fin.elim0 i
      rw [hconst, SPFormula.polynomial_const, totalDegree_C]
      exact Nat.zero_le _
    | add m c =>
      change (SPFormula.add c args).polynomial.totalDegree ≤ (SPFormula.add c args).nodeCount
      rw [SPFormula.polynomial_add]
      refine (totalDegree_finsetSum_le' _ _).trans ?_
      refine Finset.sup_le fun j _ => ?_
      have hmul : (C (c j) * SPFormula.polynomial (args j)).totalDegree ≤
          (SPFormula.polynomial (args j)).totalDegree :=
        (totalDegree_mul _ _).trans (by simp)
      have h1 := hmul.trans (ih j)
      have h2 : (args j).nodeCount ≤ ∑ i : Fin m, (args i).nodeCount :=
        Finset.single_le_sum (f := fun i => (args i).nodeCount) (fun _ _ => Nat.zero_le _)
          (mem_univ j)
      have hnc : (SPFormula.add c args).nodeCount = (∑ i : Fin m, (args i).nodeCount) + 1 :=
        Formula.nodeCount_gate _ _
      omega
    | mul m =>
      change (SPFormula.mul args).polynomial.totalDegree ≤ (SPFormula.mul args).nodeCount
      rw [SPFormula.polynomial_mul]
      refine (totalDegree_finsetProd_le' _ _).trans ?_
      have hsum : ∑ j : Fin m, (SPFormula.polynomial (args j)).totalDegree ≤
          ∑ j : Fin m, (args j).nodeCount := sum_le_sum fun j _ => ih j
      have hnc : (SPFormula.mul args).nodeCount = (∑ j : Fin m, (args j).nodeCount) + 1 :=
        Formula.nodeCount_gate _ _
      exact hsum.trans (by rw [hnc]; omega)

private theorem hasIntBound_evalPrefixPoly_spFormula {n B_a : ℕ} {a : Fin n → ℚ}
    (ha : ∀ i, ratBitComplexity (a i) ≤ B_a) (F : SPFormula ℚ (n + 1)) :
    HasIntBound (evalPrefixPoly a F.polynomial)
      (2 * spFormulaConstBit F + (B_a + 1 + F.productDepth) * F.nodeCount) := by
  induction F with
  | input i =>
    simp only [SPFormula.polynomial_input, spFormulaConstBit_input, Formula.nodeCount_input,
      SPFormula.productDepth_input]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [evalPrefixPoly_eq_map, lastVariableEquiv_X_last, Polynomial.map_X]
      exact hasIntBound_X.mono (Nat.zero_le _)
    · rw [evalPrefixPoly_eq_map, lastVariableEquiv_X_castSucc, Polynomial.map_C, eval_X]
      exact (hasIntBound_C (ha k)).mono (by omega)
  | gate op args ih =>
    cases op with
    | const c =>
      have hconst : Formula.gate (SigmaPiOp.const c) args = SPFormula.const c := by
        congr; funext i; exact Fin.elim0 i
      rw [hconst]
      have hev : evalPrefixPoly a (SPFormula.const c).polynomial = Polynomial.C c := by
        simp [evalPrefixPoly_eq_map, lastVariableEquiv_C]
      rw [hev]
      exact (hasIntBound_C le_rfl).mono (by simp [spFormulaConstBit_const]; omega)
    | add m c =>
      change HasIntBound (evalPrefixPoly a (SPFormula.add c args).polynomial)
        (2 * spFormulaConstBit (SPFormula.add c args) +
          (B_a + 1 + (SPFormula.add c args).productDepth) * (SPFormula.add c args).nodeCount)
      have hev : evalPrefixPoly a (SPFormula.add c args).polynomial =
          ∑ j : Fin m, Polynomial.C (c j) * evalPrefixPoly a (SPFormula.polynomial (args j)) := by
        rw [SPFormula.polynomial_add, evalPrefixPoly_eq_map, map_sum, Polynomial.map_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [map_mul, lastVariableEquiv_C, Polynomial.map_mul, Polynomial.map_C, eval_C]
        rfl
      rw [hev]
      have hterm : ∀ j : Fin m,
          HasIntBound (Polynomial.C (c j) * evalPrefixPoly a (SPFormula.polynomial (args j)))
            (ratBitComplexity (c j) +
              (2 * spFormulaConstBit (args j) +
                (B_a + 1 + SPFormula.productDepth (args j)) * (args j).nodeCount)) := fun j =>
        hasIntBound_C_mul le_rfl (ih j)
      refine (hasIntBound_sum hterm).mono ?_
      have hm_le : m ≤ ∑ j : Fin m, ratBitComplexity (c j) := by
        calc m = ∑ _j : Fin m, 1 := by simp
          _ ≤ ∑ j : Fin m, ratBitComplexity (c j) :=
              sum_le_sum fun j _ => ratBitComplexity_pos (c j)
      have hdep : ∀ j : Fin m,
          SPFormula.productDepth (args j) ≤ (SPFormula.add c args).productDepth := fun j => by
        rw [SPFormula.productDepth_add]
        exact Finset.le_sup (f := fun i => SPFormula.productDepth (args i)) (mem_univ j)
      have hnc : (SPFormula.add c args).nodeCount = (∑ j : Fin m, (args j).nodeCount) + 1 :=
        Formula.nodeCount_gate _ _
      have hsum_nc : ∑ j : Fin m,
            (B_a + 1 + SPFormula.productDepth (args j)) * (args j).nodeCount ≤
          (B_a + 1 + (SPFormula.add c args).productDepth) * (SPFormula.add c args).nodeCount := by
        calc ∑ j : Fin m, (B_a + 1 + SPFormula.productDepth (args j)) * (args j).nodeCount
            ≤ ∑ j : Fin m, (B_a + 1 + (SPFormula.add c args).productDepth) * (args j).nodeCount :=
              sum_le_sum fun j _ => Nat.mul_le_mul_right _ (by have := hdep j; omega)
          _ = (B_a + 1 + (SPFormula.add c args).productDepth) * ∑ j : Fin m, (args j).nodeCount :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (B_a + 1 + (SPFormula.add c args).productDepth) *
                (SPFormula.add c args).nodeCount :=
              Nat.mul_le_mul_left _ (by rw [hnc]; omega)
      have hcb : spFormulaConstBit (SPFormula.add c args) =
          (∑ j : Fin m, ratBitComplexity (c j)) + ∑ j : Fin m, spFormulaConstBit (args j) := rfl
      rw [hcb]
      have hsplit : ∑ j : Fin m, (ratBitComplexity (c j) +
            (2 * spFormulaConstBit (args j) +
              (B_a + 1 + SPFormula.productDepth (args j)) * (args j).nodeCount)) =
          (∑ j : Fin m, ratBitComplexity (c j)) +
            2 * (∑ j : Fin m, spFormulaConstBit (args j)) +
            ∑ j : Fin m, (B_a + 1 + SPFormula.productDepth (args j)) * (args j).nodeCount := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        omega
      omega
    | mul m =>
      change HasIntBound (evalPrefixPoly a (SPFormula.mul args).polynomial)
        (2 * spFormulaConstBit (SPFormula.mul args) +
          (B_a + 1 + (SPFormula.mul args).productDepth) * (SPFormula.mul args).nodeCount)
      have hev : evalPrefixPoly a (SPFormula.mul args).polynomial =
          ∏ j : Fin m, evalPrefixPoly a (SPFormula.polynomial (args j)) := by
        rw [SPFormula.polynomial_mul, evalPrefixPoly_eq_map, map_prod, Polynomial.map_prod]
        rfl
      rw [hev]
      have hd : ∀ j : Fin m, (evalPrefixPoly a (SPFormula.polynomial (args j))).natDegree ≤
          (args j).nodeCount := fun j =>
        Polynomial.natDegree_map_le.trans
          ((natDegree_lastVariableEquiv _).le.trans
            ((degreeOf_le_totalDegree _ _).trans (totalDegree_spFormula_le_nodeCount (args j))))
      have hd1 : ∀ j : Fin m, 1 ≤ (args j).nodeCount :=
        fun j => Nat.succ_le_of_lt (Formula.nodeCount_pos (args j))
      refine (hasIntBound_prod hd hd1 fun j => ih j).mono ?_
      have hdep : ∀ j : Fin m,
          SPFormula.productDepth (args j) + 1 ≤ (SPFormula.mul args).productDepth := fun j => by
        rw [SPFormula.productDepth_mul]
        have := Finset.le_sup (f := fun i => SPFormula.productDepth (args i)) (mem_univ j)
        omega
      have hnc : (SPFormula.mul args).nodeCount = (∑ j : Fin m, (args j).nodeCount) + 1 :=
        Formula.nodeCount_gate _ _
      have hsum_nc : ∑ j : Fin m,
            ((B_a + 1 + SPFormula.productDepth (args j)) * (args j).nodeCount +
              (args j).nodeCount) ≤
          (B_a + 1 + (SPFormula.mul args).productDepth) * (SPFormula.mul args).nodeCount := by
        calc ∑ j : Fin m,
              ((B_a + 1 + SPFormula.productDepth (args j)) * (args j).nodeCount +
                (args j).nodeCount)
            = ∑ j : Fin m,
                (B_a + 1 + (SPFormula.productDepth (args j) + 1)) * (args j).nodeCount :=
              sum_congr rfl fun j _ => by ring
          _ ≤ ∑ j : Fin m, (B_a + 1 + (SPFormula.mul args).productDepth) * (args j).nodeCount :=
              sum_le_sum fun j _ => Nat.mul_le_mul_right _ (by have := hdep j; omega)
          _ = (B_a + 1 + (SPFormula.mul args).productDepth) * ∑ j : Fin m, (args j).nodeCount :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (B_a + 1 + (SPFormula.mul args).productDepth) * (SPFormula.mul args).nodeCount :=
              Nat.mul_le_mul_left _ (by rw [hnc]; omega)
      have hcb : spFormulaConstBit (SPFormula.mul args) =
          ∑ j : Fin m, spFormulaConstBit (args j) := rfl
      rw [hcb]
      have hsplit : (∑ j : Fin m, (2 * spFormulaConstBit (args j) +
            (B_a + 1 + SPFormula.productDepth (args j)) * (args j).nodeCount)) +
            ∑ j : Fin m, (args j).nodeCount =
          2 * (∑ j : Fin m, spFormulaConstBit (args j)) +
            ∑ j : Fin m,
              ((B_a + 1 + SPFormula.productDepth (args j)) * (args j).nodeCount +
                (args j).nodeCount) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        omega
      omega

/-- **Bit-complexity of prefix specialization `f(a, y)` of an `SPFormula` over `ℚ`**: if `F` has
product-depth `≤ Δ`, node count `≤ s`, bit-complexity `≤ B`, total degree `≤ D`, and every entry of
`a : Fin n → ℚ` has bit-complexity `≤ B_a`, then `evalPrefixPoly a F.polynomial` has
bit-complexity at most `(D + 1) * (4 * B + 2 * (B_a + 1 + Δ) * s + 3)`. -/
theorem polyBitComplexity_evalPrefixPoly_spFormula_le {n D s Δ B B_a : ℕ}
    {F : SPFormula ℚ (n + 1)} {a : Fin n → ℚ}
    (hD : F.polynomial.totalDegree ≤ D) (hs : F.nodeCount ≤ s)
    (hΔ : F.productDepth ≤ Δ) (hB : spFormulaBitComplexity F ≤ B)
    (ha : ∀ i, ratBitComplexity (a i) ≤ B_a) :
    polyBitComplexity (evalPrefixPoly a F.polynomial) ≤
      (D + 1) * (4 * B + 2 * (B_a + 1 + Δ) * s + 3) := by
  have hint := hasIntBound_evalPrefixPoly_spFormula ha F
  have h1 := polyBitComplexity_le_of_hasIntBound hint
  have hdeg : (evalPrefixPoly a F.polynomial).natDegree ≤ D :=
    Polynomial.natDegree_map_le.trans
      ((natDegree_lastVariableEquiv _).le.trans ((degreeOf_le_totalDegree _ _).trans hD))
  have hcb : spFormulaConstBit F ≤ B := (Nat.le_add_left _ _).trans hB
  have hmul : (B_a + 1 + F.productDepth) * F.nodeCount ≤ (B_a + 1 + Δ) * s :=
    Nat.mul_le_mul (by omega) hs
  calc polyBitComplexity (evalPrefixPoly a F.polynomial)
      ≤ ((evalPrefixPoly a F.polynomial).natDegree + 1) *
          (2 * (2 * spFormulaConstBit F + (B_a + 1 + F.productDepth) * F.nodeCount) + 3) := h1
    _ ≤ (D + 1) * (4 * B + 2 * (B_a + 1 + Δ) * s + 3) :=
        Nat.mul_le_mul (Nat.succ_le_succ hdeg) (by linarith)

/-- **Bit-complexity of the formal derivative of a univariate rational polynomial**: if `P` has
degree `≤ D` and bit-complexity `≤ B`, then `P.derivative` has bit-complexity at most
`B + (D + 1) * (D + 1)`. -/
theorem polyBitComplexity_derivative_le {P : Polynomial ℚ} {D B : ℕ}
    (hD : P.natDegree ≤ D) (hB : polyBitComplexity P ≤ B) :
    polyBitComplexity P.derivative ≤ B + (D + 1) * (D + 1) := by
  simp only [polyBitComplexity_eq_sum]
  have hdeg : P.derivative.natDegree ≤ D :=
    ((Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ _)).trans hD
  have hterm : ∀ k ∈ range (P.derivative.natDegree + 1),
      ratBitComplexity (P.derivative.coeff k) ≤
        (if k + 1 ≤ P.natDegree then ratBitComplexity (P.coeff (k + 1)) else 3) + (D + 1) := by
    intro k hk
    have hk_le : k ≤ D := by rw [mem_range] at hk; omega
    rw [Polynomial.coeff_derivative]
    split_ifs with hkn
    · set q := P.coeff (k + 1)
      have heq : q * ((k : ℚ) + 1) = ((q.num * ((k + 1 : ℕ) : ℤ) : ℤ) : ℚ) / ((q.den : ℤ) : ℚ) := by
        have hne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
        conv_lhs => rw [← Rat.num_div_den q]
        push_cast; field_simp [hne]
      rw [heq]
      obtain ⟨hnum, hden⟩ := rat_num_den_le_of_div (q.num * ((k + 1 : ℕ) : ℤ)) (q.den : ℤ)
        (Int.natCast_ne_zero.mpr q.pos.ne')
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hnum
      rw [Int.natAbs_natCast] at hden
      have hqn : q.num.natAbs ≤ 2 ^ (Nat.log 2 q.num.natAbs + 1) :=
        (Nat.lt_pow_succ_log_self one_lt_two _).le
      have hlogD : Nat.log 2
            (((q.num * ((k + 1 : ℕ) : ℤ) : ℤ) : ℚ) / ((q.den : ℤ) : ℚ)).den ≤
          Nat.log 2 q.den := Nat.log_mono_right hden
      have hlogN_tight : Nat.log 2 (q.num.natAbs * (k + 1)) ≤ Nat.log 2 q.num.natAbs + 1 + D := by
        have hk1' : k + 1 ≤ 2 ^ D := by
          rcases Nat.eq_zero_or_pos D with rfl | hDpos
          · have : k = 0 := by omega
            subst this; norm_num
          · exact (Nat.succ_le_succ hk_le).trans (succ_le_two_pow_of_pos hDpos)
        have h0 : q.num.natAbs * (k + 1) ≤ 2 ^ (Nat.log 2 q.num.natAbs + 1 + D) := by
          rw [pow_add]; exact Nat.mul_le_mul hqn hk1'
        exact (Nat.log_mono_right h0).trans_eq (Nat.log_pow one_lt_two _)
      have hlogN' : Nat.log 2
            (((q.num * ((k + 1 : ℕ) : ℤ) : ℤ) : ℚ) / ((q.den : ℤ) : ℚ)).num.natAbs ≤
          Nat.log 2 q.num.natAbs + 1 + D :=
        (Nat.log_mono_right hnum).trans hlogN_tight
      simp only [ratBitComplexity_eq_add]; omega
    · have hc0 : P.coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hc0, zero_mul]
      simp [ratBitComplexity_eq_add]
  have hall : ∑ k ∈ range (P.derivative.natDegree + 1), ratBitComplexity (P.derivative.coeff k) ≤
      (∑ k ∈ range (P.derivative.natDegree + 1),
        if k + 1 ≤ P.natDegree then ratBitComplexity (P.coeff (k + 1)) else 3) +
      (P.derivative.natDegree + 1) * (D + 1) := by
    calc ∑ k ∈ range (P.derivative.natDegree + 1), ratBitComplexity (P.derivative.coeff k)
        ≤ ∑ k ∈ range (P.derivative.natDegree + 1),
            ((if k + 1 ≤ P.natDegree then ratBitComplexity (P.coeff (k + 1)) else 3) + (D + 1)) :=
          sum_le_sum hterm
      _ = _ := by rw [Finset.sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have htight : ∑ k ∈ range (P.derivative.natDegree + 1),
        (if k + 1 ≤ P.natDegree then ratBitComplexity (P.coeff (k + 1)) else 3) ≤
      polyBitComplexity P := by
    rcases Nat.eq_zero_or_pos P.natDegree with hP0 | hPpos
    · have hd0 : P.derivative.natDegree = 0 := by
        have := Polynomial.natDegree_derivative_le P; omega
      rw [hd0, sum_range_one]
      have hnot : ¬ (0 + 1 ≤ P.natDegree) := by omega
      rw [ite_eq_right hnot]
      simp only [polyBitComplexity_eq_sum]
      rw [hP0, sum_range_one]
      simp only [ratBitComplexity_eq_add]; omega
    · have hdlt : P.derivative.natDegree + 1 ≤ P.natDegree := by
        have := Polynomial.natDegree_derivative_lt hPpos.ne'; omega
      have heq : ∑ k ∈ range (P.derivative.natDegree + 1),
            (if k + 1 ≤ P.natDegree then ratBitComplexity (P.coeff (k + 1)) else 3) =
          ∑ k ∈ range (P.derivative.natDegree + 1), ratBitComplexity (P.coeff (k + 1)) :=
        sum_congr rfl fun k hk => by rw [ite_eq_left (by rw [mem_range] at hk; omega)]
      rw [heq]
      calc ∑ k ∈ range (P.derivative.natDegree + 1), ratBitComplexity (P.coeff (k + 1))
          ≤ ∑ k ∈ range P.natDegree, ratBitComplexity (P.coeff (k + 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hdlt)
              (fun _ _ _ => Nat.zero_le _)
        _ ≤ polyBitComplexity P := by
            simp only [polyBitComplexity_eq_sum]
            rw [Finset.sum_range_succ']
            exact Nat.le_add_right _ _
  have hmul : (P.derivative.natDegree + 1) * (D + 1) ≤ (D + 1) * (D + 1) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ hdeg)
  omega

/-! ### Part 4: Bit-Complexity in `AdjoinRoot A` (Roots, Reductions, and Inverses) -/

theorem adjoinRootBitComplexity_neg {A : Polynomial ℚ} (hA : A.Monic) (x : AdjoinRoot A) :
    adjoinRootBitComplexity hA (-x) = adjoinRootBitComplexity hA x := by
  simp only [adjoinRootBitComplexity_eq_modByMonic, polyBitComplexity_eq_sum]
  rw [map_neg, Polynomial.natDegree_neg]
  refine sum_congr rfl fun k _ => by rw [Polynomial.coeff_neg, ratBitComplexity_neg]

/-- Bit-complexity of the distinguished root `AdjoinRoot.root A ∈ ℚ[u] / ⟨A(u)⟩` is at most
`B_A + 6` for every monic polynomial `A` of degree `r ≥ 1` and bit-complexity `≤ B_A`. -/
theorem adjoinRootBitComplexity_root_le {A : Polynomial ℚ} (hA : A.Monic) {r B_A : ℕ}
    (hr : A.natDegree = r) (hpos : 1 ≤ r) (hB_A : polyBitComplexity A ≤ B_A) :
    adjoinRootBitComplexity hA (AdjoinRoot.root A) ≤ B_A + 6 := by
  simp only [adjoinRootBitComplexity_eq_modByMonic]
  rw [← AdjoinRoot.mk_X, AdjoinRoot.modByMonicHom_mk]
  rcases eq_or_lt_of_le hpos with rfl | hgt
  · have hmod : (Polynomial.X : Polynomial ℚ) %ₘ A = Polynomial.C (-A.coeff 0) := by
      have hA_eq : A = Polynomial.X + Polynomial.C (A.coeff 0) := by
        have h1 := Polynomial.as_sum_range_C_mul_X_pow A
        rw [hr, Finset.sum_range_succ, Finset.sum_range_one] at h1
        have hlc : A.coeff 1 = 1 := by rw [← hr]; exact hA.coeff_natDegree
        rw [hlc] at h1
        simpa [add_comm] using h1
      have hdiv : Polynomial.X = Polynomial.C (-A.coeff 0) + A * 1 := by
        calc Polynomial.X
            = Polynomial.C (-A.coeff 0) + (Polynomial.X + Polynomial.C (A.coeff 0)) * 1 := by
                rw [map_neg]; ring
          _ = Polynomial.C (-A.coeff 0) + A * 1 := by rw [← hA_eq]
      have h0 : (A * 1) %ₘ A = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hA).2 ⟨1, rfl⟩
      rw [hdiv, Polynomial.add_modByMonic, h0, add_zero, Polynomial.modByMonic_eq_self_iff hA]
      rw [Polynomial.degree_eq_natDegree hA.ne_zero, hr]
      exact Polynomial.degree_C_le.trans_lt (by norm_num)
    rw [hmod]
    simp only [polyBitComplexity_eq_sum]
    rw [Polynomial.natDegree_C, sum_range_one, Polynomial.coeff_C_zero, ratBitComplexity_neg]
    have h0_le : ratBitComplexity (A.coeff 0) ≤ polyBitComplexity A := by
      simp only [polyBitComplexity_eq_sum]
      exact Finset.single_le_sum (f := fun i => ratBitComplexity (A.coeff i))
        (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
    omega
  · have hmod : (Polynomial.X : Polynomial ℚ) %ₘ A = Polynomial.X := by
      rw [Polynomial.modByMonic_eq_self_iff hA, Polynomial.degree_X,
        Polynomial.degree_eq_natDegree hA.ne_zero, hr]
      exact Nat.cast_lt.2 hgt
    rw [hmod]
    simp only [polyBitComplexity_eq_sum]
    rw [Polynomial.natDegree_X, sum_range_succ, sum_range_one]
    simp [ratBitComplexity_eq_add]

private theorem hasIntBound_X_pow_modByMonic {A : Polynomial ℚ} (hA : A.Monic) {r B_A : ℕ}
    (hr : A.natDegree = r) (hpos : 1 ≤ r) (hB_A : polyBitComplexity A ≤ B_A) (m : ℕ) :
    HasIntBound ((Polynomial.X ^ m) %ₘ A) (m * (2 * B_A + 1)) := by
  let D_A : ℕ := ∏ t ∈ range (r + 1), (A.coeff t).den
  have hDA_pos : 0 < D_A := Finset.prod_pos fun t _ => (A.coeff t).pos
  have hDA_le : D_A ≤ 2 ^ B_A := by
    have h1 : ∀ t ∈ range (r + 1), (A.coeff t).den ≤ 2 ^ (Nat.log 2 (A.coeff t).den + 1) :=
      fun t _ => (Nat.lt_pow_succ_log_self one_lt_two _).le
    have hsum : ∑ t ∈ range (r + 1), (Nat.log 2 (A.coeff t).den + 1) ≤ B_A := by
      refine (le_trans ?_ hB_A)
      simp only [polyBitComplexity_eq_sum]; rw [hr]
      exact sum_le_sum fun t _ => by simp only [ratBitComplexity_eq_add]; omega
    calc D_A ≤ ∏ t ∈ range (r + 1), 2 ^ (Nat.log 2 (A.coeff t).den + 1) := Finset.prod_le_prod h1
      _ = 2 ^ ∑ t ∈ range (r + 1), (Nat.log 2 (A.coeff t).den + 1) :=
          Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ 2 ^ B_A := Nat.pow_le_pow_right two_pos hsum
  let Az : Polynomial ℤ := ∑ t ∈ range (r + 1),
    Polynomial.monomial t ((A.coeff t).num * ((D_A / (A.coeff t).den : ℕ) : ℤ))
  have hAz_coeff : ∀ t, Az.coeff t =
      if t ∈ range (r + 1) then (A.coeff t).num * ((D_A / (A.coeff t).den : ℕ) : ℤ) else 0 := by
    intro t; dsimp only [Az]; rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]; rw [Finset.sum_ite_eq']
  have hAz_map : Az.map (Int.castRingHom ℚ) = Polynomial.C (D_A : ℚ) * A := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun t => ?_)
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    by_cases ht : t ≤ r
    · have hmem : t ∈ range (r + 1) := mem_range_succ_iff.2 ht
      have hdvd : (A.coeff t).den ∣ D_A := Finset.dvd_prod_of_mem _ hmem
      rw [hAz_coeff t, ite_eq_left hmem, eq_intCast, Int.cast_mul, Int.cast_natCast,
        Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (A.coeff t).pos.ne')]
      calc ((A.coeff t).num : ℚ) * ((D_A : ℚ) / ((A.coeff t).den : ℚ))
          = (D_A : ℚ) * (((A.coeff t).num : ℚ) / ((A.coeff t).den : ℚ)) := by ring
        _ = (D_A : ℚ) * A.coeff t := by rw [Rat.num_div_den]
    · have hnot : t ∉ range (r + 1) := by simp; omega
      rw [hAz_coeff t, ite_eq_right hnot, map_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  have hAz_bound : ∀ t, (Az.coeff t).natAbs ≤ 2 ^ (2 * B_A) := by
    intro t
    by_cases ht : t ∈ range (r + 1)
    · rw [hAz_coeff t, ite_eq_left ht, Int.natAbs_mul, Int.natAbs_natCast]
      have hnum_le : (A.coeff t).num.natAbs ≤ 2 ^ B_A := by
        have h1 : ratBitComplexity (A.coeff t) ≤ B_A := by
          refine le_trans ?_ hB_A
          simp only [polyBitComplexity_eq_sum]; rw [hr]
          exact Finset.single_le_sum (f := fun i => ratBitComplexity (A.coeff i))
            (fun _ _ => Nat.zero_le _) ht
        have hlog : Nat.log 2 (A.coeff t).num.natAbs + 1 ≤ B_A := by
          rw [ratBitComplexity_eq_add] at h1; omega
        exact (Nat.lt_pow_succ_log_self one_lt_two _).le.trans (Nat.pow_le_pow_right two_pos hlog)
      calc (A.coeff t).num.natAbs * (D_A / (A.coeff t).den)
          ≤ 2 ^ B_A * 2 ^ B_A := Nat.mul_le_mul hnum_le ((Nat.div_le_self _ _).trans hDA_le)
        _ = 2 ^ (2 * B_A) := by rw [← pow_add, two_mul]
    · rw [hAz_coeff t, ite_eq_right ht]; simp
  have hind : ∀ k : ℕ, ∃ Q : Polynomial ℤ,
      Q.map (Int.castRingHom ℚ) = Polynomial.C ((D_A : ℚ) ^ k) * ((Polynomial.X ^ k) %ₘ A) ∧
      ∀ t, (Q.coeff t).natAbs ≤ (2 ^ (2 * B_A + 1)) ^ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨1, ?_, fun t => ?_⟩
      · have h1 : (1 : Polynomial ℚ) %ₘ A = 1 := by
          rw [Polynomial.modByMonic_eq_self_iff hA, Polynomial.degree_one,
            Polynomial.degree_eq_natDegree hA.ne_zero, hr]
          exact Nat.cast_lt.2 hpos
        simp [h1]
      · simp [Polynomial.coeff_one]; split_ifs <;> simp
    | succ k ih =>
      obtain ⟨Q, hQmap, hQbd⟩ := ih
      let Q' : Polynomial ℤ :=
        Polynomial.C (D_A : ℤ) * (Polynomial.X * Q) - Polynomial.C (Q.coeff (r - 1)) * Az
      have hstep : (Polynomial.X ^ (k + 1)) %ₘ A =
          Polynomial.X * ((Polynomial.X ^ k) %ₘ A) -
            Polynomial.C (((Polynomial.X ^ k) %ₘ A).coeff (r - 1)) * A := by
        set P := (Polynomial.X ^ k) %ₘ A
        set R := Polynomial.X * P - Polynomial.C (P.coeff (r - 1)) * A
        have hPdeg : ∀ t, r ≤ t → P.coeff t = 0 := by
          intro t ht
          by_cases hP0 : P = 0
          · simp [hP0]
          · have hlt := Polynomial.degree_modByMonic_lt (Polynomial.X ^ k) hA
            rw [Polynomial.degree_eq_natDegree hP0, Polynomial.degree_eq_natDegree hA.ne_zero,
              hr] at hlt
            exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Nat.cast_lt.mp hlt).trans_le ht)
        have hRcoeff : ∀ t, r ≤ t → R.coeff t = 0 := by
          intro t ht
          cases t with
          | zero => omega
          | succ t' =>
            simp only [R, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
            rcases eq_or_lt_of_le ht with heq | hgt
            · have hAr : A.coeff (t' + 1) = 1 := by
                rw [show t' + 1 = r by omega, ← hr]; exact hA.coeff_natDegree
              rw [hAr, show t' = r - 1 by omega, mul_one, sub_self]
            · have hA0 : A.coeff (t' + 1) = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              rw [hPdeg t' (by omega), hA0, mul_zero, sub_zero]
        have hRdeg : R.degree < A.degree := by
          rw [Polynomial.degree_eq_natDegree hA.ne_zero, hr]
          by_cases hR0 : R = 0
          · rw [hR0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe r
          · rw [Polynomial.degree_eq_natDegree hR0, Nat.cast_lt]
            by_contra hge
            exact Polynomial.leadingCoeff_ne_zero.mpr hR0 (hRcoeff R.natDegree (by omega))
        have hdiv : Polynomial.X ^ (k + 1) =
            R + A * (Polynomial.X * ((Polynomial.X ^ k) /ₘ A) +
              Polynomial.C (P.coeff (r - 1))) := by
          have h0 := Polynomial.modByMonic_add_div (Polynomial.X ^ k) A
          have h1 : Polynomial.X ^ (k + 1) =
              Polynomial.X * P + A * (Polynomial.X * ((Polynomial.X ^ k) /ₘ A)) := by
            calc Polynomial.X ^ (k + 1) = Polynomial.X * Polynomial.X ^ k := by ring
              _ = Polynomial.X * (P + A * ((Polynomial.X ^ k) /ₘ A)) := by rw [h0]
              _ = _ := by ring
          dsimp only [R]; rw [h1]; ring
        have hAQ0 : (A * (Polynomial.X * ((Polynomial.X ^ k) /ₘ A) +
            Polynomial.C (P.coeff (r - 1)))) %ₘ A = 0 :=
          (Polynomial.modByMonic_eq_zero_iff_dvd hA).2 ⟨_, rfl⟩
        rw [hdiv, Polynomial.add_modByMonic, hAQ0, add_zero, Polynomial.modByMonic_eq_self_iff hA]
        exact hRdeg
      refine ⟨Q', ?_, fun t => ?_⟩
      · rw [hstep]
        have hcoeffQ : (Q.coeff (r - 1) : ℚ) =
            (D_A : ℚ) ^ k * (((Polynomial.X ^ k) %ₘ A).coeff (r - 1)) := by
          have := congrArg (fun p : Polynomial ℚ => p.coeff (r - 1)) hQmap
          simpa only [Polynomial.coeff_map, eq_intCast, Polynomial.coeff_C_mul] using this
        dsimp only [Q']
        rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_C, Polynomial.map_X, eq_intCast, eq_intCast,
          Int.cast_natCast, hQmap, hAz_map, hcoeffQ, pow_succ, Polynomial.C_mul, Polynomial.C_mul]
        ring
      · have h1 : (Q'.coeff t).natAbs ≤
            D_A * ((Polynomial.X * Q).coeff t).natAbs +
              (Q.coeff (r - 1)).natAbs * (Az.coeff t).natAbs := by
          have hsub := Int.natAbs_sub_le ((Polynomial.C (D_A : ℤ) * (Polynomial.X * Q)).coeff t)
            ((Polynomial.C (Q.coeff (r - 1)) * Az).coeff t)
          simpa only [Q', Polynomial.coeff_sub, Polynomial.coeff_C_mul, Int.natAbs_mul,
            Int.natAbs_natCast] using hsub
        have hXbd : ((Polynomial.X * Q).coeff t).natAbs ≤ (2 ^ (2 * B_A + 1)) ^ k := by
          cases t with
          | zero => simp
          | succ t => simpa [Polynomial.coeff_X_mul] using hQbd t
        have hDA2 : D_A ≤ 2 ^ (2 * B_A) := hDA_le.trans (Nat.pow_le_pow_right two_pos (by omega))
        calc (Q'.coeff t).natAbs
            ≤ 2 ^ (2 * B_A) * (2 ^ (2 * B_A + 1)) ^ k +
                (2 ^ (2 * B_A + 1)) ^ k * 2 ^ (2 * B_A) :=
              h1.trans (Nat.add_le_add (Nat.mul_le_mul hDA2 hXbd)
                (Nat.mul_le_mul (hQbd _) (hAz_bound t)))
          _ = (2 ^ (2 * B_A + 1)) ^ (k + 1) := by rw [pow_succ', pow_succ]; ring
  obtain ⟨Q, hQmap, hQbd⟩ := hind m
  refine ⟨D_A ^ m, Q, pow_pos hDA_pos m, ?_, by simpa using hQmap, fun t => ?_⟩
  · calc D_A ^ m ≤ (2 ^ B_A) ^ m := Nat.pow_le_pow_left hDA_le m
      _ = 2 ^ (B_A * m) := (pow_mul 2 B_A m).symm
      _ ≤ 2 ^ (m * (2 * B_A + 1)) := Nat.pow_le_pow_right two_pos (by nlinarith)
  · calc (Q.coeff t).natAbs ≤ (2 ^ (2 * B_A + 1)) ^ m := hQbd t
      _ = 2 ^ (m * (2 * B_A + 1)) := by rw [← pow_mul, mul_comm]

/-- **Bit-complexity of `AdjoinRoot.mk A P`** (`P %ₘ A`): if `P ∈ ℚ[y]` has degree `≤ D` and
bit-complexity `≤ B_P`, and `A` is monic of degree `r ≥ 1` and bit-complexity `≤ B_A`, then
`adjoinRootBitComplexity hA (AdjoinRoot.mk A P)` is polynomially bounded in `r, D, B_A, B_P`. -/
theorem adjoinRootBitComplexity_mk_le {A P : Polynomial ℚ} (hA : A.Monic) {r D B_A B_P : ℕ}
    (hr : A.natDegree = r) (hpos : 1 ≤ r) (hB_A : polyBitComplexity A ≤ B_A)
    (hPD : P.natDegree ≤ D) (hBP : polyBitComplexity P ≤ B_P) :
    adjoinRootBitComplexity hA (AdjoinRoot.mk A P) ≤
      r * (2 * (B_P + (D + 1) * (D * (2 * B_A + 1) + 4)) + 3) := by
  simp only [adjoinRootBitComplexity_eq_modByMonic]
  rw [AdjoinRoot.modByMonicHom_mk]
  have hPmod : P %ₘ A =
      ∑ k : Fin (D + 1), Polynomial.C (P.coeff k.val) * ((Polynomial.X ^ k.val) %ₘ A) := by
    have hPsum : P = ∑ k : Fin (D + 1), Polynomial.C (P.coeff k.val) * Polynomial.X ^ k.val := by
      rw [Fin.sum_univ_eq_sum_range (fun k => Polynomial.C (P.coeff k) * Polynomial.X ^ k)]
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
      refine sum_subset (Finset.range_mono (Nat.succ_le_succ hPD)) fun k hk hnot => ?_
      have hgt : P.natDegree < k := by simp only [mem_range] at hk hnot; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul]
    conv_lhs => rw [hPsum]
    have hmod_sum : ∀ (s : Finset (Fin (D + 1))) (f : Fin (D + 1) → Polynomial ℚ),
        (∑ k ∈ s, f k) %ₘ A = ∑ k ∈ s, (f k %ₘ A) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp [Polynomial.zero_modByMonic]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih]
    rw [hmod_sum]
    refine sum_congr rfl fun k _ => ?_
    have hCmod : (Polynomial.C (P.coeff k.val) * Polynomial.X ^ k.val) %ₘ A =
        Polynomial.C (P.coeff k.val) * ((Polynomial.X ^ k.val) %ₘ A) := by
      have h1 := Polynomial.modByMonic_add_div (Polynomial.X ^ k.val) A
      have h2 : Polynomial.C (P.coeff k.val) * Polynomial.X ^ k.val =
          Polynomial.C (P.coeff k.val) * ((Polynomial.X ^ k.val) %ₘ A) +
            A * (Polynomial.C (P.coeff k.val) * ((Polynomial.X ^ k.val) /ₘ A)) := by
        calc Polynomial.C (P.coeff k.val) * Polynomial.X ^ k.val
            = Polynomial.C (P.coeff k.val) *
                ((Polynomial.X ^ k.val) %ₘ A + A * ((Polynomial.X ^ k.val) /ₘ A)) := by rw [h1]
          _ = _ := by ring
      have h0 : (A * (Polynomial.C (P.coeff k.val) * ((Polynomial.X ^ k.val) /ₘ A))) %ₘ A = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd hA).2 ⟨_, rfl⟩
      rw [h2, Polynomial.add_modByMonic, h0, add_zero, Polynomial.modByMonic_eq_self_iff hA]
      by_cases hc : P.coeff k.val = 0
      · rw [hc, map_zero, zero_mul, Polynomial.degree_zero,
          Polynomial.degree_eq_natDegree hA.ne_zero]
        exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_C_mul hc]
        exact Polynomial.degree_modByMonic_lt _ hA
    exact hCmod
  have hterm : ∀ k : Fin (D + 1),
      HasIntBound (Polynomial.C (P.coeff k.val) * ((Polynomial.X ^ k.val) %ₘ A))
        (ratBitComplexity (P.coeff k.val) + k.val * (2 * B_A + 1)) := fun k =>
    hasIntBound_C_mul le_rfl (hasIntBound_X_pow_modByMonic hA hr hpos hB_A k.val)
  have hint : HasIntBound (P %ₘ A) (B_P + (D + 1) * (D * (2 * B_A + 1) + 4)) := by
    rw [hPmod]
    refine (hasIntBound_sum hterm).mono ?_
    have hsum_P : ∑ k : Fin (D + 1), ratBitComplexity (P.coeff k.val) ≤ B_P + 3 * (D + 1) := by
      have h1 : ∀ k : Fin (D + 1), ratBitComplexity (P.coeff k.val) ≤
          (if k.val ≤ P.natDegree then ratBitComplexity (P.coeff k.val) else 0) + 3 := by
        intro k; split_ifs with hk
        · omega
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp [ratBitComplexity_eq_add]
      have h2 := sum_le_sum fun k (_ : k ∈ univ) => h1 k
      rw [Finset.sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
      have h3 : ∑ k : Fin (D + 1),
            (if k.val ≤ P.natDegree then ratBitComplexity (P.coeff k.val) else 0) ≤ B_P := by
        rw [Fin.sum_univ_eq_sum_range (fun k =>
          if k ≤ P.natDegree then ratBitComplexity (P.coeff k) else 0), ← Finset.sum_filter]
        refine le_trans ?_ hBP
        simp only [polyBitComplexity_eq_sum]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => Nat.zero_le _)
        rw [mem_filter] at hk; exact mem_range.2 (by omega)
      omega
    have hsum_k : ∑ k : Fin (D + 1), k.val * (2 * B_A + 1) ≤ (D + 1) * (D * (2 * B_A + 1)) := by
      calc ∑ k : Fin (D + 1), k.val * (2 * B_A + 1)
          ≤ ∑ _k : Fin (D + 1), D * (2 * B_A + 1) :=
            sum_le_sum fun k _ => Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 k.isLt)
        _ = (D + 1) * (D * (2 * B_A + 1)) := by simp [sum_const, smul_eq_mul]
    rw [Finset.sum_add_distrib]
    nlinarith
  have hdeg_mod : (P %ₘ A).natDegree + 1 ≤ r := by
    by_cases h0 : P %ₘ A = 0
    · rw [h0, Polynomial.natDegree_zero]; exact hpos
    · have hlt := Polynomial.degree_modByMonic_lt P hA
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hA.ne_zero, hr] at hlt
      exact Nat.cast_lt.mp hlt
  exact (polyBitComplexity_le_of_hasIntBound hint).trans (Nat.mul_le_mul_right _ hdeg_mod)

private theorem natAbs_det_int_le {r B : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (hM : ∀ i j, (M i j).natAbs ≤ B) :
    M.det.natAbs ≤ r.factorial * B ^ r := by
  rw [Matrix.det_apply']
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc ∑ σ : Equiv.Perm (Fin r), (↑↑(Equiv.Perm.sign σ) * ∏ i : Fin r, M (σ i) i).natAbs
      ≤ ∑ _σ : Equiv.Perm (Fin r), B ^ r := by
        refine sum_le_sum fun σ _ => ?_
        rw [Int.natAbs_mul, Int.natAbs_prod]
        have hs : ((Equiv.Perm.sign σ : ℤ)).natAbs = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hs, one_mul]
        calc ∏ i : Fin r, (M (σ i) i).natAbs
            ≤ ∏ _i : Fin r, B := Finset.prod_le_prod fun i _ => hM (σ i) i
          _ = B ^ r := by simp [prod_const]
    _ = r.factorial * B ^ r := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

/-- **Bit-complexity of multiplicative inverses in `ℚ[u] / ⟨A(u)⟩`**: for an irreducible monic
`A ∈ ℚ[u]` of degree `r ≥ 1` and bit-complexity `≤ B_A`, if `α ≠ 0` has bit-complexity `≤ B_α`,
then `α⁻¹` (and `-α⁻¹`) has bit-complexity bounded explicitly as a polynomial in `r, B_α, B_A`. -/
theorem adjoinRootBitComplexity_inv_le {A : Polynomial ℚ} (hA : A.Monic) [Fact (Irreducible A)]
    {r B_A B_α : ℕ} (hr : A.natDegree = r) (hpos : 1 ≤ r) (hB_A : polyBitComplexity A ≤ B_A)
    {α : AdjoinRoot A} (hα : α ≠ 0) (hB_α : adjoinRootBitComplexity hA α ≤ B_α) :
    let L_M := B_α + 2 * r * (3 * B_A + 1) + 4
    let L1 := r * L_M + r
    let K := (r ^ 2 + 1) * L1
    adjoinRootBitComplexity hA α⁻¹ ≤ r * (2 * ((r + 1) * K + r * r) + 3) := by
  intro L_M L1 K
  let c : Fin r → ℚ := fun k => (AdjoinRoot.modByMonicHom hA α).coeff k.val
  let M : Matrix (Fin r) (Fin r) ℚ :=
    Matrix.of fun i j => ∑ k : Fin r, c k * mulStructConst A k j i
  have hrepr : ∀ x : AdjoinRoot A,
      x = ∑ j : Fin r, AdjoinRoot.of A ((AdjoinRoot.modByMonicHom hA x).coeff j.val) *
        AdjoinRoot.root A ^ j.val := by
    intro x
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [AdjoinRoot.modByMonicHom_mk]
    set P := q %ₘ A
    have hPdeg : P.natDegree < r := by
      by_cases hP0 : P = 0
      · rw [hP0, Polynomial.natDegree_zero]; exact hpos
      · have hlt := Polynomial.degree_modByMonic_lt q hA
        rw [Polynomial.degree_eq_natDegree hP0, Polynomial.degree_eq_natDegree hA.ne_zero,
          hr] at hlt
        exact Nat.cast_lt.mp hlt
    have hmk : AdjoinRoot.mk A q = AdjoinRoot.mk A P := by
      have h0 := congrArg (AdjoinRoot.mk A) (Polynomial.modByMonic_add_div q A)
      simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at h0
      exact h0.symm
    conv_lhs => rw [hmk, Polynomial.as_sum_range' P r hPdeg]
    rw [map_sum, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  have hmul_M : ∀ v : Fin r → ℚ,
      α * (∑ j : Fin r, AdjoinRoot.of A (v j) * AdjoinRoot.root A ^ j.val) =
        ∑ i : Fin r, AdjoinRoot.of A ((M *ᵥ v) i) * AdjoinRoot.root A ^ i.val := by
    intro v
    conv_lhs => rw [hrepr α]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hterm : ∀ k j : Fin r,
        (AdjoinRoot.of A (c k) * AdjoinRoot.root A ^ k.val) *
          (AdjoinRoot.of A (v j) * AdjoinRoot.root A ^ j.val) =
        ∑ i : Fin r, AdjoinRoot.of A (c k * mulStructConst A k j i * v j) *
          AdjoinRoot.root A ^ i.val := by
      intro k j
      calc (AdjoinRoot.of A (c k) * AdjoinRoot.root A ^ k.val) *
            (AdjoinRoot.of A (v j) * AdjoinRoot.root A ^ j.val)
          = AdjoinRoot.of A (c k) * AdjoinRoot.of A (v j) *
              (AdjoinRoot.root A ^ k.val * AdjoinRoot.root A ^ j.val) := by ring
        _ = AdjoinRoot.of A (c k) * AdjoinRoot.of A (v j) *
              ∑ i : Fin r, AdjoinRoot.of A (mulStructConst A k j i) *
                AdjoinRoot.root A ^ i.val := by rw [mulStructConst_spec hA hr k j]
        _ = ∑ i : Fin r, AdjoinRoot.of A (c k * mulStructConst A k j i * v j) *
              AdjoinRoot.root A ^ i.val := by
            rw [Finset.mul_sum]; refine sum_congr rfl fun i _ => by simp only [map_mul]; ring
    change ∑ k : Fin r, ∑ j : Fin r,
        (AdjoinRoot.of A (c k) * AdjoinRoot.root A ^ k.val) *
          (AdjoinRoot.of A (v j) * AdjoinRoot.root A ^ j.val) = _
    simp_rw [hterm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Finset.sum_mul, map_sum, map_mul]
  have hbasis_eq : ∀ u v : Fin r → ℚ,
      (∑ i : Fin r, AdjoinRoot.of A (u i) * AdjoinRoot.root A ^ i.val) =
        (∑ i : Fin r, AdjoinRoot.of A (v i) * AdjoinRoot.root A ^ i.val) → u = v := by
    subst hr
    intro u v heq
    have hli := Fintype.linearIndependent_iff.1 (AdjoinRoot.powerBasisAux' hA).linearIndependent
    have hpow : ∀ j : Fin A.natDegree,
        (AdjoinRoot.powerBasisAux' hA) j = AdjoinRoot.root A ^ j.val :=
      (AdjoinRoot.powerBasis' hA).basis_eq_pow
    have h0 : ∑ i : Fin A.natDegree, (u i - v i) • (AdjoinRoot.powerBasisAux' hA) i = 0 := by
      have hrew : ∀ i : Fin A.natDegree,
          (u i - v i) • (AdjoinRoot.powerBasisAux' hA) i =
            AdjoinRoot.of A (u i) * AdjoinRoot.root A ^ i.val -
              AdjoinRoot.of A (v i) * AdjoinRoot.root A ^ i.val := fun i => by
        rw [hpow i, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_sub]; ring
      simp_rw [hrew, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 heq
    funext i
    exact sub_eq_zero.1 (hli _ h0 i)
  let w : Fin r → ℚ := fun j => (AdjoinRoot.modByMonicHom hA α⁻¹).coeff j.val
  let e0 : Fin r → ℚ := fun i => if i.val = 0 then 1 else 0
  have hMw : M *ᵥ w = e0 := by
    apply hbasis_eq
    rw [← hmul_M w, ← hrepr α⁻¹, mul_inv_cancel₀ hα]
    rw [Finset.sum_eq_single (⟨0, hpos⟩ : Fin r)]
    · simp [e0]
    · intro i _ hne
      have hi0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [e0, hi0]
    · intro h; exact absurd (mem_univ (⟨0, hpos⟩ : Fin r)) h
  have hMdet_ne : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hprod0 : α * (∑ j : Fin r, AdjoinRoot.of A (v j) * AdjoinRoot.root A ^ j.val) = 0 := by
      rw [hmul_M v, hv0]; simp
    have hsum0 := (mul_eq_zero.1 hprod0).resolve_left hα
    exact hv_ne (hbasis_eq v 0 (by simpa using hsum0))
  -- Clear denominators across all entries of `M` into an integer matrix `Mz`.
  have hM_entry : ∀ i j : Fin r, (M i j).den ≤ 2 ^ L1 ∧ (M i j).num.natAbs ≤ 2 ^ L1 := by
    intro i j
    have hterm : ∀ k : Fin r,
        HasIntBound (Polynomial.C (c k * mulStructConst A k j i)) L_M := by
      intro k
      have hc_bit : ratBitComplexity (c k) ≤ B_α := by
        by_cases hk : k.val ≤ (AdjoinRoot.modByMonicHom hA α).natDegree
        · refine le_trans ?_ hB_α
          simp only [adjoinRootBitComplexity_eq_modByMonic, polyBitComplexity_eq_sum]
          exact Finset.single_le_sum
            (f := fun t => ratBitComplexity ((AdjoinRoot.modByMonicHom hA α).coeff t))
            (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
        · have hc0 : c k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hB3 : 3 ≤ B_α := by
            have h0 : ratBitComplexity ((AdjoinRoot.modByMonicHom hA α).coeff 0) ≤
                adjoinRootBitComplexity hA α :=
              Finset.single_le_sum
                (f := fun t => ratBitComplexity ((AdjoinRoot.modByMonicHom hA α).coeff t))
                (fun _ _ => Nat.zero_le _) (mem_range.2 (Nat.zero_lt_succ _))
            have h0' : ratBitComplexity ((AdjoinRoot.modByMonicHom hA α).coeff 0) ≤ B_α :=
              h0.trans hB_α
            rw [ratBitComplexity_eq_add] at h0'; omega
          rw [hc0]; simp only [ratBitComplexity_eq_add, Rat.num_zero, Int.natAbs_zero,
            Nat.log_zero_right, Rat.den_zero, Nat.log_one_right]; omega
      have hsc_bit := ratBitComplexity_mulStructConst_le hA hr hpos hB_A k j i
      have hmul_b : HasIntBound (Polynomial.C (c k) * Polynomial.C (mulStructConst A k j i))
          (B_α + (2 * r * (3 * B_A + 1) + 3)) :=
        hasIntBound_C_mul hc_bit (hasIntBound_C hsc_bit)
      rw [← Polynomial.C_mul] at hmul_b
      exact hmul_b.mono (by dsimp only [L_M]; omega)
    have hsum := hasIntBound_sum hterm
    have hsum_eq : ∑ k : Fin r, Polynomial.C (c k * mulStructConst A k j i) =
        Polynomial.C (M i j) := by
      rw [← map_sum]; rfl
    rw [hsum_eq] at hsum
    obtain ⟨den, Pz, hden_pos, hden_le, hmap, hcoeff⟩ := hsum
    have hsum_L : (∑ _k : Fin r, L_M) + r = L1 := by simp [L1, sum_const, smul_eq_mul]
    rw [hsum_L] at hden_le hcoeff
    have hval : M i j = ((Pz.coeff 0 : ℤ) : ℚ) / ((den : ℤ) : ℚ) := by
      have h0 := congrArg (fun p : Polynomial ℚ => p.coeff 0) hmap
      simp only [Polynomial.coeff_map, eq_intCast, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_zero] at h0
      have hne : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
      rw [Int.cast_natCast, h0, mul_div_cancel_left₀ _ hne]
    rw [hval]
    obtain ⟨hnum, hden'⟩ := rat_num_den_le_of_div (Pz.coeff 0) (den : ℤ)
      (Int.natCast_ne_zero.mpr hden_pos.ne')
    rw [Int.natAbs_natCast] at hden'
    exact ⟨hden'.trans hden_le, hnum.trans (hcoeff 0)⟩
  let D_all : ℕ := ∏ i : Fin r, ∏ j : Fin r, (M i j).den
  have hD_pos : 0 < D_all := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (M i j).pos
  have hD_le : D_all ≤ 2 ^ (r ^ 2 * L1) := by
    calc D_all ≤ ∏ _i : Fin r, ∏ _j : Fin r, 2 ^ L1 :=
          Finset.prod_le_prod fun i _ => Finset.prod_le_prod fun j _ => (hM_entry i j).1
      _ = 2 ^ (r ^ 2 * L1) := by simp [prod_const, ← pow_mul]; ring
  let Mz : Matrix (Fin r) (Fin r) ℤ :=
    Matrix.of fun i j => (M i j).num * ((D_all / (M i j).den : ℕ) : ℤ)
  have hMz_map : Mz.map (Int.castRingHom ℚ) = (D_all : ℚ) • M := by
    ext i j
    simp only [Matrix.map_apply, Mz, Matrix.of_apply, eq_intCast, Int.cast_mul, Int.cast_natCast,
      Matrix.smul_apply, smul_eq_mul]
    have hdvd : (M i j).den ∣ D_all :=
      dvd_trans (Finset.dvd_prod_of_mem (fun j' => (M i j').den) (mem_univ j))
        (Finset.dvd_prod_of_mem (fun i' => ∏ j' : Fin r, (M i' j').den) (mem_univ i))
    rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (M i j).pos.ne')]
    calc ((M i j).num : ℚ) * ((D_all : ℚ) / ((M i j).den : ℚ))
        = (D_all : ℚ) * (((M i j).num : ℚ) / ((M i j).den : ℚ)) := by ring
      _ = (D_all : ℚ) * M i j := by rw [Rat.num_div_den]
  have hMz_bd : ∀ i j : Fin r, (Mz i j).natAbs ≤ 2 ^ K := by
    intro i j
    simp only [Mz, Matrix.of_apply, Int.natAbs_mul, Int.natAbs_natCast]
    calc (M i j).num.natAbs * (D_all / (M i j).den)
        ≤ 2 ^ L1 * 2 ^ (r ^ 2 * L1) :=
          Nat.mul_le_mul (hM_entry i j).2 ((Nat.div_le_self _ _).trans hD_le)
      _ = 2 ^ K := by rw [← pow_add]; congr 1; dsimp only [K]; ring
  have hMz_det_ne : Mz.det ≠ 0 := by
    intro h0
    have hq : ((Mz.det : ℤ) : ℚ) = (D_all : ℚ) ^ r * M.det := by
      have h1 := RingHom.map_det (Int.castRingHom ℚ) Mz
      change ((Mz.det : ℤ) : ℚ) = (Mz.map (Int.castRingHom ℚ)).det at h1
      rw [hMz_map, Matrix.det_smul, Fintype.card_fin] at h1
      exact h1
    rw [h0, Int.cast_zero] at hq
    exact mul_ne_zero (pow_ne_zero r (Nat.cast_ne_zero.mpr hD_pos.ne')) hMdet_ne hq.symm
  have hfact : r.factorial ≤ 2 ^ (r * r) := by
    calc r.factorial ≤ r ^ r := Nat.factorial_le_pow r
      _ ≤ (2 ^ r) ^ r := Nat.pow_le_pow_left Nat.lt_two_pow_self.le r
      _ = 2 ^ (r * r) := (pow_mul 2 r r).symm
  have hdet_bd : Mz.det.natAbs ≤ 2 ^ (r * K + r * r) := by
    calc Mz.det.natAbs ≤ r.factorial * (2 ^ K) ^ r := natAbs_det_int_le Mz hMz_bd
      _ ≤ 2 ^ (r * r) * 2 ^ (r * K) := by
          rw [← pow_mul, mul_comm K r]
          exact Nat.mul_le_mul_right _ hfact
      _ = 2 ^ (r * K + r * r) := by rw [← pow_add, add_comm]
  have hadj_bd : ∀ i : Fin r, (Mz.adjugate i ⟨0, hpos⟩).natAbs ≤ 2 ^ (r * K + r * r) := by
    intro i
    rw [Matrix.adjugate_apply]
    have hupd : ∀ a b : Fin r,
        (Mz.updateRow ⟨0, hpos⟩ (Pi.single i (1 : ℤ)) a b).natAbs ≤ 2 ^ K := by
      intro a b
      by_cases ha : a = ⟨0, hpos⟩
      · subst ha
        rw [Matrix.updateRow_self]
        by_cases hb : b = i
        · subst hb; simp [Nat.one_le_pow]
        · simp [Pi.single_eq_of_ne hb]
      · rw [Matrix.updateRow_ne ha]
        exact hMz_bd a b
    calc (Mz.updateRow ⟨0, hpos⟩ (Pi.single i (1 : ℤ))).det.natAbs
        ≤ r.factorial * (2 ^ K) ^ r := natAbs_det_int_le _ hupd
      _ ≤ 2 ^ (r * r) * 2 ^ (r * K) := by
          rw [← pow_mul, mul_comm K r]
          exact Nat.mul_le_mul_right _ hfact
      _ = 2 ^ (r * K + r * r) := by rw [← pow_add, add_comm]
  have hw_eq : ∀ i : Fin r,
      w i = (((D_all : ℤ) * Mz.adjugate i ⟨0, hpos⟩ : ℤ) : ℚ) / ((Mz.det : ℤ) : ℚ) := by
    intro i
    have hmul : (Mz.map (Int.castRingHom ℚ)) *ᵥ w = (D_all : ℚ) • e0 := by
      rw [hMz_map, Matrix.smul_mulVec, hMw]
    have hcram := congrArg ((Mz.map (Int.castRingHom ℚ)).adjugate *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul] at hcram
    have hci := congrFun hcram i
    simp only [Pi.smul_apply, smul_eq_mul] at hci
    have hdetQ : (Mz.map (Int.castRingHom ℚ)).det = (Mz.det : ℚ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℚ) Mz).symm
    have hadjQ : ((Mz.map (Int.castRingHom ℚ)).adjugate *ᵥ e0) i =
        ((Mz.adjugate i ⟨0, hpos⟩ : ℤ) : ℚ) := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, hpos⟩]
      · simp only [e0, ↓reduceIte, mul_one]
        have h1 := congrFun (congrFun (RingHom.map_adjugate (Int.castRingHom ℚ) Mz) i) ⟨0, hpos⟩
        simpa using h1.symm
      · intro j _ hne
        have hj0 : j.val ≠ 0 := fun h => hne (Fin.ext h)
        simp [e0, hj0]
      · intro h; exact absurd (mem_univ (⟨0, hpos⟩ : Fin r)) h
    rw [hdetQ, hadjQ] at hci
    have hneQ : (Mz.det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hMz_det_ne
    rw [Int.cast_mul, Int.cast_natCast, eq_div_iff hneQ, mul_comm (w i), hci]
  have hw_bit : ∀ i : Fin r, ratBitComplexity (w i) ≤ 2 * ((r + 1) * K + r * r) + 3 := by
    intro i
    rw [hw_eq i]
    obtain ⟨hnum, hden⟩ := rat_num_den_le_of_div ((D_all : ℤ) * Mz.adjugate i ⟨0, hpos⟩)
      Mz.det hMz_det_ne
    have hD_le_K : D_all ≤ 2 ^ K :=
      hD_le.trans (Nat.pow_le_pow_right two_pos (by dsimp only [K]; nlinarith))
    have hnum_le : ((D_all : ℤ) * Mz.adjugate i ⟨0, hpos⟩).natAbs ≤ 2 ^ ((r + 1) * K + r * r) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      calc D_all * (Mz.adjugate i ⟨0, hpos⟩).natAbs
          ≤ 2 ^ K * 2 ^ (r * K + r * r) := Nat.mul_le_mul hD_le_K (hadj_bd i)
        _ = 2 ^ ((r + 1) * K + r * r) := by rw [← pow_add]; congr 1; ring
    have hden_le : Mz.det.natAbs ≤ 2 ^ ((r + 1) * K + r * r) :=
      hdet_bd.trans (Nat.pow_le_pow_right two_pos (by nlinarith))
    have hlogN : Nat.log 2 ((((D_all : ℤ) * Mz.adjugate i ⟨0, hpos⟩ : ℤ) : ℚ) /
        ((Mz.det : ℤ) : ℚ)).num.natAbs ≤ (r + 1) * K + r * r :=
      (Nat.log_mono_right (hnum.trans hnum_le)).trans_eq (Nat.log_pow one_lt_two _)
    have hlogD : Nat.log 2 ((((D_all : ℤ) * Mz.adjugate i ⟨0, hpos⟩ : ℤ) : ℚ) /
        ((Mz.det : ℤ) : ℚ)).den ≤ (r + 1) * K + r * r :=
      (Nat.log_mono_right (hden.trans hden_le)).trans_eq (Nat.log_pow one_lt_two _)
    simp only [ratBitComplexity_eq_add]; omega
  have hdeg_inv : (AdjoinRoot.modByMonicHom hA α⁻¹).natDegree + 1 ≤ r := by
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective α⁻¹
    rw [← hq, AdjoinRoot.modByMonicHom_mk]
    by_cases h0 : q %ₘ A = 0
    · rw [h0, Polynomial.natDegree_zero]; exact hpos
    · have hlt := Polynomial.degree_modByMonic_lt q hA
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hA.ne_zero, hr] at hlt
      exact Nat.cast_lt.mp hlt
  simp only [adjoinRootBitComplexity_eq_modByMonic, polyBitComplexity_eq_sum]
  calc ∑ k ∈ range ((AdjoinRoot.modByMonicHom hA α⁻¹).natDegree + 1),
        ratBitComplexity ((AdjoinRoot.modByMonicHom hA α⁻¹).coeff k)
      ≤ ∑ _k ∈ range ((AdjoinRoot.modByMonicHom hA α⁻¹).natDegree + 1),
          (2 * ((r + 1) * K + r * r) + 3) :=
        sum_le_sum fun k hk => hw_bit ⟨k, (mem_range.1 hk).trans_le hdeg_inv⟩
    _ = ((AdjoinRoot.modByMonicHom hA α⁻¹).natDegree + 1) * (2 * ((r + 1) * K + r * r) + 3) := by
        rw [sum_const, card_range, smul_eq_mul]
    _ ≤ r * (2 * ((r + 1) * K + r * r) + 3) := Nat.mul_le_mul_right _ hdeg_inv

/-- Negated-inverse bit-complexity bound for `-α⁻¹` in `ℚ[u] / ⟨A(u)⟩` (Newton step scalar). -/
theorem adjoinRootBitComplexity_neg_inv_le {A : Polynomial ℚ} (hA : A.Monic)
    [Fact (Irreducible A)] {r B_A B_α : ℕ} (hr : A.natDegree = r) (hpos : 1 ≤ r)
    (hB_A : polyBitComplexity A ≤ B_A) {α : AdjoinRoot A} (hα : α ≠ 0)
    (hB_α : adjoinRootBitComplexity hA α ≤ B_α) :
    let L_M := B_α + 2 * r * (3 * B_A + 1) + 4
    let L1 := r * L_M + r
    let K := (r ^ 2 + 1) * L1
    adjoinRootBitComplexity hA (-α⁻¹) ≤ r * (2 * ((r + 1) * K + r * r) + 3) := by
  rw [adjoinRootBitComplexity_neg]
  exact adjoinRootBitComplexity_inv_le hA hr hpos hB_A hα hB_α

end Papers.arxiv_2403_01965

end
