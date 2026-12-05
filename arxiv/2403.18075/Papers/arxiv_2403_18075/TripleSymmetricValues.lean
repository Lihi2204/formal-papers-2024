module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Finite and Symmetric Euler
   Sums and Finite and Symmetric (Alternating) Multiple $T$-Values", arXiv:2403.18075 (v1),
   https://arxiv.org/abs/2403.18075, DOI: https://doi.org/10.3390/axioms13040210. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18075.TripleEulerIntegrals

/-!
# Symmetric Multiple $T$- and $S$-Values at $(1, 1, 1)$ (Proposition 3.9)

This module formalizes **Proposition 3.9** (`prop:tripSMTV`, `main.tex` lines 678--719) from
Section 3 of Jianqiang Zhao, *Finite and Symmetric Euler Sums and Finite and Symmetric
(Alternating) Multiple $T$-Values* (`arXiv:2403.18075v1`, *Axioms* 2024, 13(4), 210):

$$T_{\shuffle}^{\mathcal{S}}(1, 1, 1) = -S_{\shuffle}^{\mathcal{S}}(1, 1, 1)
  = \frac{3}{16}\zeta(3).$$

## Main declarations

- `symmetricMultipleT_shuffle_one_one_one`:
  $T_{\shuffle}^{\mathcal{S}}(1, 1, 1) = \frac{3}{16}\zeta(3)$
- `symmetricMultipleS_shuffle_one_one_one`:
  $S_{\shuffle}^{\mathcal{S}}(1, 1, 1) = -\frac{3}{16}\zeta(3)$

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.18075v1`, Section 3):
- `lines 678--719`: Proposition 3.9 (`prop:tripSMTV`)

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open Filter Finset MeasureTheory Set MultipleZeta
open scoped Topology

/-! ### Section 1: Shuffle Regularization and Expansion of $T_{\shuffle}^{\mathcal{S}}(1, 1, 1)$ -/

section ShuffleReduction

private lemma eulerSumLin_add (f g : WordAlg3) :
    eulerSumLin (f + g) = eulerSumLin f + eulerSumLin g :=
  map_add eulerSumLin f g

private lemma eulerSumLin_smul (r : ℚ) (f : WordAlg3) :
    eulerSumLin (r • f) = (r : ℝ) * eulerSumLin f := by
  rw [map_smul, Rat.smul_def]

private lemma eulerSumLin_single' (w : Word3) (c : ℚ) :
    eulerSumLin (MonoidAlgebra.single w c) = (c : ℝ) * eulerSumWord w :=
  eulerSumLin_single w c

private lemma regLeftProj3_single' (w : Word3) :
    regLeftProj3 (MonoidAlgebra.single w 1) = regLeftElem3 w := by
  rw [regLeftProj3_single, one_smul]

private lemma algShuffle3_single_single (u v : Word3) :
    algShuffle3 (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1) =
      ((wordShuffle3 u v).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum := by
  dsimp only [algShuffle3_def]
  change (Finsupp.single u (1 : ℚ)).sum _ = _
  rw [Finsupp.sum_single_index (by simp)]
  change (Finsupp.single v (1 : ℚ)).sum _ = _
  rw [Finsupp.sum_single_index (by simp)]
  simp only [one_mul]

private lemma eulerShuffleReg_singleton_pos_one : eulerShuffleReg [.pos 1] = 0 := by
  rw [eulerShuffleReg_def, regLeftProj3_single']
  have hw : wordToIntegral (wordOfSignedList [.pos 1]) = FreeMonoid.of .pos := rfl
  rw [hw]
  have hreg : regLeftElem3 (FreeMonoid.of .pos) = 0 := rfl
  rw [hreg, map_zero]

private lemma eulerShuffleReg_pos_one_pos_one : eulerShuffleReg [.pos 1, .pos 1] = 0 := by
  rw [eulerShuffleReg_def, regLeftProj3_single']
  have hw : wordToIntegral (wordOfSignedList [.pos 1, .pos 1]) =
      FreeMonoid.ofList [.pos, .pos] := rfl
  rw [hw]
  have hreg : regLeftElem3 (FreeMonoid.ofList [.pos, .pos]) = 0 := rfl
  rw [hreg, map_zero]

private lemma eulerShuffleReg_pos_one_neg_one :
    eulerShuffleReg [.pos 1, .neg 1] = -eulerSum [.neg 1, .neg 1] := by
  rw [eulerShuffleReg_def, regLeftProj3_single']
  have hw : wordToIntegral (wordOfSignedList [.pos 1, .neg 1]) =
      FreeMonoid.ofList [.pos, .neg] := rfl
  rw [hw]
  have hreg : regLeftElem3 (FreeMonoid.ofList [.pos, .neg]) =
      (-1 : ℚ) • (MonoidAlgebra.single (FreeMonoid.of .neg) 1 *
        algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ 1) 1)
          (MonoidAlgebra.single (FreeMonoid.ofList []) 1)) := rfl
  rw [hreg, algShuffle3_single_single]
  have hsh : wordShuffle3 (FreeMonoid.of .pos ^ 1) (FreeMonoid.ofList []) =
      [FreeMonoid.of .pos] := by
    simp [wordShuffle3_def, listShuffle3_def]
  rw [hsh, List.map_singleton, List.sum_singleton, MonoidAlgebra.single_mul_single, one_mul,
    eulerSumLin_smul, eulerSumLin_single', Rat.cast_neg, Rat.cast_one]
  have hseries : eulerSumWord (FreeMonoid.of .neg * FreeMonoid.of .pos) =
      eulerSum [.neg 1, .neg 1] := by
    rw [eulerSumWord_def]; congr 1
  rw [hseries]; ring

private lemma eulerShuffleReg_pos_one_pos_one_pos_one :
    eulerShuffleReg [.pos 1, .pos 1, .pos 1] = 0 := by
  rw [eulerShuffleReg_def, regLeftProj3_single']
  have hw : wordToIntegral (wordOfSignedList [.pos 1, .pos 1, .pos 1]) =
      FreeMonoid.ofList [.pos, .pos, .pos] := rfl
  rw [hw]
  have hreg : regLeftElem3 (FreeMonoid.ofList [.pos, .pos, .pos]) = 0 := rfl
  rw [hreg, map_zero]

private lemma eulerShuffleReg_pos_one_pos_one_neg_one :
    eulerShuffleReg [.pos 1, .pos 1, .neg 1] = eulerSum [.neg 1, .neg 1, .pos 1] := by
  rw [eulerShuffleReg_def, regLeftProj3_single']
  have hw : wordToIntegral (wordOfSignedList [.pos 1, .pos 1, .neg 1]) =
      FreeMonoid.ofList [.pos, .pos, .neg] := rfl
  rw [hw]
  have hreg : regLeftElem3 (FreeMonoid.ofList [.pos, .pos, .neg]) =
      ((-1 : ℚ) ^ 2) • (MonoidAlgebra.single (FreeMonoid.of .neg) 1 *
        algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ 2) 1)
          (MonoidAlgebra.single (FreeMonoid.ofList []) 1)) := rfl
  rw [hreg, algShuffle3_single_single]
  have hsh : wordShuffle3 (FreeMonoid.of .pos ^ 2) (FreeMonoid.ofList []) =
      [FreeMonoid.ofList [.pos, .pos]] := by
    simp [wordShuffle3_def, listShuffle3_def, sq]
  rw [hsh, List.map_singleton, List.sum_singleton, MonoidAlgebra.single_mul_single, one_mul,
    eulerSumLin_smul, eulerSumLin_single', Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
  have hseries : eulerSumWord (FreeMonoid.of .neg * FreeMonoid.ofList [.pos, .pos]) =
      eulerSum [.neg 1, .neg 1, .pos 1] := by
    rw [eulerSumWord_def]; congr 1
  rw [hseries]; norm_num

private lemma eulerShuffleReg_pos_one_neg_one_pos_one :
    eulerShuffleReg [.pos 1, .neg 1, .pos 1] =
      -eulerSum [.neg 1, .neg 1, .neg 1] - eulerSum [.neg 1, .pos 1, .neg 1] := by
  rw [eulerShuffleReg_def, regLeftProj3_single']
  have hw : wordToIntegral (wordOfSignedList [.pos 1, .neg 1, .pos 1]) =
      FreeMonoid.ofList [.pos, .neg, .neg] := rfl
  rw [hw]
  have hreg : regLeftElem3 (FreeMonoid.ofList [.pos, .neg, .neg]) =
      (-1 : ℚ) • (MonoidAlgebra.single (FreeMonoid.of .neg) 1 *
        algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ 1) 1)
          (MonoidAlgebra.single (FreeMonoid.ofList [.neg]) 1)) := rfl
  rw [hreg, algShuffle3_single_single]
  have hsh : wordShuffle3 (FreeMonoid.of .pos ^ 1) (FreeMonoid.ofList [.neg]) =
      [FreeMonoid.ofList [.pos, .neg], FreeMonoid.ofList [.neg, .pos]] := by
    simp [wordShuffle3_def, listShuffle3_def]
  rw [hsh]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_add,
    MonoidAlgebra.single_mul_single, one_mul, eulerSumLin_smul, eulerSumLin_add,
    eulerSumLin_single', Rat.cast_neg, Rat.cast_one]
  have hs1 : eulerSumWord (FreeMonoid.of .neg * FreeMonoid.ofList [.pos, .neg]) =
      eulerSum [.neg 1, .neg 1, .neg 1] := by rw [eulerSumWord_def]; congr 1
  have hs2 : eulerSumWord (FreeMonoid.of .neg * FreeMonoid.ofList [.neg, .pos]) =
      eulerSum [.neg 1, .pos 1, .neg 1] := by rw [eulerSumWord_def]; congr 1
  rw [hs1, hs2]; ring

private lemma eulerShuffleReg_pos_one_neg_one_neg_one :
    eulerShuffleReg [.pos 1, .neg 1, .neg 1] = -2 * eulerSum [.neg 1, .neg 1, .pos 1] := by
  rw [eulerShuffleReg_def, regLeftProj3_single']
  have hw : wordToIntegral (wordOfSignedList [.pos 1, .neg 1, .neg 1]) =
      FreeMonoid.ofList [.pos, .neg, .pos] := rfl
  rw [hw]
  have hreg : regLeftElem3 (FreeMonoid.ofList [.pos, .neg, .pos]) =
      (-1 : ℚ) • (MonoidAlgebra.single (FreeMonoid.of .neg) 1 *
        algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ 1) 1)
          (MonoidAlgebra.single (FreeMonoid.ofList [.pos]) 1)) := rfl
  rw [hreg, algShuffle3_single_single]
  have hsh : wordShuffle3 (FreeMonoid.of .pos ^ 1) (FreeMonoid.ofList [.pos]) =
      [FreeMonoid.ofList [.pos, .pos], FreeMonoid.ofList [.pos, .pos]] := by
    simp [wordShuffle3_def, listShuffle3_def]
  rw [hsh]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_add,
    MonoidAlgebra.single_mul_single, one_mul, eulerSumLin_smul, eulerSumLin_add,
    eulerSumLin_single', Rat.cast_neg, Rat.cast_one]
  have hs1 : eulerSumWord (FreeMonoid.of .neg * FreeMonoid.ofList [.pos, .pos]) =
      eulerSum [.neg 1, .neg 1, .pos 1] := by rw [eulerSumWord_def]; congr 1
  rw [hs1]; ring

private lemma sum_pi_bool_one {M : Type*} [AddCommMonoid M] (f : (Fin 1 → Bool) → M) :
    (∑ σ : Fin 1 → Bool, f σ) = f ![false] + f ![true] := by
  have heq : (∑ σ : Fin 1 → Bool, f σ) = ∑ b : Bool, f ![b] := by
    refine Fintype.sum_equiv ⟨fun σ ↦ σ 0, fun b ↦ ![b],
      fun σ ↦ by funext j; fin_cases j; rfl, fun _ ↦ rfl⟩ _ _ fun σ ↦ ?_
    have hσ : σ = ![σ 0] := by funext j; fin_cases j; rfl
    conv_lhs => rw [hσ]
    rfl
  rw [heq, Fintype.sum_bool, add_comm]

private lemma sum_pi_bool_two {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Bool) → M) :
    (∑ σ : Fin 2 → Bool, f σ) =
      f ![false, false] + f ![false, true] + (f ![true, false] + f ![true, true]) := by
  have heq : (∑ σ : Fin 2 → Bool, f σ) = ∑ p : Bool × Bool, f ![p.1, p.2] := by
    refine Fintype.sum_equiv ⟨fun σ ↦ (σ 0, σ 1), fun p ↦ ![p.1, p.2],
      fun σ ↦ by funext j; fin_cases j <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩ _ _ fun σ ↦ ?_
    have hσ : σ = ![σ 0, σ 1] := by funext j; fin_cases j <;> rfl
    conv_lhs => rw [hσ]
    rfl
  rw [heq, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  abel

private lemma sum_pi_bool_three {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Bool) → M) :
    (∑ σ : Fin 3 → Bool, f σ) =
      f ![false, false, false] + f ![false, false, true] +
        (f ![false, true, false] + f ![false, true, true]) +
        (f ![true, false, false] + f ![true, false, true] +
          (f ![true, true, false] + f ![true, true, true])) := by
  have heq : (∑ σ : Fin 3 → Bool, f σ) = ∑ p : Bool × Bool × Bool, f ![p.1, p.2.1, p.2.2] := by
    refine Fintype.sum_equiv ⟨fun σ ↦ (σ 0, σ 1, σ 2), fun p ↦ ![p.1, p.2.1, p.2.2],
      fun σ ↦ by funext j; fin_cases j <;> rfl, fun ⟨_, _, _⟩ ↦ rfl⟩ _ _ fun σ ↦ ?_
    have hσ : σ = ![σ 0, σ 1, σ 2] := by funext j; fin_cases j <;> rfl
    conv_lhs => rw [hσ]
    rfl
  rw [heq]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  abel

private lemma regMultipleS_shuffle_one :
    regMultipleS .shuffle [1] = -(Real.log 2 / 2) := by
  rw [regMultipleS_def]
  simp only [List.length_singleton]
  rw [sum_pi_bool_one]
  have hs0 : sSignWeight ![false] = 1 := by rw [sSignWeight_def, Fin.prod_univ_one]; simp
  have hs1 : sSignWeight ![true] = 1 := by rw [sSignWeight_def, Fin.prod_univ_one]; simp
  have hl0 : signedListOfSigns [1] ![false] = [.pos 1] := rfl
  have hl1 : signedListOfSigns [1] ![true] = [.neg 1] := rfl
  rw [hs0, hs1, eulerReg_def, eulerReg_def, hl0, hl1,
    eulerShuffleReg_singleton_pos_one, eulerShuffleReg_of_admissible (by simp), eulerSum_neg_one]
  norm_num; ring

private lemma regMultipleS_shuffle_one_one :
    regMultipleS .shuffle [1, 1] =
      -(1 / 4 : ℝ) * eulerSum [.neg 1, .pos 1] - (1 / 2 : ℝ) * eulerSum [.neg 1, .neg 1] := by
  rw [regMultipleS_def]
  simp only [List.length_cons, List.length_nil]
  rw [sum_pi_bool_two]
  have h00 : sSignWeight ![false, false] = 1 := by rw [sSignWeight_def, Fin.prod_univ_two]; simp
  have h01 : sSignWeight ![false, true] = 1 := by rw [sSignWeight_def, Fin.prod_univ_two]; simp
  have h10 : sSignWeight ![true, false] = -1 := by rw [sSignWeight_def, Fin.prod_univ_two]; simp
  have h11 : sSignWeight ![true, true] = -1 := by rw [sSignWeight_def, Fin.prod_univ_two]; simp
  have l00 : signedListOfSigns [1, 1] ![false, false] = [.pos 1, .pos 1] := rfl
  have l01 : signedListOfSigns [1, 1] ![false, true] = [.pos 1, .neg 1] := rfl
  have l10 : signedListOfSigns [1, 1] ![true, false] = [.neg 1, .pos 1] := rfl
  have l11 : signedListOfSigns [1, 1] ![true, true] = [.neg 1, .neg 1] := rfl
  rw [h00, h01, h10, h11, eulerReg_def, eulerReg_def, eulerReg_def, eulerReg_def,
    l00, l01, l10, l11, eulerShuffleReg_pos_one_pos_one, eulerShuffleReg_pos_one_neg_one,
    eulerShuffleReg_of_admissible (by simp), eulerShuffleReg_of_admissible (by simp)]
  norm_num; ring

private lemma regMultipleS_shuffle_one_one_one :
    regMultipleS .shuffle [1, 1, 1] =
      (1 / 8 : ℝ) * (2 * eulerSum [.neg 1, .neg 1, .pos 1] +
        2 * eulerSum [.neg 1, .pos 1, .neg 1] + eulerSum [.neg 1, .pos 1, .pos 1]) := by
  rw [regMultipleS_def]
  simp only [List.length_cons, List.length_nil]
  rw [sum_pi_bool_three]
  have h000 : sSignWeight ![false, false, false] = 1 := by
    rw [sSignWeight_def, Fin.prod_univ_three]; simp
  have h001 : sSignWeight ![false, false, true] = 1 := by
    rw [sSignWeight_def, Fin.prod_univ_three]; simp
  have h010 : sSignWeight ![false, true, false] = -1 := by
    rw [sSignWeight_def, Fin.prod_univ_three]; simp
  have h011 : sSignWeight ![false, true, true] = -1 := by
    rw [sSignWeight_def, Fin.prod_univ_three]; simp
  have h100 : sSignWeight ![true, false, false] = 1 := by
    rw [sSignWeight_def, Fin.prod_univ_three]; simp
  have h101 : sSignWeight ![true, false, true] = 1 := by
    rw [sSignWeight_def, Fin.prod_univ_three]; simp
  have h110 : sSignWeight ![true, true, false] = -1 := by
    rw [sSignWeight_def, Fin.prod_univ_three]; simp
  have h111 : sSignWeight ![true, true, true] = -1 := by
    rw [sSignWeight_def, Fin.prod_univ_three]; simp
  have l000 : signedListOfSigns [1, 1, 1] ![false, false, false] = [.pos 1, .pos 1, .pos 1] := rfl
  have l001 : signedListOfSigns [1, 1, 1] ![false, false, true] = [.pos 1, .pos 1, .neg 1] := rfl
  have l010 : signedListOfSigns [1, 1, 1] ![false, true, false] = [.pos 1, .neg 1, .pos 1] := rfl
  have l011 : signedListOfSigns [1, 1, 1] ![false, true, true] = [.pos 1, .neg 1, .neg 1] := rfl
  have l100 : signedListOfSigns [1, 1, 1] ![true, false, false] = [.neg 1, .pos 1, .pos 1] := rfl
  have l101 : signedListOfSigns [1, 1, 1] ![true, false, true] = [.neg 1, .pos 1, .neg 1] := rfl
  have l110 : signedListOfSigns [1, 1, 1] ![true, true, false] = [.neg 1, .neg 1, .pos 1] := rfl
  have l111 : signedListOfSigns [1, 1, 1] ![true, true, true] = [.neg 1, .neg 1, .neg 1] := rfl
  rw [h000, h001, h010, h011, h100, h101, h110, h111,
    eulerReg_def, eulerReg_def, eulerReg_def, eulerReg_def,
    eulerReg_def, eulerReg_def, eulerReg_def, eulerReg_def,
    l000, l001, l010, l011, l100, l101, l110, l111,
    eulerShuffleReg_pos_one_pos_one_pos_one, eulerShuffleReg_pos_one_pos_one_neg_one,
    eulerShuffleReg_pos_one_neg_one_pos_one, eulerShuffleReg_pos_one_neg_one_neg_one,
    eulerShuffleReg_of_admissible (by simp), eulerShuffleReg_of_admissible (by simp),
    eulerShuffleReg_of_admissible (by simp), eulerShuffleReg_of_admissible (by simp)]
  norm_num; ring

private lemma symmetricMultipleS_shuffle_one_one_one_eq_neg :
    symmetricMultipleS .shuffle [1, 1, 1] = -symmetricMultipleT .shuffle [1, 1, 1] := by
  rw [symmetricMultipleS_def, symmetricMultipleT_def]
  have hodd : ¬ Even ([1, 1, 1] : List ℕ+).length := by decide
  rw [ite_eq_right hodd, ite_eq_right hodd]
  have hlen : ([1, 1, 1] : List ℕ+).length + 1 = 4 := rfl
  simp_rw [hlen, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [List.take, List.drop, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons,
    PNat.val_ofNat, pow_zero]
  ring

end ShuffleReduction

/-! ### Section 2: Real Stuffle Identities for Weight-2 and Weight-3 Euler Sums -/

section RealStuffle

private lemma multipleHarmonic_neg_one_mul_neg_one (n : ℕ) :
    multipleHarmonic n [.neg 1] * multipleHarmonic n [.neg 1] =
      2 * multipleHarmonic n [.neg 1, .neg 1] + multipleHarmonic n [.pos 2] := by
  induction n with
  | zero => simp [multipleHarmonic_def]
  | succ n ih =>
    rw [multipleHarmonic_singleton, Finset.sum_range_succ, ← multipleHarmonic_singleton]
    have hs1 : multipleHarmonic (n + 1) [.neg 1, .neg 1] =
        multipleHarmonic n [.neg 1, .neg 1] +
          ((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) * multipleHarmonic n [.neg 1] := by
      rw [multipleHarmonic_cons, Finset.sum_range_succ, ← multipleHarmonic_cons]
      simp [pow_one]
    have hs2 : multipleHarmonic (n + 1) [.pos 2] =
        multipleHarmonic n [.pos 2] + 1 / ((n + 1 : ℝ) ^ 2) := by
      rw [multipleHarmonic_singleton, Finset.sum_range_succ, ← multipleHarmonic_singleton]
      simp
    rw [hs1, hs2]
    have hsq : ((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) * ((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) =
        1 / ((n + 1 : ℝ) ^ 2) := by
      rw [div_mul_div_comm, ← pow_add, ← two_mul, (even_two_mul (n + 1)).neg_pow, one_pow, sq]
    simp only [SignedIndex.neg_sgn, SignedIndex.neg_abs, PNat.val_ofNat, pow_one]
    linear_combination ih + hsq

private lemma eulerSum_neg_one_mul_neg_one :
    eulerSum [.neg 1] * eulerSum [.neg 1] =
      2 * eulerSum [.neg 1, .neg 1] + multipleZeta [2] := by
  have h1 := tendsto_multipleHarmonic_of_admissible (s := [.neg 1]) (by simp)
  have h2 := tendsto_multipleHarmonic_of_admissible (s := [.neg 1, .neg 1]) (by simp)
  have h3 := tendsto_multipleHarmonic_of_admissible (s := [.pos 2]) (by simp)
  have hlhs := h1.mul h1
  have hrhs := (tendsto_const_nhds (x := (2 : ℝ)).mul h2).add h3
  simp_rw [multipleHarmonic_neg_one_mul_neg_one] at hlhs
  have heq := tendsto_nhds_unique hlhs hrhs
  have hz2 : eulerSum [.pos 2] = multipleZeta [2] := by
    simpa using eulerSum_map_pos_eq_multipleZeta (l := [2]) (by decide)
  rwa [hz2] at heq

private lemma eulerSum_neg_one_neg_one_val :
    eulerSum [.neg 1, .neg 1] = (1 / 2 : ℝ) * ((Real.log 2) ^ 2 - Real.pi ^ 2 / 6) := by
  have h := eulerSum_neg_one_mul_neg_one
  have hz2 : multipleZeta [2] = Real.pi ^ 2 / 6 := by
    rw [← polylog_two_one, polylog_def, multipleZeta_singleton]; simp
  rw [eulerSum_neg_one, hz2] at h
  linarith

private lemma multipleHarmonic_neg_one_mul_neg_one_neg_one (n : ℕ) :
    multipleHarmonic n [.neg 1] * multipleHarmonic n [.neg 1, .neg 1] =
      3 * multipleHarmonic n [.neg 1, .neg 1, .neg 1] +
        multipleHarmonic n [.pos 2, .neg 1] + multipleHarmonic n [.neg 1, .pos 2] := by
  induction n with
  | zero => simp [multipleHarmonic_def]
  | succ n ih =>
    have hs1 : multipleHarmonic (n + 1) [.neg 1] =
        multipleHarmonic n [.neg 1] + (-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ) := by
      rw [multipleHarmonic_singleton, Finset.sum_range_succ, ← multipleHarmonic_singleton]; simp
    have hs2 : multipleHarmonic (n + 1) [.neg 1, .neg 1] =
        multipleHarmonic n [.neg 1, .neg 1] +
          ((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) * multipleHarmonic n [.neg 1] := by
      rw [multipleHarmonic_cons, Finset.sum_range_succ, ← multipleHarmonic_cons]; simp
    have hs3 : multipleHarmonic (n + 1) [.neg 1, .neg 1, .neg 1] =
        multipleHarmonic n [.neg 1, .neg 1, .neg 1] +
          ((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) * multipleHarmonic n [.neg 1, .neg 1] := by
      rw [multipleHarmonic_cons, Finset.sum_range_succ, ← multipleHarmonic_cons]; simp
    have hs21 : multipleHarmonic (n + 1) [.pos 2, .neg 1] =
        multipleHarmonic n [.pos 2, .neg 1] +
          (1 / ((n + 1 : ℝ) ^ 2)) * multipleHarmonic n [.neg 1] := by
      rw [multipleHarmonic_cons, Finset.sum_range_succ, ← multipleHarmonic_cons]; simp
    have hs12 : multipleHarmonic (n + 1) [.neg 1, .pos 2] =
        multipleHarmonic n [.neg 1, .pos 2] +
          ((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) * multipleHarmonic n [.pos 2] := by
      rw [multipleHarmonic_cons, Finset.sum_range_succ, ← multipleHarmonic_cons]; simp
    rw [hs1, hs2, hs3, hs21, hs12]
    have hsq : ((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) * ((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) =
        1 / ((n + 1 : ℝ) ^ 2) := by
      rw [div_mul_div_comm, ← pow_add, ← two_mul, (even_two_mul (n + 1)).neg_pow, one_pow, sq]
    have hrel := multipleHarmonic_neg_one_mul_neg_one n
    linear_combination ih + ((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) * hrel +
      multipleHarmonic n [.neg 1] * hsq

private lemma eulerSum_neg_one_mul_neg_one_neg_one :
    eulerSum [.neg 1] * eulerSum [.neg 1, .neg 1] =
      3 * eulerSum [.neg 1, .neg 1, .neg 1] +
        eulerSum [.pos 2, .neg 1] + eulerSum [.neg 1, .pos 2] := by
  have h1 := tendsto_multipleHarmonic_of_admissible (s := [.neg 1]) (by simp)
  have h2 := tendsto_multipleHarmonic_of_admissible (s := [.neg 1, .neg 1]) (by simp)
  have h3 := tendsto_multipleHarmonic_of_admissible (s := [.neg 1, .neg 1, .neg 1]) (by simp)
  have h21 := tendsto_multipleHarmonic_of_admissible (s := [.pos 2, .neg 1]) (by simp)
  have h12 := tendsto_multipleHarmonic_of_admissible (s := [.neg 1, .pos 2]) (by simp)
  have hlhs := h1.mul h2
  have hrhs := ((tendsto_const_nhds (x := (3 : ℝ)).mul h3).add h21).add h12
  simp_rw [multipleHarmonic_neg_one_mul_neg_one_neg_one] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

private lemma multipleHarmonic_neg_one_mul_pos_two (n : ℕ) :
    multipleHarmonic n [.neg 1] * multipleHarmonic n [.pos 2] =
      multipleHarmonic n [.neg 1, .pos 2] + multipleHarmonic n [.pos 2, .neg 1] +
        multipleHarmonic n [.neg 3] := by
  induction n with
  | zero => simp [multipleHarmonic_def]
  | succ n ih =>
    have hs1 : multipleHarmonic (n + 1) [.neg 1] =
        multipleHarmonic n [.neg 1] + (-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ) := by
      rw [multipleHarmonic_singleton, Finset.sum_range_succ, ← multipleHarmonic_singleton]; simp
    have hs2 : multipleHarmonic (n + 1) [.pos 2] =
        multipleHarmonic n [.pos 2] + 1 / ((n + 1 : ℝ) ^ 2) := by
      rw [multipleHarmonic_singleton, Finset.sum_range_succ, ← multipleHarmonic_singleton]; simp
    have hs12 : multipleHarmonic (n + 1) [.neg 1, .pos 2] =
        multipleHarmonic n [.neg 1, .pos 2] +
          ((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) * multipleHarmonic n [.pos 2] := by
      rw [multipleHarmonic_cons, Finset.sum_range_succ, ← multipleHarmonic_cons]; simp
    have hs21 : multipleHarmonic (n + 1) [.pos 2, .neg 1] =
        multipleHarmonic n [.pos 2, .neg 1] +
          (1 / ((n + 1 : ℝ) ^ 2)) * multipleHarmonic n [.neg 1] := by
      rw [multipleHarmonic_cons, Finset.sum_range_succ, ← multipleHarmonic_cons]; simp
    have hs3 : multipleHarmonic (n + 1) [.neg 3] =
        multipleHarmonic n [.neg 3] + (-1 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ 3) := by
      rw [multipleHarmonic_singleton, Finset.sum_range_succ, ← multipleHarmonic_singleton]; simp
    rw [hs1, hs2, hs12, hs21, hs3]
    have hcube : ((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) * (1 / ((n + 1 : ℝ) ^ 2)) =
        (-1 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ 3) := by
      rw [div_mul_div_comm, mul_one, ← pow_succ']
    linear_combination ih + hcube

private lemma eulerSum_neg_one_mul_pos_two :
    eulerSum [.neg 1] * multipleZeta [2] =
      eulerSum [.neg 1, .pos 2] + eulerSum [.pos 2, .neg 1] + eulerSum [.neg 3] := by
  have h1 := tendsto_multipleHarmonic_of_admissible (s := [.neg 1]) (by simp)
  have h2 := tendsto_multipleHarmonic_of_admissible (s := [.pos 2]) (by simp)
  have h12 := tendsto_multipleHarmonic_of_admissible (s := [.neg 1, .pos 2]) (by simp)
  have h21 := tendsto_multipleHarmonic_of_admissible (s := [.pos 2, .neg 1]) (by simp)
  have h3 := tendsto_multipleHarmonic_of_admissible (s := [.neg 3]) (by simp)
  have hlhs := h1.mul h2
  have hrhs := (h12.add h21).add h3
  simp_rw [multipleHarmonic_neg_one_mul_pos_two] at hlhs
  have heq := tendsto_nhds_unique hlhs hrhs
  have hz2 : eulerSum [.pos 2] = multipleZeta [2] := by
    simpa using eulerSum_map_pos_eq_multipleZeta (l := [2]) (by decide)
  rwa [hz2] at heq

private lemma eulerSum_neg_one_neg_one_neg_one_val :
    eulerSum [.neg 1, .neg 1, .neg 1] =
      -(1 / 6 : ℝ) * (Real.log 2) ^ 3 + (Real.pi ^ 2 / 12) * Real.log 2 -
        (1 / 4 : ℝ) * multipleZeta [3] := by
  have h1 := eulerSum_neg_one_mul_neg_one_neg_one
  have h2 := eulerSum_neg_one_mul_pos_two
  have hz2 : multipleZeta [2] = Real.pi ^ 2 / 6 := by
    rw [← polylog_two_one, polylog_def, multipleZeta_singleton]; simp
  have hneg3 : eulerSum [.neg 3] = -(3 / 4 : ℝ) * multipleZeta [3] := by
    have h := eulerSum_neg_of_two_le (s := 3) (by decide)
    rw [SignedIndex.ofNeg_def] at h
    norm_num at h
    rw [multipleZeta_singleton]
    simpa [mul_assoc] using h
  rw [eulerSum_neg_one, eulerSum_neg_one_neg_one_val] at h1
  rw [eulerSum_neg_one, hz2, hneg3] at h2
  linarith

private lemma multipleHarmonic_neg_one_mul_neg_one_pos_one (n : ℕ) :
    multipleHarmonic n [.neg 1] * multipleHarmonic n [.neg 1, .pos 1] =
      2 * multipleHarmonic n [.neg 1, .neg 1, .pos 1] +
        multipleHarmonic n [.neg 1, .pos 1, .neg 1] +
        multipleHarmonic n [.pos 2, .pos 1] + multipleHarmonic n [.neg 1, .neg 2] := by
  induction n with
  | zero => simp [multipleHarmonic_def]
  | succ n ih =>
    have hs1 : multipleHarmonic (n + 1) [.neg 1] =
        multipleHarmonic n [.neg 1] + (-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ) := by
      rw [multipleHarmonic_singleton, Finset.sum_range_succ, ← multipleHarmonic_singleton]; simp
    have hs11 : multipleHarmonic (n + 1) [.neg 1, .pos 1] =
        multipleHarmonic n [.neg 1, .pos 1] +
          ((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) * multipleHarmonic n [.pos 1] := by
      rw [multipleHarmonic_cons, Finset.sum_range_succ, ← multipleHarmonic_cons]; simp
    have hs111 : multipleHarmonic (n + 1) [.neg 1, .neg 1, .pos 1] =
        multipleHarmonic n [.neg 1, .neg 1, .pos 1] +
          ((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) * multipleHarmonic n [.neg 1, .pos 1] := by
      rw [multipleHarmonic_cons, Finset.sum_range_succ, ← multipleHarmonic_cons]; simp
    have hs1p1n : multipleHarmonic (n + 1) [.neg 1, .pos 1, .neg 1] =
        multipleHarmonic n [.neg 1, .pos 1, .neg 1] +
          ((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) * multipleHarmonic n [.pos 1, .neg 1] := by
      rw [multipleHarmonic_cons, Finset.sum_range_succ, ← multipleHarmonic_cons]; simp
    have hs21 : multipleHarmonic (n + 1) [.pos 2, .pos 1] =
        multipleHarmonic n [.pos 2, .pos 1] +
          (1 / ((n + 1 : ℝ) ^ 2)) * multipleHarmonic n [.pos 1] := by
      rw [multipleHarmonic_cons, Finset.sum_range_succ, ← multipleHarmonic_cons]; simp
    have hs1n2 : multipleHarmonic (n + 1) [.neg 1, .neg 2] =
        multipleHarmonic n [.neg 1, .neg 2] +
          ((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) * multipleHarmonic n [.neg 2] := by
      rw [multipleHarmonic_cons, Finset.sum_range_succ, ← multipleHarmonic_cons]; simp
    have hsplit :
        multipleHarmonic n [.neg 1] * multipleHarmonic n [.pos 1] =
          multipleHarmonic n [.neg 1, .pos 1] + multipleHarmonic n [.pos 1, .neg 1] +
            multipleHarmonic n [.neg 2] := by
      clear ih hs1 hs11 hs111 hs1p1n hs21 hs1n2
      induction n with
      | zero => simp [multipleHarmonic_def]
      | succ m ihm =>
        have ha : multipleHarmonic (m + 1) [.neg 1] =
            multipleHarmonic m [.neg 1] + (-1 : ℝ) ^ (m + 1) / (m + 1 : ℝ) := by
          rw [multipleHarmonic_singleton, Finset.sum_range_succ, ← multipleHarmonic_singleton]; simp
        have hb : multipleHarmonic (m + 1) [.pos 1] =
            multipleHarmonic m [.pos 1] + 1 / (m + 1 : ℝ) := by
          rw [multipleHarmonic_singleton, Finset.sum_range_succ, ← multipleHarmonic_singleton]; simp
        have hab : multipleHarmonic (m + 1) [.neg 1, .pos 1] =
            multipleHarmonic m [.neg 1, .pos 1] +
              ((-1 : ℝ) ^ (m + 1) / (m + 1 : ℝ)) * multipleHarmonic m [.pos 1] := by
          rw [multipleHarmonic_cons, Finset.sum_range_succ, ← multipleHarmonic_cons]; simp
        have hba : multipleHarmonic (m + 1) [.pos 1, .neg 1] =
            multipleHarmonic m [.pos 1, .neg 1] +
              (1 / (m + 1 : ℝ)) * multipleHarmonic m [.neg 1] := by
          rw [multipleHarmonic_cons, Finset.sum_range_succ, ← multipleHarmonic_cons]; simp
        have hc : multipleHarmonic (m + 1) [.neg 2] =
            multipleHarmonic m [.neg 2] + (-1 : ℝ) ^ (m + 1) / ((m + 1 : ℝ) ^ 2) := by
          rw [multipleHarmonic_singleton, Finset.sum_range_succ, ← multipleHarmonic_singleton]; simp
        rw [ha, hb, hab, hba, hc]
        have hdiag : ((-1 : ℝ) ^ (m + 1) / (m + 1 : ℝ)) * (1 / (m + 1 : ℝ)) =
            (-1 : ℝ) ^ (m + 1) / ((m + 1 : ℝ) ^ 2) := by
          rw [div_mul_div_comm, mul_one, sq]
        linear_combination ihm + hdiag
    have hsq : ((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) * ((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) =
        1 / ((n + 1 : ℝ) ^ 2) := by
      rw [div_mul_div_comm, ← pow_add, ← two_mul, (even_two_mul (n + 1)).neg_pow, one_pow, sq]
    rw [hs1, hs11, hs111, hs1p1n, hs21, hs1n2]
    linear_combination ih + ((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ)) * hsplit +
      multipleHarmonic n [.pos 1] * hsq

private lemma eulerSum_neg_one_mul_neg_one_pos_one :
    eulerSum [.neg 1] * eulerSum [.neg 1, .pos 1] =
      2 * eulerSum [.neg 1, .neg 1, .pos 1] + eulerSum [.neg 1, .pos 1, .neg 1] +
        multipleZeta [3] + eulerSum [.neg 1, .neg 2] := by
  have h1 := tendsto_multipleHarmonic_of_admissible (s := [.neg 1]) (by simp)
  have h11 := tendsto_multipleHarmonic_of_admissible (s := [.neg 1, .pos 1]) (by simp)
  have h111 := tendsto_multipleHarmonic_of_admissible (s := [.neg 1, .neg 1, .pos 1]) (by simp)
  have h1p1n := tendsto_multipleHarmonic_of_admissible (s := [.neg 1, .pos 1, .neg 1]) (by simp)
  have h21 := tendsto_multipleHarmonic_of_admissible (s := [.pos 2, .pos 1]) (by simp)
  have h1n2 := tendsto_multipleHarmonic_of_admissible (s := [.neg 1, .neg 2]) (by simp)
  have hlhs := h1.mul h11
  have hrhs := (((tendsto_const_nhds (x := (2 : ℝ)).mul h111).add h1p1n).add h21).add h1n2
  simp_rw [multipleHarmonic_neg_one_mul_neg_one_pos_one] at hlhs
  have heq := tendsto_nhds_unique hlhs hrhs
  have hz21 : eulerSum [.pos 2, .pos 1] = multipleZeta [3] := by
    have h := eulerSum_map_pos_eq_multipleZeta (l := [2, 1]) (by decide)
    simpa [multipleZeta_two_one_eq_three] using h
  rwa [hz21] at heq

end RealStuffle

/-! ### Section 3: Analytic Polylogarithm and Euler-Sum Evaluations -/

section AnalyticEvaluations

private lemma eulerSum_neg_one_pos_one_val :
    eulerSum [.neg 1, .pos 1] = (Real.log 2) ^ 2 / 2 := by
  have h := eulerSum_neg_one_cons_replicate_one 1
  rw [List.replicate_one] at h
  norm_num at h
  exact h

private lemma eulerSum_neg_one_pos_one_pos_one_val :
    eulerSum [.neg 1, .pos 1, .pos 1] = -(Real.log 2) ^ 3 / 6 := by
  have h := eulerSum_neg_one_cons_replicate_one 2
  simp only [List.replicate_succ, List.replicate_zero] at h
  norm_num at h
  linarith

/-- **Proposition 3.9** (`prop:tripSMTV`, `main.tex` lines 678--719, $T$-value):
$T_{\shuffle}^{\mathcal{S}}(1, 1, 1) = \frac{3}{16}\zeta(3)$. -/
theorem symmetricMultipleT_shuffle_one_one_one :
    symmetricMultipleT .shuffle [1, 1, 1] = (3 / 16 : ℝ) * multipleZeta [3] := by
  rw [symmetricMultipleT_def]
  have hodd : ¬ Even ([1, 1, 1] : List ℕ+).length := by decide
  rw [ite_eq_right hodd]
  have hlen : ([1, 1, 1] : List ℕ+).length + 1 = 4 := rfl
  simp_rw [hlen, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [List.take, List.drop, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons,
    PNat.val_ofNat, pow_zero, regMultipleS_nil, regMultipleT_nil]
  have ht1 : regMultipleT .shuffle [1] = Real.log 2 / 2 := by
    simpa using regMultipleT_shuffle_replicate_one 1
  have ht2 : regMultipleT .shuffle [1, 1] = (Real.log 2 / 2) ^ 2 / 2 := by
    simpa using regMultipleT_shuffle_replicate_one 2
  have ht3 : regMultipleT .shuffle [1, 1, 1] = (Real.log 2 / 2) ^ 3 / 6 := by
    have h := regMultipleT_shuffle_replicate_one 3
    norm_num at h
    exact h
  have h111 : eulerSum [.neg 1, .neg 1, .pos 1] =
      -(1 / 6 : ℝ) * (Real.log 2) ^ 3 + (Real.pi ^ 2 / 12) * Real.log 2 -
        (7 / 8 : ℝ) * multipleZeta [3] := by
    have h := eulerSum_neg_one_mul_neg_one_pos_one
    rw [eulerSum_neg_one, eulerSum_neg_one_pos_one_val, eulerSum_neg_one_pos_one_neg_one_val,
      eulerSum_neg_one_neg_two_val] at h
    linarith
  rw [ht1, ht2, ht3, regMultipleS_shuffle_one, regMultipleS_shuffle_one_one,
    regMultipleS_shuffle_one_one_one, eulerSum_neg_one_pos_one_val, eulerSum_neg_one_neg_one_val,
    eulerSum_neg_one_pos_one_pos_one_val, eulerSum_neg_one_pos_one_neg_one_val, h111]
  ring

/-- **Proposition 3.9** (`prop:tripSMTV`, `main.tex` lines 678--719, $S$-value):
$S_{\shuffle}^{\mathcal{S}}(1, 1, 1) = -\frac{3}{16}\zeta(3)$. -/
theorem symmetricMultipleS_shuffle_one_one_one :
    symmetricMultipleS .shuffle [1, 1, 1] = -(3 / 16 : ℝ) * multipleZeta [3] := by
  rw [symmetricMultipleS_shuffle_one_one_one_eq_neg, symmetricMultipleT_shuffle_one_one_one]
  ring

end AnalyticEvaluations

end Papers.arxiv_2403_18075
