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

public import Papers.arxiv_2403_18075.FMTVSumFormula
public import Papers.arxiv_2403_18075.GeneratingSeries
public import Papers.arxiv_2403_18075.LinearShuffle
public import Papers.arxiv_2403_18075.ReversalAndAlternating
public import Papers.arxiv_2403_18075.SymmetricValues

/-!
# Weight-3 Depth-3 Finite Euler Sums and Finite Multiple $T$-Values

This module formalizes **Proposition 3.7** and **Corollary 3.8** from Section 3 of Jianqiang Zhao,
*Finite and Symmetric Euler Sums and Finite and Symmetric (Alternating) Multiple $T$-Values*
(`arXiv:2403.18075v1`, *Axioms* 2024, 13(4), 210):

1. **Proposition 3.7 (`prop:wt3FES`, `main.tex` lines 625--636)**:
   Explicit evaluations of all eight weight-$3$ depth-$3$ finite Euler sums
   $\zeta_{\mathcal{A}}(1,1,1)$, $\zeta_{\mathcal{A}}(\bar{1},\bar{1},\bar{1})$,
   $\zeta_{\mathcal{A}}(1,1,\bar{1})$, $\zeta_{\mathcal{A}}(\bar{1},1,1)$,
   $\zeta_{\mathcal{A}}(\bar{1},1,\bar{1})$, $\zeta_{\mathcal{A}}(1,\bar{1},1)$,
   $\zeta_{\mathcal{A}}(\bar{1},\bar{1},1)$, and $\zeta_{\mathcal{A}}(1,\bar{1},\bar{1})$ in
   terms of $\mathtt{q}_2^3$ and $\beta_3$.
2. **Corollary 3.8 (`cor:tripFMTV`, `main.tex` lines 657--662)**:
   $T_{\mathcal{A}}(1, 1, 1) = -S_{\mathcal{A}}(1, 1, 1) = \frac{3}{16}\beta_3$.

## Main declarations

- `finiteEulerSum_one_one_one`, `finiteEulerSum_neg_one_neg_one_neg_one`,
  `finiteEulerSum_one_one_neg_one`, `finiteEulerSum_neg_one_one_one`,
  `finiteEulerSum_neg_one_one_neg_one`, `finiteEulerSum_one_neg_one_one`,
  `finiteEulerSum_neg_one_neg_one_one`, `finiteEulerSum_one_neg_one_neg_one`
- `finiteMultipleT_one_one_one`, `finiteMultipleS_one_one_one`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.18075v1`, Section 3):
- `lines 625--636`: Proposition 3.7 (`prop:wt3FES`)
- `lines 657--662`: Corollary 3.8 (`cor:tripFMTV`)

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open Filter Finset MeasureTheory Set MultipleZeta
open scoped Topology

/-! ### Section 1: Weight-3 Depth-3 Finite Euler Sums and FMTVs (Proposition 3.7 & Corollary 3.8) -/

section WeightThreeDepthThree

private lemma sum_pi_bool_one {M : Type*} [AddCommMonoid M] (f : (Fin 1 → Bool) → M) :
    (∑ σ : Fin 1 → Bool, f σ) = f (fun _ ↦ false) + f (fun _ ↦ true) := by
  have heq : (∑ σ : Fin 1 → Bool, f σ) =
      ∑ b : Bool, f (fun _ ↦ b) := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun σ ↦ ?_
    congr 1; funext j; rw [Fin.eq_zero j]; rfl
  rw [heq, Fintype.sum_bool]
  abel

private lemma sum_pi_bool_two {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Bool) → M) :
    (∑ σ : Fin 2 → Bool, f σ) =
      f ![false, false] + f ![false, true] + (f ![true, false] + f ![true, true]) := by
  have heq : (∑ σ : Fin 2 → Bool, f σ) =
      ∑ p : Bool × Bool, f ![p.1, p.2] := by
    refine Fintype.sum_equiv
      ⟨fun σ ↦ (σ 0, σ 1), fun p ↦ ![p.1, p.2],
       fun σ ↦ by funext j; fin_cases j <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩ _ _ fun σ ↦ ?_
    congr 1; funext j; fin_cases j <;> rfl
  rw [heq, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  dsimp only
  abel

private lemma sum_pi_bool_three {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Bool) → M) :
    (∑ σ : Fin 3 → Bool, f σ) =
      (f ![false, false, false] + f ![false, false, true] +
        (f ![false, true, false] + f ![false, true, true])) +
      (f ![true, false, false] + f ![true, false, true] +
        (f ![true, true, false] + f ![true, true, true])) := by
  have heq : (∑ σ : Fin 3 → Bool, f σ) =
      ∑ p : Bool × (Bool × Bool), f ![p.1, p.2.1, p.2.2] := by
    refine Fintype.sum_equiv
      ⟨fun σ ↦ (σ 0, (σ 1, σ 2)), fun p ↦ ![p.1, p.2.1, p.2.2],
       fun σ ↦ by funext j; fin_cases j <;> rfl, fun ⟨_, _, _⟩ ↦ rfl⟩ _ _ fun σ ↦ ?_
    congr 1; funext j; fin_cases j <;> rfl
  rw [heq, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  abel

private lemma finiteEulerSumLin_add (x y : WordAlg3) :
    finiteEulerSumLin (x + y) = finiteEulerSumLin x + finiteEulerSumLin y := by
  rw [finiteEulerSumLin_def, finiteEulerSumLin_def, finiteEulerSumLin_def, map_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)

private lemma fes_pos_one_pos_one : finiteEulerSum [.pos 1, .pos 1] = 0 := by
  have hst := finiteEulerSum_mul_eq_sum_signedStuffle [.pos 1] [.pos 1]
  have hst_list : signedStuffle [.pos 1] [.pos 1] =
      [[.pos 1, .pos 1], [.pos 1, .pos 1], [.pos 2]] := by
    simp only [signedStuffle_def]; decide
  rw [hst_list] at hst
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    finiteEulerSum_singleton_pos, zero_mul] at hst
  rw [← two_smul ℚ] at hst
  exact smul_right_injective (M := KanekoZagierRing) (by norm_num : (2 : ℚ) ≠ 0)
    (hst.symm.trans (smul_zero _).symm)

private lemma fes_neg_one_neg_one :
    finiteEulerSum [.neg 1, .neg 1] = (2 : ℚ) • fermatQuotientTwo ^ 2 := by
  have hst := finiteEulerSum_mul_eq_sum_signedStuffle [.neg 1] [.neg 1]
  have hst_list : signedStuffle [.neg 1] [.neg 1] =
      [[.neg 1, .neg 1], [.neg 1, .neg 1], [.pos 2]] := by
    simp only [signedStuffle_def]; decide
  rw [hst_list] at hst
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    finiteEulerSum_singleton_neg_one, finiteEulerSum_singleton_pos] at hst
  rw [← two_smul ℚ, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq] at hst
  refine smul_right_injective (M := KanekoZagierRing) (by norm_num : (2 : ℚ) ≠ 0) ?_
  dsimp only; rw [← hst, smul_smul]; congr 1
  · norm_num
  · exact (sq fermatQuotientTwo).symm

private lemma tauRev_single_pos_one :
    tauRev (MonoidAlgebra.single (FreeMonoid.of .pos) 1) =
      MonoidAlgebra.single (FreeMonoid.of .pos) (-1) := by
  rw [tauRev_def]
  change (Finsupp.single (FreeMonoid.of Letter3.pos) (1 : ℚ)).sum _ = _
  rw [Finsupp.sum_single_index (by simp), one_smul, tauRevWord_def]
  have hsu : signedListOfWord (FreeMonoid.of Letter3.pos) = [.pos 1] := by
    rw [signedListOfWord_def]; decide
  rw [hsu]
  simp only [List.reverse_singleton, SignedIndex.weight_cons, SignedIndex.weight_nil,
    SignedIndex.pos_abs, PNat.val_ofNat]
  rfl

private lemma fes_pos_one_neg_one : finiteEulerSum [.pos 1, .neg 1] = -fermatQuotientTwo ^ 2 := by
  have hu : IsUnsignedWord (FreeMonoid.of .pos) :=
    ⟨Or.inr ⟨by simp, by simp⟩, by simp⟩
  have hv : IsAdmissibleTailWord (FreeMonoid.of .neg) := Or.inr ⟨by simp, by simp⟩
  have h1 := finiteEulerSum_shuffle_eq_tauRev hu hv
  have htau := tauRev_single_pos_one
  have hsh_prod : wordShuffle3 (FreeMonoid.of .pos) (FreeMonoid.of .neg) =
      [FreeMonoid.of .pos * FreeMonoid.of .neg, FreeMonoid.of .neg * FreeMonoid.of .pos] := by
    simp [wordShuffle3_def, listShuffle3_def]
  have halg : algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos) 1)
      (MonoidAlgebra.single (FreeMonoid.of .neg) 1) =
      MonoidAlgebra.single (FreeMonoid.of .pos * FreeMonoid.of .neg) 1 +
        MonoidAlgebra.single (FreeMonoid.of .neg * FreeMonoid.of .pos) 1 := by
    rw [algShuffle3_def]
    change (Finsupp.single (FreeMonoid.of Letter3.pos) (1 : ℚ)).sum _ = _
    rw [Finsupp.sum_single_index (by simp)]
    change (Finsupp.single (FreeMonoid.of Letter3.neg) (1 : ℚ)).sum _ = _
    rw [Finsupp.sum_single_index (by simp), hsh_prod]
    simp
  have hf_single : ∀ (w : Word3) (c : ℚ),
      finiteEulerSumLin (MonoidAlgebra.single w c) = c • finiteEulerSumWord w := by
    intro w c
    rw [finiteEulerSumLin_def]
    change (Finsupp.single w c).sum (fun u r ↦ r • finiteEulerSumWord u) = _
    exact Finsupp.sum_single_index (zero_smul ℚ _)
  rw [halg, htau, MonoidAlgebra.single_mul_single, neg_one_mul, finiteEulerSumLin_add,
    hf_single, hf_single, hf_single] at h1
  have hw1 : finiteEulerSumWord (FreeMonoid.of .pos * FreeMonoid.of .neg) =
      finiteEulerSum [.pos 1, .neg 1] := by
    rw [finiteEulerSumWord_def, wordToSeries_def, signedListOfWord_def]
    congr 1
  have hw2 : finiteEulerSumWord (FreeMonoid.of .neg * FreeMonoid.of .pos) =
      finiteEulerSum [.neg 1, .neg 1] := by
    rw [finiteEulerSumWord_def, wordToSeries_def, signedListOfWord_def]
    congr 1
  rw [hw1, hw2, one_smul, neg_one_smul, fes_neg_one_neg_one, one_smul] at h1
  have h2 : (2 : ℚ) • finiteEulerSum [.pos 1, .neg 1] =
      (2 : ℚ) • (-fermatQuotientTwo ^ 2) := by
    calc (2 : ℚ) • finiteEulerSum [.pos 1, .neg 1]
        = finiteEulerSum [.pos 1, .neg 1] - (-finiteEulerSum [.pos 1, .neg 1]) := by module
      _ = finiteEulerSum [.pos 1, .neg 1] -
            (finiteEulerSum [.pos 1, .neg 1] + (2 : ℚ) • fermatQuotientTwo ^ 2) := by rw [← h1]
      _ = (2 : ℚ) • (-fermatQuotientTwo ^ 2) := by module
  exact smul_right_injective (M := KanekoZagierRing) (by norm_num : (2 : ℚ) ≠ 0) h2

private lemma fes_neg_one_pos_one : finiteEulerSum [.neg 1, .pos 1] = fermatQuotientTwo ^ 2 := by
  have hrev := finiteEulerSum_reverse [.pos 1, .neg 1]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    SignedIndex.weight_cons, SignedIndex.weight_nil, SignedIndex.pos_abs, SignedIndex.neg_abs,
    PNat.val_ofNat, signedNegCount_pos_cons, signedNegCount_neg_cons, signedNegCount_nil,
    fes_pos_one_neg_one] at hrev
  norm_num at hrev
  exact hrev

private lemma fes_pos_one_pos_two :
    finiteEulerSum [.pos 1, .pos 2] = (-3 : ℚ) • bernoulliKanekoZagier 3 := by
  have hrev := finiteEulerSum_reverse [.pos 1, .pos 2]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    SignedIndex.weight_cons, SignedIndex.weight_nil, SignedIndex.pos_abs, PNat.val_ofNat,
    signedNegCount_pos_cons, signedNegCount_nil] at hrev
  norm_num at hrev
  have hmap : finiteEulerSum [.pos 2, .pos 1] =
      finiteEulerSum ([2, 1].map SignedIndex.pos) := rfl
  rw [hmap, finiteEulerSum_map_pos_eq_finiteMultipleZetaList] at hrev
  simp only [List.map_cons, List.map_nil, PNat.val_ofNat, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, finiteMultipleZetaList_pair] at hrev
  have h12 : (finiteMultipleZeta ![1, 2] : KanekoZagierRing) =
      (3 : KanekoZagierRing) * bernoulliKanekoZagier 3 := by
    simpa using finiteMultipleZeta_one_sub_one (n := 3) (by decide)
  rw [h12] at hrev
  have hrev' := congrArg (-·) hrev
  simp only [neg_neg] at hrev'
  rw [← hrev']
  have h3 : (3 : KanekoZagierRing) * bernoulliKanekoZagier 3 =
      (3 : ℚ) • bernoulliKanekoZagier 3 := by
    rw [Algebra.smul_def, map_ofNat]
  rw [h3, ← neg_smul]

private lemma fes_neg_one_neg_two :
    finiteEulerSum [.neg 1, .neg 2] = (9 / 4 : ℚ) • bernoulliKanekoZagier 3 := by
  have h1 := finiteMultipleT_pair_of_odd_add (a := 1) (b := 2) (by decide)
  have h2 := finiteMultipleS_pair_of_odd_add (a := 1) (b := 2) (by decide)
  have ht := finiteMultipleT_eq_sum_signs [1, 2]
  have hs := finiteMultipleS_eq_sum_signs [1, 2]
  simp only [List.map_cons, List.map_nil, PNat.val_ofNat] at ht hs h1 h2
  rw [ht] at h1
  change (1 / 2 ^ 2 : ℚ) •
    (∑ σ : Fin 2 → Bool, tSignWeight σ • finiteEulerSum (signedListOfSigns [1, 2] σ)) = _ at h1
  rw [hs] at h2
  change (1 / 2 ^ 2 : ℚ) •
    (∑ σ : Fin 2 → Bool, sSignWeight σ • finiteEulerSum (signedListOfSigns [1, 2] σ)) = _ at h2
  rw [sum_pi_bool_two] at h1 h2
  have hsb : ∀ b0 b1 : Bool,
      signedListOfSigns [1, 2] (![b0, b1] : Fin 2 → Bool) =
        [if b0 then .neg 1 else .pos 1, if b1 then .neg 2 else .pos 2] :=
    fun _ _ ↦ rfl
  simp only [tSignWeight_def, sSignWeight_def, hsb,
    Fin.prod_univ_two, Fin.val_zero, Fin.val_one,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Bool.false_eq_true, ↓reduceIte, fes_pos_one_pos_two] at h1 h2
  have hsum := congrArg₂ (· + ·) h1 h2
  norm_num [Nat.choose, smul_add] at hsum
  have h4 : (-(1 / 2 : ℚ)) • finiteEulerSum [.neg 1, .neg 2] =
      -(9 / 8 : ℚ) • bernoulliKanekoZagier 3 := by
    have hsum' : (-(1 / 2 : ℚ)) • finiteEulerSum [.neg 1, .neg 2] -
        (3 / 2 : ℚ) • bernoulliKanekoZagier 3 =
        -((21 / 16 : ℚ) • bernoulliKanekoZagier 3) +
          -((21 / 16 : ℚ) • bernoulliKanekoZagier 3) := by
      rw [← hsum]; module
    calc (-(1 / 2 : ℚ)) • finiteEulerSum [.neg 1, .neg 2]
        = ((-(1 / 2 : ℚ)) • finiteEulerSum [.neg 1, .neg 2] -
            (3 / 2 : ℚ) • bernoulliKanekoZagier 3) +
            (3 / 2 : ℚ) • bernoulliKanekoZagier 3 := by module
      _ = (-((21 / 16 : ℚ) • bernoulliKanekoZagier 3) +
            -((21 / 16 : ℚ) • bernoulliKanekoZagier 3)) +
            (3 / 2 : ℚ) • bernoulliKanekoZagier 3 := by rw [hsum']
      _ = -(9 / 8 : ℚ) • bernoulliKanekoZagier 3 := by module
  have hmul := congrArg ((-2 : ℚ) • ·) h4
  rw [smul_smul, smul_smul] at hmul
  norm_num at hmul
  exact hmul

/-- **Proposition 3.7** (`prop:wt3FES`, `main.tex` line 628):
$\zeta_{\mathcal{A}}(1, 1, 1) = 0$. -/
theorem finiteEulerSum_one_one_one :
    finiteEulerSum [.pos 1, .pos 1, .pos 1] = 0 := by
  have hst := finiteEulerSum_mul_eq_sum_signedStuffle [.pos 1] [.pos 1, .pos 1]
  have hst_list : signedStuffle [.pos 1] [.pos 1, .pos 1] =
      [[.pos 1, .pos 1, .pos 1], [.pos 1, .pos 1, .pos 1], [.pos 1, .pos 1, .pos 1],
       [.pos 1, .pos 2], [.pos 2, .pos 1]] := by
    simp only [signedStuffle_def]; decide
  rw [hst_list] at hst
  have hrev21 : finiteEulerSum [.pos 2, .pos 1] = -finiteEulerSum [.pos 1, .pos 2] := by
    have hr := finiteEulerSum_reverse [.pos 1, .pos 2]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      SignedIndex.weight_cons, SignedIndex.weight_nil, SignedIndex.pos_abs, PNat.val_ofNat,
      signedNegCount_pos_cons, signedNegCount_nil] at hr
    norm_num at hr
    exact hr
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    finiteEulerSum_singleton_pos, zero_mul, hrev21] at hst
  have h3 : (3 : ℚ) • finiteEulerSum [.pos 1, .pos 1, .pos 1] = 0 := by
    calc (3 : ℚ) • finiteEulerSum [.pos 1, .pos 1, .pos 1]
        = finiteEulerSum [.pos 1, .pos 1, .pos 1] +
            (finiteEulerSum [.pos 1, .pos 1, .pos 1] +
              (finiteEulerSum [.pos 1, .pos 1, .pos 1] +
                (finiteEulerSum [.pos 1, .pos 2] + -finiteEulerSum [.pos 1, .pos 2]))) := by
            module
      _ = 0 := hst.symm
  exact smul_right_injective (M := KanekoZagierRing) (by norm_num : (3 : ℚ) ≠ 0)
    (h3.trans (smul_zero _).symm)

/-- **Proposition 3.7** (`prop:wt3FES`, `main.tex` line 629):
$\zeta_{\mathcal{A}}(\bar{1}, \bar{1}, \bar{1}) =
-\frac{4}{3}\mathtt{q}_2^3 - \frac{1}{2}\beta_3$. -/
theorem finiteEulerSum_neg_one_neg_one_neg_one :
    finiteEulerSum [.neg 1, .neg 1, .neg 1] =
      -(4 / 3 : ℚ) • fermatQuotientTwo ^ 3 - (1 / 2 : ℚ) • bernoulliKanekoZagier 3 := by
  have hst := finiteEulerSum_mul_eq_sum_signedStuffle [.neg 1] [.neg 1, .neg 1]
  have hst_list : signedStuffle [.neg 1] [.neg 1, .neg 1] =
      [[.neg 1, .neg 1, .neg 1], [.neg 1, .neg 1, .neg 1], [.neg 1, .neg 1, .neg 1],
       [.neg 1, .pos 2], [.pos 2, .neg 1]] := by
    simp only [signedStuffle_def]; decide
  rw [hst_list] at hst
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    finiteEulerSum_singleton_neg_one, fes_neg_one_neg_one] at hst
  have hst2 := finiteEulerSum_mul_eq_sum_signedStuffle [.neg 1] [.pos 2]
  have hst2_list : signedStuffle [.neg 1] [.pos 2] =
      [[.neg 1, .pos 2], [.pos 2, .neg 1], [.neg 3]] := by
    simp only [signedStuffle_def]; decide
  rw [hst2_list] at hst2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    finiteEulerSum_singleton_neg_one, finiteEulerSum_singleton_pos, mul_zero] at hst2
  have hb3 := finiteEulerSum_singleton_neg_of_two_le (s := 3) (by decide)
  norm_num [PNat.val_ofNat] at hb3
  rw [hb3] at hst2
  have h3 : (3 : ℚ) • finiteEulerSum [.neg 1, .neg 1, .neg 1] =
      (-4 : ℚ) • fermatQuotientTwo ^ 3 - (3 / 2 : ℚ) • bernoulliKanekoZagier 3 := by
    have hq3 : fermatQuotientTwo * fermatQuotientTwo ^ 2 = fermatQuotientTwo ^ 3 := by ring
    calc (3 : ℚ) • finiteEulerSum [.neg 1, .neg 1, .neg 1]
        = (finiteEulerSum [.neg 1, .neg 1, .neg 1] +
            (finiteEulerSum [.neg 1, .neg 1, .neg 1] +
              (finiteEulerSum [.neg 1, .neg 1, .neg 1] +
                (finiteEulerSum [.neg 1, .pos 2] + finiteEulerSum [.pos 2, .neg 1])))) -
          (finiteEulerSum [.neg 1, .pos 2] +
            (finiteEulerSum [.pos 2, .neg 1] + -((3 / 2 : ℚ) • bernoulliKanekoZagier 3))) -
          (3 / 2 : ℚ) • bernoulliKanekoZagier 3 := by module
      _ = (-2 : ℚ) • fermatQuotientTwo * ((2 : ℚ) • fermatQuotientTwo ^ 2) - 0 -
          (3 / 2 : ℚ) • bernoulliKanekoZagier 3 := by rw [← hst, ← hst2]
      _ = (-4 : ℚ) • fermatQuotientTwo ^ 3 - (3 / 2 : ℚ) • bernoulliKanekoZagier 3 := by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, hq3]; norm_num
  have hmul := congrArg ((1 / 3 : ℚ) • ·) h3
  rw [smul_smul] at hmul
  norm_num [smul_sub, smul_smul] at hmul
  rw [hmul]; module

/-- **Proposition 3.7** (`prop:wt3FES`, `main.tex` line 632):
$\zeta_{\mathcal{A}}(\bar{1}, 1, \bar{1}) = 0$. -/
theorem finiteEulerSum_neg_one_one_neg_one :
    finiteEulerSum [.neg 1, .pos 1, .neg 1] = 0 := by
  have hrev := finiteEulerSum_reverse [.neg 1, .pos 1, .neg 1]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    SignedIndex.weight_cons, SignedIndex.weight_nil, SignedIndex.pos_abs, SignedIndex.neg_abs,
    PNat.val_ofNat, signedNegCount_pos_cons, signedNegCount_neg_cons, signedNegCount_nil] at hrev
  norm_num at hrev
  have h2 : (2 : ℚ) • finiteEulerSum [.neg 1, .pos 1, .neg 1] = 0 := by
    rw [two_smul ℚ, add_eq_zero_iff_eq_neg]; exact hrev
  exact smul_right_injective (M := KanekoZagierRing) (by norm_num : (2 : ℚ) ≠ 0)
    (h2.trans (smul_zero _).symm)

/-- **Proposition 3.7** (`prop:wt3FES`, `main.tex` line 633):
$\zeta_{\mathcal{A}}(1, \bar{1}, 1) = \frac{2}{3}\mathtt{q}_2^3 + \frac{1}{4}\beta_3$. -/
theorem finiteEulerSum_one_neg_one_one :
    finiteEulerSum [.pos 1, .neg 1, .pos 1] =
      (2 / 3 : ℚ) • fermatQuotientTwo ^ 3 + (1 / 4 : ℚ) • bernoulliKanekoZagier 3 := by
  have hu : IsUnsignedWord (FreeMonoid.of .pos) := ⟨Or.inr ⟨by simp, by simp⟩, by simp⟩
  have hv : IsAdmissibleTailWord (FreeMonoid.of .neg * FreeMonoid.of .neg) :=
    Or.inr ⟨by simp, by simp⟩
  have h1 := finiteEulerSum_shuffle_eq_tauRev hu hv
  have htau := tauRev_single_pos_one
  have hsh_prod : wordShuffle3 (FreeMonoid.of .pos) (FreeMonoid.of .neg * FreeMonoid.of .neg) =
      [FreeMonoid.of .pos * (FreeMonoid.of .neg * FreeMonoid.of .neg),
       FreeMonoid.of .neg * (FreeMonoid.of .pos * FreeMonoid.of .neg),
       FreeMonoid.of .neg * (FreeMonoid.of .neg * FreeMonoid.of .pos)] := by
    simp [wordShuffle3_def, listShuffle3_def]
  have halg : algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos) 1)
      (MonoidAlgebra.single (FreeMonoid.of .neg * FreeMonoid.of .neg) 1) =
      MonoidAlgebra.single (FreeMonoid.of .pos * (FreeMonoid.of .neg * FreeMonoid.of .neg)) 1 +
        (MonoidAlgebra.single (FreeMonoid.of .neg * (FreeMonoid.of .pos * FreeMonoid.of .neg)) 1 +
          MonoidAlgebra.single (FreeMonoid.of .neg * (FreeMonoid.of .neg * FreeMonoid.of .pos))
            1) := by
    rw [algShuffle3_def]
    change (Finsupp.single (FreeMonoid.of Letter3.pos) (1 : ℚ)).sum _ = _
    rw [Finsupp.sum_single_index (by simp)]
    change (Finsupp.single (FreeMonoid.of Letter3.neg * FreeMonoid.of Letter3.neg)
      (1 : ℚ)).sum _ = _
    rw [Finsupp.sum_single_index (by simp), hsh_prod]
    simp
  have hf_single : ∀ (w : Word3) (c : ℚ),
      finiteEulerSumLin (MonoidAlgebra.single w c) = c • finiteEulerSumWord w := by
    intro w c
    rw [finiteEulerSumLin_def]
    change (Finsupp.single w c).sum (fun u r ↦ r • finiteEulerSumWord u) = _
    exact Finsupp.sum_single_index (zero_smul ℚ _)
  rw [halg, htau, MonoidAlgebra.single_mul_single, neg_one_mul, finiteEulerSumLin_add,
    finiteEulerSumLin_add, hf_single, hf_single, hf_single, hf_single] at h1
  have hw1 : finiteEulerSumWord (FreeMonoid.of .pos * (FreeMonoid.of .neg * FreeMonoid.of .neg)) =
      finiteEulerSum [.pos 1, .neg 1, .pos 1] := by
    rw [finiteEulerSumWord_def, wordToSeries_def, signedListOfWord_def]
    congr 1
  have hw2 : finiteEulerSumWord (FreeMonoid.of .neg * (FreeMonoid.of .pos * FreeMonoid.of .neg)) =
      finiteEulerSum [.neg 1, .neg 1, .neg 1] := by
    rw [finiteEulerSumWord_def, wordToSeries_def, signedListOfWord_def]
    congr 1
  have hw3 : finiteEulerSumWord (FreeMonoid.of .neg * (FreeMonoid.of .neg * FreeMonoid.of .pos)) =
      finiteEulerSum [.neg 1, .pos 1, .neg 1] := by
    rw [finiteEulerSumWord_def, wordToSeries_def, signedListOfWord_def]
    congr 1
  rw [hw1, hw2, hw3, one_smul, neg_one_smul, finiteEulerSum_neg_one_neg_one_neg_one,
    finiteEulerSum_neg_one_one_neg_one, one_smul, smul_zero] at h1
  have h2 : (2 : ℚ) • finiteEulerSum [.pos 1, .neg 1, .pos 1] =
      (4 / 3 : ℚ) • fermatQuotientTwo ^ 3 + (1 / 2 : ℚ) • bernoulliKanekoZagier 3 := by
    calc (2 : ℚ) • finiteEulerSum [.pos 1, .neg 1, .pos 1]
        = finiteEulerSum [.pos 1, .neg 1, .pos 1] -
            (-finiteEulerSum [.pos 1, .neg 1, .pos 1]) := by
            module
      _ = finiteEulerSum [.pos 1, .neg 1, .pos 1] -
            (finiteEulerSum [.pos 1, .neg 1, .pos 1] +
              ((-(4 / 3 : ℚ) • fermatQuotientTwo ^ 3 -
                (1 / 2 : ℚ) • bernoulliKanekoZagier 3) + 0)) := by
            rw [← h1]
      _ = (4 / 3 : ℚ) • fermatQuotientTwo ^ 3 + (1 / 2 : ℚ) • bernoulliKanekoZagier 3 := by
            module
  have hmul := congrArg ((1 / 2 : ℚ) • ·) h2
  rw [smul_smul] at hmul
  norm_num [smul_add, smul_smul] at hmul
  exact hmul

/-- **Proposition 3.7** (`prop:wt3FES`, `main.tex` line 634):
$\zeta_{\mathcal{A}}(\bar{1}, \bar{1}, 1) = -\mathtt{q}_2^3 - \frac{21}{8}\beta_3$. -/
theorem finiteEulerSum_neg_one_neg_one_one :
    finiteEulerSum [.neg 1, .neg 1, .pos 1] =
      -fermatQuotientTwo ^ 3 - (21 / 8 : ℚ) • bernoulliKanekoZagier 3 := by
  have hst := finiteEulerSum_mul_eq_sum_signedStuffle [.neg 1] [.neg 1, .pos 1]
  have hst_list : signedStuffle [.neg 1] [.neg 1, .pos 1] =
      [[.neg 1, .neg 1, .pos 1], [.neg 1, .neg 1, .pos 1], [.neg 1, .pos 1, .neg 1],
       [.neg 1, .neg 2], [.pos 2, .pos 1]] := by
    simp only [signedStuffle_def]; decide
  rw [hst_list] at hst
  have hrev21 : finiteEulerSum [.pos 2, .pos 1] = (3 : ℚ) • bernoulliKanekoZagier 3 := by
    have hr := finiteEulerSum_reverse [.pos 1, .pos 2]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      SignedIndex.weight_cons, SignedIndex.weight_nil, SignedIndex.pos_abs, PNat.val_ofNat,
      signedNegCount_pos_cons, signedNegCount_nil, fes_pos_one_pos_two] at hr
    norm_num at hr
    exact hr
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    finiteEulerSum_singleton_neg_one, fes_neg_one_pos_one, finiteEulerSum_neg_one_one_neg_one,
    fes_neg_one_neg_two, hrev21, neg_smul] at hst
  have h2 : (2 : ℚ) • finiteEulerSum [.neg 1, .neg 1, .pos 1] =
      (-2 : ℚ) • fermatQuotientTwo ^ 3 - (21 / 4 : ℚ) • bernoulliKanekoZagier 3 := by
    have hq3 : fermatQuotientTwo * fermatQuotientTwo ^ 2 = fermatQuotientTwo ^ 3 := by ring
    calc (2 : ℚ) • finiteEulerSum [.neg 1, .neg 1, .pos 1]
        = (finiteEulerSum [.neg 1, .neg 1, .pos 1] +
            (finiteEulerSum [.neg 1, .neg 1, .pos 1] +
              (0 + ((9 / 4 : ℚ) • bernoulliKanekoZagier 3 +
                (3 : ℚ) • bernoulliKanekoZagier 3)))) -
          (21 / 4 : ℚ) • bernoulliKanekoZagier 3 := by module
      _ = -((2 : ℚ) • fermatQuotientTwo) * fermatQuotientTwo ^ 2 -
          (21 / 4 : ℚ) • bernoulliKanekoZagier 3 := by rw [← hst]
      _ = (-2 : ℚ) • fermatQuotientTwo ^ 3 - (21 / 4 : ℚ) • bernoulliKanekoZagier 3 := by
          rw [neg_mul, smul_mul_assoc, hq3]; module
  have hmul := congrArg ((1 / 2 : ℚ) • ·) h2
  rw [smul_smul] at hmul
  norm_num [smul_sub, smul_smul] at hmul
  exact hmul

/-- **Proposition 3.7** (`prop:wt3FES`, `main.tex` line 634):
$\zeta_{\mathcal{A}}(1, \bar{1}, \bar{1}) = \mathtt{q}_2^3 + \frac{21}{8}\beta_3$. -/
theorem finiteEulerSum_one_neg_one_neg_one :
    finiteEulerSum [.pos 1, .neg 1, .neg 1] =
      fermatQuotientTwo ^ 3 + (21 / 8 : ℚ) • bernoulliKanekoZagier 3 := by
  have hrev := finiteEulerSum_reverse [.neg 1, .neg 1, .pos 1]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, SignedIndex.weight_cons,
    SignedIndex.weight_nil, SignedIndex.pos_abs, SignedIndex.neg_abs, PNat.val_ofNat,
    signedNegCount_pos_cons, signedNegCount_neg_cons, signedNegCount_nil,
    finiteEulerSum_neg_one_neg_one_one] at hrev
  norm_num at hrev
  rw [hrev]; module

/-- **Proposition 3.7** (`prop:wt3FES`, `main.tex` line 630):
$\zeta_{\mathcal{A}}(\bar{1}, 1, 1) = -\frac{1}{3}\mathtt{q}_2^3 - \frac{7}{8}\beta_3$. -/
theorem finiteEulerSum_neg_one_one_one :
    finiteEulerSum [.neg 1, .pos 1, .pos 1] =
      -(1 / 3 : ℚ) • fermatQuotientTwo ^ 3 - (7 / 8 : ℚ) • bernoulliKanekoZagier 3 := by
  have hrev := finiteEulerSum_reverse [.pos 1, .pos 1, .neg 1]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, SignedIndex.weight_cons,
    SignedIndex.weight_nil, SignedIndex.pos_abs, SignedIndex.neg_abs, PNat.val_ofNat,
    signedNegCount_pos_cons, signedNegCount_neg_cons, signedNegCount_nil] at hrev
  norm_num at hrev
  have hst := finiteEulerSum_mul_eq_sum_signedStuffle [.neg 1] [.pos 1, .pos 1]
  have hst_list : signedStuffle [.neg 1] [.pos 1, .pos 1] =
      [[.neg 1, .pos 1, .pos 1], [.pos 1, .neg 1, .pos 1], [.pos 1, .pos 1, .neg 1],
       [.pos 1, .neg 2], [.neg 2, .pos 1]] := by
    simp only [signedStuffle_def]; decide
  rw [hst_list] at hst
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    finiteEulerSum_singleton_neg_one, fes_pos_one_pos_one, mul_zero,
    finiteEulerSum_one_neg_one_one, ← hrev] at hst
  have hst2 := finiteEulerSum_mul_eq_sum_signedStuffle [.pos 1] [.neg 2]
  have hst2_list : signedStuffle [.pos 1] [.neg 2] =
      [[.pos 1, .neg 2], [.neg 2, .pos 1], [.neg 3]] := by
    simp only [signedStuffle_def]; decide
  rw [hst2_list] at hst2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    finiteEulerSum_singleton_pos, zero_mul] at hst2
  have hb3 := finiteEulerSum_singleton_neg_of_two_le (s := 3) (by decide)
  norm_num [PNat.val_ofNat] at hb3
  rw [hb3] at hst2
  have h2 : (2 : ℚ) • finiteEulerSum [.neg 1, .pos 1, .pos 1] =
      -(2 / 3 : ℚ) • fermatQuotientTwo ^ 3 - (7 / 4 : ℚ) • bernoulliKanekoZagier 3 := by
    calc (2 : ℚ) • finiteEulerSum [.neg 1, .pos 1, .pos 1]
        = (finiteEulerSum [.neg 1, .pos 1, .pos 1] +
            (((2 / 3 : ℚ) • fermatQuotientTwo ^ 3 + (1 / 4 : ℚ) • bernoulliKanekoZagier 3) +
              (finiteEulerSum [.neg 1, .pos 1, .pos 1] +
                (finiteEulerSum [.pos 1, .neg 2] + finiteEulerSum [.neg 2, .pos 1])))) -
          (finiteEulerSum [.pos 1, .neg 2] +
            (finiteEulerSum [.neg 2, .pos 1] + -((3 / 2 : ℚ) • bernoulliKanekoZagier 3))) -
          (2 / 3 : ℚ) • fermatQuotientTwo ^ 3 - (7 / 4 : ℚ) • bernoulliKanekoZagier 3 := by
          module
      _ = 0 - 0 - (2 / 3 : ℚ) • fermatQuotientTwo ^ 3 -
          (7 / 4 : ℚ) • bernoulliKanekoZagier 3 := by rw [← hst, ← hst2]
      _ = -(2 / 3 : ℚ) • fermatQuotientTwo ^ 3 - (7 / 4 : ℚ) • bernoulliKanekoZagier 3 := by
          module
  have hmul := congrArg ((1 / 2 : ℚ) • ·) h2
  rw [smul_smul] at hmul
  norm_num [smul_sub, smul_smul] at hmul
  rw [hmul]; module

/-- **Proposition 3.7** (`prop:wt3FES`, `main.tex` line 630):
$\zeta_{\mathcal{A}}(1, 1, \bar{1}) = -\frac{1}{3}\mathtt{q}_2^3 - \frac{7}{8}\beta_3$. -/
theorem finiteEulerSum_one_one_neg_one :
    finiteEulerSum [.pos 1, .pos 1, .neg 1] =
      -(1 / 3 : ℚ) • fermatQuotientTwo ^ 3 - (7 / 8 : ℚ) • bernoulliKanekoZagier 3 := by
  have hrev := finiteEulerSum_reverse [.pos 1, .pos 1, .neg 1]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, SignedIndex.weight_cons,
    SignedIndex.weight_nil, SignedIndex.pos_abs, SignedIndex.neg_abs, PNat.val_ofNat,
    signedNegCount_pos_cons, signedNegCount_neg_cons, signedNegCount_nil] at hrev
  norm_num at hrev
  rw [← hrev, finiteEulerSum_neg_one_one_one]

private lemma signedListOfSigns_three_vec (a b c : ℕ+) (b0 b1 b2 : Bool) :
    signedListOfSigns [a, b, c] (![b0, b1, b2] : Fin 3 → Bool) =
      [if b0 then .neg a else .pos a,
       if b1 then .neg b else .pos b,
       if b2 then .neg c else .pos c] := rfl

private lemma tSignWeight_three (σ : Fin 3 → Bool) :
    tSignWeight σ = (if σ 0 then -1 else 1) * (if σ 2 then -1 else 1) := by
  rw [tSignWeight_def, Fin.prod_univ_three]
  simp

private lemma sSignWeight_three (σ : Fin 3 → Bool) :
    sSignWeight σ = if σ 1 then -1 else 1 := by
  rw [sSignWeight_def, Fin.prod_univ_three]
  simp

/-- **Corollary 3.8** (`cor:tripFMTV`, `main.tex` lines 657--662, $T$-value):
$T_{\mathcal{A}}(1, 1, 1) = \frac{3}{16}\beta_3$. -/
theorem finiteMultipleT_one_one_one :
    finiteMultipleT [1, 1, 1] = (3 / 16 : ℚ) • bernoulliKanekoZagier 3 := by
  have h := finiteMultipleT_eq_sum_signs [1, 1, 1]
  simp only [List.map_cons, List.map_nil, PNat.val_ofNat] at h
  rw [h]
  change (1 / 2 ^ 3 : ℚ) •
    (∑ σ : Fin 3 → Bool, tSignWeight σ • finiteEulerSum (signedListOfSigns [1, 1, 1] σ)) = _
  rw [sum_pi_bool_three]
  simp only [tSignWeight_three, signedListOfSigns_three_vec,
    Matrix.cons_val_zero, Matrix.cons_val_two,
    Bool.false_eq_true, ↓reduceIte,
    finiteEulerSum_one_one_one, finiteEulerSum_one_one_neg_one,
    finiteEulerSum_one_neg_one_one, finiteEulerSum_one_neg_one_neg_one,
    finiteEulerSum_neg_one_one_one, finiteEulerSum_neg_one_one_neg_one,
    finiteEulerSum_neg_one_neg_one_one, finiteEulerSum_neg_one_neg_one_neg_one]
  norm_num
  module

/-- **Corollary 3.8** (`cor:tripFMTV`, `main.tex` lines 657--662, $S$-value):
$S_{\mathcal{A}}(1, 1, 1) = -\frac{3}{16}\beta_3$. -/
theorem finiteMultipleS_one_one_one :
    finiteMultipleS [1, 1, 1] = -(3 / 16 : ℚ) • bernoulliKanekoZagier 3 := by
  have h := finiteMultipleS_eq_sum_signs [1, 1, 1]
  simp only [List.map_cons, List.map_nil, PNat.val_ofNat] at h
  rw [h]
  change (1 / 2 ^ 3 : ℚ) •
    (∑ σ : Fin 3 → Bool, sSignWeight σ • finiteEulerSum (signedListOfSigns [1, 1, 1] σ)) = _
  rw [sum_pi_bool_three]
  simp only [sSignWeight_three, signedListOfSigns_three_vec,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Bool.false_eq_true, ↓reduceIte,
    finiteEulerSum_one_one_one, finiteEulerSum_one_one_neg_one,
    finiteEulerSum_one_neg_one_one, finiteEulerSum_one_neg_one_neg_one,
    finiteEulerSum_neg_one_one_one, finiteEulerSum_neg_one_one_neg_one,
    finiteEulerSum_neg_one_neg_one_one, finiteEulerSum_neg_one_neg_one_neg_one]
  norm_num
  module

end WeightThreeDepthThree

end Papers.arxiv_2403_18075
