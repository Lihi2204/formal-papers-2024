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

public import Papers.arxiv_2403_18075.SymmetricValues
public import Papers.arxiv_2403_18075.WordShuffle
public import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog

/-!
# Repeated-Unit Shuffle Regularization and Even-Depth Symmetric Multiple $T$-Value Vanishing

This module formalizes **Proposition 3.17** (`prop:SMTV2d=0`, `main.tex` lines 878--902) from
Section 3 of Jianqiang Zhao, *Finite and Symmetric Euler Sums and Finite and Symmetric
(Alternating) Multiple $T$-Values* (`arXiv:2403.18075v1`, *Axioms* 2024, 13(4), 210):

1. $T_{\shuffle}(\{1\}^\ell) = \frac{(\log 2 / 2)^\ell}{\ell!}$
   (`regMultipleT_shuffle_replicate_one`).
2. $T_{\shuffle}^{\mathcal{S}}(\{1\}^{2d}) = 0$ for all $d \ge 1$
   (`symmetricMultipleT_shuffle_replicate_two_mul`).

## Main declarations

- `eulerSum_neg_one_cons_replicate_one`:
  $\zeta(\overline{1}, \{1\}^r) = \frac{(-\log 2)^{r+1}}{(r+1)!}$
- `regMultipleT_shuffle_replicate_one`:
  $T_{\shuffle}(\{1\}^\ell) = \frac{(\log 2 / 2)^\ell}{\ell!}$
- `symmetricMultipleT_shuffle_replicate_two_mul`:
  $T_{\shuffle}^{\mathcal{S}}(\{1\}^{2d}) = 0$ for $1 \le d$

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.18075v1`, Section 3):
- `lines 878--902`: Proposition 3.17 (`prop:SMTV2d=0`)

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open Filter Finset MeasureTheory Set MultipleZeta
open scoped Topology

/-! ### Section 2: Repeated-Unit Shuffle Regularization and Vanishing (Proposition 3.17) -/

section RepeatedUnitSymmetricMTV

private lemma freeMonoid_toList_of_pow (a : Letter3) (n : ℕ) :
    (FreeMonoid.of a ^ n).toList = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ih, List.replicate_succ]
    rfl

private lemma freeMonoid_ofList_replicate (a : Letter3) (n : ℕ) :
    FreeMonoid.ofList (List.replicate n a) = FreeMonoid.of a ^ n := by
  apply FreeMonoid.toListEquiv.injective
  exact (freeMonoid_toList_of_pow a n).symm

private lemma regLeftProj3_single_one (w : Word3) :
    regLeftProj3 (MonoidAlgebra.single w 1) = regLeftElem3 w := by
  rw [regLeftProj3_single, one_smul]

private noncomputable def yPosMinusNeg : WordAlg3 :=
  MonoidAlgebra.single (FreeMonoid.of .pos) 1 - MonoidAlgebra.single (FreeMonoid.of .neg) 1

private def boolSignZ (b : Bool) : ℤ := if b then -1 else 1

private def etaSign {ℓ : ℕ} (σ : Fin ℓ → Bool) (k : ℕ) : ℤ :=
  (Finset.range (k + 1)).prod fun i ↦ if hi : i < ℓ then boolSignZ (σ ⟨i, hi⟩) else 1

private lemma etaSign_pm {ℓ : ℕ} (σ : Fin ℓ → Bool) (k : ℕ) :
    etaSign σ k = 1 ∨ etaSign σ k = -1 := by
  dsimp only [etaSign]
  induction (Finset.range (k + 1)) using Finset.induction_on with
  | empty => left; rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    split_ifs with h
    · rcases ih with h1 | h1 <;> rw [h1] <;> cases σ ⟨a, h⟩ <;> decide
    · simpa using ih

private lemma etaSign_snoc_of_lt {ℓ : ℕ} (σ₀ : Fin ℓ → Bool) (b : Bool) {k : ℕ} (hk : k < ℓ) :
    etaSign (Fin.snoc σ₀ b) k = etaSign σ₀ k := by
  dsimp only [etaSign]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi' : i < ℓ := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hk
  have hi'' : i < ℓ + 1 := Nat.lt_succ_of_lt hi'
  have hfin : (⟨i, hi''⟩ : Fin (ℓ + 1)) = (⟨i, hi'⟩ : Fin ℓ).castSucc := rfl
  simp only [hi', hi'', ↓reduceDIte, hfin, Fin.snoc_castSucc]

private lemma etaSign_snoc_last {ℓ : ℕ} (σ₀ : Fin ℓ → Bool) (b : Bool) :
    etaSign (Fin.snoc σ₀ b) ℓ = (∏ i : Fin ℓ, boolSignZ (σ₀ i)) * boolSignZ b := by
  dsimp only [etaSign]
  rw [Finset.prod_range_succ, dite_eq_left (Nat.lt_succ_self ℓ)]
  have hlast : (⟨ℓ, Nat.lt_succ_self ℓ⟩ : Fin (ℓ + 1)) = Fin.last ℓ := rfl
  rw [hlast, Fin.snoc_last]
  congr 1
  refine Finset.prod_bij (fun (x : ℕ) hx ↦ (⟨x, Finset.mem_range.mp hx⟩ : Fin ℓ))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun i _ ↦ ⟨i.1, Finset.mem_range.mpr i.2, Fin.ext rfl⟩) fun x hx ↦ ?_
  have hxlt : x < ℓ := Finset.mem_range.mp hx
  have hx1 : x < ℓ + 1 := Nat.lt_succ_of_lt hxlt
  have hfin : (⟨x, hx1⟩ : Fin (ℓ + 1)) = (⟨x, hxlt⟩ : Fin ℓ).castSucc := rfl
  simp only [hx1, ↓reduceDIte, hfin, Fin.snoc_castSucc]

private def finSnocEquiv (ℓ : ℕ) : (Fin ℓ → Bool) × Bool ≃ (Fin (ℓ + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun σ := (Fin.init σ, σ (Fin.last ℓ))
  left_inv p := by rcases p with ⟨σ₀, b⟩; exact Prod.ext (funext fun i ↦ by simp) (by simp)
  right_inv σ := Fin.snoc_init_self σ

private lemma tSignWeight_eq_prod_etaSign {ℓ : ℕ} (σ : Fin ℓ → Bool) :
    (tSignWeight σ : ℚ) = ∏ k : Fin ℓ, (etaSign σ k.1 : ℚ) := by
  induction ℓ with
  | zero => simp [tSignWeight_def]
  | succ ℓ ih =>
    rw [← Fin.snoc_init_self σ]
    set σ₀ := Fin.init σ
    set b := σ (Fin.last ℓ)
    rw [Fin.prod_univ_castSucc]
    simp_rw [Fin.val_castSucc, fun k : Fin ℓ ↦ etaSign_snoc_of_lt σ₀ b k.2]
    rw [Fin.val_last, etaSign_snoc_last, Int.cast_mul, Int.cast_prod, ← ih σ₀,
      tSignWeight_def, tSignWeight_def, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Nat.add_sub_cancel,
      Nat.sub_self, Nat.zero_mod, ↓reduceIte, Fin.snoc_last]
    rw [← mul_assoc]
    congr 1
    · rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : i.1 < ℓ := i.2
      have hpar : (ℓ - i.1) % 2 = 0 ↔ ¬ ((ℓ - 1 - i.1) % 2 = 0) := by omega
      cases σ₀ i <;> by_cases h : (ℓ - 1 - i.1) % 2 = 0 <;> simp [hpar, h, boolSignZ]
    · cases b <;> simp [boolSignZ]

private def repOneSigns {ℓ : ℕ} (σ : Fin ℓ → Bool) :
    Fin (List.replicate ℓ (1 : ℕ+)).length → Bool :=
  fun i ↦ σ ⟨i.1, by simpa using i.2⟩

private noncomputable def integralWordOfSigns (ℓ : ℕ) (σ : Fin ℓ → Bool) : Word3 :=
  FreeMonoid.ofList
    (List.ofFn fun k : Fin ℓ ↦ if etaSign σ k.1 = -1 then Letter3.neg else Letter3.pos)

private lemma wordOfSignedList_toList_unit {ℓ : ℕ} (f : Fin ℓ → SignedIndex)
    (hf : ∀ k : Fin ℓ, (f k).abs = 1) :
    (wordOfSignedList (List.ofFn f)).toList =
      List.ofFn fun k : Fin ℓ ↦
        match f k with | .pos _ => Letter3.pos | .neg _ => Letter3.neg := by
  induction ℓ with
  | zero => simp [wordOfSignedList_nil]
  | succ ℓ ih =>
    rw [List.ofFn_succ, wordOfSignedList_cons, FreeMonoid.toList_mul, List.ofFn_succ]
    have h0 : (f 0).abs = 1 := hf 0
    have hhead : (blockWordOfSigned (f 0)).toList =
        [match f 0 with | .pos _ => Letter3.pos | .neg _ => Letter3.neg] := by
      cases hx : f 0 with
      | pos a =>
        have ha : a = 1 := PNat.eq (by simpa [hx] using h0)
        subst ha; rfl
      | neg a =>
        have ha : a = 1 := PNat.eq (by simpa [hx] using h0)
        subst ha; rfl
    rw [hhead, ih (fun k ↦ f k.succ) (fun k ↦ hf k.succ), List.singleton_append]

private lemma wordToIntegral_signedListOfSigns_replicate_one (ℓ : ℕ) (σ : Fin ℓ → Bool) :
    wordToIntegral
        (wordOfSignedList (signedListOfSigns (List.replicate ℓ (1 : ℕ+)) (repOneSigns σ))) =
      integralWordOfSigns ℓ σ := by
  apply FreeMonoid.toListEquiv.injective
  have hs0 :
      signedListOfWord
        (wordOfSignedList (signedListOfSigns (List.replicate ℓ (1 : ℕ+)) (repOneSigns σ))) =
      signedListOfSigns (List.replicate ℓ (1 : ℕ+)) (repOneSigns σ) :=
    signedListOfWord_wordOfSignedList _
  have hlen : (signedListOfSigns (List.replicate ℓ (1 : ℕ+)) (repOneSigns σ)).length = ℓ := by
    simp [signedListOfSigns_def]
  have hfold : ∀ (k : ℕ) (_hk : k < ℓ),
      (List.range (k + 1)).foldl
        (fun acc i ↦ if hi : i < (signedListOfWord
            (wordOfSignedList
              (signedListOfSigns (List.replicate ℓ (1 : ℕ+)) (repOneSigns σ)))).length then
          acc * (match (signedListOfWord
              (wordOfSignedList
                (signedListOfSigns (List.replicate ℓ (1 : ℕ+)) (repOneSigns σ))))[i] with
            | SignedIndex.pos _ => 1
            | SignedIndex.neg _ => -1)
          else acc) (1 : ℤ) = etaSign σ k := by
    intro k _hk
    dsimp only [etaSign]
    have hstep : ∀ m : ℕ,
        (List.range m).foldl
          (fun acc i ↦ if hi : i < (signedListOfWord
              (wordOfSignedList
                (signedListOfSigns (List.replicate ℓ (1 : ℕ+)) (repOneSigns σ)))).length then
            acc * (match (signedListOfWord
                (wordOfSignedList
                  (signedListOfSigns (List.replicate ℓ (1 : ℕ+)) (repOneSigns σ))))[i] with
              | SignedIndex.pos _ => 1
              | SignedIndex.neg _ => -1)
            else acc) (1 : ℤ) =
        (Finset.range m).prod fun i ↦ if hi : i < ℓ then boolSignZ (σ ⟨i, hi⟩) else 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihm,
          Finset.prod_range_succ]
        by_cases hm : m < ℓ
        · have hm' : m < (signedListOfWord
              (wordOfSignedList
                (signedListOfSigns (List.replicate ℓ (1 : ℕ+)) (repOneSigns σ)))).length := by
            simp [hs0, hlen, hm]
          rw [dite_eq_left hm', dite_eq_left hm]
          have helem : (signedListOfWord
              (wordOfSignedList
                (signedListOfSigns (List.replicate ℓ (1 : ℕ+)) (repOneSigns σ))))[m] =
              if σ ⟨m, hm⟩ then SignedIndex.neg 1 else SignedIndex.pos 1 := by
            rw [List.getElem_of_eq hs0 hm']
            simp [signedListOfSigns_def, repOneSigns]
          rw [helem]
          cases σ ⟨m, hm⟩ <;> simp [boolSignZ]
        · have hm' : ¬ m < (signedListOfWord
              (wordOfSignedList
                (signedListOfSigns (List.replicate ℓ (1 : ℕ+)) (repOneSigns σ)))).length := by
            simp [hs0, hlen, hm]
          rw [dite_eq_right hm', dite_eq_right hm, mul_one]
    exact hstep (k + 1)
  have hw_eq :
      wordToIntegral
        (wordOfSignedList (signedListOfSigns (List.replicate ℓ (1 : ℕ+)) (repOneSigns σ))) =
      wordOfSignedList
        (List.ofFn fun j : Fin (signedListOfWord
            (wordOfSignedList
              (signedListOfSigns (List.replicate ℓ (1 : ℕ+)) (repOneSigns σ)))).length ↦
          let s0 := signedListOfWord
            (wordOfSignedList (signedListOfSigns (List.replicate ℓ (1 : ℕ+)) (repOneSigns σ)))
          let η : ℤ := (List.range (j.1 + 1)).foldl
            (fun acc i ↦ if hi : i < s0.length then
              acc * (match s0[i] with | SignedIndex.pos _ => 1 | SignedIndex.neg _ => -1)
              else acc) 1
          let a : ℕ+ := match s0[j] with | SignedIndex.pos y => y | SignedIndex.neg y => y
          if η = -1 then SignedIndex.neg a else SignedIndex.pos a) := rfl
  have hlist_eq :
      (List.ofFn fun j : Fin (signedListOfWord
          (wordOfSignedList
            (signedListOfSigns (List.replicate ℓ (1 : ℕ+)) (repOneSigns σ)))).length ↦
        let s0 := signedListOfWord
          (wordOfSignedList (signedListOfSigns (List.replicate ℓ (1 : ℕ+)) (repOneSigns σ)))
        let η : ℤ := (List.range (j.1 + 1)).foldl
          (fun acc i ↦ if hi : i < s0.length then
            acc * (match s0[i] with | SignedIndex.pos _ => 1 | SignedIndex.neg _ => -1)
            else acc) 1
        let a : ℕ+ := match s0[j] with | SignedIndex.pos y => y | SignedIndex.neg y => y
        if η = -1 then SignedIndex.neg a else SignedIndex.pos a) =
      List.ofFn fun k : Fin ℓ ↦
        if etaSign σ k.1 = -1 then SignedIndex.neg 1 else SignedIndex.pos 1 := by
    refine List.ext_getElem (by simp [hs0, hlen]) fun k hk1 hk2 ↦ ?_
    have hk : k < ℓ := by simpa using hk2
    simp only [List.getElem_ofFn, Fin.getElem_fin]
    rw [hfold k hk]
    have helem : (signedListOfWord
        (wordOfSignedList
          (signedListOfSigns (List.replicate ℓ (1 : ℕ+)) (repOneSigns σ))))[k]'(by
          simp [hs0, hlen, hk]) =
        if σ ⟨k, hk⟩ then SignedIndex.neg 1 else SignedIndex.pos 1 := by
      rw [List.getElem_of_eq hs0 (by simp [hs0, hlen, hk])]
      simp [signedListOfSigns_def, repOneSigns]
    rw [helem]
    cases σ ⟨k, hk⟩ <;> simp
  rw [hw_eq, hlist_eq]
  change (wordOfSignedList _).toList = (integralWordOfSigns ℓ σ).toList
  rw [wordOfSignedList_toList_unit _ (fun k ↦ by split_ifs <;> rfl)]
  simp only [integralWordOfSigns, FreeMonoid.toList_ofList]
  congr 1; funext k; split_ifs <;> rfl

private lemma sum_tSignWeight_integralWordOfSigns (ℓ : ℕ) :
    ∑ σ : Fin ℓ → Bool,
      (tSignWeight σ : ℚ) • MonoidAlgebra.single (integralWordOfSigns ℓ σ) 1 =
    yPosMinusNeg ^ ℓ := by
  induction ℓ with
  | zero =>
    simp [integralWordOfSigns, tSignWeight_def, MonoidAlgebra.one_def]
  | succ ℓ ih =>
    rw [← (finSnocEquiv ℓ).sum_comp, Fintype.sum_prod_type, pow_succ, ← ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ₀ _ ↦ ?_
    rw [Fintype.sum_bool]
    dsimp only [finSnocEquiv, Equiv.coe_fn_mk]
    set e₀ : ℤ := ∏ i : Fin ℓ, boolSignZ (σ₀ i)
    have he₀ : e₀ = 1 ∨ e₀ = -1 := by
      dsimp only [e₀]
      induction (Finset.univ : Finset (Fin ℓ)) using Finset.induction_on with
      | empty => left; rfl
      | insert a s ha ihs =>
        rw [Finset.prod_insert ha]
        rcases ihs with h1 | h1 <;> rw [h1] <;> cases σ₀ a <;> decide
    have hw_snoc : ∀ b : Bool,
        integralWordOfSigns (ℓ + 1) (Fin.snoc σ₀ b) =
          integralWordOfSigns ℓ σ₀ *
            FreeMonoid.of (if e₀ * boolSignZ b = -1 then Letter3.neg else Letter3.pos) := by
      intro b
      dsimp only [integralWordOfSigns]
      rw [List.ofFn_succ_last, FreeMonoid.ofList_append, FreeMonoid.ofList_singleton]
      congr 2
      · refine List.ext_getElem (by simp) fun k hk1 _ ↦ ?_
        have hk : k < ℓ := by simpa using hk1
        simp only [List.getElem_ofFn, Fin.val_castSucc, etaSign_snoc_of_lt σ₀ b hk]
      · simp only [Fin.val_last, etaSign_snoc_last, e₀]
    have ht_snoc : ∀ b : Bool,
        (tSignWeight (Fin.snoc σ₀ b) : ℚ) =
          (tSignWeight σ₀ : ℚ) * ((e₀ * boolSignZ b : ℤ) : ℚ) := by
      intro b
      rw [tSignWeight_eq_prod_etaSign, Fin.prod_univ_castSucc, tSignWeight_eq_prod_etaSign]
      simp_rw [Fin.val_castSucc, fun k : Fin ℓ ↦ etaSign_snoc_of_lt σ₀ b k.2]
      rw [Fin.val_last, etaSign_snoc_last, Int.cast_mul, Int.cast_prod]
    rw [hw_snoc true, hw_snoc false, ht_snoc true, ht_snoc false]
    rcases he₀ with he | he
    · simp only [he, boolSignZ, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one,
        Int.cast_neg, Int.cast_one]
      rw [neg_smul, yPosMinusNeg, mul_sub, smul_mul_assoc,
        MonoidAlgebra.single_mul_single, one_mul, smul_mul_assoc,
        MonoidAlgebra.single_mul_single, one_mul]
      abel
    · have hm1 : (-1 : ℤ) * (-1 : ℤ) = 1 := rfl
      have hm2 : (-1 : ℤ) * (1 : ℤ) = -1 := rfl
      have hne : ((1 : ℤ) = -1) ↔ False := by decide
      simp only [he, boolSignZ, Bool.false_eq_true, ↓reduceIte, hm1, hm2, hne,
        mul_neg, mul_one, Int.cast_one, Int.cast_neg]
      rw [neg_smul, yPosMinusNeg, mul_sub, smul_mul_assoc,
        MonoidAlgebra.single_mul_single, one_mul, smul_mul_assoc,
        MonoidAlgebra.single_mul_single, one_mul]
      abel

private def pmWords : ℕ → List (List Letter3)
  | 0 => [[]]
  | m + 1 => (pmWords m).map (.pos :: ·) ++ (pmWords m).map (.neg :: ·)

private lemma pmWords_zero : pmWords 0 = [[]] := rfl

private lemma pmWords_succ (m : ℕ) :
    pmWords (m + 1) = (pmWords m).map (.pos :: ·) ++ (pmWords m).map (.neg :: ·) := rfl

private noncomputable def pmAlg (m : ℕ) : WordAlg3 :=
  ((pmWords m).map fun l ↦
    MonoidAlgebra.single (FreeMonoid.ofList l) ((-1 : ℚ) ^ l.count .neg)).sum

private lemma yPosMinusNeg_pow_eq_pmAlg (m : ℕ) : yPosMinusNeg ^ m = pmAlg m := by
  induction m with
  | zero => simp [pmAlg, pmWords_zero, MonoidAlgebra.one_def]
  | succ m ih =>
    rw [pow_succ', ih, yPosMinusNeg, sub_mul, pmAlg, pmAlg, pmWords_succ, List.map_append,
      List.sum_append, sub_eq_add_neg]
    congr 1
    · have hmul : ∀ ls : List (List Letter3),
          MonoidAlgebra.single (FreeMonoid.of .pos) (1 : ℚ) *
            (ls.map fun l ↦
              MonoidAlgebra.single (FreeMonoid.ofList l) ((-1 : ℚ) ^ l.count .neg)).sum =
          (ls.map fun l ↦
            MonoidAlgebra.single (FreeMonoid.ofList (.pos :: l))
              ((-1 : ℚ) ^ (.pos :: l).count .neg)).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons l ls ihs =>
          simp only [List.map_cons, List.sum_cons, mul_add, ihs,
            MonoidAlgebra.single_mul_single, one_mul,
            List.count_cons_of_ne (by decide : Letter3.pos ≠ Letter3.neg)]
          rfl
      rw [List.map_map]; exact hmul (pmWords m)
    · have hmul : ∀ ls : List (List Letter3),
          -(MonoidAlgebra.single (FreeMonoid.of .neg) (1 : ℚ) *
            (ls.map fun l ↦
              MonoidAlgebra.single (FreeMonoid.ofList l) ((-1 : ℚ) ^ l.count .neg)).sum) =
          (ls.map fun l ↦
            MonoidAlgebra.single (FreeMonoid.ofList (.neg :: l))
              ((-1 : ℚ) ^ (.neg :: l).count .neg)).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons l ls ihs =>
          simp only [List.map_cons, List.sum_cons, mul_add, neg_add, ihs,
            MonoidAlgebra.single_mul_single, one_mul, List.count_cons_self]
          congr 1
          rw [pow_succ' (-1 : ℚ) (l.count .neg), neg_one_mul, ← neg_one_smul ℚ,
            MonoidAlgebra.smul_single, smul_eq_mul, neg_one_mul]
          rfl
      rw [List.map_map]; exact hmul (pmWords m)

private noncomputable def shufAlgSum (p m : ℕ) : WordAlg3 :=
  ((-1 : ℚ) ^ p) •
    ((pmWords m).map fun l ↦
      ((-1 : ℚ) ^ l.count .neg) •
        algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ p) 1)
          (MonoidAlgebra.single (FreeMonoid.ofList l) 1)).sum

private lemma algShuffle3_single_single (u v : Word3) :
    algShuffle3 (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1) =
      ((wordShuffle3 u v).map (MonoidAlgebra.single · 1)).sum := by
  dsimp only [algShuffle3_def]
  change (Finsupp.single u (1 : ℚ)).sum _ = _
  rw [Finsupp.sum_single_index (by simp)]
  change (Finsupp.single v (1 : ℚ)).sum _ = _
  rw [Finsupp.sum_single_index (by simp)]
  simp only [one_mul]

private lemma algShuffle3_one_single (v : Word3) :
    algShuffle3 (MonoidAlgebra.single (1 : Word3) 1) (MonoidAlgebra.single v 1) =
      MonoidAlgebra.single v 1 := by
  rw [algShuffle3_single_single]
  simp [wordShuffle3_def, listShuffle3_def]

private lemma shufAlgSum_zero (m : ℕ) : shufAlgSum 0 m = pmAlg m := by
  dsimp only [shufAlgSum, pmAlg]
  rw [pow_zero, one_smul, pow_zero]
  congr 1
  refine List.map_congr_left fun l _ ↦ ?_
  rw [algShuffle3_one_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private lemma shufAlgSum_succ_zero (p : ℕ) :
    shufAlgSum (p + 1) 0 =
      -(MonoidAlgebra.single (FreeMonoid.of .pos) 1 * shufAlgSum p 0) := by
  dsimp only [shufAlgSum, pmWords_zero]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.count_nil, pow_zero, one_smul, algShuffle3_single_single, wordShuffle3_def,
    freeMonoid_toList_of_pow, listShuffle3_nil_right, freeMonoid_ofList_replicate,
    pow_succ' (-1 : ℚ) p, neg_one_mul]
  rw [neg_smul, mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul, ← pow_succ']

private lemma shufAlgSum_succ_succ (p m : ℕ) :
    shufAlgSum (p + 1) (m + 1) =
      -(MonoidAlgebra.single (FreeMonoid.of .pos) 1 * shufAlgSum p (m + 1)) +
        MonoidAlgebra.single (FreeMonoid.of .pos) 1 * shufAlgSum (p + 1) m -
        MonoidAlgebra.single (FreeMonoid.of .neg) 1 * shufAlgSum (p + 1) m := by
  have hsingle : ∀ (q : ℕ) (c : Letter3) (v : List Letter3),
      algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ (q + 1)) 1)
        (MonoidAlgebra.single (FreeMonoid.ofList (c :: v)) 1) =
      MonoidAlgebra.single (FreeMonoid.of .pos) 1 *
        algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ q) 1)
          (MonoidAlgebra.single (FreeMonoid.ofList (c :: v)) 1) +
      MonoidAlgebra.single (FreeMonoid.of c) 1 *
        algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ (q + 1)) 1)
          (MonoidAlgebra.single (FreeMonoid.ofList v) 1) := by
    intro q c v
    have hp : FreeMonoid.of Letter3.pos ^ (q + 1) =
        FreeMonoid.of Letter3.pos * FreeMonoid.of Letter3.pos ^ q := pow_succ' _ q
    have hcons : FreeMonoid.ofList (c :: v) = FreeMonoid.of c * FreeMonoid.ofList v := rfl
    rw [hp, hcons, algShuffle3_of_mul_single, ← hp, ← hcons]
  have hnil_shuf (u : Word3) :
      algShuffle3 (MonoidAlgebra.single u 1) (MonoidAlgebra.single (FreeMonoid.ofList []) 1) =
        MonoidAlgebra.single u 1 := by
    rw [FreeMonoid.ofList_nil, ← MonoidAlgebra.one_def, algShuffle3_one_right]
  have hstep : ∀ ls : List (List Letter3),
      (ls.map fun l ↦
        ((-1 : ℚ) ^ l.count .neg) •
          algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ (p + 1)) 1)
            (MonoidAlgebra.single (FreeMonoid.ofList l) 1)).sum =
      MonoidAlgebra.single (FreeMonoid.of .pos) 1 *
        (ls.map fun l ↦
          ((-1 : ℚ) ^ l.count .neg) •
            algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ p) 1)
              (MonoidAlgebra.single (FreeMonoid.ofList l) 1)).sum +
      (ls.map fun l ↦
        match l with
        | [] => 0
        | c :: v =>
          ((-1 : ℚ) ^ (c :: v).count .neg) •
            (MonoidAlgebra.single (FreeMonoid.of c) 1 *
              algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ (p + 1)) 1)
                (MonoidAlgebra.single (FreeMonoid.ofList v) 1))).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons l ls ih =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.sum_cons, List.count_nil, pow_zero, one_smul,
          hnil_shuf, mul_add]
        have hpow : MonoidAlgebra.single (FreeMonoid.of Letter3.pos ^ (p + 1)) (1 : ℚ) =
            MonoidAlgebra.single (FreeMonoid.of Letter3.pos) 1 *
              MonoidAlgebra.single (FreeMonoid.of Letter3.pos ^ p) 1 := by
          rw [pow_succ', MonoidAlgebra.single_mul_single, one_mul]
        rw [ih, hpow]
        abel
      | cons c v =>
        simp only [List.map_cons, List.sum_cons, hsingle, smul_add, mul_add]
        rw [ih, mul_smul_comm]
        abel
  have hpos_map :
      ((pmWords m).map fun v ↦
        ((-1 : ℚ) ^ (.pos :: v).count .neg) •
          (MonoidAlgebra.single (FreeMonoid.of .pos) 1 *
            algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ (p + 1)) 1)
              (MonoidAlgebra.single (FreeMonoid.ofList v) 1))).sum =
      MonoidAlgebra.single (FreeMonoid.of .pos) 1 *
        ((pmWords m).map fun v ↦
          ((-1 : ℚ) ^ v.count .neg) •
            algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ (p + 1)) 1)
              (MonoidAlgebra.single (FreeMonoid.ofList v) 1)).sum := by
    induction (pmWords m) with
    | nil => simp
    | cons v vs ihv =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihv, mul_add,
        List.count_cons_of_ne (by decide : Letter3.pos ≠ Letter3.neg), mul_smul_comm]
  have hneg_map :
      ((pmWords m).map fun v ↦
        ((-1 : ℚ) ^ (.neg :: v).count .neg) •
          (MonoidAlgebra.single (FreeMonoid.of .neg) 1 *
            algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ (p + 1)) 1)
              (MonoidAlgebra.single (FreeMonoid.ofList v) 1))).sum =
      -(MonoidAlgebra.single (FreeMonoid.of .neg) 1 *
        ((pmWords m).map fun v ↦
          ((-1 : ℚ) ^ v.count .neg) •
            algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ (p + 1)) 1)
              (MonoidAlgebra.single (FreeMonoid.ofList v) 1)).sum) := by
    induction (pmWords m) with
    | nil => simp
    | cons v vs ihv =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihv, mul_add, neg_add,
        List.count_cons_self, pow_succ' (-1 : ℚ), neg_one_mul, neg_smul, mul_smul_comm]
  have htail :
      ((-1 : ℚ) ^ (p + 1)) •
        ((pmWords (m + 1)).map fun l ↦
          match l with
          | [] => 0
          | c :: v =>
            ((-1 : ℚ) ^ (c :: v).count .neg) •
              (MonoidAlgebra.single (FreeMonoid.of c) 1 *
                algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ (p + 1)) 1)
                  (MonoidAlgebra.single (FreeMonoid.ofList v) 1))).sum =
      MonoidAlgebra.single (FreeMonoid.of .pos) 1 *
        (((-1 : ℚ) ^ (p + 1)) •
          ((pmWords m).map fun v ↦
            ((-1 : ℚ) ^ v.count .neg) •
              algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ (p + 1)) 1)
                (MonoidAlgebra.single (FreeMonoid.ofList v) 1)).sum) -
      MonoidAlgebra.single (FreeMonoid.of .neg) 1 *
        (((-1 : ℚ) ^ (p + 1)) •
          ((pmWords m).map fun v ↦
            ((-1 : ℚ) ^ v.count .neg) •
              algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ (p + 1)) 1)
                (MonoidAlgebra.single (FreeMonoid.ofList v) 1)).sum) := by
    rw [pmWords_succ, List.map_append, List.sum_append, smul_add, sub_eq_add_neg]
    congr 1
    · rw [List.map_map]
      change ((-1 : ℚ) ^ (p + 1)) •
        ((pmWords m).map fun v ↦
          ((-1 : ℚ) ^ (.pos :: v).count .neg) •
            (MonoidAlgebra.single (FreeMonoid.of .pos) 1 *
              algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ (p + 1)) 1)
                (MonoidAlgebra.single (FreeMonoid.ofList v) 1))).sum = _
      rw [hpos_map, mul_smul_comm]
    · rw [List.map_map]
      change ((-1 : ℚ) ^ (p + 1)) •
        ((pmWords m).map fun v ↦
          ((-1 : ℚ) ^ (.neg :: v).count .neg) •
            (MonoidAlgebra.single (FreeMonoid.of .neg) 1 *
              algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ (p + 1)) 1)
                (MonoidAlgebra.single (FreeMonoid.ofList v) 1))).sum = _
      rw [hneg_map, smul_neg, mul_smul_comm]
  have hfirst :
      ((-1 : ℚ) ^ (p + 1)) •
        (MonoidAlgebra.single (FreeMonoid.of .pos) 1 *
          ((pmWords (m + 1)).map fun l ↦
            ((-1 : ℚ) ^ l.count .neg) •
              algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ p) 1)
                (MonoidAlgebra.single (FreeMonoid.ofList l) 1)).sum) =
      -(MonoidAlgebra.single (FreeMonoid.of .pos) 1 *
        (((-1 : ℚ) ^ p) •
          ((pmWords (m + 1)).map fun l ↦
            ((-1 : ℚ) ^ l.count .neg) •
              algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ p) 1)
                (MonoidAlgebra.single (FreeMonoid.ofList l) 1)).sum)) := by
    rw [pow_succ' (-1 : ℚ), neg_one_mul, neg_smul, mul_smul_comm]
  dsimp only [shufAlgSum]
  rw [hstep (pmWords (m + 1)), smul_add, htail, hfirst]
  abel

private lemma sum_range_shufAlgSum (N : ℕ) :
    ∑ p ∈ Finset.range (N + 1), shufAlgSum p (N - p) =
      MonoidAlgebra.single (FreeMonoid.of .neg ^ N) ((-1 : ℚ) ^ N) := by
  induction N with
  | zero =>
    simp [shufAlgSum_zero, pmAlg, pmWords_zero]
  | succ N ih =>
    have hstep :
        (∑ p ∈ Finset.range (N + 2), shufAlgSum p (N + 1 - p)) =
          -(MonoidAlgebra.single (FreeMonoid.of .neg) 1 *
            ∑ p ∈ Finset.range (N + 1), shufAlgSum p (N - p)) := by
      cases N with
      | zero =>
        rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.range_one, Finset.sum_singleton]
        simp only [Nat.sub_self, zero_add, Nat.sub_zero, shufAlgSum_succ_zero, shufAlgSum_zero,
          pmAlg, pmWords_succ, pmWords_zero, List.map_append, List.sum_append, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          List.count_cons_of_ne (by decide : Letter3.pos ≠ Letter3.neg),
          List.count_cons_self, List.count_nil, pow_zero, pow_one,
          MonoidAlgebra.single_mul_single, one_mul]
        have hneg1 :
            -MonoidAlgebra.single ({ toList := [Letter3.neg] } : Word3) (1 : ℚ) =
              MonoidAlgebra.single ({ toList := [Letter3.neg] } : Word3) (-1 : ℚ) := by
          rw [← neg_one_smul ℚ
              (MonoidAlgebra.single ({ toList := [Letter3.neg] } : Word3) (1 : ℚ)),
            MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [show FreeMonoid.of .pos * FreeMonoid.ofList ([] : List Letter3) =
            FreeMonoid.ofList [.pos] from rfl,
          show FreeMonoid.of .neg * FreeMonoid.ofList ([] : List Letter3) =
            FreeMonoid.ofList [.neg] from rfl, hneg1]
        abel
      | succ M =>
        rw [Finset.sum_range_succ', Nat.sub_zero, Finset.sum_range_succ, Nat.sub_self,
          shufAlgSum_succ_zero]
        have hcongr : ∀ p ∈ Finset.range (M + 1),
            shufAlgSum (p + 1) (M + 2 - (p + 1)) =
              (-(MonoidAlgebra.single (FreeMonoid.of .pos) 1 * shufAlgSum p (M + 1 - p)) +
                MonoidAlgebra.single (FreeMonoid.of .pos) 1 *
                  shufAlgSum (p + 1) (M + 1 - (p + 1))) -
              MonoidAlgebra.single (FreeMonoid.of .neg) 1 *
                shufAlgSum (p + 1) (M + 1 - (p + 1)) := by
          intro p hp
          have hpM : p ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          rw [show M + 2 - (p + 1) = (M - p) + 1 by omega,
            show M + 1 - p = (M - p) + 1 by omega,
            show M + 1 - (p + 1) = M - p by omega, shufAlgSum_succ_succ]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        have hs1 :
            (∑ p ∈ Finset.range (M + 1), shufAlgSum p (M + 1 - p)) + shufAlgSum (M + 1) 0 =
              ∑ p ∈ Finset.range (M + 2), shufAlgSum p (M + 1 - p) := by
          rw [Finset.sum_range_succ (fun p ↦ shufAlgSum p (M + 1 - p)) (M + 1), Nat.sub_self]
        have hs2 :
            shufAlgSum 0 (M + 1) +
              (∑ p ∈ Finset.range (M + 1), shufAlgSum (p + 1) (M + 1 - (p + 1))) =
              ∑ p ∈ Finset.range (M + 2), shufAlgSum p (M + 1 - p) := by
          rw [Finset.sum_range_succ' (fun p ↦ shufAlgSum p (M + 1 - p)) (M + 1), Nat.sub_zero,
            add_comm]
        have h0 :
            shufAlgSum 0 (M + 2) =
              MonoidAlgebra.single (FreeMonoid.of .pos) 1 * shufAlgSum 0 (M + 1) -
                MonoidAlgebra.single (FreeMonoid.of .neg) 1 * shufAlgSum 0 (M + 1) := by
          rw [shufAlgSum_zero, shufAlgSum_zero, ← yPosMinusNeg_pow_eq_pmAlg,
            ← yPosMinusNeg_pow_eq_pmAlg, pow_succ', yPosMinusNeg, sub_mul, ← yPosMinusNeg]
        have hmid :
            (∑ p ∈ Finset.range (M + 1), shufAlgSum (p + 1) (M + 1 - (p + 1))) =
              (∑ p ∈ Finset.range (M + 2), shufAlgSum p (M + 1 - p)) - shufAlgSum 0 (M + 1) :=
          eq_sub_of_add_eq' hs2
        have hleft :
            (∑ p ∈ Finset.range (M + 1), shufAlgSum p (M + 1 - p)) =
              (∑ p ∈ Finset.range (M + 2), shufAlgSum p (M + 1 - p)) - shufAlgSum (M + 1) 0 :=
          eq_sub_of_add_eq hs1
        rw [h0, hmid, hleft, mul_sub, mul_sub, mul_sub]
        abel
    rw [hstep, ih, MonoidAlgebra.single_mul_single, one_mul,
      ← pow_succ' (FreeMonoid.of Letter3.neg) N, ← neg_one_smul ℚ, MonoidAlgebra.smul_single,
      smul_eq_mul, ← pow_succ' (-1 : ℚ) N]

private lemma splitLeadingPos3_replicate_pos (p : ℕ) :
    splitLeadingPos3 (List.replicate p Letter3.pos) = (p, []) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [List.replicate_succ, splitLeadingPos3_def]
    simp [ih]

private lemma splitLeadingPos3_replicate_pos_append_neg (p : ℕ) (v : List Letter3) :
    splitLeadingPos3 (List.replicate p Letter3.pos ++ Letter3.neg :: v) =
      (p, Letter3.neg :: v) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [List.replicate_succ, List.cons_append, splitLeadingPos3_def]
    simp [ih]

private lemma regLeftProj3_prepend_pos_pow (p m : ℕ) :
    regLeftProj3
        (((pmWords m).map fun l ↦
          MonoidAlgebra.single (FreeMonoid.of .pos ^ p * FreeMonoid.ofList l)
            ((-1 : ℚ) ^ l.count .neg)).sum) =
      if m = 0 then (if p = 0 then 1 else 0)
      else -(MonoidAlgebra.single (FreeMonoid.of .neg) 1 *
        ∑ q ∈ Finset.range m, shufAlgSum (p + q) (m - 1 - q)) := by
  induction m generalizing p with
  | zero =>
    simp only [pmWords_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      FreeMonoid.ofList_nil, mul_one, List.count_nil, pow_zero, regLeftProj3_single, one_smul,
      regLeftElem3_def, freeMonoid_toList_of_pow, splitLeadingPos3_replicate_pos, ↓reduceIte]
  | succ m ih =>
    simp only [pmWords_succ, List.map_append, List.sum_append, map_add, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hpos_branch :
        regLeftProj3
            ((((pmWords m).map (.pos :: ·)).map fun l ↦
              MonoidAlgebra.single (FreeMonoid.of .pos ^ p * FreeMonoid.ofList l)
                ((-1 : ℚ) ^ l.count .neg)).sum) =
          regLeftProj3
            (((pmWords m).map fun l ↦
              MonoidAlgebra.single (FreeMonoid.of .pos ^ (p + 1) * FreeMonoid.ofList l)
                ((-1 : ℚ) ^ l.count .neg)).sum) := by
      congr 2
      rw [List.map_map]
      refine List.map_congr_left fun l _ ↦ ?_
      simp only [Function.comp_apply, List.count_cons_of_ne (by decide : Letter3.pos ≠ Letter3.neg)]
      rw [pow_succ, mul_assoc]
      rfl
    have hneg_branch :
        regLeftProj3
            ((((pmWords m).map (.neg :: ·)).map fun l ↦
              MonoidAlgebra.single (FreeMonoid.of .pos ^ p * FreeMonoid.ofList l)
                ((-1 : ℚ) ^ l.count .neg)).sum) =
          -(MonoidAlgebra.single (FreeMonoid.of .neg) 1 * shufAlgSum p m) := by
      have hlist : ∀ ls : List (List Letter3),
          regLeftProj3
              (((ls.map (.neg :: ·)).map fun l ↦
                MonoidAlgebra.single (FreeMonoid.of .pos ^ p * FreeMonoid.ofList l)
                  ((-1 : ℚ) ^ l.count .neg)).sum) =
          -(MonoidAlgebra.single (FreeMonoid.of .neg) 1 *
            (((-1 : ℚ) ^ p) •
              (ls.map fun l ↦
                ((-1 : ℚ) ^ l.count .neg) •
                  algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos ^ p) 1)
                    (MonoidAlgebra.single (FreeMonoid.ofList l) 1)).sum)) := by
        intro ls
        induction ls with
        | nil => simp
        | cons l ls ihs =>
          simp only [List.map_cons, List.sum_cons, map_add, ihs, List.count_cons_self,
            regLeftProj3_single, smul_add, mul_add, neg_add]
          congr 1
          rw [regLeftElem3_def, FreeMonoid.toList_mul, freeMonoid_toList_of_pow,
            FreeMonoid.toList_ofList, splitLeadingPos3_replicate_pos_append_neg]
          dsimp only
          rw [pow_succ' (-1 : ℚ) (l.count .neg), neg_one_mul, neg_smul,
            smul_comm ((-1 : ℚ) ^ l.count .neg), ← mul_smul_comm, ← mul_smul_comm]
      exact hlist (pmWords m)
    rw [hpos_branch, ih (p + 1), hneg_branch]
    cases m with
    | zero =>
      simp
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ' (fun q ↦ shufAlgSum (p + q) (m + 1 - q)) (m + 1), add_zero,
        Nat.sub_zero, mul_add, neg_add]
      congr 3
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have h1 : p + (q + 1) = p + 1 + q := by omega
      have h2 : m + 1 - (q + 1) = m - q := by omega
      rw [h1, h2]

private lemma regLeftProj3_yPosMinusNeg_pow (ℓ : ℕ) :
    regLeftProj3 (yPosMinusNeg ^ ℓ) =
      ((-1 : ℚ) ^ ℓ) • MonoidAlgebra.single (FreeMonoid.of .neg ^ ℓ) 1 := by
  rw [yPosMinusNeg_pow_eq_pmAlg]
  have h0 :
      pmAlg ℓ =
        ((pmWords ℓ).map fun l ↦
          MonoidAlgebra.single (FreeMonoid.of .pos ^ 0 * FreeMonoid.ofList l)
            ((-1 : ℚ) ^ l.count .neg)).sum := by
    simp [pmAlg]
  rw [h0, regLeftProj3_prepend_pos_pow 0 ℓ]
  cases ℓ with
  | zero => simp [MonoidAlgebra.one_def]
  | succ N =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      zero_add]
    rw [sum_range_shufAlgSum N, MonoidAlgebra.single_mul_single, one_mul,
      ← pow_succ' (FreeMonoid.of Letter3.neg) N, ← neg_one_smul ℚ, MonoidAlgebra.smul_single,
      smul_eq_mul, ← pow_succ' (-1 : ℚ) N, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private lemma wordToSeries_neg_pow_succ (r : ℕ) :
    signedListOfWord (wordToSeries (FreeMonoid.of .neg ^ (r + 1))) =
      .neg 1 :: List.replicate r (.pos 1) := by
  have h1 : signedListOfWord (FreeMonoid.of .neg ^ (r + 1)) =
      List.replicate (r + 1) (.neg 1) := by
    induction r with
    | zero =>
      rw [pow_one, signedListOfWord_def, FreeMonoid.toList_of, signedListOfLetterList_def]
      rfl
    | succ r ih =>
      rw [pow_succ', signedListOfWord_def, FreeMonoid.toList_mul, FreeMonoid.toList_of,
        List.singleton_append]
      have hcons :
          signedListOfLetterList (Letter3.neg :: (FreeMonoid.of Letter3.neg ^ (r + 1)).toList) 0 =
          .neg 1 :: signedListOfLetterList (FreeMonoid.of Letter3.neg ^ (r + 1)).toList 0 := by
        rw [signedListOfLetterList_def]
        rfl
      rw [hcons, ← signedListOfWord_def, ih, ← List.replicate_succ]
  change signedListOfWord (wordToSeries (FreeMonoid.of Letter3.neg ^ (r + 1))) = _
  rw [wordToSeries_def]
  dsimp only
  rw [signedListOfWord_wordOfSignedList]
  refine List.ext_getElem (by simp [h1]) fun k hk1 _ ↦ ?_
  have hk : k < r + 1 := by
    simp only [h1, List.length_ofFn, List.length_replicate] at hk1
    exact hk1
  simp only [List.getElem_ofFn, Fin.getElem_fin]
  have helem : ∀ m (hm : m < (signedListOfWord (FreeMonoid.of Letter3.neg ^ (r + 1))).length),
      (signedListOfWord (FreeMonoid.of Letter3.neg ^ (r + 1)))[m] = SignedIndex.neg 1 := by
    intro m hm
    have := List.getElem_of_eq h1 hm
    simpa [List.getElem_replicate] using this
  cases k with
  | zero =>
    simp [helem 0 (by simp [h1])]
  | succ k =>
    have hk_lt : k < (signedListOfWord (FreeMonoid.of Letter3.neg ^ (r + 1))).length := by
      simp [h1]; omega
    have hk1_lt : k + 1 < (signedListOfWord (FreeMonoid.of Letter3.neg ^ (r + 1))).length := by
      simp [h1]; omega
    simp [helem (k + 1) hk1_lt, helem k hk_lt]

private lemma multipleHarmonic_succ_cons (N : ℕ) (x : SignedIndex) (s : List SignedIndex) :
    multipleHarmonic (N + 1) (x :: s) =
      multipleHarmonic N (x :: s) +
        (x.sgn ^ (N + 1) / ((N + 1 : ℝ) ^ x.abs)) * multipleHarmonic N s := by
  rw [multipleHarmonic_def, multipleHarmonic_def, multipleHarmonic_def]
  let P : {k : Fin (x :: s).length → Fin (N + 1) // StrictAnti k} → Prop :=
    fun k ↦ (k.1 0 : ℕ) < N
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  congr 1
  · refine Finset.sum_bij (fun k hk ↦ ⟨fun i ↦ ⟨(k.1 i : ℕ),
        Nat.lt_of_le_of_lt (k.2.antitone (Fin.zero_le i)) (Finset.mem_filter.mp hk).2⟩,
      fun i j hij ↦ k.2 hij⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ _ k₂ _ heq
      apply Subtype.ext; funext i
      exact Fin.ext (congrArg (fun g ↦ (g.1 i).1) heq)
    · intro k' _
      refine ⟨⟨fun i ↦ ⟨(k'.1 i : ℕ), Nat.lt_succ_of_lt (k'.1 i).2⟩, fun i j hij ↦ k'.2 hij⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (k'.1 0).2⟩, ?_⟩
      apply Subtype.ext; funext i; exact Fin.ext rfl
    · intro k _; rfl
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ ⟨fun i : Fin s.length ↦ ⟨(k.1 i.succ : ℕ), by
        have hlt : k.1 i.succ < k.1 0 := k.2 (Nat.zero_lt_succ i.1)
        have h0 : (k.1 0 : ℕ) < N + 1 := (k.1 0).2
        omega⟩,
      fun i j hij ↦ k.2 (Fin.succ_lt_succ_iff.mpr hij)⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ hk₁ k₂ hk₂ heq
      have h0_1 : (k₁.1 0 : ℕ) = N := by
        have hlt := (k₁.1 0).2; have hge := Finset.mem_filter.mp hk₁ |>.2; omega
      have h0_2 : (k₂.1 0 : ℕ) = N := by
        have hlt := (k₂.1 0).2; have hge := Finset.mem_filter.mp hk₂ |>.2; omega
      apply Subtype.ext; funext i
      refine Fin.cases (Fin.ext (h0_1.trans h0_2.symm)) (fun j ↦ ?_) i
      exact Fin.ext (congrArg (fun g ↦ (g.1 j).1) heq)
    · intro k' _
      let f : Fin (x :: s).length → Fin (N + 1) :=
        Fin.cases (Fin.last N) fun j ↦ ⟨(k'.1 j : ℕ), Nat.lt_succ_of_lt (k'.1 j).2⟩
      have hf_anti : StrictAnti f := by
        intro i j hij
        revert hij
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · refine Fin.cases (fun h ↦ (lt_irrefl _ h).elim) (fun j' _ ↦ (k'.1 j').2) j
        · refine Fin.cases (fun h ↦ (not_lt_of_ge (Fin.zero_le _) h).elim)
            (fun j' hij' ↦ k'.2 (Fin.succ_lt_succ_iff.mp hij')) j
      refine ⟨⟨f, hf_anti⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [P, f]; simp⟩, ?_⟩
      apply Subtype.ext; funext j; exact Fin.ext rfl
    · intro k hk
      have h0 : (k.1 0 : ℕ) = N := by
        have hlt := (k.1 0).2; have hge := Finset.mem_filter.mp hk |>.2; omega
      simp only [List.length_cons, Fin.prod_univ_succ, h0]
      rfl

private lemma multipleHarmonic_neg_one_cons_replicate_one (N r : ℕ) :
    multipleHarmonic N (.neg 1 :: List.replicate r (.pos 1)) =
      ∑ m ∈ Finset.range N,
        multipleHarmonicUnit m r * (-1 : ℝ) ^ (m + 1) / (m + 1 : ℝ) := by
  induction N with
  | zero =>
    rw [multipleHarmonic_zero_of_ne_nil (List.cons_ne_nil _ _), Finset.range_zero,
      Finset.sum_empty]
  | succ N ih =>
    rw [multipleHarmonic_succ_cons, ih, Finset.sum_range_succ,
      add_comm, multipleHarmonicUnit_eq_multipleHarmonic]
    simp only [SignedIndex.neg_sgn, SignedIndex.neg_abs, PNat.val_ofNat, pow_one]
    ring

private lemma tendsto_multipleHarmonicUnit_div_add_one_zero (r : ℕ) :
    Tendsto (fun m : ℕ ↦ multipleHarmonicUnit m r / (m + 1 : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero (fun m ↦ div_nonneg (multipleHarmonicUnit_nonneg m r) (by positivity))
    (fun m ↦ (multipleHarmonicUnit_div_le_boundedAntitoneSum m r).trans
      (boundedAntitoneSum_le r m)) ?_
  have hsqrt : Tendsto (fun m : ℕ ↦ Real.sqrt ((m : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact tendsto_const_nhds.div_atTop hsqrt

private lemma summable_diff_multipleHarmonicUnit_div_add_one (r : ℕ) :
    Summable (fun m : ℕ ↦
      multipleHarmonicUnit m r / (m + 1 : ℝ) -
        multipleHarmonicUnit (m + 1) r / ((m + 1 : ℕ) + 1 : ℝ)) := by
  cases r with
  | zero =>
    simp_rw [multipleHarmonicUnit_zero_right]
    refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
      (summable_multipleHarmonicUnit_div_pow (by decide : 2 ≤ 2) 0)
    · have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [sub_nonneg]
      exact div_le_div_of_nonneg_left zero_le_one hm1 (by push_cast; linarith)
    · simp only [multipleHarmonicUnit_zero_right]
      push_cast
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2 : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
      rw [div_sub_div _ _ hm1.ne' hm2.ne']
      have hnum : (1 : ℝ) * ((m : ℝ) + 1 + 1) - ((m : ℝ) + 1) * 1 = 1 := by ring
      rw [hnum]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by nlinarith)
  | succ r =>
    refine Summable.of_norm_bounded
      ((summable_multipleHarmonicUnit_div_pow (by decide : 2 ≤ 2) (r + 1)).add
        (summable_multipleHarmonicUnit_div_pow (by decide : 2 ≤ 2) r)) fun m ↦ ?_
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [multipleHarmonicUnit_succ_succ, add_div, sub_add_eq_sub_sub, Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (sub_nonneg.mpr
        (div_le_div_of_nonneg_left (multipleHarmonicUnit_nonneg m (r + 1)) hm1
          (by push_cast; linarith)))]
      push_cast
      rw [div_sub_div _ _ hm1.ne' (by positivity : (m : ℝ) + 1 + 1 ≠ 0)]
      have hnum : multipleHarmonicUnit m (r + 1) * ((m : ℝ) + 1 + 1) -
          ((m : ℝ) + 1) * multipleHarmonicUnit m (r + 1) = multipleHarmonicUnit m (r + 1) := by ring
      rw [hnum]
      exact div_le_div_of_nonneg_left (multipleHarmonicUnit_nonneg m (r + 1)) (by positivity)
        (by nlinarith)
    · push_cast
      rw [div_div,
        abs_of_nonneg (div_nonneg (multipleHarmonicUnit_nonneg m r) (by positivity))]
      exact div_le_div_of_nonneg_left (multipleHarmonicUnit_nonneg m r) (by positivity)
        (by nlinarith)

lemma eulerSum_neg_one_cons_replicate_one (r : ℕ) :
    eulerSum (.neg 1 :: List.replicate r (.pos 1)) =
      (-Real.log 2) ^ (r + 1) / ((r + 1).factorial : ℝ) := by
  let a : ℕ → ℂ := fun n ↦
    if n = 0 then 0 else ((multipleHarmonicUnit (n - 1) r / (n : ℝ) : ℝ) : ℂ)
  have ha0 : Tendsto a atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hshift : (fun m : ℕ ↦ a (m + 1)) =
        fun m : ℕ ↦ ((multipleHarmonicUnit m r / (m + 1 : ℝ) : ℝ) : ℂ) := by
      funext m
      simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [hshift]
    exact (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_multipleHarmonicUnit_div_add_one_zero r)
  have hdiff : Summable (fun n : ℕ ↦ ‖a (n + 1) - a n‖) := by
    rw [← summable_nat_add_iff 1]
    refine (summable_diff_multipleHarmonicUnit_div_add_one r).abs.congr fun m ↦ ?_
    dsimp only [a]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  obtain ⟨lC, hlC⟩ := tendsto_sum_mul_pow_of_summable_diff (x₁ := (-1 : ℂ))
    (by norm_num) (by norm_num) ha0 hdiff
  have hconv : Tendsto (fun N : ℕ ↦ multipleHarmonic N (.neg 1 :: List.replicate r (.pos 1)))
      atTop (𝓝 lC.re) := by
    have hre := (Complex.continuous_re.tendsto lC).comp hlC
    refine hre.congr fun N ↦ ?_
    dsimp only [Function.comp_apply, a]
    rw [multipleHarmonic_neg_one_cons_replicate_one N r, Complex.re_sum]
    refine Finset.sum_bij (fun m _ ↦ m - 1)
      (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
      (fun m₁ hm₁ m₂ hm₂ h ↦ by
        have := (Finset.mem_Icc.mp hm₁).1; have := (Finset.mem_Icc.mp hm₂).1; omega)
      (fun k hk ↦ ⟨k + 1,
        Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
        Nat.add_sub_cancel k 1⟩)
      (fun m hm ↦ ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one, ← Complex.ofReal_one, ← Complex.ofReal_neg,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have heuler_eq : eulerSum (.neg 1 :: List.replicate r (.pos 1)) = lC.re :=
    hconv.limUnder_eq
  let f : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else multipleHarmonicUnit (n - 1) r * (-1 : ℝ) ^ n / (n : ℝ)
  have hf_sum : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, f i) atTop
      (𝓝 (eulerSum (.neg 1 :: List.replicate r (.pos 1)))) := by
    rw [heuler_eq, ← tendsto_add_atTop_iff_nat 1]
    refine hconv.congr fun N ↦ ?_
    rw [Finset.sum_range_succ', multipleHarmonic_neg_one_cons_replicate_one N r]
    simp only [f, ↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hf_sum
  have hpoly : Tendsto (fun t : ℝ ↦ (-Real.log (1 + t)) ^ (r + 1) / ((r + 1).factorial : ℝ))
      (𝓝[<] 1) (𝓝 ((-Real.log 2) ^ (r + 1) / ((r + 1).factorial : ℝ))) := by
    have hcont : ContinuousAt
        (fun t : ℝ ↦ (-Real.log (1 + t)) ^ (r + 1) / ((r + 1).factorial : ℝ)) 1 := by
      refine ((((Real.continuousAt_log (by norm_num : (1 : ℝ) + 1 ≠ 0)).comp
        (continuous_const.add continuous_id).continuousAt).neg).pow (r + 1)).div_const _
    simpa only [one_add_one_eq_two] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev_eq : (fun t : ℝ ↦ ∑' n : ℕ, f n * t ^ n) =ᶠ[𝓝[<] 1]
      fun t : ℝ ↦ (-Real.log (1 + t)) ^ (r + 1) / ((r + 1).factorial : ℝ) := by
    rw [eventuallyEq_nhdsWithin_iff]
    refine Filter.mem_of_superset
      (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
      fun t ht hlt ↦ ?_
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := hlt
    have htsum_shift : (∑' n : ℕ, f n * t ^ n) =
        ∑' m : ℕ, (multipleHarmonicUnit m r * (-1 : ℝ) ^ (m + 1) / (m + 1 : ℝ)) * t ^ (m + 1) := by
      have hsumm_m : Summable fun m : ℕ ↦
          (multipleHarmonicUnit m r * (-1 : ℝ) ^ (m + 1) / (m + 1 : ℝ)) * t ^ (m + 1) := by
        have hz : ‖(-t : ℂ)‖ < 1 := by
          rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0.le]; exact ht1
        have hs := (summable_norm_multipleHarmonicUnit_mul_pow_div_pow
          (Or.inr ⟨le_rfl, hz⟩) r).of_norm
        refine Summable.of_norm_bounded (hs.norm) fun m ↦ ?_
        have hterm : ‖(multipleHarmonicUnit m r : ℂ) * (-t : ℂ) ^ (m + 1) / ((m + 1 : ℂ) ^ 1)‖ =
            ‖(multipleHarmonicUnit m r * (-1 : ℝ) ^ (m + 1) / (m + 1 : ℝ)) * t ^ (m + 1)‖ := by
          have hc : (multipleHarmonicUnit m r : ℂ) * (-t : ℂ) ^ (m + 1) / ((m + 1 : ℂ) ^ 1) =
              (((multipleHarmonicUnit m r * (-1 : ℝ) ^ (m + 1) / (m + 1 : ℝ)) *
                t ^ (m + 1) : ℝ) : ℂ) := by
            push_cast; rw [pow_one]; ring
          rw [hc, Complex.norm_real]
        rw [hterm]
      have hsumm_n : Summable fun n : ℕ ↦ f n * t ^ n := by
        rw [← summable_nat_add_iff 1]
        refine hsumm_m.congr fun m ↦ ?_
        simp only [f, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          Nat.cast_add, Nat.cast_one]
      rw [hsumm_n.tsum_eq_zero_add]
      simp only [f, ↓reduceIte, zero_mul, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [htsum_shift]
    have hz : ‖(-t : ℂ)‖ < 1 := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0.le]; exact ht1
    have hC := multiplePolylog_replicate_one (r + 1) hz
    rw [List.replicate_succ, multiplePolylog_cons_replicate_one (Or.inr ⟨le_rfl, hz⟩) r] at hC
    have hlog : Complex.log (1 - (-t : ℂ)) = (Real.log (1 + t) : ℂ) := by
      rw [sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.ofReal_log (by linarith)]
    rw [hlog] at hC
    have hcast_sum :
        (∑' m : ℕ, (multipleHarmonicUnit m r : ℂ) * (-t : ℂ) ^ (m + 1) / ((m + 1 : ℂ) ^ 1)) =
        ((∑' m : ℕ, (multipleHarmonicUnit m r * (-1 : ℝ) ^ (m + 1) / (m + 1 : ℝ)) *
          t ^ (m + 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun m ↦ ?_
      push_cast; rw [pow_one]; ring
    rw [hcast_sum] at hC
    have hcast_rhs : (-((Real.log (1 + t) : ℂ))) ^ (r + 1) / ((r + 1).factorial : ℂ) =
        (((-Real.log (1 + t)) ^ (r + 1) / ((r + 1).factorial : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast_rhs] at hC
    exact Complex.ofReal_injective hC
  exact tendsto_nhds_unique (habel.congr' hev_eq) hpoly

/-- **Proposition 3.17** (`prop:SMTV2d=0`, `main.tex` line 894, regularized value):
$T_{\shuffle}(\{1\}^\ell) = \frac{(\log 2 / 2)^\ell}{\ell!}$ for all $\ell \in \mathbb{N}$
(noting $\zeta_{\shuffle}(1) = 0$ in our regularization convention). -/
theorem regMultipleT_shuffle_replicate_one (ℓ : ℕ) :
    regMultipleT .shuffle (List.replicate ℓ 1) =
      ((Real.log 2 / 2) ^ ℓ) / (ℓ.factorial : ℝ) := by
  let e : (Fin (List.replicate ℓ (1 : ℕ+)).length → Bool) ≃ (Fin ℓ → Bool) :=
    Equiv.piCongrLeft' (fun _ ↦ Bool) (finCongr List.length_replicate)
  have hsum_eq :
      (∑ σ : Fin (List.replicate ℓ (1 : ℕ+)).length → Bool,
        ((tSignWeight σ : ℚ) : ℝ) *
          eulerReg .shuffle (signedListOfSigns (List.replicate ℓ (1 : ℕ+)) σ)) =
      ∑ σ : Fin ℓ → Bool,
        ((tSignWeight σ : ℚ) : ℝ) *
          eulerReg .shuffle (signedListOfSigns (List.replicate ℓ (1 : ℕ+)) (repOneSigns σ)) := by
    refine Fintype.sum_equiv e _ _ fun σ ↦ ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · congr 1
      rw [tSignWeight_def, tSignWeight_def]
      refine Fintype.prod_equiv (finCongr List.length_replicate) _ _ fun i ↦ ?_
      simp only [e, Equiv.piCongrLeft'_apply, finCongr_apply, Fin.val_cast,
        List.length_replicate]
      rw [show (finCongr List.length_replicate).symm (Fin.cast List.length_replicate i) = i from
        Fin.ext rfl]
    · congr 1
  rw [regMultipleT_def, hsum_eq, List.length_replicate]
  simp_rw [← Rat.smul_def, eulerReg_def, eulerShuffleReg_def,
    wordToIntegral_signedListOfSigns_replicate_one, ← map_smul]
  rw [← map_sum, ← map_sum, sum_tSignWeight_integralWordOfSigns, regLeftProj3_yPosMinusNeg_pow,
    map_smul, eulerSumLin_single, Rat.cast_one, one_mul, Rat.smul_def,
    Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
  cases ℓ with
  | zero =>
    simp [eulerSumWord_def, wordToSeries_def, signedListOfWord_def, signedListOfLetterList_def]
  | succ r =>
    rw [eulerSumWord_def, wordToSeries_neg_pow_succ r, eulerSum_neg_one_cons_replicate_one r]
    have hneg : (-1 : ℝ) ^ (r + 1) * (-Real.log 2) ^ (r + 1) = (Real.log 2) ^ (r + 1) := by
      rw [← mul_pow, neg_one_mul, neg_neg]
    have hnum : (1 / (2 : ℝ) ^ (r + 1)) * ((-1 : ℝ) ^ (r + 1) * (-Real.log 2) ^ (r + 1)) =
        (Real.log 2 / 2) ^ (r + 1) := by
      rw [hneg, div_pow, one_div, div_eq_mul_inv, mul_comm]
    calc (1 / (2 : ℝ) ^ (r + 1)) *
          ((-1 : ℝ) ^ (r + 1) * ((-Real.log 2) ^ (r + 1) / ((r + 1).factorial : ℝ)))
        = ((1 / (2 : ℝ) ^ (r + 1)) * ((-1 : ℝ) ^ (r + 1) * (-Real.log 2) ^ (r + 1))) /
            ((r + 1).factorial : ℝ) := by ring
      _ = ((Real.log 2 / 2) ^ (r + 1)) / ((r + 1).factorial : ℝ) := by rw [hnum]

/-- **Proposition 3.17** (`prop:SMTV2d=0`, `main.tex` lines 878--883):
$T_{\shuffle}^{\mathcal{S}}(\{1\}^{2d}) = 0$ for all $d \ge 1$. -/
theorem symmetricMultipleT_shuffle_replicate_two_mul (d : ℕ) (hd : 1 ≤ d) :
    symmetricMultipleT .shuffle (List.replicate (2 * d) 1) = 0 := by
  rw [symmetricMultipleT_def, List.length_replicate, ite_eq_left (even_two_mul d)]
  have htake : ∀ i ∈ Finset.range (2 * d + 1),
      (List.replicate (2 * d) (1 : ℕ+)).take i = List.replicate i 1 := by
    intro i hi
    rw [List.take_replicate, Nat.min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  have hdrop : ∀ i ∈ Finset.range (2 * d + 1),
      (List.replicate (2 * d) (1 : ℕ+)).drop i = List.replicate (2 * d - i) 1 := by
    intro i _
    rw [List.drop_replicate]
  have hterm : ∀ i ∈ Finset.range (2 * d + 1),
      ((-1 : ℝ) ^ (((List.replicate (2 * d) (1 : ℕ+)).take i).map PNat.val).sum) *
        regMultipleT .shuffle ((List.replicate (2 * d) (1 : ℕ+)).take i).reverse *
        regMultipleT .shuffle ((List.replicate (2 * d) (1 : ℕ+)).drop i) =
      (((Real.log 2 / 2) ^ (2 * d)) / ((2 * d).factorial : ℝ)) *
        ((-1 : ℝ) ^ i * ((2 * d).choose i : ℝ)) := by
    intro i hi
    have hi_le : i ≤ 2 * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [htake i hi, hdrop i hi, List.reverse_replicate, regMultipleT_shuffle_replicate_one,
      regMultipleT_shuffle_replicate_one]
    have hsum : ((List.replicate i (1 : ℕ+)).map PNat.val).sum = i := by simp
    rw [hsum]
    have hchoose : ((2 * d).choose i : ℝ) * (i.factorial : ℝ) * ((2 * d - i).factorial : ℝ) =
        ((2 * d).factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi_le
    have hfac1 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hfac2 : ((2 * d - i).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * d - i))
    have hfac3 : ((2 * d).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * d))
    have hch : (((2 * d).choose i : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hi_le).ne'
    have hpow : (Real.log 2 / 2) ^ i * (Real.log 2 / 2) ^ (2 * d - i) =
        (Real.log 2 / 2) ^ (2 * d) := by
      rw [← pow_add, Nat.add_sub_cancel' hi_le]
    have hsimp : (-1 : ℝ) ^ i * (((Real.log 2 / 2) ^ i) / (i.factorial : ℝ)) *
        (((Real.log 2 / 2) ^ (2 * d - i)) / ((2 * d - i).factorial : ℝ)) =
        ((-1 : ℝ) ^ i * ((Real.log 2 / 2) ^ (2 * d))) /
          ((i.factorial : ℝ) * ((2 * d - i).factorial : ℝ)) := by
      calc (-1 : ℝ) ^ i * (((Real.log 2 / 2) ^ i) / (i.factorial : ℝ)) *
            (((Real.log 2 / 2) ^ (2 * d - i)) / ((2 * d - i).factorial : ℝ))
          = ((-1 : ℝ) ^ i * ((Real.log 2 / 2) ^ i * (Real.log 2 / 2) ^ (2 * d - i))) /
              ((i.factorial : ℝ) * ((2 * d - i).factorial : ℝ)) := by ring
        _ = ((-1 : ℝ) ^ i * ((Real.log 2 / 2) ^ (2 * d))) /
              ((i.factorial : ℝ) * ((2 * d - i).factorial : ℝ)) := by rw [hpow]
    rw [hsimp, ← hchoose]
    field_simp [hfac1, hfac2, hfac3, hch]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have halt : (∑ i ∈ Finset.range (2 * d + 1), (-1 : ℝ) ^ i * ((2 * d).choose i : ℝ)) = 0 := by
    have hZ := Int.alternating_sum_range_choose (n := 2 * d)
    rw [ite_eq_right (by omega : 2 * d ≠ 0)] at hZ
    have hcast := congrArg (Int.cast : ℤ → ℝ) hZ
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, Int.cast_zero] using hcast
  rw [halt, mul_zero]

end RepeatedUnitSymmetricMTV

end Papers.arxiv_2403_18075
