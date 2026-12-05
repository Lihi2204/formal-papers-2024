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

public import Papers.arxiv_2403_18075.FESBasisCert

/-!
# Sound Relation Descriptors and Matrix Equation Verification for FES Certificates

This module defines the homogeneous relation descriptors (`BaseRelDesc`, `RelDesc`, `EqDesc`),
generator-row scaling checks (`checkGenRow`), row verification (`checkEqIdx`), and matrix-vector
verification (`dotRowX`, `checkAXIdx`) over pure-`ℤ` balanced trees, together with their soundness
proofs in `KanekoZagierRing`.
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta

section IntegerCertificateRelations

/-- Decidable check that a `List Letter3` represents a word in $\mathfrak{T}_1^1$. -/
def isUnsignedList (l : List Letter3) : Bool :=
  (l == [] || l.getLast? != some .zero) && l.all (· != .neg)

/-- Decidable check that a `List Letter3` represents a word in $\mathfrak{T}_2^1$. -/
def isAdmissibleTailList (l : List Letter3) : Bool :=
  l == [] || l.getLast? != some .zero

private lemma isAdmissibleTailWord_of_bool {l : List Letter3}
    (hl : isAdmissibleTailList l = true) : IsAdmissibleTailWord (FreeMonoid.ofList l) := by
  by_cases hemp : l = []
  · subst hemp; left; rfl
  · dsimp only [isAdmissibleTailList] at hl
    rw [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hl
    right
    refine ⟨?_, by simpa using hemp⟩
    simpa [FreeMonoid.toList_ofList] using hl.resolve_left hemp

private lemma isUnsignedWord_of_bool {l : List Letter3} (hl : isUnsignedList l = true) :
    IsUnsignedWord (FreeMonoid.ofList l) := by
  dsimp only [isUnsignedList] at hl
  rw [Bool.and_eq_true, List.all_eq_true] at hl
  refine ⟨isAdmissibleTailWord_of_bool hl.1, fun c hc ↦ ?_⟩
  rw [FreeMonoid.toList_ofList] at hc
  simpa using hl.2 c hc

/-- Boolean sign test for `SignedIndex`. -/
def isPosSign : SignedIndex → Bool
  | .pos _ => true
  | .neg _ => false

/-- Stateful list-level conversion corresponding to `wordToSeries`. -/
def toSeriesSignedAux : Bool → List SignedIndex → List SignedIndex
  | _, [] => []
  | prevPos, x :: xs =>
      let curPos := isPosSign x
      let sigPos := curPos == prevPos
      let a : ℕ+ := match x with | .pos y => y | .neg y => y
      (if sigPos then .pos a else .neg a) :: toSeriesSignedAux curPos xs

/-- Fast list-level integral-to-series signed conversion matching `wordToSeries`. -/
def signedListToSeries (lw : List Letter3) : List SignedIndex :=
  toSeriesSignedAux true (signedListOfLetterList lw 0)

/-- Letter block $\mathtt{y}_0^{a-1}\mathtt{y}_{\pm 1}$ for a signed index. -/
def blockOfSigned : SignedIndex → List Letter3
  | .pos a => List.replicate (a.1 - 1) .zero ++ [.pos]
  | .neg a => List.replicate (a.1 - 1) .zero ++ [.neg]

private lemma toSeriesSignedAux_cons (prevPos : Bool) (x : SignedIndex) (xs : List SignedIndex) :
    toSeriesSignedAux prevPos (x :: xs) =
      (if isPosSign x == prevPos then .pos (match x with | .pos y => y | .neg y => y)
       else .neg (match x with | .pos y => y | .neg y => y)) ::
        toSeriesSignedAux (isPosSign x) xs := rfl

private lemma toSeriesSignedAux_eq (prevPos : Bool) (s : List SignedIndex) :
    toSeriesSignedAux prevPos s = List.ofFn fun j : Fin s.length ↦
      let sgnJ : ℤ := match s[j] with | .pos _ => 1 | .neg _ => -1
      let prev : ℤ := if hj : 0 < j.1 then
        match s[j.1 - 1] with | .pos _ => 1 | .neg _ => -1
      else if prevPos then 1 else -1
      let σ : ℤ := sgnJ * prev
      let a : ℕ+ := match s[j] with | .pos x => x | .neg x => x
      if σ = -1 then .neg a else .pos a := by
  induction s generalizing prevPos with
  | nil => simp [toSeriesSignedAux]
  | cons x xs ih =>
    rw [toSeriesSignedAux_cons, ih (isPosSign x), List.ofFn_succ]
    congr 1
    · cases x <;> cases prevPos <;> simp [isPosSign]
    · apply congrArg List.ofFn
      funext j
      cases x <;> rcases j with ⟨_ | k, hk⟩ <;> simp [isPosSign]

private lemma toSeriesSignedAux_true_eq (s : List SignedIndex) :
    toSeriesSignedAux true s = List.ofFn fun j : Fin s.length ↦
      let sgnJ : ℤ := match s[j] with | .pos _ => 1 | .neg _ => -1
      let σ : ℤ := if hj : 0 < j.1 then
        sgnJ * (match s[j.1 - 1] with | .pos _ => 1 | .neg _ => -1) else sgnJ
      let a : ℕ+ := match s[j] with | .pos x => x | .neg x => x
      if σ = -1 then .neg a else .pos a := by
  rw [toSeriesSignedAux_eq]
  apply congrArg List.ofFn
  funext j
  by_cases hj : 0 < j.1 <;> simp [hj]

private lemma signedListToSeries_eq (lw : List Letter3) :
    signedListToSeries lw = signedListOfWord (wordToSeries (FreeMonoid.ofList lw)) := by
  have hs : signedListOfLetterList lw 0 = signedListOfWord (FreeMonoid.ofList lw) := by
    rw [signedListOfWord_def, FreeMonoid.toList_ofList]
  rw [signedListToSeries, hs, toSeriesSignedAux_true_eq, wordToSeries_def,
    signedListOfWord_wordOfSignedList]; rfl

private lemma wordOfSignedList_flatten (s : List SignedIndex) :
    FreeMonoid.ofList ((s.map blockOfSigned).flatten) = wordOfSignedList s := rfl

/-- Atomic relation descriptor verified for `BaseRelDesc.toIntExpr = 0` in `KanekoZagierRing`. -/
inductive BaseRelDesc : Type
  | singlePos : ℕ+ → BaseRelDesc
  | singleNegEven : ℕ+ → BaseRelDesc
  | depthTwoOne : ℕ → BaseRelDesc
  | rev : List SignedIndex → BaseRelDesc
  | stufflePos : ℕ+ → List SignedIndex → BaseRelDesc
  | linShuffle : List Letter3 → List Letter3 → BaseRelDesc
  deriving DecidableEq

/-- Compound relation descriptor, either atomic or lifted by one stuffle factor. -/
inductive RelDesc : Type
  | base : BaseRelDesc → RelDesc
  | lift : BaseRelDesc → List SignedIndex → RelDesc
  deriving DecidableEq

/-- Equation descriptor for row `r` of matrix `A`: either a generator row or a relation row. -/
inductive EqDesc : Type
  | rel : RelDesc → EqDesc
  | gen : ℕ → EqDesc
  deriving DecidableEq

/-- Side-condition check for `BaseRelDesc`. -/
def BaseRelDesc.wf : BaseRelDesc → Bool
  | .depthTwoOne w => w == 2 || w == 3 || w == 4 || w == 5 || w == 6
  | .linShuffle lu lv => isUnsignedList lu && isAdmissibleTailList lv
  | _ => true

/-- Side-condition check for `RelDesc`. -/
def RelDesc.wf : RelDesc → Bool
  | .base b => b.wf
  | .lift b _ => b.wf

/-- Expands a `BaseRelDesc` to its homogeneous `IntExpr`. -/
def BaseRelDesc.toIntExpr : BaseRelDesc → IntExpr
  | .singlePos a => [(1, [.pos a])]
  | .singleNegEven k => [(1, [.neg (2 * k)])]
  | .depthTwoOne w => match w with
      | 2 => [(1, [.pos 1, .pos 1])]
      | 3 => [(1, [.pos 2, .pos 1]), (2, [.neg 3])]
      | 4 => [(1, [.pos 3, .pos 1])]
      | 5 => [(3, [.pos 4, .pos 1]), (8, [.neg 5])]
      | 6 => [(1, [.pos 5, .pos 1])]
      | _ => []
  | .rev s =>
      let sgn : ℤ := if (SignedIndex.weight s + signedNegCount s) % 2 == 0 then -1 else 1
      [(1, s.reverse), (sgn, s)]
  | .stufflePos a v => intStuffleMul [(1, [.pos a])] [(1, v)]
  | .linShuffle lu lv =>
      let w₁ := lu.length
      let tauPrefix := ((signedListOfLetterList lu 0).reverse.map blockOfSigned).flatten
      let sgn : ℤ := if w₁ % 2 == 0 then -1 else 1
      ((listShuffle3Fuel (lu.length + lv.length) lu lv).map
        fun lw ↦ (1, signedListToSeries lw)) ++
        [(sgn, signedListToSeries (tauPrefix ++ lv))]

/-- Expands a `RelDesc` to its homogeneous `IntExpr`. -/
def RelDesc.toIntExpr : RelDesc → IntExpr
  | .base b => b.toIntExpr
  | .lift b v => intStuffleMul b.toIntExpr [(1, v)]

private lemma finiteEulerSum_pos_pair_eq (a b : ℕ+) :
    finiteEulerSum [.pos a, .pos b] = finiteMultipleZeta ![(b : ℕ), (a : ℕ)] := by
  have hmap : finiteEulerSum [.pos a, .pos b] =
      finiteEulerSum ([a, b].map SignedIndex.pos) := rfl
  rw [hmap, finiteEulerSum_map_pos_eq_finiteMultipleZetaList]
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, finiteMultipleZetaList_pair]

private lemma depthTwo_even_vanish (w : ℕ+) (hw : 2 ≤ (w : ℕ)) (ke : ℕ)
    (hke : (w : ℕ) = 2 * ke) :
    finiteEulerSum [.pos (⟨(w : ℕ) - 1, by omega⟩ : ℕ+), .pos 1] = 0 := by
  have h1 : finiteEulerSum [.pos (⟨(w : ℕ) - 1, by omega⟩ : ℕ+), .pos 1] =
      finiteMultipleZeta ![1, (w : ℕ) - 1] :=
    finiteEulerSum_pos_pair_eq (⟨(w : ℕ) - 1, by omega⟩ : ℕ+) 1
  rw [h1, finiteMultipleZeta_one_sub_one hw, hke,
    bernoulliKanekoZagier_two_mul (by omega), mul_zero]

lemma baseRelDesc_eval {b : BaseRelDesc} (hwf : b.wf = true) :
    intExprEval b.toIntExpr = 0 := by
  cases b with
  | singlePos a =>
    dsimp only [BaseRelDesc.toIntExpr]
    rw [intExprEval_cons, intExprEval_nil, add_zero, Int.cast_one, one_smul,
      finiteEulerSum_singleton_pos]
  | singleNegEven k =>
    dsimp only [BaseRelDesc.toIntExpr]
    rw [intExprEval_cons, intExprEval_nil, add_zero, Int.cast_one, one_smul]
    have heq : ((2 * k : ℕ+) : ℕ) = 2 * (k : ℕ) := rfl
    have h2k : 2 ≤ ((2 * k : ℕ+) : ℕ) := by rw [heq]; have := k.pos; omega
    rw [finiteEulerSum_singleton_neg_of_two_le h2k, heq,
      bernoulliKanekoZagier_two_mul k.pos, smul_zero]
  | depthTwoOne w =>
    simp only [BaseRelDesc.wf, Bool.or_eq_true, beq_iff_eq] at hwf
    rcases hwf with (((rfl | rfl) | rfl) | rfl) | rfl
    · change intExprEval [(1, [.pos 1, .pos 1])] = 0
      rw [intExprEval_cons, intExprEval_nil, add_zero, Int.cast_one, one_smul]
      exact depthTwo_even_vanish 2 le_rfl 1 rfl
    · have h21 : finiteEulerSum [.pos 2, .pos 1] = (3 : ℚ) • bernoulliKanekoZagier 3 := by
        rw [finiteEulerSum_pos_pair_eq]
        have h12 : (finiteMultipleZeta ![1, 2] : KanekoZagierRing) =
            (3 : KanekoZagierRing) * bernoulliKanekoZagier 3 := by
          simpa using finiteMultipleZeta_one_sub_one (n := 3) (by decide)
        change finiteMultipleZeta ![1, 2] = _
        rw [h12, Algebra.smul_def, map_ofNat]
      have hn3 : finiteEulerSum [.neg 3] = (-3 / 2 : ℚ) • bernoulliKanekoZagier 3 := by
        rw [finiteEulerSum_singleton_neg_of_two_le (s := 3) (by decide)]
        norm_num
      change intExprEval [(1, [.pos 2, .pos 1]), (2, [.neg 3])] = 0
      rw [intExprEval_cons, intExprEval_cons, intExprEval_nil, add_zero, h21, hn3]
      norm_num; module
    · change intExprEval [(1, [.pos 3, .pos 1])] = 0
      rw [intExprEval_cons, intExprEval_nil, add_zero, Int.cast_one, one_smul]
      exact depthTwo_even_vanish 4 (by decide) 2 rfl
    · have h41 : finiteEulerSum [.pos 4, .pos 1] = (5 : ℚ) • bernoulliKanekoZagier 5 := by
        rw [finiteEulerSum_pos_pair_eq]
        have h14 : (finiteMultipleZeta ![1, 4] : KanekoZagierRing) =
            (5 : KanekoZagierRing) * bernoulliKanekoZagier 5 := by
          simpa using finiteMultipleZeta_one_sub_one (n := 5) (by decide)
        change finiteMultipleZeta ![1, 4] = _
        rw [h14, Algebra.smul_def, map_ofNat]
      have hn5 : finiteEulerSum [.neg 5] = (-15 / 8 : ℚ) • bernoulliKanekoZagier 5 := by
        rw [finiteEulerSum_singleton_neg_of_two_le (s := 5) (by decide)]
        norm_num
      change intExprEval [(3, [.pos 4, .pos 1]), (8, [.neg 5])] = 0
      rw [intExprEval_cons, intExprEval_cons, intExprEval_nil, add_zero, h41, hn5]
      norm_num; module
    · change intExprEval [(1, [.pos 5, .pos 1])] = 0
      rw [intExprEval_cons, intExprEval_nil, add_zero, Int.cast_one, one_smul]
      exact depthTwo_even_vanish 6 (by decide) 3 rfl
  | rev s =>
    dsimp only [BaseRelDesc.toIntExpr]
    rw [intExprEval_cons, intExprEval_cons, intExprEval_nil, add_zero, Int.cast_one, one_smul,
      finiteEulerSum_reverse]
    split_ifs with hev
    · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hev)
      rw [hk, (even_two_mul k).neg_one_pow]; simp
    · have hmod : (SignedIndex.weight s + signedNegCount s) % 2 = 1 := by
        have := Nat.mod_two_eq_zero_or_one (SignedIndex.weight s + signedNegCount s); aesop
      obtain ⟨k, hk⟩ := Nat.odd_iff.mpr hmod
      rw [hk, pow_add, pow_mul]; norm_num
  | stufflePos a v =>
    simp only [BaseRelDesc.toIntExpr, intExprEval_intStuffleMul, intExprEval_cons,
      intExprEval_nil, add_zero, finiteEulerSum_singleton_pos, smul_zero, zero_mul]
  | linShuffle lu lv =>
    dsimp only [BaseRelDesc.wf] at hwf
    rw [Bool.and_eq_true] at hwf
    have hu := isUnsignedWord_of_bool hwf.1
    have hv := isAdmissibleTailWord_of_bool hwf.2
    have hid := finiteEulerSum_shuffle_eq_tauRev hu hv
    dsimp only [BaseRelDesc.toIntExpr]
    rw [intExprEval_eq_stuffleEval, List.map_append, stuffleEval_append,
      List.map_map, Function.comp_def]
    simp only [List.map_cons, List.map_nil, Int.cast_one]
    rw [listShuffle3Fuel_eq _ _ _ le_rfl]
    have hsingle : ∀ (z : Word3) (c : ℚ),
        finiteEulerSumLin (MonoidAlgebra.single z c) = c • finiteEulerSumWord z := by
      intro z c; rw [finiteEulerSumLin_def]; exact Finsupp.sum_single_index (zero_smul _ _)
    have hlhs : finiteEulerSumLin (algShuffle3 (MonoidAlgebra.single (FreeMonoid.ofList lu) 1)
        (MonoidAlgebra.single (FreeMonoid.ofList lv) 1)) =
        stuffleEval ((listShuffle3 lu lv).map fun lw ↦ (1, signedListToSeries lw)) := by
      have ha : algShuffle3 (MonoidAlgebra.single (FreeMonoid.ofList lu) 1)
          (MonoidAlgebra.single (FreeMonoid.ofList lv) 1) =
          ((listShuffle3 lu lv).map fun lw ↦
            MonoidAlgebra.single (FreeMonoid.ofList lw) (1 : ℚ)).sum := by
        rw [algShuffle3_def]
        erw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
        simp only [one_mul, wordShuffle3_def, List.map_map, Function.comp_def]
      rw [ha, stuffleEval_def]
      induction (listShuffle3 lu lv) with
      | nil => simp [finiteEulerSumLin_def]
      | cons lw lws ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [finiteEulerSumLin_def, map_add]
        have hadd :
            ((MonoidAlgebra.coeffAddEquiv (MonoidAlgebra.single (FreeMonoid.ofList lw) (1 : ℚ)) +
                MonoidAlgebra.coeffAddEquiv
                  (List.map (fun lw ↦ MonoidAlgebra.single (FreeMonoid.ofList lw) (1 : ℚ))
                    lws).sum).sum
              (fun w c ↦ c • finiteEulerSumWord w)) =
            (MonoidAlgebra.coeffAddEquiv
                (MonoidAlgebra.single (FreeMonoid.ofList lw) (1 : ℚ))).sum
                (fun w c ↦ c • finiteEulerSumWord w) +
              (MonoidAlgebra.coeffAddEquiv
                  (List.map (fun lw ↦ MonoidAlgebra.single (FreeMonoid.ofList lw) (1 : ℚ))
                    lws).sum).sum
                (fun w c ↦ c • finiteEulerSumWord w) :=
          Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)
        rw [hadd, ← finiteEulerSumLin_def, ← finiteEulerSumLin_def, hsingle, ih,
          finiteEulerSumWord_def, signedListToSeries_eq]
    have hwt : SignedIndex.weight (signedListOfWord (FreeMonoid.ofList lu)) = lu.length := by
      rw [← wordWeight_wordOfSignedList, wordOfSignedList_signedListOfWord hu.1,
        wordWeight_def, FreeMonoid.toList_ofList]
    have hrhs : finiteEulerSumLin (tauRev (MonoidAlgebra.single (FreeMonoid.ofList lu) 1) *
        MonoidAlgebra.single (FreeMonoid.ofList lv) 1) =
        ((-1 : ℚ) ^ lu.length) • finiteEulerSum (signedListToSeries
          (((signedListOfLetterList lu 0).reverse.map blockOfSigned).flatten ++ lv)) := by
      have htr : tauRev (MonoidAlgebra.single (FreeMonoid.ofList lu) 1) =
          tauRevWord (FreeMonoid.ofList lu) := by
        rw [tauRev_def]; erw [Finsupp.sum_single_index (by simp)]; simp
      rw [htr, tauRevWord_def, MonoidAlgebra.single_mul_single, mul_one, hwt, hsingle,
        finiteEulerSumWord_def, signedListToSeries_eq, FreeMonoid.ofList_append,
        wordOfSignedList_flatten]; rfl
    rw [← hlhs, hid, hrhs, stuffleEval_def, List.map_singleton, List.sum_singleton]
    split_ifs with hev
    · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hev)
      rw [hk, (even_two_mul k).neg_one_pow]; simp
    · have hmod : lu.length % 2 = 1 := by
        have := Nat.mod_two_eq_zero_or_one lu.length; aesop
      obtain ⟨k, hk⟩ := Nat.odd_iff.mpr hmod
      rw [hk, pow_add, pow_mul]; norm_num

lemma relDesc_eval {r : RelDesc} (hwf : r.wf = true) :
    intExprEval r.toIntExpr = 0 := by
  cases r with
  | base b => exact baseRelDesc_eval hwf
  | lift b v =>
    rw [RelDesc.toIntExpr, intExprEval_intStuffleMul, baseRelDesc_eval hwf, zero_mul]

/-- Positive integer scaling factors clearing denominators on `fesGens w`. -/
def genScale (w k : ℕ) : ℤ :=
  match w, k with
  | 1, 0 => 2
  | 2, 0 => 4
  | 3, 0 => 8 | 3, 1 => 3
  | 4, 0 => 16 | 4, 1 => 3 | 4, 2 => 1
  | 5, 0 => 32 | 5, 1 => 6 | 5, 2 => 15 | 5, 3 => 1 | 5, 4 => 1
  | 6, 0 => 64 | 6, 1 => 12 | 6, 2 => 9 | 6, 3 => 15
  | 6, 4 => 1 | 6, 5 => 1 | 6, 6 => 1 | 6, 7 => 1
  | _, _ => 0

/-- Checks that `target` represents `genScale w k • (fesGens w)[k]`. -/
def checkGenRow (sTree : BinTree (List SignedIndex)) (cTree : BinTree (ℕ × ℕ))
    (D H N w k : ℕ) (target : IntRow) : Bool :=
  let z1p : IntExpr := [(1, [.neg 1])]
  let e2p := dedupIntExpr (intStuffleMul z1p z1p)
  let e3p := dedupIntExpr (intStuffleMul z1p e2p)
  if w = 1 then
    if k = 0 then intExprToRow sTree cTree D H N [(-1, [.neg 1])] == some target else false
  else if w = 2 then
    if k = 0 then intExprToRow sTree cTree D H N (intStuffleMul z1p z1p) == some target
    else false
  else if w = 3 then
    if k = 0 then
      intExprToRow sTree cTree D H N (intStuffleMul [(-1, [.neg 1])] e2p) == some target
    else if k = 1 then intExprToRow sTree cTree D H N [(-2, [.neg 3])] == some target
    else false
  else if w = 4 then
    if k = 0 then rowStuffleDecomp sTree cTree D H N e2p e2p == some target
    else if k = 1 then
      intExprToRow sTree cTree D H N (intStuffleMul z1p [(1, [.neg 3])]) == some target
    else if k = 2 then intExprToRow sTree cTree D H N [(1, [.pos 1, .neg 3])] == some target
    else false
  else if w = 5 then
    let e3m := dedupIntExpr (intStuffleMul [(-1, [.neg 1])] e2p)
    if k = 0 then rowStuffleDecomp sTree cTree D H N e2p e3m == some target
    else if k = 1 then
      intExprToRow sTree cTree D H N (intStuffleMul [(-1, [.neg 3])] e2p) == some target
    else if k = 2 then intExprToRow sTree cTree D H N [(-8, [.neg 5])] == some target
    else if k = 3 then
      intExprToRow sTree cTree D H N [(1, [.neg 1, .pos 2, .pos 2])] == some target
    else if k = 4 then
      intExprToRow sTree cTree D H N [(1, [.neg 1, .neg 2, .pos 2])] == some target
    else false
  else if w = 6 then
    if k = 0 then rowStuffleDecomp sTree cTree D H N e3p e3p == some target
    else if k = 1 then rowStuffleDecomp sTree cTree D H N e3p [(1, [.neg 3])] == some target
    else if k = 2 then
      intExprToRow sTree cTree D H N (intStuffleMul [(2, [.neg 3])] [(2, [.neg 3])]) == some target
    else if k = 3 then
      intExprToRow sTree cTree D H N (intStuffleMul [(4, [.neg 1])] [(1, [.neg 5])]) == some target
    else if k = 4 then
      intExprToRow sTree cTree D H N [(1, [.neg 1, .pos 1, .pos 2, .pos 2])] == some target
    else if k = 5 then
      intExprToRow sTree cTree D H N [(1, [.neg 1, .pos 2, .pos 2, .pos 1])] == some target
    else if k = 6 then
      intExprToRow sTree cTree D H N [(1, [.neg 1, .pos 2, .pos 1, .pos 2])] == some target
    else if k = 7 then
      intExprToRow sTree cTree D H N
        [(1, [.neg 1, .pos 1, .pos 1, .pos 1, .pos 2])] == some target
    else false
  else false

private lemma intExprEval_z1p : intExprEval [(1, [.neg 1])] = (-2 : ℚ) • fermatQuotientTwo := by
  rw [intExprEval_cons, intExprEval_nil, add_zero, Int.cast_one, one_smul,
    finiteEulerSum_singleton_neg_one]

private lemma intExprEval_neg3 :
    intExprEval [(1, [.neg 3])] = (-3 / 2 : ℚ) • bernoulliKanekoZagier 3 := by
  rw [intExprEval_cons, intExprEval_nil, add_zero, Int.cast_one, one_smul,
    finiteEulerSum_singleton_neg_of_two_le (s := 3) (by decide), PNat.val_ofNat]
  congr 1; norm_num

private lemma intExprEval_neg5 :
    intExprEval [(1, [.neg 5])] = (-15 / 8 : ℚ) • bernoulliKanekoZagier 5 := by
  rw [intExprEval_cons, intExprEval_nil, add_zero, Int.cast_one, one_smul,
    finiteEulerSum_singleton_neg_of_two_le (s := 5) (by decide), PNat.val_ofNat]
  congr 1; norm_num

private lemma checkGenRow_sound (sTree : BinTree (List SignedIndex)) (cTree : BinTree (ℕ × ℕ))
    (D H N w k : ℕ) (hk : k < (fesGens w).length) (target : IntRow)
    (hchk : checkGenRow sTree cTree D H N w k target = true) :
    (∀ p ∈ target, p.i < N) ∧
      intRowEval sTree D H target = (genScale w k : ℚ) • (fesGens w)[k] := by
  have hw_cases : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by
    by_cases h1 : w = 1; · exact Or.inl h1
    by_cases h2 : w = 2; · exact Or.inr (Or.inl h2)
    by_cases h3 : w = 3; · exact Or.inr (Or.inr (Or.inl h3))
    by_cases h4 : w = 4; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    by_cases h5 : w = 5; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    by_cases h6 : w = 6; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
    exfalso
    rcases w with _ | _ | _ | _ | _ | _ | _ | w <;> simp_all [fesGens_def]
  rcases hw_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · have hk0 : k = 0 := by simp only [fesGens_def, List.length_cons, List.length_nil] at hk; omega
    subst hk0
    dsimp only [checkGenRow] at hchk
    rw [ite_eq_left rfl, ite_eq_left rfl] at hchk
    rw [beq_iff_eq] at hchk
    obtain ⟨hlt, hev⟩ := intExprToRow_sound sTree cTree D H N _ hchk
    refine ⟨hlt, ?_⟩
    rw [hev, intExprEval_cons, intExprEval_nil, add_zero, finiteEulerSum_singleton_neg_one]
    simp [genScale, fesGens_def]
  · have hk0 : k = 0 := by simp only [fesGens_def, List.length_cons, List.length_nil] at hk; omega
    subst hk0
    dsimp only [checkGenRow] at hchk
    repeat first | rw [ite_eq_left rfl] at hchk | rw [ite_eq_right (by decide)] at hchk
    rw [beq_iff_eq] at hchk
    obtain ⟨hlt, hev⟩ := intExprToRow_sound sTree cTree D H N _ hchk
    refine ⟨hlt, ?_⟩
    rw [hev, intExprEval_intStuffleMul, intExprEval_z1p]
    simp only [genScale, fesGens_def, List.getElem_cons_zero, smul_mul_assoc, mul_smul_comm,
      smul_smul]
    congr 1 <;> first | (norm_num; done) | ring
  · have hkk : k = 0 ∨ k = 1 := by
      simp only [fesGens_def, List.length_cons, List.length_nil] at hk; omega
    rcases hkk with rfl | rfl <;>
      (dsimp only [checkGenRow] at hchk
       repeat first | rw [ite_eq_left rfl] at hchk | rw [ite_eq_right (by decide)] at hchk
       rw [beq_iff_eq] at hchk)
    · obtain ⟨hlt, hev⟩ := intExprToRow_sound sTree cTree D H N _ hchk
      refine ⟨hlt, ?_⟩
      have hm1 : intExprEval [(-1, [.neg 1])] = (2 : ℚ) • fermatQuotientTwo := by
        rw [intExprEval_cons, intExprEval_nil, add_zero, finiteEulerSum_singleton_neg_one,
          Int.cast_neg, Int.cast_one, smul_smul]
        norm_num
      rw [hev, intExprEval_intStuffleMul, intExprEval_dedupIntExpr, intExprEval_intStuffleMul,
        intExprEval_z1p, hm1]
      simp only [genScale, fesGens_def, List.getElem_cons_zero, smul_mul_assoc, mul_smul_comm,
        smul_smul]
      congr 1 <;> first | (norm_num; done) | ring
    · obtain ⟨hlt, hev⟩ := intExprToRow_sound sTree cTree D H N _ hchk
      refine ⟨hlt, ?_⟩
      rw [hev, intExprEval_cons, intExprEval_nil, add_zero,
        finiteEulerSum_singleton_neg_of_two_le (s := 3) (by decide), PNat.val_ofNat]
      simp only [genScale, fesGens_def, List.getElem_cons_succ, List.getElem_cons_zero,
        Int.cast_neg, Int.cast_ofNat, smul_smul]
      norm_num
  · have hkk : k = 0 ∨ k = 1 ∨ k = 2 := by
      simp only [fesGens_def, List.length_cons, List.length_nil] at hk; omega
    rcases hkk with rfl | rfl | rfl <;>
      (dsimp only [checkGenRow] at hchk
       repeat first | rw [ite_eq_left rfl] at hchk | rw [ite_eq_right (by decide)] at hchk
       rw [beq_iff_eq] at hchk)
    · obtain ⟨hlt, hev⟩ := rowStuffleDecomp_sound sTree cTree D H N _ _ hchk
      refine ⟨hlt, ?_⟩
      rw [hev, intExprEval_dedupIntExpr, intExprEval_intStuffleMul, intExprEval_z1p]
      simp only [genScale, fesGens_def, List.getElem_cons_zero, smul_mul_assoc, mul_smul_comm,
        smul_smul]
      congr 1 <;> first | (norm_num; done) | ring
    · obtain ⟨hlt, hev⟩ := intExprToRow_sound sTree cTree D H N _ hchk
      refine ⟨hlt, ?_⟩
      rw [hev, intExprEval_intStuffleMul, intExprEval_z1p, intExprEval_neg3]
      simp only [genScale, fesGens_def, List.getElem_cons_succ, List.getElem_cons_zero,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1; norm_num
    · obtain ⟨hlt, hev⟩ := intExprToRow_sound sTree cTree D H N _ hchk
      refine ⟨hlt, ?_⟩
      rw [hev, intExprEval_cons, intExprEval_nil, add_zero]
      simp [genScale, fesGens_def]
  · have hkk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
      simp only [fesGens_def, List.length_cons, List.length_nil] at hk; omega
    rcases hkk with rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [checkGenRow] at hchk
       repeat first | rw [ite_eq_left rfl] at hchk | rw [ite_eq_right (by decide)] at hchk
       rw [beq_iff_eq] at hchk)
    · obtain ⟨hlt, hev⟩ := rowStuffleDecomp_sound sTree cTree D H N _ _ hchk
      refine ⟨hlt, ?_⟩
      have hm1 : intExprEval [(-1, [.neg 1])] = (2 : ℚ) • fermatQuotientTwo := by
        rw [intExprEval_cons, intExprEval_nil, add_zero, finiteEulerSum_singleton_neg_one,
          Int.cast_neg, Int.cast_one, smul_smul]
        norm_num
      rw [hev]
      simp only [intExprEval_dedupIntExpr, intExprEval_intStuffleMul, intExprEval_z1p, hm1]
      simp only [genScale, fesGens_def, List.getElem_cons_zero, smul_mul_assoc, mul_smul_comm,
        smul_smul]
      congr 1 <;> first | (norm_num; done) | ring
    · obtain ⟨hlt, hev⟩ := intExprToRow_sound sTree cTree D H N _ hchk
      refine ⟨hlt, ?_⟩
      rw [hev, intExprEval_intStuffleMul, intExprEval_dedupIntExpr, intExprEval_intStuffleMul,
        intExprEval_z1p]
      have hneg : intExprEval [(-1, [.neg 3])] = (3 / 2 : ℚ) • bernoulliKanekoZagier 3 := by
        rw [intExprEval_cons, intExprEval_nil, add_zero, Int.cast_neg, Int.cast_one,
          finiteEulerSum_singleton_neg_of_two_le (s := 3) (by decide), PNat.val_ofNat, smul_smul]
        norm_num
      rw [hneg]
      simp only [genScale, fesGens_def, List.getElem_cons_succ, List.getElem_cons_zero,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1 <;> first | (norm_num; done) | ring
    · obtain ⟨hlt, hev⟩ := intExprToRow_sound sTree cTree D H N _ hchk
      refine ⟨hlt, ?_⟩
      rw [hev, intExprEval_cons, intExprEval_nil, add_zero,
        finiteEulerSum_singleton_neg_of_two_le (s := 5) (by decide), PNat.val_ofNat]
      simp only [genScale, fesGens_def, List.getElem_cons_succ, List.getElem_cons_zero,
        Int.cast_neg, Int.cast_ofNat, smul_smul]
      norm_num
    · obtain ⟨hlt, hev⟩ := intExprToRow_sound sTree cTree D H N _ hchk
      exact ⟨hlt, by
        rw [hev, intExprEval_cons, intExprEval_nil, add_zero]; simp [genScale, fesGens_def]⟩
    · obtain ⟨hlt, hev⟩ := intExprToRow_sound sTree cTree D H N _ hchk
      exact ⟨hlt, by
        rw [hev, intExprEval_cons, intExprEval_nil, add_zero]; simp [genScale, fesGens_def]⟩
  · have hkk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
      simp only [fesGens_def, List.length_cons, List.length_nil] at hk; omega
    rcases hkk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [checkGenRow] at hchk
       repeat first | rw [ite_eq_left rfl] at hchk | rw [ite_eq_right (by decide)] at hchk
       rw [beq_iff_eq] at hchk)
    · obtain ⟨hlt, hev⟩ := rowStuffleDecomp_sound sTree cTree D H N _ _ hchk
      refine ⟨hlt, ?_⟩
      rw [hev]
      simp only [intExprEval_dedupIntExpr, intExprEval_intStuffleMul, intExprEval_z1p]
      simp only [genScale, fesGens_def, List.getElem_cons_zero, smul_mul_assoc, mul_smul_comm,
        smul_smul]
      congr 1 <;> first | (norm_num; done) | ring
    · obtain ⟨hlt, hev⟩ := rowStuffleDecomp_sound sTree cTree D H N _ _ hchk
      refine ⟨hlt, ?_⟩
      rw [hev]
      simp only [intExprEval_dedupIntExpr, intExprEval_intStuffleMul, intExprEval_z1p,
        intExprEval_neg3]
      simp only [genScale, fesGens_def, List.getElem_cons_succ, List.getElem_cons_zero,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1 <;> first | (norm_num; done) | ring
    · obtain ⟨hlt, hev⟩ := intExprToRow_sound sTree cTree D H N _ hchk
      refine ⟨hlt, ?_⟩
      have hb : intExprEval [(2, [.neg 3])] = (-3 : ℚ) • bernoulliKanekoZagier 3 := by
        rw [intExprEval_cons, intExprEval_nil, add_zero,
          finiteEulerSum_singleton_neg_of_two_le (s := 3) (by decide), PNat.val_ofNat, smul_smul,
          Int.cast_ofNat]
        norm_num
      rw [hev, intExprEval_intStuffleMul, hb]
      simp only [genScale, fesGens_def, List.getElem_cons_succ, List.getElem_cons_zero,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1 <;> first | (norm_num; done) | ring
    · obtain ⟨hlt, hev⟩ := intExprToRow_sound sTree cTree D H N _ hchk
      refine ⟨hlt, ?_⟩
      have h4 : intExprEval [(4, [.neg 1])] = (-8 : ℚ) • fermatQuotientTwo := by
        rw [intExprEval_cons, intExprEval_nil, add_zero, finiteEulerSum_singleton_neg_one,
          Int.cast_ofNat, smul_smul]
        norm_num
      rw [hev, intExprEval_intStuffleMul, h4, intExprEval_neg5]
      simp only [genScale, fesGens_def, List.getElem_cons_succ, List.getElem_cons_zero,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1; norm_num
    · obtain ⟨hlt, hev⟩ := intExprToRow_sound sTree cTree D H N _ hchk
      exact ⟨hlt, by
        rw [hev, intExprEval_cons, intExprEval_nil, add_zero]; simp [genScale, fesGens_def]⟩
    · obtain ⟨hlt, hev⟩ := intExprToRow_sound sTree cTree D H N _ hchk
      exact ⟨hlt, by
        rw [hev, intExprEval_cons, intExprEval_nil, add_zero]; simp [genScale, fesGens_def]⟩
    · obtain ⟨hlt, hev⟩ := intExprToRow_sound sTree cTree D H N _ hchk
      exact ⟨hlt, by
        rw [hev, intExprEval_cons, intExprEval_nil, add_zero]; simp [genScale, fesGens_def]⟩
    · obtain ⟨hlt, hev⟩ := intExprToRow_sound sTree cTree D H N _ hchk
      exact ⟨hlt, by
        rw [hev, intExprEval_cons, intExprEval_nil, add_zero]; simp [genScale, fesGens_def]⟩

/-- Right-hand side generator vector for row `r` of equation matrix `A`. -/
def genBVec (w K r : ℕ) : List ℤ :=
  if r < K then (List.range K).map fun j ↦ if j = r then genScale w r else 0
  else List.replicate K 0

/-- Verifies that `aTree[r]` matches `desc` (a generator definition if `r < K` or a homogeneous
relation if `K ≤ r`). -/
def checkEqIdx (sTree : BinTree (List SignedIndex)) (cTree : BinTree (ℕ × ℕ))
    (aTree : BinTree IntRow) (eqTree : BinTree EqDesc) (D H N w K r : ℕ) : Bool :=
  let target := aTree.get [] D H r
  match eqTree.get (.gen 999) D H r with
  | .gen k => (r < K) && (k == r) && checkGenRow sTree cTree D H N w k target
  | .rel rel => (K ≤ r) && rel.wf && (intExprToRow sTree cTree D H N rel.toIntExpr == some target)

lemma checkEqIdx_sound (sTree : BinTree (List SignedIndex)) (cTree : BinTree (ℕ × ℕ))
    (aTree : BinTree IntRow) (eqTree : BinTree EqDesc) (D H N w K r : ℕ)
    (hK : (fesGens w).length = K)
    (hchk : checkEqIdx sTree cTree aTree eqTree D H N w K r = true) :
    (∀ p ∈ aTree.get [] D H r, p.i < N) ∧
      intRowEval sTree D H (aTree.get [] D H r) = intVecEval (fesGens w) (genBVec w K r) := by
  dsimp only [checkEqIdx] at hchk
  cases he : eqTree.get (.gen 999) D H r with
  | gen k =>
    simp only [he, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hrK, rfl⟩, hgen⟩
    have hlt_gens : k < (fesGens w).length := hK ▸ hrK
    obtain ⟨hlt, hev⟩ := checkGenRow_sound sTree cTree D H N w k hlt_gens _ hgen
    refine ⟨hlt, ?_⟩
    rw [hev, genBVec, ite_eq_left hrK, ← hK, intVecEval_unit (fesGens w) hlt_gens]
  | rel rel =>
    simp only [he, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hKr, hwf⟩, hrow⟩
    obtain ⟨hlt, hev⟩ := intExprToRow_sound sTree cTree D H N _ hrow
    refine ⟨hlt, ?_⟩
    rw [hev, relDesc_eval hwf, genBVec, ite_eq_right (by omega), ← hK, intVecEval_zeroVec]

/-- Accumulates `A[r] · X` over columns via `xTree`. -/
def dotRowX (xTree : BinTree (List ℤ)) (D H K : ℕ) (row : IntRow) : List ℤ :=
  row.foldl (fun acc p ↦ List.zipWith (· + ·) acc ((xTree.get [] D H p.i).map (p.c * ·)))
    (List.replicate K 0)

/-- Checks `A[r] · X = dAll · b_r` at row `r`. -/
def checkAXIdx (aTree : BinTree IntRow) (xTree : BinTree (List ℤ))
    (D H w K r : ℕ) (dAll : ℤ) : Bool :=
  dotRowX xTree D H K (aTree.get [] D H r) == (genBVec w K r).map (· * dAll)

lemma checkAXIdx_def (aTree : BinTree IntRow) (xTree : BinTree (List ℤ))
    (D H w K r : ℕ) (dAll : ℤ) :
    checkAXIdx aTree xTree D H w K r dAll =
      (dotRowX xTree D H K (aTree.get [] D H r) == (genBVec w K r).map (· * dAll)) := rfl

private lemma intVecEval_dotRowX_aux (gens : List KanekoZagierRing) (xTree : BinTree (List ℤ))
    (D H N K : ℕ) (hxlen : ∀ j < N, (xTree.get [] D H j).length = K) :
    ∀ (row : IntRow) (acc : List ℤ),
      (∀ p ∈ row, p.i < N) → acc.length = K →
      intVecEval gens (row.foldl (fun a p ↦
        List.zipWith (· + ·) a ((xTree.get [] D H p.i).map (p.c * ·))) acc) =
        intVecEval gens acc + genRowEval (fun j ↦ intVecEval gens (xTree.get [] D H j)) row
  | [], acc, _, _ => by rw [List.foldl_nil, genRowEval_nil, add_zero]
  | p :: ps, acc, hlt, hacc => by
      dsimp only [List.foldl]
      have hlen_eq : acc.length = ((xTree.get [] D H p.i).map (p.c * ·)).length := by
        rw [hacc, List.length_map, hxlen p.i (hlt p List.mem_cons_self)]
      have hstep := intVecEval_dotRowX_aux gens xTree D H N K hxlen ps
        (List.zipWith (· + ·) acc ((xTree.get [] D H p.i).map (p.c * ·)))
        (fun q hq ↦ hlt q (List.mem_cons_of_mem _ hq))
        (by rw [List.length_zipWith, ← hlen_eq, min_self, hacc])
      rw [hstep, intVecEval_add gens hlen_eq, intVecEval_map_mul_left, genRowEval_cons]
      abel

lemma intVecEval_dotRowX (gens : List KanekoZagierRing) (xTree : BinTree (List ℤ))
    (D H N K : ℕ) (hK : gens.length = K) (hxlen : ∀ j < N, (xTree.get [] D H j).length = K)
    (row : IntRow) (hlt : ∀ p ∈ row, p.i < N) :
    intVecEval gens (dotRowX xTree D H K row) =
      genRowEval (fun j ↦ intVecEval gens (xTree.get [] D H j)) row := by
  dsimp only [dotRowX]
  rw [intVecEval_dotRowX_aux gens xTree D H N K hxlen row _ hlt (by simp), ← hK,
    intVecEval_zeroVec, zero_add]

end IntegerCertificateRelations

end Papers.arxiv_2403_18075
